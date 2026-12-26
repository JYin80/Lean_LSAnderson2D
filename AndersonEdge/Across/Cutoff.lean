module

public import AndersonEdge.Across.Form
public import AndersonEdge.Cuts.Recursion

/-!
# The cutoff lemma with forcing on both sides

(68.4) [disp:lower:3]: the pairing with the commutator of a slowly varying cutoff, for arbitrary
vectors, on patches of any scaled side `s ≤ 1`. The weight of §10 [two-cuts] enters only through a
lower bound of the form on each patch.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### The torus distance and the hopping -/

/-- The hopping matrix of (2.2) [eq:model] is symmetric. -/
private theorem cutoff_hop_symm (x y : Site l) : hopping l x y = hopping l y x := by
  have h1 : x = y + (1, 0) ↔ y = x - (1, 0) := by rw [eq_sub_iff_add_eq, eq_comm]
  have h2 : x = y - (1, 0) ↔ y = x + (1, 0) := by rw [eq_sub_iff_add_eq, eq_comm]
  have h3 : x = y + (0, 1) ↔ y = x - (0, 1) := by rw [eq_sub_iff_add_eq, eq_comm]
  have h4 : x = y - (0, 1) ↔ y = x + (0, 1) := by rw [eq_sub_iff_add_eq, eq_comm]
  simp only [hopping, of_apply, h1, h2, h3, h4]
  ring

/-- The sites `x + (1, 0)` and `x + (0, 1)` are neighbours of `x`. -/
private theorem cutoff_hop_ne {x y : Site l} (h : y = x + (1, 0) ∨ y = x + (0, 1)) :
    hopping l x y ≠ 0 := by
  intro h0
  have h1 : (0 : ℝ) < (hopping l x y).re := by
    simp only [hopping, of_apply, Complex.add_re, apply_ite Complex.re, Complex.one_re,
      Complex.zero_re]
    rcases h with h | h <;> rw [ite_eq_left h] <;> positivity
  rw [h0, Complex.zero_re] at h1
  exact lt_irrefl _ h1

/-- A step of the hopping has length at most one in the max distance. -/
private theorem cutoff_hop_dist {x y : Site l} (h : hopping l x y ≠ 0) : torusDist y x ≤ 1 := by
  have h1 : (1 : ZMod l).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have hp : ∀ a : ZMod l, cyclicDist (a + 1) a ≤ 1 := fun a =>
    (min_le_left _ _).trans (by rwa [add_sub_cancel_left])
  have hm : ∀ a : ZMod l, cyclicDist (a - 1) a ≤ 1 := fun a =>
    (min_le_right _ _).trans (by rwa [sub_sub_cancel])
  have h0 : ∀ a : ZMod l, cyclicDist a a ≤ 1 := fun a => by simp [cyclicDist]
  have hy : y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    exact h (by simp [hopping, c1, c2, c3, c4])
  rcases hy with rfl | rfl | rfl | rfl <;> refine max_le ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero,
      hp, hm, h0]

omit [NeZero l] in
/-- The max distance of the torus is symmetric. -/
private theorem cutoff_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the max distance of the torus. -/
private theorem cutoff_dist_tri (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have c : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := by
    intro a b
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have h : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [c]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- A function with increments at most `δ` along the edges changes by at most `2 n δ` within the
max distance `n`. -/
private theorem cutoff_walk {χ : Site l → ℝ} {δ : ℝ}
    (hχ : ∀ x y, hopping l x y ≠ 0 → |χ x - χ y| ≤ δ) {x c : Site l} {n : ℕ}
    (h : torusDist x c ≤ n) : |χ x - χ c| ≤ 2 * n * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hχ c (c + (1, 0)) (cutoff_hop_ne (Or.inl rfl)))
  have hstep : ∀ v : Site l, v = (1, 0) ∨ v = (0, 1) → ∀ (z : Site l) (k : ℕ),
      |χ (z + k • v) - χ z| ≤ k * δ := by
    intro v hv z k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : z + (k + 1) • v = z + k • v + v := by rw [succ_nsmul, add_assoc]
      have h1 : hopping l (z + k • v) (z + k • v + v) ≠ 0 :=
        cutoff_hop_ne (by rcases hv with rfl | rfl <;> simp)
      have h2 := hχ _ _ h1
      rw [abs_sub_comm] at h2
      rw [e, Nat.cast_succ]
      calc |χ (z + k • v + v) - χ z|
          ≤ |χ (z + k • v + v) - χ (z + k • v)| + |χ (z + k • v) - χ z| := abs_sub_le _ _ _
        _ ≤ δ + k * δ := add_le_add h2 ih
        _ = (k + 1) * δ := by ring
  have hline : ∀ v : Site l, v = (1, 0) ∨ v = (0, 1) → ∀ (z w : Site l) (k : ℕ), k ≤ n →
      z = w + k • v ∨ w = z + k • v → |χ z - χ w| ≤ n * δ := by
    intro v hv z w k hk h
    have hkn : (k : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hδ
    rcases h with h | h
    · rw [h]
      exact (hstep v hv w k).trans hkn
    · rw [h, abs_sub_comm]
      exact (hstep v hv z k).trans hkn
  have hcyc : ∀ a b : ZMod l, cyclicDist a b ≤ n →
      ∃ k ≤ n, a = b + (k : ZMod l) ∨ b = a + (k : ZMod l) := by
    intro a b h
    rcases min_le_iff.1 h with h | h
    · exact ⟨_, h, Or.inl (by rw [ZMod.natCast_zmod_val]; ring)⟩
    · exact ⟨_, h, Or.inr (by rw [ZMod.natCast_zmod_val]; ring)⟩
  obtain ⟨k1, hk1, e1⟩ := hcyc x.1 c.1 ((le_max_left _ _).trans h)
  obtain ⟨k2, hk2, e2⟩ := hcyc x.2 c.2 ((le_max_right _ _).trans h)
  have h1 : |χ x - χ (c.1, x.2)| ≤ n * δ := by
    refine hline (1, 0) (Or.inl rfl) _ _ k1 hk1 ?_
    rcases e1 with e | e
    · exact Or.inl (Prod.ext (by simpa using e) (by simp))
    · exact Or.inr (Prod.ext (by simpa using e) (by simp))
  have h2 : |χ (c.1, x.2) - χ c| ≤ n * δ := by
    refine hline (0, 1) (Or.inr rfl) _ _ k2 hk2 ?_
    rcases e2 with e | e
    · exact Or.inl (Prod.ext (by simp) (by simpa using e))
    · exact Or.inr (Prod.ext (by simp) (by simpa using e))
  refine (abs_sub_le _ (χ (c.1, x.2)) _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-! ### The matrix `K` and its form -/

/-- The entries of `K` off the diagonal. -/
private theorem cutoff_entry (sg lam κ E : ℝ) (V : Site l → ℝ) {x y : Site l} (h : x ≠ y) :
    torusK sg lam κ E V x y = -((κ : ℂ) * sg * hopping l x y) := by
  simp only [torusK, torusH, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul]
  ring

/-- The pairing of the form of `K + W`. -/
private theorem cutoff_pair {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) (W : ℝ)
    (u v : n → ℂ) : star u ⬝ᵥ (K + (W : ℂ) • 1) *ᵥ v =
      ∑ x, star (u x) * ((K *ᵥ v) x + (W : ℂ) * v x) := by
  simp only [dotProduct, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.star_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The form of `K + W` is the form of `K` plus `W` times the square of the norm. -/
private theorem cutoff_pair_self {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) (W : ℝ)
    (u : n → ℂ) : (star u ⬝ᵥ (K + (W : ℂ) • 1) *ᵥ u).re =
      (∑ x, star (u x) * (K *ᵥ u) x).re + W * ∑ x, ‖u x‖ ^ 2 := by
  rw [cutoff_pair]
  simp only [mul_add, Finset.sum_add_distrib, Complex.add_re]
  congr 1
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : star (u x) * ((W : ℂ) * u x) = ((W * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_left_comm, Complex.conj_mul']
    push_cast
    ring
  rw [h, Complex.ofReal_re]

/-- Form Cauchy–Schwarz for a Hermitian matrix whose form is nonnegative on the vectors supported
in `Q`, used in §68.2 [ss:lower:2]. -/
private theorem cutoff_form_cs {n : Type*} [Fintype n] {B : Matrix n n ℂ} (hB : B.IsHermitian)
    {Q : Finset n}
    (hpos : ∀ w : n → ℂ, (∀ x ∉ Q, w x = 0) → 0 ≤ (star w ⬝ᵥ B *ᵥ w).re)
    {u v : n → ℂ} (hu : ∀ x ∉ Q, u x = 0) (hv : ∀ x ∉ Q, v x = 0) :
    ‖star u ⬝ᵥ B *ᵥ v‖ ≤ √(star u ⬝ᵥ B *ᵥ u).re * √(star v ⬝ᵥ B *ᵥ v).re := by
  set z := star u ⬝ᵥ B *ᵥ v with hz
  have hzc : star v ⬝ᵥ B *ᵥ u = star z := by
    have h1 : star (B *ᵥ v) ⬝ᵥ u = star z := by rw [Matrix.star_dotProduct (B *ᵥ v) u]
    rwa [Matrix.star_mulVec, hB.eq, ← Matrix.dotProduct_mulVec] at h1
  have hq : ∀ t : ℝ, 0 ≤ (‖z‖ ^ 2 * (star v ⬝ᵥ B *ᵥ v).re) * (t * t) + (2 * ‖z‖ ^ 2) * t +
      (star u ⬝ᵥ B *ᵥ u).re := by
    intro t
    set c : ℂ := (t : ℂ) * star z with hc
    have h0 := hpos (u + c • v) fun x hx => by simp [hu x hx, hv x hx]
    have e : star (u + c • v) ⬝ᵥ B *ᵥ (u + c • v) = star u ⬝ᵥ B *ᵥ u + c * z +
        star c * star z + star c * c * (star v ⬝ᵥ B *ᵥ v) := by
      rw [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← hz, hzc]
      ring
    have e2 : c * z = ((t * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [hc, mul_assoc, Complex.star_def, Complex.conj_mul']
      push_cast
      ring
    have e3 : star c * star z = ((t * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← star_mul', e2, Complex.star_def, Complex.conj_ofReal]
    have e4 : star c * c = ((t ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star c = (t : ℂ) * z := by
        rw [hc, star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
      calc star c * c = (t : ℂ) ^ 2 * (star z * z) := by rw [h1, hc]; ring
        _ = _ := by
          rw [Complex.star_def, Complex.conj_mul']
          push_cast
          ring
    rw [e, e2, e3, e4] at h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at h0
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hu0 : 0 ≤ (star u ⬝ᵥ B *ᵥ u).re := hpos u hu
  have hv0 : 0 ≤ (star v ⬝ᵥ B *ᵥ v).re := hpos v hv
  rw [← Real.sqrt_mul hu0]
  refine Real.le_sqrt_of_sq_le ?_
  rcases eq_or_lt_of_le (norm_nonneg z) with h | h
  · rw [← h, zero_pow two_ne_zero]
    exact mul_nonneg hu0 hv0
  · have h2 : 0 < 4 * ‖z‖ ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ h2
    nlinarith

/-- The pairing of one cell of the partition, after subtraction of the constant `χ c` and addition
of `W`, §68.2 [ss:lower:2]. -/
private theorem cutoff_identity {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) (W : ℝ)
    (χ α β : n → ℝ) (t : ℝ) (f g : n → ℂ)
    (h : ∀ x y, (β x : ℂ) * (K x y * ((χ y - χ x : ℝ) : ℂ)) * (1 - (α y : ℂ)) = 0) :
    ∑ x, (β x : ℂ) * (star (g x) * (cutComm K χ *ᵥ f) x) =
      star (fun x => (β x : ℂ) * g x) ⬝ᵥ (K + (W : ℂ) • 1) *ᵥ
          (fun x => (((χ x - t) * α x : ℝ) : ℂ) * f x) -
        star (fun x => (((χ x - t) * β x : ℝ) : ℂ) * g x) ⬝ᵥ (K + (W : ℂ) • 1) *ᵥ
          (fun x => (α x : ℂ) * f x) := by
  rw [cutoff_pair, cutoff_pair, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have key : (β x : ℂ) * (cutComm K χ *ᵥ f) x =
      (β x : ℂ) * ((K *ᵥ fun y => (((χ y - t) * α y : ℝ) : ℂ) * f y) x -
        ((χ x - t : ℝ) : ℂ) * (K *ᵥ fun y => (α y : ℂ) * f y) x) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum _ _ ((χ x - t : ℝ) : ℂ), ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 := h x y
    simp only [cutComm, of_apply]
    push_cast at h1 ⊢
    linear_combination f y * h1
  have e1 : star ((β x : ℂ) * g x) = (β x : ℂ) * star (g x) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  have e2 : star ((((χ x - t) * β x : ℝ) : ℂ) * g x) =
      (((χ x - t) * β x : ℝ) : ℂ) * star (g x) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [e1, e2]
  push_cast at key ⊢
  linear_combination star (g x) * key

/-- The patches of the nodes overlap boundedly, §68.2 [ss:lower:2]. -/
private theorem cutoff_overlap {a : ℕ} (ha : 1 ≤ a) (hl : 2 * a ≤ l) {S P : Finset (Site l)}
    (hS : S ⊆ hatNodes l a) (hP : ∀ c ∈ S, tball c (2 * a) ⊆ P) (h k : Site l → ℂ) :
    ∑ c ∈ S, (vecOn h (tball c (2 * a)) + vecOn k (tball c (2 * a))) ^ 2 ≤
      616 * (vecOn h P + vecOn k P) ^ 2 := by
  have ha0 : (a : ℝ) ≠ 0 := by
    have : 0 < a := ha
    positivity
  have hcard : ∀ y : Site l, ((S.filter fun c => y ∈ tball c (2 * a)).card : ℝ) ≤ 308 := by
    intro y
    have hsub : (S.filter fun c => y ∈ tball c (2 * a)) ⊆
        (hatNodes l a).filter fun c => 0 ≤ torusDist c y ∧ torusDist c y ≤ 2 * a := by
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨hS hc.1, Nat.zero_le _, ?_⟩
      rw [cutoff_dist_comm]
      exact (Finset.mem_filter.1 hc.2).2
    have h1 := hatNodes_annulus ha hl y (R := 0) (R' := 2 * a) (Nat.zero_le _)
    have e : (4 * (4 * ((2 * a : ℕ) : ℝ) / a + 3) *
        (2 * (((2 * a : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / a + 3)) = 308 := by
      push_cast
      field_simp
      ring
    rw [e] at h1
    exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans h1
  have hsum : ∀ φ : Site l → ℝ, (∀ y, 0 ≤ φ y) →
      ∑ c ∈ S, ∑ y ∈ tball c (2 * a), φ y ≤ 308 * ∑ y ∈ P, φ y := by
    intro φ hφ
    have e : ∑ c ∈ S, ∑ y ∈ tball c (2 * a), φ y =
        ∑ y ∈ P, ((S.filter fun c => y ∈ tball c (2 * a)).card : ℝ) * φ y := by
      have e1 : ∀ c ∈ S, ∑ y ∈ tball c (2 * a), φ y =
          ∑ y ∈ P, if y ∈ tball c (2 * a) then φ y else 0 := by
        intro c hc
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hP c hc)]
      rw [Finset.sum_congr rfl e1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [e, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hcard y) (hφ y)
  have hsq : ∀ (u : Site l → ℂ) (Q : Finset (Site l)), vecOn u Q ^ 2 = ∑ y ∈ Q, ‖u y‖ ^ 2 :=
    fun u Q => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h0 : ∀ (u : Site l → ℂ) (Q : Finset (Site l)), 0 ≤ vecOn u Q :=
    fun _ _ => Real.sqrt_nonneg _
  have h1 : ∀ c ∈ S, (vecOn h (tball c (2 * a)) + vecOn k (tball c (2 * a))) ^ 2 ≤
      2 * (∑ y ∈ tball c (2 * a), ‖h y‖ ^ 2) + 2 * ∑ y ∈ tball c (2 * a), ‖k y‖ ^ 2 := by
    intro c _
    rw [← hsq, ← hsq]
    nlinarith [sq_nonneg (vecOn h (tball c (2 * a)) - vecOn k (tball c (2 * a)))]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 := hsum (fun y => ‖h y‖ ^ 2) fun _ => sq_nonneg _
  have h3 := hsum (fun y => ‖k y‖ ^ 2) fun _ => sq_nonneg _
  rw [← hsq] at h2 h3
  nlinarith [mul_nonneg (h0 h P) (h0 k P)]

/-! ### The cutoff lemma -/

/-- The form of `K` on a cut vector `z f` near a patch, §68.2 [ss:lower:2]: for `|z| ≤ m` and
increments of `z` at most `q lam` along the edges, `q` being the slope in scaled distance, the form
is at most `(m² + 2 q²)` times the square of the norms of `f` and `K f` on a set that contains the
support of `z` and its neighbours. -/
theorem cut_form_le {sg lam E m q : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    (V : Site l → ℝ) {z : Site l → ℝ} (hz : ∀ x, |z x| ≤ m)
    (hq : ∀ x y, hopping l x y ≠ 0 → |z x - z y| ≤ q * lam) {P : Finset (Site l)}
    (hP : ∀ x, z x ≠ 0 → x ∈ P ∧ ∀ y, hopping l x y ≠ 0 → y ∈ P) (f : Site l → ℂ) :
    (∑ x, star ((z x : ℂ) * f x) *
        (torusK sg lam (invDisorder lam) E V *ᵥ fun y => (z y : ℂ) * f y) x).re ≤
      (m ^ 2 + 2 * q ^ 2) *
        (vecOn f P + vecOn (torusK sg lam (invDisorder lam) E V *ᵥ f) P) ^ 2 := by
  rw [localization_identity (torusK_isHermitian sg lam (invDisorder lam) E V) z f]
  set K := torusK sg lam (invDisorder lam) E V with hK
  set A := vecOn f P with hA
  set B := vecOn (K *ᵥ f) P with hB
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = ∑ x ∈ P, ‖f x‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : (∑ x, ((z x ^ 2 : ℝ) : ℂ) * star (f x) * (K *ᵥ f) x).re ≤ m ^ 2 * (A * B) := by
    have hx : ∀ x, (((z x ^ 2 : ℝ) : ℂ) * star (f x) * (K *ᵥ f) x).re ≤
        if x ∈ P then m ^ 2 * (‖f x‖ * ‖(K *ᵥ f) x‖) else 0 := by
      intro x
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        mul_assoc]
      split_ifs with h
      · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← sq_abs (z x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz x) 2
      · have h0 : z x = 0 := by
          by_contra hne
          exact h (hP x hne).1
        rw [h0, zero_pow two_ne_zero, zero_mul]
    rw [Complex.re_sum]
    refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (sq_nonneg _)
  have h2 : |∑ x, ∑ y, (z x - z y) ^ 2 * (K x y * star (f x) * f y).re| ≤
      4 * q ^ 2 * A ^ 2 := by
    set p : Site l → ℝ := fun x => if x ∈ P then ‖f x‖ ^ 2 else 0 with hp
    have hp0 : ∀ x, 0 ≤ p x := fun x => by
      simp only [hp]
      split_ifs <;> positivity
    have hxy : ∀ x y, |(z x - z y) ^ 2 * (K x y * star (f x) * f y).re| ≤
        q ^ 2 / 2 * (‖hopping l x y‖ * p x + ‖hopping l x y‖ * p y) := by
      intro x y
      have hR : 0 ≤ q ^ 2 / 2 * (‖hopping l x y‖ * p x + ‖hopping l x y‖ * p y) :=
        mul_nonneg (by positivity)
          (add_nonneg (mul_nonneg (norm_nonneg _) (hp0 x))
            (mul_nonneg (norm_nonneg _) (hp0 y)))
      by_cases hzz : z x = z y
      · rw [hzz, sub_self, zero_pow two_ne_zero, zero_mul, abs_zero]
        exact hR
      have hne : x ≠ y := fun e => hzz (by rw [e])
      have hKxy : ‖K x y‖ = invDisorder lam * ‖hopping l x y‖ := by
        have h0 : 0 ≤ invDisorder lam := inv_nonneg.2 (sq_nonneg _)
        have hs : ‖(sg : ℂ)‖ = 1 := by
          rcases hsg with rfl | rfl <;> simp
        rw [hK, cutoff_entry _ _ _ _ _ hne, norm_neg, norm_mul, norm_mul, hs, mul_one,
          Complex.norm_real, Real.norm_of_nonneg h0]
      by_cases hh : hopping l x y = 0
      · have h0 : K x y = 0 := by
          rw [← norm_eq_zero, hKxy, hh, norm_zero, mul_zero]
        rw [h0, zero_mul, zero_mul, Complex.zero_re, mul_zero, abs_zero]
        exact hR
      have hh' : hopping l y x ≠ 0 := by rwa [cutoff_hop_symm]
      have hmem : x ∈ P ∧ y ∈ P := by
        by_cases hzx : z x = 0
        · have hzy : z y ≠ 0 := fun e => hzz (by rw [hzx, e])
          exact ⟨(hP y hzy).2 x hh', (hP y hzy).1⟩
        · exact ⟨(hP x hzx).1, (hP x hzx).2 y hh⟩
      have hd : (z x - z y) ^ 2 ≤ (q * lam) ^ 2 := by
        rw [← sq_abs (z x - z y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hq x y hh) 2
      have hre : |(K x y * star (f x) * f y).re| ≤
          invDisorder lam * ‖hopping l x y‖ * ((‖f x‖ ^ 2 + ‖f y‖ ^ 2) / 2) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, norm_star, mul_assoc, hKxy]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (norm_nonneg _))
        nlinarith [sq_nonneg (‖f x‖ - ‖f y‖)]
      have hpx : p x = ‖f x‖ ^ 2 := ite_eq_left hmem.1
      have hpy : p y = ‖f y‖ ^ 2 := ite_eq_left hmem.2
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), hpx, hpy]
      refine (mul_le_mul hd hre (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
      unfold invDisorder
      field_simp
    have hrow : ∀ x : Site l, ∑ y, ‖hopping l x y‖ ≤ 4 := fun x =>
      Anderson2D.simple_hopping_row_le x
    have hsum : ∑ x, p x = A ^ 2 := by
      rw [hAsq]
      simp only [hp]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hrows : ∑ x, ∑ y, ‖hopping l x y‖ * p x ≤ 4 * A ^ 2 := by
      rw [← hsum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hrow x) (hp0 x)
    have hcols : ∑ x, ∑ y, ‖hopping l x y‖ * p y ≤ 4 * A ^ 2 := by
      rw [Finset.sum_comm, ← hsum, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hp0 y)
      refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) (hrow y)
      rw [cutoff_hop_symm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun y _ => hxy x y)).trans ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (add_le_add hrows hcols) (by positivity)).trans_eq ?_
    ring
  have h3 := (abs_le.1 h2).1
  have h4 : A * B ≤ (A + B) ^ 2 := by nlinarith
  have h5 : A ^ 2 ≤ (A + B) ^ 2 := pow_le_pow_left₀ hA0 (by linarith) 2
  have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg m)
  have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg zero_le_two (sq_nonneg q))
  linarith

/-- The bound of the form of `K + W` on a cut vector, from `cut_form_le`. -/
private theorem cutoff_energy {sg lam E m q W M : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    (V : Site l → ℝ) {z : Site l → ℝ} (hz : ∀ x, |z x| ≤ m)
    (hq : ∀ x y, hopping l x y ≠ 0 → |z x - z y| ≤ q * lam) {P : Finset (Site l)}
    (hP : ∀ x, z x ≠ 0 → x ∈ P ∧ ∀ y, hopping l x y ≠ 0 → y ∈ P) (h : Site l → ℂ)
    (hW : 0 ≤ W) (hM : 0 ≤ M) (hMq : m ^ 2 * (1 + W) + 2 * q ^ 2 ≤ M ^ 2) :
    √(star (fun x => (z x : ℂ) * h x) ⬝ᵥ
        (torusK sg lam (invDisorder lam) E V + (W : ℂ) • 1) *ᵥ (fun x => (z x : ℂ) * h x)).re ≤
      M * (vecOn h P + vecOn (torusK sg lam (invDisorder lam) E V *ᵥ h) P) := by
  have h1 := cut_form_le (E := E) hsg hlam V hz hq hP h
  set K := torusK sg lam (invDisorder lam) E V with hK
  set A := vecOn h P with hA
  set B := vecOn (K *ᵥ h) P with hB
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = ∑ x ∈ P, ‖h x‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : ∑ x, ‖(z x : ℂ) * h x‖ ^ 2 ≤ m ^ 2 * A ^ 2 := by
    have hx : ∀ x, ‖(z x : ℂ) * h x‖ ^ 2 ≤ if x ∈ P then m ^ 2 * ‖h x‖ ^ 2 else 0 := by
      intro x
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      split_ifs with h'
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hz x) 2) (sq_nonneg _)
      · have h0 : z x = 0 := by
          by_contra hne
          exact h' (hP x hne).1
        rw [h0, abs_zero, zero_pow two_ne_zero, zero_mul]
    refine (Finset.sum_le_sum fun x _ => hx x).trans_eq ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, hAsq]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hM (add_nonneg hA0 hB0), ?_⟩
  rw [cutoff_pair_self, mul_pow]
  have h3 : A ^ 2 ≤ (A + B) ^ 2 := pow_le_pow_left₀ hA0 (by linarith) 2
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg m))) hW
  have h5 := mul_le_mul_of_nonneg_right hMq (sq_nonneg (A + B))
  linarith

/-- **(68.4) [disp:lower:3].** For every patch side `s ≤ 1` in scaled units, every slope `b` and all
vectors `f`, `g`: the set `P` contains the ball of scaled radius `s` about each edge on which the
cutoff varies, and there the form of `K` is at least `-W`. The factor is `b / s`; at `s = 1` it is
the slope `b` of the paper. -/
theorem cutoff_comm_le : ∃ C : ℝ, 0 < C ∧ ∀ sg lam s b W E : ℝ, IsEdgeSign sg → 0 < lam →
    20 * lam ≤ s → s ≤ 1 → 0 ≤ b → 1 ≤ W → ∀ (l : ℕ) [NeZero l], 4 * ⌈s / lam⌉₊ + 2 ≤ l →
    ∀ (V χ : Site l → ℝ) (P : Finset (Site l)),
    (∀ x y, hopping l x y ≠ 0 → |χ x - χ y| ≤ b * lam) →
    (∀ x y, hopping l x y ≠ 0 → χ x ≠ χ y → tball x ⌈s / lam⌉₊ ⊆ P ∧
      FormGE (torusK sg lam (invDisorder lam) E V) W (tball x ⌈s / lam⌉₊)) →
    ∀ f g : Site l → ℂ,
      ‖∑ x, star (g x) * (cutComm (torusK sg lam (invDisorder lam) E V) χ *ᵥ f) x‖ ≤
        C * (b / s) * W *
          (vecOn g P + vecOn (torusK sg lam (invDisorder lam) E V *ᵥ g) P) *
          (vecOn f P + vecOn (torusK sg lam (invDisorder lam) E V *ᵥ f) P) := by
  refine ⟨300000, by norm_num, fun sg lam s b W E hsg hlam hs hs1 hb hW l _ hl V χ P hχ hP f g =>
    ?_⟩
  have hs0 : 0 < s := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hH := torusK_isHermitian sg lam (invDisorder lam) E V
  set K := torusK sg lam (invDisorder lam) E V with hK
  set r := ⌈s / lam⌉₊ with hr
  have hr1 : s / lam ≤ r := Nat.le_ceil _
  have hr2 : (r : ℝ) < s / lam + 1 := Nat.ceil_lt_add_one (by positivity)
  have h20 : 20 ≤ s / lam := (le_div_iff₀ hlam).2 hs
  have hr20 : 20 ≤ r := by exact_mod_cast h20.trans hr1
  have hrlam : (r : ℝ) * lam ≤ 21 / 20 * s := by
    have h1 : (r : ℝ) * lam < (s / lam + 1) * lam := mul_lt_mul_of_pos_right hr2 hlam
    rw [add_mul, one_mul, div_mul_cancel₀ _ hlam.ne'] at h1
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = r / 4 := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by omega
  have har : 4 * a ≤ r := by omega
  have hra : r ≤ 5 * a := by omega
  have hal : 2 * a ≤ l := by omega
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have hinv : 1 / (a : ℝ) ≤ 5 / s * lam := by
    have h1 : s / lam ≤ 5 * a := hr1.trans (by exact_mod_cast hra)
    rw [div_le_iff₀ hlam] at h1
    rw [div_mul_eq_mul_div, div_le_div_iff₀ ha0 hs0]
    linarith
  have hpi : Real.pi / a ≤ 16 / s * lam := by
    have h1 : Real.pi * (1 / a) ≤ Real.pi * (5 / s * lam) :=
      mul_le_mul_of_nonneg_left hinv Real.pi_pos.le
    rw [mul_one_div] at h1
    refine h1.trans ?_
    have h2 : Real.pi * 5 ≤ 16 := by linarith [Real.pi_lt_d2]
    calc Real.pi * (5 / s * lam) = (Real.pi * 5) / s * lam := by ring
      _ ≤ 16 / s * lam := by gcongr
  obtain ⟨θ, h01, hsupp, hsq, hstep⟩ := torusHats (l := l) ha1 hal
  set T : Site l → ℂ := fun c =>
    ∑ x, ((θ c x ^ 2 : ℝ) : ℂ) * (star (g x) * (cutComm K χ *ᵥ f) x) with hT
  have hsum : ∑ x, star (g x) * (cutComm K χ *ᵥ f) x = ∑ c ∈ hatNodes l a, T c := by
    simp only [hT]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsq, Complex.ofReal_one, one_mul]
  have hzero : ∀ x y, K x y * ((χ y - χ x : ℝ) : ℂ) ≠ 0 → hopping l x y ≠ 0 ∧ χ x ≠ χ y := by
    intro x y h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    have h3 : χ x ≠ χ y := fun e => h2 (by rw [e, sub_self, Complex.ofReal_zero])
    have h4 : x ≠ y := fun e => h3 (by rw [e])
    refine ⟨fun h5 => h1 ?_, h3⟩
    rw [hK, cutoff_entry _ _ _ _ _ h4, h5, mul_zero, neg_zero]
  classical
  set A := (hatNodes l a).filter fun c =>
    ∃ x y, hopping l x y ≠ 0 ∧ χ x ≠ χ y ∧ θ c x ≠ 0 with hAdef
  have hred : ∑ c ∈ A, T c = ∑ c ∈ hatNodes l a, T c := by
    refine Finset.sum_filter_of_ne fun c _ hc => ?_
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hθ : θ c x ≠ 0 := fun e => hx (by
      rw [e, zero_pow two_ne_zero, Complex.ofReal_zero, zero_mul])
    have h1 : (cutComm K χ *ᵥ f) x ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hx)
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ y, cutComm K χ x y * f y ≠ 0 from h1)
    have h2 := hzero x y (left_ne_zero_of_mul hy)
    exact ⟨x, y, h2.1, h2.2, hθ⟩
  have hcell : ∀ c ∈ A, tball c (2 * a) ⊆ P ∧ ‖T c‖ ≤ 461 * (b / s) * W *
      ((vecOn g (tball c (2 * a)) + vecOn (K *ᵥ g) (tball c (2 * a))) *
        (vecOn f (tball c (2 * a)) + vecOn (K *ᵥ f) (tball c (2 * a)))) := by
    intro c hc
    obtain ⟨-, x0, y0, hxy0, hne, hθ0⟩ := Finset.mem_filter.1 hc
    obtain ⟨hQP, hQ⟩ := hP x0 y0 hxy0 hne
    have hx0 : torusDist x0 c < a := hsupp c x0 hθ0
    have hPQ : tball c (2 * a) ⊆ tball x0 r := by
      intro z hz
      have h1 : torusDist z c ≤ 2 * a := (Finset.mem_filter.1 hz).2
      have h2 := cutoff_dist_tri z c x0
      rw [cutoff_dist_comm c x0] at h2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    refine ⟨hPQ.trans hQP, ?_⟩
    -- the two cutoffs of the cell
    set α : Site l → ℝ := radCut c a a with hα
    set β : Site l → ℝ := fun x => θ c x ^ 2 with hβ
    have hαI : ∀ x, 0 ≤ α x ∧ α x ≤ 1 := fun x =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hαfar : ∀ x, α x ≠ 0 → torusDist x c < 2 * a := by
      intro x hx
      by_contra h
      have h0 : ((2 * a : ℕ) : ℝ) ≤ torusDist x c := by exact_mod_cast not_lt.1 h
      push_cast at h0
      have h1 : ((a : ℝ) + a - torusDist x c) / a ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) ha0.le
      exact hx (max_eq_left ((min_le_right _ _).trans h1))
    have hαnear : ∀ x, torusDist x c ≤ a → α x = 1 := by
      intro x hx
      have h0 : (torusDist x c : ℝ) ≤ a := by exact_mod_cast hx
      have h1 : 1 ≤ ((a : ℝ) + a - torusDist x c) / a := by
        rw [one_le_div ha0]
        linarith
      simp only [hα, radCut]
      rw [min_eq_left h1, max_eq_right zero_le_one]
    have hαstep : ∀ x y, hopping l x y ≠ 0 → |α x - α y| ≤ 5 / s * lam := fun x y hxy =>
      ((radCut_isCut (L := a) (w := a) (Λ := 1) ha1 (by rw [one_mul]) c a).1.2 x y hxy).trans hinv
    have hβI : ∀ x, 0 ≤ β x ∧ β x ≤ 1 := fun x =>
      ⟨sq_nonneg _, pow_le_one₀ (h01 c x).1 (h01 c x).2⟩
    have hβθ : ∀ x, β x ≠ 0 → torusDist x c < a := fun x hx =>
      hsupp c x fun e => hx (by simp only [hβ, e, zero_pow two_ne_zero])
    have hβfar : ∀ x, β x ≠ 0 → torusDist x c < 2 * a := fun x hx => by
      have := hβθ x hx
      omega
    have hβstep : ∀ x y, hopping l x y ≠ 0 → |β x - β y| ≤ 16 / s * lam := fun x y hxy =>
      ((hstep x y hxy).2 c).trans hpi
    have hsupport : ∀ z : Site l → ℝ, (∀ x, z x ≠ 0 → torusDist x c < 2 * a) →
        ∀ x, z x ≠ 0 → x ∈ tball c (2 * a) ∧ ∀ y, hopping l x y ≠ 0 → y ∈ tball c (2 * a) := by
      intro z hz x hx
      have h1 := hz x hx
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.le⟩, fun y hy => ?_⟩
      have h2 := cutoff_hop_dist hy
      have h3 := cutoff_dist_tri y x c
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    have hχc : ∀ x, torusDist x c ≤ 2 * a → |χ x - χ c| ≤ 21 / 20 * (b * s) := by
      intro x hx
      refine (cutoff_walk hχ hx).trans ?_
      have h1 : (4 : ℝ) * a ≤ r := by exact_mod_cast har
      have h2 : (4 : ℝ) * a * lam ≤ 21 / 20 * s :=
        (mul_le_mul_of_nonneg_right h1 hlam.le).trans hrlam
      have h3 := mul_le_mul_of_nonneg_left h2 hb
      push_cast
      linarith
    have hprod : ∀ (β : Site l → ℝ) (δ : ℝ), (∀ x, 0 ≤ β x ∧ β x ≤ 1) →
        (∀ x, β x ≠ 0 → torusDist x c < 2 * a) → 0 ≤ δ →
        (∀ x y, hopping l x y ≠ 0 → |β x - β y| ≤ δ * lam) →
        (∀ x, |(χ x - χ c) * β x| ≤ 21 / 20 * (b * s)) ∧
          (∀ x y, hopping l x y ≠ 0 → |(χ x - χ c) * β x - (χ y - χ c) * β y| ≤
            (b + 21 / 20 * (b * s) * δ) * lam) ∧
          ∀ x, (χ x - χ c) * β x ≠ 0 → torusDist x c < 2 * a := by
      intro β δ hβ01 hfar hδ hstepβ
      have hbs : 0 ≤ 21 / 20 * (b * s) := by positivity
      refine ⟨fun x => ?_, fun x y hxy => ?_, fun x hx => hfar x (right_ne_zero_of_mul hx)⟩
      · by_cases h : β x = 0
        · rw [h, mul_zero, abs_zero]
          exact hbs
        rw [abs_mul, abs_of_nonneg (hβ01 x).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hβ01 x).2).trans (hχc x (hfar x h).le)
      by_cases h : β x = 0 ∧ β y = 0
      · rw [h.1, h.2, mul_zero, mul_zero, sub_zero, abs_zero]
        exact mul_nonneg (add_nonneg hb (mul_nonneg hbs hδ)) hlam.le
      have hy : torusDist y c ≤ 2 * a := by
        rcases not_and_or.1 h with h | h
        · have h1 := hfar x h
          have h2 := cutoff_hop_dist hxy
          have h3 := cutoff_dist_tri y x c
          omega
        · exact (hfar y h).le
      have e : (χ x - χ c) * β x - (χ y - χ c) * β y =
          (χ x - χ y) * β x + (χ y - χ c) * (β x - β y) := by ring
      have h1 : |(χ x - χ y) * β x| ≤ b * lam := by
        rw [abs_mul, abs_of_nonneg (hβ01 x).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hβ01 x).2).trans (hχ x y hxy)
      have h2 : |(χ y - χ c) * (β x - β y)| ≤ 21 / 20 * (b * s) * (δ * lam) := by
        rw [abs_mul]
        exact mul_le_mul (hχc y hy) (hstepβ x y hxy) (abs_nonneg _) hbs
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      ring
    obtain ⟨m2, q2, f2⟩ := hprod β (16 / s) hβI hβfar (by positivity) hβstep
    obtain ⟨m4, q4, f4⟩ := hprod α (5 / s) hαI hαfar (by positivity) hαstep
    have q2' : ∀ x y, hopping l x y ≠ 0 →
        |(χ x - χ c) * β x - (χ y - χ c) * β y| ≤ 18 * b * lam := by
      intro x y hxy
      refine (q2 x y hxy).trans (mul_le_mul_of_nonneg_right ?_ hlam.le)
      have e : 21 / 20 * (b * s) * (16 / s) = 84 / 5 * b := by
        field_simp
        ring
      rw [e]
      linarith
    have q4' : ∀ x y, hopping l x y ≠ 0 →
        |(χ x - χ c) * α x - (χ y - χ c) * α y| ≤ 7 * b * lam := by
      intro x y hxy
      refine (q4 x y hxy).trans (mul_le_mul_of_nonneg_right ?_ hlam.le)
      have e : 21 / 20 * (b * s) * (5 / s) = 21 / 4 * b := by
        field_simp
        ring
      rw [e]
      linarith
    -- the sizes of the four cut vectors
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
    have hsW : (1 + W) * s ^ 2 ≤ 2 * W :=
      (mul_le_of_le_one_right (by linarith) hs2).trans (by linarith)
    have hrootsq : ∀ n : ℝ, (n * √W) ^ 2 = n ^ 2 * W := fun n => by
      rw [mul_pow, Real.sq_sqrt hW0]
    have hMs : ∀ n q : ℝ, 2 * W + 2 * q ^ 2 ≤ n ^ 2 * W →
        (1 : ℝ) ^ 2 * (1 + W) + 2 * (q / s) ^ 2 ≤ (n * √W / s) ^ 2 := by
      intro n q h
      rw [div_pow (n * √W), hrootsq, div_pow, le_div_iff₀ (by positivity)]
      have e : (1 ^ 2 * (1 + W) + 2 * (q ^ 2 / s ^ 2)) * s ^ 2 =
          (1 + W) * s ^ 2 + 2 * q ^ 2 := by
        field_simp
      rw [e]
      linarith
    have hMb : ∀ n q : ℝ, 441 / 200 * W + 2 * q ^ 2 ≤ n ^ 2 * W →
        (21 / 20 * (b * s)) ^ 2 * (1 + W) + 2 * (q * b) ^ 2 ≤ (n * b * √W) ^ 2 := by
      intro n q h
      have e1 : (21 / 20 * (b * s)) ^ 2 * (1 + W) = 441 / 400 * b ^ 2 * ((1 + W) * s ^ 2) := by
        ring
      have e2 : (n * b * √W) ^ 2 = b ^ 2 * (n ^ 2 * W) := by
        rw [mul_pow, Real.sq_sqrt hW0]
        ring
      rw [e1, e2]
      have h1 := mul_le_mul_of_nonneg_left hsW (show 0 ≤ 441 / 400 * b ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg b)
      linarith
    have M1 : (1 : ℝ) ^ 2 * (1 + W) + 2 * (16 / s) ^ 2 ≤ (23 * √W / s) ^ 2 :=
      hMs 23 16 (by linarith)
    have M3 : (1 : ℝ) ^ 2 * (1 + W) + 2 * (5 / s) ^ 2 ≤ (8 * √W / s) ^ 2 :=
      hMs 8 5 (by linarith)
    have M2 : (21 / 20 * (b * s)) ^ 2 * (1 + W) + 2 * (18 * b) ^ 2 ≤ (26 * b * √W) ^ 2 :=
      hMb 26 18 (by linarith)
    have M4 : (21 / 20 * (b * s)) ^ 2 * (1 + W) + 2 * (7 * b) ^ 2 ≤ (11 * b * √W) ^ 2 :=
      hMb 11 7 (by linarith)
    have hβ1 : ∀ x, |β x| ≤ 1 := fun x => by
      rw [abs_of_nonneg (hβI x).1]
      exact (hβI x).2
    have hα1 : ∀ x, |α x| ≤ 1 := fun x => by
      rw [abs_of_nonneg (hαI x).1]
      exact (hαI x).2
    have E1 := cutoff_energy (E := E) hsg hlam V hβ1 hβstep (hsupport β hβfar) g hW0
      (by positivity : 0 ≤ 23 * √W / s) M1
    have E3 := cutoff_energy (E := E) hsg hlam V hα1 hαstep (hsupport α hαfar) f hW0
      (by positivity : 0 ≤ 8 * √W / s) M3
    have E2 := cutoff_energy (E := E) hsg hlam V m2 q2' (hsupport _ f2) g hW0
      (by positivity : 0 ≤ 26 * b * √W) M2
    have E4 := cutoff_energy (E := E) hsg hlam V m4 q4' (hsupport _ f4) f hW0
      (by positivity : 0 ≤ 11 * b * √W) M4
    rw [← hK] at E1 E2 E3 E4
    -- form Cauchy-Schwarz on the patch of the edge
    have hB : (K + (W : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian := by
      refine hH.add ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    have hpos : ∀ w : Site l → ℂ, (∀ x ∉ tball x0 r, w x = 0) →
        0 ≤ (star w ⬝ᵥ (K + (W : ℂ) • 1) *ᵥ w).re := by
      intro w hw
      rw [cutoff_pair_self]
      have := hQ w hw
      linarith
    have hvan : ∀ (z : Site l → ℝ) (h : Site l → ℂ), (∀ x, z x ≠ 0 → torusDist x c < 2 * a) →
        ∀ x ∉ tball x0 r, (z x : ℂ) * h x = 0 := by
      intro z h hz x hx
      have h0 : z x = 0 := by
        by_contra hne
        exact hx (hPQ (hsupport z hz x hne).1)
      rw [h0, Complex.ofReal_zero, zero_mul]
    have C1 := cutoff_form_cs hB hpos (hvan β g hβfar) (hvan _ f f4)
    have C2 := cutoff_form_cs hB hpos (hvan _ g f2) (hvan α f hαfar)
    have hid : ∀ x y, (β x : ℂ) * (K x y * ((χ y - χ x : ℝ) : ℂ)) * (1 - (α y : ℂ)) = 0 := by
      intro x y
      by_cases h1 : β x = 0
      · rw [h1, Complex.ofReal_zero, zero_mul, zero_mul]
      by_cases h2 : K x y * ((χ y - χ x : ℝ) : ℂ) = 0
      · rw [h2, mul_zero, zero_mul]
      have h3 := cutoff_hop_dist (hzero x y h2).1
      have h4 := hβθ x h1
      have h5 := cutoff_dist_tri y x c
      rw [hαnear y (by omega), Complex.ofReal_one, sub_self, mul_zero]
    have hTc : T c = _ := cutoff_identity K W χ α β (χ c) f g hid
    rw [hTc]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (C1.trans (mul_le_mul E1 E4 (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans E1)))
      (C2.trans (mul_le_mul E2 E3 (Real.sqrt_nonneg _)
        ((Real.sqrt_nonneg _).trans E2)))).trans_eq ?_
    have hrr : √W * √W = W := Real.mul_self_sqrt hW0
    linear_combination (norm := ring_nf)
      (461 * (b / s) * (vecOn g (tball c (2 * a)) + vecOn (K *ᵥ g) (tball c (2 * a))) *
        (vecOn f (tball c (2 * a)) + vecOn (K *ᵥ f) (tball c (2 * a)))) * hrr
  have hov : ∀ h : Site l → ℂ,
      ∑ c ∈ A, (vecOn h (tball c (2 * a)) + vecOn (K *ᵥ h) (tball c (2 * a))) ^ 2 ≤
        616 * (vecOn h P + vecOn (K *ᵥ h) P) ^ 2 := fun h =>
    cutoff_overlap ha1 hal (Finset.filter_subset _ _) (fun c hc => (hcell c hc).1) h (K *ᵥ h)
  have h0 : ∀ (u : Site l → ℂ) (Q : Finset (Site l)), 0 ≤ vecOn u Q :=
    fun _ _ => Real.sqrt_nonneg _
  have hroot : ∀ h : Site l → ℂ,
      √(∑ c ∈ A, (vecOn h (tball c (2 * a)) + vecOn (K *ᵥ h) (tball c (2 * a))) ^ 2) ≤
        √616 * (vecOn h P + vecOn (K *ᵥ h) P) := by
    intro h
    refine (Real.sqrt_le_sqrt (hov h)).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (add_nonneg (h0 _ _) (h0 _ _))]
  have hcs : ∑ c ∈ A, (vecOn g (tball c (2 * a)) + vecOn (K *ᵥ g) (tball c (2 * a))) *
        (vecOn f (tball c (2 * a)) + vecOn (K *ᵥ f) (tball c (2 * a))) ≤
      616 * ((vecOn g P + vecOn (K *ᵥ g) P) * (vecOn f P + vecOn (K *ᵥ f) P)) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    refine (mul_le_mul (hroot g) (hroot f) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (h0 _ _) (h0 _ _)))).trans_eq ?_
    have h616 : √(616 : ℝ) * √616 = 616 := Real.mul_self_sqrt (by norm_num)
    linear_combination
      ((vecOn g P + vecOn (K *ᵥ g) P) * (vecOn f P + vecOn (K *ᵥ f) P)) * h616
  rw [hsum, ← hred]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c hc => (hcell c hc).2).trans ?_)
  rw [← Finset.mul_sum]
  have hbsW : 0 ≤ b / s * W := mul_nonneg (div_nonneg hb hs0.le) hW0
  have hNN : 0 ≤ (vecOn g P + vecOn (K *ᵥ g) P) * (vecOn f P + vecOn (K *ᵥ f) P) :=
    mul_nonneg (add_nonneg (h0 _ _) (h0 _ _)) (add_nonneg (h0 _ _) (h0 _ _))
  refine (mul_le_mul_of_nonneg_left hcs ?_).trans ?_
  · rw [mul_assoc]
    exact mul_nonneg (by norm_num) hbsW
  · have h1 := mul_nonneg hbsW hNN
    linear_combination 16024 * h1

/-- **(68.4) [disp:lower:3] with a boundary correction.** `S` is any matrix that has the rows of `K`
on `P` and differs from `K` by a matrix that commutes with the cutoff, for instance a Schur
complement whose correction lives where the cutoff vanishes. -/
theorem cutoff_comm_corrected : ∃ C : ℝ, 0 < C ∧ ∀ sg lam s b W E : ℝ, IsEdgeSign sg → 0 < lam →
    20 * lam ≤ s → s ≤ 1 → 0 ≤ b → 1 ≤ W → ∀ (l : ℕ) [NeZero l], 4 * ⌈s / lam⌉₊ + 2 ≤ l →
    ∀ (V χ : Site l → ℝ) (P : Finset (Site l)) (S : Matrix (Site l) (Site l) ℂ),
    (∀ x y, hopping l x y ≠ 0 → |χ x - χ y| ≤ b * lam) →
    (∀ x y, hopping l x y ≠ 0 → χ x ≠ χ y → tball x ⌈s / lam⌉₊ ⊆ P ∧
      FormGE (torusK sg lam (invDisorder lam) E V) W (tball x ⌈s / lam⌉₊)) →
    (∀ x ∈ P, ∀ y, S x y = torusK sg lam (invDisorder lam) E V x y) →
    (∀ x y, S x y ≠ torusK sg lam (invDisorder lam) E V x y → χ x = χ y) →
    ∀ f g : Site l → ℂ, ‖∑ x, star (g x) * (cutComm S χ *ᵥ f) x‖ ≤
      C * (b / s) * W * (vecOn g P + vecOn (S *ᵥ g) P) * (vecOn f P + vecOn (S *ᵥ f) P) := by
  obtain ⟨C, hC, h⟩ := cutoff_comm_le
  refine ⟨C, hC, fun sg lam s b W E hsg hlam hs hs' hb hW l _ hl V χ P S hχ hP hS hS' f g => ?_⟩
  have h1 : cutComm S χ = cutComm (torusK sg lam (invDisorder lam) E V) χ := by
    ext x y
    simp only [cutComm, of_apply]
    by_cases hxy : S x y = torusK sg lam (invDisorder lam) E V x y
    · rw [hxy]
    · rw [hS' x y hxy]; simp
  have h2 : ∀ w : Site l → ℂ,
      vecOn (S *ᵥ w) P = vecOn (torusK sg lam (invDisorder lam) E V *ᵥ w) P := by
    intro w
    unfold vecOn
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    have : (S *ᵥ w) x = (torusK sg lam (invDisorder lam) E V *ᵥ w) x :=
      Finset.sum_congr rfl fun y _ => congrArg (· * w y) (hS x hx y)
    rw [this]
  rw [h1, h2, h2]
  exact h sg lam s b W E hsg hlam hs hs' hb hW l hl V χ P hχ hP f g

end AndersonEdge
