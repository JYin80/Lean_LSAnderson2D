module

public import AndersonEdge.Lift.Trial

/-!
# The gap on the physical grid

§23.3 [sub:warm-lift-3], exact physical root: the lift `JQ'Jᵗ` with `J = P[N_a^{−1/2}]`, and
(23.14) [eq:G53] from the entrywise comparison and the decay.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace AndersonEdge

/-- The matrix `JA'Jᵗ` of (23.14) [eq:G53], `J_{xa} = P_{xa}/√N_a`. -/
def liftJ {l l' : ℕ} [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l')
    (A : Matrix (Site l') (Site l') ℂ) : Matrix (Site l) (Site l) ℂ :=
  Matrix.of fun x y => A (fibreSite a₀ x) (fibreSite a₀ y) /
    ((Real.sqrt (fibreCard a₀ (fibreSite a₀ x)) *
      Real.sqrt (fibreCard a₀ (fibreSite a₀ y)) : ℝ) : ℂ)

/-- `J` is an isometry, so `‖JA'Jᵗ‖ ≤ ‖A'‖`, for (23.14) [eq:G53]. -/
theorem liftJ_norm {l l' : ℕ} [NeZero l] [NeZero l'] {a₀ : ZMod l → ZMod l'}
    (ha : Function.Surjective a₀) {A : Matrix (Site l') (Site l') ℂ} {t : ℝ} (hA : OpNormLe A t) :
    OpNormLe (liftJ a₀ A) t := by
  intro v
  have hN : ∀ b, (0 : ℝ) < fibreCard a₀ b := fun b => by
    obtain ⟨s, hs⟩ := ha b.1
    obtain ⟨s', hs'⟩ := ha b.2
    have h : (s, s') ∈ Finset.univ.filter fun x => fibreSite a₀ x = b :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.ext hs hs'⟩
    exact_mod_cast Finset.card_pos.2 ⟨_, h⟩
  obtain ⟨w, hw⟩ : ∃ w : Site l' → ℂ, w = fun b =>
      ∑ y with fibreSite a₀ y = b, v y / (Real.sqrt (fibreCard a₀ b) : ℂ) := ⟨_, rfl⟩
  have e1 : ∀ x, (liftJ a₀ A *ᵥ v) x =
      (A *ᵥ w) (fibreSite a₀ x) / (Real.sqrt (fibreCard a₀ (fibreSite a₀ x)) : ℂ) := fun x => by
    simp only [Matrix.mulVec, dotProduct, liftJ, Matrix.of_apply]
    rw [← Finset.sum_fiberwise Finset.univ (fibreSite a₀), Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hw]
    dsimp only
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.1 hy).2]
    push_cast
    ring
  have e2 : ∑ x, ‖(liftJ a₀ A *ᵥ v) x‖ ^ 2 = ∑ b, ‖(A *ᵥ w) b‖ ^ 2 := by
    rw [← Finset.sum_fiberwise Finset.univ (fibreSite a₀)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h : ∀ x ∈ Finset.univ.filter (fun x => fibreSite a₀ x = b),
        ‖(liftJ a₀ A *ᵥ v) x‖ ^ 2 = ‖(A *ᵥ w) b‖ ^ 2 / fibreCard a₀ b := fun x hx => by
      rw [e1, (Finset.mem_filter.1 hx).2, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hN b).le]
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (hN b).ne'
  have e3 : ∑ b, ‖w b‖ ^ 2 ≤ ∑ x, ‖v x‖ ^ 2 := by
    rw [← Finset.sum_fiberwise Finset.univ (fibreSite a₀) fun x => ‖v x‖ ^ 2]
    refine Finset.sum_le_sum fun b _ => ?_
    have h1 : ‖w b‖ ≤ ∑ y with fibreSite a₀ y = b, ‖v y‖ / Real.sqrt (fibreCard a₀ b) := by
      rw [hw]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (sq_sum_le_card_mul_sum_sq.trans_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [div_pow, Real.sq_sqrt (hN b).le]
    exact mul_div_cancel₀ _ (hN b).ne'
  rw [e2]
  exact (hA w).trans (mul_le_mul_of_nonneg_left e3 (sq_nonneg _))

/-! ### Sums over the torus -/

section Sums

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private lemma gap_dist_comm (x y : Site l) : torusDist x y = torusDist y x :=
  congrArg₂ max (min_comm _ _) (min_comm _ _)

/-- At most `2n + 1` points of a circle are within distance `n` of a point. -/
private lemma gap_arc_card (a : ZMod l) (n : ℕ) :
    (Finset.univ.filter fun b => cyclicDist a b ≤ n).card ≤ 2 * n + 1 := by
  have h : (Finset.univ.filter fun b => cyclicDist a b ≤ n) ⊆
      (Finset.range (2 * n + 1)).image fun i : ℕ => a - (n : ZMod l) + (i : ZMod l) := by
    intro b hb
    have hd : (a - b).val ≤ n ∨ (b - a).val ≤ n := min_le_iff.1 (Finset.mem_filter.1 hb).2
    rw [Finset.mem_image]
    rcases hd with hd | hd
    · refine ⟨n - (a - b).val, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.cast_sub hd, ZMod.natCast_zmod_val]
      ring
    · refine ⟨n + (b - a).val, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans_eq (Finset.card_range _))

/-- A strip `hd ≤ ρ` about a site has area at most `(2ρ + h)²`, on every torus. -/
private lemma gap_strip_sum {h ρ σ : ℝ} (hh : 0 < h) (hρ : 0 ≤ ρ) (hσ : 2 * ρ + h ≤ σ)
    (x : Site l) : h ^ 2 * ∑ y, (if h * torusDist x y ≤ ρ then (1 : ℝ) else 0) ≤ σ ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊ρ / h⌋₊ := ⟨_, rfl⟩
  have hnρ : h * n ≤ ρ := by
    have := hn ▸ Nat.floor_le (div_nonneg hρ hh.le)
    rwa [le_div_iff₀ hh, mul_comm] at this
  have hsub : (Finset.univ.filter fun y => h * torusDist x y ≤ ρ) ⊆
      (Finset.univ.filter fun b => cyclicDist x.1 b ≤ n) ×ˢ
        (Finset.univ.filter fun b => cyclicDist x.2 b ≤ n) := by
    intro y hy
    have hd : torusDist x y ≤ n := by
      rw [hn]
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hh, mul_comm]
      exact (Finset.mem_filter.1 hy).2
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (le_max_left _ _).trans hd⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (le_max_right _ _).trans hd⟩⟩
  have hcard : (Finset.univ.filter fun y => h * torusDist x y ≤ ρ).card ≤
      (2 * n + 1) * (2 * n + 1) :=
    (Finset.card_le_card hsub).trans ((Finset.card_product _ _).trans_le
      (Nat.mul_le_mul (gap_arc_card _ _) (gap_arc_card _ _)))
  rw [Finset.sum_boole]
  have hcast : ((Finset.univ.filter fun y => h * torusDist x y ≤ ρ).card : ℝ) ≤
      (2 * n + 1) * (2 * n + 1) := by exact_mod_cast hcard
  have hside : h * (2 * n + 1) ≤ σ := by linarith
  calc _ ≤ h ^ 2 * ((2 * n + 1) * (2 * n + 1)) := mul_le_mul_of_nonneg_left hcast (sq_nonneg _)
    _ = (h * (2 * n + 1)) ^ 2 := by ring
    _ ≤ σ ^ 2 := pow_le_pow_left₀ (by positivity) hside 2

/-- The sum of `e^{−ad}` over a circle is at most `2(1 + 1/a)`. -/
private lemma gap_exp_circle {a : ℝ} (ha : 0 < a) (x : ZMod l) :
    ∑ t : ZMod l, Real.exp (-(a * cyclicDist x t)) ≤ 2 * (1 + 1 / a) := by
  have hq : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hinv : (1 - Real.exp (-a))⁻¹ ≤ 1 + 1 / a := by
    have h1 : Real.exp (-a) ≤ (a + 1)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) (Real.add_one_le_exp a)
    have h2 : a / (a + 1) ≤ 1 - Real.exp (-a) := by
      have e : a / (a + 1) = 1 - (a + 1)⁻¹ := by field_simp; ring
      linarith
    refine (inv_anti₀ (by positivity) h2).trans_eq ?_
    rw [inv_div]
    field_simp
  have half : ∑ t : ZMod l, Real.exp (-a) ^ t.val ≤ 1 + 1 / a := by
    rw [← Finset.sum_image (f := fun k => Real.exp (-a) ^ k) (g := (ZMod.val : ZMod l → ℕ))
      fun s _ t _ h => ZMod.val_injective l h]
    exact (sum_le_hasSum _ (fun k _ => pow_nonneg (Real.exp_pos _).le k)
      (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq)).trans hinv
  have split : ∀ t : ZMod l, Real.exp (-(a * cyclicDist x t)) ≤
      Real.exp (-a) ^ (x - t).val + Real.exp (-a) ^ (t - x).val := fun t => by
    have e : ∀ k : ℕ, Real.exp (-a) ^ k = Real.exp (-(a * k)) := fun k => by
      rw [← Real.exp_natCast_mul]
      exact congrArg Real.exp (by ring)
    rw [e, e]
    unfold cyclicDist
    rcases min_choice (x - t).val (t - x).val with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun t _ => split t).trans ?_
  rw [Finset.sum_add_distrib]
  have h1 : ∑ t : ZMod l, Real.exp (-a) ^ (x - t).val = ∑ t : ZMod l, Real.exp (-a) ^ t.val :=
    (Equiv.subLeft x).sum_comp fun t : ZMod l => Real.exp (-a) ^ t.val
  have h2 : ∑ t : ZMod l, Real.exp (-a) ^ (t - x).val = ∑ t : ZMod l, Real.exp (-a) ^ t.val :=
    (Equiv.subRight x).sum_comp fun t : ZMod l => Real.exp (-a) ^ t.val
  rw [h1, h2]
  linarith

/-- The decay of (23.5) [eq:G44] of rate `A⁻¹` has area at most `36A²`, on every torus. -/
private lemma gap_decay_sum {h A : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hA : 1 ≤ A) (x : Site l) :
    h ^ 2 * ∑ y, Real.exp (-(A⁻¹ * (h * torusDist x y))) ≤ 36 * A ^ 2 := by
  have hA0 : 0 < A := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = A⁻¹ * h / 2 := ⟨_, rfl⟩
  have θ0 : 0 < θ := hθ ▸ half_pos (mul_pos (inv_pos.2 hA0) hh)
  have split : ∀ y : Site l, Real.exp (-(A⁻¹ * (h * torusDist x y))) ≤
      Real.exp (-(θ * cyclicDist x.1 y.1)) * Real.exp (-(θ * cyclicDist x.2 y.2)) := fun y => by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 : (cyclicDist x.1 y.1 : ℝ) ≤ torusDist x y := Nat.cast_le.2 (le_max_left _ _)
    have h3 : (cyclicDist x.2 y.2 : ℝ) ≤ torusDist x y := Nat.cast_le.2 (le_max_right _ _)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) θ0.le
    have e : θ * (torusDist x y + torusDist x y) = A⁻¹ * (h * torusDist x y) := by
      rw [hθ]; ring
    linarith
  have total : ∑ y, Real.exp (-(A⁻¹ * (h * torusDist x y))) ≤ (2 * (1 + 1 / θ)) ^ 2 := by
    refine (Finset.sum_le_sum fun y _ => split y).trans ?_
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [sq, ← Finset.sum_mul_sum]
    exact mul_le_mul (gap_exp_circle θ0 _) (gap_exp_circle θ0 _)
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
  have hfac : h * (2 * (1 + 1 / θ)) ≤ 6 * A := by
    have e : h * (2 * (1 + 1 / θ)) = 2 * h + 4 * A := by
      rw [hθ]; field_simp; ring
    linarith
  calc _ ≤ h ^ 2 * (2 * (1 + 1 / θ)) ^ 2 := mul_le_mul_of_nonneg_left total (sq_nonneg _)
    _ = (h * (2 * (1 + 1 / θ))) ^ 2 := by ring
    _ ≤ (6 * A) ^ 2 := pow_le_pow_left₀ (by positivity) hfac 2
    _ = _ := by ring

end Sums

/-! ### The entries of the difference -/

/-- `β_w = h²u^{−61}`. -/
private lemma gap_beta {u : ℝ} (hu : 0 < u) (h : ℝ) : warmBeta u h = h ^ 2 * u ^ (-61 : ℝ) := by
  rw [warmBeta, Real.rpow_def_of_pos hu,
    show Real.log u * (-61) = -Real.log u + -(60 * Real.log u) by ring, Real.exp_add,
    Real.exp_neg (Real.log u), Real.exp_log hu]
  ring

/-- `N_a = (h'/h)²(1 + O(η))`: the ratio `(h')²/(h²√(N_aN_b))` is `1` up to `2η`. -/
private lemma gap_ratio {h h' η n₁ n₂ : ℝ} (hh : 0 < h) (hh' : 0 < h') (hη : η ≤ 1 / 2)
    (h1 : |h ^ 2 * n₁ - h' ^ 2| ≤ η * h' ^ 2) (h2 : |h ^ 2 * n₂ - h' ^ 2| ≤ η * h' ^ 2) :
    |h' ^ 2 / (h ^ 2 * (Real.sqrt n₁ * Real.sqrt n₂)) - 1| ≤ 2 * η := by
  have h'2 : 0 < h' ^ 2 := by positivity
  have η0 : 0 ≤ η := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h1) h'2
  have lo : 0 < (1 - η) * h' ^ 2 := mul_pos (by linarith) h'2
  have hi : 0 ≤ (1 + η) * h' ^ 2 := by positivity
  have root : ∀ n : ℝ, |h ^ 2 * n - h' ^ 2| ≤ η * h' ^ 2 →
      Real.sqrt ((1 - η) * h' ^ 2) ≤ h * Real.sqrt n ∧
        h * Real.sqrt n ≤ Real.sqrt ((1 + η) * h' ^ 2) := fun n hn => by
    have e : Real.sqrt (h ^ 2 * n) = h * Real.sqrt n := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh.le]
    rw [← e]
    have h3 := abs_le.1 hn
    exact ⟨Real.sqrt_le_sqrt (by linarith [h3.1]), Real.sqrt_le_sqrt (by linarith [h3.2])⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = h ^ 2 * (Real.sqrt n₁ * Real.sqrt n₂) := ⟨_, rfl⟩
  have eQ : Q = (h * Real.sqrt n₁) * (h * Real.sqrt n₂) := by rw [hQ]; ring
  have Qlo : (1 - η) * h' ^ 2 ≤ Q := by
    rw [eQ, ← Real.mul_self_sqrt lo.le]
    exact mul_le_mul (root n₁ h1).1 (root n₂ h2).1 (Real.sqrt_nonneg _)
      (mul_nonneg hh.le (Real.sqrt_nonneg _))
  have Qhi : Q ≤ (1 + η) * h' ^ 2 := by
    rw [eQ, ← Real.mul_self_sqrt hi]
    exact mul_le_mul (root n₁ h1).2 (root n₂ h2).2 (mul_nonneg hh.le (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have Q0 : 0 < Q := lo.trans_le Qlo
  rw [← hQ, div_sub_one Q0.ne', abs_div, abs_of_pos Q0, div_le_iff₀ Q0]
  have h3 : |h' ^ 2 - Q| ≤ η * h' ^ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : η * h' ^ 2 ≤ 2 * η * ((1 - η) * h' ^ 2) := by
    have : 0 ≤ η * h' ^ 2 * (1 - 2 * η) := mul_nonneg (mul_nonneg η0 h'2.le) (by linarith)
    linarith
  exact h3.trans (h4.trans (mul_le_mul_of_nonneg_left Qlo (by linarith)))

/-- In the strip: two bounded entries. -/
private lemma gap_near {g g' : ℂ} {A ρ : ℝ} (hg : ‖g‖ ≤ A) (hg' : ‖g'‖ ≤ A) (hρ : |ρ - 1| ≤ 1) :
    ‖g ^ 2 - (ρ : ℂ) * g' ^ 2‖ ≤ 3 * A ^ 2 := by
  have h1 : ‖(ρ : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := abs_le.1 hρ
    exact ⟨by linarith, by linarith⟩
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_pow]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
  have h3 := mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hg' 2) (sq_nonneg _) zero_le_two
  linarith

/-- Outside the strip: the small difference times a decaying entry, and the fiber counts. -/
private lemma gap_far {g g' : ℂ} {A E ε τ ρ : ℝ} (hg : ‖g‖ ≤ A * E) (hg' : ‖g'‖ ≤ 2 * A * E)
    (hg'1 : ‖g'‖ ≤ A) (hd : ‖g - g'‖ ≤ ε) (hρ : |ρ - 1| ≤ τ) :
    ‖g ^ 2 - (ρ : ℂ) * g' ^ 2‖ ≤ (3 * A * ε + 2 * τ * A ^ 2) * E := by
  have e : g ^ 2 - (ρ : ℂ) * g' ^ 2 = (g - g') * (g + g') + ((1 - ρ : ℝ) : ℂ) * (g' * g') := by
    push_cast
    ring
  have h1 : ‖g + g'‖ ≤ 3 * A * E := (norm_add_le _ _).trans (by linarith)
  have h2 : ‖((1 - ρ : ℝ) : ℂ)‖ ≤ τ := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have A0 : 0 ≤ A := (norm_nonneg _).trans hg'1
  have h3 : ‖g' * g'‖ ≤ A * (2 * A * E) := by
    rw [norm_mul]
    exact mul_le_mul hg'1 hg' (norm_nonneg _) A0
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul _ (g' * g')]
  have h4 := mul_le_mul hd h1 (norm_nonneg _) ((norm_nonneg _).trans hd)
  have h5 := mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans h2)
  linarith

/-- The Schur sums behind (23.14) [eq:G53]: for two kernels with the decay (23.5) [eq:G44] of
parameter `C₀log u` that are close in the sense of (23.4) [eq:G43] at the accuracy `D₄`, the
matrices `Q = βG²` and `JQ'Jᵗ` differ by at most `u^{−D₅}` in operator norm. -/
theorem gap_schur (c : LiftPar) (hc : c.Ok) (C₀ D₅ : ℝ) (hC₀ : 0 < C₀) (hD₅ : 0 < D₅) :
    ∃ D₄ : ℝ, 0 < D₄ ∧ LiftFor c fun _ l l' _ _ P =>
      ∀ (G : Matrix (Site l) (Site l) ℂ) (G' : Matrix (Site l') (Site l') ℂ),
        ExpKernel P.h (C₀ * Real.log P.u) G → ExpKernel P.h' (C₀ * Real.log P.u) G' →
        EntryClose P.h P.δ (P.u ^ (-D₄)) P.c P.a₀ G G' →
          OpNormLe (analyticQ G (warmBeta P.u P.h) -
            liftJ P.a₀ (analyticQ G' (warmBeta P.u P.h'))) (P.u ^ (-D₅)) := by
  refine ⟨3 * C₀ + D₅ + 1, by linarith, 0, max 8 (4 * (2 * C₀ + D₅ + 1)), fun b hb =>
    ⟨max b (4 * C₀ + D₅ + 1), fun B hB _ => ⟨16, fun l l' _ _ P hu hP G G' hG hG' hE => ?_⟩⟩⟩
  have hb8 : 8 ≤ b := (le_max_left _ _).trans hb
  have hbC : 4 * (2 * C₀ + D₅ + 1) ≤ b := (le_max_right _ _).trans hb
  have hBb : b ≤ B := (le_max_left _ _).trans hB
  have hBC : 4 * C₀ + D₅ + 1 ≤ B := (le_max_right _ _).trans hB
  have u1 : 1 ≤ P.u := by linarith
  have u0 : 0 < P.u := by linarith
  have pow0 : ∀ s : ℝ, 0 ≤ P.u ^ s := fun s => Real.rpow_nonneg u0.le s
  -- the grids
  have hg := hP.grid
  obtain ⟨hh, hhh', hh'1⟩ := hg.map.mesh
  have hh' : 0 < P.h' := hh.trans_le hhh'
  have hh1 : P.h ≤ 1 := hhh'.trans hh'1
  have hη : P.η ≤ 1 / 2 := by
    have h1 : P.u ^ (-B) ≤ P.u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le u1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : P.u⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hu
    linarith [hg.tol]
  -- the powers
  obtain ⟨A, hA⟩ : ∃ A, A = P.u ^ C₀ := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = P.u ^ (-(b / 8)) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = P.u ^ (-(3 * C₀ + D₅ + 1)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = P.u ^ (-B) := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = P.u ^ (-61 : ℝ) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = P.u ^ (-D₅ - 62) := ⟨_, rfl⟩
  have A1 : 1 ≤ A := hA ▸ Real.one_le_rpow u1 hC₀.le
  have A0 : 0 < A := by linarith
  have σ0 : 0 ≤ σ := hσ ▸ pow0 _
  have ε0 : 0 ≤ ε := hε ▸ pow0 _
  have v0 : 0 ≤ v := hv ▸ pow0 _
  have ν0 : 0 ≤ ν := hν ▸ pow0 _
  have X0 : 0 ≤ X := hX ▸ pow0 _
  -- the strip
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 10 * P.δ ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have δ0 : 0 ≤ P.δ := le_trans (div_nonneg (pow0 _) two_pos.le) hg.square.1
  have ρ0 : 0 ≤ ρ := hρ ▸ mul_nonneg (by norm_num) (Real.rpow_nonneg δ0 _)
  have hstrip : 2 * ρ + P.h ≤ 24 * σ := by
    have h1 : P.δ ^ (1 / 8 : ℝ) ≤ 1.1 * σ := by
      have e : σ ^ 8 = P.u ^ (-b) := by
        rw [hσ, ← Real.rpow_mul_natCast u0.le]
        exact congrArg (fun s : ℝ => P.u ^ s) (by push_cast; ring)
      have h2 : P.δ ≤ (1.1 * σ) ^ 8 := by
        refine hg.square.2.trans ?_
        rw [mul_pow, e]
        exact mul_le_mul_of_nonneg_right (by norm_num) (pow0 _)
      refine (Real.rpow_le_rpow δ0 h2 (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : P.h ≤ 2 * σ := by
      refine (hhh'.trans hg.mesh).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
      rw [hσ]
      exact Real.rpow_le_rpow_of_exponent_le u1 (by linarith)
    rw [hρ]
    linarith
  -- the kernels
  have eA : Real.exp (C₀ * Real.log P.u) = A := by
    rw [hA, Real.rpow_def_of_pos u0, mul_comm]
  have eA' : Real.exp (-(C₀ * Real.log P.u)) = A⁻¹ := by rw [Real.exp_neg, eA]
  obtain ⟨E, hEd⟩ : ∃ E : Site l → Site l → ℝ,
    E = fun x y => Real.exp (-(A⁻¹ * (P.h * torusDist x y))) := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Site l → Site l → ℝ,
    χ = fun x y => if P.h * torusDist x y ≤ ρ then 1 else 0 := ⟨_, rfl⟩
  have E0 : ∀ x y, 0 ≤ E x y := fun x y => by rw [hEd]; exact (Real.exp_pos _).le
  have E1 : ∀ x y, E x y ≤ 1 := fun x y => by
    rw [hEd]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (inv_pos.2 A0).le
      (mul_nonneg hh.le (Nat.cast_nonneg _))))
  have χ0 : ∀ x y, 0 ≤ χ x y := fun x y => by
    rw [hχ]
    dsimp only
    split_ifs <;> norm_num
  have gG : ∀ x y, ‖G x y‖ ≤ A * E x y := fun x y => by
    have := hG x y
    rw [eA, eA'] at this
    rwa [hEd]
  have gG' : ∀ a a', ‖G' a a'‖ ≤ A * Real.exp (-(A⁻¹ * (P.h' * torusDist a a'))) := fun a a' => by
    have := hG' a a'
    rwa [eA, eA'] at this
  have gG'1 : ∀ a a', ‖G' a a'‖ ≤ A := fun a a' => (gG' a a').trans
    (mul_le_of_le_one_right A0.le (Real.exp_le_one_iff.2 (neg_nonpos.2
      (mul_nonneg (inv_pos.2 A0).le (mul_nonneg hh'.le (Nat.cast_nonneg _))))))
  have gG'2 : ∀ x y, ‖G' (fibreSite P.a₀ x) (fibreSite P.a₀ y)‖ ≤ 2 * A * E x y := fun x y => by
    have d1 := (abs_le.1 (hg.map.dist x y)).1
    have d2 := mul_le_mul_of_nonneg_left d1 (inv_pos.2 A0).le
    have d3 : A⁻¹ * P.η ≤ 1 / 2 := by
      have η0 : 0 ≤ P.η := (abs_nonneg _).trans (hg.map.dist x y)
      exact (mul_le_of_le_one_left η0 (inv_le_one_of_one_le₀ A1)).trans hη
    have d4 : Real.exp (1 / 2) ≤ 2 := by
      refine (Real.le_log_iff_exp_le two_pos).1 ?_
      linarith [Real.log_two_gt_d9]
    have d5 : Real.exp (-(A⁻¹ * (P.h' * torusDist (fibreSite P.a₀ x) (fibreSite P.a₀ y)))) ≤
        2 * E x y := by
      rw [hEd]
      refine le_trans (Real.exp_le_exp.2 ?_) ((Real.exp_add _ _).trans_le
        (mul_le_mul_of_nonneg_right d4 (Real.exp_pos _).le))
      linarith
    exact (gG' _ _).trans ((mul_le_mul_of_nonneg_left d5 A0.le).trans_eq (by ring))
  -- the majorant of the entries
  obtain ⟨T, hT⟩ : ∃ T, T = 3 * A * ε + 32 * v * A ^ 2 := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨K, hK⟩ : ∃ K : Site l → Site l → ℝ,
    K = fun x y => P.h ^ 2 * ν * (3 * A ^ 2 * χ x y + T * E x y) := ⟨_, rfl⟩
  have Ksymm : ∀ x y, K x y = K y x := fun x y => by
    rw [hK, hχ, hEd]
    dsimp only
    rw [gap_dist_comm x y]
  have entry : ∀ x y, ‖(analyticQ G (warmBeta P.u P.h) -
      liftJ P.a₀ (analyticQ G' (warmBeta P.u P.h'))) x y‖ ≤ K x y := fun x y => by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = P.h' ^ 2 / (P.h ^ 2 *
        (Real.sqrt (fibreCard P.a₀ (fibreSite P.a₀ x)) *
          Real.sqrt (fibreCard P.a₀ (fibreSite P.a₀ y)))) := ⟨_, rfl⟩
    have r1 : |r - 1| ≤ 2 * P.η :=
      hr ▸ gap_ratio hh hh' hη (hg.map.count _) (hg.map.count _)
    have r2 : |r - 1| ≤ 16 * v := by
      have := hg.tol
      rw [← hv] at this
      linarith
    have eM : (analyticQ G (warmBeta P.u P.h) -
        liftJ P.a₀ (analyticQ G' (warmBeta P.u P.h'))) x y =
        ((P.h ^ 2 * ν : ℝ) : ℂ) * (G x y ^ 2 -
          (r : ℂ) * G' (fibreSite P.a₀ x) (fibreSite P.a₀ y) ^ 2) := by
      have hhC : (P.h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
      simp only [analyticQ, liftJ, Matrix.sub_apply, Matrix.of_apply, gap_beta u0, ← hν, hr]
      push_cast
      field_simp
    have hβ : 0 ≤ P.h ^ 2 * ν := mul_nonneg (sq_nonneg _) ν0
    rw [eM, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ, hK]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    by_cases hxy : P.h * torusDist x y ≤ ρ
    · have c1 : χ x y = 1 := by
        rw [hχ]
        exact ite_eq_left hxy
      refine (gap_near ((gG x y).trans (mul_le_of_le_one_right A0.le (E1 x y))) (gG'1 _ _)
        (by linarith)).trans ?_
      rw [c1, mul_one]
      exact le_add_of_nonneg_right (mul_nonneg T0 (E0 x y))
    · have c0 : χ x y = 0 := by
        rw [hχ]
        exact ite_eq_right hxy
      have close : ‖G x y - G' (fibreSite P.a₀ x) (fibreSite P.a₀ y)‖ ≤ ε :=
        hε ▸ hE.off x y (hρ ▸ not_le.1 hxy)
      refine (gap_far (gG x y) (gG'2 x y) (gG'1 _ _) close r2).trans_eq ?_
      rw [c0, hT]
      ring
  -- the row sums
  have x1 : A ^ 2 * σ ^ 2 * ν ≤ X := by
    rw [hA, hσ, hν, hX, ← Real.rpow_mul_natCast u0.le, ← Real.rpow_mul_natCast u0.le,
      ← Real.rpow_add u0, ← Real.rpow_add u0]
    exact Real.rpow_le_rpow_of_exponent_le u1 (by push_cast; linarith)
  have x2 : A ^ 3 * ε * ν ≤ X := by
    rw [hA, hε, hν, hX, ← Real.rpow_mul_natCast u0.le, ← Real.rpow_add u0, ← Real.rpow_add u0]
    exact Real.rpow_le_rpow_of_exponent_le u1 (by push_cast; linarith)
  have x3 : A ^ 4 * v * ν ≤ X := by
    rw [hA, hv, hν, hX, ← Real.rpow_mul_natCast u0.le, ← Real.rpow_add u0, ← Real.rpow_add u0]
    exact Real.rpow_le_rpow_of_exponent_le u1 (by push_cast; linarith)
  have xfin : 2988 * X ≤ P.u ^ (-D₅) := by
    have e : P.u ^ (-D₅) = P.u ^ 62 * X := by
      rw [hX, ← Real.rpow_natCast, ← Real.rpow_add u0]
      exact congrArg (fun s : ℝ => P.u ^ s) (by push_cast; ring)
    have h1 : (2988 : ℝ) ≤ P.u ^ 62 :=
      calc (2988 : ℝ) ≤ 16 ^ 3 := by norm_num
        _ ≤ P.u ^ 3 := pow_le_pow_left₀ (by norm_num) hu 3
        _ ≤ P.u ^ 62 := pow_le_pow_right₀ u1 (by norm_num)
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 X0
  have row : ∀ x, ∑ y, K x y ≤ P.u ^ (-D₅) := fun x => by
    have s1 : P.h ^ 2 * ∑ y, χ x y ≤ (24 * σ) ^ 2 := by
      rw [hχ]
      exact gap_strip_sum hh ρ0 hstrip x
    have s2 : P.h ^ 2 * ∑ y, E x y ≤ 36 * A ^ 2 := by
      rw [hEd]
      exact gap_decay_sum hh hh1 A1 x
    have e : ∑ y, K x y =
        3 * A ^ 2 * ν * (P.h ^ 2 * ∑ y, χ x y) + T * ν * (P.h ^ 2 * ∑ y, E x y) := by
      rw [hK]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [e]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left s1 (by positivity))
      (mul_le_mul_of_nonneg_left s2 (mul_nonneg T0 ν0))) (le_trans ?_ xfin)
    rw [hT]
    linear_combination 1728 * x1 + 108 * x2 + 1152 * x3
  refine Anderson2D.Return.transferSquares_schur _ _ (pow0 _)
    (fun x => (Finset.sum_le_sum fun y _ => entry x y).trans (row x)) fun y => ?_
  refine (Finset.sum_le_sum fun x _ => (entry x y).trans_eq (Ksymm x y)).trans (row y)

/-! ### The trial point -/

/-- The triangle inequality for the operator bounds. -/
private lemma gap_add_norm {l : ℕ} [NeZero l] {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ}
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

/-- (23.14) [eq:G53] at the trial point: `‖Q⁰ − JQ'Jᵗ‖ ≤ u^{−D₅}`, and `‖Q⁰‖ ≤ q₀ + u^{−D₅}` with
`q₀` the bound on the primed grid. -/
theorem gap_trial (c : LiftPar) (hc : c.Ok) (D₅ : ℝ) (hD₅ : 0 < D₅) :
    LiftFor c fun _ _ _ _ _ P =>
      OpNormLe (analyticQ P.G₀ (warmBeta P.u P.h) -
        liftJ P.a₀ (analyticQ P.pen'⁻¹ (warmBeta P.u P.h'))) (P.u ^ (-D₅)) ∧
      OpNormLe (analyticQ P.G₀ (warmBeta P.u P.h)) (P.q₀ + P.u ^ (-D₅)) := by
  obtain ⟨C₀, hC₀, h1⟩ := trial_decay c hc
  obtain ⟨D₄, hD₄, h2⟩ := gap_schur c hc C₀ D₅ hC₀ hD₅
  obtain ⟨D, b₀, H⟩ := liftFor_and h2 (liftFor_and h1 (trial_compare c hc D₄ hD₄))
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨B₀, fun B hB j => ?_⟩
  obtain ⟨u₀, H⟩ := H B hB j
  refine ⟨max u₀ 1, fun l l' _ _ P hu hP => ?_⟩
  have u0 : 0 < P.u := zero_lt_one.trans_le ((le_max_right _ _).trans hu)
  obtain ⟨hS, ⟨hG', hG⟩, hE⟩ := H l l' P ((le_max_left _ _).trans hu) hP
  have hν : ∀ x, ‖P.ν₀ x - P.ν₀ x‖ ≤ c.ym / 8 := fun x => by
    rw [sub_self, norm_zero]
    linarith [hc.center.1]
  have key := hS P.G₀ P.pen'⁻¹ (hG P.ν₀ hν).2 hG' hE
  refine ⟨key, ?_⟩
  have hJ := liftJ_norm hP.grid.map.onto hP.host.gap
  have h := gap_add_norm hP.host.gap_lt.1 (Real.rpow_nonneg u0.le (-D₅)) hJ key
  rwa [add_sub_cancel] at h

end AndersonEdge
