module

public import AndersonEdge.Gap.Blocks
public import AndersonEdge.Gap.Patches

/-!
# Block averages and the signal of the blocks

On the good event a real vector of low energy differs from its block averages by at most a quarter
of its norm, after multiplication by a sign that does not depend on the vector,
§69.2 [ss:limit:2], item 1. So the derivatives of a low gap in the directions of the blocks cannot
all be small, item 2.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The real vector `f` has energy at most `T` in the form of `K + Z`. -/
def LowForm (sg h : ℝ) (Z U : Site l → ℝ) (T : ℝ) (f : Site l → ℝ) : Prop :=
  (∑ x, star (f x : ℂ) * (gapK sg h Z U).mulVec (fun y => (f y : ℂ)) x).re ≤ T * ∑ x, f x ^ 2

/-! ### The coordinates of a patch -/

omit [NeZero l] in
/-- The mesh and the side of the torus: `L = ⌈1/h⌉` has `1 ≤ Lh`, and a patch of `4L + 1` sites
with its neighbours does not wrap, §69.2 [ss:limit:2]. -/
private theorem average_len {h R P : ℝ} (H : GapRange h R P l) :
    1 ≤ formLen h ∧ 1 ≤ (formLen h : ℝ) * h ∧ 4 * formLen h + 2 < l := by
  have hh := H.h_pos
  have h1 : 1 ≤ (formLen h : ℝ) * h := (div_le_iff₀ hh).1 (Nat.le_ceil _)
  refine ⟨Nat.one_le_ceil_iff.2 (by positivity), h1, ?_⟩
  have h2 : (formLen h : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (formLen h : ℝ) * h < 1 + h := by
    have := mul_lt_mul_of_pos_right h2 hh
    rwa [add_mul, one_mul, one_div_mul_cancel hh.ne'] at this
  have h4 : ((4 * formLen h + 2 : ℕ) : ℝ) * h < l * h := by
    push_cast
    linarith [H.h_le, H.R_ge, H.side_ge]
  exact_mod_cast lt_of_mul_lt_mul_right h4 hh.le

/-- The representative of `k` modulo `l` is `k` on the range `2 |k| < l`. -/
private theorem average_coe {k : ℤ} (h : 2 * k.natAbs < l) : (k : ZMod l).valMinAbs = k :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩

/-- Coordinates of the torus about `c`: they are additive as long as they stay within `2L + 1`, and
the sites at distance less than `L` from `c` have coordinates less than `L`,
§69.2 [ss:limit:2], item 1. -/
private theorem average_coords {L : ℕ} (hL : 4 * L + 2 < l) (c : Site l) :
    ∃ ρ : Site l → Plane, (∀ x, (c.1 + ((ρ x).1 : ZMod l), c.2 + ((ρ x).2 : ZMod l)) = x) ∧
      (∀ (x : Site l) (k : Plane), ((ρ x).1 + k.1).natAbs ≤ 2 * L + 1 →
        ((ρ x).2 + k.2).natAbs ≤ 2 * L + 1 →
          ρ (x.1 + (k.1 : ZMod l), x.2 + (k.2 : ZMod l)) = ρ x + k) ∧
      (∀ y : Plane, y.1.natAbs ≤ 2 * L → y.2.natAbs ≤ 2 * L →
        ρ (c.1 + (y.1 : ZMod l), c.2 + (y.2 : ZMod l)) = y) ∧
      ∀ x, torusDist x c < L → (ρ x).1.natAbs < L ∧ (ρ x).2.natAbs < L := by
  have near : ∀ a b : ZMod l, cyclicDist a b < L → (a - b).valMinAbs.natAbs < L := by
    intro a b hab
    rcases min_lt_iff.1 hab with h | h
    · have e : a - b = (((a - b).val : ℤ) : ZMod l) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [e, average_coe (by omega)]
      omega
    · have e : a - b = ((-((b - a).val : ℤ) : ℤ) : ZMod l) := by
        rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_sub]
      rw [e, average_coe (by omega)]
      omega
  have add : ∀ (a b : ZMod l) (k : ℤ), ((a - b).valMinAbs + k).natAbs ≤ 2 * L + 1 →
      (a + (k : ZMod l) - b).valMinAbs = (a - b).valMinAbs + k := by
    intro a b k h
    have e : a + (k : ZMod l) - b = (((a - b).valMinAbs + k : ℤ) : ZMod l) := by
      rw [Int.cast_add, ZMod.coe_valMinAbs]
      ring
    rw [e, average_coe (by omega)]
  refine ⟨fun x => ((x.1 - c.1).valMinAbs, (x.2 - c.2).valMinAbs), fun x => ?_, fun x k h1 h2 => ?_,
    fun y h1 h2 => ?_, fun x hx => ?_⟩
  · simp only [ZMod.coe_valMinAbs, add_sub_cancel]
  · exact Prod.ext (add _ _ _ h1) (add _ _ _ h2)
  · refine Prod.ext ?_ ?_
    · simp only [add_sub_cancel_left]
      exact average_coe (by omega)
    · simp only [add_sub_cancel_left]
      exact average_coe (by omega)
  · exact ⟨near _ _ ((le_max_left _ _).trans_lt hx), near _ _ ((le_max_right _ _).trans_lt hx)⟩

/-- The alternating sign as a real number. -/
private theorem average_stagger (sg : ℝ) (y : Plane) :
    stagger sg y = ((stagger sg y).re : ℂ) ∧ (stagger sg y).re ^ 2 = 1 := by
  unfold stagger
  split_ifs <;> simp

/-- The alternating sign is multiplicative. -/
private theorem average_stagger_add (sg : ℝ) (y k : Plane) :
    (stagger sg (y + k)).re = (stagger sg y).re * (stagger sg k).re := by
  have h : Odd ((y + k).1 + (y + k).2) ↔ (Odd (y.1 + y.2) ↔ ¬Odd (k.1 + k.2)) := by
    simp only [Prod.fst_add, Prod.snd_add, Int.odd_iff]
    omega
  simp only [stagger, h]
  by_cases h0 : sg = -1 <;> by_cases h1 : Odd (y.1 + y.2) <;> by_cases h2 : Odd (k.1 + k.2) <;>
    simp [h0, h1, h2]

/-! ### The blocks in a patch -/

omit [NeZero l] in
/-- Two sites of a block differ by less than `L` steps on each axis, and by a scaled distance at
most `P⁻³ / 50`; each block has a corner, §69.2 [ss:limit:2], item 1. -/
private theorem average_block {h R P : ℝ} (H : GapRange h R P l) {𝓑 : Finset (Finset (Site l))}
    (hB : IsBlocks h P 𝓑) {B : Finset (Site l)} (hm : B ∈ 𝓑) :
    ∃ (z : Site l) (a b : ℕ), 1 ≤ a ∧ 1 ≤ b ∧ B = siteRect z a b ∧ a ≤ formLen h ∧
      b ≤ formLen h ∧ (((a - 1 : ℕ) : ℝ) * h ≤ P⁻¹ ^ 3 / 50 ∧
        ((b - 1 : ℕ) : ℝ) * h ≤ P⁻¹ ^ 3 / 50) := by
  obtain ⟨z, a, b, ha, hb, hBz, -, hs⟩ := hB.rect B hm
  obtain ⟨hL, hLh, -⟩ := average_len H
  have hh := H.h_pos
  have hP : 20 ≤ P := H.R_ge.trans H.R_le
  have hP0 : 0 < P := by linarith
  have hδ0 : 0 < P⁻¹ ^ 3 := by positivity
  have hδ : P⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rcases hs with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
  · refine ⟨z, 1, 1, le_rfl, le_rfl, hBz, hL, hL, ?_, ?_⟩ <;>
      · simp only [Nat.sub_self, Nat.cast_zero, zero_mul]
        positivity
  · have key : ∀ n : ℕ, (n : ℝ) * h ≤ P⁻¹ ^ 3 / 50 → n ≤ formLen h ∧
        ((n - 1 : ℕ) : ℝ) * h ≤ P⁻¹ ^ 3 / 50 := by
      intro n hn
      refine ⟨?_, le_trans (mul_le_mul_of_nonneg_right ?_ hh.le) hn⟩
      · have : (n : ℝ) ≤ formLen h := le_of_mul_le_mul_right (by linarith) hh
        exact_mod_cast this
      · exact_mod_cast Nat.sub_le n 1
    exact ⟨z, a, b, ha, hb, hBz, (key a h1).1, (key b h2).1, (key a h1).2, (key b h2).2⟩

omit [NeZero l] in
/-- The sites of a rectangle are the corner shifted by less than the sides. -/
private theorem average_mem_rect {z x : Site l} {a b : ℕ} (hx : x ∈ siteRect z a b) :
    ∃ s < a, ∃ t < b, x = (z.1 + (s : ZMod l), z.2 + (t : ZMod l)) := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  exact ⟨p.1, hp.1, p.2, hp.2, rfl⟩

omit [NeZero l] in
/-- One sign on the torus which on each block is, up to a constant, the alternating sign of every
patch that meets the block near its centre; in such a patch the block has coordinates at most `2L`,
and scaled distances at most `P⁻³ / 50`. §69.2 [ss:limit:2], item 1. -/
private theorem average_sign {h R P : ℝ} (H : GapRange h R P l) {𝓑 : Finset (Finset (Site l))}
    (hB : IsBlocks h P 𝓑) (sg : ℝ) {ρ : Site l → Site l → Plane}
    (h2 : ∀ (c x : Site l) (k : Plane), ((ρ c x).1 + k.1).natAbs ≤ 2 * formLen h + 1 →
      ((ρ c x).2 + k.2).natAbs ≤ 2 * formLen h + 1 →
        ρ c (x.1 + (k.1 : ZMod l), x.2 + (k.2 : ZMod l)) = ρ c x + k)
    (h3 : ∀ (c : Site l) (y : Plane), y.1.natAbs ≤ 2 * formLen h → y.2.natAbs ≤ 2 * formLen h →
      ρ c (c.1 + (y.1 : ZMod l), c.2 + (y.2 : ZMod l)) = y)
    (h4 : ∀ c x, torusDist x c < formLen h → (ρ c x).1.natAbs < formLen h ∧
      (ρ c x).2.natAbs < formLen h) :
    ∃ τ : Site l → ℝ, (∀ x, τ x ^ 2 = 1) ∧ ∀ c, ∀ B ∈ 𝓑, ∃ s : ℝ, s ^ 2 = 1 ∧
      ((∃ x ∈ B, torusDist x c < formLen h) → (∀ x ∈ B, τ x * (stagger sg (ρ c x)).re = s ∧
        (ρ c x).1.natAbs ≤ 2 * formLen h ∧ (ρ c x).2.natAbs ≤ 2 * formLen h) ∧
        ∀ x ∈ B, ∀ y ∈ B, h * planeDist (ρ c x) (ρ c y) ≤ P⁻¹ ^ 3 / 50) := by
  have hh := H.h_pos
  choose B hBm hBx using hB.cover
  have hBu : ∀ C ∈ 𝓑, ∀ x ∈ C, B x = C := fun C hC x hx => by
    by_contra hne
    exact Finset.disjoint_left.1 (hB.disj _ (hBm x) C hC hne) (hBx x) hx
  have hblock : ∀ C : Finset (Site l), ∃ z : Site l, C ∈ 𝓑 → ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      C = siteRect z a b ∧ a ≤ formLen h ∧ b ≤ formLen h ∧
        (((a - 1 : ℕ) : ℝ) * h ≤ P⁻¹ ^ 3 / 50 ∧ ((b - 1 : ℕ) : ℝ) * h ≤ P⁻¹ ^ 3 / 50) := by
    intro C
    by_cases hC : C ∈ 𝓑
    · obtain ⟨z, h5⟩ := average_block H hB hC
      exact ⟨z, fun _ => h5⟩
    · exact ⟨0, fun h5 => absurd h5 hC⟩
  choose z hz using hblock
  refine ⟨fun x => (stagger sg (ρ (z (B x)) x)).re, fun x => (average_stagger sg _).2,
    fun c C hC => ?_⟩
  by_cases hnear : ∃ x ∈ C, torusDist x c < formLen h
  swap
  · exact ⟨1, one_pow 2, fun h => absurd h hnear⟩
  obtain ⟨x₀, hx₀, hd⟩ := hnear
  obtain ⟨n1, n2⟩ := h4 c x₀ hd
  obtain ⟨a, b, ha, hb, hCz, haL, hbL, hs1, hs2⟩ := hz C hC
  obtain ⟨s₀, hs₀, t₀, ht₀, e₀⟩ := average_mem_rect (hCz ▸ hx₀)
  -- the coordinates of the block from those of one site
  have hcoord : ∀ s t : ℕ, s < a → t < b →
      ρ c ((z C).1 + (s : ZMod l), (z C).2 + (t : ZMod l)) =
        ρ c x₀ + ((s : ℤ) - s₀, (t : ℤ) - t₀) := by
    intro s t hs' ht'
    rw [← h2 c x₀ ((s : ℤ) - s₀, (t : ℤ) - t₀) (by dsimp only; omega) (by dsimp only; omega)]
    refine congrArg (ρ c) (Prod.ext ?_ ?_) <;>
      · rw [e₀]
        push_cast
        ring
  have hcorner : ∀ s t : ℕ, s < a → t < b →
      ρ (z C) ((z C).1 + (s : ZMod l), (z C).2 + (t : ZMod l)) = ((s : ℤ), (t : ℤ)) := by
    intro s t hs' ht'
    have h5 := h3 (z C) ((s : ℤ), (t : ℤ)) (by dsimp only; omega) (by dsimp only; omega)
    rwa [Int.cast_natCast, Int.cast_natCast] at h5
  refine ⟨(stagger sg (ρ c x₀)).re * (stagger sg ((s₀ : ℤ), (t₀ : ℤ))).re, ?_, fun _ =>
    ⟨fun x hx => ?_, fun x hx y hy => ?_⟩⟩
  · rw [mul_pow, (average_stagger sg _).2, (average_stagger sg _).2, one_mul]
  · beta_reduce
    rw [hBu C hC x hx]
    obtain ⟨s, hs', t, ht', rfl⟩ := average_mem_rect (hCz ▸ hx)
    rw [hcoord s t hs' ht', hcorner s t hs' ht']
    refine ⟨?_, ?_, ?_⟩
    · have e : (((s : ℤ), (t : ℤ)) : Plane) =
          ((s₀ : ℤ), (t₀ : ℤ)) + ((s : ℤ) - s₀, (t : ℤ) - t₀) :=
        Prod.ext (add_sub_cancel _ _).symm (add_sub_cancel _ _).symm
      rw [average_stagger_add sg (ρ c x₀), e, average_stagger_add sg ((s₀ : ℤ), (t₀ : ℤ))]
      linear_combination (stagger sg (ρ c x₀)).re * (stagger sg ((s₀ : ℤ), (t₀ : ℤ))).re *
        (average_stagger sg ((s : ℤ) - s₀, (t : ℤ) - t₀)).2
    · rw [Prod.fst_add]
      dsimp only
      omega
    · rw [Prod.snd_add]
      dsimp only
      omega
  · obtain ⟨s, hs', t, ht', rfl⟩ := average_mem_rect (hCz ▸ hx)
    obtain ⟨s', hs'', t', ht'', rfl⟩ := average_mem_rect (hCz ▸ hy)
    rw [hcoord s t hs' ht', hcoord s' t' hs'' ht'']
    have h5 : planeDist (ρ c x₀ + ((s : ℤ) - s₀, (t : ℤ) - t₀))
        (ρ c x₀ + ((s' : ℤ) - s₀, (t' : ℤ) - t₀)) ≤ max (a - 1) (b - 1) := by
      simp only [planeDist, Prod.fst_add, Prod.snd_add]
      exact max_le_max (by omega) (by omega)
    have h6 : ((planeDist (ρ c x₀ + ((s : ℤ) - s₀, (t : ℤ) - t₀))
        (ρ c x₀ + ((s' : ℤ) - s₀, (t' : ℤ) - t₀)) : ℕ) : ℝ) ≤ ((max (a - 1) (b - 1) : ℕ) : ℝ) :=
      Nat.cast_le.2 h5
    refine (mul_le_mul_of_nonneg_left h6 hh.le).trans ?_
    rw [mul_comm]
    rcases max_choice (a - 1) (b - 1) with h7 | h7 <;> rw [h7]
    exacts [hs1, hs2]

/-! ### The partition of unity -/

/-- The four steps of the hopping. -/
private theorem average_hop_row (x : Site l) : ∑ y, ‖hopping l x y‖ ≤ 4 := by
  have h1 : ∀ (P : Prop) [Decidable P], ‖(if P then (1 : ℂ) else 0)‖ = if P then 1 else 0 := by
    intro P _
    split_ifs <;> simp
  have h : ∀ y, ‖hopping l x y‖ ≤ (if y = x + (1, 0) then 1 else 0) +
      (if y = x - (1, 0) then 1 else 0) + (if y = x + (0, 1) then 1 else 0) +
      (if y = x - (0, 1) then (1 : ℝ) else 0) := by
    intro y
    simp only [hopping, Matrix.of_apply]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;> rw [h1]
  refine (Finset.sum_le_sum fun y _ => h y).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-- Neighbours are joined by the hopping. -/
private theorem average_hop_step (x : Site l) :
    hopping l x (x + (1, 0)) ≠ 0 ∧ hopping l x (x + (0, 1)) ≠ 0 := by
  have h : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ (if P then (1 : ℂ) else 0).re := by
    intro P _
    split_ifs <;> simp
  constructor <;> intro h0 <;> have h1 := congrArg Complex.re h0 <;>
    simp only [hopping, Matrix.of_apply, Complex.add_re, ite_true, Complex.one_re,
      Complex.zero_re] at h1
  · linarith [h (x + (1, 0) = x - (1, 0)), h (x + (1, 0) = x + (0, 1)),
      h (x + (1, 0) = x - (0, 1))]
  · linarith [h (x + (0, 1) = x - (1, 0)), h (x + (0, 1) = x + (1, 0)),
      h (x + (0, 1) = x - (0, 1))]

/-- An off-diagonal entry of `K` is that of the hopping up to the factor `κ`. -/
private theorem average_offdiag {sg κ : ℝ} (hsg : IsEdgeSign sg) (hκ : 0 ≤ κ) (lam E : ℝ)
    (U : Site l → ℝ) {x y : Site l} (h : x ≠ y) :
    ‖torusK sg lam κ E U x y‖ = κ * ‖hopping l x y‖ := by
  have h1 : ‖(sg : ℂ)‖ = 1 := by
    rcases hsg with rfl | rfl <;> simp
  simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul, mul_zero, add_zero, zero_sub]
  rw [norm_mul, norm_neg, norm_mul, h1, one_mul, Complex.norm_real, Real.norm_of_nonneg hκ]

omit [NeZero l] in
/-- Along `n` steps the pieces of a quadratic partition change by at most `n` times the change
along one step, in the square sum over the pieces. -/
private theorem average_chain {N : Finset (Site l)} {θ : Site l → Site l → ℝ} {η : ℝ} (hη : 0 ≤ η)
    {n : ℕ} (G : ℕ → Site l)
    (hG : ∀ i, ∑ c ∈ N, (θ c (G i) - θ c (G (i + 1))) ^ 2 ≤ η ^ 2) {i j : ℕ} (hi : i ≤ n)
    (hj : j ≤ n) : ∑ c ∈ N, (θ c (G i) - θ c (G j)) ^ 2 ≤ (n * η) ^ 2 := by
  have key : ∀ i j : ℕ, i ≤ j → j ≤ n →
      ∑ c ∈ N, (θ c (G j) - θ c (G i)) ^ 2 ≤ (n * η) ^ 2 := by
    intro i j hij hj
    have h1 : ∀ c ∈ N, (θ c (G j) - θ c (G i)) ^ 2 ≤
        (j - i : ℕ) * ∑ k ∈ Finset.Ico i j, (θ c (G k) - θ c (G (k + 1))) ^ 2 := by
      intro c _
      rw [← Finset.sum_Ico_sub (fun k => θ c (G k)) hij, ← Nat.card_Ico]
      refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
      refine congrArg _ (Finset.sum_congr rfl fun k _ => sub_sq_comm _ _)
    have h2 : ((j - i : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le _ _).trans hj
    calc ∑ c ∈ N, (θ c (G j) - θ c (G i)) ^ 2
        ≤ (j - i : ℕ) * ∑ k ∈ Finset.Ico i j, ∑ c ∈ N, (θ c (G k) - θ c (G (k + 1))) ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_le_sum h1
      _ ≤ (j - i : ℕ) * ((j - i : ℕ) * η ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine (Finset.sum_le_sum fun k _ => hG k).trans (le_of_eq ?_)
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = ((j - i : ℕ) * η) ^ 2 := by ring
      _ ≤ (n * η) ^ 2 := by gcongr
  rcases le_total i j with h | h
  · rw [Finset.sum_congr rfl fun c _ => sub_sq_comm (θ c (G i)) _]
    exact key i j h hj
  · exact key j i h hi

/-- The partition of unity on patches: support, square sum, oscillation on a block, and the cost of
the localization, at most `20` in the units of `K`, §69.2 [ss:limit:2], item 1. -/
private theorem average_partition {h R P : ℝ} (H : GapRange h R P l)
    {𝓑 : Finset (Finset (Site l))} (hB : IsBlocks h P 𝓑) :
    ∃ θ : Site l → Site l → ℝ, (∀ c x, θ c x ≠ 0 → torusDist x c < formLen h) ∧
      (∀ x, ∑ c ∈ hatNodes l (formLen h), θ c x ^ 2 = 1) ∧
      (∀ B ∈ 𝓑, ∀ x ∈ B, ∀ y ∈ B,
        ∑ c ∈ hatNodes l (formLen h), (θ c x - θ c y) ^ 2 ≤ (P⁻¹ ^ 3 / 4) ^ 2) ∧
      ∀ sg E : ℝ, IsEdgeSign sg → ∀ (U : Site l → ℝ) (x : Site l),
        ∑ y, (∑ c ∈ hatNodes l (formLen h), (θ c x - θ c y) ^ 2) *
          ‖torusK sg h (invDisorder h) E U x y‖ ≤ 2 * 20 := by
  obtain ⟨hL, hLh, hl⟩ := average_len H
  have hh := H.h_pos
  obtain ⟨θ, -, hsupp, hsq, hgrad⟩ := torusHats hL (by omega : 2 * formLen h ≤ l)
  have hL0 : (0 : ℝ) < formLen h := by exact_mod_cast hL
  have hκ : 0 ≤ invDisorder h := inv_nonneg.2 (sq_nonneg h)
  have hη : Real.pi / formLen h ≤ Real.pi * h := by
    rw [div_le_iff₀ hL0]
    nlinarith [Real.pi_pos]
  have hη0 : 0 ≤ Real.pi / formLen h := by positivity
  have hcost : (Real.pi / formLen h) ^ 2 * invDisorder h ≤ 10 := by
    have e : (Real.pi / formLen h) ^ 2 * invDisorder h =
        Real.pi ^ 2 / ((formLen h : ℝ) * h) ^ 2 := by
      unfold invDisorder
      field_simp
    rw [e]
    refine (div_le_self (sq_nonneg _) (one_le_pow₀ hLh)).trans ?_
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  refine ⟨θ, hsupp, hsq, fun B hm x hx y hy => ?_, fun sg E hsg U x => ?_⟩
  · obtain ⟨z, a, b, ha, hb, hBz, -, -, hs1, hs2⟩ := average_block H hB hm
    obtain ⟨s, hs, t, ht, rfl⟩ := average_mem_rect (hBz ▸ hx)
    obtain ⟨s', hs', t', ht', rfl⟩ := average_mem_rect (hBz ▸ hy)
    have e1 : ∀ (u v : ZMod l) (i : ℕ), ((u + ((i + 1 : ℕ) : ZMod l), v) : Site l) =
        (u + (i : ZMod l), v) + (1, 0) := fun u v i => by
      rw [Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one, add_assoc]
    have e2 : ∀ (u v : ZMod l) (i : ℕ), ((u, v + ((i + 1 : ℕ) : ZMod l)) : Site l) =
        (u, v + (i : ZMod l)) + (0, 1) := fun u v i => by
      rw [Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one, add_assoc]
    have k1 := average_chain (N := hatNodes l (formLen h)) (θ := θ) hη0 (n := a - 1)
      (fun i => (z.1 + (i : ZMod l), z.2 + (t : ZMod l))) (fun i => by
        rw [e1]
        exact (hgrad _ _ (average_hop_step _).1).1) (i := s) (j := s') (by omega) (by omega)
    have k2 := average_chain (N := hatNodes l (formLen h)) (θ := θ) hη0 (n := b - 1)
      (fun i => (z.1 + (s' : ZMod l), z.2 + (i : ZMod l))) (fun i => by
        rw [e2]
        exact (hgrad _ _ (average_hop_step _).2).1) (i := t) (j := t') (by omega) (by omega)
    have hbd : ∀ n : ℕ, (n : ℝ) * h ≤ P⁻¹ ^ 3 / 50 →
        ((n : ℝ) * (Real.pi / formLen h)) ^ 2 ≤ (P⁻¹ ^ 3 / 10) ^ 2 := by
      intro n hn
      have h1 : (n : ℝ) * (Real.pi / formLen h) ≤ P⁻¹ ^ 3 / 10 := by
        have h2 := mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg (α := ℝ) n)
        have h3 : (0 : ℝ) ≤ n * h := by positivity
        nlinarith [Real.pi_lt_d2, Real.pi_pos]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have hsum : ∑ c ∈ hatNodes l (formLen h),
        (θ c (z.1 + (s : ZMod l), z.2 + (t : ZMod l)) -
          θ c (z.1 + (s' : ZMod l), z.2 + (t' : ZMod l))) ^ 2 ≤
        2 * ((∑ c ∈ hatNodes l (formLen h), (θ c (z.1 + (s : ZMod l), z.2 + (t : ZMod l)) -
          θ c (z.1 + (s' : ZMod l), z.2 + (t : ZMod l))) ^ 2) +
        ∑ c ∈ hatNodes l (formLen h), (θ c (z.1 + (s' : ZMod l), z.2 + (t : ZMod l)) -
          θ c (z.1 + (s' : ZMod l), z.2 + (t' : ZMod l))) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      refine le_trans (le_of_eq ?_) add_sq_le
      ring
    have := hbd _ hs1
    have := hbd _ hs2
    have : 0 ≤ (P⁻¹ ^ 3) ^ 2 := sq_nonneg _
    nlinarith
  · have key : ∀ y, (∑ c ∈ hatNodes l (formLen h), (θ c x - θ c y) ^ 2) *
        ‖torusK sg h (invDisorder h) E U x y‖ ≤ 10 * ‖hopping l x y‖ := by
      intro y
      by_cases hxy : x = y
      · subst hxy
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, zero_mul]
        positivity
      rw [average_offdiag hsg hκ h E U hxy, ← mul_assoc]
      by_cases h0 : hopping l x y = 0
      · rw [h0, norm_zero, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (hgrad x y h0).1 hκ).trans hcost) (norm_nonneg _)
    refine (Finset.sum_le_sum fun y _ => key y).trans ?_
    rw [← Finset.mul_sum]
    linarith [average_hop_row x]

/-! ### The form on one patch -/

/-- The form of `K` on a real vector supported near `c` is the form of the plane operator on the
patch about `c`, with the alternating sign at the lower edge, §69.2 [ss:limit:2], item 1. -/
private theorem average_form {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) {L : ℕ}
    (hL : 4 * L + 2 < l) (U : Site l → ℝ) (c : Site l) {ρ : Site l → Plane}
    (h1 : ∀ x, (c.1 + ((ρ x).1 : ZMod l), c.2 + ((ρ x).2 : ZMod l)) = x)
    (h3 : ∀ y : Plane, y.1.natAbs ≤ 2 * L → y.2.natAbs ≤ 2 * L →
      ρ (c.1 + (y.1 : ZMod l), c.2 + (y.2 : ZMod l)) = y) {g : Site l → ℝ}
    (hg : ∀ x, g x ≠ 0 → (ρ x).1.natAbs ≤ 2 * L ∧ (ρ x).2.natAbs ≤ 2 * L) {u : Plane → ℂ}
    (hu0 : ∀ y ∉ square (-(2 * L : ℤ), -(2 * L : ℤ)) (4 * L + 1), u y = 0)
    (hu : ∀ y ∈ square (-(2 * L : ℤ), -(2 * L : ℤ)) (4 * L + 1),
      u y = stagger sg y * g (c.1 + (y.1 : ZMod l), c.2 + (y.2 : ZMod l))) :
    localForm h h (torusPull c U) u = (∑ x, star (g x : ℂ) *
      (torusK sg h (invDisorder h) (shiftedEdge h) U).mulVec (fun y => (g y : ℂ)) x).re := by
  set a : Plane := (-(2 * L : ℤ), -(2 * L : ℤ)) with ha
  set m := 4 * L + 1 with hm
  set z : Site l := (c.1 - ((2 * L : ℕ) : ZMod l), c.2 - ((2 * L : ℕ) : ZMod l)) with hz
  -- the sites of the patch
  have hy : ∀ p : Fin m × Fin m, ((a.1 + (p.1 : ℕ)).natAbs ≤ 2 * L ∧
      (a.2 + (p.2 : ℕ)).natAbs ≤ 2 * L) := fun p => by
    have := p.1.isLt
    have := p.2.isLt
    simp only [ha]
    omega
  have hcast : ∀ (α : ZMod l) (k : ℕ), α - ((2 * L : ℕ) : ZMod l) + (k : ZMod l) =
      α + ((-(2 * L : ℤ) + (k : ℤ) : ℤ) : ZMod l) := fun α k => by
    push_cast
    ring
  have hsite : ∀ p : Fin m × Fin m, squareSite z p =
      (c.1 + ((a.1 + (p.1 : ℕ) : ℤ) : ZMod l), c.2 + ((a.2 + (p.2 : ℕ) : ℤ) : ZMod l)) := fun p =>
    Prod.ext (hcast _ _) (hcast _ _)
  have hρ : ∀ p : Fin m × Fin m, ρ (squareSite z p) = (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) :=
    fun p => by rw [hsite]; exact h3 (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) (hy p).1 (hy p).2
  have hinj : Function.Injective (squareSite (m := m) z) := fun p q hpq => by
    have h5 := (hρ p).symm.trans ((congrArg ρ hpq).trans (hρ q))
    rw [Prod.ext_iff] at h5
    dsimp only at h5
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hrange : ∀ x ∉ Set.range (squareSite (m := m) z), g x = 0 := by
    intro x hx
    by_contra h0
    obtain ⟨h5, h6⟩ := hg x h0
    refine hx ⟨(⟨((ρ x).1 + 2 * L).toNat, by omega⟩, ⟨((ρ x).2 + 2 * L).toNat, by omega⟩), ?_⟩
    rw [hsite]
    conv_rhs => rw [← h1 x]
    simp only [ha]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> congr 2 <;> omega
  have hmem : ∀ p : Fin m × Fin m, (a.1 + ((p.1 : ℕ) : ℤ), a.2 + ((p.2 : ℕ) : ℤ)) ∈ square a m := by
    intro p
    have := p.1.isLt
    have := p.2.isLt
    simp only [square, Finset.mem_product, Finset.mem_Ico]
    omega
  have hst : ∀ p : Fin m × Fin m, stagger sg (a.1 + ((p.1 : ℕ) : ℤ), a.2 + ((p.2 : ℕ) : ℤ)) =
      stagger sg ((p.1 : ℕ), (p.2 : ℕ)) := fun p => by
    have h5 : Odd (a.1 + ((p.1 : ℕ) : ℤ) + (a.2 + ((p.2 : ℕ) : ℤ))) ↔
        Odd (((p.1 : ℕ) : ℤ) + ((p.2 : ℕ) : ℤ)) := by
      simp only [ha, Int.odd_iff]
      omega
    simp only [stagger, h5]
  have hup : ∀ p : Fin m × Fin m, u (a.1 + ((p.1 : ℕ) : ℤ), a.2 + ((p.2 : ℕ) : ℤ)) =
      stagger sg ((p.1 : ℕ), (p.2 : ℕ)) * g (squareSite z p) := fun p => by
    rw [hu _ (hmem p), hst, hsite]
  have hpot : dirPot h (invDisorder h) (shiftedEdge h) (0, 0) m (torusPull z U) =
      dirPot h (invDisorder h) (shiftedEdge h) a m (torusPull c U) := by
    funext p
    simp only [dirPot, torusPull, hz, zero_add, ha, Int.cast_natCast, hcast]
  have hform := dirOp_form_eq hh hh (invDisorder h) (shiftedEdge h) a m (torusPull c U) u hu0
  rw [sub_self, mul_zero, zero_mul, add_zero, invDisorder, inv_mul_cancel₀ (by positivity),
    one_mul, ← invDisorder] at hform
  rw [← hform]
  refine congrArg Complex.re ?_
  refine Fintype.sum_of_injective _ hinj _ _ (fun x hx => ?_) fun p => ?_
  · rw [hrange x hx, Complex.ofReal_zero, star_zero, zero_mul]
  · have h7 : (torusK sg h (invDisorder h) (shiftedEdge h) U).mulVec (fun y => (g y : ℂ))
        (squareSite z p) = ∑ q : Fin m × Fin m,
          torusK sg h (invDisorder h) (shiftedEdge h) U (squareSite z p) (squareSite z q) *
            g (squareSite z q) := by
      refine (Fintype.sum_of_injective _ hinj _ _ (fun x hx => ?_) fun q => ?_).symm
      · beta_reduce
        rw [hrange x hx, Complex.ofReal_zero, mul_zero]
      · rfl
    have hss : star (stagger sg ((p.1 : ℕ), (p.2 : ℕ))) = stagger sg ((p.1 : ℕ), (p.2 : ℕ)) := by
      rw [(average_stagger sg _).1]
      exact Complex.conj_ofReal _
    rw [h7, hup, star_mul', hss]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [torusK_square hsg h (invDisorder h) (shiftedEdge h) U z (by omega) p q, hup, hpot]
    ring

/-- A sum over the blocks of sums over their sites is a sum over the torus. -/
private theorem average_sum_blocks {h P : ℝ} {𝓑 : Finset (Finset (Site l))} (hB : IsBlocks h P 𝓑)
    (F : Site l → ℝ) : ∑ B ∈ 𝓑, ∑ x ∈ B, F x = ∑ x, F x := by
  classical
  rw [← Finset.sum_biUnion fun B h1 B' h2 hne => hB.disj B h1 B' h2 hne]
  refine Finset.sum_congr (Finset.eq_univ_of_forall fun x => ?_) fun _ _ => rfl
  obtain ⟨B, h1, h2⟩ := hB.cover x
  exact Finset.mem_biUnion.2 ⟨B, h1, h2⟩

/-- The bonds inside the blocks are different bonds of the plane, so their kinetic form is at most
that of the vector on the plane, §69.2 [ss:limit:2], item 1. -/
private theorem average_edges {h P : ℝ} {𝓑 : Finset (Finset (Site l))} (hB : IsBlocks h P 𝓑)
    {ρ : Site l → Plane} (hρ : Function.Injective ρ) {V : Plane → ℂ} {D : Finset Plane}
    (hV : ∀ y ∉ D, V y = 0) {v : Site l → ℝ} (hv : ∀ x, V (ρ x) = (v x : ℂ))
    (h1 : ∀ B ∈ 𝓑, ∀ x ∈ B, x + (1, 0) ∈ B →
      (v (x + (1, 0)) = 0 ∧ v x = 0) ∨ ρ (x + (1, 0)) = ρ x + (1, 0))
    (h2 : ∀ B ∈ 𝓑, ∀ x ∈ B, x + (0, 1) ∈ B →
      (v (x + (0, 1)) = 0 ∧ v x = 0) ∨ ρ (x + (0, 1)) = ρ x + (0, 1)) :
    ∑ B ∈ 𝓑, edgeSum h B v ≤ kinetic h V := by
  set G : Plane → ℝ := fun y => ‖V (y + (1, 0)) - V y‖ ^ 2 + ‖V (y + (0, 1)) - V y‖ ^ 2 with hG
  have hG0 : ∀ y, 0 ≤ G y := fun y => by positivity
  have hs : Summable G := by
    refine summable_of_ne_finset_zero
      (s := D ∪ D.image (fun y => y - (1, 0)) ∪ D.image fun y => y - (0, 1)) fun y hy => ?_
    simp only [Finset.mem_union, not_or] at hy
    have e : ∀ k : Plane, y ∉ D.image (fun y => y - k) → V (y + k) = 0 := fun k hk =>
      hV _ fun hm => hk (Finset.mem_image.2 ⟨_, hm, add_sub_cancel_right _ _⟩)
    simp [hG, hV y hy.1.1, e _ hy.1.2, e _ hy.2]
  have hterm : ∀ (x k : Site l) (k' : Plane) (B : Finset (Site l)), (x + k ∈ B →
      (v (x + k) = 0 ∧ v x = 0) ∨ ρ (x + k) = ρ x + k') →
        (if x + k ∈ B then (v (x + k) - v x) ^ 2 else 0) ≤ ‖V (ρ x + k') - V (ρ x)‖ ^ 2 := by
    intro x k k' B hx
    split_ifs with hm
    · rcases hx hm with ⟨h5, h6⟩ | h5
      · rw [h5, h6, sub_self, zero_pow two_ne_zero]
        positivity
      · rw [← h5, hv, hv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · positivity
  have hsum : ∑ B ∈ 𝓑, edgeSum h B v ≤ (h ^ 2)⁻¹ * ∑ x, G (ρ x) := by
    rw [← average_sum_blocks hB, Finset.mul_sum]
    refine Finset.sum_le_sum fun B hm => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x hx => ?_) (by positivity)
    exact add_le_add (hterm x _ _ B (h1 B hm x hx)) (hterm x _ _ B (h2 B hm x hx))
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (tsum_fintype (L := .unconditional _) (G ∘ ρ)).symm.trans_le
    (tsum_comp_le_tsum_of_inj hs hG0 hρ)

/-- One patch: the piece `θ τ f` is `σ w v` on every block with `w = e^Y` and
`v = e^{-Y} ε θ f`, where `ε` is the alternating sign of the patch. The bounds of `w` and the
kinetic bound of `v` hold for the same gauge `Y`, §69.2 [ss:limit:2], item 1. -/
private theorem average_patch {h R P : ℝ} (H : GapRange h R P l) {𝓑 : Finset (Finset (Site l))}
    (hB : IsBlocks h P 𝓑) {sg : ℝ} (hsg : IsEdgeSign sg) (U : Site l → ℝ) (c : Site l)
    {ρ : Site l → Plane}
    (hW : formWeight h h (square (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ)) (4 * formLen h + 1))
      (torusPull c U) ≤ P)
    (h1 : ∀ x, (c.1 + ((ρ x).1 : ZMod l), c.2 + ((ρ x).2 : ZMod l)) = x)
    (h2 : ∀ (x : Site l) (k : Plane), ((ρ x).1 + k.1).natAbs ≤ 2 * formLen h + 1 →
      ((ρ x).2 + k.2).natAbs ≤ 2 * formLen h + 1 →
        ρ (x.1 + (k.1 : ZMod l), x.2 + (k.2 : ZMod l)) = ρ x + k)
    (h3 : ∀ y : Plane, y.1.natAbs ≤ 2 * formLen h → y.2.natAbs ≤ 2 * formLen h →
      ρ (c.1 + (y.1 : ZMod l), c.2 + (y.2 : ZMod l)) = y)
    (h4 : ∀ x, torusDist x c < formLen h → (ρ x).1.natAbs < formLen h ∧
      (ρ x).2.natAbs < formLen h)
    {θ τ f : Site l → ℝ} (hθ : ∀ x, θ x ≠ 0 → torusDist x c < formLen h)
    {σ : Finset (Site l) → ℝ} (hσ : ∀ B ∈ 𝓑, σ B ^ 2 = 1 ∧
      ((∃ x ∈ B, torusDist x c < formLen h) → (∀ x ∈ B, τ x * (stagger sg (ρ x)).re = σ B ∧
        (ρ x).1.natAbs ≤ 2 * formLen h ∧ (ρ x).2.natAbs ≤ 2 * formLen h) ∧
        ∀ x ∈ B, ∀ y ∈ B, h * planeDist (ρ x) (ρ y) ≤ P⁻¹ ^ 3 / 50)) :
    ∃ w v : Site l → ℝ, (∀ B ∈ 𝓑, (∀ x ∈ B, θ x * (τ x * f x) = σ B * (w x * v x) ∧ w x ^ 2 ≤ P) ∧
        ∀ x ∈ B, ∀ y ∈ B, |w x - w y| ≤ P * (P⁻¹ ^ 3 / 25) ^ (3 / 4 : ℝ)) ∧
      ∑ B ∈ 𝓑, edgeSum h B v ≤ P * (∑ x, star ((θ x : ℂ) * (f x : ℂ)) *
        (torusK sg h (invDisorder h) (shiftedEdge h) U).mulVec
          (fun y => (θ y : ℂ) * (f y : ℂ)) x).re + P ^ 2 * ∑ x, v x ^ 2 ∧
      ∑ x, v x ^ 2 ≤ P * ∑ x, θ x ^ 2 * f x ^ 2 := by
  classical
  obtain ⟨hL, hLh, hl⟩ := average_len H
  have hh := H.h_pos
  have hP0 : 0 < P := by linarith [H.R_ge, H.R_le]
  set D := square (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ)) (4 * formLen h + 1) with hD
  have hmem : ∀ y : Plane, y ∈ D ↔ y.1.natAbs ≤ 2 * formLen h ∧ y.2.natAbs ≤ 2 * formLen h := by
    intro y
    simp only [hD, square, Finset.mem_product, Finset.mem_Ico]
    omega
  obtain ⟨-, Y, hY1, hY2, hY3⟩ := (formWeight_spec hh D (torusPull c U)).2 hW
  have hinj : Function.Injective ρ := fun x y hxy => by rw [← h1 x, ← h1 y, hxy]
  have hθ0 : ∀ x, ρ x ∉ D → θ x = 0 := fun x hx => by
    by_contra h0
    obtain ⟨h5, h6⟩ := h4 x (hθ x h0)
    exact hx ((hmem _).2 ⟨by omega, by omega⟩)
  set v : Site l → ℝ := fun x => Real.exp (-Y (ρ x)) * ((stagger sg (ρ x)).re * (θ x * f x)) with hv
  set V : Plane → ℂ := fun y => if y ∈ D then
    (v (c.1 + (y.1 : ZMod l), c.2 + (y.2 : ZMod l)) : ℂ) else 0 with hVd
  have hV0 : ∀ y ∉ D, V y = 0 := fun y hy => ite_eq_right hy
  have hv0 : ∀ x, θ x = 0 → v x = 0 := fun x hx => by
    simp only [hv, hx, zero_mul, mul_zero]
  have hVv : ∀ x, V (ρ x) = (v x : ℂ) := by
    intro x
    by_cases hx : ρ x ∈ D
    · simp only [hVd, hx, ite_true, h1]
    · rw [hV0 _ hx, hv0 x (hθ0 x hx), Complex.ofReal_zero]
  have hmass : mass V = ∑ x, v x ^ 2 := by
    have h5 : Function.support (fun y => ‖V y‖ ^ 2) ⊆ Set.range ρ := by
      intro y hy
      have hyD : y ∈ D := by
        by_contra h0
        exact hy (by simp [hV0 y h0])
      exact ⟨_, h3 y ((hmem y).1 hyD).1 ((hmem y).1 hyD).2⟩
    rw [mass, ← hinj.tsum_eq h5, tsum_fintype]
    exact Finset.sum_congr rfl fun x _ => by
      rw [hVv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- a block whose vector does not vanish lies in the patch
  have hfar : ∀ B ∈ 𝓑, (¬∃ x ∈ B, torusDist x c < formLen h) → ∀ x ∈ B, θ x = 0 :=
    fun B _ hn x hx => by
      by_contra h0
      exact hn ⟨x, hx, hθ x h0⟩
  have hstep : ∀ (k : Site l) (k' : Plane), k'.1.natAbs + k'.2.natAbs ≤ 1 →
      (∀ x : Site l, x + k = (x.1 + (k'.1 : ZMod l), x.2 + (k'.2 : ZMod l))) →
      ∀ B ∈ 𝓑, ∀ x ∈ B, x + k ∈ B → (v (x + k) = 0 ∧ v x = 0) ∨ ρ (x + k) = ρ x + k' := by
    intro k k' hk hkk B hm x hx hxk
    by_cases hn : ∃ x ∈ B, torusDist x c < formLen h
    · obtain ⟨-, h5, h6⟩ := ((hσ B hm).2 hn).1 x hx
      refine Or.inr ?_
      rw [hkk]
      exact h2 x k' (by omega) (by omega)
    · exact Or.inl ⟨hv0 _ (hfar B hm hn _ hxk), hv0 _ (hfar B hm hn _ hx)⟩
  have hedge := average_edges (h := h) hB hinj hV0 hVv
    (hstep (1, 0) (1, 0) (by decide) fun x => by simp [Prod.ext_iff])
    (hstep (0, 1) (0, 1) (by decide) fun x => by simp [Prod.ext_iff])
  -- the form of the piece
  have hform := average_form hsg hh hl U c h1 h3 (g := fun x => θ x * f x) (fun x hx => by
      obtain ⟨h5, h6⟩ := h4 x (hθ x (left_ne_zero_of_mul hx))
      exact ⟨by omega, by omega⟩) (u := gaugeMul Y V)
    (fun y hy => by rw [gaugeMul, hV0 y hy, mul_zero]) fun y hy => by
      have h5 : V y = (v (c.1 + (y.1 : ZMod l), c.2 + (y.2 : ZMod l)) : ℂ) := ite_eq_left hy
      rw [gaugeMul, h5, (average_stagger sg y).1]
      simp only [hv]
      rw [h3 y ((hmem y).1 hy).1 ((hmem y).1 hy).2, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hlow := (hY3 V hV0).1
  rw [hform, hmass] at hlow
  have hkin : kinetic h V ≤ P * (∑ x, star ((θ x : ℂ) * (f x : ℂ)) *
      (torusK sg h (invDisorder h) (shiftedEdge h) U).mulVec
        (fun y => (θ y : ℂ) * (f y : ℂ)) x).re + P ^ 2 * ∑ x, v x ^ 2 := by
    have h5 := mul_le_mul_of_nonneg_left hlow hP0.le
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul] at h5
    simp only [Complex.ofReal_mul] at h5
    linarith
  have hexp : ∀ y ∈ D, ∀ r : ℝ, |r| ≤ |Y y| → Real.exp r ^ 2 ≤ P := by
    intro y hy r hr
    refine le_trans ?_ (hY1 y hy)
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    push_cast
    linarith [le_abs_self r]
  set S : Site l → Prop := fun x => ∃ B ∈ 𝓑, x ∈ B ∧ ∃ y ∈ B, torusDist y c < formLen h with hS
  have hSB : ∀ B ∈ 𝓑, ∀ x ∈ B, (S x ↔ ∃ y ∈ B, torusDist y c < formLen h) := by
    intro B hm x hx
    refine ⟨?_, fun h5 => ⟨B, hm, hx, h5⟩⟩
    rintro ⟨B', hm', hx', h5⟩
    have : B' = B := by
      by_contra hne
      exact Finset.disjoint_left.1 (hB.disj B' hm' B hm hne) hx' hx
    rwa [this] at h5
  refine ⟨fun x => if S x then Real.exp (Y (ρ x)) else 0, v, fun B hm => ?_, hedge.trans hkin, ?_⟩
  · by_cases hn : ∃ x ∈ B, torusDist x c < formLen h
    · obtain ⟨h5, h6⟩ := (hσ B hm).2 hn
      have hSx : ∀ x ∈ B, S x := fun x hx => (hSB B hm x hx).2 hn
      have hDx : ∀ x ∈ B, ρ x ∈ D := fun x hx => (hmem _).2 (h5 x hx).2
      refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
      · beta_reduce
        rw [ite_eq_left (hSx x hx)]
        refine ⟨?_, hexp _ (hDx x hx) _ le_rfl⟩
        have h7 : Real.exp (Y (ρ x)) * v x = (stagger sg (ρ x)).re * (θ x * f x) := by
          simp only [hv]
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        rw [h7, ← (h5 x hx).1]
        linear_combination (-(τ x * (θ x * f x))) * (average_stagger sg (ρ x)).2
      · beta_reduce
        rw [ite_eq_left (hSx x hx), ite_eq_left (hSx y hy)]
        refine (hY2 _ (hDx x hx) _ (hDx y hy)).trans (mul_le_mul_of_nonneg_left ?_ hP0.le)
        refine Real.rpow_le_rpow (by positivity) ((h6 x hx y hy).trans ?_) (by norm_num)
        have : 0 < P⁻¹ ^ 3 := by positivity
        linarith
    · have hSx : ∀ x ∈ B, ¬S x := fun x hx h5 => hn ((hSB B hm x hx).1 h5)
      refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
      · beta_reduce
        rw [ite_eq_right (hSx x hx), hfar B hm hn x hx]
        refine ⟨by ring, ?_⟩
        rw [zero_pow two_ne_zero]
        exact hP0.le
      · beta_reduce
        rw [ite_eq_right (hSx x hx), ite_eq_right (hSx y hy), sub_self, abs_zero]
        positivity
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : ρ x ∈ D
    · have h5 : v x ^ 2 = Real.exp (-Y (ρ x)) ^ 2 * (θ x ^ 2 * f x ^ 2) := by
        simp only [hv, mul_pow, (average_stagger sg (ρ x)).2, one_mul]
      rw [h5]
      exact mul_le_mul_of_nonneg_right (hexp _ hx _ (abs_neg _).le) (by positivity)
    · rw [hv0 x (hθ0 x hx), zero_pow two_ne_zero]
      positivity

/-! ### The pieces -/

/-- The form of `K` without the diagonal, for a vector of low energy, §69.2 [ss:limit:2]. -/
private theorem average_lowForm {sg h R T : ℝ} {Z U f : Site l → ℝ} (hZ : ∀ x, |Z x| ≤ R)
    (hf : LowForm sg h Z U T f) :
    (∑ x, star (f x : ℂ) * (torusK sg h (invDisorder h) (shiftedEdge h) U).mulVec
      (fun y => (f y : ℂ)) x).re ≤ (T + R) * ∑ x, f x ^ 2 := by
  have hK : gapK sg h Z U = torusK sg h (invDisorder h) (shiftedEdge h) U +
      Matrix.diagonal fun x => ((Z x : ℝ) : ℂ) := by
    rw [gapK, addDiag, scaledK, mul_zero, sub_zero]
  have h1 : (∑ x, star (f x : ℂ) * (gapK sg h Z U).mulVec (fun y => (f y : ℂ)) x).re =
      (∑ x, star (f x : ℂ) * (torusK sg h (invDisorder h) (shiftedEdge h) U).mulVec
        (fun y => (f y : ℂ)) x).re + ∑ x, Z x * f x ^ 2 := by
    rw [hK, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, mul_add, Complex.add_re]
    refine congrArg _ ?_
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  have h2 : -(R * ∑ x, f x ^ 2) ≤ ∑ x, Z x * f x ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_right (abs_le.1 (hZ x)).1 (sq_nonneg (f x))
    linarith
  have h3 : (∑ x, star (f x : ℂ) * (gapK sg h Z U).mulVec (fun y => (f y : ℂ)) x).re ≤
      T * ∑ x, f x ^ 2 := hf
  rw [h1] at h3
  linarith

/-- The localization of §69.2 [ss:limit:2], item 1, with one gauge per patch. The partition `θ` and
the sign `τ` depend on the blocks and on the sign of the bonds only. For a vector `f` of energy at
most `R + 1` each piece `θ_c τ f` is, on each block and up to a sign `σ`, a product `w_c v_c` with
`w_c = e^{Y_c}`: the size and the regularity bound of `w_c` and the kinetic bound of `v_c` hold for
the same gauge. -/
theorem local_pieces {h R P : ℝ} (hR : GapRange h R P l) {𝓑 : Finset (Finset (Site l))}
    (hB : IsBlocks h P 𝓑) {sg : ℝ} (hsg : IsEdgeSign sg) :
    ∃ (θ : Site l → Site l → ℝ) (τ : Site l → ℝ), (∀ x, τ x ^ 2 = 1) ∧
      (∀ x, ∑ c ∈ hatNodes l (formLen h), θ c x ^ 2 = 1) ∧
      (∀ B ∈ 𝓑, ∀ x ∈ B, ∀ y ∈ B,
        ∑ c ∈ hatNodes l (formLen h), (θ c x - θ c y) ^ 2 ≤ (P⁻¹ ^ 3 / 4) ^ 2) ∧
      ∀ Z U : Site l → ℝ, (∀ x, |Z x| ≤ R) → PatchBound h P U → ∀ f : Site l → ℝ,
        LowForm sg h Z U (R + 1) f → ∃ (w v : Site l → Site l → ℝ)
          (σ : Site l → Finset (Site l) → ℝ),
          (∀ c ∈ hatNodes l (formLen h), ∀ B ∈ 𝓑, σ c B ^ 2 = 1 ∧ (∀ x ∈ B,
            θ c x * (τ x * f x) = σ c B * (w c x * v c x) ∧ w c x ^ 2 ≤ P) ∧
            ∀ x ∈ B, ∀ y ∈ B, |w c x - w c y| ≤ P * (P⁻¹ ^ 3 / 25) ^ (3 / 4 : ℝ)) ∧
          ∑ c ∈ hatNodes l (formLen h), ∑ B ∈ 𝓑, edgeSum h B (v c) ≤
            24 * R * P ^ 3 * ∑ x, f x ^ 2 ∧
          ∑ c ∈ hatNodes l (formLen h), ∑ x, v c x ^ 2 ≤ P * ∑ x, f x ^ 2 := by
  obtain ⟨hL, hLh, hl⟩ := average_len hR
  have hh := hR.h_pos
  have hR0 : 0 < R := by linarith [hR.R_ge]
  have hP : 20 ≤ P := hR.R_ge.trans hR.R_le
  have hP0 : 0 < P := by linarith
  obtain ⟨θ, hsupp, hsq, hosc, hcost⟩ := average_partition hR hB
  choose ρ h1 h2 h3 h4 using average_coords (l := l) hl
  obtain ⟨τ, hτ, hτσ⟩ := average_sign hR hB sg h2 h3 h4
  refine ⟨θ, τ, hτ, hsq, hosc, fun Z U hZ hU f hf => ?_⟩
  have hσ : ∀ (c : Site l) (B : Finset (Site l)), ∃ s : ℝ, B ∈ 𝓑 → s ^ 2 = 1 ∧
      ((∃ x ∈ B, torusDist x c < formLen h) → (∀ x ∈ B, τ x * (stagger sg (ρ c x)).re = s ∧
        (ρ c x).1.natAbs ≤ 2 * formLen h ∧ (ρ c x).2.natAbs ≤ 2 * formLen h) ∧
        ∀ x ∈ B, ∀ y ∈ B, h * planeDist (ρ c x) (ρ c y) ≤ P⁻¹ ^ 3 / 50) := by
    intro c B
    by_cases hm : B ∈ 𝓑
    · obtain ⟨s, hs⟩ := hτσ c B hm
      exact ⟨s, fun _ => hs⟩
    · exact ⟨1, fun h5 => absurd h5 hm⟩
  choose σ hσ using hσ
  have hpatch : ∀ c : Site l, ∃ w v : Site l → ℝ, c ∈ hatNodes l (formLen h) →
      (∀ B ∈ 𝓑, (∀ x ∈ B, θ c x * (τ x * f x) = σ c B * (w x * v x) ∧ w x ^ 2 ≤ P) ∧
        ∀ x ∈ B, ∀ y ∈ B, |w x - w y| ≤ P * (P⁻¹ ^ 3 / 25) ^ (3 / 4 : ℝ)) ∧
      ∑ B ∈ 𝓑, edgeSum h B v ≤ P * (∑ x, star ((θ c x : ℂ) * (f x : ℂ)) *
        (torusK sg h (invDisorder h) (shiftedEdge h) U).mulVec
          (fun y => (θ c y : ℂ) * (f y : ℂ)) x).re + P ^ 2 * ∑ x, v x ^ 2 ∧
      ∑ x, v x ^ 2 ≤ P * ∑ x, θ c x ^ 2 * f x ^ 2 := by
    intro c
    by_cases hc : c ∈ hatNodes l (formLen h)
    · obtain ⟨w, v, h5⟩ := average_patch hR hB hsg U c (hU c hc) (h1 c) (h2 c) (h3 c) (h4 c)
        (f := f) (hsupp c) (fun B hm => hσ c B hm)
      exact ⟨w, v, fun _ => h5⟩
    · exact ⟨0, 0, fun h5 => absurd h5 hc⟩
  choose w v hwv using hpatch
  set m := ∑ x, f x ^ 2 with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmass : ∑ c ∈ hatNodes l (formLen h), ∑ x, v c x ^ 2 ≤ P * m := by
    refine (Finset.sum_le_sum fun c hc => (hwv c hc).2.2).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [← Finset.sum_mul, hsq, one_mul]
  refine ⟨w, v, σ, fun c hc B hB' => ⟨(hσ c B hB').1, (hwv c hc).1 B hB'⟩, ?_, hmass⟩
  -- the sum of the forms of the pieces
  have hloc := localization_sum_le
    (torusK_isHermitian sg h (invDisorder h) (shiftedEdge h) U) (D := Finset.univ)
    (N := hatNodes l (formLen h)) (w := θ) (ε := 20) (fun x _ => hsq x)
    (fun x _ => hcost sg _ hsg U x) (f := fun x => (f x : ℂ))
    fun x hx => absurd (Finset.mem_univ x) hx
  have hfm : ∑ x, ‖(f x : ℂ)‖ ^ 2 = m := Finset.sum_congr rfl fun x _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hfm] at hloc
  have hforms := (abs_le.1 hloc).2
  have hlow := average_lowForm hZ hf
  rw [← hm] at hlow
  have hsum := Finset.sum_le_sum fun c hc => (hwv c hc).2.1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have k1 := mul_le_mul_of_nonneg_left
    ((sub_le_iff_le_add.1 hforms).trans (add_le_add le_rfl hlow)) hP0.le
  have k2 := mul_le_mul_of_nonneg_left hmass (sq_nonneg P)
  refine hsum.trans ((add_le_add k1 k2).trans ?_)
  have k3 : P * (R + 1 + R + 20) + P ^ 3 ≤ 24 * R * P ^ 3 := by
    have h5 : R + 1 + R + 20 ≤ 4 * R := by linarith [hR.R_ge]
    have h6 : P * (4 * R) ≤ 4 * R * P ^ 3 := by
      have : P ≤ P ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have h7 : P ^ 3 ≤ R * P ^ 3 := le_mul_of_one_le_left (by positivity) (by linarith [hR.R_ge])
    nlinarith [mul_le_mul_of_nonneg_left h5 hP0.le]
  have k4 := mul_le_mul_of_nonneg_right k3 hm0
  refine le_trans (le_of_eq ?_) k4
  ring

/-! ### The averages -/

omit [NeZero l] in
/-- A sign does not change the sum of the squared deviations over a block. -/
private theorem average_congr {B : Finset (Site l)} {p q : Site l → ℝ} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (h : ∀ x ∈ B, p x = σ * q x) : blockVar B p = blockVar B q := by
  unfold blockVar
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [h x hx, mul_div_assoc, ← mul_sub, mul_pow, hσ, one_mul]

/-- The constants of the block averages: kinetic part, regularity part and partition of unity,
§69.2 [ss:limit:2], item 1. -/
private theorem average_rows {R P δ : ℝ} (hR : 20 ≤ R) (hP : R ≤ P) (hδ : δ = P⁻¹ ^ 3) :
    2 * (P * (δ / 50) ^ 2 * (24 * R * P ^ 3) +
      2 * (P * (δ / 25) ^ (3 / 4 : ℝ)) ^ 2 * P) + 2 * (δ / 4) ^ 2 ≤ 1 / 16 := by
  have hP0 : 0 < P := by linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have e1 : δ * P ^ 3 = 1 := by rw [hδ]; field_simp
  have hinv : P⁻¹ ≤ 1 / 20 := by rw [inv_le_comm₀ hP0 (by norm_num)]; linarith
  have hδ1 : δ ≤ 1 / 8000 := by
    rw [hδ]; calc P⁻¹ ^ 3 ≤ (1 / 20) ^ 3 := by gcongr
      _ = _ := by norm_num
  have hδR : δ * R ≤ 1 / 400 := by
    have h1 : P⁻¹ * R ≤ 1 := by rw [inv_mul_le_iff₀ hP0]; linarith
    calc δ * R = P⁻¹ ^ 2 * (P⁻¹ * R) := by rw [hδ]; ring
      _ ≤ (1 / 20) ^ 2 * 1 := by gcongr
      _ = _ := by norm_num
  have hsq : ((δ / 25) ^ (3 / 4 : ℝ)) ^ 2 = (δ / 25) * Real.sqrt (δ / 25) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
    nth_rewrite 2 [← Real.rpow_one (δ / 25)]
    rw [← Real.rpow_add (by positivity)]
    norm_num
  have hs : Real.sqrt (δ / 25) ≤ 1 / 400 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have t1 : P * (δ / 50) ^ 2 * (24 * R * P ^ 3) ≤ 1 / 1000 := by
    have hPδ : P * δ ≤ 1 / 400 := by
      calc P * δ = P⁻¹ ^ 2 := by rw [hδ]; field_simp
        _ ≤ (1 / 20) ^ 2 := by gcongr
        _ = _ := by norm_num
    calc P * (δ / 50) ^ 2 * (24 * R * P ^ 3) = (P * δ) * R * (δ * P ^ 3) * (24 / 2500) := by ring
      _ = P * (δ * R) * (24 / 2500) := by rw [e1]; ring
      _ ≤ 1 / 1000 := by
        have : P * (δ * R) ≤ 1 / 20 := by
          have h1 : P⁻¹ * R ≤ 1 := by rw [inv_mul_le_iff₀ hP0]; linarith
          calc P * (δ * R) = P⁻¹ * (P⁻¹ * R) := by rw [hδ]; field_simp
            _ ≤ (1 / 20) * 1 := by gcongr
            _ = _ := by norm_num
        nlinarith
  have t2 : (P * (δ / 25) ^ (3 / 4 : ℝ)) ^ 2 * P ≤ 1 / 10000 := by
    rw [mul_pow, hsq]
    calc P ^ 2 * (δ / 25 * Real.sqrt (δ / 25)) * P
        = (δ * P ^ 3) * Real.sqrt (δ / 25) / 25 := by ring
      _ = Real.sqrt (δ / 25) / 25 := by rw [e1, one_mul]
      _ ≤ _ := by linarith
  nlinarith

/-- **Block averages, §69.2 [ss:limit:2], item 1.** With one sign `τ` for all vectors, `τ f` differs
from its block averages by at most `1/4` in norm. -/
theorem block_average {h R P : ℝ} (hR : GapRange h R P l) {𝓑 : Finset (Finset (Site l))}
    (hB : IsBlocks h P 𝓑) {sg : ℝ} (hsg : IsEdgeSign sg) :
    ∃ τ : Site l → ℝ, (∀ x, τ x ^ 2 = 1) ∧ ∀ Z U : Site l → ℝ, (∀ x, |Z x| ≤ R) →
      PatchBound h P U → ∀ f : Site l → ℝ, LowForm sg h Z U (R + 1) f →
        ∑ B ∈ 𝓑, blockVar B (fun x => τ x * f x) ≤ 1 / 16 * ∑ x, f x ^ 2 := by
  obtain ⟨θ, τ, hτ, hθ, hosc, hmain⟩ := local_pieces hR hB hsg
  refine ⟨τ, hτ, fun Z U hZ hU f hf => ?_⟩
  obtain ⟨w, v, σ, h1, h2, h3⟩ := hmain Z U hZ hU f hf
  set N := hatNodes l (formLen h)
  set δ := P⁻¹ ^ 3 with hδ
  set ω := P * (δ / 25) ^ (3 / 4 : ℝ) with hω
  set m := ∑ x, f x ^ 2 with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP : 0 < P := by linarith [hR.R_ge, hR.R_le]
  have a1 : ∀ B ∈ 𝓑, blockVar B (fun x => τ x * f x) ≤
      2 * (∑ c ∈ N, (P * (δ / 50) ^ 2 * edgeSum h B (v c) + 2 * ω ^ 2 * ∑ x ∈ B, v c x ^ 2)) +
        2 * (δ / 4) ^ 2 * ∑ x ∈ B, f x ^ 2 := by
    intro B hm'
    refine (blockVar_glue N θ B (η := δ / 4) (fun x _ => hθ x) (hosc B hm') _).trans ?_
    have e : ∑ x ∈ B, (τ x * f x) ^ 2 = ∑ x ∈ B, f x ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [mul_pow, hτ, one_mul]
    rw [e]
    refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c hc => ?_) zero_le_two)
      le_rfl
    obtain ⟨s1, s2, s3⟩ := h1 c hc B hm'
    rw [average_congr s1 fun x hx => (s2 x hx).1]
    exact blockVar_mul_le hR hB hm' (w c) (v c) (fun x hx => (s2 x hx).2) s3
  refine (Finset.sum_le_sum a1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, average_sum_blocks hB,
    Finset.sum_comm]
  have a2 : ∑ c ∈ N, ∑ B ∈ 𝓑, (P * (δ / 50) ^ 2 * edgeSum h B (v c) +
      2 * ω ^ 2 * ∑ x ∈ B, v c x ^ 2) ≤ P * (δ / 50) ^ 2 * (24 * R * P ^ 3 * m) +
        2 * ω ^ 2 * (P * m) := by
    have : ∀ c ∈ N, ∑ B ∈ 𝓑, (P * (δ / 50) ^ 2 * edgeSum h B (v c) +
        2 * ω ^ 2 * ∑ x ∈ B, v c x ^ 2) = P * (δ / 50) ^ 2 * (∑ B ∈ 𝓑, edgeSum h B (v c)) +
          2 * ω ^ 2 * ∑ x, v c x ^ 2 := fun c _ => by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, average_sum_blocks hB]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    gcongr
  have := mul_le_mul_of_nonneg_right (average_rows hR.R_ge hR.R_le hδ) hm0
  nlinarith

/-! ### The signal -/

omit [NeZero l] in
/-- The sum of products over a block split into deviations and means. -/
private theorem average_split (B : Finset (Site l)) (a b : Site l → ℝ) {α β : ℝ}
    (sa : ∑ y ∈ B, a y = B.card * α) (sb : ∑ y ∈ B, b y = B.card * β) :
    ∑ x ∈ B, a x * b x = (∑ x ∈ B, (a x - α) * (b x - β)) + B.card * (α * β) := by
  have e : ∀ x ∈ B, (a x - α) * (b x - β) = a x * b x - a x * β - α * b x + α * β :=
    fun x _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sa, sb, Finset.sum_const,
    nsmul_eq_mul]
  ring

/-- The modulus of a complex number from its parts. -/
private theorem average_norm (X Y : ℝ) : ‖(⟨X, Y⟩ : ℂ)‖ = Real.sqrt (X ^ 2 + Y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_mk]; ring_nf

omit [NeZero l] in
/-- `|∑_B (a + ib)²| ≥ ∑_B (a² + b²) - 2 (var a + var b)`, §69.2 [ss:limit:2], item 2. -/
private theorem average_block_sq (B : Finset (Site l)) (a b : Site l → ℝ) :
    (∑ x ∈ B, (a x ^ 2 + b x ^ 2)) - 2 * (blockVar B a + blockVar B b) ≤
      Real.sqrt ((∑ x ∈ B, (b x ^ 2 - a x ^ 2)) ^ 2 + (2 * ∑ x ∈ B, a x * b x) ^ 2) := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp [blockVar]
  have hc : (0 : ℝ) < B.card := by exact_mod_cast hne.card_pos
  obtain ⟨α, hα⟩ : ∃ α, α = (∑ y ∈ B, a y) / B.card := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (∑ y ∈ B, b y) / B.card := ⟨_, rfl⟩
  have sa : ∑ y ∈ B, a y = B.card * α := by rw [hα]; field_simp
  have sb : ∑ y ∈ B, b y = B.card * β := by rw [hβ]; field_simp
  have ha : blockVar B a = ∑ x ∈ B, (a x - α) * (a x - α) := by
    unfold blockVar; rw [← hα]; exact Finset.sum_congr rfl fun _ _ => sq _
  have hb : blockVar B b = ∑ x ∈ B, (b x - β) * (b x - β) := by
    unfold blockVar; rw [← hβ]; exact Finset.sum_congr rfl fun _ _ => sq _
  have A0 : 0 ≤ blockVar B a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have B0 : 0 ≤ blockVar B b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have va := average_split B a a sa sa
  have vb := average_split B b b sb sb
  have vab := average_split B a b sa sb
  have hr2 : (∑ x ∈ B, (a x - α) * (b x - β)) ^ 2 ≤ blockVar B a * blockVar B b := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
    unfold blockVar; rw [← hα, ← hβ]
  rw [← ha] at va
  rw [← hb] at vb
  simp only [sq (a _), sq (b _), Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [va, vb, vab]
  generalize blockVar B a = A at *
  generalize blockVar B b = D at *
  generalize ∑ x ∈ B, (a x - α) * (b x - β) = r at *
  generalize (B.card : ℝ) = c at *
  rw [← average_norm]
  have e : (⟨D + c * (β * β) - (A + c * (α * α)), 2 * (r + c * (α * β))⟩ : ℂ) =
      ⟨c * (β ^ 2 - α ^ 2), 2 * c * α * β⟩ - ⟨A - D, -(2 * r)⟩ := by
    apply Complex.ext
    · simp only [Complex.sub_re]; ring
    · simp only [Complex.sub_im]; ring
  have n1 : ‖(⟨c * (β ^ 2 - α ^ 2), 2 * c * α * β⟩ : ℂ)‖ = c * (α ^ 2 + β ^ 2) := by
    rw [average_norm, show (c * (β ^ 2 - α ^ 2)) ^ 2 + (2 * c * α * β) ^ 2 =
      (c * (α ^ 2 + β ^ 2)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have n2 : ‖(⟨A - D, -(2 * r)⟩ : ℂ)‖ ≤ A + D := by
    rw [average_norm]
    refine Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  rw [e]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [n1]
  nlinarith

/-- A unit eigenvector with eigenvalue at most `T` has energy at most `T`. -/
private theorem average_eigen {sg h v T : ℝ} {Z U f : Site l → ℝ} (hf : ∑ x, f x ^ 2 = 1)
    (hv : v ≤ T) (ef : (gapK sg h Z U).mulVec (fun x => (f x : ℂ)) = (v : ℂ) • fun x => (f x : ℂ)) :
    LowForm sg h Z U T f := by
  unfold LowForm
  rw [ef, Complex.re_sum]
  have : ∀ x, (star (f x : ℂ) * ((v : ℂ) • fun x => (f x : ℂ)) x).re = v * f x ^ 2 := fun x => by
    have e : star (f x : ℂ) * ((v : ℂ) • fun x => (f x : ℂ)) x = ((v * f x ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [e, Complex.ofReal_re]
  rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.mul_sum, hf]
  linarith

/-- **The signal, §69.2 [ss:limit:2], item 2.** On the good event, for a real orthonormal pair of
eigenvectors with eigenvalues at most `R + 1`, the sum over the blocks of
`|∂_B Δ|² + 4 |⟨f, A_B g⟩|²` is at least `s⁻²`, with `A_B = -diag(e_B) / h`. -/
theorem block_signal {h R P : ℝ} (hR : GapRange h R P l) {𝓑 : Finset (Finset (Site l))}
    (hB : IsBlocks h P 𝓑) {sg : ℝ} (hsg : IsEdgeSign sg) {Z U : Site l → ℝ} (hZ : ∀ x, |Z x| ≤ R)
    (hU : PatchBound h P U) (f g : Site l → ℝ) (hf : ∑ x, f x ^ 2 = 1) (hg : ∑ x, g x ^ 2 = 1)
    (hfg : ∑ x, f x * g x = 0) {v w : ℝ} (hv : v ≤ R + 1) (hw : w ≤ R + 1)
    (ef : (gapK sg h Z U).mulVec (fun x => (f x : ℂ)) = (v : ℂ) • fun x => (f x : ℂ))
    (eg : (gapK sg h Z U).mulVec (fun x => (g x : ℂ)) = (w : ℂ) • fun x => (g x : ℂ)) :
    ((l * h) ^ 2)⁻¹ ≤ ∑ B ∈ 𝓑, pairSignal (fun x => -(blockVec B x / h)) f g := by
  obtain ⟨τ, hτ, hav⟩ := block_average hR hB hsg
  have ha := hav Z U hZ hU f (average_eigen hf hv ef)
  have hb := hav Z U hZ hU g (average_eigen hg hw eg)
  rw [hf, mul_one] at ha
  rw [hg, mul_one] at hb
  have hh := hR.h_pos
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  -- the block moduli
  let Q : Finset (Site l) → ℝ := fun B =>
    Real.sqrt ((∑ x ∈ B, (g x ^ 2 - f x ^ 2)) ^ 2 + (2 * ∑ x ∈ B, f x * g x) ^ 2)
  have hQ : 1 ≤ ∑ B ∈ 𝓑, Q B := by
    have h1 : ∀ B ∈ 𝓑, (∑ x ∈ B, (f x ^ 2 + g x ^ 2)) -
        2 * (blockVar B (fun x => τ x * f x) + blockVar B fun x => τ x * g x) ≤ Q B := by
      intro B _
      have := average_block_sq B (fun x => τ x * f x) fun x => τ x * g x
      have e1 : ∀ x, (τ x * f x) ^ 2 = f x ^ 2 := fun x => by rw [mul_pow, hτ, one_mul]
      have e2 : ∀ x, (τ x * g x) ^ 2 = g x ^ 2 := fun x => by rw [mul_pow, hτ, one_mul]
      have e3 : ∀ x, τ x * f x * (τ x * g x) = f x * g x := fun x => by
        linear_combination (f x * g x) * hτ x
      simpa only [e1, e2, e3] using this
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, average_sum_blocks hB,
      Finset.sum_add_distrib, hf, hg] at h2
    linarith
  -- the weight of a block
  let q : Finset (Site l) → ℝ := fun B => B.card * (1 - B.card / (l : ℝ) ^ 2)
  have hq : ∀ B ∈ 𝓑, 0 < q B := by
    intro B hm
    have h1 := hB.half B hm
    have h2 := hB.size B hm
    have hc : (0 : ℝ) < B.card := by
      by_contra h0
      have : (B.card : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
      rw [this, Real.sqrt_zero, mul_zero, mul_zero] at h2
      have : 0 < P⁻¹ ^ 3 := by
        have : 0 < P := by linarith [hR.R_ge, hR.R_le]
        positivity
      linarith
    have h3 : (2 : ℝ) * B.card ≤ (l : ℝ) ^ 2 := by exact_mod_cast h1
    have h4 : (B.card : ℝ) / (l : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact mul_pos hc (by linarith)
  have hsig : ∀ B ∈ 𝓑, pairSignal (fun x => -(blockVec B x / h)) f g = Q B ^ 2 / (h ^ 2 * q B) := by
    intro B hm
    have hlin : ∀ p : Site l → ℝ, ∑ x, p x = 0 →
        ∑ x, -(blockVec B x / h) * p x = -(∑ x ∈ B, p x) / (h * Real.sqrt (q B)) := by
      intro p hp
      have e : ∀ x, -(blockVec B x / h) * p x = -((if x ∈ B then p x else 0) -
          B.card / (l : ℝ) ^ 2 * p x) / (h * Real.sqrt (q B)) := fun x => by
        unfold blockVec
        split_ifs
        · simp only [q]; field_simp
        · simp only [q]; field_simp; ring
      rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_div, Finset.sum_neg_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hp, mul_zero, sub_zero, Finset.sum_ite_mem,
        Finset.univ_inter]
    unfold pairSignal
    rw [hlin _ (by rw [Finset.sum_sub_distrib, hf, hg, sub_self])]
    simp only [mul_assoc]
    rw [hlin _ hfg]
    simp only [Q]
    rw [Real.sq_sqrt (by positivity), div_pow, div_pow, mul_pow, Real.sq_sqrt (hq B hm).le]
    ring
  rw [Finset.sum_congr rfl hsig]
  have hsum : ∑ B ∈ 𝓑, h ^ 2 * q B ≤ (l * h) ^ 2 := by
    have h1 : ∀ B ∈ 𝓑, h ^ 2 * q B ≤ h ^ 2 * ∑ x ∈ B, (1 : ℝ) := by
      intro B _
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_) (sq_nonneg _)
      have : 0 ≤ (B.card : ℝ) / (l : ℝ) ^ 2 := by positivity
      linarith
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [← Finset.mul_sum, average_sum_blocks hB, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast; ring
  have hne : 𝓑.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.1 h0, Finset.sum_empty] at hQ
    linarith
  have hpos : 0 < ∑ B ∈ 𝓑, h ^ 2 * q B :=
    Finset.sum_pos (fun B hm => mul_pos (by positivity) (hq B hm)) hne
  refine le_trans ?_ (Finset.sq_sum_div_le_sum_sq_div 𝓑 Q
    fun B hm => mul_pos (by positivity) (hq B hm))
  rw [inv_eq_one_div]
  exact div_le_div₀ (by positivity) (by nlinarith) hpos hsum

end AndersonEdge
