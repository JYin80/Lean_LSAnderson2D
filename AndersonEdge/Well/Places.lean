module

public import AndersonEdge.Exposure.PinTile
public import AndersonEdge.Removal.TileChart
public import AndersonEdge.Well.Frame

/-!
# The frame of the tile at bounded shifted energy

The parameters of the tile of §60.4 [ss:well:4] in the chart of precision `k²`: only the fine
regime of §44.2 occurs. The places of the pins, for energies on both sides of four, and the
positions of the sites of the core in a tile with `q` sites per unit.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Well

open Packet

/-! ### The sizes of the tile -/

/-- The logarithm of the number `q = ⌈e^{Ak}⌉` of sites per unit is at most `A k + 1`. -/
private theorem places_log {A k : ℝ} (hA : 0 < A) (hk : 0 ≤ k) :
    Real.log (meshInv A k) ≤ A * k + 1 := by
  have h0 : (0 : ℝ) < meshInv A k := by exact_mod_cast Nat.ceil_pos.2 (Real.exp_pos (A * k))
  have h1 : (meshInv A k : ℝ) ≤ Real.exp (A * k) + 1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have h2 : 1 ≤ Real.exp (A * k) := Real.one_le_exp (by positivity)
  have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.log_le_iff_le_exp h0, Real.exp_add]
  nlinarith

/-- The number `q = ⌈e^{Ak}⌉` of sites per unit exceeds every power of `k`. -/
private theorem places_poly {A : ℝ} (hA : 0 < A) (r : ℝ) :
    ∀ᶠ k : ℝ in Filter.atTop, k ^ r ≤ meshInv A k := by
  have hlim : Filter.Tendsto (fun k : ℝ => k ^ r * Real.exp (-A * k)) Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r A hA
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos), Filter.eventually_gt_atTop 0] with k h1 hk
  refine le_trans ?_ (Nat.le_ceil (Real.exp (A * k)))
  have : Real.exp (-A * k) * Real.exp (A * k) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (A * k), Real.rpow_pos_of_pos hk r]

/-- The numbers `K_ch` and `n₀` of §44.2 in the tile of §60: `v = k²` and `√M = q`. -/
private theorem places_chart {A k u a₀ Bch CΘ C₀ : ℝ} (hk : 0 < k) :
    (nearTile A k u a₀ Bch CΘ C₀).chartK = k ^ (24 * Bch) ∧
      (nearTile A k u a₀ Bch CΘ C₀).chartN = ⌊(meshInv A k : ℝ) * k ^ (-(48 * Bch))⌋₊ := by
  have hK : (nearTile A k u a₀ Bch CΘ C₀).chartK = k ^ (24 * Bch) := by
    unfold TileScale.chartK nearTile
    dsimp only
    rw [← Real.rpow_natCast_mul hk.le]
    exact congrArg (k ^ ·) (by push_cast; ring)
  refine ⟨hK, ?_⟩
  unfold TileScale.chartN
  rw [hK]
  simp only [nearTile]
  rw [Real.sqrt_sq (Nat.cast_nonneg _), ← Real.rpow_mul hk.le,
    show 24 * Bch * -2 = -(48 * Bch) by ring]

/-- The distance of the energy of the tile from four, in the unit of the variance. -/
private theorem places_gap {q : ℝ} (hq : 0 < q) (u : ℝ) :
    |4 - meshEnergy q⁻¹ u| * q ^ 2 = |Real.log q / (2 * Real.pi) - u| := by
  rw [meshEnergy, one_div, inv_inv,
    show 4 - (4 + q⁻¹ ^ 2 * (Real.log q / (2 * Real.pi) - u)) =
      -(q⁻¹ ^ 2 * (Real.log q / (2 * Real.pi) - u)) by ring,
    abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]
  field_simp

/-- The chart conditions at precision `v = k²`, §60.4 [ss:well:4]: `log M ≤ 13 v`, `|d| M ≤ 2 v`,
the fine regime, and the central square inside the core and the core inside the tile. The threshold
is uniform in `|u| ≤ k`. -/
theorem near_regime (A Bch : ℝ) (hA : 0 < A) (hB : 0 < Bch) : ∃ k₀ : ℝ, 1 ≤ k₀ ∧
    ∀ k u a₀ CΘ C₀ : ℝ, k₀ ≤ k → |u| ≤ k →
      let s := nearTile A k u a₀ Bch CΘ C₀
      s.IsFine ∧ Real.log s.M ≤ 13 * s.v ∧ |4 - s.E| * s.M ≤ 2 * s.v ∧
        16 * s.chartN ≤ s.rc ∧ s.rc + 1 ≤ 100 / 2 * meshInv A k ∧
        100 / 2 * meshInv A k + s.rc + 2 ≤ 100 * meshInv A k ∧
        k ≤ 4 * (meshInv A k : ℝ) ^ 2 := by
  have h48 : ∀ᶠ k : ℝ in Filter.atTop, (2 : ℝ) ≤ k ^ (48 * Bch) :=
    (tendsto_rpow_atTop (by positivity)).eventually (Filter.eventually_ge_atTop 2)
  obtain ⟨k₁, h⟩ := Filter.eventually_atTop.1 ((places_poly hA 1).and
    ((places_poly hA (2400000 * Bch + 48 * Bch + 1)).and (h48.and
      (Filter.eventually_ge_atTop (max A 2)))))
  refine ⟨max k₁ 1, le_max_right _ _, fun k u a₀ CΘ C₀ hk hu => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h k ((le_max_left _ _).trans hk)
  have hAk : A ≤ k := (le_max_left _ _).trans h4
  have hk2 : 2 ≤ k := (le_max_right _ _).trans h4
  have hk0 : 0 < k := by linarith
  have hq : 1 ≤ meshInv A k := Nat.ceil_pos.2 (Real.exp_pos _)
  have hqR : (1 : ℝ) ≤ meshInv A k := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < meshInv A k := zero_lt_one.trans_le hqR
  have hl := places_log hA hk0.le
  have hl0 : 0 ≤ Real.log (meshInv A k) := Real.log_natCast_nonneg _
  intro s
  obtain ⟨hK, hN⟩ : s.chartK = k ^ (24 * Bch) ∧
      s.chartN = ⌊(meshInv A k : ℝ) * k ^ (-(48 * Bch))⌋₊ := places_chart hk0
  have hM : s.M = (meshInv A k : ℝ) ^ 2 := by simp only [s, nearTile]
  have hE : s.E = meshEnergy (meshInv A k : ℝ)⁻¹ u := by simp only [s, nearTile]
  have hv : s.v = k ^ 2 := by simp only [s, nearTile]
  have hrc : s.rc = 8 * meshInv A k := by simp only [s, nearTile]
  -- `q k^{-48B}` is at least `2 k^{2400000B}` and at most `q / 2`
  have hinv : k ^ (-(48 * Bch)) = (k ^ (48 * Bch))⁻¹ := Real.rpow_neg hk0.le _
  have hbig : 2 * k ^ (2400000 * Bch) ≤ (meshInv A k : ℝ) * k ^ (-(48 * Bch)) := by
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h2
    rw [Real.rpow_add_one hk0.ne', Real.rpow_add hk0]
    have h0 : 0 ≤ k ^ (2400000 * Bch) * k ^ (48 * Bch) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hk2 h0]
  have hsmall : (meshInv A k : ℝ) * k ^ (-(48 * Bch)) ≤ (meshInv A k : ℝ) / 2 := by
    rw [hinv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hq0.le two_pos h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold TileScale.IsFine
    rw [hK, hN, ← Real.rpow_mul hk0.le, show 24 * Bch * 100000 = 2400000 * Bch by ring]
    have h5 : 1 ≤ k ^ (2400000 * Bch) := Real.one_le_rpow (by linarith) (by positivity)
    have h6 := Nat.sub_one_lt_floor ((meshInv A k : ℝ) * k ^ (-(48 * Bch)))
    linarith
  · rw [hM, hv, Real.log_pow]
    push_cast
    nlinarith
  · rw [hE, hM, hv, places_gap hq0]
    have h5 : Real.log (meshInv A k) / (2 * Real.pi) ≤ (A * k + 1) / 6 :=
      div_le_div₀ (by positivity) hl (by norm_num) (by linarith [Real.pi_gt_three])
    have h6 : 0 ≤ Real.log (meshInv A k) / (2 * Real.pi) := div_nonneg hl0 (by positivity)
    have h7 := abs_sub (Real.log (meshInv A k) / (2 * Real.pi)) u
    rw [abs_of_nonneg h6] at h7
    nlinarith
  · rw [hN, hrc]
    have h5 : 0 ≤ (meshInv A k : ℝ) * k ^ (-(48 * Bch)) := by positivity
    have h6 : 2 * ⌊(meshInv A k : ℝ) * k ^ (-(48 * Bch))⌋₊ ≤ meshInv A k := by
      have h7 := Nat.floor_le h5
      have h8 : (2 : ℝ) * ⌊(meshInv A k : ℝ) * k ^ (-(48 * Bch))⌋₊ ≤ meshInv A k := by
        linarith
      exact_mod_cast h8
    omega
  · rw [hrc]; omega
  · rw [hrc]; omega
  · rw [Real.rpow_one] at h1
    nlinarith

/-- The strength `e^{-k^{0.9}}` is far below the cutoff `k^{-C₀}`. -/
private theorem places_strength (C₀ : ℝ) :
    ∀ᶠ k : ℝ in Filter.atTop, 4 * Real.exp (-k ^ (9 / 10 : ℝ)) ≤ k ^ (-C₀) := by
  have h1 : Filter.Tendsto (fun k : ℝ => k ^ (9 / 10 : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (C₀ / (9 / 10)) 1 one_pos).comp h1
  filter_upwards [h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
    Filter.eventually_gt_atTop 0] with k h3 hk
  have h4 : (k ^ (9 / 10 : ℝ)) ^ (C₀ / (9 / 10)) * Real.exp (-1 * k ^ (9 / 10 : ℝ)) < 1 / 4 := h3
  rw [← Real.rpow_mul hk.le, show (9 / 10 : ℝ) * (C₀ / (9 / 10)) = C₀ by ring, neg_one_mul] at h4
  have h5 := Real.rpow_pos_of_pos hk C₀
  rw [Real.rpow_neg hk.le, ← one_div, le_div_iff₀ h5]
  nlinarith

/-- The sizes of the tile, §60.4 [ss:well:4]: the marked mass is at most one half, the central
shifts are at most `k^{-10}` and fit into the domain `v^{-2C}` of the chart, `v = k²`, and the
strength is far below the cutoff. -/
theorem near_sizes (A C C₀ : ℝ) (hC : 0 ≤ C) (hC₀ : 13 ≤ C₀) (hC₀' : 4 * C + 4 ≤ C₀) :
    ∃ k₀ : ℝ, 1 ≤ k₀ ∧ ∀ k u a₀ Bch CΘ : ℝ, k₀ ≤ k →
      let s := nearTile A k u a₀ Bch CΘ C₀
      s.p * s.Λ + s.p' * s.Λ' ≤ 1 / 2 ∧ s.R ≤ k ^ (-10 : ℝ) ∧ s.R ≤ s.v ^ (-(2 * C)) ∧
        s.v ^ C * s.R ≤ k ^ (-1 : ℝ) ∧ 4 * k ^ (-C₀) ≤ s.R ∧ 4 * s.p ≤ k ^ (-C₀) := by
  have h20 : ∀ᶠ k : ℝ in Filter.atTop, (2 : ℝ) ≤ k ^ (1 / 20 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually (Filter.eventually_ge_atTop 2)
  obtain ⟨k₁, h⟩ := Filter.eventually_atTop.1
    (h20.and ((places_strength C₀).and (Filter.eventually_ge_atTop 2)))
  refine ⟨max k₁ 1, le_max_right _ _, fun k u a₀ Bch CΘ hk => ?_⟩
  obtain ⟨h1, h2, hk2⟩ := h k ((le_max_left _ _).trans hk)
  have hk0 : 0 < k := by linarith
  have hk1 : 1 ≤ k := by linarith
  intro s
  have hp : s.p = Real.exp (-k ^ (9 / 10 : ℝ)) := by simp only [s, nearTile]
  have hΛ : s.Λ = Real.exp (k ^ (17 / 20 : ℝ)) := by simp only [s, nearTile]
  have hp' : s.p' = 0 := by simp only [s, nearTile]
  have hv : s.v = k ^ 2 := by simp only [s, nearTile]
  have hR : s.R = k ^ (3 - C₀) := by
    have h0 : s.R = k ^ 3 * k ^ (-C₀) := by simp only [s, nearTile]
    rw [h0, sub_eq_add_neg, Real.rpow_add hk0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hvpow : ∀ t : ℝ, s.v ^ t = k ^ (2 * t) := fun t => by
    rw [hv, show (2 : ℝ) * t = ((2 : ℕ) : ℝ) * t by norm_num, Real.rpow_natCast_mul hk0.le]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, hΛ, hp', zero_mul, add_zero, ← Real.exp_add]
    have h3 : 1 ≤ k ^ (17 / 20 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    have h4 : k ^ (9 / 10 : ℝ) = k ^ (17 / 20 : ℝ) * k ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_add hk0]; norm_num
    have h5 : -k ^ (9 / 10 : ℝ) + k ^ (17 / 20 : ℝ) ≤ -Real.log 2 := by
      have := Real.log_two_lt_d9
      rw [h4]
      nlinarith [mul_le_mul_of_nonneg_left h1 (zero_le_one.trans h3)]
    refine (Real.exp_le_exp.2 h5).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  · rw [hR]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  · rw [hR, hvpow]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  · rw [hR, hvpow, ← Real.rpow_add hk0]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  · rw [show s.R = k ^ 3 * k ^ (-C₀) by simp only [s, nearTile]]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hk0.le _)
    have := pow_le_pow_left₀ zero_le_two hk2 3
    linarith
  · rw [hp]
    exact h2

/-! ### Cells of an interval and of the core -/

/-- The finite set `F` of pairs (start, length) is a partition of the integers in `[A, B)` into
intervals of length between `L` and `2 L`. -/
def places_IsCut (L : ℕ) (A B : ℤ) (F : Finset (ℤ × ℕ)) : Prop :=
  (∀ p ∈ F, A ≤ p.1 ∧ p.1 + p.2 ≤ B ∧ L ≤ p.2 ∧ p.2 ≤ 2 * L) ∧
    (∀ x, A ≤ x → x < B → ∃ p ∈ F, p.1 ≤ x ∧ x < p.1 + p.2) ∧
    (∀ p ∈ F, ∀ q ∈ F, ∀ x, p.1 ≤ x → x < p.1 + p.2 → q.1 ≤ x → x < q.1 + q.2 → p = q) ∧
    (F.card : ℤ) * L ≤ B - A

/-- One interval of admissible length is a partition of itself. -/
private theorem places_cut_one {L k : ℕ} (A : ℤ) (h : L ≤ k) (h' : k ≤ 2 * L) :
    places_IsCut L A (A + k) {(A, k)} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h, h']
  · intro x h1 h2
    exact ⟨_, Finset.mem_singleton_self _, h1, h2⟩
  · simp only [Finset.mem_singleton]
    rintro p rfl q rfl _ _ _ _ _
    rfl
  · simp [h]

/-- Partitions of two adjacent intervals give a partition of their union. -/
private theorem places_cut_union {L : ℕ} {A B C : ℤ} {F G : Finset (ℤ × ℕ)}
    (hF : places_IsCut L A B F) (hG : places_IsCut L B C G) (hAB : A ≤ B) (hBC : B ≤ C) :
    places_IsCut L A C (F ∪ G) := by
  obtain ⟨f1, f2, f3, f4⟩ := hF
  obtain ⟨g1, g2, g3, g4⟩ := hG
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · have := f1 p hp; omega
    · have := g1 p hp; omega
  · intro x h1 h2
    rcases lt_or_ge x B with h | h
    · obtain ⟨p, hp, h'⟩ := f2 x h1 h
      exact ⟨p, Finset.mem_union_left _ hp, h'⟩
    · obtain ⟨p, hp, h'⟩ := g2 x h h2
      exact ⟨p, Finset.mem_union_right _ hp, h'⟩
  · intro p hp q hq x h1 h2 h3 h4
    rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
    · exact f3 p hp q hq x h1 h2 h3 h4
    · have := f1 p hp; have := g1 q hq; omega
    · have := g1 p hp; have := f1 q hq; omega
    · exact g3 p hp q hq x h1 h2 h3 h4
  · have h : ((F ∪ G).card : ℤ) ≤ F.card + G.card := by exact_mod_cast Finset.card_union_le F G
    nlinarith [mul_le_mul_of_nonneg_right h (Int.natCast_nonneg L)]

/-- Every interval of at least `L` integers has a partition. -/
private theorem places_cut_exists {L : ℕ} (hL : 0 < L) (k : ℕ) (hk : L ≤ k) (A : ℤ) :
    ∃ F, places_IsCut L A (A + k) F := by
  induction k using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    rcases le_or_gt k (2 * L) with h | h
    · exact ⟨_, places_cut_one A hk h⟩
    · obtain ⟨F, hF⟩ := ih (k - L) (by omega) (by omega) (A + L)
      have e : A + (L : ℤ) + ((k - L : ℕ) : ℤ) = A + k := by omega
      rw [e] at hF
      exact ⟨_, places_cut_union (places_cut_one A le_rfl (by omega)) hF (by omega) (by omega)⟩

/-- A partition of `[-r, r]` that has the interval `[-c, c]` as a member and does not cross the
ends of `[-m, m]`. -/
private theorem places_cut_core {c m r L : ℕ} (hL : L = 2 * c + 1) (hm : c + L ≤ m)
    (hr : m + L ≤ r) :
    ∃ F, places_IsCut L (-r) (r + 1) F ∧ ((-c : ℤ), L) ∈ F ∧
      ∀ p ∈ F, (-(m : ℤ) ≤ p.1 ∧ p.1 + p.2 ≤ m + 1) ∨ p.1 + p.2 ≤ -(m : ℤ) ∨ (m : ℤ) + 1 ≤ p.1 := by
  have h0 : 0 < L := by omega
  obtain ⟨F₁, h1⟩ := places_cut_exists h0 (r - m) (by omega) (-r)
  obtain ⟨F₂, h2⟩ := places_cut_exists h0 (m - c) (by omega) (-m)
  have h3 := places_cut_one (L := L) (-c) le_rfl (by omega)
  obtain ⟨F₄, h4⟩ := places_cut_exists h0 (m - c) (by omega) (c + 1)
  obtain ⟨F₅, h5⟩ := places_cut_exists h0 (r - m) (by omega) (m + 1)
  rw [show (-r : ℤ) + ((r - m : ℕ) : ℤ) = -m by omega] at h1
  rw [show (-m : ℤ) + ((m - c : ℕ) : ℤ) = -c by omega] at h2
  rw [show (-c : ℤ) + (L : ℤ) = c + 1 by omega] at h3
  rw [show (c + 1 : ℤ) + ((m - c : ℕ) : ℤ) = m + 1 by omega] at h4
  rw [show (m + 1 : ℤ) + ((r - m : ℕ) : ℤ) = r + 1 by omega] at h5
  refine ⟨F₁ ∪ (F₂ ∪ ({((-c : ℤ), L)} ∪ (F₄ ∪ F₅))),
    places_cut_union h1 (places_cut_union h2 (places_cut_union h3
      (places_cut_union h4 h5 (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega), by simp, ?_⟩
  intro p hp
  simp only [Finset.mem_union, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp | hp | hp
  · have := h1.1 p hp; omega
  · have := h2.1 p hp; omega
  · subst hp
    refine Or.inl ⟨?_, ?_⟩
    · change -(m : ℤ) ≤ -c
      omega
    · change (-c : ℤ) + L ≤ m + 1
      omega
  · have := h4.1 p hp; omega
  · have := h5.1 p hp; omega

/-! ### Centred coordinates of the core -/

section Torus

variable {r : ℕ}

/-- The least representative on a side of `2 r + 1` sites lies in `[-r, r]`. -/
private theorem places_val (x : ZMod (2 * r + 1)) :
    -(r : ℤ) ≤ x.valMinAbs ∧ x.valMinAbs ≤ r := by
  have h := ZMod.valMinAbs_mem_Ioc x
  simp only [Set.mem_Ioc] at h
  omega

/-- An integer of `[-r, r]` is the least representative of its class. -/
private theorem places_val_cast {c : ℤ} (h : -(r : ℤ) ≤ c) (h' : c ≤ r) :
    ((c : ZMod (2 * r + 1))).valMinAbs = c := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  simp only [Set.mem_Ioc]
  omega

/-- A lower bound of the cyclic distance from the centred coordinates. -/
private theorem places_cyc (x y : ZMod (2 * r + 1)) {t : ℕ}
    (h : (t : ℤ) ≤ |x.valMinAbs - y.valMinAbs|)
    (h' : (t : ℤ) + |x.valMinAbs - y.valMinAbs| ≤ 2 * r + 1) : t ≤ cyclicDist x y := by
  have hx := places_val x
  have hy := places_val y
  have key : ∀ a b : ZMod (2 * r + 1), ((a - b).val : ℤ) =
      if b.valMinAbs ≤ a.valMinAbs then a.valMinAbs - b.valMinAbs
      else a.valMinAbs - b.valMinAbs + (2 * r + 1) := by
    intro a b
    have ha := places_val a
    have hb := places_val b
    have e : a - b = ((a.valMinAbs - b.valMinAbs : ℤ) : ZMod (2 * r + 1)) := by
      rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
    split_ifs with hab
    · rw [e, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
    · rw [e, ZMod.val_intCast, ← Int.add_emod_right, Int.emod_eq_of_lt (by push_cast; omega)
        (by push_cast; omega)]
      push_cast
      ring
  have h1 := key x y
  have h2 := key y x
  unfold cyclicDist
  rw [le_min_iff]
  rcases abs_cases (x.valMinAbs - y.valMinAbs) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h h' <;>
    split_ifs at h1 h2 <;> omega

/-- The cyclic distance to the origin is at most the modulus of the centred coordinate. -/
private theorem places_cyc_zero (x : ZMod (2 * r + 1)) :
    (cyclicDist x 0 : ℤ) ≤ |x.valMinAbs| := by
  have hx := places_val x
  have e : x = ((x.valMinAbs : ℤ) : ZMod (2 * r + 1)) := by rw [ZMod.coe_valMinAbs]
  have e' : -x = ((-x.valMinAbs : ℤ) : ZMod (2 * r + 1)) := by
    rw [Int.cast_neg, ZMod.coe_valMinAbs]
  unfold cyclicDist
  rw [sub_zero, zero_sub]
  rcases abs_cases x.valMinAbs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
  · have : (x.val : ℤ) = x.valMinAbs := by
      conv_lhs => rw [e]
      rw [ZMod.val_intCast, Int.emod_eq_of_lt h' (by push_cast; omega)]
    have := min_le_left x.val (-x).val
    omega
  · have : ((-x).val : ℤ) = -x.valMinAbs := by
      rw [e', ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
    have := min_le_right x.val (-x).val
    omega

/-- The sites of a rectangle that does not cross the boundary of the core, in centred
coordinates. -/
private theorem places_mem_box {p q : ℤ × ℕ} (hp : -(r : ℤ) ≤ p.1) (hp' : p.1 + p.2 ≤ r + 1)
    (hq : -(r : ℤ) ≤ q.1) (hq' : q.1 + q.2 ≤ r + 1) (x : Site (2 * r + 1)) :
    x ∈ latBox ((p.1 : ZMod (2 * r + 1)), (q.1 : ZMod (2 * r + 1))) p.2 q.2 ↔
      (p.1 ≤ x.1.valMinAbs ∧ x.1.valMinAbs < p.1 + p.2) ∧
        (q.1 ≤ x.2.valMinAbs ∧ x.2.valMinAbs < q.1 + q.2) := by
  simp only [latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨s, t, ⟨hs, ht⟩, rfl⟩
    have e1 : ((p.1 : ZMod (2 * r + 1)) + (s : ZMod (2 * r + 1))).valMinAbs = p.1 + s := by
      rw [← places_val_cast (r := r) (c := p.1 + s) (by omega) (by omega)]
      push_cast
      rfl
    have e2 : ((q.1 : ZMod (2 * r + 1)) + (t : ZMod (2 * r + 1))).valMinAbs = q.1 + t := by
      rw [← places_val_cast (r := r) (c := q.1 + t) (by omega) (by omega)]
      push_cast
      rfl
    simp only [e1, e2]
    omega
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨(x.1.valMinAbs - p.1).toNat, (x.2.valMinAbs - q.1).toNat, ⟨by omega, by omega⟩, ?_⟩
    have e : ∀ (z : ZMod (2 * r + 1)) (a : ℤ), a ≤ z.valMinAbs →
        (a : ZMod (2 * r + 1)) + (((z.valMinAbs - a).toNat : ℕ) : ZMod (2 * r + 1)) = z := by
      intro z a ha
      have : (((z.valMinAbs - a).toNat : ℕ) : ZMod (2 * r + 1)) =
          ((((z.valMinAbs - a).toNat : ℕ) : ℤ) : ZMod (2 * r + 1)) := by push_cast; rfl
      rw [this, Int.toNat_of_nonneg (by omega), Int.cast_sub, ZMod.coe_valMinAbs]
      ring
    exact Prod.ext (e _ _ h1) (e _ _ h3)

/-- A site at distance at least `t` from both ends of an interval of the core is at distance at
least `t` from the sites outside the interval, also around the torus. -/
private theorem places_far {p : ℤ × ℕ} (hp : -(r : ℤ) ≤ p.1) (hp' : p.1 + p.2 ≤ r + 1) {t : ℕ}
    {x y : ZMod (2 * r + 1)} (h : p.1 + t ≤ x.valMinAbs + 1) (h' : x.valMinAbs + t ≤ p.1 + p.2)
    (hy : ¬ (p.1 ≤ y.valMinAbs ∧ y.valMinAbs < p.1 + p.2)) : t ≤ cyclicDist x y := by
  have hy' := places_val y
  refine places_cyc x y ?_ ?_
  · rcases abs_cases (x.valMinAbs - y.valMinAbs) with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  · rcases abs_cases (x.valMinAbs - y.valMinAbs) with ⟨e, _⟩ | ⟨e, _⟩ <;> omega

end Torus

/-! ### The places of the pins -/

/-- The cells and pins of the core in units of the lattice: the sides are between `L = 2 c + 1` and
`2 L`, and all distances of the pins are at least `t`, `2 t ≤ c + 1`. -/
private theorem places_cells {N c m r L t : ℕ} (hN : N = 2 * r + 1) (hL : L = 2 * c + 1)
    (hm : c + L ≤ m) (hr : m + L ≤ r) (ht : 2 * t ≤ c + 1) (ht0 : 0 < t) :
    ∃ (Q : Finset (Site N)) (B : ℕ) (a : Fin B → Site N) (m₁ m₂ : Fin B → ℕ)
      (S : Finset (Fin B)), (∃ k : ℕ, Q.card ≤ k * k ∧ k * L ≤ 2 * r + 1) ∧
      (∀ x, ∃ i, x ∈ latBox (a i) (m₁ i) (m₂ i)) ∧
      (∀ i j, i ≠ j → Disjoint (latBox (a i) (m₁ i) (m₂ i)) (latBox (a j) (m₁ j) (m₂ j))) ∧
      (∀ x : Site N, (|x.1.valMinAbs| ≤ m ∧ |x.2.valMinAbs| ≤ m) ↔
        ∃ i ∈ S, x ∈ latBox (a i) (m₁ i) (m₂ i)) ∧
      (∀ i, L ≤ m₁ i ∧ m₁ i ≤ 2 * L ∧ L ≤ m₂ i ∧ m₂ i ≤ 2 * L) ∧
      (∀ i, ∃! p, p ∈ latBox (a i) (m₁ i) (m₂ i) ∧ p ∈ Q) ∧
      (∀ i, ∀ p ∈ latBox (a i) (m₁ i) (m₂ i), p ∈ Q ∨ p = 0 →
        ∀ y ∉ latBox (a i) (m₁ i) (m₂ i), t ≤ torusDist p y) ∧
      (∀ i, 2 * ((cen (a i)).1 + m₁ i) ≤ 2 * r + 2 ∧ 2 * ((cen (a i)).2 + m₂ i) ≤ 2 * r + 2) ∧
      (∀ z ∈ Q, t ≤ torusDist z 0 ∧ torusDist z 0 + t ≤ r + 1) ∧
      ∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → t ≤ torusDist z z' := by
  subst hN
  classical
  obtain ⟨F, ⟨f1, f2, f3, f4⟩, fc, fm⟩ := places_cut_core hL hm hr
  set o : ℤ × ℕ := ((-c : ℤ), L) with ho
  have o1 : o.1 = -c := rfl
  have o2 : o.2 = L := rfl
  let G := F ×ˢ F
  let e : Fin G.card ≃ G := G.equivFin.symm
  let pin : (ℤ × ℕ) × (ℤ × ℕ) → ℤ × ℤ := fun w =>
    if w = (o, o) then ((t : ℤ), 0)
    else (w.1.1 + ((w.1.2 / 2 : ℕ) : ℤ), w.2.1 + ((w.2.2 / 2 : ℕ) : ℤ))
  let ps : (ℤ × ℕ) × (ℤ × ℕ) → Site (2 * r + 1) := fun w => (((pin w).1 : ℤ), ((pin w).2 : ℤ))
  let bx : (ℤ × ℕ) × (ℤ × ℕ) → Finset (Site (2 * r + 1)) := fun w =>
    latBox ((w.1.1 : ZMod (2 * r + 1)), (w.2.1 : ZMod (2 * r + 1))) w.1.2 w.2.2
  have hG : ∀ w ∈ G, w.1 ∈ F ∧ w.2 ∈ F := fun w hw => Finset.mem_product.1 hw
  have hbx : ∀ w ∈ G, ∀ x, x ∈ bx w ↔ (w.1.1 ≤ x.1.valMinAbs ∧ x.1.valMinAbs < w.1.1 + w.1.2) ∧
      (w.2.1 ≤ x.2.valMinAbs ∧ x.2.valMinAbs < w.2.1 + w.2.2) := by
    intro w hw x
    have h1 := f1 _ (hG w hw).1
    have h2 := f1 _ (hG w hw).2
    exact places_mem_box h1.1 h1.2.1 h2.1 h2.2.1 x
  have huniq : ∀ w ∈ G, ∀ w' ∈ G, ∀ x, x ∈ bx w → x ∈ bx w' → w = w' := by
    intro w hw w' hw' x h h'
    rw [hbx w hw] at h
    rw [hbx w' hw'] at h'
    exact Prod.ext (f3 _ (hG w hw).1 _ (hG w' hw').1 _ h.1.1 h.1.2 h'.1.1 h'.1.2)
      (f3 _ (hG w hw).2 _ (hG w' hw').2 _ h.2.1 h.2.2 h'.2.1 h'.2.2)
  -- The margins of the pins.
  have hpin : ∀ w ∈ G, (w.1.1 + t ≤ (pin w).1 + 1 ∧ (pin w).1 + t ≤ w.1.1 + w.1.2) ∧
      (w.2.1 + t ≤ (pin w).2 + 1 ∧ (pin w).2 + t ≤ w.2.1 + w.2.2) := by
    intro w hw
    have h1 := f1 _ (hG w hw).1
    have h2 := f1 _ (hG w hw).2
    by_cases h : w = (o, o)
    · simp only [pin, ite_eq_left h]
      rw [h]
      simp only [o1, o2]
      omega
    · simp only [pin, ite_eq_right h]
      omega
  have hval : ∀ w ∈ G, (ps w).1.valMinAbs = (pin w).1 ∧ (ps w).2.valMinAbs = (pin w).2 := by
    intro w hw
    have h1 := f1 _ (hG w hw).1
    have h2 := f1 _ (hG w hw).2
    have h3 := hpin w hw
    exact ⟨places_val_cast (by omega) (by omega), places_val_cast (by omega) (by omega)⟩
  have hin : ∀ w ∈ G, ps w ∈ bx w := by
    intro w hw
    have h3 := hpin w hw
    rw [hbx w hw, (hval w hw).1, (hval w hw).2]
    omega
  -- The distance to the outside of the cell.
  have hfar : ∀ w ∈ G, ∀ x : Site (2 * r + 1), x = ps w ∨ (x = 0 ∧ w = (o, o)) →
      ∀ y ∉ bx w, t ≤ torusDist x y := by
    intro w hw x hx y hy
    have h1 := f1 _ (hG w hw).1
    have h2 := f1 _ (hG w hw).2
    have hm' : (w.1.1 + t ≤ x.1.valMinAbs + 1 ∧ x.1.valMinAbs + t ≤ w.1.1 + w.1.2) ∧
        (w.2.1 + t ≤ x.2.valMinAbs + 1 ∧ x.2.valMinAbs + t ≤ w.2.1 + w.2.2) := by
      rcases hx with rfl | ⟨rfl, rfl⟩
      · rw [(hval w hw).1, (hval w hw).2]
        exact hpin w hw
      · simp only [Prod.fst_zero, Prod.snd_zero, ZMod.valMinAbs_zero, o1, o2]
        omega
    rw [hbx w hw, not_and_or] at hy
    rw [torusDist, le_max_iff]
    rcases hy with hy | hy
    · exact Or.inl (places_far h1.1 h1.2.1 hm'.1.1 hm'.1.2 hy)
    · exact Or.inr (places_far h2.1 h2.2.1 hm'.2.1 hm'.2.2 hy)
  have hoG : (o, o) ∈ G := Finset.mem_product.2 ⟨fc, fc⟩
  have hzero : (0 : Site (2 * r + 1)) ∈ bx (o, o) := by
    rw [hbx _ hoG]
    simp only [Prod.fst_zero, Prod.snd_zero, ZMod.valMinAbs_zero, o1, o2]
    omega
  have hQ : ∀ w ∈ G, ∀ p ∈ bx w, p ∈ G.image ps → p = ps w := by
    intro w hw p hp hpQ
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hpQ
    rw [huniq w hw w' hw' _ hp (hin w' hw')]
  have hz : ∀ w ∈ G, t ≤ torusDist (ps w) 0 := by
    intro w hw
    by_cases h : w = (o, o)
    · subst h
      rw [torusDist, le_max_iff]
      left
      have e1 : (pin (o, o)).1 = t := by simp only [pin, ite_true]
      refine places_cyc _ _ ?_ ?_ <;> rw [(hval _ hw).1, e1, Prod.fst_zero, ZMod.valMinAbs_zero,
        sub_zero, abs_of_nonneg (by omega)]
      omega
    · exact hfar w hw _ (Or.inl rfl) 0 fun h0 => h (huniq _ hw _ hoG _ h0 hzero)
  refine ⟨G.image ps, G.card,
    fun i => (((e i).val.1.1 : ZMod (2 * r + 1)), ((e i).val.2.1 : ZMod _)),
    fun i => (e i).val.1.2, fun i => (e i).val.2.2,
    Finset.univ.filter fun i => (-(m : ℤ) ≤ (e i).val.1.1 ∧ (e i).val.1.1 + (e i).val.1.2 ≤ m + 1) ∧
      (-(m : ℤ) ≤ (e i).val.2.1 ∧ (e i).val.2.1 + (e i).val.2.2 ≤ m + 1),
    ⟨F.card, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (Finset.card_product F F).le
  · have : ((F.card * L : ℕ) : ℤ) ≤ ((2 * r + 1 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · intro x
    have h1 := places_val x.1
    have h2 := places_val x.2
    obtain ⟨p, hp, hp'⟩ := f2 x.1.valMinAbs h1.1 (by omega)
    obtain ⟨q, hq, hq'⟩ := f2 x.2.valMinAbs h2.1 (by omega)
    have hw : (p, q) ∈ G := Finset.mem_product.2 ⟨hp, hq⟩
    refine ⟨e.symm ⟨(p, q), hw⟩, ?_⟩
    change x ∈ bx (e (e.symm ⟨(p, q), hw⟩)).val
    rw [e.apply_symm_apply, hbx _ hw]
    exact ⟨hp', hq'⟩
  · intro i j hij
    refine Finset.disjoint_left.2 fun x hi hj => hij (e.injective (Subtype.ext ?_))
    exact huniq _ (e i).property _ (e j).property x hi hj
  · intro x
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := places_val x.1
      have h2' := places_val x.2
      rw [abs_le] at h1 h2
      obtain ⟨p, hp, hp'⟩ := f2 x.1.valMinAbs h1'.1 (by omega)
      obtain ⟨q, hq, hq'⟩ := f2 x.2.valMinAbs h2'.1 (by omega)
      have hw : (p, q) ∈ G := Finset.mem_product.2 ⟨hp, hq⟩
      have hp'' := fm p hp
      have hq'' := fm q hq
      refine ⟨e.symm ⟨(p, q), hw⟩, ?_, ?_⟩
      · rw [Finset.mem_filter, e.apply_symm_apply]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> dsimp only <;> omega
      · change x ∈ bx (e (e.symm ⟨(p, q), hw⟩)).val
        rw [e.apply_symm_apply, hbx _ hw]
        exact ⟨hp', hq'⟩
    · rintro ⟨i, hi, hx⟩
      have hi' := (Finset.mem_filter.1 hi).2
      have hx' := (hbx _ (e i).property x).1 hx
      rw [abs_le, abs_le]
      omega
  · intro i
    have h1 := f1 _ (hG _ (e i).property).1
    have h2 := f1 _ (hG _ (e i).property).2
    exact ⟨h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2⟩
  · intro i
    refine ⟨ps (e i).val, ⟨hin _ (e i).property, Finset.mem_image_of_mem _ (e i).property⟩, ?_⟩
    rintro p ⟨hp, hpQ⟩
    exact hQ _ (e i).property p hp hpQ
  · intro i p hp hpQ y hy
    refine hfar _ (e i).property p ?_ y hy
    rcases hpQ with h | h
    · exact Or.inl (hQ _ (e i).property p hp h)
    · refine Or.inr ⟨h, huniq _ (e i).property _ hoG p hp ?_⟩
      rw [h]
      exact hzero
  · intro i
    have h1 := f1 _ (hG _ (e i).property).1
    have h2 := f1 _ (hG _ (e i).property).2
    simp only [cen]
    rw [places_val_cast (by omega) (by omega), places_val_cast (by omega) (by omega)]
    omega
  · intro z hzQ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hzQ
    refine ⟨hz w hw, ?_⟩
    have h1 := f1 _ (hG w hw).1
    have h2 := f1 _ (hG w hw).2
    have h3 := hpin w hw
    have h4 := places_cyc_zero (ps w).1
    have h5 := places_cyc_zero (ps w).2
    rw [(hval w hw).1] at h4
    rw [(hval w hw).2] at h5
    have h6 : |(pin w).1| + t ≤ r + 1 := by
      rcases abs_cases (pin w).1 with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
    have h7 : |(pin w).2| + t ≤ r + 1 := by
      rcases abs_cases (pin w).2 with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
    have h8 : cyclicDist (ps w).1 0 + t ≤ r + 1 := by omega
    have h9 : cyclicDist (ps w).2 0 + t ≤ r + 1 := by omega
    rw [torusDist, Prod.fst_zero, Prod.snd_zero]
    omega
  · intro z hzQ z' hzQ' hne
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hzQ
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hzQ'
    refine hfar w hw _ (Or.inl rfl) _ fun h => hne ?_
    rw [huniq w hw w' hw' _ h (hin w' hw')]

/-- The places of the charts with `u = M d + log M / (4π)`, at `Bch ≥ 4` and `u ≥ 1024`, with `1156`
as the constant of the number of pins. The sign of `d` is free. -/
private theorem places_exists {Bch : ℝ} (hB : 4 ≤ Bch) {M d : ℝ} (hM : 1 < M)
    (hu : 1024 ≤ edgeU M (4 - d)) {n₀ : ℕ} (hn : edgeU M (4 - d) ^ (1200000 * Bch) ≤ n₀)
    (hn' : (n₀ : ℝ) ≤ Real.sqrt M * edgeU M (4 - d) ^ (-(24 * Bch))) :
    ∃ Q : Finset (Site (coreSide M)),
      IsCellNet M d (edgeU M (4 - d) ^ (-20 : ℝ)) {z | z ∈ Q} ∧
      (Q.card : ℝ) ≤ 1156 * edgeU M (4 - d) ^ (41 : ℝ) ∧
      packH M d ^ 2 * ((Q.card + 1) * (32 * n₀ + 1) ^ 2) ≤ edgeU M (4 - d) ^ (-60 : ℝ) ∧
      (∀ z ∈ Q, 32 * n₀ + 1 < torusDist z 0 ∧
        torusDist z 0 + 16 * n₀ + 1 ≤ ⌈8 * Real.sqrt M⌉₊) ∧
      ∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → 32 * n₀ + 1 < torusDist z z' := by
  set u := edgeU M (4 - d) with hudef
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hh : packH M d = Real.sqrt u / Real.sqrt M := by
    rw [packH, ← hudef, Real.sqrt_div hu0.le]
  set y := Real.sqrt M with hy
  set s := Real.sqrt u with hs
  set h := packH M d with hhdef
  have hy1 : 1 < y := by rw [hy, Real.lt_sqrt] <;> linarith
  have hy0 : 0 < y := by linarith
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hu1
  have hss : s * s = u := Real.mul_self_sqrt hu0.le
  have hsu : s ≤ u := by nlinarith
  have hyh : h * y = s := by rw [hh]; field_simp
  have hh0 : 0 < h := by rw [hh]; positivity
  have hn0 : 1 ≤ n₀ := by
    have : (0 : ℝ) < n₀ := (Real.rpow_pos_of_pos hu0 _).trans_le hn
    exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn0
  -- the size of the mesh
  have hny : (n₀ : ℝ) * u ^ 96 ≤ y := by
    have h1 : u ^ (96 : ℕ) ≤ u ^ (24 * Bch) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
    calc (n₀ : ℝ) * u ^ 96 ≤ n₀ * u ^ (24 * Bch) := by gcongr
      _ ≤ y * u ^ (-(24 * Bch)) * u ^ (24 * Bch) := by gcongr
      _ = y := by rw [mul_assoc, ← Real.rpow_add hu0]; simp
  have hhn : h * n₀ * u ^ 95 ≤ 1 := by
    have h1 : h * (n₀ * u ^ 96) ≤ u :=
      (mul_le_mul_of_nonneg_left hny hh0.le).trans (hyh.trans_le hsu)
    have h2 : (h * n₀ * u ^ 95) * u ≤ 1 * u := by
      linarith [show (h * n₀ * u ^ 95) * u = h * (n₀ * u ^ 96) by ring]
    exact le_of_mul_le_mul_right h2 hu0
  have h95 : h * u ^ 95 ≤ 1 := by
    refine le_trans ?_ hhn
    have : h * u ^ 95 * 1 ≤ h * u ^ 95 * n₀ := by gcongr
    linarith [show h * n₀ * u ^ 95 = h * u ^ 95 * n₀ by ring]
  set ρ := u ^ (-20 : ℝ) with hρ
  have hρe : ρ * u ^ 20 = 1 := by
    rw [hρ, ← Real.rpow_natCast u 20, ← Real.rpow_add hu0]; norm_num
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hu0 _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
  -- `h n₀` is far below `ρ`
  have hnρ : 1024 * (h * n₀) ≤ ρ := by
    have h1 : 0 < u ^ 20 := by positivity
    refine le_of_mul_le_mul_right ?_ h1
    rw [hρe]
    refine le_trans ?_ hhn
    have h2 : u * 1 ≤ u * u ^ 74 := mul_le_mul_of_nonneg_left (one_le_pow₀ hu1) hu0.le
    have h3 : (1024 : ℝ) ≤ u ^ 75 := by
      linarith [show u * u ^ 74 = u ^ 75 by ring]
    calc 1024 * (h * n₀) * u ^ 20 ≤ u ^ 75 * (h * n₀) * u ^ 20 := by gcongr
      _ = h * n₀ * u ^ 95 := by ring
  have hhρ : 1024 * h ≤ ρ := by
    have : h * 1 ≤ h * n₀ := by gcongr
    linarith
  set c := ⌈ρ / (4 * h)⌉₊ with hc
  have hc1 : ρ / 4 ≤ h * c := by
    have := Nat.le_ceil (ρ / (4 * h))
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hc2 : h * c ≤ ρ / 4 + h := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ ρ / (4 * h) by positivity)).le
    have h2 := mul_le_mul_of_nonneg_left h1 hh0.le
    have h3 : h * (ρ / (4 * h) + 1) = ρ / 4 + h := by field_simp
    linarith
  have hcn : 64 * n₀ + 4 ≤ c := by
    have h1 : h * ((64 * n₀ + 4 : ℕ) : ℝ) ≤ h * c := by
      push_cast
      have : h * (64 * n₀ + 4) = 64 * (h * n₀) + 4 * h := by ring
      rw [this]
      linarith
    exact_mod_cast le_of_mul_le_mul_left h1 hh0
  obtain ⟨r, hr⟩ : ∃ r, r = ⌈8 * Real.sqrt M⌉₊ := ⟨_, rfl⟩
  have hcs : coreSide M = 2 * r + 1 := by rw [coreSide, hr]
  set m := ⌊4 * y⌋₊ with hm
  set L := 2 * c + 1 with hL
  have hL1 : ρ / 2 ≤ h * L := by rw [hL]; push_cast; linarith
  have hL2 : h * L ≤ ρ := by
    rw [hL]; push_cast
    linarith
  have hr1 : 8 * y ≤ r := by rw [hr]; exact Nat.le_ceil _
  have hr2 : (r : ℝ) ≤ 8 * y + 1 := by rw [hr]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hm1 : (m : ℝ) ≤ 4 * y := Nat.floor_le (by positivity)
  have hm2 : 4 * y - 1 < m := Nat.sub_one_lt_floor _
  have hLy : (L : ℝ) ≤ y := by
    refine le_of_mul_le_mul_left ?_ hh0
    rw [hyh]; linarith
  have hcy : (c : ℝ) ≤ y := by
    refine le_of_mul_le_mul_left ?_ hh0
    rw [hyh]; linarith
  have g1 : c + L ≤ m := by
    have : ((c + L : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  have g2 : m + L ≤ r := by
    have : ((m + L : ℕ) : ℝ) ≤ r := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨Q, K, a, m₁, m₂, S, ⟨k, hk1, hk2⟩, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ :=
    places_cells (N := coreSide M) (t := (c + 1) / 2) hcs hL g1 g2 (by omega) (by omega)
  have ht1 : ρ / 16 ≤ h * ((c + 1) / 2 : ℕ) := by
    have h1 : c ≤ 2 * ((c + 1) / 2) := by omega
    have h2 : (c : ℝ) ≤ 2 * ((c + 1) / 2 : ℕ) := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_left h2 hh0.le
    linarith
  have hdist : ∀ x z : Site (coreSide M), (c + 1) / 2 ≤ torusDist x z →
      ρ / 16 ≤ h * torusDist x z := fun x z hxz =>
    ht1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hxz) hh0.le)
  have hkb : (k : ℝ) ≤ 34 * s * u ^ 20 := by
    have h1 : ((k * L : ℕ) : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast hk2
    push_cast at h1
    have h2 : k * (ρ / 2) ≤ 17 * s := by
      calc k * (ρ / 2) ≤ k * (h * L) := by gcongr
        _ = h * (k * L) := by ring
        _ ≤ h * (2 * r + 1) := by gcongr
        _ ≤ h * (16 * y + 3) := mul_le_mul_of_nonneg_left (by linarith) hh0.le
        _ = 16 * s + 3 * h := by rw [← hyh]; ring
        _ ≤ 17 * s := by linarith
    calc (k : ℝ) = k * (ρ / 2) * (2 * u ^ 20) := by
          rw [show (k : ℝ) * (ρ / 2) * (2 * u ^ 20) = k * (ρ * u ^ 20) by ring, hρe, mul_one]
      _ ≤ 17 * s * (2 * u ^ 20) := by gcongr
      _ = _ := by ring
  have hu41 : u ^ (41 : ℝ) = u ^ 41 := by
    rw [← Real.rpow_natCast]; norm_num
  have hcard : (Q.card : ℝ) ≤ 1156 * u ^ (41 : ℝ) := by
    have h1 : (Q.card : ℝ) ≤ k * k := by exact_mod_cast hk1
    refine h1.trans ?_
    calc (k : ℝ) * k ≤ (34 * s * u ^ 20) * (34 * s * u ^ 20) := by gcongr
      _ = 1156 * (s * s) * u ^ 40 := by ring
      _ = 1156 * u ^ (41 : ℝ) := by rw [hss, hu41]; ring
  refine ⟨Q, ⟨?_, ?_, K, a, m₁, m₂, S, q1, q2, ?_, ?_, q5, ?_, ?_⟩, hcard, ?_, ?_, ?_⟩
  · rw [← hhdef, ← hudef]
    have h1 : u ^ (-21 : ℝ) * u ^ 21 = 1 := by
      rw [← Real.rpow_natCast u 21, ← Real.rpow_add hu0]; norm_num
    refine le_of_mul_le_mul_right ?_ (show 0 < u ^ 21 by positivity)
    rw [h1]
    refine le_trans ?_ h95
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num)) hh0.le
  · exact fun p hp => hdist _ _ (q8 p hp).1
  · intro x
    rw [← q3 x]
    simp only [innerSq, Set.mem_ofPred_eq, ← hudef, ← hhdef, ← hs, sub_zero]
    have key : ∀ b : ℤ, h * |(b : ℝ)| ≤ 4 * s ↔ |b| ≤ m := by
      intro b
      rw [← hyh, show 4 * (h * y) = h * (4 * y) by ring, mul_le_mul_iff_right₀ hh0,
        Int.abs_eq_natAbs, Nat.cast_le, hm, Nat.le_floor_iff (by positivity), Nat.cast_natAbs,
        Int.cast_abs]
    exact and_congr (key _) (key _)
  · intro i
    obtain ⟨b1, b2, b3, b4⟩ := q4 i
    have hLr : 2 * L ≤ coreSide M := by omega
    have b1' : (L : ℝ) ≤ m₁ i := by exact_mod_cast b1
    have b2' : (m₁ i : ℝ) ≤ 2 * L := by exact_mod_cast b2
    have b3' : (L : ℝ) ≤ m₂ i := by exact_mod_cast b3
    have b4' : (m₂ i : ℝ) ≤ 2 * L := by exact_mod_cast b4
    have c1 := mul_le_mul_of_nonneg_left b1' hh0.le
    have c2 := mul_le_mul_of_nonneg_left b2' hh0.le
    have c3 := mul_le_mul_of_nonneg_left b3' hh0.le
    have c4 := mul_le_mul_of_nonneg_left b4' hh0.le
    exact ⟨b2.trans hLr, b4.trans hLr, by linarith, by linarith, by linarith, by linarith⟩
  · exact fun i p hp hpQ y hy => hdist _ _ (q6 i p hp hpQ y hy)
  · intro i
    have := q7 i
    have e : ((coreSide M : ℕ) : ℤ) = 2 * r + 1 := by
      rw [hcs]; push_cast; rfl
    rw [e]
    omega
  · have hn2 : ((32 : ℝ) * n₀ + 1) ^ 2 ≤ (33 * n₀) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h60 : u ^ (-60 : ℝ) * u ^ 60 = 1 := by
      rw [← Real.rpow_natCast u 60, ← Real.rpow_add hu0]; norm_num
    refine le_of_mul_le_mul_right ?_ (show 0 < u ^ 60 by positivity)
    rw [h60]
    have h41 : (1 : ℝ) ≤ u ^ 41 := one_le_pow₀ hu1
    have hc' : (Q.card : ℝ) + 1 ≤ 1157 * u ^ 41 := by rw [hu41] at hcard; linarith
    have h3 : (1157 * 1089 : ℝ) ≤ u ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hu 3
      linarith
    calc h ^ 2 * ((Q.card + 1) * (32 * n₀ + 1) ^ 2) * u ^ 60
        ≤ h ^ 2 * ((1157 * u ^ 41) * (33 * n₀) ^ 2) * u ^ 60 := by gcongr
      _ = (1157 * 1089) * (h * n₀) ^ 2 * u ^ 101 := by ring
      _ ≤ u ^ 3 * (h * n₀) ^ 2 * u ^ 101 := by gcongr
      _ ≤ (h * n₀) ^ 2 * u ^ 190 := by
        rw [show u ^ 3 * (h * n₀) ^ 2 * u ^ 101 = (h * n₀) ^ 2 * u ^ 104 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg _)
      _ = (h * n₀ * u ^ 95) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (by positivity) hhn
  · intro z hz
    have := q8 z hz
    refine ⟨lt_of_lt_of_le (by omega) this.1, ?_⟩
    rw [← hr]
    omega
  · intro z hz z' hz' hne
    exact lt_of_lt_of_le (by omega) (q9 z hz z' hz' hne)

/-- The places of the charts for `|d| ≤ d₀`, `d = 4 - E` of either sign: one pin in each cell of a
partition of the core at the scale `u^{-20}`, whose squares of side `32 n₀ + 1` are disjoint and not
adjacent, at most `C u^41` in number and of total area at most `u^{-60}` in the unit `h⁻¹`. -/
theorem exists_pin_places' : ∃ d₀ B₁ Cq : ℝ, 0 < d₀ ∧ 0 < B₁ ∧ 0 < Cq ∧ ∀ Bch : ℝ, B₁ ≤ Bch →
    ∃ u₀ : ℝ,
    ∀ M d : ℝ, 1 < M → |d| ≤ d₀ → u₀ ≤ edgeU M (4 - d) → ∀ n₀ : ℕ,
    edgeU M (4 - d) ^ (1200000 * Bch) ≤ n₀ →
    (n₀ : ℝ) ≤ Real.sqrt M * edgeU M (4 - d) ^ (-(24 * Bch)) →
    ∃ Q : Finset (Site (coreSide M)),
      IsCellNet M d (edgeU M (4 - d) ^ (-20 : ℝ)) {z | z ∈ Q} ∧
      (Q.card : ℝ) ≤ Cq * edgeU M (4 - d) ^ (41 : ℝ) ∧
      packH M d ^ 2 * ((Q.card + 1) * (32 * n₀ + 1) ^ 2) ≤ edgeU M (4 - d) ^ (-60 : ℝ) ∧
      (∀ z ∈ Q, 32 * n₀ + 1 < torusDist z 0 ∧
        torusDist z 0 + 16 * n₀ + 1 ≤ ⌈8 * Real.sqrt M⌉₊) ∧
      ∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → 32 * n₀ + 1 < torusDist z z' := by
  refine ⟨1, 4, 1156, one_pos, by norm_num, by norm_num, fun Bch hB => ⟨1024, ?_⟩⟩
  intro M d hM _ hu n₀ hn hn'
  exact places_exists hB hM hu hn hn'

/-! ### The positions of the core in the tile -/

/-- The site of a tile of `b` units with `q` sites per unit at the position `z` of the core square
about the centre. -/
def coreAt (b q : ℕ) [NeZero b] [NeZero q] {n : ℕ} [NeZero n] (z : Site n) :
    Fin (b * q) × Fin (b * q) :=
  (Fin.ofNat (b * q) (((b / 2 * q : ℕ) : ℤ) + (cen z).1).toNat,
    Fin.ofNat (b * q) (((b / 2 * q : ℕ) : ℤ) + (cen z).2).toNat)

/-- A coordinate of the core about the centre stays inside the tile. -/
private theorem places_coord {P h r : ℕ} [NeZero P] (h1 : r + 1 ≤ h) (h2 : h + r + 2 ≤ P) {c : ℤ}
    (hc : -(r : ℤ) ≤ c) (hc' : c ≤ r) :
    ((Fin.ofNat P ((h : ℤ) + c).toNat).val : ℤ) = h + c := by
  have e : (Fin.ofNat P ((h : ℤ) + c).toNat).val = ((h : ℤ) + c).toNat :=
    Nat.mod_eq_of_lt (by omega)
  rw [e]
  omega

/-- The positions of the core: one-to-one onto the square of radius `r` about the centre of the
tile, with the hopping of the square. -/
theorem coreAt_spec {b q r : ℕ} [NeZero b] [NeZero q] (hr : r + 1 ≤ b / 2 * q)
    (hr' : b / 2 * q + r + 2 ≤ b * q) :
    Function.Injective (coreAt b q (n := 2 * r + 1)) ∧
      Set.range (coreAt b q (n := 2 * r + 1)) = tileSquare b q r ∧
      coreAt b q (0 : Site (2 * r + 1)) = tileCtr b q ∧
      ∀ z z' : Site (2 * r + 1), tileHop (b * q) (coreAt b q z) (coreAt b q z') =
        if |(cen z).1 - (cen z').1| + |(cen z).2 - (cen z').2| = 1 then 1 else 0 := by
  have hv : ∀ z : Site (2 * r + 1),
      ((coreAt b q z).1.val : ℤ) = (b / 2 * q : ℕ) + (cen z).1 ∧
        ((coreAt b q z).2.val : ℤ) = (b / 2 * q : ℕ) + (cen z).2 := fun z =>
    ⟨places_coord hr hr' (places_val z.1).1 (places_val z.1).2,
      places_coord hr hr' (places_val z.2).1 (places_val z.2).2⟩
  have hctr : (tileCtr b q).1.val = b / 2 * q ∧ (tileCtr b q).2.val = b / 2 * q :=
    ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
  refine ⟨fun z z' h => ?_, ?_, ?_, fun z z' => ?_⟩
  · have h1 := hv z
    have h2 := hv z'
    rw [h] at h1
    simp only [cen] at h1 h2
    exact Prod.ext (ZMod.injective_valMinAbs (by omega)) (ZMod.injective_valMinAbs (by omega))
  · ext x
    simp only [tileSquare, Set.mem_ofPred_eq, hctr.1, hctr.2, abs_le]
    constructor
    · rintro ⟨z, rfl⟩
      have h := hv z
      have h1 := places_val z.1
      have h2 := places_val z.2
      simp only [cen] at h
      omega
    · intro hx
      refine ⟨((((x.1.val : ℤ) - (b / 2 * q : ℕ) : ℤ) : ZMod (2 * r + 1)),
        (((x.2.val : ℤ) - (b / 2 * q : ℕ) : ℤ) : ZMod (2 * r + 1))), ?_⟩
      have h := hv ((((x.1.val : ℤ) - (b / 2 * q : ℕ) : ℤ) : ZMod (2 * r + 1)),
        (((x.2.val : ℤ) - (b / 2 * q : ℕ) : ℤ) : ZMod (2 * r + 1)))
      simp only [cen] at h
      rw [places_val_cast (by omega) (by omega), places_val_cast (by omega) (by omega)] at h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · have h := hv 0
    simp only [cen, Prod.fst_zero, Prod.snd_zero, ZMod.valMinAbs_zero, add_zero] at h
    have := hctr
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · simp only [tileHop, Matrix.of_apply, (hv z).1, (hv z).2, (hv z').1, (hv z').2,
      add_sub_add_left_eq_sub]

end AndersonEdge.Well
