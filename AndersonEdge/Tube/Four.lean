module

public import AndersonEdge.Tube.Bands
public import AndersonEdge.Tube.Moment

/-!
# Concentration on a thin annulus

The number of pairs with a given sum in an annulus, the weighted bound (73.11) [tube:four] from
`ℓ²` to `ℓ⁴`, and the Lipschitz constant of the norm of `X`.
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge

/-! ### Integer points of an oriented rectangle -/

/-- A set of integers of diameter at most `L` has at most `L + 1` elements, proof of
(73.11) [tube:four]. -/
private theorem four_int_card (F : Finset ℤ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ F, ∀ y ∈ F, (y : ℝ) - x ≤ L) : (F.card : ℝ) ≤ L + 1 := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · rw [Finset.card_empty, Nat.cast_zero]; linarith
  have h1 : F ⊆ Finset.Icc (F.min' hF) (F.max' hF) := fun x hx =>
    Finset.mem_Icc.2 ⟨F.min'_le x hx, F.le_max' x hx⟩
  have h2 := Finset.card_le_card h1
  rw [Int.card_Icc] at h2
  have h3 := F.min'_le _ (F.max'_mem hF)
  have h4 : (F.card : ℤ) ≤ F.max' hF + 1 - F.min' hF := by omega
  have h5 : (F.card : ℝ) ≤ F.max' hF + 1 - F.min' hF := by exact_mod_cast h4
  linarith [h _ (F.min'_mem hF) _ (F.max'_mem hF)]

/-- The integer points whose second coordinates have diameter at most `B` and whose rows have
diameter at most `L`, proof of (73.11) [tube:four]. -/
private theorem four_row_card (F : Finset (ℤ × ℤ)) {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (h2 : ∀ x ∈ F, ∀ y ∈ F, (y.2 : ℝ) - x.2 ≤ B)
    (h1 : ∀ x ∈ F, ∀ y ∈ F, x.2 = y.2 → (y.1 : ℝ) - x.1 ≤ L) :
    (F.card : ℝ) ≤ (L + 1) * (B + 1) := by
  have hI : ((F.image Prod.snd).card : ℝ) ≤ B + 1 := by
    refine four_int_card _ hB fun x hx y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    exact h2 a ha b hb
  have hrow : ∀ t ∈ F.image Prod.snd, ((F.filter fun x => x.2 = t).card : ℝ) ≤ L + 1 := by
    intro t _
    have hinj : Set.InjOn Prod.fst (F.filter fun x => x.2 = t : Set (ℤ × ℤ)) := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
      have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
      exact Prod.ext hab (ha'.trans hb'.symm)
    rw [← Finset.card_image_of_injOn hinj]
    refine four_int_card _ hL fun x hx y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    exact h1 a ha1 b hb1 (ha2.trans hb2.symm)
  rw [Finset.card_eq_sum_card_image Prod.snd F, Nat.cast_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ hrow).trans ?_
  rw [nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hI (by linarith)

/-- The rectangle count when the first coordinate of the direction is the larger one, proof of
(73.11) [tube:four]. -/
private theorem four_rect_aux (F : Finset (ℤ × ℤ)) {u₁ u₂ a b : ℝ} (hu : u₁ ^ 2 + u₂ ^ 2 = 1)
    (hu1 : 1 / 2 ≤ |u₁|) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∀ x ∈ F, ∀ y ∈ F, |((y.1 : ℝ) - x.1) * u₁ + ((y.2 : ℝ) - x.2) * u₂| ≤ a)
    (h2 : ∀ x ∈ F, ∀ y ∈ F, |((y.1 : ℝ) - x.1) * u₂ - ((y.2 : ℝ) - x.2) * u₁| ≤ b) :
    (F.card : ℝ) ≤ (2 * a + 1) * (a + b + 1) := by
  have hl1 : |u₁| ≤ 1 := (sq_le_one_iff_abs_le_one u₁).1 (by nlinarith [sq_nonneg u₂])
  have hl2 : |u₂| ≤ 1 := (sq_le_one_iff_abs_le_one u₂).1 (by nlinarith [sq_nonneg u₁])
  refine four_row_card F (by linarith) (by linarith) (fun x hx y hy => ?_)
    (fun x hx y hy hxy => ?_)
  · have e : (y.2 : ℝ) - x.2 = (((y.1 : ℝ) - x.1) * u₁ + ((y.2 : ℝ) - x.2) * u₂) * u₂ -
        (((y.1 : ℝ) - x.1) * u₂ - ((y.2 : ℝ) - x.2) * u₁) * u₁ := by
      linear_combination -((y.2 : ℝ) - x.2) * hu
    rw [e]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_mul]
    refine add_le_add ?_ ?_
    · exact (mul_le_of_le_one_right (abs_nonneg _) hl2).trans (h1 x hx y hy)
    · exact (mul_le_of_le_one_right (abs_nonneg _) hl1).trans (h2 x hx y hy)
  · have h := h1 x hx y hy
    rw [hxy, sub_self, zero_mul, add_zero, abs_mul] at h
    have h3 : |(y.1 : ℝ) - x.1| * (1 / 2) ≤ a :=
      (mul_le_mul_of_nonneg_left hu1 (abs_nonneg _)).trans h
    linarith [le_abs_self ((y.1 : ℝ) - x.1)]

/-- An oriented rectangle of sides `a`, `b` has at most `(2a + 1)(a + b + 1)` integer points, proof
of (73.11) [tube:four]. -/
private theorem four_rect_card (F : Finset (ℤ × ℤ)) {u₁ u₂ a b : ℝ} (hu : u₁ ^ 2 + u₂ ^ 2 = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∀ x ∈ F, ∀ y ∈ F, |((y.1 : ℝ) - x.1) * u₁ + ((y.2 : ℝ) - x.2) * u₂| ≤ a)
    (h2 : ∀ x ∈ F, ∀ y ∈ F, |((y.1 : ℝ) - x.1) * u₂ - ((y.2 : ℝ) - x.2) * u₁| ≤ b) :
    (F.card : ℝ) ≤ (2 * a + 1) * (a + b + 1) := by
  rcases le_or_gt (1 / 2) |u₁| with h | h
  · exact four_rect_aux F hu h ha hb h1 h2
  have h' : 1 / 2 ≤ |u₂| := by
    by_contra hcon
    have g1 := sq_abs u₁
    have g2 := sq_abs u₂
    nlinarith [abs_nonneg u₁, abs_nonneg u₂, not_le.1 hcon]
  rw [← Finset.card_image_of_injective F Prod.swap_injective]
  refine four_rect_aux (F.image Prod.swap) (u₁ := u₂) (u₂ := u₁) (by linarith) h' ha hb ?_ ?_
  · intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    rw [Prod.fst_swap, Prod.fst_swap, Prod.snd_swap, Prod.snd_swap, add_comm]
    exact h1 p hp q hq
  · intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    rw [Prod.fst_swap, Prod.fst_swap, Prod.snd_swap, Prod.snd_swap, abs_sub_comm]
    exact h2 p hp q hq

/-! ### Two vectors with a given sum in an annulus -/

/-- The integer points `m` with `|m|²` and `|S - m|²` in intervals of length `ℓ`: two rectangles
along `S`, proof of (73.11) [tube:four]. -/
private theorem four_annulus_card (F : Finset (ℤ × ℤ)) {S₁ S₂ D ℓ a R b : ℝ} (hD : 0 < D)
    (hS : S₁ ^ 2 + S₂ ^ 2 = D ^ 2) (hℓ : 0 ≤ ℓ) (hR : 0 ≤ R) (ha : ℓ ≤ a * D) (hb : 0 ≤ b)
    (hb2 : ℓ + 2 * R * a ≤ b ^ 2)
    (hF : ∀ x ∈ F, (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 ≤ R ^ 2)
    (h1 : ∀ x ∈ F, ∀ y ∈ F,
      |((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2) - ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)| ≤ ℓ)
    (h2 : ∀ x ∈ F, ∀ y ∈ F, |((S₁ - y.1) ^ 2 + (S₂ - y.2) ^ 2) -
      ((S₁ - x.1) ^ 2 + (S₂ - x.2) ^ 2)| ≤ ℓ) :
    (F.card : ℝ) ≤ 2 * ((2 * a + 1) * (a + b + 1)) := by
  have ha0 : 0 ≤ a := by
    by_contra hcon
    nlinarith [not_le.1 hcon]
  set u₁ := S₁ / D with hu₁
  set u₂ := S₂ / D with hu₂
  have e1 : S₁ = u₁ * D := by rw [hu₁]; field_simp
  have e2 : S₂ = u₂ * D := by rw [hu₂]; field_simp
  have hu : u₁ ^ 2 + u₂ ^ 2 = 1 := by
    rw [hu₁, hu₂, div_pow, div_pow, ← add_div, hS, div_self (by positivity)]
  let t : ℤ × ℤ → ℝ := fun x => x.1 * u₁ + x.2 * u₂
  let w : ℤ × ℤ → ℝ := fun x => x.1 * u₂ - x.2 * u₁
  have htw : ∀ x, t x ^ 2 + w x ^ 2 = (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := fun x => by
    simp only [t, w]
    linear_combination ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * hu
  have ht : ∀ x ∈ F, ∀ y ∈ F, |t y - t x| ≤ a := by
    intro x hx y hy
    have g1 := abs_le.1 (h1 x hx y hy)
    have g2 := abs_le.1 (h2 x hx y hy)
    have e : 2 * D * (t y - t x) = (((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2) -
        ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)) - (((S₁ - y.1) ^ 2 + (S₂ - y.2) ^ 2) -
          ((S₁ - x.1) ^ 2 + (S₂ - x.2) ^ 2)) := by
      simp only [t]
      rw [e1, e2]; ring
    rw [abs_le]
    constructor
    · by_contra hcon
      nlinarith [not_le.1 hcon]
    · by_contra hcon
      nlinarith [not_le.1 hcon]
  have htR : ∀ x ∈ F, |t x| ≤ R := fun x hx =>
    abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [htw x, hF x hx, sq_nonneg (w x)]) hR)
  have hw : ∀ x ∈ F, ∀ y ∈ F, |w y ^ 2 - w x ^ 2| ≤ b ^ 2 := by
    intro x hx y hy
    have e : w y ^ 2 - w x ^ 2 = (((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2) -
        ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)) - (t y - t x) * (t y + t x) := by
      linear_combination htw y - htw x
    rw [e]
    refine (abs_sub _ _).trans (le_trans (add_le_add (h1 x hx y hy) ?_) hb2)
    rw [abs_mul, mul_comm (2 * R)]
    exact mul_le_mul (ht x hx y hy) ((abs_add_le _ _).trans
      (by linarith [htR x hx, htR y hy])) (abs_nonneg _) ha0
  have hpart : ∀ G ⊆ F, (∀ x ∈ G, ∀ y ∈ G, 0 ≤ w x * w y) →
      (G.card : ℝ) ≤ (2 * a + 1) * (a + b + 1) := by
    intro G hG hs
    refine four_rect_card G hu ha0 hb (fun x hx y hy => ?_) (fun x hx y hy => ?_)
    · have e : ((y.1 : ℝ) - x.1) * u₁ + ((y.2 : ℝ) - x.2) * u₂ = t y - t x := by
        simp only [t]; ring
      rw [e]; exact ht x (hG hx) y (hG hy)
    · have e : ((y.1 : ℝ) - x.1) * u₂ - ((y.2 : ℝ) - x.2) * u₁ = w y - w x := by
        simp only [w]; ring
      rw [e]
      have g := abs_le.1 (hw x (hG hx) y (hG hy))
      have g3 := hs x hx y hy
      refine abs_le.2 (abs_le_of_sq_le_sq' ?_ hb)
      rcases le_total (w x ^ 2) (w y ^ 2) with h | h
      · nlinarith [sq_nonneg (w x), sq_nonneg (w y), sq_nonneg (w y - w x), abs_mul_abs_self (w x),
          abs_mul_abs_self (w y), sq_abs (w x), sq_abs (w y), sq_le_sq.1 h, abs_nonneg (w x),
          (abs_mul (w x) (w y)).symm.trans (abs_of_nonneg g3)]
      · nlinarith [sq_nonneg (w x), sq_nonneg (w y), sq_nonneg (w y - w x), abs_mul_abs_self (w x),
          abs_mul_abs_self (w y), sq_abs (w x), sq_abs (w y), sq_le_sq.1 h, abs_nonneg (w y),
          (abs_mul (w x) (w y)).symm.trans (abs_of_nonneg g3)]
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) fun x => 0 ≤ w x
  have p1 := hpart (F.filter fun x => 0 ≤ w x) (Finset.filter_subset _ _) fun x hx y hy =>
    mul_nonneg (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
  have p2 := hpart (F.filter fun x => ¬0 ≤ w x) (Finset.filter_subset _ _) fun x hx y hy =>
    mul_nonneg_of_nonpos_of_nonpos (not_le.1 (Finset.mem_filter.1 hx).2).le
      (not_le.1 (Finset.mem_filter.1 hy).2).le
  rw [← hsplit, Nat.cast_add]
  linarith

/-- `|p|² ≥ 0`, §3.1 [ext:2.1]. -/
private theorem four_freq_nonneg {n : ℕ} (p : Site n) : 0 ≤ freqSq p := by
  unfold freqSq; positivity

/-- `|p|² ≤ 2 |p|_∞²`, §3.1 [ext:2.1]. -/
private theorem four_freq_le {n : ℕ} (p : Site n) :
    freqSq p ≤ 2 * (lattice_shell p : ℝ) ^ 2 := by
  have h : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := fun z => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h1 : ((p.1.valMinAbs.natAbs : ℕ) : ℝ) ^ 2 ≤ (lattice_shell p : ℝ) ^ 2 := by
    unfold lattice_shell; gcongr; exact le_max_left _ _
  have h2 : ((p.2.valMinAbs.natAbs : ℕ) : ℝ) ^ 2 ≤ (lattice_shell p : ℝ) ^ 2 := by
    unfold lattice_shell; gcongr; exact le_max_right _ _
  rw [h] at h1 h2
  unfold freqSq
  linarith

/-- The dispersion error on the low modes is bounded when `N⁴ ≤ n²`, §73.2 [tube:aux]. -/
private theorem four_symbol_low : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (N : ℕ),
    N ^ 4 ≤ n ^ 2 → ∀ p : Site n, lattice_shell p < N →
      |gridSymbol p - 4 * Real.pi ^ 2 * freqSq p| ≤ C := by
  obtain ⟨C, hC, hs⟩ := tube_symbol
  refine ⟨4 * C, by positivity, fun n _ N hN p hp => (hs n p).trans ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [div_le_iff₀ (by positivity)]
  have h1 : (lattice_shell p : ℝ) ≤ N := by exact_mod_cast hp.le
  have h2 : freqSq p ≤ 2 * (N : ℝ) ^ 2 := (four_freq_le p).trans (by gcongr)
  have h3 : (N : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 := by exact_mod_cast hN
  have := four_freq_nonneg p
  calc C * freqSq p ^ 2 ≤ C * (2 * (N : ℝ) ^ 2) ^ 2 := by gcongr
    _ = 4 * C * (N : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr

/-- Two representatives of one residue that differ by less than the side are equal: the sums do
not wrap, proof of (73.11) [tube:four]. -/
private theorem four_lift {n N : ℕ} [NeZero n] (hN : 3 ≤ N) (hNn : N ^ 2 ≤ n) {x y x' y' : ZMod n}
    (hx : x.valMinAbs.natAbs < N) (hy : y.valMinAbs.natAbs < N) (hx' : x'.valMinAbs.natAbs < N)
    (hy' : y'.valMinAbs.natAbs < N) (h : x + y = x' + y') :
    x.valMinAbs + y.valMinAbs = x'.valMinAbs + y'.valMinAbs := by
  have h1 : (((x.valMinAbs + y.valMinAbs) - (x'.valMinAbs + y'.valMinAbs) : ℤ) : ZMod n) = 0 := by
    push_cast
    rw [h, sub_self]
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have h3 : 4 * N - 4 < n := by
    refine lt_of_lt_of_le ?_ hNn
    obtain ⟨i, rfl⟩ : ∃ i, N = i + 3 := ⟨N - 3, by omega⟩
    have e : (i + 3) ^ 2 = i ^ 2 + 6 * i + 9 := by ring
    omega
  have h4 := Int.eq_zero_of_abs_lt_dvd h2 (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- The radius of a mode of the band, and the difference of the squared radii of two modes, proof
of (73.11) [tube:four]. -/
private theorem four_band {n : ℕ} [NeZero n] {N : ℕ} {E ρ R k μ Δ c₁ C₁ : ℝ}
    (hs : ∀ p : Site n, lattice_shell p < N →
      |gridSymbol p - 4 * Real.pi ^ 2 * freqSq p| ≤ E)
    (hρ : ρ ^ 2 = c₁ / 80) (hR : R ^ 2 = |C₁| + c₁) (hc₁ : 0 < c₁) (hμ1 : c₁ * k ^ 2 ≤ μ)
    (hμ2 : μ ≤ C₁ * k ^ 2) (hE : E ≤ k * Δ) (hE2 : E ≤ c₁ * k ^ 2 / 4)
    (hΔ : k * Δ ≤ c₁ * k ^ 2 / 4) :
    (∀ q : Site n, lattice_shell q < N → |gridSymbol q - μ| ≤ k * Δ →
      (ρ * k) ^ 2 ≤ freqSq q ∧ freqSq q ≤ (R * k) ^ 2) ∧
    ∀ q q' : Site n, lattice_shell q < N → |gridSymbol q - μ| ≤ k * Δ →
      lattice_shell q' < N → |gridSymbol q' - μ| ≤ k * Δ →
        |freqSq q - freqSq q'| ≤ k * Δ := by
  have hπ1 : 36 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hπ2 : 4 * Real.pi ^ 2 ≤ 40 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
  constructor
  · intro q hq1 hq2
    have g1 := abs_le.1 (hs q hq1)
    have g2 := abs_le.1 hq2
    have g3 := four_freq_nonneg q
    have g4 : C₁ * k ^ 2 ≤ |C₁| * k ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    have g5 : 0 ≤ |C₁| * k ^ 2 := by positivity
    have g6 : 4 * Real.pi ^ 2 * freqSq q ≤ 40 * freqSq q := by gcongr
    have g7 : 36 * freqSq q ≤ 4 * Real.pi ^ 2 * freqSq q := by gcongr
    have g8 : 0 ≤ c₁ * k ^ 2 := by positivity
    rw [mul_pow, mul_pow, hρ, hR]
    constructor <;> linarith
  · intro q q' hq1 hq2 hq1' hq2'
    have g1 := abs_le.1 (hs q hq1)
    have g2 := abs_le.1 hq2
    have g1' := abs_le.1 (hs q' hq1')
    have g2' := abs_le.1 hq2'
    have g4 : 4 * Real.pi ^ 2 * |freqSq q - freqSq q'| =
        |4 * Real.pi ^ 2 * (freqSq q - freqSq q')| := by
      rw [abs_mul, abs_of_pos (show 0 < 4 * Real.pi ^ 2 by positivity)]
    have g3 : 4 * Real.pi ^ 2 * |freqSq q - freqSq q'| ≤ 4 * (k * Δ) := by
      rw [g4, abs_le]
      constructor <;> linarith
    have g5 : 36 * |freqSq q - freqSq q'| ≤ 4 * Real.pi ^ 2 * |freqSq q - freqSq q'| := by gcongr
    linarith [abs_nonneg (freqSq q - freqSq q')]

/-- The pairs with sum `s` have one common representative `S` of the sum, and `|S|` is at least the
radius when all modes are in one sector, proof of (73.11) [tube:four]. -/
private theorem four_sum_lift {n N : ℕ} [NeZero n] (hN : 3 ≤ N) (hNn : N ^ 2 ≤ n)
    (T : Finset (Site n)) (s : Site n) {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) {r : ℝ}
    (hr : 0 < r) (hT : T.Nonempty)
    (h1 : ∀ p ∈ T, lattice_shell p < N ∧ lattice_shell (s - p) < N)
    (h2 : ∀ p ∈ T, r ^ 2 ≤ freqSq p ∧ r ^ 2 ≤ freqSq (s - p))
    (h3 : ∀ p ∈ T, 9 / 10 * Real.sqrt (freqSq p) ≤ p.1.valMinAbs * e.1 + p.2.valMinAbs * e.2 ∧
      9 / 10 * Real.sqrt (freqSq (s - p)) ≤
        (s - p).1.valMinAbs * e.1 + (s - p).2.valMinAbs * e.2) :
    ∃ S₁ S₂ D : ℝ, r ≤ D ∧ S₁ ^ 2 + S₂ ^ 2 = D ^ 2 ∧
      ∀ p ∈ T, freqSq (s - p) = (S₁ - p.1.valMinAbs) ^ 2 + (S₂ - p.2.valMinAbs) ^ 2 := by
  obtain ⟨p₀, hp₀⟩ := hT
  obtain ⟨S₁, hS₁⟩ : ∃ S : ℤ, S = p₀.1.valMinAbs + (s - p₀).1.valMinAbs := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S : ℤ, S = p₀.2.valMinAbs + (s - p₀).2.valMinAbs := ⟨_, rfl⟩
  refine ⟨S₁, S₂, Real.sqrt ((S₁ : ℝ) ^ 2 + (S₂ : ℝ) ^ 2), ?_,
    (Real.sq_sqrt (by positivity)).symm, fun p hp => ?_⟩
  · have r1 : r ≤ Real.sqrt (freqSq p₀) := Real.le_sqrt_of_sq_le (h2 p₀ hp₀).1
    have r2 : r ≤ Real.sqrt (freqSq (s - p₀)) := Real.le_sqrt_of_sq_le (h2 p₀ hp₀).2
    have r3 : r ≤ S₁ * e.1 + S₂ * e.2 := by
      have g1 := (h3 p₀ hp₀).1
      have g2 := (h3 p₀ hp₀).2
      rw [hS₁, hS₂]; push_cast; linarith
    have r4 : (S₁ * e.1 + S₂ * e.2) ^ 2 ≤ (S₁ : ℝ) ^ 2 + (S₂ : ℝ) ^ 2 := by
      have g : (S₁ : ℝ) ^ 2 + (S₂ : ℝ) ^ 2 =
          (S₁ * e.1 + S₂ * e.2) ^ 2 + (S₁ * e.2 - S₂ * e.1) ^ 2 := by
        linear_combination -((S₁ : ℝ) ^ 2 + (S₂ : ℝ) ^ 2) * he
      linarith [sq_nonneg ((S₁ : ℝ) * e.2 - S₂ * e.1)]
    exact Real.le_sqrt_of_sq_le ((pow_le_pow_left₀ hr.le r3 2).trans r4)
  · obtain ⟨g1, g2⟩ := h1 p hp
    obtain ⟨g3, g4⟩ := h1 p₀ hp₀
    unfold lattice_shell at g1 g2 g3 g4
    rw [max_lt_iff] at g1 g2 g3 g4
    have e1 : p.1.valMinAbs + (s - p).1.valMinAbs = S₁ := by
      rw [hS₁]
      exact four_lift hN hNn g1.1 g2.1 g3.1 g4.1 (by
        rw [Prod.fst_sub, Prod.fst_sub, add_sub_cancel, add_sub_cancel])
    have e2 : p.2.valMinAbs + (s - p).2.valMinAbs = S₂ := by
      rw [hS₂]
      exact four_lift hN hNn g1.2 g2.2 g3.2 g4.2 (by
        rw [Prod.snd_sub, Prod.snd_sub, add_sub_cancel, add_sub_cancel])
    rw [freqSq, ← e1, ← e2]
    push_cast
    ring

/-- For a fixed sum `s` there are at most `C √k Δ^{3/2}` pairs of frequencies in one sector of the
band `|a - μ| ≤ k Δ`, proof of (73.11) [tube:four]. The sector is given by a unit vector `e`. -/
theorem tube_pair_count {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) : ∃ c C k₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ k₀ ∧
    ∀ (n : ℕ) [NeZero n] (N : ℕ) (k μ Δ : ℝ), k₀ ≤ k → N ^ 4 ≤ n ^ 2 → c₁ * k ^ 2 ≤ μ →
    μ ≤ C₁ * k ^ 2 → 1 ≤ Δ → Δ ≤ c * k → ∀ (e : ℝ × ℝ), e.1 ^ 2 + e.2 ^ 2 = 1 → ∀ s : Site n,
      ((Finset.univ.filter fun p : Site n => ∀ q ∈ ({p, s - p} : Finset (Site n)),
        lattice_shell q < N ∧ |gridSymbol q - μ| ≤ k * Δ ∧ 9 / 10 * Real.sqrt (freqSq q) ≤
          q.1.valMinAbs * e.1 + q.2.valMinAbs * e.2).card : ℝ) ≤
        C * (Real.sqrt k * Δ ^ (3 / 2 : ℝ)) := by
  obtain ⟨E, hE, hs⟩ := four_symbol_low
  obtain ⟨ρ, hρ, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 2 = c₁ / 80 :=
    ⟨Real.sqrt (c₁ / 80), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  obtain ⟨R, hR, hR2⟩ : ∃ R : ℝ, 0 < R ∧ R ^ 2 = |C₁| + c₁ :=
    ⟨Real.sqrt (|C₁| + c₁), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  obtain ⟨β, hβ, hβ2⟩ : ∃ β : ℝ, 0 < β ∧ β ^ 2 = 1 + 2 * R * ρ⁻¹ :=
    ⟨Real.sqrt (1 + 2 * R * ρ⁻¹), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  refine ⟨c₁ / 4, 2 * ((2 * ρ⁻¹ + 1) * (ρ⁻¹ * (c₁ + 1) + β + 1)), 1 + E + 4 * E / c₁ + 2 / ρ,
    by positivity, by positivity, ?_, ?_⟩
  · have : 0 ≤ E + 4 * E / c₁ + 2 / ρ := by positivity
    linarith
  intro n _ N k μ Δ hk hN hμ1 hμ2 hΔ1 hΔ2 e he s
  have q1 : 0 ≤ 4 * E / c₁ := by positivity
  have q2 : 0 ≤ 2 / ρ := by positivity
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  have hΔ0 : 0 < Δ := by linarith
  have hEk : E ≤ k := by linarith
  have hEk2 : E ≤ c₁ * k ^ 2 / 4 := by
    have h1 : 4 * E / c₁ ≤ k := by linarith
    rw [div_le_iff₀ hc₁] at h1
    nlinarith
  have hρk : 2 ≤ ρ * k := by
    have h1 : 2 / ρ ≤ k := by linarith
    rw [div_le_iff₀ hρ] at h1
    linarith
  have hkΔ : k ≤ k * Δ := le_mul_of_one_le_right hk0.le hΔ1
  have hkΔ2 : k * Δ ≤ c₁ * k ^ 2 / 4 := by nlinarith
  obtain ⟨hband, hdiff⟩ := four_band (hs n N hN) hρ2 hR2 hc₁ hμ1 hμ2 (hEk.trans hkΔ) hEk2 hkΔ2
  set T := Finset.univ.filter fun p : Site n => ∀ q ∈ ({p, s - p} : Finset (Site n)),
        lattice_shell q < N ∧ |gridSymbol q - μ| ≤ k * Δ ∧ 9 / 10 * Real.sqrt (freqSq q) ≤
          q.1.valMinAbs * e.1 + q.2.valMinAbs * e.2 with hT
  have hmem : ∀ p ∈ T, (lattice_shell p < N ∧ |gridSymbol p - μ| ≤ k * Δ ∧
      9 / 10 * Real.sqrt (freqSq p) ≤ p.1.valMinAbs * e.1 + p.2.valMinAbs * e.2) ∧
      (lattice_shell (s - p) < N ∧ |gridSymbol (s - p) - μ| ≤ k * Δ ∧
      9 / 10 * Real.sqrt (freqSq (s - p)) ≤
        (s - p).1.valMinAbs * e.1 + (s - p).2.valMinAbs * e.2) := by
    intro p hp
    have h := (Finset.mem_filter.1 hp).2
    exact ⟨h p (Finset.mem_insert_self _ _),
      h (s - p) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  rcases T.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    positivity
  have hN3 : 3 ≤ N := by
    have g1 := (hband p₀ (hmem p₀ hp₀).1.1 (hmem p₀ hp₀).1.2.1).1
    have g2 := four_freq_le p₀
    have g3 : (1 : ℝ) < lattice_shell p₀ := by
      by_contra hcon
      have g4 : (lattice_shell p₀ : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (not_lt.1 hcon)
      nlinarith
    have g5 : 1 < lattice_shell p₀ := by exact_mod_cast g3
    have := (hmem p₀ hp₀).1.1
    omega
  have hNn : N ^ 2 ≤ n := by
    refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
    rw [← pow_mul]; exact hN
  obtain ⟨S₁, S₂, D, hDk, hD2, hlift⟩ := four_sum_lift hN3 hNn T s he (mul_pos hρ hk0) ⟨p₀, hp₀⟩
    (fun p hp => ⟨(hmem p hp).1.1, (hmem p hp).2.1⟩)
    (fun p hp => ⟨(hband p (hmem p hp).1.1 (hmem p hp).1.2.1).1,
      (hband _ (hmem p hp).2.1 (hmem p hp).2.2.1).1⟩)
    (fun p hp => ⟨(hmem p hp).1.2.2, (hmem p hp).2.2.2⟩)
  have hDpos : 0 < D := lt_of_lt_of_le (mul_pos hρ hk0) hDk
  have hinj : Set.InjOn (fun p : Site n => (p.1.valMinAbs, p.2.valMinAbs)) T := by
    intro a _ b _ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (ZMod.injective_valMinAbs h.1) (ZMod.injective_valMinAbs h.2)
  set Q := Real.sqrt (k * Δ) with hQ
  have hQ2 : Q ^ 2 = k * Δ := Real.sq_sqrt (by positivity)
  have hQ1 : 1 ≤ Q := Real.one_le_sqrt.2 (hk1.trans hkΔ)
  have hΔQ : Δ ≤ (c₁ + 1) * Q := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, hQ2]
    calc Δ ^ 2 = Δ * Δ := sq Δ
      _ ≤ c₁ / 4 * k * Δ := by gcongr
      _ = c₁ / 4 * (k * Δ) := by ring
      _ ≤ (c₁ + 1) ^ 2 * (k * Δ) := by gcongr; nlinarith
  have hcount := four_annulus_card (T.image fun p => (p.1.valMinAbs, p.2.valMinAbs))
    (S₁ := S₁) (S₂ := S₂) (D := D) (ℓ := k * Δ) (a := ρ⁻¹ * Δ) (R := R * k) (b := β * Q)
    hDpos hD2 (by positivity) (by positivity) ?_ (by positivity) ?_ ?_ ?_ ?_
  rotate_left
  · calc k * Δ = ρ⁻¹ * Δ * (ρ * k) := by field_simp
      _ ≤ _ := by gcongr
  · rw [mul_pow, hβ2, hQ2]
    exact le_of_eq (by ring)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact (hband p (hmem p hp).1.1 (hmem p hp).1.2.1).2
  · intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact hdiff q p (hmem q hq).1.1 (hmem q hq).1.2.1 (hmem p hp).1.1 (hmem p hp).1.2.1
  · intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    have h := hdiff (s - q) (s - p) (hmem q hq).2.1 (hmem q hq).2.2.1 (hmem p hp).2.1
      (hmem p hp).2.2.1
    rwa [hlift p hp, hlift q hq] at h
  rw [Finset.card_image_of_injOn hinj] at hcount
  have hpow : Δ * Q = Real.sqrt k * Δ ^ (3 / 2 : ℝ) := by
    rw [hQ, Real.sqrt_mul hk0.le, Real.sqrt_eq_rpow Δ, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hΔ0, Real.rpow_one]
    ring
  rw [← hpow]
  refine hcount.trans ?_
  have hρ0 : 0 < ρ⁻¹ := inv_pos.2 hρ
  calc 2 * ((2 * (ρ⁻¹ * Δ) + 1) * (ρ⁻¹ * Δ + β * Q + 1)) ≤
        2 * ((2 * (ρ⁻¹ * Δ) + 1 * Δ) * (ρ⁻¹ * ((c₁ + 1) * Q) + β * Q + 1 * Q)) := by
        gcongr <;> linarith
    _ = _ := by ring

/-! ### The fourth power and the convolution square -/

/-- The character is additive in the frequency, §73.1 [tube:fourier]. -/
private theorem four_phase_add {n : ℕ} [NeZero n] (p q x : Site n) :
    Anderson2D.Fourier.phase n (p + q) x =
      Anderson2D.Fourier.phase n p x * Anderson2D.Fourier.phase n q x := by
  simp only [Anderson2D.Fourier.phase, Prod.fst_add, Prod.snd_add, add_mul,
    AddChar.map_add_eq_mul]
  ring

/-- Parseval for the square: the fourth powers of the inverse transform are the squares of the
convolution, proof of (73.11) [tube:four]. -/
private theorem four_parseval {n : ℕ} [NeZero n] (g : Site n → ℂ) :
    (n : ℝ) ^ 2 * ∑ x, ‖tubeInv g x‖ ^ 4 = ∑ s, ‖∑ p, g p * g (s - p)‖ ^ 2 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  obtain ⟨F, hF⟩ : ∃ F : Site n → ℂ, F = fun s => ∑ p, g p * g (s - p) := ⟨_, rfl⟩
  have h1 : ∀ x, tubeInv F x = n * tubeInv g x ^ 2 := by
    intro x
    have h2 : ∑ s, F s * Anderson2D.Fourier.phase n s x =
        (∑ p, g p * Anderson2D.Fourier.phase n p x) *
          ∑ q, g q * Anderson2D.Fourier.phase n q x := by
      rw [hF, Finset.sum_mul_sum]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Fintype.sum_equiv (Equiv.subRight p) _ _ fun s => ?_
      have h3 : Anderson2D.Fourier.phase n s x =
          Anderson2D.Fourier.phase n p x * Anderson2D.Fourier.phase n (s - p) x := by
        rw [← four_phase_add, add_sub_cancel]
      rw [Equiv.subRight_apply, h3]
      ring
    rw [tubeInv, h2, tubeInv]
    field_simp
  obtain ⟨-, h4, -⟩ := tubeHat_inv F
  obtain ⟨-, -, h5⟩ := tubeHat_inv (tubeInv F)
  rw [h4] at h5
  have h6 : ∑ s, ‖∑ p, g p * g (s - p)‖ ^ 2 = ∑ s, ‖F s‖ ^ 2 := by rw [hF]
  rw [h6, h5, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h1, norm_mul, norm_pow, Complex.norm_natCast]
  ring

/-- Cauchy–Schwarz at each sum: a bound `M` of the number of pairs bounds the convolution square,
proof of (73.11) [tube:four]. -/
private theorem four_conv {n : ℕ} [NeZero n] (g : Site n → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ s, ((Finset.univ.filter fun p => g p ≠ 0 ∧ g (s - p) ≠ 0).card : ℝ) ≤ M) :
    ∑ s, ‖∑ p, g p * g (s - p)‖ ^ 2 ≤ M * (∑ p, ‖g p‖ ^ 2) ^ 2 := by
  have h1 : ∀ s, ‖∑ p, g p * g (s - p)‖ ^ 2 ≤ M * ∑ p, ‖g p‖ ^ 2 * ‖g (s - p)‖ ^ 2 := by
    intro s
    set T := Finset.univ.filter fun p => g p ≠ 0 ∧ g (s - p) ≠ 0 with hT
    have h3 : ∑ p, g p * g (s - p) = ∑ p ∈ T, g p * g (s - p) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hpT => ?_).symm
      by_contra hne
      exact hpT (Finset.mem_filter.2 ⟨Finset.mem_univ _, left_ne_zero_of_mul hne,
        right_ne_zero_of_mul hne⟩)
    calc ‖∑ p, g p * g (s - p)‖ ^ 2 ≤ (∑ p ∈ T, ‖g p * g (s - p)‖) ^ 2 := by
          rw [h3]; gcongr; exact norm_sum_le _ _
      _ ≤ T.card * ∑ p ∈ T, ‖g p * g (s - p)‖ ^ 2 := by
          have h4 := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) fun p => ‖g p * g (s - p)‖
          simpa using h4
      _ ≤ M * ∑ p, ‖g p * g (s - p)‖ ^ 2 := by
          gcongr
          · exact h s
          · exact Finset.subset_univ _
      _ = _ := by simp only [norm_mul, mul_pow]
  refine (Finset.sum_le_sum fun s _ => h1 s).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm, sq (∑ p, ‖g p‖ ^ 2), Finset.sum_mul]
  refine congrArg (M * ·) (Finset.sum_congr rfl fun p _ => ?_)
  rw [← Finset.mul_sum]
  exact congrArg (‖g p‖ ^ 2 * ·) (Equiv.sum_comp (Equiv.subRight p) fun q => ‖g q‖ ^ 2)

/-- The triangle inequality in `ℓ⁴`, for bounds of the fourth powers with a factor `K`, proof of
(73.11) [tube:four]. -/
private theorem four_triangle {ι X : Type*} [Fintype X] (S : Finset ι) (F : ι → X → ℂ) (b : ι → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ i ∈ S, 0 ≤ b i)
    (h : ∀ i ∈ S, K * ∑ x, ‖F i x‖ ^ 4 ≤ b i ^ 4) :
    K * ∑ x, ‖∑ i ∈ S, F i x‖ ^ 4 ≤ (∑ i ∈ S, b i) ^ 4 := by
  have : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩
  have h4 : (0 : ℝ) < (4 : ENNReal).toReal := by norm_num
  have hnorm : ∀ v : PiLp 4 fun _ : X => ℂ, ‖v‖ ^ 4 = ∑ x, ‖v x‖ ^ 4 := by
    intro v
    rw [PiLp.norm_eq_sum h4, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have e : (4 : ENNReal).toReal = 4 := by norm_num
    rw [e]
    norm_num
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ κ ^ 4 = K :=
    ⟨K ^ (1 / 4 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK]; norm_num⟩
  let v : ι → PiLp 4 fun _ : X => ℂ := fun i => WithLp.toLp 4 (F i)
  have h1 : ∀ i ∈ S, κ * ‖v i‖ ≤ b i := by
    intro i hi
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (hb i hi) ?_
    rw [mul_pow, hκ, hnorm]
    exact h i hi
  have h2 : K * ∑ x, ‖∑ i ∈ S, F i x‖ ^ 4 = (κ * ‖∑ i ∈ S, v i‖) ^ 4 := by
    rw [mul_pow, hκ, hnorm]
    refine congrArg (K * ·) (Finset.sum_congr rfl fun x _ => ?_)
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [h2]
  refine pow_le_pow_left₀ (by positivity) ?_ 4
  calc κ * ‖∑ i ∈ S, v i‖ ≤ κ * ∑ i ∈ S, ‖v i‖ := by gcongr; exact norm_sum_le _ _
    _ = ∑ i ∈ S, κ * ‖v i‖ := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum h1

/-! ### Sectors and bands -/

/-- Eight unit vectors: every vector of the plane is in the sector of cosine `9/10` of one of them,
proof of (73.11) [tube:four]. -/
private theorem four_sectors : ∃ e : Fin 8 → ℝ × ℝ, (∀ i, (e i).1 ^ 2 + (e i).2 ^ 2 = 1) ∧
    ∀ x y : ℝ, ∃ i, 9 / 10 * Real.sqrt (x ^ 2 + y ^ 2) ≤ x * (e i).1 + y * (e i).2 := by
  obtain ⟨h, hh0, hh⟩ : ∃ h : ℝ, 0 < h ∧ h ^ 2 = 1 / 2 :=
    ⟨Real.sqrt (1 / 2), Real.sqrt_pos.2 (by norm_num), Real.sq_sqrt (by norm_num)⟩
  refine ⟨![(1, 0), (-1, 0), (0, 1), (0, -1), (h, h), (h, -h), (-h, h), (-h, -h)], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> linarith
  have key : ∀ x y v : ℝ, 0 ≤ v → 81 / 100 * (x ^ 2 + y ^ 2) ≤ v ^ 2 →
      9 / 10 * Real.sqrt (x ^ 2 + y ^ 2) ≤ v := by
    intro x y v hv h1
    refine (abs_le_of_sq_le_sq' ?_ hv).2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  -- the diagonal directions
  have diag : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 < 81 / 100 * (x ^ 2 + y ^ 2) →
      y ^ 2 < 81 / 100 * (x ^ 2 + y ^ 2) →
        9 / 10 * Real.sqrt (x ^ 2 + y ^ 2) ≤ x * h + y * h := by
    intro x y hx hy h1 h2
    refine key x y _ (by positivity) ?_
    have e : (x * h + y * h) ^ 2 = (x ^ 2 + y ^ 2) / 2 + x * y := by
      linear_combination (x + y) ^ 2 * hh
    have h3 : 31 / 100 * (x ^ 2 + y ^ 2) ≤ x * y := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2), sq_nonneg (x ^ 2 + y ^ 2)]
    rw [e]; linarith
  intro x y
  by_cases h1 : 81 / 100 * (x ^ 2 + y ^ 2) ≤ x ^ 2
  · rcases le_total 0 x with hx | hx
    · exact ⟨0, by simpa using key x y x hx h1⟩
    · exact ⟨1, by simpa using key x y (-x) (by linarith) (by rwa [neg_sq])⟩
  by_cases h2 : 81 / 100 * (x ^ 2 + y ^ 2) ≤ y ^ 2
  · rcases le_total 0 y with hy | hy
    · exact ⟨2, by simpa using key x y y hy h2⟩
    · exact ⟨3, by simpa using key x y (-y) (by linarith) (by rwa [neg_sq])⟩
  rw [not_le] at h1 h2
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact ⟨4, by simpa using diag x y hx hy h1 h2⟩
  · have g := diag x (-y) hx (by linarith) (by rwa [neg_sq]) (by rwa [neg_sq])
    rw [neg_sq] at g
    exact ⟨5, by simpa using g⟩
  · have g := diag (-x) y (by linarith) hy (by rwa [neg_sq]) (by rwa [neg_sq])
    rw [neg_sq] at g
    exact ⟨6, by simpa using g⟩
  · have g := diag (-x) (-y) (by linarith) (by linarith) (by rwa [neg_sq, neg_sq])
      (by rwa [neg_sq, neg_sq])
    rw [neg_sq, neg_sq] at g
    exact ⟨7, by simpa using g⟩

/-- The dyadic band of a mode: `|a - μ| ≤ k 2^j` and `W ≥ k 2^j / 2`, proof of
(73.11) [tube:four]. -/
private theorem four_dyadic {n : ℕ} [NeZero n] {k μ : ℝ} (hk : 0 < k) (p : Site n) :
    ∃ j : ℕ, |gridSymbol p - μ| ≤ k * 2 ^ j ∧ k * 2 ^ j ≤ 2 * tubeWt k μ p := by
  classical
  have hex : ∃ j : ℕ, |gridSymbol p - μ| ≤ k * 2 ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (|gridSymbol p - μ| / k) one_lt_two
    refine ⟨j, ?_⟩
    rw [div_lt_iff₀ hk] at hj
    linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  unfold tubeWt
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h3 | h3
  · rw [h3, pow_zero]; linarith [abs_nonneg (gridSymbol p - μ)]
  · have h4 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [not_le] at h4
    have h5 : (2 : ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h3]
    rw [h5]; linarith

/-- The bound for one band and one sector, for all dyadic `Δ`: the count of pairs for `Δ ≤ ck`, the
number of modes for `Δ > ck`, proof of (73.11) [tube:four]. -/
private theorem four_piece {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) : ∃ C k₀ : ℝ, 0 < C ∧ 1 ≤ k₀ ∧
    ∀ (n : ℕ) [NeZero n] (N : ℕ) (k μ Δ : ℝ), k₀ ≤ k → N ^ 4 ≤ n ^ 2 → c₁ * k ^ 2 ≤ μ →
    μ ≤ C₁ * k ^ 2 → 1 ≤ Δ → ∀ (e : ℝ × ℝ), e.1 ^ 2 + e.2 ^ 2 = 1 → ∀ (g : Site n → ℂ) (M : ℝ),
      (∀ q, g q ≠ 0 → lattice_shell q < N ∧ |gridSymbol q - μ| ≤ k * Δ ∧
        9 / 10 * Real.sqrt (freqSq q) ≤ q.1.valMinAbs * e.1 + q.2.valMinAbs * e.2) →
      ∑ p, ‖g p‖ ^ 2 ≤ 2 / (k * Δ) * M →
        (n : ℝ) ^ 2 * ∑ x, ‖tubeInv g x‖ ^ 4 ≤
          C * (k ^ (-(3 / 2) : ℝ) * Δ ^ (-(1 / 2) : ℝ)) * M ^ 2 := by
  obtain ⟨c, C, k₀, hc, hC, hk₀, hp⟩ := tube_pair_count (C₁ := C₁) hc₁
  obtain ⟨B, hB, hb⟩ := tube_band_count C₁
  refine ⟨4 * C + 4 * B * c ^ (-(1 / 2) : ℝ), k₀, by positivity, hk₀, ?_⟩
  intro n _ N k μ Δ hk hN hμ1 hμ2 hΔ e he g M hg hM
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hk0 : 0 < k := by linarith
  have hΔ0 : 0 < Δ := by linarith
  have hμ0 : 0 ≤ μ := (by positivity : 0 ≤ c₁ * k ^ 2).trans hμ1
  have hS0 : 0 ≤ ∑ p, ‖g p‖ ^ 2 := by positivity
  have hS2 : (∑ p, ‖g p‖ ^ 2) ^ 2 ≤ (2 / (k * Δ) * M) ^ 2 := pow_le_pow_left₀ hS0 hM 2
  have hcase : ∀ D : ℝ, 0 ≤ D →
      (∀ s, ((Finset.univ.filter fun p => g p ≠ 0 ∧ g (s - p) ≠ 0).card : ℝ) ≤ D) →
      (n : ℝ) ^ 2 * ∑ x, ‖tubeInv g x‖ ^ 4 ≤ D * (2 / (k * Δ)) ^ 2 * M ^ 2 := by
    intro D hD h
    rw [four_parseval]
    refine (four_conv g hD h).trans ?_
    calc D * (∑ p, ‖g p‖ ^ 2) ^ 2 ≤ D * (2 / (k * Δ) * M) ^ 2 := by gcongr
      _ = _ := by ring
  have hkp : k ^ (-(3 / 2) : ℝ) = k⁻¹ * k ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hk0]; norm_num
  have hk2 : k ^ (-(1 / 2) : ℝ) = (Real.sqrt k)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hk0.le]
  have hD2 : Δ ^ (-(1 / 2) : ℝ) = (Real.sqrt Δ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hΔ0.le]
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hsD : 0 < Real.sqrt Δ := Real.sqrt_pos.2 hΔ0
  have hsk2 := Real.sq_sqrt hk0.le
  have hsD2 := Real.sq_sqrt hΔ0.le
  rcases le_or_gt Δ (c * k) with hcase1 | hcase2
  · refine (hcase (C * (Real.sqrt k * Δ ^ (3 / 2 : ℝ))) (by positivity) fun s => ?_).trans ?_
    · refine le_trans ?_ (hp n N k μ Δ hk hN hμ1 hμ2 hΔ hcase1 e he s)
      refine Nat.cast_le.2 (Finset.card_le_card fun p hp => ?_)
      obtain ⟨g1, g2⟩ := (Finset.mem_filter.1 hp).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun q hq => hg q ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact g1
      · rw [Finset.mem_singleton.1 hq]; exact g2
    · have e1 : Δ ^ (3 / 2 : ℝ) = Δ * Real.sqrt Δ := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hΔ0,
          Real.rpow_one]
      have e2 : C * (Real.sqrt k * Δ ^ (3 / 2 : ℝ)) * (2 / (k * Δ)) ^ 2 =
          4 * C * (k ^ (-(3 / 2) : ℝ) * Δ ^ (-(1 / 2) : ℝ)) := by
        rw [e1, hkp, hk2, hD2]
        field_simp
        rw [hsk2, hsD2]
        ring
      rw [e2]
      gcongr
      have : 0 ≤ 4 * B * c ^ (-(1 / 2) : ℝ) := by positivity
      linarith
  · refine (hcase (B * (k * Δ)) (by positivity) fun s => ?_).trans ?_
    · refine le_trans ?_ (hb n N k μ (k * Δ) hN hk1 (by rwa [abs_of_nonneg hμ0])
        (le_mul_of_one_le_right hk0.le hΔ))
      refine Nat.cast_le.2 (Finset.card_le_card fun p hp => ?_)
      obtain ⟨g1, -⟩ := (Finset.mem_filter.1 hp).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hg p g1).1, (hg p g1).2.1⟩
    · have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
      have hc2 : c ^ (-(1 / 2) : ℝ) = (Real.sqrt c)⁻¹ := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hc.le]
      have e1 : Real.sqrt c * Real.sqrt k ≤ Real.sqrt Δ := by
        rw [← Real.sqrt_mul hc.le]; exact Real.sqrt_le_sqrt hcase2.le
      have e2 : B * (k * Δ) * (2 / (k * Δ)) ^ 2 =
          4 * B * (k⁻¹ * ((Real.sqrt Δ)⁻¹ * (Real.sqrt Δ)⁻¹)) := by
        rw [← mul_inv, Real.mul_self_sqrt hΔ0.le]
        field_simp
        ring
      have e3 : (Real.sqrt Δ)⁻¹ ≤ (Real.sqrt c)⁻¹ * (Real.sqrt k)⁻¹ := by
        rw [← mul_inv]; exact inv_anti₀ (by positivity) e1
      rw [e2, hkp, hk2, hD2, hc2]
      calc 4 * B * (k⁻¹ * ((Real.sqrt Δ)⁻¹ * (Real.sqrt Δ)⁻¹)) * M ^ 2 ≤
            4 * B * (k⁻¹ * ((Real.sqrt c)⁻¹ * (Real.sqrt k)⁻¹ * (Real.sqrt Δ)⁻¹)) * M ^ 2 := by
            gcongr
        _ = 4 * B * (Real.sqrt c)⁻¹ * (k⁻¹ * (Real.sqrt k)⁻¹ * (Real.sqrt Δ)⁻¹) * M ^ 2 := by ring
        _ ≤ _ := by gcongr; linarith

/-- A sum of powers over a finite set of exponents is at most the geometric series, proof of
(73.11) [tube:four]. -/
private theorem four_geom (S : Finset ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑ j ∈ S, r ^ j ≤ (1 - r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun j _ => pow_nonneg h0 j

/-- The low modes stay below `√n` when `N⁸ ≤ n³`, §73.2 [tube:aux]. -/
private theorem four_size {n N : ℕ} [NeZero n] (hN : N ^ 8 ≤ n ^ 3) : N ^ 4 ≤ n ^ 2 := by
  by_contra hcon
  have h1 : n ^ 4 < N ^ 8 := by
    calc n ^ 4 = (n ^ 2) ^ 2 := by ring
      _ < (N ^ 4) ^ 2 := Nat.pow_lt_pow_left (not_le.1 hcon) (by norm_num)
      _ = _ := by ring
  have h2 : n ^ 3 ≤ n ^ 4 :=
    Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne n)) (by norm_num)
  omega

/-! ### The weighted bound -/

/-- (73.11) [tube:four], raised to the fourth power. -/
theorem tube_four (A : ℕ) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) : ∃ C k₀ : ℝ, 0 < C ∧ 1 ≤ k₀ ∧
    ∀ (n : ℕ) [NeZero n] (k μ : ℝ), k₀ ≤ k → tubeSize A k ^ 8 ≤ n ^ 3 → c₁ * k ^ 2 ≤ μ →
      μ ≤ C₁ * k ^ 2 → ∀ z : Site n → ℂ,
        (n : ℝ) ^ 2 * ∑ x, ‖tubeInv (fun p => (((Real.sqrt (tubeWt k μ p))⁻¹ : ℝ) : ℂ) *
            tubeCut (tubeSize A k) z p) x‖ ^ 4 ≤
          C * k ^ (-(3 / 2) : ℝ) * (∑ p, ‖z p‖ ^ 2) ^ 2 := by
  classical
  obtain ⟨C, k₀, hC, hk₀, hpiece⟩ := four_piece (C₁ := C₁) hc₁
  obtain ⟨e, he, hsec⟩ := four_sectors
  obtain ⟨r, hr0, hr1, hr4⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ^ 4 = 2 ^ (-(1 / 2) : ℝ) :=
    ⟨2 ^ (-(1 / 8) : ℝ), by positivity,
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num), by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num⟩
  have hr1' : 0 < 1 - r := by linarith
  refine ⟨(8 * (1 - r)⁻¹) ^ 4 * C, k₀, by positivity, hk₀, ?_⟩
  intro n _ k μ hk hN hμ1 hμ2 z
  have hk0 : 0 < k := by linarith
  set N := tubeSize A k with hNdef
  have hN4 : N ^ 4 ≤ n ^ 2 := four_size hN
  set M := ∑ p, ‖z p‖ ^ 2 with hMdef
  have hM : 0 ≤ M := by positivity
  set g : Site n → ℂ := fun p => (((Real.sqrt (tubeWt k μ p))⁻¹ : ℝ) : ℂ) * tubeCut N z p with hg
  have hW : ∀ p : Site n, 0 < tubeWt k μ p := fun p => by
    unfold tubeWt; linarith [abs_nonneg (gridSymbol p - μ)]
  have hg2 : ∀ p, ‖g p‖ ^ 2 ≤ (tubeWt k μ p)⁻¹ * ‖z p‖ ^ 2 := by
    intro p
    rw [hg]
    simp only
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (hW p).le]
    have h0 := (hW p).le
    gcongr
    unfold tubeCut
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hgN : ∀ p, g p ≠ 0 → lattice_shell p < N := by
    intro p hp
    by_contra hcon
    refine hp ?_
    rw [hg]
    simp only [tubeCut, ite_eq_right hcon, mul_zero]
  choose j hj1 hj2 using fun p : Site n => four_dyadic (μ := μ) hk0 p
  choose i hi using fun p : Site n => hsec p.1.valMinAbs p.2.valMinAbs
  obtain ⟨G, hG⟩ : ∃ G : ℕ × Fin 8 → Site n → ℂ,
      G = fun t p => if (j p, i p) = t then g p else 0 := ⟨_, rfl⟩
  set S := (Finset.univ.image j) ×ˢ (Finset.univ : Finset (Fin 8)) with hS
  have hsum : ∀ x, tubeInv g x = ∑ t ∈ S, tubeInv (G t) x := by
    intro x
    simp only [tubeInv]
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg ((n : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun p _ => ?_)
    rw [← Finset.sum_mul, hG]
    simp only
    rw [Finset.sum_ite_eq, ite_eq_left]
    exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_univ _⟩
  obtain ⟨β, hβ0, hβ⟩ : ∃ β : ℝ, 0 ≤ β ∧ β ^ 4 = C * k ^ (-(3 / 2) : ℝ) * M ^ 2 := by
    have h0 : 0 ≤ C * k ^ (-(3 / 2) : ℝ) * M ^ 2 := by positivity
    refine ⟨(C * k ^ (-(3 / 2) : ℝ) * M ^ 2) ^ (1 / 4 : ℝ), by positivity, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  have hpc : ∀ t ∈ S, (n : ℝ) ^ 2 * ∑ x, ‖tubeInv (G t) x‖ ^ 4 ≤ (β * r ^ t.1) ^ 4 := by
    intro t _
    have hsupp : ∀ q, G t q ≠ 0 → (j q, i q) = t ∧ g q ≠ 0 := by
      intro q hq
      rw [hG] at hq
      simp only at hq
      by_cases h : (j q, i q) = t
      · rw [ite_eq_left h] at hq; exact ⟨h, hq⟩
      · exact absurd (ite_eq_right h) hq
    have h1 := hpiece n N k μ (2 ^ t.1) hk hN4 hμ1 hμ2 (one_le_pow₀ (by norm_num)) (e t.2) (he t.2)
      (G t) M (fun q hq => ?_) ?_
    · refine h1.trans (le_of_eq ?_)
      have e1 : ((2 : ℝ) ^ t.1) ^ (-(1 / 2) : ℝ) = (r ^ t.1) ^ 4 := by
        rw [← pow_mul, mul_comm, pow_mul, hr4, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
      rw [mul_pow, hβ, e1]; ring
    · obtain ⟨h2, h3⟩ := hsupp q hq
      refine ⟨hgN q h3, ?_, ?_⟩
      · rw [← h2]; exact hj1 q
      · rw [← h2]; exact hi q
    · rw [hMdef, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases h4 : G t q = 0
      · rw [h4, norm_zero, zero_pow two_ne_zero]; positivity
      obtain ⟨h2, -⟩ := hsupp q h4
      have h5 : G t q = g q := by
        rw [hG]
        simp only [ite_eq_left h2]
      rw [h5]
      refine (hg2 q).trans ?_
      gcongr
      rw [← h2, inv_eq_one_div, div_le_div_iff₀ (hW q) (by positivity)]
      linarith [hj2 q]
  have htri := four_triangle S (fun t => tubeInv (G t)) (fun t => β * r ^ t.1)
    (sq_nonneg (n : ℝ)) (fun t _ => by positivity) hpc
  simp only [hsum]
  refine htri.trans ?_
  have hS1 : ∑ t ∈ S, β * r ^ t.1 ≤ β * (8 * (1 - r)⁻¹) := by
    rw [hS, Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h := four_geom (Finset.univ.image j) hr0.le hr1
    calc ((8 : ℕ) : ℝ) * (β * ∑ j' ∈ Finset.univ.image j, r ^ j') ≤
          ((8 : ℕ) : ℝ) * (β * (1 - r)⁻¹) := by gcongr
      _ = _ := by push_cast; ring
  calc (∑ t ∈ S, β * r ^ t.1) ^ 4 ≤ (β * (8 * (1 - r)⁻¹)) ^ 4 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun t _ => by positivity) hS1 4
    _ = _ := by rw [mul_pow, hβ]; ring

/-! ### The Lipschitz constant of the norm of `X` -/

/-- The norm `H^0` is the Euclidean norm, §73.1 [tube:fourier]. -/
private theorem four_sob_zero {n : ℕ} [NeZero n] (f : Site n → ℂ) :
    tubeSob 0 f ^ 2 = ∑ p, ‖f p‖ ^ 2 := by
  rw [tubeSob, Real.sq_sqrt (by positivity)]
  simp

/-- The norm `H^t` is nonnegative, §73.1 [tube:fourier]. -/
private theorem four_sob_nonneg {n : ℕ} [NeZero n] (t : ℝ) (f : Site n → ℂ) :
    0 ≤ tubeSob t f :=
  Real.sqrt_nonneg _

/-- The operator on the full index set whose norm is `tubeNorm`, §73.4 [tube:annulus]. -/
private theorem four_apply_norm {n : ℕ} [NeZero n] (X : Matrix (Site n) (Site n) ℂ)
    (g : Site n → ℂ) :
    let v : EuclideanSpace ℂ (Finset.univ : Finset (Site n)) := WithLp.toLp 2 fun q => g q
    ‖v‖ = tubeSob 0 g ∧
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (X.submatrix
        (fun x : (Finset.univ : Finset (Site n)) => (x : Site n))
        fun y : (Finset.univ : Finset (Site n)) => (y : Site n))) v‖ = tubeSob 0 (X.mulVec g) := by
  intro v
  have h1 : ∀ p : (Finset.univ : Finset (Site n)), (Matrix.toEuclideanLin (X.submatrix
      (fun x : (Finset.univ : Finset (Site n)) => (x : Site n))
      fun y : (Finset.univ : Finset (Site n)) => (y : Site n)) v) p = X.mulVec g p := by
    intro p
    rw [Matrix.toLpLin_apply]
    simp only [v, mulVec, dotProduct, submatrix_apply]
    exact Finset.sum_coe_sort Finset.univ fun q => X p q * g q
  constructor
  · rw [EuclideanSpace.norm_eq, tubeSob]
    refine congrArg Real.sqrt ?_
    simp only [Real.rpow_zero, one_mul, v]
    exact Finset.sum_coe_sort Finset.univ fun q => ‖g q‖ ^ 2
  · rw [LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_eq, tubeSob]
    refine congrArg Real.sqrt ?_
    simp only [Real.rpow_zero, one_mul, h1]
    exact Finset.sum_coe_sort Finset.univ fun q => ‖X.mulVec g q‖ ^ 2

/-- A bound of the bilinear form is a bound of the norm, §73.4 [tube:annulus]. -/
private theorem four_norm_le_form {n : ℕ} [NeZero n] {X : Matrix (Site n) (Site n) ℂ} {T : ℝ}
    (hT : 0 ≤ T)
    (h : ∀ f g : Site n → ℂ, ‖star f ⬝ᵥ X.mulVec g‖ ≤ T * tubeSob 0 f * tubeSob 0 g) :
    tubeNorm X ≤ T := by
  refine ContinuousLinearMap.opNorm_le_bound _ hT fun v => ?_
  obtain ⟨g, rfl⟩ : ∃ g : Site n → ℂ,
      v = (WithLp.toLp 2 fun q : (Finset.univ : Finset (Site n)) => g q) :=
    ⟨fun q => v ⟨q, Finset.mem_univ q⟩, rfl⟩
  obtain ⟨hv, hXv⟩ := four_apply_norm X g
  rw [hXv, hv]
  have h1 := h (X.mulVec g) g
  have h2 : ‖star (X.mulVec g) ⬝ᵥ X.mulVec g‖ = tubeSob 0 (X.mulVec g) ^ 2 := by
    rw [four_sob_zero]
    have h3 : star (X.mulVec g) ⬝ᵥ X.mulVec g = ((∑ p, ‖X.mulVec g p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_sum, Complex.ofReal_pow]
    rw [h3, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h2] at h1
  rcases (four_sob_nonneg 0 (X.mulVec g)).eq_or_lt with h3 | h3
  · rw [← h3]
    exact mul_nonneg hT (four_sob_nonneg _ _)
  · nlinarith

/-- The transform is the adjoint of its inverse, §73.1 [tube:fourier]. -/
private theorem four_dot_hat {n : ℕ} [NeZero n] (f h : Site n → ℂ) :
    star f ⬝ᵥ tubeHat h = star (tubeInv f) ⬝ᵥ h := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [dotProduct, Pi.star_apply, tubeHat, tubeInv, gridHat, Finset.mul_sum, star_mul',
    star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [star_inv₀, Complex.star_def, Complex.conj_natCast]
  field_simp

/-- The form of `X` is `-n Σ_x V_x` times the product of two inverse transforms,
§73.4 [tube:annulus]. -/
private theorem four_form {n : ℕ} [NeZero n] (N : ℕ) (k μ : ℝ) (δ : Site n → ℝ)
    (f g : Site n → ℂ) :
    star f ⬝ᵥ (tubeX N k μ δ).mulVec g =
      star (tubeInv fun p => (((Real.sqrt (tubeWt k μ p))⁻¹ : ℝ) : ℂ) * tubeCut N f p) ⬝ᵥ
        fun x => ((-(n * δ x) : ℝ) : ℂ) *
          tubeInv (fun p => (((Real.sqrt (tubeWt k μ p))⁻¹ : ℝ) : ℂ) * tubeCut N g p) x := by
  rw [← four_dot_hat]
  have h1 : tubeHat (fun x => ((-(n * δ x) : ℝ) : ℂ) *
        tubeInv (fun p => (((Real.sqrt (tubeWt k μ p))⁻¹ : ℝ) : ℂ) * tubeCut N g p) x) =
      fun p => ∑ q, tubeXi δ (p - q) *
        ((((Real.sqrt (tubeWt k μ q))⁻¹ : ℝ) : ℂ) * tubeCut N g q) := by
    funext p
    rw [tubeHat_mul, (tubeHat_inv fun p =>
      (((Real.sqrt (tubeWt k μ p))⁻¹ : ℝ) : ℂ) * tubeCut N g p).2.1]
  rw [h1]
  simp only [dotProduct, mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : lattice_shell p < N
  · simp only [tubeCut, ite_eq_left hp, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [mul_comm (((Real.sqrt (tubeWt k μ p))⁻¹ : ℝ) : ℂ), mul_assoc]
    refine congrArg (fun w : ℂ => (starRingEnd ℂ) (f p) * w) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : lattice_shell q < N
    · simp only [tubeX, Matrix.of_apply, ite_eq_left (And.intro hp hq), ite_eq_left hq, mul_inv]
      push_cast; ring
    · have h2 : ¬(lattice_shell p < N ∧ lattice_shell q < N) := fun h => hq h.2
      simp only [tubeX, Matrix.of_apply, ite_eq_right h2, ite_eq_right hq, zero_mul, mul_zero]
  · have h2 : ∀ q : Site n, ¬(lattice_shell p < N ∧ lattice_shell q < N) := fun q h => hp h.1
    simp only [tubeCut, tubeX, Matrix.of_apply, ite_eq_right hp, ite_eq_right (h2 _), zero_mul,
      mul_zero, star_zero, Finset.sum_const_zero]

/-- Hölder's inequality with the exponents 2, 4, 4 for the form of `X`, §73.4 [tube:annulus]. -/
private theorem four_holder {n : ℕ} [NeZero n] (δ : Site n → ℝ) (u v : Site n → ℂ) :
    ‖star u ⬝ᵥ fun x => ((-(n * δ x) : ℝ) : ℂ) * v x‖ ≤ Real.sqrt (∑ x, δ x ^ 2) *
      (n * Real.sqrt (Real.sqrt (∑ x, ‖u x‖ ^ 4) * Real.sqrt (∑ x, ‖v x‖ ^ 4))) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have g1 : ‖star u ⬝ᵥ fun x => ((-(n * δ x) : ℝ) : ℂ) * v x‖ ≤
      n * ∑ x, |δ x| * (‖u x‖ * ‖v x‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_mul, Nat.abs_cast]
    ring
  have g2 : ∑ x, |δ x| * (‖u x‖ * ‖v x‖) ≤ Real.sqrt (∑ x, δ x ^ 2) *
      Real.sqrt (Real.sqrt (∑ x, ‖u x‖ ^ 4) * Real.sqrt (∑ x, ‖v x‖ ^ 4)) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    simp only [sq_abs, mul_pow]
    gcongr
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
    simp only [← pow_mul]
  calc _ ≤ n * (Real.sqrt (∑ x, δ x ^ 2) *
        Real.sqrt (Real.sqrt (∑ x, ‖u x‖ ^ 4) * Real.sqrt (∑ x, ‖v x‖ ^ 4))) :=
        g1.trans (mul_le_mul_of_nonneg_left g2 hn)
    _ = _ := by ring

/-- The Lipschitz constant of `‖X‖` in the array is at most `C k^{-3/4}`, §73.4 [tube:annulus]. -/
theorem tubeNorm_lipschitz (A : ℕ) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) : ∃ C k₀ : ℝ, 0 < C ∧ 1 ≤ k₀ ∧
    ∀ (n : ℕ) [NeZero n] (k μ : ℝ), k₀ ≤ k → tubeSize A k ^ 8 ≤ n ^ 3 → c₁ * k ^ 2 ≤ μ →
      μ ≤ C₁ * k ^ 2 → ∀ V V' : Site n → ℝ,
        |tubeNorm (tubeX (tubeSize A k) k μ V) - tubeNorm (tubeX (tubeSize A k) k μ V')| ≤
          C * k ^ (-(3 / 4) : ℝ) * Real.sqrt (∑ x, (V x - V' x) ^ 2) := by
  obtain ⟨C, k₀, hC, hk₀, hf⟩ := tube_four A (C₁ := C₁) hc₁
  refine ⟨Real.sqrt C, k₀, by positivity, hk₀, ?_⟩
  intro n _ k μ hk hN hμ1 hμ2 V V'
  have hk0 : 0 < k := by linarith
  set N := tubeSize A k with hNdef
  obtain ⟨u, hu⟩ : ∃ u : (Site n → ℂ) → Site n → ℂ, ∀ z, u z = tubeInv (fun p =>
    (((Real.sqrt (tubeWt k μ p))⁻¹ : ℝ) : ℂ) * tubeCut N z p) := ⟨_, fun _ => rfl⟩
  have hform : ∀ (δ : Site n → ℝ) (f g : Site n → ℂ), star f ⬝ᵥ (tubeX N k μ δ).mulVec g =
      star (u f) ⬝ᵥ fun x => ((-(n * δ x) : ℝ) : ℂ) * u g x := by
    intro δ f g
    rw [hu, hu]; exact four_form N k μ δ f g
  have h4 : ∀ z : Site n → ℂ, n * Real.sqrt (∑ x, ‖u z x‖ ^ 4) ≤
      Real.sqrt C * k ^ (-(3 / 4) : ℝ) * tubeSob 0 z ^ 2 := by
    intro z
    have h5 := hf n k μ hk hN hμ1 hμ2 z
    rw [← hu] at h5
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt hC.le,
      four_sob_zero]
    refine h5.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast (k ^ (-(3 / 4) : ℝ)), ← Real.rpow_mul hk0.le]
    norm_num
  have h6 : ∀ (δ : Site n → ℝ) (f g : Site n → ℂ), ‖star f ⬝ᵥ (tubeX N k μ δ).mulVec g‖ ≤
      Real.sqrt C * k ^ (-(3 / 4) : ℝ) * Real.sqrt (∑ x, δ x ^ 2) * tubeSob 0 f *
        tubeSob 0 g := by
    intro δ f g
    rw [hform]
    have g3 : n * Real.sqrt (Real.sqrt (∑ x, ‖u f x‖ ^ 4) * Real.sqrt (∑ x, ‖u g x‖ ^ 4)) ≤
        Real.sqrt C * k ^ (-(3 / 4) : ℝ) * tubeSob 0 f * tubeSob 0 g := by
      have s1 := four_sob_nonneg 0 f
      have s2 := four_sob_nonneg 0 g
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc _ = (n * Real.sqrt (∑ x, ‖u f x‖ ^ 4)) * (n * Real.sqrt (∑ x, ‖u g x‖ ^ 4)) := by ring
        _ ≤ _ := mul_le_mul (h4 f) (h4 g) (by positivity) (by positivity)
        _ = _ := by ring
    refine (four_holder δ (u f) (u g)).trans
      ((mul_le_mul_of_nonneg_left g3 (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
    ring
  have h7 : ∀ V V' : Site n → ℝ, tubeNorm (tubeX N k μ V) ≤ tubeNorm (tubeX N k μ V') +
      Real.sqrt C * k ^ (-(3 / 4) : ℝ) * Real.sqrt (∑ x, (V x - V' x) ^ 2) := by
    intro V V'
    have p1 : 0 ≤ tubeNorm (tubeX N k μ V') := norm_nonneg _
    refine four_norm_le_form (by positivity) fun f g => ?_
    have e : star f ⬝ᵥ (tubeX N k μ V).mulVec g = star f ⬝ᵥ (tubeX N k μ V').mulVec g +
        star f ⬝ᵥ (tubeX N k μ fun x => V x - V' x).mulVec g := by
      rw [hform, hform, hform, ← dotProduct_add]
      refine congrArg (star (u f) ⬝ᵥ ·) (funext fun x => ?_)
      rw [Pi.add_apply]
      push_cast
      ring
    rw [e, add_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((tubeNorm_facts n N k μ).2 V' f g) (h6 _ f g))
  have a1 := h7 V V'
  have a2 := h7 V' V
  have a3 : ∑ x, (V' x - V x) ^ 2 = ∑ x, (V x - V' x) ^ 2 :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [a3] at a2
  rw [abs_le]
  constructor <;> linarith

end AndersonEdge
