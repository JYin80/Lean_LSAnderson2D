module

public import AndersonEdge.Bridge
public import Anderson2D.Fourier.Torus
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The free resolvent at the band edges

The symbol `ω(k) = 4 - σ (2 cos k₁ + 2 cos k₂)`, `σ = 1` or `-1`, on the frequencies of the torus:
the count of frequencies in an energy layer, the two sums in the proof of Lemma 36 [up:basic], and
the resulting bounds of the free resolvent `R` used in (75.4) [up:eq4] and (75.5) [up:eq5].
-/

@[expose] public section

open Anderson2D.Fourier

noncomputable section

namespace AndersonEdge

/-- The free resolvent `(z - A)⁻¹` on the torus; the matrix `R` of (75.4) [up:eq4] is its value at
`z = E - iη - λ² m`. -/
def freeR (l : ℕ) [NeZero l] (z : ℂ) : Matrix (Site l) (Site l) ℂ :=
  (z • (1 : Matrix (Site l) (Site l) ℂ) - hopping l)⁻¹

/-! ### Frequencies of one coordinate -/

/-- Points whose differences lie in `dℤ` and are at most `Δ` number at most `Δ / d + 1`. -/
private theorem free_lattice_card {ι : Type*} (S : Finset ι) (f : ι → ℝ) {d Δ : ℝ} (hd : 0 < d)
    (hΔ : 0 ≤ Δ) (hinj : Set.InjOn f S) (hlat : ∀ i ∈ S, ∀ j ∈ S, ∃ n : ℤ, f i - f j = n * d)
    (hdiam : ∀ i ∈ S, ∀ j ∈ S, f i - f j ≤ Δ) : (S.card : ℝ) ≤ Δ / d + 1 := by
  rcases S.eq_empty_or_nonempty with h | h
  · subst h
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image f h
  have hq : ∀ i ∈ S, ∃ n : ℤ, (f i - f i₀) / d = n := by
    intro i hi
    obtain ⟨n, hn⟩ := hlat i hi i₀ hi₀
    exact ⟨n, by rw [hn, mul_div_cancel_right₀ _ hd.ne']⟩
  have hmap : ∀ i ∈ S, ⌊(f i - f i₀) / d⌋ ∈ Finset.Icc (0 : ℤ) ⌊Δ / d⌋ := fun i hi =>
    Finset.mem_Icc.2 ⟨Int.floor_nonneg.2 (div_nonneg (sub_nonneg.2 (hmin i hi)) hd.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right (hdiam i hi i₀ hi₀) hd.le)⟩
  have hinj' : Set.InjOn (fun i => ⌊(f i - f i₀) / d⌋) S := by
    intro i hi j hj hij
    obtain ⟨n, hn⟩ := hq i hi
    obtain ⟨m, hm⟩ := hq j hj
    simp only [hn, hm, Int.floor_intCast] at hij
    rw [hij, ← hm, div_left_inj₀ hd.ne', sub_left_inj] at hn
    exact hinj hi hj hn
  have hcard := Finset.card_le_card_of_injOn _ hmap hinj'
  rw [Int.card_Icc, sub_zero] at hcard
  have h0 : 0 ≤ ⌊Δ / d⌋ := Int.floor_nonneg.2 (div_nonneg hΔ hd.le)
  have h1 : (S.card : ℤ) ≤ ⌊Δ / d⌋ + 1 := by omega
  have h2 : (S.card : ℝ) ≤ (⌊Δ / d⌋ : ℝ) + 1 := by exact_mod_cast h1
  exact h2.trans (by gcongr; exact Int.floor_le _)

/-- Representatives in `[-π, π]` of the frequencies of one coordinate, shifted by `π` for `σ = -1`
as in the reflected case of §75 [dense]; they lie on a grid of step `2π / l`. -/
private theorem free_angle (l : ℕ) [NeZero l] {sg : ℝ} (hsg : IsEdgeSign sg) :
    ∃ y : ZMod l → ℝ, Function.Injective y ∧ (∀ j, |y j| ≤ Real.pi) ∧
      (∀ j, Real.cos (y j) = sg * Real.cos (freq l j)) ∧
      ∀ i j, ∃ n : ℤ, y i - y j = n * (2 * Real.pi / l) := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, ∀ x, Real.cos (x + φ) = sg * Real.cos x := by
    rcases hsg with h | h
    · exact ⟨0, fun x => by rw [add_zero, h, one_mul]⟩
    · exact ⟨Real.pi, fun x => by rw [Real.cos_add_pi, h, neg_one_mul]⟩
  set r : ZMod l → ℤ := fun j => round ((freq l j + φ) / (2 * Real.pi)) with hr
  set y : ZMod l → ℝ := fun j => freq l j + φ - r j * (2 * Real.pi) with hy
  have hlat : ∀ i j, y i - y j =
      (((i.val : ℤ) - j.val - (r i - r j) * l : ℤ) : ℝ) * (2 * Real.pi / l) := by
    intro i j
    simp only [hy, freq]
    push_cast
    field_simp
    ring
  refine ⟨y, fun i j hij => ?_, fun j => ?_, fun j => ?_, fun i j => ⟨_, hlat i j⟩⟩
  · have h := hlat i j
    rw [hij, sub_self] at h
    have h0 : (((i.val : ℤ) - j.val - (r i - r j) * l : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.1 h.symm).resolve_right (div_ne_zero Real.two_pi_pos.ne' hl)
    have h1 : (i.val : ℤ) - j.val - (r i - r j) * l = 0 := by exact_mod_cast h0
    have h2 : (i.val : ℤ) - j.val = 0 :=
      Int.eq_zero_of_abs_lt_dvd (m := (l : ℤ)) ⟨r i - r j, by linarith⟩
        (abs_sub_lt_iff.2 ⟨by have := ZMod.val_lt i; omega, by have := ZMod.val_lt j; omega⟩)
    exact ZMod.val_injective l (by omega)
  · have h := abs_sub_round ((freq l j + φ) / (2 * Real.pi))
    have hy' : y j = ((freq l j + φ) / (2 * Real.pi) - r j) * (2 * Real.pi) := by
      simp only [hy]
      field_simp
    rw [hy', abs_mul, abs_of_pos Real.two_pi_pos]
    calc |(freq l j + φ) / (2 * Real.pi) - r j| * (2 * Real.pi)
        ≤ 1 / 2 * (2 * Real.pi) := by gcongr
      _ = Real.pi := by ring
  · simp only [hy]
    rw [Real.cos_sub_int_mul_two_pi, hφ]

/-- At most `1 + l √r / 2` frequencies of one coordinate have `2 - 2σ cos k ≤ r`. -/
private theorem free_count_low (l : ℕ) [NeZero l] {sg : ℝ} (hsg : IsEdgeSign sg) {r : ℝ}
    (hr : 0 ≤ r) :
    ((Finset.univ.filter fun j : ZMod l => 2 - 2 * sg * Real.cos (freq l j) ≤ r).card : ℝ) ≤
      1 + (l : ℝ) * Real.sqrt r / 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  obtain ⟨y, hinj, hpi, hcos, hlat⟩ := free_angle l hsg
  have hy : ∀ j ∈ Finset.univ.filter (fun j : ZMod l => 2 - 2 * sg * Real.cos (freq l j) ≤ r),
      |y j| ≤ Real.pi * Real.sqrt r / 2 := by
    intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    rw [mul_assoc, ← hcos j] at hj'
    have h := Real.cos_le_one_sub_mul_cos_sq (hpi j)
    have h2 : (y j) ^ 2 ≤ (Real.pi * Real.sqrt r / 2) ^ 2 := by
      have h3 : 2 / Real.pi ^ 2 * (y j) ^ 2 ≤ r / 2 := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
      rw [div_pow, mul_pow, Real.sq_sqrt hr]
      linarith
    exact abs_le_of_sq_le_sq h2 (by positivity)
  have h := free_lattice_card _ y (d := 2 * Real.pi / l) (Δ := Real.pi * Real.sqrt r)
    (by positivity) (by positivity) hinj.injOn (fun i _ j _ => hlat i j) fun i hi j hj => by
      have h1 := (abs_le.1 (hy i hi)).2
      have h2 := (abs_le.1 (hy j hj)).1
      linarith
  refine h.trans_eq ?_
  field_simp
  ring

/-- At most `2 + l h / (2 √p)` frequencies of one coordinate have `p ≤ 2 - 2σ cos k ≤ p + h`,
for `p + h ≤ 3 / 2`. -/
private theorem free_count_band (l : ℕ) [NeZero l] {sg : ℝ} (hsg : IsEdgeSign sg) {p h : ℝ}
    (hp : 0 < p) (hh : 0 ≤ h) (hph : p + h ≤ 3 / 2) :
    ((Finset.univ.filter fun j : ZMod l => p ≤ 2 - 2 * sg * Real.cos (freq l j) ∧
      2 - 2 * sg * Real.cos (freq l j) ≤ p + h).card : ℝ) ≤
      2 + (l : ℝ) * h / (2 * Real.sqrt p) := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  obtain ⟨y, hinj, hpi, hcos, hlat⟩ := free_angle l hsg
  set S := Finset.univ.filter fun j : ZMod l => p ≤ 2 - 2 * sg * Real.cos (freq l j) ∧
      2 - 2 * sg * Real.cos (freq l j) ≤ p + h with hS
  have hmem : ∀ j ∈ S, p ≤ 2 - 2 * Real.cos |y j| ∧ 2 - 2 * Real.cos |y j| ≤ p + h ∧
      Real.sqrt p ≤ |y j| ∧ |y j| ≤ Real.pi / 2 := by
    intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    rw [mul_assoc, ← hcos j, ← Real.cos_abs] at hj'
    refine ⟨hj'.1, hj'.2, ?_, ?_⟩
    · have h1 := Real.one_sub_sq_div_two_le_cos (x := |y j|)
      exact (Real.sqrt_le_left (abs_nonneg _)).2 (by linarith [hj'.1])
    · by_contra hc
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_le.1 hc).le
        (by have := hpi j; have := Real.pi_pos; linarith)
      linarith [hj'.2]
  have hgap : ∀ i ∈ S, ∀ j ∈ S, |y i| - |y j| ≤ Real.pi ^ 2 * h / (8 * Real.sqrt p) := by
    intro i hi j hj
    rcases le_or_gt |y i| |y j| with hle | hlt
    · exact (sub_nonpos.2 hle).trans (by positivity)
    obtain ⟨-, hi2, hi3, hi4⟩ := hmem i hi
    obtain ⟨hj1, -, hj3, hj4⟩ := hmem j hj
    have ha0 := abs_nonneg (y j)
    generalize |y j| = a at *
    generalize |y i| = b at *
    have h1 : 2 / Real.pi * ((a + b) / 2) ≤ Real.sin ((a + b) / 2) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have h2 : 2 / Real.pi * ((b - a) / 2) ≤ Real.sin ((b - a) / 2) :=
      Real.mul_le_sin (by linarith) (by linarith [Real.pi_pos])
    have h3 : Real.cos a - Real.cos b = 2 * Real.sin ((a + b) / 2) * Real.sin ((b - a) / 2) := by
      rw [Real.cos_sub_cos, show (a - b) / 2 = -((b - a) / 2) by ring, Real.sin_neg]
      ring
    have h4 : 2 * (2 / Real.pi * ((a + b) / 2)) * (2 / Real.pi * ((b - a) / 2)) ≤
        Real.cos a - Real.cos b := by
      have e1 : 0 ≤ 2 / Real.pi * ((a + b) / 2) :=
        mul_nonneg (by positivity) (by linarith)
      have e2 : 0 ≤ 2 / Real.pi * ((b - a) / 2) :=
        mul_nonneg (by positivity) (by linarith)
      rw [h3]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) h2 e2
        (mul_nonneg zero_le_two (e1.trans h1))
    have h5 : (a + b) * (b - a) ≤ Real.pi ^ 2 * h / 4 := by
      have e : 2 * (2 / Real.pi * ((a + b) / 2)) * (2 / Real.pi * ((b - a) / 2)) =
          (a + b) * (b - a) * 2 / Real.pi ^ 2 := by ring
      have : (a + b) * (b - a) * 2 / Real.pi ^ 2 ≤ h / 2 := by
        rw [← e]
        linarith
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have h6 : 2 * Real.sqrt p * (b - a) ≤ (a + b) * (b - a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hhalf : ∀ T : Finset (ZMod l),
      (∀ i ∈ T, ∀ j ∈ T, y i - y j ≤ Real.pi ^ 2 * h / (8 * Real.sqrt p)) →
      (T.card : ℝ) ≤ Real.pi * h * l / (16 * Real.sqrt p) + 1 := by
    intro T hT
    have := free_lattice_card T y (d := 2 * Real.pi / l)
      (Δ := Real.pi ^ 2 * h / (8 * Real.sqrt p))
      (by positivity) (by positivity) hinj.injOn (fun i _ j _ => hlat i j) hT
    refine this.trans_eq ?_
    field_simp
    ring
  have h1 := hhalf (S.filter fun j => 0 ≤ y j) fun i hi j hj => by
    obtain ⟨hi, hi0⟩ := Finset.mem_filter.1 hi
    obtain ⟨hj, hj0⟩ := Finset.mem_filter.1 hj
    have := hgap i hi j hj
    rwa [abs_of_nonneg hi0, abs_of_nonneg hj0] at this
  have h2 := hhalf (S.filter fun j => ¬0 ≤ y j) fun i hi j hj => by
    obtain ⟨hi, hi0⟩ := Finset.mem_filter.1 hi
    obtain ⟨hj, hj0⟩ := Finset.mem_filter.1 hj
    have := hgap j hj i hi
    rw [abs_of_neg (not_le.1 hi0), abs_of_neg (not_le.1 hj0)] at this
    linarith
  have hsplit : (S.card : ℝ) = ((S.filter fun j => 0 ≤ y j).card : ℝ) +
      ((S.filter fun j => ¬0 ≤ y j).card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) fun j => 0 ≤ y j).symm
  have h3 : Real.pi * h * l / (16 * Real.sqrt p) * 2 ≤ (l : ℝ) * h / (2 * Real.sqrt p) := by
    have e : Real.pi * h * l / (16 * Real.sqrt p) * 2 =
        Real.pi / 4 * ((l : ℝ) * h / (2 * Real.sqrt p)) := by
      field_simp
      ring
    rw [e]
    exact mul_le_of_le_one_left (by positivity) (by linarith [Real.pi_le_four])
  linarith

/-! ### The layer count -/

/-- The symbol `ω` is the sum of one term for each coordinate. -/
private theorem free_symbol_split (l : ℕ) (sg : ℝ) (k : Site l) :
    4 - sg * dispersion l k =
      (2 - 2 * sg * Real.cos (freq l k.1)) + (2 - 2 * sg * Real.cos (freq l k.2)) := by
  simp only [dispersion, symbol]
  ring

/-- Each of the two terms of `ω` is nonnegative. -/
private theorem free_part_nonneg {sg : ℝ} (hsg : IsEdgeSign sg) (x : ℝ) :
    0 ≤ 2 - 2 * sg * Real.cos x := by
  have := Real.cos_le_one x
  have := Real.neg_one_le_cos x
  rcases hsg with h | h <;> rw [h] <;> linarith

/-- The number of frequencies in the layer `t ≤ ω(k) ≤ t + h` is `O(l² h)`, for both signs and all
sides; it replaces the level density in the proof of Lemma 36 [up:basic]. -/
theorem free_layer_count : ∃ C : ℝ, 0 < C ∧ ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l] (t h : ℝ),
    0 ≤ t → 0 < h → 1 ≤ (l : ℝ) * h → t + h ≤ 3 / 2 →
    ((Finset.univ.filter fun k : Site l =>
      t ≤ 4 - sg * dispersion l k ∧ 4 - sg * dispersion l k ≤ t + h).card : ℝ) ≤
        C * (l : ℝ) ^ 2 * h := by
  refine ⟨16, by norm_num, fun sg hsg l _ t h ht hh hlh hth => ?_⟩
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hlh' : (l : ℝ) ≤ (l : ℝ) ^ 2 * h := by
    calc (l : ℝ) = l * 1 := (mul_one _).symm
      _ ≤ l * (l * h) := by gcongr
      _ = (l : ℝ) ^ 2 * h := by ring
  have hQ : 1 ≤ (l : ℝ) ^ 2 * h := hl1.trans hlh'
  set u : ZMod l → ℝ := fun j => 2 - 2 * sg * Real.cos (freq l j) with hu
  have hu0 : ∀ j, 0 ≤ u j := fun j => free_part_nonneg hsg _
  have hlow : ∀ r : ℝ, 0 ≤ r →
      ((Finset.univ.filter fun j => u j ≤ r).card : ℝ) ≤ 1 + (l : ℝ) * Real.sqrt r / 2 :=
    fun r hr => free_count_low l hsg hr
  simp only [free_symbol_split]
  change ((Finset.univ.filter fun k : Site l =>
    t ≤ u k.1 + u k.2 ∧ u k.1 + u k.2 ≤ t + h).card : ℝ) ≤ _
  set F := Finset.univ.filter fun k : Site l =>
    t ≤ u k.1 + u k.2 ∧ u k.1 + u k.2 ≤ t + h with hF
  suffices (F.card : ℝ) ≤ 16 * ((l : ℝ) ^ 2 * h) by linarith
  rcases lt_or_ge t h with hth' | hth'
  · set B := Finset.univ.filter fun j => u j ≤ 2 * h with hB
    have hsub : F ⊆ B ×ˢ B := by
      intro k hk
      have hk' := (Finset.mem_filter.1 hk).2
      exact Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith [hu0 k.2, hk'.2]⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith [hu0 k.1, hk'.2]⟩⟩
    have h1 : (F.card : ℝ) ≤ (B.card : ℝ) ^ 2 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_product, ← sq] at this
      exact_mod_cast this
    have h2 := hlow (2 * h) (by positivity)
    have h3 : ((l : ℝ) * Real.sqrt (2 * h) / 2) ^ 2 = (l : ℝ) ^ 2 * h / 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have h4 : (B.card : ℝ) ^ 2 ≤ (1 + (l : ℝ) * Real.sqrt (2 * h) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    nlinarith [sq_nonneg (1 - (l : ℝ) * Real.sqrt (2 * h) / 2)]
  · have ht0 : 0 < t := lt_of_lt_of_le hh hth'
    set s := Real.sqrt t with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 ht0
    set F₁ := F.filter fun k => u k.1 ≤ u k.2 with hF₁
    have hsym : F.card ≤ 2 * F₁.card := by
      have h1 : F₁.card + (F.filter fun k => ¬u k.1 ≤ u k.2).card = F.card :=
        Finset.card_filter_add_card_filter_not _
      have h2 : (F.filter fun k => ¬u k.1 ≤ u k.2).card ≤ F₁.card := by
        refine Finset.card_le_card_of_injOn Prod.swap (fun k hk => ?_) Prod.swap_injective.injOn
        obtain ⟨hk, hlt⟩ := Finset.mem_filter.1 hk
        have hk' := (Finset.mem_filter.1 hk).2
        refine Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, (not_le.1 hlt).le⟩
        simpa [add_comm] using hk'
      omega
    set A := Finset.univ.filter fun j => u j ≤ t with hA
    have hmaps : ∀ k ∈ F₁, k.1 ∈ A := by
      intro k hk
      obtain ⟨hk, hle⟩ := Finset.mem_filter.1 hk
      have hk' := (Finset.mem_filter.1 hk).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith [hk'.2]⟩
    have hfib : ∀ j ∈ A, ((F₁.filter fun k => k.1 = j).card : ℝ) ≤ 2 + (l : ℝ) * h / s := by
      intro j _
      set p := max (t - u j) (t / 2) with hp
      have hp0 : 0 < p := lt_of_lt_of_le (half_pos ht0) (le_max_right _ _)
      have hpt : p ≤ t := max_le (by linarith [hu0 j]) (by linarith)
      have hcard : (F₁.filter fun k => k.1 = j).card ≤
          (Finset.univ.filter fun i => p ≤ u i ∧ u i ≤ p + h).card := by
        refine Finset.card_le_card_of_injOn Prod.snd (fun k hk => ?_) fun k hk k' hk' heq => ?_
        · obtain ⟨hk, hkj⟩ := Finset.mem_filter.1 hk
          obtain ⟨hk, hle⟩ := Finset.mem_filter.1 hk
          have hk' := (Finset.mem_filter.1 hk).2
          rw [hkj] at hk' hle
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
            max_le (by linarith [hk'.1]) (by linarith [hk'.1]), ?_⟩
          linarith [le_max_left (t - u j) (t / 2), hk'.2]
        · exact Prod.ext ((Finset.mem_filter.1 hk).2.trans (Finset.mem_filter.1 hk').2.symm) heq
      have h2 := free_count_band l hsg hp0 hh.le (by linarith)
      refine (Nat.cast_le.2 hcard).trans (h2.trans ?_)
      have h3 : s ≤ 2 * Real.sqrt p :=
        (Real.sqrt_le_left (by positivity)).2 (by
          rw [mul_pow, Real.sq_sqrt hp0.le]
          linarith [le_max_right (t - u j) (t / 2)])
      gcongr
    have hF1 : (F₁.card : ℝ) ≤ (A.card : ℝ) * (2 + (l : ℝ) * h / s) := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ hfib
    have h5 : (F₁.card : ℝ) ≤ (1 + (l : ℝ) * s / 2) * (2 + (l : ℝ) * h / s) :=
      hF1.trans (mul_le_mul_of_nonneg_right (hlow t ht) (by positivity))
    have h6 : (1 + (l : ℝ) * s / 2) * (2 + (l : ℝ) * h / s) =
        2 + (l : ℝ) * h / s + (l : ℝ) * s + (l : ℝ) ^ 2 * h / 2 := by
      field_simp
      ring
    have h7 : h ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
    have h8 : s ≤ 2 := (Real.sqrt_le_left zero_le_two).2 (by linarith)
    have h9 : (l : ℝ) * h / s ≤ (l : ℝ) ^ 2 * h := by
      refine le_trans ?_ hlh'
      rw [div_le_iff₀ hs0]
      gcongr
    have h10 : (l : ℝ) * s ≤ (l : ℝ) ^ 2 * h * 2 := mul_le_mul hlh' h8 hs0.le (by positivity)
    have h11 : (F.card : ℝ) ≤ 2 * (F₁.card : ℝ) := by exact_mod_cast hsym
    linarith

/-! ### The two sums -/

/-- A sum over some frequencies with terms at most `c` is at most `c l²`. -/
private theorem free_sum_le {l : ℕ} [NeZero l] (s : Finset (Site l)) (f : Site l → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ k ∈ s, f k ≤ c) : ∑ k ∈ s, f k ≤ c * (l : ℝ) ^ 2 := by
  refine (Finset.sum_le_card_nsmul s f c hf).trans ?_
  rw [nsmul_eq_mul, mul_comm]
  have : s.card ≤ l ^ 2 :=
    (Finset.card_le_univ s).trans_eq (by rw [Fintype.card_prod, ZMod.card, sq])
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) hc

/-- The frequencies with `ω ≤ 1` cut into layers of width `b` from the level `a`: a function at most
`w n / b` on the layer `n` has sum at most `C₀ l² ∑ w n`, in the proof of Lemma 36 [up:basic]. -/
private theorem free_layer_sum {C₀ sg a b : ℝ} (hsg : IsEdgeSign sg) {l : ℕ} [NeZero l]
    (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hC : 0 ≤ C₀)
    (hcount : ∀ t : ℝ, 0 ≤ t → t + b ≤ 3 / 2 → ((Finset.univ.filter fun k : Site l =>
      t ≤ 4 - sg * dispersion l k ∧ 4 - sg * dispersion l k ≤ t + b).card : ℝ) ≤
        C₀ * (l : ℝ) ^ 2 * b)
    (f : Site l → ℝ) (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hf : ∀ k : Site l, f k ≤ w ⌊(4 - sg * dispersion l k - a) / b⌋ / b) :
    ∑ k ∈ Finset.univ.filter (fun k : Site l => 4 - sg * dispersion l k ≤ 1), f k ≤
      C₀ * (l : ℝ) ^ 2 * ∑ n ∈ Finset.Icc ⌊-a / b⌋ ⌊(1 - a) / b⌋, w n := by
  set ω : Site l → ℝ := fun k => 4 - sg * dispersion l k with hω
  have hω0 : ∀ k, 0 ≤ ω k := fun k => by
    simp only [hω, free_symbol_split]
    exact add_nonneg (free_part_nonneg hsg _) (free_part_nonneg hsg _)
  set L := Finset.univ.filter (fun k : Site l => ω k ≤ 1) with hL
  have hmaps : ∀ k ∈ L, ⌊(ω k - a) / b⌋ ∈ Finset.Icc ⌊-a / b⌋ ⌊(1 - a) / b⌋ := by
    intro k hk
    have h1 := (Finset.mem_filter.1 hk).2
    exact Finset.mem_Icc.2
      ⟨Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith [hω0 k]) hb.le),
        Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hb.le)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  set T := L.filter fun k => ⌊(ω k - a) / b⌋ = n with hT
  have hcard : (T.card : ℝ) ≤ C₀ * (l : ℝ) ^ 2 * b := by
    rcases T.eq_empty_or_nonempty with h | ⟨k₀, hk₀⟩
    · rw [h, Finset.card_empty, Nat.cast_zero]
      positivity
    have hmem : ∀ k ∈ T, a + n * b ≤ ω k ∧ ω k < a + n * b + b ∧ ω k ≤ 1 := by
      intro k hk
      obtain ⟨hk, hn⟩ := Finset.mem_filter.1 hk
      obtain ⟨h1, h2⟩ := Int.floor_eq_iff.1 hn
      rw [le_div_iff₀ hb] at h1
      rw [div_lt_iff₀ hb] at h2
      exact ⟨by linarith, by linarith, (Finset.mem_filter.1 hk).2⟩
    have ht1 : max (a + n * b) 0 ≤ 1 :=
      max_le ((hmem k₀ hk₀).1.trans (hmem k₀ hk₀).2.2) zero_le_one
    refine le_trans ?_ (hcount (max (a + n * b) 0) (le_max_right _ _) (by linarith))
    refine Nat.cast_le.2 (Finset.card_le_card fun k hk => ?_)
    obtain ⟨h1, h2, -⟩ := hmem k hk
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le h1 (hω0 k),
      by linarith [le_max_left (a + n * b) 0]⟩
  calc ∑ k ∈ T, f k ≤ T.card • (w n / b) := Finset.sum_le_card_nsmul _ _ _ fun k hk => by
        have := hf k
        rwa [(Finset.mem_filter.1 hk).2] at this
    _ = T.card * (w n / b) := nsmul_eq_mul _ _
    _ ≤ C₀ * (l : ℝ) ^ 2 * b * (w n / b) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg (hw n) hb.le)
    _ = C₀ * (l : ℝ) ^ 2 * w n := by field_simp

/-- On the layer `n` of width `b` from the level `a`, `|x - a| ≥ b max (n, -n - 1)`. -/
private theorem free_layer_dist {a b : ℝ} (hb : 0 < b) (x : ℝ) :
    (((max ⌊(x - a) / b⌋ (-⌊(x - a) / b⌋ - 1)).toNat : ℝ)) ^ 2 * b ^ 2 ≤ (x - a) ^ 2 := by
  set n := ⌊(x - a) / b⌋ with hn
  have h1 : (n : ℝ) * b ≤ x - a := (le_div_iff₀ hb).1 (Int.floor_le _)
  have h2 : x - a < (n + 1) * b := (div_lt_iff₀ hb).1 (Int.lt_floor_add_one _)
  have e : (((max n (-n - 1)).toNat : ℝ)) = max (n : ℝ) (-n - 1) := by
    have h : ((max n (-n - 1)).toNat : ℤ) = max n (-n - 1) := Int.toNat_of_nonneg (by omega)
    exact_mod_cast h
  have h3 : (((max n (-n - 1)).toNat : ℝ)) * b ≤ |x - a| := by
    rw [e, max_mul_of_nonneg _ _ hb.le]
    exact max_le (h1.trans (le_abs_self _)) (le_trans (by linarith) (neg_le_abs _))
  have := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hb.le) h3 2
  rwa [mul_pow, sq_abs] at this

/-- A sum over integers of a function of `max (n, -n - 1)` splits into two sums over distinct
natural numbers. -/
private theorem free_fold_sum (J : Finset ℤ) (g : ℕ → ℝ) :
    ∑ n ∈ J, g (max n (-n - 1)).toNat =
      (∑ x ∈ (J.filter fun n => 0 ≤ n).image Int.toNat, g x) +
        ∑ x ∈ (J.filter fun n => ¬0 ≤ n).image (fun n => (-n - 1).toNat), g x := by
  have h1 : Set.InjOn Int.toNat (J.filter fun n => 0 ≤ n) := by
    intro i hi j hj h
    have := (Finset.mem_filter.1 hi).2
    have := (Finset.mem_filter.1 hj).2
    omega
  have h2 : Set.InjOn (fun n : ℤ => (-n - 1).toNat) (J.filter fun n => ¬0 ≤ n) := by
    intro i hi j hj h
    have := (Finset.mem_filter.1 hi).2
    have := (Finset.mem_filter.1 hj).2
    dsimp only at h
    omega
  rw [Finset.sum_image h1, Finset.sum_image h2,
    ← Finset.sum_filter_add_sum_filter_not J (fun n => 0 ≤ n)]
  refine congrArg₂ _ (Finset.sum_congr rfl fun n hn => ?_) (Finset.sum_congr rfl fun n hn => ?_)
  all_goals
    have := (Finset.mem_filter.1 hn).2
    congr 1
    omega

/-- The grid sum of the imaginary part, `l⁻² ∑ b / ((ω - a)² + b²) ≤ C`, in the proof of
Lemma 36 [up:basic]. -/
theorem free_im_sum : ∃ C : ℝ, 0 < C ∧ ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l] (a b : ℝ),
    a ≤ 3 / 8 → 0 < b → b ≤ 9 / 8 → 1 ≤ (l : ℝ) * b →
    ∑ k : Site l, b / ((4 - sg * dispersion l k - a) ^ 2 + b ^ 2) ≤ C * (l : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀, hcount⟩ := free_layer_count
  have hsum : Summable fun x : ℕ => 1 / (1 + (x : ℝ) ^ 2) := by
    have h := ((summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left 2
    refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_) h
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg ((x : ℝ) - 1)]
  set S := ∑' x : ℕ, 1 / (1 + (x : ℝ) ^ 2) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun x => by positivity
  refine ⟨2 + 2 * C₀ * S, by positivity, fun sg hsg l _ a b ha hb _ hlb => ?_⟩
  have hQ : 0 ≤ (l : ℝ) ^ 2 := sq_nonneg _
  have hCS : 0 ≤ C₀ * S := mul_nonneg hC₀.le hS0
  rcases le_or_gt (1 / 2) b with hb2 | hb2
  · refine (free_sum_le _ _ zero_le_two fun k _ => ?_).trans ?_
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (4 - sg * dispersion l k - a)]
    · exact mul_le_mul_of_nonneg_right (by linarith) hQ
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Site l => 4 - sg * dispersion l k ≤ 1)]
    have hhigh : ∑ k ∈ Finset.univ.filter (fun k : Site l => ¬4 - sg * dispersion l k ≤ 1),
        b / ((4 - sg * dispersion l k - a) ^ 2 + b ^ 2) ≤ 1 * (l : ℝ) ^ 2 := by
      refine free_sum_le _ _ zero_le_one fun k hk => ?_
      have h1 := not_le.1 (Finset.mem_filter.1 hk).2
      have h2 : 5 / 8 ≤ 4 - sg * dispersion l k - a := by linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (b - 1 / 2)]
    have hlow := free_layer_sum (a := a) hsg (l := l) hb hb2.le hC₀.le
      (fun t ht htb => hcount sg hsg l t b ht hb hlb htb)
      (fun k => b / ((4 - sg * dispersion l k - a) ^ 2 + b ^ 2))
      (fun n => 1 / (1 + (((max n (-n - 1)).toNat : ℝ)) ^ 2)) (fun n => by positivity)
      fun k => by
        have h1 := free_layer_dist (a := a) hb (4 - sg * dispersion l k)
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [h1]
    have hw : ∑ n ∈ Finset.Icc ⌊-a / b⌋ ⌊(1 - a) / b⌋,
        1 / (1 + (((max n (-n - 1)).toNat : ℝ)) ^ 2) ≤ 2 * S := by
      rw [free_fold_sum _ (fun x : ℕ => 1 / (1 + (x : ℝ) ^ 2)), two_mul]
      exact add_le_add (hsum.sum_le_tsum _ fun _ _ => by positivity)
        (hsum.sum_le_tsum _ fun _ _ => by positivity)
    have h := hlow.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hC₀.le hQ))
    linarith

/-- The grid sum of the modulus, `l⁻² ∑ |ω - a - ib|⁻¹ ≤ C (1 + log₊(1/b))`, in the proof of
Lemma 36 [up:basic]. -/
theorem free_abs_sum : ∃ C : ℝ, 0 < C ∧ ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l] (a b : ℝ),
    a ≤ 3 / 8 → 0 < b → b ≤ 9 / 8 → 1 ≤ (l : ℝ) * b →
    (∀ k : Site l, (4 - sg * dispersion l k - a) ^ 2 + b ^ 2 ≠ 0) ∧
    ∑ k : Site l, (Real.sqrt ((4 - sg * dispersion l k - a) ^ 2 + b ^ 2))⁻¹ ≤
      C * (1 + max (Real.log (1 / b)) 0) * (l : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀, hcount⟩ := free_layer_count
  refine ⟨2 + 8 * C₀, by positivity, fun sg hsg l _ a b ha hb _ hlb =>
    ⟨fun k => by positivity, ?_⟩⟩
  have hQ : 0 ≤ (l : ℝ) ^ 2 := sq_nonneg _
  set G := 1 + max (Real.log (1 / b)) 0 with hG
  have hG1 : 1 ≤ G := le_add_of_nonneg_right (le_max_right _ _)
  have hbig : ∀ x : ℝ, 1 / 2 ≤ Real.sqrt x → (Real.sqrt x)⁻¹ ≤ 2 := fun x hx =>
    (inv_anti₀ (by norm_num) hx).trans_eq (by norm_num)
  rcases le_or_gt (1 / 2) b with hb2 | hb2
  · refine (free_sum_le _ _ zero_le_two fun k _ => hbig _ ?_).trans ?_
    · refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (4 - sg * dispersion l k - a)]
    · refine mul_le_mul_of_nonneg_right ?_ hQ
      calc (2 : ℝ) ≤ (2 + 8 * C₀) * 1 := by linarith
        _ ≤ (2 + 8 * C₀) * G := mul_le_mul_of_nonneg_left hG1 (by linarith)
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Site l => 4 - sg * dispersion l k ≤ 1)]
    have hhigh : ∑ k ∈ Finset.univ.filter (fun k : Site l => ¬4 - sg * dispersion l k ≤ 1),
        (Real.sqrt ((4 - sg * dispersion l k - a) ^ 2 + b ^ 2))⁻¹ ≤ 2 * (l : ℝ) ^ 2 := by
      refine free_sum_le _ _ zero_le_two fun k hk => hbig _ ?_
      have h1 := not_le.1 (Finset.mem_filter.1 hk).2
      have h2 : 5 / 8 ≤ 4 - sg * dispersion l k - a := by linarith
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg b]
    have hlow := free_layer_sum (a := a) hsg (l := l) hb hb2.le hC₀.le
      (fun t ht htb => hcount sg hsg l t b ht hb hlb htb)
      (fun k => (Real.sqrt ((4 - sg * dispersion l k - a) ^ 2 + b ^ 2))⁻¹)
      (fun n => 2 / (1 + ((max n (-n - 1)).toNat : ℝ))) (fun n => by positivity)
      fun k => by
        have h1 := free_layer_dist (a := a) hb (4 - sg * dispersion l k)
        set m : ℝ := ((max ⌊(4 - sg * dispersion l k - a) / b⌋
          (-⌊(4 - sg * dispersion l k - a) / b⌋ - 1)).toNat : ℝ) with hm
        have hm0 : 0 ≤ m := Nat.cast_nonneg _
        have h2 : (1 + m) * b / 2 ≤ Real.sqrt ((4 - sg * dispersion l k - a) ^ 2 + b ^ 2) := by
          refine Real.le_sqrt_of_sq_le ?_
          nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg (m - 1)),
            mul_nonneg (sq_nonneg b) (sq_nonneg m), sq_nonneg b]
        refine (inv_anti₀ (by positivity) h2).trans_eq ?_
        field_simp
    set n₀ := ⌊-a / b⌋ with hn₀
    set n₁ := ⌊(1 - a) / b⌋ with hn₁
    have hn1 : 0 ≤ n₁ := Int.floor_nonneg.2 (div_nonneg (by linarith) hb.le)
    have hn01 : n₀ ≤ n₁ := Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hb.le)
    set N := (Finset.Icc n₀ n₁).card with hN
    have hNz : (N : ℤ) = n₁ + 1 - n₀ := by
      rw [hN, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have hNb : (N : ℝ) ≤ 2 / b := by
      have h1 : (N : ℝ) = n₁ + 1 - n₀ := by exact_mod_cast hNz
      have h2 : (n₁ : ℝ) ≤ (1 - a) / b := Int.floor_le _
      have h3 : -a / b < n₀ + 1 := Int.lt_floor_add_one _
      have h4 : (1 - a) / b = 1 / b + -a / b := by ring
      have h5 : 2 ≤ 1 / b := by
        rw [le_div_iff₀ hb]
        linarith
      have h6 : 2 / b = 1 / b + 1 / b := by ring
      linarith
    have hH : ∑ i ∈ Finset.range N, 2 / (1 + (i : ℝ)) ≤ 4 * G := by
      have h1 : ∑ i ∈ Finset.range N, 2 / (1 + (i : ℝ)) = 2 * (harmonic N : ℝ) := by
        rw [harmonic, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        rw [add_comm, div_eq_mul_inv]
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
      have h2 : Real.log N ≤ Real.log 2 + Real.log (1 / b) := by
        rw [← Real.log_mul two_ne_zero (one_div_ne_zero hb.ne'), mul_one_div]
        exact Real.log_le_log hN0 hNb
      have h3 : Real.log 2 ≤ 1 :=
        (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
      have h4 : 0 ≤ Real.log (1 / b) := by
        refine Real.log_nonneg ?_
        rw [le_div_iff₀ hb]
        linarith
      have h5 := harmonic_le_one_add_log N
      have h6 : Real.log (1 / b) ≤ max (Real.log (1 / b)) 0 := le_max_left _ _
      linarith
    have hw : ∑ n ∈ Finset.Icc n₀ n₁, 2 / (1 + ((max n (-n - 1)).toNat : ℝ)) ≤ 8 * G := by
      rw [free_fold_sum _ (fun x : ℕ => 2 / (1 + (x : ℝ)))]
      have hpos : ∑ x ∈ ((Finset.Icc n₀ n₁).filter fun n => 0 ≤ n).image Int.toNat,
          2 / (1 + (x : ℝ)) ≤ 4 * G := by
        have hsub : ((Finset.Icc n₀ n₁).filter fun n => 0 ≤ n).image Int.toNat ⊆
            Finset.Ico n₀.toNat (n₀.toNat + N) := by
          intro x hx
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨hn, h0⟩ := Finset.mem_filter.1 hn
          have := Finset.mem_Icc.1 hn
          exact Finset.mem_Ico.2 (by omega)
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        refine le_trans (Finset.sum_le_sum fun i _ => ?_) hH
        gcongr
        exact Nat.le_add_left _ _
      have hneg : ∑ x ∈ ((Finset.Icc n₀ n₁).filter fun n => ¬0 ≤ n).image
          (fun n : ℤ => Int.toNat (-n - 1)), 2 / (1 + ((x : ℕ) : ℝ)) ≤ 4 * G := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range N) (fun x hx => ?_)
          fun _ _ _ => by positivity).trans hH
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨hn, h0⟩ := Finset.mem_filter.1 hn
        have := Finset.mem_Icc.1 hn
        exact Finset.mem_range.2 (by omega)
      linarith
    have h := hlow.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hC₀.le hQ))
    have h2 : 2 * (l : ℝ) ^ 2 ≤ 2 * G * (l : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hQ
    linarith

/-! ### The free resolvent -/

/-- The bounds of the free resolvent in the proof of Lemma 36 [up:basic], at `z = σ(4 - a) - ib`:
`Im R_xx ≤ C`, `|R_xx| ≤ C (1 + log₊(1/b))` and `∑_y |R_xy|² = Im R_xx / b`. -/
theorem freeR_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l] (a b : ℝ),
    a ≤ 3 / 8 → 0 < b → b ≤ 9 / 8 → 1 ≤ (l : ℝ) * b → ∀ z : ℂ,
    z = ((sg * (4 - a) : ℝ) : ℂ) - Complex.I * b →
    IsUnit (z • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) ∧ ∀ x : Site l,
      (freeR l z x x).im ≤ C ∧ ‖freeR l z x x‖ ≤ C * (1 + max (Real.log (1 / b)) 0) ∧
      ∑ y, ‖freeR l z x y‖ ^ 2 = (freeR l z x x).im / b := by
  obtain ⟨C₁, hC₁, him⟩ := free_im_sum
  obtain ⟨C₂, hC₂, habs⟩ := free_abs_sum
  refine ⟨1 + C₁ + C₂, by linarith, fun sg hsg l _ a b ha hb hb1 hlb z hz => ?_⟩
  have hzim : z.im = -b := by simp [hz]
  have hK := hopping_sub_smul_mul_freeKernel (L := l) z (by
    rw [hzim]
    exact neg_ne_zero.2 hb.ne')
  have hR : (z • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) * (-freeKernel l z) = 1 := by
    rw [bridge_hopping, Matrix.mul_neg, ← Matrix.neg_mul, neg_sub]
    exact hK
  have hfreeR : freeR l z = -freeKernel l z := Matrix.inv_eq_right_inv hR
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hR),
    fun x => ?_⟩
  set g : Site l → ℂ := fun k => ((dispersion l k : ℂ) - z)⁻¹ with hg
  have hsg2 : sg ^ 2 = 1 := by rcases hsg with h | h <;> simp [h]
  have hnsq : ∀ k : Site l, Complex.normSq ((dispersion l k : ℂ) - z) =
      (4 - sg * dispersion l k - a) ^ 2 + b ^ 2 := by
    intro k
    have hre : ((dispersion l k : ℂ) - z).re = dispersion l k - sg * (4 - a) := by simp [hz]
    have him' : ((dispersion l k : ℂ) - z).im = b := by simp [hzim]
    rw [Complex.normSq_apply, hre, him']
    linear_combination ((4 - a) ^ 2 - dispersion l k ^ 2) * hsg2
  have hdiag : freeR l z x x = -(((((l : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ k : Site l, g k) := by
    rw [hfreeR, Matrix.neg_apply, freeKernel_diag]
    simp only [freeGreenAvg, gridAvg, hg, dispersion]
    push_cast
    rfl
  have hgim : ∀ k, (g k).im = -(b / ((4 - sg * dispersion l k - a) ^ 2 + b ^ 2)) := by
    intro k
    simp only [hg, Complex.inv_im, hnsq]
    rw [Complex.sub_im, Complex.ofReal_im, hzim]
    ring
  have hgnorm : ∀ k, ‖g k‖ = (Real.sqrt ((4 - sg * dispersion l k - a) ^ 2 + b ^ 2))⁻¹ := by
    intro k
    simp only [hg, norm_inv, Complex.norm_def, hnsq]
  have himag : (freeR l z x x).im = ((l : ℝ) ^ 2)⁻¹ *
      ∑ k : Site l, b / ((4 - sg * dispersion l k - a) ^ 2 + b ^ 2) := by
    rw [hdiag, Complex.neg_im, Complex.im_ofReal_mul, Complex.im_sum]
    simp only [hgim, Finset.sum_neg_distrib, mul_neg, neg_neg]
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))) 2
  have hG : 1 ≤ 1 + max (Real.log (1 / b)) 0 := le_add_of_nonneg_right (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [himag, inv_mul_le_iff₀ hl2]
    refine (him sg hsg l a b ha hb hb1 hlb).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hl2.le
  · rw [hdiag, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hl2.le),
      inv_mul_le_iff₀ hl2]
    refine (norm_sum_le _ _).trans ?_
    simp only [hgnorm]
    refine (habs sg hsg l a b ha hb hb1 hlb).2.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hG)) hl2.le
  · have hrow : ∑ y : Site l, ‖freeR l z x y‖ ^ 2 =
        ((l : ℝ) ^ 2)⁻¹ * ∑ k : Site l, ‖g k‖ ^ 2 := by
      rw [← sum_norm_sq_fourier g x]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hfreeR, Matrix.neg_apply, norm_neg]
      rfl
    rw [hrow, himag, mul_div_assoc, Finset.sum_div]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [hgnorm, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp

end AndersonEdge
