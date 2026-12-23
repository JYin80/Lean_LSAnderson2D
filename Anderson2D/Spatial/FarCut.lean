module

public import Anderson2D.Spatial.LowMode
public import Anderson2D.Spatial.Shell

/-!
# The far cutoff, the weighted corollary and the compactness at a node

The far cutoff (6.7) through a log cutoff on the current cells and the low-mode bound (6.20), the
weighted corollary of (6.21) and (6.7) (§6.2.10), and the compactness (9.7) for a state with the
node data of a track.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Spatial

section FarCutGeom

variable {l : ℕ} [NeZero l]

/-- A cyclic ball of radius `r` lies in the window of length `2r + 1` starting at `x − r`. -/
private theorem farCut_cyc_window {x y : ZMod l} {r : ℕ} (h : cyclicDist x y ≤ r) :
    (y - (x - r)).val < 2 * r + 1 := by
  unfold cyclicDist at h
  rcases le_total (x - y).val (y - x).val with hm | hm
  · rw [min_eq_left hm] at h
    have e : y - (x - (r : ZMod l)) = ((r - (x - y).val : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]; ring
    rw [e, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (by omega)
  · rw [min_eq_right hm] at h
    have e : y - (x - (r : ZMod l)) = (y - x) + (r : ZMod l) := by ring
    rw [e]
    refine (ZMod.val_add_le _ _).trans_lt ?_
    have : (r : ZMod l).val ≤ r := by rw [ZMod.val_natCast]; exact Nat.mod_le _ _
    omega

/-- A cyclic ball of radius `r` has at most `2r + 1` points. -/
private theorem farCut_cyc_card (x : ZMod l) (r : ℕ) :
    (Finset.univ.filter fun t : ZMod l => cyclicDist x t ≤ r).card ≤ 2 * r + 1 := by
  rcases le_or_gt (2 * r + 1) l with hl | hl
  · calc _ ≤ (Finset.univ.filter fun t : ZMod l => (t - (x - r)).val < 2 * r + 1).card :=
          Finset.card_le_card fun t ht => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            exact farCut_cyc_window ht
      _ = 2 * r + 1 := compact_card_arc _ hl
  · calc _ ≤ (Finset.univ : Finset (ZMod l)).card := Finset.card_le_univ _
      _ = l := by rw [Finset.card_univ, ZMod.card]
      _ ≤ 2 * r + 1 := hl.le

/-- A ball of the torus of radius `r ≥ 0` has at most `(2r + 1)²` sites. -/
private theorem farCut_ball_card (o : Site l) {t : ℝ} (ht : 0 ≤ t) :
    ((Finset.univ.filter fun b : Site l => (torusDist o b : ℝ) ≤ t).card : ℝ) ≤
      (2 * t + 1) ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r, ⌊t⌋₊ = r := ⟨_, rfl⟩
  have e : (Finset.univ.filter fun b : Site l => (torusDist o b : ℝ) ≤ t) =
      Finset.univ.filter fun b : Site l => torusDist o b ≤ r := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hr]
    exact (Nat.le_floor_iff ht).symm
  have hsub : (Finset.univ.filter fun b : Site l => torusDist o b ≤ r) ⊆
      (Finset.univ.filter fun t : ZMod l => cyclicDist o.1 t ≤ r) ×ˢ
        (Finset.univ.filter fun t : ZMod l => cyclicDist o.2 t ≤ r) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, torusDist,
      max_le_iff] at hb ⊢
    exact hb
  have h := Finset.card_le_card hsub
  rw [Finset.card_product] at h
  have hc : (Finset.univ.filter fun b : Site l => torusDist o b ≤ r).card ≤
      (2 * r + 1) * (2 * r + 1) :=
    h.trans (Nat.mul_le_mul (farCut_cyc_card o.1 r) (farCut_cyc_card o.2 r))
  have hrt : (r : ℝ) ≤ t := hr ▸ Nat.floor_le ht
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  rw [e]
  calc _ ≤ (((2 * r + 1) * (2 * r + 1) : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ _ := by push_cast; nlinarith

/-- The dyadic count: `∑_{d(o,b) < 2^N t₀} max(d(o,b), t₀)^{−2} ≤ 9 + 25N` for `t₀ ≥ 1`. -/
private theorem farCut_dyadic (o : Site l) {t₀ : ℝ} (ht : 1 ≤ t₀) (N : ℕ) :
    ∑ b, (if (torusDist o b : ℝ) < 2 ^ N * t₀ then 1 / max (torusDist o b : ℝ) t₀ ^ 2
      else 0) ≤ (9 : ℝ) + 25 * N := by
  have ht0 : 0 < t₀ := by linarith
  induction N with
  | zero =>
    calc _ ≤ ∑ b, (if (torusDist o b : ℝ) ≤ t₀ then 1 / t₀ ^ 2 else 0) :=
          Finset.sum_le_sum fun b _ => by
            simp only [pow_zero, one_mul]
            by_cases h1 : (torusDist o b : ℝ) < t₀
            · rw [ite_eq_left h1, ite_eq_left h1.le, max_eq_right h1.le]
            · rw [ite_eq_right h1]
              split_ifs <;> positivity
      _ = (Finset.univ.filter fun b : Site l => (torusDist o b : ℝ) ≤ t₀).card *
            (1 / t₀ ^ 2) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * t₀ + 1) ^ 2 * (1 / t₀ ^ 2) :=
          mul_le_mul_of_nonneg_right (farCut_ball_card o ht0.le) (by positivity)
      _ ≤ 9 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
      _ = _ := by simp
  | succ N ih =>
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 ^ N * t₀ := ⟨_, rfl⟩
    have hu1 : 1 ≤ u := by
      have : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
      rw [hu]; nlinarith
    have e2 : (2 : ℝ) ^ (N + 1) * t₀ = 2 * u := by rw [hu, pow_succ]; ring
    rw [← hu] at ih
    have hpt : ∀ b : Site l, (if (torusDist o b : ℝ) < 2 ^ (N + 1) * t₀ then
        1 / max (torusDist o b : ℝ) t₀ ^ 2 else 0) ≤
        (if (torusDist o b : ℝ) < u then 1 / max (torusDist o b : ℝ) t₀ ^ 2 else 0) +
          (if (torusDist o b : ℝ) ≤ 2 * u then 1 / u ^ 2 else 0) := by
      intro b
      rw [e2]
      by_cases h1 : (torusDist o b : ℝ) < u
      · have h1' : (torusDist o b : ℝ) < 2 * u := by linarith
        rw [ite_eq_left h1', ite_eq_left h1, ite_eq_left h1'.le]
        have : 0 ≤ 1 / u ^ 2 := by positivity
        linarith
      · rw [ite_eq_right h1, zero_add]
        by_cases h2 : (torusDist o b : ℝ) < 2 * u
        · rw [ite_eq_left h2, ite_eq_left h2.le]
          have hm : u ≤ max (torusDist o b : ℝ) t₀ := (not_lt.1 h1).trans (le_max_left _ _)
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hm 2)
        · rw [ite_eq_right h2]
          split_ifs <;> positivity
    have hcnt : ∑ b : Site l, (if (torusDist o b : ℝ) ≤ 2 * u then 1 / u ^ 2 else 0) ≤ 25 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hb := farCut_ball_card o (t := 2 * u) (by linarith)
      calc _ ≤ (2 * (2 * u) + 1) ^ 2 * (1 / u ^ 2) :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ ≤ 25 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
    calc _ ≤ ∑ b : Site l, ((if (torusDist o b : ℝ) < u then
          1 / max (torusDist o b : ℝ) t₀ ^ 2 else 0) +
          (if (torusDist o b : ℝ) ≤ 2 * u then 1 / u ^ 2 else 0)) :=
          Finset.sum_le_sum fun b _ => hpt b
      _ ≤ 9 + 25 * N + 25 := by rw [Finset.sum_add_distrib]; linarith
      _ = _ := by push_cast; ring

end FarCutGeom

/-- The logarithmic cutoff of (A16-16-625): `1` on `[0, t₀]`, `0` from `2^N t₀`, and
`1 − log(x/t₀)/(N log 2)` between. -/
def farCut_cut (t₀ : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - Real.log (max x t₀ / t₀) / (N * Real.log 2))

/-- The cutoff equals `1` on `[0, t₀]`. -/
private theorem farCut_cut_one {t₀ : ℝ} (ht : 0 < t₀) (N : ℕ) {x : ℝ} (hx : x ≤ t₀) :
    farCut_cut t₀ N x = 1 := by
  unfold farCut_cut
  rw [max_eq_right hx, div_self ht.ne', Real.log_one, zero_div, sub_zero]
  exact max_eq_right zero_le_one

/-- The cutoff vanishes from `2^N t₀` on. -/
private theorem farCut_cut_zero {t₀ : ℝ} (ht : 0 < t₀) {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : 2 ^ N * t₀ ≤ x) : farCut_cut t₀ N x = 0 := by
  have hl : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (by exact_mod_cast hN) (Real.log_pos one_lt_two)
  have h1 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have hxt : t₀ ≤ x := by nlinarith
  unfold farCut_cut
  rw [max_eq_left hxt]
  refine max_eq_left ?_
  have hlog : (N : ℝ) * Real.log 2 ≤ Real.log (x / t₀) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by rw [le_div_iff₀ ht]; exact hx)
  rw [sub_nonpos, le_div_iff₀ hl, one_mul]
  exact hlog

/-- The cutoff is Lipschitz with constant `1/(N log 2 · max(x, t₀))` on `[x, y]`. -/
private theorem farCut_cut_lip {t₀ : ℝ} (ht : 0 < t₀) {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hxy : x ≤ y) :
    |farCut_cut t₀ N x - farCut_cut t₀ N y| ≤ (y - x) / (N * Real.log 2 * max x t₀) := by
  have hl : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (by exact_mod_cast hN) (Real.log_pos one_lt_two)
  unfold farCut_cut
  obtain ⟨u, hu⟩ : ∃ u, u = max x t₀ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = max y t₀ := ⟨_, rfl⟩
  rw [← hu, ← hv]
  have hu0 : 0 < u := hu ▸ lt_max_of_lt_right ht
  have huv : u ≤ v := by rw [hu, hv]; exact max_le_max hxy le_rfl
  have hvu : v - u ≤ y - x := by
    rcases le_total y t₀ with h | h
    · have h' : x ≤ t₀ := hxy.trans h
      rw [hu, hv, max_eq_right h, max_eq_right h']; linarith
    · have hxu : x ≤ u := hu ▸ le_max_left _ _
      rw [hv, max_eq_left h]; linarith
  have key : Real.log (v / t₀) - Real.log (u / t₀) ≤ (y - x) / u := by
    have hv0 : 0 < v := hu0.trans_le huv
    rw [← Real.log_div (div_pos hv0 ht).ne' (div_pos hu0 ht).ne',
      div_div_div_cancel_right₀ ht.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hv0 hu0)).trans ?_
    rw [div_sub_one hu0.ne']
    exact div_le_div_of_nonneg_right hvu hu0.le
  have key0 : 0 ≤ Real.log (v / t₀) - Real.log (u / t₀) := by
    have := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right huv ht.le); linarith
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show 1 - Real.log (u / t₀) / (N * Real.log 2) - (1 - Real.log (v / t₀) / (N * Real.log 2))
      = (Real.log (v / t₀) - Real.log (u / t₀)) / (N * Real.log 2) by ring,
    abs_of_nonneg (div_nonneg key0 hl.le)]
  calc _ ≤ (y - x) / u / (N * Real.log 2) := div_le_div_of_nonneg_right key hl.le
    _ = _ := by rw [div_div, mul_comm u]

section FarCutForm

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- `torusDist` is symmetric. -/
private theorem farCut_dist_symm (a b : Site l) : torusDist a b = torusDist b a := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The cutoff around `o` at two sites `x, y` within `E` of `a`, for `2E ≤ t₀`: the difference is
at most `4E/(N log 2 · max(d(o, a), t₀))`, and `0` once `d(o, a) ≥ 2^N t₀ + E`. -/
private theorem farCut_cut_pt (o a x y : Site l) {t₀ E : ℝ} (ht : 0 < t₀) {N : ℕ} (hN : 0 < N)
    (hE : 2 * E ≤ t₀) (hx : (torusDist a x : ℝ) ≤ E) (hy : (torusDist a y : ℝ) ≤ E) :
    |farCut_cut t₀ N (torusDist o x) - farCut_cut t₀ N (torusDist o y)| ≤
      if (torusDist o a : ℝ) < 2 ^ N * t₀ + E then
        4 * E / (N * Real.log 2 * max (torusDist o a : ℝ) t₀) else 0 := by
  have hl : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (by exact_mod_cast hN) (Real.log_pos one_lt_two)
  have tri : ∀ p q r : Site l, (torusDist p r : ℝ) ≤ torusDist p q + torusDist q r :=
    fun p q r => by exact_mod_cast compact_dist_triangle p q r
  have hax : (torusDist o a : ℝ) ≤ torusDist o x + E := by
    have := tri o x a; rw [farCut_dist_symm x a] at this; linarith
  have hay : (torusDist o a : ℝ) ≤ torusDist o y + E := by
    have := tri o y a; rw [farCut_dist_symm y a] at this; linarith
  have hxy : (torusDist o y : ℝ) ≤ torusDist o x + 2 * E := by
    have h1 := tri o x y
    have h2 := tri x a y
    rw [farCut_dist_symm x a] at h2; linarith
  have hyx : (torusDist o x : ℝ) ≤ torusDist o y + 2 * E := by
    have h1 := tri o y x
    have h2 := tri y a x
    rw [farCut_dist_symm y a] at h2; linarith
  have hE0 : 0 ≤ E := (Nat.cast_nonneg _).trans hx
  split_ifs with hc
  · -- the Lipschitz bound with `max(min, t₀) ≥ max(d(o, a), t₀)/2`
    have hm : ∀ z : ℝ, (torusDist o a : ℝ) ≤ z + E →
        max (torusDist o a : ℝ) t₀ ≤ 2 * max z t₀ := fun z hz => by
      have h1 := le_max_left z t₀
      have h2 := le_max_right z t₀
      exact max_le (by linarith) (by linarith)
    have hM0 : 0 < max (torusDist o a : ℝ) t₀ := lt_max_of_lt_right ht
    rcases le_total (torusDist o x : ℝ) (torusDist o y) with h | h
    · refine (farCut_cut_lip ht hN h).trans ?_
      have hz := hm _ hax
      rw [div_le_div_iff₀ (mul_pos hl (lt_max_of_lt_right ht)) (mul_pos hl hM0)]
      have : (↑(torusDist o y) - ↑(torusDist o x)) * (↑N * Real.log 2 * max (↑(torusDist o a)) t₀)
          ≤ 2 * E * (↑N * Real.log 2 * (2 * max (↑(torusDist o x)) t₀)) := by
        apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hz hl.le) (by positivity)
          (by positivity)
      linarith
    · rw [abs_sub_comm]
      refine (farCut_cut_lip ht hN h).trans ?_
      have hz := hm _ hay
      rw [div_le_div_iff₀ (mul_pos hl (lt_max_of_lt_right ht)) (mul_pos hl hM0)]
      have : (↑(torusDist o x) - ↑(torusDist o y)) * (↑N * Real.log 2 * max (↑(torusDist o a)) t₀)
          ≤ 2 * E * (↑N * Real.log 2 * (2 * max (↑(torusDist o y)) t₀)) := by
        apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hz hl.le) (by positivity)
          (by positivity)
      linarith
  · rw [not_lt] at hc
    rw [farCut_cut_zero ht hN (by linarith), farCut_cut_zero ht hN (by linarith), sub_self,
      abs_zero]

/-- Averaging over the cells: a cell function bounded at each cell by a site function at every
site of the cell sums to at most `(κ₋ℓ)^{−2}` times the site sum. -/
private theorem farCut_avg (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hκm : 0 < κm) (hκ1 : κm ≤ 1) (hℓ : 0 < ℓ) (hℓl : ℓ ≤ l)
    (X : Fin G.k₁ × Fin G.k₂ → ℝ) (V : Site l → ℝ) (hX : ∀ I, 0 ≤ X I)
    (hXV : ∀ e, X (G.cell e) ≤ V e) :
    ∑ I, X I ≤ (∑ e, V e) / (κm * ℓ) ^ 2 := by
  have hk : 0 < (κm * ℓ) ^ 2 := by positivity
  rw [le_div_iff₀ hk, Finset.sum_mul, compact_sum_cells G V]
  refine Finset.sum_le_sum fun I _ => ?_
  calc X I * (κm * ℓ) ^ 2 ≤ X I * (Finset.univ.filter fun a => G.cell a = I).card :=
        mul_le_mul_of_nonneg_left (compact_cell_card G hG hκm.le hκ1 hℓ.le hℓl I) (hX I)
    _ = ∑ e ∈ Finset.univ.filter (fun a => G.cell a = I), X I := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun e he => by
        have h := (Finset.mem_filter.1 he).2
        rw [← h]; exact hXV e


open scoped Classical in
/-- The neighbour form of a field whose differences on sets within `2κ₊ℓ` of a site `e` are at
most `w(e)`: `𝒟_c(φ) ≤ (m₊ + (4κ₊ + 1)²/κ₋²)(κ₋ℓ)^{−2} ∑_e w(e)²`. -/
private theorem farCut_form_le (G : CellGrid l) {κm κp ℓ mhi : ℝ} (hG : G.Comparable κm κp ℓ)
    (hκm : 0 < κm) (hκ1 : κm ≤ 1) (hℓ : 1 ≤ ℓ) (hℓl : ℓ ≤ l)
    (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (hmhi : ∀ I, G.cellMass c I ≤ mhi)
    (φ w : Site l → ℝ)
    (hφ : ∀ e x y, (torusDist e x : ℝ) ≤ 2 * κp * ℓ → (torusDist e y : ℝ) ≤ 2 * κp * ℓ →
      |φ x - φ y| ≤ w e) :
    G.form c φ ≤ (mhi + (4 * κp + 1) ^ 2 / κm ^ 2) / (κm * ℓ) ^ 2 * ∑ e, w e ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hκℓ : 0 < κm * ℓ := mul_pos hκm hℓ0
  have hcell : ∀ a b, G.cell a = G.cell b → (torusDist a b : ℝ) + 1 ≤ κp * ℓ :=
    fun a b h => compact_cell_dist G hG h
  have hκpℓ : 1 ≤ κp * ℓ := by
    have := hcell 0 0 rfl
    have := Nat.cast_nonneg (α := ℝ) (torusDist (0 : Site l) 0)
    linarith
  have tri : ∀ p q r : Site l, (torusDist p r : ℝ) ≤ torusDist p q + torusDist q r :=
    fun p q r => by exact_mod_cast compact_dist_triangle p q r
  have hmhi0 : 0 ≤ mhi := (compact_cellMass_pos G c hc 0).le.trans (hmhi _)
  -- the within-cell term
  have h1 : ∑ a, c a * (φ a - G.cellMean c φ (G.cell a)) ^ 2 =
      ∑ I, ∑ a, (if G.cell a = I then c a * (φ a - G.cellMean c φ I) ^ 2 else 0) := by
    rw [compact_sum_cells G]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]
  have hT1 : ∑ I, ∑ a, (if G.cell a = I then c a * (φ a - G.cellMean c φ I) ^ 2 else 0) ≤
      (∑ e, mhi * w e ^ 2) / (κm * ℓ) ^ 2 := by
    refine farCut_avg G hG hκm hκ1 hℓ0 hℓl _ _ (fun I => Finset.sum_nonneg fun a _ => ?_)
      (fun e => ?_)
    · split_ifs
      · exact mul_nonneg (hc a).le (sq_nonneg _)
      · exact le_rfl
    · have hdev : ∀ a, G.cell a = G.cell e → |φ a - G.cellMean c φ (G.cell e)| ≤ w e := by
        intro a ha
        refine compact_mean_dev G c φ (fun a => (hc a).le) _ (compact_cellMass_pos G c hc e) _ _
          fun b hb => hφ e a b ?_ ?_
        · have := hcell e a ha.symm; linarith
        · have := hcell e b hb.symm; linarith
      calc ∑ a, (if G.cell a = G.cell e then c a * (φ a - G.cellMean c φ (G.cell e)) ^ 2
            else 0) ≤ ∑ a, (if G.cell a = G.cell e then c a * w e ^ 2 else 0) :=
            Finset.sum_le_sum fun a _ => by
              split_ifs with ha
              · refine mul_le_mul_of_nonneg_left ?_ (hc a).le
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdev a ha) 2
              · exact le_rfl
        _ = G.cellMass c (G.cell e) * w e ^ 2 := by
            rw [CellGrid.cellMass, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> ring
        _ ≤ mhi * w e ^ 2 := mul_le_mul_of_nonneg_right (hmhi _) (sq_nonneg _)
  -- the neighbour term
  obtain ⟨Dg, hDg⟩ : ∃ Dg, Dg = (4 * κp + 1) ^ 2 / κm ^ 2 := ⟨_, rfl⟩
  have hT2 : ∑ I, ∑ I', (if G.Adj I I' then (G.cellMean c φ I - G.cellMean c φ I') ^ 2
      else 0) ≤ (∑ e, Dg * w e ^ 2) / (κm * ℓ) ^ 2 := by
    refine farCut_avg G hG hκm hκ1 hℓ0 hℓl _ _ (fun I => Finset.sum_nonneg fun I' _ => ?_)
      (fun e => ?_)
    · split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    -- sites of a neighbour cell are within `2κ₊ℓ` of `e`
    have hnear : ∀ I', G.Adj (G.cell e) I' → ∀ y, G.cell y = I' →
        (torusDist e y : ℝ) ≤ 2 * κp * ℓ := by
      rintro I' ⟨-, p, q, hp, hq, hpq⟩ y hy
      have h1 := hcell e p hp.symm
      have h2 := hcell q y (hq.trans hy.symm)
      have h3 := tri e p y
      have h4 := tri p q y
      have : (torusDist p q : ℝ) = 1 := by exact_mod_cast hpq
      linarith
    have hpair : ∀ I', G.Adj (G.cell e) I' →
        (G.cellMean c φ (G.cell e) - G.cellMean c φ I') ^ 2 ≤ w e ^ 2 := by
      intro I' hI'
      obtain ⟨-, p, q, hp, hq, -⟩ := id hI'
      have hpos : 0 < G.cellMass c I' := hq ▸ compact_cellMass_pos G c hc q
      have ha : ∀ x, G.cell x = G.cell e → |φ x - G.cellMean c φ I'| ≤ w e := by
        intro x hx
        refine compact_mean_dev G c φ (fun a => (hc a).le) _ hpos _ _ fun y hy => hφ e x y ?_
          (hnear I' hI' y hy)
        have := hcell e x hx.symm; linarith
      have hb : |G.cellMean c φ I' - G.cellMean c φ (G.cell e)| ≤ w e :=
        compact_mean_dev G c φ (fun a => (hc a).le) _ (compact_cellMass_pos G c hc e) _ _
          fun x hx => by rw [abs_sub_comm]; exact ha x hx
      rw [← sq_abs, abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    -- the number of neighbour cells
    have hcard : ((Finset.univ.filter fun I' => G.Adj (G.cell e) I').card : ℝ) ≤ Dg := by
      have hs : (Finset.univ.filter fun b : Site l => G.Adj (G.cell e) (G.cell b)).card =
          ∑ I' ∈ Finset.univ.filter (fun I' => G.Adj (G.cell e) I'),
            (Finset.univ.filter fun b : Site l => G.cell b = I').card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := G.cell)
          (t := Finset.univ.filter fun I' => G.Adj (G.cell e) I')
          (fun b hb => by simpa using hb)]
        refine Finset.sum_congr rfl fun I' hI' => ?_
        congr 1
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI' ⊢
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ hI', h⟩
      have hsub : (Finset.univ.filter fun b : Site l => G.Adj (G.cell e) (G.cell b)) ⊆
          Finset.univ.filter fun b : Site l => (torusDist e b : ℝ) ≤ 2 * (2 * κp * ℓ) / 2 := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have := hnear _ hb b rfl; linarith
      have hball := farCut_ball_card e (t := 2 * κp * ℓ) (by linarith)
      have h2 : ((Finset.univ.filter fun I' => G.Adj (G.cell e) I').card : ℝ) * (κm * ℓ) ^ 2 ≤
          (2 * (2 * κp * ℓ) + 1) ^ 2 := by
        calc _ = ∑ I' ∈ Finset.univ.filter (fun I' => G.Adj (G.cell e) I'), (κm * ℓ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ I' ∈ Finset.univ.filter (fun I' => G.Adj (G.cell e) I'),
              ((Finset.univ.filter fun b : Site l => G.cell b = I').card : ℝ) :=
              Finset.sum_le_sum fun I' _ => compact_cell_card G hG hκm.le hκ1 hℓ0.le hℓl I'
          _ = ((Finset.univ.filter fun b : Site l => G.Adj (G.cell e) (G.cell b)).card : ℝ) := by
              rw [hs]; push_cast; rfl
          _ ≤ ((Finset.univ.filter fun b : Site l =>
                (torusDist e b : ℝ) ≤ 2 * (2 * κp * ℓ) / 2).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ _ := by
              have e2 : 2 * (2 * κp * ℓ) / 2 = 2 * κp * ℓ := by ring
              rw [e2]; exact hball
      have h3 : (2 * (2 * κp * ℓ) + 1) ^ 2 ≤ Dg * (κm * ℓ) ^ 2 := by
        rw [hDg, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have h4 : (4 * κp * ℓ + 1) * κm ≤ (4 * κp + 1) * (κm * ℓ) := by nlinarith
        have h5 : 0 ≤ (4 * κp * ℓ + 1) * κm := by nlinarith
        calc (2 * (2 * κp * ℓ) + 1) ^ 2 * κm ^ 2 = ((4 * κp * ℓ + 1) * κm) ^ 2 := by ring
          _ ≤ ((4 * κp + 1) * (κm * ℓ)) ^ 2 := pow_le_pow_left₀ h5 h4 2
          _ = _ := by ring
      exact le_of_mul_le_mul_right (h2.trans h3) (by positivity)
    calc ∑ I', (if G.Adj (G.cell e) I' then (G.cellMean c φ (G.cell e) - G.cellMean c φ I') ^ 2
          else 0) ≤ ∑ I', (if G.Adj (G.cell e) I' then w e ^ 2 else 0) :=
          Finset.sum_le_sum fun I' _ => by
            split_ifs with h
            · exact hpair I' h
            · exact le_rfl
      _ = ((Finset.univ.filter fun I' => G.Adj (G.cell e) I').card : ℝ) * w e ^ 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Dg * w e ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  unfold CellGrid.form
  rw [h1]
  calc _ ≤ (∑ e, mhi * w e ^ 2) / (κm * ℓ) ^ 2 + (∑ e, Dg * w e ^ 2) / (κm * ℓ) ^ 2 :=
        add_le_add hT1 hT2
    _ = _ := by
        rw [← hDg, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

/-- The identity `E(f) = ½ ∑_{a,b} c(a)D_ab c(b)(f_a − f_b)²` for Markov data. -/
private theorem farCut_energy_eq {d : SpatialData l} (hd : d.IsMarkov) (f : Site l → ℝ) :
    d.energy f = (∑ a, ∑ b, d.c a * d.D a b * d.c b * (f a - f b) ^ 2) / 2 := by
  have hrow : ∀ a, ∑ b, d.D a b * d.c b = 1 := hd.2.2.2
  have hcol : ∀ b, ∑ a, d.c a * d.D a b = 1 := fun b => by
    rw [← hrow b]
    exact Finset.sum_congr rfl fun a _ => by rw [compact_D_symm hd, mul_comm]
  have e1 : d.energy f =
      (∑ a, d.c a * f a ^ 2) - ∑ a, ∑ b, d.c a * d.D a b * d.c b * f a * f b := by
    rw [SpatialData.energy, compact_lap_eq]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∀ a b, d.c a * d.D a b * d.c b * (f a - f b) ^ 2 =
      d.c a * f a ^ 2 * (d.D a b * d.c b) + d.c b * f b ^ 2 * (d.c a * d.D a b) -
        2 * (d.c a * d.D a b * d.c b * f a * f b) := fun a b => by ring
  simp only [e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a b => d.c b * f b ^ 2 * (d.c a * d.D a b))]
  simp only [← Finset.mul_sum, hrow, hcol, mul_one]
  rw [e1]
  ring

/-- (A16-16-625) on one cell: for Markov data with cell masses at most `m₊` and
`E ≤ B𝒟` on a grid comparable to `ℓ ≥ 1`, the mass `∑_{a ∈ I, ρ_ab ≥ R} c(a)P_ab` leaving a
cell to distance `R ≥ κ₊(1 + 4·2^N)` is at most `2B C/N` through the cutoff `φ(d(o, ·))`. -/
theorem farCut_incident (d : SpatialData l) (hd : d.IsMarkov) (G : CellGrid l)
    {κm κp ℓ mhi B R : ℝ} (hG : G.Comparable κm κp ℓ) (hκm : 0 < κm) (hκ1 : κm ≤ 1)
    (hℓ : 1 ≤ ℓ) (hℓl : ℓ ≤ l) (hmhi : ∀ I, G.cellMass d.c I ≤ mhi)
    (hB : ∀ f, d.energy f ≤ B * G.form d.c f) (hB0 : 0 ≤ B) {N : ℕ} (hN : 0 < N)
    (hR : κp * (1 + 4 * 2 ^ N) ≤ R) (I₀ : Fin G.k₁ × Fin G.k₂) :
    ∑ a, (if G.cell a = I₀ then ∑ b, (if R ≤ SpatialData.rho ℓ a b then
      d.c a * d.D a b * d.c b else 0) else 0) ≤
      2 * B * ((mhi + (4 * κp + 1) ^ 2 / κm ^ 2) * (3776 * κp ^ 2) /
        (κm ^ 2 * Real.log 2 ^ 2)) / N := by
  obtain ⟨o, ho⟩ := compact_cell_nonempty G hG I₀
  have hℓ0 : 0 < ℓ := by linarith
  have hcell : ∀ a b, G.cell a = G.cell b → (torusDist a b : ℝ) + 1 ≤ κp * ℓ :=
    fun a b h => compact_cell_dist G hG h
  have hκpℓ : 1 ≤ κp * ℓ := by
    have := hcell o o rfl
    have := Nat.cast_nonneg (α := ℝ) (torusDist o o)
    linarith
  have hκp0 : 0 < κp := by
    by_contra h; nlinarith [not_lt.1 h]
  have tri : ∀ p q r : Site l, (torusDist p r : ℝ) ≤ torusDist p q + torusDist q r :=
    fun p q r => by exact_mod_cast compact_dist_triangle p q r
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < (N : ℝ) * Real.log 2 := mul_pos hNr hl2
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = 4 * κp * ℓ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * κp * ℓ := ⟨_, rfl⟩
  have ht0 : 1 ≤ t₀ := by rw [ht₀]; linarith
  have ht0' : 0 < t₀ := by linarith
  have hEt : 2 * E ≤ t₀ := by rw [hE, ht₀]; linarith
  have hE0 : 0 ≤ E := by rw [hE]; linarith
  obtain ⟨φ, hφ⟩ : ∃ φ : Site l → ℝ, φ = fun b => farCut_cut t₀ N (torusDist o b) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Site l → ℝ, w = fun e => if (torusDist o e : ℝ) < 2 ^ N * t₀ + E then
      4 * E / (N * Real.log 2 * max (torusDist o e : ℝ) t₀) else 0 := ⟨_, rfl⟩
  -- the transfer to the energy of the cutoff
  have htr : ∑ a, (if G.cell a = I₀ then ∑ b, (if R ≤ SpatialData.rho ℓ a b then
      d.c a * d.D a b * d.c b else 0) else 0) ≤ 2 * d.energy φ := by
    rw [farCut_energy_eq hd, mul_div_cancel₀ _ two_ne_zero]
    refine Finset.sum_le_sum fun a _ => ?_
    have hp : ∀ b, 0 ≤ d.c a * d.D a b * d.c b * (φ a - φ b) ^ 2 := fun b =>
      mul_nonneg (mul_nonneg (mul_nonneg (hd.1 a).le (hd.2.2.1 a b)) (hd.1 b).le) (sq_nonneg _)
    split_ifs with ha
    · refine Finset.sum_le_sum fun b _ => ?_
      split_ifs with hb
      · have hoa : (torusDist o a : ℝ) + 1 ≤ κp * ℓ := hcell o a (ho.trans ha.symm)
        have h1 : φ a = 1 := by
          rw [hφ]; exact farCut_cut_one ht0' N (by rw [ht₀]; linarith)
        have hab : R * ℓ ≤ torusDist a b := by
          unfold SpatialData.rho at hb; rwa [le_div_iff₀ hℓ0] at hb
        have h0 : φ b = 0 := by
          rw [hφ]
          refine farCut_cut_zero ht0' hN ?_
          have := tri a o b
          rw [farCut_dist_symm a o] at this
          have : κp * (1 + 4 * 2 ^ N) * ℓ ≤ R * ℓ := mul_le_mul_of_nonneg_right hR hℓ0.le
          rw [ht₀]; nlinarith
        rw [h1, h0]; norm_num
      · exact hp b
    · exact Finset.sum_nonneg fun b _ => hp b
  -- the cutoff varies by at most `w(e)` near `e`
  have hvar : ∀ e x y, (torusDist e x : ℝ) ≤ 2 * κp * ℓ → (torusDist e y : ℝ) ≤ 2 * κp * ℓ →
      |φ x - φ y| ≤ w e := by
    intro e x y hx hy
    rw [hφ, hw]
    exact farCut_cut_pt o e x y ht0' hN hEt (hE ▸ hx) (hE ▸ hy)
  have hform := farCut_form_le G hG hκm hκ1 hℓ hℓl d.c hd.1 hmhi φ w hvar
  -- the dyadic sum of `w²`
  have hw2 : ∑ e, w e ^ 2 ≤ 16 * E ^ 2 / (N * Real.log 2) ^ 2 * (9 + 25 * ((N + 1 : ℕ) : ℝ)) := by
    have hdy := farCut_dyadic o ht0 (N + 1)
    calc ∑ e, w e ^ 2 ≤ ∑ e, 16 * E ^ 2 / (N * Real.log 2) ^ 2 *
          (if (torusDist o e : ℝ) < 2 ^ (N + 1) * t₀ then 1 / max (torusDist o e : ℝ) t₀ ^ 2
            else 0) := Finset.sum_le_sum fun e _ => ?_
      _ = 16 * E ^ 2 / (N * Real.log 2) ^ 2 * ∑ e, (if (torusDist o e : ℝ) < 2 ^ (N + 1) * t₀
            then 1 / max (torusDist o e : ℝ) t₀ ^ 2 else 0) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hdy (by positivity)
    rw [hw]
    dsimp only
    split_ifs with h1 h2 h2
    · rw [div_pow, mul_pow]
      have hm : 0 < max (torusDist o e : ℝ) t₀ := lt_max_of_lt_right ht0'
      field_simp
      ring_nf
      exact le_rfl
    · exfalso
      apply h2
      rw [pow_succ]
      have : E ≤ 2 ^ N * t₀ := by nlinarith
      linarith
    · rw [zero_pow two_ne_zero]; positivity
    · simp
  -- the arithmetic
  have hmhi0 : 0 ≤ mhi := (compact_cellMass_pos G d.c hd.1 o).le.trans (hmhi _)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (mhi + (4 * κp + 1) ^ 2 / κm ^ 2) * κp ^ 2 /
      (κm ^ 2 * Real.log 2 ^ 2) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hA0 : 0 ≤ (mhi + (4 * κp + 1) ^ 2 / κm ^ 2) / (κm * ℓ) ^ 2 := by positivity
  have hfin : (mhi + (4 * κp + 1) ^ 2 / κm ^ 2) / (κm * ℓ) ^ 2 *
      (16 * E ^ 2 / (N * Real.log 2) ^ 2 * (9 + 25 * ((N + 1 : ℕ) : ℝ))) =
      Q * (64 * (34 + 25 * N) / N ^ 2) := by
    rw [hQ, hE]; push_cast
    field_simp
    ring
  have hNb : 64 * (34 + 25 * (N : ℝ)) / N ^ 2 ≤ 3776 / N := by
    rw [div_le_div_iff₀ (by positivity) hNr]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  calc _ ≤ 2 * d.energy φ := htr
    _ ≤ 2 * (B * G.form d.c φ) := by linarith [hB φ]
    _ ≤ 2 * (B * ((mhi + (4 * κp + 1) ^ 2 / κm ^ 2) / (κm * ℓ) ^ 2 *
          (16 * E ^ 2 / (N * Real.log 2) ^ 2 * (9 + 25 * ((N + 1 : ℕ) : ℝ))))) := by
        gcongr
        exact hform.trans (mul_le_mul_of_nonneg_left hw2 hA0)
    _ ≤ 2 * (B * (Q * (3776 / N))) := by
        rw [hfin]
        gcongr
    _ = _ := by rw [hQ]; ring

end FarCutForm

section FarCutCore

variable {l : ℕ} [NeZero l]

/-- Weighted Cauchy–Schwarz over pairs of sites. -/
private theorem farCut_cs2 (w : Site l → Site l → ℝ) (hw : ∀ a b, 0 ≤ w a b)
    (x y : Site l → ℝ) :
    (∑ a, ∑ b, w a b * x a * y b) ^ 2 ≤
      (∑ a, ∑ b, w a b * x a ^ 2) * ∑ a, ∑ b, w a b * y b ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    ((Finset.univ : Finset (Site l)) ×ˢ (Finset.univ : Finset (Site l)))
    (fun p => Real.sqrt (w p.1 p.2) * x p.1) (fun p => Real.sqrt (w p.1 p.2) * y p.2)
  simp only [Finset.sum_product] at h
  have e1 : ∀ a b, Real.sqrt (w a b) * x a * (Real.sqrt (w a b) * y b) = w a b * x a * y b :=
    fun a b => by
      have := Real.mul_self_sqrt (hw a b)
      calc _ = (Real.sqrt (w a b) * Real.sqrt (w a b)) * x a * y b := by ring
        _ = _ := by rw [this]
  have e2 : ∀ a b (z : ℝ), (Real.sqrt (w a b) * z) ^ 2 = w a b * z ^ 2 := fun a b z => by
    rw [mul_pow, Real.sq_sqrt (hw a b)]
  simp only [e1, e2] at h
  exact h

/-- The cell norms add up: `∑_J ∑_{a ∈ J} c(a) f_a² = ‖f‖²`. -/
private theorem farCut_cells_sqNorm (d : SpatialData l) (G : CellGrid l) (f : Site l → ℝ) :
    ∑ J, G.cellMass (fun b => d.c b * f b ^ 2) J = d.sqNorm f := by
  unfold CellGrid.cellMass SpatialData.sqNorm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

/-- The low part: if `u_a² ≤ N_{J(a)}(f)²/λ` and the weights `v` have cell sums at most `M`,
then `∑_a v(a)u_a² ≤ (M/λ)‖f‖²`. -/
private theorem farCut_lowPart (d : SpatialData l) (G : CellGrid l) {lam M : ℝ}
    (hlam : 0 < lam) (f u v : Site l → ℝ) (hv : ∀ a, 0 ≤ v a)
    (hvM : ∀ J, ∑ a, (if G.cell a = J then v a else 0) ≤ M)
    (hu : ∀ a, u a ^ 2 ≤ G.cellMass (fun b => d.c b * f b ^ 2) (G.cell a) / lam)
    (hc : ∀ a, 0 ≤ d.c a) :
    ∑ a, v a * u a ^ 2 ≤ M / lam * d.sqNorm f := by
  have hN0 : ∀ J, 0 ≤ G.cellMass (fun b => d.c b * f b ^ 2) J := fun J =>
    Finset.sum_nonneg fun a _ => by
      split_ifs
      · exact mul_nonneg (hc a) (sq_nonneg _)
      · exact le_rfl
  calc ∑ a, v a * u a ^ 2 ≤ ∑ a, v a * (G.cellMass (fun b => d.c b * f b ^ 2) (G.cell a) / lam) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hu a) (hv a)
    _ = ∑ J, G.cellMass (fun b => d.c b * f b ^ 2) J / lam *
          ∑ a, (if G.cell a = J then v a else 0) := by
        rw [compact_sum_cells G]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [(Finset.mem_filter.1 ha).2, mul_comm]
    _ ≤ ∑ J, G.cellMass (fun b => d.c b * f b ^ 2) J / lam * M :=
        Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (hvM J)
          (div_nonneg (hN0 J) hlam.le)
    _ = M / lam * d.sqNorm f := by
        rw [← farCut_cells_sqNorm d G f, ← Finset.sum_mul, ← Finset.sum_div]
        ring

/-- The high part: `f_hi = f − min(f, N_{J(a)}(f)/√λ)` has `B(f_hi)² ≤ λ‖f‖²` for `f ≥ 0`. -/
private theorem farCut_highPart (d : SpatialData l) (hc : ∀ a, 0 < d.c a) (G : CellGrid l)
    {lam : ℝ} (hlam : 0 < lam) (f : Site l → ℝ) :
    G.bnormSq d.c (fun a => f a - min (f a)
      (Real.sqrt (G.cellMass (fun b => d.c b * f b ^ 2) (G.cell a) / lam))) ≤
      lam * d.sqNorm f := by
  rw [← farCut_cells_sqNorm d G f, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  obtain ⟨n, hn⟩ : ∃ n, n = G.cellMass (fun b => d.c b * f b ^ 2) J := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.sqrt (n / lam) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := hn ▸ Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact mul_nonneg (hc a).le (sq_nonneg _)
    · exact le_rfl
  have hτ0 : 0 ≤ τ := hτ ▸ Real.sqrt_nonneg _
  rw [← hn]
  have hS : ∑ a, (if G.cell a = J then d.c a * |f a - min (f a)
      (Real.sqrt (G.cellMass (fun b => d.c b * f b ^ 2) (G.cell a) / lam))| else 0) =
      ∑ a, (if G.cell a = J then d.c a * (f a - min (f a) τ) else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rw [ha, ← hn, ← hτ, abs_of_nonneg (by linarith [min_le_left (f a) τ])]
    · rfl
  rw [hS]
  obtain ⟨S, hSd⟩ : ∃ S, S = ∑ a, (if G.cell a = J then d.c a * (f a - min (f a) τ) else 0) :=
    ⟨_, rfl⟩
  rw [← hSd]
  have hpt : ∀ a, 4 * τ * (f a - min (f a) τ) ≤ f a ^ 2 := fun a => by
    rcases le_total (f a) τ with h | h
    · rw [min_eq_left h, sub_self, mul_zero]; exact sq_nonneg _
    · rw [min_eq_right h]; nlinarith [sq_nonneg (f a - 2 * τ)]
  have hS0 : 0 ≤ S := hSd ▸ Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact mul_nonneg (hc a).le (by linarith [min_le_left (f a) τ])
    · exact le_rfl
  have h4 : 4 * τ * S ≤ n := by
    rw [hSd, hn, CellGrid.cellMass, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs
    · have := mul_le_mul_of_nonneg_left (hpt a) (hc a).le
      linarith
    · simp
  rcases hn0.eq_or_lt with h0 | h0
  · -- an empty cell norm forces `f = 0` on the cell
    have hz : S = 0 := by
      rw [hSd]
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with ha
      · have hterm : d.c a * f a ^ 2 = 0 := by
          have hsum : G.cellMass (fun b => d.c b * f b ^ 2) J = 0 := by rw [← hn, ← h0]
          simp only [CellGrid.cellMass] at hsum
          have hnn : ∀ b ∈ (Finset.univ : Finset (Site l)),
              0 ≤ (if G.cell b = J then d.c b * f b ^ 2 else 0) := fun b _ => by
            split_ifs
            · exact mul_nonneg (hc b).le (sq_nonneg (f b))
            · exact le_rfl
          have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum a (Finset.mem_univ a)
          simpa [ha] using this
        have hfa : f a = 0 := by
          rcases mul_eq_zero.1 hterm with h | h
          · exact absurd h (hc a).ne'
          · exact pow_eq_zero_iff two_ne_zero |>.1 h
        rw [hfa, min_eq_left hτ0, sub_self, mul_zero]
      · rfl
    rw [hz, ← h0]; simp
  · have hτ2 : τ ^ 2 = n / lam := by rw [hτ, Real.sq_sqrt (div_nonneg hn0 hlam.le)]
    have h16 : 16 * τ ^ 2 * S ^ 2 ≤ n ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h4 2
      nlinarith
    rw [hτ2] at h16
    have : 16 * (n / lam) * S ^ 2 = 16 * n * S ^ 2 / lam := by ring
    rw [this, div_le_iff₀ hlam] at h16
    nlinarith [sq_nonneg S]

/-- The bilinear form of the far kernel `K_ab = P_ab 1{ρ_ab ≥ R}` on nonnegative fields of norm at
most one is at most `ω`, from the cell bound `M` on the far mass and the low-mode bound, through
the split at `λ^{−1/2}` times the cell norm. -/
private theorem farCut_bilin (d : SpatialData l) (hd : d.IsMarkov) (G : CellGrid l) (ℓ R : ℝ)
    {M ξ Cξ lam ω : ℝ} (hlam : 0 < lam) (hξ : 0 ≤ ξ) (hCξ : 0 ≤ Cξ)
    (hinc : ∀ I, ∑ a, (if G.cell a = I then ∑ b, (if R ≤ SpatialData.rho ℓ a b then
      d.c a * d.D a b * d.c b else 0) else 0) ≤ M)
    (hlow : ∀ g : Site l → ℝ, ∑ a, d.c a * g a * ∑ b, d.P a b * g b ≤
      ξ * d.sqNorm g + Cξ * G.bnormSq d.c g)
    (hM : 64 * M ≤ lam * ω ^ 2) (hsum : 2 * ξ + 2 * Cξ * lam ≤ 3 * ω / 4) (hω : 0 ≤ ω)
    (f g : Site l → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) (hf1 : d.sqNorm f ≤ 1)
    (hg1 : d.sqNorm g ≤ 1) :
    ∑ a, d.c a * g a * ∑ b, (if R ≤ SpatialData.rho ℓ a b then d.P a b else 0) * f b ≤ ω := by
  obtain ⟨hc, hDs, hD0, hrow⟩ := hd
  have hDsym : ∀ a b, d.D a b = d.D b a := compact_D_symm ⟨hc, hDs, hD0, hrow⟩
  have hρs : ∀ a b : Site l, SpatialData.rho ℓ a b = SpatialData.rho ℓ b a := fun a b => by
    unfold SpatialData.rho; rw [farCut_dist_symm]
  -- the weights `c(a)K_ab`
  obtain ⟨wK, hwK⟩ : ∃ wK : Site l → Site l → ℝ, wK = fun a b =>
      if R ≤ SpatialData.rho ℓ a b then d.c a * d.D a b * d.c b else 0 := ⟨_, rfl⟩
  have hwK0 : ∀ a b, 0 ≤ wK a b := fun a b => by
    rw [hwK]; dsimp only
    split_ifs
    · exact mul_nonneg (mul_nonneg (hc a).le (hD0 a b)) (hc b).le
    · exact le_rfl
  have hwKs : ∀ a b, wK a b = wK b a := fun a b => by
    rw [hwK]; dsimp only; rw [hρs a b, hDsym a b, mul_comm (d.c a), mul_comm _ (d.c b),
      mul_assoc]
  have hwKrow : ∀ a, ∑ b, wK a b ≤ d.c a := fun a => by
    calc ∑ b, wK a b ≤ ∑ b, d.c a * d.D a b * d.c b := Finset.sum_le_sum fun b _ => by
          rw [hwK]; dsimp only
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mul_nonneg (hc a).le (hD0 a b)) (hc b).le
      _ = d.c a * ∑ b, d.D a b * d.c b := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ = d.c a := by rw [hrow a, mul_one]
  have hwKcol : ∀ b, ∑ a, wK a b = ∑ a, wK b a := fun b =>
    Finset.sum_congr rfl fun a _ => hwKs a b
  have hwKM : ∀ J, ∑ a, (if G.cell a = J then ∑ b, wK a b else 0) ≤ M := fun J => by
    rw [hwK]; exact hinc J
  have hform : ∀ x y : Site l → ℝ,
      ∑ a, d.c a * x a * ∑ b, (if R ≤ SpatialData.rho ℓ a b then d.P a b else 0) * y b =
        ∑ a, ∑ b, wK a b * x a * y b := fun x y => by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hwK]; dsimp only
    split_ifs
    · simp only [SpatialData.P]; ring
    · ring
  -- the split of `f` and `g`
  obtain ⟨flo, hflo⟩ : ∃ flo : Site l → ℝ, flo = fun a => min (f a)
      (Real.sqrt (G.cellMass (fun b => d.c b * f b ^ 2) (G.cell a) / lam)) := ⟨_, rfl⟩
  obtain ⟨glo, hglo⟩ : ∃ glo : Site l → ℝ, glo = fun a => min (g a)
      (Real.sqrt (G.cellMass (fun b => d.c b * g b ^ 2) (G.cell a) / lam)) := ⟨_, rfl⟩
  have hsq : ∀ (h : Site l → ℝ), (∀ a, 0 ≤ h a) → ∀ a,
      min (h a) (Real.sqrt (G.cellMass (fun b => d.c b * h b ^ 2) (G.cell a) / lam)) ^ 2 ≤
        G.cellMass (fun b => d.c b * h b ^ 2) (G.cell a) / lam := fun h hh a => by
    have hN : 0 ≤ G.cellMass (fun b => d.c b * h b ^ 2) (G.cell a) :=
      Finset.sum_nonneg fun b _ => by
        split_ifs
        · exact mul_nonneg (hc b).le (sq_nonneg _)
        · exact le_rfl
    calc _ ≤ Real.sqrt (G.cellMass (fun b => d.c b * h b ^ 2) (G.cell a) / lam) ^ 2 :=
          pow_le_pow_left₀ (le_min (hh a) (Real.sqrt_nonneg _)) (min_le_right _ _) 2
      _ = _ := Real.sq_sqrt (div_nonneg hN hlam.le)
  have hflo0 : ∀ a, 0 ≤ flo a := fun a => hflo ▸ le_min (hf a) (Real.sqrt_nonneg _)
  have hglo0 : ∀ a, 0 ≤ glo a := fun a => hglo ▸ le_min (hg a) (Real.sqrt_nonneg _)
  have hflof : ∀ a, flo a ≤ f a := fun a => hflo ▸ min_le_left _ _
  have hglog : ∀ a, glo a ≤ g a := fun a => hglo ▸ min_le_left _ _
  have hfhi := farCut_highPart d hc G hlam f
  have hghi := farCut_highPart d hc G hlam g
  have hML : M / lam ≤ ω ^ 2 / 64 := by
    rw [div_le_div_iff₀ hlam (by norm_num)]; linarith
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact Finset.sum_nonneg fun b _ => hwK0 a b
    · exact le_rfl).trans (hwKM (G.cell 0))
  -- the low part of `f` against `g`
  have hX : ∑ a, ∑ b, wK a b * g a * flo b ≤ ω / 8 := by
    have hcs := farCut_cs2 wK hwK0 g flo
    have h1 : ∑ a, ∑ b, wK a b * g a ^ 2 ≤ 1 := by
      calc _ = ∑ a, (∑ b, wK a b) * g a ^ 2 := Finset.sum_congr rfl fun a _ => by
            rw [Finset.sum_mul]
        _ ≤ ∑ a, d.c a * g a ^ 2 := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_right (hwKrow a) (sq_nonneg _)
        _ ≤ 1 := hg1
    have h2 : ∑ a, ∑ b, wK a b * flo b ^ 2 ≤ M / lam := by
      calc _ = ∑ b, (∑ a, wK b a) * flo b ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => by rw [hwKs a b]
        _ ≤ M / lam * d.sqNorm f := farCut_lowPart d G hlam f flo _
            (fun b => Finset.sum_nonneg fun a _ => hwK0 b a) hwKM
            (fun a => by rw [hflo]; exact hsq f hf a) (fun a => (hc a).le)
        _ ≤ M / lam := by
            have := div_nonneg hM0 hlam.le
            nlinarith
    have h0 : 0 ≤ ∑ a, ∑ b, wK a b * flo b ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (hwK0 a b) (sq_nonneg _)
    have : (∑ a, ∑ b, wK a b * g a * flo b) ^ 2 ≤ (ω / 8) ^ 2 := by
      have h1' : 0 ≤ ∑ a, ∑ b, wK a b * g a ^ 2 :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg (hwK0 a b) (sq_nonneg _)
      calc _ ≤ _ := hcs
        _ ≤ 1 * (M / lam) := mul_le_mul h1 h2 h0 zero_le_one
        _ ≤ _ := by nlinarith
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2
  -- the high part of `f` against the low part of `g`
  have hY : ∑ a, ∑ b, wK a b * glo a * (f b - flo b) ≤ ω / 8 := by
    have hcs := farCut_cs2 wK hwK0 glo (fun b => f b - flo b)
    have h1 : ∑ a, ∑ b, wK a b * glo a ^ 2 ≤ M / lam := by
      calc _ = ∑ a, (∑ b, wK a b) * glo a ^ 2 := Finset.sum_congr rfl fun a _ => by
            rw [Finset.sum_mul]
        _ ≤ M / lam * d.sqNorm g := farCut_lowPart d G hlam g glo _
            (fun a => Finset.sum_nonneg fun b _ => hwK0 a b) hwKM
            (fun a => by rw [hglo]; exact hsq g hg a) (fun a => (hc a).le)
        _ ≤ M / lam := by
            have := div_nonneg hM0 hlam.le
            nlinarith
    have h2 : ∑ a, ∑ b, wK a b * (f b - flo b) ^ 2 ≤ 1 := by
      calc _ = ∑ b, (∑ a, wK b a) * (f b - flo b) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => by rw [hwKs a b]
        _ ≤ ∑ b, d.c b * f b ^ 2 := Finset.sum_le_sum fun b _ => by
            refine mul_le_mul (hwKrow b) ?_ (sq_nonneg _) (hc b).le
            exact pow_le_pow_left₀ (by linarith [hflof b]) (by linarith [hflo0 b]) 2
        _ ≤ 1 := hf1
    have h0 : 0 ≤ ∑ a, ∑ b, wK a b * glo a ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (hwK0 a b) (sq_nonneg _)
    have h0' : 0 ≤ ∑ a, ∑ b, wK a b * (f b - flo b) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (hwK0 a b) (sq_nonneg _)
    have : (∑ a, ∑ b, wK a b * glo a * (f b - flo b)) ^ 2 ≤ (ω / 8) ^ 2 := by
      calc _ ≤ _ := hcs
        _ ≤ M / lam * 1 := mul_le_mul h1 h2 h0' (div_nonneg hM0 hlam.le)
        _ ≤ _ := by nlinarith
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2
  -- the high parts, through the low-mode bound
  obtain ⟨wP, hwP⟩ : ∃ wP : Site l → Site l → ℝ, wP = fun a b => d.c a * d.D a b * d.c b :=
    ⟨_, rfl⟩
  have hwP0 : ∀ a b, 0 ≤ wP a b := fun a b => by
    rw [hwP]; exact mul_nonneg (mul_nonneg (hc a).le (hD0 a b)) (hc b).le
  have hQ : ∀ x : Site l → ℝ, ∑ a, d.c a * x a * ∑ b, d.P a b * x b =
      ∑ a, ∑ b, wP a b * x a * x b := fun x => by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hwP]; simp only [SpatialData.P]; ring
  obtain ⟨fh, hfh⟩ : ∃ fh : Site l → ℝ, fh = fun a => f a - flo a := ⟨_, rfl⟩
  obtain ⟨gh, hgh⟩ : ∃ gh : Site l → ℝ, gh = fun a => g a - glo a := ⟨_, rfl⟩
  have hfh0 : ∀ a, 0 ≤ fh a := fun a => by rw [hfh]; linarith [hflof a]
  have hgh0 : ∀ a, 0 ≤ gh a := fun a => by rw [hgh]; linarith [hglog a]
  have hZ : ∑ a, ∑ b, wK a b * gh a * fh b ≤ 2 * ξ + 2 * Cξ * lam := by
    have hle : ∑ a, ∑ b, wK a b * gh a * fh b ≤ ∑ a, ∑ b, wP a b * gh a * fh b :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hgh0 a)) (hfh0 b)
        rw [hwK, hwP]; dsimp only
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (hc a).le (hD0 a b)) (hc b).le
    have hsymm : ∑ a, ∑ b, wP a b * fh a * gh b = ∑ a, ∑ b, wP a b * gh a * fh b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hwP]; dsimp only; rw [hDsym b a]; ring
    have hpos : ∀ x : Site l → ℝ, (∀ a, 0 ≤ x a) → 0 ≤ ∑ a, ∑ b, wP a b * x a * x b :=
      fun x hx => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hwP0 a b) (hx a)) (hx b)
    have hexp : ∑ a, ∑ b, wP a b * (fh a + gh a) * (fh b + gh b) =
        (∑ a, ∑ b, wP a b * fh a * fh b) + (∑ a, ∑ b, wP a b * fh a * gh b) +
          (∑ a, ∑ b, wP a b * gh a * fh b) + ∑ a, ∑ b, wP a b * gh a * gh b := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hl := hlow (fun a => fh a + gh a)
    rw [hQ] at hl
    have hn : d.sqNorm (fun a => fh a + gh a) ≤ 4 := by
      calc d.sqNorm (fun a => fh a + gh a) ≤ ∑ a, (2 * (d.c a * f a ^ 2) + 2 * (d.c a * g a ^ 2)) :=
            Finset.sum_le_sum fun a _ => by
              have h1 : fh a ^ 2 ≤ f a ^ 2 := pow_le_pow_left₀ (hfh0 a)
                (by rw [hfh]; linarith [hflo0 a]) 2
              have h2 : gh a ^ 2 ≤ g a ^ 2 := pow_le_pow_left₀ (hgh0 a)
                (by rw [hgh]; linarith [hglo0 a]) 2
              have h3 := (hc a).le
              nlinarith [sq_nonneg (fh a - gh a)]
        _ = 2 * d.sqNorm f + 2 * d.sqNorm g := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
        _ ≤ 4 := by linarith
    have hb : G.bnormSq d.c (fun a => fh a + gh a) ≤ 4 * lam := by
      have e : G.bnormSq d.c (fun a => fh a + gh a) = ∑ I,
          ((∑ a, if G.cell a = I then d.c a * |fh a| else 0) +
            ∑ a, if G.cell a = I then d.c a * |gh a| else 0) ^ 2 := by
        unfold CellGrid.bnormSq
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← Finset.sum_add_distrib]
        congr 2
        funext a
        rw [abs_of_nonneg (add_nonneg (hfh0 a) (hgh0 a)), abs_of_nonneg (hfh0 a),
          abs_of_nonneg (hgh0 a)]
        split_ifs <;> ring
      have hf' : G.bnormSq d.c fh ≤ lam := by
        simp only [hfh, hflo]; exact hfhi.trans (by nlinarith)
      have hg' : G.bnormSq d.c gh ≤ lam := by
        simp only [hgh, hglo]; exact hghi.trans (by nlinarith)
      rw [e]
      calc _ ≤ ∑ I, (2 * (∑ a, if G.cell a = I then d.c a * |fh a| else 0) ^ 2 +
            2 * (∑ a, if G.cell a = I then d.c a * |gh a| else 0) ^ 2) :=
            Finset.sum_le_sum fun I _ => by
              nlinarith [sq_nonneg ((∑ a, if G.cell a = I then d.c a * |fh a| else 0) -
                ∑ a, if G.cell a = I then d.c a * |gh a| else 0)]
        _ = 2 * G.bnormSq d.c fh + 2 * G.bnormSq d.c gh := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
        _ ≤ 4 * lam := by linarith
    have h1 := hpos fh hfh0
    have h2 := hpos gh hgh0
    have hQuu : ∑ a, ∑ b, wP a b * (fh a + gh a) * (fh b + gh b) ≤ 4 * ξ + 4 * Cξ * lam := by
      calc _ ≤ ξ * d.sqNorm (fun a => fh a + gh a) + Cξ * G.bnormSq d.c (fun a => fh a + gh a) :=
            hl
        _ ≤ ξ * 4 + Cξ * (4 * lam) := add_le_add (mul_le_mul_of_nonneg_left hn hξ)
            (mul_le_mul_of_nonneg_left hb hCξ)
        _ = _ := by ring
    linarith
  -- assembling
  rw [hform]
  have hsplit : ∑ a, ∑ b, wK a b * g a * f b = (∑ a, ∑ b, wK a b * g a * flo b) +
      (∑ a, ∑ b, wK a b * glo a * (f b - flo b)) + ∑ a, ∑ b, wK a b * gh a * fh b := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hgh, hfh]; ring
  rw [hsplit]
  linarith

/-- `‖f/t‖² = ‖f‖²/t²`. -/
private theorem farCut_sqNorm_div (d : SpatialData l) (F : Site l → ℝ) (t : ℝ) :
    d.sqNorm (fun b => F b / t) = d.sqNorm F / t ^ 2 := by
  unfold SpatialData.sqNorm
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- (6.7) at one node from its two inputs: the cell bound `M` on the far mass and the
low-mode bound give `‖(P_ab 1_{ρ_ab ≥ R})‖_{L²(c) → L²(c)} ≤ ω` once
`64M ≤ λω²` and `2ξ + 2C_ξλ ≤ 3ω/4`. -/
theorem farCut_core (d : SpatialData l) (hd : d.IsMarkov) (G : CellGrid l) (ℓ R : ℝ)
    {M ξ Cξ lam ω : ℝ} (hlam : 0 < lam) (hξ : 0 ≤ ξ) (hCξ : 0 ≤ Cξ)
    (hinc : ∀ I, ∑ a, (if G.cell a = I then ∑ b, (if R ≤ SpatialData.rho ℓ a b then
      d.c a * d.D a b * d.c b else 0) else 0) ≤ M)
    (hlow : ∀ g : Site l → ℝ, ∑ a, d.c a * g a * ∑ b, d.P a b * g b ≤
      ξ * d.sqNorm g + Cξ * G.bnormSq d.c g)
    (hM : 64 * M ≤ lam * ω ^ 2) (hsum : 2 * ξ + 2 * Cξ * lam ≤ 3 * ω / 4) (hω : 0 ≤ ω)
    (f : Site l → ℝ) :
    ∑ a, d.c a * (∑ b, (if R ≤ SpatialData.rho ℓ a b then d.P a b else 0) * f b) ^ 2 ≤
      ω ^ 2 * d.sqNorm f := by
  have hc := hd.1
  have hK0 : ∀ a b, 0 ≤ (if R ≤ SpatialData.rho ℓ a b then d.P a b else 0) := fun a b => by
    split_ifs
    · exact mul_nonneg (hd.2.2.1 a b) (hc b).le
    · exact le_rfl
  obtain ⟨F, hF⟩ : ∃ F : Site l → ℝ, F = fun b => |f b| := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Site l → ℝ, h = fun a =>
      ∑ b, (if R ≤ SpatialData.rho ℓ a b then d.P a b else 0) * F b := ⟨_, rfl⟩
  have hF0 : ∀ b, 0 ≤ F b := fun b => by rw [hF]; exact abs_nonneg _
  have hh0 : ∀ a, 0 ≤ h a := fun a => by
    rw [hh]; exact Finset.sum_nonneg fun b _ => mul_nonneg (hK0 a b) (hF0 b)
  have hpt : ∀ a, (∑ b, (if R ≤ SpatialData.rho ℓ a b then d.P a b else 0) * f b) ^ 2 ≤
      h a ^ 2 := fun a => by
    have : |∑ b, (if R ≤ SpatialData.rho ℓ a b then d.P a b else 0) * f b| ≤ h a := by
      rw [hh]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul, abs_of_nonneg (hK0 a b), hF]
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hsF : d.sqNorm F = d.sqNorm f := by
    unfold SpatialData.sqNorm; rw [hF]; simp only [sq_abs]
  obtain ⟨H, hH⟩ : ∃ H, H = ∑ a, d.c a * h a ^ 2 := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hH ▸ Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  have hs0 : 0 ≤ d.sqNorm F := Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  have hmain : H ≤ ω ^ 2 * d.sqNorm F := by
    rcases hH0.eq_or_lt with hz | hHp
    · rw [← hz]; positivity
    rcases hs0.eq_or_lt with hz | hsp
    · -- `F = 0` forces `h = 0`
      exfalso
      have hF0' : ∀ b, F b = 0 := fun b => by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg (hc a).le
          (sq_nonneg (F a)))).1 hz.symm b (Finset.mem_univ b)
        rcases mul_eq_zero.1 this with h1 | h1
        · exact absurd h1 (hc b).ne'
        · exact pow_eq_zero_iff two_ne_zero |>.1 h1
      have : H = 0 := by
        rw [hH]
        refine Finset.sum_eq_zero fun a _ => ?_
        have : h a = 0 := by rw [hh]; simp [hF0']
        rw [this]; ring
      linarith
    have hsH := Real.sqrt_pos.2 hHp
    have hss := Real.sqrt_pos.2 hsp
    have hb := farCut_bilin d hd G ℓ R hlam hξ hCξ hinc hlow hM hsum hω
      (fun b => F b / Real.sqrt (d.sqNorm F)) (fun a => h a / Real.sqrt H)
      (fun b => div_nonneg (hF0 b) hss.le) (fun a => div_nonneg (hh0 a) hsH.le)
      (le_of_eq (by rw [farCut_sqNorm_div, Real.sq_sqrt hs0, div_self hsp.ne']))
      (le_of_eq (by
        rw [farCut_sqNorm_div, Real.sq_sqrt hH0, SpatialData.sqNorm, ← hH, div_self hHp.ne']))
    have e : ∑ a, d.c a * (h a / Real.sqrt H) * ∑ b, (if R ≤ SpatialData.rho ℓ a b then
        d.P a b else 0) * (F b / Real.sqrt (d.sqNorm F)) =
        H / (Real.sqrt H * Real.sqrt (d.sqNorm F)) := by
      rw [hH, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      have : ∑ b, (if R ≤ SpatialData.rho ℓ a b then d.P a b else 0) *
          (F b / Real.sqrt (d.sqNorm F)) = h a / Real.sqrt (d.sqNorm F) := by
        rw [hh, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [this]
      field_simp
    rw [e, div_le_iff₀ (mul_pos hsH hss)] at hb
    have hHs : H = Real.sqrt H ^ 2 := (Real.sq_sqrt hH0).symm
    have h2 : Real.sqrt H ≤ ω * Real.sqrt (d.sqNorm F) := by
      have : Real.sqrt H * Real.sqrt H ≤ Real.sqrt H * (ω * Real.sqrt (d.sqNorm F)) := by
        nlinarith
      exact le_of_mul_le_mul_left this hsH
    calc H = Real.sqrt H ^ 2 := hHs
      _ ≤ (ω * Real.sqrt (d.sqNorm F)) ^ 2 := pow_le_pow_left₀ hsH.le h2 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hs0]
  calc _ ≤ ∑ a, d.c a * h a ^ 2 := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hpt a) (hc a).le
    _ = H := hH.symm
    _ ≤ _ := hmain
    _ = _ := by rw [hsF]

end FarCutCore

section FarCutTools

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- An arc partition comparable with `(1/4, 4)` is comparable with `(κ₋, κ₊)` when
`κ₋ ≤ 1/4` and `4 ≤ κ₊`. -/
private theorem farCut_arc_mono {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hκ : κm ≤ 1 / 4 ∧ 4 ≤ κp) (h : ArcComparable cz (1 / 4) 4 ℓ) :
    ArcComparable cz κm κp ℓ := by
  intro i
  obtain ⟨a, len, h0, hl, hm, hlo, hup⟩ := h i
  refine ⟨a, len, h0, hl, hm, ?_, ?_⟩
  · rcases hlo with h | h
    · left; nlinarith
    · right; exact h
  · nlinarith

/-- At node `k` of a track with the basic data: Markov incoming data, `2 ≤ ℓ_{s_k} ≤ L`, and a
grid comparable at `ℓ_{s_k}`. -/
private theorem farCut_node (T : Track l) {m κm κp mlo mhi bin Bin J0 J60 : ℝ} {k : ℕ}
    (hκ : κm ≤ 1 / 4 ∧ 4 ≤ κp) (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hB : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k) :
    (T.pre k).IsMarkov ∧ 2 ≤ ellAt m (T.s k) ∧ ellAt m (T.s k) ≤ l ∧
      ∃ G : CellGrid l, G.Comparable κm κp (ellAt m (T.s k)) := by
  obtain ⟨hM, -, h2, hl, -, -, -⟩ := hB
  have hs0 : T.s 0 ≤ T.s k := compact_mono T hs 0 k (Nat.zero_le _) le_rfl
  have hm : 0 < m := by
    by_contra h
    have : ellAt m (T.s 0) ≤ 0 := by
      unfold ellAt; nlinarith [Real.exp_pos (T.s 0 / 2), not_lt.1 h]
    linarith
  have h2k : 2 ≤ ellAt m (T.s k) := h2.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm.le)
  refine ⟨(hM k le_rfl).2, h2k, hl, ?_⟩
  obtain ⟨n, hn, -⟩ := interp_scale_unique l (ellAt m (T.s k)) (by linarith) hl
  have hG := interp_grid_comparable m (T.s k) (T.s k) l n 0 h2k hn
    ⟨by simp, by simp [Real.log_pos one_lt_two]⟩ hl
  exact ⟨interpGrid l n 0, farCut_arc_mono (by linarith) hκ hG.1,
    farCut_arc_mono (by linarith) hκ hG.2⟩

/-- The neighbour form is nonnegative for nonnegative masses. -/
private theorem farCut_form_nonneg (G : CellGrid l) (c f : Site l → ℝ) (hc : ∀ a, 0 ≤ c a) :
    0 ≤ G.form c f := by
  unfold CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- `‖P‖_{L²(c) → L²(c)} ≤ 1` for Markov data. -/
private theorem farCut_P_le (d : SpatialData l) (hd : d.IsMarkov) (f : Site l → ℝ) :
    ∑ a, d.c a * (∑ b, d.P a b * f b) ^ 2 ≤ d.sqNorm f := by
  obtain ⟨hc, hDs, hD0, hrow⟩ := hd
  have hP0 : ∀ a b, 0 ≤ d.P a b := fun a b => mul_nonneg (hD0 a b) (hc b).le
  have hpt : ∀ a, (∑ b, d.P a b * f b) ^ 2 ≤ ∑ b, d.P a b * f b ^ 2 := fun a => by
    have h := compact_wcs Finset.univ (d.P a) (fun _ => 1) f (hP0 a)
    have hs : ∑ b, d.P a b * (fun _ => (1 : ℝ)) b ^ 2 = 1 := by
      simp only [one_pow, mul_one]; exact hrow a
    rw [hs, Real.sqrt_one, one_mul] at h
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun b _ =>
      mul_nonneg (hP0 a b) (sq_nonneg _))] at h2
    simpa using h2
  calc _ ≤ ∑ a, d.c a * ∑ b, d.P a b * f b ^ 2 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hc a).le
    _ = ∑ b, d.c b * f b ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        calc ∑ a, d.c a * (d.P a b * f b ^ 2) = d.c b * f b ^ 2 * ∑ a, d.D b a * d.c a := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              simp only [SpatialData.P]
              rw [compact_D_symm ⟨hc, hDs, hD0, hrow⟩ a b]; ring
          _ = _ := by rw [hrow b, mul_one]

/-- Domination of kernels: if `0 ≤ W ≤ ∑_i V_i` entrywise and `‖V_i‖ ≤ t_i` on `L²(c)`, then
`‖W‖ ≤ ∑_i t_i`. -/
private theorem farCut_dom (d : SpatialData l) (hc : ∀ a, 0 ≤ d.c a) {ι : Type*} (S : Finset ι)
    (W : Site l → Site l → ℝ) (V : ι → Site l → Site l → ℝ) (t : ι → ℝ)
    (hW : ∀ a b, 0 ≤ W a b) (hV : ∀ i ∈ S, ∀ a b, 0 ≤ V i a b)
    (hWV : ∀ a b, W a b ≤ ∑ i ∈ S, V i a b) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hb : ∀ i ∈ S, ∀ f, ∑ a, d.c a * (∑ b, V i a b * f b) ^ 2 ≤ t i ^ 2 * d.sqNorm f)
    (f : Site l → ℝ) :
    ∑ a, d.c a * (∑ b, W a b * f b) ^ 2 ≤ (∑ i ∈ S, t i) ^ 2 * d.sqNorm f := by
  obtain ⟨y, hy⟩ : ∃ y : ι → Site l → ℝ, y = fun i a => ∑ b, V i a b * |f b| := ⟨_, rfl⟩
  have hpt : ∀ a, (∑ b, W a b * f b) ^ 2 ≤ (∑ i ∈ S, y i) a ^ 2 := fun a => by
    have h0 : 0 ≤ (∑ i ∈ S, y i) a := by
      rw [Finset.sum_apply, hy]
      exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun b _ =>
        mul_nonneg (hV i hi a b) (abs_nonneg _)
    have h1 : |∑ b, W a b * f b| ≤ (∑ i ∈ S, y i) a := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_apply, hy]
      dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [abs_mul, abs_of_nonneg (hW a b), ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hWV a b) (abs_nonneg _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsF : d.sqNorm (fun b => |f b|) = d.sqNorm f := by
    unfold SpatialData.sqNorm; simp only [sq_abs]
  have hs0 : 0 ≤ d.sqNorm f := Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _)
  have hT0 : 0 ≤ ∑ i ∈ S, t i := Finset.sum_nonneg ht
  have hsum := compact_wnorm_sum S d.c hc y
  have hi : ∀ i ∈ S, Real.sqrt (∑ a, d.c a * y i a ^ 2) ≤ t i * Real.sqrt (d.sqNorm f) :=
    fun i hi => by
      have := hb i hi (fun b => |f b|)
      rw [hsF] at this
      calc Real.sqrt (∑ a, d.c a * y i a ^ 2) ≤ Real.sqrt (t i ^ 2 * d.sqNorm f) := by
            refine Real.sqrt_le_sqrt ?_
            rw [hy]; exact this
        _ = t i * Real.sqrt (d.sqNorm f) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ht i hi)]
  have hY : Real.sqrt (∑ a, d.c a * (∑ i ∈ S, y i) a ^ 2) ≤
      (∑ i ∈ S, t i) * Real.sqrt (d.sqNorm f) :=
    hsum.trans ((Finset.sum_le_sum hi).trans (by rw [Finset.sum_mul]))
  have hY0 : 0 ≤ ∑ a, d.c a * (∑ i ∈ S, y i) a ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _)
  calc _ ≤ ∑ a, d.c a * (∑ i ∈ S, y i) a ^ 2 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hc a)
    _ = Real.sqrt (∑ a, d.c a * (∑ i ∈ S, y i) a ^ 2) ^ 2 := (Real.sq_sqrt hY0).symm
    _ ≤ ((∑ i ∈ S, t i) * Real.sqrt (d.sqNorm f)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hY 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hs0]

/-- A constant factor in a kernel: `‖(κK)f‖² = κ²‖Kf‖²`. -/
private theorem farCut_scale (d : SpatialData l) (K : Site l → Site l → ℝ) (κ : ℝ)
    (f : Site l → ℝ) :
    ∑ a, d.c a * (∑ b, κ * K a b * f b) ^ 2 = κ ^ 2 * ∑ a, d.c a * (∑ b, K a b * f b) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : ∑ b, κ * K a b * f b = κ * ∑ b, K a b * f b := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [this]; ring

/-- `(K^{1/3}R^{−2m/3})³ = K/R^{2m}`. -/
private theorem farCut_rpow_cube {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (mo : ℕ) :
    (K ^ (1 / 3 : ℝ) * R ^ (-(2 * (mo : ℝ) / 3))) ^ 3 = K / R ^ (2 * mo) := by
  rw [mul_pow, ← Real.rpow_natCast (K ^ _), ← Real.rpow_mul hK, ← Real.rpow_natCast (R ^ _),
    ← Real.rpow_mul hR.le]
  norm_num
  rw [Real.rpow_neg hR.le, div_eq_mul_inv]
  congr 1
  rw [← Real.rpow_natCast]
  push_cast
  ring_nf

/-- Every `x ≥ 1` lies in a dyadic interval `[2^n, 2^{n+1})`. -/
private theorem farCut_dyadic_idx {x : ℝ} (hx : 1 ≤ x) :
    ∃ n : ℕ, (2 : ℝ) ^ n ≤ x ∧ x < 2 ^ (n + 1) := by
  refine ⟨Nat.log 2 ⌊x⌋₊, ?_, ?_⟩
  · have h1 : ⌊x⌋₊ ≠ 0 := by
      have := Nat.le_floor (n := 1) (by simpa using hx); omega
    have := Nat.pow_log_le_self 2 h1
    calc (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ = ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) := by norm_num
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ x := Nat.floor_le (by linarith)
  · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊x⌋₊
    calc x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      _ ≤ ((2 ^ (Nat.log 2 ⌊x⌋₊).succ : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := by norm_num

/-- The torus distance is less than the side. -/
private theorem farCut_dist_lt (a b : Site l) : torusDist a b < l := by
  unfold torusDist cyclicDist
  exact max_lt ((min_le_left _ _).trans_lt (ZMod.val_lt _))
    ((min_le_left _ _).trans_lt (ZMod.val_lt _))

end FarCutTools

section FarCutPins

variable {l : ℕ} [NeZero l]

/-- (6.7): for `ω > 0` there is `R_*(ω)` with
`‖(P_ab 1_{ρ_ab ≥ R})‖_{L²(c_t) → L²(c_t)} ≤ ω` for `R ≥ R_*(ω)`, with steps of length at
most one. -/
theorem spatial_farCutoff (κm κp mlo mhi bin Bin J0 J60 d₀ ω : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin) (hd₀ : 0 < d₀) (hω : 0 < ω) :
    ∃ Rs e₀ η₀ Λ₀ : ℝ, 0 < e₀ ∧ 0 < η₀ ∧ 0 < Λ₀ ∧
      ∀ (l : ℕ) [NeZero l] (T : Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → 0 < k → (∀ j < k, T.s j < T.s (j + 1)) →
      (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η → η ≤ η₀ → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ₀ → T.Returns m κm κp d₀ Λ lam k → 0 ≤ e → e ≤ e₀ → T.CompareHyp e k →
      ∀ R : ℝ, Rs ≤ R → ∀ f : Site l → ℝ,
        ∑ a, (T.pre k).c a * (∑ b, (if R ≤ SpatialData.rho (ellAt m (T.s k)) a b then
          (T.pre k).P a b else 0) * f b) ^ 2 ≤ ω ^ 2 * (T.pre k).sqNorm f := by
  obtain ⟨b, B, ηF, ΛF, hb0, hB0, hηF, hΛF, hFE⟩ :=
    spatial_formEquiv κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀
  obtain ⟨Cξ, eL, ηL, ΛL, hCξ, heL, hηL, hΛL, hLM⟩ :=
    spatial_lowMode κm κp mlo mhi bin Bin J0 J60 d₀ (ω / 8) hκ hm hb hd₀ (by positivity)
  obtain ⟨hκm, hκ14, hκp⟩ := hκ
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = ω / (8 * (Cξ + 1)) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  obtain ⟨Cg, hCg⟩ : ∃ Cg, Cg = (mhi + (4 * κp + 1) ^ 2 / κm ^ 2) * (3776 * κp ^ 2) /
      (κm ^ 2 * Real.log 2 ^ 2) := ⟨_, rfl⟩
  have hCg0 : 0 ≤ Cg := by
    have := hm.1.trans_le hm.2
    rw [hCg]; positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈128 * B * Cg / (lam * ω ^ 2)⌉₊ + 1 := ⟨_, rfl⟩
  have hN0 : 0 < N := by omega
  have hNb : 128 * B * Cg ≤ N * (lam * ω ^ 2) := by
    have h1 := Nat.le_ceil (128 * B * Cg / (lam * ω ^ 2))
    have h2 : (⌈128 * B * Cg / (lam * ω ^ 2)⌉₊ : ℝ) ≤ N := by rw [hN]; push_cast; linarith
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith [mul_pos hlam0 (pow_pos hω 2)]
  refine ⟨κp * (1 + 4 * 2 ^ N), min (1 / 2) eL, min ηF ηL, min ΛF ΛL, lt_min (by norm_num) heL,
    lt_min hηF hηL, lt_min hΛF hΛL, ?_⟩
  intro l _ T m η Λ e lam' k hT hk hs hmesh hB hη0 hη hmd hΛ0 hΛ hR he0 he hcmp R hRs f
  obtain ⟨hd, h2, hl, G, hG⟩ := farCut_node T ⟨hκ14, hκp⟩ hs hB
  have hFE' := hFE l T m η Λ e lam' k hT hk hs hmesh hB hη0
    (Or.inl (hη.trans (min_le_left _ _))) hmd hΛ0 (hΛ.trans (min_le_left _ _)) hR he0
    (he.trans (min_le_left _ _)) hcmp
  have hLM' := hLM l T m η Λ e lam' k hT hk hs hmesh hB hη0 (hη.trans (min_le_right _ _)) hmd
    hΛ0 (hΛ.trans (min_le_right _ _)) hR he0 (he.trans (min_le_right _ _)) hcmp G hG
  have hmass : ∀ I, G.cellMass (T.pre k).c I ≤ mhi := fun I => (hB.2.1 k le_rfl G hG I).2.2.2
  have hinc := fun I => farCut_incident (T.pre k) hd G hG hκm (by linarith) (by linarith) hl
    hmass (fun g => (hFE' G hG g).2) hB0.le hN0 hRs I
  rw [← hCg] at hinc
  refine farCut_core (T.pre k) hd G _ R hlam0 (by positivity) hCξ.le hinc hLM' ?_ ?_ hω.le f
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
    rw [mul_div_assoc', div_le_iff₀ hNr]
    nlinarith
  · have : 2 * Cξ * lam ≤ ω / 4 := by
      rw [hlam, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

/-- The weighted corollary of (6.21) and (6.7) in §6.2.10: for `0 < j`, `3j < 4k` and
`η' > 0` there is `δ₀ > 0` such that `0 < δ ≤ δ₀` and
`δ^{4k}J_{2k} ≤ 4` at node `t` give `‖((δρ_ab)^j P_ab)‖_{L²(c_t) → L²(c_t)} ≤ η'`, once
`e, η, Λ` are below thresholds depending on the basic data, `d₀`, `j`, `k` and `η'`. -/
theorem spatial_weightedSmall (κm κp mlo mhi bin Bin J0 J60 d₀ : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin) (hd₀ : 0 < d₀) (jo ko : ℕ)
    (hjo : 0 < jo) (hjk : 3 * jo < 4 * ko) (η' : ℝ) (hη' : 0 < η') :
    ∃ δ₀ e₀ η₀ Λ₀ : ℝ, 0 < δ₀ ∧ 0 < e₀ ∧ 0 < η₀ ∧ 0 < Λ₀ ∧
      ∀ (l : ℕ) [NeZero l] (T : Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → 0 < k → (∀ j < k, T.s j < T.s (j + 1)) →
      (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η → η ≤ η₀ → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ₀ → T.Returns m κm κp d₀ Λ lam k → 0 ≤ e → e ≤ e₀ → T.CompareHyp e k →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        δ ^ (4 * ko) * (T.pre k).Jmom (ellAt m (T.s k)) (2 * ko) ≤ 4 → ∀ f : Site l → ℝ,
        ∑ a, (T.pre k).c a * (∑ b, (δ * SpatialData.rho (ellAt m (T.s k)) a b) ^ jo *
          (T.pre k).P a b * f b) ^ 2 ≤ η' ^ 2 * (T.pre k).sqNorm f := by
  obtain ⟨b, B, ηF, ΛF, hb0, hB0, hηF, hΛF, hFE⟩ :=
    spatial_formEquiv κm κp mlo mhi bin Bin J0 J60 d₀ hκ hm hb hd₀
  obtain ⟨C, hC, hSh⟩ := spatial_shell κm κp mlo mhi b (max b B) hκ hm ⟨hb0, le_max_left _ _⟩
  -- the cut `B'` of the shells
  obtain ⟨Bp, hBp⟩ : ∃ Bp : ℝ, Bp = max 1 (4 * C ^ 3 * 8 ^ jo * (20 / η') ^ 3) := ⟨_, rfl⟩
  have hBp1 : 1 ≤ Bp := hBp ▸ le_max_left _ _
  have hBpC : 4 * C ^ 3 * 8 ^ jo ≤ (η' / 20) ^ 3 * Bp := by
    have h := hBp ▸ le_max_right 1 (4 * C ^ 3 * 8 ^ jo * (20 / η') ^ 3)
    have e : (η' / 20) ^ 3 * (4 * C ^ 3 * 8 ^ jo * (20 / η') ^ 3) = 4 * C ^ 3 * 8 ^ jo := by
      field_simp
    calc 4 * C ^ 3 * 8 ^ jo = (η' / 20) ^ 3 * (4 * C ^ 3 * 8 ^ jo * (20 / η') ^ 3) := e.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  -- the far cutoff at `ω = η'/(4B'^j)`
  obtain ⟨ω, hω⟩ : ∃ ω, ω = η' / (4 * Bp ^ jo) := ⟨_, rfl⟩
  have hBp0 : 0 < Bp := by linarith
  have hω0 : 0 < ω := by rw [hω]; positivity
  have hBω : Bp ^ jo * ω = η' / 4 := by rw [hω]; field_simp
  obtain ⟨Rs, eC, ηC, ΛC, heC, hηC, hΛC, hFC⟩ :=
    spatial_farCutoff κm κp mlo mhi bin Bin J0 J60 d₀ ω hκ hm hb hd₀ hω0
  obtain ⟨Rp, hRp⟩ : ∃ Rp, Rp = max 1 Rs := ⟨_, rfl⟩
  have hRp1 : 1 ≤ Rp := hRp ▸ le_max_left _ _
  have hRpRs : Rs ≤ Rp := hRp ▸ le_max_right _ _
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min 1 (η' / 4) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := hθ ▸ lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := hθ ▸ min_le_left _ _
  have hθη : θ ≤ η' / 4 := hθ ▸ min_le_right _ _
  refine ⟨min Bp θ / Rp, min (1 / 2) eC, min ηF ηC, min ΛF ΛC,
    div_pos (lt_min hBp0 hθ0) (by linarith), lt_min (by norm_num) heC, lt_min hηF hηC,
    lt_min hΛF hΛC, ?_⟩
  intro l _ T m η Λ e lam k hT hk hs hmesh hB hη0 hη hmd hΛ0 hΛ hR he0 he hcmp δ hδ hδ₀ hJ f
  obtain ⟨hd, h2, hl, -⟩ := farCut_node T ⟨hκ.2.1, hκ.2.2⟩ hs hB
  have hFE' := hFE l T m η Λ e lam k hT hk hs hmesh hB hη0
    (Or.inl (hη.trans (min_le_left _ _))) hmd hΛ0 (hΛ.trans (min_le_left _ _)) hR he0
    (he.trans (min_le_left _ _)) hcmp
  have hFC' := hFC l T m η Λ e lam k hT hk hs hmesh hB hη0 (hη.trans (min_le_right _ _)) hmd
    hΛ0 (hΛ.trans (min_le_right _ _)) hR he0 (he.trans (min_le_right _ _)) hcmp Rp hRpRs
  set ℓ := ellAt m (T.s k) with hℓ
  set ρ := SpatialData.rho ℓ with hρ
  set d := T.pre k with hdd
  have hc := hd.1
  have hP0 : ∀ a b, 0 ≤ d.P a b := fun a b => mul_nonneg (hd.2.2.1 a b) (hc b).le
  have hρ0 : ∀ a b, 0 ≤ ρ a b := fun a b => by
    rw [hρ]; unfold SpatialData.rho; exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hρl : ∀ a b, ρ a b < l := fun a b => by
    rw [hρ]; unfold SpatialData.rho
    rw [div_lt_iff₀ (by linarith)]
    have : (torusDist a b : ℝ) < l := by exact_mod_cast farCut_dist_lt a b
    nlinarith
  -- `δR' ≤ min(B', θ)`
  have hδR : δ * Rp ≤ min Bp θ := by
    have := hδ₀; rw [le_div_iff₀ (by linarith)] at this; exact this
  have hδRθ : δ * Rp ≤ θ := hδR.trans (min_le_right _ _)
  have hδRB : δ * Rp ≤ Bp := hδR.trans (min_le_left _ _)
  have hRpB : Rp ≤ Bp / δ := by rw [le_div_iff₀ hδ]; linarith
  have hδB : δ ≤ Bp := by nlinarith
  -- the shell hypotheses
  have hShG : ∀ G : CellGrid l, G.Comparable κm κp ℓ →
      (∀ I, mlo ≤ G.cellMass d.c I ∧ G.cellMass d.c I ≤ mhi) ∧
        ∀ g, b * G.form d.c g ≤ d.energy g ∧ d.energy g ≤ max b B * G.form d.c g :=
    fun G hG => ⟨fun I => ⟨(hB.2.1 k le_rfl G hG I).2.2.1, (hB.2.1 k le_rfl G hG I).2.2.2⟩,
      fun g => ⟨(hFE' G hG g).1, (hFE' G hG g).2.trans (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (farCut_form_nonneg G _ _ fun a => (hc a).le))⟩⟩
  have hK0 : 0 ≤ 4 / δ ^ (4 * ko) := by positivity
  have hJK : d.Jmom ℓ (2 * ko) ≤ 4 / δ ^ (4 * ko) := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hJ
  -- the shell kernels and their bounds
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Site l → Site l → ℝ, V = fun n a b =>
      (2 ^ (n + 1) * Bp) ^ jo * (if 2 ^ n * Bp / δ ≤ ρ a b ∧ ρ a b < 2 * (2 ^ n * Bp / δ) then
        d.P a b else 0) := ⟨_, rfl⟩
  have hV0 : ∀ n a b, 0 ≤ V n a b := fun n a b => by
    rw [hV]; dsimp only
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · exact hP0 a b
    · exact le_rfl
  have hVb : ∀ n, ∀ g, ∑ a, d.c a * (∑ b, V n a b * g b) ^ 2 ≤
      (η' / 20 * (4 / 5) ^ n) ^ 2 * d.sqNorm g := fun n g => by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 ^ n * Bp := ⟨_, rfl⟩
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      rw [hX]; nlinarith
    have hR1 : 1 ≤ X / δ := by
      rw [le_div_iff₀ hδ, one_mul]
      calc δ ≤ Bp := hδB
        _ ≤ X := by rw [hX]; nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := n) (by norm_num)]
    have hsh := hSh l d ℓ hd h2 hl hShG (2 * ko) (4 / δ ^ (4 * ko)) (X / δ) hK0 hR1 hJK g
    obtain ⟨x, hx⟩ : ∃ x, x = (4 / δ ^ (4 * ko)) ^ (1 / 3 : ℝ) *
        (X / δ) ^ (-(2 * ((2 * ko : ℕ) : ℝ) / 3)) := ⟨_, rfl⟩
    rw [← hx] at hsh
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hx3 : x ^ 3 = 4 / X ^ (4 * ko) := by
      rw [hx, farCut_rpow_cube hK0 (by positivity), show 2 * (2 * ko) = 4 * ko by ring, div_pow]
      field_simp
    obtain ⟨y, hy⟩ : ∃ y, y = (2 * X) ^ jo * (C * x) := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by rw [hy]; positivity
    have hyt : y ≤ η' / 20 * (4 / 5) ^ n := by
      have hy3 : y ^ 3 = 4 * C ^ 3 * 8 ^ jo * X ^ (3 * jo) / X ^ (4 * ko) := by
        have e1 : y ^ 3 = ((2 * X) ^ jo) ^ 3 * C ^ 3 * x ^ 3 := by rw [hy]; ring
        have e2 : ((2 * X) ^ jo) ^ 3 = 8 ^ jo * X ^ (3 * jo) := by
          rw [← pow_mul, mul_pow, mul_comm jo 3, pow_mul]; norm_num
        rw [e1, hx3, e2]
        ring
      have hXp : X ^ (3 * jo) * X ≤ X ^ (4 * ko) := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hX1 (by omega)
      have hA0 : 0 ≤ 4 * C ^ 3 * 8 ^ jo := by positivity
      have h1 : y ^ 3 ≤ 4 * C ^ 3 * 8 ^ jo / X := by
        rw [hy3]
        calc 4 * C ^ 3 * 8 ^ jo * X ^ (3 * jo) / X ^ (4 * ko) ≤
            4 * C ^ 3 * 8 ^ jo * X ^ (3 * jo) / (X ^ (3 * jo) * X) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hXp
          _ = 4 * C ^ 3 * 8 ^ jo / X := by field_simp
      have h2' : 4 * C ^ 3 * 8 ^ jo / X ≤ (η' / 20) ^ 3 / 2 ^ n := by
        rw [hX]
        calc 4 * C ^ 3 * 8 ^ jo / (2 ^ n * Bp) ≤ (η' / 20) ^ 3 * Bp / (2 ^ n * Bp) :=
              div_le_div_of_nonneg_right hBpC (by positivity)
          _ = _ := by field_simp
      have h3 : (η' / 20) ^ 3 / 2 ^ n ≤ (η' / 20 * (4 / 5) ^ n) ^ 3 := by
        rw [mul_pow, div_le_iff₀ (by positivity), ← pow_mul, mul_assoc]
        refine le_mul_of_one_le_right (by positivity) ?_
        rw [mul_comm n 3, pow_mul, ← mul_pow]
        exact one_le_pow₀ (by norm_num)
      exact (pow_le_pow_iff_left₀ hy0 (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1
        (h1.trans (h2'.trans h3))
    have hmin : 0 ≤ C * min 1 x := mul_nonneg hC.le (le_min zero_le_one hx0)
    have hminx : C * min 1 x ≤ C * x := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
    have e : ∀ a, ∑ b, V n a b * g b = ∑ b, (2 ^ (n + 1) * Bp) ^ jo *
        (if X / δ ≤ ρ a b ∧ ρ a b < 2 * (X / δ) then d.P a b else 0) * g b := fun a => by
      rw [hV, hX]
    simp only [e]
    rw [farCut_scale]
    have h2X : 2 ^ (n + 1) * Bp = 2 * X := by rw [hX, pow_succ]; ring
    rw [h2X]
    calc _ ≤ ((2 * X) ^ jo) ^ 2 * ((C * min 1 x) ^ 2 * d.sqNorm g) :=
          mul_le_mul_of_nonneg_left hsh (by positivity)
      _ ≤ ((2 * X) ^ jo) ^ 2 * ((C * x) ^ 2 * d.sqNorm g) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hmin hminx 2) (compact_sqNorm_nonneg d hc g)) (by positivity)
      _ = y ^ 2 * d.sqNorm g := by rw [hy]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 hyt 2)
          (compact_sqNorm_nonneg d hc g)
  -- the three parts
  have hsumV : ∀ N : ℕ, ∑ n ∈ Finset.range N, (4 / 5 : ℝ) ^ n ≤ 5 - 5 * (4 / 5) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  have hsumV' : ∑ n ∈ Finset.range l, η' / 20 * (4 / 5 : ℝ) ^ n ≤ η' / 4 := by
    rw [← Finset.mul_sum]
    have h5 := hsumV l
    have : (0 : ℝ) ≤ (4 / 5) ^ l := by positivity
    calc _ ≤ η' / 20 * 5 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Site l → Site l → ℝ, U = fun i =>
      if i = 0 then fun a b => (δ * Rp) ^ jo * d.P a b
      else if i = 1 then fun a b => Bp ^ jo * (if Rp ≤ ρ a b then d.P a b else 0)
      else fun a b => ∑ n ∈ Finset.range l, V n a b := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun i => if i = 0 then (δ * Rp) ^ jo
      else if i = 1 then η' / 4 else ∑ n ∈ Finset.range l, η' / 20 * (4 / 5 : ℝ) ^ n :=
    ⟨_, rfl⟩
  have hU1 : ∀ a b, 0 ≤ Bp ^ jo * (if Rp ≤ ρ a b then d.P a b else 0) := fun a b => by
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · exact hP0 a b
    · exact le_rfl
  have hU0 : ∀ i ∈ Finset.range 3, ∀ a b, 0 ≤ U i a b := by
    intro i hi a b
    rw [Finset.mem_range] at hi
    rw [hU]
    interval_cases i
    · exact mul_nonneg (by positivity) (hP0 a b)
    · exact hU1 a b
    · simp only [show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      exact Finset.sum_nonneg fun n _ => hV0 n a b
  have ht0 : ∀ i ∈ Finset.range 3, 0 ≤ t i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [ht]
    interval_cases i
    · exact pow_nonneg (by positivity) _
    · simp only [one_ne_zero, ↓reduceIte]; positivity
    · simp only [show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      exact Finset.sum_nonneg fun n _ => by positivity
  have hUb : ∀ i ∈ Finset.range 3, ∀ g, ∑ a, d.c a * (∑ b, U i a b * g b) ^ 2 ≤
      t i ^ 2 * d.sqNorm g := by
    intro i hi g
    rw [Finset.mem_range] at hi
    rw [hU, ht]
    interval_cases i
    · simp only [↓reduceIte]
      rw [farCut_scale]
      exact mul_le_mul_of_nonneg_left (farCut_P_le d hd g) (by positivity)
    · simp only [one_ne_zero, ↓reduceIte]
      rw [farCut_scale, ← hBω, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hFC' g) (by positivity)
    · simp only [show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      exact farCut_dom d (fun a => (hc a).le) (Finset.range l) _ V _
        (fun a b => Finset.sum_nonneg fun n _ => hV0 n a b) (fun n _ => hV0 n)
        (fun a b => le_rfl) (fun n _ => by positivity) (fun n _ => hVb n) g
  have hWU : ∀ a b, (δ * ρ a b) ^ jo * d.P a b ≤ ∑ i ∈ Finset.range 3, U i a b := by
    intro a b
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hU,
      one_ne_zero, show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
    have hu1 := hU1 a b
    have hu2 : 0 ≤ ∑ n ∈ Finset.range l, V n a b := Finset.sum_nonneg fun n _ => hV0 n a b
    have hu0 : 0 ≤ (δ * Rp) ^ jo * d.P a b := mul_nonneg (by positivity) (hP0 a b)
    have hδρ : 0 ≤ δ * ρ a b := mul_nonneg hδ.le (hρ0 a b)
    by_cases h1 : ρ a b < Rp
    · have : (δ * ρ a b) ^ jo * d.P a b ≤ (δ * Rp) ^ jo * d.P a b :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδρ
          (mul_le_mul_of_nonneg_left h1.le hδ.le) jo) (hP0 a b)
      linarith
    by_cases h2' : ρ a b < Bp / δ
    · have hδρB : δ * ρ a b ≤ Bp := by
        rw [lt_div_iff₀ hδ] at h2'; linarith
      have : (δ * ρ a b) ^ jo * d.P a b ≤ Bp ^ jo * (if Rp ≤ ρ a b then d.P a b else 0) := by
        rw [ite_eq_left (not_lt.1 h1)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδρ hδρB jo) (hP0 a b)
      linarith
    · have hx1 : 1 ≤ ρ a b * δ / Bp := by
        rw [le_div_iff₀ hBp0, one_mul]
        have := not_lt.1 h2'
        rw [div_le_iff₀ hδ] at this; linarith
      obtain ⟨n, hn1, hn2⟩ := farCut_dyadic_idx hx1
      have hn1' : 2 ^ n * Bp ≤ ρ a b * δ := (le_div_iff₀ hBp0).1 hn1
      have hn2' : ρ a b * δ < 2 ^ (n + 1) * Bp := (div_lt_iff₀ hBp0).1 hn2
      have hnl : n < l := by
        have h3 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
        have h4 : ρ a b * δ / Bp ≤ ρ a b := by
          rw [div_le_iff₀ hBp0]
          exact mul_le_mul_of_nonneg_left hδB (hρ0 a b)
        have : (n : ℝ) < l := by linarith [hρl a b]
        exact_mod_cast this
      have hlo : 2 ^ n * Bp / δ ≤ ρ a b := by
        rw [div_le_iff₀ hδ]; linarith
      have hhi : ρ a b < 2 * (2 ^ n * Bp / δ) := by
        have e : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
        rw [mul_div_assoc', lt_div_iff₀ hδ]
        rw [e] at hn2'; linarith
      have hVn : (δ * ρ a b) ^ jo * d.P a b ≤ V n a b := by
        rw [hV]; dsimp only
        rw [ite_eq_left ⟨hlo, hhi⟩]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδρ ?_ jo) (hP0 a b)
        linarith
      have := Finset.single_le_sum (fun n _ => hV0 n a b) (Finset.mem_range.2 hnl)
      linarith
  have hmain := farCut_dom d (fun a => (hc a).le) (Finset.range 3)
    (fun a b => (δ * ρ a b) ^ jo * d.P a b) U t
    (fun a b => mul_nonneg (pow_nonneg (mul_nonneg hδ.le (hρ0 a b)) _) (hP0 a b)) hU0 hWU ht0
    hUb f
  have htot : ∑ i ∈ Finset.range 3, t i ≤ 3 * η' / 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ht,
      one_ne_zero, show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
    have : (δ * Rp) ^ jo ≤ η' / 4 :=
      (pow_le_pow_left₀ (by positivity) hδRθ jo).trans
        ((pow_le_of_le_one hθ0.le hθ1 hjo.ne').trans hθη)
    linarith
  have ht0' : 0 ≤ ∑ i ∈ Finset.range 3, t i := Finset.sum_nonneg ht0
  calc _ ≤ (∑ i ∈ Finset.range 3, t i) ^ 2 * d.sqNorm f := hmain
    _ ≤ η' ^ 2 * d.sqNorm f := by
        refine mul_le_mul_of_nonneg_right ?_ (compact_sqNorm_nonneg d hc f)
        exact pow_le_pow_left₀ ht0' (htot.trans (by linarith)) 2

/-- (6.20) and (6.7) as the compactness (9.7) at
node `k`: for `ξ > 0` there is `C_ξ`, and for each `ω > 0` there are `R_*(ω)` and thresholds,
such that every state `d` with node data `(c_t, D_t)`, `h > 0` and `h^{−1/2} = ℓ_{s_k}`
satisfies `Compact d G ξ C_ξ ω R_*(ω)` on every grid comparable at `s_k`. -/
theorem spatial_compact_resp (κm κp mlo mhi bin Bin J0 J60 d₀ ξ : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin) (hd₀ : 0 < d₀) (hξ : 0 < ξ) :
    ∃ Cξ : ℝ, 0 < Cξ ∧ ∀ ω : ℝ, 0 < ω → ∃ Rs e₀ η₀ Λ₀ : ℝ, 0 < e₀ ∧ 0 < η₀ ∧ 0 < Λ₀ ∧
      ∀ (l : ℕ) [NeZero l] (T : Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → 0 < k → (∀ j < k, T.s j < T.s (j + 1)) →
      (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η → η ≤ η₀ → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ₀ → T.Returns m κm κp d₀ Λ lam k → 0 ≤ e → e ≤ e₀ → T.CompareHyp e k →
      ∀ d : RespData l, SpatialData.ofResp d = T.pre k → 0 < d.h →
        ellOf d = ellAt m (T.s k) → ∀ G : CellGrid l, G.Comparable κm κp (ellOf d) →
          Compact d G ξ Cξ ω Rs := by
  obtain ⟨Cξ, eL, ηL, ΛL, hCξ, heL, hηL, hΛL, hLM⟩ :=
    spatial_lowMode κm κp mlo mhi bin Bin J0 J60 d₀ ξ hκ hm hb hd₀ hξ
  refine ⟨Cξ, hCξ, fun ω hω => ?_⟩
  obtain ⟨Rs, eF, ηF, ΛF, heF, hηF, hΛF, hFC⟩ :=
    spatial_farCutoff κm κp mlo mhi bin Bin J0 J60 d₀ ω hκ hm hb hd₀ hω
  refine ⟨Rs, min eL eF, min ηL ηF, min ΛL ΛF, lt_min heL heF, lt_min hηL hηF,
    lt_min hΛL hΛF, ?_⟩
  intro l _ T m η Λ e lam k hT hk hs hmesh hB hη0 hη hmd hΛ0 hΛ hR he0 he hcmp d hd _ hell G hG
  rw [hell] at hG
  have hL := hLM l T m η Λ e lam k hT hk hs hmesh hB hη0 (hη.trans (min_le_left _ _)) hmd hΛ0
    (hΛ.trans (min_le_left _ _)) hR he0 (he.trans (min_le_left _ _)) hcmp G hG
  have hF := hFC l T m η Λ e lam k hT hk hs hmesh hB hη0 (hη.trans (min_le_right _ _)) hmd hΛ0
    (hΛ.trans (min_le_right _ _)) hR he0 (he.trans (min_le_right _ _)) hcmp
  rw [← hd] at hL hF
  rw [← hell] at hF
  have erho : ∀ a b, SpatialData.rho (ellOf d) a b = d.rho a b := fun a b => by
    rw [SpatialData.rho, RespData.rho, ellOf, div_div_eq_mul_div, div_one]
  have eP : ∀ a b, (SpatialData.ofResp d).P a b = d.P a b := fun a b => by
    simp only [SpatialData.P, SpatialData.ofResp, of_apply, RespData.P, mul_comm]
  refine ⟨fun f => ?_, fun R hR f => ?_⟩
  · have e1 : G.bnormSq (SpatialData.ofResp d).c f =
        ∑ I : Fin G.k₁ × Fin G.k₂, (∑ a ∈ Anderson2D.Probe.cellSet G I, d.mass a * |f a|) ^ 2 := by
      unfold CellGrid.bnormSq Anderson2D.Probe.cellSet
      simp only [Finset.sum_filter]
      rfl
    have h := hL f
    rw [e1] at h
    simp only [eP] at h
    exact h
  · have hR' := hF R hR
    simp only [erho, eP] at hR'
    have hre := hR' (fun b => (f b).re)
    have him := hR' (fun b => (f b).im)
    have e1 : ∀ a, ‖(of (fun a b => ((if R ≤ d.rho a b then d.P a b else 0 : ℝ) : ℂ)) *ᵥ f) a‖ ^ 2 =
        (∑ b, (if R ≤ d.rho a b then d.P a b else 0) * (f b).re) ^ 2 +
          (∑ b, (if R ≤ d.rho a b then d.P a b else 0) * (f b).im) ^ 2 := fun a => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [mulVec, dotProduct, of_apply, Complex.re_sum, Complex.im_sum,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      ring
    have e2 : ∀ a, ‖f a‖ ^ 2 = (f a).re ^ 2 + (f a).im ^ 2 := fun a => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [e1, e2, mul_add, Finset.sum_add_distrib]
    simp only [SpatialData.sqNorm, SpatialData.ofResp] at hre him
    linarith

end FarCutPins

end Anderson2D.Spatial
