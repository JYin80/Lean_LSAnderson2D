module

public import Anderson2D.Native.RegResponse
public import Anderson2D.Native.Drift
public import Anderson2D.Native.Initial
public import Anderson2D.Native.TwoCopy
public import Anderson2D.Native.Budget
public import Anderson2D.Native.Contact
public import Anderson2D.Native.Interval1
public import Anderson2D.Native.Interval2Reg
public import Anderson2D.Native.History
public import Anderson2D.Native.Shift
public import Anderson2D.Native.Rows
public import Anderson2D.Native.RootAnalytic
public import Anderson2D.Flow.SourceGen
public import Anderson2D.Flow.GridStep
public import Anderson2D.Grid.Trunc
public import Anderson2D.Host.Spatial

/-!
# The moment bound of the regularized state

(40.13) [ct:moment]: where the regularized tests hold and `K ≥ K₀`, the drift of `J` is at most
`−J + C_*`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

variable {L : ℕ} [NeZero L]

/-! ### Scalar, distance and cell facts of a frozen state -/

section State

variable (d : RespData L)

/-- `|C_ab|² = β² y_a y_b |G_ab|²`. -/
private lemma moment_normC_sq (hy : ∀ a, 0 < d.y a) (a b : Site L) :
    ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
  simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy b).le]
  ring

/-- `|Q_ab| = β|G_ab|²`. -/
private lemma moment_normQ (hβ : 0 ≤ d.β) (a b : Site L) :
    ‖analyticQ d.G d.β a b‖ = d.β * ‖d.G a b‖ ^ 2 := by
  simp only [analyticQ, of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hβ]

/-- `𝔪c_a = βy_a²`. -/
private lemma moment_mass_m (hm : 0 < d.m) (a : Site L) : d.m * d.mass a = d.β * d.y a ^ 2 := by
  simp only [RespData.mass, RespData.h]
  field_simp

/-- `c_b D_ab = |Q_ab| y_b/y_a`. -/
private lemma moment_massD (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (a b : Site L) :
    d.mass b * d.D a b = ‖analyticQ d.G d.β a b‖ * d.y b / d.y a := by
  rw [moment_normQ d hβ.le, RespData.D, moment_normC_sq d hy]
  simp only [RespData.mass, RespData.h]
  have := hy a
  have := hy b
  field_simp

/-- `c_b D_ab² = |Q_ab|²/(h y_a²)`. -/
private lemma moment_massD2 (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (a b : Site L) :
    d.mass b * d.D a b ^ 2 = ‖analyticQ d.G d.β a b‖ ^ 2 / (d.h * d.y a ^ 2) := by
  have hmb : 0 < d.mass b := mul_pos (div_pos hβ hm) (pow_pos (hy b) 2)
  have e : d.mass b * d.D a b ^ 2 = (d.mass b * d.D a b) ^ 2 / d.mass b := by
    field_simp
  rw [e, moment_massD d hm hβ hy]
  simp only [RespData.mass]
  have := hy a
  have := hy b
  have : 0 < d.h := div_pos hβ hm
  field_simp

/-- The `J_j` line at a site: `∑_b ρ_ab^{2j}|Q_ab|² ≤ J_j h y_a²`. -/
private lemma moment_J_row (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (j : ℕ)
    (a : Site L) :
    ∑ b, d.rho a b ^ (2 * j) * ‖analyticQ d.G d.β a b‖ ^ 2 ≤ d.J j * (d.h * d.y a ^ 2) := by
  have hle : ∑ b, d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2 ≤ d.J j :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a
  have hc : 0 < d.h * d.y a ^ 2 := mul_pos (div_pos hβ hm) (pow_pos (hy a) 2)
  rw [← div_le_iff₀ hc, Finset.sum_div]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) hle
  rw [mul_right_comm, moment_massD2 d hm hβ hy]
  ring

end State


/-- Cauchy–Schwarz for real sums. -/
private lemma moment_cs (f g : Site L → ℝ) :
    ∑ a, f a * g a ≤ Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, g a ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Cauchy–Schwarz for the bilinear pairing of counting vectors. -/
private lemma moment_cs_c (r z : Site L → ℂ) :
    ‖∑ a, r a * z a‖ ≤ Real.sqrt (∑ a, ‖r a‖ ^ 2) * Real.sqrt (∑ a, ‖z a‖ ^ 2) := by
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (moment_cs _ _))
  exact Finset.sum_congr rfl fun a _ => norm_mul _ _


/-! ### Cells and planar sums (the covering by cells in §40.5) -/

/-- The triangle inequality for the cyclic distance. -/
private lemma moment_cyc_tri (a b c : ZMod L) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [combesThomas_cyc_eq, combesThomas_cyc_eq, combesThomas_cyc_eq]
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  omega

/-- The triangle inequality for the torus distance. -/
private lemma moment_dist_tri (x y z : Site L) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := moment_cyc_tri x.1 y.1 z.1
  have h2 := moment_cyc_tri x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The triangle inequality for `ρ`. -/
private lemma moment_rho_tri (d : RespData L) (a b c : Site L) :
    d.rho a c ≤ d.rho a b + d.rho b c := by
  simp only [RespData.rho]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast moment_dist_tri a b c) (Real.sqrt_nonneg _)

/-- `ρ` is symmetric. -/
private lemma moment_rho_comm (d : RespData L) (a b : Site L) : d.rho a b = d.rho b a := by
  simp only [RespData.rho, testsDetSteps_dist_comm a b]

/-- `ρ ≥ 0`. -/
private lemma moment_rho_nonneg (d : RespData L) (a b : Site L) : 0 ≤ d.rho a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- An arc `{t : (t − a).val < len}` with `len ≤ L` has `len` points. -/
private lemma moment_card_arc (a : ZMod L) (len : ℕ) (hlen : len ≤ L) :
    (Finset.univ.filter fun t : ZMod L => (t - a).val < len).card = len := by
  have h1 : (Finset.univ.filter fun t : ZMod L => (t - a).val < len).card =
      (Finset.univ.filter fun t : ZMod L => t.val < len).card :=
    Finset.card_equiv (Equiv.subRight a) fun t => by simp
  rw [h1, ← Fintype.card_subtype]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin len)
  exact {
    toFun := fun t => ⟨(t : ZMod L).val, t.property⟩
    invFun := fun k => ⟨((k : ℕ) : ZMod L), by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt hlen)]
      exact k.isLt⟩
    left_inv := fun t => Subtype.ext (ZMod.natCast_zmod_val (t : ZMod L))
    right_inv := fun k => Fin.ext (by
      simp only
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt hlen)]) }

/-- Two points of an arc of length `len` are at cyclic distance `< len`. -/
private lemma moment_arc_dist (a t t' : ZMod L) (len : ℕ) (ht : (t - a).val < len)
    (ht' : (t' - a).val < len) : cyclicDist t t' < len := by
  set s := (t - a).val with hs
  set s' := (t' - a).val with hs'
  have hsL : s < L := ZMod.val_lt _
  have hs'L : s' < L := ZMod.val_lt _
  have et : t - a = (s : ZMod L) := (ZMod.natCast_zmod_val _).symm
  have et' : t' - a = (s' : ZMod L) := (ZMod.natCast_zmod_val _).symm
  rcases le_total s' s with h | h
  · have e : t - t' = ((s - s' : ℕ) : ZMod L) := by
      rw [Nat.cast_sub h, ← et, ← et']
      ring
    have hv : (t - t').val = s - s' := by
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have : cyclicDist t t' ≤ (t - t').val := min_le_left _ _
    omega
  · have e : t' - t = ((s' - s : ℕ) : ZMod L) := by
      rw [Nat.cast_sub h, ← et, ← et']
      ring
    have hv : (t' - t).val = s' - s := by
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have : cyclicDist t t' ≤ (t' - t).val := min_le_right _ _
    omega

section Cells

variable {κm κp ℓ : ℝ}

/-- The points of one arc of a comparable partition are at cyclic distance `≤ κ₊ℓ`, and the
arc has at least `min(κ₋, 1)ℓ` points when `ℓ ≤ L`. -/
private lemma moment_arc {k : ℕ} {cz : ZMod L → Fin k} (h : ArcComparable cz κm κp ℓ)
    (hℓ0 : 0 ≤ ℓ) (hℓL : ℓ ≤ L) (i : Fin k) :
    (∀ t t', cz t = i → cz t' = i → (cyclicDist t t' : ℝ) ≤ κp * ℓ) ∧
      min κm 1 * ℓ ≤ ((Finset.univ.filter fun t => cz t = i).card : ℝ) ∧
      ∃ t, cz t = i := by
  obtain ⟨a, len, hlen0, hlenL, hmem, hlow, hup⟩ := h i
  refine ⟨fun t t' ht ht' => ?_, ?_, ⟨a, (hmem a).2 (by simpa using hlen0)⟩⟩
  · have := moment_arc_dist a t t' len ((hmem t).1 ht) ((hmem t').1 ht')
    have : (cyclicDist t t' : ℝ) ≤ len := by exact_mod_cast this.le
    linarith
  · have e : (Finset.univ.filter fun t => cz t = i) =
        (Finset.univ.filter fun t : ZMod L => (t - a).val < len) := by
      ext t
      simp [hmem t]
    rw [e, moment_card_arc a len hlenL]
    rcases hlow with hl | hl
    · calc min κm 1 * ℓ ≤ κm * ℓ := mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ0
        _ ≤ len := hl
    · calc min κm 1 * ℓ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ0
        _ = ℓ := one_mul ℓ
        _ ≤ L := hℓL
        _ = len := by rw [hl]

variable (G : CellGrid L)

/-- Two sites of one cell are at torus distance `≤ κ₊ℓ`. -/
private lemma moment_cell_dist (hG : G.Comparable κm κp ℓ) (hℓ0 : 0 ≤ ℓ) (hℓL : ℓ ≤ L)
    (b b' : Site L)
    (h : G.cell b = G.cell b') : (torusDist b b' : ℝ) ≤ κp * ℓ := by
  have h1 : G.cx b.1 = G.cx b'.1 := congrArg Prod.fst h
  have h2 : G.cy b.2 = G.cy b'.2 := congrArg Prod.snd h
  have e1 := (moment_arc hG.1 hℓ0 hℓL (G.cx b.1)).1 b.1 b'.1 rfl h1.symm
  have e2 := (moment_arc hG.2 hℓ0 hℓL (G.cy b.2)).1 b.2 b'.2 rfl h2.symm
  simp only [torusDist, Nat.cast_max]
  exact max_le e1 e2

/-- A cell has at least `(min(κ₋, 1)ℓ)²` sites when `ℓ ≤ L`. -/
private lemma moment_cell_card (hG : G.Comparable κm κp ℓ) (hκ : 0 < κm) (hℓ0 : 0 ≤ ℓ)
    (hℓL : ℓ ≤ L) (b : Site L) :
    (min κm 1 * ℓ) ^ 2 ≤ ((cellSet G (G.cell b)).card : ℝ) := by
  have e : cellSet G (G.cell b) = (Finset.univ.filter fun t => G.cx t = G.cx b.1) ×ˢ
      (Finset.univ.filter fun t => G.cy t = G.cy b.2) := by
    ext ⟨u, v⟩
    simp [cellSet, CellGrid.cell, Prod.ext_iff]
  rw [e, Finset.card_product, Nat.cast_mul, sq]
  have h1 := (moment_arc hG.1 hℓ0 hℓL (G.cx b.1)).2.1
  have h2 := (moment_arc hG.2 hℓ0 hℓL (G.cy b.2)).2.1
  have hκ' : 0 ≤ min κm 1 * ℓ := mul_nonneg (le_min hκ.le zero_le_one) hℓ0
  exact mul_le_mul h1 h2 hκ' (Nat.cast_nonneg _)

/-- Every cell is nonempty. -/
private lemma moment_cell_nonempty (hG : G.Comparable κm κp ℓ) (hℓ0 : 0 ≤ ℓ) (hℓL : ℓ ≤ L)
    (I : Fin G.k₁ × Fin G.k₂) : (cellSet G I).Nonempty := by
  obtain ⟨t1, h1⟩ := (moment_arc hG.1 hℓ0 hℓL I.1).2.2
  obtain ⟨t2, h2⟩ := (moment_arc hG.2 hℓ0 hℓL I.2).2.2
  exact ⟨(t1, t2), Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.ext h1 h2⟩⟩

/-- Averaging over cells: if `g ≥ 0` varies by at most the factor `A` inside each cell and each
cell has `c`-mass `≤ C₀²`, then `∑_b c_b g_b ≤ A C₀²/(min(κ₋, 1)ℓ)² ∑_b g_b`. -/
private lemma moment_cell_avg (hG : G.Comparable κm κp ℓ) (hℓL : ℓ ≤ L) (hκ : 0 < κm)
    (hℓ : 0 < ℓ) (c : Site L → ℝ) (hc : ∀ b, 0 ≤ c b) (C₀ : ℝ)
    (hcell : ∀ I, ∑ b ∈ cellSet G I, c b ≤ C₀ ^ 2) (g : Site L → ℝ) (hg : ∀ b, 0 ≤ g b)
    (A : ℝ) (hA0 : 0 ≤ A) (hA : ∀ b b', G.cell b = G.cell b' → g b ≤ A * g b') :
    ∑ b, c b * g b ≤ A * C₀ ^ 2 / (min κm 1 * ℓ) ^ 2 * ∑ b, g b := by
  have hμ : 0 < min κm 1 * ℓ := mul_pos (lt_min hκ one_pos) hℓ
  have hμ2 : 0 < (min κm 1 * ℓ) ^ 2 := pow_pos hμ 2
  have hpt : ∀ b, g b ≤ A / (min κm 1 * ℓ) ^ 2 *
      ∑ b', if G.cell b' = G.cell b then g b' else 0 := by
    intro b
    have hcard := moment_cell_card G hG hκ hℓ.le hℓL b
    have hcpos : 0 < ((cellSet G (G.cell b)).card : ℝ) := lt_of_lt_of_le hμ2 hcard
    have h1 : ((cellSet G (G.cell b)).card : ℝ) * g b ≤
        A * ∑ b', if G.cell b' = G.cell b then g b' else 0 := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      have : ∑ b' ∈ Finset.univ.filter (fun b' => G.cell b' = G.cell b), g b =
          ((cellSet G (G.cell b)).card : ℝ) * g b := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
      rw [← this]
      exact Finset.sum_le_sum fun b' hb' => hA b b' (Finset.mem_filter.1 hb').2.symm
    have hS : 0 ≤ ∑ b', if G.cell b' = G.cell b then g b' else 0 :=
      Finset.sum_nonneg fun b' _ => by split_ifs <;> simp [hg b']
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ2]
    calc g b * (min κm 1 * ℓ) ^ 2 ≤ g b * ((cellSet G (G.cell b)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard (hg b)
      _ ≤ _ := by linarith
  calc ∑ b, c b * g b ≤ ∑ b, c b * (A / (min κm 1 * ℓ) ^ 2 *
        ∑ b', if G.cell b' = G.cell b then g b' else 0) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpt b) (hc b)
    _ = A / (min κm 1 * ℓ) ^ 2 * ∑ b', g b' *
          ∑ b ∈ cellSet G (G.cell b'), c b := by
        simp only [cellSet, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : G.cell b' = G.cell b
        · simp only [h, ite_true]
          ring
        · simp only [h, Ne.symm h, ite_false]
    _ ≤ A / (min κm 1 * ℓ) ^ 2 * ∑ b', g b' * C₀ ^ 2 := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b' _ =>
          mul_le_mul_of_nonneg_left (hcell _) (hg b')) (div_nonneg hA0 hμ2.le)
    _ = A * C₀ ^ 2 / (min κm 1 * ℓ) ^ 2 * ∑ b, g b := by
        rw [← Finset.sum_mul]
        ring

end Cells

/-- The telescoping bound `∑_{k ≤ N} (1 + ks)⁻² ≤ 1 + 1/s − 1/(s(1 + Ns))`. -/
private lemma moment_tele (s : ℝ) (hs : 0 < s) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), 1 / (1 + (k : ℝ) * s) ^ 2 ≤
      1 + 1 / s - 1 / (s * (1 + (N : ℝ) * s)) := by
  suffices h : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), ((1 + (k : ℝ) * s) ^ 2)⁻¹ ≤
      1 + 1 / s - 1 / (s * (1 + (N : ℝ) * s)) by simpa only [one_div] using h N
  intro N
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul,
      add_zero, one_pow, inv_one, mul_one]
    linarith
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < 1 + (N : ℝ) * s := by positivity
    have h2 : 0 < 1 + ((N + 1 : ℕ) : ℝ) * s := by positivity
    have e : 1 / (s * (1 + (N : ℝ) * s)) - 1 / (s * (1 + ((N + 1 : ℕ) : ℝ) * s)) =
        1 / ((1 + (N : ℝ) * s) * (1 + ((N + 1 : ℕ) : ℝ) * s)) := by
      push_cast
      field_simp
      ring
    have hstep : ((1 + ((N + 1 : ℕ) : ℝ) * s) ^ 2)⁻¹ ≤
        1 / ((1 + (N : ℝ) * s) * (1 + ((N + 1 : ℕ) : ℝ) * s)) := by
      rw [inv_eq_one_div, sq]
      refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
      refine mul_le_mul_of_nonneg_right ?_ h2.le
      push_cast
      nlinarith
    linarith

/-- The values of `ZMod.val` are `0, …, L − 1`. -/
private lemma moment_image_val :
    (Finset.univ : Finset (ZMod L)).image ZMod.val = Finset.range L := by
  refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_range.2 (ZMod.val_lt t)
  · rw [Finset.card_image_of_injective _ (ZMod.val_injective L), Finset.card_range,
      Finset.card_univ, ZMod.card]

/-- A sum over `ZMod L` of a function of `val` is a sum over `range L`. -/
private lemma moment_sum_val (f : ℕ → ℝ) :
    ∑ t : ZMod L, f t.val = ∑ k ∈ Finset.range L, f k := by
  rw [← moment_image_val, Finset.sum_image (fun x _ y _ h => ZMod.val_injective L h)]

/-- The one-dimensional lattice sum `∑_t (1 + s·dist(a, t))⁻² ≤ 4/s` for `0 < s ≤ 1`. -/
private lemma moment_lat1 (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (a : ZMod L) :
    ∑ t : ZMod L, 1 / (1 + (cyclicDist a t : ℝ) * s) ^ 2 ≤ 4 / s := by
  simp only [one_div]
  set f : ℕ → ℝ := fun k => ((1 + (k : ℝ) * s) ^ 2)⁻¹ with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  have hpt : ∀ t : ZMod L, ((1 + (cyclicDist a t : ℝ) * s) ^ 2)⁻¹ ≤
      f (a - t).val + f (t - a).val := by
    intro t
    have e : ((1 + (cyclicDist a t : ℝ) * s) ^ 2)⁻¹ = f (cyclicDist a t) := rfl
    rw [e]
    simp only [cyclicDist]
    rcases min_choice ((a - t).val) ((t - a).val) with h | h <;> rw [h]
    · linarith [hf0 (t - a).val]
    · linarith [hf0 (a - t).val]
  have hS : ∑ k ∈ Finset.range L, f k ≤ 1 + 1 / s := by
    obtain ⟨N, hN⟩ : ∃ N, L = N + 1 := ⟨L - 1, (Nat.succ_pred_eq_of_pos
      (Nat.pos_of_ne_zero (NeZero.ne L))).symm⟩
    rw [hN]
    have h1 := moment_tele s hs N
    have h2 : 0 ≤ 1 / (s * (1 + (N : ℝ) * s)) := by positivity
    simp only [hf]
    simp only [one_div] at h1 h2 ⊢
    linarith
  have e1 : ∑ t : ZMod L, f (a - t).val = ∑ k ∈ Finset.range L, f k := by
    rw [← moment_sum_val f]
    exact Fintype.sum_equiv (Equiv.subLeft a) _ _ fun t => rfl
  have e2 : ∑ t : ZMod L, f (t - a).val = ∑ k ∈ Finset.range L, f k := by
    rw [← moment_sum_val f]
    exact Fintype.sum_equiv (Equiv.subRight a) _ _ fun t => rfl
  have h1s : 1 ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
  calc ∑ t : ZMod L, ((1 + (cyclicDist a t : ℝ) * s) ^ 2)⁻¹ ≤
      ∑ t : ZMod L, (f (a - t).val + f (t - a).val) := Finset.sum_le_sum fun t _ => hpt t
    _ = 2 * ∑ k ∈ Finset.range L, f k := by rw [Finset.sum_add_distrib, e1, e2]; ring
    _ ≤ 2 * (1 + 1 / s) := by linarith
    _ ≤ 4 / s := by
        rw [show (4 : ℝ) / s = 2 * (1 / s) + 2 * (1 / s) by ring]
        linarith

/-- The planar lattice sum `∑_b (1 + ρ_ab)⁻⁴ ≤ 16/h` for `0 < h ≤ 1`. -/
private lemma moment_lat2 (d : RespData L) (hh : 0 < d.h) (hh1 : d.h ≤ 1) (a : Site L) :
    ∑ b, 1 / (1 + d.rho a b) ^ 4 ≤ 16 / d.h := by
  simp only [one_div]
  set s := Real.sqrt d.h with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hh
  have hs1 : s ≤ 1 := by rw [hs, Real.sqrt_le_one]; exact hh1
  have hpt : ∀ b : Site L, ((1 + d.rho a b) ^ 4)⁻¹ ≤
      ((1 + (cyclicDist a.1 b.1 : ℝ) * s) ^ 2)⁻¹ * ((1 + (cyclicDist a.2 b.2 : ℝ) * s) ^ 2)⁻¹ := by
    intro b
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have hx : (cyclicDist a.1 b.1 : ℝ) * s ≤ d.rho a b := by
      simp only [RespData.rho, torusDist, Nat.cast_max, ← hs]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs0.le
    have hy : (cyclicDist a.2 b.2 : ℝ) * s ≤ d.rho a b := by
      simp only [RespData.rho, torusDist, Nat.cast_max, ← hs]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hs0.le
    have hx0 : 0 ≤ (cyclicDist a.1 b.1 : ℝ) * s := by positivity
    have hy0 : 0 ≤ (cyclicDist a.2 b.2 : ℝ) * s := by positivity
    calc (1 + (cyclicDist a.1 b.1 : ℝ) * s) ^ 2 * (1 + (cyclicDist a.2 b.2 : ℝ) * s) ^ 2 ≤
        (1 + d.rho a b) ^ 2 * (1 + d.rho a b) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2)
            (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity) (by positivity)
      _ = (1 + d.rho a b) ^ 4 := by ring
  calc ∑ b, ((1 + d.rho a b) ^ 4)⁻¹ ≤ ∑ b : Site L,
      ((1 + (cyclicDist a.1 b.1 : ℝ) * s) ^ 2)⁻¹ * ((1 + (cyclicDist a.2 b.2 : ℝ) * s) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun b _ => hpt b
    _ = (∑ t : ZMod L, ((1 + (cyclicDist a.1 t : ℝ) * s) ^ 2)⁻¹) *
          ∑ t : ZMod L, ((1 + (cyclicDist a.2 t : ℝ) * s) ^ 2)⁻¹ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ ≤ (4 / s) * (4 / s) := by
        have l1 := moment_lat1 s hs0 hs1 a.1
        have l2 := moment_lat1 s hs0 hs1 a.2
        simp only [one_div] at l1 l2
        exact mul_le_mul l1 l2
          (Finset.sum_nonneg fun t _ => by positivity) (by positivity)
    _ = 16 / d.h := by
        rw [← Real.sq_sqrt hh.le, ← hs]
        field_simp
        ring

/-- The cell test bounds the `c`-mass of a cell by `C₀²`. -/
private lemma moment_cellmass (d : RespData L) (G : CellGrid L) (C₀ : ℝ) (hh : 0 < d.h)
    (hcell : ∀ I, Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2) ≤ C₀)
    (I : Fin G.k₁ × Fin G.k₂) : ∑ b ∈ cellSet G I, d.mass b ≤ C₀ ^ 2 := by
  have h1 : ∑ b ∈ cellSet G I, d.mass b ≤ d.h * ∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ hh.le
    rw [← sq_abs (d.y b)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have h2 : d.h * ∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2 =
      (Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hh.le, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  have h3 := hcell I
  have h0 : 0 ≤ Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2) := by positivity
  rw [h2] at h1
  exact h1.trans (pow_le_pow_left₀ h0 h3 2)

section Planar

variable (d : RespData L) (G : CellGrid L) {κm κp : ℝ}

/-- `ℓ = h^{−1/2}` lies in `(0, L]` when `1/h ≤ L²`. -/
private lemma moment_ell (hh : 0 < d.h) (hhL : 1 / d.h ≤ (L : ℝ) ^ 2) :
    0 < ellOf d ∧ ellOf d ≤ L ∧ ellOf d * Real.sqrt d.h = 1 := by
  have hs := Real.sqrt_pos.2 hh
  refine ⟨by unfold ellOf; positivity, ?_, by unfold ellOf; field_simp⟩
  unfold ellOf
  rw [div_le_iff₀ hs]
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h1 : 1 ≤ (L : ℝ) ^ 2 * d.h := by
    rw [div_le_iff₀ hh] at hhL
    linarith
  have h2 : (1 : ℝ) ≤ ((L : ℝ) * Real.sqrt d.h) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hh.le]
    exact h1
  have h0 : 0 ≤ (L : ℝ) * Real.sqrt d.h := by positivity
  by_contra hc
  push Not at hc
  have := pow_lt_one₀ h0 hc two_ne_zero
  linarith

/-- Within a cell, `ρ ≤ κ₊`. -/
private lemma moment_cell_rho (hh : 0 < d.h) (hhL : 1 / d.h ≤ (L : ℝ) ^ 2)
    (hG : G.Comparable κm κp (ellOf d)) (b b' : Site L) (h : G.cell b = G.cell b') :
    d.rho b b' ≤ κp := by
  obtain ⟨hℓ0, hℓL, hℓs⟩ := moment_ell d hh hhL
  have := moment_cell_dist G hG hℓ0.le hℓL b b' h
  simp only [RespData.rho]
  calc (torusDist b b' : ℝ) * Real.sqrt d.h ≤ κp * ellOf d * Real.sqrt d.h :=
        mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    _ = κp := by rw [mul_assoc, hℓs, mul_one]

/-- The planar sum `∑_b c_b(1 + ρ_ab)⁻⁴ ≤ 16(1 + κ₊)⁴C₀²/min(κ₋, 1)²` from the cell test. -/
private lemma moment_planar (hκ : 0 < κm) (hκp : 0 ≤ κp) (hh : 0 < d.h) (hh1 : d.h ≤ 1)
    (hhL : 1 / d.h ≤ (L : ℝ) ^ 2) (hG : G.Comparable κm κp (ellOf d)) (C₀ : ℝ)
    (hcell : ∀ I, ∑ b ∈ cellSet G I, d.mass b ≤ C₀ ^ 2) (a : Site L) :
    ∑ b, d.mass b * (1 / (1 + d.rho a b) ^ 4) ≤ 16 * (1 + κp) ^ 4 * C₀ ^ 2 / min κm 1 ^ 2 := by
  simp only [one_div]
  obtain ⟨hℓ0, hℓL, hℓs⟩ := moment_ell d hh hhL
  have hmass : ∀ b, 0 ≤ d.mass b := fun b => mul_nonneg hh.le (sq_nonneg _)
  have hA : ∀ b b', G.cell b = G.cell b' →
      ((1 + d.rho a b) ^ 4)⁻¹ ≤ (1 + κp) ^ 4 * ((1 + d.rho a b') ^ 4)⁻¹ := by
    intro b b' hbb
    have h1 := moment_rho_tri d a b b'
    have h2 := moment_cell_rho d G hh hhL hG b b' hbb
    have h0 := moment_rho_nonneg d a b
    have h0' := moment_rho_nonneg d a b'
    have h3 : 1 + d.rho a b' ≤ (1 + κp) * (1 + d.rho a b) := by nlinarith
    have h4 : (1 + d.rho a b') ^ 4 ≤ (1 + κp) ^ 4 * (1 + d.rho a b) ^ 4 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) h3 4
    have hp : 0 < (1 + d.rho a b) ^ 4 := by positivity
    have hp' : 0 < (1 + d.rho a b') ^ 4 := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp hp']
    linarith
  have hav := moment_cell_avg G hG hℓL hκ hℓ0 d.mass hmass C₀ hcell
    (fun b => ((1 + d.rho a b) ^ 4)⁻¹) (fun b => by positivity
      ) ((1 + κp) ^ 4) (by positivity) hA
  refine hav.trans ?_
  have hμ : 0 < min κm 1 := lt_min hκ one_pos
  have hl2 := moment_lat2 d hh hh1 a
  simp only [one_div] at hl2
  have hℓ2 : ellOf d ^ 2 * d.h = 1 := by
    rw [← Real.sq_sqrt hh.le, ← mul_pow, hℓs, one_pow]
  calc (1 + κp) ^ 4 * C₀ ^ 2 / (min κm 1 * ellOf d) ^ 2 * ∑ b, ((1 + d.rho a b) ^ 4)⁻¹ ≤
      (1 + κp) ^ 4 * C₀ ^ 2 / (min κm 1 * ellOf d) ^ 2 * (16 / d.h) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = 16 * (1 + κp) ^ 4 * C₀ ^ 2 / min κm 1 ^ 2 := by
        field_simp
        rw [mul_assoc, hℓ2, mul_one]

end Planar

section Planar2

variable (d : RespData L) (G : CellGrid L) {κm κp : ℝ}

/-- The total mass `∑_b c_b ≤ C₀² hL²/min(κ₋, 1)²` (the stopped bound `∑ c ≲ hV_*` of §40.5,
from `ℓ ≤ L`). -/
private lemma moment_total (hκ : 0 < κm) (hh : 0 < d.h) (hhL : 1 / d.h ≤ (L : ℝ) ^ 2)
    (hG : G.Comparable κm κp (ellOf d)) (C₀ : ℝ)
    (hcell : ∀ I, ∑ b ∈ cellSet G I, d.mass b ≤ C₀ ^ 2) :
    ∑ b, d.mass b ≤ C₀ ^ 2 * (d.h * (L : ℝ) ^ 2) / min κm 1 ^ 2 := by
  obtain ⟨hℓ0, hℓL, hℓs⟩ := moment_ell d hh hhL
  have hmass : ∀ b, 0 ≤ d.mass b := fun b => mul_nonneg hh.le (sq_nonneg _)
  have hav := moment_cell_avg G hG hℓL hκ hℓ0 d.mass hmass C₀ hcell (fun _ => 1)
    (fun _ => zero_le_one) 1 zero_le_one (fun b b' _ => by norm_num)
  simp only [mul_one] at hav
  refine hav.trans (le_of_eq ?_)
  have hℓ2 : ellOf d ^ 2 * d.h = 1 := by
    rw [← Real.sq_sqrt hh.le, ← mul_pow, hℓs, one_pow]
  have hμ : 0 < min κm 1 := lt_min hκ one_pos
  have hμℓ : (min κm 1 * ellOf d) ^ 2 = min κm 1 ^ 2 / d.h := by
    rw [mul_pow, eq_div_iff hh.ne', mul_assoc, hℓ2, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, hμℓ]
  push_cast
  field_simp

/-- The cell sum `∑_U (1 + ρ_{yU})⁻⁴ ≤ 16(1 + κ₊)⁴/min(κ₋, 1)²` used in the block summation
after (40.5) [ct:fixednorm]. -/
private lemma moment_cellsum (hκ : 0 < κm) (hκp : 0 ≤ κp) (hh : 0 < d.h) (hh1 : d.h ≤ 1)
    (hhL : 1 / d.h ≤ (L : ℝ) ^ 2) (hG : G.Comparable κm κp (ellOf d)) (y : Site L) :
    ∑ U, 1 / (1 + rhoSet d (cellSet G U) y) ^ 4 ≤ 16 * (1 + κp) ^ 4 / min κm 1 ^ 2 := by
  simp only [one_div]
  have hl2 := moment_lat2 d hh hh1 y
  simp only [one_div] at hl2
  obtain ⟨hℓ0, hℓL, hℓs⟩ := moment_ell d hh hhL
  set F : Fin G.k₁ × Fin G.k₂ → ℝ := fun U => ((1 + rhoSet d (cellSet G U) y) ^ 4)⁻¹ with hFdef
  have hcard : ∀ U, 0 < ((cellSet G U).card : ℝ) := fun U => by
    exact_mod_cast (moment_cell_nonempty G hG hℓ0.le hℓL U).card_pos
  have e : ∑ U, F U = ∑ b, F (G.cell b) / ((cellSet G (G.cell b)).card : ℝ) := by
    rw [← Finset.sum_fiberwise Finset.univ G.cell
      (fun b => F (G.cell b) / ((cellSet G (G.cell b)).card : ℝ))]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F U / ((cellSet G U).card : ℝ))
      (fun b hb => by rw [(Finset.mem_filter.1 hb).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    change F U = ((cellSet G U).card : ℝ) * (F U / ((cellSet G U).card : ℝ))
    have := (hcard U).ne'
    field_simp
  have hrs : ∀ U, 0 ≤ rhoSet d (cellSet G U) y := fun U => by
    have hne := moment_cell_nonempty G hG hℓ0.le hℓL U
    obtain ⟨b', -, heq⟩ := Finset.exists_mem_eq_inf' hne (d.rho y)
    simp only [rhoSet, hne, ↓reduceDIte, heq]
    exact moment_rho_nonneg d y b'
  have hF : ∀ b, F (G.cell b) ≤ (1 + κp) ^ 4 * ((1 + d.rho y b) ^ 4)⁻¹ := by
    intro b
    have hne := moment_cell_nonempty G hG hℓ0.le hℓL (G.cell b)
    obtain ⟨b', hb', heq⟩ := Finset.exists_mem_eq_inf' hne (d.rho y)
    have hr : rhoSet d (cellSet G (G.cell b)) y = d.rho y b' := by
      simp only [rhoSet, hne, ↓reduceDIte, heq]
    have hcb : G.cell b' = G.cell b := (Finset.mem_filter.1 hb').2
    have h1 := moment_rho_tri d y b' b
    have h2 := moment_cell_rho d G hh hhL hG b' b hcb
    have h0 := moment_rho_nonneg d y b'
    have h3 : 1 + d.rho y b ≤ (1 + κp) * (1 + d.rho y b') := by nlinarith
    have h4 : (1 + d.rho y b) ^ 4 ≤ (1 + κp) ^ 4 * (1 + d.rho y b') ^ 4 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [moment_rho_nonneg d y b]) h3 4
    have hp : 0 < (1 + d.rho y b') ^ 4 := by positivity
    have hp' : 0 < (1 + d.rho y b) ^ 4 := pow_pos (by linarith [moment_rho_nonneg d y b]) 4
    simp only [hFdef, hr]
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp hp']
    linarith
  have hμ : 0 < min κm 1 := lt_min hκ one_pos
  have hℓ2 : ellOf d ^ 2 * d.h = 1 := by
    rw [← Real.sq_sqrt hh.le, ← mul_pow, hℓs, one_pow]
  have hb : ∀ b, F (G.cell b) / ((cellSet G (G.cell b)).card : ℝ) ≤
      (1 + κp) ^ 4 * ((1 + d.rho y b) ^ 4)⁻¹ / (min κm 1 * ellOf d) ^ 2 := by
    intro b
    refine div_le_div₀ (by positivity) (hF b) (pow_pos (mul_pos hμ hℓ0) 2)
      (moment_cell_card G hG hκ hℓ0.le hℓL b)
  rw [e]
  calc ∑ b, F (G.cell b) / ((cellSet G (G.cell b)).card : ℝ) ≤
      ∑ b, (1 + κp) ^ 4 * ((1 + d.rho y b) ^ 4)⁻¹ / (min κm 1 * ellOf d) ^ 2 :=
        Finset.sum_le_sum fun b _ => hb b
    _ = (1 + κp) ^ 4 / (min κm 1 * ellOf d) ^ 2 * ∑ b, ((1 + d.rho y b) ^ 4)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ ≤ (1 + κp) ^ 4 / (min κm 1 * ellOf d) ^ 2 * (16 / d.h) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = 16 * (1 + κp) ^ 4 / min κm 1 ^ 2 := by
        have hμℓ : (min κm 1 * ellOf d) ^ 2 = min κm 1 ^ 2 / d.h := by
          rw [mul_pow, eq_div_iff hh.ne', mul_assoc, hℓ2, mul_one]
        rw [hμℓ]
        field_simp

end Planar2

/-- `(1 + ρ)^N ≤ 2^N(1 + ρ^N)` for `ρ ≥ 0`. -/
private lemma moment_pow_split (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    (1 + r) ^ N ≤ 2 ^ N * (1 + r ^ N) := by
  rcases le_total r 1 with h | h
  · calc (1 + r) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ ≤ 2 ^ N * (1 + r ^ N) := by
          have : 0 ≤ r ^ N := pow_nonneg hr N
          nlinarith [pow_pos (two_pos (α := ℝ)) N]
  · calc (1 + r) ^ N ≤ (2 * r) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = 2 ^ N * r ^ N := mul_pow 2 r N
      _ ≤ 2 ^ N * (1 + r ^ N) := by nlinarith [pow_pos (two_pos (α := ℝ)) N]

/-- `t^{1/4} = √√t` for `t ≥ 0`. -/
private lemma moment_rp14 (t : ℝ) (ht : 0 ≤ t) : t ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt t) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
  norm_num

/-- The `L⁴` weighted norm `‖x‖_{4,c} = (∑ c⁻¹|x|⁴)^{1/4}`. -/
private lemma moment_wNorm4 (c : Site L → ℝ) (hc : ∀ x, 0 < c x) (x : Site L → ℂ) :
    wNorm 4 c x = Real.sqrt (Real.sqrt (∑ a, (c a)⁻¹ * ‖x a‖ ^ 4)) := by
  unfold wNorm
  rw [← moment_rp14 _ (Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.2 (hc a).le)
    (pow_nonneg (norm_nonneg _) 4))]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `ρ_{xB} ≥ 0`. -/
private lemma moment_rhoSet_nonneg (d : RespData L) (B : Finset (Site L)) (x : Site L) :
    0 ≤ rhoSet d B x := by
  unfold rhoSet
  split_ifs with h
  · exact Finset.le_inf' h _ fun b _ => moment_rho_nonneg d x b
  · exact le_rfl


section L4

variable (d : RespData L) (G : CellGrid L)

/-- The cells partition the sites: `∑_U 1_U x = x`. -/
private lemma moment_restrict_sum (x : Site L → ℂ) :
    ∑ U, restrictTo (cellSet G U) x = x := by
  funext b
  rw [Finset.sum_apply]
  simp only [restrictTo, cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_ite_eq]
  simp
end L4

section Moments

variable (d : RespData L)

/-- The weighted fourth-row bound `∑_b (1 + ρ_ab)^{4n}|Q_ab|² ≤ 2^{4n}(J₀ + J_{2n})hy_a²`. -/
private lemma moment_mom2 (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (n : ℕ)
    (a : Site L) :
    ∑ b, (1 + d.rho a b) ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2 ≤
      2 ^ (4 * n) * (d.J 0 + d.J (2 * n)) * (d.h * d.y a ^ 2) := by
  have h0 := moment_J_row d hm hβ hy 0 a
  have h1 := moment_J_row d hm hβ hy (2 * n) a
  simp only [mul_zero, pow_zero, one_mul] at h0
  rw [show 2 * (2 * n) = 4 * n by ring] at h1
  calc ∑ b, (1 + d.rho a b) ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2 ≤
      ∑ b, 2 ^ (4 * n) * (‖analyticQ d.G d.β a b‖ ^ 2 +
        d.rho a b ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2) := by
        refine Finset.sum_le_sum fun b _ => ?_
        have := moment_pow_split (d.rho a b) (moment_rho_nonneg d a b) (4 * n)
        nlinarith [sq_nonneg ‖analyticQ d.G d.β a b‖]
    _ = 2 ^ (4 * n) * ((∑ b, ‖analyticQ d.G d.β a b‖ ^ 2) +
        ∑ b, d.rho a b ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 ^ (4 * n) * (d.J 0 * (d.h * d.y a ^ 2) + d.J (2 * n) * (d.h * d.y a ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by positivity)
    _ = 2 ^ (4 * n) * (d.J 0 + d.J (2 * n)) * (d.h * d.y a ^ 2) := by ring

/-- The first moment of the sub-Markov walk `∑_b |Q_ab|y_b(1 + ρ_ab)^p ≤ y_a√(K_m K_P)` for
`2p + 4 ≤ 4n`, from the fourth-row bound and the planar sum (Cauchy–Schwarz in §40.5). -/
private lemma moment_mom1 (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (n p : ℕ)
    (hp : 2 * p + 4 ≤ 4 * n) {Km KP : ℝ} (hKm0 : 0 ≤ Km)
    (hKm : ∀ a, ∑ b, (1 + d.rho a b) ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2 ≤
      Km * (d.h * d.y a ^ 2))
    (hKP : ∀ a, ∑ b, d.mass b * (1 / (1 + d.rho a b) ^ 4) ≤ KP) (a : Site L) :
    ∑ b, ‖analyticQ d.G d.β a b‖ * d.y b * (1 + d.rho a b) ^ p ≤
      d.y a * Real.sqrt (Km * KP) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hr1 : ∀ b, 1 ≤ 1 + d.rho a b := fun b => by linarith [moment_rho_nonneg d a b]
  have e : ∀ b, ‖analyticQ d.G d.β a b‖ * d.y b * (1 + d.rho a b) ^ p =
      (‖analyticQ d.G d.β a b‖ * (1 + d.rho a b) ^ (p + 2)) *
        (d.y b * ((1 + d.rho a b) ^ 2)⁻¹) := by
    intro b
    have : 1 + d.rho a b ≠ 0 := by linarith [hr1 b]
    rw [pow_add]
    field_simp
  rw [Finset.sum_congr rfl fun b _ => e b]
  refine (moment_cs _ _).trans ?_
  have hA : ∑ b, (‖analyticQ d.G d.β a b‖ * (1 + d.rho a b) ^ (p + 2)) ^ 2 ≤
      Km * (d.h * d.y a ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun b _ => ?_) (hKm a)
    rw [mul_pow, ← pow_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hr1 b) (by omega)) (sq_nonneg _)
  have hB : ∑ b, (d.y b * ((1 + d.rho a b) ^ 2)⁻¹) ^ 2 ≤ KP / d.h := by
    rw [le_div_iff₀ hh, Finset.sum_mul]
    have hKP' : ∑ b, d.mass b * ((1 + d.rho a b) ^ 4)⁻¹ ≤ KP := by
      simpa only [one_div] using hKP a
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) hKP'
    simp only [RespData.mass]
    rw [mul_pow, inv_pow, ← pow_mul]
    ring
  have hya := hy a
  calc Real.sqrt (∑ b, (‖analyticQ d.G d.β a b‖ * (1 + d.rho a b) ^ (p + 2)) ^ 2) *
      Real.sqrt (∑ b, (d.y b * ((1 + d.rho a b) ^ 2)⁻¹) ^ 2) ≤
      Real.sqrt (Km * (d.h * d.y a ^ 2)) * Real.sqrt (KP / d.h) :=
        mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = d.y a * Real.sqrt (Km * KP) := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ Km * (d.h * d.y a ^ 2))]
        rw [show Km * (d.h * d.y a ^ 2) * (KP / d.h) = d.y a ^ 2 * (Km * KP) by field_simp]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hya.le]

end Moments

/-! ### The generator on sums, real-linear images and products -/

section GenCalc

/-- The `Z`-slice of a `C²` function of the state is `C²`. -/
private lemma moment_sliceZ {F : (Site L → ℝ) × ℝ → ℂ} {p : (Site L → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- The `s`-slice of a `C²` function of the state is differentiable. -/
private lemma moment_sliceS {F : (Site L → ℝ) × ℝ → ℂ} {p : (Site L → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

/-- The noise coefficients and the generator are additive on `C²` functions. -/
private lemma moment_gen_add {γ : ℝ} {F H : (Site L → ℝ) × ℝ → ℂ} {p : (Site L → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hH : ContDiffAt ℝ 2 H p) :
    (∀ j, noiseCoef γ (fun q => F q + H q) p j = noiseCoef γ F p j + noiseCoef γ H p j) ∧
      gen γ (fun q => F q + H q) p = gen γ F p + gen γ H p := by
  have hFZ := moment_sliceZ hF
  have hHZ := moment_sliceZ hH
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [show (fun Z => F (Z, p.2) + H (Z, p.2)) = (fun Z => F (Z, p.2)) + fun Z => H (Z, p.2)
      from rfl, fderiv_add (hFZ.differentiableAt (by norm_num))
      (hHZ.differentiableAt (by norm_num))]
    simp only [add_apply]
    ring
  · simp only [gen]
    rw [show (fun s => F (p.1, s) + H (p.1, s)) = (fun s => F (p.1, s)) + fun s => H (p.1, s)
      from rfl, deriv_add (moment_sliceS hF) (moment_sliceS hH),
      show (fun Z => F (Z, p.2) + H (Z, p.2)) = (fun Z => F (Z, p.2)) + fun Z => H (Z, p.2)
      from rfl, iteratedFDeriv_add_apply hFZ hHZ]
    simp only [add_apply, Finset.sum_add_distrib]
    ring

/-- The noise coefficients and the generator commute with a real-linear map `ℓ : ℂ → ℂ`. -/
private lemma moment_gen_clm {γ : ℝ} (ℓ : ℂ →L[ℝ] ℂ) {F : (Site L → ℝ) × ℝ → ℂ}
    {p : (Site L → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun q => ℓ (F q)) p j = ℓ (noiseCoef γ F p j)) ∧
      gen γ (fun q => ℓ (F q)) p = ℓ (gen γ F p) := by
  have hFZ := moment_sliceZ hF
  have hsm : ∀ (r : ℝ) (z : ℂ), (r : ℂ) * ℓ z = ℓ ((r : ℂ) * z) := by
    intro r z
    rw [← Complex.real_smul, ← Complex.real_smul, ℓ.map_smul]
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    have h := (ℓ.hasFDerivAt.comp p.1 (hFZ.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [show (fun Z => ℓ (F (Z, p.2))) = ℓ ∘ fun Z => F (Z, p.2) from rfl, h]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [hsm]
  · simp only [gen]
    have hd := (ℓ.hasFDerivAt.comp_hasDerivAt p.2 (moment_sliceS hF).hasDerivAt).deriv
    rw [show (fun s => ℓ (F (p.1, s))) = ℓ ∘ fun s => F (p.1, s) from rfl, hd,
      show (fun Z => ℓ (F (Z, p.2))) = ℓ ∘ fun Z => F (Z, p.2) from rfl,
      ℓ.iteratedFDeriv_comp_left hFZ le_rfl]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
    rw [← map_sum, hsm, ← map_add]

/-- The noise coefficients and the generator of a finite sum of `C²` functions. -/
private lemma moment_gen_sum {γ : ℝ} {ι : Type*} (s : Finset ι)
    {F : ι → (Site L → ℝ) × ℝ → ℂ} {p : (Site L → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) :
    (∀ j, noiseCoef γ (fun q => ∑ i ∈ s, F i q) p j = ∑ i ∈ s, noiseCoef γ (F i) p j) ∧
      gen γ (fun q => ∑ i ∈ s, F i q) p = ∑ i ∈ s, gen γ (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun j => ?_, ?_⟩
    · simp [noiseCoef]
    · simp only [gen, deriv_const', iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
      simp
  | insert i s hi ih =>
    have hs : ContDiffAt ℝ 2 (fun q => ∑ i ∈ s, F i q) p :=
      ContDiffAt.sum fun i _ => hF i
    have h := moment_gen_add (γ := γ) (hF i) hs
    simp only [Finset.sum_insert hi]
    exact ⟨fun j => (h.1 j).trans (by rw [ih.1 j]), h.2.trans (by rw [ih.2])⟩

/-- A function of `s` alone: its noise coefficients vanish and its generator is `∂_s`. -/
private lemma moment_gen_time {γ : ℝ} (φ : ℝ → ℂ) (φ' : ℝ) (p : (Site L → ℝ) × ℝ)
    (hφ : HasDerivAt φ (φ' : ℂ) p.2) :
    (∀ j, noiseCoef γ (fun q => φ q.2) p j = 0) ∧ gen γ (fun q => φ q.2) p = φ' := by
  refine ⟨fun j => ?_, ?_⟩
  · simp [noiseCoef]
  · simp only [gen, hφ.deriv, iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
    simp

end GenCalc

/-! ### The generator of `J` -/

section GenJ

variable (Y E δ γ : ℝ) (v₀ a : Site L → ℝ)

/-- `|𝒯_{bx}|² = Y(a_b + δ)|G_bx|²βy_x` on the block `ℬ × 𝒜`. -/
private lemma moment_T_sq (d : RespData L) (hY : 0 < Y) (hδ : 0 < δ) (ha : ∀ x, 0 ≤ a x)
    (hβ : 0 ≤ d.β) (hy : ∀ x, 0 ≤ d.y x) (b x : Site L) :
    ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 =
      Y * (a b + δ) * ‖d.G b x‖ ^ 2 * (d.β * d.y x) := by
  simp only [ctTwo, twoW, of_apply, Sum.elim_inr, Sum.elim_inl, twoSite, id, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [Real.sq_sqrt (mul_nonneg hY.le (by linarith [ha b])), Real.sq_sqrt (mul_nonneg hβ (hy x))]

/-- `J` at the regularized state:
`J = ∑_{b,x} dist(b, x)^k γ^k Y(a_b + δ) L⁻² e^{−ks/2} Im G_xx |G_bx|²`. -/
private lemma moment_J_eq (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x) (k : ℕ)
    (Z : Site L → ℝ) (s : ℝ) :
    ctJ k (ctSt Y E δ γ v₀ a s Z) (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z)) =
      ∑ b, ∑ x, ((torusDist b x : ℝ) ^ k * γ ^ k * (Y * (a b + δ)) / (L : ℝ) ^ 2) *
        (Real.exp (k * (-s / 2)) * (((ctSt Y E δ γ v₀ a s Z).G x x).im *
          ‖(ctSt Y E δ γ v₀ a s Z).G b x‖ ^ 2)) := by
  obtain ⟨-, -, hy, -, hGν, -⟩ := regResponse_facts Y E δ γ v₀ a hY hδ hγ ha (Z, s)
  set d := ctSt Y E δ γ v₀ a s Z with hd
  change ∀ x, 0 < d.y x at hy
  change ∀ i, d.G i i = d.ν i at hGν
  have hβ : d.β = γ * Real.exp (-s) := rfl
  have hm : d.m = 1 / γ := rfl
  have hβ0 : 0 < d.β := by rw [hβ]; positivity
  have hsh : Real.sqrt d.h = γ * Real.exp (-s / 2) := by
    rw [RespData.h, hβ, hm]
    have e : γ * Real.exp (-s) / (1 / γ) = (γ * Real.exp (-s / 2)) ^ 2 := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      field_simp
      ring_nf
    rw [e, Real.sqrt_sq (by positivity)]
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  unfold ctJ
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [moment_T_sq Y δ a d hY hδ ha hβ0.le (fun x => (hy x).le), RespData.rho, hsh, mul_pow,
    mul_pow, ← Real.exp_natCast_mul, hGν x]
  simp only [RespData.y]
  field_simp

/-- The noise coefficients and the generator of an entry of `G`: `γ` times those of `𝔪G` in
(40.9) [ct:response]. -/
private lemma moment_gen_G (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x)
    (Z : Site L → ℝ) (s : ℝ) (b x : Site L) :
    ContDiffAt ℝ 2 (fun q : (Site L → ℝ) × ℝ => (ctSt Y E δ γ v₀ a q.2 q.1).G b x) (Z, s) ∧
    (∀ j, noiseCoef γ (fun q => (ctSt Y E δ γ v₀ a q.2 q.1).G b x) (Z, s) j =
      (γ : ℂ) * noiseG (ctSt Y E δ γ v₀ a s Z) j b x) ∧
    gen γ (fun q => (ctSt Y E δ γ v₀ a q.2 q.1).G b x) (Z, s) =
      (γ : ℂ) * driftG (ctSt Y E δ γ v₀ a s Z) b x := by
  have hG := regResponse_G_smooth Y E δ γ v₀ a hY hδ hγ ha (Z, s) b x
  have hmG : ContDiffAt ℝ 2 (fun q : (Site L → ℝ) × ℝ =>
      ((ctSt Y E δ γ v₀ a q.2 q.1).m : ℂ) * (ctSt Y E δ γ v₀ a q.2 q.1).G b x) (Z, s) :=
    (contDiffAt_const (c := (((1 / γ : ℝ)) : ℂ))).mul hG
  have hfun : (fun q : (Site L → ℝ) × ℝ => (ctSt Y E δ γ v₀ a q.2 q.1).G b x) =
      fun q => ContinuousLinearMap.mul ℝ ℂ (γ : ℂ)
        (((ctSt Y E δ γ v₀ a q.2 q.1).m : ℂ) * (ctSt Y E δ γ v₀ a q.2 q.1).G b x) := by
    funext q
    simp only [ContinuousLinearMap.mul_apply']
    change _ = (γ : ℂ) * (((1 / γ : ℝ) : ℂ) * _)
    have : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ.ne'
    push_cast
    field_simp
  obtain ⟨hn, hg⟩ := ct_response Y E δ γ v₀ a hY hδ hγ ha Z s b x
  obtain ⟨hcn, hcg⟩ := moment_gen_clm (γ := γ) (ContinuousLinearMap.mul ℝ ℂ (γ : ℂ)) hmG
  refine ⟨hG, fun j => ?_, ?_⟩
  · rw [hfun, hcn j, hn j]
    simp
  · rw [hfun, hcg, hg]
    simp

/-- `w·conj g + g·conj w = 2 Re(conj g · w)`. -/
private lemma moment_add_conj (g w : ℂ) :
    w * starRingEnd ℂ g + g * starRingEnd ℂ w = ((2 * (starRingEnd ℂ g * w).re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- `w·conj w = |w|²`. -/
private lemma moment_mul_conj (w : ℂ) : w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The generator of `J` at the regularized state, by the product rule and (40.9)
[ct:response]: with `D = γ·(drift of 𝔪G)`, `N_j = γ·(noise of 𝔪G)` and `y_x = Im G_xx`,
`𝔇J = ∑_{b,x} dist^k γ^k Y(a_b + δ) L⁻² e^{−ks/2} [−(k/2) y_x|G_bx|² + Im D_xx |G_bx|²
+ y_x(2 Re(Ḡ_bx D_bx) + ∑_j |N_j,bx|²) + ∑_j Im N_j,xx · 2 Re(Ḡ_bx N_j,bx)]`. -/
private lemma moment_gen_J (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x) (k : ℕ)
    (Z : Site L → ℝ) (s : ℝ) :
    ctGen Y E δ γ v₀ a (fun d => ctJ k d (ctTwo Y δ a d)) Z s =
      ∑ b, ∑ x, ((torusDist b x : ℝ) ^ k * γ ^ k * (Y * (a b + δ)) / (L : ℝ) ^ 2) *
        (Real.exp (k * (-s / 2)) *
          (-(k / 2) * ((ctSt Y E δ γ v₀ a s Z).G x x).im * ‖(ctSt Y E δ γ v₀ a s Z).G b x‖ ^ 2 +
            ((γ : ℂ) * driftG (ctSt Y E δ γ v₀ a s Z) x x).im *
              ‖(ctSt Y E δ γ v₀ a s Z).G b x‖ ^ 2 +
            ((ctSt Y E δ γ v₀ a s Z).G x x).im *
              (2 * (starRingEnd ℂ ((ctSt Y E δ γ v₀ a s Z).G b x) *
                ((γ : ℂ) * driftG (ctSt Y E δ γ v₀ a s Z) b x)).re +
                ∑ j, ‖(γ : ℂ) * noiseG (ctSt Y E δ γ v₀ a s Z) j b x‖ ^ 2) +
            ∑ j, ((γ : ℂ) * noiseG (ctSt Y E δ γ v₀ a s Z) j x x).im *
              (2 * (starRingEnd ℂ ((ctSt Y E δ γ v₀ a s Z).G b x) *
                ((γ : ℂ) * noiseG (ctSt Y E δ γ v₀ a s Z) j b x)).re))) := by
  set p : (Site L → ℝ) × ℝ := (Z, s) with hp
  set gf : Site L → Site L → (Site L → ℝ) × ℝ → ℂ :=
    fun b x q => (ctSt Y E δ γ v₀ a q.2 q.1).G b x with hgf
  set ef : (Site L → ℝ) × ℝ → ℂ := fun q => ((Real.exp (k * (-q.2 / 2)) : ℝ) : ℂ) with hef
  set κ : Site L → Site L → ℝ :=
    fun b x => (torusDist b x : ℝ) ^ k * γ ^ k * (Y * (a b + δ)) / (L : ℝ) ^ 2 with hκ
  set ℓc : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ) with hℓc
  set ℓi : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM with hℓi
  set T : Site L → Site L → (Site L → ℝ) × ℝ → ℂ := fun b x q =>
    ContinuousLinearMap.mul ℝ ℂ (κ b x : ℂ)
      (ef q * (ℓi (gf x x q) * (gf b x q * ℓc (gf b x q)))) with hT
  have hFeq : (fun q : (Site L → ℝ) × ℝ =>
      ((ctJ k (ctSt Y E δ γ v₀ a q.2 q.1) (ctTwo Y δ a (ctSt Y E δ γ v₀ a q.2 q.1)) : ℝ) : ℂ)) =
      fun q => ∑ b, ∑ x, T b x q := by
    funext q
    rw [moment_J_eq Y E δ γ v₀ a hY hδ hγ ha k q.1 q.2]
    push_cast
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [hT, hκ, hef, hgf, hℓc, hℓi, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.imCLM_apply,
      Complex.ofRealCLM_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      moment_mul_conj]
    push_cast
    ring
  -- the pieces
  have hG := fun b x => moment_gen_G Y E δ γ v₀ a hY hδ hγ ha Z s b x
  have hgC : ∀ b x, ContDiffAt ℝ 2 (gf b x) p := fun b x => (hG b x).1
  have hcC : ∀ b x, ContDiffAt ℝ 2 (fun q => ℓc (gf b x q)) p := fun b x =>
    ℓc.contDiff.contDiffAt.comp p (hgC b x)
  have hyC : ∀ x, ContDiffAt ℝ 2 (fun q => ℓi (gf x x q)) p := fun x =>
    ℓi.contDiff.contDiffAt.comp p (hgC x x)
  have heD : HasDerivAt (fun t : ℝ => ((Real.exp (k * (-t / 2)) : ℝ) : ℂ))
      ((-(k / 2) * Real.exp (k * (-s / 2)) : ℝ) : ℂ) s := by
    have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * (-t / 2)) (k * (-1 / 2)) s := by
      have := ((hasDerivAt_id s).neg.div_const 2).const_mul (k : ℝ)
      simpa using this
    have h2 := (h1.exp).ofReal_comp
    convert h2 using 1
    push_cast
    ring
  have heC : ContDiffAt ℝ 2 ef p := by
    have h : ContDiff ℝ 2 fun q : (Site L → ℝ) × ℝ => Real.exp (k * (-q.2 / 2)) := by
      fun_prop
    exact (Complex.ofRealCLM.contDiff.comp h).contDiffAt
  have hp1C : ∀ b x, ContDiffAt ℝ 2 (fun q => gf b x q * ℓc (gf b x q)) p := fun b x =>
    (hgC b x).mul (hcC b x)
  have hp2C : ∀ b x, ContDiffAt ℝ 2
      (fun q => ℓi (gf x x q) * (gf b x q * ℓc (gf b x q))) p := fun b x =>
    (hyC x).mul (hp1C b x)
  have hp3C : ∀ b x, ContDiffAt ℝ 2
      (fun q => ef q * (ℓi (gf x x q) * (gf b x q * ℓc (gf b x q)))) p := fun b x =>
    heC.mul (hp2C b x)
  have hTC : ∀ b x, ContDiffAt ℝ 2 (T b x) p := fun b x =>
    (ContinuousLinearMap.mul ℝ ℂ (κ b x : ℂ)).contDiff.contDiffAt.comp p (hp3C b x)
  -- the generator of one term
  have hterm : ∀ b x, gen γ (T b x) p = ((κ b x *
      (Real.exp (k * (-s / 2)) *
          (-(k / 2) * ((ctSt Y E δ γ v₀ a s Z).G x x).im * ‖(ctSt Y E δ γ v₀ a s Z).G b x‖ ^ 2 +
            ((γ : ℂ) * driftG (ctSt Y E δ γ v₀ a s Z) x x).im *
              ‖(ctSt Y E δ γ v₀ a s Z).G b x‖ ^ 2 +
            ((ctSt Y E δ γ v₀ a s Z).G x x).im *
              (2 * (starRingEnd ℂ ((ctSt Y E δ γ v₀ a s Z).G b x) *
                ((γ : ℂ) * driftG (ctSt Y E δ γ v₀ a s Z) b x)).re +
                ∑ j, ‖(γ : ℂ) * noiseG (ctSt Y E δ γ v₀ a s Z) j b x‖ ^ 2) +
            ∑ j, ((γ : ℂ) * noiseG (ctSt Y E δ γ v₀ a s Z) j x x).im *
              (2 * (starRingEnd ℂ ((ctSt Y E δ γ v₀ a s Z).G b x) *
                ((γ : ℂ) * noiseG (ctSt Y E δ γ v₀ a s Z) j b x)).re))) : ℝ) : ℂ) := by
    intro b x
    obtain ⟨-, hgn, hgg⟩ := hG b x
    obtain ⟨-, hgnx, hggx⟩ := hG x x
    obtain ⟨hcn, hcg⟩ := moment_gen_clm (γ := γ) ℓc (hgC b x)
    obtain ⟨hyn, hyg⟩ := moment_gen_clm (γ := γ) ℓi (hgC x x)
    obtain ⟨hen, heg⟩ := moment_gen_time (γ := γ) (fun t : ℝ => ((Real.exp (k * (-t / 2)) : ℝ) : ℂ))
      _ p heD
    obtain ⟨h1n, h1g⟩ := gen_prod_rule hγ (hgC b x) (hcC b x)
    obtain ⟨-, h2g⟩ := gen_prod_rule hγ (hyC x) (hp1C b x)
    obtain ⟨-, h3g⟩ := gen_prod_rule hγ heC (hp2C b x)
    obtain ⟨-, h4g⟩ := moment_gen_clm (γ := γ) (ContinuousLinearMap.mul ℝ ℂ (κ b x : ℂ))
      (hp3C b x)
    rw [hT]
    rw [h4g, h3g, h2g, h1g]
    simp only [show ef = fun q => ((Real.exp (k * (-q.2 / 2)) : ℝ) : ℂ) from rfl] at hen heg ⊢
    rw [heg]
    simp only [hen, zero_mul, Finset.sum_const_zero, add_zero, hyg, hcg, hyn, hcn,
      h1n]
    simp only [hgf, hℓc, hℓi, ContinuousLinearMap.mul_apply', ContinuousLinearMap.coe_comp,
      Function.comp_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, hp]
    simp only [hgg, hggx, hgn, hgnx]
    rw [moment_add_conj, moment_mul_conj]
    simp only [moment_mul_conj, moment_add_conj]
    push_cast
    ring
  -- assemble
  have hsum_in : ∀ b, ContDiffAt ℝ 2 (fun q => ∑ x, T b x q) p := fun b =>
    ContDiffAt.sum fun x _ => hTC b x
  unfold ctGen
  change (gen γ (fun q : (Site L → ℝ) × ℝ =>
      ((ctJ k (ctSt Y E δ γ v₀ a q.2 q.1) (ctTwo Y δ a (ctSt Y E δ γ v₀ a q.2 q.1)) : ℝ) : ℂ))
      p).re = _
  rw [hFeq, (moment_gen_sum (γ := γ) Finset.univ hsum_in).2]
  simp only [fun b => (moment_gen_sum (γ := γ) Finset.univ (fun x => hTC b x)).2, hterm]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_re]

end GenJ

/-! ### The drift and the noise of `G` in the variables of §40.5 -/

section Alg

variable (d : RespData L)

/-- `γ·(drift of 𝔪G) = G R 𝒱 R G` entrywise, `R = diag(√(βy))`, when `γ𝔪 = 1`. -/
private lemma moment_drift_eq {γ : ℝ} (hm : 0 < d.m) (hγm : γ * d.m = 1) (hβ : 0 ≤ d.β)
    (_hy : ∀ a, 0 ≤ d.y a) (b x : Site L) :
    (γ : ℂ) * driftG d b x = ∑ a, ∑ c, d.G b a * ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) *
      d.Vc a c * ((Real.sqrt (d.β * d.y c) : ℝ) : ℂ) * d.G c x := by
  have hh : d.β = d.m * d.h := by rw [RespData.h]; field_simp
  have hh0 : 0 ≤ d.h := div_nonneg hβ hm.le
  have hs : ∀ a, ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) =
      ((Real.sqrt d.m : ℝ) : ℂ) * ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) := by
    intro a
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul hm.le, hh, mul_assoc]
  have hsm : ((Real.sqrt d.m : ℝ) : ℂ) * ((Real.sqrt d.m : ℝ) : ℂ) = (d.m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm.le]
  have hγc : (γ : ℂ) * (d.m : ℂ) = 1 := by rw [← Complex.ofReal_mul, hγm, Complex.ofReal_one]
  simp only [driftG, gPr, rootR, Matrix.mul_apply, diagonal_apply, Matrix.smul_apply,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [hs a, hs c]
  linear_combination (d.m * d.G b a * ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) * d.Vc a c *
    ((Real.sqrt (d.h * d.y c) : ℝ) : ℂ) * d.G c x) * hγc -
    (d.G b a * ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) * d.Vc a c *
    ((Real.sqrt (d.h * d.y c) : ℝ) : ℂ) * d.G c x) * hsm

/-- `γ·(noise of 𝔪G)_j = −G R[ξ(j)]R G` entrywise, when `γ𝔪 = 1`. -/
private lemma moment_noise_eq {γ : ℝ} (hm : 0 < d.m) (hγm : γ * d.m = 1) (_hβ : 0 ≤ d.β)
    (_hy : ∀ a, 0 ≤ d.y a) (j b x : Site L) :
    (γ : ℂ) * noiseG d j b x = -∑ a, d.G b a * ((d.β * d.y a : ℝ) : ℂ) * d.ξ j a * d.G a x := by
  have hh : d.β = d.m * d.h := by rw [RespData.h]; field_simp
  have hγc : (γ : ℂ) * (d.m : ℂ) = 1 := by rw [← Complex.ofReal_mul, hγm, Complex.ofReal_one]
  simp only [noiseG, gPr, Matrix.neg_apply, Matrix.mul_apply, diagonal_apply,
    Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, mul_neg]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hh]
  push_cast
  linear_combination (d.m * d.G b a * (d.h * d.y a) * d.ξ j a * d.G a x) * hγc

/-- The diagonal of the drift: `(G R 𝒱 R G)_xx = y_x v_x`, from `v = 𝒬v + g` and
`(CBC)_xx = 𝔪c_x g_x` of (5.12). -/
private lemma moment_drift_diag (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G a b = d.G b a) (hu : IsUnit (1 - d.Qd).det) (x : Site L) :
    ∑ a, ∑ c, d.G x a * ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * d.Vc a c *
      ((Real.sqrt (d.β * d.y c) : ℝ) : ℂ) * d.G c x = (d.y x : ℂ) * d.v x := by
  have hyx := hy x
  have hR : ∀ a, ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) =
      ((d.β * d.y a : ℝ) : ℂ) := fun a => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hβ.le (hy a).le)]
  -- the `v` part
  have hv : ∑ a, ∑ c, d.G x a * ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * diagonal d.v a c *
      ((Real.sqrt (d.β * d.y c) : ℝ) : ℂ) * d.G c x = (d.y x : ℂ) * (d.Qd *ᵥ d.v) x := by
    simp only [mulVec, dotProduct, RespData.Qd, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp only [diagonal_apply_eq]
    have : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hyx.ne'
    rw [hsym a x]
    have e : ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * d.v a * ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) =
        ((d.β * d.y a : ℝ) : ℂ) * d.v a := by rw [← hR a]; ring
    calc d.G x a * ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * d.v a *
          ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * d.G x a
        = d.G x a * (((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * d.v a *
          ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ)) * d.G x a := by ring
      _ = _ := by
          rw [e]
          push_cast
          field_simp
  -- the `B` part
  have hB : ∑ a, ∑ c, d.G x a * ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * d.B a c *
      ((Real.sqrt (d.β * d.y c) : ℝ) : ℂ) * d.G c x = (d.y x : ℂ) * d.gd x := by
    have hmass : d.m * d.mass x = d.β * d.y x ^ 2 := moment_mass_m d hm x
    have hC : ∀ a c, d.C x a * d.B a c * d.C c x = ((d.β * d.y x : ℝ) : ℂ) *
        (d.G x a * ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * d.B a c *
          ((Real.sqrt (d.β * d.y c) : ℝ) : ℂ) * d.G c x) := by
      intro a c
      simp only [RespData.C, of_apply]
      rw [Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
      have hxx : ((Real.sqrt (d.y x) : ℝ) : ℂ) * ((Real.sqrt (d.y x) : ℝ) : ℂ) = (d.y x : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hyx.le]
      have hbb : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
      push_cast
      linear_combination ((d.β : ℂ) ^ 2 * (d.G x a * ((Real.sqrt (d.y a) : ℝ) : ℂ) * d.B a c *
        ((Real.sqrt (d.y c) : ℝ) : ℂ) * d.G c x)) * hxx -
        ((d.β : ℂ) * (d.y x : ℂ) * (d.G x a * ((Real.sqrt (d.y a) : ℝ) : ℂ) * d.B a c *
        ((Real.sqrt (d.y c) : ℝ) : ℂ) * d.G c x)) * hbb
    have hgd : d.gd x * ((d.m * d.mass x : ℝ) : ℂ) = (d.C * d.B * d.C) x x := by
      have hne : ((d.m * d.mass x : ℝ) : ℂ) ≠ 0 := by
        rw [hmass]; exact Complex.ofReal_ne_zero.2 (by have := hy x; positivity)
      simp only [RespData.gd]
      field_simp
    have hCBC : (d.C * d.B * d.C) x x = ∑ a, ∑ c, d.C x a * d.B a c * d.C c x := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hmass, hCBC] at hgd
    simp only [hC, ← Finset.mul_sum] at hgd
    have hne : ((d.β * d.y x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have e : ((d.β * d.y x ^ 2 : ℝ) : ℂ) = ((d.β * d.y x : ℝ) : ℂ) * (d.y x : ℂ) := by
      push_cast; ring
    rw [e] at hgd
    apply mul_left_cancel₀ hne
    rw [← hgd]
    ring
  -- `v = 𝒬v + g`
  have hS : (1 - d.Qd) * d.S = 1 := mul_nonsing_inv _ hu
  have hvg : d.v x = (d.Qd *ᵥ d.v) x + d.gd x := by
    have h := congrFun (congrArg (fun M => M *ᵥ d.gd) hS) x
    simp only [← mulVec_mulVec, one_mulVec] at h
    change ((1 - d.Qd) *ᵥ d.v) x = d.gd x at h
    rw [sub_mulVec, one_mulVec, Pi.sub_apply] at h
    linear_combination h
  simp only [RespData.Vc, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  rw [hv, hB, hvg]
  ring

/-- The diagonal of the noise: `−(G R[ξ(j)]R G)_xx = y_x u(j)_x`, from `𝒬ξ = ξ − Z(j)` and
`u(j) = Z(j) − ξ(j)` of (5.12). -/
private lemma moment_noise_diag (hy : ∀ a, 0 < d.y a) (hsym : ∀ a b, d.G a b = d.G b a)
    (hu : IsUnit (1 - d.Qd).det) (j x : Site L) :
    -∑ a, d.G x a * ((d.β * d.y a : ℝ) : ℂ) * d.ξ j a * d.G a x = (d.y x : ℂ) * d.u j x := by
  have hyx := hy x
  have hS1 : (1 - d.Qd) * d.S = 1 := mul_nonsing_inv _ hu
  have hS2 : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hu
  have hQξ : (d.Qd *ᵥ d.ξ j) x = d.ξ j x - d.Zdir j x := by
    have h := congrFun (congrArg (fun M => M *ᵥ d.Zdir j) hS1) x
    simp only [← mulVec_mulVec, one_mulVec] at h
    change ((1 - d.Qd) *ᵥ d.ξ j) x = d.Zdir j x at h
    rw [sub_mulVec, one_mulVec, Pi.sub_apply] at h
    linear_combination -h
  have hu' : d.u j x = d.Zdir j x - d.ξ j x := by
    have e : d.S * d.Qd = d.S - 1 := by
      have := hS2
      rw [Matrix.mul_sub, Matrix.mul_one] at this
      rw [← this]; abel
    simp only [RespData.u, RespData.ξ, e, sub_mulVec, one_mulVec, Pi.neg_apply, Pi.sub_apply]
    ring
  have hsum : ∑ a, d.G x a * ((d.β * d.y a : ℝ) : ℂ) * d.ξ j a * d.G a x =
      (d.y x : ℂ) * (d.Qd *ᵥ d.ξ j) x := by
    simp only [mulVec, dotProduct, RespData.Qd, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hyx.ne'
    rw [hsym a x]
    push_cast
    field_simp
  rw [hsum, hQξ, hu']
  ring

end Alg

/-! ### The generator of `J` in the variables `U = 𝒯_{ℬ𝒜}`, `C`, `𝒱`, `ξ`, `u`, `v` -/

section GenU

variable (Y E δ γ : ℝ) (v₀ a : Site L → ℝ)

/-- The generator of `J` in the form of §40.6: with `U = 𝒯_{ℬ𝒜}`,
`βV·𝔇J = ∑_{b,x} ρ_bx^k [(−k/2 + Im v_x)|U_bx|² + 2 Re(Ū_bx (U𝒱C)_bx) + ∑_j |(U[ξ(j)]C)_bx|²
− 2∑_j Im u(j)_x Re(Ū_bx (U[ξ(j)]C)_bx)]`, `V = L²`. -/
private lemma moment_gen_U (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x)
    (k : ℕ) (Z : Site L → ℝ) (s : ℝ) :
    (ctSt Y E δ γ v₀ a s Z).β * (L : ℝ) ^ 2 *
        ctGen Y E δ γ v₀ a (fun d => ctJ k d (ctTwo Y δ a d)) Z s =
      ∑ b, ∑ x, (ctSt Y E δ γ v₀ a s Z).rho b x ^ k *
        ((-(k / 2 : ℝ) + ((ctSt Y E δ γ v₀ a s Z).v x).im) *
            ‖ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z) (Sum.inr b) (Sum.inl x)‖ ^ 2 +
          2 * (starRingEnd ℂ (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z) (Sum.inr b) (Sum.inl x)) *
            ∑ a', ∑ c, ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z) (Sum.inr b) (Sum.inl a') *
              (ctSt Y E δ γ v₀ a s Z).Vc a' c * (ctSt Y E δ γ v₀ a s Z).C c x).re +
          (∑ j, ‖∑ a', ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z) (Sum.inr b) (Sum.inl a') *
              (ctSt Y E δ γ v₀ a s Z).ξ j a' * (ctSt Y E δ γ v₀ a s Z).C a' x‖ ^ 2) -
          2 * ∑ j, ((ctSt Y E δ γ v₀ a s Z).u j x).im *
            (starRingEnd ℂ (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z) (Sum.inr b) (Sum.inl x)) *
              ∑ a', ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z) (Sum.inr b) (Sum.inl a') *
                (ctSt Y E δ γ v₀ a s Z).ξ j a' * (ctSt Y E δ γ v₀ a s Z).C a' x).re) := by
  obtain ⟨-, -, hy, hsym, hGν, hu⟩ := regResponse_facts Y E δ γ v₀ a hY hδ hγ ha (Z, s)
  rw [moment_gen_J Y E δ γ v₀ a hY hδ hγ ha k Z s]
  set d := ctSt Y E δ γ v₀ a s Z with hd
  change ∀ x, 0 < d.y x at hy
  change ∀ i k, d.G k i = d.G i k at hsym
  change ∀ i, d.G i i = d.ν i at hGν
  change IsUnit (1 - d.Qd).det at hu
  have hβe : d.β = γ * Real.exp (-s) := rfl
  have hm : d.m = 1 / γ := rfl
  have hβ0 : 0 < d.β := by rw [hβe]; positivity
  have hm0 : 0 < d.m := by rw [hm]; positivity
  have hγm : γ * d.m = 1 := by rw [hm]; field_simp
  have hsym' : ∀ a b, d.G a b = d.G b a := fun a b => hsym b a
  have hsh : Real.sqrt d.h = γ * Real.exp (-s / 2) := by
    rw [RespData.h, hβe, hm]
    have e : γ * Real.exp (-s) / (1 / γ) = (γ * Real.exp (-s / 2)) ^ 2 := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      field_simp
      ring_nf
    rw [e, Real.sqrt_sq (by positivity)]
  have hyim : ∀ x, (d.G x x).im = d.y x := fun x => by rw [hGν x]; rfl
  -- the pieces
  set R : Site L → ℝ := fun x => Real.sqrt (d.β * d.y x) with hR
  set sB : Site L → ℝ := fun b => Real.sqrt (Y * (a b + δ)) with hsB
  have hR2 : ∀ x, R x ^ 2 = d.β * d.y x := fun x => Real.sq_sqrt (mul_nonneg hβ0.le (hy x).le)
  have hB2 : ∀ b, sB b ^ 2 = Y * (a b + δ) := fun b =>
    Real.sq_sqrt (mul_nonneg hY.le (by linarith [ha b]))
  have hU : ∀ b x, ctTwo Y δ a d (Sum.inr b) (Sum.inl x) = (sB b : ℂ) * d.G b x * (R x : ℂ) := by
    intro b x
    simp [ctTwo, twoW, twoSite, hR, hsB]
  have hC : ∀ c x, d.C c x = (R c : ℂ) * d.G c x * (R x : ℂ) := by
    intro c x
    simp only [RespData.C, of_apply, hR]
    rw [Real.sqrt_mul hβ0.le, Real.sqrt_mul hβ0.le]
    have hbb : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ0.le]
    push_cast
    linear_combination (-(((Real.sqrt (d.y c) : ℝ) : ℂ) * d.G c x *
      ((Real.sqrt (d.y x) : ℝ) : ℂ))) * hbb
  have hW : ∀ b x, ∑ a', ∑ c, ctTwo Y δ a d (Sum.inr b) (Sum.inl a') * d.Vc a' c * d.C c x =
      (sB b : ℂ) * (R x : ℂ) * ((γ : ℂ) * driftG d b x) := by
    intro b x
    rw [moment_drift_eq d hm0 hγm hβ0.le (fun a => (hy a).le), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hU, hC]
    ring
  have hΞ : ∀ j b x, ∑ a', ctTwo Y δ a d (Sum.inr b) (Sum.inl a') * d.ξ j a' * d.C a' x =
      -((sB b : ℂ) * (R x : ℂ) * ((γ : ℂ) * noiseG d j b x)) := by
    intro j b x
    rw [moment_noise_eq d hm0 hγm hβ0.le (fun a => (hy a).le), mul_neg, neg_neg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [hU, hC]
    have hRa : ((R a' : ℝ) : ℂ) * ((R a' : ℝ) : ℂ) = ((d.β * d.y a' : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hR2]
    linear_combination ((sB b : ℂ) * d.G b a' * d.ξ j a' * d.G a' x * (R x : ℂ)) * hRa
  have hDd : ∀ x, ((γ : ℂ) * driftG d x x).im = d.y x * (d.v x).im := by
    intro x
    rw [moment_drift_eq d hm0 hγm hβ0.le (fun a => (hy a).le),
      moment_drift_diag d hm0 hβ0 hy hsym' hu x, Complex.im_ofReal_mul]
  have hNd : ∀ j x, ((γ : ℂ) * noiseG d j x x).im = d.y x * (d.u j x).im := by
    intro j x
    rw [moment_noise_eq d hm0 hγm hβ0.le (fun a => (hy a).le),
      moment_noise_diag d hy hsym' hu j x, Complex.im_ofReal_mul]
  have hrho : ∀ b x, d.rho b x ^ k = (torusDist b x : ℝ) ^ k * γ ^ k * Real.exp (k * (-s / 2)) := by
    intro b x
    rw [RespData.rho, hsh, mul_pow, mul_pow, ← Real.exp_natCast_mul]
    ring
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hW b x]
  simp only [hΞ _ b x]
  simp only [hU, hDd, hNd, hrho, hyim]
  -- the moduli and pairings
  have n1 : ‖(sB b : ℂ) * d.G b x * (R x : ℂ)‖ ^ 2 = Y * (a b + δ) * (d.β * d.y x) *
      ‖d.G b x‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hR2, hB2]
    ring
  have n2 : ∀ w : ℂ, ‖-((sB b : ℂ) * (R x : ℂ) * w)‖ ^ 2 = Y * (a b + δ) * (d.β * d.y x) *
      ‖w‖ ^ 2 := by
    intro w
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hR2, hB2]
  have n3 : ∀ w : ℂ, (starRingEnd ℂ ((sB b : ℂ) * d.G b x * (R x : ℂ)) *
      ((sB b : ℂ) * (R x : ℂ) * w)).re =
      Y * (a b + δ) * (d.β * d.y x) * (starRingEnd ℂ (d.G b x) * w).re := by
    intro w
    have e : starRingEnd ℂ ((sB b : ℂ) * d.G b x * (R x : ℂ)) * ((sB b : ℂ) * (R x : ℂ) * w) =
        ((sB b ^ 2 * R x ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (d.G b x) * w) := by
      simp only [map_mul, Complex.conj_ofReal]
      push_cast
      ring
    rw [e, Complex.re_ofReal_mul, hR2, hB2]
  have n4 : ∀ w : ℂ, (starRingEnd ℂ ((sB b : ℂ) * d.G b x * (R x : ℂ)) *
      -((sB b : ℂ) * (R x : ℂ) * w)).re =
      -(Y * (a b + δ) * (d.β * d.y x) * (starRingEnd ℂ (d.G b x) * w).re) := by
    intro w
    rw [mul_neg, Complex.neg_re, n3]
  simp only [n1, n2, n3, n4]
  set c := Y * (a b + δ) * (d.β * d.y x) with hc
  have s1 : ∑ j, c * ‖(γ : ℂ) * noiseG d j b x‖ ^ 2 = c * ∑ j, ‖(γ : ℂ) * noiseG d j b x‖ ^ 2 := by
    rw [Finset.mul_sum]
  have s2 : ∑ j, (d.u j x).im * -(c * (starRingEnd ℂ (d.G b x) * ((γ : ℂ) * noiseG d j b x)).re) =
      -c * ∑ j, (d.u j x).im * (starRingEnd ℂ (d.G b x) * ((γ : ℂ) * noiseG d j b x)).re := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have s3 : ∑ j, d.y x * (d.u j x).im *
      (2 * (starRingEnd ℂ (d.G b x) * ((γ : ℂ) * noiseG d j b x)).re) =
      2 * d.y x *
        ∑ j, (d.u j x).im * (starRingEnd ℂ (d.G b x) * ((γ : ℂ) * noiseG d j b x)).re := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [s1, s2, s3, hc]
  field_simp
  ring

end GenU

/-! ### The weighted bound of `C` from the cell-weighted test -/

section WeightedC

variable (d : RespData L) (G : CellGrid L)

/-- Hölder on a cell: `‖z‖_{4/3,c} ≤ c(I)^{1/4}‖z‖₂ ≤ C₀^{1/2}‖z‖₂` for `z` supported on a cell of
mass `≤ C₀²`. -/
private lemma moment_w43_le (hc : ∀ a, 0 < d.mass a) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (I : Fin G.k₁ × Fin G.k₂) (hcm : ∑ b ∈ cellSet G I, d.mass b ≤ C₀ ^ 2) (z : Site L → ℂ)
    (hz : ∀ a, a ∉ cellSet G I → z a = 0) :
    wNorm (4 / 3) d.mass z ≤ Real.sqrt C₀ * Real.sqrt (∑ a, ‖z a‖ ^ 2) := by
  set T := ∑ a, d.mass a ^ (1 - (4 / 3 : ℝ) / 2) * ‖z a‖ ^ (4 / 3 : ℝ) with hT
  set N := ∑ a, ‖z a‖ ^ 2 with hN
  set cI := ∑ b ∈ cellSet G I, d.mass b with hcI
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcI0 : 0 ≤ cI := Finset.sum_nonneg fun b _ => (hc b).le
  have hpq : Real.HolderConjugate 3 (3 / 2) :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).2 (by norm_num)
  set f : Site L → ℝ := fun a => if a ∈ cellSet G I then d.mass a ^ (1 / 3 : ℝ) else 0 with hf
  set g : Site L → ℝ := fun a => ‖z a‖ ^ (4 / 3 : ℝ) with hg
  have hTfg : T = ∑ a, f a * g a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ cellSet G I
    · simp only [hf, hg, if_pos ha]; norm_num
    · simp only [hf, hg, if_neg ha, hz a ha, norm_zero, zero_mul]
      rw [Real.zero_rpow (by norm_num), mul_zero]
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := f) (g := g) (fun a _ => by
      simp only [hf]; split_ifs
      · exact Real.rpow_nonneg (hc a).le _
      · exact le_rfl)
    (fun a _ => by simp only [hg]; positivity)
  have hf3 : ∑ a, f a ^ (3 : ℝ) = cI := by
    rw [hcI, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ cellSet G I)]
    have h1 : ∑ a ∈ Finset.univ.filter (· ∈ cellSet G I), f a ^ (3 : ℝ) =
        ∑ b ∈ cellSet G I, d.mass b := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [hf, if_pos ha]
      rw [← Real.rpow_mul (hc a).le]; norm_num
    have h2 : ∑ a ∈ Finset.univ.filter (· ∉ cellSet G I), f a ^ (3 : ℝ) = 0 :=
      Finset.sum_eq_zero fun a ha => by
        simp only [Finset.mem_filter] at ha
        simp only [hf, if_neg ha.2]
        exact Real.zero_rpow (by norm_num)
    rw [h1, h2, add_zero]
  have hg32 : ∑ a, g a ^ (3 / 2 : ℝ) = N := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hg]
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hf3, hg32] at hH
  have hT' : T ≤ cI ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) := by
    rw [hTfg]; convert hH using 2; norm_num
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [← hT]
  calc T ^ (1 / (4 / 3 : ℝ)) ≤ (cI ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) :=
        Real.rpow_le_rpow hT0 hT' (by norm_num)
    _ = cI ^ (1 / 4 : ℝ) * Real.sqrt N := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hcI0,
          ← Real.rpow_mul hN0, Real.sqrt_eq_rpow]
        norm_num
    _ ≤ (C₀ ^ 2) ^ (1 / 4 : ℝ) * Real.sqrt N := by
        gcongr
    _ = Real.sqrt C₀ * Real.sqrt N := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC₀, Real.sqrt_eq_rpow C₀]
        norm_num

/-- The weight ratio `(1 + ρ_ao)/(1 + ρ_bo) ≤ 1 + ρ_ab`. -/
private lemma moment_ratio (o a b : Site L) :
    (1 + d.rho a o) ≤ (1 + d.rho a b) * (1 + d.rho b o) := by
  have h1 := moment_rho_tri d a b o
  have h2 := moment_rho_nonneg d a b
  have h3 := moment_rho_nonneg d b o
  nlinarith

/-- A site is within `κ₊ + ρ_{xI}` of every site of a cell of `ρ`-diameter `≤ κ₊`. -/
private lemma moment_rhoSet_near {κp : ℝ} (I : Fin G.k₁ × Fin G.k₂)
    (hcr : ∀ b b', G.cell b = G.cell b' → d.rho b b' ≤ κp) (p : Site L)
    (hp : p ∈ cellSet G I) (x : Site L) :
    1 + d.rho x p ≤ (1 + κp) * (1 + rhoSet d (cellSet G I) x) := by
  have hne : (cellSet G I).Nonempty := ⟨p, hp⟩
  obtain ⟨c, hc, hce⟩ := Finset.exists_mem_eq_inf' hne (d.rho x)
  have hrs : rhoSet d (cellSet G I) x = d.rho x c := by
    unfold rhoSet; rw [dif_pos hne, hce]
  have hcell : G.cell c = G.cell p := by
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc hp
    rw [hc, hp]
  have h1 := moment_rho_tri d x c p
  have h2 := hcr c p hcell
  have h3 := moment_rho_nonneg d x c
  have hκ : 0 ≤ κp := (moment_rho_nonneg d c p).trans h2
  rw [hrs]
  nlinarith

/-- The per-cell bound: for `f` supported on a cell `I`, with `ω_a = (1 + ρ_ao)^{k'}`,
`∑_x (1 + ρ_{xI})⁴ |(ω⁻¹Cωf)_x|² ≤ (1 + κ₊)^{4k'+2} K_P^{1/2} C_n² C₀ ‖f‖²`, from `CellWeighted`
at order `n` with `4k' + 12 ≤ 4n`. -/
private lemma moment_cellC (hc : ∀ a, 0 < d.mass a) {κp C₀ Cn KP : ℝ} (k' n : ℕ)
    (hn : 4 * k' + 12 ≤ 4 * n) (hκp : 0 ≤ κp) (hC₀ : 0 ≤ C₀) (hCn : 0 ≤ Cn)
    (hcr : ∀ b b', G.cell b = G.cell b' → d.rho b b' ≤ κp)
    (hcm : ∀ I, ∑ b ∈ cellSet G I, d.mass b ≤ C₀ ^ 2)
    (hKP : ∀ a, ∑ b, d.mass b * (1 / (1 + d.rho a b) ^ 4) ≤ KP)
    (hCW : CellWeighted d n Cn G) (o : Site L) (I : Fin G.k₁ × Fin G.k₂) (p : Site L)
    (hp : p ∈ cellSet G I) (f : Site L → ℂ) :
    ∑ x, (1 + rhoSet d (cellSet G I) x) ^ 4 *
        ‖((diagonal (fun a => ((((1 + d.rho a o) ^ k')⁻¹ : ℝ) : ℂ)) * d.C *
          diagonal (fun a => (((1 + d.rho a o) ^ k' : ℝ) : ℂ))) *ᵥ
            restrictTo (cellSet G I) f) x‖ ^ 2 ≤
      (1 + κp) ^ (4 * k' + 2) * Real.sqrt KP * Cn ^ 2 * C₀ *
        ∑ x, ‖restrictTo (cellSet G I) f x‖ ^ 2 := by
  set ω : Site L → ℝ := fun a => (1 + d.rho a o) ^ k' with hω
  have hω1 : ∀ a, 1 ≤ ω a := fun a => one_le_pow₀ (by linarith [moment_rho_nonneg d a o])
  have hω0 : ∀ a, 0 < ω a := fun a => by linarith [hω1 a]
  set rs : Site L → ℝ := fun x => rhoSet d (cellSet G I) x with hrs
  have hrs0 : ∀ x, 0 ≤ rs x := fun x => moment_rhoSet_nonneg d _ x
  set fI := restrictTo (cellSet G I) f with hfI
  set ft : Site L → ℂ := restrictTo (cellSet G I) (fun c => ((ω c / ω p : ℝ) : ℂ) * f c) with hft
  -- the factorization
  have hM : ∀ x, ((diagonal (fun a => ((((1 + d.rho a o) ^ k')⁻¹ : ℝ) : ℂ)) * d.C *
      diagonal (fun a => (((1 + d.rho a o) ^ k' : ℝ) : ℂ))) *ᵥ fI) x =
      ((ω p / ω x : ℝ) : ℂ) * (d.C *ᵥ ft) x := by
    intro x
    simp only [mulVec, dotProduct, Matrix.mul_apply, diagonal_apply, mul_ite, ite_mul, mul_zero,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
      hft, hfI, restrictTo]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := (hω0 p).ne'
    have := (hω0 x).ne'
    split_ifs
    · have hp0 : ((1 + d.rho p o : ℝ) : ℂ) ^ k' ≠ 0 := by
        rw [← Complex.ofReal_pow]; exact_mod_cast (hω0 p).ne'
      have hx0 : ((1 + d.rho x o : ℝ) : ℂ) ^ k' ≠ 0 := by
        rw [← Complex.ofReal_pow]; exact_mod_cast (hω0 x).ne'
      simp only [hω]; push_cast at hp0 hx0 ⊢; field_simp
    · simp
  -- the weights
  have hft2 : ∑ c, ‖ft c‖ ^ 2 ≤ (1 + κp) ^ (2 * k') * ∑ c, ‖fI c‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    simp only [hft, hfI, restrictTo]
    split_ifs with hcI
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
        have := hω0 c; have := hω0 p; positivity), mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hcell : G.cell c = G.cell p := by
        simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and] at hcI hp
        rw [hcI, hp]
      have hr : ω c / ω p ≤ (1 + κp) ^ k' := by
        rw [div_le_iff₀ (hω0 p), hω, ← mul_pow]
        refine pow_le_pow_left₀ (by linarith [moment_rho_nonneg d c o]) ?_ k'
        calc 1 + d.rho c o ≤ (1 + d.rho c p) * (1 + d.rho p o) := moment_ratio d o c p
          _ ≤ (1 + κp) * (1 + d.rho p o) := mul_le_mul_of_nonneg_right
              (by linarith [hcr c p hcell]) (by linarith [moment_rho_nonneg d p o])
      calc (ω c / ω p) ^ 2 ≤ ((1 + κp) ^ k') ^ 2 :=
            pow_le_pow_left₀ (by have := hω0 c; have := hω0 p; positivity) hr 2
        _ = (1 + κp) ^ (2 * k') := by rw [← pow_mul, mul_comm]
    · simp
  have hratio : ∀ x, ω p / ω x ≤ (1 + κp) ^ k' * (1 + rs x) ^ k' := by
    intro x
    rw [div_le_iff₀ (hω0 x), hω, ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by linarith [moment_rho_nonneg d p o]) ?_ k'
    calc 1 + d.rho p o ≤ (1 + d.rho p x) * (1 + d.rho x o) := moment_ratio d o p x
      _ ≤ (1 + κp) * (1 + rs x) * (1 + d.rho x o) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith [moment_rho_nonneg d x o])
          rw [moment_rho_comm d p x]
          exact moment_rhoSet_near d G I hcr p hp x
  -- the pointwise bound
  set z := d.C *ᵥ ft with hz
  have hpt : ∀ x, (1 + rs x) ^ 4 * ‖((ω p / ω x : ℝ) : ℂ) * z x‖ ^ 2 ≤
      (1 + κp) ^ (2 * k') * ((1 + rs x) ^ (2 * k' + 4) * ‖z x‖ ^ 2) := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
      have := hω0 x; have := hω0 p; positivity), mul_pow]
    have h1 : (ω p / ω x) ^ 2 ≤ (1 + κp) ^ (2 * k') * (1 + rs x) ^ (2 * k') := by
      calc (ω p / ω x) ^ 2 ≤ ((1 + κp) ^ k' * (1 + rs x) ^ k') ^ 2 :=
            pow_le_pow_left₀ (by have := hω0 x; have := hω0 p; positivity) (hratio x) 2
        _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k' 2]
    have h2 : 0 ≤ (1 + rs x) ^ 4 * ‖z x‖ ^ 2 := by have := hrs0 x; positivity
    calc (1 + rs x) ^ 4 * ((ω p / ω x) ^ 2 * ‖z x‖ ^ 2)
        = (ω p / ω x) ^ 2 * ((1 + rs x) ^ 4 * ‖z x‖ ^ 2) := by ring
      _ ≤ (1 + κp) ^ (2 * k') * (1 + rs x) ^ (2 * k') * ((1 + rs x) ^ 4 * ‖z x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by rw [pow_add]; ring
  -- Cauchy–Schwarz against the planar sum
  have hcs : ∑ x, (1 + rs x) ^ (2 * k' + 4) * ‖z x‖ ^ 2 ≤
      Real.sqrt (∑ x, d.mass x / (1 + rs x) ^ 4) *
        Real.sqrt (∑ x, (d.mass x)⁻¹ * ((1 + rs x) ^ n * ‖z x‖) ^ 4) := by
    have e : ∀ x, (1 + rs x) ^ (2 * k' + 4) * ‖z x‖ ^ 2 =
        (Real.sqrt (d.mass x) / (1 + rs x) ^ 2) *
          ((1 + rs x) ^ (2 * k' + 6) * ‖z x‖ ^ 2 / Real.sqrt (d.mass x)) := by
      intro x
      have := Real.sqrt_pos.2 (hc x)
      have : 0 < 1 + rs x := by linarith [hrs0 x]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun x _ => e x]
    refine (moment_cs _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · refine Real.sqrt_le_sqrt (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
      rw [div_pow, Real.sq_sqrt (hc x).le, ← pow_mul]
    · refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
      have h1 : 1 ≤ 1 + rs x := by linarith [hrs0 x]
      rw [div_pow, Real.sq_sqrt (hc x).le, mul_pow, ← pow_mul, mul_pow, ← pow_mul]
      have h2 : (1 + rs x) ^ ((2 * k' + 6) * 2) ≤ (1 + rs x) ^ (n * 4) :=
        pow_le_pow_right₀ h1 (by omega)
      have h3 : 0 ≤ (‖z x‖ ^ 2) ^ 2 := by positivity
      rw [div_eq_inv_mul, show ((1 + rs x) ^ n) ^ 4 = (1 + rs x) ^ (n * 4) by rw [← pow_mul],
        show ‖z x‖ ^ (2 * 2) = ‖z x‖ ^ 4 by norm_num]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity))
        (inv_nonneg.2 (hc x).le)
  -- the two factors
  have hP : ∑ x, d.mass x / (1 + rs x) ^ 4 ≤ (1 + κp) ^ 4 * KP := by
    calc ∑ x, d.mass x / (1 + rs x) ^ 4
        ≤ ∑ x, (1 + κp) ^ 4 * (d.mass x * (1 / (1 + d.rho p x) ^ 4)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 := moment_rhoSet_near d G I hcr p hp x
          rw [moment_rho_comm d x p] at h1
          have h0 : 0 < 1 + rs x := by linarith [hrs0 x]
          have h0' : 0 < 1 + d.rho p x := by linarith [moment_rho_nonneg d p x]
          rw [div_le_iff₀ (by positivity)]
          have h4 : (1 + d.rho p x) ^ 4 ≤ ((1 + κp) * (1 + rs x)) ^ 4 :=
            pow_le_pow_left₀ h0'.le h1 4
          have hm := (hc x).le
          rw [mul_pow] at h4
          field_simp
          nlinarith [mul_le_mul_of_nonneg_left h4 hm]
      _ = (1 + κp) ^ 4 * ∑ x, d.mass x * (1 / (1 + d.rho p x) ^ 4) := by rw [Finset.mul_sum]
      _ ≤ (1 + κp) ^ 4 * KP := mul_le_mul_of_nonneg_left (hKP p) (by positivity)
  have hW : Real.sqrt (∑ x, (d.mass x)⁻¹ * ((1 + rs x) ^ n * ‖z x‖) ^ 4) ≤
      (Cn * (Real.sqrt C₀ * Real.sqrt (∑ c, ‖ft c‖ ^ 2))) ^ 2 := by
    have hcw := hCW d.C (by simp) I ft
    have hrft : restrictTo (cellSet G I) ft = ft := by
      funext c; simp only [hft, restrictTo]; split_ifs <;> rfl
    rw [hrft, moment_wNorm4 d.mass hc] at hcw
    have h43 := moment_w43_le d G hc hC₀ I (hcm I) ft (fun c hc' => by
      simp only [hft, restrictTo, if_neg hc'])
    have hcw' := hcw.trans (mul_le_mul_of_nonneg_left h43 hCn)
    have e : ∑ x, (d.mass x)⁻¹ * ((1 + rs x) ^ n * ‖z x‖) ^ 4 =
        ∑ a, (d.mass a)⁻¹ * ‖(((1 + rhoSet d (cellSet G I) a) ^ n : ℝ) : ℂ) *
          (d.C *ᵥ ft) a‖ ^ 4 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
        have := hrs0 a; positivity)]
    rw [e]
    have h0 : 0 ≤ ∑ a, (d.mass a)⁻¹ * ‖(((1 + rhoSet d (cellSet G I) a) ^ n : ℝ) : ℂ) *
          (d.C *ᵥ ft) a‖ ^ 4 := Finset.sum_nonneg fun a _ =>
      mul_nonneg (inv_nonneg.2 (hc a).le) (by positivity)
    have hs0 : 0 ≤ Real.sqrt (Real.sqrt (∑ a, (d.mass a)⁻¹ *
        ‖(((1 + rhoSet d (cellSet G I) a) ^ n : ℝ) : ℂ) * (d.C *ᵥ ft) a‖ ^ 4)) := Real.sqrt_nonneg _
    calc Real.sqrt (∑ a, (d.mass a)⁻¹ * ‖(((1 + rhoSet d (cellSet G I) a) ^ n : ℝ) : ℂ) *
          (d.C *ᵥ ft) a‖ ^ 4)
        = (Real.sqrt (Real.sqrt (∑ a, (d.mass a)⁻¹ *
            ‖(((1 + rhoSet d (cellSet G I) a) ^ n : ℝ) : ℂ) * (d.C *ᵥ ft) a‖ ^ 4))) ^ 2 :=
          (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
      _ ≤ _ := pow_le_pow_left₀ hs0 hcw' 2
  -- assemble
  have hft0 : 0 ≤ ∑ c, ‖ft c‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ x, (1 + rhoSet d (cellSet G I) x) ^ 4 *
        ‖((diagonal (fun a => ((((1 + d.rho a o) ^ k')⁻¹ : ℝ) : ℂ)) * d.C *
          diagonal (fun a => (((1 + d.rho a o) ^ k' : ℝ) : ℂ))) *ᵥ fI) x‖ ^ 2
      = ∑ x, (1 + rs x) ^ 4 * ‖((ω p / ω x : ℝ) : ℂ) * z x‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ => by rw [hM x]
    _ ≤ ∑ x, (1 + κp) ^ (2 * k') * ((1 + rs x) ^ (2 * k' + 4) * ‖z x‖ ^ 2) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = (1 + κp) ^ (2 * k') * ∑ x, (1 + rs x) ^ (2 * k' + 4) * ‖z x‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (1 + κp) ^ (2 * k') * (Real.sqrt ((1 + κp) ^ 4 * KP) *
          (Cn * (Real.sqrt C₀ * Real.sqrt (∑ c, ‖ft c‖ ^ 2))) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hP) hW
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by positivity)
    _ = (1 + κp) ^ (2 * k') * (1 + κp) ^ 2 * Real.sqrt KP * Cn ^ 2 * C₀ *
          ∑ c, ‖ft c‖ ^ 2 := by
        rw [Real.sqrt_mul (by positivity), show (1 + κp) ^ 4 = ((1 + κp) ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity), mul_pow, mul_pow, Real.sq_sqrt hC₀, Real.sq_sqrt hft0]
        ring
    _ ≤ (1 + κp) ^ (2 * k') * (1 + κp) ^ 2 * Real.sqrt KP * Cn ^ 2 * C₀ *
          ((1 + κp) ^ (2 * k') * ∑ c, ‖fI c‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hft2 (by positivity)
    _ = _ := by
        rw [show 4 * k' + 2 = 2 * k' + 2 + 2 * k' by ring, pow_add, pow_add]
        ring

/-- The weighted operator bound `‖ω⁻¹Cω‖ ≤ (Λ A)^{1/2}` for `ω_a = (1 + ρ_ao)^{k'}`: decompose
into cells, bound each cell by `moment_cellC` and resum with `∑_I (1 + ρ_{xI})⁻⁴ ≤ Λ`. -/
private lemma moment_weightC (hc : ∀ a, 0 < d.mass a) {κp C₀ Cn KP Λ : ℝ} (k' n : ℕ)
    (hn : 4 * k' + 12 ≤ 4 * n) (hκp : 0 ≤ κp) (hC₀ : 0 ≤ C₀) (hCn : 0 ≤ Cn)
    (hcr : ∀ b b', G.cell b = G.cell b' → d.rho b b' ≤ κp)
    (hcm : ∀ I, ∑ b ∈ cellSet G I, d.mass b ≤ C₀ ^ 2)
    (hKP : ∀ a, ∑ b, d.mass b * (1 / (1 + d.rho a b) ^ 4) ≤ KP)
    (hΛ : ∀ x, ∑ U, 1 / (1 + rhoSet d (cellSet G U) x) ^ 4 ≤ Λ)
    (hne : ∀ I, (cellSet G I).Nonempty)
    (hCW : CellWeighted d n Cn G) (o : Site L) :
    ∀ f : Site L → ℂ, ∑ x, ‖((diagonal (fun a => ((((1 + d.rho a o) ^ k')⁻¹ : ℝ) : ℂ)) * d.C *
          diagonal (fun a => (((1 + d.rho a o) ^ k' : ℝ) : ℂ))) *ᵥ f) x‖ ^ 2 ≤
      Λ * ((1 + κp) ^ (4 * k' + 2) * Real.sqrt KP * Cn ^ 2 * C₀) * ∑ x, ‖f x‖ ^ 2 := by
  intro f
  set M := diagonal (fun a => ((((1 + d.rho a o) ^ k')⁻¹ : ℝ) : ℂ)) * d.C *
    diagonal (fun a => (((1 + d.rho a o) ^ k' : ℝ) : ℂ)) with hM
  set A := (1 + κp) ^ (4 * k' + 2) * Real.sqrt KP * Cn ^ 2 * C₀ with hA
  have hA0 : 0 ≤ A := by positivity
  set r : (Fin G.k₁ × Fin G.k₂) → Site L → ℝ := fun U x => rhoSet d (cellSet G U) x with hr
  have hr0 : ∀ U x, 0 ≤ r U x := fun U x => moment_rhoSet_nonneg d _ x
  have hdec : ∀ x, (M *ᵥ f) x = ∑ U, (M *ᵥ restrictTo (cellSet G U) f) x := by
    intro x
    conv_lhs => rw [← moment_restrict_sum G f]
    rw [Matrix.mulVec_sum, Finset.sum_apply]
  have hpt : ∀ x, ‖(M *ᵥ f) x‖ ^ 2 ≤
      Λ * ∑ U, (1 + r U x) ^ 4 * ‖(M *ᵥ restrictTo (cellSet G U) f) x‖ ^ 2 := by
    intro x
    rw [hdec x]
    have h1 : ‖∑ U, (M *ᵥ restrictTo (cellSet G U) f) x‖ ≤
        ∑ U, (1 / (1 + r U x) ^ 2) * ((1 + r U x) ^ 2 *
          ‖(M *ᵥ restrictTo (cellSet G U) f) x‖) := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun U _ => ?_))
      have : 0 < 1 + r U x := by linarith [hr0 U x]
      field_simp
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun U => 1 / (1 + r U x) ^ 2)
      (fun U => (1 + r U x) ^ 2 * ‖(M *ᵥ restrictTo (cellSet G U) f) x‖)
    have h3 : ∑ U, (1 / (1 + r U x) ^ 2) ^ 2 ≤ Λ := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun U _ => ?_)) (hΛ x)
      rw [div_pow, one_pow, ← pow_mul]
    have h4 : ∑ U, ((1 + r U x) ^ 2 * ‖(M *ᵥ restrictTo (cellSet G U) f) x‖) ^ 2 =
        ∑ U, (1 + r U x) ^ 4 * ‖(M *ᵥ restrictTo (cellSet G U) f) x‖ ^ 2 :=
      Finset.sum_congr rfl fun U _ => by ring
    rw [h4] at h2
    have h5 : 0 ≤ ∑ U, (1 + r U x) ^ 4 * ‖(M *ᵥ restrictTo (cellSet G U) f) x‖ ^ 2 :=
      Finset.sum_nonneg fun U _ => by have := hr0 U x; positivity
    calc ‖∑ U, (M *ᵥ restrictTo (cellSet G U) f) x‖ ^ 2
        ≤ (∑ U, (1 / (1 + r U x) ^ 2) * ((1 + r U x) ^ 2 *
          ‖(M *ᵥ restrictTo (cellSet G U) f) x‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2.trans (mul_le_mul_of_nonneg_right h3 h5)
  have hcell : ∀ U, ∑ x, (1 + r U x) ^ 4 * ‖(M *ᵥ restrictTo (cellSet G U) f) x‖ ^ 2 ≤
      A * ∑ x, ‖restrictTo (cellSet G U) f x‖ ^ 2 := by
    intro U
    obtain ⟨p, hp⟩ := hne U
    exact moment_cellC d G hc k' n hn hκp hC₀ hCn hcr hcm hKP hCW o U p hp f
  have hpart : ∀ x, ∑ U, ‖restrictTo (cellSet G U) f x‖ ^ 2 = ‖f x‖ ^ 2 := by
    intro x
    simp only [restrictTo, cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sum_eq_single (G.cell x) (fun U _ hU => by rw [if_neg (Ne.symm hU)]; simp)
      (by simp), if_pos rfl]
  have hΛ0 : 0 ≤ Λ := le_trans (Finset.sum_nonneg fun U _ => by
    have := hr0 U o; positivity) (hΛ o)
  calc ∑ x, ‖(M *ᵥ f) x‖ ^ 2
      ≤ ∑ x, Λ * ∑ U, (1 + r U x) ^ 4 * ‖(M *ᵥ restrictTo (cellSet G U) f) x‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = Λ * ∑ U, ∑ x, (1 + r U x) ^ 4 * ‖(M *ᵥ restrictTo (cellSet G U) f) x‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ Λ * ∑ U, A * ∑ x, ‖restrictTo (cellSet G U) f x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun U _ => hcell U) hΛ0
    _ = Λ * A * ∑ x, ‖f x‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
        simp only [hpart, hA]
        ring

end WeightedC

/-! ### The terms of the generator of `J` -/

section Terms

/-- The split `(x + y)^k ≤ (1 + ε)^k x^k + (1 + 1/ε)^k y^k` for `x, y ≥ 0`, `ε > 0`. -/
private lemma moment_split (x y ε : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hε : 0 < ε) (k : ℕ) :
    (x + y) ^ k ≤ (1 + ε) ^ k * x ^ k + (1 + 1 / ε) ^ k * y ^ k := by
  rcases le_or_gt y (ε * x) with h | h
  · have h1 : x + y ≤ (1 + ε) * x := by nlinarith
    have h2 : (x + y) ^ k ≤ ((1 + ε) * x) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    rw [mul_pow] at h2
    have : 0 ≤ (1 + 1 / ε) ^ k * y ^ k := by positivity
    linarith
  · have h1 : x + y ≤ (1 + 1 / ε) * y := by
      have : x ≤ y / ε := by rw [le_div_iff₀ hε]; linarith
      rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
    have h2 : (x + y) ^ k ≤ ((1 + 1 / ε) * y) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    rw [mul_pow] at h2
    have : 0 ≤ (1 + ε) ^ k * x ^ k := by positivity
    linarith

/-- `(1 + 1/k)^k ≤ 3`. -/
private lemma moment_e_le (k : ℕ) (hk : 0 < k) : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / k) := by
    have := Real.add_one_le_exp (1 / (k : ℝ)); linarith
  calc (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / k) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; field_simp
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

variable (rho : Site L → Site L → ℝ) (U C : Site L → Site L → ℂ) (ξ : Site L → Site L → ℂ)
  (w : Site L → ℝ)

/-- The noise term: `∑_{b,x} ρ_bx^k ∑_j |∑_a U_ba ξ(j)_a C_ax|² ≤ K(3∑_{b,a} ρ_ba^k|U_ba|²
+ (1 + k)^k E₂ ∑_a w_a)`, from the `ξ`-bound `∑_j|∑_a b_a ξ(j)_a|² ≤ K∑_a |b_a|²/w_a`, the column
bounds `∑_x|C_ax|² ≤ w_a`, `∑_b|U_ba|² ≤ w_a` and the moment `∑_x ρ_ax^k|C_ax|² ≤ E₂ w_a`. -/
private lemma moment_noise_term (k : ℕ) (hk : 0 < k) {K E₂ : ℝ} (hK : 0 ≤ K)
    (hr0 : ∀ a b, 0 ≤ rho a b) (htri : ∀ a b c, rho a c ≤ rho a b + rho b c)
    (hw : ∀ a, 0 < w a)
    (hξ : ∀ bv : Site L → ℂ, ∑ j, ‖∑ a, bv a * ξ j a‖ ^ 2 ≤ K * ∑ a, ‖bv a‖ ^ 2 / w a)
    (hCc : ∀ a, ∑ x, ‖C a x‖ ^ 2 ≤ w a) (hUc : ∀ a, ∑ b, ‖U b a‖ ^ 2 ≤ w a)
    (hE : ∀ a, ∑ x, rho a x ^ k * ‖C a x‖ ^ 2 ≤ E₂ * w a) (hE₂ : 0 ≤ E₂) :
    ∑ b, ∑ x, rho b x ^ k * ∑ j, ‖∑ a, U b a * ξ j a * C a x‖ ^ 2 ≤
      K * (3 * (∑ b, ∑ a, rho b a ^ k * ‖U b a‖ ^ 2) + (1 + k) ^ k * (E₂ * ∑ a, w a)) := by
  set c1 := (1 + 1 / (k : ℝ)) ^ k with hc1
  set c2 := (1 + k : ℝ) ^ k with hc2
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hc13 : c1 ≤ 3 := moment_e_le k hk
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  have hpt : ∀ b x, rho b x ^ k * ∑ j, ‖∑ a, U b a * ξ j a * C a x‖ ^ 2 ≤
      K * ∑ a, (c1 * rho b a ^ k + c2 * rho a x ^ k) * ‖U b a‖ ^ 2 * ‖C a x‖ ^ 2 / w a := by
    intro b x
    have h1 := hξ (fun a => U b a * C a x)
    have e : ∀ j, ∑ a, U b a * ξ j a * C a x = ∑ a, (U b a * C a x) * ξ j a := fun j =>
      Finset.sum_congr rfl fun a _ => by ring
    simp only [e]
    calc rho b x ^ k * ∑ j, ‖∑ a, (U b a * C a x) * ξ j a‖ ^ 2
        ≤ rho b x ^ k * (K * ∑ a, ‖U b a * C a x‖ ^ 2 / w a) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (hr0 b x) k)
      _ = K * ∑ a, rho b x ^ k * ‖U b a‖ ^ 2 * ‖C a x‖ ^ 2 / w a := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_mul, mul_pow]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) hK
          have hs : rho b x ^ k ≤ c1 * rho b a ^ k + c2 * rho a x ^ k := by
            have h2 := moment_split (rho b a) (rho a x) (1 / k) (hr0 b a) (hr0 a x)
              (by positivity) k
            rw [one_div_one_div] at h2
            exact (pow_le_pow_left₀ (hr0 b x) (htri b a x) k).trans h2
          have := hw a
          gcongr
  have hA : ∀ b a, ∑ x, (c1 * rho b a ^ k + c2 * rho a x ^ k) * ‖U b a‖ ^ 2 * ‖C a x‖ ^ 2 / w a ≤
      c1 * (rho b a ^ k * ‖U b a‖ ^ 2) + c2 * (E₂ * ‖U b a‖ ^ 2) := by
    intro b a
    have hwa := hw a
    have e : ∑ x, (c1 * rho b a ^ k + c2 * rho a x ^ k) * ‖U b a‖ ^ 2 * ‖C a x‖ ^ 2 / w a =
        c1 * rho b a ^ k * ‖U b a‖ ^ 2 * ((∑ x, ‖C a x‖ ^ 2) / w a) +
          c2 * ‖U b a‖ ^ 2 * ((∑ x, rho a x ^ k * ‖C a x‖ ^ 2) / w a) := by
      rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [e]
    have h1 : (∑ x, ‖C a x‖ ^ 2) / w a ≤ 1 := by rw [div_le_one hwa]; exact hCc a
    have h2 : (∑ x, rho a x ^ k * ‖C a x‖ ^ 2) / w a ≤ E₂ := by
      rw [div_le_iff₀ hwa]; exact hE a
    have h3 : 0 ≤ c1 * rho b a ^ k * ‖U b a‖ ^ 2 := by have := hr0 b a; positivity
    have h4 : 0 ≤ c2 * ‖U b a‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 h4]
  have hJ0 : 0 ≤ ∑ b, ∑ a, rho b a ^ k * ‖U b a‖ ^ 2 :=
    Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => by have := hr0 b a; positivity
  have hE0 : ∑ b, ∑ a, E₂ * ‖U b a‖ ^ 2 ≤ E₂ * ∑ a, w a := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hUc a) hE₂
  calc ∑ b, ∑ x, rho b x ^ k * ∑ j, ‖∑ a, U b a * ξ j a * C a x‖ ^ 2
      ≤ ∑ b, ∑ x, K * ∑ a, (c1 * rho b a ^ k + c2 * rho a x ^ k) * ‖U b a‖ ^ 2 *
          ‖C a x‖ ^ 2 / w a :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ => hpt b x
    _ = K * ∑ b, ∑ a, ∑ x, (c1 * rho b a ^ k + c2 * rho a x ^ k) * ‖U b a‖ ^ 2 *
          ‖C a x‖ ^ 2 / w a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ K * ∑ b, ∑ a, (c1 * (rho b a ^ k * ‖U b a‖ ^ 2) + c2 * (E₂ * ‖U b a‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ =>
          hA b a) hK
    _ = K * (c1 * (∑ b, ∑ a, rho b a ^ k * ‖U b a‖ ^ 2) + c2 * ∑ b, ∑ a, E₂ * ‖U b a‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hK
        · exact mul_le_mul_of_nonneg_right hc13 hJ0
        · exact mul_le_mul_of_nonneg_left hE0 hc20

/-- `(diag(d₁) M diag(d₂)) f = d₁ · M(d₂ f)`. -/
private lemma moment_dmd (d₁ d₂ : Site L → ℂ) (M : Matrix (Site L) (Site L) ℂ)
    (f : Site L → ℂ) (x : Site L) :
    ((diagonal d₁ * M * diagonal d₂) *ᵥ f) x = d₁ x * ∑ c, M x c * (d₂ c * f c) := by
  simp only [mulVec, dotProduct, Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The pairing term: with `W = U𝒱C`, `|∑_x ρ_bx^{2k'} Ū_bx W_bx| ≤ e_V A_C^{1/2}
∑_x (1 + ρ_bx)^{2k'}|U_bx|²`, from `‖ω𝒱ω⁻¹‖ ≤ e_V` and `‖ω⁻¹Cω‖² ≤ A_C`, `ω_x = (1 + ρ_xb)^{k'}`
(the pairing estimate of §40.6). -/
private lemma moment_pair_term (k' : ℕ) (V : Matrix (Site L) (Site L) ℂ)
    (CM : Matrix (Site L) (Site L) ℂ) {eV AC : ℝ} (heV : 0 ≤ eV) (hAC : 0 ≤ AC)
    (hr0 : ∀ a b, 0 ≤ rho a b) (hrs : ∀ a b, rho a b = rho b a)
    (hCs : ∀ a b, CM a b = CM b a) (hVs : ∀ a b, V a b = V b a)
    (hV : ∀ o, OpNormLe (diagonal (fun a => (((1 + rho a o) ^ k' : ℝ) : ℂ)) * V *
      diagonal (fun a => ((((1 + rho a o) ^ k')⁻¹ : ℝ) : ℂ))) eV)
    (hC : ∀ o (f : Site L → ℂ), ∑ x, ‖((diagonal (fun a => ((((1 + rho a o) ^ k')⁻¹ : ℝ) : ℂ)) *
      CM * diagonal (fun a => (((1 + rho a o) ^ k' : ℝ) : ℂ))) *ᵥ f) x‖ ^ 2 ≤
        AC * ∑ x, ‖f x‖ ^ 2) (b : Site L) :
    ‖∑ x, ((rho b x ^ (2 * k') : ℝ) : ℂ) * starRingEnd ℂ (U b x) *
        ∑ a, ∑ c, U b a * V a c * CM c x‖ ≤
      eV * Real.sqrt AC * ∑ x, (1 + rho b x) ^ (2 * k') * ‖U b x‖ ^ 2 := by
  set ω : Site L → ℝ := fun a => (1 + rho a b) ^ k' with hω
  have hω0 : ∀ a, 0 < ω a := fun a => pow_pos (by linarith [hr0 a b]) k'
  set f : Site L → ℂ := fun x => ((ω x : ℝ) : ℂ) * U b x with hf
  set g : Site L → ℂ := fun x => ((ω x)⁻¹ : ℝ) * (((rho b x ^ (2 * k') : ℝ) : ℂ) *
    starRingEnd ℂ (U b x)) with hg
  set M1 := diagonal (fun a => (((1 + rho a b) ^ k' : ℝ) : ℂ)) * V *
    diagonal (fun a => ((((1 + rho a b) ^ k')⁻¹ : ℝ) : ℂ)) with hM1
  set M2 := diagonal (fun a => ((((1 + rho a b) ^ k')⁻¹ : ℝ) : ℂ)) * CM *
    diagonal (fun a => (((1 + rho a b) ^ k' : ℝ) : ℂ)) with hM2
  set g' : Site L → ℂ := fun x => ((rho b x ^ (2 * k') : ℝ) : ℂ) * starRingEnd ℂ (U b x)
    with hg'
  have e1 : ∀ a, (M1 *ᵥ f) a = ((ω a : ℝ) : ℂ) * ∑ i, V a i * U b i := by
    intro a
    rw [hM1, moment_dmd]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ((ω i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hω0 i).ne'
    simp only [hf, hω] at h1 ⊢
    push_cast at h1 ⊢
    field_simp
  have e2 : ∀ a, (M2 *ᵥ g) a = (((ω a)⁻¹ : ℝ) : ℂ) * ∑ c, CM a c * g' c := by
    intro a
    rw [hM2, moment_dmd]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ((ω i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hω0 i).ne'
    simp only [hg, hg', hω] at h1 ⊢
    push_cast at h1 ⊢
    field_simp
  have hP : ∑ x, ((rho b x ^ (2 * k') : ℝ) : ℂ) * starRingEnd ℂ (U b x) *
      ∑ a, ∑ c, U b a * V a c * CM c x = ∑ c, (M1 *ᵥ f) c * (M2 *ᵥ g) c := by
    have h3 : ∀ c, (M1 *ᵥ f) c * (M2 *ᵥ g) c = ∑ a, ∑ x, V c a * U b a * (CM c x * g' x) := by
      intro c
      rw [e1, e2]
      have h1 : ((ω c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hω0 c).ne'
      have h4 : ((ω c : ℝ) : ℂ) * (∑ a, V c a * U b a) * ((((ω c)⁻¹ : ℝ) : ℂ) *
          ∑ x, CM c x * g' x) = (∑ a, V c a * U b a) * ∑ x, CM c x * g' x := by
        push_cast; field_simp
      rw [h4, Finset.sum_mul_sum]
    simp only [h3]
    calc ∑ x, ((rho b x ^ (2 * k') : ℝ) : ℂ) * starRingEnd ℂ (U b x) *
          ∑ a, ∑ c, U b a * V a c * CM c x
        = ∑ x, ∑ a, ∑ c, V c a * U b a * (CM c x * g' x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hVs a c, hCs c x, hg']
          ring
      _ = ∑ a, ∑ x, ∑ c, V c a * U b a * (CM c x * g' x) := Finset.sum_comm
      _ = ∑ a, ∑ c, ∑ x, V c a * U b a * (CM c x * g' x) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hP]
  have hf2 : ∑ x, ‖f x‖ ^ 2 = ∑ x, (1 + rho b x) ^ (2 * k') * ‖U b x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hω0 x), mul_pow]
    simp only [hω]
    rw [hrs x b, ← pow_mul, mul_comm k' 2]
  have hg2 : ∑ x, ‖g x‖ ^ 2 ≤ ∑ x, (1 + rho b x) ^ (2 * k') * ‖U b x‖ ^ 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hw := hω0 x
    rw [hg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw), abs_of_nonneg (pow_nonneg (hr0 b x) _),
      Complex.norm_conj, mul_pow, mul_pow]
    have hr := hr0 b x
    have e : ω x = (1 + rho b x) ^ k' := by simp only [hω]; rw [hrs x b]
    rw [e]
    have h1 : (rho b x ^ (2 * k')) ^ 2 ≤ ((1 + rho b x) ^ k') ^ 2 * (1 + rho b x) ^ (2 * k') := by
      rw [show (rho b x ^ (2 * k')) ^ 2 = rho b x ^ (4 * k') by ring,
        show ((1 + rho b x) ^ k') ^ 2 * (1 + rho b x) ^ (2 * k') = (1 + rho b x) ^ (4 * k') by ring]
      exact pow_le_pow_left₀ hr (by linarith) _
    have h0 : 0 < ((1 + rho b x) ^ k') ^ 2 := by positivity
    rw [inv_pow]
    calc (((1 + rho b x) ^ k') ^ 2)⁻¹ * ((rho b x ^ (2 * k')) ^ 2 * ‖U b x‖ ^ 2)
        ≤ (((1 + rho b x) ^ k') ^ 2)⁻¹ * ((((1 + rho b x) ^ k') ^ 2 * (1 + rho b x) ^ (2 * k')) *
          ‖U b x‖ ^ 2) := by gcongr
      _ = (1 + rho b x) ^ (2 * k') * ‖U b x‖ ^ 2 := by field_simp
  have h1 : Real.sqrt (∑ x, ‖(M1 *ᵥ f) x‖ ^ 2) ≤ eV * Real.sqrt (∑ x, ‖f x‖ ^ 2) := by
    rw [← Real.sqrt_sq heV, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hV b f)
  have h2 : Real.sqrt (∑ x, ‖(M2 *ᵥ g) x‖ ^ 2) ≤ Real.sqrt AC * Real.sqrt (∑ x, ‖g x‖ ^ 2) := by
    rw [← Real.sqrt_mul hAC]
    exact Real.sqrt_le_sqrt (hC b g)
  have hS0 : 0 ≤ ∑ x, (1 + rho b x) ^ (2 * k') * ‖U b x‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => by have := hr0 b x; positivity
  calc ‖∑ c, (M1 *ᵥ f) c * (M2 *ᵥ g) c‖
      ≤ Real.sqrt (∑ x, ‖(M1 *ᵥ f) x‖ ^ 2) * Real.sqrt (∑ x, ‖(M2 *ᵥ g) x‖ ^ 2) :=
        moment_cs_c _ _
    _ ≤ (eV * Real.sqrt (∑ x, ‖f x‖ ^ 2)) * (Real.sqrt AC * Real.sqrt (∑ x, ‖g x‖ ^ 2)) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (eV * Real.sqrt (∑ x, (1 + rho b x) ^ (2 * k') * ‖U b x‖ ^ 2)) *
          (Real.sqrt AC * Real.sqrt (∑ x, (1 + rho b x) ^ (2 * k') * ‖U b x‖ ^ 2)) := by
        rw [hf2]
        gcongr
    _ = _ := by
        rw [show ∀ p q r t : ℝ, p * r * (q * t) = p * q * (r * t) by intros; ring,
          Real.mul_self_sqrt hS0]

/-- The cross term: `|2∑_j Im u(j) Re(Ū Ξ(j))| ≤ e(|U|² + ∑_j|Ξ(j)|²)` when `∑_j|u(j)|² ≤ e²`. -/
private lemma moment_cross (u Ξ : Site L → ℂ) (U : ℂ) {e : ℝ} (he : 0 ≤ e)
    (hu : ∑ j, ‖u j‖ ^ 2 ≤ e ^ 2) :
    -(2 * ∑ j, (u j).im * (starRingEnd ℂ U * Ξ j).re) ≤ e * (‖U‖ ^ 2 + ∑ j, ‖Ξ j‖ ^ 2) := by
  have h1 : |∑ j, (u j).im * (starRingEnd ℂ U * Ξ j).re| ≤ ∑ j, ‖u j‖ * (‖U‖ * ‖Ξ j‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine mul_le_mul (Complex.abs_im_le_norm _) ?_ (abs_nonneg _) (norm_nonneg _)
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_conj]
  have h2 : ∑ j, ‖u j‖ * (‖U‖ * ‖Ξ j‖) ≤ ‖U‖ * (e * Real.sqrt (∑ j, ‖Ξ j‖ ^ 2)) := by
    have h3 : ∑ j, ‖u j‖ * ‖Ξ j‖ ≤ Real.sqrt (∑ j, ‖u j‖ ^ 2) * Real.sqrt (∑ j, ‖Ξ j‖ ^ 2) :=
      moment_cs _ _
    have h4 : Real.sqrt (∑ j, ‖u j‖ ^ 2) ≤ e := by
      rw [← Real.sqrt_sq he]; exact Real.sqrt_le_sqrt hu
    calc ∑ j, ‖u j‖ * (‖U‖ * ‖Ξ j‖) = ‖U‖ * ∑ j, ‖u j‖ * ‖Ξ j‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ‖U‖ * (e * Real.sqrt (∑ j, ‖Ξ j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right h4
            (Real.sqrt_nonneg _))) (norm_nonneg _)
  have h5 : Real.sqrt (∑ j, ‖Ξ j‖ ^ 2) ^ 2 = ∑ j, ‖Ξ j‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg ‖Ξ j‖)
  have h6 : 0 ≤ (‖U‖ - Real.sqrt (∑ j, ‖Ξ j‖ ^ 2)) ^ 2 := sq_nonneg _
  have h7 := (neg_abs_le (∑ j, (u j).im * (starRingEnd ℂ U * Ξ j).re))
  nlinarith [mul_nonneg he h6]

end Terms

/-! ### Symmetry, column and moment facts of a frozen state -/

section Facts

variable (d : RespData L)

/-- `C` is symmetric when `G` is. -/
private lemma moment_C_symm (hsym : ∀ a b, d.G a b = d.G b a) (a b : Site L) :
    d.C a b = d.C b a := by
  simp only [RespData.C, of_apply, hsym a b]
  ring

/-- `𝒱 = diag(v) + B` is symmetric when `G` is. -/
private lemma moment_Vc_symm (hsym : ∀ a b, d.G a b = d.G b a) (a b : Site L) :
    d.Vc a b = d.Vc b a := by
  have hC := moment_C_symm d hsym
  simp only [RespData.Vc, RespData.B, Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, diagonal_apply, hC a b]
  congr 1
  · by_cases h : a = b
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- The moment of a row of `C`: `∑_x ρ_ax^k|C_ax|² ≤ (K_m K_P)^{1/2} βy_a²` from the first moment
of `|Q|` (the bound `E₂` of §40.6). -/
private lemma moment_rowC (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (n k : ℕ)
    (hp : 2 * k + 4 ≤ 4 * n) {Km KP : ℝ} (hKm0 : 0 ≤ Km)
    (hKm : ∀ a, ∑ b, (1 + d.rho a b) ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2 ≤
      Km * (d.h * d.y a ^ 2))
    (hKP : ∀ a, ∑ b, d.mass b * (1 / (1 + d.rho a b) ^ 4) ≤ KP) (a : Site L) :
    ∑ x, d.rho a x ^ k * ‖d.C a x‖ ^ 2 ≤ Real.sqrt (Km * KP) * (d.β * d.y a ^ 2) := by
  have h1 := moment_mom1 d hm hβ hy n k hp hKm0 hKm hKP a
  calc ∑ x, d.rho a x ^ k * ‖d.C a x‖ ^ 2
      ≤ ∑ x, d.β * d.y a * (‖analyticQ d.G d.β a x‖ * d.y x * (1 + d.rho a x) ^ k) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [moment_normC_sq d hy, moment_normQ d hβ.le]
        have h2 : d.rho a x ^ k ≤ (1 + d.rho a x) ^ k :=
          pow_le_pow_left₀ (moment_rho_nonneg d a x) (by linarith) k
        have h3 : 0 ≤ d.β ^ 2 * d.y a * d.y x * ‖d.G a x‖ ^ 2 := by
          have := hy a; have := hy x; positivity
        calc d.rho a x ^ k * (d.β ^ 2 * d.y a * d.y x * ‖d.G a x‖ ^ 2)
            ≤ (1 + d.rho a x) ^ k * (d.β ^ 2 * d.y a * d.y x * ‖d.G a x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h2 h3
          _ = _ := by ring
    _ = d.β * d.y a * ∑ x, ‖analyticQ d.G d.β a x‖ * d.y x * (1 + d.rho a x) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ d.β * d.y a * (d.y a * Real.sqrt (Km * KP)) :=
        mul_le_mul_of_nonneg_left h1 (by have := hy a; positivity)
    _ = _ := by ring

end Facts

/-! ### The moment bound -/

/-- (40.13) [ct:moment]: where the tests hold and `K ≥ K₀`, `𝔇J ≤ −J + C_*`. -/
theorem ct_moment (q : ℝ) (k n : ℕ) (C₀ Cn κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1)
    (hk : Even k ∧ 12 ≤ k ∧ 4 * ((1 - q)⁻¹) ^ 2 + 4 < (k : ℝ) / 2) (hn : k + 20 ≤ n)
    (hC : 0 < C₀ ∧ 0 < Cn) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Cst K₀ : ℝ, 0 < Cst ∧ ∀ (L : ℕ) [NeZero L] (Y E δ γ env : ℝ) (v₀ a : Site L → ℝ)
      (G : CellGrid L) (Z : Site L → ℝ) (s : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s →
      K₀ ≤ 1 / γ → (∀ x, 0 ≤ a x) →
      CtRegTests (ctSt Y E δ γ v₀ a s Z) q env C₀ Cn n G →
      G.Comparable κm κp (ellOf (ctSt Y E δ γ v₀ a s Z)) →
      1 / (ctSt Y E δ γ v₀ a s Z).h ≤ (L : ℝ) ^ 2 →
      ctGen Y E δ γ v₀ a (fun d => ctJ k d (ctTwo Y δ a d)) Z s ≤
        -ctJ k (ctSt Y E δ γ v₀ a s Z) (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z)) + Cst := by
  obtain ⟨Cd, hCd0, hCd⟩ := ct_drift q k n C₀ Cn κm κp hq ⟨hk.1, hk.2.1⟩ hn hC hκ
  obtain ⟨Cj, hCj0, hCj⟩ := ct_joint q k n C₀ Cn κm κp hq ⟨hk.1, hk.2.1⟩ hn hC hκ
  obtain ⟨k', hk'⟩ := hk.1
  have hk2 : k = 2 * k' := by omega
  have hk0 : 0 < k := by have := hk.2.1; omega
  have hκp0 : 0 ≤ κp := hκ.1.le.trans hκ.2
  have hC₀ := hC.1
  have hCn := hC.2
  set μ := min κm 1 with hμ
  have hμ0 : 0 < μ := lt_min hκ.1 one_pos
  set KP := 16 * (1 + κp) ^ 4 * C₀ ^ 2 / μ ^ 2 with hKP
  set Km := 2 ^ (4 * n) * Cn with hKm
  set Λ := 16 * (1 + κp) ^ 4 / μ ^ 2 with hΛ
  set AC := Λ * ((1 + κp) ^ (4 * k' + 2) * Real.sqrt KP * Cn ^ 2 * C₀) with hAC
  set E2 := Real.sqrt (Km * KP) with hE2
  set E1 := C₀ ^ 2 / μ ^ 2 with hE1
  set Kq := (1 - q)⁻¹ ^ 2 with hKq
  set c2 := (1 + (k : ℝ)) ^ k with hc2
  set Cst := 4 / 3 * (Kq * (c2 * (E2 * E1))) + 1 with hCst
  set K₀ := 9 * Cd + (Cd * (1 + 2 * Real.sqrt AC * Cj)) ^ 2 + 1 with hK₀
  have hKP0 : 0 ≤ KP := by positivity
  have hKm0 : 0 ≤ Km := by positivity
  have hAC0 : 0 ≤ AC := by positivity
  have hE20 : 0 ≤ E2 := Real.sqrt_nonneg _
  have hE10 : 0 ≤ E1 := by positivity
  have hKq0 : 0 ≤ Kq := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  refine ⟨Cst, K₀, by positivity, ?_⟩
  intro L _ Y E δ γ env v₀ a G Z s hY hδ hγ hγ1 hs hK ha hT hG hhL
  set d := ctSt Y E δ γ v₀ a s Z with hd
  obtain ⟨hv, hVo, -, hξ, hu, -⟩ :=
    hCd L Y E δ γ s env (v₀ + Y⁻¹ • Z) a G hY hδ hγ hγ1 hs ha hT hG hhL
  have hjt := hCj L Y E δ γ s env (v₀ + Y⁻¹ • Z) a G hY hδ hγ hγ1 hs ha hT hG hhL
  have hcol := (ct_full Y E δ γ s (v₀ + Y⁻¹ • Z) a hY hδ hγ ha).2.2.2.2
  change ∀ x, ∑ i, ‖ctTwo Y δ a d i (Sum.inl x)‖ ^ 2 = d.β * d.y x ^ 2 at hcol
  change (∑ x, d.β * d.y x ^ 2 * ctHsq k d (ctTwo Y δ a d) x) +
      ∑ b, ∑ x, (1 + d.rho b x) ^ k * ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 ≤
    Cj * d.β * (L : ℝ) ^ 2 * (1 + ctJ k d (ctTwo Y δ a d)) at hjt
  change ∀ x, ‖d.v x‖ ≤ Cd * d.m ^ (-(1 / 2 : ℝ)) at hv
  change ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ Cd / d.m at hu
  change ∀ b : Site L → ℂ, ∑ j, ‖∑ x, b x * d.ξ j x‖ ^ 2 ≤
    (1 - q)⁻¹ ^ 2 * ∑ x, ‖b x‖ ^ 2 / (d.β * d.y x ^ 2) at hξ
  obtain ⟨hQ, henv, hcellν, hJ, hCW⟩ := hT
  have hy : ∀ x, 0 < d.y x := fun x => (henv x).1
  have hsym : ∀ i j, d.G i j = d.G j i := fun i j =>
    ((regResponse_facts Y E δ γ v₀ a hY hδ hγ ha (Z, s)).2.2.2.1 j i)
  have hm : 0 < d.m := by
    change 0 < 1 / γ
    positivity
  have hβ : 0 < d.β := by
    change 0 < remVar γ s
    unfold remVar
    positivity
  have hh : 0 < d.h := div_pos hβ hm
  have hh1 : d.h ≤ 1 := by
    change remVar γ s / (1 / γ) ≤ 1
    unfold remVar
    have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he0 : 0 < Real.exp (-s) := Real.exp_pos _
    rw [div_div_eq_mul_div, div_one]
    calc γ * Real.exp (-s) * γ ≤ γ * 1 * γ := by gcongr
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  have hmr : d.m ^ (-(1 / 2 : ℝ)) = Real.sqrt γ := by
    rw [show d.m = 1 / γ from rfl, Real.rpow_neg (by positivity), one_div,
      Real.inv_rpow hγ.le, inv_inv, Real.sqrt_eq_rpow]
  set e1 := Cd * Real.sqrt γ with he1
  set e2 := Real.sqrt Cd * Real.sqrt γ with he2
  have he10 : 0 ≤ e1 := by positivity
  have he20 : 0 ≤ e2 := by positivity
  have hγK : γ * K₀ ≤ 1 := by
    have := (le_div_iff₀ hγ).1 hK
    linarith
  have he2s : e2 ^ 2 = Cd * γ := by
    rw [he2, mul_pow, Real.sq_sqrt hCd0.le, Real.sq_sqrt hγ.le]
  have hγK' : γ * K₀ = 9 * (Cd * γ) + γ * (Cd * (1 + 2 * Real.sqrt AC * Cj)) ^ 2 + γ := by
    rw [hK₀]; ring
  have hX0 : 0 ≤ γ * (Cd * (1 + 2 * Real.sqrt AC * Cj)) ^ 2 := by positivity
  have he23 : e2 ≤ 1 / 3 := by
    have h2 : e2 ^ 2 ≤ (1 / 3) ^ 2 := by rw [he2s]; linarith
    exact (pow_le_pow_iff_left₀ he20 (by norm_num) two_ne_zero).1 h2
  have he1A : e1 * (1 + 2 * Real.sqrt AC * Cj) ≤ 1 := by
    have h2 : γ * (Cd * (1 + 2 * Real.sqrt AC * Cj)) ^ 2 ≤ 1 := by
      have : 0 ≤ 9 * (Cd * γ) := by positivity
      linarith
    have h3 : (e1 * (1 + 2 * Real.sqrt AC * Cj)) ^ 2 ≤ 1 ^ 2 := by
      rw [he1, show (Cd * Real.sqrt γ * (1 + 2 * Real.sqrt AC * Cj)) ^ 2 =
        Real.sqrt γ ^ 2 * (Cd * (1 + 2 * Real.sqrt AC * Cj)) ^ 2 by ring, Real.sq_sqrt hγ.le]
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).1 h3
  -- the cell, planar and moment bounds
  have hcm := moment_cellmass d G C₀ hh hcellν
  have hKPb : ∀ a, ∑ b, d.mass b * (1 / (1 + d.rho a b) ^ 4) ≤ KP :=
    moment_planar d G hκ.1 hκp0 hh hh1 hhL hG C₀ hcm
  have hKmb : ∀ a, ∑ b, (1 + d.rho a b) ^ (4 * n) * ‖analyticQ d.G d.β a b‖ ^ 2 ≤
      Km * (d.h * d.y a ^ 2) := fun a =>
    (moment_mom2 d hm hβ hy n a).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hJ (by positivity)) (by have := hy a; positivity))
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  obtain ⟨hℓ0, hℓL, -⟩ := moment_ell d hh hhL
  have hAC' : ∀ o (f : Site L → ℂ),
      ∑ x, ‖((diagonal (fun a => ((((1 + d.rho a o) ^ k')⁻¹ : ℝ) : ℂ)) * d.C *
        diagonal (fun a => (((1 + d.rho a o) ^ k' : ℝ) : ℂ))) *ᵥ f) x‖ ^ 2 ≤
        AC * ∑ x, ‖f x‖ ^ 2 := fun o =>
    moment_weightC d G hc k' n (by omega) hκp0 hC₀.le hCn.le
      (fun b b' h => moment_cell_rho d G hh hhL hG b b' h) hcm hKPb
      (fun x => moment_cellsum d G hκ.1 hκp0 hh hh1 hhL hG x)
      (fun I => moment_cell_nonempty G hG hℓ0.le hℓL I) hCW o
  have hV : ∀ o, OpNormLe (diagonal (fun a => (((1 + d.rho a o) ^ k' : ℝ) : ℂ)) * d.Vc *
      diagonal (fun a => ((((1 + d.rho a o) ^ k')⁻¹ : ℝ) : ℂ))) e1 := by
    intro o
    have h := hVo o 1 (by simp)
    change OpNormLe (diagonal (fun b => ((((1 + d.rho b o) ^ ((1 : ℝ) * k / 2) : ℝ)) : ℂ)) *
      d.Vc * diagonal (fun b => ((((1 + d.rho b o) ^ (-((1 : ℝ) * k / 2)) : ℝ)) : ℂ)))
      (Cd * d.m ^ (-(1 / 2 : ℝ))) at h
    have e3 : ∀ b, (1 + d.rho b o) ^ ((1 : ℝ) * k / 2) = (1 + d.rho b o) ^ k' := by
      intro b
      rw [show (1 : ℝ) * k / 2 = (k' : ℝ) by rw [hk2]; push_cast; ring, Real.rpow_natCast]
    have e4 : ∀ b, (1 + d.rho b o) ^ (-((1 : ℝ) * k / 2)) = ((1 + d.rho b o) ^ k')⁻¹ := by
      intro b
      rw [Real.rpow_neg (by linarith [moment_rho_nonneg d b o]), e3]
    simp only [e3, e4, hmr] at h
    exact h
  have hE : ∀ a', ∑ x, d.rho a' x ^ k * ‖d.C a' x‖ ^ 2 ≤ E2 * (d.β * d.y a' ^ 2) := fun a' =>
    moment_rowC d hm hβ hy n k (by omega) hKm0 hKmb hKPb a'
  -- the column facts
  have hTC : ∀ a' x, ‖ctTwo Y δ a d (Sum.inl a') (Sum.inl x)‖ ^ 2 = ‖d.C a' x‖ ^ 2 := by
    intro a' x
    rw [moment_normC_sq d hy]
    simp only [ctTwo, twoW, twoSite, of_apply, Sum.elim_inl, id, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg hβ.le (hy a').le),
      Real.sq_sqrt (mul_nonneg hβ.le (hy x).le)]
    ring
  have hcol2 : ∀ x, (∑ a', ‖d.C a' x‖ ^ 2) +
      ∑ b, ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 = d.β * d.y x ^ 2 := by
    intro x
    rw [← hcol x, Fintype.sum_sum_type]
    simp only [hTC]
  have hCc : ∀ a', ∑ x, ‖d.C a' x‖ ^ 2 ≤ d.β * d.y a' ^ 2 := by
    intro a'
    rw [← hcol2 a', Finset.sum_congr rfl fun x _ => by rw [moment_C_symm d hsym a' x]]
    have : 0 ≤ ∑ b, ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl a')‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hUc : ∀ a', ∑ b, ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl a')‖ ^ 2 ≤ d.β * d.y a' ^ 2 := by
    intro a'
    rw [← hcol2 a']
    have : 0 ≤ ∑ x, ‖d.C x a'‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hw : ∑ a', d.β * d.y a' ^ 2 ≤ E1 * (d.β * (L : ℝ) ^ 2) := by
    have h1 := moment_total d G hκ.1 hh hhL hG C₀ hcm
    have h2 : ∑ a', d.β * d.y a' ^ 2 = d.m * ∑ b, d.mass b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => (moment_mass_m d hm b).symm
    rw [h2]
    calc d.m * ∑ b, d.mass b ≤ d.m * (C₀ ^ 2 * (d.h * (L : ℝ) ^ 2) / μ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hm.le
      _ = E1 * (d.β * (L : ℝ) ^ 2) := by
          rw [hE1]
          simp only [RespData.h]
          field_simp
  -- the noise and pairing terms
  have hN := moment_noise_term d.rho (fun b x => ctTwo Y δ a d (Sum.inr b) (Sum.inl x)) d.C d.ξ
    (fun a' => d.β * d.y a' ^ 2) k hk0 hKq0 (moment_rho_nonneg d) (moment_rho_tri d)
    (fun a' => by have := hy a'; positivity) hξ hCc hUc hE hE20
  have hP : ∀ b, ‖∑ x, ((d.rho b x ^ k : ℝ) : ℂ) *
      starRingEnd ℂ (ctTwo Y δ a d (Sum.inr b) (Sum.inl x)) *
        ∑ a', ∑ c, ctTwo Y δ a d (Sum.inr b) (Sum.inl a') * d.Vc a' c * d.C c x‖ ≤
      e1 * Real.sqrt AC * ∑ x, (1 + d.rho b x) ^ k *
        ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 := by
    intro b
    have h := moment_pair_term d.rho (fun b x => ctTwo Y δ a d (Sum.inr b) (Sum.inl x)) k' d.Vc
      d.C he10 hAC0 (moment_rho_nonneg d) (moment_rho_comm d) (moment_C_symm d hsym)
      (moment_Vc_symm d hsym) hV hAC' b
    rw [← hk2] at h
    exact h
  have hgen := moment_gen_U Y E δ γ v₀ a hY hδ hγ ha k Z s
  rw [← hd] at hgen
  set T := ctTwo Y δ a d with hTdef
  -- the pointwise bound of the generator
  have hpt : ∀ b x, d.rho b x ^ k *
      ((-(k / 2 : ℝ) + (d.v x).im) * ‖T (Sum.inr b) (Sum.inl x)‖ ^ 2 +
        2 * (starRingEnd ℂ (T (Sum.inr b) (Sum.inl x)) *
          ∑ a', ∑ c, T (Sum.inr b) (Sum.inl a') * d.Vc a' c * d.C c x).re +
        (∑ j, ‖∑ a', T (Sum.inr b) (Sum.inl a') * d.ξ j a' * d.C a' x‖ ^ 2) -
        2 * ∑ j, (d.u j x).im * (starRingEnd ℂ (T (Sum.inr b) (Sum.inl x)) *
          ∑ a', T (Sum.inr b) (Sum.inl a') * d.ξ j a' * d.C a' x).re) ≤
      (-(k / 2 : ℝ) + e1 + e2) * (d.rho b x ^ k * ‖T (Sum.inr b) (Sum.inl x)‖ ^ 2) +
        (1 + e2) * (d.rho b x ^ k *
          ∑ j, ‖∑ a', T (Sum.inr b) (Sum.inl a') * d.ξ j a' * d.C a' x‖ ^ 2) +
        2 * (((d.rho b x ^ k : ℝ) : ℂ) * starRingEnd ℂ (T (Sum.inr b) (Sum.inl x)) *
          ∑ a', ∑ c, T (Sum.inr b) (Sum.inl a') * d.Vc a' c * d.C c x).re := by
    intro b x
    have hr : 0 ≤ d.rho b x ^ k := pow_nonneg (moment_rho_nonneg d b x) k
    have hvx : (d.v x).im ≤ e1 := by
      have := (le_abs_self _).trans ((Complex.abs_im_le_norm (d.v x)).trans (hv x))
      rwa [hmr] at this
    have hux : ∑ j, ‖d.u j x‖ ^ 2 ≤ e2 ^ 2 := by
      rw [he2s]
      refine (hu x).trans (le_of_eq ?_)
      rw [show d.m = 1 / γ from rfl]
      field_simp
    have hX := moment_cross (fun j => d.u j x)
      (fun j => ∑ a', T (Sum.inr b) (Sum.inl a') * d.ξ j a' * d.C a' x)
      (T (Sum.inr b) (Sum.inl x)) he20 hux
    have hre : d.rho b x ^ k * (2 * (starRingEnd ℂ (T (Sum.inr b) (Sum.inl x)) *
        ∑ a', ∑ c, T (Sum.inr b) (Sum.inl a') * d.Vc a' c * d.C c x).re) =
        2 * (((d.rho b x ^ k : ℝ) : ℂ) * starRingEnd ℂ (T (Sum.inr b) (Sum.inl x)) *
          ∑ a', ∑ c, T (Sum.inr b) (Sum.inl a') * d.Vc a' c * d.C c x).re := by
      rw [mul_assoc ((d.rho b x ^ k : ℝ) : ℂ), Complex.re_ofReal_mul]
      ring
    rw [← hre]
    have hT2 := sq_nonneg ‖T (Sum.inr b) (Sum.inl x)‖
    have h1 : (-(k / 2 : ℝ) + (d.v x).im) * ‖T (Sum.inr b) (Sum.inl x)‖ ^ 2 ≤
        (-(k / 2 : ℝ) + e1) * ‖T (Sum.inr b) (Sum.inl x)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hT2
    have h2 := mul_le_mul_of_nonneg_left (add_le_add h1 hX) hr
    linear_combination h2
  -- the summed bound
  set Jsum := ∑ b, ∑ x, d.rho b x ^ k * ‖T (Sum.inr b) (Sum.inl x)‖ ^ 2 with hJsum
  set Ntot := ∑ b, ∑ x, d.rho b x ^ k *
    ∑ j, ‖∑ a', T (Sum.inr b) (Sum.inl a') * d.ξ j a' * d.C a' x‖ ^ 2 with hNtot
  set Pj := ∑ b, ∑ x, (1 + d.rho b x) ^ k * ‖T (Sum.inr b) (Sum.inl x)‖ ^ 2 with hPj
  set X := d.β * (L : ℝ) ^ 2 with hXdef
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hX : 0 < X := by positivity
  have hsum : X * ctGen Y E δ γ v₀ a (fun d => ctJ k d (ctTwo Y δ a d)) Z s ≤
      (-(k / 2 : ℝ) + e1 + e2) * Jsum + (1 + e2) * Ntot + 2 * (e1 * Real.sqrt AC * Pj) := by
    rw [hgen]
    calc _ ≤ ∑ b, ∑ x, ((-(k / 2 : ℝ) + e1 + e2) *
            (d.rho b x ^ k * ‖T (Sum.inr b) (Sum.inl x)‖ ^ 2) +
          (1 + e2) * (d.rho b x ^ k *
            ∑ j, ‖∑ a', T (Sum.inr b) (Sum.inl a') * d.ξ j a' * d.C a' x‖ ^ 2) +
          2 * (((d.rho b x ^ k : ℝ) : ℂ) * starRingEnd ℂ (T (Sum.inr b) (Sum.inl x)) *
            ∑ a', ∑ c, T (Sum.inr b) (Sum.inl a') * d.Vc a' c * d.C c x).re) :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ => hpt b x
      _ = (-(k / 2 : ℝ) + e1 + e2) * Jsum + (1 + e2) * Ntot +
          2 * ∑ b, (∑ x, ((d.rho b x ^ k : ℝ) : ℂ) *
            starRingEnd ℂ (T (Sum.inr b) (Sum.inl x)) *
            ∑ a', ∑ c, T (Sum.inr b) (Sum.inl a') * d.Vc a' c * d.C c x).re := by
          simp only [hJsum, hNtot, Finset.mul_sum, Finset.sum_add_distrib, Complex.re_sum]
      _ ≤ _ := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (zero_le_two (α := ℝ)))
          rw [hPj, Finset.mul_sum]
          exact Finset.sum_le_sum fun b _ => (Complex.re_le_norm _).trans (hP b)
  -- the final absorption
  have hJ0 : 0 ≤ ctJ k d T := by
    unfold ctJ
    exact div_nonneg (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (pow_nonneg (moment_rho_nonneg d b x) k) (sq_nonneg _)) hX.le
  have hJX : Jsum = ctJ k d T * X := by
    unfold ctJ
    rw [div_mul_cancel₀ _ hX.ne']
  have hPjb : Pj ≤ Cj * X * (1 + ctJ k d T) := by
    have h0 : 0 ≤ ∑ x, d.β * d.y x ^ 2 * ctHsq k d T x := by
      refine Finset.sum_nonneg fun x _ => mul_nonneg (by have := hy x; positivity) ?_
      unfold ctHsq
      have : 0 ≤ (d.β * d.y x ^ 2)⁻¹ * ∑ i, d.rho (twoSite i) x ^ k * ‖T i (Sum.inl x)‖ ^ 2 :=
        mul_nonneg (by have := hy x; positivity) (Finset.sum_nonneg fun i _ =>
          mul_nonneg (pow_nonneg (moment_rho_nonneg d _ x) k) (sq_nonneg _))
      linarith
    have : Cj * d.β * (L : ℝ) ^ 2 * (1 + ctJ k d T) = Cj * X * (1 + ctJ k d T) := by
      rw [hXdef]; ring
    linarith
  have hNb : Ntot ≤ Kq * (3 * Jsum + c2 * (E2 * (E1 * X))) := by
    refine hN.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hw hE20) hc20)) hKq0)
  have hcoef : -(k / 2 : ℝ) + e1 + e2 + 3 * ((1 + e2) * Kq) + 2 * (e1 * Real.sqrt AC * Cj) ≤
      -1 := by
    have h1 : e2 * Kq ≤ 1 / 3 * Kq := mul_le_mul_of_nonneg_right he23 hKq0
    have h2 := hk.2.2
    linear_combination h1 * 3 + he1A + he23 + h2
  have hB : (1 + e2) * (Kq * (c2 * (E2 * E1))) + 2 * (e1 * Real.sqrt AC * Cj) ≤ Cst := by
    have h0 : 0 ≤ Kq * (c2 * (E2 * E1)) := by positivity
    have h1 : e2 * (Kq * (c2 * (E2 * E1))) ≤ 1 / 3 * (Kq * (c2 * (E2 * E1))) :=
      mul_le_mul_of_nonneg_right he23 h0
    have h2 : 0 ≤ e1 := he10
    rw [hCst]
    linear_combination h1 + he1A + h2
  set J := ctJ k d T with hJdef
  have hmain : X * ctGen Y E δ γ v₀ a (fun d => ctJ k d (ctTwo Y δ a d)) Z s ≤
      X * (-J + Cst) := by
    have h1 : (1 + e2) * Ntot ≤ (1 + e2) * (Kq * (3 * Jsum + c2 * (E2 * (E1 * X)))) :=
      mul_le_mul_of_nonneg_left hNb (by linarith)
    have h2 : 2 * (e1 * Real.sqrt AC * Pj) ≤ 2 * (e1 * Real.sqrt AC * (Cj * X * (1 + J))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPjb (by positivity)) zero_le_two
    have h3 : (-(k / 2 : ℝ) + e1 + e2 + 3 * ((1 + e2) * Kq) + 2 * (e1 * Real.sqrt AC * Cj)) *
        (J * X) ≤ -1 * (J * X) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    have h4 : ((1 + e2) * (Kq * (c2 * (E2 * E1))) + 2 * (e1 * Real.sqrt AC * Cj)) * X ≤
        Cst * X := mul_le_mul_of_nonneg_right hB hX.le
    rw [hJX] at h1 hsum
    linear_combination hsum + h1 + h2 + h3 + h4
  exact le_of_mul_le_mul_left hmain hX

end Anderson2D.Native
