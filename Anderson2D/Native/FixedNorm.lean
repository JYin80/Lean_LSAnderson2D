module

public import Anderson2D.Native.Root
public import Anderson2D.Native.Shift
public import Anderson2D.Flow.BaseRoot
public import Anderson2D.Flow.Root
public import Anderson2D.Flow.Entrance

/-!
# The transfer (40.5) and the form comparison under a real shift

The cell and row identities that move the weighted norms between the scaled matrix and the
resolvent, and the passage of the form bounds (9.1) to the root shifted by a small real diagonal.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

section Identities

variable {l : ℕ} [NeZero l]

private lemma fn_rpow_four (z : ℝ) : z ^ (4 : ℝ) = z ^ (4 : ℕ) := by
  rw [← Real.rpow_natCast]; norm_num

private lemma fn_sqrt_four (t : ℝ) (ht : 0 ≤ t) : Real.sqrt t ^ 4 = t ^ 2 := by
  calc Real.sqrt t ^ 4 = (Real.sqrt t ^ 2) ^ 2 := by ring
    _ = t ^ 2 := by rw [Real.sq_sqrt ht]

/-- (40.5), cell form (F1): `‖[W]Cx‖_{4,c} = ‖[W]βG[√y]x‖_{4,h}` and
`‖x‖_{4/3,c} = ‖[√y]x‖_{4/3,h}`. -/
theorem ct_fixednorm_cell {l : ℕ} [NeZero l] (d : RespData l) (hy : ∀ a, 0 < d.y a)
    (hβ : 0 < d.β) (hm : 0 < d.m) (W : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 4 d.mass (fun a => (W a : ℂ) * (d.C *ᵥ x) a) =
        wNorm 4 (fun _ => d.h) (fun a => (W a : ℂ) *
          (((d.β : ℂ) • d.G) *ᵥ fun b => (Real.sqrt (d.y b) : ℂ) * x b) a) ∧
      wNorm (4 / 3) d.mass x =
        wNorm (4 / 3) (fun _ => d.h) (fun b => (Real.sqrt (d.y b) : ℂ) * x b) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hCx : ∀ a, (d.C *ᵥ x) a = (Real.sqrt (d.y a) : ℂ) *
      (((d.β : ℂ) • d.G) *ᵥ fun b => (Real.sqrt (d.y b) : ℂ) * x b) a := by
    intro a
    simp only [mulVec, dotProduct, RespData.C, of_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  constructor
  · unfold wNorm
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [hCx a]
    set N : ℝ := ‖(W a : ℂ) * (((d.β : ℂ) • d.G) *ᵥ fun b => (Real.sqrt (d.y b) : ℂ) * x b) a‖
      with hN
    have h1 : ‖(W a : ℂ) * ((Real.sqrt (d.y a) : ℂ) * (((d.β : ℂ) • d.G) *ᵥ fun b =>
        (Real.sqrt (d.y b) : ℂ) * x b) a)‖ = Real.sqrt (d.y a) * N := by
      rw [hN, show ∀ u v w : ℂ, u * (v * w) = v * (u * w) from fun u v w => by ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [h1, fn_rpow_four, fn_rpow_four, mul_pow, fn_sqrt_four _ (hy a).le]
    have e : (1 : ℝ) - 4 / 2 = -1 := by norm_num
    rw [e, Real.rpow_neg_one, Real.rpow_neg_one, RespData.mass]
    have := (hy a).ne'
    have := hh.ne'
    field_simp
  · unfold wNorm
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    have e : (1 : ℝ) - 4 / 3 / 2 = 1 / 3 := by norm_num
    rw [e, RespData.mass, Real.mul_rpow hh.le (sq_nonneg _), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
    have e2 : (d.y a ^ 2) ^ (1 / 3 : ℝ) = Real.sqrt (d.y a) ^ (4 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hy a).le, ← Real.rpow_natCast, ← Real.rpow_mul (hy
          a).le]
      norm_num
    rw [e2]; ring


/-- (40.5), row form (F2): `‖[W]βGe_x‖_{4,h}⁴ = (βy_x)² ∑_a c_a|W_aΦ_{ax}|⁴`. -/
theorem ct_fixednorm_row {l : ℕ} [NeZero l] (d : RespData l) (hy : ∀ a, 0 < d.y a)
    (hβ : 0 < d.β) (hm : 0 < d.m) (W : Site l → ℝ) (x : Site l) :
    wNorm 4 (fun _ => d.h) (fun a => (W a : ℂ) * ((d.β : ℂ) * d.G a x)) ^ (4 : ℕ) =
      (d.β * d.y x) ^ 2 * ∑ a, d.mass a * ‖(W a : ℂ) * d.Phi a x‖ ^ 4 := by
  have hh : 0 < d.h := div_pos hβ hm
  have hmh : d.β = d.m * d.h := by
    rw [RespData.h]; field_simp
  have hS : 0 ≤ ∑ a, d.h ^ (1 - (4 : ℝ) / 2) * ‖(W a : ℂ) * ((d.β : ℂ) * d.G a x)‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg hh.le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS,
    show (1 / (4 : ℝ)) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hya := hy a
  have hyx := hy x
  have hca : 0 < d.mass a := mul_pos hh (pow_pos hya 2)
  have hcx : 0 < d.mass x := mul_pos hh (pow_pos hyx 2)
  have hsq : 0 < d.m * d.mass a * d.mass x := mul_pos (mul_pos hm hca) hcx
  have hnC : ‖d.C a x‖ = d.β * Real.sqrt (d.y a) * ‖d.G a x‖ * Real.sqrt (d.y x) := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnP : ‖d.Phi a x‖ = ‖d.C a x‖ / Real.sqrt (d.m * d.mass a * d.mass x) := by
    rw [RespData.Phi, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnW : ‖(W a : ℂ) * ((d.β : ℂ) * d.G a x)‖ = |W a| * (d.β * ‖d.G a x‖) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hβ.le]
  have hnW2 : ‖(W a : ℂ) * d.Phi a x‖ = |W a| * ‖d.Phi a x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [fn_rpow_four, hnW, hnW2, hnP, hnC]
  simp only [mul_pow, div_pow, fn_sqrt_four _ hsq.le, fn_sqrt_four _ hya.le,
    fn_sqrt_four _ hyx.le]
  have e : (1 : ℝ) - 4 / 2 = -1 := by norm_num
  rw [e, Real.rpow_neg_one]
  simp only [RespData.mass]
  rw [hmh]
  have := hh.ne'
  have := hm.ne'
  field_simp

end Identities


section Degree

variable {l : ℕ} [NeZero l]

/-- In one coordinate of a comparable grid, the labels within cyclic distance one of a site of the
cell `i` are `i` and the labels just before and just after the arc of `i`. -/
private lemma fn_arc_nbr {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
    (hA : ArcComparable cz κm κp ℓ) (i : Fin k) :
    ∃ i₁ i₂ : Fin k, ∀ s t : ZMod l, cz s = i → cyclicDist s t ≤ 1 →
      cz t = i ∨ cz t = i₁ ∨ cz t = i₂ := by
  obtain ⟨a, len, hlen0, hlenl, hcz, -, -⟩ := hA i
  refine ⟨cz (a - 1), cz (a + (len : ZMod l)), fun s t hs hst => ?_⟩
  have hu : (s - a).val < len := (hcz s).1 hs
  have hsa : s = a + (((s - a).val : ℕ) : ZMod l) := by
    rw [ZMod.natCast_zmod_val]; ring
  unfold cyclicDist at hst
  rcases le_or_gt (t - s).val 1 with h1 | h1
  · -- `t` is `s` or `s + 1`
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h0 | h0
    · left
      have : t - s = 0 := (ZMod.val_eq_zero _).1 h0
      have e : t = s := by linear_combination this
      rw [e]; exact hs
    · have e1 : t - s = 1 := by
        have := ZMod.natCast_zmod_val (t - s)
        rw [h0] at this
        simpa using this.symm
      have et : t = a + (((s - a).val + 1 : ℕ) : ZMod l) := by
        push_cast
        linear_combination e1 + hsa
      rcases Nat.lt_or_ge ((s - a).val + 1) len with h2 | h2
      · left
        rw [hcz t, et, add_sub_cancel_left, ZMod.val_natCast]
        rw [Nat.mod_eq_of_lt (by omega)]
        exact h2
      · right; right
        have : (s - a).val + 1 = len := by omega
        rw [et, this]
  · have h2 : (s - t).val ≤ 1 := by
      have := min_le_iff.1 hst
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h0 | h0
    · left
      have : s - t = 0 := (ZMod.val_eq_zero _).1 h0
      have e : t = s := by linear_combination -this
      rw [e]; exact hs
    · have e1 : s - t = 1 := by
        have := ZMod.natCast_zmod_val (s - t)
        rw [h0] at this
        simpa using this.symm
      have et : t = s - 1 := by linear_combination -e1
      rcases Nat.eq_zero_or_pos (s - a).val with h3 | h3
      · right; left
        have : s = a := by
          have := (ZMod.val_eq_zero _).1 h3
          linear_combination this
        rw [et, this]
      · left
        have et2 : t = a + (((s - a).val - 1 : ℕ) : ZMod l) := by
          rw [Nat.cast_sub h3, et]
          push_cast
          linear_combination hsa
        rw [hcz t, et2, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega

omit [NeZero l] in
/-- `torusDist` is symmetric. -/
private lemma fn_torusDist_comm (a b : Site l) : torusDist a b = torusDist b a := by
  simp only [torusDist, cyclicDist, min_comm (a.1 - b.1).val, min_comm (a.2 - b.2).val]

omit [NeZero l] in
/-- Adjacency of cells is symmetric. -/
private lemma fn_adj_symm (Gr : CellGrid l) {I I' : Fin Gr.k₁ × Fin Gr.k₂}
    (h : Gr.Adj I I') : Gr.Adj I' I := by
  obtain ⟨hne, a, b, ha, hb, hab⟩ := h
  exact ⟨Ne.symm hne, b, a, hb, ha, by rw [fn_torusDist_comm]; exact hab⟩

open scoped Classical in
/-- A cell of a comparable grid has at most eight neighbours. -/
private lemma fn_adj_card (Gr : CellGrid l) {κm κp ℓ : ℝ} (hG : Gr.Comparable κm κp ℓ)
    (I : Fin Gr.k₁ × Fin Gr.k₂) :
    (Finset.univ.filter fun I' => Gr.Adj I I').card ≤ 8 := by
  obtain ⟨i₁, i₂, hx⟩ := fn_arc_nbr hG.1 I.1
  obtain ⟨j₁, j₂, hy⟩ := fn_arc_nbr hG.2 I.2
  have hsub : (Finset.univ.filter fun I' => Gr.Adj I I') ⊆
      (({I.1, i₁, i₂} : Finset (Fin Gr.k₁)) ×ˢ ({I.2, j₁, j₂} : Finset (Fin Gr.k₂))).erase I := by
    intro I' hI'
    obtain ⟨hne, a, b, ha, hb, hab⟩ := (Finset.mem_filter.1 hI').2
    rw [Finset.mem_erase, Finset.mem_product]
    refine ⟨Ne.symm hne, ?_, ?_⟩
    · have h1 : cyclicDist a.1 b.1 ≤ 1 := by
        unfold torusDist at hab; omega
      have := hx a.1 b.1 (by rw [← ha]; rfl) h1
      have hb1 : I'.1 = Gr.cx b.1 := by rw [← hb]; rfl
      rw [hb1]
      simpa [Finset.mem_insert] using this
    · have h1 : cyclicDist a.2 b.2 ≤ 1 := by
        unfold torusDist at hab; omega
      have := hy a.2 b.2 (by rw [← ha]; rfl) h1
      have hb2 : I'.2 = Gr.cy b.2 := by rw [← hb]; rfl
      rw [hb2]
      simpa [Finset.mem_insert] using this
  have hmem : I ∈ (({I.1, i₁, i₂} : Finset (Fin Gr.k₁)) ×ˢ ({I.2, j₁, j₂} : Finset (Fin Gr.k₂))) :=
      by
    simp
  calc _ ≤ ((({I.1, i₁, i₂} : Finset (Fin Gr.k₁)) ×ˢ
        ({I.2, j₁, j₂} : Finset (Fin Gr.k₂))).erase I).card := Finset.card_le_card hsub
    _ = (({I.1, i₁, i₂} : Finset (Fin Gr.k₁)) ×ˢ ({I.2, j₁, j₂} : Finset (Fin Gr.k₂))).card - 1 :=
        Finset.card_erase_of_mem hmem
    _ ≤ 3 * 3 - 1 := by
        rw [Finset.card_product]
        have h1 := Finset.card_le_three (a := I.1) (b := i₁) (c := i₂)
        have h2 := Finset.card_le_three (a := I.2) (b := j₁) (c := j₂)
        have := Nat.mul_le_mul h1 h2
        omega

end Degree

section FormComp

variable {l : ℕ} [NeZero l]

/-- The `c`-weighted variance of `f` on the cell `I` about its `c`-mean. -/
def fixedNorm_cellVar (Gr : CellGrid l) (c f : Site l → ℝ) (I : Fin Gr.k₁ × Fin Gr.k₂) : ℝ :=
  ∑ a, if Gr.cell a = I then c a * (f a - Gr.cellMean c f I) ^ 2 else 0

/-- Sums over sites split over the cells. -/
private lemma fn_sum_cell (Gr : CellGrid l) (F : Site l → ℝ) :
    ∑ a, F a = ∑ I, ∑ a, if Gr.cell a = I then F a else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Finset.sum_ite_eq]

open scoped Classical in
/-- The neighbour part of the cell form (9.1) for a function `m` on the cells. -/
def fixedNorm_adjSum (Gr : CellGrid l) (m : Fin Gr.k₁ × Fin Gr.k₂ → ℝ) : ℝ :=
  ∑ I, ∑ I', if Gr.Adj I I' then (m I - m I') ^ 2 else 0

/-- The cell form is the sum of the cell variances and the neighbour part. -/
private lemma fn_form_eq (Gr : CellGrid l) (c f : Site l → ℝ) :
    Gr.form c f = (∑ I, fixedNorm_cellVar Gr c f I) + fixedNorm_adjSum Gr (Gr.cellMean c f) := by
  unfold CellGrid.form fixedNorm_adjSum
  congr 1
  unfold fixedNorm_cellVar
  rw [fn_sum_cell Gr (fun a => c a * (f a - Gr.cellMean c f (Gr.cell a)) ^ 2)]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h : Gr.cell a = I <;> simp [h]

/-- The weighted sum over a cell of `c (f − μ)` is the weighted sum of `c f` minus `μ` times the
cell mass. -/
private lemma fn_cell_lin (Gr : CellGrid l) (c f : Site l → ℝ) (I : Fin Gr.k₁ × Fin Gr.k₂)
    (μ : ℝ) : ∑ a, (if Gr.cell a = I then c a * (f a - μ) else 0) =
      (∑ a, if Gr.cell a = I then c a * f a else 0) - μ * Gr.cellMass c I := by
  unfold CellGrid.cellMass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-- The weighted sum of `c (f − m_I)` over the cell `I` vanishes. -/
private lemma fn_mean_zero (Gr : CellGrid l) (c f : Site l → ℝ) (I : Fin Gr.k₁ × Fin Gr.k₂)
    (h : Gr.cellMass c I ≠ 0) :
    ∑ a, (if Gr.cell a = I then c a * (f a - Gr.cellMean c f I) else 0) = 0 := by
  rw [fn_cell_lin]
  unfold CellGrid.cellMean
  rw [div_mul_cancel₀ _ h, sub_self]

/-- The weighted second moment about `μ` splits into the variance and the squared offset of the
mean. -/
private lemma fn_mean_split (Gr : CellGrid l) (c f : Site l → ℝ) (I : Fin Gr.k₁ × Fin Gr.k₂)
    (h : Gr.cellMass c I ≠ 0) (μ : ℝ) :
    ∑ a, (if Gr.cell a = I then c a * (f a - μ) ^ 2 else 0) =
      fixedNorm_cellVar Gr c f I + Gr.cellMass c I * (Gr.cellMean c f I - μ) ^ 2 := by
  have h0 := fn_mean_zero Gr c f I h
  have h1 : ∀ a, (if Gr.cell a = I then c a * (f a - μ) ^ 2 else 0) =
      (if Gr.cell a = I then c a * (f a - Gr.cellMean c f I) ^ 2 else 0) +
        2 * (Gr.cellMean c f I - μ) * (if Gr.cell a = I then c a * (f a - Gr.cellMean c f I) else 0)
            +
        (Gr.cellMean c f I - μ) ^ 2 * (if Gr.cell a = I then c a else 0) := fun a => by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h0]
  unfold fixedNorm_cellVar CellGrid.cellMass
  ring

private lemma fn_cellVar_nonneg (Gr : CellGrid l) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (f : Site l → ℝ) (I : Fin Gr.k₁ × Fin Gr.k₂) : 0 ≤ fixedNorm_cellVar Gr c f I :=
  Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact mul_nonneg (hc a) (sq_nonneg _)
    · exact le_rfl

open scoped Classical in
omit [NeZero l] in
/-- The neighbour part of a bounded-degree grid is at most `32` times the sum of squares. -/
private lemma fn_adjSum_le (Gr : CellGrid l) (hdeg : ∀ I, (Finset.univ.filter fun I' => Gr.Adj I
    I').card ≤ 8)
    (e : Fin Gr.k₁ × Fin Gr.k₂ → ℝ) : fixedNorm_adjSum Gr e ≤ 32 * ∑ I, e I ^ 2 := by
  have h1 : ∀ I I', (if Gr.Adj I I' then (e I - e I') ^ 2 else 0) ≤
      (if Gr.Adj I I' then 2 * e I ^ 2 else 0) + (if Gr.Adj I I' then 2 * e I' ^ 2 else 0) := by
    intro I I'
    split_ifs
    · nlinarith [sq_nonneg (e I + e I')]
    · simp
  have h2 : ∀ I, ∑ I', (if Gr.Adj I I' then 2 * e I ^ 2 else 0) ≤ 16 * e I ^ 2 := by
    intro I
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := hdeg I
    have h3 : ((Finset.univ.filter fun I' => Gr.Adj I I').card : ℝ) ≤ 8 := by exact_mod_cast this
    nlinarith [sq_nonneg (e I)]
  have h3 : ∀ I', ∑ I, (if Gr.Adj I I' then 2 * e I' ^ 2 else 0) ≤ 16 * e I' ^ 2 := by
    intro I'
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h4 : (Finset.univ.filter fun I => Gr.Adj I I') = (Finset.univ.filter fun I => Gr.Adj I' I)
        := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fn_adj_symm Gr, fn_adj_symm Gr⟩
    rw [h4]
    have := hdeg I'
    have h5 : ((Finset.univ.filter fun I => Gr.Adj I' I).card : ℝ) ≤ 8 := by exact_mod_cast this
    nlinarith [sq_nonneg (e I')]
  unfold fixedNorm_adjSum
  calc ∑ I, ∑ I', (if Gr.Adj I I' then (e I - e I') ^ 2 else 0)
      ≤ ∑ I, ∑ I', ((if Gr.Adj I I' then 2 * e I ^ 2 else 0) +
          (if Gr.Adj I I' then 2 * e I' ^ 2 else 0)) :=
        Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun I' _ => h1 I I'
    _ = (∑ I, ∑ I', (if Gr.Adj I I' then 2 * e I ^ 2 else 0)) +
          ∑ I, ∑ I', (if Gr.Adj I I' then 2 * e I' ^ 2 else 0) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (∑ I, 16 * e I ^ 2) + ∑ I', 16 * e I' ^ 2 := by
        refine add_le_add (Finset.sum_le_sum fun I _ => h2 I) ?_
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun I' _ => h3 I'
    _ = 32 * ∑ I, e I ^ 2 := by
        rw [← Finset.mul_sum]; ring

private lemma fn_young {η : ℝ} (hη : 0 < η) (x y : ℝ) :
    (x + y) ^ 2 ≤ (1 + η) * x ^ 2 + (1 + 1 / η) * y ^ 2 := by
  rw [← sub_nonneg]
  have : (1 + η) * x ^ 2 + (1 + 1 / η) * y ^ 2 - (x + y) ^ 2 = (η * x - y) ^ 2 / η := by
    field_simp
    ring
  rw [this]
  positivity

open scoped Classical in
/-- The cell form (9.1) for masses within the factor `1 ± η` of each other: the variance and the
neighbour parts change by at most the factor `1 + η + 256η/m_lo`. -/
private lemma fn_form_le (Gr : CellGrid l)
    (hdeg : ∀ I, (Finset.univ.filter fun I' => Gr.Adj I I').card ≤ 8)
    {c c' : Site l → ℝ} {η mlo : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hmlo : 0 < mlo)
    (hc : ∀ a, 0 < c a) (hcc : ∀ a, |c' a - c a| ≤ η * c a)
    (hmass : ∀ I, mlo ≤ Gr.cellMass c I) (f : Site l → ℝ) :
    Gr.form c' f ≤ (1 + η + 256 * η / mlo) * Gr.form c f := by
  have hc'lo : ∀ a, (1 - η) * c a ≤ c' a := fun a => by
    have := (abs_le.1 (hcc a)).1; nlinarith
  have hc'hi : ∀ a, c' a ≤ (1 + η) * c a := fun a => by
    have := (abs_le.1 (hcc a)).2; nlinarith
  have hc'pos : ∀ a, 0 < c' a := fun a =>
    lt_of_lt_of_le (mul_pos (by linarith) (hc a)) (hc'lo a)
  have hmass'lo : ∀ I, (1 - η) * Gr.cellMass c I ≤ Gr.cellMass c' I := by
    intro I
    unfold CellGrid.cellMass
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs
    · exact hc'lo a
    · simp
  have hM : ∀ I, 0 < Gr.cellMass c I := fun I => lt_of_lt_of_le hmlo (hmass I)
  have hM' : ∀ I, Gr.cellMass c I / 2 ≤ Gr.cellMass c' I := fun I => by
    have := hmass'lo I
    have := hM I
    nlinarith
  have hM'pos : ∀ I, 0 < Gr.cellMass c' I := fun I => lt_of_lt_of_le (by have := hM I; positivity)
                                                                          (hM' I)
  -- the variances
  have hV : ∀ I, fixedNorm_cellVar Gr c' f I ≤ (1 + η) * fixedNorm_cellVar Gr c f I := by
    intro I
    have h1 := fn_mean_split Gr c' f I (hM'pos I).ne' (Gr.cellMean c f I)
    have h2 : fixedNorm_cellVar Gr c' f I ≤ ∑ a, (if Gr.cell a = I then c' a * (f a - Gr.cellMean c
        f I) ^ 2 else 0) := by
      rw [h1]
      have := mul_nonneg (hM'pos I).le (sq_nonneg (Gr.cellMean c' f I - Gr.cellMean c f I))
      linarith
    refine h2.trans ?_
    unfold fixedNorm_cellVar
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs
    · calc c' a * (f a - Gr.cellMean c f I) ^ 2 ≤ ((1 + η) * c a) * (f a - Gr.cellMean c f I) ^ 2 :=
          mul_le_mul_of_nonneg_right (hc'hi a) (sq_nonneg _)
        _ = _ := by ring
    · simp
  -- the means
  have hE : ∀ I, (Gr.cellMean c' f I - Gr.cellMean c f I) ^ 2 ≤ 4 * η ^ 2 / mlo * fixedNorm_cellVar
      Gr c f I := by
    intro I
    set m := Gr.cellMean c f I with hm
    set m' := Gr.cellMean c' f I with hm'
    have hN : Gr.cellMass c' I * (m' - m) = ∑ a, (if Gr.cell a = I then (c' a - c a) * (f a - m)
        else 0) := by
      have e1 := fn_cell_lin Gr c' f I m
      have e2 := fn_mean_zero Gr c f I (hM I).ne'
      have e3 : Gr.cellMass c' I * m' = ∑ a, if Gr.cell a = I then c' a * f a else 0 := by
        rw [hm']; unfold CellGrid.cellMean
        rw [mul_div_cancel₀ _ (hM'pos I).ne']
      have e4 : ∑ a, (if Gr.cell a = I then (c' a - c a) * (f a - m) else 0) =
          (∑ a, (if Gr.cell a = I then c' a * (f a - m) else 0)) -
            ∑ a, (if Gr.cell a = I then c a * (f a - m) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> ring
      rw [e4, e2, e1, sub_zero]
      linarith
    have hCS : (∑ a, (if Gr.cell a = I then (c' a - c a) * (f a - m) else 0)) ^ 2 ≤
        (η * Gr.cellMass c I) * (η * fixedNorm_cellVar Gr c f I) := by
      have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Site l))
        (r := fun a => if Gr.cell a = I then (c' a - c a) * (f a - m) else 0)
        (f := fun a => if Gr.cell a = I then η * c a else 0)
        (g := fun a => if Gr.cell a = I then η * (c a * (f a - m) ^ 2) else 0)
        (fun a _ => by split_ifs; exacts [mul_nonneg hη0.le (hc a).le, le_rfl])
        (fun a _ => by split_ifs; exacts [mul_nonneg hη0.le (mul_nonneg (hc a).le (sq_nonneg _)),
                        le_rfl])
        (fun a _ => by
          split_ifs
          · have h1 : (c' a - c a) ^ 2 ≤ (η * c a) ^ 2 :=
              sq_le_sq' (by have := (abs_le.1 (hcc a)).1; linarith) (abs_le.1 (hcc a)).2
            calc ((c' a - c a) * (f a - m)) ^ 2 = (c' a - c a) ^ 2 * (f a - m) ^ 2 := by ring
              _ ≤ (η * c a) ^ 2 * (f a - m) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
              _ = _ := by ring
          · simp)
      refine this.trans (le_of_eq ?_)
      congr 1
      · unfold CellGrid.cellMass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      · unfold fixedNorm_cellVar
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp [hm]
    have h1 : (m' - m) ^ 2 * (Gr.cellMass c I / 2) ^ 2 ≤ (η * Gr.cellMass c I) * (η *
        fixedNorm_cellVar Gr c f I) := by
      calc (m' - m) ^ 2 * (Gr.cellMass c I / 2) ^ 2 ≤ (m' - m) ^ 2 * Gr.cellMass c' I ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := hM I; positivity) (hM' I) 2)
              (sq_nonneg _)
        _ = (Gr.cellMass c' I * (m' - m)) ^ 2 := by ring
        _ ≤ _ := by rw [hN]; exact hCS
    have h2 : (m' - m) ^ 2 * Gr.cellMass c I ≤ 4 * η ^ 2 * fixedNorm_cellVar Gr c f I := by
      have hMp := hM I
      have : Gr.cellMass c I * ((m' - m) ^ 2 * Gr.cellMass c I) ≤ Gr.cellMass c I * (4 * η ^ 2 *
          fixedNorm_cellVar Gr c f I) := by
        nlinarith
      exact le_of_mul_le_mul_left this hMp
    have hV0 := fn_cellVar_nonneg Gr (fun a => (hc a).le) f I
    rw [div_mul_eq_mul_div, le_div_iff₀ hmlo]
    calc (m' - m) ^ 2 * mlo ≤ (m' - m) ^ 2 * Gr.cellMass c I :=
          mul_le_mul_of_nonneg_left (hmass I) (sq_nonneg _)
      _ ≤ _ := h2
  -- assemble
  rw [fn_form_eq, fn_form_eq]
  set V := ∑ I, fixedNorm_cellVar Gr c f I with hVdef
  set V' := ∑ I, fixedNorm_cellVar Gr c' f I with hV'def
  set A := fixedNorm_adjSum Gr (Gr.cellMean c f) with hA
  set A' := fixedNorm_adjSum Gr (Gr.cellMean c' f) with hA'
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun I _ => fn_cellVar_nonneg Gr (fun a => (hc a).le) f I
  have hA0 : 0 ≤ A := by
    rw [hA]
    unfold fixedNorm_adjSum
    exact Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => by split_ifs <;> positivity
  have hV'le : V' ≤ (1 + η) * V := by
    rw [hV'def, hVdef, Finset.mul_sum]
    exact Finset.sum_le_sum fun I _ => hV I
  have hsumE : ∑ I, (Gr.cellMean c' f I - Gr.cellMean c f I) ^ 2 ≤ 4 * η ^ 2 / mlo * V := by
    rw [hVdef, Finset.mul_sum]
    exact Finset.sum_le_sum fun I _ => hE I
  have hA'le : A' ≤ (1 + η) * A + (1 + 1 / η) * (32 * (4 * η ^ 2 / mlo * V)) := by
    have h1 : A' ≤ (1 + η) * A + (1 + 1 / η) * fixedNorm_adjSum Gr (fun I => Gr.cellMean c' f I -
        Gr.cellMean c f I) := by
      rw [hA', hA]
      unfold fixedNorm_adjSum
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun I _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun I' _ => ?_
      split_ifs
      · have := fn_young hη0 (Gr.cellMean c f I - Gr.cellMean c f I')
          ((Gr.cellMean c' f I - Gr.cellMean c f I) - (Gr.cellMean c' f I' - Gr.cellMean c f I'))
        calc (Gr.cellMean c' f I - Gr.cellMean c' f I') ^ 2 ≤ _ := le_of_eq (by ring_nf)
          _ ≤ _ := this
          _ ≤ _ := by
            refine le_of_eq ?_
            ring
      · simp
    have h2 := fn_adjSum_le Gr hdeg (fun I => Gr.cellMean c' f I - Gr.cellMean c f I)
    have h3 : 0 ≤ 1 + 1 / η := by positivity
    calc A' ≤ _ := h1
      _ ≤ (1 + η) * A + (1 + 1 / η) * (32 * ∑ I, (Gr.cellMean c' f I - Gr.cellMean c f I) ^ 2) := by
          gcongr
      _ ≤ _ := by gcongr
  have hfinal : (1 + 1 / η) * (32 * (4 * η ^ 2 / mlo * V)) ≤ 256 * η / mlo * V := by
    have e : (1 + 1 / η) * (32 * (4 * η ^ 2 / mlo * V)) = 128 * (η ^ 2 + η) / mlo * V := by
      field_simp
      ring
    rw [e]
    have : 128 * (η ^ 2 + η) ≤ 256 * η := by nlinarith
    gcongr
  have hη' : 0 ≤ 256 * η / mlo := by positivity
  nlinarith [mul_nonneg hη' hA0]

end FormComp



section Toolkit

variable {l : ℕ} [NeZero l]

private lemma fn_l2_sq (v : Site l → ℂ) : shift_l2 v ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  unfold shift_l2
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private lemma fn_l2_nonneg (v : Site l → ℂ) : 0 ≤ shift_l2 v := norm_nonneg _

private lemma fn_l2_add (v w : Site l → ℂ) : shift_l2 (v + w) ≤ shift_l2 v + shift_l2 w :=
  norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 w)

/-- The operator bound in terms of the Euclidean norm. -/
private lemma fn_op_iff {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t) :
    OpNormLe M t ↔ ∀ x, shift_l2 (M *ᵥ x) ≤ t * shift_l2 x := by
  constructor
  · intro h x
    refine le_of_sq_le_sq ?_ (mul_nonneg ht (fn_l2_nonneg _))
    rw [mul_pow, fn_l2_sq, fn_l2_sq]
    exact h x
  · intro h x
    have := pow_le_pow_left₀ (fn_l2_nonneg _) (h x) 2
    rw [mul_pow, fn_l2_sq, fn_l2_sq] at this
    exact this

private lemma fn_op_add {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hM : OpNormLe M s) (hN : OpNormLe N t) : OpNormLe (M + N) (s + t) := by
  rw [fn_op_iff (add_nonneg hs ht)]
  intro x
  rw [add_mulVec]
  calc shift_l2 (M *ᵥ x + N *ᵥ x) ≤ shift_l2 (M *ᵥ x) + shift_l2 (N *ᵥ x) := fn_l2_add _ _
    _ ≤ s * shift_l2 x + t * shift_l2 x :=
        add_le_add ((fn_op_iff hs).1 hM x) ((fn_op_iff ht).1 hN x)
    _ = _ := by ring

private lemma fn_op_mul {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hM : OpNormLe M s) (hN : OpNormLe N t) : OpNormLe (M * N) (s * t) := by
  rw [fn_op_iff (mul_nonneg hs ht)]
  intro x
  rw [← mulVec_mulVec]
  calc shift_l2 (M *ᵥ (N *ᵥ x)) ≤ s * shift_l2 (N *ᵥ x) := (fn_op_iff hs).1 hM _
    _ ≤ s * (t * shift_l2 x) := by
        gcongr
        exact (fn_op_iff ht).1 hN x
    _ = _ := by ring

private lemma fn_op_diagonal {W : Site l → ℂ} {d : ℝ} (hW : ∀ a, ‖W a‖ ≤ d) :
    OpNormLe (diagonal W) d := by
  have hd : 0 ≤ d := (norm_nonneg _).trans (hW 0)
  intro x
  calc ∑ a, ‖(diagonal W *ᵥ x) a‖ ^ 2 = ∑ a, ‖W a‖ ^ 2 * ‖x a‖ ^ 2 := by
        simp [mulVec_diagonal, mul_pow]
    _ ≤ ∑ a, d ^ 2 * ‖x a‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => by
          gcongr
          exact hW a
    _ = _ := by rw [Finset.mul_sum]

private lemma fn_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hM : OpNormLe M s) : OpNormLe M t := by
  rw [fn_op_iff (hs.trans hst)]
  intro x
  exact ((fn_op_iff hs).1 hM x).trans (mul_le_mul_of_nonneg_right hst (fn_l2_nonneg _))

/-- Hilbert--Schmidt squared norm. -/
def fixedNorm_hs (X : Matrix (Site l) (Site l) ℂ) : ℝ := ∑ a, ∑ b, ‖X a b‖ ^ 2

private lemma fn_hs_left {A X : Matrix (Site l) (Site l) ℂ} {s : ℝ} (hA : OpNormLe A s) :
    fixedNorm_hs (A * X) ≤ s ^ 2 * fixedNorm_hs X := by
  unfold fixedNorm_hs
  calc ∑ a, ∑ b, ‖(A * X) a b‖ ^ 2 = ∑ b, ∑ a, ‖(A * X) a b‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ b, s ^ 2 * ∑ a, ‖X a b‖ ^ 2 := Finset.sum_le_sum fun b _ => by
        have := hA (fun c => X c b)
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
    _ = s ^ 2 * ∑ a, ∑ b, ‖X a b‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]

private lemma fn_hs_right {B X : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hB : OpNormLe B t) :
    fixedNorm_hs (X * Bᵀ) ≤ t ^ 2 * fixedNorm_hs X := by
  unfold fixedNorm_hs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have := hB (fun c => X a c)
  simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm] using this

/-- The commutator identity in an abstract ring: if `G = Ĝ + GBĜ = Ĝ + ĜBG` with `B` commuting
with `D`, then `(1 + GB)[D, Ĝ](1 + BG) = [D, G]`, and the diagonal conjugations cancel. -/
private lemma fn_comm_alg {𝓡 : Type*} [Ring 𝓡] (G Gh B Df R Rh Rhi : 𝓡)
    (h1 : (1 + G * B) * Gh = G) (h2 : Gh * (1 + B * G) = G)
    (hBD : B * Df = Df * B) (hDR : Df * R = R * Df) (hDRh : Df * Rh = Rh * Df)
    (hRi : Rhi * Rh = 1) (hRi' : Rh * Rhi = 1) :
    (R * (1 + G * B) * Rhi) * (Df * (Rh * Gh * Rh) - (Rh * Gh * Rh) * Df) *
      (Rhi * (1 + B * G) * R) = Df * (R * G * R) - (R * G * R) * Df := by
  have e1 : Rhi * (Df * (Rh * Gh * Rh) - (Rh * Gh * Rh) * Df) * Rhi = Df * Gh - Gh * Df := by
    have a1 : Rhi * (Df * (Rh * Gh * Rh)) * Rhi = Df * Gh := by
      calc Rhi * (Df * (Rh * Gh * Rh)) * Rhi = Rhi * (Df * Rh) * Gh * (Rh * Rhi) := by noncomm_ring
        _ = (Rhi * Rh) * Df * Gh := by rw [hDRh, hRi', mul_one]; noncomm_ring
        _ = Df * Gh := by rw [hRi, one_mul]
    have a2 : Rhi * ((Rh * Gh * Rh) * Df) * Rhi = Gh * Df := by
      calc Rhi * ((Rh * Gh * Rh) * Df) * Rhi = (Rhi * Rh) * Gh * (Rh * Df) * Rhi := by noncomm_ring
        _ = Gh * (Df * Rh) * Rhi := by rw [hRi, one_mul, ← hDRh]
        _ = Gh * Df * (Rh * Rhi) := by noncomm_ring
        _ = Gh * Df := by rw [hRi', mul_one]
    calc Rhi * (Df * (Rh * Gh * Rh) - (Rh * Gh * Rh) * Df) * Rhi
        = Rhi * (Df * (Rh * Gh * Rh)) * Rhi - Rhi * ((Rh * Gh * Rh) * Df) * Rhi := by noncomm_ring
      _ = _ := by rw [a1, a2]
  have e2 : (1 + G * B) * (Df * Gh - Gh * Df) * (1 + B * G) = Df * G - G * Df := by
    calc (1 + G * B) * (Df * Gh - Gh * Df) * (1 + B * G)
        = (1 + G * B) * Df * (Gh * (1 + B * G)) - ((1 + G * B) * Gh) * Df * (1 + B * G) := by
          noncomm_ring
      _ = (1 + G * B) * Df * G - G * Df * (1 + B * G) := by rw [h1, h2]
      _ = Df * G - G * Df + G * (B * Df - Df * B) * G := by noncomm_ring
      _ = Df * G - G * Df := by rw [hBD, sub_self, mul_zero, zero_mul, add_zero]
  calc (R * (1 + G * B) * Rhi) * (Df * (Rh * Gh * Rh) - (Rh * Gh * Rh) * Df) *
        (Rhi * (1 + B * G) * R)
      = R * ((1 + G * B) * (Rhi * (Df * (Rh * Gh * Rh) - (Rh * Gh * Rh) * Df) * Rhi) *
          (1 + B * G)) * R := by noncomm_ring
    _ = R * (Df * G - G * Df) * R := by rw [e1, e2]
    _ = Df * (R * G * R) - (R * G * R) * Df := by
        have f1 : R * Df * G * R = Df * (R * G * R) := by
          calc R * Df * G * R = (Df * R) * G * R := by rw [← hDR]
            _ = _ := by noncomm_ring
        have f2 : R * G * (Df * R) = (R * G * R) * Df := by
          calc R * G * (Df * R) = R * G * (R * Df) := by rw [hDR]
            _ = _ := by noncomm_ring
        calc R * (Df * G - G * Df) * R = R * Df * G * R - R * G * (Df * R) := by noncomm_ring
          _ = _ := by rw [f1, f2]

/-- The resolvent identity: `P⁻¹ = P'⁻¹ + P⁻¹ (P' − P) P'⁻¹`. -/
private lemma fn_resolvent_rel {P P' : Matrix (Site l) (Site l) ℂ} (hP : IsUnit P.det)
    (hP' : IsUnit P'.det) {w : Site l → ℂ} (h : P' = P + diagonal w) :
    P⁻¹ = P'⁻¹ + P⁻¹ * diagonal w * P'⁻¹ := by
  have : P⁻¹ * diagonal w * P'⁻¹ = P⁻¹ - P'⁻¹ := by
    have e : diagonal w = P' - P := by rw [h]; abel
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ hP', mul_one,
      nonsing_inv_mul _ hP, one_mul]
  rw [this]; abel

/-- The entries of a commutator with a real diagonal. -/
private lemma fn_comm_entry (C : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) (a b : Site l) :
    (diagonal (fun x => ((f x : ℝ) : ℂ)) * C - C * diagonal (fun x => ((f x : ℝ) : ℂ))) a b =
      (((f a - f b : ℝ)) : ℂ) * C a b := by
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  push_cast
  ring

private lemma fn_hs_comm (C : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    fixedNorm_hs (diagonal (fun x => ((f x : ℝ) : ℂ)) * C - C * diagonal (fun x => ((f x : ℝ) : ℂ)))
        =
      ∑ a, ∑ b, ‖C a b‖ ^ 2 * (f a - f b) ^ 2 := by
  unfold fixedNorm_hs
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [fn_comm_entry, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Comparison of the commutator forms of two resolvents related by a diagonal perturbation: the
form of `d` is at most `(1 + λ)⁴` times the form of `d'`. -/
private lemma fn_dir (d d' : RespData l) (hβ : d'.β = d.β)
    (hy' : ∀ a, 0 < d'.y a) (hG : d.Gᵀ = d.G) (hG' : d'.Gᵀ = d'.G)
    (w : Site l → ℂ) (hrel : d.G = d'.G + d.G * diagonal w * d'.G)
    {g r B ρ : ℝ} (hg : OpNormLe d.G g) (hg0 : 0 ≤ g) (hr0 : 0 ≤ r) (hB0 : 0 ≤ B) (hρ0 : 0 ≤ ρ)
    (hw : ∀ a, ‖w a‖ ≤ B) (hr1 : ∀ a, Real.sqrt (d.y a) ≤ r)
    (hr2 : ∀ a, (Real.sqrt (d'.y a))⁻¹ ≤ r)
    (hρ : ∀ a, Real.sqrt (d.y a) * (Real.sqrt (d'.y a))⁻¹ ≤ 1 + ρ) (f : Site l → ℝ) :
    ∑ a, ∑ b, ‖d.C a b‖ ^ 2 * (f a - f b) ^ 2 ≤
      (1 + (ρ + r * g * B * r)) ^ 4 * ∑ a, ∑ b, ‖d'.C a b‖ ^ 2 * (f a - f b) ^ 2 := by
  set R : Matrix (Site l) (Site l) ℂ := diagonal (fun a => ((Real.sqrt (d.y a) : ℝ) : ℂ)) with hR
  set Rh : Matrix (Site l) (Site l) ℂ := diagonal (fun a => ((Real.sqrt (d'.y a) : ℝ) : ℂ)) with hRh
  set Rhi : Matrix (Site l) (Site l) ℂ :=
    diagonal (fun a => (((Real.sqrt (d'.y a))⁻¹ : ℝ) : ℂ)) with hRhi
  set Bm : Matrix (Site l) (Site l) ℂ := diagonal w with hBm
  set Df : Matrix (Site l) (Site l) ℂ := diagonal (fun a => ((f a : ℝ) : ℂ)) with hDf
  have hC : d.C = (d.β : ℂ) • (R * d.G * R) := by
    ext a b
    simp [RespData.C, hR, Matrix.smul_apply, diagonal_mul, mul_diagonal]
    ring
  have hC' : d'.C = (d.β : ℂ) • (Rh * d'.G * Rh) := by
    ext a b
    simp [RespData.C, hRh, hβ, Matrix.smul_apply, diagonal_mul, mul_diagonal]
    ring
  have hrel2 : d.G = d'.G + d'.G * Bm * d.G := by
    have h := congrArg Matrix.transpose hrel
    rw [hG] at h
    simp only [transpose_add, transpose_mul, hG, hG', hBm, diagonal_transpose,
      Matrix.mul_assoc] at h
    rw [Matrix.mul_assoc]
    exact h
  have h1 : (1 + d.G * Bm) * d'.G = d.G := by
    rw [Matrix.add_mul, Matrix.one_mul]; exact hrel.symm
  have h2 : d'.G * (1 + Bm * d.G) = d.G := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]; exact hrel2.symm
  have hdiag : ∀ u v : Site l → ℂ, diagonal u * diagonal v = diagonal v * diagonal u := fun u v =>
      by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext x; ring
  have hBD : Bm * Df = Df * Bm := hdiag _ _
  have hDR : Df * R = R * Df := hdiag _ _
  have hDRh : Df * Rh = Rh * Df := hdiag _ _
  have hRi : Rhi * Rh = 1 := by
    rw [hRhi, hRh, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext x
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 (hy' x)).ne', Complex.ofReal_one]
  have hRi' : Rh * Rhi = 1 := by
    rw [hRhi, hRh, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext x
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 (hy' x)).ne', Complex.ofReal_one]
  set M : Matrix (Site l) (Site l) ℂ := R * (1 + d.G * Bm) * Rhi with hM
  have hMT : Mᵀ = Rhi * (1 + Bm * d.G) * R := by
    rw [hM]
    simp only [transpose_mul, transpose_add, transpose_one, hG, hR, hRhi, hBm, diagonal_transpose,
      Matrix.mul_assoc]
  have hid := fn_comm_alg d.G d'.G Bm Df R Rh Rhi h1 h2 hBD hDR hDRh hRi hRi'
  have hK : Df * d.C - d.C * Df = M * (Df * d'.C - d'.C * Df) * Mᵀ := by
    rw [hMT, hC, hC']
    have e1 : Df * ((d.β : ℂ) • (R * d.G * R)) - ((d.β : ℂ) • (R * d.G * R)) * Df =
        (d.β : ℂ) • (Df * (R * d.G * R) - (R * d.G * R) * Df) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have e2 : Df * ((d.β : ℂ) • (Rh * d'.G * Rh)) - ((d.β : ℂ) • (Rh * d'.G * Rh)) * Df =
        (d.β : ℂ) • (Df * (Rh * d'.G * Rh) - (Rh * d'.G * Rh) * Df) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [e1, e2, Matrix.mul_smul, Matrix.smul_mul, hM, hid]
  -- the operator bounds
  have hRb : ∀ a, ‖(((Real.sqrt (d.y a) : ℝ)) : ℂ)‖ ≤ r := fun a => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hr1 a
  have hRhib : ∀ a, ‖((((Real.sqrt (d'.y a))⁻¹ : ℝ)) : ℂ)‖ ≤ r := fun a => by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]; exact hr2 a
  have hRR : OpNormLe (R * Rhi) (1 + ρ) := by
    rw [hR, hRhi, diagonal_mul_diagonal]
    refine fn_op_diagonal fun a => ?_
    rw [← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg _)))]
    exact hρ a
  have hop : OpNormLe M (1 + (ρ + r * g * B * r)) := by
    have e : M = R * Rhi + R * d.G * Bm * Rhi := by rw [hM]; noncomm_ring
    rw [e]
    have hOR : OpNormLe R r := fn_op_diagonal hRb
    have hOB : OpNormLe Bm B := fn_op_diagonal hw
    have hOi : OpNormLe Rhi r := fn_op_diagonal hRhib
    have := fn_op_add (by linarith) (by positivity)
      hRR (fn_op_mul (by positivity) hr0 (fn_op_mul (by positivity) hB0
        (fn_op_mul hr0 hg0 hOR hg) hOB) hOi)
    rw [show 1 + (ρ + r * g * B * r) = (1 + ρ) + r * g * B * r by ring]
    exact this
  have hMnn : 0 ≤ 1 + (ρ + r * g * B * r) := by positivity
  rw [← fn_hs_comm, ← fn_hs_comm, hK]
  calc fixedNorm_hs (M * (Df * d'.C - d'.C * Df) * Mᵀ)
      ≤ (1 + (ρ + r * g * B * r)) ^ 2 * fixedNorm_hs ((Df * d'.C - d'.C * Df) * Mᵀ) := by
        rw [Matrix.mul_assoc]; exact fn_hs_left hop
    _ ≤ (1 + (ρ + r * g * B * r)) ^ 2 * ((1 + (ρ + r * g * B * r)) ^ 2 *
          fixedNorm_hs (Df * d'.C - d'.C * Df)) := by
        gcongr
        exact fn_hs_right hop
    _ = _ := by ring

/-- The quadratic form of the Laplacian is half the weighted sum of squared differences, given the
Markov row sums of `D` and the symmetry of `C`. -/
private lemma fn_lap_eq (d : RespData l) (hm : 0 < d.m) (hy : ∀ a, 0 < d.y a) (hβ : 0 < d.β)
    (hC : d.Cᵀ = d.C) (hrow : ∀ a, ∑ b, d.mass b * d.D a b = 1) (f : Site l → ℝ) :
    lapForm d f = (1 / (2 * d.m)) * ∑ a, ∑ b, ‖d.C a b‖ ^ 2 * (f a - f b) ^ 2 := by
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hT : ∀ a b, d.T0 a b = d.mass a * (d.mass b * d.D a b) := by
    intro a b
    have := (hmass a).ne'
    have := (hmass b).ne'
    have := hm.ne'
    simp only [RespData.T0, RespData.D]
    field_simp
  have hrowT : ∀ a, ∑ b, d.T0 a b = d.mass a := by
    intro a
    simp_rw [hT]
    rw [← Finset.mul_sum, hrow a, mul_one]
  have hsym : ∀ a b, d.T0 a b = d.T0 b a := by
    intro a b
    have : d.C b a = d.C a b := by
      have := congrFun (congrFun hC a) b
      simpa using this
    simp only [RespData.T0, this]
  have hlap : ∀ a, (d.Lap *ᵥ f) a = d.mass a * f a - ∑ b, d.T0 a b * f b := by
    intro a
    simp [RespData.Lap, mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
      diagonal_apply]
  have h1 : lapForm d f = ∑ a, ∑ b, d.T0 a b * (f a ^ 2 - f a * f b) := by
    unfold lapForm
    simp only [dotProduct, hlap]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : d.mass a * f a ^ 2 = ∑ b, d.T0 a b * f a ^ 2 := by
      rw [← Finset.sum_mul, hrowT a]
    calc f a * (d.mass a * f a - ∑ b, d.T0 a b * f b)
        = d.mass a * f a ^ 2 - ∑ b, d.T0 a b * (f a * f b) := by
          rw [mul_sub, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun b _ => by ring
      _ = _ := by
          rw [e, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ a, ∑ b, d.T0 a b * f b ^ 2 = ∑ a, ∑ b, d.T0 a b * f a ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hsym]
  have h3 : ∑ a, ∑ b, d.T0 a b * (f a - f b) ^ 2 = 2 * lapForm d f := by
    have e2 : ∀ a b, d.T0 a b * (f a - f b) ^ 2 =
        d.T0 a b * f a ^ 2 + d.T0 a b * f b ^ 2 - 2 * (d.T0 a b * (f a * f b)) := fun a b => by ring
    simp only [e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h2]
    rw [h1]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have h4 : ∑ a, ∑ b, d.T0 a b * (f a - f b) ^ 2 =
      (1 / d.m) * ∑ a, ∑ b, ‖d.C a b‖ ^ 2 * (f a - f b) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [RespData.T0]
    ring
  have : lapForm d f = (1 / 2) * ∑ a, ∑ b, d.T0 a b * (f a - f b) ^ 2 := by linarith
  rw [this, h4]
  field_simp

private lemma fn_l2_le (v : Site l → ℂ) (x : Site l) : ‖v x‖ ≤ shift_l2 v := by
  refine le_of_sq_le_sq ?_ (fn_l2_nonneg v)
  rw [fn_l2_sq]
  exact Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)

private lemma fn_cs (f g : Site l → ℂ) : ∑ a, ‖f a‖ * ‖g a‖ ≤ shift_l2 f * shift_l2 g := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (fn_l2_nonneg f) (fn_l2_nonneg g))
  rw [mul_pow, fn_l2_sq, fn_l2_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- A matrix that does not shrink the Euclidean norm by more than the factor `m > 0` is invertible,
with inverse of Euclidean norm at most `m⁻¹`. -/
private lemma fn_inv_of_lower {A : Matrix (Site l) (Site l) ℂ} {m : ℝ} (hm : 0 < m)
    (h : ∀ w, m * shift_l2 w ≤ shift_l2 (A *ᵥ w)) : IsUnit A.det ∧ OpNormLe A⁻¹ m⁻¹ := by
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := h v
    rw [hv] at h1
    have h2 : shift_l2 (0 : Site l → ℂ) = 0 := by simp [shift_l2]
    rw [h2] at h1
    have h3 : shift_l2 v ≤ 0 := by nlinarith [fn_l2_nonneg v]
    exact hv0 (funext fun x => norm_le_zero_iff.mp ((fn_l2_le v x).trans h3))
  refine ⟨hdet, ?_⟩
  rw [fn_op_iff (inv_nonneg.2 hm.le)]
  intro x
  have h1 := h (A⁻¹ *ᵥ x)
  rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hm]
  linarith

/-- The imaginary part of the quadratic form of the pencil is `−β ∑ yₐ |wₐ|²`. -/
private lemma fn_quad_im {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) (E β : ℝ)
    (ν : Site l → ℂ) (w : Site l → ℂ) :
    (star w ⬝ᵥ (fieldPencil H E β ν *ᵥ w)).im = -(β * ∑ a, (ν a).im * ‖w a‖ ^ 2) := by
  rw [root_pencil_eq, sub_mulVec]
  have hHv : (star w ⬝ᵥ H *ᵥ w).im = 0 := Matrix.IsHermitian.im_star_dotProduct_mulVec_self hH w
  have hdv : (star w ⬝ᵥ (diagonal (fun z => (E : ℂ) + (β : ℂ) * ν z) *ᵥ w)).im =
      β * ∑ a, (ν a).im * ‖w a‖ ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply, Complex.sq_norm]
    ring
  simp only [dotProduct_sub, Complex.sub_im, hHv, hdv, zero_sub]

/-- At a point with `Im ν ≥ m₀ ≥ 0` the pencil with `β > 0` has Euclidean lower bound `β m₀`. -/
private lemma fn_pencil_lower {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    {E β m₀ : ℝ} (hβ : 0 < β) {ν : Site l → ℂ} (hν : ∀ x, m₀ ≤ (ν x).im)
    (w : Site l → ℂ) : β * m₀ * shift_l2 w ≤ shift_l2 (fieldPencil H E β ν *ᵥ w) := by
  have hq := fn_quad_im hH E β ν w
  have hle : β * m₀ * shift_l2 w ^ 2 ≤ shift_l2 w * shift_l2 (fieldPencil H E β ν *ᵥ w) := by
    have h1 : β * m₀ * shift_l2 w ^ 2 ≤ β * ∑ a, (ν a).im * ‖w a‖ ^ 2 := by
      rw [fn_l2_sq, mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hβ.le
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hν a) (sq_nonneg _)
    have h2 : β * ∑ a, (ν a).im * ‖w a‖ ^ 2 ≤
        ‖star w ⬝ᵥ (fieldPencil H E β ν *ᵥ w)‖ := by
      have := Complex.abs_im_le_norm (star w ⬝ᵥ (fieldPencil H E β ν *ᵥ w))
      rw [hq, abs_neg] at this
      exact (le_abs_self _).trans this
    have h3 : ‖star w ⬝ᵥ (fieldPencil H E β ν *ᵥ w)‖ ≤
        shift_l2 w * shift_l2 (fieldPencil H E β ν *ᵥ w) := by
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (le_of_eq ?_) (fn_cs w (fieldPencil H E β ν *ᵥ w))
      refine Finset.sum_congr rfl fun a _ => ?_
      simp
    linarith
  rcases (fn_l2_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact fn_l2_nonneg _
  · by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_left hcon h0
    nlinarith

/-- The resolvent of the pencil at a field with `Im ν ≥ m₀ > 0` has norm at most `(β m₀)⁻¹`. -/
private lemma fn_res_norm {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E β m₀ : ℝ}
    (hβ : 0 < β) (hm₀ : 0 < m₀) {ν : Site l → ℂ} (hν : ∀ x, m₀ ≤ (ν x).im) :
    OpNormLe (fieldPencil H E β ν)⁻¹ (β * m₀)⁻¹ :=
  (fn_inv_of_lower (mul_pos hβ hm₀) (fn_pencil_lower hH hβ hν)).2

end Toolkit



section Numerics

private lemma fn_pow4 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 + t) ^ 4 ≤ 1 + 15 * t := by
  have h2 : t ^ 2 ≤ t := by nlinarith
  have h3 : t ^ 3 ≤ t := by nlinarith
  have h4 : t ^ 4 ≤ t := by nlinarith
  nlinarith

/-- The product of the multiplicative losses stays within the claimed factor. -/
private lemma fn_close {lam η mlo T : ℝ} (hl0 : 0 ≤ lam) (hη0 : 0 ≤ η) (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hmlo : 0 < mlo) (hl : lam ≤ T / 2048) (hη : η ≤ T / 2048) :
    (1 + lam) ^ 4 * (1 + (η + 256 * η / mlo)) ≤ 1 + 100 * T * (1 + 8 / mlo) ∧
    (1 + lam) ^ 4 * (1 + (2 * η + 256 * (2 * η) / (mlo / 2))) ≤ 1 + 100 * T * (1 + 8 / mlo) := by
  have hl1 : lam ≤ 1 := by linarith
  have h4 := fn_pow4 hl0 hl1
  have hθ0 : 0 ≤ 2 * η + 256 * (2 * η) / (mlo / 2) := by positivity
  have hθ : η + 256 * η / mlo ≤ 2 * η + 256 * (2 * η) / (mlo / 2) := by
    have : 256 * η / mlo ≤ 256 * (2 * η) / (mlo / 2) := by
      rw [show 256 * (2 * η) / (mlo / 2) = 4 * (256 * η / mlo) by field_simp; ring]
      have : 0 ≤ 256 * η / mlo := by positivity
      linarith
    linarith
  have key : (1 + lam) ^ 4 * (1 + (2 * η + 256 * (2 * η) / (mlo / 2))) ≤
      1 + 100 * T * (1 + 8 / mlo) := by
    set θ := 2 * η + 256 * (2 * η) / (mlo / 2) with hθdef
    have h5 : (1 + lam) ^ 4 * (1 + θ) ≤ (1 + 15 * lam) * (1 + θ) :=
      mul_le_mul_of_nonneg_right h4 (by linarith)
    have h6 : (1 + 15 * lam) * (1 + θ) ≤ 1 + 15 * lam + 16 * θ := by nlinarith
    have h7 : 15 * lam + 16 * θ ≤ 100 * T * (1 + 8 / mlo) := by
      have e : 16 * θ = 32 * η + 16384 * η / mlo := by
        rw [hθdef]; field_simp; ring
      rw [e]
      have h8 : 16384 * η / mlo ≤ 16384 * (T / 2048) / mlo := by gcongr
      have h9 : 0 ≤ T / mlo := by positivity
      have e2 : 16384 * (T / 2048) / mlo = 8 * (T / mlo) := by field_simp; ring
      have e3 : 100 * T * (1 + 8 / mlo) = 100 * T + 800 * (T / mlo) := by field_simp; ring
      rw [e3]
      nlinarith
    linarith
  exact ⟨((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans key), key⟩

/-- `√y / √ŷ ≤ 1 + ρ` when `y ≤ (1 + ρ) ŷ`. -/
private lemma fn_sqrt_ratio {y yh ρ : ℝ} (hyh : 0 < yh) (hρ : 0 ≤ ρ) (h : y ≤ (1 + ρ) * yh) :
    Real.sqrt y * (Real.sqrt yh)⁻¹ ≤ 1 + ρ := by
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.2 hyh)]
  calc Real.sqrt y ≤ Real.sqrt ((1 + ρ) ^ 2 * yh) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hρ hyh.le, mul_nonneg (mul_nonneg hρ hρ)
                               hyh.le])
    _ = (1 + ρ) * Real.sqrt yh := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

/-- `√t ≤ r` when `t ≤ r²`. -/
private lemma fn_sqrt_le {t r : ℝ} (hr : 0 ≤ r) (h : t ≤ r ^ 2) : Real.sqrt t ≤ r :=
  Real.sqrt_le_iff.2 ⟨hr, h⟩

/-- `(√t)⁻¹ ≤ r⁻¹` when `r² ≤ t`, `r > 0`. -/
private lemma fn_sqrt_inv_le {t r : ℝ} (hr : 0 < r) (h : r ^ 2 ≤ t) : (Real.sqrt t)⁻¹ ≤ r⁻¹ := by
  apply inv_anti₀ hr
  exact Real.le_sqrt_of_sq_le h  

end Numerics


section Main

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- A real symmetric matrix plus a real diagonal is real symmetric. -/
private lemma fn_realSym_add {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) (U : Site l → ℝ) :
    RealSym (H + diagonal fun x => ((U x : ℝ) : ℂ)) :=
  ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (U x))), by
    intro x z
    rw [Matrix.add_apply, Complex.add_im]
    have h2 : (diagonal (fun x => ((U x : ℝ) : ℂ)) x z).im = 0 := by
      by_cases h : x = z
      · subst h; simp
      · simp [diagonal_apply_ne _ h]
    rw [hH.2 x z, h2, add_zero]⟩

omit [NeZero l] in
/-- The pencil of `H + diag U` at `v` is the pencil of `H` at `ν` plus the diagonal
`U − β(v − ν)`. -/
private lemma fn_pencil_add (H : Matrix (Site l) (Site l) ℂ) (U : Site l → ℂ) (E β : ℝ)
    (ν v : Site l → ℂ) :
    fieldPencil (H + diagonal U) E β v = fieldPencil H E β ν +
      diagonal (fun x => U x - (β : ℂ) * (v x - ν x)) := by
  rw [root_pencil_eq, root_pencil_eq]
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_apply_eq]
    ring
  · simp [h]

/-- The cell form is nonnegative for nonnegative masses. -/
private lemma fn_form_nonneg (Gr : CellGrid l) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (f : Site l → ℝ) : 0 ≤ Gr.form c f := by
  rw [fn_form_eq]
  refine add_nonneg (Finset.sum_nonneg fun I _ => fn_cellVar_nonneg Gr hc f I) ?_
  classical
  unfold fixedNorm_adjSum
  exact Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => by split_ifs <;> positivity

/-- Cell masses of a pointwise lower bound. -/
private lemma fn_cellMass_lo (Gr : CellGrid l) {c c' : Site l → ℝ} {η : ℝ}
    (h : ∀ a, (1 - η) * c a ≤ c' a) (I : Fin Gr.k₁ × Fin Gr.k₂) :
    (1 - η) * Gr.cellMass c I ≤ Gr.cellMass c' I := by
  unfold CellGrid.cellMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs
  · exact h a
  · simp


private lemma fn_num {s cκ : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 1 / 2) (hc0 : 0 < cκ) (hc1 : cκ ≤ 1)
    (hsc : s ≤ cκ ^ 2 / 16) :
    4 * s ^ 950 ≤ s / 2 ∧ 10 * s ^ 910 ≤ 1 ∧ 1 ≤ (cκ ^ 2 * s ^ 11)⁻¹ ∧
    8 * s ^ 949 + 2 / s * (2 * (cκ ^ 2 * s ^ 11)⁻¹) * (5 * s ^ 950) * (2 / s) ≤ s ^ 900 / 2048 ∧
    12 * s ^ 949 ≤ s ^ 900 / 2048 ∧ s ^ 900 ≤ 1 := by
  have hcκ2 : 0 < cκ ^ 2 := by positivity
  have hs1 : s ≤ 1 := by linarith
  have hpk : ∀ k n : ℕ, k ≤ n → s ^ n ≤ s ^ k := fun k n h => pow_le_pow_of_le_one hs0.le hs1 h
  have h36 : s ^ 36 ≤ 1 / 2 ^ 36 := by
    have := pow_le_pow_left₀ hs0.le hs2 36
    simpa [div_pow] using this
  have h36' : s ^ 36 ≤ 1 / 1000000 := h36.trans (by norm_num)
  have hs36 : 0 ≤ s ^ 36 := by positivity
  have hs3 : s ^ 949 ≤ s ^ 3 := hpk 3 949 (by norm_num)
  have hs3' : s ^ 3 ≤ 1 / 8 := by
    have := pow_le_pow_left₀ hs0.le hs2 3
    simpa [div_pow] using this.trans (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : s ^ 950 = s * s ^ 949 := by ring
    rw [e]; nlinarith [hs3, hs3', pow_nonneg hs0.le 949]
  · have := hpk 36 910 (by norm_num)
    linarith
  · rw [one_le_inv₀ (by positivity)]
    have h1 : s ^ 11 ≤ 1 := pow_le_one₀ hs0.le hs1
    have h2 : cκ ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_nonneg hs0.le 11]
  · -- the main smallness
    have e : 2 / s * (2 * (cκ ^ 2 * s ^ 11)⁻¹) * (5 * s ^ 950) * (2 / s) = 40 * s ^ 937 / cκ ^ 2 :=
        by
      field_simp
      ring
    rw [e]
    have h37 : s ^ 937 = s ^ 900 * s ^ 37 := by ring
    have hq : s ^ 37 / cκ ^ 2 ≤ s ^ 36 / 16 := by
      rw [div_le_iff₀ hcκ2, show s ^ 37 = s ^ 36 * s by ring]
      nlinarith [hs36, hsc]
    have h49 : s ^ 949 = s ^ 900 * s ^ 49 := by ring
    have h49' : s ^ 49 ≤ s ^ 36 := hpk 36 49 (by norm_num)
    have hT : 0 ≤ s ^ 900 := by positivity
    have : 40 * s ^ 937 / cκ ^ 2 = 40 * s ^ 900 * (s ^ 37 / cκ ^ 2) := by
      rw [h37]; ring
    rw [this, h49]
    have : 40 * s ^ 900 * (s ^ 37 / cκ ^ 2) ≤ 40 * s ^ 900 * (s ^ 36 / 16) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h49' hT]
  · have h49 : s ^ 949 = s ^ 900 * s ^ 49 := by ring
    have h49' : s ^ 49 ≤ s ^ 36 := hpk 36 49 (by norm_num)
    have hT : 0 ≤ s ^ 900 := by positivity
    rw [h49]
    nlinarith [mul_le_mul_of_nonneg_left h49' hT]
  · exact pow_le_one₀ hs0.le hs1

open scoped Classical in
/-- The passage of the form bounds from the masses `d.mass` to the masses `d'.mass`, given the
comparison of the Laplacian forms. -/
private lemma fn_final (d d' : RespData l) (Gr : CellGrid l) {κm κp ℓ : ℝ}
    (hcomp : Gr.Comparable κm κp ℓ) {η lam ε mlo bf Bf : ℝ} (hbf : 0 ≤ bf) (hmlo : 0 < mlo)
    (hc0 : ∀ a, 0 < d.mass a) (hc0' : ∀ a, 0 < d'.mass a) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hmrel : ∀ a, |d'.mass a - d.mass a| ≤ η * d.mass a) (hlam0 : 0 ≤ lam)
    (hLap1 : ∀ f, lapForm d f ≤ (1 + lam) ^ 4 * lapForm d' f)
    (hLap2 : ∀ f, lapForm d' f ≤ (1 + lam) ^ 4 * lapForm d f)
    (hLnn : ∀ f, 0 ≤ lapForm d f) (hLnn' : ∀ f, 0 ≤ lapForm d' f)
    (hcl1 : (1 + lam) ^ 4 * (1 + (η + 256 * η / mlo)) ≤ 1 + ε)
    (hcl2 : (1 + lam) ^ 4 * (1 + (2 * η + 256 * (2 * η) / (mlo / 2))) ≤ 1 + ε)
    (hFB : FormBounds d Gr bf Bf) (hmass : ∀ I, mlo ≤ Gr.cellMass d.mass I) :
    FormBounds d' Gr (bf * (1 - ε)) (Bf * (1 + ε)) := by
  have hdeg : ∀ I, (Finset.univ.filter fun I' => Gr.Adj I I').card ≤ 8 := fn_adj_card Gr hcomp
  have hFF1 : ∀ f, Gr.form d'.mass f ≤ (1 + (η + 256 * η / mlo)) * Gr.form d.mass f := fun f => by
    have := fn_form_le Gr hdeg hη0 (by linarith) hmlo hc0 hmrel hmass f
    linarith
  have hlow : ∀ a, (1 - η) * d.mass a ≤ d'.mass a := fun a => by
    have := (abs_le.1 (hmrel a)).1
    nlinarith
  have hmass' : ∀ I, mlo / 2 ≤ Gr.cellMass d'.mass I := fun I => by
    have h1 := fn_cellMass_lo Gr hlow I
    have h2 := hmass I
    nlinarith
  have hmrel' : ∀ a, |d.mass a - d'.mass a| ≤ 2 * η * d'.mass a := fun a => by
    have h1 := abs_le.1 (hmrel a)
    have h2 := hlow a
    have h3 := hc0 a
    rw [abs_le]
    constructor <;> nlinarith
  have hFF2 : ∀ f, Gr.form d.mass f ≤
      (1 + (2 * η + 256 * (2 * η) / (mlo / 2))) * Gr.form d'.mass f := fun f => by
    have := fn_form_le Gr hdeg (by linarith) (by linarith) (by linarith) hc0' hmrel' hmass' f
    linarith
  have hΛ0 : 0 ≤ (1 + lam) ^ 4 := by positivity
  intro f
  obtain ⟨hlo, hup⟩ := hFB f
  have hF0 := fn_form_nonneg Gr (fun a => (hc0 a).le) f
  have hF0' := fn_form_nonneg Gr (fun a => (hc0' a).le) f
  have hL0' := hLnn' f
  have hK1 := hLap1 f
  have hK2 := hLap2 f
  have hG1 := hFF1 f
  have hG2 := hFF2 f
  constructor
  · -- the lower bound
    have h1 : bf * Gr.form d'.mass f ≤ (1 + ε) * lapForm d' f := by
      calc bf * Gr.form d'.mass f ≤ bf * ((1 + (η + 256 * η / mlo)) * Gr.form d.mass f) :=
            mul_le_mul_of_nonneg_left hG1 hbf
        _ = (1 + (η + 256 * η / mlo)) * (bf * Gr.form d.mass f) := by ring
        _ ≤ (1 + (η + 256 * η / mlo)) * lapForm d f :=
            mul_le_mul_of_nonneg_left hlo (by positivity)
        _ ≤ (1 + (η + 256 * η / mlo)) * ((1 + lam) ^ 4 * lapForm d' f) :=
            mul_le_mul_of_nonneg_left hK1 (by positivity)
        _ = ((1 + lam) ^ 4 * (1 + (η + 256 * η / mlo))) * lapForm d' f := by ring
        _ ≤ (1 + ε) * lapForm d' f := mul_le_mul_of_nonneg_right hcl1 hL0'
    rcases le_or_gt ε 1 with hε1 | hε1
    · calc bf * (1 - ε) * Gr.form d'.mass f = (1 - ε) * (bf * Gr.form d'.mass f) := by ring
        _ ≤ (1 - ε) * ((1 + ε) * lapForm d' f) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (1 - ε ^ 2) * lapForm d' f := by ring
        _ ≤ lapForm d' f := by nlinarith [sq_nonneg ε]
    · have : bf * (1 - ε) * Gr.form d'.mass f ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hbf (by linarith)) hF0'
      linarith
  · -- the upper bound
    rcases hF0.eq_or_lt with hF | hF
    · have h1 : lapForm d f ≤ 0 := by rw [← hF] at hup; linarith
      have h2 : lapForm d' f ≤ 0 := by nlinarith
      have h3 : Gr.form d'.mass f ≤ 0 := by rw [← hF] at hG1; linarith
      have h4 : Gr.form d'.mass f = 0 := le_antisymm h3 hF0'
      rw [h4, mul_zero]
      exact h2
    · have hBf : 0 ≤ Bf := by
        by_contra hcon
        push Not at hcon
        have := mul_neg_of_neg_of_pos hcon hF
        linarith [hup, hLnn f]
      calc lapForm d' f ≤ (1 + lam) ^ 4 * lapForm d f := hK2
        _ ≤ (1 + lam) ^ 4 * (Bf * Gr.form d.mass f) := mul_le_mul_of_nonneg_left hup hΛ0
        _ ≤ (1 + lam) ^ 4 * (Bf * ((1 + (2 * η + 256 * (2 * η) / (mlo / 2))) * Gr.form d'.mass f))
            :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG2 hBf) hΛ0
        _ = Bf * (((1 + lam) ^ 4 * (1 + (2 * η + 256 * (2 * η) / (mlo / 2)))) *
              Gr.form d'.mass f) := by ring
        _ ≤ Bf * ((1 + ε) * Gr.form d'.mass f) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcl2 hF0') hBf
        _ = Bf * (1 + ε) * Gr.form d'.mass f := by ring

/-- The Laplacian forms at two roots, from the comparison of their commutator forms. -/
private lemma fn_lap_cmp (d d' : RespData l) (hm : 0 < d.m) (hm' : d'.m = d.m)
    (hβ0 : 0 < d.β) (hβ0' : 0 < d'.β)
    (hy : ∀ a, 0 < d.y a) (hy' : ∀ a, 0 < d'.y a)
    (hCT : d.Cᵀ = d.C) (hrow : ∀ a, ∑ b, d.mass b * d.D a b = 1)
    (hCT' : d'.Cᵀ = d'.C) (hrow' : ∀ a, ∑ b, d'.mass b * d'.D a b = 1) {lam : ℝ}
    (hD1 : ∀ f : Site l → ℝ, ∑ a, ∑ b, ‖d.C a b‖ ^ 2 * (f a - f b) ^ 2 ≤
      (1 + lam) ^ 4 * ∑ a, ∑ b, ‖d'.C a b‖ ^ 2 * (f a - f b) ^ 2)
    (hD2 : ∀ f : Site l → ℝ, ∑ a, ∑ b, ‖d'.C a b‖ ^ 2 * (f a - f b) ^ 2 ≤
      (1 + lam) ^ 4 * ∑ a, ∑ b, ‖d.C a b‖ ^ 2 * (f a - f b) ^ 2) :
    (∀ f, lapForm d f ≤ (1 + lam) ^ 4 * lapForm d' f) ∧
    (∀ f, lapForm d' f ≤ (1 + lam) ^ 4 * lapForm d f) ∧
    (∀ f, 0 ≤ lapForm d f) ∧ (∀ f, 0 ≤ lapForm d' f) := by
  have hlap := fn_lap_eq d hm hy hβ0 hCT hrow
  have hlap' := fn_lap_eq d' (hm' ▸ hm) hy' hβ0' hCT' hrow'
  rw [hm'] at hlap'
  have hm2 : 0 ≤ 1 / (2 * d.m) := by have := hm; positivity
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_, fun f => ?_⟩
  · rw [hlap f, hlap' f]
    calc 1 / (2 * d.m) * ∑ a, ∑ b, ‖d.C a b‖ ^ 2 * (f a - f b) ^ 2
        ≤ 1 / (2 * d.m) * ((1 + lam) ^ 4 * ∑ a, ∑ b, ‖d'.C a b‖ ^ 2 * (f a - f b) ^ 2) :=
          mul_le_mul_of_nonneg_left (hD1 f) hm2
      _ = _ := by ring
  · rw [hlap f, hlap' f]
    calc 1 / (2 * d.m) * ∑ a, ∑ b, ‖d'.C a b‖ ^ 2 * (f a - f b) ^ 2
        ≤ 1 / (2 * d.m) * ((1 + lam) ^ 4 * ∑ a, ∑ b, ‖d.C a b‖ ^ 2 * (f a - f b) ^ 2) :=
          mul_le_mul_of_nonneg_left (hD2 f) hm2
      _ = _ := by ring
  · rw [hlap f]
    exact mul_nonneg hm2 (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity)
  · rw [hlap' f]
    exact mul_nonneg hm2 (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity)

open scoped Classical in
/-- The form comparison of the theorem, in the variable `s = b^{1/10}`. -/
private lemma fn_main {q cκ s m β E u mlo bf Bf κm κp ℓ : ℝ}
    (hq : 0 ≤ q ∧ q < 1) (hc : 0 < cκ ∧ cκ ≤ 1) (hs0 : 0 < s) (hs2 : s ≤ 1 / 2)
    (hsc : s ≤ cκ ^ 2 / 16) (hsq : q + s ^ 800 < 1) (hm : 0 < m)
    (hβlo : cκ ^ 2 * s ^ 10 ≤ β) (hβ1 : β ≤ 1)
    {H : Matrix (Site l) (Site l) ℂ} {ν ν' : Site l → ℂ} (hH : RealSym H)
    (hroot : IsPositiveRoot H E β ν) (hgap : OpNormLe (analyticQ (fieldPencil H E β ν)⁻¹ β) q)
    (hcap : ∀ x, ‖ν x‖ + 1 / (ν x).im ≤ s⁻¹)
    {U : Site l → ℝ} (hU : ∀ x, |U x| ≤ u) (hu : u ≤ s ^ 1000)
    (hroot' : IsPositiveRoot (H + diagonal fun x => ((U x : ℝ) : ℂ)) E β ν')
    (hδ : ∀ x, ‖ν' x - ν x‖ ≤ 4 * s ^ 950)
    (hGdiff : OpNormLe ((fieldPencil (H + diagonal fun x => ((U x : ℝ) : ℂ)) E β ν')⁻¹ -
      (fieldPencil H E β ν)⁻¹) (10 * s ^ 910))
    (hgap' : OpNormLe (analyticQ (fieldPencil (H + diagonal fun x => ((U x : ℝ) : ℂ)) E β ν')⁻¹ β)
      (q + s ^ 800))
    (Gr : CellGrid l) (hcomp : Gr.Comparable κm κp ℓ) (hbf : 0 ≤ bf) (hmlo : 0 < mlo)
    (hFB : FormBounds ⟨m, β, (fieldPencil H E β ν)⁻¹, ν⟩ Gr bf Bf)
    (hmass : ∀ I, mlo ≤ Gr.cellMass (RespData.mass ⟨m, β, (fieldPencil H E β ν)⁻¹, ν⟩) I) :
    FormBounds ⟨m, β, (fieldPencil (H + diagonal fun x => ((U x : ℝ) : ℂ)) E β ν')⁻¹, ν'⟩ Gr
      (bf * (1 - 100 * s ^ 900 * (1 + 8 / mlo)))
      (Bf * (1 + 100 * s ^ 900 * (1 + 8 / mlo))) := by
  have hcκ2 : 0 < cκ ^ 2 := by have := hc.1; positivity
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβlo
  have hHh := fn_realSym_add hH U
  -- the data at the two roots
  set P := fieldPencil H E β ν with hP
  set Ph := fieldPencil (H + diagonal fun x => ((U x : ℝ) : ℂ)) E β ν' with hPh
  set d : RespData l := ⟨m, β, P⁻¹, ν⟩ with hd
  set d' : RespData l := ⟨m, β, Ph⁻¹, ν'⟩ with hd'
  -- the sizes of the imaginary parts
  have hy : ∀ x, s ≤ d.y x ∧ d.y x ≤ s⁻¹ := by
    intro x
    have h0 : 0 < (ν x).im := hroot.2.2 x
    have h1 := hcap x
    have h2 : 1 / (ν x).im ≤ s⁻¹ := by
      have := norm_nonneg (ν x); linarith
    refine ⟨?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      have := one_div_lt_one_div_of_lt h0 hcon
      rw [one_div s] at this
      linarith
    · have := Complex.im_le_norm (ν x)
      have h3 : 0 < 1 / (ν x).im := by positivity
      change (ν x).im ≤ s⁻¹
      linarith
  have hs1 : s ≤ 1 := by linarith
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6⟩ := fn_num hs0 hs2 hc.1 hc.2 hsc
  have hsinv : 2 ≤ s⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hs0]; linarith
  -- the imaginary parts at the shifted root
  have hdy : ∀ x, |d'.y x - d.y x| ≤ 4 * s ^ 950 := fun x => by
    have := Complex.abs_im_le_norm (ν' x - ν x)
    rw [Complex.sub_im] at this
    exact this.trans (hδ x)
  have hy' : ∀ x, s / 2 ≤ d'.y x ∧ d'.y x ≤ 2 / s := by
    intro x
    have h1 := abs_le.1 (hdy x)
    have h2 := hy x
    refine ⟨by linarith [h2.1, h1.1, hn1], ?_⟩
    have : s⁻¹ + s / 2 ≤ 2 / s := by
      have e : 2 / s = 2 * s⁻¹ := by ring
      rw [e]; linarith [hsinv, hs1]
    linarith [h2.2, h1.2, hn1]
  have hypos : ∀ x, 0 < d.y x := fun x => lt_of_lt_of_le hs0 (hy x).1
  have hypos' : ∀ x, 0 < d'.y x := fun x => lt_of_lt_of_le (by positivity) (hy' x).1
  -- symmetry and Ward at both roots
  have hGs : (P⁻¹)ᵀ = P⁻¹ := by
    ext x z
    exact root_resolvent_symm hH.1 hH.2 hroot.1 x z
  have hGhs : (Ph⁻¹)ᵀ = Ph⁻¹ := by
    ext x z
    exact root_resolvent_symm hHh.1 hHh.2 hroot'.1 x z
  have hq' : 0 ≤ q + s ^ 800 ∧ q + s ^ 800 < 1 := ⟨by have := hq.1; positivity, hsq⟩
  obtain ⟨hCT, -, -, -, -, hrow, -⟩ := resp_markov hH.1 hH.2 (E := E) d hm hβ0 hroot rfl hq hgap
  obtain ⟨hCT', -, -, -, -, hrow', -⟩ :=
    resp_markov hHh.1 hHh.2 (E := E) d' hm hβ0 hroot' rfl hq' hgap'
  have hlap := fn_lap_eq d hm hypos hβ0 hCT hrow
  have hlap' := fn_lap_eq d' hm hypos' hβ0 hCT' hrow'
  -- the perturbation `Ph = P + diag w` and the two resolvent relations
  set w : Site l → ℂ := fun x => (U x : ℂ) - (β : ℂ) * (ν' x - ν x) with hw
  have hPhP : Ph = P + diagonal w :=
    fn_pencil_add H (fun x => (U x : ℂ)) E β ν ν'
  have hPPh : P = Ph + diagonal (fun x => -w x) := by
    rw [hPhP]
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  have hrel1 : P⁻¹ = Ph⁻¹ + P⁻¹ * diagonal w * Ph⁻¹ :=
    fn_resolvent_rel hroot.1 hroot'.1 hPhP
  have hrel2 : Ph⁻¹ = P⁻¹ + Ph⁻¹ * diagonal (fun x => -w x) * P⁻¹ :=
    fn_resolvent_rel hroot'.1 hroot.1 hPPh
  -- the sizes of the resolvents and of the perturbation
  set g₀ : ℝ := (cκ ^ 2 * s ^ 11)⁻¹ with hg₀
  have hg₀0 : 0 ≤ g₀ := by positivity
  have hG00 : OpNormLe P⁻¹ g₀ := by
    have h1 : OpNormLe P⁻¹ (β * s)⁻¹ :=
      fn_res_norm hH.1 hβ0 hs0 fun x => (hy x).1
    have h2 : (β * s)⁻¹ ≤ g₀ := by
      apply inv_anti₀ (by positivity)
      calc cκ ^ 2 * s ^ 11 = (cκ ^ 2 * s ^ 10) * s := by ring
        _ ≤ β * s := mul_le_mul_of_nonneg_right hβlo hs0.le
    exact fn_op_mono (by positivity) h2 h1
  have hG0 : OpNormLe P⁻¹ (2 * g₀) := fn_op_mono hg₀0 (by linarith) hG00
  have hGh0 : OpNormLe Ph⁻¹ (2 * g₀) := by
    have := fn_op_add (by positivity) hg₀0 hGdiff hG00
    rw [sub_add_cancel] at this
    exact fn_op_mono (by positivity) (by linarith) this
  have hwB : ∀ a, ‖w a‖ ≤ 5 * s ^ 950 := by
    intro a
    have h1 : ‖w a‖ ≤ ‖((U a : ℝ) : ℂ)‖ + ‖(β : ℂ) * (ν' a - ν a)‖ := norm_sub_le _ _
    have h2 : ‖((U a : ℝ) : ℂ)‖ ≤ s ^ 950 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have : s ^ 1000 ≤ s ^ 950 := pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
      linarith [hU a, hu]
    have h3 : ‖(β : ℂ) * (ν' a - ν a)‖ ≤ 4 * s ^ 950 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
      calc β * ‖ν' a - ν a‖ ≤ 1 * (4 * s ^ 950) :=
            mul_le_mul hβ1 (hδ a) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    linarith
  have hwB' : ∀ a, ‖-w a‖ ≤ 5 * s ^ 950 := fun a => by rw [norm_neg]; exact hwB a
  -- the square roots
  have hr : ∀ t : ℝ, t ≤ 2 / s → Real.sqrt t ≤ 2 / s := by
    intro t ht
    refine fn_sqrt_le (by positivity) (ht.trans ?_)
    have h1 : 1 ≤ 2 / s := by rw [le_div_iff₀ hs0]; linarith
    nlinarith
  have hri : ∀ t : ℝ, s / 2 ≤ t → (Real.sqrt t)⁻¹ ≤ 2 / s := by
    intro t ht
    have := fn_sqrt_inv_le (r := s / 2) (by positivity) (by nlinarith) (t := t)
    rwa [inv_div] at this
  have hrd : ∀ a, Real.sqrt (d.y a) ≤ 2 / s := fun a => hr _ (by
    have := (hy a).2
    have e : 2 / s = 2 * s⁻¹ := by ring
    rw [e]; linarith)
  have hrd' : ∀ a, Real.sqrt (d'.y a) ≤ 2 / s := fun a => hr _ (hy' a).2
  have hrid : ∀ a, (Real.sqrt (d.y a))⁻¹ ≤ 2 / s := fun a => hri _ (by linarith [(hy a).1])
  have hrid' : ∀ a, (Real.sqrt (d'.y a))⁻¹ ≤ 2 / s := fun a => hri _ (hy' a).1
  have hρ1 : ∀ a, Real.sqrt (d.y a) * (Real.sqrt (d'.y a))⁻¹ ≤ 1 + 8 * s ^ 949 := by
    intro a
    refine fn_sqrt_ratio (hypos' a) (by positivity) ?_
    have h1 := (abs_le.1 (hdy a)).1
    have h2 := (hy' a).1
    have : 4 * s ^ 950 ≤ 8 * s ^ 949 * d'.y a := by
      calc 4 * s ^ 950 = 8 * s ^ 949 * (s / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have hρ2 : ∀ a, Real.sqrt (d'.y a) * (Real.sqrt (d.y a))⁻¹ ≤ 1 + 8 * s ^ 949 := by
    intro a
    refine fn_sqrt_ratio (hypos a) (by positivity) ?_
    have h1 := (abs_le.1 (hdy a)).2
    have h2 := (hy a).1
    have : 4 * s ^ 950 ≤ 8 * s ^ 949 * d.y a := by
      calc 4 * s ^ 950 ≤ 8 * s ^ 949 * s := by nlinarith [pow_nonneg hs0.le 949]
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  -- the comparison of the commutator forms in both directions
  set lam : ℝ := 8 * s ^ 949 + 2 / s * (2 * g₀) * (5 * s ^ 950) * (2 / s) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hD1 := fun f => fn_dir d d' rfl hypos' hGs hGhs w hrel1 hG0 (by positivity)
    (by positivity) (by positivity) (by positivity) hwB hrd hrid' hρ1 f
  have hD2 := fun f => fn_dir d' d rfl hypos hGhs hGs (fun x => -w x) hrel2 hGh0 (by positivity)
    (by positivity) (by positivity) (by positivity) hwB' hrd' hrid hρ2 f
  -- the forms of the Laplacians and the masses
  obtain ⟨hLap1, hLap2, hLnn, hLnn'⟩ := fn_lap_cmp d d' hm rfl hβ0 hβ0 hypos hypos' hCT hrow hCT'
    hrow' hD1 hD2
  have hh : 0 < d.h := div_pos hβ0 hm
  have hc0 : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hypos a) 2)
  have hc0' : ∀ a, 0 < d'.mass a := fun a => mul_pos hh (pow_pos (hypos' a) 2)
  have hη0 : 0 < 12 * s ^ 949 := by positivity
  have hη4 : 12 * s ^ 949 ≤ 1 / 4 := by
    have : s ^ 900 / 2048 ≤ 1 / 2048 := by gcongr
    linarith
  have hmrel : ∀ a, |d'.mass a - d.mass a| ≤ 12 * s ^ 949 * d.mass a := by
    intro a
    have hya := hy a
    have h1 := hdy a
    have h3 : d'.y a + d.y a ≤ 3 * d.y a := by linarith [hn1, hya.1, (abs_le.1 h1).2]
    have h4 : 0 ≤ d'.y a + d.y a := by linarith [(hypos a), hypos' a]
    have e : d'.mass a - d.mass a = d.h * ((d'.y a - d.y a) * (d'.y a + d.y a)) := by
      change d.h * d'.y a ^ 2 - d.h * d.y a ^ 2 = _
      ring
    rw [e, abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg h4]
    have h5 : |d'.y a - d.y a| * (d'.y a + d.y a) ≤ 4 * s ^ 950 * (3 * d.y a) :=
      mul_le_mul h1 h3 h4 (by positivity)
    calc d.h * (|d'.y a - d.y a| * (d'.y a + d.y a)) ≤ d.h * (4 * s ^ 950 * (3 * d.y a)) :=
          mul_le_mul_of_nonneg_left h5 hh.le
      _ ≤ 12 * s ^ 949 * d.mass a := by
          change _ ≤ 12 * s ^ 949 * (d.h * d.y a ^ 2)
          have : 4 * s ^ 950 * (3 * d.y a) ≤ 12 * s ^ 949 * d.y a ^ 2 := by
            have e1 : 4 * s ^ 950 * (3 * d.y a) = 12 * s ^ 949 * (s * d.y a) := by ring
            rw [e1]
            have : s * d.y a ≤ d.y a ^ 2 := by nlinarith [hya.1, hypos a]
            exact mul_le_mul_of_nonneg_left this (by positivity)
          nlinarith
  have hcl := fn_close hlam0 hη0.le (T := s ^ 900) (by positivity) hn6 hmlo hn4 hn5
  exact fn_final d d' Gr hcomp hbf hmlo hc0 hc0' hη0 hη4 hmrel hlam0 hLap1 hLap2
    hLnn hLnn' hcl.1 hcl.2 hFB hmass

end Main


/-- The form comparison for a real shift: the form bounds (9.1) pass to the
shifted root with the factors `1 ∓ ε`, `ε = 100b^{90}(1 + 8/m_lo)`. -/
theorem ct_form_shift (q cκ : ℝ) (hq : 0 ≤ q ∧ q < 1) (hc : 0 < cκ ∧ cκ ≤ 1) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∀ (l : ℕ) [NeZero l], 1 + Real.log ((l : ℝ) ^ 2) ≤ b ^ (-(1 / 2 : ℝ)) →
    ∀ (m β : ℝ), 0 < m → cκ ^ 2 * b ≤ β → β ≤ 1 →
    ∀ (H : Matrix (Site l) (Site l) ℂ) (E : ℝ) (ν ν' : Site l → ℂ), RealSym H →
      IsPositiveRoot H E β ν → OpNormLe (analyticQ (fieldPencil H E β ν)⁻¹ β) q →
      (∀ x, ‖ν x‖ + 1 / (ν x).im ≤ b ^ (-(1 / 10 : ℝ))) →
    ∀ (U : Site l → ℝ) (u : ℝ), (∀ x, |U x| ≤ u) → u ≤ b ^ (100 : ℕ) →
      IsPositiveRoot (H + diagonal fun x => ((U x : ℝ) : ℂ)) E β ν' →
      (∀ x, ‖ν' x - ν x‖ ≤ b ^ (30 : ℕ)) →
    ∀ (Gr : CellGrid l) (κm κp ℓ bf Bf mlo : ℝ), Gr.Comparable κm κp ℓ → 0 ≤ bf → 0 < mlo →
      FormBounds ⟨m, β, (fieldPencil H E β ν)⁻¹, ν⟩ Gr bf Bf →
      (∀ I, mlo ≤ Gr.cellMass (RespData.mass ⟨m, β, (fieldPencil H E β ν)⁻¹, ν⟩) I) →
      FormBounds ⟨m, β, (fieldPencil (H + diagonal fun x => ((U x : ℝ) : ℂ)) E β ν')⁻¹, ν'⟩ Gr
        (bf * (1 - 100 * b ^ (90 : ℕ) * (1 + 8 / mlo)))
        (Bf * (1 + 100 * b ^ (90 : ℕ) * (1 + 8 / mlo))) := by
  obtain ⟨b₁, hb₁, -, hshift⟩ := ct_shift q cκ hq hc
  have hcκ2 : 0 < cκ ^ 2 := by have := hc.1; positivity
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = min (1 / 2) (min (cκ ^ 2 / 16) ((1 - q) / 2)) := ⟨_, rfl⟩
  have hs₀0 : 0 < s₀ := by
    rw [hs₀]
    exact lt_min (by norm_num) (lt_min (by positivity) (by linarith [hq.2]))
  refine ⟨min b₁ (s₀ ^ 10), lt_min hb₁ (pow_pos hs₀0 10), ?_⟩
  intro b hb hbb l _ hl m β hm hβlo hβ1 H E ν ν' hH hroot hgap hcap U u hU hu hroot' hν' Gr κm κp ℓ
    bf Bf mlo hcomp hbf hmlo hFB hmass
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = b ^ (1 / 10 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos hb _
  have hsb : s ^ 10 = b := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  have hss₀ : s ≤ s₀ := by
    have : s ^ 10 ≤ s₀ ^ 10 := by rw [hsb]; exact hbb.trans (min_le_right _ _)
    exact (pow_le_pow_iff_left₀ hs0.le hs₀0.le (by norm_num)).1 this
  have hs2 : s ≤ 1 / 2 := hss₀.trans (by rw [hs₀]; exact min_le_left _ _)
  have hsc : s ≤ cκ ^ 2 / 16 :=
    hss₀.trans (by rw [hs₀]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hsq1 : s ≤ (1 - q) / 2 :=
    hss₀.trans (by rw [hs₀]; exact (min_le_right _ _).trans (min_le_right _ _))
  have hsq : q + s ^ 800 < 1 := by
    have : s ^ 800 ≤ s := pow_le_of_le_one hs0.le (by linarith) (by norm_num)
    linarith [hq.2]
  have hbk : ∀ k : ℕ, b ^ k = s ^ (10 * k) := fun k => by rw [← hsb, ← pow_mul]
  have hcap' : ∀ x, ‖ν x‖ + 1 / (ν x).im ≤ s⁻¹ := by
    intro x
    have := hcap x
    rwa [Real.rpow_neg hb.le, ← hs] at this
  have hu' : u ≤ s ^ 1000 := by
    have := hbk 100
    rw [this] at hu
    exact hu
  have hβlo' : cκ ^ 2 * s ^ 10 ≤ β := by rw [hsb]; exact hβlo
  obtain ⟨νt, hrt, hdist, hGd, hgt, huniq⟩ := hshift b hb (hbb.trans (min_le_left _ _)) l hl β
    hβlo hβ1 H E ν hH hroot hgap hcap (fun x => ((U x : ℝ) : ℂ)) u
    (fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hU x) hu
  have hνt : ν' = νt := huniq ν' hroot'.1 hroot'.2.1 hν'
  subst hνt
  have hb0 : ∀ k : ℕ, 0 < b ^ k := fun k => pow_pos hb k
  have hrp : ∀ k : ℕ, b ^ (-(k : ℝ)) = (b ^ k)⁻¹ := fun k => by
    rw [Real.rpow_neg hb.le, Real.rpow_natCast]
  have hδ : ∀ x, ‖ν' x - ν x‖ ≤ 4 * s ^ 950 := fun x => by
    refine (hdist x).trans ?_
    have e : (-(5 : ℝ)) = -((5 : ℕ) : ℝ) := by norm_num
    rw [e, hrp 5]
    have : (b ^ 5)⁻¹ * u ≤ (b ^ 5)⁻¹ * b ^ 100 := mul_le_mul_of_nonneg_left hu (inv_nonneg.2 (hb0
        5).le)
    have h95 : b ^ 95 = s ^ 950 := by rw [hbk 95]
    have e2 : (b ^ 5)⁻¹ * b ^ 100 = s ^ 950 := by
      rw [← h95, inv_mul_eq_div, div_eq_iff (hb0 5).ne', ← pow_add]
    calc 4 * (b ^ 5)⁻¹ * u = 4 * ((b ^ 5)⁻¹ * u) := by ring
      _ ≤ 4 * s ^ 950 := by rw [← e2]; linarith
  have hGd' : OpNormLe ((fieldPencil (H + diagonal fun x => ((U x : ℝ) : ℂ)) E β ν')⁻¹ -
      (fieldPencil H E β ν)⁻¹) (10 * s ^ 910) := by
    have e : (-(9 : ℝ)) = -((9 : ℕ) : ℝ) := by norm_num
    rw [e, hrp 9] at hGd
    have : (b ^ 9)⁻¹ * u ≤ (b ^ 9)⁻¹ * b ^ 100 := mul_le_mul_of_nonneg_left hu (inv_nonneg.2 (hb0
        9).le)
    have h91 : b ^ 91 = s ^ 910 := by rw [hbk 91]
    have e2 : (b ^ 9)⁻¹ * b ^ 100 = s ^ 910 := by
      rw [← h91, inv_mul_eq_div, div_eq_iff (hb0 9).ne', ← pow_add]
    have h1 : 10 * (b ^ 9)⁻¹ * u ≤ 10 * s ^ 910 := by
      calc 10 * (b ^ 9)⁻¹ * u = 10 * ((b ^ 9)⁻¹ * u) := by ring
        _ ≤ 10 * s ^ 910 := by rw [← e2]; linarith
    have hu0 : 0 ≤ u := (abs_nonneg _).trans (hU 0)
    exact fn_op_mono (by have := hb0 9; positivity) h1 hGd
  have hgt' : OpNormLe (analyticQ (fieldPencil (H + diagonal fun x => ((U x : ℝ) : ℂ)) E β ν')⁻¹ β)
      (q + s ^ 800) := by
    rw [hbk 80] at hgt
    exact hgt
  have := fn_main hq hc hs0 hs2 hsc hsq hm hβlo' hβ1 hH hroot hgap hcap' hU hu' hroot' hδ hGd' hgt'
    Gr hcomp hbf hmlo hFB hmass
  rw [hbk 90]
  exact this


end Anderson2D.Native
