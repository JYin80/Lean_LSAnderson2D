module

public import Anderson2D.Flow.HighClosure
public import Anderson2D.SiteTest.ImproveStop
public import Anderson2D.Flow.Entrance

/-!
# The improvement and the global closure along the stopped run

The `(1/2, 2)`-comparable rectangle grid of the inner run, (7.1)–(7.2) on it from the local
tests, (9.6) at the entrance, the global smoothing at a gapped state, (9.3) on the current cells,
and the run form of the improvement (7.25) (§9.1.5).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Flow

/-- The arc index `min(⌊t/m⌋, K − 1)` of the grid with `K = max(⌊l/m⌋, 1)` arcs. -/
def highImprove_cz (l m : ℕ) (t : ZMod l) : Fin (max (l / m) 1) :=
  ⟨min (t.val / m) (max (l / m) 1 - 1), by omega⟩

/-- The length of the arc `i`: `m`, and `l − im` for the last arc. -/
def highImprove_len (l m : ℕ) (i : ℕ) : ℕ := if i = max (l / m) 1 - 1 then l - i * m else m

/-- The arc `i` starts at `im`, has length in `(0, 2m)`, at least `m` unless it is the whole
circle, ends before `l`, and is the set of `t` with index `i`. -/
private theorem hi_arc {l m : ℕ} [NeZero l] (hm : 1 ≤ m) (i : Fin (max (l / m) 1)) :
    0 < highImprove_len l m i ∧ i.val * m + highImprove_len l m i ≤ l ∧
      highImprove_len l m i < 2 * m ∧
      (m ≤ highImprove_len l m i ∨ highImprove_len l m i = l) ∧
      ∀ t : ZMod l, highImprove_cz l m t = i ↔
        i.val * m ≤ t.val ∧ t.val < i.val * m + highImprove_len l m i := by
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have hi := i.isLt
  have hqm : l / m * m ≤ l := Nat.div_mul_le_self l m
  have hlt : l < l / m * m + m := by
    have := Nat.div_add_mod l m
    have := Nat.mod_lt l (show 0 < m by omega)
    rw [Nat.mul_comm]
    omega
  obtain ⟨q, hq⟩ : ∃ q, l / m = q := ⟨_, rfl⟩
  rw [hq] at hqm hlt
  have hi' : i.val < max q 1 := by rw [← hq]; exact i.isLt
  have hcz : ∀ t : ZMod l, (highImprove_cz l m t).val = min (t.val / m) (max (l / m) 1 - 1) :=
    fun t => rfl
  have htl := fun t : ZMod l => ZMod.val_lt t
  unfold highImprove_len
  have hmi : (i.val + 1) * m = i.val * m + m := by ring
  by_cases hlast : i.val = max (l / m) 1 - 1
  · rw [ite_eq_left hlast]
    have h1 : i.val * m < l := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · have : i.val = 0 := by omega
        rw [this]; omega
      · have : (i.val + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
        omega
    have h2 : l - i.val * m < 2 * m := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · have : i.val = 0 := by omega
        rw [h0] at hlt; rw [this]; omega
      · have : i.val + 1 = q := by omega
        have : q * m = i.val * m + m := by rw [← this]; ring
        omega
    refine ⟨by omega, by omega, h2, ?_, fun t => ?_⟩
    · rcases Nat.lt_or_ge q 2 with hq2 | hq2
      · right
        have : i.val = 0 := by omega
        rw [this]; omega
      · left
        have : i.val + 1 = q := by omega
        have : q * m = i.val * m + m := by rw [← this]; ring
        omega
    · rw [Fin.ext_iff, hcz, ← hlast]
      have := htl t
      constructor
      · intro h
        refine ⟨?_, by omega⟩
        have : i.val ≤ t.val / m := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).1 this
      · intro h
        have : i.val ≤ t.val / m := (Nat.le_div_iff_mul_le (by omega)).2 h.1
        omega
  · rw [ite_eq_right hlast]
    have h1 : i.val * m + m ≤ l := by
      have : (i.val + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
      omega
    refine ⟨by omega, h1, by omega, Or.inl le_rfl, fun t => ?_⟩
    rw [Fin.ext_iff, hcz]
    have hd : t.val / m = i.val ↔ i.val * m ≤ t.val ∧ t.val < i.val * m + m := by
      rw [Nat.div_eq_iff (by omega)]
      omega
    constructor
    · intro h
      exact hd.1 (by omega)
    · intro h
      have := hd.2 h
      omega

private theorem hi_sub_val_lt {l : ℕ} [NeZero l] (a t : ZMod l) (len : ℕ)
    (h : a.val + len ≤ l) : (t - a).val < len ↔ a.val ≤ t.val ∧ t.val < a.val + len := by
  have e : t.val = ((t - a).val + a.val) % l := by
    rw [← ZMod.val_add, sub_add_cancel]
  have h1 := ZMod.val_lt (t - a)
  have h2 := ZMod.val_lt a
  have key : t.val = if (t - a).val + a.val < l then (t - a).val + a.val
      else (t - a).val + a.val - l := by
    rw [e]
    split_ifs with hc
    · exact Nat.mod_eq_of_lt hc
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  split_ifs at key <;> omega

/-- A product grid of non-wrapping intervals comparable to `ℓ ≥ 1` with `κ₋ = 1/2`, `κ₊ = 2`
(the partition of §7.2.1 with sides in `[ℓ/2, 2ℓ]`): every cell is a rectangle of the cut
torus. -/
theorem highImprove_grid (l : ℕ) [NeZero l] (ℓ : ℝ) (hℓ : 1 ≤ ℓ) :
    ∃ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2 ℓ ∧ ∀ I, IsRect (cellSet G I) := by
  obtain ⟨m, hm⟩ : ∃ m, ⌊ℓ⌋₊ = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ Nat.le_floor (by exact_mod_cast hℓ)
  have hmℓ : (m : ℝ) ≤ ℓ := hm ▸ Nat.floor_le (by linarith)
  have hℓm : ℓ < m + 1 := hm ▸ Nat.lt_floor_add_one ℓ
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hval : ∀ i : Fin (max (l / m) 1), ((i.val * m : ℕ) : ZMod l).val = i.val * m := by
    intro i
    have h1 := (hi_arc hm1 i).2.1
    have h2 := (hi_arc hm1 i).1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have harc : Spatial.ArcComparable (highImprove_cz l m) (1 / 2) 2 ℓ := by
    intro i
    obtain ⟨h0, h1, h2, h3, h4⟩ := hi_arc hm1 i
    refine ⟨((i.val * m : ℕ) : ZMod l), highImprove_len l m i, h0, by omega, fun t => ?_, ?_, ?_⟩
    · rw [h4, hi_sub_val_lt _ _ _ (by rw [hval]; exact h1), hval]
    · rcases h3 with h3 | h3
      · left
        have : (m : ℝ) ≤ highImprove_len l m i := by exact_mod_cast h3
        linarith
      · exact Or.inr h3
    · have : ((highImprove_len l m i : ℕ) : ℝ) + 1 ≤ 2 * m := by exact_mod_cast h2
      linarith
  refine ⟨⟨_, _, highImprove_cz l m, highImprove_cz l m⟩, ⟨harc, harc⟩, fun I => ?_⟩
  obtain ⟨-, h1, -, -, h4⟩ := hi_arc hm1 I.1
  obtain ⟨-, h1', -, -, h4'⟩ := hi_arc hm1 I.2
  obtain ⟨h0, -⟩ := hi_arc hm1 I.1
  obtain ⟨h0', -⟩ := hi_arc hm1 I.2
  refine ⟨I.1.val * m, I.2.val * m, highImprove_len l m I.1, highImprove_len l m I.2, h0, h0',
    h1, h1', ?_⟩
  ext a
  simp only [cellSet, rectSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Spatial.CellGrid.cell, Prod.ext_iff, h4, h4']
  tauto

/-! ### Cells of a comparable grid -/

section Cells

variable {l : ℕ} [NeZero l]

/-- Two points of a cyclic arc of length `len` have cyclic distance at most `len`. -/
private theorem hi_cyclicDist_arc {a s t : ZMod l} {len : ℕ} (hs : (s - a).val < len)
    (ht : (t - a).val < len) : cyclicDist s t ≤ len := by
  rcases le_total (t - a).val (s - a).val with h | h
  · have e : s - t = (s - a) - (t - a) := by ring
    exact (min_le_left _ _).trans (by rw [e, ZMod.val_sub h]; omega)
  · have e : t - s = (t - a) - (s - a) := by ring
    exact (min_le_right _ _).trans (by rw [e, ZMod.val_sub h]; omega)

/-- The cells of a comparable grid are nonempty. -/
private theorem hi_cell_nonempty {G : Spatial.CellGrid l} {κm κp ℓ : ℝ}
    (h : G.Comparable κm κp ℓ) (I : Fin G.k₁ × Fin G.k₂) : (cellSet G I).Nonempty := by
  obtain ⟨a₁, len₁, h₁, -, hm₁, -⟩ := h.1 I.1
  obtain ⟨a₂, len₂, h₂, -, hm₂, -⟩ := h.2 I.2
  refine ⟨(a₁, a₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  change (G.cx a₁, G.cy a₂) = I
  refine Prod.ext ?_ ?_
  · exact (hm₁ a₁).2 (by simpa using h₁)
  · exact (hm₂ a₂).2 (by simpa using h₂)

/-- Sites of one cell of a grid comparable to `ℓ = h^{−1/2}` have scaled distance at most `κ₊`. -/
private theorem hi_cell_diam {G : Spatial.CellGrid l} {κm κp : ℝ} (d : RespData l)
    (hh : 0 < d.h) (h : G.Comparable κm κp (1 / Real.sqrt d.h)) {a b : Site l}
    (hab : G.cell a = G.cell b) : d.rho a b ≤ κp := by
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hab1 : G.cx a.1 = G.cx b.1 := congrArg Prod.fst hab
  have hab2 : G.cy a.2 = G.cy b.2 := congrArg Prod.snd hab
  obtain ⟨a₁, len₁, -, -, hm₁, -, hu₁⟩ := h.1 (G.cx a.1)
  obtain ⟨a₂, len₂, -, -, hm₂, -, hu₂⟩ := h.2 (G.cy a.2)
  have d1 : cyclicDist a.1 b.1 ≤ len₁ :=
    hi_cyclicDist_arc ((hm₁ a.1).1 rfl) ((hm₁ b.1).1 hab1.symm)
  have d2 : cyclicDist a.2 b.2 ≤ len₂ :=
    hi_cyclicDist_arc ((hm₂ a.2).1 rfl) ((hm₂ b.2).1 hab2.symm)
  have hd : (torusDist a b : ℝ) ≤ κp * (1 / Real.sqrt d.h) := by
    simp only [torusDist, Nat.cast_max]
    exact max_le ((Nat.cast_le.2 d1).trans hu₁) ((Nat.cast_le.2 d2).trans hu₂)
  calc d.rho a b = (torusDist a b : ℝ) * Real.sqrt d.h := rfl
    _ ≤ κp * (1 / Real.sqrt d.h) * Real.sqrt d.h :=
        mul_le_mul_of_nonneg_right hd hs.le
    _ = κp := by field_simp

/-- Two sites of one cell set have the same cell. -/
private theorem hi_mem_cell {G : Spatial.CellGrid l} {I : Fin G.k₁ × Fin G.k₂} {a b : Site l}
    (ha : a ∈ cellSet G I) (hb : b ∈ cellSet G I) : G.cell a = G.cell b :=
  (Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm

/-- `‖·‖_{p,c}` is nonnegative for nonnegative masses. -/
private theorem hi_wNorm_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (p : ℝ) (x : Site l → ℂ) :
    0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The masses `c = hy²` are nonnegative when `h > 0`. -/
private theorem hi_mass_nonneg (d : RespData l) (hh : 0 < d.h) (a : Site l) : 0 ≤ d.mass a :=
  mul_nonneg hh.le (sq_nonneg _)

/-- `LΛ ≥ 0` for `λ_op > 0`, `A ≥ 1` and nonnegative masses. -/
private theorem hi_LLam_nonneg (sc : Schedule) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (s : ℝ)
    (hl : 0 < sc.lamOp) (hA : 1 ≤ sc.A s) (x : Site l → ℂ) :
    0 ≤ sc.Lfun s * sc.Lam c s x := by
  have hA0 : 0 < sc.A s := by linarith
  refine mul_nonneg (mul_nonneg hl.le (Real.rpow_nonneg hA0.le _)) (add_nonneg
    (hi_wNorm_nonneg hc _ _) (mul_nonneg (Real.rpow_nonneg hA0.le _) (hi_wNorm_nonneg hc _ _)))

/-- The scaled distance is symmetric. -/
private theorem hi_rho_comm (d : RespData l) (a b : Site l) : d.rho a b = d.rho b a := by
  have h : torusDist a b = torusDist b a := by
    simp only [torusDist, cyclicDist, min_comm (a.1 - b.1).val, min_comm (a.2 - b.2).val]
  simp only [RespData.rho, h]

/-- The scaled distance is nonnegative. -/
private theorem hi_rho_nonneg (d : RespData l) (a b : Site l) : 0 ≤ d.rho a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- `ρ_{xB} = ρ_{xb}` for some `b ∈ B` when `B` is nonempty. -/
private theorem hi_rhoSet_eq (d : RespData l) {B : Finset (Site l)} (hB : B.Nonempty)
    (x : Site l) : ∃ b ∈ B, rhoSet d B x = d.rho x b := by
  obtain ⟨b, hb, e⟩ := Finset.exists_mem_eq_inf' hB (d.rho x)
  exact ⟨b, hb, by rw [rhoSet, dite_eq_left hB, e]⟩

/-- `ρ_{xB} ≤ ρ_{xb}` for `b ∈ B`. -/
private theorem hi_rhoSet_le (d : RespData l) {B : Finset (Site l)} {b : Site l} (hb : b ∈ B)
    (x : Site l) : rhoSet d B x ≤ d.rho x b := by
  rw [rhoSet, dite_eq_left ⟨b, hb⟩]
  exact Finset.inf'_le _ hb

/-- `ρ_{xB} ≥ 0`. -/
private theorem hi_rhoSet_nonneg (d : RespData l) (B : Finset (Site l)) (x : Site l) :
    0 ≤ rhoSet d B x := by
  unfold rhoSet
  split_ifs with hB
  · exact Finset.le_inf' _ _ fun b _ => hi_rho_nonneg d x b
  · exact le_rfl

omit [NeZero l] in
/-- `P_B x` vanishes off `B`. -/
private theorem hi_restrict_supp (B : Finset (Site l)) (x : Site l → ℂ) :
    ∀ a ∉ B, restrictTo B x a = 0 := fun a ha => by simp [restrictTo, ha]

end Cells

/-- (7.1) and (7.2) on the cells of a `(1/2, 2)`-comparable grid of rectangles from the local
tests (7.17) at any fraction `θ ≤ 1`, the bound `d_m^{4m}J_{2m} ≤ 4` and the global bound
`A(s)²`: the cells have `ρ`-diameter below `2 ≤ C₀`, so they are admissible. -/
theorem highImprove_matrixBounds {l : ℕ} [NeZero l] (sc : Schedule) (d : RespData l)
    (s C₀ θ : ℝ) (G : Spatial.CellGrid l) (hθ : θ ≤ 1) (hC₀ : 2 ≤ C₀) (hl : 0 < sc.lamOp)
    (hA : 1 ≤ sc.A s) (hh : 0 < d.h) (hG : G.Comparable (1 / 2) 2 (ellOf d))
    (hR : ∀ I, IsRect (cellSet G I)) (hT : LocalTests sc d s C₀ θ)
    (hJ : ∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * d.J (2 * m) ≤ 4)
    (hN : GlobalNorm d (sc.A s ^ 2)) : MatrixBounds sc d s G := by
  refine ⟨hJ, fun S hS => ⟨hN S hS, fun I x m hm => ?_⟩⟩
  have hadm : ∀ a ∈ cellSet G I, ∀ b ∈ cellSet G I, d.rho a b ≤ C₀ := fun a ha b hb =>
    (hi_cell_diam d hh hG (hi_mem_cell ha hb)).trans hC₀
  have h := (hT (cellSet G I) (hR I) hadm (restrictTo (cellSet G I) x)
    (hi_restrict_supp _ x) S hS).2 m hm
  have hL := hi_LLam_nonneg sc (hi_mass_nonneg d hh) s hl hA (restrictTo (cellSet G I) x)
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left hL hθ

/-- `Im ν > 0` on the root domain of `H₀ + diag Z`. -/
private theorem hi_y_pos {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    ∀ a, 0 < (stateData' H0 E γ p).y a := by
  obtain ⟨ν, q, hν⟩ := hp
  obtain ⟨-, hrf⟩ := rootField_eq' hH hν hγ
  intro a
  change 0 < (rootField' H0 E γ p a).im
  rw [hrf]
  exact hν.1.2.2 a

/-- `h = γ²e^{−s} > 0` at a state with `γ > 0`. -/
private theorem hi_h_pos {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ}
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) : 0 < (stateData' H0 E γ p).h := by
  change 0 < remVar γ p.2 / (1 / γ)
  unfold remVar
  positivity

/-- The global smoothing of §7.2.5 at a gapped state on the `(1/2, 2)`-comparable grid of
rectangles (§7.2.1): from the local tests (7.17) and `‖C‖_{4/3,c→4,c} ≤ A(s)²`,
`‖S‖_{4/3,c→4,c} ≤ θ_cl A(s)²` in both orientations, `θ_cl = ε₀^{1/3} + B_{k,δ}λ_op(1 + ε₀^{−d/3})`,
with `B_{k,δ}` depending on `k, δ` only. -/
theorem highImprove_smooth (δ : ℝ) (k : ℕ) (hk : 600 ≤ k) (hδ : 0 < δ) :
    ∃ Bkδ : ℝ, 0 < Bkδ ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
      (p : (Site l → ℝ) × ℝ) (sc : Schedule) (G : Spatial.CellGrid l) (C₀ ε₀ : ℝ),
      RealSym H0 → 0 < γ → p ∈ rootDomain' H0 E γ → sc.orders = {k} → (∀ t, sc.dw k t = δ) →
      0 < sc.lamOp → 1 ≤ sc.A p.2 → 2 ≤ C₀ → 0 < ε₀ → ε₀ < 1 →
      G.Comparable (1 / 2) 2 (ellOf (stateData' H0 E γ p)) → (∀ I, IsRect (cellSet G I)) →
      LocalTests sc (stateData' H0 E γ p) p.2 C₀ 1 →
      (∀ x, wNorm 4 (stateData' H0 E γ p).mass ((stateData' H0 E γ p).C *ᵥ x) ≤
        sc.A p.2 ^ 2 * wNorm (4 / 3) (stateData' H0 E γ p).mass x) →
      GlobalNorm (stateData' H0 E γ p)
        ((ε₀ ^ (1 / 3 : ℝ) + Bkδ * sc.lamOp * (1 + ε₀ ^ (-dExp / 3))) * sc.A p.2 ^ 2) := by
  obtain ⟨Bkδ, hB, hgs⟩ := probe_globalSmoothing (1 / 2) 2 δ k ⟨by norm_num, by norm_num⟩
    (by omega) hδ
  refine ⟨Bkδ, hB, fun l _ H0 E γ p sc G C₀ ε₀ hH hγ hp hord hdw hl hA hC₀ hε hε1 hG hR hT hC =>
    ?_⟩
  set d := stateData' H0 E γ p with hd
  have hh : 0 < d.h := hi_h_pos H0 E hγ p
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hi_y_pos hH hγ hp a) 2)
  have hward := globalSmoothing_ward' hH hγ hp (sc.A p.2) (by linarith) hC
  intro S hS x
  refine hgs l d G S (sc.A p.2) sc.lamOp ε₀ hh hmass hG hA hl hε hε1 (hward S hS)
    (fun I J y => ?_) x
  set B := cellSet G I with hBdef
  set x' := restrictTo B y with hx'
  have hadm : ∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ C₀ := fun a ha b hb =>
    (hi_cell_diam d hh hG (hi_mem_cell ha hb)).trans hC₀
  obtain ⟨h1, h2⟩ := hT B (hR I) hadm x' (hi_restrict_supp _ y) S hS
  have h2k := h2 k (by rw [hord]; exact Finset.mem_singleton_self k)
  rw [hdw] at h2k
  rw [one_mul] at h1 h2k
  change wNorm 4 d.mass (restrictTo (cellSet G J) (S *ᵥ x')) ≤
    sc.Lfun p.2 * (1 / max 1 ((δ * ⨅ a : {a // G.cell a = I}, ⨅ b : {b // G.cell b = J},
      d.rho a b) ^ k)) * sc.Lam d.mass p.2 x'
  have hL := hi_LLam_nonneg sc (fun a => (hmass a).le) p.2 hl hA x'
  set Dd := ⨅ a : {a // G.cell a = I}, ⨅ b : {b // G.cell b = J}, d.rho a b with hDd
  have hρ0 : ∀ a b, 0 ≤ d.rho a b := fun a b => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hDd0 : 0 ≤ Dd := Real.iInf_nonneg fun a => Real.iInf_nonneg fun b => hρ0 _ _
  have hw0 : 0 ≤ (δ * Dd) ^ k := pow_nonneg (mul_nonneg hδ.le hDd0) k
  rcases le_or_gt ((δ * Dd) ^ k) 1 with hw | hw
  · rw [max_eq_left hw, div_one, mul_one]
    exact (detect_wNorm_restrict 4 (by norm_num) _ hmass _ _).trans h1
  · rw [max_eq_right hw.le]
    have hBne : B.Nonempty := hi_cell_nonempty hG I
    have hρB : ∀ z, G.cell z = J → Dd ≤ rhoSet d B z := by
      intro z hz
      rw [rhoSet, dite_eq_left hBne]
      refine Finset.le_inf' _ _ fun b hb => ?_
      have hbI : G.cell b = I := (Finset.mem_filter.1 hb).2
      rw [hi_rho_comm]
      exact (ciInf_le (Set.finite_range _).bddBelow (⟨b, hbI⟩ : {a // G.cell a = I})).trans
        (ciInf_le (Set.finite_range _).bddBelow (⟨z, hz⟩ : {b // G.cell b = J}))
    have hw' : 0 < (δ * Dd) ^ k := by linarith
    have hpt : ∀ z, ‖restrictTo (cellSet G J) (S *ᵥ x') z‖ ≤
        ‖(((1 / (δ * Dd) ^ k : ℝ)) : ℂ) * ((((δ * rhoSet d B z) ^ k : ℝ) : ℂ) * (S *ᵥ x') z)‖ := by
      intro z
      unfold restrictTo
      split_ifs with hz
      · have hzJ : G.cell z = J := (Finset.mem_filter.1 hz).2
        have h3 : (δ * Dd) ^ k ≤ (δ * rhoSet d B z) ^ k :=
          pow_le_pow_left₀ (mul_nonneg hδ.le hDd0) (mul_le_mul_of_nonneg_left (hρB z hzJ) hδ.le) k
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hw'), abs_of_nonneg (hw0.trans h3),
          ← mul_assoc]
        refine le_mul_of_one_le_left (norm_nonneg _) ?_
        rw [one_div, le_inv_mul_iff₀ hw', mul_one]
        exact h3
      · rw [norm_zero]
        exact norm_nonneg _
    calc wNorm 4 d.mass (restrictTo (cellSet G J) (S *ᵥ x'))
        ≤ wNorm 4 d.mass (fun z => (((1 / (δ * Dd) ^ k : ℝ)) : ℂ) *
            ((((δ * rhoSet d B z) ^ k : ℝ) : ℂ) * (S *ᵥ x') z)) :=
          detect_wNorm_mono 4 (by norm_num) _ hmass _ _ hpt
      _ = 1 / (δ * Dd) ^ k * wNorm 4 d.mass (fun z =>
            (((δ * rhoSet d B z) ^ k : ℝ) : ℂ) * (S *ᵥ x') z) := by
          rw [detect_wNorm_smul 4 (by norm_num) _ hmass, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (one_div_pos.2 hw')]
      _ ≤ 1 / (δ * Dd) ^ k * (sc.Lfun p.2 * sc.Lam d.mass p.2 x') :=
          mul_le_mul_of_nonneg_left h2k (one_div_pos.2 hw').le
      _ = _ := by ring

/-! ### Sums over the cells -/

section Glue

variable {l : ℕ} [NeZero l]

/-- `‖x‖_{p,c}^p` is the weighted sum. -/
private theorem hi_wNorm_rpow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {p : ℝ} (hp : 0 < p)
    (x : Site l → ℂ) :
    wNorm p c x ^ p = ∑ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p := by
  have h0 : 0 ≤ ∑ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p :=
    Finset.sum_nonneg fun a _ => mul_nonneg
      (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [wNorm, ← Real.rpow_mul h0, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- `‖x‖_{4,c}⁴ = ∑ |x_a|⁴/c_a`. -/
private theorem hi_wNorm4_pow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    wNorm 4 c x ^ 4 = ∑ a, ‖x a‖ ^ 4 / c a := by
  have h := hi_wNorm_rpow hc (p := 4) (by norm_num) x
  rw [Real.rpow_ofNat] at h
  rw [h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat,
    div_eq_inv_mul]

/-- `‖u‖_{4/3,c}^{4/3} = ∑ c_a^{1/3}|u_a|^{4/3}`. -/
private theorem hi_wNorm43_rpow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (u : Site l → ℂ) :
    wNorm (4 / 3) c u ^ (4 / 3 : ℝ) = ∑ a, c a ^ (1 / 3 : ℝ) * ‖u a‖ ^ (4 / 3 : ℝ) := by
  rw [hi_wNorm_rpow hc (by norm_num)]
  refine Finset.sum_congr rfl fun a _ => ?_
  norm_num

/-- A sum over the sites split along the cells of a grid. -/
private theorem hi_cell_sum (G : Spatial.CellGrid l) (f : Site l → ℝ) :
    ∑ J : Fin G.k₁ × Fin G.k₂, ∑ a, (if a ∈ cellSet G J then f a else 0) = ∑ a, f a := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [cellSet]

omit [NeZero l] in
/-- The restriction to a set is zero off the set. -/
private theorem hi_restrict_apply (I : Finset (Site l)) (x : Site l → ℂ) (a : Site l) :
    ‖restrictTo I x a‖ = if a ∈ I then ‖x a‖ else 0 := by
  unfold restrictTo
  split_ifs <;> simp

/-- The fourth power of the norm splits along the cells. -/
private theorem hi_partition {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (G : Spatial.CellGrid l)
    (v : Site l → ℂ) :
    wNorm 4 c v ^ 4 = ∑ J : Fin G.k₁ × Fin G.k₂, wNorm 4 c (restrictTo (cellSet G J) v) ^ 4 := by
  rw [hi_wNorm4_pow hc, ← hi_cell_sum G (fun a => ‖v a‖ ^ 4 / c a)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [hi_wNorm4_pow hc]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hi_restrict_apply]
  split_ifs <;> simp

/-- A vector is the sum of its restrictions to the cells. -/
private theorem hi_decomp (G : Spatial.CellGrid l) (v : Site l → ℂ) :
    v = ∑ I : Fin G.k₁ × Fin G.k₂, restrictTo (cellSet G I) v := by
  funext a
  rw [Finset.sum_apply]
  simp [restrictTo, cellSet]

omit [NeZero l] in
/-- The restriction commutes with finite sums. -/
private theorem hi_restrict_sum {ι : Type*} (s : Finset ι) (I : Finset (Site l))
    (u : ι → Site l → ℂ) : restrictTo I (∑ i ∈ s, u i) = ∑ i ∈ s, restrictTo I (u i) := by
  funext a
  simp only [restrictTo, Finset.sum_apply]
  split_ifs <;> simp

/-- The sum of the `4/3`-norms of the cell restrictions is the `4/3`-norm. -/
private theorem hi_cell43 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (G : Spatial.CellGrid l)
    (x : Site l → ℂ) :
    ∑ I : Fin G.k₁ × Fin G.k₂, wNorm (4 / 3) c (restrictTo (cellSet G I) x) ^ (4 / 3 : ℝ) ≤
      wNorm (4 / 3) c x ^ (4 / 3 : ℝ) := by
  rw [hi_wNorm43_rpow hc x]
  simp only [hi_wNorm43_rpow hc]
  have h : ∀ (I : Fin G.k₁ × Fin G.k₂) (a : Site l), c a ^ (1 / 3 : ℝ) *
      ‖restrictTo (cellSet G I) x a‖ ^ (4 / 3 : ℝ) =
      if a ∈ cellSet G I then c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) else 0 := by
    intro I a
    rw [hi_restrict_apply]
    split_ifs
    · rfl
    · simp [Real.zero_rpow (show (4 / 3 : ℝ) ≠ 0 by norm_num)]
  simp only [h]
  rw [hi_cell_sum G (fun a => c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ))]

end Glue

/-! ### The Schur test on the cells -/

section Schur

/-- `∑ t_i³ ≤ (∑ t_i)³` for nonnegative `t`. -/
private theorem hi_sum_cube {ι : Type*} [Fintype ι] (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∑ i, t i ^ 3 ≤ (∑ i, t i) ^ 3 := by
  have hT : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => ht i
  calc ∑ i, t i ^ 3 ≤ ∑ i, t i * (∑ j, t j) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)
        have : t i ^ 2 ≤ (∑ j, t j) ^ 2 := pow_le_pow_left₀ (ht i) hi 2
        calc t i ^ 3 = t i * t i ^ 2 := by ring
          _ ≤ t i * (∑ j, t j) ^ 2 := mul_le_mul_of_nonneg_left this (ht i)
    _ = (∑ j, t j) ^ 3 := by rw [← Finset.sum_mul]; ring

/-- The fourth power of a weighted sum (Hölder). -/
private theorem hi_holder4 {ι : Type*} [Fintype ι] (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 ≤ a i) :
    (∑ i, w i * a i) ^ 4 ≤ (∑ i, w i) ^ 3 * ∑ i, w i * a i ^ 4 := by
  have h := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ (p := 4) (by norm_num) w a hw ha
  have hW : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hF : 0 ≤ ∑ i, w i * a i ^ (4 : ℝ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (ha i) _)
  have hS : 0 ≤ ∑ i, w i * a i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ha i)
  have h4 := pow_le_pow_left₀ hS h 4
  rw [mul_pow] at h4
  have e1 : ((∑ i, w i) ^ (1 - (4 : ℝ)⁻¹)) ^ 4 = (∑ i, w i) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW,
      show (1 - (4 : ℝ)⁻¹) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e2 : ((∑ i, w i * a i ^ (4 : ℝ)) ^ (4 : ℝ)⁻¹) ^ 4 = ∑ i, w i * a i ^ (4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hF,
      show (4 : ℝ)⁻¹ * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have e3 : ∑ i, w i * a i ^ (4 : ℝ) = ∑ i, w i * a i ^ 4 :=
    Finset.sum_congr rfl fun i _ => by rw [Real.rpow_ofNat]
  rw [e1, e2, e3] at h4
  exact h4

/-- The Schur test on `ℓ⁴` with `ℓ^{4/3}` input. -/
private theorem hi_schur {ι : Type*} [Fintype ι] (b : ι → ι → ℝ) (a : ι → ℝ)
    (hb : ∀ J I, 0 ≤ b J I) (ha : ∀ I, 0 ≤ a I) {B N : ℝ} (hB0 : 0 ≤ B) (hN0 : 0 ≤ N)
    (hrow : ∀ J, ∑ I, b J I ≤ B) (hcol : ∀ I, ∑ J, b J I ≤ B)
    (ha43 : ∑ I, a I ^ (4 / 3 : ℝ) ≤ N ^ (4 / 3 : ℝ)) :
    ∑ J, (∑ I, b J I * a I) ^ 4 ≤ (B * N) ^ 4 := by
  have h1 : ∀ J, (∑ I, b J I * a I) ^ 4 ≤ B ^ 3 * ∑ I, b J I * a I ^ 4 := fun J =>
    (hi_holder4 (b J) a (hb J) ha).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun I _ => hb J I)
        (hrow J) 3) (Finset.sum_nonneg fun I _ => mul_nonneg (hb J I) (pow_nonneg (ha I) 4)))
  have h2 : ∑ J, ∑ I, b J I * a I ^ 4 ≤ B * ∑ I, a I ^ 4 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol I) (pow_nonneg (ha I) 4)
  have h3 : ∑ I, a I ^ 4 ≤ N ^ 4 := by
    have e : ∀ x : ℝ, 0 ≤ x → x ^ 4 = (x ^ (4 / 3 : ℝ)) ^ 3 := fun x hx => by
      rw [← Real.rpow_natCast (x ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul hx,
        show (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc ∑ I, a I ^ 4 = ∑ I, (a I ^ (4 / 3 : ℝ)) ^ 3 :=
          Finset.sum_congr rfl fun I _ => e _ (ha I)
      _ ≤ (∑ I, a I ^ (4 / 3 : ℝ)) ^ 3 :=
          hi_sum_cube _ fun I => Real.rpow_nonneg (ha I) _
      _ ≤ (N ^ (4 / 3 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun I _ => Real.rpow_nonneg (ha I) _) ha43 3
      _ = N ^ 4 := (e N hN0).symm
  calc ∑ J, (∑ I, b J I * a I) ^ 4 ≤ ∑ J, B ^ 3 * ∑ I, b J I * a I ^ 4 :=
        Finset.sum_le_sum fun J _ => h1 J
    _ = B ^ 3 * ∑ J, ∑ I, b J I * a I ^ 4 := by rw [Finset.mul_sum]
    _ ≤ B ^ 3 * (B * ∑ I, a I ^ 4) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hB0 3)
    _ ≤ B ^ 3 * (B * N ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hB0) (pow_nonneg hB0 3)
    _ = (B * N) ^ 4 := by ring

end Schur

/-! ### (9.6) at the entrance -/

section Start

variable {l : ℕ} [NeZero l]

/-- The triangle inequality for the cyclic distance. -/
private theorem hi_cyclicDist_triangle (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  obtain ⟨a, ha⟩ : ∃ a, x - y = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, y - z = b := ⟨_, rfl⟩
  have h1 : x - z = a + b := by rw [← ha, ← hb]; ring
  have h2 : z - x = -a + -b := by rw [← ha, ← hb]; ring
  have h3 : y - x = -a := by rw [← ha]; ring
  have h4 : z - y = -b := by rw [← hb]; ring
  simp only [cyclicDist, h1, h2, h3, h4, ha, hb]
  have mixed : ∀ u v : ZMod l, min (u + v).val (-u + -v).val ≤ u.val + (-v).val := by
    intro u v
    rcases le_total (-v).val u.val with h | h
    · have e : u + v = u - -v := by ring
      exact (min_le_left _ _).trans (by rw [e, ZMod.val_sub h]; omega)
    · have e : -u + -v = -v - u := by ring
      exact (min_le_right _ _).trans (by rw [e, ZMod.val_sub h]; omega)
  have m1 := mixed a b
  have m2 := mixed b a
  rw [add_comm b a, add_comm (-b) (-a)] at m2
  have p := ZMod.val_add_le a b
  have q := ZMod.val_add_le (-a) (-b)
  omega

/-- The triangle inequality for the scaled distance of a state. -/
private theorem hi_rho_triangle (d : RespData l) (x y z : Site l) :
    d.rho x z ≤ d.rho x y + d.rho y z := by
  have h : torusDist x z ≤ torusDist x y + torusDist y z :=
    max_le
      ((hi_cyclicDist_triangle x.1 y.1 z.1).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((hi_cyclicDist_triangle x.2 y.2 z.2).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
  unfold RespData.rho
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.sqrt_nonneg _)

/-- `X^{−k}X^k = 1` for `X > 0`. -/
private theorem hi_rpow_neg_mul {X : ℝ} (hX : 0 < X) (k : ℕ) : X ^ (-(k : ℝ)) * X ^ k = 1 := by
  rw [Real.rpow_neg hX.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hX k).ne']

/-- The cell bound on a set `B`: if a weight `f` is at most `c_f(1 + ρ_{·U})^k` for every cell `U`
meeting `B`, then (9.3) on the cells gives `‖fSx‖_{4,c} ≤ c_f C_k⁺ N‖x‖_{4/3,c}` for `x` supported
on `B`, where `N` bounds `∑_U (inf_U(1 + ρ_{·B}))^{−k}`. -/
private theorem hi_start_core (d : RespData l) (hmass : ∀ a, 0 < d.mass a)
    (G : Spatial.CellGrid l) (k : ℕ) (Ck : ℝ) (hCW : CellWeighted d k Ck G)
    {S : Matrix (Site l) (Site l) ℂ} (hS : S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)))
    (B : Finset (Site l)) {N cf : ℝ} (hcf : 0 ≤ cf)
    (hpack : ∑ I, (⨅ x : {x // G.cell x = I}, (1 + 1 * rhoSet d B x)) ^ (-(k : ℝ)) ≤ N)
    (f : Site l → ℝ) (hf0 : ∀ y, 0 ≤ f y)
    (hf : ∀ U, (∃ b ∈ B, G.cell b = U) → ∀ y, f y ≤ cf * (1 + rhoSet d (cellSet G U) y) ^ k)
    (x : Site l → ℂ) (hx : ∀ a ∉ B, x a = 0) :
    wNorm 4 d.mass (fun y => (f y : ℂ) * (S *ᵥ x) y) ≤
      cf * max Ck 0 * N * wNorm (4 / 3) d.mass x := by
  have hx0 := detect_wNorm_nonneg (4 / 3) d.mass hmass x
  set Ckp := max Ck 0 with hCkp
  have hCkp0 : 0 ≤ Ckp := le_max_right _ _
  have hsum : (fun y => (f y : ℂ) * (S *ᵥ x) y) = fun y => ∑ U : Fin G.k₁ × Fin G.k₂,
      (f y : ℂ) * (S *ᵥ restrictTo (cellSet G U) x) y := by
    funext y
    conv_lhs => rw [hi_decomp G x]
    rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.mul_sum]
  rw [hsum]
  refine (detect_wNorm_sum Finset.univ 4 (by norm_num) _ hmass _).trans ?_
  have hterm : ∀ U : Fin G.k₁ × Fin G.k₂,
      wNorm 4 d.mass (fun y => (f y : ℂ) * (S *ᵥ restrictTo (cellSet G U) x) y) ≤
        cf * Ckp * wNorm (4 / 3) d.mass x *
          (⨅ z : {z // G.cell z = U}, (1 + 1 * rhoSet d B z)) ^ (-(k : ℝ)) := by
    intro U
    by_cases hU : ∃ b ∈ B, G.cell b = U
    · obtain ⟨b, hbB, hbU⟩ := hU
      have hX : (⨅ z : {z // G.cell z = U}, (1 + 1 * rhoSet d B z)) = 1 := by
        have hne : Nonempty {z // G.cell z = U} := ⟨⟨b, hbU⟩⟩
        refine le_antisymm ?_ (le_ciInf fun z => ?_)
        · refine (ciInf_le (Set.finite_range _).bddBelow (⟨b, hbU⟩ : {z // G.cell z = U})).trans ?_
          have h1 := hi_rhoSet_le d hbB b
          have h2 : d.rho b b = 0 := by simp [RespData.rho, torusDist, cyclicDist]
          have h3 := hi_rhoSet_nonneg d B b
          simp only
          linarith
        · have := hi_rhoSet_nonneg d B z
          linarith
      rw [hX, Real.one_rpow, mul_one]
      have hpt : ∀ y, ‖(f y : ℂ) * (S *ᵥ restrictTo (cellSet G U) x) y‖ ≤
          ‖(cf : ℂ) * ((((1 + rhoSet d (cellSet G U) y) ^ k : ℝ)) * 
            (S *ᵥ restrictTo (cellSet G U) x) y)‖ := by
        intro y
        have hw0 : 0 ≤ (1 + rhoSet d (cellSet G U) y) ^ k :=
          pow_nonneg (by linarith [hi_rhoSet_nonneg d (cellSet G U) y]) k
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf0 y),
          abs_of_nonneg hcf, abs_of_nonneg hw0, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hf U ⟨b, hbB, hbU⟩ y) (norm_nonneg _)
      refine (detect_wNorm_mono 4 (by norm_num) _ hmass _ _ hpt).trans ?_
      rw [detect_wNorm_smul 4 (by norm_num) _ hmass, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hcf, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hcf
      refine (hCW S hS U x).trans ?_
      have h1 := detect_wNorm_restrict (4 / 3) (by norm_num) _ hmass (cellSet G U) x
      have h2 := detect_wNorm_nonneg (4 / 3) _ hmass (restrictTo (cellSet G U) x)
      calc Ck * wNorm (4 / 3) d.mass (restrictTo (cellSet G U) x)
          ≤ Ckp * wNorm (4 / 3) d.mass (restrictTo (cellSet G U) x) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) h2
        _ ≤ Ckp * wNorm (4 / 3) d.mass x := mul_le_mul_of_nonneg_left h1 hCkp0
    · have hz : restrictTo (cellSet G U) x = 0 := by
        funext a
        unfold restrictTo
        split_ifs with ha
        · exact hx a fun haB => hU ⟨a, haB, (Finset.mem_filter.1 ha).2⟩
        · rfl
      rw [hz, detect_wNorm_zero_vec]
      have hX : 0 ≤ (⨅ z : {z // G.cell z = U}, (1 + 1 * rhoSet d B z)) ^ (-(k : ℝ)) :=
        Real.rpow_nonneg (Real.iInf_nonneg fun z => by
          have := hi_rhoSet_nonneg d B z
          linarith) _
      exact mul_nonneg (mul_nonneg (mul_nonneg hcf hCkp0) hx0) hX
  calc ∑ U : Fin G.k₁ × Fin G.k₂,
        wNorm 4 d.mass (fun y => (f y : ℂ) * (S *ᵥ restrictTo (cellSet G U) x) y)
      ≤ ∑ U : Fin G.k₁ × Fin G.k₂, cf * Ckp * wNorm (4 / 3) d.mass x *
          (⨅ z : {z // G.cell z = U}, (1 + 1 * rhoSet d B z)) ^ (-(k : ℝ)) :=
        Finset.sum_le_sum fun U _ => hterm U
    _ = cf * Ckp * wNorm (4 / 3) d.mass x * ∑ U : Fin G.k₁ × Fin G.k₂,
          (⨅ z : {z // G.cell z = U}, (1 + 1 * rhoSet d B z)) ^ (-(k : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ cf * Ckp * wNorm (4 / 3) d.mass x * N :=
        mul_le_mul_of_nonneg_left hpack (mul_nonneg (mul_nonneg hcf hCkp0) hx0)
    _ = cf * Ckp * N * wNorm (4 / 3) d.mass x := by ring

/-- The global bound from (9.3) on the cells of a comparable grid: the Schur test on the cell
index with the decay `(inf_V(1 + ρ_{·U}))^{−k}`, whose row and column sums are at most `W`. -/
private theorem hi_start_global (d : RespData l) (hmass : ∀ a, 0 < d.mass a)
    {κm κp : ℝ} (G : Spatial.CellGrid l) (hG : G.Comparable κm κp (1 / Real.sqrt d.h)) (k : ℕ)
    (Ck : ℝ) (hCW : CellWeighted d k Ck G) {S : Matrix (Site l) (Site l) ℂ}
    (hS : S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ))) {W : ℝ} (hW : 0 ≤ W)
    (hpack : ∀ U : Fin G.k₁ × Fin G.k₂, ∑ I, (⨅ x : {x // G.cell x = I},
      (1 + 1 * rhoSet d (cellSet G U) x)) ^ (-(k : ℝ)) ≤ W)
    (x : Site l → ℂ) :
    wNorm 4 d.mass (S *ᵥ x) ≤ W * max Ck 0 * wNorm (4 / 3) d.mass x := by
  set Ckp := max Ck 0 with hCkp
  have hCkp0 : 0 ≤ Ckp := le_max_right _ _
  set w : Fin G.k₁ × Fin G.k₂ → Fin G.k₁ × Fin G.k₂ → ℝ := fun V U =>
    (⨅ z : {z // G.cell z = V}, (1 + 1 * rhoSet d (cellSet G U) z)) ^ (-(k : ℝ)) with hw
  have hX1 : ∀ V U, 1 ≤ ⨅ z : {z // G.cell z = V}, (1 + 1 * rhoSet d (cellSet G U) z) := by
    intro V U
    obtain ⟨v, hv⟩ := hi_cell_nonempty hG V
    have : Nonempty {z // G.cell z = V} := ⟨⟨v, (Finset.mem_filter.1 hv).2⟩⟩
    exact le_ciInf fun z => by
      have := hi_rhoSet_nonneg d (cellSet G U) z
      linarith
  have hw0 : ∀ V U, 0 ≤ w V U := fun V U =>
    Real.rpow_nonneg (zero_le_one.trans (hX1 V U)) _
  have hcol : ∀ U, ∑ V, w V U ≤ W := hpack
  have hrow : ∀ V, ∑ U, w V U ≤ W := by
    intro V
    refine le_trans (Finset.sum_le_sum fun U _ => ?_) (hpack V)
    have hle : (⨅ z : {z // G.cell z = U}, (1 + 1 * rhoSet d (cellSet G V) z)) ≤
        ⨅ z : {z // G.cell z = V}, (1 + 1 * rhoSet d (cellSet G U) z) := by
      obtain ⟨v, hv⟩ := hi_cell_nonempty hG V
      have : Nonempty {z // G.cell z = V} := ⟨⟨v, (Finset.mem_filter.1 hv).2⟩⟩
      refine le_ciInf fun z => ?_
      obtain ⟨u, hu, e⟩ := hi_rhoSet_eq d (hi_cell_nonempty hG U) z.val
      have hzV : z.val ∈ cellSet G V := Finset.mem_filter.2 ⟨Finset.mem_univ _, z.property⟩
      refine (ciInf_le (Set.finite_range _).bddBelow
        (⟨u, (Finset.mem_filter.1 hu).2⟩ : {z // G.cell z = U})).trans ?_
      have := hi_rhoSet_le d hzV u
      rw [e, hi_rho_comm d z.val u]
      simp only [one_mul]
      linarith
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hX1 U V)) hle
      (by simp)
  set a : Fin G.k₁ × Fin G.k₂ → ℝ := fun U => wNorm (4 / 3) d.mass (restrictTo (cellSet G U) x)
    with ha
  have ha0 : ∀ U, 0 ≤ a U := fun U => detect_wNorm_nonneg _ _ hmass _
  have hx0 := detect_wNorm_nonneg (4 / 3) d.mass hmass x
  -- one block
  have hblock : ∀ V U, wNorm 4 d.mass (restrictTo (cellSet G V)
      (S *ᵥ restrictTo (cellSet G U) x)) ≤ Ckp * w V U * a U := by
    intro V U
    have hXp : 0 < ⨅ z : {z // G.cell z = V}, (1 + 1 * rhoSet d (cellSet G U) z) :=
      zero_lt_one.trans_le (hX1 V U)
    have hpt : ∀ y, ‖restrictTo (cellSet G V) (S *ᵥ restrictTo (cellSet G U) x) y‖ ≤
        ‖((w V U : ℝ) : ℂ) * ((((1 + rhoSet d (cellSet G U) y) ^ k : ℝ) : ℂ) *
          (S *ᵥ restrictTo (cellSet G U) x) y)‖ := by
      intro y
      unfold restrictTo
      split_ifs with hy
      · have hyV : G.cell y = V := (Finset.mem_filter.1 hy).2
        have hρ := hi_rhoSet_nonneg d (cellSet G U) y
        have h1 : (⨅ z : {z // G.cell z = V}, (1 + 1 * rhoSet d (cellSet G U) z)) ≤
            1 + rhoSet d (cellSet G U) y := by
          refine (ciInf_le (Set.finite_range _).bddBelow (⟨y, hyV⟩ : {z // G.cell z = V})).trans ?_
          simp
        have h2 : 1 ≤ w V U * (1 + rhoSet d (cellSet G U) y) ^ k := by
          calc (1 : ℝ) = _ := (hi_rpow_neg_mul hXp k).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hXp.le h1 k) (hw0 V U)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (hw0 V U), abs_of_nonneg (pow_nonneg (by linarith) k),
          ← mul_assoc]
        exact le_mul_of_one_le_left (norm_nonneg _) h2
      · rw [norm_zero]
        exact norm_nonneg _
    refine (detect_wNorm_mono 4 (by norm_num) _ hmass _ _ hpt).trans ?_
    rw [detect_wNorm_smul 4 (by norm_num) _ hmass, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw0 V U)]
    have h3 := hCW S hS U x
    calc w V U * wNorm 4 d.mass (fun y => (((1 + rhoSet d (cellSet G U) y) ^ k : ℝ) : ℂ) *
          (S *ᵥ restrictTo (cellSet G U) x) y)
        ≤ w V U * (Ck * a U) := mul_le_mul_of_nonneg_left h3 (hw0 V U)
      _ ≤ w V U * (Ckp * a U) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (ha0 U))
            (hw0 V U)
      _ = Ckp * w V U * a U := by ring
  -- one row of cells
  have hV : ∀ V, wNorm 4 d.mass (restrictTo (cellSet G V) (S *ᵥ x)) ≤
      ∑ U, Ckp * w V U * a U := by
    intro V
    have e : restrictTo (cellSet G V) (S *ᵥ x) = fun y => ∑ U : Fin G.k₁ × Fin G.k₂,
        restrictTo (cellSet G V) (S *ᵥ restrictTo (cellSet G U) x) y := by
      conv_lhs => rw [hi_decomp G x]
      rw [Matrix.mulVec_sum, hi_restrict_sum]
      funext y
      rw [Finset.sum_apply]
    rw [e]
    exact (detect_wNorm_sum Finset.univ 4 (by norm_num) _ hmass _).trans
      (Finset.sum_le_sum fun U _ => hblock V U)
  have hfour : wNorm 4 d.mass (S *ᵥ x) ^ 4 ≤ (Ckp * W * wNorm (4 / 3) d.mass x) ^ 4 := by
    rw [hi_partition hmass G]
    calc ∑ V : Fin G.k₁ × Fin G.k₂, wNorm 4 d.mass (restrictTo (cellSet G V) (S *ᵥ x)) ^ 4
        ≤ ∑ V : Fin G.k₁ × Fin G.k₂, (∑ U, (Ckp * w V U) * a U) ^ 4 :=
          Finset.sum_le_sum fun V _ => pow_le_pow_left₀ (detect_wNorm_nonneg _ _ hmass _)
            (hV V) 4
      _ ≤ (Ckp * W * wNorm (4 / 3) d.mass x) ^ 4 :=
          hi_schur (fun V U => Ckp * w V U) a (fun V U => mul_nonneg hCkp0 (hw0 V U)) ha0
            (mul_nonneg hCkp0 hW) hx0
            (fun V => by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow V) hCkp0)
            (fun U => by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hcol U) hCkp0)
            (hi_cell43 hmass G x)
  have h := (pow_le_pow_iff_left₀ (detect_wNorm_nonneg _ _ hmass _)
    (mul_nonneg (mul_nonneg hCkp0 hW) hx0) (by norm_num : (4 : ℕ) ≠ 0)).1 hfour
  linarith [h]

/-- A rectangle of the cut torus is nonempty. -/
private theorem hi_rect_nonempty {B : Finset (Site l)} (hB : IsRect B) : B.Nonempty := by
  obtain ⟨x₀, y₀, w, h, hw, hh, hx, hy, rfl⟩ := hB
  refine ⟨((x₀ : ZMod l), (y₀ : ZMod l)), ?_⟩
  simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- `LΛ ≥ λ_opA²‖x‖_{4/3,c}` for a constant amplitude `A ≥ 1`. -/
private theorem hi_LLam_ge (sc : Schedule) {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (s : ℝ)
    (hl : 0 < sc.lamOp) (hA : 1 ≤ sc.A s) (x : Site l → ℂ) :
    sc.lamOp * sc.A s ^ 2 * wNorm (4 / 3) c x ≤ sc.Lfun s * sc.Lam c s x := by
  have hA0 : 0 < sc.A s := by linarith
  have e : sc.A s ^ (2 + dExp) * sc.A s ^ (-dExp) = sc.A s ^ 2 := by
    rw [← Real.rpow_add hA0, show (2 + dExp + -dExp) = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hb := detect_wNorm_nonneg bStar c hc x
  have hw := detect_wNorm_nonneg (4 / 3) c hc x
  have hp : 0 ≤ sc.lamOp * sc.A s ^ (2 + dExp) := mul_nonneg hl.le (Real.rpow_nonneg hA0.le _)
  unfold Schedule.Lfun Schedule.Lam
  calc sc.lamOp * sc.A s ^ 2 * wNorm (4 / 3) c x
      = sc.lamOp * sc.A s ^ (2 + dExp) * (sc.A s ^ (-dExp) * wNorm (4 / 3) c x) := by
        rw [← e]; ring
    _ ≤ sc.lamOp * sc.A s ^ (2 + dExp) *
        (wNorm bStar c x + sc.A s ^ (-dExp) * wNorm (4 / 3) c x) :=
        mul_le_mul_of_nonneg_left (by linarith) hp

end Start

/-- (9.6) at the entrance (§9.1.2 item 3, §9.1.5): from `J_{2k} ≤ C_k` and (9.3) at order `k`
with `C_k` on a `κ`-comparable grid, for a constant schedule `A ≡ A₀ ≥ A_s⁰`, the incoming cell
bounds with `C_in` on any `(1/2, 2)`-comparable grid, the global bound `A₀²` and the local tests
at half their bound; `C_in`, `A_s⁰` depend on `κ±, C₀, k, δ, λ_op, C_k`. -/
theorem highImprove_start (κm κp C₀ : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (k : ℕ) (hk : 600 ≤ k)
    (δ lamOp Ck : ℝ) (hδ : 0 < δ) (hl : 0 < lamOp) :
    ∃ Cin As₀ : ℝ, 0 ≤ Cin ∧ ∀ (l : ℕ) [NeZero l] (sc : Schedule) (d : RespData l)
      (s A₀ : ℝ) (G G' : Spatial.CellGrid l),
      sc.k = k → sc.orders = {k} → (∀ t, sc.dw k t = δ) → sc.lamOp = lamOp →
      (∀ t, sc.A t = A₀) → As₀ ≤ A₀ → 0 < d.h → (∀ a, 0 < d.mass a) →
      G.Comparable κm κp (ellOf d) → G'.Comparable (1 / 2) 2 (ellOf d) → EntranceHigh d k Ck G →
      InitCells sc d s G' Cin ∧ GlobalNorm d (A₀ ^ 2) ∧ LocalTests sc d s C₀ (1 / 2) := by
  have hk2 : (2 : ℝ) < k := by exact_mod_cast (show 2 < k by omega)
  obtain ⟨W, hW, hpW⟩ := probe_cellPacking κm κp κp k hκ hk2
  obtain ⟨N₁, hN₁, hp₁⟩ := probe_cellPacking κm κp C₀ k hκ hk2
  obtain ⟨N₂, hN₂, hp₂⟩ := probe_cellPacking κm κp 2 k hκ hk2
  set Ckp := max Ck 0 with hCkp
  have hCkp0 : 0 ≤ Ckp := le_max_right _ _
  set κb := max 1 κp with hκb
  set κf := max 1 ((δ * κb) ^ k) with hκf
  have hκf1 : 1 ≤ κf := le_max_left _ _
  refine ⟨κf * Ckp * N₂, 1 + W * Ckp + 2 * κf * Ckp * N₁ / lamOp,
    mul_nonneg (mul_nonneg (by linarith) hCkp0) hN₂.le, ?_⟩
  intro l _ sc d s A₀ G G' hsk hord hdw hlam hAc hAs hh hmass hG hG' hEH
  have hWC : 0 ≤ W * Ckp := mul_nonneg hW.le hCkp0
  have hNC : 0 ≤ 2 * κf * Ckp * N₁ / lamOp :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) hCkp0) hN₁.le) hl.le
  have hA1 : 1 ≤ A₀ := by linarith
  have hAA : A₀ ≤ A₀ ^ 2 := by nlinarith
  have hglob : W * Ckp ≤ A₀ ^ 2 := by linarith
  have hloc : 2 * (κf * Ckp * N₁) ≤ lamOp * A₀ ^ 2 := by
    have h1 : 2 * κf * Ckp * N₁ / lamOp ≤ A₀ ^ 2 := by linarith
    rw [div_le_iff₀ hl] at h1
    linarith
  have hCW := hEH.2
  have hdiam : ∀ (G'' : Spatial.CellGrid l) (κm' κp' : ℝ), G''.Comparable κm' κp' (ellOf d) →
      ∀ I, ∀ a ∈ cellSet G'' I, ∀ b ∈ cellSet G'' I, d.rho a b ≤ κp' * (1 : ℝ) ^ (-2 : ℤ) :=
    fun G'' κm' κp' hG'' I a ha b hb => by
      rw [_root_.one_zpow, mul_one]
      exact hi_cell_diam d hh hG'' (hi_mem_cell ha hb)
  -- the weights
  have hunw : ∀ (B : Finset (Site l)) U, (∃ b ∈ B, G.cell b = U) → ∀ y,
      (1 : ℝ) ≤ κf * (1 + rhoSet d (cellSet G U) y) ^ k := by
    intro B U _ y
    have := one_le_pow₀ (n := k) (le_add_of_nonneg_right (hi_rhoSet_nonneg d (cellSet G U) y))
    nlinarith
  have hwt : ∀ (B : Finset (Site l)) U, (∃ b ∈ B, G.cell b = U) → ∀ y,
      (δ * rhoSet d B y) ^ k ≤ κf * (1 + rhoSet d (cellSet G U) y) ^ k := by
    rintro B U ⟨b, hbB, hbU⟩ y
    have hUne : (cellSet G U).Nonempty := ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hbU⟩⟩
    obtain ⟨u, hu, e⟩ := hi_rhoSet_eq d hUne y
    have hub : d.rho u b ≤ κp := hi_cell_diam d hh hG
      ((Finset.mem_filter.1 hu).2.trans hbU.symm)
    have h1 : rhoSet d B y ≤ rhoSet d (cellSet G U) y + κp := by
      have := hi_rhoSet_le d hbB y
      have := hi_rho_triangle d y u b
      rw [e]
      linarith
    have hρ0 := hi_rhoSet_nonneg d (cellSet G U) y
    have hρB0 := hi_rhoSet_nonneg d B y
    have hκb1 : 1 ≤ κb := le_max_left _ _
    have hκbp : κp ≤ κb := le_max_right _ _
    have h2 : δ * rhoSet d B y ≤ δ * κb * (1 + rhoSet d (cellSet G U) y) := by
      have : rhoSet d (cellSet G U) y + κp ≤ κb * (1 + rhoSet d (cellSet G U) y) := by nlinarith
      nlinarith
    calc (δ * rhoSet d B y) ^ k ≤ (δ * κb * (1 + rhoSet d (cellSet G U) y)) ^ k :=
          pow_le_pow_left₀ (mul_nonneg hδ.le hρB0) h2 k
      _ = (δ * κb) ^ k * (1 + rhoSet d (cellSet G U) y) ^ k := mul_pow _ _ _
      _ ≤ κf * (1 + rhoSet d (cellSet G U) y) ^ k :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith) k)
  have hwt0 : ∀ (B : Finset (Site l)) y, 0 ≤ (δ * rhoSet d B y) ^ k := fun B y =>
    pow_nonneg (mul_nonneg hδ.le (hi_rhoSet_nonneg d B y)) k
  have hone : ∀ (S : Matrix (Site l) (Site l) ℂ) (x : Site l → ℂ),
      (fun y => (((1 : ℝ)) : ℂ) * (S *ᵥ x) y) = S *ᵥ x := fun S x => by
    funext y
    simp
  have hsc : ∀ m ∈ sc.orders, m = k := fun m hm => by
    rw [hord] at hm
    exact Finset.mem_singleton.1 hm
  refine ⟨fun S hS I x => ?_, fun S hS x => ?_, fun B hB hadm x hx S hS => ?_⟩
  · -- the incoming cell bounds on `G'`
    have hBne := hi_cell_nonempty hG' I
    have hpack := (hp₂ l d G (cellSet G' I) 1 hh hBne one_pos le_rfl hG (hdiam G' _ _ hG' I)).trans
      (le_of_eq (by simp : N₂ * (1 : ℝ) ^ (-4 : ℤ) = N₂))
    have hcore := fun f hf0 hf => hi_start_core d hmass G k Ck hCW hS (cellSet G' I)
      (by linarith : (0 : ℝ) ≤ κf) hpack f hf0 hf (restrictTo (cellSet G' I) x)
      (hi_restrict_supp _ x)
    refine ⟨?_, fun m hm => ?_⟩
    · have h := hcore (fun _ => 1) (fun _ => zero_le_one) (hunw (cellSet G' I))
      rwa [hone] at h
    · obtain rfl := hsc m hm
      rw [hdw]
      exact hcore _ (hwt0 _) (hwt (cellSet G' I))
  · -- the global bound
    have hpack : ∀ U : Fin G.k₁ × Fin G.k₂, ∑ I, (⨅ x : {x // G.cell x = I},
        (1 + 1 * rhoSet d (cellSet G U) x)) ^ (-(k : ℝ)) ≤ W := fun U =>
      (hpW l d G (cellSet G U) 1 hh (hi_cell_nonempty hG U) one_pos le_rfl hG
        (hdiam G _ _ hG U)).trans (le_of_eq (by simp : W * (1 : ℝ) ^ (-4 : ℤ) = W))
    refine (hi_start_global d hmass G hG k Ck hCW hS hW.le hpack x).trans ?_
    rw [mul_comm W]
    exact mul_le_mul_of_nonneg_right (by linarith) (detect_wNorm_nonneg _ _ hmass x)
  · -- the local tests at half their bound
    have hpack := (hp₁ l d G B 1 hh (hi_rect_nonempty hB) one_pos le_rfl hG
      (fun a ha b hb => by rw [_root_.one_zpow, mul_one]; exact hadm a ha b hb)).trans
      (le_of_eq (by simp : N₁ * (1 : ℝ) ^ (-4 : ℤ) = N₁))
    have hcore := fun f hf0 hf => hi_start_core d hmass G k Ck hCW hS B
      (by linarith : (0 : ℝ) ≤ κf) hpack f hf0 hf x hx
    have hfin : κf * Ckp * N₁ * wNorm (4 / 3) d.mass x ≤ 1 / 2 * sc.Lfun s * sc.Lam d.mass s x := by
      have h1 := hi_LLam_ge sc hmass s (hlam ▸ hl) (by rw [hAc]; exact hA1) x
      rw [hlam, hAc] at h1
      have hx0 := detect_wNorm_nonneg (4 / 3) d.mass hmass x
      have h2 := mul_le_mul_of_nonneg_right hloc hx0
      linarith
    refine ⟨?_, fun m hm => ?_⟩
    · have h := hcore (fun _ => 1) (fun _ => zero_le_one) (hunw B)
      rw [hone] at h
      exact h.trans hfin
    · obtain rfl := hsc m hm
      rw [hdw]
      exact (hcore _ (hwt0 _) (hwt B)).trans hfin

/-! ### (9.3) on the current cells -/

section Cells2

variable {l : ℕ} [NeZero l]

/-- Hölder on a support of mass `K`: `‖x‖_{b_*,c} ≤ K^{d/4}‖x‖_{4/3,c}` (`1/b_* − 3/4 = d/4`). -/
private theorem hi_holder_bstar {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (Q : Finset (Site l))
    (x : Site l → ℂ) (hx : ∀ a ∉ Q, x a = 0) :
    wNorm bStar c x ≤ (∑ a ∈ Q, c a) ^ (dExp / 4) * wNorm (4 / 3) c x := by
  have hb : bStar = 80 / 61 := by norm_num [bStar, dExp]
  have hd : dExp / 4 = 1 / 80 := by norm_num [dExp]
  rw [hb, hd]
  set g : Site l → ℝ := fun a => c a ^ (-(1 / 2 : ℝ)) * ‖x a‖ with hg
  have hg0 : ∀ a, 0 ≤ g a := fun a => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)
  -- each term of `‖x‖_{p,c}^p` is `c g^p`
  have hterm : ∀ (p : ℝ), 0 < p → ∀ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p = c a * g a ^ p := by
    intro p hp a
    rw [hg, Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
      ← Real.rpow_mul (hc a).le, ← mul_assoc,
      show (1 - p / 2) = 1 + (-(1 / 2 : ℝ) * p) by ring, Real.rpow_add (hc a), Real.rpow_one]
  have hsum : ∀ (p : ℝ), 0 < p → ∑ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p = ∑ a ∈ Q, c a * g a ^ p := by
    intro p hp
    rw [Finset.sum_congr rfl fun a _ => hterm p hp a]
    refine (Finset.sum_subset (Finset.subset_univ Q) fun a _ ha => ?_).symm
    simp only [hg, hx a ha, norm_zero, mul_zero, Real.zero_rpow hp.ne']
  have hP : (1 : ℝ) ≤ 61 / 60 := by norm_num
  have hH := Real.inner_le_weight_mul_Lp_of_nonneg Q hP c (fun a => g a ^ (80 / 61 : ℝ))
    (fun a => (hc a).le) (fun a => Real.rpow_nonneg (hg0 a) _)
  have hpow : ∀ a, (g a ^ (80 / 61 : ℝ)) ^ (61 / 60 : ℝ) = g a ^ (4 / 3 : ℝ) := fun a => by
    rw [← Real.rpow_mul (hg0 a)]
    norm_num
  simp only [hpow] at hH
  have hK0 : 0 ≤ ∑ a ∈ Q, c a := Finset.sum_nonneg fun a _ => (hc a).le
  have hT0 : 0 ≤ ∑ a ∈ Q, c a * g a ^ (4 / 3 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (Real.rpow_nonneg (hg0 a) _)
  have hS0 : 0 ≤ ∑ a ∈ Q, c a * g a ^ (80 / 61 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (Real.rpow_nonneg (hg0 a) _)
  unfold wNorm
  rw [hsum _ (by norm_num), hsum _ (by norm_num)]
  calc (∑ a ∈ Q, c a * g a ^ (80 / 61 : ℝ)) ^ (1 / (80 / 61 : ℝ))
      ≤ ((∑ a ∈ Q, c a) ^ (1 - (61 / 60 : ℝ)⁻¹) *
          (∑ a ∈ Q, c a * g a ^ (4 / 3 : ℝ)) ^ (61 / 60 : ℝ)⁻¹) ^ (1 / (80 / 61 : ℝ)) :=
        Real.rpow_le_rpow hS0 hH (by norm_num)
    _ = (∑ a ∈ Q, c a) ^ (1 / 80 : ℝ) * (∑ a ∈ Q, c a * g a ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hK0 _) (Real.rpow_nonneg hT0 _),
          ← Real.rpow_mul hK0, ← Real.rpow_mul hT0]
        norm_num

/-- The start of the interval of the cut holding the piece `(j, b)` of an arc from `a`: the piece
`[jm, (j + 1)m)` of the arc before (`b`) or after the cut. -/
def highImprove_x0 (l av m j : ℕ) (b : Bool) : ℕ := if b then av + j * m else av + j * m - l

/-- A point `t` of the arc from `a` lies in the interval `[x₀, x₀ + min(m, l − x₀))` of its piece
`(⌊(t − a)/m⌋, [a + (t − a) < l])`. -/
private theorem hi_piece1 (a t : ZMod l) {m : ℕ} (hm : 1 ≤ m) :
    highImprove_x0 l a.val m ((t - a).val / m) (decide (a.val + (t - a).val < l)) ≤ t.val ∧
    t.val < highImprove_x0 l a.val m ((t - a).val / m) (decide (a.val + (t - a).val < l)) +
      min m (l - highImprove_x0 l a.val m ((t - a).val / m)
        (decide (a.val + (t - a).val < l))) := by
  have e : t.val = ((t - a).val + a.val) % l := by
    rw [← ZMod.val_add, sub_add_cancel]
  have h1 := ZMod.val_lt (t - a)
  have h2 := ZMod.val_lt a
  have h3 := ZMod.val_lt t
  have key : t.val = if (t - a).val + a.val < l then (t - a).val + a.val
      else (t - a).val + a.val - l := by
    rw [e]
    split_ifs with hc
    · exact Nat.mod_eq_of_lt hc
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hd1 : (t - a).val / m * m ≤ (t - a).val := Nat.div_mul_le_self _ _
  have hd2 : (t - a).val < (t - a).val / m * m + m := by
    have := Nat.div_add_mod (t - a).val m
    have := Nat.mod_lt (t - a).val (show 0 < m by omega)
    have := Nat.mul_comm m ((t - a).val / m)
    omega
  unfold highImprove_x0
  by_cases h : a.val + (t - a).val < l
  · simp only [h, decide_true, ite_true]
    split_ifs at key <;> omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    split_ifs at key <;> omega

/-- Two points whose values lie in `[x₀, x₀ + w)` have cyclic distance below `w`. -/
private theorem hi_cyclicDist_lt (s t : ZMod l) {x₀ w : ℕ} (hs : x₀ ≤ s.val ∧ s.val < x₀ + w)
    (ht : x₀ ≤ t.val ∧ t.val < x₀ + w) : cyclicDist s t < w := by
  rcases le_total t.val s.val with h | h
  · exact (min_le_left _ _).trans_lt (by rw [ZMod.val_sub h]; omega)
  · exact (min_le_right _ _).trans_lt (by rw [ZMod.val_sub h]; omega)

omit [NeZero l] in
/-- `(2 + r)^k ≤ 4^k(1 + r^k)` for `r ≥ 0`. -/
private theorem hi_two_add_pow {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (2 + r) ^ k ≤ 4 ^ k * (1 + r ^ k) := by
  have h1 : (2 + r) ^ k ≤ (2 * max 2 r) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith [le_max_left 2 r, le_max_right 2 r]) k
  have h2 : max 2 r ^ k ≤ 2 ^ k + r ^ k := by
    rcases le_total 2 r with h | h
    · rw [max_eq_right h]
      linarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
    · rw [max_eq_left h]
      linarith [pow_nonneg hr k]
  have h3 : (2 : ℝ) ^ k * r ^ k ≤ 4 ^ k * r ^ k :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (pow_nonneg hr k)
  have e : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  calc (2 + r) ^ k ≤ (2 * max 2 r) ^ k := h1
    _ = 2 ^ k * max 2 r ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (2 ^ k + r ^ k) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 4 ^ k * (1 + r ^ k) := by rw [e] at h3 ⊢; linarith

/-- A rectangle of sides at most `m` with `(m − 1)√h ≤ 1` has `ρ`-diameter at most `1`. -/
private theorem hi_rect_diam (d : RespData l) {m x₀ y₀ w h : ℕ} (hw : w ≤ m) (hh : h ≤ m)
    (hm : ((m - 1 : ℕ) : ℝ) * Real.sqrt d.h ≤ 1) :
    ∀ a ∈ (rectSet x₀ y₀ w h : Finset (Site l)), ∀ b ∈ (rectSet x₀ y₀ w h : Finset (Site l)),
      d.rho a b ≤ 1 := by
  intro a ha b hb
  simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have h1 := hi_cyclicDist_lt a.1 b.1 ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩
  have h2 := hi_cyclicDist_lt a.2 b.2 ⟨ha.2.2.1, ha.2.2.2⟩ ⟨hb.2.2.1, hb.2.2.2⟩
  have ht : torusDist a b ≤ m - 1 := by
    unfold torusDist
    omega
  unfold RespData.rho
  calc (torusDist a b : ℝ) * Real.sqrt d.h ≤ ((m - 1 : ℕ) : ℝ) * Real.sqrt d.h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (Real.sqrt_nonneg _)
    _ ≤ 1 := hm

/-- The mass of a set within `ρ`-distance `R ≥ 1` of a point `q` is at most `K_V R²`
(`MassCap`). -/
private theorem hi_mass_le (d : RespData l) {KV R : ℝ} (hV : MassCap d KV) (hR : 1 ≤ R)
    (hc : ∀ a, 0 ≤ d.mass a) {Q : Finset (Site l)} (q : Site l)
    (hQ : ∀ b ∈ Q, d.rho q b ≤ R) : ∑ b ∈ Q, d.mass b ≤ KV * R ^ 2 := by
  have h := hV q R hR
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q)
    fun b _ _ => by split_ifs <;> simp [hc b]).trans h)
  exact Finset.sum_congr rfl fun b hb => (ite_eq_left_iff.2 fun h => absurd (hQ b hb) h).symm

/-- `L(s)Λ_s(x) ≤ λ⁺A_c⁺^{2+d}(K_V⁺^{d/4} + 1)‖x‖_{4/3,c}` for `x` supported on a set of mass at
most `K_V` and `1 ≤ A(s) ≤ A_c`. -/
private theorem hi_LLam_le (sc : Schedule) {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (s : ℝ)
    {KV Ac : ℝ} (hA1 : 1 ≤ sc.A s) (hAc : sc.A s ≤ Ac) (Q : Finset (Site l))
    (hQ : ∑ a ∈ Q, c a ≤ KV) (x : Site l → ℂ) (hx : ∀ a ∉ Q, x a = 0) :
    sc.Lfun s * sc.Lam c s x ≤ max sc.lamOp 0 * max Ac 1 ^ (2 + dExp) *
      (max KV 0 ^ (dExp / 4) + 1) * wNorm (4 / 3) c x := by
  have hA0 : 0 < sc.A s := by linarith
  have hd0 : (0 : ℝ) ≤ dExp := by norm_num [dExp]
  have hw0 := detect_wNorm_nonneg (4 / 3) c hc x
  have hb0 := detect_wNorm_nonneg bStar c hc x
  have hL : sc.Lfun s ≤ max sc.lamOp 0 * max Ac 1 ^ (2 + dExp) := by
    unfold Schedule.Lfun
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow hA0.le (hAc.trans (le_max_left _ _))
      (by linarith)) (Real.rpow_nonneg hA0.le _) (le_max_right _ _)
  have hQ0 : 0 ≤ ∑ a ∈ Q, c a := Finset.sum_nonneg fun a _ => (hc a).le
  have hM : (∑ a ∈ Q, c a) ^ (dExp / 4) ≤ max KV 0 ^ (dExp / 4) :=
    Real.rpow_le_rpow hQ0 (hQ.trans (le_max_left _ _)) (by linarith)
  have hAd : sc.A s ^ (-dExp) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA1 (by linarith)
  have hΛ : sc.Lam c s x ≤ (max KV 0 ^ (dExp / 4) + 1) * wNorm (4 / 3) c x := by
    unfold Schedule.Lam
    have h1 := (hi_holder_bstar hc Q x hx).trans (mul_le_mul_of_nonneg_right hM hw0)
    have h2 : sc.A s ^ (-dExp) * wNorm (4 / 3) c x ≤ wNorm (4 / 3) c x := by
      nlinarith
    linarith
  have hΛ0 : 0 ≤ sc.Lam c s x := by
    unfold Schedule.Lam
    have := Real.rpow_nonneg hA0.le (-dExp)
    positivity
  calc sc.Lfun s * sc.Lam c s x
      ≤ (max sc.lamOp 0 * max Ac 1 ^ (2 + dExp)) * ((max KV 0 ^ (dExp / 4) + 1) *
          wNorm (4 / 3) c x) := mul_le_mul hL hΛ hΛ0 (by
            have := Real.rpow_nonneg (show (0 : ℝ) ≤ max Ac 1 by positivity) (2 + dExp)
            have := le_max_right sc.lamOp 0
            positivity)
    _ = _ := by ring

/-- The weighted bound (9.3) on one piece `Q ⊆ V` of an admissible rectangle `B` of
`ρ`-diameter at most `1`, from the local tests (7.17) at half their bound on `B`. -/
private theorem hi_piece_wt (sc : Schedule) (d : RespData l) (s C₀ : ℝ) {k : ℕ} {δ : ℝ}
    (hmass : ∀ a, 0 < d.mass a) (hord : sc.orders = {k}) (hdw : sc.dw k s = δ) (hδ : 0 < δ)
    (hT : LocalTests sc d s C₀ (1 / 2)) {B V Q : Finset (Site l)} (hB : IsRect B)
    (hadm : ∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ C₀) (hB1 : ∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ 1)
    (hQB : Q ⊆ B) (hQV : Q ⊆ V) (hQ : Q.Nonempty) (x : Site l → ℂ) (hx : ∀ a ∉ Q, x a = 0)
    (S : Matrix (Site l) (Site l) ℂ) (hS : S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ))) :
    wNorm 4 d.mass (fun y => (((1 + rhoSet d V y) ^ k : ℝ) : ℂ) * (S *ᵥ x) y) ≤
      4 ^ k * (1 + (δ ^ k)⁻¹) * (1 / 2 * sc.Lfun s * sc.Lam d.mass s x) := by
  obtain ⟨q, hq⟩ := hQ
  have hx' : ∀ a ∉ B, x a = 0 := fun a ha => hx a fun h => ha (hQB h)
  obtain ⟨h1, h2⟩ := hT B hB hadm x hx' S hS
  have h2' := h2 k (by rw [hord]; exact Finset.mem_singleton_self k)
  rw [hdw] at h2'
  have hδk : 0 < δ ^ k := pow_pos hδ k
  have h4 : (0 : ℝ) ≤ 4 ^ k := by positivity
  have hpt : ∀ y, ‖(((1 + rhoSet d V y) ^ k : ℝ) : ℂ) * (S *ᵥ x) y‖ ≤
      4 ^ k * ‖(S *ᵥ x) y‖ + 4 ^ k * (δ ^ k)⁻¹ *
        ‖(((δ * rhoSet d B y) ^ k : ℝ) : ℂ) * (S *ᵥ x) y‖ := by
    intro y
    have hr0 := hi_rhoSet_nonneg d B y
    have hV0 := hi_rhoSet_nonneg d V y
    obtain ⟨b, hb, eb⟩ := hi_rhoSet_eq d ⟨q, hQB hq⟩ y
    have hρ : 1 + rhoSet d V y ≤ 2 + rhoSet d B y := by
      have := hi_rhoSet_le d (hQV hq) y
      have := hi_rho_triangle d y b q
      have := hB1 b hb q (hQB hq)
      linarith
    have hp := (pow_le_pow_left₀ (by linarith) hρ k).trans (hi_two_add_pow hr0 k)
    have e : (δ ^ k)⁻¹ * (δ * rhoSet d B y) ^ k = rhoSet d B y ^ k := by
      rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ hδk.ne', one_mul]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) k),
      abs_of_nonneg (pow_nonneg (mul_nonneg hδ.le hr0) k)]
    have hn := norm_nonneg ((S *ᵥ x) y)
    calc (1 + rhoSet d V y) ^ k * ‖(S *ᵥ x) y‖ ≤ 4 ^ k * (1 + rhoSet d B y ^ k) * ‖(S *ᵥ x) y‖ :=
          mul_le_mul_of_nonneg_right hp hn
      _ = _ := by rw [← e]; ring
  have hc := detect_wNorm_comb d.mass hmass _ _ _ _ _ h4 (mul_nonneg h4 (inv_nonneg.2 hδk.le)) hpt
  have hN := detect_wNorm_nonneg 4 d.mass hmass (S *ᵥ x)
  calc _ ≤ _ := hc
    _ ≤ 4 ^ k * (1 / 2 * sc.Lfun s * sc.Lam d.mass s x) + 4 ^ k * (δ ^ k)⁻¹ *
          (1 / 2 * sc.Lfun s * sc.Lam d.mass s x) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 h4)
          (mul_le_mul_of_nonneg_left h2' (mul_nonneg h4 (inv_nonneg.2 hδk.le)))
    _ = _ := by ring

end Cells2

/-- (9.3) on the current cells from the improved local tests (§9.1.5): with the mass cap
`K_V`, `(1 + ρ)^k ≤ 2^k(1 + δ^{−k}(δρ)^k)` and `Λ(x) ≤ (C_B^{d/4} + 1)‖x‖_{4/3}` on a support of
bounded mass give the weighted cell bound with `C_cell`, after the amplitude bound `𝒜`. -/
theorem highImprove_cells (κm κp KV C₀ : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hC₀ : 2 ≤ C₀) (k : ℕ)
    (δ lamOp Ac : ℝ) (hδ : 0 < δ) :
    ∃ Ccell : ℝ, 0 < Ccell ∧ ∀ (l : ℕ) [NeZero l] (sc : Schedule) (d : RespData l) (s : ℝ)
      (G : Spatial.CellGrid l),
      sc.orders = {k} → (∀ t, sc.dw k t = δ) → sc.lamOp = lamOp → 1 ≤ sc.A s → sc.A s ≤ Ac →
      0 < d.h → (∀ a, 0 < d.mass a) → G.Comparable κm κp (ellOf d) → MassCap d KV →
      LocalTests sc d s C₀ (1 / 2) → CellWeighted d k Ccell G := by
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀, ⌈κp⌉₊ = J₀ := ⟨_, rfl⟩
  set K : ℝ := 4 ^ k * (1 + (δ ^ k)⁻¹) / 2 * (max lamOp 0 * max Ac 1 ^ (2 + dExp)) *
    (max KV 0 ^ (dExp / 4) + 1) with hK
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ max Ac 1 ^ (2 + dExp) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ max KV 0 ^ (dExp / 4) := Real.rpow_nonneg (le_max_right _ _) _
    have h3 : 0 ≤ max lamOp 0 := le_max_right _ _
    positivity
  refine ⟨((J₀ * 2 * (J₀ * 2) : ℕ) : ℝ) * K + 1, by positivity, ?_⟩
  intro l _ sc d s G hord hdw hlam hA1 hAc hh hmass hG hV hT S hS U x
  have hc0 : ∀ a, 0 ≤ d.mass a := fun a => (hmass a).le
  have hsq : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hℓ0 : 0 < ellOf d := one_div_pos.2 hsq
  have hℓsq : ellOf d * Real.sqrt d.h = 1 := by
    rw [ellOf]
    field_simp
  obtain ⟨m, hm⟩ : ∃ m, ⌊ellOf d⌋₊ + 1 = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hℓm : ellOf d < m := by
    rw [← hm]
    push_cast
    exact Nat.lt_floor_add_one _
  have hfl : ((m - 1 : ℕ) : ℝ) ≤ ellOf d := by
    rw [← hm, Nat.add_sub_cancel]
    exact Nat.floor_le hℓ0.le
  have hκp0 : 0 ≤ κp := hκ.1.le.trans hκ.2
  have hlenJ : ∀ len : ℕ, (len : ℝ) ≤ κp * ellOf d → len ≤ J₀ * m := by
    intro len hlen
    have h1 : κp * ellOf d ≤ κp * m := mul_le_mul_of_nonneg_left hℓm.le hκp0
    have h2 : κp * (m : ℝ) ≤ J₀ * m :=
      mul_le_mul_of_nonneg_right (hJ₀ ▸ Nat.le_ceil κp) (Nat.cast_nonneg _)
    exact_mod_cast hlen.trans (h1.trans h2)
  obtain ⟨a₁, len₁, -, -, hm₁, -, hu₁⟩ := hG.1 U.1
  obtain ⟨a₂, len₂, -, -, hm₂, -, hu₂⟩ := hG.2 U.2
  have hJ₁ := hlenJ len₁ hu₁
  have hJ₂ := hlenJ len₂ hu₂
  -- the pieces of the cell
  set pc : Site l → (ℕ × Bool) × (ℕ × Bool) := fun z =>
    (((z.1 - a₁).val / m, decide (a₁.val + (z.1 - a₁).val < l)),
      ((z.2 - a₂).val / m, decide (a₂.val + (z.2 - a₂).val < l))) with hpc
  set P : Finset ((ℕ × Bool) × (ℕ × Bool)) :=
    (Finset.range J₀ ×ˢ (Finset.univ : Finset Bool)) ×ˢ (Finset.range J₀ ×ˢ Finset.univ) with hP
  have hPcard : P.card = J₀ * 2 * (J₀ * 2) := by simp [hP, Finset.card_product]
  set Q : (ℕ × Bool) × (ℕ × Bool) → Finset (Site l) := fun p =>
    (cellSet G U).filter fun z => pc z = p with hQ
  have hmaps : ∀ z ∈ cellSet G U, pc z ∈ P := by
    intro z hz
    have hzU : G.cell z = U := (Finset.mem_filter.1 hz).2
    have h1 : (z.1 - a₁).val < len₁ := (hm₁ z.1).1 (congrArg Prod.fst hzU)
    have h2 : (z.2 - a₂).val < len₂ := (hm₂ z.2).1 (congrArg Prod.snd hzU)
    simp only [hpc, hP, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    exact ⟨(Nat.div_lt_iff_lt_mul (by omega)).2 (by omega),
      (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)⟩
  set xU := restrictTo (cellSet G U) x with hxU
  have hdec : xU = ∑ p ∈ P, restrictTo (Q p) xU := by
    funext a
    rw [Finset.sum_apply]
    by_cases ha : a ∈ cellSet G U
    · rw [Finset.sum_eq_single (pc a)]
      · simp [restrictTo, hQ, ha]
      · intro p _ hp
        simp only [restrictTo, hQ, Finset.mem_filter, ha, true_and, Ne.symm hp, ite_false]
      · intro h
        exact absurd (hmaps a ha) h
    · simp only [hxU, restrictTo, hQ, Finset.mem_filter, ha, false_and, ite_false,
        Finset.sum_const_zero]
  have hK1 : ((J₀ * 2 * (J₀ * 2) : ℕ) : ℝ) * K ≤ ((J₀ * 2 * (J₀ * 2) : ℕ) : ℝ) * K + 1 := by
    linarith
  have hw0 := detect_wNorm_nonneg (4 / 3) d.mass hmass xU
  have hfun : (fun y => (((1 + rhoSet d (cellSet G U) y) ^ k : ℝ) : ℂ) * (S *ᵥ xU) y) =
      fun y => ∑ p ∈ P, (((1 + rhoSet d (cellSet G U) y) ^ k : ℝ) : ℂ) *
        (S *ᵥ restrictTo (Q p) xU) y := by
    funext y
    conv_lhs => rw [hdec]
    rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.mul_sum]
  have hM0 : 0 ≤ max lamOp 0 * max Ac 1 ^ (2 + dExp) * (max KV 0 ^ (dExp / 4) + 1) := by
    have h1 : 0 ≤ max Ac 1 ^ (2 + dExp) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ max KV 0 ^ (dExp / 4) := Real.rpow_nonneg (le_max_right _ _) _
    have h3 : 0 ≤ max lamOp 0 := le_max_right _ _
    positivity
  have hδk : 0 < δ ^ k := pow_pos hδ k
  have hpiece : ∀ p ∈ P, wNorm 4 d.mass (fun y => (((1 + rhoSet d (cellSet G U) y) ^ k : ℝ) : ℂ) *
      (S *ᵥ restrictTo (Q p) xU) y) ≤ K * wNorm (4 / 3) d.mass xU := by
    intro p _
    by_cases hne : (Q p).Nonempty
    · obtain ⟨z, hz⟩ := hne
      have hpz : pc z = p := (Finset.mem_filter.1 hz).2
      subst hpz
      have hQs : ∀ z' ∈ Q (pc z), pc z' = pc z := fun z' hz' => (Finset.mem_filter.1 hz').2
      set x₀ := highImprove_x0 l a₁.val m (pc z).1.1 (pc z).1.2 with hx₀
      set y₀ := highImprove_x0 l a₂.val m (pc z).2.1 (pc z).2.2 with hy₀
      have hz1 : x₀ ≤ z.1.val ∧ z.1.val < x₀ + min m (l - x₀) := hi_piece1 a₁ z.1 hm1
      have hz2 : y₀ ≤ z.2.val ∧ z.2.val < y₀ + min m (l - y₀) := hi_piece1 a₂ z.2 hm1
      clear_value x₀ y₀
      have hzl1 := ZMod.val_lt z.1
      have hzl2 := ZMod.val_lt z.2
      have hQB : Q (pc z) ⊆ rectSet x₀ y₀ (min m (l - x₀)) (min m (l - y₀)) := by
        intro z' hz'
        have e := hQs z' hz'
        have h1 : x₀ ≤ z'.1.val ∧ z'.1.val < x₀ + min m (l - x₀) := by
          rw [hx₀, ← e]; exact hi_piece1 a₁ z'.1 hm1
        have h2 : y₀ ≤ z'.2.val ∧ z'.2.val < y₀ + min m (l - y₀) := by
          rw [hy₀, ← e]; exact hi_piece1 a₂ z'.2 hm1
        simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h1.1, h1.2, h2.1, h2.2⟩
      have hB : IsRect (rectSet x₀ y₀ (min m (l - x₀)) (min m (l - y₀)) : Finset (Site l)) :=
        ⟨x₀, y₀, _, _, by omega, by omega, by omega, by omega, rfl⟩
      have hmh : ((m - 1 : ℕ) : ℝ) * Real.sqrt d.h ≤ 1 := by
        rw [← hℓsq]
        exact mul_le_mul_of_nonneg_right hfl hsq.le
      have hB1 := hi_rect_diam (l := l) d (x₀ := x₀) (y₀ := y₀) (min_le_left m (l - x₀))
        (min_le_left m (l - y₀)) hmh
      have hadm : ∀ a ∈ (rectSet x₀ y₀ (min m (l - x₀)) (min m (l - y₀)) : Finset (Site l)),
          ∀ b ∈ (rectSet x₀ y₀ (min m (l - x₀)) (min m (l - y₀)) : Finset (Site l)),
          d.rho a b ≤ C₀ := fun a ha b hb => by linarith [hB1 a ha b hb]
      have hQV : Q (pc z) ⊆ cellSet G U := Finset.filter_subset _ _
      have hsupp := hi_restrict_supp (Q (pc z)) xU
      have h1 := hi_piece_wt sc d s C₀ hmass hord (hdw s) hδ hT hB hadm hB1 hQB hQV ⟨z, hz⟩ _
        hsupp S hS
      have hmassQ := hi_mass_le d hV le_rfl hc0 (Q := Q (pc z)) z
        fun b hb => hB1 z (hQB hz) b (hQB hb)
      rw [one_pow, mul_one] at hmassQ
      have h2 := hi_LLam_le sc hmass s hA1 hAc (Q (pc z)) hmassQ _ hsupp
      rw [hlam] at h2
      have h3 := detect_wNorm_restrict (4 / 3) (by norm_num) d.mass hmass (Q (pc z)) xU
      have hc4 : 0 ≤ 4 ^ k * (1 + (δ ^ k)⁻¹) := by
        have := inv_nonneg.2 hδk.le
        positivity
      calc _ ≤ _ := h1
        _ = 4 ^ k * (1 + (δ ^ k)⁻¹) / 2 *
              (sc.Lfun s * sc.Lam d.mass s (restrictTo (Q (pc z)) xU)) := by ring
        _ ≤ 4 ^ k * (1 + (δ ^ k)⁻¹) / 2 * (max lamOp 0 * max Ac 1 ^ (2 + dExp) *
              (max KV 0 ^ (dExp / 4) + 1) * wNorm (4 / 3) d.mass xU) :=
            mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hM0)) (by linarith)
        _ = K * wNorm (4 / 3) d.mass xU := by rw [hK]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      have e : restrictTo (∅ : Finset (Site l)) xU = 0 := by
        funext a
        simp [restrictTo]
      rw [e, detect_wNorm_zero_vec]
      exact mul_nonneg hK0 hw0
  rw [hfun]
  calc _ ≤ _ := detect_wNorm_sum P 4 (by norm_num) d.mass hmass _
    _ ≤ ∑ _p ∈ P, K * wNorm (4 / 3) d.mass xU := Finset.sum_le_sum hpiece
    _ = ((J₀ * 2 * (J₀ * 2) : ℕ) : ℝ) * K * wNorm (4 / 3) d.mass xU := by
        rw [Finset.sum_const, nsmul_eq_mul, hPcard]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK1 hw0

/-! ### (7.25) on the run -/

/-- The volume bound of (7.25) on the run (§9.1.5): for `V ≥ (2C(1 + 5k)² + 2)²` and an
exponent `X ≥ (D + 3)(1 + log V)`, `CV²(1 + k(1 + log V))²e^{−X} + V^{−D−1} ≤ V^{−D}`. -/
private theorem hi_P1 (Cpoly V D X : ℝ) (k : ℕ) (hC : 0 < Cpoly) (hD : 0 < D)
    (hV : (2 * Cpoly * (1 + 5 * k) ^ 2 + 2) ^ 2 ≤ V) (hX : (D + 3) * (1 + Real.log V) ≤ X) :
    Cpoly * V ^ 2 * (1 + k * (1 + Real.log V)) ^ 2 * Real.exp (-X) + V ^ (-(D + 1)) ≤
      V ^ (-D) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set b := 2 * Cpoly * (1 + 5 * k) ^ 2 + 2 with hb
  have hb2 : 2 ≤ b := by
    have : 0 ≤ 2 * Cpoly * (1 + 5 * k) ^ 2 := by positivity
    linarith
  have hV4 : 4 ≤ V := by nlinarith
  have hV0 : 0 < V := by linarith
  set t := V ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hV0.le _
  have ht4 : t ^ 4 = V := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hV0.le]
    norm_num
  have ht1 : 1 ≤ t := by
    by_contra h
    rw [not_le] at h
    have : t ^ 4 < 1 := pow_lt_one₀ ht0 h (by norm_num)
    linarith
  have ht2 : b ≤ t ^ 2 := by nlinarith
  have hlog : Real.log V ≤ 4 * t := by
    have := Real.log_le_rpow_div hV0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    rw [← ht] at this
    linarith
  have hlog0 : 0 ≤ Real.log V := Real.log_nonneg (by linarith)
  have hpoly : 1 + k * (1 + Real.log V) ≤ (1 + 5 * k) * t := by
    have : k * (1 + Real.log V) ≤ k * (1 + 4 * t) := mul_le_mul_of_nonneg_left (by linarith) hk0
    nlinarith
  have hpoly2 : (1 + k * (1 + Real.log V)) ^ 2 ≤ (1 + 5 * k) ^ 2 * t ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hpoly 2
  set W := V ^ (-D) with hW
  have hW0 : 0 < W := Real.rpow_pos_of_pos hV0 _
  have hexp : Real.exp (-X) ≤ W * (V ^ 3)⁻¹ := by
    have e : W * (V ^ 3)⁻¹ = Real.exp (-(D + 3) * Real.log V) := by
      rw [hW, ← Real.rpow_natCast, ← Real.rpow_neg hV0.le, ← Real.rpow_add hV0,
        Real.rpow_def_of_pos hV0]
      congr 1
      push_cast
      ring
    rw [e]
    apply Real.exp_le_exp.2
    nlinarith
  have hD1 : V ^ (-(D + 1)) = W * V⁻¹ := by
    rw [hW, ← Real.rpow_neg_one, ← Real.rpow_add hV0]
    ring_nf
  rw [hD1]
  have hV3 : V ^ 2 * (V ^ 3)⁻¹ = V⁻¹ := by
    field_simp
  have hC0 : 0 ≤ Cpoly * V ^ 2 := by positivity
  calc Cpoly * V ^ 2 * (1 + k * (1 + Real.log V)) ^ 2 * Real.exp (-X) + W * V⁻¹
      ≤ Cpoly * V ^ 2 * ((1 + 5 * k) ^ 2 * t ^ 2) * (W * (V ^ 3)⁻¹) + W * V⁻¹ := by
        gcongr
    _ = W * ((Cpoly * (1 + 5 * k) ^ 2 * t ^ 2 + 1) * V⁻¹) := by
        rw [← hV3]; ring
    _ ≤ W * 1 := by
        apply mul_le_mul_of_nonneg_left _ hW0.le
        rw [mul_inv_le_iff₀ hV0, one_mul, ← ht4]
        have : 0 ≤ Cpoly * (1 + 5 * k) ^ 2 := by positivity
        nlinarith
    _ = W := mul_one W

/-- The truncation level is monotone in its exponent for `N_g ≥ 1`. -/
private theorem hi_truncCap_mono (d n : ℕ) {Ng D D' : ℝ} (hN : 1 ≤ Ng) (h : D ≤ D') :
    truncCap d n Ng D ≤ truncCap d n Ng D' := by
  unfold truncCap
  apply Real.sqrt_le_sqrt
  have := mul_le_mul_of_nonneg_right h (Real.log_nonneg hN)
  linarith

/-- `J_k ≥ 0` at a state with `h > 0`. -/
private theorem hi_J_nonneg {l : ℕ} [NeZero l] (d : RespData l) (hh : 0 < d.h) (k : ℕ) :
    0 ≤ d.J k :=
  Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hi_mass_nonneg d hh b) (pow_nonneg (hi_rho_nonneg d a b) _))
      (sq_nonneg _)

/-- The masses of an admissible rectangle at a guarded state are at most `K_V C₀² ≤ C_B`. -/
private theorem hi_guard_mass {l : ℕ} [NeZero l] {n : ℕ} (H0 : Matrix (Site l) (Site l) ℂ)
    (E γ q J Ac KV KI V : ℝ) (kI : ℕ) (g : GridNodes n) (k : ℕ) {C₀ CB : ℝ} (hγ : 0 < γ)
    (hC₀ : 1 ≤ C₀) (hKV : KV * C₀ ^ 2 ≤ CB) {Z : Site l → ℝ}
    (hZ : Z ∈ respGuardSet' H0 E γ q J Ac KV KI V kI g k) (B' : Finset (Site l)) (hB : IsRect B')
    (hadm : ∀ b ∈ B', ∀ b' ∈ B', (stateData' H0 E γ (Z, gridTime g k)).rho b b' ≤ C₀) :
    ∑ b ∈ B', (stateData' H0 E γ (Z, gridTime g k)).mass b ≤ CB := by
  obtain ⟨q', hq'⟩ := hi_rect_nonempty hB
  have hcap := hZ.2.1.2.2.2.2.1
  exact (hi_mass_le _ hcap hC₀ (fun a => hi_mass_nonneg _ (hi_h_pos H0 E hγ _) a) q'
    fun b hb => hadm q' hq' b hb).trans hKV

/-- (7.25) on the run (§9.1.5) with `c_vol = min(γ₀/Ā², 1/((D + 3)(λ_opĀ)²), 1/V_*)`: from
`γp ≤ c_vol`, `1/γ ≤ V`, `p = 1 + log V ≥ 1` and `1 ≤ A ≤ Ā`, the failure bound of (7.25) at
`D + 1` is at most `V^{−D}`. -/
private theorem hi_tail (Cpoly V D γ p lamOp As Ab γ₀ : ℝ) (k : ℕ) (hCp : 0 < Cpoly) (hD : 0 < D)
    (hγ : 0 < γ) (hl0 : 0 < lamOp) (hAs1 : 1 ≤ As) (hAsb : As ≤ Ab)
    (hp : p = 1 + Real.log V)
    (hγp : γ * p ≤ min (min (γ₀ / Ab ^ 2) (1 / ((D + 3) * (lamOp * Ab) ^ 2)))
      (1 / (2 * Cpoly * (1 + 5 * k) ^ 2 + 2) ^ 2))
    (hγl : 1 / γ ≤ V) (hp1 : 1 ≤ p) :
    Cpoly * V ^ 2 * (1 + k * p) ^ 2 * Real.exp (-(1 / γ) / (lamOp * As) ^ 2) +
      V ^ (-(D + 1)) ≤ V ^ (-D) := by
  set Vs : ℝ := (2 * Cpoly * (1 + 5 * k) ^ 2 + 2) ^ 2 with hVs
  have hVs0 : 0 < Vs := by positivity
  have hL0 : 0 < lamOp * As := by
    have : 0 < As := by linarith
    positivity
  have hLb : lamOp * As ≤ lamOp * Ab := mul_le_mul_of_nonneg_left hAsb hl0.le
  have hX : (D + 3) * (1 + Real.log V) ≤ (1 / γ) / (lamOp * As) ^ 2 := by
    rw [← hp]
    have h1 : γ * p ≤ 1 / ((D + 3) * (lamOp * Ab) ^ 2) :=
      hγp.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hq0 : 0 < (D + 3) * (lamOp * Ab) ^ 2 := by
      have : 0 < lamOp * Ab := by linarith
      positivity
    rw [le_div_iff₀ hq0] at h1
    rw [le_div_iff₀ (by positivity), le_div_iff₀ hγ]
    have h2 : (lamOp * As) ^ 2 ≤ (lamOp * Ab) ^ 2 := pow_le_pow_left₀ hL0.le hLb 2
    have h3 : 0 ≤ (D + 3) * p := by positivity
    calc (D + 3) * p * (lamOp * As) ^ 2 * γ
        ≤ (D + 3) * p * (lamOp * Ab) ^ 2 * γ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h3) hγ.le
      _ = γ * p * ((D + 3) * (lamOp * Ab) ^ 2) := by ring
      _ ≤ 1 := h1
  have hVV : Vs ≤ V := by
    have h1 : γ * p ≤ 1 / Vs := hγp.trans (min_le_right _ _)
    rw [le_div_iff₀ hVs0] at h1
    rw [div_le_iff₀ hγ] at hγl
    have h4 : γ * Vs ≤ γ * p * Vs := by
      have := mul_le_mul_of_nonneg_left hp1 hγ.le
      nlinarith
    have h5 : γ * Vs ≤ γ * V := by linarith
    exact le_of_mul_le_mul_left h5 hγ
  have hfin := hi_P1 Cpoly V D _ k hCp hD hVV hX
  rw [← hp] at hfin
  rw [neg_div]
  exact hfin

/-- (7.25) on the stopped run (§9.1.5, row P1): the improvement of §7.2.4 through
`probe_improve'` with the run guard of order 40, the step caps from the base bound, the node
items before `τ` on `A` and at `τ` on `ℰ`; outside conditional probability `V^{−D}` every
local test is at most half its bound at every node `≤ τ`. The binders of `probe_improve'` lead;
`c_vol` and `A_F⁰` come after `𝒜`. -/
theorem highImprove_localTests (q₀ KJ K60 KV KI CB C₀ κm κp : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hKJ : 1 ≤ KJ) (hCB : 1 ≤ CB) (hKV : KV * C₀ ^ 2 ≤ CB) (hC₀ : 5 < C₀)
    (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ D60 : ℝ, 0 < D60 ∧ ∀ H : ℝ, 10 ^ 14 * (1 + KJ + (1 + D60 ^ 2) * K60) ≤ H →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ k : ℕ, 600 ≤ k →
      C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 + 1 < k / (204800 * 64 * B₀ ^ 2) →
    ∃ η₀ : ℕ → ℝ, (∀ m, 0 < η₀ m) ∧ ∀ δ lamOp : ℝ, 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ D1 : ℝ, 2 < D1 ∧ ∃ Amin₀ : ℝ, ∀ Cin : ℝ,
    ∃ Ai₀ : ℝ, ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin →
      sc.k = k → sc.lamOp = lamOp → Amin₀ ≤ Amin → ∀ Ac : ℝ, 1 ≤ Ac →
      (∀ t t' : ℝ, t ≤ t' → t' - t ≤ D1 → sc.A t ≤ 2 * sc.A t') →
      ∀ aH D : ℝ, 0 < D →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (G : ℕ → Spatial.CellGrid l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (ℰ A : Set (GridSpace (Site l) n Ωs)),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp = ⟨q₀, KJ, Ac, KV, KI⟩ →
      r.BaseOK → (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → pVol l ≤ cvol / r.γ →
      0 ≤ r.t 0 → gridTime r.g n ≤ pVol l → Ai₀ ≤ sc.A (r.t 0) →
      Measurable[gridPast r.k₀] r.z₀ → MeasurableSet[gridPast r.k₀] A → r.IsStop τ →
      r.AliveBefore τ →
      (∀ ω ∈ A, (∀ m ∈ sc.orders,
          sc.dw m (r.t 0) ^ (4 * m) * (r.dat ω 0).J (2 * m) ≤ 10 ^ (-12 : ℤ)) ∧
        (G 0).Comparable κm κp (ellOf (r.dat ω 0)) ∧
        InitCells sc (r.dat ω 0) (r.t 0) (G 0) Cin) →
      (∀ ω ∈ A, ∀ j < τ ω, (r.dat ω j).J 60 ≤ K60 ∧
        (G j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        MatrixBounds sc (r.dat ω j) (r.t j) (G j) ∧ LocalTests sc (r.dat ω j) (r.t j) C₀ 1) →
      (∀ ω ∈ ℰ, (r.st ω (τ ω)).1 = true ∧ (r.st ω (τ ω)).2 ∈ r.guard ω (r.k₀ + τ ω) ∧
        (r.dat ω (τ ω)).J 60 ≤ K60 ∧
        (∀ m ∈ sc.orders,
          sc.dw m (r.t (τ ω)) ^ (4 * m) * (r.dat ω (τ ω)).J (2 * m) ≤ 4) ∧
        GlobalNorm (r.dat ω (τ ω)) (sc.A (r.t (τ ω)) ^ 2)) →
      (∀ ω ∈ ℰ, (∀ j < τ ω, EtaBound sc (r.dat ω j) (r.t j) η₀) ∧
        ∀ j ≤ τ ω, ∀ j' ≤ j, r.t j - r.t j' ≤ D1 → ∀ y,
          1 / 2 ≤ (r.dat ω j).y y / (r.dat ω j').y y ∧
            (r.dat ω j).y y / (r.dat ω j').y y ≤ 2) →
      CondFail l (gridMeasure P) A (ℰ ∩ {ω | ∃ t ≤ τ ω,
        ¬ LocalTests sc (r.dat ω t) (r.t t) C₀ (1 / 2)}) D := by
  obtain ⟨D60, hD60, himp⟩ := probe_improve' q₀ KJ K60 KV KI CB C₀ κm κp hq hKJ hCB hC₀ hκ
  refine ⟨D60, hD60, fun H hH => ?_⟩
  obtain ⟨B₀, hB₀, himp⟩ := himp H hH
  refine ⟨B₀, hB₀, fun k hk hthr => ?_⟩
  obtain ⟨η₀, hη₀, himp⟩ := himp k hk hthr
  refine ⟨η₀, hη₀, fun δ lamOp hδ hl0 hl1 => ?_⟩
  obtain ⟨D1, hD1, Amin₀, γ₀, Cpoly, hγ₀, hCp, himp⟩ := himp δ lamOp hδ hl0 hl1
  refine ⟨D1, hD1, Amin₀, fun Cin => ?_⟩
  obtain ⟨Ai₀, himp⟩ := himp Cin
  refine ⟨Ai₀, fun sc Amin hV hsk hsl hAm Ac hAc hrat aH D hD => ?_⟩
  have himp := himp sc Amin hV hsk hsl hAm Ac hAc hrat
  have hC₀1 : 1 ≤ C₀ := by linarith
  by_cases hH0 : 0 < H
  swap
  · -- `H ≤ 0` forces `K₆₀ < 0`, so the stop-node items fail and `ℰ` is empty
    have hK : K60 < 0 := by
      by_contra hK
      rw [not_lt] at hK
      have : 0 ≤ (1 + D60 ^ 2) * K60 := mul_nonneg (by positivity) hK
      have : 0 < (10 : ℝ) ^ 14 * (1 + KJ + (1 + D60 ^ 2) * K60) := by
        have : (0 : ℝ) < 1 + KJ + (1 + D60 ^ 2) * K60 := by linarith
        positivity
      exact hH0 (lt_of_lt_of_le this hH)
    refine ⟨1, one_pos, 0, fun AF _ => ⟨0, ?_⟩⟩
    intro l _ n Ωs _ P _ r Ng G τ ℰ A hsz _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEit _
    have hE : ℰ = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hω
      have h1 := (hEit ω hω).2.2.1
      have h2 := hi_J_nonneg (r.dat ω (τ ω)) (hi_h_pos (r.H0 ω) r.E hsz.1 _) 60
      linarith
    unfold CondFail
    rw [hE, Set.empty_inter, Set.inter_empty, measure_empty]
    exact zero_le
  obtain ⟨AFs, hsc⟩ := highClosure_stepCaps q₀ hq aH H hH0 (4 * k) (max δ 1)
  have hM : ∀ m ∈ sc.orders, m ≤ 4 * k := by
    intro m hm
    rcases hV.2.1 with h | h <;> rw [h, hsk] at hm <;> simp at hm <;> omega
  obtain ⟨-, -, -, -, -, -, -, hAanti, -, hAmin1, hAmin, -, -⟩ := hV
  set Ab : ℝ := sc.A 0 ^ (2 + dExp) with hAb
  have hdE : 0 ≤ 2 + dExp := by unfold dExp; norm_num
  have hA0 : 1 ≤ sc.A 0 := hAmin1.trans (hAmin 0)
  have hAb1 : 1 ≤ Ab := Real.one_le_rpow hA0 hdE
  set Vs : ℝ := (2 * Cpoly * (1 + 5 * k) ^ 2 + 2) ^ 2 with hVs
  have hVs0 : 0 < Vs := by positivity
  set cvol : ℝ := min (min (γ₀ / Ab ^ 2) (1 / ((D + 3) * (lamOp * Ab) ^ 2))) (1 / Vs) with hcvol
  have hcvol0 : 0 < cvol := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨cvol, hcvol0, max AFs 0, fun AF hAF => ?_⟩
  obtain ⟨N0c, hN0c⟩ := himp AF (D + 1) ((le_max_right _ _).trans hAF) (by linarith)
  obtain ⟨N0s, hN0s⟩ := hsc AF ((le_max_left _ _).trans hAF)
  refine ⟨max N0c N0s, ?_⟩
  intro l _ n Ωs _ P _ r Ng G τ ℰ A hsz hE hgp hBOK hBase hpV ht0 hTn hAi hz0 hAmeas hstop halive
    hstart hnode hEit hext
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx1, htr, hx2⟩ := hsz
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hNg1 : 1 ≤ Ng := hV1.trans hlN
  have hlog0 : 0 ≤ Real.log ((l : ℝ) ^ 2) := Real.log_nonneg hV1
  have hp : pVol l = 1 + Real.log ((l : ℝ) ^ 2) := rfl
  have hp1 : 1 ≤ pVol l := by rw [hp]; linarith
  have hgq : r.gp.q = q₀ := by rw [hgp]
  have hgJ : r.gp.J = KJ := by rw [hgp]
  have hgA : r.gp.Ac = Ac := by rw [hgp]
  have hgV : r.gp.KV = KV := by rw [hgp]
  have hg4 : r.gp.K40 = KI := by rw [hgp]
  -- the size conditions of (7.25)
  have hmesh' : r.g.MeshCond Ng (2 * AF + 10) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))
  have htr' : truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ r.x :=
    (hi_truncCap_mono _ _ hNg1 (le_max_right (D + 2) (AF + 4))).trans htr
  have ht0' : 0 ≤ gridTime r.g r.k₀ := ht0
  have hspan : gridTime r.g n - gridTime r.g r.k₀ ≤ pVol l := by linarith
  have hszs : GridSizes l r.γ r.g Ng r.x N0s AF D :=
    ⟨hγ, hγ1, hγl, (le_max_right _ _).trans hN0, hlN, hmesh, hx1, htr, hx2⟩
  -- `γ ≤ c_vol/p`
  have hγp : r.γ * pVol l ≤ cvol := by
    have := (le_div_iff₀ hγ).1 hpV
    linarith
  have hγc : r.γ ≤ cvol := by nlinarith
  set s₀ := gridTime r.g r.k₀ with hs₀
  have hAs : 1 ≤ sc.A s₀ := hAmin1.trans (hAmin _)
  have hAsb : sc.A s₀ ^ (2 + dExp) ≤ Ab := Real.rpow_le_rpow (by linarith) (hAanti ht0') hdE
  have hAs1 : 1 ≤ sc.A s₀ ^ (2 + dExp) := Real.one_le_rpow hAs hdE
  have hγ₀' : r.γ * sc.A s₀ ^ (2 * (2 + dExp)) ≤ γ₀ := by
    have e : sc.A s₀ ^ (2 * (2 + dExp)) = (sc.A s₀ ^ (2 + dExp)) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_two]
    rw [e]
    have h1 : r.γ ≤ γ₀ / Ab ^ 2 := hγc.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : (sc.A s₀ ^ (2 + dExp)) ^ 2 ≤ Ab ^ 2 := pow_le_pow_left₀ (by linarith) hAsb 2
    exact (mul_le_mul_of_nonneg_left h2 hγ.le).trans h1
  -- (7.25) at `D + 1`
  have h := hN0c l r.E r.γ (pVol l) n Ωs P r.g Ng r.x r.k₀ r.z₀ r.H0
    (fun H' => respGuardSet' H' r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
      ((l : ℝ) ^ 2) 40 r.g) G τ ℰ A hγ hγ1 ((le_max_left _ _).trans hN0) hlN hmesh' hx1 htr' hx2
    hspan (by rw [← hp]; exact hspan) hAi hγ₀' hz0 hBOK.1 hBOK.2
    (fun ω kk => by
      rw [hgq, hgJ, hgA, hgV, hg4]
      exact highClosure_guard_sub (r.H0 ω) r.E r.γ hγ q₀ KJ Ac KV KI _ r.g kk)
    (fun kk => stopRun_guard_measurable r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
      ((l : ℝ) ^ 2) 40 r.g kk)
    hstop.1 hstop.2 hAmeas
    (fun ω hω => hstart ω hω)
    (fun ω hω j hj => by
      obtain ⟨h1, h2⟩ := halive ω j hj
      obtain ⟨h3, -, ⟨h4, h5⟩, -⟩ := hnode ω hω j hj
      refine ⟨h1, h2, h3, h4, fun S hS => (h5 S hS).1, ?_⟩
      have h2' := h2
      rw [Run.guard, hgV] at h2'
      exact hi_guard_mass _ _ _ _ _ _ _ _ _ _ _ _ hγ hC₀1 hKV h2')
    (fun ω hω => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hEit ω hω
      refine ⟨h1, h2, h3, h4, h5, ?_⟩
      have h2' := h2
      rw [Run.guard, hgV] at h2'
      exact hi_guard_mass _ _ _ _ _ _ _ _ _ _ _ _ hγ hC₀1 hKV h2')
    (fun ω hω j hj => (hnode ω hω j hj).2)
    hext
    (fun ω kf kk B ζ o _ hζ Z hZ =>
      hN0s l n Ωs r Ng D sc hszs hE hgq hBase hTn hM ω kf kk B ζ o hζ Z hZ)
  unfold CondFail
  rw [← Set.inter_assoc]
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact hi_tail Cpoly _ D r.γ (pVol l) lamOp _ Ab γ₀ k hCp hD hγ hl0 hAs1 hAsb hp hγp hγl hp1

/-! ### The side-2 run with `τ ≡ 1` -/

/-- (7.25) on the stopped run as in `highImprove_localTests`, with `c_vol`, `A_F⁰`, `N₀` chosen
after a cap `Ā` and before the schedule, which enters only through `Valid δ A_min`, `k`, `λ_op`,
`A(0) ≤ Ā` and the `D₁`-doubling of `A`. -/
theorem highImprove_localTests' (q₀ KJ K60 KV KI CB C₀ κm κp : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hKJ : 1 ≤ KJ) (hCB : 1 ≤ CB) (hKV : KV * C₀ ^ 2 ≤ CB) (hC₀ : 5 < C₀)
    (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ D60 : ℝ, 0 < D60 ∧ ∀ H : ℝ, 10 ^ 14 * (1 + KJ + (1 + D60 ^ 2) * K60) ≤ H →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ k : ℕ, 600 ≤ k →
      C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 + 1 < k / (204800 * 64 * B₀ ^ 2) →
    ∃ η₀ : ℕ → ℝ, (∀ m, 0 < η₀ m) ∧ ∀ δ lamOp : ℝ, 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ D1 : ℝ, 2 < D1 ∧ ∃ Amin₀ : ℝ, ∀ Cin : ℝ,
    ∃ Ai₀ : ℝ, ∀ Ac : ℝ, 1 ≤ Ac → ∀ aH D : ℝ, 0 < D → ∀ Abar : ℝ, 1 ≤ Abar →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin →
      sc.k = k → sc.lamOp = lamOp → Amin₀ ≤ Amin → sc.A 0 ≤ Abar →
      (∀ t t' : ℝ, t ≤ t' → t' - t ≤ D1 → sc.A t ≤ 2 * sc.A t') →
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (G : ℕ → Spatial.CellGrid l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (ℰ A : Set (GridSpace (Site l) n Ωs)),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp = ⟨q₀, KJ, Ac, KV, KI⟩ →
      r.BaseOK → (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → pVol l ≤ cvol / r.γ →
      0 ≤ r.t 0 → gridTime r.g n ≤ pVol l → Ai₀ ≤ sc.A (r.t 0) →
      Measurable[gridPast r.k₀] r.z₀ → MeasurableSet[gridPast r.k₀] A → r.IsStop τ →
      r.AliveBefore τ →
      (∀ ω ∈ A, (∀ m ∈ sc.orders,
          sc.dw m (r.t 0) ^ (4 * m) * (r.dat ω 0).J (2 * m) ≤ 10 ^ (-12 : ℤ)) ∧
        (G 0).Comparable κm κp (ellOf (r.dat ω 0)) ∧
        InitCells sc (r.dat ω 0) (r.t 0) (G 0) Cin) →
      (∀ ω ∈ A, ∀ j < τ ω, (r.dat ω j).J 60 ≤ K60 ∧
        (G j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        MatrixBounds sc (r.dat ω j) (r.t j) (G j) ∧ LocalTests sc (r.dat ω j) (r.t j) C₀ 1) →
      (∀ ω ∈ ℰ, (r.st ω (τ ω)).1 = true ∧ (r.st ω (τ ω)).2 ∈ r.guard ω (r.k₀ + τ ω) ∧
        (r.dat ω (τ ω)).J 60 ≤ K60 ∧
        (∀ m ∈ sc.orders,
          sc.dw m (r.t (τ ω)) ^ (4 * m) * (r.dat ω (τ ω)).J (2 * m) ≤ 4) ∧
        GlobalNorm (r.dat ω (τ ω)) (sc.A (r.t (τ ω)) ^ 2)) →
      (∀ ω ∈ ℰ, (∀ j < τ ω, EtaBound sc (r.dat ω j) (r.t j) η₀) ∧
        ∀ j ≤ τ ω, ∀ j' ≤ j, r.t j - r.t j' ≤ D1 → ∀ y,
          1 / 2 ≤ (r.dat ω j).y y / (r.dat ω j').y y ∧
            (r.dat ω j).y y / (r.dat ω j').y y ≤ 2) →
      CondFail l (gridMeasure P) A (ℰ ∩ {ω | ∃ t ≤ τ ω,
        ¬ LocalTests sc (r.dat ω t) (r.t t) C₀ (1 / 2)}) D := by
  obtain ⟨D60, hD60, himp⟩ := probe_improve'' q₀ KJ K60 KV KI CB C₀ κm κp hq hKJ hCB hC₀ hκ
  refine ⟨D60, hD60, fun H hH => ?_⟩
  obtain ⟨B₀, hB₀, himp⟩ := himp H hH
  refine ⟨B₀, hB₀, fun k hk hthr => ?_⟩
  obtain ⟨η₀, hη₀, himp⟩ := himp k hk hthr
  refine ⟨η₀, hη₀, fun δ lamOp hδ hl0 hl1 => ?_⟩
  obtain ⟨D1, hD1, Amin₀, γ₀, Cpoly, hγ₀, hCp, himp⟩ := himp δ lamOp hδ hl0 hl1
  refine ⟨D1, hD1, Amin₀, fun Cin => ?_⟩
  obtain ⟨Ai₀, himp⟩ := himp Cin
  refine ⟨Ai₀, fun Ac hAc aH D hD Abar hAbar => ?_⟩
  have himp := himp Ac hAc
  have hC₀1 : 1 ≤ C₀ := by linarith
  by_cases hH0 : 0 < H
  swap
  · -- `H ≤ 0` forces `K₆₀ < 0`, so the stop-node items fail and `ℰ` is empty
    have hK : K60 < 0 := by
      by_contra hK
      rw [not_lt] at hK
      have : 0 ≤ (1 + D60 ^ 2) * K60 := mul_nonneg (by positivity) hK
      have : 0 < (10 : ℝ) ^ 14 * (1 + KJ + (1 + D60 ^ 2) * K60) := by
        have : (0 : ℝ) < 1 + KJ + (1 + D60 ^ 2) * K60 := by linarith
        positivity
      exact hH0 (lt_of_lt_of_le this hH)
    refine ⟨1, one_pos, 0, fun AF _ => ⟨0, ?_⟩⟩
    intro sc Amin _ _ _ _ _ _ l _ n Ωs _ P _ r Ng G τ ℰ A hsz _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEit _
    have hE : ℰ = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hω
      have h1 := (hEit ω hω).2.2.1
      have h2 := hi_J_nonneg (r.dat ω (τ ω)) (hi_h_pos (r.H0 ω) r.E hsz.1 _) 60
      linarith
    unfold CondFail
    rw [hE, Set.empty_inter, Set.inter_empty, measure_empty]
    exact zero_le
  obtain ⟨AFs, hsc⟩ := highClosure_stepCaps q₀ hq aH H hH0 (4 * k) (max δ 1)
  set Ab : ℝ := Abar ^ (2 + dExp) with hAb
  have hdE : 0 ≤ 2 + dExp := by unfold dExp; norm_num
  have hAb1 : 1 ≤ Ab := Real.one_le_rpow hAbar hdE
  set Vs : ℝ := (2 * Cpoly * (1 + 5 * k) ^ 2 + 2) ^ 2 with hVs
  have hVs0 : 0 < Vs := by positivity
  set cvol : ℝ := min (min (γ₀ / Ab ^ 2) (1 / ((D + 3) * (lamOp * Ab) ^ 2))) (1 / Vs) with hcvol
  have hcvol0 : 0 < cvol := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨cvol, hcvol0, max AFs 0, fun AF hAF => ?_⟩
  obtain ⟨N0c, hN0c⟩ := himp AF (D + 1) ((le_max_right _ _).trans hAF) (by linarith)
  obtain ⟨N0s, hN0s⟩ := hsc AF ((le_max_left _ _).trans hAF)
  refine ⟨max N0c N0s, ?_⟩
  intro sc Amin hV hsk hsl hAm hcap hrat
  have hN0c := hN0c sc Amin hV hsk hsl hAm hrat
  have hM : ∀ m ∈ sc.orders, m ≤ 4 * k := by
    intro m hm
    rcases hV.2.1 with h | h <;> rw [h, hsk] at hm <;> simp at hm <;> omega
  obtain ⟨-, -, -, -, -, -, -, hAanti, -, hAmin1, hAmin, -, -⟩ := hV
  intro l _ n Ωs _ P _ r Ng G τ ℰ A hsz hE hgp hBOK hBase hpV ht0 hTn hAi hz0 hAmeas hstop halive
    hstart hnode hEit hext
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx1, htr, hx2⟩ := hsz
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hNg1 : 1 ≤ Ng := hV1.trans hlN
  have hlog0 : 0 ≤ Real.log ((l : ℝ) ^ 2) := Real.log_nonneg hV1
  have hp : pVol l = 1 + Real.log ((l : ℝ) ^ 2) := rfl
  have hp1 : 1 ≤ pVol l := by rw [hp]; linarith
  have hgq : r.gp.q = q₀ := by rw [hgp]
  have hgJ : r.gp.J = KJ := by rw [hgp]
  have hgA : r.gp.Ac = Ac := by rw [hgp]
  have hgV : r.gp.KV = KV := by rw [hgp]
  have hg4 : r.gp.K40 = KI := by rw [hgp]
  -- the size conditions of (7.25)
  have hmesh' : r.g.MeshCond Ng (2 * AF + 10) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))
  have htr' : truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ r.x :=
    (hi_truncCap_mono _ _ hNg1 (le_max_right (D + 2) (AF + 4))).trans htr
  have ht0' : 0 ≤ gridTime r.g r.k₀ := ht0
  have hspan : gridTime r.g n - gridTime r.g r.k₀ ≤ pVol l := by linarith
  have hszs : GridSizes l r.γ r.g Ng r.x N0s AF D :=
    ⟨hγ, hγ1, hγl, (le_max_right _ _).trans hN0, hlN, hmesh, hx1, htr, hx2⟩
  -- `γ ≤ c_vol/p`
  have hγp : r.γ * pVol l ≤ cvol := by
    have := (le_div_iff₀ hγ).1 hpV
    linarith
  have hγc : r.γ ≤ cvol := by nlinarith
  set s₀ := gridTime r.g r.k₀ with hs₀
  have hAs : 1 ≤ sc.A s₀ := hAmin1.trans (hAmin _)
  have hAsb : sc.A s₀ ^ (2 + dExp) ≤ Ab :=
    Real.rpow_le_rpow (by linarith) ((hAanti ht0').trans hcap) hdE
  have hAs1 : 1 ≤ sc.A s₀ ^ (2 + dExp) := Real.one_le_rpow hAs hdE
  have hγ₀' : r.γ * sc.A s₀ ^ (2 * (2 + dExp)) ≤ γ₀ := by
    have e : sc.A s₀ ^ (2 * (2 + dExp)) = (sc.A s₀ ^ (2 + dExp)) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_two]
    rw [e]
    have h1 : r.γ ≤ γ₀ / Ab ^ 2 := hγc.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : (sc.A s₀ ^ (2 + dExp)) ^ 2 ≤ Ab ^ 2 := pow_le_pow_left₀ (by linarith) hAsb 2
    exact (mul_le_mul_of_nonneg_left h2 hγ.le).trans h1
  -- (7.25) at `D + 1`
  have h := hN0c l r.E r.γ (pVol l) n Ωs P r.g Ng r.x r.k₀ r.z₀ r.H0
    (fun H' => respGuardSet' H' r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
      ((l : ℝ) ^ 2) 40 r.g) G τ ℰ A hγ hγ1 ((le_max_left _ _).trans hN0) hlN hmesh' hx1 htr' hx2
    hspan (by rw [← hp]; exact hspan) hAi hγ₀' hz0 hBOK.1 hBOK.2
    (fun ω kk => by
      rw [hgq, hgJ, hgA, hgV, hg4]
      exact highClosure_guard_sub (r.H0 ω) r.E r.γ hγ q₀ KJ Ac KV KI _ r.g kk)
    (fun kk => stopRun_guard_measurable r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
      ((l : ℝ) ^ 2) 40 r.g kk)
    hstop.1 hstop.2 hAmeas
    (fun ω hω => hstart ω hω)
    (fun ω hω j hj => by
      obtain ⟨h1, h2⟩ := halive ω j hj
      obtain ⟨h3, -, ⟨h4, h5⟩, -⟩ := hnode ω hω j hj
      refine ⟨h1, h2, h3, h4, fun S hS => (h5 S hS).1, ?_⟩
      have h2' := h2
      rw [Run.guard, hgV] at h2'
      exact hi_guard_mass _ _ _ _ _ _ _ _ _ _ _ _ hγ hC₀1 hKV h2')
    (fun ω hω => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hEit ω hω
      refine ⟨h1, h2, h3, h4, h5, ?_⟩
      have h2' := h2
      rw [Run.guard, hgV] at h2'
      exact hi_guard_mass _ _ _ _ _ _ _ _ _ _ _ _ hγ hC₀1 hKV h2')
    (fun ω hω j hj => (hnode ω hω j hj).2)
    hext
    (fun ω kf kk B ζ o _ hζ Z hZ =>
      hN0s l n Ωs r Ng D sc hszs hE hgq hBase hTn hM ω kf kk B ζ o hζ Z hZ)
  unfold CondFail
  rw [← Set.inter_assoc]
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact hi_tail Cpoly _ D r.γ (pVol l) lamOp _ Ab γ₀ k hCp hD hγ hl0 hAs1 hAsb hp hγp hγl hp1

end Anderson2D.Flow
