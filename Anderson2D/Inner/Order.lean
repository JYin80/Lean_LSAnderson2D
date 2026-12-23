module

public import Anderson2D.Flow.StopRun
public import Anderson2D.Forest.Traversal

/-!
# The order of the constants

The constants of §33 and the order in which they are chosen, §33.7.
-/

@[expose] public section

open Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Forest

noncomputable section

namespace Anderson2D.Inner

/-- The constants: guard, low warm and terminal constants, and `C_F` of the tree cutoff `83p`. -/
structure LowPar where
  /-- The parameters of the guard. -/
  gp : GuardPar
  /-- The exponent of the hopping range. -/
  aH : ℝ
  /-- The lower constant of the cell masses. -/
  κm : ℝ
  /-- The upper constant of the cell masses. -/
  κp : ℝ
  /-- The rate of the spatial weights. -/
  ρ₀ : ℝ
  /-- The gap at the entrance. -/
  qg : ℝ
  /-- The ceiling of `J₀`, `J₆₀` at the entrance and after the last restoration. -/
  Cent : ℝ
  /-- The constant of the masses. -/
  Cm : ℝ
  /-- The lower size of the cells. -/
  b : ℝ
  /-- The upper size of the cells. -/
  B : ℝ
  /-- The lower constant of `Y ≍ Λ`. -/
  cq : ℝ
  /-- The upper constant of `Y ≍ Λ`. -/
  Cq : ℝ
  /-- The exponential rate of (33.3) [low:I:3]. -/
  a₁ : ℝ
  /-- The polynomial degree `D_2` of supports and buffers. -/
  D₂ : ℝ
  /-- The constant of the tree cutoff. -/
  CF : ℝ
  /-- The terminal ceiling of `J₀, J₆₀, J₁₂₀` on every leg. -/
  Kt : ℝ
  /-- The envelope constant of a leg, read by the source bounds. -/
  CX : ℝ
  /-- The ceiling of the source bounds `S_j`, `j ≤ 30`, at the last time. -/
  Sl : ℝ

/-- Ranges of the constants, and the candidate count at `C_tr = 83`. -/
def LowPar.OK (lo : LowPar) : Prop :=
  lo.gp.q = 1 / 8 ∧ 1 ≤ lo.gp.J ∧ 1 ≤ lo.gp.Ac ∧ 0 < lo.κm ∧ lo.κm ≤ 1 / 4 ∧ 4 ≤ lo.κp ∧
    0 < lo.ρ₀ ∧ lo.ρ₀ ≤ 1 / 16 ∧ 0 ≤ lo.qg ∧ lo.qg ≤ 1 / 8 ∧ 0 ≤ lo.Cent ∧ 0 < lo.b ∧
    16 * lo.b ≤ lo.B ∧ 0 < lo.cq ∧ lo.cq ≤ lo.Cq ∧ 1 ≤ lo.Cq ∧ 1 ≤ lo.cq * lo.Cq ∧
    0 < lo.a₁ ∧ 10 ≤ lo.D₂ ∧ 0 ≤ lo.CF ∧
    1 ≤ lo.Kt ∧ 1 ≤ lo.CX ∧ 1 ≤ lo.Sl ∧ 2 * lo.Kt ≤ lo.Cent ∧
    ∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (p : ℝ), 1 + Real.log ((m₁ : ℝ) * m₂) ≤ p → 0 ≤ p →
      (({S : Finset (TileIndex m₁ m₂) | S.Nonempty ∧ treeCost S ≤ 83 * p}.ncard : ℕ) : ℝ) ≤
        Real.exp (lo.CF * p)

/-- The power of the run estimates: `D_0 + C_F + 3`, `D_0 = 88`. -/
def LowPar.pow (lo : LowPar) : ℝ := 88 + lo.CF + 3

/-- The low data with the terminal ceiling `kt`, the envelope constant `cx`, the source ceiling
`sl` through order 30 and the ceiling `c` of (23.4) [re:data]. -/
def LowPar.low (lo : LowPar) (kt cx sl c : ℝ) : LowPar :=
  { lo with Kt := kt, CX := cx, Sl := sl, Cent := c }

/-- The ranges hold for the new ceilings. -/
theorem LowPar.OK.low {lo : LowPar} (h : lo.OK) {kt cx sl c : ℝ} (h1 : 1 ≤ kt) (h2 : 1 ≤ cx)
    (h3 : 1 ≤ sl) (h4 : 2 * kt ≤ c) : (lo.low kt cx sl c).OK := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    -, -, -, -, a25⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, by change 0 ≤ c; linarith, a12, a13, a14, a15,
    a16, a17, a18, a19, a20, h1, h2, h3, h4, a25⟩

/-- Source ceilings with the low value `sl` through order 30 and `hs` above. -/
def srcOf (sl hs : ℝ) (j : ℕ) : ℝ := if j ≤ 30 then sl else hs

/-- The ceilings increase with the order. -/
theorem srcOf_mono {sl hs : ℝ} (h : sl ≤ hs) : Monotone (srcOf sl hs) := by
  intro i j hij
  unfold srcOf
  split_ifs <;> first | exact le_rfl | exact h | omega

/-- The ceilings are at least one. -/
theorem srcOf_one {sl hs : ℝ} (h1 : 1 ≤ sl) (h : sl ≤ hs) (j : ℕ) : 1 ≤ srcOf sl hs j := by
  unfold srcOf
  split_ifs <;> linarith

/-- The constants. -/
structure CenPar where
  /-- The order of the run. -/
  k : ℕ
  /-- Ceiling of the source bounds and moments. -/
  H₁ : ℝ
  /-- The exponent of the inverse tests. -/
  τ : ℝ
  /-- The rate of the entries at a return. -/
  α : ℝ
  /-- Ceiling of the operator, weight and envelope constants. -/
  H₂ : ℝ
  /-- Ceiling of the source bounds of order above 30 at the last time. -/
  Hs : ℝ
  /-- The first level time in units of `Λ`. -/
  C₁ : ℝ
  /-- The power of (33.3) [low:I:3]. -/
  D₁ : ℝ
  /-- The ratio `R_*` of consecutive level times. -/
  Rs : ℝ
  /-- The coefficient of `b'` in (33.8). -/
  c₂ : ℝ
  /-- The coefficient of `τ_*` in (33.8). -/
  c₃ : ℝ
  /-- Ceiling after the last restoration and of (33.7) [low:I:5]. -/
  H₃ : ℝ
  /-- The volume coefficient. -/
  cv : ℝ
  /-- The exponent of the mesh. -/
  AF : ℝ
  /-- The threshold of the grid size. -/
  N0 : ℝ

/-- The order of §33: after the low data, each constant is chosen beyond a threshold that depends
on the earlier ones; the accuracy `e` comes after the constants of the run, then the volume
coefficient, the grid and `M`. -/
def InOrder (Q : CenPar → ℝ → ℝ → Prop) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ᶠ H₁ : ℝ in atTop, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ α : ℝ in 𝓝[>] 0,
  ∀ᶠ H₂ : ℝ in atTop, ∀ᶠ Hs : ℝ in atTop, ∀ᶠ C₁ : ℝ in atTop, ∀ᶠ D₁ : ℝ in atTop,
  ∀ᶠ Rs : ℝ in atTop,
  ∀ᶠ c₂ : ℝ in 𝓝[>] 0, ∀ᶠ c₃ : ℝ in 𝓝[>] 0, ∀ᶠ H₃ : ℝ in atTop, ∀ e : ℝ, 0 < e →
  ∀ᶠ cv : ℝ in 𝓝[>] 0, ∀ᶠ AF : ℝ in atTop, ∀ᶠ N0 : ℝ in atTop, ∀ᶠ M : ℝ in atTop,
    Q ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ e M

/-- Finitely many statements in the order hold together. -/
theorem InOrder.and {Q Q' : CenPar → ℝ → ℝ → Prop} (h : InOrder Q) (h' : InOrder Q') :
    InOrder fun pr e M => Q pr e M ∧ Q' pr e M := by
  unfold InOrder at *
  filter_upwards [h, h'] with k h h'
  filter_upwards [h, h'] with H₁ h h'
  filter_upwards [h, h'] with τ h h'
  filter_upwards [h, h'] with α h h'
  filter_upwards [h, h'] with H₂ h h'
  filter_upwards [h, h'] with Hs h h'
  filter_upwards [h, h'] with C₁ h h'
  filter_upwards [h, h'] with D₁ h h'
  filter_upwards [h, h'] with Rs h h'
  filter_upwards [h, h'] with c₂ h h'
  filter_upwards [h, h'] with c₃ h h'
  filter_upwards [h, h'] with H₃ h h' e he
  filter_upwards [h e he, h' e he] with cv h h'
  filter_upwards [h, h'] with AF h h'
  filter_upwards [h, h'] with N0 h h'
  filter_upwards [h, h'] with M h h'
  exact ⟨h, h'⟩

/-- A weaker statement holds in the order. -/
theorem InOrder.mono {Q Q' : CenPar → ℝ → ℝ → Prop} (h : InOrder Q)
    (hQ : ∀ pr e M, Q pr e M → Q' pr e M) : InOrder Q' := by
  unfold InOrder at *
  filter_upwards [h] with k h
  filter_upwards [h] with H₁ h
  filter_upwards [h] with τ h
  filter_upwards [h] with α h
  filter_upwards [h] with H₂ h
  filter_upwards [h] with Hs h
  filter_upwards [h] with C₁ h
  filter_upwards [h] with D₁ h
  filter_upwards [h] with Rs h
  filter_upwards [h] with c₂ h
  filter_upwards [h] with c₃ h
  filter_upwards [h] with H₃ h e he
  filter_upwards [h e he] with cv h
  filter_upwards [h] with AF h
  filter_upwards [h] with N0 h
  filter_upwards [h] with M h
  exact hQ _ _ _ h

/-- One choice of low data, with `C_F` from the count of the sets of tree cost at most `83p`. -/
private theorem order_point_ok : ∃ CF : ℝ, LowPar.OK
    { gp := ⟨1 / 8, 1, 1, 1, 1⟩, aH := 1, κm := 1 / 4, κp := 4, ρ₀ := 1 / 16, qg := 1 / 8,
      Cent := 4, Cm := 1, b := 1, B := 32, cq := 1 / 2, Cq := 2, a₁ := 1, D₂ := 10, CF := CF,
      Kt := 2, CX := 1, Sl := 2 } := by
  obtain ⟨C, hC⟩ := exists_ncard_treeCost_le 83 (by norm_num)
  refine ⟨max C 0, rfl, le_rfl, le_rfl, by norm_num, le_rfl, le_rfl, by norm_num, le_rfl,
    by norm_num, le_rfl, by norm_num, one_pos, by norm_num, by norm_num, by norm_num, one_le_two,
    by norm_num, one_pos, le_rfl, le_max_right _ _, one_le_two, le_rfl, one_le_two, by norm_num,
    fun m₁ m₂ _ _ p hp hp0 => (hC m₁ m₂ p hp).trans ?_⟩
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hp0)

/-- First part: the low constants exist before the order and `C_F` is the constant of the tree
cutoff. -/
theorem inner_low : ∃ lo : LowPar, lo.OK := by
  obtain ⟨CF, h⟩ := order_point_ok
  exact ⟨_, h⟩

/-- Second part: the inequalities among the constants. -/
theorem inner_order (lo : LowPar) (_hlo : lo.OK) : InOrder fun pr _ M =>
    600 ≤ pr.k ∧ 1 ≤ pr.H₁ ∧ 0 < pr.τ ∧ pr.τ ≤ min (1 / 40000) (1 / (1000 * ((pr.k : ℝ) + 15))) ∧
    0 < pr.α ∧ pr.α ≤ pr.τ / 10 ^ 5 ∧ 1 ≤ pr.H₂ ∧ lo.Sl ≤ pr.Hs ∧ 25000 < 30 * pr.C₁ ∧
    (∀ i : ℝ, 0 ≤ i → i ≤ 61 * Real.log M → 1 ≤ Real.log M →
      35 * (1 + i) < pr.α * (pr.C₁ * Real.log M) / 2 ∧ i < pr.τ * (pr.C₁ * Real.log M) / 2) ∧
    0 < pr.D₁ ∧ 141 / pr.α ≤ pr.Rs ∧ 2 / pr.τ < pr.Rs ∧ 0 < pr.c₂ ∧ 0 < pr.c₃ ∧
    pr.c₃ ≤ pr.c₂ / 200 ∧ 1 ≤ pr.H₃ ∧ 0 < pr.cv ∧ 1 ≤ Real.log M := by
  unfold InOrder
  filter_upwards [eventually_ge_atTop 600] with k hk
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₁ hH₁
  have hτ0 : (0 : ℝ) < min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15))) :=
    lt_min (by norm_num) (by positivity)
  filter_upwards [Ioc_mem_nhdsGT hτ0] with τ ⟨hτpos, hτle⟩
  have hα0 : (0 : ℝ) < τ / 10 ^ 5 := div_pos hτpos (by positivity)
  filter_upwards [Ioc_mem_nhdsGT hα0] with α ⟨hαpos, hαle⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ hH₂
  filter_upwards [eventually_ge_atTop lo.Sl] with Hs hHs
  filter_upwards [eventually_gt_atTop (2500 / 3 : ℝ), eventually_gt_atTop (4340 / α),
    eventually_gt_atTop (122 / τ)] with C₁ hC hCα hCτ
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D₁ hD₁
  filter_upwards [eventually_ge_atTop (141 / α)] with Rs hRs
  filter_upwards [self_mem_nhdsWithin] with c₂ (hc₂ : 0 < c₂)
  filter_upwards [Ioc_mem_nhdsGT (div_pos hc₂ (by norm_num : (0 : ℝ) < 200))] with c₃ hc₃
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₃ hH₃ e _
  filter_upwards [self_mem_nhdsWithin] with cv (hcv : 0 < cv)
  refine Eventually.of_forall fun AF => Eventually.of_forall fun N0 => ?_
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with M hM
  -- `2 / τ < 141 / α`, since `α ≤ τ / 10 ^ 5`
  have h2τ : 2 / τ < 141 / α := by
    rw [div_lt_div_iff₀ hτpos hαpos]
    linarith
  refine ⟨hk, hH₁, hτpos, hτle, hαpos, hαle, hH₂, hHs, by linarith, fun i _ hi hΛ => ?_, hD₁,
    hRs, h2τ.trans_le hRs, hc₂, hc₃.1, hc₃.2, hH₃, hcv, hM⟩
  have hα' : 4340 < C₁ * α := (div_lt_iff₀ hαpos).1 hCα
  have hτ' : 122 < C₁ * τ := (div_lt_iff₀ hτpos).1 hCτ
  have hΛ0 : 0 < Real.log M := lt_of_lt_of_le one_pos hΛ
  have h1 := mul_lt_mul_of_pos_right hα' hΛ0
  have h2 := mul_lt_mul_of_pos_right hτ' hΛ0
  constructor <;> linarith

end Anderson2D.Inner
