module

public import AndersonEdge.Lower.ForestLaw

/-!
# The bounds for the incoming components and the deterministic family (§31.3)

(31.10) [eq:R10] and the number of deterministic sets that satisfy its first bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Forest

noncomputable section

namespace AndersonEdge.Lower

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]

/-- The conclusion (31.10) [eq:R10] for one set at the level `r`: `𝒟(S) ≤ ΓT/4`, `B(S) + F_r(S) ≤
C_AT` with `C_A = Γ/min(a, b)`, and `|S| ≤ C_AT/H_act`. -/
structure ForestBounds (Λ : LevelData) (ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ)
    (B : TileIndex n₁ n₂ → ℝ) (r : ℕ) (S : Finset (TileIndex n₁ n₂)) (a b h Γ T : ℝ) : Prop where
  /-- The tree cost. -/
  tree : treeCost S ≤ Γ * T / 4
  /-- The charge and the failures. -/
  total : (∑ x ∈ S, B x) + failSum Λ ds B r S ≤ Γ / min a b * T
  /-- The number of tiles. -/
  size : (S.card : ℝ) ≤ Γ / min a b * T / h

/-- `F_r(S) ≥ 0`, since `2 ≤ T_n` at every level up to the last one. -/
private theorem family_failSum_nonneg {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last)
    {α : Type*} [Fintype α] (ds : α → α → ℝ) (B : α → ℝ) (r : ℕ) (S : Finset α) :
    0 ≤ failSum Λ ds B r S := by
  have htime : ∀ n, 1 ≤ n → n ≤ last → 2 ≤ Λ.time n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => hΛ.two_le
    | succ n hn ih =>
      intro hnl
      have h1 := ih (by omega)
      have h2 := hΛ.step n hn (by omega)
      linarith
  unfold failSum
  refine Finset.sum_nonneg fun n hn => mul_nonneg (Nat.cast_nonneg _) ?_
  rw [Finset.mem_Ico, lt_min_iff] at hn
  have h1 := htime n hn.1 (by have := hΛ.ord_le; omega)
  unfold LevelData.cost
  exact div_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))

/-- (31.10) [eq:R10] at one realization, from `A_r(S) ≤ ΓT`. -/
theorem forestBounds_of_le {Λ : LevelData} {last : ℕ} {a b h : ℝ} (hΛ : ForestRows Λ last a b h)
    (ha : 0 < a) (hb : 0 < b) {ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ}
    (hds : ∀ x y, ds x y = ds y x) (hidx : ∀ x y, (indexDist x y : ℝ) ≤ 3 + ds x y)
    {B : TileIndex n₁ n₂ → ℝ} (hB : ∀ x, 0 ≤ B x) (hfloor : ∀ x, 0 < B x → h ≤ B x)
    (fail : ℕ → Finset (TileIndex n₁ n₂) → Prop) {r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ last)
    {S : Finset (TileIndex n₁ n₂)} (hS : Incoming Λ ds B fail r S) {Γ T : ℝ}
    (hA : a * (∑ x ∈ S, B x) + b * failSum Λ ds B r S ≤ Γ * T) :
    ForestBounds Λ ds B r S a b h Γ T := by
  have h4 := treeCost_quarter hΛ hds hidx hB hfloor fail hr hrl hS
  have hpos := (incoming_parts hΛ.steps ds B fail hr hrl hS).2.1
  have hF := family_failSum_nonneg hΛ.steps ds B r S
  have hsum : 0 ≤ ∑ x ∈ S, B x := Finset.sum_nonneg fun x _ => hB x
  have htot : (∑ x ∈ S, B x) + failSum Λ ds B r S ≤ Γ / min a b * T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (lt_min ha hb)]
    have h1 := mul_le_mul_of_nonneg_right (min_le_left a b) hsum
    have h2 := mul_le_mul_of_nonneg_right (min_le_right a b) hF
    linarith
  refine ⟨by linarith, htot, ?_⟩
  rw [le_div_iff₀ hΛ.floor_pos]
  have hcard : (S.card : ℝ) * h ≤ ∑ x ∈ S, B x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => hfloor x (hpos x hx)
  linarith

/-- (31.10) [eq:R10] with its probability: outside an event of probability at most `e^{−(A+3)T}`
every incoming set at every level satisfies the bounds with `Γ = 4(A + 20)`. -/
theorem forestBounds_law {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Λ : LevelData} {last : ℕ} {a b h lam : ℝ} (hΛ : ForestRows Λ last a b h)
    {ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ} (hds : ∀ x y, ds x y = ds y x)
    (hidx : ∀ x y, (indexDist x y : ℝ) ≤ 3 + ds x y) {B : Ω → TileIndex n₁ n₂ → ℝ}
    {Fail : ℕ → Finset (TileIndex n₁ n₂) → Set Ω} {guard : ℕ → Set Ω} (ha : 0 < a) (hb : 0 < b)
    (hL : ForestLaw P ℱ Λ ds B Fail guard a b h lam) {A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (htiles : (n₁ : ℝ) * n₂ ≤ Real.exp (12 * T))
    (hlam : 2 * walkConst ^ 2 * Real.exp (-(lam / 4)) ≤ 1)
    (hlast : 2 * last * Real.exp (-(lam / 4)) ≤ 1) :
    P {ω | ∃ r S, 1 ≤ r ∧ r ≤ last ∧ ω ∈ incomingSet Λ ds B Fail guard r S ∧
        ¬ ForestBounds Λ ds (B ω) r S a b h (4 * (A + 20)) T} ≤
      ENNReal.ofReal (Real.exp (-((A + 3) * T))) := by
  refine (measure_mono ?_).trans
    (incoming_union hΛ hds hidx ha.le hb.le hL hA hT htiles hlam hlast)
  rintro ω ⟨r, S, hr, hrl, hinc, hnot⟩
  have hS : S.Nonempty := by
    obtain ⟨⟨x, hx⟩⟩ := (incoming_parts hΛ.steps ds (B ω) _ hr hrl hinc.1).1.nonempty
    exact ⟨x, hx⟩
  refine Set.mem_iUnion₂.2 ⟨r, Finset.mem_Icc.2 ⟨hr, hrl⟩,
    Set.mem_iUnion₂.2 ⟨S, hS, hinc, ?_⟩⟩
  rw [Set.mem_ofPred_eq]
  by_contra hle
  exact hnot (forestBounds_of_le hΛ ha hb hds hidx (hL.charge_nonneg ω) (hL.charge_floor ω) _
    hr hrl hinc.1 (not_lt.1 hle))

/-- The deterministic family after (31.10) [eq:R10]: the nonempty sets with `𝒟(S) ≤ ΓT/4` number at
most `e^{C_FT}`, and `C_F` depends on `Γ` only. -/
theorem family_card (Γ : ℝ) (hΓ : 0 ≤ Γ) : ∃ CF : ℝ, 0 ≤ CF ∧
    ∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (T : ℝ), 1 ≤ T → (m₁ : ℝ) * m₂ ≤ Real.exp (12 * T) →
      ({S : Finset (TileIndex m₁ m₂) | S.Nonempty ∧ treeCost S ≤ Γ * T / 4}.ncard : ℝ) ≤
        Real.exp (CF * T) := by
  obtain ⟨C, hC⟩ := exists_ncard_treeCost_le (Γ / 52) (by positivity)
  refine ⟨13 * max C 0, by positivity, fun m₁ m₂ _ _ T hT htiles => ?_⟩
  have h1 : (0 : ℝ) < m₁ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m₁))
  have h2 : (0 : ℝ) < m₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m₂))
  have hlog : Real.log ((m₁ : ℝ) * m₂) ≤ 12 * T :=
    (Real.log_le_iff_le_exp (mul_pos h1 h2)).2 htiles
  have h := hC m₁ m₂ (13 * T) (by linarith)
  rw [show Γ / 52 * (13 * T) = Γ * T / 4 by ring] at h
  refine h.trans (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_right (le_max_left C 0) (show 0 ≤ 13 * T by linarith)
  linarith

end AndersonEdge.Lower
