module

public import AndersonEdge.Layers.Success
public import AndersonEdge.Readings.Square

/-!
# The layers of a square

The radii, the thresholds and the damping of §50.1 [sub:propagation-1] for a square, the probability
(50.1) [eq:P70] in exponential form, and the compression at a successful exterior.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge.Layers

open Readings Pins

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

open Classical in
/-- The width of a layer: `r^{-1}` in the fine regime, two lattice steps in the literal one. -/
def layerStep (r : ℝ) (p : Patch N κ) : ℝ := if p.IsLiteral then 2 * p.h else r⁻¹

open Classical in
/-- The threshold `B_*`: `exp (r^{0.16})` in the fine regime, `exp (r^{0.6})` in the literal one. -/
def layerB (r : ℝ) (p : Patch N κ) : ℝ :=
  if p.IsLiteral then Real.exp (r ^ (0.6 : ℝ)) else Real.exp (r ^ (0.16 : ℝ))

/-- The common damping `a₁ = w n^{-8}`, `w = r^{-W}`, `n = r^{Cn}`. -/
def layerA (r W Cn : ℝ) : ℝ := r ^ (-W) * r ^ (-(8 * Cn))

/-- The success set of the radius `R` for the pencil `A` with the readings of all cells. -/
def GoodExt (r W Cn : ℝ) (p : Patch N κ) (A : Matrix (Site N) (Site N) ℂ) (a b : κ → ℝ) (R : ℝ) :
    Set (κ → ℝ) :=
  SuccessExt A (p.colsOf Finset.univ) (layerA r W Cn) (layerB r p) a b (p.cellsIn R)
    (p.cellsIn (R + layerStep r p))

omit [DecidableEq κ] in
/-- A larger radius has more cells inside. -/
private theorem array_cells_mono (p : Patch N κ) : Monotone p.cellsIn := fun R S h l hl => by
  simp only [Patch.cellsIn, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact fun x hx => (hl x hx).trans h

omit [NeZero N] [Fintype κ] [DecidableEq κ] in
/-- The threshold is at least one. -/
private theorem array_one_le_B {r : ℝ} (hr : 0 ≤ r) (p : Patch N κ) : 1 ≤ layerB r p := by
  unfold layerB
  split_ifs <;> exact Real.one_le_exp (Real.rpow_nonneg hr _)

/-- The product of all undamping factors is bounded: `(1 + C √(a₁/w))^{2n} ≤ 2`, `n ≤ r^{Cn}`. -/
theorem layer_factor : ∀ C Cn : ℝ, 0 < C → 1 ≤ Cn → ∃ r₀ : ℝ, ∀ (r W : ℝ) (n : ℕ), r₀ ≤ r →
    (n : ℝ) ≤ r ^ Cn → (1 + C * Real.sqrt (layerA r W Cn / r ^ (-W))) ^ (2 * n) ≤ 2 := by
  intro C Cn hC hCn
  refine ⟨max 1 (2 * C / Real.log 2), fun r W n hr hn => ?_⟩
  have hr1 : (1 : ℝ) ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrC : 2 * C ≤ r * Real.log 2 := (div_le_iff₀ hlog).1 ((le_max_right _ _).trans hr)
  have hsqrt : Real.sqrt (layerA r W Cn / r ^ (-W)) = r ^ (-(4 * Cn)) := by
    rw [layerA, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hr0 _).ne',
      show -(8 * Cn) = -(4 * Cn) + -(4 * Cn) by ring, Real.rpow_add hr0,
      Real.sqrt_mul_self (Real.rpow_nonneg hr0.le _)]
  rw [hsqrt]
  have hx0 : 0 ≤ C * r ^ (-(4 * Cn)) := mul_nonneg hC.le (Real.rpow_nonneg hr0.le _)
  have hsmall : (n : ℝ) * r ^ (-(4 * Cn)) ≤ r⁻¹ := by
    calc (n : ℝ) * r ^ (-(4 * Cn)) ≤ r ^ Cn * r ^ (-(4 * Cn)) :=
          mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hr0.le _)
      _ = r ^ (Cn + -(4 * Cn)) := (Real.rpow_add hr0 _ _).symm
      _ ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
      _ = r⁻¹ := Real.rpow_neg_one r
  have hexp : ((2 * n : ℕ) : ℝ) * (C * r ^ (-(4 * Cn))) ≤ Real.log 2 := by
    calc ((2 * n : ℕ) : ℝ) * (C * r ^ (-(4 * Cn)))
        = 2 * C * ((n : ℝ) * r ^ (-(4 * Cn))) := by push_cast; ring
      _ ≤ 2 * C * r⁻¹ := mul_le_mul_of_nonneg_left hsmall (by linarith)
      _ ≤ Real.log 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hr0, mul_comm (Real.log 2)]
          exact hrC
  calc (1 + C * r ^ (-(4 * Cn))) ^ (2 * n)
      ≤ Real.exp (C * r ^ (-(4 * Cn))) ^ (2 * n) := by
        refine pow_le_pow_left₀ (by linarith) ?_ _
        linarith [Real.add_one_le_exp (C * r ^ (-(4 * Cn)))]
    _ = Real.exp (((2 * n : ℕ) : ℝ) * (C * r ^ (-(4 * Cn)))) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hexp
    _ = 2 := Real.exp_log two_pos

/-- The exponent row of the fine regime: `10 r^{3/2}` layers with threshold `exp (r^{0.16})`. -/
private theorem array_row_fine {r k D M : ℝ} (hr : 1 ≤ r) (hrD : (D + 1) ^ 2 ≤ r) (hD : 0 ≤ D)
    (hk : k ≤ r ^ (20 / 19 : ℝ)) (hM : 10 * (Real.sqrt r * r) ≤ M) :
    D * k + Real.log 2 ≤ r ^ (0.16 : ℝ) * M / 2 := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  have h1 : (1 : ℝ) ≤ r ^ (20 / 19 : ℝ) := Real.one_le_rpow hr (by norm_num)
  have h2 : D + 1 ≤ r ^ (1.66 - 20 / 19 : ℝ) := by
    calc D + 1 ≤ Real.sqrt r := Real.le_sqrt_of_sq_le hrD
      _ = r ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow r
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have h3 : r ^ (0.16 : ℝ) * (Real.sqrt r * r) =
      r ^ (20 / 19 : ℝ) * r ^ (1.66 - 20 / 19 : ℝ) := by
    have e : r ^ (0.16 : ℝ) * (r ^ (1 / 2 : ℝ) * r ^ (1 : ℝ)) = r ^ (1.66 : ℝ) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
      norm_num
    rw [Real.rpow_one] at e
    rw [Real.sqrt_eq_rpow, e, ← Real.rpow_add hr0]
    norm_num
  have h4 : r ^ (20 / 19 : ℝ) * (D + 1) ≤ r ^ (0.16 : ℝ) * (Real.sqrt r * r) := by
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (by linarith)
  have h5 : r ^ (0.16 : ℝ) * (10 * (Real.sqrt r * r)) ≤ r ^ (0.16 : ℝ) * M :=
    mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg hr0.le _)
  have h6 : D * k ≤ D * r ^ (20 / 19 : ℝ) := mul_le_mul_of_nonneg_left hk hD
  have h7 : 0 ≤ r ^ (20 / 19 : ℝ) * (D + 1) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- The exponent row of the literal regime: `5 √r` layers with threshold `exp (r^{0.6})`. -/
private theorem array_row_literal {r k C D M : ℝ} (hr : 1 ≤ r) (hrD : (D * C + 1) ^ 10 ≤ r)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hk : k ≤ C * r) (hM : 5 * Real.sqrt r ≤ M) :
    D * k + Real.log 2 ≤ r ^ (0.6 : ℝ) * M / 2 := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hDC : 0 ≤ D * C := mul_nonneg hD hC
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  have h1 : D * C + 1 ≤ r ^ (0.1 : ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg (by linarith) _) hrD
      (show (0 : ℝ) ≤ ((10 : ℕ) : ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by linarith) (by norm_num)] at h
    exact h.trans_eq (by norm_num)
  have h3 : r ^ (0.6 : ℝ) * Real.sqrt r = r * r ^ (0.1 : ℝ) := by
    have e : r ^ (0.6 : ℝ) * r ^ (1 / 2 : ℝ) = r ^ (1 : ℝ) * r ^ (0.1 : ℝ) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
      norm_num
    rwa [Real.rpow_one, ← Real.sqrt_eq_rpow] at e
  have h4 : r * (D * C + 1) ≤ r ^ (0.6 : ℝ) * Real.sqrt r := by
    rw [h3]
    exact mul_le_mul_of_nonneg_left h1 hr0.le
  have h5 : r ^ (0.6 : ℝ) * (5 * Real.sqrt r) ≤ r ^ (0.6 : ℝ) * M :=
    mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg hr0.le _)
  have h6 : D * k ≤ D * (C * r) := mul_le_mul_of_nonneg_left hk hD
  have h7 : 0 ≤ r * (D * C + 1) := mul_nonneg hr0.le (by linarith)
  linarith

/-- (50.1) [eq:P70]: the radii `60 √r + p · step`, `p < m`, below `70 √r` do not all fail, outside
probability `e^{-D' k}` for each fixed `D'`. -/
theorem array_failure : ∀ C Cg Cn W D' : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → ∃ r₀ : ℝ,
    ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ)
    (A : Matrix (Site N) (Site N) ℂ) (ε : ℝ) (a b : κ → ℝ), r₀ ≤ r → IsSquare C Cg Cn r k p →
    0 < ε → HasHeight ε A → PinBox (r ^ (-W)) a b →
    boxLaw a b {t | ∀ m : ℕ, 60 * Real.sqrt r + m * layerStep r p ≤ 70 * Real.sqrt r →
        t ∉ GoodExt r W Cn p A a b (60 * Real.sqrt r + m * layerStep r p)} ≤
      ENNReal.ofReal (Real.exp (-(D' * k))) := by
  intro C Cg Cn W D' hC _ hCn
  obtain ⟨r₁, H⟩ := layer_factor 3 Cn (by norm_num) hCn
  obtain ⟨D, hD⟩ : ∃ D, D = max D' 0 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ le_max_right _ _
  have hDD : D' ≤ D := hD ▸ le_max_left _ _
  refine ⟨max (max r₁ 2) (max ((D + 1) ^ 2) ((D * C + 1) ^ 10)), ?_⟩
  intro r k N _ κ _ _ p A ε a b hr hs hε hA hB
  simp only [max_le_iff] at hr
  obtain ⟨⟨hr1, hr2⟩, hrf, hrl⟩ := hr
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hh : 0 < p.h := hs.patch.mesh_pos
  have hstep : 0 < layerStep r p := by
    unfold layerStep
    split_ifs
    · linarith
    · exact inv_pos.2 hr0
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊10 * Real.sqrt r / layerStep r p⌋₊ + 1 := ⟨_, rfl⟩
  have hMlow : 10 * Real.sqrt r / layerStep r p ≤ M := by
    rw [hM, Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  have hMup : ∀ q < M, (q : ℝ) * layerStep r p ≤ 10 * Real.sqrt r := fun q hq => by
    have h1 : q ≤ ⌊10 * Real.sqrt r / layerStep r p⌋₊ := by omega
    have h2 : (q : ℝ) ≤ 10 * Real.sqrt r / layerStep r p :=
      (Nat.cast_le.2 h1).trans (Nat.floor_le (div_nonneg (by positivity) hstep.le))
    exact (le_div_iff₀ hstep).1 h2
  have hlay : Monotone fun q : ℕ => p.cellsIn (60 * Real.sqrt r + q * layerStep r p) :=
    fun q q' h => array_cells_mono p (by gcongr)
  have hBB : 1 ≤ layerB r p := array_one_le_B hr0.le p
  have ha : 0 ≤ layerA r W Cn :=
    mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hr0.le _)
  have hn : (1 + 3 * Real.sqrt (layerA r W Cn / r ^ (-W))) ^ Fintype.card κ ≤ 2 :=
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega)).trans
      (H r W (Fintype.card κ) hr1 hs.card)
  have hfail := layer_failure hε ha hA (p.colsOf Finset.univ) hB hn hBB hlay M
  refine le_trans (measure_mono ?_) (hfail.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro t ht q hq
    have h1 := ht q (by linarith [hMup q hq])
    have e : 60 * Real.sqrt r + ((q + 1 : ℕ) : ℝ) * layerStep r p =
        60 * Real.sqrt r + q * layerStep r p + layerStep r p := by
      push_cast
      ring
    simp only [e]
    exact h1
  -- the exponent
  have hk0 : 0 ≤ k := by linarith [hs.range.2.1]
  have key : D * k + Real.log 2 ≤ Real.log (layerB r p) * M / 2 := by
    by_cases hl : p.IsLiteral
    · have hB' : layerB r p = Real.exp (r ^ (0.6 : ℝ)) := by
        unfold layerB
        split_ifs
        rfl
      have hst : layerStep r p = 2 * p.h := by
        unfold layerStep
        split_ifs
        rfl
      have hh1 : p.h ≤ 1 := hs.patch.mesh_le.trans hs.patch.scale_le
      have hkC : k ≤ C * r := by
        rcases hs.regime with ⟨h1, h2⟩ | ⟨-, -, h3⟩
        · have h4 : r ^ (-21 : ℝ) < r ^ (-20 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
          rw [← h1, hl.scale] at h4
          exact absurd h2 (not_le.2 h4)
        · exact h3
      rw [hB', Real.log_exp]
      refine array_row_literal h1r hrl (by linarith) hD0 hkC (le_trans ?_ hMlow)
      rw [hst, le_div_iff₀ (by linarith)]
      have h5 : Real.sqrt r * p.h ≤ Real.sqrt r * 1 :=
        mul_le_mul_of_nonneg_left hh1 (Real.sqrt_nonneg _)
      linarith
    · have hB' : layerB r p = Real.exp (r ^ (0.16 : ℝ)) := by
        unfold layerB
        split_ifs
        rfl
      have hst : layerStep r p = r⁻¹ := by
        unfold layerStep
        split_ifs
        rfl
      rw [hB', Real.log_exp]
      refine array_row_fine h1r hrf hD0 hs.range.2.2 (le_trans ?_ hMlow)
      rw [hst, div_inv_eq_mul]
      exact (mul_assoc _ _ _).ge
  have hB0 : 0 < layerB r p := one_pos.trans_le hBB
  have hDk : D' * k ≤ D * k := mul_le_mul_of_nonneg_right hDD hk0
  rw [Real.rpow_def_of_pos hB0]
  calc 2 * Real.exp (Real.log (layerB r p) * -(M / 2))
      = Real.exp (Real.log 2 + Real.log (layerB r p) * -(M / 2)) := by
        rw [Real.exp_add, Real.exp_log two_pos]
    _ ≤ Real.exp (-(D' * k)) := Real.exp_le_exp.2 (by linarith)

/-- At a successful exterior the compression through the next layer is at most `r^{C'} B_*` at every
internal point, §50.1 [sub:propagation-1]. -/
theorem array_success : ∀ Cn W : ℝ, 1 ≤ Cn → 0 < W → ∃ C' r₀ : ℝ, ∀ (r : ℝ) (N : ℕ) [NeZero N]
    (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (A : Matrix (Site N) (Site N) ℂ)
    (ε R : ℝ) (a b : κ → ℝ), r₀ ≤ r → 0 < p.h → 0 < ε → HasHeight ε A → PinBox (r ^ (-W)) a b →
    ∀ t ∈ Set.Icc a b, t ∈ GoodExt r W Cn p A a b R →
      ‖blkOn (arrY A (p.colsOf Finset.univ) (dampAt t (layerA r W Cn) (p.cellsIn R)))
        (p.cellsIn (R + layerStep r p)) (p.cellsIn (R + layerStep r p))‖ ≤
          r ^ C' * layerB r p := by
  intro Cn W hCn _
  refine ⟨W + 24 * Cn + 1, 75, ?_⟩
  intro r N _ κ _ _ p A ε R a b hr hh hε hA hB t ht hgood
  have hr0 : 0 < r := by linarith
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hstep : 0 ≤ layerStep r p := by
    unfold layerStep
    split_ifs
    · linarith
    · exact (inv_pos.2 hr0).le
  have hsub : p.cellsIn R ⊆ p.cellsIn (R + layerStep r p) := array_cells_mono p (by linarith)
  have ha : 0 < layerA r W Cn := mul_pos (Real.rpow_pos_of_pos hr0 _) (Real.rpow_pos_of_pos hr0 _)
  refine (success_norm hε ha hA _ hB hsub ht hgood).trans ?_
  have hBB : 1 ≤ layerB r p := array_one_le_B hr0.le p
  obtain ⟨q, hq⟩ : ∃ q, q = r ^ (8 * Cn) := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := hq ▸ Real.one_le_rpow hr1 (by linarith)
  have hq0 : 0 < q := one_pos.trans_le hq1
  have hw : 0 < r ^ (-W) := hB.pos
  have haq : layerA r W Cn = r ^ (-W) / q := by
    rw [layerA, Real.rpow_neg hr0.le (8 * Cn), ← hq, div_eq_mul_inv]
  have hinv : (layerA r W Cn)⁻¹ = r ^ W * q := by
    rw [haq, inv_div, Real.rpow_neg hr0.le, div_inv_eq_mul, mul_comm]
  have h4 : 4 * r ^ (-W) / layerA r W Cn = 4 * q := by
    rw [haq]
    field_simp
  have hC' : r ^ (W + 24 * Cn + 1) = r ^ W * q ^ 3 * r := by
    rw [Real.rpow_add hr0, Real.rpow_add hr0, Real.rpow_one, hq, ← Real.rpow_mul_natCast hr0.le]
    push_cast
    ring_nf
  have hrW : 0 ≤ r ^ W := Real.rpow_nonneg hr0.le _
  have hB0 : 0 ≤ layerB r p := by linarith
  rw [h4, div_eq_mul_inv, hinv, hC']
  calc (layerB r p + 2) * (r ^ W * q) * (1 + 4 * q) ^ 2
      ≤ (3 * layerB r p) * (r ^ W * q) * (5 * q) ^ 2 := by
        have h1 : layerB r p + 2 ≤ 3 * layerB r p := by linarith
        have h2 : 1 + 4 * q ≤ 5 * q := by linarith
        gcongr
    _ = r ^ W * q ^ 3 * 75 * layerB r p := by ring
    _ ≤ r ^ W * q ^ 3 * r * layerB r p := by gcongr

end AndersonEdge.Layers
