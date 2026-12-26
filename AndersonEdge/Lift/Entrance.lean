module

public import AndersonEdge.Leg.Record
public import AndersonEdge.Lift.FormLift
public import AndersonEdge.Lift.HighLift
public import AndersonEdge.Lift.Lists

/-!
# The entrance record at the warm endpoint

§23.3 [sub:warm-lift-3] and §23.4 [sub:warm-lift-4], conclusion: the sizes of the native interval
that starts at `s_w = 60 log u`, the crude bound of the base matrix `A − T_*` on every history, and
the low and high data (15.1) [eq:F35] of Proposition 17 [pr:continuation].
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The constants of the low data on the physical grid from those on the primed grid, with the loss
`η`, §23.3 [sub:warm-lift-3]: `(min(1, b') − η, max(1, B') + η)` for the form, one more partition
ratio of two, and `a_H = 1`. -/
def LegLow.lifted (c : LegLow) (η : ℝ) : LegLow :=
  { c with
    qin := c.qin + η
    b := min 1 c.b - η
    B := max 1 c.B + η
    κm := c.κm / 2
    κp := 2 * c.κp
    ym := c.ym - η
    Yp := c.Yp + η
    aH := 1
    K := fun j => c.K j + η }

/-- The premises of the entrance record: an interval of the native evolution that starts at the
warm endpoint, and at every history of its entrance event a point `P ω` of §23.3 [sub:warm-lift-3]
whose primed state has the low data with the constants `cl` and the moments up to the order `k`.
The predicate argument holds the hypotheses on the point: `LiftData.Ok` after the comparison of
§23.2 [sub:warm-lift-2], or those of the direct mesh of §23.1 [sub:warm-lift-1]. The interval has
the size `u = 1/γ`, the base matrix is exactly `A − T_*`, and the start potential is the physical
endpoint. -/
structure Leg.FromWarm {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (c : LiftPar) (cl : LegLow) {l' : ℕ}
    [NeZero l'] (Good : LiftData l l' → Prop) (k : ℕ)
    (P : GridSpace (Site l) n Ωs → LiftData l l') (part' : CellGrid l') (h C₀ e₀ : ℝ) : Prop where
  /-- `γ > 0`. -/
  size : 0 < L.γ
  /-- The interval starts at the time `X + s_w`. -/
  time : L.t 0 = liftTime L.uSize h
  /-- The hypotheses on the point hold on the event. -/
  ok : ∀ ω ∈ L.A, Good (P ω)
  /-- The size, the mesh and the energy are those of the interval. -/
  same : ∀ ω ∈ L.A, (P ω).u = L.uSize ∧ (P ω).h = h ∧ L.E = 4 - (P ω).d
  /-- The start potential and the base matrix `A − T_*`. -/
  start : ∀ ω ∈ L.A, L.z₀ ω = (P ω).X ∧ L.H0 ω = (P ω).base
  /-- The incoming partition is the union lift of the primed partition. -/
  part : ∀ ω ∈ L.A, L.part = liftCells (P ω).a₀ part'
  /-- The primed gap and the primed empirical error. -/
  gap : ∀ ω ∈ L.A, (P ω).q₀ ≤ cl.qin ∧ (P ω).e ≤ e₀
  /-- The physical center is `m'₀ + c` up to `1/u`. -/
  center : ∀ ω ∈ L.A, cl.ym ≤ (P ω).m.im ∧ (P ω).m.im ≤ cl.Yp ∧
    ‖L.m₀ - (P ω).m - ((P ω).c : ℂ)‖ ≤ 1 / L.uSize
  /-- The primed partition and the primed form comparison. -/
  form : ∀ ω ∈ L.A, part'.Comparable cl.κm cl.κp (ellOf (P ω).dat') ∧
    FormBounds (P ω).dat' part' cl.b cl.B
  /-- The primed low moments, and the moments used as thresholds. -/
  moments : ∀ ω ∈ L.A, (∀ j ∈ cl.low, (P ω).dat'.J j ≤ cl.K j) ∧ ∀ i ≤ k, (P ω).MomIn' c i
  /-- The entrance scale `b_i` is at least `C₀log u`. -/
  cap : C₀ * Real.log L.uSize ≤ L.bi
  /-- The empirical error `e_i` contains the primed error. -/
  emp : e₀ + 3 / L.uSize ≤ L.ei
  /-- The entrance event is not empty. -/
  event : L.A.Nonempty

/-! ### Operator norms -/

/-- The sizes of the native interval at the warm endpoint for one grid of the edge family with `h ≤
1`, §23 [sec:warm-lift]: `γ = 1/u` and the start time `X + s_w` give the native width `β_w`, the
diffusion length at the horizon is at most the side, and `log(2 + L/ℓ_i) ≤ 8T`. -/
theorem lift_sizes : ∃ u₀ : ℝ, ∀ (l : ℕ) [NeZero l] (u T M d h : ℝ), u₀ ≤ u → Real.sqrt u ≤ T →
    EdgeGrid u T M d h → h ≤ 1 → Real.exp (4 * T) ≤ h * l → h * l ≤ Real.exp (6 * T) →
      0 < h ∧ 0 ≤ d ∧ d ≤ h ^ 2 ∧ |4 - d| ≤ 4 ∧
      liftTime u h = edgeLog u (edgeVar M T) + 60 * Real.log u ∧
      remVar (1 / u) (liftTime u h) = remVar (edgeVar M T) (60 * Real.log u) ∧
      ellAt u (edgeLog u (edgeVar M T) + T) ≤ l ∧
      Real.log (2 + l / ellAt u (liftTime u h)) ≤ 8 * T := by
  refine ⟨1, fun l _ u T M d h hu hT hg hh1 hs1 hs2 => ?_⟩
  have hu0 : 0 < u := by linarith
  have hT1 : 1 ≤ T := (Real.one_le_sqrt.2 hu).trans hT
  have huT : u ≤ T ^ 2 := (Real.sqrt_le_left (by linarith)).1 hT
  have hM0 : 0 < M := by linarith [hg.one_le]
  have he : Real.exp (-T) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq0 : 0 < 1 - Real.exp (-T) := by linarith
  have hγ : 0 < edgeVar M T := by unfold edgeVar; positivity
  have huγ : 0 < u * edgeVar M T := mul_pos hu0 hγ
  have hh0 : 0 < h := hg.mesh ▸ Real.exp_pos _
  have hlogh : 2 * Real.log h = -edgeLog u (edgeVar M T) := by
    rw [hg.mesh, Real.log_exp]
    ring
  have hsq : h ^ 2 = u * edgeVar M T := by
    rw [← Real.exp_log (pow_pos hh0 2), Real.log_pow, Nat.cast_ofNat, hlogh, edgeLog, neg_neg,
      Real.exp_log huγ]
  have hd : d ≤ h ^ 2 := by
    have h1 : M * d ≤ u := by
      have : 0 ≤ Real.log M / (4 * Real.pi) :=
        div_nonneg (Real.log_nonneg hg.one_le) (by positivity)
      linarith [hg.size]
    have h2 : d ≤ u / M := by
      rw [le_div_iff₀ hM0, mul_comm]
      exact h1
    refine h2.trans ?_
    rw [hsq, edgeVar, mul_one_div]
    refine div_le_div_of_nonneg_left hu0.le (mul_pos hM0 hq0) ?_
    exact mul_le_of_le_one_right hM0.le (by linarith [Real.exp_pos (-T)])
  have hsq1 : h ^ 2 ≤ 1 := pow_le_one₀ hh0.le hh1
  have htime : liftTime u h = edgeLog u (edgeVar M T) + 60 * Real.log u := by
    unfold liftTime
    rw [hlogh, neg_neg]
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  -- the length at a time `X + s`
  have hell : ∀ s, ellAt u (edgeLog u (edgeVar M T) + s) = u * Real.exp (s / 2) / h := fun s => by
    unfold ellAt
    rw [show (edgeLog u (edgeVar M T) + s) / 2 = -Real.log h + s / 2 by linarith, Real.exp_add,
      Real.exp_neg, Real.exp_log hh0]
    field_simp
  refine ⟨hh0, hg.nonneg, hd, ?_, htime, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith [hg.nonneg]
  · unfold remVar
    rw [htime, neg_add, Real.exp_add, edgeLog, neg_neg, Real.exp_log huγ]
    field_simp
  · rw [hell, div_le_iff₀ hh0, mul_comm (l : ℝ)]
    refine le_trans ?_ hs1
    have h1 : u ≤ Real.exp (7 * T / 2) := by
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 7 * T / 2 by linarith)
      nlinarith
    calc u * Real.exp (T / 2) ≤ Real.exp (7 * T / 2) * Real.exp (T / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (4 * T) := by
          rw [← Real.exp_add]
          congr 1
          ring
  · have hw : 1 ≤ u * Real.exp (60 * Real.log u / 2) :=
      one_le_mul_of_one_le_of_one_le hu (Real.one_le_exp (by linarith [Real.log_nonneg hu]))
    have h1 : l / ellAt u (liftTime u h) ≤ Real.exp (6 * T) := by
      rw [htime, hell, div_div_eq_mul_div, mul_comm (l : ℝ)]
      exact (div_le_self (mul_pos hh0 hl0).le hw).trans hs2
    have h2 : 0 ≤ l / ellAt u (liftTime u h) := by
      unfold ellAt
      positivity
    have h3 : 3 ≤ Real.exp (2 * T) := by linarith [Real.add_one_le_exp (2 * T)]
    have h4 : 1 ≤ Real.exp (6 * T) := Real.one_le_exp (by linarith)
    rw [Real.log_le_iff_le_exp (by linarith)]
    calc 2 + l / ellAt u (liftTime u h) ≤ 3 * Real.exp (6 * T) := by linarith
      _ ≤ Real.exp (2 * T) * Real.exp (6 * T) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (8 * T) := by
          rw [← Real.exp_add]
          congr 1
          ring

end AndersonEdge
