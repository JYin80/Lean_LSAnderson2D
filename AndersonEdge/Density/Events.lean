module

public import AndersonEdge.Assembly.Late
public import AndersonEdge.Assembly.PathRows

/-!
# The events of a failed test

§39 [sec:determinant]: a component that fails one of the two tests of §25.5 [sub:common-path-5]
fails it at a site `x`, the site of the forcing. The type of the failure and the site are the
discrete data of the events.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.Stage
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

namespace AsmPath

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)

/-- The part `S` fails a test at the level `r` with the forcing at `x`, §25.5 [sub:common-path-5]:
for the type `true` the imaginary part at `x` is too small, for the type `false` an entry in the
column of `x` is too large. -/
def FailAt (r : ℕ) (S : Finset (TileIndex kt kt)) (q : Bool × Site l) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | let d := Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω
    let Δ := tilePt (Q.R 1 ω) S
    let τ := K.θ * levelSlope H.u r
    let near := fun z : Site l => ∃ s ∈ tileReg Q.Fa S, (torusDist z s : ℝ) ≤
      10 * Real.exp (3 * Q.τ r) * Real.exp (-(2 * Real.log H.h) / 2)
    near q.2 ∧ if q.1 = true then (gB d Δ q.2 q.2).im < Real.exp (-(2 * τ * Q.τ r))
      else ∃ z, near z ∧ Real.exp (5 * τ * Q.τ r) < ‖gB d Δ z q.2‖}

/-- The sum of the charges, the number and the positivity that §36 [sec:centers] asks of a
component. -/
def Picked (S : Finset (TileIndex kt kt)) : Set (GridSpace (Site l) n Ωs) :=
  {ω | (S.card : ℝ) ≤ H.u ∧ ∑ a ∈ S, Q.B ω a ≤ H.u ^ (1.004 : ℝ) ∧ ∀ a ∈ S, 0 < Q.B ω a}

/-- **The failed test is one of the events of §39 [sec:determinant]**, by the type and the site of
the
forcing. -/
theorem fail_cover (r : ℕ) (S : Finset (TileIndex kt kt)) :
    Q.Fail K H r S = ⋃ q, Q.FailAt K H r S q := by
  ext ω
  simp only [Fail, passes, Success, FailAt, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    push Not at h
    obtain ⟨x, hx, h⟩ := h
    by_cases h1 : Real.exp (-(2 * (K.θ * levelSlope H.u r) * Q.τ r)) ≤
        (gB (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω) (tilePt (Q.R 1 ω) S) x x).im
    · obtain ⟨z, hz, h2⟩ := h h1
      refine ⟨(false, z), hz, ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨x, hx, h2⟩
    · refine ⟨(true, x), hx, ?_⟩
      simp only [ite_true]
      exact not_le.1 h1
  · rintro ⟨⟨b, y⟩, hy, h⟩ hs
    cases b
    · simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨x, hx, h⟩ := h
      exact absurd ((hs x hx).2 y hy) (not_le.2 h)
    · simp only [ite_true] at h
      exact absurd (hs y hy).1 (not_le.2 h)

/-- The number of the events is twice the number of the sites, §39 [sec:determinant]. -/
theorem fail_count : Fintype.card (Bool × Site l) = 2 * l ^ 2 := by
  have h : Fintype.card (Site l) = l ^ 2 := by
    have h1 := Fintype.card_prod (ZMod l) (ZMod l)
    rw [ZMod.card, ← sq] at h1
    exact h1
  rw [Fintype.card_prod, Fintype.card_bool, h]

/-- The costs of the failed tests along the schedule of §31 have a nonnegative sum. -/
private theorem events_failSum_nonneg {u : ℝ} (hu : 0 < u) {τ : ℕ → ℝ} (hτ : RoundedTimes u τ)
    {α : Type*} [Fintype α] (ds : α → α → ℝ) (B : α → ℝ) (r : ℕ) (S : Finset α) :
    0 ≤ failSum (schedLevels u τ) ds B r S := by
  unfold failSum
  refine Finset.sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) ?_
  have hD : 0 < scaleD u := by unfold scaleD; exact Real.rpow_pos_of_pos hu _
  have h1 : 0 ≤ levelScale u m := by
    unfold levelScale lateScale ordScale
    split_ifs
    · exact (Real.rpow_pos_of_pos hD _).le
    · exact (mul_pos (Real.rpow_pos_of_pos hD _) (Real.rpow_pos_of_pos hD _)).le
  have h2 : 0 ≤ τ m := h1.trans (hτ m).1
  have h3 : (1 : ℝ) ≤ 2 + τ m := by linarith
  exact div_nonneg (sq_nonneg _) (Real.log_nonneg h3)

/-- At a late level the event of a failed test lies in the realizations for which §36 [sec:centers]
gives the sites and the weights of the component. -/
theorem picked_of_late {a b κ : ℝ} {𝒞 : SiteFam} (A₀ : ℝ) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar) (K : StageConst) (l kt n : ℕ) [NeZero l] [NeZero kt]
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs)
      (ε N0 AF D : ℝ), u₀ ≤ H.u → 1 ≤ H.T → H.T ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D →
      ∀ (𝒩 : ℕ → Set (GridSpace (Site l) n Ωs)) (St : Set (GridSpace (Site l) n Ωs)) (r : ℕ),
        numOrd < r → r ≤ lastLevel → ∀ S : Finset (TileIndex kt kt),
          lateEvent A₀ a K H b Q 𝒩 St r S ⊆ Q.Picked H S := by
  obtain ⟨u₀, hu₀, h₀⟩ := component_size (forestRate A₀ / min a b)
  refine ⟨u₀, hu₀, fun H K l kt n _ _ Ωs _ Q ε N0 AF D hu hT hTu hQ 𝒩 St r hr hr' S ω hω => ?_⟩
  have hS := hω.2.1
  have hL := lateComponent hQ hT hTu hr hr' hω.1.1.1.1.1 hω.1.1.2 hω.1.2 hS
  obtain ⟨h1, h2⟩ := h₀ H.u H.T hu (zero_le_one.trans hT) hTu
  have hu0 : 0 < H.u := one_pos.trans_le (hu₀.trans hu)
  have h3 := events_failSum_nonneg hu0 hL.times Q.ds (Q.B ω) r S
  have h4 := hL.bounds.total
  exact ⟨hL.bounds.size.trans h1, by linarith, charge_pos_of_tested hS⟩

end AsmPath

end AndersonEdge
