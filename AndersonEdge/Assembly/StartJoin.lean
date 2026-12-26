module

public import AndersonEdge.Assembly.Joins
public import AndersonEdge.Hybrid.Output
public import Anderson2D.Return.AfterJump
public import Anderson2D.Trans.OrdLegs

/-!
# The constants at `s_w`

§33 [sec:hybrid] with the low orders of the schedule.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Assign Anderson2D.Return Anderson2D.Trans AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- `|log y| ≤ log 32` for `1/32 ≤ y ≤ 1`. -/
theorem abs_log_le {y : ℝ} (h1 : 1 / 32 ≤ y) (h2 : y ≤ 1) : |Real.log y| ≤ Real.log 32 := by
  have h0 : 0 < y := by linarith
  have h3 := Real.log_nonpos h0.le h2
  have h4 := Real.log_le_log (by norm_num) h1
  rw [one_div, Real.log_inv] at h4
  rw [abs_of_nonpos h3]; linarith

/-- The decay of the kernel at `s_w` on the scale `C₀log u` is the initial estimate (34.4) [eq:L17]
at the time `60 log u` with the constant `C₀/60`. -/
theorem kernel_of_decay {d : RespData l} {C₀ u h : ℝ} (hC : 0 ≤ C₀) (hu : 1 ≤ u) (hh : 0 < h)
    (hd : ExpKernel h (C₀ * Real.log u) d.G) (hy : ∀ x, 1 / 32 ≤ d.y x ∧ d.y x ≤ 1) :
    KernelStart d (C₀ / 60) (60 * Real.log u) (-(2 * Real.log h)) := by
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu
  have hb : C₀ * Real.log u ≤ C₀ / 60 * (1 + 60 * Real.log u) := by nlinarith
  have hX : Real.exp (-(-(2 * Real.log h)) / 2) = h := by
    rw [show -(-(2 * Real.log h)) / 2 = Real.log h by ring, Real.exp_log hh]
  refine ⟨fun x z => (hd x z).trans ?_, fun x => ⟨by linarith [(hy x).1], (hy x).2.trans
    (Real.one_le_exp (by positivity))⟩⟩
  have hdist : (Anderson2D.torusDist x z : ℝ) = AndersonEdge.torusDist x z := rfl
  rw [hX, mul_assoc, hdist]
  gcongr

/-- The state of the physical data of the lift at a mask, with the size, the energy, the mesh and
the field of the selection, §33.6 [sub:hybrid-6]. -/
private lemma startJoin_pt_dat {Ω : Type} {l' : ℕ} [NeZero l'] (X : Ω → Site l → ℝ)
    (W : SelObj Ω l l') (ω : Ω) (M : Finset (Tl W.k)) :
    (W.pt X ω M).dat =
      stateData' (W.pt X ω M).base (4 - W.d) (1 / W.u) (X ω, liftTime W.u W.h) := by
  have eu : (W.pt X ω M).u = W.u := by simp only [SelObj.pt, GluePar.point]
  have ed : (W.pt X ω M).d = W.d := by simp only [SelObj.pt, GluePar.point]
  have eh : (W.pt X ω M).h = W.h := by simp only [SelObj.pt, GluePar.point]
  have eX : (W.pt X ω M).X = X ω := by simp only [SelObj.pt, GluePar.point]
  unfold LiftData.dat
  rw [eu, ed, eh, eX]

/-- The state at the start of a leg from a selected mask is the physical state of the lift at this
mask, §33.6 [sub:hybrid-6]. -/
theorem dat_of_mask {l' : ℕ} [NeZero l'] {L : Leg l n Ωs}
    {X : GridSpace (Site l) n Ωs → Site l → ℝ} {W : SelObj (GridSpace (Site l) n Ωs) l l'}
    {mk : GridSpace (Site l) n Ωs → Finset (Tl W.k)} {C₀ e₀ : ℝ} (hL : L.AtMask X W mk C₀ e₀)
    {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ W.A) :
    L.dat ω 0 = (W.pt X ω (mk ω)).dat := by
  obtain ⟨h1, h2, h3, h4⟩ := hL.size
  obtain ⟨h5, h6⟩ := hL.start ω hω
  have h7 : L.γ = 1 / W.u := by rw [← h2, Leg.uSize, one_div_one_div]
  have h8 : (L.st ω 0).2 = X ω := h5
  unfold Run.dat
  rw [h8, h3, h4, h6, h7, startJoin_pt_dat X W ω (mk ω)]

end AndersonEdge
