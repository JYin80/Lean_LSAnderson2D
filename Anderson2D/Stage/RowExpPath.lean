module

public import Anderson2D.Stage.RowExpTests

/-!
# The row functionals along a stage

§14.5 of Proposition 8 [wa:prop]: on the stage tests, the row and fourth functionals of
(14.12) [wa:decline] decay to a fixed fraction of their bounds and `log(1 + Z_h)` of
(14.11) [wa:high] grows by at most a multiple of the stage length, so the three tests hold at ratio
one after every step from the nodes before the stop.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-! ### Two scalar recursions -/

/-- A sequence with the drift `−ca + B`, `B ≤ c/4`, and partial sums of the noise at most `η` on
every interval stays below `1/4 + B·mesh + η` when it starts below `1/4`. -/
theorem rowExpPath_decay {c B η M : ℝ} {a₀ b₀ : ℕ} {a h w : ℕ → ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hcB : B ≤ c / 4) (hη : 0 ≤ η) (hh0 : ∀ r, 0 ≤ h r) (hhM : ∀ r, h r ≤ M)
    (ha : ∀ r, a₀ ≤ r → r ≤ b₀ → 0 ≤ a r)
    (hstep : ∀ r, a₀ ≤ r → r < b₀ → a (r + 1) ≤ a r + h r * (-c * a r + B) + w r)
    (hw : ∀ r s, a₀ ≤ r → r ≤ s → s ≤ b₀ → ∑ i ∈ Finset.Ico r s, w i ≤ η) (h0 : a a₀ ≤ 1 / 4)
    {s : ℕ} (hs : a₀ ≤ s) (hs' : s ≤ b₀) : a s ≤ 1 / 4 + M * B + η := by
  have hMB : 0 ≤ M * B := mul_nonneg ((hh0 0).trans (hhM 0)) hB
  have key : ∀ s, a₀ ≤ s → s ≤ b₀ → a s ≤ 1 / 4 ∨ ∃ r, a₀ ≤ r ∧ r ≤ s ∧
      a s ≤ 1 / 4 + M * B + ∑ i ∈ Finset.Ico r s, w i := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact fun _ => Or.inl h0
    | succ s hs ih =>
      intro hsb
      have h1 := hstep s hs (by omega)
      have h2 := ha s hs (by omega)
      rcases le_or_gt (a s) (1 / 4) with h3 | h3
      · refine Or.inr ⟨s, hs, Nat.le_succ s, ?_⟩
        rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
        have h4 : h s * (-c * a s + B) ≤ M * B :=
          (mul_le_mul_of_nonneg_left (by nlinarith) (hh0 s)).trans
            (mul_le_mul_of_nonneg_right (hhM s) hB)
        linarith
      · rcases ih (by omega) with h4 | ⟨r, hr1, hr2, hr3⟩
        · linarith
        refine Or.inr ⟨r, hr1, by omega, ?_⟩
        rw [Finset.sum_Ico_succ_top hr2]
        have h5 : h s * (-c * a s + B) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hh0 s) (by nlinarith)
        linarith
  rcases key s hs hs' with h1 | ⟨r, h1, h2, h3⟩
  · linarith
  · linarith [hw r s h1 h2 hs']

/-- A nonnegative sequence whose increments relative to `1 + z` are at most `hG + w`, with the
partial sums of `h` and `w` at most `T` and `W`: `log(1 + z)` grows by at most `TG + W`. -/
theorem rowExpPath_log {G T W : ℝ} {a₀ b₀ : ℕ} {z h w : ℕ → ℝ} (hG : 0 ≤ G)
    (hz : ∀ r, a₀ ≤ r → r ≤ b₀ → 0 ≤ z r)
    (hstep : ∀ r, a₀ ≤ r → r < b₀ → (z (r + 1) - z r) / (1 + z r) ≤ h r * G + w r)
    (hT : ∑ i ∈ Finset.Ico a₀ b₀, h i ≤ T) (hW : ∑ i ∈ Finset.Ico a₀ b₀, w i ≤ W)
    (hab : a₀ ≤ b₀) : Real.log (1 + z b₀) ≤ Real.log (1 + z a₀) + T * G + W := by
  have key : ∀ s, a₀ ≤ s → s ≤ b₀ → Real.log (1 + z s) ≤ Real.log (1 + z a₀) +
      ∑ i ∈ Finset.Ico a₀ s, (h i * G + w i) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => intro _; simp
    | succ s hs ih =>
      intro hsb
      rw [Finset.sum_Ico_succ_top hs]
      have h1 := hz s hs (by omega)
      have h2 := hz (s + 1) (by omega) hsb
      have h3 : Real.log (1 + z (s + 1)) - Real.log (1 + z s) ≤
          (z (s + 1) - z s) / (1 + z s) := by
        rw [← Real.log_div (by linarith) (by linarith)]
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
        field_simp
        ring
      linarith [ih (by omega), hstep s hs (by omega)]
  refine (key b₀ hab le_rfl).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right hT hG
  linarith

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-! ### The increments of the draw -/

/-- The first and second-order increment of the draw at the node `r` for the entry `(x, x)` of a
matrix observable. -/
def rowExpPath_inc (γ : ℝ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (F : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ) (r : ℕ) (x : Site l) : ℝ :=
  (((Real.sqrt (g.stepVarN γ r) : ℝ) : ℂ) * ∑ y, ((drawAt ω r y : ℝ) : ℂ) *
      fderiv ℝ (fun Z => F r Z x x) (gridX g γ r ω) (Pi.single y 1)).re +
    (((g.stepVarN γ r / 2 : ℝ) : ℂ) * ((fun y => ((drawAt ω r y : ℝ) : ℂ)) ⬝ᵥ
        (stageHess (F r) (gridX g γ r ω) x x *ᵥ fun y => ((drawAt ω r y : ℝ) : ℂ)) -
      (stageHess (F r) (gridX g γ r ω) x x).trace)).re

/-- The increments of an observable of the stage tests sum to at most `tol + tol_χ` on every
interval of nodes of the stage before the stop. -/
theorem rowExpPath_sum {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {OK : GridSpace (Site l) n Ωs → ℕ → Prop}
    {obs : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)} {tol tolχ : ℝ}
    {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (h : StageTestOKE E 𝔪 𝔟 ρ m g ℰ k OK obs obs tol tolχ ω j)
    {X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ} (hX : X ∈ obs) {a b : ℕ}
    (ha : k j ≤ a) (hab : a ≤ b) (hb : b ≤ k j + stageStop (OK ω) k j) (x : Site l) :
    ∑ r ∈ Finset.Ico a b,
      rowExpPath_inc (1 / 𝔪) g ω (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X) r x ≤ tol + tolχ := by
  have h1 := h.2.1 X hX a b ha hab hb
  have h2 := h.2.2 X hX a b ha hab hb x x
  set F := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X with hF
  have eN : ∑ r ∈ Finset.Ico a b, (((Real.sqrt (g.stepVarN (1 / 𝔪) r) : ℝ) : ℂ) *
      ∑ y, ((drawAt ω r y : ℝ) : ℂ) *
        fderiv ℝ (fun Z => F r Z x x) (gridX g (1 / 𝔪) r ω) (Pi.single y 1)).re =
      (gridPrimitive g (1 / 𝔪) F ω a b x x).re := by
    unfold gridPrimitive
    rw [Matrix.sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, of_apply]
  simp only [rowExpPath_inc]
  rw [Finset.sum_add_distrib, eN, ← Complex.re_sum]
  refine add_le_add ?_ ((Complex.re_le_norm _).trans h2)
  exact (Complex.re_le_norm _).trans ((rowNode_entry_le_opNorm _ x x).trans h1)

/-! ### The functionals of a state -/

/-- The row functional of (14.12) [wa:decline] of a state at time `s` of a stage started at
`s_F`. -/
def rowExpPath_row (q : RowExpTests_Par) (𝔟 sF : ℝ) (d : RespData l) (s : ℝ) (x : Site l) : ℝ :=
  ∑ z, rowWt q.δ (zetaRamp q.ζm sF s) q.b q.τ
    (rDist d (capLen 𝔟 (dExp * Real.log 𝔟) s) x z) ^ 2 * d.P x z

/-- The fourth functional of (14.12) [wa:decline] over `B₄` of a state at time `s` of a stage
started at `s_F`. -/
def rowExpPath_fourth (q : RowExpTests_Par) (j₀ 𝔪 𝔟 sF : ℝ) (d : RespData l) (s : ℝ)
    (x : Site l) : ℝ :=
  (∑ z, d.mass z * rowWt q.δ (zetaRamp q.ζm sF s) q.b q.τ
    (rDist d (capLen 𝔟 (dExp * Real.log 𝔟) s) x z) ^ 4 * d.D x z ^ 2) / rowB4 𝔪 j₀ s

/-- `Z_h` of (14.11) [wa:high] of a state at time `s` of a stage started at `s_F`. -/
def rowExpPath_high (q : RowExpTests_Par) (𝔟 sF : ℝ) (d : RespData l) (s : ℝ) : ℝ :=
  rowExpHigh_Z d fun x z => rowH q.δ (zetaRamp q.ζm sF s) q.b
    (rDist d (capLen 𝔟 (dExp * Real.log 𝔟) s) x z)

omit l [NeZero l] n Ωs in
/-- `B₄ > 0`. -/
theorem rowExpPath_B4_pos {𝔪 : ℝ} (h𝔪 : 0 ≤ 𝔪) (j₀ s : ℝ) : 0 < rowB4 𝔪 j₀ s := by
  unfold rowB4
  have := Real.rpow_nonneg h𝔪 (0.01 : ℝ)
  positivity

omit n Ωs in
/-- The functionals of a positive solution are nonnegative. -/
theorem rowExpPath_nonneg {q : RowExpTests_Par} {j₀ 𝔪 𝔟 sF s : ℝ} {d : RespData l}
    (hd : RootState d) (h𝔪 : 0 ≤ 𝔪) (x : Site l) : 0 ≤ rowExpPath_row q 𝔟 sF d s x ∧
      0 ≤ rowExpPath_fourth q j₀ 𝔪 𝔟 sF d s x ∧ 0 ≤ rowExpPath_high q 𝔟 sF d s := by
  obtain ⟨hP0, -, -, -, hc, -, -⟩ := field_markov d hd
  refine ⟨Finset.sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (hP0 x z),
    div_nonneg (Finset.sum_nonneg fun z _ => ?_) (rowExpPath_B4_pos h𝔪 j₀ s).le,
    rowExpHigh_Z_nonneg hd _⟩
  have := (hc z).le
  positivity

omit n Ωs in
/-- The row line from bounds of the three functionals. -/
theorem rowExpPath_line {q : RowExpTests_Par} {j₀ 𝔪 𝔟 sF s θ : ℝ} {d : RespData l} (h𝔪 : 0 ≤ 𝔪)
    (h1 : rowExpPath_high q 𝔟 sF d s ≤ 𝔪 ^ (q.DS + 4)) (h2 : ∀ x, rowExpPath_row q 𝔟 sF d s x ≤ θ)
    (h3 : j₀ ≤ s → ∀ x, rowExpPath_fourth q j₀ 𝔪 𝔟 sF d s x ≤ θ) :
    RowLine d 𝔪 l q.DS (capLen 𝔟 (dExp * Real.log 𝔟) s) q.δ (zetaRamp q.ζm sF s) q.b q.τ j₀ s θ :=
  ⟨h1, h2, fun hj x => (div_le_iff₀ (rowExpPath_B4_pos h𝔪 j₀ s)).1 (h3 hj x)⟩

omit n Ωs in
/-- The bounds of the functionals from the row line. -/
theorem rowExpPath_of_line {q : RowExpTests_Par} {j₀ 𝔪 𝔟 sF s θ : ℝ} {d : RespData l} (h𝔪 : 0 ≤ 𝔪)
    (h : RowLine d 𝔪 l q.DS (capLen 𝔟 (dExp * Real.log 𝔟) s) q.δ (zetaRamp q.ζm sF s) q.b q.τ
      j₀ s θ) : (∀ x, rowExpPath_row q 𝔟 sF d s x ≤ θ) ∧
      (j₀ ≤ s → ∀ x, rowExpPath_fourth q j₀ 𝔪 𝔟 sF d s x ≤ θ) :=
  ⟨h.2.1, fun hj x => (div_le_iff₀ (rowExpPath_B4_pos h𝔪 j₀ s)).2 (h.2.2 hj x)⟩

/-! ### One step -/

/-- One step of the three functionals from a node before the stop of the stage `J`: with a draw
in its range and the sizes of a fine grid, the root continues along the step, and after it the row
and the fourth functionals have the drifts `−151` and `−300` of (14.12) [wa:decline] and the
increment of `Z_h` relative to `1 + Z_h` has a bounded drift; when `j₀` lies in the step the fourth
functional is at most one after it. -/
theorem rowExpPath_step {q : RowExpTests_Par} {Ab B₀ a : ℝ} (hq : q.OK Ab B₀ a)
    {j₀ E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {K r : ℝ}
    {ω : GridSpace (Site l) n Ωs} {J i : ℕ} {H0 : Matrix (Site l) (Site l) ℂ}
    {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    (h : RowExpTests_At q j₀ E 𝔪 𝔟 ρ m g ℰ k K r ω J i H0 p ν₀ ν) (h𝔪 : 1 ≤ 𝔪) (hY : 0 < m.im)
    (hJi : k J ≤ i) (hin : i < n)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)))
    (hκ0 : 0 < rowExpTests_κ 𝔪 𝔟) (hκ1 : rowExpTests_κ 𝔪 𝔟 ≤ 1)
    (hκ2 : ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) ≤ rowExpTests_κ 𝔪 𝔟) (hmesh1 : g.mesh ≤ 1)
    (hV2 : ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) ≤ 1 / 8) (hr : 2 * g.mesh ^ (5 / 12 : ℝ) < r)
    (hrem : 2 * (2 + (l : ℝ) ^ 2) * (8 * K) * g.mesh ^ (1 / 4 : ℝ) ≤ ((l : ℝ) ^ 2) ^ (-(2 : ℝ)))
    (hinc : 8 * K * (2 * g.mesh ^ (5 / 12 : ℝ)) ≤ ((l : ℝ) ^ 2) ^ (-(2 : ℝ))) :
    let S := stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i
    let s := gridTime g i
    let s' := gridTime g (i + 1)
    let sF := gridTime g (k J)
    ∃ ν' : Site l → ℂ, stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = some ν₀ ∧
      baseStep (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) ρ
        (gridX g (1 / 𝔪) (i + 1) ω, s') ν₀ = some ν' ∧
      let S' := baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) (i + 1) ω, s') ν'
      RootState S ∧ RootState S' ∧
      (∀ x, rowExpPath_row q 𝔟 sF S' s' x ≤ rowExpPath_row q 𝔟 sF S s x +
        (s' - s) * (-151 * rowExpPath_row q 𝔟 sF S s x + 10) + rowExpPath_inc (1 / 𝔪) g ω
          (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (rowExpTests_X1 q 𝔪 𝔟 m.im sF)) i x) ∧
      (j₀ ≤ sF → ∀ x, rowExpPath_fourth q j₀ 𝔪 𝔟 sF S' s' x ≤ rowExpPath_fourth q j₀ 𝔪 𝔟 sF S s x +
        (s' - s) * (-300 * rowExpPath_fourth q j₀ 𝔪 𝔟 sF S s x + 50) + rowExpPath_inc (1 / 𝔪) g ω
          (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (rowExpTests_X2 q j₀ 𝔪 𝔟 m.im sF)) i x) ∧
      (∀ x, (rowExpPath_high q 𝔟 sF S' s' - rowExpPath_high q 𝔟 sF S s) /
          (1 + rowExpPath_high q 𝔟 sF S s) ≤
        (s' - s) * (243 / 2 * Real.exp (288 / q.b) + 1) + (rowExpTests_κ 𝔪 𝔟)⁻¹ *
          rowExpPath_inc (1 / 𝔪) g ω
            (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (rowExpTests_X3 q 𝔪 𝔟 m.im sF)) i x) ∧
      (s ≤ j₀ → j₀ ≤ s' → ∀ x, rowExpPath_fourth q j₀ 𝔪 𝔟 sF S' s' x ≤ 1) := by
  intro S s s' sF
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪
  obtain ⟨hh0, hhm⟩ := passDiagPath_time_step g i
  have hpt := h.point
  set W : Set ((Site l → ℝ) × ℝ) := {x | ‖x.1 - p.1‖ + |x.2 - p.2| < r} with hW
  set p' : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) (i + 1) ω, s') with hp'
  have hsize := (rowExpStep_size g hγ hγ1 hmesh1 ω hin hdraw).2
  have hdist : ‖p'.1 - p.1‖ + |p'.2 - p.2| ≤ 2 * g.mesh ^ (5 / 12 : ℝ) := by rw [hpt]; exact hsize
  have hp'W : p' ∈ W := hdist.trans_lt hr
  have hpW : p ∈ W := h.mem
  obtain ⟨hWo, hWc, -⟩ := be_W p r
  have hK0 : 0 ≤ K := h.high_cap.1
  have hV0 : 0 ≤ ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hss : p.2 ≤ p'.2 := by rw [hpt]; exact sub_nonneg.1 hh0
  have hp2 : p.2 = s := by rw [hpt]
  have hSd : S = baseBranch H0 E (1 / 𝔪) m.im ν p := h.data
  have hRS : RootState (baseBranch H0 E (1 / 𝔪) m.im ν p) :=
    rowExpHigh_rootState h.realSym hγ hY h.branch hpW
  have hRS' : RootState (baseBranch H0 E (1 / 𝔪) m.im ν p') :=
    rowExpHigh_rootState h.realSym hγ hY h.branch hp'W
  have hstep := h.step p' hp'W
  rw [h.base] at hstep
  refine ⟨ν p', h.root, hstep, ?_⟩
  rw [← h.base]
  intro S'
  have hS' : S' = baseBranch H0 E (1 / 𝔪) m.im ν p' := rfl
  have hR' : 0 < capLen 𝔟 (dExp * Real.log 𝔟) p'.2 := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hB4 : ∀ t, 0 < rowB4 𝔪 j₀ t := rowExpPath_B4_pos h𝔪0.le j₀
  -- the functionals at the two states
  have e1 : ∀ x, rowExpTests_row q H0 E 𝔪 𝔟 m.im sF ν p x p = rowExpPath_row q 𝔟 sF S s x := by
    intro x
    have h1 := rowExpColumn_F_row (p' := p) (δ := q.δ) (ζ := zetaRamp q.ζm sF p.2) (b := q.b)
      (τ := q.τ) (r := rDist (baseBranch H0 E (1 / 𝔪) m.im ν p)
        (capLen 𝔟 (dExp * Real.log 𝔟) p.2)) hRS p.2 x
    rw [rowExpColumn_wt_self] at h1
    rw [hSd, ← hp2]
    exact h1
  have e2 : ∀ x, rowExpTests_fourth q j₀ H0 E 𝔪 𝔟 m.im sF ν p x p =
      rowExpPath_fourth q j₀ 𝔪 𝔟 sF S s x := by
    intro x
    have h1 := rowExpColumn_F_fourth (p' := p) (δ := q.δ) (ζ := zetaRamp q.ζm sF p.2) (b := q.b)
      (τ := q.τ) (r := rDist (baseBranch H0 E (1 / 𝔪) m.im ν p)
        (capLen 𝔟 (dExp * Real.log 𝔟) p.2)) hRS (rowB4 𝔪 j₀) p.2 x
    rw [rowExpColumn_wt_self] at h1
    rw [hSd, ← hp2]
    exact h1
  have e3 : rowExpTests_high q H0 E 𝔪 𝔟 m.im sF ν p p = rowExpPath_high q 𝔟 sF S s := by
    rw [hSd, ← hp2]
    exact rowExpHigh_F_self
  have f12 := fun x => rowExpColumn_step (p := p) (p' := p') (ζm := q.ζm) (sF := sF)
    (s₀ := dExp * Real.log 𝔟) (𝔟 := 𝔟) (b := q.b) (τ := q.τ) (δ := q.δ) h.realSym hγ hY h.branch
    hp'W hq.τ_pos.le hq.b_pos.le hq.δ_pos.le hq.ζm_pos.le hss hR' (T := rowB4 𝔪 j₀) (hB4 _) x
  have f1 : ∀ x, rowExpPath_row q 𝔟 sF S' s' x ≤ rowExpTests_row q H0 E 𝔪 𝔟 m.im sF ν p x p' :=
    fun x => (f12 x).1
  have f2 : ∀ x, rowExpPath_fourth q j₀ 𝔪 𝔟 sF S' s' x ≤
      rowExpTests_fourth q j₀ H0 E 𝔪 𝔟 m.im sF ν p x p' := fun x => by
    have h1 := (f12 x).2
    have h2 : rowExpPath_fourth q j₀ 𝔪 𝔟 sF S' s' x * rowB4 𝔪 j₀ p'.2 ≤
        rowB4 𝔪 j₀ p'.2 * rowExpTests_fourth q j₀ H0 E 𝔪 𝔟 m.im sF ν p x p' := by
      unfold rowExpPath_fourth
      rw [div_mul_cancel₀ _ (hB4 _).ne']
      exact h1
    rw [mul_comm] at h2
    exact le_of_mul_le_mul_left h2 (hB4 _)
  have f3 : rowExpPath_high q 𝔟 sF S' s' ≤ rowExpTests_high q H0 E 𝔪 𝔟 m.im sF ν p p' :=
    rowExpHigh_step hγ hY hq.b_pos.le hq.δ_pos.le hq.ζm_pos.le hss
  have hpW' : ((gridX g (1 / 𝔪) i ω, gridTime g i) : (Site l → ℝ) × ℝ) ∈ W := by
    rw [← hpt]; exact hpW
  -- the expansion of a functional
  have hexp : ∀ (f : (Site l → ℝ) × ℝ → ℝ), branchStep_cap W f (8 * K) →
      ∀ (F : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ) (x : Site l),
      (∀ Z, F i Z x x = ((f (Z, p.2) : ℝ) : ℂ)) →
      f p' ≤ f p + (s' - s) * ((gen (1 / 𝔪) (fun y => ((f y : ℝ) : ℂ)) p).re +
        ((l : ℝ) ^ 2) ^ (-(2 : ℝ))) + rowExpPath_inc (1 / 𝔪) g ω F i x := by
    intro f hf F x hF
    have h1 := rowExpStep_step g hγ hγ1 hmesh1 ω hin hdraw hWo hWc hf hpW' hp'W (F i) x
      (fun Z => by rw [hF Z, hp2])
    rw [← hpt] at h1
    refine h1.trans ?_
    unfold rowExpPath_inc
    have h2 := mul_le_mul_of_nonneg_left hrem hh0
    have h3 : (s' - s) * ((gen (1 / 𝔪) (fun y => ((f y : ℝ) : ℂ)) p).re +
        2 * (2 + (l : ℝ) ^ 2) * (8 * K) * g.mesh ^ (1 / 4 : ℝ)) ≤
        (s' - s) * ((gen (1 / 𝔪) (fun y => ((f y : ℝ) : ℂ)) p).re +
          ((l : ℝ) ^ 2) ^ (-(2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hh0
    linarith
  refine ⟨by rw [hSd]; exact hRS, hRS', fun x => ?_, fun hj x => ?_, fun x => ?_,
    fun hj1 hj2 x => ?_⟩
  · refine (f1 x).trans ?_
    have h1 := hexp _ (be_cap_mono (h.row_cap x) (by linarith))
      (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (rowExpTests_X1 q 𝔪 𝔟 m.im sF)) x fun Z => by
        rw [rowExpTests_obs1 h h𝔪0 hY Z, diagonal_apply_eq]
    rw [e1 x] at h1
    refine h1.trans ?_
    have h2 := h.row_gen x
    rw [e1 x] at h2
    have h3 := mul_le_mul_of_nonneg_left (show _ ≤ -151 * rowExpPath_row q 𝔟 sF S s x + 10 from
      (add_le_add h2 hV2).trans (by linarith)) hh0
    linarith
  · refine (f2 x).trans ?_
    have hj' : j₀ ≤ p.2 := by
      rw [hp2]
      exact hj.trans (stb_time_mono g hJi)
    have h1 := hexp _ (be_cap_mono (h.fourth_cap (by linarith) x) (by linarith))
      (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (rowExpTests_X2 q j₀ 𝔪 𝔟 m.im sF)) x fun Z => by
        rw [rowExpTests_obs2 h h𝔪0 hY hj Z, diagonal_apply_eq]
    rw [e2 x] at h1
    refine h1.trans ?_
    have h2 := h.fourth_gen hj' x
    rw [e2 x] at h2
    have h3 := mul_le_mul_of_nonneg_left
      (show _ ≤ -300 * rowExpPath_fourth q j₀ 𝔪 𝔟 sF S s x + 50 from
        (add_le_add h2 hV2).trans (by linarith)) hh0
    linarith
  · set z₀ := rowExpPath_high q 𝔟 sF S s with hz₀
    have hz0 : 0 ≤ z₀ := by rw [← e3]; exact h.high_nonneg
    set κ := rowExpTests_κ 𝔪 𝔟 with hκ
    set c := κ * (1 + z₀)⁻¹ with hc
    have hz2 : 0 < (1 + z₀)⁻¹ := inv_pos.2 (by linarith)
    have hz1 : (1 + z₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hc0 : 0 < c := mul_pos hκ0 hz2
    have hc1 : c ≤ 1 := (mul_le_of_le_one_right hκ0.le hz1).trans hκ1
    have hcap := be_cap_mul hWo (be_cap_const (U := W) (c := c) (T := 1)
        (by rw [Real.norm_eq_abs, abs_of_nonneg hc0.le]; exact hc1)) h.high_cap
    rw [mul_one] at hcap
    set inc := rowExpPath_inc (1 / 𝔪) g ω
      (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (rowExpTests_X3 q 𝔪 𝔟 m.im sF)) i x with hinc'
    have h1 := hexp _ hcap (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (rowExpTests_X3 q 𝔪 𝔟 m.im sF)) x
      fun Z => by
        rw [rowExpTests_obs3 h h𝔪0 hY Z, diagonal_apply_eq, e3]
    rw [rowExpTests_gen_mul (1 / 𝔪) c _ hWo h.high_cap hpW, Complex.re_ofReal_mul, e3] at h1
    have h2 := h.high_gen
    set G := 243 / 2 * Real.exp (288 / q.b) with hG
    have hG0 : 0 ≤ G := by positivity
    have hcκ : c ≤ κ := mul_le_of_le_one_right hκ0.le hz1
    have h3 : c * rowExpPath_high q 𝔟 sF S' s' ≤
        c * z₀ + (s' - s) * (κ * (G + 1)) + inc := by
      refine (mul_le_mul_of_nonneg_left f3 hc0.le).trans (h1.trans ?_)
      have h4 : c * (gen (1 / 𝔪) (fun y =>
          ((rowExpTests_high q H0 E 𝔪 𝔟 m.im sF ν p y : ℝ) : ℂ)) p).re +
          ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) ≤ κ * (G + 1) := by
        have h5 := mul_le_mul_of_nonneg_left h2 hc0.le
        have h6 := mul_le_mul_of_nonneg_right hcκ hG0
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hh0
      linarith
    have h4 : κ * ((rowExpPath_high q 𝔟 sF S' s' - z₀) / (1 + z₀)) ≤
        (s' - s) * (κ * (G + 1)) + inc := by
      have e : κ * ((rowExpPath_high q 𝔟 sF S' s' - z₀) / (1 + z₀)) =
          c * rowExpPath_high q 𝔟 sF S' s' - c * z₀ := by
        rw [hc]
        ring
      rw [e]
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hκ0.le)
    rw [inv_mul_cancel_left₀ hκ0.ne'] at h5
    refine h5.trans (le_of_eq ?_)
    field_simp
  · refine (f2 x).trans ?_
    have h1 := h.first (by rw [hp2]; exact hj1) hj2 x
    have h2 := rowExpStep_first hWo hWc (be_cap_mono (h.fourth_cap (by
      rw [hp2]
      have : j₀ ≤ s + g.mesh := by linarith
      linarith) x) (show K ≤ 8 * K by linarith)) hpW hp'W
    have h3 := (mul_le_mul_of_nonneg_left hdist (show 0 ≤ 8 * K by linarith)).trans hinc
    linarith [(le_abs_self _).trans h2]

/-! ### The stage -/

omit l [NeZero l] n Ωs in
/-- The scale `κ` against the volume. -/
private theorem rp_kappa {𝔪 𝔟 V : ℝ} (h𝔪 : 3 ≤ 𝔪) (h𝔟 : 1 ≤ 𝔟) (h𝔟2 : 𝔟 ≤ 2 * 𝔪)
    (hV : 𝔪 ^ 64 ≤ V) : V ^ (-(2 : ℝ)) ≤ rowExpTests_κ 𝔪 𝔟 ∧
      (rowExpTests_κ 𝔪 𝔟)⁻¹ * (𝔟 ^ (-(dExp / 1000)) + V ^ (-(4 : ℝ))) ≤ Real.log 𝔪 + 1 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hV1 : 1 ≤ V := (one_le_pow₀ h𝔪1).trans hV
  have hV0 : 0 < V := by linarith
  obtain ⟨hκ0, -⟩ := rowExpTests_κ_mem h𝔪 h𝔟
  have hΛ0 : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  have hΛ𝔪 : Real.log 𝔪 ≤ 𝔪 := (Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith)
  have hκ : V ^ (-(2 : ℝ)) ≤ rowExpTests_κ 𝔪 𝔟 := by
    have h1 : (2 * 𝔪)⁻¹ ≤ 𝔟 ^ (-(dExp / 1000)) := by
      refine (inv_anti₀ h𝔟0 h𝔟2).trans ?_
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟 (by norm_num [dExp])
    have h2 : V ^ (-(2 : ℝ)) ≤ (2 * 𝔪 * 𝔪)⁻¹ := by
      rw [Real.rpow_neg hV0.le, Real.rpow_two]
      refine inv_anti₀ (by positivity) ?_
      have h3 : 𝔪 ^ 3 ≤ V := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hV
      have h4 : 2 * 𝔪 * 𝔪 ≤ 𝔪 ^ 3 := by nlinarith [mul_pos h𝔪0 h𝔪0]
      exact (h4.trans h3).trans (le_self_pow₀ hV1 two_ne_zero)
    refine h2.trans ?_
    rw [rowExpTests_κ, le_div_iff₀ hΛ0, mul_inv]
    calc (2 * 𝔪)⁻¹ * 𝔪⁻¹ * Real.log 𝔪 ≤ (2 * 𝔪)⁻¹ * 𝔪⁻¹ * 𝔪 :=
          mul_le_mul_of_nonneg_left hΛ𝔪 (by positivity)
      _ = (2 * 𝔪)⁻¹ := by field_simp
      _ ≤ _ := h1
  refine ⟨hκ, ?_⟩
  have h1 : (rowExpTests_κ 𝔪 𝔟)⁻¹ * 𝔟 ^ (-(dExp / 1000)) = Real.log 𝔪 := by
    have := (Real.rpow_pos_of_pos h𝔟0 (-(dExp / 1000))).ne'
    rw [rowExpTests_κ]
    field_simp
  have h2 : V ^ (-(4 : ℝ)) ≤ V ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  have h3 : (rowExpTests_κ 𝔪 𝔟)⁻¹ * V ^ (-(4 : ℝ)) ≤ 1 := by
    rw [inv_mul_le_iff₀ hκ0, mul_one]
    exact h2.trans hκ
  rw [mul_add, h1]
  linarith

/-- The three tests of (14.11) [wa:high] and (14.12) [wa:decline] along a stage: for large `𝔪` and
a fine grid, from the tests at ratio `1/4` and `Z_h ≤ 36` at the start of the stage `J`, on the
stage tests, the state after the step from a node `i` of the stage with every node up to `i` under
the stop satisfies them at ratio one; here `j₀` is at most the start of the stage or at least the
time of the node `i`. -/
theorem rowExpPath_stage (c₀ C₀ Ab B₀ Cp L₀ aρ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) (haρ : 19 ≤ aρ) (q : RowExpTests_Par)
    (hq : q.OK Ab B₀ (2 * (Ab * (2 * B₀ + 64)))) :
    ∃ Ag₁ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) (g : GridNodes n) (j₀ E CP C Δ Ag : ℝ)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (N : ℕ),
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
      (∀ j ω, (ℰ j ω).IsSymm) → Δ ≤ 1 / 4 → Ag₁ ≤ Ag → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
    ∀ (ω : GridSpace (Site l) n Ωs) (J i : ℕ), J < N → k J ≤ i → i < k (J + 1) →
      (∀ i', k J ≤ i' → i' ≤ i →
        rowExpTests_stop q j₀ E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g ℰ k ω i') →
      ω ∈ rowExpTests_set q j₀ E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g k
        (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ℰ J →
      (j₀ ≤ gridTime g (k J) ∨ gridTime g i ≤ j₀) →
      RowLine (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω (k J)) 𝔪 l q.DS
        (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k J))) q.δ
        (zetaRamp q.ζm (gridTime g (k J)) (gridTime g (k J))) q.b q.τ j₀ (gridTime g (k J))
        (1 / 4) →
      rowExpPath_high q 𝔟 (gridTime g (k J))
        (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω (k J)) (gridTime g (k J)) ≤ 36 →
      ∃ ν ν' : Site l → ℂ,
        stageRootE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i = some ν ∧
        baseStep (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ))
          (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν = some ν' ∧
        RowLine (baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν') 𝔪 l q.DS
          (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (i + 1))) q.δ
          (zetaRamp q.ζm (gridTime g (k J)) (gridTime g (i + 1))) q.b q.τ j₀ (gridTime g (i + 1))
          1 := by
  obtain ⟨Cd, A, c, kk, hCd, hA, hc, hat⟩ := rowExpTests_at c₀ C₀ Ab B₀ Cp hc₀ hC₀ hAb hB₀ hCp q hq
  have hDS := hq.DS_nonneg
  obtain ⟨Ag₀, V₀, hAg₀, hmeshF⟩ := rowExpStep_mesh hCd hA (DS := q.DS) (aρ := aρ) (c := 8 * c) hDS
    (by linarith) (by linarith) kk
  refine ⟨Ag₀, ?_⟩
  set G := 243 / 2 * Real.exp (288 / q.b) + 1 with hG
  have hG0 : 0 ≤ G := by positivity
  filter_upwards [hat, eventually_ge_atTop V₀, eventually_ge_atTop (3 : ℝ),
    rowExpTests_small Ab (dExp / 1000) (1 / 8) (by linarith) (by norm_num [dExp]) (by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 37 + 2 * L₀ * G + 1)]
    with 𝔪 hnode h𝔪V₀ h𝔪3 hsmall hΛ
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs g j₀ E CP C Δ Ag ℰ k N hdiv hs hΔ hAg
    hmesh ω J i hJN hJi hiJ hstop htest hj₀ hstart hstart36
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hk : StrictMono k := hdiv.1
  have hin : i < n := by
    have h1 : k (J + 1) ≤ k N := hk.monotone (by omega)
    have h2 := hdiv.2.1
    omega
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h0
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h0) (show (0 : ℝ) ≤ Ab by linarith)
    linarith
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hl2 : 𝔪 ^ 64 ≤ V := by
    have := pow_le_pow_left₀ (by positivity) hl32 2
    rwa [← pow_mul] at this
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl2
  have hV1 : 1 ≤ V := h𝔪1.trans h𝔪V
  have hV0 : 0 < V := by linarith
  have hmesh0 : 0 ≤ g.mesh := (passDiagPath_time_step g 0).1.trans (passDiagPath_time_step g 0).2
  obtain ⟨m1, m2, m3, m4⟩ := hmeshF V g.mesh Ag hV1 (h𝔪V₀.trans h𝔪V) hAg hmesh0 hmesh
  have hV2 : V ^ (-(2 : ℝ)) ≤ 1 / 9 := by
    rw [Real.rpow_neg hV0.le, Real.rpow_two, one_div]
    refine inv_anti₀ (by norm_num) ?_
    nlinarith [h𝔪3.trans h𝔪V]
  have hV4 : V ^ (-(4 : ℝ)) ≤ 1 / 9 :=
    (Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)).trans hV2
  obtain ⟨hκ0, hκ1⟩ := rowExpTests_κ_mem h𝔪3 h𝔟1.le
  obtain ⟨hκ2, hκ3⟩ := rp_kappa h𝔪3 h𝔟1.le h𝔟2 hl2
  set ρ := V ^ (-aρ) with hρ
  set sF := gridTime g (k J) with hsF
  set OK := rowExpTests_stop q j₀ E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k with hOK
  have hbstop : i + 1 ≤ k J + stageStop (OK ω) k J := by
    have h3 := (stepTestProb_lt_stop_iff (OK ω) k J (r := i - k J) (by omega)).2
      fun r' hr' => hstop _ (Nat.le_add_right _ _) (by omega)
    omega
  obtain ⟨htimes, hT⟩ := stb_stage (l := l) g hdiv hJN h𝔟1.le h𝔪1 hl2
  set X : ℕ → RespData l := fun r => stageDataE E 𝔪 𝔟 ρ m g ℰ k ω r with hXdef
  set O1 := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (rowExpTests_X1 q 𝔪 𝔟 m.im sF) with hO1
  set O2 := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (rowExpTests_X2 q j₀ 𝔪 𝔟 m.im sF) with hO2
  set O3 := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (rowExpTests_X3 q 𝔪 𝔟 m.im sF) with hO3
  -- the step from every node up to `i`
  have hstepAt : ∀ r, k J ≤ r → r ≤ i → ∃ ν ν' : Site l → ℂ,
      stageRootE E 𝔪 𝔟 ρ m g ℰ k ω r = some ν ∧
      baseStep (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) ρ
        (gridX g (1 / 𝔪) (r + 1) ω, gridTime g (r + 1)) ν = some ν' ∧
      let S' := baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) (r + 1) ω, gridTime g (r + 1)) ν'
      RootState (X r) ∧ RootState S' ∧
      (∀ x, rowExpPath_row q 𝔟 sF S' (gridTime g (r + 1)) x ≤
        rowExpPath_row q 𝔟 sF (X r) (gridTime g r) x + (gridTime g (r + 1) - gridTime g r) *
          (-151 * rowExpPath_row q 𝔟 sF (X r) (gridTime g r) x + 10) +
          rowExpPath_inc (1 / 𝔪) g ω O1 r x) ∧
      (j₀ ≤ sF → ∀ x, rowExpPath_fourth q j₀ 𝔪 𝔟 sF S' (gridTime g (r + 1)) x ≤
        rowExpPath_fourth q j₀ 𝔪 𝔟 sF (X r) (gridTime g r) x +
          (gridTime g (r + 1) - gridTime g r) *
          (-300 * rowExpPath_fourth q j₀ 𝔪 𝔟 sF (X r) (gridTime g r) x + 50) +
          rowExpPath_inc (1 / 𝔪) g ω O2 r x) ∧
      (∀ x, (rowExpPath_high q 𝔟 sF S' (gridTime g (r + 1)) -
          rowExpPath_high q 𝔟 sF (X r) (gridTime g r)) /
          (1 + rowExpPath_high q 𝔟 sF (X r) (gridTime g r)) ≤
        (gridTime g (r + 1) - gridTime g r) * G + (rowExpTests_κ 𝔪 𝔟)⁻¹ *
          rowExpPath_inc (1 / 𝔪) g ω O3 r x) ∧
      (gridTime g r ≤ j₀ → j₀ ≤ gridTime g (r + 1) → ∀ x,
        rowExpPath_fourth q j₀ 𝔪 𝔟 sF S' (gridTime g (r + 1)) x ≤ 1) := by
    intro r hr hri
    obtain ⟨ht0, ht1, -⟩ := htimes r hr (by omega)
    obtain ⟨H0, p, ν₀, ν, hN⟩ := hnode 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g j₀ E aρ CP
      C Δ ℰ k hk hs haρ hΔ ω J r hr (by omega) ht0 ht1 (hstop r hr hri)
    obtain ⟨ν', h1, h2, h3⟩ := rowExpPath_step hq hN h𝔪1 hY hr (by omega)
      (htest.1 r hr (lt_of_lt_of_le (Nat.lt_succ_of_le hri) hbstop) (by omega))
      hκ0 hκ1 hκ2 (m1.trans (hV2.trans (by norm_num)))
      (hV2.trans (by norm_num)) m2 (by rw [← mul_assoc 8 c]; exact m3)
      (by rw [← mul_assoc 8 c]; exact m4)
    exact ⟨ν₀, ν', h1, h2, h3⟩
  obtain ⟨ν, ν', hν, hstep', -, hRS', -, -, -, hfirst⟩ := hstepAt i hJi le_rfl
  refine ⟨ν, ν', hν, hstep', ?_⟩
  set S' := baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
    (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν' with hS'
  set Z : ℕ → RespData l := fun r => if r ≤ i then X r else S' with hZdef
  have hZX : ∀ r ≤ i, Z r = X r := fun r h => by simp only [hZdef, h, ↓reduceIte]
  have hZS : Z (i + 1) = S' := by
    have : ¬ i + 1 ≤ i := by omega
    simp only [hZdef, this, ↓reduceIte]
  have hZroot : ∀ r, k J ≤ r → r ≤ i + 1 → RootState (Z r) := by
    intro r h0 hr
    rcases Nat.lt_or_ge i r with h | h
    · have e : r = i + 1 := by omega
      rw [e, hZS]
      exact hRS'
    · rw [hZX r h]
      obtain ⟨-, -, -, -, h1, -⟩ := hstepAt r h0 h
      exact h1
  -- the steps in terms of the sequence of states
  have hZstep : ∀ r, k J ≤ r → r < i + 1 →
      (∀ x, rowExpPath_row q 𝔟 sF (Z (r + 1)) (gridTime g (r + 1)) x ≤
        rowExpPath_row q 𝔟 sF (Z r) (gridTime g r) x + (gridTime g (r + 1) - gridTime g r) *
          (-151 * rowExpPath_row q 𝔟 sF (Z r) (gridTime g r) x + 10) +
          rowExpPath_inc (1 / 𝔪) g ω O1 r x) ∧
      (j₀ ≤ sF → ∀ x, rowExpPath_fourth q j₀ 𝔪 𝔟 sF (Z (r + 1)) (gridTime g (r + 1)) x ≤
        rowExpPath_fourth q j₀ 𝔪 𝔟 sF (Z r) (gridTime g r) x +
          (gridTime g (r + 1) - gridTime g r) *
          (-300 * rowExpPath_fourth q j₀ 𝔪 𝔟 sF (Z r) (gridTime g r) x + 50) +
          rowExpPath_inc (1 / 𝔪) g ω O2 r x) ∧
      (∀ x, (rowExpPath_high q 𝔟 sF (Z (r + 1)) (gridTime g (r + 1)) -
          rowExpPath_high q 𝔟 sF (Z r) (gridTime g r)) /
          (1 + rowExpPath_high q 𝔟 sF (Z r) (gridTime g r)) ≤
        (gridTime g (r + 1) - gridTime g r) * G + (rowExpTests_κ 𝔪 𝔟)⁻¹ *
          rowExpPath_inc (1 / 𝔪) g ω O3 r x) := by
    intro r hr hri
    obtain ⟨νr, νr', hνr, hstr, -, -, h1, h2, h3, -⟩ := hstepAt r hr (by omega)
    have e : Z (r + 1) = baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) (r + 1) ω, gridTime g (r + 1)) νr' := by
      rcases Nat.lt_or_ge r i with h | h
      · rw [hZX (r + 1) h]
        exact (passDiagPath_next E 𝔪 𝔟 ρ m g ℰ k hk ω hr (by omega) hνr hstr).1 (by omega)
      · obtain rfl : r = i := by omega
        rw [hνr] at hν
        obtain rfl := Option.some.inj hν
        rw [hstr] at hstep'
        obtain rfl := Option.some.inj hstep'
        exact hZS
    rw [e, hZX r (by omega)]
    exact ⟨h1, h2, h3⟩
  have hh0 : ∀ r, 0 ≤ gridTime g (r + 1) - gridTime g r := fun r => (passDiagPath_time_step g r).1
  have hhM : ∀ r, gridTime g (r + 1) - gridTime g r ≤ g.mesh := fun r =>
    (passDiagPath_time_step g r).2
  have hη : 𝔟 ^ (-(dExp / 1000)) + V ^ (-(4 : ℝ)) ≤ 1 / 8 + 1 / 9 :=
    add_le_add (hsmall 𝔟 h𝔟0 h𝔪𝔟) hV4
  have hη0 : 0 ≤ 𝔟 ^ (-(dExp / 1000)) + V ^ (-(4 : ℝ)) :=
    add_nonneg (Real.rpow_nonneg h𝔟0.le _) (Real.rpow_nonneg hV0.le _)
  have hm : g.mesh ≤ 1 / 81 ^ 2 := by
    refine m1.trans ?_
    rw [Real.rpow_neg hV0.le, Real.rpow_two, one_div]
    refine inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) ?_ 2)
    calc (81 : ℝ) = 3 ^ 4 := by norm_num
      _ ≤ 𝔪 ^ 4 := pow_le_pow_left₀ (by norm_num) h𝔪3 4
      _ ≤ V := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl2
  obtain ⟨hs1, hs2⟩ := rowExpPath_of_line h𝔪0.le hstart
  have hZ0 : Z (k J) = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J) := hZX _ hJi
  have hsum : ∀ (Y : RespData l → RespData l → Matrix (Site l) (Site l) ℂ),
      Y ∈ rowExpTests_list l q j₀ 𝔪 𝔟 m.im sF → ∀ x r s, k J ≤ r → r ≤ s → s ≤ i + 1 →
      ∑ t ∈ Finset.Ico r s, rowExpPath_inc (1 / 𝔪) g ω (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J Y) t x ≤
        𝔟 ^ (-(dExp / 1000)) + V ^ (-(4 : ℝ)) := fun Y hYm x r s h1 h2 h3 =>
    rowExpPath_sum htest hYm h1 h2 (h3.trans hbstop) x
  refine rowExpPath_line h𝔪0.le ?_ (fun x => ?_) fun hj x => ?_
  · -- `Z_h`
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have h1 := rowExpPath_log (G := G) (T := 2 * L₀) (W := Real.log 𝔪 + 1) (a₀ := k J)
      (b₀ := i + 1) (z := fun r => rowExpPath_high q 𝔟 sF (Z r) (gridTime g r))
      (h := fun r => gridTime g (r + 1) - gridTime g r)
      (w := fun r => (rowExpTests_κ 𝔪 𝔟)⁻¹ * rowExpPath_inc (1 / 𝔪) g ω O3 r x) hG0
      (fun r h1 h2 => (rowExpPath_nonneg (j₀ := j₀) (hZroot r h1 h2) h𝔪0.le x).2.2)
      (fun r h1 h2 => (hZstep r h1 h2).2.2 x) (by
        rw [Finset.sum_Ico_sub (fun r => gridTime g r) (by omega)]
        have := stb_time_mono g (show i + 1 ≤ k (J + 1) by omega)
        linarith) (by
        rw [← Finset.mul_sum]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hκ0.le)) hκ3
        exact hsum _ (by simp [rowExpTests_list]) x _ _ le_rfl (by omega) le_rfl) (by omega)
    simp only [hZS, hZ0] at h1
    have hz0 : 0 ≤ rowExpPath_high q 𝔟 sF S' (gridTime g (i + 1)) :=
      (rowExpPath_nonneg (j₀ := j₀) hRS' h𝔪0.le x).2.2
    have hz1 : 0 ≤ rowExpPath_high q 𝔟 sF (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J))
        (gridTime g (k J)) := by
      rw [← hZ0]
      exact (rowExpPath_nonneg (j₀ := j₀) (hZroot _ le_rfl (by omega)) h𝔪0.le x).2.2
    have h2 : Real.log (1 + rowExpPath_high q 𝔟 sF (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k J))
        (gridTime g (k J))) ≤ Real.log 37 := Real.log_le_log (by linarith) (by linarith)
    have hΛ0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
    have h3 : Real.log (1 + rowExpPath_high q 𝔟 sF S' (gridTime g (i + 1))) ≤
        Real.log 𝔪 * (q.DS + 4) := by
      have h4 : Real.log 𝔪 * 2 ≤ Real.log 𝔪 * (q.DS + 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hΛ0
      linarith
    have h4 := (Real.log_le_iff_le_exp (by linarith)).1 h3
    rw [← Real.rpow_def_of_pos h𝔪0] at h4
    linarith
  · -- the row test
    have h1 := rowExpPath_decay (c := 151) (B := 10) (M := g.mesh) (a₀ := k J) (b₀ := i + 1)
      (a := fun r => rowExpPath_row q 𝔟 sF (Z r) (gridTime g r) x)
      (h := fun r => gridTime g (r + 1) - gridTime g r)
      (w := fun r => rowExpPath_inc (1 / 𝔪) g ω O1 r x) (by norm_num) (by norm_num) (by norm_num)
      hη0 hh0 hhM (fun r h1 h2 => (rowExpPath_nonneg (j₀ := j₀) (hZroot r h1 h2) h𝔪0.le x).1)
      (fun r h1 h2 => (hZstep r h1 h2).1 x)
      (fun r s h1 h2 h3 => hsum _ (by simp [rowExpTests_list]) x r s h1 h2 h3)
      (by simp only [hZ0]; exact hs1 x) (s := i + 1) (by omega) le_rfl
    simp only [hZS] at h1
    linarith
  · -- the fourth test
    rcases hj₀ with hj' | hj'
    · have h1 := rowExpPath_decay (c := 300) (B := 50) (M := g.mesh) (a₀ := k J) (b₀ := i + 1)
        (a := fun r => rowExpPath_fourth q j₀ 𝔪 𝔟 sF (Z r) (gridTime g r) x)
        (h := fun r => gridTime g (r + 1) - gridTime g r)
        (w := fun r => rowExpPath_inc (1 / 𝔪) g ω O2 r x) (by norm_num) (by norm_num)
        (by norm_num) hη0 hh0 hhM
        (fun r h1 h2 => (rowExpPath_nonneg (hZroot r h1 h2) h𝔪0.le x).2.1)
        (fun r h1 h2 => (hZstep r h1 h2).2.1 hj' x)
        (fun r s h1 h2 h3 => hsum _ (by simp [rowExpTests_list]) x r s h1 h2 h3)
        (by simp only [hZ0]; exact hs2 hj' x) (s := i + 1) (by omega) le_rfl
      simp only [hZS] at h1
      linarith
    · exact hfirst hj' hj x

end Anderson2D.Stage
