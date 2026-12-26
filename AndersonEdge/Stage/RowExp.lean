module

public import AndersonEdge.Stage.RowExpTests
public import AndersonEdge.Stage.StageStart
public import AndersonEdge.Stage.StartEvent
public import Anderson2D.Stage.RowExp

/-!
# The exponential rows along the warm stage at the edge (§18.2 [inw:12.2])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

/-! ### One step of the states along a branch -/

section Shift

variable {l : ℕ} [NeZero l] {𝔪 γ L Y E : ℝ} {H0 : Matrix (Site l) (Site l) ℂ}
  {ν ν' : (Site l → ℝ) × ℝ → Site l → ℂ} {p p' : (Site l → ℝ) × ℝ} {r : ℝ}

/-- The state along the branch at the variance `γ` is that of the variance `1/𝔪` at the shifted
time. -/
private theorem rx_branch (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hL : L = Real.log (1 / (𝔪 * γ)))
    (hν : ∀ y, ν y = ν' (y.1, y.2 + L)) (y : (Site l → ℝ) × ℝ) :
    baseBranch H0 E 𝔪 γ Y ν y =
      Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) Y ν' (y.1, y.2 + L) := by
  unfold baseBranch Anderson2D.Stage.baseBranch
  rw [hν y, hL]
  exact baseData_shift h𝔪 hγ H0 E Y y.1 y.2 _

/-- The column functional at the variance `γ` is that of the variance `1/𝔪` shifted in time. -/
private theorem rx_column (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hL : L = Real.log (1 / (𝔪 * γ)))
    (hν : ∀ y, ν y = ν' (y.1, y.2 + L)) (δ ζ b τ : ℝ) (rr : Site l → Site l → ℝ) (q : ℕ)
    {T T' : ℝ → ℝ} (hT : ∀ t, T' (t + L) = T t) (s : ℝ) (x : Site l) :
    rowExpColumn_F H0 E 𝔪 γ Y ν δ ζ b τ rr q T s x = fun y =>
      Anderson2D.Stage.rowExpColumn_F H0 E (1 / 𝔪) Y ν' δ ζ b τ rr q T' (s + L) x
        (y.1, y.2 + L) := by
  funext y
  have hw : rowExpColumn_wt δ ζ b τ rr (s + L) (y.2 + L) x =
      rowExpColumn_wt δ ζ b τ rr s y.2 x :=
    funext fun z => by simp only [rowExpColumn_wt, add_sub_add_right_eq_sub]
  unfold rowExpColumn_F Anderson2D.Stage.rowExpColumn_F
  rw [rx_branch h𝔪 hγ hL hν y]
  dsimp only
  rw [hT, hw]

/-- `Z_h` at the variance `γ` is that of the variance `1/𝔪` shifted in time. -/
private theorem rx_high (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hL : L = Real.log (1 / (𝔪 * γ)))
    (hν : ∀ y, ν y = ν' (y.1, y.2 + L)) (δ ζ b : ℝ) (rr : Site l → Site l → ℝ) (s : ℝ) :
    rowExpHigh_F H0 E 𝔪 γ Y ν δ ζ b rr s = fun y =>
      Anderson2D.Stage.rowExpHigh_F H0 E (1 / 𝔪) Y ν' δ ζ b rr (s + L) (y.1, y.2 + L) := by
  funext y
  have hw : rowExpHigh_wt δ ζ b rr (s + L) (y.2 + L) = rowExpHigh_wt δ ζ b rr s y.2 :=
    funext fun x => funext fun z => by simp only [rowExpHigh_wt, add_sub_add_right_eq_sub]
  unfold rowExpHigh_F Anderson2D.Stage.rowExpHigh_F
  rw [rx_branch h𝔪 hγ hL hν y]
  dsimp only
  rw [hw]

/-- The branch at the variance `γ`, moved in time, is a branch at the variance `1/𝔪`. -/
private theorem rx_isBranch (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hγ𝔪 : γ * 𝔪 ≤ 1)
    (hL : L = Real.log (1 / (𝔪 * γ)))
    (h : IsBranch' H0 E γ ν {x | ‖x.1 - p.1‖ + |x.2 - p.2| < r}) :
    IsBranch' H0 E (1 / 𝔪) (fun y => ν (y.1, y.2 - L))
      {x | ‖x.1 - p.1‖ + |x.2 - (p.2 + L)| < r} := by
  have hm : Set.MapsTo (fun y : (Site l → ℝ) × ℝ => (y.1, y.2 - L))
      {x | ‖x.1 - p.1‖ + |x.2 - (p.2 + L)| < r} {x | ‖x.1 - p.1‖ + |x.2 - p.2| < r} := by
    intro y hy
    change ‖y.1 - p.1‖ + |y.2 - L - p.2| < r
    rw [sub_sub, add_comm L]
    exact hy
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_, fun y hy => ?_⟩
  · exact h2.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn hm
  · have h4 := h3 _ (hm hy)
    have h5 := (remVar_shift h𝔪 hγ hγ𝔪 (y.2 - L)).2
    rw [← hL, sub_add_cancel] at h5
    rw [h5] at h4
    exact h4

/-- The state along a branch at the variance `γ` is a positive solution. -/
private theorem rx_rootState (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hγ𝔪 : γ * 𝔪 ≤ 1) (hY : 0 < Y)
    (hRS : RealSym H0) (h : IsBranch' H0 E γ ν {x | ‖x.1 - p.1‖ + |x.2 - p.2| < r})
    (hp' : ‖p'.1 - p.1‖ + |p'.2 - p.2| < r) : RootState (baseBranch H0 E 𝔪 γ Y ν p') := by
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / (𝔪 * γ)) := ⟨_, rfl⟩
  have hν : ∀ y : (Site l → ℝ) × ℝ, ν y = (fun z => ν (z.1, z.2 - L)) (y.1, y.2 + L) :=
    fun y => by simp only [add_sub_cancel_right, Prod.mk.eta]
  rw [rx_branch (ν' := fun z => ν (z.1, z.2 - L)) h𝔪 hγ hL hν p']
  refine rowExpHigh_rootState hRS (by positivity) hY (rx_isBranch h𝔪 hγ hγ𝔪 hL h) ?_
  change ‖p'.1 - p.1‖ + |p'.2 + L - (p.2 + L)| < r
  rwa [add_sub_add_right_eq_sub]

/-- The row and fourth functionals of (18.1) [eq:W19] with the lengths of a later point of the
branch are at most the column functionals with the lengths of the earlier point. -/
private theorem rx_step_column (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hγ𝔪 : γ * 𝔪 ≤ 1) (hY : 0 < Y)
    (hRS : RealSym H0) (h : IsBranch' H0 E γ ν {x | ‖x.1 - p.1‖ + |x.2 - p.2| < r})
    (hp' : ‖p'.1 - p.1‖ + |p'.2 - p.2| < r) {δ ζm sF s₀ 𝔟 b τ : ℝ} (hτ : 0 ≤ τ) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) (hζ : 0 ≤ ζm) (hs : p.2 ≤ p'.2) (hR : 0 < capLen 𝔟 s₀ p'.2) {T : ℝ → ℝ}
    (hT : 0 < T p'.2) (x : Site l) :
    let d' := baseBranch H0 E 𝔪 γ Y ν p'
    let w' : Site l → ℝ := fun z =>
      rowWt δ (zetaRamp ζm sF p'.2) b τ (rDist d' (capLen 𝔟 s₀ p'.2) x z)
    let rr := rDist (baseBranch H0 E 𝔪 γ Y ν p) (capLen 𝔟 s₀ p.2)
    ∑ z, w' z ^ 2 * d'.P x z ≤
        rowExpColumn_F H0 E 𝔪 γ Y ν δ (zetaRamp ζm sF p.2) b τ rr 1 (fun _ => 1) p.2 x p' ∧
      ∑ z, d'.mass z * w' z ^ 4 * d'.D x z ^ 2 ≤
        T p'.2 * rowExpColumn_F H0 E 𝔪 γ Y ν δ (zetaRamp ζm sF p.2) b τ rr 2 T p.2 x p' := by
  intro d' w' rr
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / (𝔪 * γ)) := ⟨_, rfl⟩
  obtain ⟨ν', hν'⟩ : ∃ ν' : (Site l → ℝ) × ℝ → Site l → ℂ, ν' = fun z => ν (z.1, z.2 - L) :=
    ⟨_, rfl⟩
  have hν : ∀ y : (Site l → ℝ) × ℝ, ν y = ν' (y.1, y.2 + L) :=
    fun y => by simp only [hν', add_sub_cancel_right, Prod.mk.eta]
  have hB := rx_isBranch h𝔪 hγ hγ𝔪 hL h
  rw [← hν'] at hB
  have hp'W : ((p'.1, p'.2 + L) : (Site l → ℝ) × ℝ) ∈
      {x : (Site l → ℝ) × ℝ | ‖x.1 - p.1‖ + |x.2 - (p.2 + L)| < r} := by
    change ‖p'.1 - p.1‖ + |p'.2 + L - (p.2 + L)| < r
    rwa [add_sub_add_right_eq_sub]
  have hz : ∀ s, zetaRamp ζm (sF + L) (s + L) = zetaRamp ζm sF s := fun s => by
    unfold zetaRamp
    rw [add_sub_add_right_eq_sub]
  have hc : ∀ s, capLen 𝔟 (s₀ + L) (s + L) = capLen 𝔟 s₀ s := fun s => by
    unfold capLen
    rw [add_sub_add_right_eq_sub]
  have h1 := rowExpColumn_step (p := (p.1, p.2 + L)) (p' := (p'.1, p'.2 + L)) (ζm := ζm)
    (sF := sF + L) (s₀ := s₀ + L) (𝔟 := 𝔟) (b := b) (τ := τ) (δ := δ) (γ := 1 / 𝔪) (Y := Y)
    hRS (by positivity) hY hB hp'W hτ hb hδ hζ (show p.2 + L ≤ p'.2 + L by linarith)
    (show 0 < capLen 𝔟 (s₀ + L) (p'.2 + L) by rw [hc]; exact hR) (T := fun t => T (t - L))
    (show 0 < T (p'.2 + L - L) by rw [add_sub_cancel_right]; exact hT) x
  have e1 : ∀ y : (Site l → ℝ) × ℝ, Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) Y ν' (y.1, y.2 + L) =
      baseBranch H0 E 𝔪 γ Y ν y := fun y => (rx_branch h𝔪 hγ hL hν y).symm
  dsimp only at h1
  simp only [e1, hz, hc, add_sub_cancel_right] at h1
  have e2 := rx_column (H0 := H0) (E := E) (Y := Y) h𝔪 hγ hL hν δ (zetaRamp ζm sF p.2) b τ rr 1
    (T := fun _ => 1) (T' := fun _ => 1) (fun _ => rfl) p.2 x
  have e3 := rx_column (H0 := H0) (E := E) (Y := Y) h𝔪 hγ hL hν δ (zetaRamp ζm sF p.2) b τ rr 2
    (T := T) (T' := fun t => T (t - L)) (fun t => by simp only [add_sub_cancel_right]) p.2 x
  rw [e2, e3]
  exact h1

/-- `Z_h` with the lengths of a later point of the branch is at most the functional with the
lengths of the earlier point. -/
private theorem rx_step_high (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hY : 0 < Y) {δ ζm sF s₀ 𝔟 b : ℝ}
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζm) (hs : p.2 ≤ p'.2) :
    rowExpHigh_Z (baseBranch H0 E 𝔪 γ Y ν p') (fun x z => rowH δ (zetaRamp ζm sF p'.2) b
        (rDist (baseBranch H0 E 𝔪 γ Y ν p') (capLen 𝔟 s₀ p'.2) x z)) ≤
      rowExpHigh_F H0 E 𝔪 γ Y ν δ (zetaRamp ζm sF p.2) b
        (rDist (baseBranch H0 E 𝔪 γ Y ν p) (capLen 𝔟 s₀ p.2)) p.2 p' := by
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / (𝔪 * γ)) := ⟨_, rfl⟩
  obtain ⟨ν', hν'⟩ : ∃ ν' : (Site l → ℝ) × ℝ → Site l → ℂ, ν' = fun z => ν (z.1, z.2 - L) :=
    ⟨_, rfl⟩
  have hν : ∀ y : (Site l → ℝ) × ℝ, ν y = ν' (y.1, y.2 + L) :=
    fun y => by simp only [hν', add_sub_cancel_right, Prod.mk.eta]
  have hz : ∀ s, zetaRamp ζm (sF + L) (s + L) = zetaRamp ζm sF s := fun s => by
    unfold zetaRamp
    rw [add_sub_add_right_eq_sub]
  have hc : ∀ s, capLen 𝔟 (s₀ + L) (s + L) = capLen 𝔟 s₀ s := fun s => by
    unfold capLen
    rw [add_sub_add_right_eq_sub]
  have h1 := rowExpHigh_step (H0 := H0) (E := E) (ν := ν') (p := (p.1, p.2 + L))
    (p' := (p'.1, p'.2 + L)) (ζm := ζm) (sF := sF + L) (s₀ := s₀ + L) (𝔟 := 𝔟) (b := b) (δ := δ)
    (γ := 1 / 𝔪) (Y := Y) (by positivity) hY hb hδ hζ (show p.2 + L ≤ p'.2 + L by linarith)
  have e1 : ∀ y : (Site l → ℝ) × ℝ, Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) Y ν' (y.1, y.2 + L) =
      baseBranch H0 E 𝔪 γ Y ν y := fun y => (rx_branch h𝔪 hγ hL hν y).symm
  dsimp only at h1
  simp only [e1, hz, hc] at h1
  have e2 := rx_high (H0 := H0) (E := E) (Y := Y) h𝔪 hγ hL hν δ (zetaRamp ζm sF p.2) b
    (rDist (baseBranch H0 E 𝔪 γ Y ν p) (capLen 𝔟 s₀ p.2)) p.2
  rw [e2]
  exact h1

end Shift

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- One step of the three functionals from a node before the stop of the stage `J`: with a draw in
its range and the sizes of a fine grid, the root continues along the step, and after it the row and
the fourth functionals have the drifts `−151` and `−300` of (18.1) [eq:W19] and the increment of
`Z_h` relative to `1 + Z_h` has a bounded drift; when `j₀` lies in the step the fourth functional
is at most one after it. -/
theorem rowExpPath_step {q : RowExpTests_Par} {Ab B₀ a : ℝ} (hq : q.OK Ab B₀ a)
    {j₀ E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {K r : ℝ}
    {ω : GridSpace (Site l) n Ωs} {J i : ℕ} {H0 : Matrix (Site l) (Site l) ℂ}
    {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    (h : RowExpTests_At q j₀ E 𝔪 γ 𝔟 ρ m g ℰ k K r ω J i H0 p ν₀ ν) (h𝔪 : 1 ≤ 𝔪) (hγ : 0 < γ)
    (hγ𝔪 : γ * 𝔪 ≤ 1) (hY : 0 < m.im)
    (hJi : k J ≤ i) (hin : i < n)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ)))
    (hκ0 : 0 < rowExpTests_κ 𝔪 𝔟) (hκ1 : rowExpTests_κ 𝔪 𝔟 ≤ 1)
    (hκ2 : ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) ≤ rowExpTests_κ 𝔪 𝔟) (hmesh1 : g.mesh ≤ 1)
    (hV2 : ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) ≤ 1 / 8) (hr : 2 * g.mesh ^ (5 / 12 : ℝ) < r)
    (hrem : 2 * (2 + (l : ℝ) ^ 2) * (8 * K) * g.mesh ^ (1 / 4 : ℝ) ≤ ((l : ℝ) ^ 2) ^ (-(2 : ℝ)))
    (hinc : 8 * K * (2 * g.mesh ^ (5 / 12 : ℝ)) ≤ ((l : ℝ) ^ 2) ^ (-(2 : ℝ))) :
    let S := stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i
    let s := gridTime g i
    let s' := gridTime g (i + 1)
    let sF := gridTime g (k J)
    ∃ ν' : Site l → ℂ, stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = some ν₀ ∧
      baseStep (stageBaseE m.im ℰ ω (J + 1)) E γ ρ
        (gridX g γ (i + 1) ω, s') ν₀ = some ν' ∧
      let S' := baseData (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m.im
        (gridX g γ (i + 1) ω, s') ν'
      RootState S ∧ RootState S' ∧
      (∀ x, rowExpPath_row q 𝔟 sF S' s' x ≤ rowExpPath_row q 𝔟 sF S s x +
        (s' - s) * (-151 * rowExpPath_row q 𝔟 sF S s x + 10) + rowExpPath_inc γ g ω
          (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (rowExpTests_X1 q γ 𝔟 m.im sF)) i x) ∧
      (j₀ ≤ sF → ∀ x, rowExpPath_fourth q j₀ 𝔪 𝔟 sF S' s' x ≤ rowExpPath_fourth q j₀ 𝔪 𝔟 sF S s x +
        (s' - s) * (-300 * rowExpPath_fourth q j₀ 𝔪 𝔟 sF S s x + 50) + rowExpPath_inc γ g ω
          (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (rowExpTests_X2 q j₀ 𝔪 γ 𝔟 m.im sF)) i x) ∧
      (∀ x, (rowExpPath_high q 𝔟 sF S' s' - rowExpPath_high q 𝔟 sF S s) /
          (1 + rowExpPath_high q 𝔟 sF S s) ≤
        (s' - s) * (243 / 2 * Real.exp (288 / q.b) + 1) + (rowExpTests_κ 𝔪 𝔟)⁻¹ *
          rowExpPath_inc γ g ω
            (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (rowExpTests_X3 q 𝔪 γ 𝔟 m.im sF)) i x) ∧
      (s ≤ j₀ → j₀ ≤ s' → ∀ x, rowExpPath_fourth q j₀ 𝔪 𝔟 sF S' s' x ≤ 1) := by
  intro S s s' sF
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ1 : γ ≤ 1 := le_trans (le_mul_of_one_le_right hγ.le h𝔪) hγ𝔪
  obtain ⟨hh0, hhm⟩ := passDiagPath_time_step g i
  have hpt := h.point
  set W : Set ((Site l → ℝ) × ℝ) := {x | ‖x.1 - p.1‖ + |x.2 - p.2| < r} with hW
  set p' : (Site l → ℝ) × ℝ := (gridX g γ (i + 1) ω, s') with hp'
  have hsize := (rowExpStep_size g hγ hγ1 hmesh1 ω hin hdraw).2
  have hdist : ‖p'.1 - p.1‖ + |p'.2 - p.2| ≤ 2 * g.mesh ^ (5 / 12 : ℝ) := by rw [hpt]; exact hsize
  have hp'W : p' ∈ W := hdist.trans_lt hr
  have hpW : p ∈ W := h.mem
  obtain ⟨hWo, hWc, -⟩ := be_W p r
  have hK0 : 0 ≤ K := h.high_cap.1
  have hV0 : 0 ≤ ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hss : p.2 ≤ p'.2 := by rw [hpt]; exact sub_nonneg.1 hh0
  have hp2 : p.2 = s := by rw [hpt]
  have hSd : S = baseBranch H0 E 𝔪 γ m.im ν p := h.data
  have hRS : RootState (baseBranch H0 E 𝔪 γ m.im ν p) :=
    rx_rootState h𝔪0 hγ hγ𝔪 hY h.realSym h.branch hpW
  have hRS' : RootState (baseBranch H0 E 𝔪 γ m.im ν p') :=
    rx_rootState h𝔪0 hγ hγ𝔪 hY h.realSym h.branch hp'W
  have hstep := h.step p' hp'W
  rw [h.base] at hstep
  refine ⟨ν p', h.root, hstep, ?_⟩
  rw [← h.base]
  intro S'
  have hS' : S' = baseBranch H0 E 𝔪 γ m.im ν p' := rfl
  have hR' : 0 < capLen 𝔟 (dExp * Real.log 𝔟) p'.2 := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hB4 : ∀ t, 0 < rowB4 𝔪 j₀ t := rowExpPath_B4_pos h𝔪0.le j₀
  -- the functionals at the two states
  have e1 : ∀ x, rowExpTests_row q H0 E 𝔪 γ 𝔟 m.im sF ν p x p = rowExpPath_row q 𝔟 sF S s x := by
    intro x
    unfold rowExpTests_row rowExpColumn_F rowExpPath_row
    rw [rowExpColumn_wt_self, div_one, rowExpWeight_colY_row hRS, hSd, ← hp2]
  have e2 : ∀ x, rowExpTests_fourth q j₀ H0 E 𝔪 γ 𝔟 m.im sF ν p x p =
      rowExpPath_fourth q j₀ 𝔪 𝔟 sF S s x := by
    intro x
    unfold rowExpTests_fourth rowExpColumn_F rowExpPath_fourth
    rw [rowExpColumn_wt_self, rowExpWeight_colY_fourth hRS, hSd, ← hp2]
  have e3 : rowExpTests_high q H0 E 𝔪 γ 𝔟 m.im sF ν p p = rowExpPath_high q 𝔟 sF S s := by
    have hw : rowExpHigh_wt q.δ (zetaRamp q.ζm sF p.2) q.b
        (rDist (baseBranch H0 E 𝔪 γ m.im ν p) (capLen 𝔟 (dExp * Real.log 𝔟) p.2)) p.2 p.2 =
        fun x z => rowH q.δ (zetaRamp q.ζm sF p.2) q.b
          (rDist (baseBranch H0 E 𝔪 γ m.im ν p) (capLen 𝔟 (dExp * Real.log 𝔟) p.2) x z) :=
      funext fun x => funext fun z => rowExpHigh_wt_self _ _ _ _ _ _ _
    unfold rowExpTests_high rowExpHigh_F rowExpPath_high
    rw [hw, hSd, ← hp2]
  have f12 := fun x => rx_step_column (𝔪 := 𝔪) (γ := γ) (Y := m.im) (p := p) (p' := p')
    (ζm := q.ζm) (sF := sF) (s₀ := dExp * Real.log 𝔟) (𝔟 := 𝔟) (b := q.b) (τ := q.τ)
    (δ := q.δ) h𝔪0 hγ hγ𝔪 hY h.realSym h.branch hp'W hq.τ_pos.le hq.b_pos.le hq.δ_pos.le
    hq.ζm_pos.le hss hR' (T := rowB4 𝔪 j₀) (hB4 _) x
  have f1 : ∀ x, rowExpPath_row q 𝔟 sF S' s' x ≤
      rowExpTests_row q H0 E 𝔪 γ 𝔟 m.im sF ν p x p' := fun x => (f12 x).1
  have f2 : ∀ x, rowExpPath_fourth q j₀ 𝔪 𝔟 sF S' s' x ≤
      rowExpTests_fourth q j₀ H0 E 𝔪 γ 𝔟 m.im sF ν p x p' := fun x => by
    have h1 := (f12 x).2
    have h2 : rowExpPath_fourth q j₀ 𝔪 𝔟 sF S' s' x * rowB4 𝔪 j₀ p'.2 ≤
        rowB4 𝔪 j₀ p'.2 * rowExpTests_fourth q j₀ H0 E 𝔪 γ 𝔟 m.im sF ν p x p' := by
      unfold rowExpPath_fourth
      rw [div_mul_cancel₀ _ (hB4 _).ne']
      exact h1
    rw [mul_comm] at h2
    exact le_of_mul_le_mul_left h2 (hB4 _)
  have f3 : rowExpPath_high q 𝔟 sF S' s' ≤ rowExpTests_high q H0 E 𝔪 γ 𝔟 m.im sF ν p p' :=
    rx_step_high h𝔪0 hγ hY hq.b_pos.le hq.δ_pos.le hq.ζm_pos.le hss
  have hpW' : ((gridX g γ i ω, gridTime g i) : (Site l → ℝ) × ℝ) ∈ W := by
    rw [← hpt]; exact hpW
  -- the expansion of a functional
  have hexp : ∀ (f : (Site l → ℝ) × ℝ → ℝ), branchStep_cap W f (8 * K) →
      ∀ (F : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ) (x : Site l),
      (∀ Z, F i Z x x = ((f (Z, p.2) : ℝ) : ℂ)) →
      f p' ≤ f p + (s' - s) * ((gen γ (fun y => ((f y : ℝ) : ℂ)) p).re +
        ((l : ℝ) ^ 2) ^ (-(2 : ℝ))) + rowExpPath_inc γ g ω F i x := by
    intro f hf F x hF
    have h1 := rowExpStep_step g hγ hγ1 hmesh1 ω hin hdraw hWo hWc hf hpW' hp'W (F i) x
      (fun Z => by rw [hF Z, hp2])
    rw [← hpt] at h1
    refine h1.trans ?_
    unfold rowExpPath_inc
    have h2 := mul_le_mul_of_nonneg_left hrem hh0
    have h3 : (s' - s) * ((gen γ (fun y => ((f y : ℝ) : ℂ)) p).re +
        2 * (2 + (l : ℝ) ^ 2) * (8 * K) * g.mesh ^ (1 / 4 : ℝ)) ≤
        (s' - s) * ((gen γ (fun y => ((f y : ℝ) : ℂ)) p).re +
          ((l : ℝ) ^ 2) ^ (-(2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hh0
    linarith
  refine ⟨by rw [hSd]; exact hRS, hRS', fun x => ?_, fun hj x => ?_, fun x => ?_,
    fun hj1 hj2 x => ?_⟩
  · refine (f1 x).trans ?_
    have h1 := hexp _ (be_cap_mono (h.row_cap x) (by linarith))
      (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (rowExpTests_X1 q γ 𝔟 m.im sF)) x fun Z => by
        rw [rowExpTests_obs1 h hγ h𝔪0 hY Z, diagonal_apply_eq]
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
      (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (rowExpTests_X2 q j₀ 𝔪 γ 𝔟 m.im sF)) x fun Z => by
        rw [rowExpTests_obs2 h hγ h𝔪0 hY hj Z, diagonal_apply_eq]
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
    set inc := rowExpPath_inc γ g ω
      (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (rowExpTests_X3 q 𝔪 γ 𝔟 m.im sF)) i x with hinc'
    have h1 := hexp _ hcap (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (rowExpTests_X3 q 𝔪 γ 𝔟 m.im sF)) x
      fun Z => by
        rw [rowExpTests_obs3 h hγ h𝔪0 hY Z, diagonal_apply_eq, e3]
    rw [rowExpTests_gen_mul γ c _ hWo h.high_cap hpW, Complex.re_ofReal_mul, e3] at h1
    have h2 := h.high_gen
    set G := 243 / 2 * Real.exp (288 / q.b) with hG
    have hG0 : 0 ≤ G := by positivity
    have hcκ : c ≤ κ := mul_le_of_le_one_right hκ0.le hz1
    have h3 : c * rowExpPath_high q 𝔟 sF S' s' ≤
        c * z₀ + (s' - s) * (κ * (G + 1)) + inc := by
      refine (mul_le_mul_of_nonneg_left f3 hc0.le).trans (h1.trans ?_)
      have h4 : c * (gen γ (fun y =>
          ((rowExpTests_high q H0 E 𝔪 γ 𝔟 m.im sF ν p y : ℝ) : ℂ)) p).re +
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

/-- The increments of an observable of the stage tests sum to at most `tol + tol_χ` on every
interval of nodes of the stage before the stop. -/
private theorem rx_sum {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {OK : GridSpace (Site l) n Ωs → ℕ → Prop}
    {obs : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)} {tol tolχ : ℝ}
    {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (h : StageTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k OK obs obs tol tolχ ω j)
    {X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ} (hX : X ∈ obs) {a b : ℕ}
    (ha : k j ≤ a) (hab : a ≤ b) (hb : b ≤ k j + stageStop (OK ω) k j) (x : Site l) :
    ∑ r ∈ Finset.Ico a b,
      rowExpPath_inc γ g ω (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j X) r x ≤ tol + tolχ := by
  have h1 := h.2.1 X hX a b ha hab hb
  have h2 := h.2.2 X hX a b ha hab hb x x
  set F := stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j X with hF
  have eN : ∑ r ∈ Finset.Ico a b, (((Real.sqrt (g.stepVarN γ r) : ℝ) : ℂ) *
      ∑ y, ((drawAt ω r y : ℝ) : ℂ) *
        fderiv ℝ (fun Z => F r Z x x) (gridX g γ r ω) (Pi.single y 1)).re =
      (gridPrimitive g γ F ω a b x x).re := by
    unfold gridPrimitive
    rw [Matrix.sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, of_apply]
  simp only [rowExpPath_inc]
  rw [Finset.sum_add_distrib, eN, ← Complex.re_sum]
  refine add_le_add ?_ ((Complex.re_le_norm _).trans h2)
  exact (Complex.re_le_norm _).trans ((rowNode_entry_le_opNorm _ x x).trans h1)

/-- The scale `κ` against the volume. -/
private theorem rx_kappa {𝔪 𝔟 V : ℝ} (h𝔪 : 3 ≤ 𝔪) (h𝔟 : 1 ≤ 𝔟) (h𝔟2 : 𝔟 ≤ 2 * 𝔪)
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

/-- The three tests of (18.1) [eq:W19] along a stage: for large `𝔪` and a fine grid, from the tests
at ratio `1/4` and `Z_h ≤ 36` at the start of the stage `J`, on the stage tests, the state after
the step from a node `i` of the stage with every node up to `i` under the stop satisfies them at
ratio one; here `j₀` is at most the start of the stage or at least the time of the node `i`. -/
theorem rowExpPath_stage (c₀ C₀ Ab B₀ Cp L₀ aρ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) (haρ : 19 ≤ aρ) (q : RowExpTests_Par)
    (hq : q.OK Ab B₀ (2 * (Ab * (2 * B₀ + 64)))) :
    ∃ Ag₁ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) (g : GridNodes n) (j₀ E CP C Δ Ag : ℝ)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (N : ℕ),
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
      (∀ j ω, (ℰ j ω).IsSymm) → Δ ≤ 1 / 4 → Ag₁ ≤ Ag → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
    ∀ (ω : GridSpace (Site l) n Ωs) (J i : ℕ), J < N → k J ≤ i → i < k (J + 1) →
      (∀ i', k J ≤ i' → i' ≤ i →
        rowExpTests_stop q j₀ E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g ℰ k ω i') →
      ω ∈ rowExpTests_set q j₀ E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g k
        (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ℰ J →
      (j₀ ≤ gridTime g (k J) ∨ gridTime g i ≤ j₀) →
      RowLine (stageDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω (k J)) 𝔪 l q.DS
        (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k J))) q.δ
        (zetaRamp q.ζm (gridTime g (k J)) (gridTime g (k J))) q.b q.τ j₀ (gridTime g (k J))
        (1 / 4) →
      rowExpPath_high q 𝔟 (gridTime g (k J))
        (stageDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω (k J)) (gridTime g (k J)) ≤ 36 →
      ∃ ν ν' : Site l → ℂ,
        stageRootE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i = some ν ∧
        baseStep (stageBaseE m.im ℰ ω (J + 1)) E γ (((l : ℝ) ^ 2) ^ (-aρ))
          (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν = some ν' ∧
        RowLine (baseData (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m.im
          (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν') 𝔪 l q.DS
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
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl63 hlB m hYlo hYhi hre n Ωs g j₀ E CP C Δ Ag ℰ k N hdiv hs hΔ
    hAg hmesh ω J i hJN hJi hiJ hstop htest hj₀ hstart hstart36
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
    have h1 : 𝔪 ^ 63 * 𝔪 ≤ γ * V * 𝔪 := mul_le_mul_of_nonneg_right hl63 h𝔪0.le
    have h2 : γ * V * 𝔪 ≤ V := by
      have h3 := mul_le_mul_of_nonneg_left hγ𝔪 (show 0 ≤ V by positivity)
      linarith
    rw [← pow_succ] at h1
    exact h1.trans h2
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
  obtain ⟨hκ2, hκ3⟩ := rx_kappa h𝔪3 h𝔟1.le h𝔟2 hl2
  set ρ := V ^ (-aρ) with hρ
  set sF := gridTime g (k J) with hsF
  set OK := rowExpTests_stop q j₀ E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k with hOK
  have hbstop : i + 1 ≤ k J + stageStop (OK ω) k J := by
    have h3 := (stepTestProb_lt_stop_iff (OK ω) k J (r := i - k J) (by omega)).2
      fun r' hr' => hstop _ (Nat.le_add_right _ _) (by omega)
    omega
  obtain ⟨htimes, hT⟩ := stb_stage (l := l) g hdiv hJN h𝔟1.le h𝔪1 hγ hl63
  set X : ℕ → RespData l := fun r => stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r with hXdef
  set O1 := stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (rowExpTests_X1 q γ 𝔟 m.im sF) with hO1
  set O2 := stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (rowExpTests_X2 q j₀ 𝔪 γ 𝔟 m.im sF) with hO2
  set O3 := stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (rowExpTests_X3 q 𝔪 γ 𝔟 m.im sF) with hO3
  -- the step from every node up to `i`
  have hstepAt : ∀ r, k J ≤ r → r ≤ i → ∃ ν ν' : Site l → ℂ,
      stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω r = some ν ∧
      baseStep (stageBaseE m.im ℰ ω (J + 1)) E γ ρ
        (gridX g γ (r + 1) ω, gridTime g (r + 1)) ν = some ν' ∧
      let S' := baseData (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m.im
        (gridX g γ (r + 1) ω, gridTime g (r + 1)) ν'
      RootState (X r) ∧ RootState S' ∧
      (∀ x, rowExpPath_row q 𝔟 sF S' (gridTime g (r + 1)) x ≤
        rowExpPath_row q 𝔟 sF (X r) (gridTime g r) x + (gridTime g (r + 1) - gridTime g r) *
          (-151 * rowExpPath_row q 𝔟 sF (X r) (gridTime g r) x + 10) +
          rowExpPath_inc γ g ω O1 r x) ∧
      (j₀ ≤ sF → ∀ x, rowExpPath_fourth q j₀ 𝔪 𝔟 sF S' (gridTime g (r + 1)) x ≤
        rowExpPath_fourth q j₀ 𝔪 𝔟 sF (X r) (gridTime g r) x +
          (gridTime g (r + 1) - gridTime g r) *
          (-300 * rowExpPath_fourth q j₀ 𝔪 𝔟 sF (X r) (gridTime g r) x + 50) +
          rowExpPath_inc γ g ω O2 r x) ∧
      (∀ x, (rowExpPath_high q 𝔟 sF S' (gridTime g (r + 1)) -
          rowExpPath_high q 𝔟 sF (X r) (gridTime g r)) /
          (1 + rowExpPath_high q 𝔟 sF (X r) (gridTime g r)) ≤
        (gridTime g (r + 1) - gridTime g r) * G + (rowExpTests_κ 𝔪 𝔟)⁻¹ *
          rowExpPath_inc γ g ω O3 r x) ∧
      (gridTime g r ≤ j₀ → j₀ ≤ gridTime g (r + 1) → ∀ x,
        rowExpPath_fourth q j₀ 𝔪 𝔟 sF S' (gridTime g (r + 1)) x ≤ 1) := by
    intro r hr hri
    obtain ⟨ht0, ht1, -⟩ := htimes r hr (by omega)
    obtain ⟨H0, p, ν₀, ν, hN⟩ := hnode γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre n Ωs g j₀
      E aρ CP C Δ ℰ k hk hs haρ hΔ ω J r hr (by omega) ht0 ht1 (hstop r hr hri)
    obtain ⟨ν', h1, h2, h3⟩ := rowExpPath_step hq hN h𝔪1 hγ hγ𝔪 hY hr (by omega)
      (htest.1 r hr (lt_of_lt_of_le (Nat.lt_succ_of_le hri) hbstop) (by omega))
      hκ0 hκ1 hκ2 (m1.trans (hV2.trans (by norm_num)))
      (hV2.trans (by norm_num)) m2 (by rw [← mul_assoc 8 c]; exact m3)
      (by rw [← mul_assoc 8 c]; exact m4)
    exact ⟨ν₀, ν', h1, h2, h3⟩
  obtain ⟨ν, ν', hν, hstep', -, hRS', -, -, -, hfirst⟩ := hstepAt i hJi le_rfl
  refine ⟨ν, ν', hν, hstep', ?_⟩
  set S' := baseData (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m.im
    (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν' with hS'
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
          rowExpPath_inc γ g ω O1 r x) ∧
      (j₀ ≤ sF → ∀ x, rowExpPath_fourth q j₀ 𝔪 𝔟 sF (Z (r + 1)) (gridTime g (r + 1)) x ≤
        rowExpPath_fourth q j₀ 𝔪 𝔟 sF (Z r) (gridTime g r) x +
          (gridTime g (r + 1) - gridTime g r) *
          (-300 * rowExpPath_fourth q j₀ 𝔪 𝔟 sF (Z r) (gridTime g r) x + 50) +
          rowExpPath_inc γ g ω O2 r x) ∧
      (∀ x, (rowExpPath_high q 𝔟 sF (Z (r + 1)) (gridTime g (r + 1)) -
          rowExpPath_high q 𝔟 sF (Z r) (gridTime g r)) /
          (1 + rowExpPath_high q 𝔟 sF (Z r) (gridTime g r)) ≤
        (gridTime g (r + 1) - gridTime g r) * G + (rowExpTests_κ 𝔪 𝔟)⁻¹ *
          rowExpPath_inc γ g ω O3 r x) := by
    intro r hr hri
    obtain ⟨νr, νr', hνr, hstr, -, -, h1, h2, h3, -⟩ := hstepAt r hr (by omega)
    have e : Z (r + 1) = baseData (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m.im
        (gridX g γ (r + 1) ω, gridTime g (r + 1)) νr' := by
      rcases Nat.lt_or_ge r i with h | h
      · rw [hZX (r + 1) h]
        exact (passDiagPath_next E 𝔪 γ 𝔟 ρ m g ℰ k hk ω hr (by omega) hνr hstr).1 (by omega)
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
  have hZ0 : Z (k J) = stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J) := hZX _ hJi
  have hsum : ∀ (Y : RespData l → RespData l → Matrix (Site l) (Site l) ℂ),
      Y ∈ rowExpTests_list l q j₀ 𝔪 γ 𝔟 m.im sF → ∀ x r s, k J ≤ r → r ≤ s → s ≤ i + 1 →
      ∑ t ∈ Finset.Ico r s, rowExpPath_inc γ g ω (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω J Y) t x ≤
        𝔟 ^ (-(dExp / 1000)) + V ^ (-(4 : ℝ)) := fun Y hYm x r s h1 h2 h3 =>
    rx_sum htest hYm h1 h2 (h3.trans hbstop) x
  refine rowExpPath_line h𝔪0.le ?_ (fun x => ?_) fun hj x => ?_
  · -- `Z_h`
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have h1 := rowExpPath_log (G := G) (T := 2 * L₀) (W := Real.log 𝔪 + 1) (a₀ := k J)
      (b₀ := i + 1) (z := fun r => rowExpPath_high q 𝔟 sF (Z r) (gridTime g r))
      (h := fun r => gridTime g (r + 1) - gridTime g r)
      (w := fun r => (rowExpTests_κ 𝔪 𝔟)⁻¹ * rowExpPath_inc γ g ω O3 r x) hG0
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
    have hz1 : 0 ≤ rowExpPath_high q 𝔟 sF (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J))
        (gridTime g (k J)) := by
      rw [← hZ0]
      exact (rowExpPath_nonneg (j₀ := j₀) (hZroot _ le_rfl (by omega)) h𝔪0.le x).2.2
    have h2 : Real.log (1 + rowExpPath_high q 𝔟 sF (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J))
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
      (w := fun r => rowExpPath_inc γ g ω O1 r x) (by norm_num) (by norm_num) (by norm_num)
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
        (w := fun r => rowExpPath_inc γ g ω O2 r x) (by norm_num) (by norm_num)
        (by norm_num) hη0 hh0 hhM
        (fun r h1 h2 => (rowExpPath_nonneg (hZroot r h1 h2) h𝔪0.le x).2.1)
        (fun r h1 h2 => (hZstep r h1 h2).2.1 hj' x)
        (fun r s h1 h2 h3 => hsum _ (by simp [rowExpTests_list]) x r s h1 h2 h3)
        (by simp only [hZ0]; exact hs2 hj' x) (s := i + 1) (by omega) le_rfl
      simp only [hZS] at h1
      linarith
    · exact hfirst hj' hj x

/-! ### The stop -/

/-- The stopped bundle at a node `i ≥ k₀` gives the stop of §18.1 [sub:closure-1]: a failed root
search has `ν = 0`, against `‖ν − m/Y‖ ≤ Δ < 1` of the bound `Ordinary`. -/
private theorem rx_stop (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) (hY : 0 < m.im)
    (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (DS j30 j31 : ℝ) (A B : ℝ → ℝ)
    (Δ Cp : ℝ) (hΔ : Δ ≤ 1 / 4) (hCp : t2.Cpass ≤ Cp) (Fam : Set (Site l → ℝ)) (Mo : ℕ)
    (dF : RespData l) (sF : ℝ)
    (h : ProvBundleF t2 t4 t6 t8 ⟨𝔪, γ, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩ Δ Fam Mo
      (clData E 𝔪 γ m.im (0, 0) (fun _ => m))
      ((clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).m)
      m dF sF (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    passDiagTests_stop E 𝔪 γ 𝔟 ρ t2.CP t8.C Δ Cp m g ℰ k ω i := by
  obtain ⟨hord, -, -, hP, -⟩ := h
  have hm : (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).m = 𝔪 / m.im := by
    unfold stageDataE
    split_ifs
    · simp only [clData]
    · simp only [baseData]
  rw [ordinary_split] at hord
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := hord
  refine ⟨?_, ⟨h1, h2, h3, h4, h5, h6.trans (h7.trans_eq (by rw [hm])), le_of_eq (by rw [hm]),
    h8, h9⟩, fun w hw x => (hP w (by exact_mod_cast hw) x).trans hCp⟩
  cases hr : stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i with
  | some ν => simp
  | none =>
    exfalso
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have hν : (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).ν x = 0 := by
      unfold stageDataE
      rw [ite_eq_right (not_lt.2 hi), hr]
      simp [baseData]
    have h := (h1 x).trans hΔ
    rw [hν, zero_sub, norm_neg] at h
    have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
    have h' := (Complex.abs_im_le_norm _).trans h
    rw [him, abs_one] at h'
    norm_num at h'

/-- The bundle gives the node condition of the row tests: the displacement and the row line are
lines of the bundle, and `J₀ ≤ B(s)` with the caps from `30Λ` bounds `J₀` at the last node before
`j₀`. -/
private theorem rx_cond {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {i : ℕ} (hi : k 0 ≤ i) (hY : 0 < m.im)
    (hk0 : gridTime g (k 0) = dExp * Real.log 𝔟) (hmesh : g.mesh ≤ 1)
    {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8} (h2 : t2.OK) {DS j30 j31 : ℝ} {A B : ℝ → ℝ}
    {Δ θc : ℝ} (hΔ : Δ ≤ 1 / 4) {Fam : Set (Site l → ℝ)} {Mo : ℕ}
    (hj30 : 30 * Real.log 𝔪 ≤ j30)
    (hcap : CapHyp A B (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (Real.log 𝔪) θc (t2.Bs + 1) 2)
    {dF : RespData l}
    (h : ProvBundleF t2 t4 t6 t8 ⟨𝔪, γ, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩ Δ Fam Mo
      (clData E 𝔪 γ m.im (0, 0) (fun _ => m))
      ((clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).m)
      m dF (gridTime g (k (lastJoin k i))) (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    rowExpTests_stop ⟨t6.δR, t6.ζm, t6.bS, t6.τ, t4.K₀, t4.n₀, DS, 2 * (t2.Bs + 1)⟩ j30 E 𝔪 γ 𝔟 ρ
      t2.CP t8.C Δ (max 1 t2.Cpass) m g ℰ k ω i := by
  refine ⟨rx_stop E 𝔪 γ 𝔟 ρ m g ℰ k ω hi hY t2 t4 t6 t8 DS j30 j31 A B Δ _ hΔ (le_max_right _ _)
    Fam Mo dF _ h, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, fun hj => ?_⟩
  have h1 := h.1
  rw [ordinary_split] at h1
  have hJ : (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).J 0 ≤ B (gridTime g i) := h1.1.2.2.2.2.2.1
  obtain ⟨hh0, hhm⟩ := passDiagPath_time_step g i
  have hs : dExp * Real.log 𝔟 ≤ gridTime g i := by
    rw [← hk0]
    exact stb_time_mono g hi
  have h3 := (hcap.1 _ _ hs (sub_nonneg.1 hh0)).2.2
  have h4 := (hcap.2.2 _ (hj30.trans hj)).1
  have hBs : 0 < t2.Bs := h2.2.2.1
  have h5 : Real.exp ((gridTime g (i + 1) - gridTime g i) / 4) ≤ 2 := by
    refine (Real.exp_le_exp.2 (show _ ≤ Real.log 2 from ?_)).trans_eq (Real.exp_log (by norm_num))
    linarith [Real.log_two_gt_d9]
  dsimp only
  calc (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).J 0 ≤ B (gridTime g i) := hJ
    _ ≤ _ := h3
    _ ≤ Real.exp ((gridTime g (i + 1) - gridTime g i) / 4) * (t2.Bs + 1) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ ≤ 2 * (t2.Bs + 1) := mul_le_mul_of_nonneg_right h5 (by linarith)

/-- The first stage start `j₀` after `30Λ` is at most the start of the stage `J` or at least the
time of every node `q < k_{J+1}`. -/
private theorem rx_first {g : GridNodes n} {k : ℕ → ℕ} (hk : StrictMono k) {N : ℕ} {x : ℝ}
    (hx : x ≤ gridTime g (k N)) {J q : ℕ} (hq : q < k (J + 1)) :
    firstStart g k N x ≤ gridTime g (k J) ∨ gridTime g q ≤ firstStart g k N x := by
  have hfin : ((fun j => gridTime g (k j)) '' {j | j ≤ N ∧ x ≤ gridTime g (k j)}).Finite :=
    ((Set.finite_Iic N).subset (Set.sep_subset (Set.Iic N) _)).image _
  have hne : ((fun j => gridTime g (k j)) '' {j | j ≤ N ∧ x ≤ gridTime g (k j)}).Nonempty :=
    ⟨_, N, ⟨le_rfl, hx⟩, rfl⟩
  obtain ⟨J', -, hJ'⟩ := hne.csInf_mem hfin
  have e : firstStart g k N x = gridTime g (k J') := hJ'.symm
  rw [e]
  rcases Nat.lt_or_ge J J' with h | h
  · exact Or.inr (stb_time_mono g (hq.le.trans (hk.monotone h)))
  · exact Or.inl (stb_time_mono g (hk.monotone h))

/-! ### The unit -/

/-- The warm stage, §18.2 [inw:12.2]: over every frame with the record `UnitFrame.OK`, the
exponential row tests hold along a stage. -/
theorem rowExp_holds : FrameGen L3bUnit := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ _ _ _ hCsp hU
  obtain ⟨hBase, hRoot, -, -, hDelta, -, hSlope⟩ := hU
  intro t2 ht2 Ab hAb t4 ht4 Mo B₀ DS aρ CF Cc h5
  obtain ⟨hB₀, hDS, haρ, -, -⟩ := h5
  have hBs : 0 < t2.Bs := ht2.2.2.1
  obtain ⟨τ, b, δ, hτ0, hb0, hb1, hδ0, h3b, hhigh, hcon⟩ := rowExp_constants (DS := DS)
    (a := 2 * (Ab * (2 * B₀ + 64))) (K₀ := t4.K₀) (CJ := 2 * (t2.Bs + 1)) hAb
    (by linarith : 0 ≤ B₀) hDS.le (by positivity) ht4.2.1 (by linarith)
  refine ⟨τ, b, δ, hτ0, hb0, hb1, hδ0, h3b, hhigh, fun t6 ht6 hτ hb hδ hζ1 hζ2 => ?_⟩
  subst hτ hb hδ
  set q : RowExpTests_Par := ⟨t6.δR, t6.ζm, t6.bS, t6.τ, t4.K₀, t4.n₀, DS, 2 * (t2.Bs + 1)⟩ with hq
  have hqOK : q.OK Ab B₀ (2 * (Ab * (2 * B₀ + 64))) :=
    hcon t6.ζm t4.n₀ ht6.2.2.2.2.2.2.2.1 ht6.2.2.2.2.2.2.2.2.1 ht4.1
  have hτ1 : t6.τ ≤ 1 := hqOK.τ_le.trans (by norm_num)
  obtain ⟨hr1, hr2, hr3, hr4⟩ := rowExpStart_rates ht6 hAb hτ1 hζ1 hζ2
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ h8 => ?_⟩⟩
  intro t8
  have hL₀pos : 0 < L₀ := ht6.2.2.2.2.1.trans_le hL₀
  have hC : 0 < t8.C := lt_of_lt_of_le one_pos h8.2.2.1
  have hϑ : 0 < t8.ϑ := h8.2.2.2.1
  have hCp : 1 ≤ max 1 t2.Cpass := le_max_left _ _
  obtain ⟨𝔪B, hB⟩ := hBase Ab
  obtain ⟨𝔪R, hR⟩ := hRoot Ab
  obtain ⟨𝔪D, hD⟩ := hDelta t8 hϑ hC (1 / 4) (by norm_num) Ab
  obtain ⟨𝔪P, hP⟩ := hSlope Ab
  obtain ⟨𝔪S, hS⟩ := rowExpStart_node U hc₀ hBase hRoot hDelta t2 t4 t6 t8 Ab B₀ DS hAb hDS.le ht6
    hC hϑ hr1 hr2 hr3 hr4 hCsp
  obtain ⟨Ag₀, hprob⟩ := rowExpTests_prob c₀ C₀ Ab B₀ (max 1 t2.Cpass) L₀ hc₀ hC₀ hAb
    (by linarith) hCp hL₀pos q hqOK
  obtain ⟨Ag₁, hpath⟩ := rowExpPath_stage c₀ C₀ Ab B₀ (max 1 t2.Cpass) L₀ aρ hc₀ hC₀ hAb
    (by linarith) hCp haρ q hqOK
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (hprob.and (hpath.and
    ((eventually_ge_atTop 𝔪B).and ((eventually_ge_atTop 𝔪R).and ((eventually_ge_atTop 𝔪D).and
      ((eventually_ge_atTop 𝔪P).and ((eventually_ge_atTop 𝔪S).and
        (eventually_ge_atTop (3 : ℝ)))))))))
  refine ⟨max (max Ag₀ Ag₁) 0, 𝔪₀, fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam _ => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hprob𝔪, hpath𝔪, h1, h2, h3, h6, h4, h𝔪3⟩ := h𝔪₀ 𝔪 h𝔪
  set Ag := max (max Ag₀ Ag₁) 0 with hAg
  have hAg0 : Ag₀ ≤ Ag := (le_max_left _ _).trans (le_max_left _ _)
  have hAg1 : Ag₁ ≤ Ag := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨⟨hγ, hγ𝔪, h𝔟0, h𝔟2, h𝔪𝔟, -, hl63, hlB, -⟩, hmesh, hdiv⟩ :=
    hB B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h1 hfr
  obtain ⟨hYlo, hYhi, hre⟩ := hR B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h2 hfr
  obtain ⟨-, hΔ⟩ := hD B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h3 hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hk : StrictMono k := hdiv.1
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hmesh1 : g.mesh ≤ 1 :=
    hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (neg_nonpos.2 (le_max_right _ _)))
  have htN : 30 * Real.log 𝔪 ≤ gridTime g (k N) := by
    rw [hdiv.2.2.2.1]
    linarith
  set j₀ := firstStart g k N (30 * Real.log 𝔪) with hj₀
  refine ⟨rowExpTests_set q j₀ E 𝔪 γ 𝔟 ρ t2.CP t8.C (U.delta t8 𝔟 m.im) (max 1 t2.Cpass) m g k
    (((l : ℝ) ^ 2) ^ (-(4 : ℝ))), ?_, ?_⟩
  · exact hprob𝔪 γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre n Ωs P g j₀ E aρ t2.CP t8.C
      (U.delta t8 𝔟 m.im) Cc Ag N k hAg0 hmesh hdiv haρ hΔ
  intro ℰ hℰ A B hcap c d₀ c₀' ω j hj hω hT hJn
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  -- the start of every stage
  have hstart : ∀ J ≤ j + 1,
      ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k (k J - 1))))
        (gridTime g (k (lastJoin k (k J - 1)))) (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J)
        (gridTime g (k J)) → _ := fun J hJ hprov =>
    hS 𝔪 γ 𝔟 h4 l E m n Ωs g N k L₀ Ag hL₀ hfr (↑Fam) Mo ρ Cc ℰ hℰ A B _ _ hcap d₀ c₀' ω J
      (by omega) (hJn J hJ) hprov
      (fun _ => hP B₀ DS aρ CF t2 t6 t8 L₀ Ag 𝔪 γ 𝔟 l E m n Ωs g N k (↑Fam) ht2 h6 hfr ω hω ℰ)
  -- the state after the step from a node `q` of the stage `J` under the stop
  have key : ∀ J ≤ j, ∀ q', k J ≤ q' → q' < k (J + 1) →
      (∀ i', k 0 ≤ i' → i' ≤ q' →
        ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
          (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k i'))) (gridTime g (k (lastJoin k i')))
          (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i') (gridTime g i')) →
      ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k (k J - 1))))
        (gridTime g (k (lastJoin k (k J - 1)))) (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J)
        (gridTime g (k J)) →
      ∃ S' : RespData l,
        RowLine S' 𝔪 l DS (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (q' + 1))) t6.δR
          (zetaRamp t6.ζm (gridTime g (k J)) (gridTime g (q' + 1))) t6.bS t6.τ j₀
          (gridTime g (q' + 1)) 1 ∧
        (q' + 1 < k (J + 1) → stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (q' + 1) = S') ∧
        (q' + 1 = k (J + 1) → stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (J + 1) = S') := by
    intro J hJ q' hJq hqJ hprov hpre
    obtain ⟨g1, g2⟩ := hstart J (by omega) hpre
    have hk0J : k 0 ≤ k J := hk.monotone (Nat.zero_le J)
    obtain ⟨ν, ν', hν, hstep, hline⟩ := hpath𝔪 γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre n
      Ωs g j₀ E t2.CP t8.C (U.delta t8 𝔟 m.im) Ag ℰ k N hdiv hs hΔ hAg1 hmesh ω J q' (by omega)
      hJq hqJ
      (fun i' h1' h2' => rx_cond (hk0J.trans h1') hY hdiv.2.2.1 hmesh1 ht2 hΔ
        (rowExpStart_firstStart g k N htN) hcap (hprov i' (hk0J.trans h1') h2'))
      (hT J hJ) (rx_first hk htN hqJ) g1 (by
        have e : zetaRamp q.ζm (gridTime g (k J)) (gridTime g (k J)) = t6.ζm :=
          rowExpStart_ramp_self ht6.2.2.2.2.2.2.2.2.1 _
        unfold rowExpPath_high
        rw [e]
        exact g2)
    have hnext := passDiagPath_next E 𝔪 γ 𝔟 ρ m g ℰ k hk ω hJq hqJ hν hstep
    exact ⟨_, hline, hnext.1, hnext.2⟩
  refine ⟨fun i hi0 hij hprov hpre => ?_, fun j' hj'1 hj'j hprov hpre => ?_⟩
  · obtain ⟨J, hJi, hiJ⟩ := passDiagCompare_stageIdx k hk hi0
    have hlj : lastJoin k i = J := rowExpStart_lastJoin hk hJi hiJ
    have hJj : J ≤ j + 1 := hk.le_iff_le.1 (hJi.trans hij)
    dsimp only
    rw [hlj]
    rcases eq_or_lt_of_le hJi with h0 | h0
    · rw [← h0]
      exact rowExpStart_mono h𝔪0.le (by norm_num) (hstart J hJj (hpre J hJi)).1
    obtain ⟨q', rfl⟩ : ∃ q', i = q' + 1 := ⟨i - 1, by omega⟩
    have hJ' : J ≤ j := by
      have := hk.lt_iff_lt.1 (h0.trans_le hij)
      omega
    obtain ⟨S', hline, hin, -⟩ := key J hJ' q' (by omega) (by omega)
      (fun i' h1' h2' => hprov i' h1' (by omega)) (hpre J hJi)
    rw [hin hiJ]
    exact hline
  · obtain ⟨J, rfl⟩ : ∃ J, j' = J + 1 := ⟨j' - 1, by omega⟩
    have hkJ : k J < k (J + 1) := hk (Nat.lt_succ_self J)
    have hlj : lastJoin k (k (J + 1) - 1) = J := rowExpStart_lastJoin hk (by omega) (by omega)
    have e : k (J + 1) - 1 + 1 = k (J + 1) := by omega
    obtain ⟨S', hline, -, hjoin⟩ := key J (by omega) (k (J + 1) - 1) (by omega) (by omega)
      (fun i' h1' h2' => hprov i' h1' (by omega)) (hpre J (Nat.lt_succ_self J))
    dsimp only
    rw [hlj, hjoin e]
    rw [e] at hline
    exact hline

end

end AndersonEdge
