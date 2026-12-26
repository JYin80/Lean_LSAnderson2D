module

public import AndersonEdge.Restoration.Tails
public import Anderson2D.Inner.FirstContactTools

/-!
# The part of a leg from an inner node

§42.1 [sub:restoration-1]: the sources of the retained space start at the time `δt` of the
projection. The part of a leg from an inner node is a leg with the same state, so that the estimate
(34.2) [eq:restr] applies to maps that are known at this node.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The part of a leg from its node `js` on, §42.1 [sub:restoration-1]: the potential at `js` is the
start, and the matrix, the grid, the entrance event and the scales are those of the leg. -/
def Leg.inner (L : Leg l n Ωs) (js : ℕ) : Leg l n Ωs :=
  { L with
    k₀ := L.k₀ + js
    z₀ := fun ω => (L.st ω js).2
    nT := L.nT - js
    part := L.Gs js
    Gs := fun j => L.Gs (js + j) }

/-! ### The fields of the part -/

private theorem innerLeg_k₀ (L : Leg l n Ωs) (js : ℕ) : (L.inner js).k₀ = L.k₀ + js := by
  simp only [Leg.inner]

private theorem innerLeg_nT (L : Leg l n Ωs) (js : ℕ) : (L.inner js).nT = L.nT - js := by
  simp only [Leg.inner]

private theorem innerLeg_Gs (L : Leg l n Ωs) (js j : ℕ) : (L.inner js).Gs j = L.Gs (js + j) := by
  simp only [Leg.inner]

/-- The guard reads the fields that the part keeps. -/
private theorem innerLeg_guard (L : Leg l n Ωs) (js : ℕ) (ω : GridSpace (Site l) n Ωs) :
    (L.inner js).guard ω = L.guard ω := by
  simp only [Run.guard, Leg.inner]

/-- The node `j` of the part is the node `js + j` of the leg. -/
private theorem innerLeg_t (L : Leg l n Ωs) (js j : ℕ) : (L.inner js).t j = L.t (js + j) := by
  simp only [Run.t, Leg.inner, Nat.add_assoc]

/-- A frozen process that is alive at `js` and is started again there follows the same path. -/
private theorem innerLeg_frozen {ι : Type*} [Fintype ι] (g : GridNodes n) (γ : ℝ)
    (guard : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ js : ℕ) (z₀ z₁ : GridSpace ι n Ωs → ι → ℝ)
    (ω : GridSpace ι n Ωs) (h : (frozenSeq g γ guard x k₀ z₀ ω js).1 = true)
    (hz : z₁ ω = (frozenSeq g γ guard x k₀ z₀ ω js).2) (j : ℕ) :
    frozenSeq g γ guard x (k₀ + js) z₁ ω j = frozenSeq g γ guard x k₀ z₀ ω (js + j) := by
  induction j with
  | zero =>
    rw [Nat.add_zero]
    simp only [frozenSeq]
    exact Prod.ext h.symm hz
  | succ j ih =>
    rw [← Nat.add_assoc js j 1]
    simp only [frozenSeq]
    rw [ih, Nat.add_assoc k₀ js j]

/-- If the run is alive at `js`, the part from `js` on has the states and the times of the leg. -/
theorem Leg.inner_dat (L : Leg l n Ωs) (js : ℕ) {ω : GridSpace (Site l) n Ωs}
    (h : (L.st ω js).1 = true) (j : ℕ) : (L.inner js).st ω j = L.st ω (js + j) ∧
      (L.inner js).dat ω j = L.dat ω (js + j) ∧ (L.inner js).t j = L.t (js + j) := by
  have ht := innerLeg_t L js j
  have hst : (L.inner js).st ω j = L.st ω (js + j) := by
    unfold Run.st
    rw [innerLeg_guard]
    simp only [Leg.inner]
    exact innerLeg_frozen L.g L.γ (L.guard ω) L.x L.k₀ js L.z₀ _ ω h (by simp only [Run.st]) j
  refine ⟨hst, ?_, ht⟩
  simp only [Run.dat, hst, ht]
  simp only [Leg.inner]

private theorem innerLeg_uSize (L : Leg l n Ωs) (js : ℕ) : (L.inner js).uSize = L.uSize := by
  simp only [Leg.uSize, Leg.inner]

variable [∀ k, MeasurableSpace (Ωs k)]

/-- The part from an inner node has the sizes of a leg. -/
theorem Leg.inner_adm {c : LegLow} {ε N0 AF D : ℝ} {L : Leg l n Ωs} (hL : L.Adm c ε N0 AF D)
    {js : ℕ} (hj : js ≤ L.nT) : (L.inner js).Adm c ε N0 AF D := by
  have hγ : 0 < L.γ := hL.grid.1
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  have hmono : Monotone L.t := fun i j hij => L.g.strictMono.monotone
    (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left hij _)))
  have hpast : gridPast (ι := Site l) (n := n) (Ωs := Ωs) L.k₀ ≤ gridPast (L.k₀ + js) :=
    gridPast_mono (Nat.le_add_right _ _)
  have hsize := innerLeg_uSize L js
  have h0 : (L.inner js).t 0 = L.t js := by rw [innerLeg_t, Nat.add_zero]
  have hend : (L.inner js).t (L.inner js).nT = L.t L.nT := by
    rw [innerLeg_t, innerLeg_nT, Nat.add_sub_cancel' hj]
  have hnode : ∀ j ≤ (L.inner js).nT, js + j ≤ L.nT := fun j h => by
    rw [innerLeg_nT] at h
    omega
  refine
    { grid := hL.grid
      energy := hL.energy
      base := ⟨hL.base.1.mono hpast le_rfl, hL.base.2⟩
      norm := hL.norm
      one_le_p := hL.one_le_p
      p_le := hL.p_le
      p_small := by rw [hsize]; exact hL.p_small
      log_small := by rw [hsize]; exact hL.log_small
      nodes := ?_
      len := ?_
      range := by rw [hsize, hend]; exact hL.range
      time := hL.time
      side := ?_
      labels := hL.labels
      cuts := hL.cuts
      bi_small := hL.bi_small
      bs_small := hL.bs_small
      ei_small := hL.ei_small
      cells := fun j h => by
        rw [innerLeg_Gs, hsize, innerLeg_t]
        exact hL.cells (js + j) (hnode j h)
      rects := fun j h => by
        rw [innerLeg_Gs]
        exact hL.rects (js + j) (hnode j h)
      meas_z := Anderson2D.Inner.first_state_adapted L.toRun hγ hL.base hL.meas_z js
      meas_A := hpast _ hL.meas_A
      meas_H := hL.meas_H }
  · rw [innerLeg_k₀, innerLeg_nT]
    have := hL.nodes
    omega
  · have h1 : L.t L.nT - L.t 0 ≤ L.p := hL.len
    unfold Leg.el
    rw [hend, h0]
    exact (sub_le_sub_left (hmono (Nat.zero_le js)) _).trans h1
  · rw [hsize, h0]
    refine le_trans ?_ hL.side
    have hpos : 0 < Spatial.ellAt L.uSize (L.t 0) := mul_pos hu (Real.exp_pos _)
    have hle : Spatial.ellAt L.uSize (L.t 0) ≤ Spatial.ellAt L.uSize (L.t js) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [hmono (Nat.zero_le js)])) hu.le
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have h2 : (0 : ℝ) ≤ l / Spatial.ellAt L.uSize (L.t js) := div_nonneg hl (hpos.le.trans hle)
    exact Real.log_le_log (by linarith)
      (by linarith [div_le_div_of_nonneg_left hl hpos hle])

/-- A stop of the leg gives a stop of the part from `js` on. -/
theorem Leg.inner_stop {c : LegLow} {ε N0 AF D : ℝ} {S : LegStop} {KV KJ : ℝ} {ν : ℕ}
    {L : Leg l n Ωs} (hL : L.Adm c ε N0 AF D) {τ : GridSpace (Site l) n Ωs → ℕ}
    (h : SrcStop S KV KJ ν L τ) {js : ℕ} (hj : js ≤ L.nT) :
    SrcStop S KV KJ ν (L.inner js) fun ω => τ ω - js := by
  -- if `j < τ − js`, the run is alive at `js` and the node `js + j` is before `τ`
  have hlive : ∀ ω j, j < τ ω - js → (L.st ω js).1 = true ∧ js + j < τ ω := fun ω j hj' =>
    ⟨(h.alive ω js (by omega)).1, by omega⟩
  refine
    { gp_eq := h.gp_eq
      stop := ⟨fun j => ?_, fun ω => ?_⟩
      le_nT := fun ω => ?_
      alive := fun ω j hj' => ?_
      matrix := fun ω j hj' => ?_
      mass := fun ω j hj' => ?_
      moments := fun ω j hj' => ?_ }
  · have e : {ω | τ ω - js ≤ j} = {ω | τ ω ≤ js + j} :=
      Set.ext fun ω => Nat.sub_le_iff_le_add'
    rw [e, innerLeg_k₀, Nat.add_assoc]
    exact h.stop.1 (js + j)
  · rw [innerLeg_k₀]
    have := h.le_nT ω
    have := hL.nodes
    dsimp only
    omega
  · rw [innerLeg_nT]
    exact Nat.sub_le_sub_right (h.le_nT ω) js
  · obtain ⟨h1, h2⟩ := hlive ω j hj'
    rw [(L.inner_dat js h1 j).1, innerLeg_guard, innerLeg_k₀, Nat.add_assoc]
    exact h.alive ω (js + j) h2
  · obtain ⟨h1, h2⟩ := hlive ω j hj'
    rw [(L.inner_dat js h1 j).2.1, (L.inner_dat js h1 j).2.2, innerLeg_Gs]
    exact h.matrix ω (js + j) h2
  · obtain ⟨h1, h2⟩ := hlive ω j hj'
    rw [(L.inner_dat js h1 j).2.1]
    exact h.mass ω (js + j) h2
  · obtain ⟨h1, h2⟩ := hlive ω j hj'
    rw [(L.inner_dat js h1 j).2.1]
    exact h.moments ω (js + j) h2

/-- **(34.2) [eq:restr] on a retained space that is known at the inner node `js`**, §42.1
[sub:restoration-1]: with the constants of the estimate from the start of a leg, on the event that
the leg is alive at `js` and (34.4) [eq:L17] holds there at the time `s`. -/
theorem retained_inner {KV KJ CG : ℝ} {ν e m k : ℕ} {Cκ δ : ℝ} {C : ℕ → ℝ}
    (h : RetainedTail KV KJ CG ν e m k Cκ δ C) (S : LegStop) (low : Finset ℕ) (hS : S.Ok low)
    (hk : S.k = k) (hδ : S.δ = δ) :
    ∃ a₀ cs ε : ℝ, 0 < a₀ ∧ 0 < cs ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (js dim : ℕ)
        (W : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin dim) ℝ) (s X : ℝ),
        L.Adm c ε N0 AF Dt → L.p = pVol l → SrcStop S KV KJ ν L τ → js ≤ L.nT → 0 ≤ X →
        L.t js = s + X → 60 * Real.log L.uSize ≤ s → (dim : ℝ) + 1 ≤ a₀ * L.uSize →
        Measurable[gridPast (L.k₀ + js)] W →
      gridMeasure P (L.A ∩ {ω | (L.st ω js).1 = true ∧ KernelStart (L.dat ω js) CG s X ∧
          ∑ i, (∑ y, |W ω y i|) ^ 2 ≤ L.uSize ^ e ∧ ∃ x : Site l, ∃ j, js ≤ j ∧ j ≤ τ ω ∧
            (L.st ω j).1 = true ∧ ¬ SourceCoeff (L.dat ω j)
              (srcKap (Real.exp (Cκ * (1 + s))) (L.t js) (L.t j)) m C (W ω) x}) ≤
        ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A := by
  obtain ⟨a₀, cs, ε, h1, h2, h3, h⟩ := h S low hS hk hδ
  refine ⟨a₀, cs, ε, h1, h2, h3, fun c Dt hDt => ?_⟩
  obtain ⟨AF0, h⟩ := h c Dt hDt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, h⟩ := h AF hAF
  refine ⟨N0, fun l _ n Ωs _ P _ L τ js dim W s X hL hp hτ hj hX ht hs hdim hW => ?_⟩
  have hsize := innerLeg_uSize L js
  have hA : (L.inner js).A = L.A := by simp only [Leg.inner]
  have ht0 : (L.inner js).t 0 = s + X := by rw [innerLeg_t, Nat.add_zero, ht]
  have hcard : ((1 : ℕ) : ℝ) ≤ Real.exp (a₀ * (L.inner js).uSize) := by
    rw [Nat.cast_one, hsize]
    have : (0 : ℝ) ≤ dim := Nat.cast_nonneg _
    exact Real.one_le_exp (by linarith)
  -- the estimate from the start of the part, with one space
  have H := h l n Ωs P (L.inner js) (fun ω => τ ω - js) 1 (fun _ => dim) (fun _ => W) s X
    (Leg.inner_adm hL hj) (by simpa only [Leg.inner] using hp) (Leg.inner_stop hL hτ hj) hX ht0
    (by rw [hsize]; exact hs) hcard (fun _ => by rw [hsize]; exact hdim)
    (fun _ => by rw [innerLeg_k₀]; exact hW)
  rw [hsize, hA] at H
  refine (measure_mono ?_).trans H
  rintro ω ⟨hω, hlive, hker, hcol, x, j, hj1, hj2, halive, hbad⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj1
  have hd := L.inner_dat js hlive
  refine ⟨hω, ?_, 0, hcol, x, i, by omega, ?_, ?_⟩
  · rw [(hd 0).2.1, Nat.add_zero]
    exact hker
  · rw [(hd i).1]
    exact halive
  · rw [(hd i).2.1, (hd 0).2.2, Nat.add_zero, (hd i).2.2]
    exact hbad

end AndersonEdge
