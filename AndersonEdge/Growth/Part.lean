module

public import AndersonEdge.Response.Kernel
public import AndersonEdge.Response.Rank
public import AndersonEdge.Jump.State

/-!
# The part of a leg after an observation

An observation of §38.1 [sub:growth-1] needs no jump and no renewal of the ordinary estimates. The
part of a leg after a node is again a leg with the same path, so that Lemma 25 [lem:rank] can start
at an observation; its entry scale is the one of (34.1) [eq:L15] at that node.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The part of the leg after the relative node `r`, on the event `A'`, with the entry scale `b'`:
the matrix, the grid, the guard, the partitions and the labels are those of the leg. -/
def Leg.after (L : Leg l n Ωs) (r : ℕ) (A' : Set (GridSpace (Site l) n Ωs)) (b' : ℝ) :
    Leg l n Ωs :=
  { L with
    k₀ := L.k₀ + r
    z₀ := fun ω => (L.st ω r).2
    nT := L.nT - r
    bi := b'
    part := L.Gs r
    Gs := fun j => L.Gs (r + j)
    A := A' }

/-! ### The frozen run from a later node -/

open Classical in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the frozen state of a run, §38.1 [sub:growth-1]. -/
private lemma part_st_succ (R : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (m : ℕ) :
    R.st ω (m + 1) = if (R.st ω m).1 = true ∧ (R.st ω m).2 ∈ R.guard ω (R.k₀ + m) ∧
        ∀ y, |drawAt ω (R.k₀ + m) y| ≤ R.x then
      (true, (R.st ω m).2 + Real.sqrt (R.g.stepVarN R.γ (R.k₀ + m)) • drawAt ω (R.k₀ + m))
    else (false, (R.st ω m).2) := by
  simp only [Run.st, frozenSeq]
  exact if_congr Iff.rfl rfl rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The guard of a run does not read its start, §38.1 [sub:growth-1]. -/
private lemma part_guard (R : Run l n Ωs) (k : ℕ) (z : GridSpace (Site l) n Ωs → Site l → ℝ)
    (ω : GridSpace (Site l) n Ωs) :
    ({ R with k₀ := k, z₀ := z } : Run l n Ωs).guard ω = R.guard ω := by
  simp only [Run.guard]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A run started at a later node, from its own state there, is the rest of the run, on the paths
that are alive at that node, §38.1 [sub:growth-1]. -/
private lemma part_run_st (R : Run l n Ωs) (r : ℕ) (ω : GridSpace (Site l) n Ωs)
    (h : (R.st ω r).1 = true) (j : ℕ) :
    ({ R with k₀ := R.k₀ + r, z₀ := fun ω' => (R.st ω' r).2 } : Run l n Ωs).st ω j =
      R.st ω (r + j) := by
  induction j with
  | zero =>
    have h0 : ({ R with k₀ := R.k₀ + r, z₀ := fun ω' => (R.st ω' r).2 } : Run l n Ωs).st ω 0 =
        (true, (R.st ω r).2) := by simp only [Run.st, frozenSeq]
    rw [h0, Nat.add_zero]
    exact Prod.ext h.symm rfl
  | succ j ih =>
    rw [← Nat.add_assoc, part_st_succ, part_st_succ R, ih, part_guard]
    simp only
    rw [Nat.add_assoc R.k₀ r j]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The node times of a run increase, §38.1 [sub:growth-1]. -/
private lemma part_t_mono (R : Run l n Ωs) {i j : ℕ} (h : i ≤ j) : R.t i ≤ R.t j :=
  R.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left h _)))

/-- On a path that is alive at the node `r` the part of the leg has the same states, times and data,
§38.1 [sub:growth-1]. -/
theorem after_state (L : Leg l n Ωs) (r : ℕ) (A' : Set (GridSpace (Site l) n Ωs)) (b' : ℝ) :
    (∀ j, (L.after r A' b').t j = L.t (r + j) ∧ (L.after r A' b').el j = L.el (r + j) - L.el r) ∧
      ∀ ω, (L.st ω r).1 = true → ∀ j, (L.after r A' b').st ω j = L.st ω (r + j) ∧
        (L.after r A' b').dat ω j = L.dat ω (r + j) := by
  have ht : ∀ j, (L.after r A' b').t j = L.t (r + j) := fun j => by
    simp only [Run.t, Leg.after, Nat.add_assoc]
  refine ⟨fun j => ⟨ht j, ?_⟩, fun ω h j => ?_⟩
  · simp only [Leg.el, ht, Nat.add_zero]
    ring
  · have hrun : (L.after r A' b').toRun =
        { L.toRun with k₀ := L.k₀ + r, z₀ := fun ω' => (L.st ω' r).2 } := by
      simp only [Leg.after]
    have hst : (L.after r A' b').st ω j = L.st ω (r + j) := by
      rw [hrun]
      exact part_run_st L.toRun r ω h j
    refine ⟨hst, ?_⟩
    have hH : (L.after r A' b').H0 = L.H0 := by simp only [Leg.after]
    have hE : (L.after r A' b').E = L.E := by simp only [Leg.after]
    have hγ : (L.after r A' b').γ = L.γ := by simp only [Leg.after]
    simp only [Run.dat, hH, hE, hγ, hst, ht]

/-- The sizes of the part of a leg, for an event of the past at the node `r` and an entry scale
`b' ≤ εp`, §38.1 [sub:growth-1]. -/
theorem after_adm {c : LegLow} {ε N0 AF Dt : ℝ} (L : Leg l n Ωs) (h : L.Adm c ε N0 AF Dt) {r : ℕ}
    (hr : r ≤ L.nT) {A' : Set (GridSpace (Site l) n Ωs)}
    (hA : MeasurableSet[gridPast (L.k₀ + r)] A') {b' : ℝ} (hb : 0 ≤ b' ∧ b' ≤ ε * L.p) :
    (L.after r A' b').Adm c ε N0 AF Dt := by
  have hγ : (L.after r A' b').γ = L.γ := by simp only [Leg.after]
  have hu : (L.after r A' b').uSize = L.uSize := by simp only [Leg.uSize, hγ]
  have ht : ∀ j, (L.after r A' b').t j = L.t (r + j) := fun j =>
    ((after_state L r A' b').1 j).1
  have hel : ∀ j, (L.after r A' b').el j = L.el (r + j) - L.el r := fun j =>
    ((after_state L r A' b').1 j).2
  have hnT : (L.after r A' b').nT = L.nT - r := by simp only [Leg.after]
  have hp : (L.after r A' b').p = L.p := by simp only [Leg.after]
  have hu0 : 0 < L.uSize := one_div_pos.2 h.grid.1
  have hel0 : 0 ≤ L.el r := sub_nonneg.2 (part_t_mono L.toRun (Nat.zero_le _))
  refine ⟨?grid, ?energy, ?base, ?norm, ?one_le_p, ?p_le, ?p_small, ?log_small, ?nodes, ?len,
    ?range, ?time, ?side, ?labels, ?cuts, ?bi_small, ?bs_small, ?ei_small, ?cells, ?rects,
    ?meas_z, ?meas_A, ?meas_H⟩
  case grid => simp only [Leg.after]; exact h.grid
  case energy => simp only [Leg.after]; exact h.energy
  case base =>
    simp only [Run.BaseOK, Leg.after]
    exact ⟨h.base.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl, h.base.2⟩
  case norm => simp only [Leg.after]; exact h.norm
  case one_le_p => rw [hp]; exact h.one_le_p
  case p_le => rw [hp]; exact h.p_le
  case p_small => rw [hp, hu]; exact h.p_small
  case log_small => rw [hu, hp]; exact h.log_small
  case nodes =>
    simp only [Leg.after]
    have := h.nodes
    omega
  case len =>
    rw [hnT, hel, hp, Nat.add_sub_cancel' hr]
    have := h.len
    linarith
  case range =>
    rw [hu, hnT, ht, Nat.add_sub_cancel' hr]
    exact h.range
  case time => simp only [Leg.after]; exact h.time
  case side =>
    rw [hu, ht, hp, Nat.add_zero]
    refine le_trans ?_ h.side
    have hell : Spatial.ellAt L.uSize (L.t 0) ≤ Spatial.ellAt L.uSize (L.t r) := by
      have := part_t_mono L.toRun (Nat.zero_le r)
      unfold Spatial.ellAt
      gcongr
    have hpos : 0 < Spatial.ellAt L.uSize (L.t 0) := by
      unfold Spatial.ellAt
      positivity
    have hpos' : 0 < Spatial.ellAt L.uSize (L.t r) := hpos.trans_le hell
    refine Real.log_le_log (by positivity) (add_le_add le_rfl ?_)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg l) hpos hell
  case labels => simp only [Leg.after]; exact h.labels
  case cuts => simp only [Leg.after]; exact h.cuts
  case bi_small => simp only [Leg.after]; exact hb
  case bs_small => simp only [Leg.after]; exact h.bs_small
  case ei_small => simp only [Leg.after]; exact h.ei_small
  case cells =>
    intro j hj
    rw [hnT] at hj
    rw [hu, ht]
    simp only [Leg.after]
    exact h.cells (r + j) (by omega)
  case rects =>
    intro j hj
    rw [hnT] at hj
    simp only [Leg.after]
    exact h.rects (r + j) (by omega)
  case meas_z =>
    simp only [Leg.after]
    exact (Anderson2D.Unif.run_adapted L.gp c.aH Dt l n Ωs L.toRun L.Ng N0 AF (fun _ => 0) r
      ⟨rfl, h.base, h.meas_z, h.norm, h.grid, h.energy, h.time⟩ measurable_const).1
  case meas_A => simp only [Leg.after]; exact hA
  case meas_H => simp only [Leg.after]; exact h.meas_H

/-- The guards of the leg give the guards of its part with the same constants, for the entry scale
`b' ≥ b_i + √(1 + t) + (1 + t)/√u`, `t` the elapsed time at the node `r`, §38.1 [sub:growth-1]. -/
theorem after_guard {c : LegLow} {S : LegStop} {KV KJ Ce ε N0 AF Dt : ℝ} {ν : ℕ} (L : Leg l n Ωs)
    (h : L.Adm c ε N0 AF Dt) (hC : 0 ≤ Ce) {r j : ℕ} (hj : r + j ≤ L.nT)
    (A' : Set (GridSpace (Site l) n Ωs)) {b' : ℝ}
    (hb : L.bi + √(1 + L.el r) + (1 + L.el r) / √L.uSize ≤ b') {ω : GridSpace (Site l) n Ωs}
    (hG : ∀ i ≤ r + j, RankGuard c S KV KJ Ce ν L ω i) :
    RankGuard c S KV KJ Ce ν (L.after r A' b') ω j := by
  have halive : (L.st ω r).1 = true := (hG r (Nat.le_add_right _ _)).node.alive
  obtain ⟨hs1, hs2⟩ := after_state L r A' b'
  have ht : ∀ i, (L.after r A' b').t i = L.t (r + i) := fun i => (hs1 i).1
  have hst : ∀ i, (L.after r A' b').st ω i = L.st ω (r + i) := fun i => (hs2 ω halive i).1
  have hd : ∀ i, (L.after r A' b').dat ω i = L.dat ω (r + i) := fun i => (hs2 ω halive i).2
  have hR := hG (r + j) le_rfl
  have hN := hR.node
  have hguard : (L.after r A' b').guard ω = L.guard ω := by simp only [Run.guard, Leg.after]
  have hk : (L.after r A' b').k₀ + j = L.k₀ + (r + j) := by
    simp only [Leg.after, Nat.add_assoc]
  have hGs : (L.after r A' b').Gs j = L.Gs (r + j) := by simp only [Leg.after]
  have hcut : (L.after r A' b').cut = L.cut := by simp only [Leg.after]
  have hp : (L.after r A' b').p = L.p := by simp only [Leg.after]
  have hbi : (L.after r A' b').bi = b' := by simp only [Leg.after]
  have hγ : (L.after r A' b').γ = L.γ := by simp only [Leg.after]
  have hu : (L.after r A' b').uSize = L.uSize := by simp only [Leg.uSize, hγ]
  refine ⟨⟨?alive, ?guard, ?ceil, ?matrix, ?rect, ?cap, ?cells, ?pair, ?window, ?shell,
    ?compact⟩, ?mass, ?moments, ?gap, ?entry⟩
  case alive => rw [hst]; exact hN.alive
  case guard => rw [hst, hguard, hk]; exact hN.guard
  case ceil => rw [hd]; exact hN.ceil
  case matrix => rw [hd, ht, hGs]; exact hN.matrix
  case rect => rw [hcut, hd, ht]; exact hN.rect
  case cap => rw [hd, hp]; exact hN.cap
  case cells => rw [hGs, hd]; exact hN.cells
  case pair =>
    intro i hi
    simp only [hd, ht]
    exact hN.pair (r + i) (Nat.add_le_add_left hi _)
  case window =>
    intro i hi
    simp only [hd, ht]
    exact hN.window (r + i) (Nat.add_le_add_left hi _)
  case shell => rw [hd]; exact hN.shell
  case compact => rw [hd, hGs]; exact hN.compact
  case mass => rw [hd]; exact hR.mass
  case moments => rw [hd]; exact hR.moments
  case gap => rw [hd]; exact hR.gap
  case entry =>
    intro x z
    rw [hd]
    refine (hR.entry x z).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [hbi, hu, (hs1 j).2]
    have hu0 : 0 < L.uSize := one_div_pos.2 h.grid.1
    have he : 0 ≤ L.el r := sub_nonneg.2 (part_t_mono L.toRun (Nat.zero_le _))
    have he' : L.el r ≤ L.el (r + j) :=
      sub_le_sub_right (part_t_mono L.toRun (Nat.le_add_right _ _)) _
    have h1 : √(1 + L.el (r + j)) ≤ √(1 + L.el r) + √(1 + (L.el (r + j) - L.el r)) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have a := Real.sq_sqrt (show 0 ≤ 1 + L.el r by linarith)
      have b := Real.sq_sqrt (show 0 ≤ 1 + (L.el (r + j) - L.el r) by linarith)
      have d := mul_nonneg (Real.sqrt_nonneg (1 + L.el r))
        (Real.sqrt_nonneg (1 + (L.el (r + j) - L.el r)))
      nlinarith
    have h2 : (1 + L.el (r + j)) / √L.uSize ≤
        (1 + L.el r) / √L.uSize + (1 + (L.el (r + j) - L.el r)) / √L.uSize := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith

/-- (34.4) [eq:L17] at an observation, from the structure of the matrix in §35 [sec:compress]: the
native potential `Z₁`, the signed blocks in layers and the marked diagonal `e`. -/
theorem obs_kernel (κ C₁ : ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C₁) : ∃ CG : ℝ, 1 ≤ CG ∧
    ∀ (l : ℕ) [NeZero l] (u h E r : ℝ) (Z₁ e : Site l → ℝ) (nl : ℕ)
    (cg : Fin nl → Spatial.CellGrid l) (B : Fin nl → Matrix (Site l) (Site l) ℂ) (d : RespData l),
    2 ≤ u → RestartScale l u h E → 60 * Real.log u ≤ r → PotForm (u ^ κ * h ^ 2) Z₁ →
    PotForm (u ^ κ * h ^ 2) (fun x => -e x) → SignedLayers h (u ^ κ) cg B →
    let H0 := Anderson2D.hopping l - ((∑ j, B j) + diagonal fun x => (e x : ℂ))
    (Z₁, r + -(2 * Real.log h)) ∈ rootDomain' H0 E (1 / u) →
    d = stateData' H0 E (1 / u) (Z₁, r + -(2 * Real.log h)) →
    (∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (C₁ * (1 + r))) →
      KernelStart d CG r (-(2 * Real.log h)) := by
  obtain ⟨CG, hCG, H⟩ := respKernel_start κ C₁ hκ hC
  refine ⟨CG, hCG, fun l _ u h E r Z₁ e nl cg B d hu hR hr hZ₁ hZ₂ hB => ?_⟩
  intro H0 hmem hd hcap
  have hH : H0 = (Anderson2D.hopping l - ∑ j, B j) + diagonal fun x => ((-e x : ℝ) : ℂ) := by
    have h1 : (diagonal fun x => ((-e x : ℝ) : ℂ)) = -diagonal fun x => (e x : ℂ) := by
      rw [diagonal_neg]
      exact congrArg diagonal (funext fun x => Complex.ofReal_neg _)
    rw [h1, ← sub_eq_add_neg]
    exact sub_add_eq_sub_sub _ _ _
  have hs : r + -(2 * Real.log h) = r - 2 * Real.log h := (sub_eq_add_neg _ _).symm
  rw [hH, hs] at hmem hd
  obtain ⟨h1, h2⟩ := state_shift (Anderson2D.hopping l - ∑ j, B j) E (1 / u)
    (r - 2 * Real.log h) Z₁ fun x => -e x
  exact (H l u h E r Z₁ (fun x => -e x) nl cg B d hu hR hr hZ₁ hZ₂ hB (h1.1 hmem) (hd.trans h2)
    hcap).1

/-! ### The guards are events of the past -/

/-- The leg up to the relative node `r`, for an interval that ends inside the leg. -/
def Leg.upto (L : Leg l n Ωs) (r : ℕ) : Leg l n Ωs := { L with nT := r }

/-- The leg up to a node has the same run, so the same states and data, and it keeps the sizes; its
length is the elapsed time at that node, §38.1 [sub:growth-1]. -/
theorem upto_adm {c : LegLow} {ε N0 AF Dt : ℝ} (L : Leg l n Ωs) (h : L.Adm c ε N0 AF Dt) {r : ℕ}
    (hr : r ≤ L.nT) : (L.upto r).Adm c ε N0 AF Dt ∧ (L.upto r).toRun = L.toRun ∧
      (L.upto r).uSize = L.uSize ∧ (L.upto r).p = L.p ∧ (L.upto r).A = L.A := by
  have hrun : (L.upto r).toRun = L.toRun := by simp only [Leg.upto]
  have hu : (L.upto r).uSize = L.uSize := by simp only [Leg.uSize, hrun]
  have hp : (L.upto r).p = L.p := by simp only [Leg.upto]
  have hA : (L.upto r).A = L.A := by simp only [Leg.upto]
  refine ⟨?_, hrun, hu, hp, hA⟩
  have ht : ∀ j, (L.upto r).t j = L.t j := fun j => by rw [hrun]
  have hel : ∀ j, (L.upto r).el j = L.el j := fun j => by simp only [Leg.el, ht]
  have hnT : (L.upto r).nT = r := by simp only [Leg.upto]
  have hle : L.t r ≤ L.t L.nT := part_t_mono L.toRun hr
  refine ⟨?grid, ?energy, ?base, ?norm, ?one_le_p, ?p_le, ?p_small, ?log_small, ?nodes, ?len,
    ?range, ?time, ?side, ?labels, ?cuts, ?bi_small, ?bs_small, ?ei_small, ?cells, ?rects,
    ?meas_z, ?meas_A, ?meas_H⟩
  case grid => simp only [Leg.upto]; exact h.grid
  case energy => simp only [Leg.upto]; exact h.energy
  case base => rw [hrun]; exact h.base
  case norm => simp only [Leg.upto]; exact h.norm
  case one_le_p => rw [hp]; exact h.one_le_p
  case p_le => rw [hp]; exact h.p_le
  case p_small => rw [hp, hu]; exact h.p_small
  case log_small => rw [hu, hp]; exact h.log_small
  case nodes =>
    simp only [Leg.upto]
    have := h.nodes
    omega
  case len =>
    rw [hnT, hel, hp]
    exact (sub_le_sub_right hle _).trans h.len
  case range =>
    rw [hu, hnT, ht]
    refine le_trans ?_ h.range
    have hu0 : 0 < L.uSize := one_div_pos.2 h.grid.1
    unfold Spatial.ellAt
    gcongr
  case time => simp only [Leg.upto]; exact h.time
  case side => rw [hu, ht, hp]; exact h.side
  case labels => simp only [Leg.upto]; exact h.labels
  case cuts => simp only [Leg.upto]; exact h.cuts
  case bi_small => simp only [Leg.upto]; exact h.bi_small
  case bs_small => simp only [Leg.upto]; exact h.bs_small
  case ei_small => simp only [Leg.upto]; exact h.ei_small
  case cells =>
    intro j hj
    rw [hnT] at hj
    rw [hu, ht]
    simp only [Leg.upto]
    exact h.cells j (hj.trans hr)
  case rects =>
    intro j hj
    rw [hnT] at hj
    simp only [Leg.upto]
    exact h.rects j (hj.trans hr)
  case meas_z => simp only [Leg.upto]; exact h.meas_z
  case meas_A => simp only [Leg.upto]; exact h.meas_A
  case meas_H => simp only [Leg.upto]; exact h.meas_H

end AndersonEdge
