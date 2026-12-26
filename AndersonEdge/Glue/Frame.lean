module

public import Anderson2D.Assign.Defs
public import AndersonEdge.Glue.Params
public import AndersonEdge.Stage.EdgeWarm

/-!
# The frame of the primary runs and the histories in the units of the edge

§25.2 [sub:common-path-2]: the library frame at the inverse variance `γ⁻¹`, the states of a history
with the size `u` and the variance `γ` separate, and the ranges of the stage nodes.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Free Anderson2D.Stage
open Anderson2D.Return Anderson2D.Assign

noncomputable section

namespace AndersonEdge

variable {l n : ℕ} [NeZero l] {κ : Type}

/-- The library frame of a run of Proposition 19 [pr:warm] with elapsed variance `γ`: the inverse
variance `γ⁻¹` takes the place of the size. -/
def glueFr (E γ 𝔟 aρ : ℝ) (m : ℂ) (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ) : Fr n :=
  ⟨E, γ⁻¹, 𝔟, aρ, m, g, N, k⟩

/-- The state of a history before the join `j`, with the size `u`. -/
def edgePre (u γ : ℝ) (F : Fr n) (h : Hist l n κ) (j : ℕ) : RespData l :=
  AndersonEdge.stagePre' F.E u γ F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g h.lift F.k (ptOf h.G) j

/-- The state of a history at the node `i`, with the size `u`. -/
def edgeDat (u γ : ℝ) (F : Fr n) (h : Hist l n κ) (i : ℕ) : RespData l :=
  AndersonEdge.stageData' F.E u γ F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g h.lift F.k (ptOf h.G) i

/-- A property of a history through the join `j` that reads the states at the joins and nodes
through `j` only; the labels of the cells do not enter. -/
def PathProp (u γ : ℝ) (F : Fr n) (W : HistProp l n) : Prop :=
  ∀ (κ κ' : Type) (h : Hist l n κ) (h' : Hist l n κ') (j : ℕ), j ≤ F.N →
    (∀ j' ≤ j, edgePre u γ F h j' = edgePre u γ F h' j') →
    (∀ i ≤ F.k j, edgeDat u γ F h i = edgeDat u γ F h' i) → W κ h j → W κ' h' j

/-- The ranges of a frame of §25.2 [sub:common-path-2]: the free root, the base, and the stage nodes
from `10^{-10} log 𝔟` to `60 log u`. -/
structure GlueFrame (u γ L₀ : ℝ) (F : Fr n) : Prop where
  /-- The inverse variance. -/
  var : 0 < γ ∧ γ ≤ 1 ∧ F.𝔪 = γ⁻¹
  /-- The base. -/
  base : F.𝔟 = glueBase u
  /-- The free root. -/
  root : 1 / 8 ≤ F.m.im ∧ F.m.im ≤ 1 / 2
  /-- The stages. -/
  stages : IsStageDiv F.g L₀ (dExp * Real.log F.𝔟) (60 * Real.log u) F.N F.k

/-! ### The size of a state -/

/-- The variance of the library frame at the inverse variance `γ⁻¹` is `γ`. -/
private theorem frame_var (γ : ℝ) : 1 / γ⁻¹ = γ := by rw [one_div, inv_inv]

/-- The condition of the jump and the field after the jump do not read the size of the state. -/
private theorem frame_jump (a : ℝ) (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) (t : ℝ) :
    (JumpOk (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ t ↔ JumpOk d ℰ t) ∧
      (jumpState (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ t).ν = (jumpState d ℰ t).ν := by
  classical
  have hC : (⟨a, d.β, d.G, d.ν⟩ : RespData l).C = d.C := by
    ext x z
    simp only [RespData.C, RespData.y, Matrix.of_apply]
  have hL : realL (⟨a, d.β, d.G, d.ν⟩ : RespData l) = realL d := by
    unfold realL
    rw [hC]
  have hR : jumpRinv (⟨a, d.β, d.G, d.ν⟩ : RespData l) = jumpRinv d := by
    funext x
    simp only [jumpRinv, RespData.y]
  have hΦ : jumpPhi (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ = jumpPhi d ℰ := by
    simp only [jumpPhi, hR]
  have hW : jumpW (⟨a, d.β, d.G, d.ν⟩ : RespData l) = jumpW d := by
    funext x
    simp only [jumpW, RespData.y]
  have hOk : JumpOk (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ t ↔ JumpOk d ℰ t := by
    simp only [JumpOk, hL, hΦ, hW]
  refine ⟨hOk, ?_⟩
  by_cases h : JumpOk d ℰ t
  · have h' := hOk.2 h
    have hu : h'.exists.choose = h.exists.choose := by
      have hs := h'.exists.choose_spec
      generalize h'.exists.choose = v at hs ⊢
      rw [hL, hΦ, hW] at hs
      exact h.unique hs h.exists.choose_spec
    unfold jumpState
    rw [dite_eq_left h', dite_eq_left h]
    simp only [hu, RespData.y]
  · have h' : ¬ JumpOk (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ t := fun x => h (hOk.1 x)
    unfold jumpState
    rw [dite_eq_right h', dite_eq_right h]

section Size

variable {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (E u γ 𝔟 ρ : ℝ) (m : ℂ)
  (g : GridNodes n) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
  (ω : GridSpace (Site l) n Ωs)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state before a jump at the size `u`, from that of the library at `γ⁻¹`. -/
private theorem frame_preOf (j : ℕ) (ν : Option (Site l → ℂ)) :
    AndersonEdge.stagePreOfE E u γ m g ℰ k ω j ν =
      ⟨u / m.im, (Anderson2D.Stage.stagePreOfE E γ⁻¹ m g ℰ k ω j ν).β,
        (Anderson2D.Stage.stagePreOfE E γ⁻¹ m g ℰ k ω j ν).G,
        (Anderson2D.Stage.stagePreOfE E γ⁻¹ m g ℰ k ω j ν).ν⟩ := by
  simp only [AndersonEdge.stagePreOfE, Anderson2D.Stage.stagePreOfE, AndersonEdge.baseData,
    Anderson2D.Stage.baseData, frame_var]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root after a jump is that of the library. -/
private theorem frame_post (j : ℕ) (ν : Option (Site l → ℂ)) :
    AndersonEdge.stagePostE E u γ 𝔟 m g ℰ k ω j ν =
      Anderson2D.Stage.stagePostE E γ⁻¹ 𝔟 m g ℰ k ω j ν := by
  have h := frame_jump (u / m.im) (Anderson2D.Stage.stagePreOfE E γ⁻¹ m g ℰ k ω j ν) (ℰ j ω)
    (tStar 𝔟)
  rw [← frame_preOf E u γ m g ℰ k ω j ν] at h
  classical
  unfold AndersonEdge.stagePostE Anderson2D.Stage.stagePostE
  refine congrArg (Option.bind ν) (funext fun _ => ?_)
  exact if_congr h.1 (by rw [h.2]) rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The roots at the joins are those of the library. -/
private theorem frame_preRoot (j : ℕ) :
    AndersonEdge.stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j =
      Anderson2D.Stage.stagePreRootE E γ⁻¹ 𝔟 ρ m g ℰ k ω j := by
  induction j with
  | zero =>
    simp only [AndersonEdge.stagePreRootE, Anderson2D.Stage.stagePreRootE, frame_var]
  | succ j ih =>
    simp only [AndersonEdge.stagePreRootE, Anderson2D.Stage.stagePreRootE, ih, frame_post,
      frame_var]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The roots at the nodes are those of the library. -/
private theorem frame_root (i : ℕ) :
    AndersonEdge.stageRootE E u γ 𝔟 ρ m g ℰ k ω i =
      Anderson2D.Stage.stageRootE E γ⁻¹ 𝔟 ρ m g ℰ k ω i := by
  simp only [AndersonEdge.stageRootE, Anderson2D.Stage.stageRootE, frame_preRoot, frame_post,
    frame_var]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The states before the joins differ from those of the library only in the size `u/Y`. -/
private theorem frame_pre (j : ℕ) :
    AndersonEdge.stagePreE E u γ 𝔟 ρ m g ℰ k ω j =
      ⟨u / m.im, (Anderson2D.Stage.stagePreE E γ⁻¹ 𝔟 ρ m g ℰ k ω j).β,
        (Anderson2D.Stage.stagePreE E γ⁻¹ 𝔟 ρ m g ℰ k ω j).G,
        (Anderson2D.Stage.stagePreE E γ⁻¹ 𝔟 ρ m g ℰ k ω j).ν⟩ := by
  simp only [AndersonEdge.stagePreE, Anderson2D.Stage.stagePreE, frame_preRoot]
  exact frame_preOf E u γ m g ℰ k ω j _

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The states at the nodes differ from those of the library only in the size `u/Y`. -/
private theorem frame_data (i : ℕ) :
    AndersonEdge.stageDataE E u γ 𝔟 ρ m g ℰ k ω i =
      ⟨u / m.im, (Anderson2D.Stage.stageDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω i).β,
        (Anderson2D.Stage.stageDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω i).G,
        (Anderson2D.Stage.stageDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω i).ν⟩ := by
  unfold AndersonEdge.stageDataE Anderson2D.Stage.stageDataE
  split_ifs
  · simp only [AndersonEdge.clData, Anderson2D.Evol.clData, frame_var]
  · simp only [AndersonEdge.baseData, Anderson2D.Stage.baseData, frame_root, frame_var]

end Size

/-- The states of the edge evolution differ from those of the library frame only in the size, which
is `u/Y`; so the covariance, the field and the kernel of a history are the same. -/
theorem hist_edge (E u γ 𝔟 aρ : ℝ) (m : ℂ) (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ)
    (h : Hist l n κ) :
    (∀ j, edgePre u γ (glueFr E γ 𝔟 aρ m g N k) h j =
      ⟨u / m.im, (h.pre (glueFr E γ 𝔟 aρ m g N k) j).β, (h.pre (glueFr E γ 𝔟 aρ m g N k) j).G,
        (h.pre (glueFr E γ 𝔟 aρ m g N k) j).ν⟩) ∧
    ∀ i, edgeDat u γ (glueFr E γ 𝔟 aρ m g N k) h i =
      ⟨u / m.im, (h.dat (glueFr E γ 𝔟 aρ m g N k) i).β, (h.dat (glueFr E γ 𝔟 aρ m g N k) i).G,
        (h.dat (glueFr E γ 𝔟 aρ m g N k) i).ν⟩ := by
  refine ⟨fun j => ?_, fun i => ?_⟩
  · simp only [edgePre, Hist.pre, glueFr, AndersonEdge.stagePre', Anderson2D.Stage.stagePre']
    exact frame_pre E u γ 𝔟 _ m g _ k _ j
  · simp only [edgeDat, Hist.dat, glueFr, AndersonEdge.stageData', Anderson2D.Stage.stageData']
    exact frame_data E u γ 𝔟 _ m g _ k _ i

/-! ### The node times -/

/-- The node times increase weakly in the index. -/
private theorem frame_time_mono (g : GridNodes n) : Monotone (gridTime g) :=
  fun _ _ h => g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- The node times increase strictly up to the last node. -/
private theorem frame_time_lt (g : GridNodes n) {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    gridTime g a < gridTime g b :=
  g.strictMono (Fin.mk_lt_mk.2 (by omega))

/-- The first node time is zero. -/
private theorem frame_time_zero (g : GridNodes n) : gridTime g 0 = 0 := by
  have e : (⟨min 0 n, Nat.lt_succ_of_le (min_le_right 0 n)⟩ : Fin (n + 1)) = 0 :=
    Fin.ext (Nat.zero_min n)
  unfold gridTime
  rw [e]
  exact g.time_zero

/-- The step variances from the node `a` to the node `b` add up to the difference of the remaining
variances. -/
private theorem frame_sum (g : GridNodes n) (γ : ℝ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    (∑ i : Fin n, if a ≤ (i : ℕ) ∧ (i : ℕ) < b then g.stepVar γ i else 0) =
      remVar γ (gridTime g a) - remVar γ (gridTime g b) := by
  have h1 : ∀ i : Fin n, g.stepVar γ i =
      remVar γ (gridTime g i) - remVar γ (gridTime g ((i : ℕ) + 1)) := fun i => by
    have a1 : gridTime g i = g.time i.castSucc :=
      congrArg g.time (Fin.ext (min_eq_left i.isLt.le))
    have a2 : gridTime g ((i : ℕ) + 1) = g.time i.succ :=
      congrArg g.time (Fin.ext (min_eq_left (Nat.succ_le_of_lt i.isLt)))
    rw [a1, a2, GridNodes.stepVar]
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => if a ≤ i ∧ i < b then
    remVar γ (gridTime g i) - remVar γ (gridTime g (i + 1)) else 0), ← Finset.sum_filter]
  have e : (Finset.range n).filter (fun i => a ≤ i ∧ i < b) = Finset.Ico a b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [e, Finset.sum_Ico_eq_sum_range]
  refine (Finset.sum_range_sub' (fun i => remVar γ (gridTime g (a + i))) (b - a)).trans ?_
  simp only [Nat.add_zero, Nat.add_sub_cancel' hab]

/-- A frame of §25.2 [sub:common-path-2] is admissible for the assignment: increasing stage nodes, a
nonempty first stage and `σ_j² ≤ 𝔟^{b_j}β_j`; there are at most `61 log u + 1` stages. -/
theorem frame_ok (L₀ : ℝ) (hL : 1 ≤ L₀) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (u γ : ℝ) (n : ℕ) (F : Fr n), u₀ ≤ u → GlueFrame u γ L₀ F →
      F.OK (1 / 8) ∧ (F.N : ℝ) + 1 ≤ 61 * Real.log u + 2 ∧
      ∀ j ≤ F.N, 0 < F.sig j ∧ F.sig j ≤ 1 ∧ 0 < F.bet j ∧ F.bet j ≤ F.m.im ^ 2 * γ ∧
        F.m.im ^ 2 * γ * u ^ (-(60 : ℝ)) ≤ F.bet j := by
  refine ⟨Real.exp (6400000000 * L₀), Real.one_le_exp (by positivity), ?_⟩
  intro u γ n F hu hF
  have hu0 : 0 < u := (Real.exp_pos _).trans_le hu
  have hlu : 6400000000 * L₀ ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hu
  have hlu0 : 0 < Real.log u := by linarith
  have hu1 : 1 ≤ u := (Real.one_le_exp (by positivity)).trans hu
  obtain ⟨hγ, hγ1, h𝔪⟩ := hF.var
  obtain ⟨hY1, hY2⟩ := hF.root
  obtain ⟨hk, hkn, hs0, hsw, hstage⟩ := hF.stages
  have hY0 : 0 < F.m.im := by linarith
  have h𝔟 : 1 ≤ F.𝔟 := by
    rw [hF.base, glueBase]
    exact Real.one_le_rpow hu1 (by norm_num)
  have h𝔟0 : 0 < F.𝔟 := by linarith
  have hlb : Real.log F.𝔟 = 1 / 10000 * Real.log u := by
    rw [hF.base, glueBase, Real.log_rpow hu0]
  have hlb0 : 0 < Real.log F.𝔟 := by
    rw [hlb]
    positivity
  have hs00 : 0 < dExp * Real.log F.𝔟 := mul_pos (by norm_num [dExp]) hlb0
  have hk0 : 0 < F.k 0 := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, frame_time_zero] at hs0
    linarith
  have hrows : ∀ j ≤ F.N, F.lo j < F.k j ∧ F.k j ≤ n ∧
      gridTime F.g (F.k j) - gridTime F.g (F.lo j) ≤ bjExp * Real.log F.𝔟 ∧
      0 ≤ gridTime F.g (F.k j) ∧ gridTime F.g (F.k j) ≤ 60 * Real.log u := by
    intro j hj
    have hkj : F.k j ≤ n := (hk.monotone hj).trans hkn
    have h1 : 0 ≤ gridTime F.g (F.k j) := by
      rw [← frame_time_zero F.g]
      exact frame_time_mono F.g (Nat.zero_le _)
    have h2 : gridTime F.g (F.k j) ≤ 60 * Real.log u := by
      rw [← hsw]
      exact frame_time_mono F.g (hk.monotone hj)
    cases j with
    | zero =>
      refine ⟨hk0, hkj, ?_, h1, h2⟩
      change gridTime F.g (F.k 0) - gridTime F.g 0 ≤ _
      rw [frame_time_zero, hs0, sub_zero]
      exact mul_le_mul_of_nonneg_right (by norm_num [dExp, bjExp]) hlb0.le
    | succ j =>
      refine ⟨hk (Nat.lt_succ_self j), hkj, ?_, h1, h2⟩
      refine (hstage j (by omega)).2.trans ?_
      rw [hlb, show bjExp = 1e-4 / 32 from rfl]
      norm_num
      linarith
  have hN : (F.N : ℝ) ≤ 60 * Real.log u := by
    have h1 : ∀ j ≤ F.N, (j : ℝ) * L₀ ≤ gridTime F.g (F.k j) - gridTime F.g (F.k 0) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have a1 := ih (by omega)
        have a2 := (hstage j (by omega)).1
        push_cast
        linarith
    have h2 := h1 F.N le_rfl
    rw [hsw, hs0] at h2
    nlinarith [Nat.cast_nonneg (α := ℝ) F.N]
  have h𝔪1 : 1 ≤ F.𝔪 := by
    rw [h𝔪]
    exact (one_le_inv₀ hγ).2 hγ1
  have e𝔪 : 1 / F.𝔪 = γ := by rw [h𝔪, frame_var]
  have hvar : ∀ j ≤ F.N, F.var j =
      remVar γ (gridTime F.g (F.lo j)) - remVar γ (gridTime F.g (F.k j)) := by
    intro j hj
    obtain ⟨a1, a2, -⟩ := hrows j hj
    unfold Fr.var
    rw [e𝔪]
    exact frame_sum F.g γ a1.le a2
  have hbet : ∀ j, F.bet j = F.m.im ^ 2 * (γ * Real.exp (-gridTime F.g (F.k j))) := fun j => by
    unfold Fr.bet remVar
    rw [e𝔪]
  have hvpos : ∀ j ≤ F.N, 0 < F.var j := by
    intro j hj
    obtain ⟨a1, a2, -⟩ := hrows j hj
    have a3 := frame_time_lt F.g a1 a2
    rw [hvar j hj]
    unfold remVar
    exact sub_pos.2 (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hγ)
  have hvle : ∀ j ≤ F.N, F.var j ≤ γ * Real.exp (-gridTime F.g (F.lo j)) := by
    intro j hj
    rw [hvar j hj]
    unfold remVar
    have : 0 ≤ γ * Real.exp (-gridTime F.g (F.k j)) := by positivity
    linarith
  have hsq : ∀ j ≤ F.N, F.sig j ^ 2 = F.m.im ^ 2 * F.var j := fun j hj => by
    unfold Fr.sig
    rw [mul_pow, Real.sq_sqrt (hvpos j hj).le]
  refine ⟨⟨h𝔪1, h𝔟, by norm_num, hY1, hk, hkn, hk0, fun j hj => ?_⟩, by linarith,
    fun j hj => ?_⟩
  · obtain ⟨-, -, a3, -⟩ := hrows j hj
    have h1 : Real.exp (-gridTime F.g (F.lo j)) ≤
        F.𝔟 ^ bjExp * Real.exp (-gridTime F.g (F.k j)) := by
      rw [Real.rpow_def_of_pos h𝔟0, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : F.var j ≤ γ * (F.𝔟 ^ bjExp * Real.exp (-gridTime F.g (F.k j))) :=
      (hvle j hj).trans (mul_le_mul_of_nonneg_left h1 hγ.le)
    rw [hsq j hj, hbet]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg F.m.im)).trans (le_of_eq ?_)
    ring
  · obtain ⟨-, -, -, a4, a5⟩ := hrows j hj
    have hsig : 0 < F.sig j := mul_pos hY0 (Real.sqrt_pos.2 (hvpos j hj))
    have hsig1 : F.sig j ≤ 1 := by
      have h1 : F.var j ≤ 1 := by
        have h2 : 0 ≤ gridTime F.g (F.lo j) := by
          rw [← frame_time_zero F.g]
          exact frame_time_mono F.g (Nat.zero_le _)
        have h3 : Real.exp (-gridTime F.g (F.lo j)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        refine (hvle j hj).trans ?_
        exact (mul_le_of_le_one_right hγ.le h3).trans hγ1
      have h4 : Real.sqrt (F.var j) ≤ 1 := Real.sqrt_le_one.2 h1
      unfold Fr.sig
      exact (mul_le_of_le_one_right hY0.le h4).trans (by linarith)
    refine ⟨hsig, hsig1, ?_, ?_, ?_⟩
    · rw [hbet]
      positivity
    · rw [hbet]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (by linarith))
    · have h1 : u ^ (-(60 : ℝ)) ≤ Real.exp (-gridTime F.g (F.k j)) := by
        rw [Real.rpow_def_of_pos hu0]
        exact Real.exp_le_exp.2 (by linarith)
      rw [hbet, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hγ.le) (sq_nonneg _)

/-! ### The scale of a state -/

/-- A frame whose base mass is `γ⁻¹` is the frame `glueFr` of its own fields. -/
private theorem frame_eta {F : Fr n} {γ : ℝ} (h : F.𝔪 = γ⁻¹) :
    glueFr F.E γ F.𝔟 F.aρ F.m F.g F.N F.k = F := by
  cases F
  subst h
  simp only [glueFr]

/-- The width of the state of the library before the join `j` is `β_j`. -/
private theorem frame_beta (F : Fr n) (H : Hist l n κ) (j : ℕ) : (H.pre F j).β = F.bet j := by
  simp only [Hist.pre, Anderson2D.Stage.stagePre', Anderson2D.Stage.stagePreE,
    Anderson2D.Stage.stagePreOfE, Anderson2D.Stage.baseData, Fr.bet]

-- The upper bound in the statement of `frame_length` is `32u^{31}/h`.

/-- The scale of a primary state at a join, §25.2 [sub:common-path-2]: `d.h = β_jY/u` is the same
for all histories, the diffusion length is between `u/h` and `16u^{31}/h` for the mesh `h² = uγ`. -/
theorem frame_length (L₀ : ℝ) (hL : 1 ≤ L₀) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (u γ h : ℝ) (n : ℕ) (F : Fr n), u₀ ≤ u → GlueFrame u γ L₀ F → 0 < h → h ^ 2 = u * γ →
    ∀ (l : ℕ) [NeZero l] (κ : Type) (H : Hist l n κ), ∀ j ≤ F.N,
      (edgePre u γ F H j).h = F.bet j * F.m.im / u ∧
        u / h ≤ ellOf (edgePre u γ F H j) ∧ ellOf (edgePre u γ F H j) ≤ 32 * u ^ 31 / h := by
  obtain ⟨u₀, hu₀, Hok⟩ := frame_ok L₀ hL
  refine ⟨u₀, hu₀, fun u γ h n F hu hF hh hsq l _ κ H j hj => ?_⟩
  have hu1 : 1 ≤ u := hu₀.trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨-, -, -, hb1, hb2⟩ := (Hok u γ n F hu hF).2.2 j hj
  obtain ⟨hγ, -, h𝔪⟩ := hF.var
  obtain ⟨hY1, hY2⟩ := hF.root
  have hY0 : 0 < F.m.im := by linarith
  have e := (hist_edge F.E u γ F.𝔟 F.aρ F.m F.g F.N F.k H).1 j
  rw [frame_eta h𝔪, frame_beta] at e
  have eh : (edgePre u γ F H j).h = F.bet j * F.m.im / u := by
    rw [e]
    simp only [RespData.h, div_div_eq_mul_div]
  have eγ : γ = h ^ 2 / u := by
    rw [hsq]
    field_simp
  have hu60 : u ^ (-(60 : ℝ)) = (u ^ 60)⁻¹ := by
    rw [Real.rpow_neg hu0.le]
    norm_num
  rw [hu60] at hb2
  have hbet0 : 0 < F.bet j := lt_of_lt_of_le (by positivity) hb2
  have h0 : 0 < F.bet j * F.m.im / u := by positivity
  -- the two bounds of `d.h`
  have hup : F.bet j * F.m.im / u ≤ (h / u) ^ 2 := by
    have a1 : F.m.im ^ 3 ≤ 1 := pow_le_one₀ hY0.le (by linarith)
    calc F.bet j * F.m.im / u ≤ F.m.im ^ 2 * γ * F.m.im / u := by gcongr
      _ = F.m.im ^ 3 * (h / u) ^ 2 := by
        rw [eγ]
        field_simp
      _ ≤ (h / u) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) a1
  have hlo : (h / (32 * u ^ 31)) ^ 2 ≤ F.bet j * F.m.im / u := by
    have a1 : (1 / 8 : ℝ) ^ 3 ≤ F.m.im ^ 3 := pow_le_pow_left₀ (by norm_num) hY1 3
    have a2 : (1 / 1024 : ℝ) ≤ F.m.im ^ 3 := le_trans (by norm_num) a1
    calc (h / (32 * u ^ 31)) ^ 2 = 1 / 1024 * (h ^ 2 / u ^ 62) := by ring
      _ ≤ F.m.im ^ 3 * (h ^ 2 / u ^ 62) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ = F.m.im ^ 2 * γ * (u ^ 60)⁻¹ * F.m.im / u := by
        rw [eγ]
        field_simp
      _ ≤ F.bet j * F.m.im / u := by gcongr
  have s1 : Real.sqrt (F.bet j * F.m.im / u) ≤ h / u :=
    Real.sqrt_le_iff.2 ⟨by positivity, hup⟩
  have s2 : h / (32 * u ^ 31) ≤ Real.sqrt (F.bet j * F.m.im / u) :=
    (Real.le_sqrt (by positivity) h0.le).2 hlo
  have s0 : 0 < Real.sqrt (F.bet j * F.m.im / u) := Real.sqrt_pos.2 h0
  refine ⟨eh, ?_, ?_⟩
  · unfold ellOf
    rw [eh]
    refine le_trans (le_of_eq ?_) (one_div_le_one_div_of_le s0 s1)
    rw [one_div_div]
  · unfold ellOf
    rw [eh]
    refine (one_div_le_one_div_of_le (by positivity) s2).trans (le_of_eq ?_)
    rw [one_div_div]

/-! ### The geometry and the grid -/

/-- On a finite torus every partition is a partition of the class of §15.1 for a large constant, so
the geometry in the units of the library frame is not a restriction. -/
theorem cell_geom_any (l : ℕ) [NeZero l] (h₀ : ℝ) (hh : 0 < h₀) : ∃ Cc : ℝ, 0 < Cc ∧
    ∀ (d : RespData l) (κc : Type) (cell : Site l → κc), d.h = h₀ → CellGeom d cell Cc := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hs : 0 < Real.sqrt h₀ := Real.sqrt_pos.2 hh
  refine ⟨(l : ℝ) ^ 2 + l * Real.sqrt h₀, by positivity, fun d κc cell hd => ?_⟩
  classical
  refine ⟨fun x z _ => ?_, fun x₀ t ht => ?_⟩
  · have hc : ∀ a b : ZMod l, cyclicDist a b ≤ l := fun a b =>
      (min_le_left _ _).trans (ZMod.val_lt _).le
    have h1 : (torusDist x z : ℝ) ≤ l := by exact_mod_cast max_le (hc x.1 z.1) (hc x.2 z.2)
    rw [hd, le_div_iff₀ hs]
    refine (mul_le_mul_of_nonneg_right h1 hs.le).trans ?_
    exact le_add_of_nonneg_left (sq_nonneg _)
  · have h1 : ((Finset.univ.filter fun z => (torusDist x₀ z : ℝ) ≤ t / Real.sqrt d.h).image
        cell).card ≤ l * l := by
      refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq ?_)
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
    have h2 : (((Finset.univ.filter fun z => (torusDist x₀ z : ℝ) ≤ t / Real.sqrt d.h).image
        cell).card : ℝ) ≤ (l : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ (l : ℝ) ^ 2 + l * Real.sqrt h₀ := by positivity
    have h4 : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 + l * Real.sqrt h₀ :=
      le_add_of_nonneg_right (mul_nonneg hl.le hs.le)
    exact (h2.trans h4).trans
      (le_mul_of_one_le_right h3 (one_le_pow₀ (show (1 : ℝ) ≤ 1 + t by linarith)))

/-- A grid with any mesh whose nodes contain a division of `[10^{-10} log 𝔟, 60 log u]` into stages
of length between `L₀` and `2L₀`, §25.2 [sub:common-path-2]. -/
theorem stageGrid_exists (L₀ : ℝ) (hL : 1 ≤ L₀) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    ∀ V Ag : ℝ, 1 < V → ∃ (n : ℕ) (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), g.MeshCond V Ag ∧
      IsStageDiv g L₀ (dExp * Real.log (glueBase u)) (60 * Real.log u) N k ∧ 1 ≤ k 0 := by
  refine ⟨Real.exp L₀, Real.one_le_exp (by linarith), fun u hu V Ag hV => ?_⟩
  have hu0 : 0 < u := (Real.exp_pos _).trans_le hu
  have hlu : L₀ ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hu
  have hε : 0 < V ^ (-Ag) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = dExp * Real.log (glueBase u) := ⟨_, rfl⟩
  have es : s₀ = 1e-10 * (1 / 10000 * Real.log u) := by
    rw [hs₀, glueBase, Real.log_rpow hu0, show dExp = 1e-10 from rfl]
  have hs0 : 0 < s₀ := by
    rw [es]
    have : 0 < Real.log u := by linarith
    positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 60 * Real.log u - s₀ := ⟨_, rfl⟩
  have hDL : L₀ ≤ D := by
    rw [hD, es]
    norm_num
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊D / L₀⌋₊ := ⟨_, rfl⟩
  have hL0 : 0 < L₀ := by linarith
  have hN1 : 1 ≤ N := by
    rw [hN]
    refine Nat.le_floor ?_
    rw [Nat.cast_one, one_le_div hL0]
    exact hDL
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNle : (N : ℝ) * L₀ ≤ D := by
    rw [hN]
    exact (le_div_iff₀ hL0).1 (Nat.floor_le (div_nonneg (by linarith) hL0.le))
  have hNlt : D < (N + 1) * L₀ := by
    rw [hN]
    exact (div_lt_iff₀ hL0).1 (Nat.lt_floor_add_one _)
  obtain ⟨len, hlen⟩ : ∃ len : ℝ, len = D / N := ⟨_, rfl⟩
  have hlen1 : L₀ ≤ len := by
    rw [hlen, le_div_iff₀ hN0, mul_comm]
    exact hNle
  have hlen2 : len ≤ 2 * L₀ := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    rw [hlen, div_le_iff₀ hN0]
    nlinarith
  have hlen0 : 0 < len := by linarith
  -- the number of steps before the first join and in one stage
  have steps : ∀ x : ℝ, 0 < x → ∃ M : ℕ, 0 < M ∧ x / M ≤ V ^ (-Ag) := by
    intro x hx
    refine ⟨⌈x / V ^ (-Ag)⌉₊, Nat.ceil_pos.2 (div_pos hx hε), ?_⟩
    have h1 : (0 : ℝ) < ⌈x / V ^ (-Ag)⌉₊ := by
      exact_mod_cast Nat.ceil_pos.2 (div_pos hx hε)
    rw [div_le_iff₀ h1, mul_comm]
    exact (div_le_iff₀ hε).1 (Nat.le_ceil _)
  obtain ⟨M₀, hM₀, hm₀⟩ := steps s₀ hs0
  obtain ⟨M, hM, hm⟩ := steps len hlen0
  have hM₀' : (0 : ℝ) < M₀ := by exact_mod_cast hM₀
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = s₀ / M₀ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = len / M := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact div_pos hs0 hM₀'
  have hb0 : 0 < b := by
    rw [hb]
    exact div_pos hlen0 hM'
  have haM : (M₀ : ℝ) * a = s₀ := by
    rw [ha]
    field_simp
  have hbM : (M : ℝ) * b = len := by
    rw [hb]
    field_simp
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun i : ℕ =>
      if i ≤ M₀ then (i : ℝ) * a else s₀ + ((i : ℝ) - M₀) * b := ⟨_, rfl⟩
  have hstep : ∀ i : ℕ, t (i + 1) - t i = if i < M₀ then a else b := by
    intro i
    simp only [ht]
    rcases lt_trichotomy i M₀ with h | h | h
    · rw [ite_eq_left (show i + 1 ≤ M₀ by omega), ite_eq_left h.le, ite_eq_left h]
      push_cast
      ring
    · rw [ite_eq_right (show ¬ i + 1 ≤ M₀ by omega), ite_eq_left h.le,
        ite_eq_right (show ¬ i < M₀ by omega),
        ← haM, h]
      push_cast
      ring
    · rw [ite_eq_right (show ¬ i + 1 ≤ M₀ by omega), ite_eq_right (show ¬ i ≤ M₀ by omega),
        ite_eq_right (show ¬ i < M₀ by omega)]
      push_cast
      ring
  have htm : StrictMono t := strictMono_nat_of_lt_succ fun i => by
    have h1 := hstep i
    have h2 : 0 < if i < M₀ then a else b := by
      split_ifs
      exacts [ha0, hb0]
    linarith
  have htk : ∀ j : ℕ, t (M₀ + j * M) = s₀ + j * len := by
    intro j
    simp only [ht]
    split_ifs with h
    · have h1 : j * M = 0 := by omega
      have h2 : j = 0 := (Nat.mul_eq_zero.1 h1).resolve_right hM.ne'
      subst h2
      simp [haM]
    · rw [← hbM]
      push_cast
      ring
  obtain ⟨g, hg⟩ : ∃ g : GridNodes (M₀ + N * M), ∀ i, g.time i = t i :=
    ⟨⟨fun i => t i, by simp [ht], fun _ _ h => htm h⟩, fun _ => rfl⟩
  have hgt : ∀ j ≤ N, gridTime g (M₀ + j * M) = s₀ + j * len := by
    intro j hj
    have h1 : M₀ + j * M ≤ M₀ + N * M := Nat.add_le_add_left (Nat.mul_le_mul_right M hj) M₀
    unfold gridTime
    rw [hg]
    simp only [min_eq_left h1]
    exact htk j
  refine ⟨_, g, N, fun j => M₀ + j * M, ?_, ⟨?_, le_rfl, ?_, ?_, ?_⟩,
    by simpa using Nat.succ_le_of_lt hM₀⟩
  · refine Real.iSup_le (fun i => ?_) hε.le
    rw [hg, hg, Fin.val_succ, Fin.val_castSucc, hstep]
    split_ifs
    · rw [ha]
      exact hm₀
    · rw [hb]
      exact hm
  · exact strictMono_nat_of_lt_succ fun j => by
      rw [Nat.succ_mul]
      omega
  · rw [hgt 0 (Nat.zero_le _), ← hs₀]
    simp
  · rw [hgt N le_rfl, hlen, hD]
    field_simp
    ring
  · intro j hj
    rw [hgt j hj.le, hgt (j + 1) hj]
    have e : s₀ + ((j + 1 : ℕ) : ℝ) * len - (s₀ + (j : ℝ) * len) = len := by
      push_cast
      ring
    rw [e]
    exact ⟨hlen1, hlen2⟩

/-! ### The past of `s_w` -/

/-- Two histories that agree in the past of `s_w` have the same states: at the joins through `N` and
at the nodes through the one of `s_w`. -/
theorem hist_past (u γ : ℝ) (F : Fr n) (hk : StrictMono F.k) (h h' : Hist l n κ)
    (hh : h.Agree F h') :
    (∀ j ≤ F.N, edgePre u γ F h j = edgePre u γ F h' j) ∧
      ∀ i ≤ F.k F.N, edgeDat u γ F h i = edgeDat u γ F h' i := by
  have hX : ∀ i ≤ F.k F.N, gridX F.g γ i (ptOf h.G) = gridX F.g γ i (ptOf h'.G) := by
    intro i hi
    funext x
    unfold gridX ptOf
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · simp only [hh.G j (hj.trans_le hi)]
    · rfl
  have hE : ∀ j ≤ F.N, stageCorrE' h.lift j (ptOf h.G) = stageCorrE' h'.lift j (ptOf h'.G) := by
    intro j hj
    unfold stageCorrE' Hist.lift
    simp only [hh.cell j hj, hh.V j hj, hh.Φ j hj]
  have hB : ∀ j ≤ F.N + 1, stageBaseE F.m.im (stageCorrE' h.lift) (ptOf h.G) j =
      stageBaseE F.m.im (stageCorrE' h'.lift) (ptOf h'.G) j := by
    intro j hj
    unfold stageBaseE
    rw [Finset.sum_congr rfl fun j' hj' => hE j' (by have := Finset.mem_range.1 hj'; omega)]
  have hroot : ∀ i ≤ F.k F.N,
      Anderson2D.Evol.rootPath F.E γ (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (ptOf h.G) i =
        Anderson2D.Evol.rootPath F.E γ (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (ptOf h'.G) i := by
    intro i
    induction i with
    | zero =>
      intro hi
      simp only [Anderson2D.Evol.rootPath, hX 0 hi]
    | succ i ih =>
      intro hi
      simp only [Anderson2D.Evol.rootPath, ih (by omega), hX (i + 1) hi]
  have hrun : ∀ (H0 : Matrix (Site l) (Site l) ℂ) (k₀ : ℕ) (ν₀ : Option (Site l → ℂ)) (r : ℕ),
      k₀ + r ≤ F.k F.N →
      baseRun H0 F.E γ (((l : ℝ) ^ 2) ^ (-F.aρ)) F.g (ptOf h.G) k₀ ν₀ r =
        baseRun H0 F.E γ (((l : ℝ) ^ 2) ^ (-F.aρ)) F.g (ptOf h'.G) k₀ ν₀ r := by
    intro H0 k₀ ν₀ r
    induction r with
    | zero =>
      intro _
      simp only [baseRun]
    | succ r ih =>
      intro hr
      simp only [baseRun, ih (by omega), hX (k₀ + r + 1) (by omega)]
  have hO : ∀ j ≤ F.N, ∀ ν,
      AndersonEdge.stagePreOfE F.E u γ F.m F.g (stageCorrE' h.lift) F.k (ptOf h.G) j ν =
        AndersonEdge.stagePreOfE F.E u γ F.m F.g (stageCorrE' h'.lift) F.k (ptOf h'.G) j ν := by
    intro j hj ν
    unfold AndersonEdge.stagePreOfE
    rw [hB j (by omega), hX (F.k j) (hk.monotone hj)]
  have hP : ∀ j ≤ F.N, ∀ ν,
      AndersonEdge.stagePostE F.E u γ F.𝔟 F.m F.g (stageCorrE' h.lift) F.k (ptOf h.G) j ν =
        AndersonEdge.stagePostE F.E u γ F.𝔟 F.m F.g (stageCorrE' h'.lift) F.k (ptOf h'.G) j ν := by
    intro j hj ν
    unfold AndersonEdge.stagePostE
    rw [hO j hj ν, hE j hj]
  have hR : ∀ j ≤ F.N, AndersonEdge.stagePreRootE F.E u γ F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g
      (stageCorrE' h.lift) F.k (ptOf h.G) j =
      AndersonEdge.stagePreRootE F.E u γ F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g
        (stageCorrE' h'.lift) F.k (ptOf h'.G) j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [AndersonEdge.stagePreRootE]
      exact hroot _ (hk.monotone (Nat.zero_le _))
    | succ j ih =>
      intro hj
      have hj' : j ≤ F.N := by omega
      simp only [AndersonEdge.stagePreRootE, ih hj', hP j hj', hB (j + 1) (by omega)]
      refine hrun _ _ _ _ ?_
      have h1 := hk.monotone hj
      have h2 := hk.monotone (Nat.le_succ j)
      simp only [Nat.succ_eq_add_one] at h2
      omega
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · simp only [edgePre, AndersonEdge.stagePre', AndersonEdge.stagePreE]
    rw [hR j hj, hO j hj]
  · simp only [edgeDat, AndersonEdge.stageData', AndersonEdge.stageDataE]
    split_ifs with h0
    · rw [hX i hi, hroot i hi]
    · have hJ : F.k (lastJoin F.k i) ≤ i :=
        Nat.findGreatest_spec (P := fun j => F.k j ≤ i) (Nat.zero_le i) (not_lt.1 h0)
      have hJN : lastJoin F.k i ≤ F.N := hk.le_iff_le.1 (hJ.trans hi)
      simp only [AndersonEdge.stageRootE, ite_eq_right h0]
      rw [hB _ (by omega), hX i hi, hR _ hJN, hP _ hJN, hrun _ _ _ _ (by omega)]

end AndersonEdge
