module

public import Anderson2D.Unif.LegRecovery
public import Anderson2D.Unif.LegTrack
public import Anderson2D.Flow.Sources
public import Anderson2D.Flow.SitePairsPaper
public import Anderson2D.Unif.RestartSources
public import Anderson2D.Unif.RestartSitePairs
public import Anderson2D.Unif.RestartEntry
public import Anderson2D.Unif.OutgoingComp
public import Anderson2D.Unif.LegTrackStop

/-!
# The uniform estimates of the returns

§18.2 [re:uniform]: the joint stop of the legs, the common event at a return, and the
uniform estimates at the incoming trace of every return reached before the joint stop.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

section Assembly

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The joint stop of the legs (§18.2, §10.3.2 [sc-B22-2]): the first `j` such that the leg in
force at the absolute node `ret 0 + j` is not alive through `ret 0 + j + 1` (the guard stops of
that leg, and the stop at the incoming trace of every earlier leg), capped at
`min(ret(J+1), n) − ret 0`. -/
def LegRun.uStop (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) : ℕ :=
  firstBad (fun j ω => ¬ R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1))
    (min (R.ret (R.J + 1)) n - R.ret 0) ω

/-- The common event of §18.2 at a return of time `T`: entry cap `e^{α_ret T}`, (10.7)
at order `n`, the (6.1) error `e`, and (10.8) on
`ran Δ_c + ℂe_x`, `c < N`, through order `m₀` with regularizer `e^{−T/200}`. -/
def UnifGood (d : RespData l) (cg : Spatial.CellGrid l) (N : ℕ)
    (Δ : ℕ → Matrix (Site l) (Site l) ℂ) (αret T q Hn An : ℝ) (n m₀ : ℕ) (S : ℕ → ℝ) (m : ℂ)
    (ρ₀ e : ℝ) : Prop :=
  LogCapLe d (αret * T) ∧ PreReturn d cg q (Real.exp (αret * T)) Hn An n ∧ EmpErr d m ρ₀ e ∧
    ∀ c < N, ∀ x, SourceBoundOn d (srcSpace (Δ c) x) (Real.exp (-(T / 200))) m₀ S

end Assembly

/-! ### The regime of the warm entrance

The run hypotheses of §18.2 with `J ≥ 1` force a torus of side `L ≥ e^{41666}`, and the warm
entrance of §9.1.2 at the first return node is a gapped positive root of (4.2) there. -/

section Regime

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The positive field of the low entrance (§9.1.2, item 1) forces a gapped positive root: if the
data of the state `(Z, s)` for `H₀ + diag Z` satisfy `EntranceLow`, then `(Z, s)` lies in the
root domain, so (4.2) has a gapped positive root for `H₀ + diag Z` at `β = γe^{−s}`. -/
theorem uniform_entranceLow_root (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (i qin εi Kf Cm ym : ℝ) (m : ℂ) (ρ₀ e b B κm κp : ℝ)
    (G : Spatial.CellGrid l) (low : Finset ℕ) (K : ℕ → ℝ)
    (h : EntranceLow (stateData' H0 E γ p) i qin εi Kf Cm ym m ρ₀ e b B κm κp G low K) :
    p ∈ rootDomain' H0 E γ := by
  by_contra hn
  have hy := (h.2.1 0).1
  simp only [RespData.y, stateData', rootField', hn, dite_false, Pi.zero_apply,
    Complex.zero_im, lt_irrefl] at hy

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The warm entrance at the first return node of a multi-leg run (§18.2, §9.1.2): on the
entrance event, the start state of leg `0` lies in the root domain of its base matrix. -/
theorem uniform_entrance_root (R : LegRun l n Ωs) (A : Set (GridSpace (Site l) n Ωs))
    (tw qin εi Kf Cm ym : ℝ) (m : ℂ) (ρ₀ e b B κm κp : ℝ) (G0 : Spatial.CellGrid l)
    (low : Finset ℕ) (K : ℕ → ℝ)
    (h : ∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ e b B κm κp G0
      low K) :
    ∀ ω ∈ A, (((R.leg 0).st ω 0).2, (R.leg 0).t 0) ∈
      rootDomain' ((R.leg 0).H0 ω) (R.leg 0).E (R.leg 0).γ := by
  intro ω hω
  have h' := h ω hω
  simp only [LegRun.datAt, Nat.sub_self, Run.dat] at h'
  exact uniform_entranceLow_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h'

end Regime

/-! ### A coherent run with two returns satisfying the premises of §18.2

A run on the torus of side `L`, `𝔪 = e^A`, on the uniform grid of mesh `N_g^{−(2A_F+36)}`: the
hopping matrix as base, one component `1[Z(s) > 0]e_se_sᵀ` at the end of leg `1`, the components
accepted by the inverse tests of §10.2.1, and product grids of arcs comparable to `ℓ_{T_i}`. It
satisfies every premise of the uniform estimates of §18.2 [re:uniform] at any value of the
constants, with the warm entrance of §9.1.2 at the start state as the one hypothesis. -/

section Inst

variable {l : ℕ} [NeZero l]

/-- Each entry of the hopping matrix is bounded by the four shift indicators. -/
private theorem uniform_hop_entry (x z : Site l) :
    ‖hopping l x z‖ ≤
      ((if z = x + (1, 0) then 1 else 0) + (if z = x - (1, 0) then 1 else 0) +
        (if z = x + (0, 1) then 1 else 0) + (if z = x - (0, 1) then 1 else 0) : ℝ) := by
  simp only [hopping, Matrix.of_apply]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;> split_ifs <;> simp

/-- The absolute row sums of the hopping matrix are at most `4`. -/
private theorem uniform_hop_row (x : Site l) : ∑ z, ‖hopping l x z‖ ≤ 4 := by
  calc ∑ z, ‖hopping l x z‖
      ≤ ∑ z, ((if z = x + (1, 0) then 1 else 0) + (if z = x - (1, 0) then 1 else 0) +
          (if z = x + (0, 1) then 1 else 0) + (if z = x - (0, 1) then 1 else 0) : ℝ) :=
        Finset.sum_le_sum fun z _ => uniform_hop_entry x z
    _ = 4 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        norm_num

/-- The hopping matrix has range `1` and off-diagonal row sums `≤ 4`. -/
theorem uniform_hop_range (K : ℝ) (hK : 4 ≤ K) : HopRange (hopping l) K := by
  have hcyc : ∀ a b : ZMod l, cyclicDist a b ≤ (b - a).val := fun a b => min_le_right _ _
  have hval1 : (1 : ZMod l).val ≤ 1 := by
    rcases Nat.lt_or_ge 1 l with h | h
    · have : Fact (1 < l) := ⟨h⟩
      rw [ZMod.val_one]
    · rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_le _ _
  have hdist : ∀ x z : Site l, hopping l x z ≠ 0 → torusDist x z ≤ 1 := by
    intro x z hxz
    have hc : ∀ a b : ZMod l, (b = a + 1 ∨ b = a - 1 ∨ b = a) → cyclicDist a b ≤ 1 := by
      intro a b hab
      rcases hab with rfl | rfl | rfl
      · exact (hcyc _ _).trans (by simpa using hval1)
      · have : cyclicDist a (a - 1) ≤ (a - (a - 1)).val := min_le_left _ _
        exact this.trans (by simpa using hval1)
      · exact (hcyc _ _).trans (by simp)
    simp only [hopping, Matrix.of_apply] at hxz
    unfold torusDist
    by_cases h1 : z = x + (1, 0)
    · subst h1
      exact max_le (hc _ _ (Or.inl rfl)) (hc _ _ (Or.inr (Or.inr (by simp))))
    by_cases h2 : z = x - (1, 0)
    · subst h2
      exact max_le (hc _ _ (Or.inr (Or.inl rfl))) (hc _ _ (Or.inr (Or.inr (by simp))))
    by_cases h3 : z = x + (0, 1)
    · subst h3
      exact max_le (hc _ _ (Or.inr (Or.inr (by simp)))) (hc _ _ (Or.inl rfl))
    by_cases h4 : z = x - (0, 1)
    · subst h4
      exact max_le (hc _ _ (Or.inr (Or.inr (by simp)))) (hc _ _ (Or.inr (Or.inl rfl)))
    simp [h1, h2, h3, h4] at hxz
  refine ⟨fun x z hxz => ?_, fun x => ?_⟩
  · by_contra h
    have := hdist x z h
    have : (torusDist x z : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  · calc ∑ z ∈ Finset.univ.erase x, ‖hopping l x z‖
        ≤ ∑ z, ‖hopping l x z‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => norm_nonneg _
      _ ≤ 4 := uniform_hop_row x
      _ ≤ K := hK

end Inst

section Meas

variable {l : ℕ} [NeZero l] {Ω : Type*} [MeasurableSpace Ω]

/-- The product of two measurable matrix families is measurable. -/
private theorem uniform_mul_meas {A B : Ω → Matrix (Site l) (Site l) ℂ} (hA : Measurable A)
    (hB : Measurable B) : Measurable fun ω => A ω * B ω := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => hA.eval_matrix.mul hB.eval_matrix

/-- The operator bound is a closed condition, so `{ω | ‖M(ω)‖ ≤ t}` is measurable. -/
private theorem uniform_opNormLe_meas {M : Ω → Matrix (Site l) (Site l) ℂ} (hM : Measurable M)
    (t : ℝ) : MeasurableSet {ω | OpNormLe (M ω) t} := by
  have hC : IsClosed {N : Matrix (Site l) (Site l) ℂ | OpNormLe N t} := by
    have e : {N : Matrix (Site l) (Site l) ℂ | OpNormLe N t} =
        ⋂ x : Site l → ℂ, {N | ∑ a, ‖(N *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
      ext N
      simp [OpNormLe]
    rw [e]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    exact continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp (continuous_id.matrix_mulVec continuous_const)).norm.pow 2
  exact hM hC.measurableSet

end Meas

section Run

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

variable (E γ : ℝ) (gp : GuardPar) (g : GridNodes n) (x : ℝ) (ret : ℕ → ℕ)
  (Z0 : Site l → ℝ) (s : Site l) (τ : ℝ)

omit [NeZero l] in
/-- The draw of step `k` at a site is measurable for the past at any node `K > k`. -/
private theorem uniform_draw_meas (k K : ℕ) (hk : k < K) (y : Site l) :
    Measurable[gridPast K] fun ω : GridSpace (Site l) n Ωs => drawAt ω k y := by
  by_cases hn : k < n
  · have e : (fun ω : GridSpace (Site l) n Ωs => drawAt ω k y) = fun ω => ω.2.1 ⟨k, hn⟩ y := by
      funext ω
      simp [drawAt, hn]
    rw [e]
    have h : Measurable[gridPast K] fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨k, hn⟩ :=
      Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le ⟨k, hn⟩ hk le_rfl))
    exact (measurable_pi_apply y).comp h
  · have e : (fun ω : GridSpace (Site l) n Ωs => drawAt ω k y) = fun _ => 0 := by
      funext ω
      simp [drawAt, hn]
    rw [e]
    exact measurable_const

/-- The frozen potential of a run with a measurable base and start is adapted. -/
private theorem uniform_state_adapted (r : Run l n Ωs) (hγ : 0 < r.γ) (hB : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) := by
  classical
  have hθ : ∀ m, Measurable[gridPast (r.k₀ + m)] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) := fun m =>
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  have hguard := fun k => stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac
    r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g k
  have hgd : ∀ m, Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) →
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
    fun m hZ => ((hθ m).prodMk hZ) (hguard (r.k₀ + m))
  have key : ∀ m, Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
    intro m
    induction m with
    | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
    | succ m ih =>
      have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
          gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
      have hg := hgd m ih.1
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
      have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
      have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
        Measurable.of_eval fun y =>
          uniform_draw_meas (n := n) (Ωs := Ωs) (r.k₀ + m) (r.k₀ + (m + 1)) (by omega) y
      have hbox : MeasurableSet
          {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun y =>
          measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
            measurable_const
      have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧
          (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧ ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
        (hle _ ih.2).inter ((hle _ hg).inter hbox)
      have hval : (fun ω => (r.st ω (m + 1)).2) = fun ω =>
          if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
              ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
            (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m)
          else (r.st ω m).2 := by
        funext ω
        exact apply_ite Prod.snd _ _ _
      have halive : {ω | (r.st ω (m + 1)).1 = true} =
          {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
            ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Run.st, frozenSeq]
        split_ifs with h
        · exact iff_of_true rfl h
        · exact iff_of_false (by simp) h
      refine ⟨?_, halive ▸ hstep⟩
      rw [hval]
      exact Measurable.ite hstep
        (hZ.add (hdraw.const_smul (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m))))) hZ
  exact (key m).1

/-- The resolvent of the state of a run at relative node `j` is measurable for the past at
`k₀ + j`. -/
private theorem uniform_datG_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j : ℕ) :
    Measurable[gridPast (r.k₀ + j)] fun ω => (r.dat ω j).G := by
  have hγ : 0 < r.γ := h.2.2.2.2.1.1
  obtain ⟨-, -, hG⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  have hB := h.2.1
  have hθ : Measurable[gridPast (r.k₀ + j)] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  have hst := uniform_state_adapted r hγ hB h.2.2.1 j
  have hc := hG.comp (hθ.prodMk (hst.prodMk (measurable_const (a := r.t j))))
  exact hc

end Run

/-! ### Cyclic relabelling of the arcs of a comparable grid

§10.2.1 reads the cells of a comparable grid in cyclic order. A comparable grid becomes such a
grid after a permutation of the arcs of each coordinate; the cells, as sets, are unchanged. -/

section Cyclic

variable {l : ℕ} [NeZero l] {k : ℕ}

/-- The starts of the arcs of a labelling of the circle: the points whose label differs from the
label of the point before. -/
def uniform_starts (cz : ZMod l → Fin k) : Finset (ZMod l) :=
  Finset.univ.filter fun b => cz b ≠ cz (b - 1)

/-- The number of arc starts in `(0, t]`. -/
def uniform_cycCount (cz : ZMod l → Fin k) (t : ZMod l) : ℕ :=
  ((uniform_starts cz).filter fun b => 0 < b.val ∧ b.val ≤ t.val).card

/-- One step along the circle inside `[0, L)`: `t + 1` has value `t.val + 1`. -/
private theorem uniform_val_succ (t : ZMod l) (h : t.val + 1 < l) : (t + 1).val = t.val + 1 := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1 < l by omega),
    Nat.mod_eq_of_lt h]

/-- The last point of the circle is followed by `0`. -/
private theorem uniform_val_last (t : ZMod l) (h : t.val + 1 = l) : t + 1 = 0 := by
  rw [← ZMod.val_eq_zero, ZMod.val_add, ZMod.val_one_eq_one_mod]
  rcases Nat.lt_or_ge 1 l with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, h, Nat.mod_self]
  · have : l = 1 := by omega
    subst this
    simp [Nat.mod_one]

/-- The count increases by one exactly at the arc starts inside `[0, L)`. -/
private theorem uniform_cycCount_succ (cz : ZMod l → Fin k) (t : ZMod l) (h : t.val + 1 < l) :
    uniform_cycCount cz (t + 1) =
      uniform_cycCount cz t + if cz (t + 1) ≠ cz t then 1 else 0 := by
  classical
  have hv := uniform_val_succ t h
  unfold uniform_cycCount
  have e : (uniform_starts cz).filter (fun b => 0 < b.val ∧ b.val ≤ (t + 1).val) =
      (uniform_starts cz).filter (fun b => 0 < b.val ∧ b.val ≤ t.val) ∪
        (uniform_starts cz).filter (fun b => b = t + 1) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_union, hv]
    constructor
    · rintro ⟨hb, h1, h2⟩
      rcases Nat.lt_or_ge b.val (t.val + 1) with h3 | h3
      · exact Or.inl ⟨hb, h1, by omega⟩
      · refine Or.inr ⟨hb, ZMod.val_injective l ?_⟩
        rw [hv]
        omega
    · rintro (⟨hb, h1, h2⟩ | ⟨hb, rfl⟩)
      · exact ⟨hb, h1, by omega⟩
      · exact ⟨hb, by omega, by rw [hv]⟩
  have hd : Disjoint ((uniform_starts cz).filter (fun b => 0 < b.val ∧ b.val ≤ t.val))
      ((uniform_starts cz).filter (fun b => b = t + 1)) := by
    rw [Finset.disjoint_filter]
    rintro b - ⟨-, h2⟩ rfl
    rw [hv] at h2
    omega
  rw [e, Finset.card_union_of_disjoint hd, Finset.filter_eq']
  congr 1
  by_cases hb : cz (t + 1) ≠ cz t
  · have : t + 1 ∈ uniform_starts cz := by
      simp only [uniform_starts, Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_right]
      exact hb
    simp [this, hb]
  · have : t + 1 ∉ uniform_starts cz := by
      simp only [uniform_starts, Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_right]
      exact hb
    simp [this, hb]

/-- No arc start lies in `(0, 0]`. -/
private theorem uniform_cycCount_zero (cz : ZMod l → Fin k) : uniform_cycCount cz 0 = 0 := by
  unfold uniform_cycCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _ ⟨h1, h2⟩
  rw [ZMod.val_zero] at h2
  omega

/-- At the last point every arc start except `0` is counted. -/
private theorem uniform_cycCount_last (cz : ZMod l → Fin k) (t : ZMod l) (h : t.val + 1 = l) :
    uniform_cycCount cz t + (if (0 : ZMod l) ∈ uniform_starts cz then 1 else 0) =
      (uniform_starts cz).card := by
  classical
  unfold uniform_cycCount
  have e : (uniform_starts cz).filter (fun b => 0 < b.val ∧ b.val ≤ t.val) =
      (uniform_starts cz).filter (fun b => b ≠ 0) := by
    refine Finset.filter_congr fun b _ => ?_
    have := ZMod.val_lt b
    constructor
    · rintro ⟨h1, -⟩ rfl
      simp at h1
    · intro hb
      exact ⟨Nat.pos_of_ne_zero ((ZMod.val_eq_zero b).not.2 hb), by omega⟩
  rw [e]
  have := Finset.card_filter_add_card_filter_not (s := uniform_starts cz) (fun b => b ≠ 0)
  rw [← this]
  congr 1
  simp only [ne_eq, Decidable.not_not, Finset.filter_eq']
  split_ifs <;> simp

/-- An arc labelling: the label `i` is carried by the cyclic arc `[a, a + len)`. -/
def uniform_IsArcs (cz : ZMod l → Fin k) : Prop :=
  ∀ i : Fin k, ∃ a : ZMod l, ∃ len : ℕ, 0 < len ∧ len ≤ l ∧ ∀ t, cz t = i ↔ (t - a).val < len

/-- On an arc labelling, an arc start is the start of the arc of its label. -/
private theorem uniform_start_eq (cz : ZMod l → Fin k) (b a : ZMod l) (len : ℕ)
    (harc : ∀ t, cz t = cz b ↔ (t - a).val < len) (hb : b ∈ uniform_starts cz) : b = a := by
  by_contra hne
  have hba : (b - a).val < len := (harc b).1 rfl
  have h0 : b - a ≠ 0 := sub_ne_zero.2 hne
  have hv0 : 1 ≤ (b - a).val := Nat.one_le_iff_ne_zero.2 ((ZMod.val_eq_zero _).not.2 h0)
  have hl : 1 < l := by
    by_contra h1
    have : l = 1 := by have := NeZero.ne l; omega
    subst this
    exact h0 (Subsingleton.elim _ _)
  have h1 : (1 : ZMod l).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hl]
  have hval : (b - 1 - a).val = (b - a).val - 1 := by
    rw [show b - 1 - a = (b - a) - 1 by ring, ZMod.val_sub (by rw [h1]; exact hv0), h1]
  have : cz (b - 1) = cz b := (harc (b - 1)).2 (by omega)
  simp only [uniform_starts, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  exact hb this.symm

/-- With at least two labels, the start of every arc is an arc start. -/
private theorem uniform_start_mem (cz : ZMod l → Fin k) (hA : uniform_IsArcs cz) (hk : 2 ≤ k)
    (i : Fin k) (a : ZMod l) (len : ℕ) (hlen : len ≤ l)
    (harc : ∀ t, cz t = i ↔ (t - a).val < len) (hpos : 0 < len) :
    a ∈ uniform_starts cz ∧ cz a = i := by
  have hai : cz a = i := (harc a).2 (by simpa using hpos)
  refine ⟨?_, hai⟩
  simp only [uniform_starts, Finset.mem_filter, Finset.mem_univ, true_and]
  intro h
  obtain ⟨m, hm⟩ : ∃ m, l = m + 1 := ⟨l - 1, by have := NeZero.ne l; omega⟩
  subst hm
  have hneg : (a - 1 - a).val = m := by
    rw [show a - 1 - a = -1 by ring, ZMod.val_neg_one]
  have h2 : (a - 1 - a).val < len := (harc (a - 1)).1 (h.symm.trans hai)
  have hall : ∀ t, cz t = i := fun t => (harc t).2 (by
    have := ZMod.val_lt (t - a)
    omega)
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun h' => h0 h'.symm⟩
  obtain ⟨a', len', hpos', -, harc'⟩ := hA j
  exact hj ((harc' a').2 (by simpa using hpos') ▸ hall a')

/-- On an arc labelling with `k` labels the number of arc starts is `0 mod k`. -/
private theorem uniform_starts_card (cz : ZMod l → Fin k) (hA : uniform_IsArcs cz) :
    (uniform_starts cz).card % k = 0 := by
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact (cz 0).elim0
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have : k = 1 := by omega
    subst this
    exact Nat.mod_one _
  have hcard : (uniform_starts cz).card = (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun b _ => cz b) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro b₁ h₁ b₂ h₂ he
      obtain ⟨a, len, -, -, harc⟩ := hA (cz b₁)
      have e1 := uniform_start_eq cz b₁ a len harc h₁
      have e2 := uniform_start_eq cz b₂ a len (fun t => by rw [← he]; exact harc t) h₂
      rw [e1, e2]
    · intro i _
      obtain ⟨a, len, hpos, hlen, harc⟩ := hA i
      obtain ⟨ha, hai⟩ := uniform_start_mem cz hA hk i a len hlen harc hpos
      exact ⟨a, ha, hai⟩
  rw [hcard, Finset.card_univ, Fintype.card_fin, Nat.mod_self]

/-- The count modulo `k` stays inside an arc and increases by one at an arc start. -/
private theorem uniform_cyc_step (cz : ZMod l → Fin k) (hA : uniform_IsArcs cz) (t : ZMod l) :
    uniform_cycCount cz (t + 1) % k =
      if cz (t + 1) = cz t then uniform_cycCount cz t % k
      else (uniform_cycCount cz t % k + 1) % k := by
  rcases Nat.lt_or_ge (t.val + 1) l with h | h
  · rw [uniform_cycCount_succ cz t h]
    split_ifs with h1 h2 <;> simp_all [Nat.add_mod]
  · have hl : t.val + 1 = l := le_antisymm (ZMod.val_lt t) h
    have h0 := uniform_val_last t hl
    have hlast := uniform_cycCount_last cz t hl
    have hc := uniform_starts_card cz hA
    have ht : (0 : ZMod l) - 1 = t := by rw [← h0]; ring
    rw [h0, uniform_cycCount_zero, Nat.zero_mod]
    have hmem : (0 : ZMod l) ∈ uniform_starts cz ↔ cz 0 ≠ cz t := by
      simp [uniform_starts, ht]
    split_ifs with h1
    · have : (0 : ZMod l) ∉ uniform_starts cz := by rw [hmem]; exact not_not.2 h1
      simp only [this, ↓reduceIte, add_zero] at hlast
      rw [hlast, hc]
    · have : (0 : ZMod l) ∈ uniform_starts cz := hmem.2 h1
      simp only [this, ↓reduceIte] at hlast
      rw [Nat.mod_add_mod, hlast, hc]

/-- The count modulo `k` is constant on each arc. -/
private theorem uniform_cyc_const (cz : ZMod l → Fin k) (hA : uniform_IsArcs cz) (i : Fin k)
    (a : ZMod l) (len : ℕ) (hlen : len ≤ l) (harc : ∀ t, cz t = i ↔ (t - a).val < len)
    (t : ZMod l) (ht : cz t = i) : uniform_cycCount cz t % k = uniform_cycCount cz a % k := by
  have key : ∀ m : ℕ, m < len →
      uniform_cycCount cz (a + (m : ZMod l)) % k = uniform_cycCount cz a % k := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hv : ∀ j : ℕ, j < len → cz (a + (j : ZMod l)) = i := fun j hj => (harc _).2 (by
        rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
        exact hj)
      have e : a + ((m + 1 : ℕ) : ZMod l) = a + (m : ZMod l) + 1 := by push_cast; ring
      have hc : cz (a + (m : ZMod l) + 1) = cz (a + (m : ZMod l)) := by
        rw [← e, hv _ hm, hv _ (by omega)]
      rw [e, uniform_cyc_step cz hA]
      simp only [hc, ↓reduceIte]
      exact ih (by omega)
  have e : t = a + (((t - a).val : ℕ) : ZMod l) := by rw [ZMod.natCast_zmod_val]; ring
  rw [e]
  exact key _ ((harc t).1 ht)

/-- Every residue below `k` is a value of the count modulo `k`. -/
private theorem uniform_cyc_surj (cz : ZMod l → Fin k) (hA : uniform_IsArcs cz) (j : ℕ)
    (hj : j < k) : ∃ t, uniform_cycCount cz t % k = j := by
  have hk1 : 1 ≤ k := by omega
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have : k = 1 := by omega
    subst this
    exact ⟨0, by rw [Nat.mod_one]; omega⟩
  have ivt : ∀ m : ℕ, m < l → ∀ j ≤ uniform_cycCount cz (m : ZMod l),
      ∃ t, uniform_cycCount cz t = j := by
    intro m
    induction m with
    | zero =>
      intro _ j hj
      refine ⟨0, ?_⟩
      simp only [Nat.cast_zero, uniform_cycCount_zero] at hj ⊢
      omega
    | succ m ih =>
      intro hm j hj
      have hv : (m : ZMod l).val + 1 < l := by rw [ZMod.val_natCast_of_lt (by omega)]; omega
      have e : ((m + 1 : ℕ) : ZMod l) = (m : ZMod l) + 1 := by push_cast; ring
      rw [e, uniform_cycCount_succ cz _ hv] at hj
      rcases Nat.lt_or_ge (uniform_cycCount cz (m : ZMod l)) j with h | h
      · refine ⟨(m : ZMod l) + 1, ?_⟩
        rw [uniform_cycCount_succ cz _ hv]
        split_ifs at hj ⊢ <;> omega
      · exact ih (by omega) j h
  obtain ⟨m, hm⟩ : ∃ m, l = m + 1 := ⟨l - 1, by have := NeZero.ne l; omega⟩
  have hlastv : ((m : ℕ) : ZMod l).val + 1 = l := by
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  have hlast := uniform_cycCount_last cz _ hlastv
  have hcard : (uniform_starts cz).card = k := by
    have hc := uniform_starts_card cz hA
    have hle : (uniform_starts cz).card ≤ k := by
      have : (uniform_starts cz).card = (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun b _ => cz b) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro b₁ h₁ b₂ h₂ he
          obtain ⟨a, len, -, -, harc⟩ := hA (cz b₁)
          rw [uniform_start_eq cz b₁ a len harc h₁,
            uniform_start_eq cz b₂ a len (fun t => by rw [← he]; exact harc t) h₂]
        · intro i _
          obtain ⟨a, len, hpos, hlen, harc⟩ := hA i
          obtain ⟨ha, hai⟩ := uniform_start_mem cz hA hk i a len hlen harc hpos
          exact ⟨a, ha, hai⟩
      rw [this, Finset.card_univ, Fintype.card_fin]
    exact le_antisymm hle (by
      rcases Nat.eq_zero_or_pos (uniform_starts cz).card with h0 | h0
      · exfalso
        obtain ⟨a, len, hpos, hlen, harc⟩ := hA ⟨0, by omega⟩
        obtain ⟨ha, -⟩ := uniform_start_mem cz hA hk _ a len hlen harc hpos
        rw [Finset.card_eq_zero] at h0
        rw [h0] at ha
        exact Finset.notMem_empty _ ha
      · exact Nat.le_of_dvd h0 (Nat.dvd_of_mod_eq_zero hc))
  obtain ⟨t, ht⟩ := ivt m (by omega) j (by split_ifs at hlast <;> omega)
  exact ⟨t, by rw [ht, Nat.mod_eq_of_lt hj]⟩

/-- A cyclic relabelling of an arc labelling: a permutation `e` of the labels such that the label
`e(c(t))` stays or increases by one modulo `k` from `t` to `t + 1`, with the same arcs. -/
theorem uniform_arc_relabel (cz : ZMod l → Fin k) (κm κp ℓ : ℝ)
    (hA : Spatial.ArcComparable cz κm κp ℓ) :
    ∃ e : Fin k ≃ Fin k, Spatial.ArcComparable (e ∘ cz) κm κp ℓ ∧
      ∀ t : ZMod l, (e (cz (t + 1))).val = (e (cz t)).val ∨
        (e (cz (t + 1))).val = ((e (cz t)).val + 1) % k := by
  have hA' : uniform_IsArcs cz := fun i => by
    obtain ⟨a, len, h1, h2, h3, -⟩ := hA i
    exact ⟨a, len, h1, h2, h3⟩
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by subst h; exact (cz 0).elim0
  have hA2 := hA'
  choose a len hpos hlen harc using hA2
  let f : Fin k → Fin k := fun i => ⟨uniform_cycCount cz (a i) % k, Nat.mod_lt _ hk⟩
  have hf : ∀ t, (f (cz t)).val = uniform_cycCount cz t % k := fun t =>
    (uniform_cyc_const cz hA' (cz t) (a (cz t)) (len (cz t)) (hlen _) (harc _) t rfl).symm
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨t, ht⟩ := uniform_cyc_surj cz hA' j.val j.isLt
    exact ⟨cz t, Fin.ext (by rw [hf, ht])⟩
  let e : Fin k ≃ Fin k := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  refine ⟨e, fun j => ?_, fun t => ?_⟩
  · obtain ⟨a', len', h1, h2, h3, h4, h5⟩ := hA (e.symm j)
    refine ⟨a', len', h1, h2, fun t => ?_, h4, h5⟩
    rw [← h3 t, Function.comp_apply, Equiv.eq_symm_apply]
  · change (f (cz (t + 1))).val = (f (cz t)).val ∨ (f (cz (t + 1))).val = ((f (cz t)).val + 1) % k
    rw [hf, hf, uniform_cyc_step cz hA' t]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- §10.2.1 on a comparable grid: relabelling the arcs of each coordinate in cyclic order gives a
grid with the same cells, comparable to the same `ℓ`, whose labels stay or increase by one
modulo the number of arcs from `t` to `t + 1`. -/
theorem uniform_cyclic_relabel (cg : Spatial.CellGrid l) (κm κp ℓ : ℝ)
    (h : cg.Comparable κm κp ℓ) :
    ∃ (e₁ : Fin cg.k₁ ≃ Fin cg.k₁) (e₂ : Fin cg.k₂ ≃ Fin cg.k₂),
      (⟨cg.k₁, cg.k₂, e₁ ∘ cg.cx, e₂ ∘ cg.cy⟩ : Spatial.CellGrid l).Comparable κm κp ℓ ∧
      (∀ t : ZMod l, (e₁ (cg.cx (t + 1))).val = (e₁ (cg.cx t)).val ∨
        (e₁ (cg.cx (t + 1))).val = ((e₁ (cg.cx t)).val + 1) % cg.k₁) ∧
      ∀ t : ZMod l, (e₂ (cg.cy (t + 1))).val = (e₂ (cg.cy t)).val ∨
        (e₂ (cg.cy (t + 1))).val = ((e₂ (cg.cy t)).val + 1) % cg.k₂ := by
  obtain ⟨e₁, h₁, c₁⟩ := uniform_arc_relabel cg.cx κm κp ℓ h.1
  obtain ⟨e₂, h₂, c₂⟩ := uniform_arc_relabel cg.cy κm κp ℓ h.2
  exact ⟨e₁, e₂, ⟨h₁, h₂⟩, c₁, c₂⟩

end Cyclic

/-! ### Transfer on a comparable grid

`transfer_root'` (§10.2.1) asks for arcs labelled in cyclic order; its hypotheses and its
conclusions are read on the relabelled grid of `uniform_cyclic_relabel`, which has the same
cells. -/

section Relabel

variable {l : ℕ} [NeZero l]

/-- The grid with the arcs of each coordinate relabelled by `e₁`, `e₂`. -/
abbrev uniform_relabel (cg : Spatial.CellGrid l) (e₁ : Fin cg.k₁ ≃ Fin cg.k₁)
    (e₂ : Fin cg.k₂ ≃ Fin cg.k₂) : Spatial.CellGrid l :=
  ⟨cg.k₁, cg.k₂, e₁ ∘ cg.cx, e₂ ∘ cg.cy⟩

omit [NeZero l] in
/-- The cell of a site in the relabelled grid is the relabelled cell. -/
theorem uniform_relabel_cell_iff (cg : Spatial.CellGrid l) (e₁ : Fin cg.k₁ ≃ Fin cg.k₁)
    (e₂ : Fin cg.k₂ ≃ Fin cg.k₂) (a : Site l) (I : Fin cg.k₁ × Fin cg.k₂) :
    (uniform_relabel cg e₁ e₂).cell a = I ↔ cg.cell a = (e₁.symm I.1, e₂.symm I.2) := by
  change (e₁ (cg.cx a.1), e₂ (cg.cy a.2)) = I ↔ (cg.cx a.1, cg.cy a.2) = _
  rw [Prod.ext_iff, Prod.ext_iff, ← Equiv.eq_symm_apply, ← Equiv.eq_symm_apply]

/-- The cells of the relabelled grid are the cells of the grid. -/
theorem uniform_relabel_cellSet (cg : Spatial.CellGrid l) (e₁ : Fin cg.k₁ ≃ Fin cg.k₁)
    (e₂ : Fin cg.k₂ ≃ Fin cg.k₂) (I : Fin cg.k₁ × Fin cg.k₂) :
    cellSet (uniform_relabel cg e₁ e₂) I = cellSet cg (e₁.symm I.1, e₂.symm I.2) := by
  ext a
  simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact uniform_relabel_cell_iff cg e₁ e₂ a I

/-- The cell masses of the relabelled grid are the cell masses of the grid. -/
theorem uniform_relabel_cellMass (cg : Spatial.CellGrid l) (e₁ : Fin cg.k₁ ≃ Fin cg.k₁)
    (e₂ : Fin cg.k₂ ≃ Fin cg.k₂) (c : Site l → ℝ) (I : Fin cg.k₁ × Fin cg.k₂) :
    (uniform_relabel cg e₁ e₂).cellMass c I = cg.cellMass c (e₁.symm I.1, e₂.symm I.2) := by
  unfold Spatial.CellGrid.cellMass
  refine Finset.sum_congr rfl fun a _ => ?_
  exact if_congr (uniform_relabel_cell_iff cg e₁ e₂ a I) rfl rfl

/-- (9.3) on the cells is invariant under a relabelling of the arcs. -/
theorem uniform_relabel_cellWeighted (cg : Spatial.CellGrid l) (e₁ : Fin cg.k₁ ≃ Fin cg.k₁)
    (e₂ : Fin cg.k₂ ≃ Fin cg.k₂) (d : RespData l) (k : ℕ) (C : ℝ)
    (h : CellWeighted d k C cg) : CellWeighted d k C (uniform_relabel cg e₁ e₂) := by
  intro S hS I x
  have h' := h S hS (e₁.symm I.1, e₂.symm I.2) x
  have e : cellSet (uniform_relabel cg e₁ e₂) I = cellSet cg (e₁.symm I.1, e₂.symm I.2) :=
    uniform_relabel_cellSet cg e₁ e₂ I
  simp only [e]
  exact h'

/-- The hypotheses of §10.2.1 on a grid carry over to the grid with relabelled arcs, with the
patches and supports read through the relabelling, once the relabelled grid is comparable. -/
theorem uniform_transferHyp_relabel {H Δall : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} {cg : Spatial.CellGrid l}
    {Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ}
    {Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)} {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ}
    {q Hn An b τ α T Kpol κ : ℝ} (e₁ : Fin cg.k₁ ≃ Fin cg.k₁) (e₂ : Fin cg.k₂ ≃ Fin cg.k₂)
    (hc : (uniform_relabel cg e₁ e₂).Comparable κm κp (ellOf d))
    (h : TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T Kpol κ) :
    TransferHyp H E d (uniform_relabel cg e₁ e₂) Δall (fun I => Δc (e₁.symm I.1, e₂.symm I.2))
      (fun I => Sc (e₁.symm I.1, e₂.symm I.2)) κm κp clo chi k S q Hn An b τ α T Kpol κ := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, ⟨p1, p2, p3, p4⟩, h9, h10, h11, h12, h13, h14⟩ := h
  refine ⟨h1, h2, h3, h4, h5, hc, fun I => ?_, ⟨p1, p2, p3,
    uniform_relabel_cellWeighted cg e₁ e₂ d (4 * k) An p4⟩, h9, h10, h11, fun I => h12 _,
    fun I x z hx => ?_, fun x => ?_⟩
  · rw [uniform_relabel_cellMass]
    exact h7 _
  · rw [uniform_relabel_cellSet] at hx
    exact h13 _ x z hx
  · have e : (e₁.symm ((uniform_relabel cg e₁ e₂).cell x).1,
        e₂.symm ((uniform_relabel cg e₁ e₂).cell x).2) = cg.cell x :=
      ((uniform_relabel_cell_iff cg e₁ e₂ x _).1 rfl).symm
    simp only [e]
    exact h14 x

/-- §10.2.1 Conclusions, (10.9)–(10.12), on any comparable grid: `transfer_root'` applied to the
grid with its arcs relabelled in cyclic order (`uniform_cyclic_relabel`), which has the same cells;
the conclusions hold on that relabelled grid. Binder order as in `transfer_root'`. -/
theorem uniform_transfer_root (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ ρ₀ q Hn b τ α Cpol cvol ε₁ : ℝ, 0 < ρ₀ → 0 ≤ q → q < 1 → 0 < Hn → 0 < b → b ≤ 1 / 200 →
      0 < τ → τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
      0 < Cpol → 0 < cvol → cvol ≤ 1 → 0 < ε₁ →
    ∃ Clog : ℝ, 1 ≤ Clog ∧ ∀ An : ℝ, 0 < An → ∃ Ak C s m₀ : ℝ, 0 < Ak ∧ 0 < C ∧ 0 < s ∧
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : Spatial.CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      m₀ ≤ d.m → Clog * Real.log (Real.exp 1 * d.m) ≤ T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      (∃! ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν') ∧
      ∃ (e₁ : Fin cg.k₁ ≃ Fin cg.k₁) (e₂ : Fin cg.k₂ ≃ Fin cg.k₂),
        (uniform_relabel cg e₁ e₂).Comparable κm κp (ellOf d) ∧
        ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
          TransferConcl (uniform_relabel cg e₁ e₂) d (restored H Δall E d ν') k C (κ / d.m) ρ₀
            τ T (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak ε₁ := by
  obtain ⟨Cj, hCj, hTR⟩ := transfer_root' κm κp clo chi hκ hc
  refine ⟨Cj, hCj, fun k S hk hSm hS1 ρ₀ q Hn b τ α Cpol cvol ε₁ hρ₀ hq hq1 hHn hb hb1 hτ hτb
    hα hατ hCpol hcvol hcvol1 hε₁ => ?_⟩
  obtain ⟨Clog, hClog, hA⟩ := hTR k S hk hSm hS1 ρ₀ q Hn b τ α Cpol cvol ε₁ hρ₀ hq hq1 hHn hb
    hb1 hτ hτb hα hατ hCpol hcvol hcvol1 hε₁
  refine ⟨Clog, hClog, fun An hAn => ?_⟩
  obtain ⟨Ak, C, s, m₀, hAk, hC, hs, hT⟩ := hA An hAn
  refine ⟨Ak, C, s, m₀, hAk, hC, hs, ?_⟩
  intro l _ H Δall E d cg Δc Sc T κ hm₀ hlog hTvol hvol hTH hκ01 hκs
  obtain ⟨e₁, e₂, hcomp, hox, hoy⟩ := uniform_cyclic_relabel cg κm κp (ellOf d) hTH.2.2.2.2.2.1
  have hTH' := uniform_transferHyp_relabel e₁ e₂ hcomp hTH
  obtain ⟨hex, hconc⟩ := hT l H Δall E d (uniform_relabel cg e₁ e₂) _ _ T κ hm₀ hlog hTvol hvol
    hTH' hox hoy hκ01 hκs
  exact ⟨hex, e₁, e₂, hcomp, hconc⟩

end Relabel

/-! ### The union over the returns

The closing union of §18.2 [re:uniform]: the number of returns from the time ratios, and the
conditional failure `V^{−75}` of the union of the failures at the returns. -/

section Union

/-- The union bound for conditional failures: if each event `B i`, `i ∈ s`, fails on `A` with
conditional probability at most `V^{−D}`, and `|s|V^{−D} ≤ V^{−D'}`, then their union fails on
`A` with conditional probability at most `V^{−D'}`. -/
theorem uniform_condFail_biUnion (l : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Set Ω) (B : ℕ → Set Ω) (s : Finset ℕ) (D D' : ℝ)
    (h : ∀ i ∈ s, CondFail l μ A (B i) D)
    (hc : (s.card : ℝ) * ((l : ℝ) ^ 2) ^ (-D) ≤ ((l : ℝ) ^ 2) ^ (-D')) :
    CondFail l μ A {ω | ∃ i ∈ s, ω ∈ B i} D' := by
  unfold CondFail at h ⊢
  have hset : A ∩ {ω | ∃ i ∈ s, ω ∈ B i} = ⋃ i ∈ s, (A ∩ B i) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hA, i, hi, hB⟩
      exact ⟨i, hi, hA, hB⟩
    · rintro ⟨i, hi, hA, hB⟩
      exact ⟨hA, i, hi, hB⟩
  have hx : 0 ≤ ((l : ℝ) ^ 2) ^ (-D) := Real.rpow_nonneg (sq_nonneg _) _
  rw [hset]
  calc μ (⋃ i ∈ s, (A ∩ B i)) ≤ ∑ i ∈ s, μ (A ∩ B i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ s, ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) * μ A := Finset.sum_le_sum h
    _ = ENNReal.ofReal ((s.card : ℝ) * ((l : ℝ) ^ 2) ^ (-D)) * μ A := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, mul_assoc]
    _ ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D')) * μ A := by
        gcongr

/-- The number of returns is small (§18.2 [re:uniform], the time ratios): with `30C₁ > 25000`,
`C₁(1 + t_w) ≤ T₁`, `t_w ≥ 0`, the ratio `R_*T_i ≤ T_{i+1}` for `1 ≤ i < J` with `R_* ≥ 2`, and
`T_J ≤ p/100`, `p = 1 + log L²`: `J + 1 ≤ L`. -/
theorem uniform_returns_le (l : ℕ) [NeZero l] (C1 Rs tw : ℝ) (T : ℕ → ℝ) (J : ℕ)
    (hC1 : 25000 < 30 * C1) (htw : 0 ≤ tw) (h1 : C1 * (1 + tw) ≤ T 1) (hRs : 2 ≤ Rs)
    (hstep : ∀ i, 1 ≤ i → i < J → Rs * T i ≤ T (i + 1)) (hTJ : T J ≤ pVol l / 100) :
    (J : ℝ) + 1 ≤ l := by
  have hl1 : (1 : ℝ) ≤ l := by
    have := NeZero.ne l
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · rw [hJ]
    push_cast
    linarith
  have hT1 : 2500 / 3 < T 1 := by nlinarith
  have hgrow : ∀ k, k + 1 ≤ J → 2 ^ k * T 1 ≤ T (k + 1) := by
    intro k
    induction k with
    | zero => exact fun _ => by simp
    | succ k ih =>
      intro hk
      have h := hstep (k + 1) (by omega) (by omega)
      have h' := ih (by omega)
      have hpos : 0 ≤ T (k + 1) := by
        have : (0 : ℝ) ≤ 2 ^ k * T 1 := by positivity
        linarith
      calc (2 : ℝ) ^ (k + 1) * T 1 = 2 * (2 ^ k * T 1) := by ring
        _ ≤ 2 * T (k + 1) := by linarith
        _ ≤ Rs * T (k + 1) := mul_le_mul_of_nonneg_right hRs hpos
        _ ≤ T (k + 1 + 1) := h
  obtain ⟨k, rfl⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
  have hT := hgrow k le_rfl
  have hp : pVol l = 1 + 2 * Real.log l := by
    unfold pVol
    rw [Real.log_pow]
    push_cast
    ring
  have hlog : Real.log l ≤ l - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hpow : ((k + 1 + 1 : ℕ) : ℝ) ≤ 2 * 2 ^ k := by
    have key : ∀ m : ℕ, m + 1 + 1 ≤ 2 * 2 ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih => have := Nat.one_le_two_pow (n := m); rw [pow_succ]; omega
    have := key k
    exact_mod_cast this
  rw [hp] at hTJ
  have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
  push_cast at hpow ⊢
  nlinarith

end Union

/-! ### The stopped failure at a return is adapted

The first assertion of §18.2 [re:uniform]: the failure of the common event at the incoming trace of
return `i`, reached before the joint stop of the legs, is an event of the past at `ret i`. The
common event is a measurable condition of the state and the components; the joint stop reads the
alive flags of the legs. -/

section Measure

variable {l : ℕ} [NeZero l] {Ω : Type*} [MeasurableSpace Ω]

/-- A condition `f(θ, x) ≤ g(θ, x)` for every `x` of a separable space, with `f`, `g` measurable
in `θ` and continuous in `x`, is a measurable event in `θ`. -/
theorem uniform_meas_forall {Θ X : Type*} [MeasurableSpace Θ] [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] (f g : Θ → X → ℝ) (hf : ∀ x, Measurable fun θ => f θ x)
    (hg : ∀ x, Measurable fun θ => g θ x) (hfc : ∀ θ, Continuous (f θ))
    (hgc : ∀ θ, Continuous (g θ)) : MeasurableSet {θ | ∀ x, f θ x ≤ g θ x} := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense X
  have e : {θ | ∀ x, f θ x ≤ g θ x} = ⋂ x ∈ s, {θ | f θ x ≤ g θ x} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h x _ => h x, fun h x => ?_⟩
    have hcl : IsClosed {x | f θ x ≤ g θ x} := isClosed_le (hfc θ) (hgc θ)
    have hsub : s ⊆ {x | f θ x ≤ g θ x} := fun x hx => h x hx
    have h2 := hcl.closure_subset_iff.2 hsub
    rw [hsd.closure_eq] at h2
    exact h2 (Set.mem_univ x)
  rw [e]
  exact MeasurableSet.biInter hsc fun x _ => measurableSet_le (hf x) (hg x)

variable (m₀ β₀ : ℝ) {G : Ω → Matrix (Site l) (Site l) ℂ} {ν : Ω → Site l → ℂ}

/-- The state with fixed `𝔪`, `β` and resolvent and field `G(ω)`, `ν(ω)`. -/
abbrev uniform_dat (G : Ω → Matrix (Site l) (Site l) ℂ) (ν : Ω → Site l → ℂ) (ω : Ω) :
    RespData l :=
  ⟨m₀, β₀, G ω, ν ω⟩

/-- `y = Im ν` of a measurable family of states is measurable. -/
theorem uniform_y_meas (hν : Measurable ν) (a : Site l) :
    Measurable fun ω => (uniform_dat m₀ β₀ G ν ω).y a := by
  change Measurable fun ω => (ν ω a).im
  fun_prop

/-- The masses `c = hy²` of a measurable family of states are measurable. -/
theorem uniform_mass_meas (hν : Measurable ν) :
    Measurable fun ω => (uniform_dat m₀ β₀ G ν ω).mass := by
  change Measurable fun ω a => β₀ / m₀ * (ν ω a).im ^ 2
  fun_prop

/-- `C = β[√y]G[√y]` of a measurable family of states is measurable. -/
theorem uniform_C_meas (hG : Measurable G) (hν : Measurable ν) :
    Measurable fun ω => (uniform_dat m₀ β₀ G ν ω).C := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  have hGab : Measurable fun ω => G ω a b := hG.eval_matrix
  change Measurable fun ω => (β₀ : ℂ) * (Real.sqrt (ν ω a).im : ℂ) * G ω a b *
    (Real.sqrt (ν ω b).im : ℂ)
  fun_prop

/-- The moments `J_k` of (5.10) of a measurable family of states are measurable. -/
theorem uniform_J_meas (hG : Measurable G) (hν : Measurable ν) (k : ℕ) :
    Measurable fun ω => (uniform_dat m₀ β₀ G ν ω).J k := by
  have hC := uniform_C_meas m₀ β₀ hG hν
  have hc := uniform_mass_meas m₀ β₀ (G := G) hν
  have hCab : ∀ a b, Measurable fun ω => (uniform_dat m₀ β₀ G ν ω).C a b :=
    fun a b => hC.eval_matrix
  have hca : ∀ a, Measurable fun ω => (uniform_dat m₀ β₀ G ν ω).mass a :=
    fun a => (measurable_pi_apply a).comp hc
  unfold RespData.J
  refine Measurable.iSup fun a => ?_
  change Measurable fun ω => ∑ b, (uniform_dat m₀ β₀ G ν ω).mass b *
    ((torusDist a b : ℝ) * Real.sqrt (β₀ / m₀)) ^ (2 * k) *
      (‖(uniform_dat m₀ β₀ G ν ω).C a b‖ ^ 2 /
        (m₀ * (uniform_dat m₀ β₀ G ν ω).mass a * (uniform_dat m₀ β₀ G ν ω).mass b)) ^ 2
  fun_prop

omit [NeZero l] in
/-- The adjoint of a measurable matrix family is measurable. -/
theorem uniform_conjT_meas {M : Ω → Matrix (Site l) (Site l) ℂ} (hM : Measurable M) :
    Measurable fun ω => (M ω)ᴴ := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  have h : Measurable fun ω => M ω b a := hM.eval_matrix
  simp only [conjTranspose_apply]
  fun_prop

/-- `∂^j A` of a measurable family is measurable. -/
theorem uniform_derIter_meas (w : Site l → ℝ) (j : ℕ) {A : Ω → Matrix (Site l) (Site l) ℂ}
    (hA : Measurable A) : Measurable fun ω => derIter w j (A ω) := by
  induction j with
  | zero => simpa [derIter] using hA
  | succ j ih =>
    have e : ∀ ω, derIter w (j + 1) (A ω) = der w (derIter w j (A ω)) := fun ω => by
      simp only [derIter, Function.iterate_succ_apply']
    simp only [e, der]
    have h1 := uniform_mul_meas (measurable_const (a := diagR w)) ih
    have h2 := uniform_mul_meas ih (measurable_const (a := diagR w))
    refine Measurable.of_eval_matrix _ fun a b => ?_
    have h1' : Measurable fun ω => (diagR w * derIter w j (A ω)) a b := h1.eval_matrix
    have h2' : Measurable fun ω => (derIter w j (A ω) * diagR w) a b := h2.eval_matrix
    exact h1'.sub h2'

/-- The exterior multiplier of a measurable family of states is measurable. -/
theorem uniform_Rmat_meas (hν : Measurable ν) :
    Measurable fun ω => Rmat (uniform_dat m₀ β₀ G ν ω) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  change Measurable fun ω => (diagonal fun a => ((Real.sqrt (β₀ * (ν ω a).im) : ℝ) : ℂ)) a b
  by_cases hab : a = b
  · subst hab
    simp only [diagonal_apply_eq]
    fun_prop
  · simp only [diagonal_apply_ne _ hab]
    exact measurable_const

omit [NeZero l] in
/-- Restriction to a set of sites is continuous. -/
theorem uniform_restrict_cont (U : Finset (Site l)) :
    Continuous fun x : Site l → ℂ => restrictTo U x := by
  refine continuous_pi fun a => ?_
  unfold restrictTo
  by_cases ha : a ∈ U
  · simp only [ha, ↓reduceIte]
    exact continuous_apply a
  · simp only [ha, ↓reduceIte]
    exact continuous_const

/-- The regularized source norm of a measurable family of states and vectors is measurable. -/
theorem uniform_bNorm_meas (hG : Measurable G) (reg : ℝ) {ξ : Ω → Site l → ℂ}
    (hξ : Measurable ξ) : Measurable fun ω => bNorm (uniform_dat m₀ β₀ G ν ω) reg (ξ ω) := by
  change Measurable fun ω => Real.sqrt ((star (ξ ω) ⬝ᵥ (G ω *ᵥ ξ ω)).im + reg * l2sq (ξ ω))
  unfold l2sq dotProduct
  fun_prop

/-- The regularized source norm is continuous in the vector. -/
theorem uniform_bNorm_cont (d : RespData l) (reg : ℝ) :
    Continuous fun ξ : Site l → ℂ => bNorm d reg ξ := by
  unfold bNorm bNormSq l2sq dotProduct
  fun_prop

/-- The entry cap of `t` at a measurable family of states is a measurable event. -/
theorem uniform_logCap_meas (hG : Measurable G) (hν : Measurable ν) (t : ℝ) :
    MeasurableSet {ω | LogCapLe (uniform_dat m₀ β₀ G ν ω) t} := by
  simp only [LogCapLe, Set.ofPred_forall]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun x' => MeasurableSet.iInter
    fun z => measurableSet_le ?_ measurable_const
  have hGab : Measurable fun ω => G ω x' z := hG.eval_matrix
  change Measurable fun ω => max 2 (max (‖ν ω x‖ + 1 / (ν ω x).im) ‖G ω x' z‖)
  fun_prop

/-- (9.2) on every square of side `R ≥ ρ₀ℓ` at a measurable family of states is a measurable
event. -/
theorem uniform_empErr_meas (hν : Measurable ν) (m : ℂ) (ρ₀ e : ℝ) :
    MeasurableSet {ω | EmpErr (uniform_dat m₀ β₀ G ν ω) m ρ₀ e} := by
  simp only [EmpErr, Set.ofPred_forall]
  refine MeasurableSet.iInter fun x₀ => MeasurableSet.iInter fun y₀ => MeasurableSet.iInter
    fun R => ?_
  have hell : ∀ ω, ellOf (uniform_dat m₀ β₀ G ν ω) = 1 / Real.sqrt (β₀ / m₀) := fun ω => rfl
  simp only [hell]
  by_cases hR : ρ₀ * (1 / Real.sqrt (β₀ / m₀)) ≤ R
  · simp only [hR, forall_const]
    refine measurableSet_le ?_ measurable_const
    change Measurable fun ω => Real.sqrt (∑ a ∈ sqrW x₀ y₀ R, ‖ν ω a - m‖ ^ 2)
    fun_prop
  · simp only [hR, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]

/-- (9.3) on the cells of `G` for one measurable family `S` is a measurable event. -/
theorem uniform_cellWeighted_one_meas (hν : Measurable ν) {S : Ω → Matrix (Site l) (Site l) ℂ}
    (hS : Measurable S) (k : ℕ) (C : ℝ) (cg : Spatial.CellGrid l) :
    MeasurableSet {ω | ∀ (I : Fin cg.k₁ × Fin cg.k₂) (x : Site l → ℂ),
      wNorm 4 (uniform_dat m₀ β₀ G ν ω).mass (fun y =>
        ((1 + rhoSet (uniform_dat m₀ β₀ G ν ω) (cellSet cg I) y) ^ k : ℝ) *
          (S ω *ᵥ restrictTo (cellSet cg I) x) y) ≤
        C * wNorm (4 / 3) (uniform_dat m₀ β₀ G ν ω).mass (restrictTo (cellSet cg I) x)} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun I => ?_
  have hc := uniform_mass_meas m₀ β₀ (G := G) hν
  have hrho : ∀ ω y, rhoSet (uniform_dat m₀ β₀ G ν ω) (cellSet cg I) y =
      rhoSet (⟨m₀, β₀, 0, 0⟩ : RespData l) (cellSet cg I) y := fun ω y => rfl
  simp only [hrho]
  have hr := uniform_restrict_cont (cellSet cg I)
  have hca : ∀ a, Measurable fun ω => (uniform_dat m₀ β₀ G ν ω).mass a :=
    fun a => (measurable_pi_apply a).comp hc
  refine uniform_meas_forall _ _ (fun x => ?_) (fun x => ?_) (fun ω => ?_) (fun ω => ?_) <;>
    unfold wNorm
  · fun_prop
  · fun_prop
  · fun_prop (disch := positivity)
  · fun_prop (disch := positivity)

/-- The pre-return bounds (10.7) at a measurable family of states are a measurable event. -/
theorem uniform_preReturn_meas (hG : Measurable G) (hν : Measurable ν) (cg : Spatial.CellGrid l)
    (q Z Hn An : ℝ) (k : ℕ) :
    MeasurableSet {ω | PreReturn (uniform_dat m₀ β₀ G ν ω) cg q Z Hn An k} := by
  have hC := uniform_C_meas m₀ β₀ hG hν
  have hQ : Measurable fun ω => analyticQ (G ω) β₀ := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    have hGab : Measurable fun ω => G ω a b := hG.eval_matrix
    change Measurable fun ω => (β₀ : ℂ) * G ω a b ^ 2
    fun_prop
  have e : {ω | PreReturn (uniform_dat m₀ β₀ G ν ω) cg q Z Hn An k} =
      {ω | OpNormLe (analyticQ (G ω) β₀) q} ∩
        ({ω | ∀ x x' z, ‖ν ω x‖ + 1 / (ν ω x).im + ‖G ω x' z‖ ≤ Z} ∩
        ({ω | (uniform_dat m₀ β₀ G ν ω).J 0 + (uniform_dat m₀ β₀ G ν ω).J (2 * k) ≤ Hn} ∩
        ({ω | ∀ (I : Fin cg.k₁ × Fin cg.k₂) (x : Site l → ℂ),
          wNorm 4 (uniform_dat m₀ β₀ G ν ω).mass (fun y =>
            ((1 + rhoSet (uniform_dat m₀ β₀ G ν ω) (cellSet cg I) y) ^ k : ℝ) *
              ((uniform_dat m₀ β₀ G ν ω).C *ᵥ restrictTo (cellSet cg I) x) y) ≤
            An * wNorm (4 / 3) (uniform_dat m₀ β₀ G ν ω).mass (restrictTo (cellSet cg I) x)} ∩
        {ω | ∀ (I : Fin cg.k₁ × Fin cg.k₂) (x : Site l → ℂ),
          wNorm 4 (uniform_dat m₀ β₀ G ν ω).mass (fun y =>
            ((1 + rhoSet (uniform_dat m₀ β₀ G ν ω) (cellSet cg I) y) ^ k : ℝ) *
              ((uniform_dat m₀ β₀ G ν ω).Cᴴ *ᵥ restrictTo (cellSet cg I) x) y) ≤
            An * wNorm (4 / 3) (uniform_dat m₀ β₀ G ν ω).mass
              (restrictTo (cellSet cg I) x)}))) := by
    ext ω
    simp only [PreReturn, CellWeighted, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rfl
  rw [e]
  refine (uniform_opNormLe_meas hQ q).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
    ((uniform_cellWeighted_one_meas m₀ β₀ hν hC k An cg).inter
      (uniform_cellWeighted_one_meas m₀ β₀ hν (uniform_conjT_meas hC) k An cg))))
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun x' => MeasurableSet.iInter
      fun z => measurableSet_le ?_ measurable_const
    have hGab : Measurable fun ω => G ω x' z := hG.eval_matrix
    fun_prop
  · exact measurableSet_le ((uniform_J_meas m₀ β₀ hG hν 0).add (uniform_J_meas m₀ β₀ hG hν _))
      measurable_const

/-- The source vector `Δu + te_x` is continuous in `(u, t)`. -/
theorem uniform_src_cont (Δ : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    Continuous fun p : (Site l → ℂ) × ℂ => Δ *ᵥ p.1 + Pi.single x p.2 :=
  (continuous_const.matrix_mulVec continuous_fst).add ((continuous_single x).comp continuous_snd)

/-- The row `√R + ‖·‖_{4,c}` of (10.8) is measurable in measurable data. -/
theorem uniform_rowF_meas {M : Ω → Matrix (Site l) (Site l) ℂ} {ξ : Ω → Site l → ℂ}
    {c : Ω → Site l → ℝ} (hM : Measurable M) (hξ : Measurable ξ) (hc : Measurable c) :
    Measurable fun ω => Real.sqrt (l2sq (M ω *ᵥ ξ ω)) + wNorm 4 (c ω) (M ω *ᵥ ξ ω) := by
  unfold wNorm l2sq
  fun_prop

/-- The row `√R + ‖·‖_{4,c}` of (10.8) is continuous in the source parameter. -/
theorem uniform_rowF_cont (M Δ : Matrix (Site l) (Site l) ℂ) (c : Site l → ℝ) (x : Site l) :
    Continuous fun p : (Site l → ℂ) × ℂ => Real.sqrt (l2sq (M *ᵥ (Δ *ᵥ p.1 + Pi.single x p.2))) +
      wNorm 4 c (M *ᵥ (Δ *ᵥ p.1 + Pi.single x p.2)) := by
  have h := uniform_src_cont Δ x
  unfold wNorm l2sq
  fun_prop (disch := positivity)

/-- The bilinear row of (10.8) is measurable in measurable data. -/
theorem uniform_rowB_meas {N : Ω → Matrix (Site l) (Site l) ℂ} {ξ ζ : Ω → Site l → ℂ}
    (hN : Measurable N) (hξ : Measurable ξ) (hζ : Measurable ζ) :
    Measurable fun ω => ‖star (ζ ω) ⬝ᵥ (N ω *ᵥ ξ ω)‖ := by
  unfold dotProduct
  fun_prop

/-- The bilinear row of (10.8) is continuous in the pair of source parameters. -/
theorem uniform_rowB_cont (N Δ : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    Continuous fun pp : ((Site l → ℂ) × ℂ) × ((Site l → ℂ) × ℂ) =>
      ‖star (Δ *ᵥ pp.2.1 + Pi.single x pp.2.2) ⬝ᵥ (N *ᵥ (Δ *ᵥ pp.1.1 + Pi.single x pp.1.2))‖ := by
  have h1 : Continuous fun pp : ((Site l → ℂ) × ℂ) × ((Site l → ℂ) × ℂ) =>
      Δ *ᵥ pp.1.1 + Pi.single x pp.1.2 := (uniform_src_cont Δ x).comp continuous_fst
  have h2 : Continuous fun pp : ((Site l → ℂ) × ℂ) × ((Site l → ℂ) × ℂ) =>
      Δ *ᵥ pp.2.1 + Pi.single x pp.2.2 := (uniform_src_cont Δ x).comp continuous_snd
  unfold dotProduct
  fun_prop

/-- (10.8) on `ran Δ + ℂe_x` in the parametrized form: the order-`j` rows for `G` and `G*`
for every source vector, and the bilinear rows for every pair of source vectors. -/
theorem uniform_srcBound_iff (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (x : Site l)
    (reg : ℝ) (m₀ : ℕ) (S : ℕ → ℝ) :
    SourceBoundOn d (srcSpace Δ x) reg m₀ S ↔ ∀ i : Fin 4, ∀ j ∈ Finset.range (m₀ + 1),
      (∀ p : (Site l → ℂ) × ℂ,
        Real.sqrt (l2sq ((Rmat d * derIter (chord (ellOf d) i) j d.G) *ᵥ
            (Δ *ᵥ p.1 + Pi.single x p.2))) +
          wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) j d.G) *ᵥ
            (Δ *ᵥ p.1 + Pi.single x p.2)) ≤
        S j * bNorm d reg (Δ *ᵥ p.1 + Pi.single x p.2)) ∧
      (∀ p : (Site l → ℂ) × ℂ,
        Real.sqrt (l2sq ((Rmat d * derIter (chord (ellOf d) i) j d.Gᴴ) *ᵥ
            (Δ *ᵥ p.1 + Pi.single x p.2))) +
          wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) j d.Gᴴ) *ᵥ
            (Δ *ᵥ p.1 + Pi.single x p.2)) ≤
        S j * bNorm d reg (Δ *ᵥ p.1 + Pi.single x p.2)) ∧
      (1 ≤ j → ∀ pp : ((Site l → ℂ) × ℂ) × ((Site l → ℂ) × ℂ),
        ‖star (Δ *ᵥ pp.2.1 + Pi.single x pp.2.2) ⬝ᵥ
            (derIter (chord (ellOf d) i) j d.G *ᵥ (Δ *ᵥ pp.1.1 + Pi.single x pp.1.2))‖ ≤
          S j * bNorm d reg (Δ *ᵥ pp.1.1 + Pi.single x pp.1.2) *
            bNorm d reg (Δ *ᵥ pp.2.1 + Pi.single x pp.2.2)) := by
  constructor
  · intro h i j hj
    have hj' : j ≤ m₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine ⟨fun p => ?_, fun p => ?_, fun hj1 pp => ?_⟩
    · exact (h i _ ⟨p.1, p.2, rfl⟩).1 j hj' _ (Set.mem_insert _ _)
    · exact (h i _ ⟨p.1, p.2, rfl⟩).1 j hj' _ (Set.mem_insert_of_mem _ rfl)
    · exact (h i _ ⟨pp.1.1, pp.1.2, rfl⟩).2 j hj1 hj' _ ⟨pp.2.1, pp.2.2, rfl⟩
  · intro h i ξ hξ
    obtain ⟨u, t, rfl⟩ := hξ
    refine ⟨fun j hj A hA => ?_, fun j hj1 hj ζ hζ => ?_⟩
    · have hj' : j ∈ Finset.range (m₀ + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
      rcases hA with rfl | hA
      · exact (h i j hj').1 (u, t)
      · rw [Set.mem_singleton_iff.1 hA]
        exact (h i j hj').2.1 (u, t)
    · have hj' : j ∈ Finset.range (m₀ + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
      obtain ⟨u', t', rfl⟩ := hζ
      exact (h i j hj').2.2 hj1 ((u, t), (u', t'))

/-- (10.8) on `ran Δ(ω) + ℂe_x` at a measurable family of states and patches is a measurable
event. -/
theorem uniform_srcBound_meas (hG : Measurable G) (hν : Measurable ν)
    {Δ : Ω → Matrix (Site l) (Site l) ℂ} (hΔ : Measurable Δ) (x : Site l) (reg : ℝ) (m : ℕ)
    (S : ℕ → ℝ) :
    MeasurableSet {ω | SourceBoundOn (uniform_dat m₀ β₀ G ν ω) (srcSpace (Δ ω) x) reg m S} := by
  simp only [uniform_srcBound_iff, Set.ofPred_forall]
  have hell : ∀ ω, ellOf (uniform_dat m₀ β₀ G ν ω) = 1 / Real.sqrt (β₀ / m₀) := fun ω => rfl
  simp only [hell]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
    fun _ => ?_
  set w := chord (l := l) (1 / Real.sqrt (β₀ / m₀)) i
  have hc := uniform_mass_meas m₀ β₀ (G := G) hν
  have hca : ∀ a, Measurable fun ω => (uniform_dat m₀ β₀ G ν ω).mass a :=
    fun a => (measurable_pi_apply a).comp hc
  have hR := uniform_Rmat_meas m₀ β₀ (G := G) hν
  have hM1 : Measurable fun ω => Rmat (uniform_dat m₀ β₀ G ν ω) * derIter w j (G ω) :=
    uniform_mul_meas hR (uniform_derIter_meas w j hG)
  have hM2 : Measurable fun ω => Rmat (uniform_dat m₀ β₀ G ν ω) * derIter w j (G ω)ᴴ :=
    uniform_mul_meas hR (uniform_derIter_meas w j (uniform_conjT_meas hG))
  have hN : Measurable fun ω => derIter w j (G ω) := uniform_derIter_meas w j hG
  have hξ : ∀ p : (Site l → ℂ) × ℂ, Measurable fun ω => Δ ω *ᵥ p.1 + Pi.single x p.2 :=
    fun p => by fun_prop
  have hB : ∀ p : (Site l → ℂ) × ℂ, Measurable fun ω =>
      bNorm (uniform_dat m₀ β₀ G ν ω) reg (Δ ω *ᵥ p.1 + Pi.single x p.2) :=
    fun p => uniform_bNorm_meas m₀ β₀ hG reg (hξ p)
  have hBc : ∀ ω, Continuous fun ξ : Site l → ℂ => bNorm (uniform_dat m₀ β₀ G ν ω) reg ξ :=
    fun ω => uniform_bNorm_cont _ reg
  rw [Set.ofPred_and, Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact uniform_meas_forall _ _ (fun p => uniform_rowF_meas hM1 (hξ p) hc)
      (fun p => (hB p).const_mul _) (fun ω => uniform_rowF_cont _ _ _ x)
      (fun ω => ((hBc ω).comp (uniform_src_cont _ x)).const_mul _)
  · exact uniform_meas_forall _ _ (fun p => uniform_rowF_meas hM2 (hξ p) hc)
      (fun p => (hB p).const_mul _) (fun ω => uniform_rowF_cont _ _ _ x)
      (fun ω => ((hBc ω).comp (uniform_src_cont _ x)).const_mul _)
  · by_cases hj1 : 1 ≤ j
    · simp only [hj1, forall_const]
      exact uniform_meas_forall _ _ (fun pp => uniform_rowB_meas hN (hξ pp.1) (hξ pp.2))
        (fun pp => ((hB pp.1).const_mul _).mul (hB pp.2)) (fun ω => uniform_rowB_cont _ _ x)
        (fun ω => (((hBc ω).comp ((uniform_src_cont _ x).comp continuous_fst)).const_mul _).mul
          ((hBc ω).comp ((uniform_src_cont _ x).comp continuous_snd)))
    · simp only [hj1, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]

/-- The common event of §18.2 at a measurable family of states and of measurable components is a
measurable event. -/
theorem uniform_unifGood_meas (hG : Measurable G) (hν : Measurable ν)
    {Δ : ℕ → Ω → Matrix (Site l) (Site l) ℂ} (hΔ : ∀ c, Measurable (Δ c))
    (cg : Spatial.CellGrid l) (N : ℕ) (αret T q Hn An : ℝ) (k mo : ℕ) (S : ℕ → ℝ) (m : ℂ)
    (ρ₀ e : ℝ) :
    MeasurableSet {ω | UnifGood (uniform_dat m₀ β₀ G ν ω) cg N (fun c => Δ c ω) αret T q Hn An
      k mo S m ρ₀ e} := by
  simp only [UnifGood, Set.ofPred_and]
  refine (uniform_logCap_meas m₀ β₀ hG hν _).inter ((uniform_preReturn_meas m₀ β₀ hG hν cg _ _
    _ _ k).inter ((uniform_empErr_meas m₀ β₀ (G := G) hν m ρ₀ e).inter ?_))
  have e : {ω | ∀ c < N, ∀ x, SourceBoundOn (uniform_dat m₀ β₀ G ν ω) (srcSpace (Δ c ω) x)
      (Real.exp (-(T / 200))) mo S} = ⋂ c ∈ Finset.range N, ⋂ x,
        {ω | SourceBoundOn (uniform_dat m₀ β₀ G ν ω) (srcSpace (Δ c ω) x)
          (Real.exp (-(T / 200))) mo S} := by
    ext ω
    simp
  rw [e]
  exact Finset.measurableSet_biInter _ fun c _ => MeasurableSet.iInter fun x =>
    uniform_srcBound_meas m₀ β₀ hG hν (hΔ c) x _ mo S

end Measure

section RunMeas

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The field of the state of a run at relative node `j` is measurable for the past at
`k₀ + j`. -/
theorem uniform_datν_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j : ℕ) :
    Measurable[gridPast (r.k₀ + j)] fun ω => (r.dat ω j).ν := by
  have hγ : 0 < r.γ := h.2.2.2.2.1.1
  obtain ⟨-, hν, -⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  have hB := h.2.1
  have hθ : Measurable[gridPast (r.k₀ + j)] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  have hst := uniform_state_adapted r hγ hB h.2.2.1 j
  have hc := hν.comp (hθ.prodMk (hst.prodMk (measurable_const (a := r.t j))))
  change Measurable[gridPast (r.k₀ + j)] fun ω => rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)
  exact hc

/-- The alive flag of a run at relative node `m` is measurable for the past at `k₀ + m`. -/
theorem uniform_flag_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (m : ℕ) :
    MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
  classical
  have hγ : 0 < r.γ := h.2.2.2.2.1.1
  have hB := h.2.1
  induction m with
  | zero =>
    have e : {ω : GridSpace (Site l) n Ωs | (r.st ω 0).1 = true} = Set.univ := by
      ext ω
      simp [Run.st, frozenSeq]
    rw [e]
    exact @MeasurableSet.univ _ (gridPast (r.k₀ + 0))
  | succ m ih =>
    have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
        gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
    have hθ : Measurable[gridPast (r.k₀ + m)] fun ω =>
        (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
      (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
    have hZ := uniform_state_adapted r hγ hB h.2.2.1 m
    have hg : MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
      (hθ.prodMk hZ) (stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac
        r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g (r.k₀ + m))
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
    have hbox : MeasurableSet
        {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp
          (uniform_draw_meas (n := n) (Ωs := Ωs) (r.k₀ + m) (r.k₀ + (m + 1)) (by omega) y))
          measurable_const
    have halive : {ω | (r.st ω (m + 1)).1 = true} =
        {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
          ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Run.st, frozenSeq]
      split_ifs with h'
      · exact iff_of_true rfl h'
      · exact iff_of_false (by simp) h'
    rw [halive]
    exact (hle _ ih).inter ((hle _ hg).inter hbox)

/-- Alive through leg `i` up to node `j` is measurable for the past at every node `K` beyond the
incoming traces `ret(i' + 1) + 1`, `i' < i`, and beyond `min(ret(i + 1), j)`. -/
theorem uniform_aliveTo_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (i j K : ℕ)
    (hK1 : ∀ i' < i, R.ret (i' + 1) + 1 ≤ K) (hK2 : min (R.ret (i + 1)) j ≤ K) :
    MeasurableSet[gridPast K] {ω | R.AliveTo ω i j} := by
  classical
  set bnd : ℕ → ℕ := fun i' => if i' < i then R.ret (i' + 1) + 1 else min (R.ret (i' + 1)) j
    with hbnd
  have e : {ω | R.AliveTo ω i j} = ⋂ i' ∈ Finset.range (i + 1), ⋂ j' ∈ Finset.range (bnd i' + 1),
      {ω | R.ret i' ≤ j' → ((R.leg i').st ω (j' - R.ret i')).1 = true} := by
    ext ω
    simp only [LegRun.AliveTo, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
    constructor
    · intro h i' hi' j' hj' hr
      exact h i' (by omega) j' hr (by simp only [hbnd] at hj'; omega)
    · intro h i' hi' j' hr hj'
      exact h i' (by omega) j' (by simp only [hbnd]; omega) hr
  rw [e]
  refine Finset.measurableSet_biInter _ fun i' hi' => Finset.measurableSet_biInter _
    fun j' hj' => ?_
  have hi'' : i' ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
  have hj'' : j' ≤ bnd i' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')
  have hbK : bnd i' ≤ K := by
    simp only [hbnd]
    split_ifs with hlt
    · exact hK1 i' hlt
    · have : i' = i := by omega
      rw [this]
      exact hK2
  by_cases hr : R.ret i' ≤ j'
  · simp only [hr, forall_const]
    have hf := uniform_flag_meas (R.leg i') gp aH Ng N0 AF D (hH i') (j' - R.ret i')
    rw [hR.2.1 i', Nat.add_sub_cancel' hr] at hf
    exact gridPast_mono (hj''.trans hbK) _ hf
  · simp only [hr, IsEmpty.forall_iff, Set.ofPred_true]
    exact @MeasurableSet.univ _ (gridPast K)

/-- The return reached before the joint stop is an event of the past at the return:
`{ret i − ret 0 ≤ τ_U} ∈ ℱ_{ret i}`. -/
theorem uniform_reach_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (i : ℕ) :
    MeasurableSet[gridPast (R.ret i)] {ω | R.ret i - R.ret 0 ≤ R.uStop ω} := by
  classical
  have hret : StrictMono R.ret := hR.1
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    simp only [Nat.sub_self, zero_le, Set.ofPred_true]
    exact @MeasurableSet.univ _ (gridPast (R.ret 0))
  have h0i : R.ret 0 < R.ret i := hret hi
  -- the violation at offset `j` is an event of the past at `ret 0 + 1 + j`
  have hbad : ∀ j, MeasurableSet[gridPast (R.ret 0 + 1 + j)]
      {ω | ¬ R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1)} := by
    intro j
    refine MeasurableSet.compl (s := {ω | R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1)})
      ?_
    have hK : R.ret 0 + 1 + j = R.ret 0 + j + 1 := by ring
    rw [hK]
    refine uniform_aliveTo_meas R hR gp aH Ng N0 AF D hH _ _ _ (fun i' hi' => ?_)
      (min_le_right _ _)
    have hlt : i' < returns_idx R.ret (R.ret 0 + j) :=
      lt_of_lt_of_le hi' (min_le_left _ _)
    have hnot : i' ∉ {i | R.ret 0 + j < R.ret (i + 1)} := Nat.notMem_of_lt_sInf hlt
    simp only [Set.mem_ofPred_eq, not_lt] at hnot
    omega
  have hle := firstBad_measurable gridPast gridPast_mono
    (fun j ω => ¬ R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1))
    (min (R.ret (R.J + 1)) n - R.ret 0) (R.ret 0 + 1) hbad (R.ret i - R.ret 0 - 1)
  have e : {ω | R.ret i - R.ret 0 ≤ R.uStop ω} =
      {ω | firstBad (fun j ω => ¬ R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1))
        (min (R.ret (R.J + 1)) n - R.ret 0) ω ≤ R.ret i - R.ret 0 - 1}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, LegRun.uStop]
    omega
  rw [e]
  have hK : R.ret 0 + 1 + (R.ret i - R.ret 0 - 1) = R.ret i := by omega
  rw [hK] at hle
  exact hle.compl

/-- The first assertion of `unif_estimates`: the stopped failure of the common event at return
`i` is an event of the past at `ret i`, for every `i`. -/
theorem uniform_bad_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D)
    (hcomp : ∀ i c, Measurable[gridPast (R.ret i)] fun ω => R.comp i c ω)
    (cg : Spatial.CellGrid l) (αret T q Hn An : ℝ) (k mo : ℕ) (S : ℕ → ℝ) (m : ℂ) (ρ₀ e : ℝ)
    (i : ℕ) :
    MeasurableSet[gridPast (R.ret i)] {ω | R.ret i - R.ret 0 ≤ R.uStop ω ∧
      ¬ UnifGood (R.datAt ω (i - 1) (R.ret i)) cg (R.nc (i - 1)) (fun c => R.comp (i - 1) c ω)
        αret T q Hn An k mo S m ρ₀ e} := by
  have hret : StrictMono R.ret := hR.1
  set r := R.leg (i - 1) with hr
  set j := R.ret i - R.ret (i - 1) with hj
  have hkj : r.k₀ + j = R.ret i := by
    rw [hr, hR.2.1 (i - 1), hj]
    exact Nat.add_sub_cancel' (hret.monotone (Nat.sub_le i 1))
  have hG := uniform_datG_meas r gp aH Ng N0 AF D (hH (i - 1)) j
  have hν := uniform_datν_meas r gp aH Ng N0 AF D (hH (i - 1)) j
  rw [hkj] at hG hν
  have hΔ : ∀ c, Measurable[gridPast (R.ret i)] fun ω => R.comp (i - 1) c ω := fun c =>
    (hcomp (i - 1) c).mono (gridPast_mono (hret.monotone (Nat.sub_le i 1))) le_rfl
  have hU := @uniform_unifGood_meas l _ (GridSpace (Site l) n Ωs) (gridPast (R.ret i))
    (1 / r.γ) (remVar r.γ (r.t j)) (fun ω => (r.dat ω j).G) (fun ω => (r.dat ω j).ν) hG hν
    (fun c ω => R.comp (i - 1) c ω) hΔ cg (R.nc (i - 1)) αret T q Hn An k mo S m ρ₀ e
  rw [Set.ofPred_and]
  exact (uniform_reach_meas R hR gp aH Ng N0 AF D hH i).inter hU.compl

end RunMeas

/-! ### The stopping index of the comparison along the joint stop

The index `τ♭ = min(τ*, τ_U + 1)` at which (6.14) is taken along the legs (§6.2.1 [sc-B3-1],
§10.3.2 [sc-B22-2], §18.2 [re:uniform]): `τ*` is the first node at which the leg in force is not
active, `τ_U` is the joint stop of the legs. -/

section Feed

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The index `τ♭ = min(τ*, τ_U + 1)` (§18.2 [re:uniform]): `τ*` is the first `j` at which the leg
in force at `ret 0 + j` is not active, capped at `min(ret(J+1), n) − ret 0`, and `τ_U` is the joint
stop of the legs. -/
def uniform_tauFlat (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) : ℕ :=
  min (firstBad (fun j ω => ¬ R.ActAt ω j) (min (R.ret (R.J + 1)) n - R.ret 0) ω)
    (R.uStop ω + 1)

/-- The index `τ♭` and the returns reached before the joint stop (§18.2 [re:uniform]). If
`n < ret 0`, no return `1 ≤ i ≤ J` is reached before the joint stop. If `ret 0 ≤ n`, then
`{τ♭ ≤ j}` is in the past at `ret 0 + j`, `ret 0 + τ♭ ≤ n`, `ret 0 + τ♭ ≤ ret(J+1)`, the leg in
force at `ret 0 + j` is active for `j < τ♭`, and every return reached before the joint stop is
reached by `τ♭`. -/
theorem uniform_tauFlat_feeds (R : LegRun l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (hR : R.OK) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) :
    (n < R.ret 0 → ∀ ω, ∀ i ∈ Finset.Icc 1 R.J, ¬ R.ret i - R.ret 0 ≤ R.uStop ω) ∧
    (R.ret 0 ≤ n →
      (∀ j, MeasurableSet[gridPast (R.ret 0 + j)] {ω | uniform_tauFlat R ω ≤ j}) ∧
      (∀ ω, R.ret 0 + uniform_tauFlat R ω ≤ n) ∧
      (∀ ω, R.ret 0 + uniform_tauFlat R ω ≤ R.ret (R.J + 1)) ∧
      (∀ ω j, j < uniform_tauFlat R ω → R.ActAt ω j) ∧
      ∀ ω i, R.ret i - R.ret 0 ≤ R.uStop ω → R.ret i - R.ret 0 ≤ uniform_tauFlat R ω) := by
  have hret : StrictMono R.ret := hR.1
  refine ⟨fun hn ω i hi hle => ?_, fun h0n => ?_⟩
  · have hcap : min (R.ret (R.J + 1)) n - R.ret 0 = 0 := by omega
    have hU : R.uStop ω ≤ 0 := by
      unfold LegRun.uStop
      rw [hcap]
      exact firstBad_le _ _ _
    have h1 : R.ret 0 < R.ret i := hret (Finset.mem_Icc.1 hi).1
    omega
  · obtain ⟨hm, -, hn, hJ, hact, hUle⟩ := leg_tauFlat_feeds R gp aH Ng N0 AF D hR hH h0n
      (fun ω => firstBad (fun j ω => ¬ R.ActAt ω j) (min (R.ret (R.J + 1)) n - R.ret 0) ω)
      R.uStop (uniform_tauFlat R) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    exact ⟨hm, hn, hJ, hact, fun ω i hi => hi.trans (hUle ω)⟩

end Feed

/-! ### The cell masses and the window of the track of the legs

The masses of (18.4) [re:masses] on the cells of a comparable grid from the empirical error (9.2)
on squares with `Im m ≥ y_m ≥ 1` (§18.2 [re:uniform]), the node data on the root domain, and the
window `ℓ ≤ L` up to the last return from `T_J ≤ p/100` and `log 𝔪 ≤ t_w`. -/

section Masses

variable {l : ℕ} [NeZero l]

/-- A square of side `R` has at most `R²` sites. -/
private theorem uniform_card_sqrW_le (x₀ y₀ : ZMod l) (R : ℕ) :
    ((sqrW x₀ y₀ R).card : ℝ) ≤ (R : ℝ) ^ 2 := by
  have h : (sqrW x₀ y₀ R).card ≤ (Finset.range R ×ˢ Finset.range R).card := by
    refine Finset.card_le_card_of_injOn (fun a => ((a.1 - x₀).val, (a.2 - y₀).val)) ?_ ?_
    · intro a ha
      simp only [sqrW, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      exact ha
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (sub_left_inj.1 (ZMod.val_injective l hab.1))
        (sub_left_inj.1 (ZMod.val_injective l hab.2))
  rw [Finset.card_product, Finset.card_range] at h
  have h' : ((sqrW x₀ y₀ R).card : ℝ) ≤ ((R * R : ℕ) : ℝ) := by exact_mod_cast h
  rw [sq]
  push_cast at h'
  exact h'

/-- A square of side `R ≤ L` has at least `R²` sites. -/
private theorem uniform_card_sqrW_ge (x₀ y₀ : ZMod l) (R : ℕ) (hR : R ≤ l) :
    (R : ℝ) ^ 2 ≤ ((sqrW x₀ y₀ R).card : ℝ) := by
  have h : (Finset.range R ×ˢ Finset.range R).card ≤ (sqrW x₀ y₀ R).card := by
    refine Finset.card_le_card_of_injOn (fun p => (x₀ + (p.1 : ZMod l), y₀ + (p.2 : ZMod l)))
      ?_ ?_
    · intro p hp
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp
      simp only [sqrW, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        add_sub_cancel_left]
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
      exact hp
    · intro p hp q hq hpq
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
      simp only [Prod.mk.injEq, add_right_inj] at hpq
      have h1 := congrArg ZMod.val hpq.1
      have h2 := congrArg ZMod.val hpq.2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1 h2
      exact Prod.ext h1 h2
  rw [Finset.card_product, Finset.card_range] at h
  have h' : ((R * R : ℕ) : ℝ) ≤ ((sqrW x₀ y₀ R).card : ℝ) := by exact_mod_cast h
  rw [sq]
  push_cast at h'
  exact h'

omit [NeZero l] in
/-- The `ℓ²` triangle inequality on a finite set. -/
private theorem uniform_l2_sub (s : Finset (Site l)) (u v : Site l → ℝ) :
    Real.sqrt (∑ a ∈ s, u a ^ 2) ≤
      Real.sqrt (∑ a ∈ s, v a ^ 2) + Real.sqrt (∑ a ∈ s, (u a - v a) ^ 2) := by
  have h := EuclideanSpace.norm_eq (𝕜 := ℝ) (n := s)
  set U : EuclideanSpace ℝ s := (WithLp.equiv 2 _).symm fun a => u a with hU
  set V : EuclideanSpace ℝ s := (WithLp.equiv 2 _).symm fun a => v a with hV
  have hUV := norm_add_le V (U - V)
  rw [add_sub_cancel] at hUV
  have eU : ‖U‖ = Real.sqrt (∑ a ∈ s, u a ^ 2) := by
    rw [h, ← Finset.sum_coe_sort s]
    simp [hU]
  have eV : ‖V‖ = Real.sqrt (∑ a ∈ s, v a ^ 2) := by
    rw [h, ← Finset.sum_coe_sort s]
    simp [hV]
  have eW : ‖U - V‖ = Real.sqrt (∑ a ∈ s, (u a - v a) ^ 2) := by
    rw [h, ← Finset.sum_coe_sort s (fun a => (u a - v a) ^ 2)]
    simp [hU, hV]
  rw [eU, eV, eW] at hUV
  exact hUV

/-- The cell masses of a state from the empirical error (9.2) on squares (§9.1.2, (18.4)
[re:masses]): with `‖1_U(ν − m)‖₂ ≤ eR` on every square of side `R ≥ ρℓ`, `ℓ = h^{−1/2}`,
`1 ≤ ρℓ`, `ℓ ≤ L`, `ρ ≤ κ₋ ≤ κ₊`, `y_m ≤ Im m`, `e ≤ y_m` and `|m| ≤ C_m`, every cell of a grid
comparable at `ℓ` has mass `c(I) = h ∑_{a ∈ I} y_a²` in `[(y_m − e)²ρ², (C_m + e)²(κ₊ + 1)²]`. -/
theorem uniform_cellMass_bounds (d : RespData l) (m : ℂ) (ρ e ym Cm κm κp : ℝ)
    (G : Spatial.CellGrid l) (hh : 0 < d.h) (hρ : 0 < ρ) (hρκ : ρ ≤ κm) (hκ : κm ≤ κp)
    (hρ1 : ρ ≤ 1) (hℓ1 : 1 ≤ ρ * ellOf d) (hℓl : ellOf d ≤ l)
    (hG : G.Comparable κm κp (ellOf d)) (hE : EmpErr d m ρ e) (he : 0 ≤ e) (hym : ym ≤ m.im)
    (hey : e ≤ ym) (hCm : ‖m‖ ≤ Cm) (I : Fin G.k₁ × Fin G.k₂) :
    (ym - e) ^ 2 * ρ ^ 2 ≤ G.cellMass d.mass I ∧
      G.cellMass d.mass I ≤ (Cm + e) ^ 2 * (κp + 1) ^ 2 := by
  set ℓ := ellOf d with hℓdef
  have hℓ : ℓ = 1 / Real.sqrt d.h := rfl
  have hs0 : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hhℓ : d.h * ℓ ^ 2 = 1 := by
    rw [hℓ, div_pow, Real.sq_sqrt hh.le]
    field_simp
  have hℓ1' : 1 ≤ ℓ := by nlinarith
  have hcm : ∀ c : Site l → ℝ, G.cellMass c I = ∑ a ∈ cellSet G I, c a := by
    intro c
    unfold Spatial.CellGrid.cellMass cellSet
    rw [Finset.sum_filter]
  have hmass : ∀ s : Finset (Site l), ∑ a ∈ s, d.mass a = d.h * ∑ a ∈ s, d.y a ^ 2 := by
    intro s
    unfold RespData.mass
    rw [Finset.mul_sum]
  have hmass0 : ∀ a, 0 ≤ d.mass a := fun a => by unfold RespData.mass; positivity
  obtain ⟨ax, lx, -, hlxl, hxc, hlxlo, hlxhi⟩ := hG.1 I.1
  obtain ⟨ay, ly, -, hlyl, hyc, hlylo, hlyhi⟩ := hG.2 I.2
  have hmemcell : ∀ a, a ∈ cellSet G I ↔ (a.1 - ax).val < lx ∧ (a.2 - ay).val < ly := by
    intro a
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and, Spatial.CellGrid.cell,
      Prod.ext_iff, hxc, hyc]
  constructor
  · -- the square of side `⌈ρℓ⌉` at the arc corners lies in the cell
    set R : ℕ := ⌈ρ * ℓ⌉₊ with hR
    have hRge : ρ * ℓ ≤ R := Nat.le_ceil _
    have hRlen : ∀ len : ℕ, (κm * ℓ ≤ len ∨ len = l) → R ≤ len := by
      intro len h
      rcases h with h | h
      · exact Nat.ceil_le.2 ((mul_le_mul_of_nonneg_right hρκ hℓ0.le).trans h)
      · rw [h]
        refine Nat.ceil_le.2 ?_
        nlinarith
    have hRx := hRlen lx hlxlo
    have hRy := hRlen ly hlylo
    have hRl : R ≤ l := hRx.trans hlxl
    have hsub : sqrW ax ay R ⊆ cellSet G I := by
      intro a ha
      simp only [sqrW, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact (hmemcell a).2 ⟨by omega, by omega⟩
    have hcard := uniform_card_sqrW_ge ax ay R hRl
    have hemp := hE ax ay R hRge
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have hmi : 0 ≤ m.im := he.trans (hey.trans hym)
    -- `Im m · R ≤ ‖1_U y‖₂ + eR`
    have htri := uniform_l2_sub (sqrW ax ay R) (fun _ => m.im) d.y
    have h1 : Real.sqrt (∑ a ∈ sqrW ax ay R, (fun _ => m.im) a ^ 2) = m.im *
        Real.sqrt ((sqrW ax ay R).card : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmi]
    have h2 : (R : ℝ) ≤ Real.sqrt ((sqrW ax ay R).card : ℝ) := by
      rw [Real.le_sqrt hR0 (Nat.cast_nonneg _)]
      exact hcard
    have h3 : Real.sqrt (∑ a ∈ sqrW ax ay R, ((fun _ => m.im) a - d.y a) ^ 2) ≤ e * R := by
      refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)) hemp
      have : |m.im - d.y a| ≤ ‖d.ν a - m‖ := by
        rw [← abs_neg, neg_sub, RespData.y, ← Complex.sub_im]
        exact Complex.abs_im_le_norm _
      calc ((fun _ => m.im) a - d.y a) ^ 2 = |m.im - d.y a| ^ 2 := (sq_abs _).symm
        _ ≤ ‖d.ν a - m‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [h1] at htri
    have h4 : (ym - e) * R ≤ Real.sqrt (∑ a ∈ sqrW ax ay R, d.y a ^ 2) := by
      have : m.im * R ≤ m.im * Real.sqrt ((sqrW ax ay R).card : ℝ) :=
        mul_le_mul_of_nonneg_left h2 hmi
      nlinarith
    have hye : 0 ≤ ym - e := by linarith
    have h5 : (ym - e) ^ 2 * (R : ℝ) ^ 2 ≤ ∑ a ∈ sqrW ax ay R, d.y a ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h4 2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)] at this
      nlinarith
    have h6 : ρ ^ 2 * ℓ ^ 2 ≤ (R : ℝ) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hRge 2
    rw [hcm]
    calc (ym - e) ^ 2 * ρ ^ 2 = d.h * ((ym - e) ^ 2 * (ρ ^ 2 * ℓ ^ 2)) := by
          linear_combination (-(ym - e) ^ 2 * ρ ^ 2) * hhℓ
      _ ≤ d.h * ((ym - e) ^ 2 * (R : ℝ) ^ 2) := by gcongr
      _ ≤ d.h * ∑ a ∈ sqrW ax ay R, d.y a ^ 2 := by gcongr
      _ = ∑ a ∈ sqrW ax ay R, d.mass a := (hmass _).symm
      _ ≤ ∑ a ∈ cellSet G I, d.mass a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hmass0 a
  · -- the cell lies in the square of side `⌈κ₊ℓ⌉`
    set R : ℕ := ⌈κp * ℓ⌉₊ with hR
    have hRge : κp * ℓ ≤ R := Nat.le_ceil _
    have hRlt : (R : ℝ) < κp * ℓ + 1 := Nat.ceil_lt_add_one (by nlinarith)
    have hsub : cellSet G I ⊆ sqrW ax ay R := by
      intro a ha
      obtain ⟨h1, h2⟩ := (hmemcell a).1 ha
      have hx : lx ≤ R := by exact_mod_cast hlxhi.trans hRge
      have hy : ly ≤ R := by exact_mod_cast hlyhi.trans hRge
      simp only [sqrW, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega⟩
    have hρR : ρ * ℓ ≤ R :=
      (mul_le_mul_of_nonneg_right (hρκ.trans hκ) hℓ0.le).trans hRge
    have hemp := hE ax ay R hρR
    have hcard := uniform_card_sqrW_le ax ay R
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have hCm0 : 0 ≤ Cm := (norm_nonneg _).trans hCm
    have htri := uniform_l2_sub (sqrW ax ay R) (fun a => ‖d.ν a‖) (fun _ => ‖m‖)
    have h1 : Real.sqrt (∑ a ∈ sqrW ax ay R, (fun _ => ‖m‖) a ^ 2) ≤ Cm * R := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [Real.sqrt_le_left (by positivity)]
      calc ((sqrW ax ay R).card : ℝ) * ‖m‖ ^ 2 ≤ (R : ℝ) ^ 2 * Cm ^ 2 :=
            mul_le_mul hcard (pow_le_pow_left₀ (norm_nonneg _) hCm 2) (by positivity)
              (by positivity)
        _ = (Cm * R) ^ 2 := by ring
    have h3 : Real.sqrt (∑ a ∈ sqrW ax ay R, ((fun a => ‖d.ν a‖) a - (fun _ => ‖m‖) a) ^ 2) ≤
        e * R := by
      refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)) hemp
      calc ((fun a => ‖d.ν a‖) a - (fun _ => ‖m‖) a) ^ 2 = |‖d.ν a‖ - ‖m‖| ^ 2 := (sq_abs _).symm
        _ ≤ ‖d.ν a - m‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
    have h4 : Real.sqrt (∑ a ∈ sqrW ax ay R, ‖d.ν a‖ ^ 2) ≤ (Cm + e) * R := by
      have := htri.trans (add_le_add h1 h3)
      linarith
    have h5 : ∑ a ∈ sqrW ax ay R, d.y a ^ 2 ≤ ((Cm + e) * R) ^ 2 := by
      have hy : ∑ a ∈ sqrW ax ay R, d.y a ^ 2 ≤ ∑ a ∈ sqrW ax ay R, ‖d.ν a‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
      exact hy.trans ((Real.sqrt_le_left (by positivity)).1 h4)
    have h6 : (R : ℝ) ≤ (κp + 1) * ℓ := by nlinarith
    have h7 : ((Cm + e) * R) ^ 2 ≤ (Cm + e) ^ 2 * (κp + 1) ^ 2 * ℓ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 h6 2) (sq_nonneg (Cm + e))
      calc ((Cm + e) * R) ^ 2 = (Cm + e) ^ 2 * (R : ℝ) ^ 2 := by ring
        _ ≤ (Cm + e) ^ 2 * ((κp + 1) * ℓ) ^ 2 := this
        _ = _ := by ring
    rw [hcm]
    calc ∑ a ∈ cellSet G I, d.mass a ≤ ∑ a ∈ sqrW ax ay R, d.mass a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hmass0 a
      _ = d.h * ∑ a ∈ sqrW ax ay R, d.y a ^ 2 := hmass _
      _ ≤ d.h * ((Cm + e) ^ 2 * (κp + 1) ^ 2 * ℓ ^ 2) := by gcongr; exact h5.trans h7
      _ = (Cm + e) ^ 2 * (κp + 1) ^ 2 := by
          linear_combination ((Cm + e) ^ 2 * (κp + 1) ^ 2) * hhℓ

/-- A field within `e` of `m` at every site satisfies (9.2) with error `e` on every square. -/
theorem uniform_empErr_of_pointwise (d : RespData l) (m : ℂ) (ρ e : ℝ) (he : 0 ≤ e)
    (h : ∀ a, ‖d.ν a - m‖ ≤ e) : EmpErr d m ρ e := by
  intro x₀ y₀ R _
  rw [Real.sqrt_le_left (by positivity)]
  calc ∑ a ∈ sqrW x₀ y₀ R, ‖d.ν a - m‖ ^ 2 ≤ ∑ _a ∈ sqrW x₀ y₀ R, e ^ 2 :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2
    _ = (sqrW x₀ y₀ R).card * e ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (R : ℝ) ^ 2 * e ^ 2 :=
        mul_le_mul_of_nonneg_right (uniform_card_sqrW_le x₀ y₀ R) (sq_nonneg _)
    _ = (e * R) ^ 2 := by ring

/-- (9.2) is monotone in the square cutoff and the error. -/
theorem uniform_empErr_mono {d : RespData l} {m : ℂ} {ρ ρ' e e' : ℝ} (hρ : ρ ≤ ρ')
    (he : e ≤ e') (hℓ : 0 ≤ ellOf d) (h : EmpErr d m ρ e) : EmpErr d m ρ' e' := by
  intro x₀ y₀ R hR
  exact (h x₀ y₀ R ((mul_le_mul_of_nonneg_right hρ hℓ).trans hR)).trans
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

end Masses

section TrackData

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem uniform_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem uniform_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [h2, add_zero]
  exact hH.2 x z

/-- The node data of a state on the root domain are Markov with `h > 0` (§5.2, (5.9)). -/
theorem uniform_state_markov {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    (Spatial.SpatialData.ofResp (stateData' H0 E γ p)).IsMarkov ∧
      0 < (stateData' H0 E γ p).h := by
  obtain ⟨ν, q, hν⟩ := hp
  obtain ⟨-, hrf⟩ := rootField_eq' hH hν hγ
  have hm : 0 < (stateData' H0 E γ p).m := by
    change (0 : ℝ) < 1 / γ
    positivity
  have hβ : 0 < (stateData' H0 E γ p).β := by
    change 0 < remVar γ p.2
    unfold remVar
    positivity
  have hpos : IsPositiveRoot (respHam' H0 p.1) E (stateData' H0 E γ p).β
      (stateData' H0 E γ p).ν := by
    change IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)
    rw [hrf]
    exact hν.1
  have hgap : AnalyticGap (analyticQ (stateData' H0 E γ p).G (stateData' H0 E γ p).β) q := by
    change AnalyticGap (analyticQ (fieldPencil (respHam' H0 p.1) E (remVar γ p.2)
      (rootField' H0 E γ p))⁻¹ (remVar γ p.2)) q
    rw [hrf]
    exact hν.2.2.2
  obtain ⟨hCT, -, -, -, -, hsum, hmass, -⟩ := resp_markov (uniform_herm hH p.1)
    (uniform_real hH p.1) (stateData' H0 E γ p) hm hβ hpos rfl ⟨hν.2.1, hν.2.2.1⟩ hgap
  have hmp : ∀ a, 0 < (stateData' H0 E γ p).mass a := fun a => (hmass a).1
  refine ⟨i9_markov _ hmp (fun a => hsum a) (fun a b => ?_) (fun a b => ?_), div_pos hβ hm⟩
  · exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos hm (hmp a)) (hmp b)).le
  · have e : (stateData' H0 E γ p).C a b = (stateData' H0 E γ p).C b a := by
      have := congrFun (congrFun hCT b) a
      rw [Matrix.transpose_apply] at this
      exact this
    simp only [RespData.D]
    rw [e]
    ring_nf

/-- A state with a positive scale `ℓ = h^{−1/2}` has `h > 0`. -/
theorem uniform_h_pos (d : RespData l) (h : 0 < ellOf d) : 0 < d.h := by
  by_contra hn
  have : Real.sqrt d.h = 0 := Real.sqrt_eq_zero'.2 (not_lt.1 hn)
  rw [ellOf, this, div_zero] at h
  exact lt_irrefl _ h

/-- The moments of the node data at the scale `ℓ = h^{−1/2}` are the moments `J_j` (5.10). -/
theorem uniform_Jmom (d : RespData l) (j : ℕ) :
    (Spatial.SpatialData.ofResp d).Jmom (ellOf d) j = d.J j := by
  unfold Spatial.SpatialData.Jmom RespData.J
  congr 1
  funext a
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Spatial.SpatialData.ofResp, of_apply, Spatial.SpatialData.rho, RespData.rho, ellOf]
  rw [div_div_eq_mul_div, div_one]

/-- The window up to the last return (§18.2 [re:uniform]): with `log 𝔪 ≤ T`,
`T ≤ p/100`, `p = 1 + log L²` and `L ≥ 2`, every `s ≤ T` has `ℓ_s = 𝔪e^{s/2} ≤ L`. -/
theorem uniform_window (l : ℕ) (mm T s : ℝ) (hm : 0 < mm) (hlog : Real.log mm ≤ T)
    (hT : T ≤ pVol l / 100) (hl : 2 ≤ (l : ℝ)) (hs : s ≤ T) :
    Spatial.ellAt mm s ≤ l := by
  have hl0 : (0 : ℝ) < l := by linarith
  have hp : pVol l = 1 + 2 * Real.log l := by
    unfold pVol
    rw [Real.log_pow]
    push_cast
    ring
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hll : Real.log 2 ≤ Real.log l := Real.log_le_log (by norm_num) hl
  unfold Spatial.ellAt
  rw [← Real.exp_log hm, ← Real.exp_add, ← Real.le_log_iff_exp_le hl0]
  rw [hp] at hT
  nlinarith

end TrackData

section LegData

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The node scale of leg `i` at a node `k ≥ ret i` is `ℓ_k = 𝔪e^{s_k/2}`. -/
theorem uniform_ellOf_datAt (R : LegRun l n Ωs) (hR : R.OK) (hγ : 0 < (R.leg 0).γ) {i k : ℕ}
    (hik : R.ret i ≤ k) (ω : GridSpace (Site l) n Ωs) :
    ellOf (R.datAt ω i k) = Spatial.ellAt (1 / (R.leg 0).γ) (gridTime (R.leg 0).g k) := by
  obtain ⟨-, hk, hc, -⟩ := hR
  obtain ⟨-, h2, -, h4, -⟩ := hc i
  unfold LegRun.datAt Run.dat Run.t
  rw [Spatial.empiricalLineRun_ellOf _ _ (h2 ▸ hγ), h2, h4, hk i, Nat.add_sub_cancel' hik]

end LegData

/-! ### One step of the leg in force

The quantitative one-step bound at a node where the leg in force is active (§6.1.3, §6.2.1
[sc-B3-1]): over one step of the frozen process the node time moves by at most `N_g^{−17}`, the
logarithm of `Im ν` by at most `N_g^{−17}` at every site, and the (6.1) quantity
`log(c_{j+1}/c_j) + (s_{j+1} − s_j)` by at most `2N_g^{−17}`, a power of the mesh
`N_g^{−(2A_F+36)}`. Both data of the step belong to the same leg, so the bound holds across returns;
a draw outside the box leaves the state where it is. -/

section OneStep

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The radius `cV^{−a₀}` is at least `N_g^{−(A_F+17)}` once `1/c ≤ N_g`, `1 ≤ V ≤ N_g` and
`a₀⁺ ≤ A_F + 16`. -/
private theorem uniform_step_radius {Ng V c a₀ AF : ℝ} (hc : 0 < c) (hcN : 1 / c ≤ Ng)
    (hV1 : 1 ≤ V) (hVN : V ≤ Ng) (ha : max a₀ 0 ≤ AF + 16) :
    Ng ^ (-(AF + 17)) ≤ c * V ^ (-a₀) := by
  set A0 := max a₀ 0 with hA0def
  have hA0 : 0 ≤ A0 := le_max_right _ _
  have ha0 : a₀ ≤ A0 := le_max_left _ _
  have hNg1 : 1 ≤ Ng := hV1.trans hVN
  have hNg0 : 0 < Ng := by linarith
  have hV0 : 0 < V := by linarith
  have h1 : Ng ^ (-(A0 + 1)) = Ng ^ (-A0) * Ng⁻¹ := by
    rw [neg_add, Real.rpow_add hNg0, Real.rpow_neg_one]
  have h2 : Ng ^ (-A0) ≤ V ^ (-A0) := Real.rpow_le_rpow_of_nonpos hV0 hVN (by linarith)
  have h3 : V ^ (-A0) ≤ V ^ (-a₀) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have h4 : Ng⁻¹ ≤ c := by
    rw [div_le_iff₀ hc] at hcN
    rw [inv_le_iff_one_le_mul₀ hNg0]
    linarith
  have hr : Ng ^ (-(A0 + 1)) ≤ c * V ^ (-a₀) := by
    calc Ng ^ (-(A0 + 1)) = Ng ^ (-A0) * Ng⁻¹ := h1
      _ ≤ V ^ (-a₀) * c := mul_le_mul (h2.trans h3) h4 (by positivity) (by positivity)
      _ = c * V ^ (-a₀) := mul_comm _ _
  exact (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)).trans hr

omit [NeZero l] in
/-- On a mesh `N_g^{−(2A_F+36)}` with `v ≤ Δ` and `x² ≤ N_g`, both the time step `Δ` and the
step `√v x` in the potential are at most `N_g^{−(A_F+17)}`. -/
private theorem uniform_step_small {Ng AF Δ v x : ℝ} (hN : 1 ≤ Ng) (hAF : 0 ≤ AF)
    (hΔ : Δ ≤ Ng ^ (-(2 * AF + 36))) (hv0 : 0 ≤ v) (hv : v ≤ Δ) (hx0 : 0 ≤ x)
    (hxN : x ^ 2 ≤ Ng) : Δ ≤ Ng ^ (-(AF + 17)) ∧ Real.sqrt v * x ≤ Ng ^ (-(AF + 17)) := by
  have hNg0 : 0 < Ng := by linarith
  refine ⟨hΔ.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith)), ?_⟩
  have hε0 : 0 ≤ Ng ^ (-(AF + 17)) := Real.rpow_nonneg hNg0.le _
  refine (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) hx0) hε0 two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hv0]
  have h1 : v * x ^ 2 ≤ Ng ^ (-(2 * AF + 36)) * Ng :=
    mul_le_mul (hv.trans hΔ) hxN (sq_nonneg _) (Real.rpow_nonneg hNg0.le _)
  have h2 : Ng ^ (-(2 * AF + 36)) * Ng = Ng ^ (-(2 * AF + 35)) := by
    rw [show -(2 * AF + 35) = -(2 * AF + 36) + 1 by ring, Real.rpow_add hNg0, Real.rpow_one]
  have h3 : (Ng ^ (-(AF + 17))) ^ 2 = Ng ^ (-(2 * AF + 34)) := by
    rw [sq, ← Real.rpow_add hNg0]
    ring_nf
  rw [h3]
  exact (h1.trans h2.le).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))

/-- The mean value bound from a joint cap: inside the product ball,
`|F(Z′, s′) − F(Z, s)| ≤ K max(‖Z′ − Z‖, |s′ − s|)`. -/
private theorem uniform_step_lip {F : (Site l → ℝ) × ℝ → ℝ} {Z Z' : Site l → ℝ}
    {s s' ρ K ε : ℝ} (h : JointCap F Z s ρ K) (hε : ε ≤ ρ) (hZ : ‖Z' - Z‖ ≤ ε)
    (hs : |s' - s| ≤ ε) : |F (Z', s') - F (Z, s)| ≤ K * ε := by
  have hmem : ∀ p : (Site l → ℝ) × ℝ, p ∈ Metric.closedBall (Z, s) ρ →
      ‖p.1 - Z‖ ≤ ρ ∧ |p.2 - s| ≤ ρ := by
    intro p hp
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, Real.dist_eq] at hp
    exact hp
  have hdiff : ∀ p ∈ Metric.closedBall (Z, s) ρ, DifferentiableAt ℝ F p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hmem p hp
    have := (h p.1 p.2 h1 h2).1
    rw [Prod.mk.eta] at this
    exact this.differentiableAt (by norm_num)
  have hbd : ∀ p ∈ Metric.closedBall (Z, s) ρ, ‖fderiv ℝ F p‖ ≤ K := by
    intro p hp
    obtain ⟨h1, h2⟩ := hmem p hp
    have := (h p.1 p.2 h1 h2).2 1 (by simp)
    rw [Prod.mk.eta, norm_iteratedFDeriv_one] at this
    exact this
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hs.trans hε)
  have hx : (Z, s) ∈ Metric.closedBall (Z, s) ρ := Metric.mem_closedBall_self hρ0
  have hy : (Z', s') ∈ Metric.closedBall (Z, s) ρ := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, Real.dist_eq]
    exact ⟨hZ.trans hε, hs.trans hε⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hbd _ hx)
  have key := (convex_closedBall (Z, s) ρ).norm_image_sub_le_of_norm_fderiv_le hdiff hbd hx hy
  rw [Real.norm_eq_abs] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hK0)
  rw [Prod.mk_sub_mk, Prod.norm_mk, max_le_iff, Real.norm_eq_abs]
  exact ⟨hZ, hs⟩

omit [NeZero l] in
/-- The cap `CV^{a₂}` times `N_g^{−(A_F+17)}` is at most `N_g^{−17}` once `C ≤ N_g`,
`1 ≤ V ≤ N_g` and `a₂⁺ + 1 ≤ A_F`. -/
private theorem uniform_step_cap {Ng V C a₂ AF : ℝ} (hCN : C ≤ Ng) (hV1 : 1 ≤ V)
    (hVN : V ≤ Ng) (ha : max a₂ 0 + 1 ≤ AF) :
    C * V ^ a₂ * Ng ^ (-(AF + 17)) ≤ Ng ^ (-(17 : ℝ)) := by
  set A2 := max a₂ 0 with hA2def
  have hA2 : 0 ≤ A2 := le_max_right _ _
  have ha2 : a₂ ≤ A2 := le_max_left _ _
  have hNg1 : 1 ≤ Ng := hV1.trans hVN
  have hNg0 : 0 < Ng := by linarith
  have hV0 : 0 < V := by linarith
  have hε0 : 0 ≤ Ng ^ (-(AF + 17)) := Real.rpow_nonneg hNg0.le _
  have h17 : 0 ≤ Ng ^ (-(17 : ℝ)) := Real.rpow_nonneg hNg0.le _
  rcases le_or_gt C 0 with hC0 | hC0
  · have : C * V ^ a₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg hV0.le _)
    nlinarith
  · have hVa : V ^ a₂ ≤ Ng ^ A2 :=
      (Real.rpow_le_rpow_of_exponent_le hV1 ha2).trans (Real.rpow_le_rpow hV0.le hVN hA2)
    have hK : C * V ^ a₂ ≤ Ng ^ (A2 + 1) := by
      calc C * V ^ a₂ ≤ Ng * Ng ^ A2 := mul_le_mul hCN hVa (by positivity) hNg0.le
        _ = Ng ^ (A2 + 1) := by rw [Real.rpow_add hNg0, Real.rpow_one, mul_comm]
    have he : Ng ^ (A2 + 1) * Ng ^ (-(AF + 17)) ≤ Ng ^ (-(17 : ℝ)) := by
      rw [← Real.rpow_add hNg0]
      exact Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
    exact (mul_le_mul_of_nonneg_right hK hε0).trans he

/-- Between two nodes of a run the mass at a site changes by `e^{−(t−t′)}` times the square of
the ratio of `y`, since `h = γ²e^{−t}`. -/
private theorem uniform_step_massRatio {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (hγ : 0 < r.γ) (ω : GridSpace (Site l) n Ωs)
    (j j' : ℕ) (a : Site l) (hy : 0 < (r.dat ω j').y a) :
    (r.dat ω j).mass a / (r.dat ω j').mass a =
      Real.exp (-(r.t j - r.t j')) * ((r.dat ω j).y a / (r.dat ω j').y a) ^ 2 := by
  have e1 : (r.dat ω j).mass a =
      r.γ * Real.exp (-r.t j) / (1 / r.γ) * (r.dat ω j).y a ^ 2 := rfl
  have e2 : (r.dat ω j').mass a =
      r.γ * Real.exp (-r.t j') / (1 / r.γ) * (r.dat ω j').y a ^ 2 := rfl
  have e3 : Real.exp (-(r.t j - r.t j')) = Real.exp (-r.t j) / Real.exp (-r.t j') := by
    rw [← Real.exp_sub]
    ring_nf
  rw [e1, e2, e3]
  have := Real.exp_pos (-r.t j')
  field_simp

/-- One step of a run from a node in its guard (§6.1.3; the bound used at the stopping node of
the comparison along the legs): the node time moves by `Δ ∈ [0, N_g^{−17}]`, `log Im ν` by at most
`N_g^{−17}` at every site, and `|log(c_{j+1}(a)/c_j(a)) + Δ| ≤ 2N_g^{−17}`, on a mesh
`N_g^{−(2A_F+36)}` (the joint caps of `log Im ν` and the continuation of the root on the product
ball); both states lie in the root domain. -/
theorem uniform_oneStep (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng N0' D : ℝ)
      (ω : GridSpace (Site l) n Ωs) (j : ℕ),
      N0 ≤ Ng → GridSizes l r.γ r.g Ng r.x N0' AF D → |r.E| ≤ 4 → r.gp.q = q →
      BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2) → gridTime r.g n ≤ pVol l →
      (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
      0 ≤ r.t (j + 1) - r.t j ∧ r.t (j + 1) - r.t j ≤ Ng ^ (-(17 : ℝ)) ∧
      (∀ a, |Real.log ((r.dat ω (j + 1)).y a) - Real.log ((r.dat ω j).y a)| ≤
        Ng ^ (-(17 : ℝ))) ∧
      (∀ a, |Real.log ((r.dat ω (j + 1)).mass a / (r.dat ω j).mass a) + (r.t (j + 1) - r.t j)| ≤
        2 * Ng ^ (-(17 : ℝ))) ∧
      ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ ∧
      ((r.st ω (j + 1)).2, r.t (j + 1)) ∈ rootDomain' (r.H0 ω) r.E r.γ := by
  obtain ⟨c₁, hc₁, a₀₁, a₂₁, C₁, hDS⟩ := derivCaps_state' q hq aH
  obtain ⟨c₂, hc₂, a₀₂, hRC⟩ := rootField_continuation' q hq.2 aH
  refine ⟨max a₀₁ 0 + max a₀₂ 0 + max a₂₁ 0 + 1, fun AF hAF => ?_⟩
  have hA1 : 0 ≤ max a₀₁ 0 := le_max_right _ _
  have hA2 : 0 ≤ max a₀₂ 0 := le_max_right _ _
  have hA3 : 0 ≤ max a₂₁ 0 := le_max_right _ _
  have hAF0 : 0 ≤ AF := by linarith
  refine ⟨max 1 (max (1 / c₁) (max (1 / c₂) C₁)), ?_⟩
  intro l _ n Ωs _ r Ng N0' D ω j hN hsz hE hq' hB hT hZ
  obtain ⟨hγ, hγ1, hγV, -, hlN, hmesh, hx1, -, hxN⟩ := hsz
  have hc₁N : 1 / c₁ ≤ Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hc₂N : 1 / c₂ ≤ Ng :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hCN : C₁ ≤ Ng :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hNg1 : 1 ≤ Ng := hV1.trans hlN
  have hNg0 : 0 < Ng := by linarith
  have hΔ0 : 0 ≤ r.t (j + 1) - r.t j :=
    sub_nonneg.2 (chain_time_mono r.g (Nat.le_succ (r.k₀ + j)))
  have hΔ : r.t (j + 1) - r.t j ≤ Ng ^ (-(2 * AF + 36)) :=
    (Spatial.empiricalStep_step_le_mesh r.g (r.k₀ + j)).trans hmesh
  obtain ⟨hv0, hv⟩ := Spatial.empiricalStep_stepVar_le r.g hγ.le (r.k₀ + j)
  have hvΔ : r.g.stepVarN r.γ (r.k₀ + j) ≤ r.t (j + 1) - r.t j :=
    hv.trans (mul_le_of_le_one_left hΔ0 hγ1)
  obtain ⟨hΔε, hvε⟩ := uniform_step_small hNg1 hAF0 hΔ hv0 hvΔ (by linarith) hxN
  have hZε : ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ ≤ Ng ^ (-(AF + 17)) :=
    (frozenSeq_step_le r.g r.γ (r.guard ω) (by linarith) r.k₀ r.z₀ ω j).trans hvε
  have hsε : |r.t (j + 1) - r.t j| ≤ Ng ^ (-(AF + 17)) := by
    rw [abs_of_nonneg hΔ0]
    exact hΔε
  have h17 : Ng ^ (-(AF + 17)) ≤ Ng ^ (-(17 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
  obtain ⟨hdom, hRG, hcap⟩ := hZ
  have hs0 : 0 ≤ r.t j := chain_time_nonneg _ _
  have hsV : r.t j ≤ 1 + Real.log ((l : ℝ) ^ 2) := (i9_time_le_end r.g _).trans hT
  have hcp : CappedPt (r.H0 ω) r.E r.γ q ((l : ℝ) ^ 2) (r.st ω j).2 (r.t j) := by
    rw [← hq']
    exact ⟨hdom, hRG.1, hcap⟩
  have hpos : IsPositiveRoot (respHam' (r.H0 ω) (r.st ω j).2) r.E (remVar r.γ (r.t j))
      (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) := by
    have e : rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) = hdom.choose := by
      unfold rootField'
      exact dite_eq_left_of_eq_true (eq_true hdom)
    rw [e]
    exact hdom.choose_spec.choose_spec.1
  have hgr : IsGappedRoot (respHam' (r.H0 ω) (r.st ω j).2) r.E (remVar r.γ (r.t j)) q
      (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) := ⟨hpos, hq.1, hq.2, hcp.2.1⟩
  have hr₂ := uniform_step_radius hc₂ hc₂N hV1 hlN (a₀ := a₀₂) (AF := AF) (by linarith)
  have hr₁ := uniform_step_radius hc₁ hc₁N hV1 hlN (a₀ := a₀₁) (AF := AF) (by linarith)
  have hrd := (hRC l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) (r.st ω j).2 _ hB hE hγ hγ1 hV1 hγV
    le_rfl hs0 hsV hgr (fun a => hcap a) (r.st ω (j + 1)).2 (r.t (j + 1)) (hZε.trans hr₂)
    (hsε.trans hr₂)).1
  have hlogy : ∀ a, |Real.log ((r.dat ω (j + 1)).y a) - Real.log ((r.dat ω j).y a)| ≤
      Ng ^ (-(17 : ℝ)) := by
    intro a
    have hJ := (hDS l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) (r.st ω j).2 hB hE hγ hγ1 hV1 hγV
      le_rfl hs0 hsV hcp a a).1
    have hlip := uniform_step_lip hJ hr₁ hZε hsε
    have hK := uniform_step_cap (a₂ := a₂₁) (AF := AF) hCN hV1 hlN (by linarith)
    exact hlip.trans hK
  refine ⟨hΔ0, hΔε.trans h17, hlogy, fun a => ?_, hdom, hrd⟩
  have hy0 : 0 < (r.dat ω j).y a := i9_y_pos hB.1 hγ hdom a
  have hy1 : 0 < (r.dat ω (j + 1)).y a := i9_y_pos hB.1 hγ hrd a
  have h := hlogy a
  rw [uniform_step_massRatio r hγ ω (j + 1) j a hy0,
    Real.log_mul (Real.exp_pos _).ne' (pow_pos (div_pos hy1 hy0) 2).ne', Real.log_exp,
    Real.log_pow, Real.log_div hy1.ne' hy0.ne']
  push_cast
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The leg in force at a node `k ≥ ret 0` starts at or before `k`. -/
private theorem uniform_ret_legIdx {n : ℕ} {Ωs : Fin (n + 1) → Type} (R : LegRun l n Ωs)
    (hret : StrictMono R.ret) {k : ℕ} (h0 : R.ret 0 ≤ k) : R.ret (R.legIdx k) ≤ k := by
  refine (hret.monotone (min_le_left (returns_idx R.ret k) R.J)).trans ?_
  rcases Nat.eq_zero_or_pos (returns_idx R.ret k) with hz | hpos
  · rw [hz]
    exact h0
  · obtain ⟨i, hi⟩ : ∃ i, returns_idx R.ret k = i + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hnot : i ∉ {i | k < R.ret (i + 1)} :=
      Nat.notMem_of_lt_sInf (by unfold returns_idx at hi; omega)
    rw [hi]
    simpa only [Set.mem_ofPred_eq, not_lt] using hnot

/-- One step of the track of the legs at a node where the leg in force is active (§6.1.3, (6.1)
across returns): with `Δ = s_{j+1} − s_j ∈ [0, N_g^{−17}]`, the incoming trace at `j + 1` and the
data on the step at `j` (both of the leg in force at `j`) satisfy
`|log(c⁻_{j+1}(a)/c_j(a)) + Δ| ≤ 2N_g^{−17}` at every site, and both node data are Markov. -/
theorem uniform_oneStep_leg (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (R : LegRun l n Ωs)
      (gp : GuardPar) (Ng D : ℝ) (Gr : ℕ → Spatial.CellGrid l) (ω : GridSpace (Site l) n Ωs)
      (j : ℕ),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) → gp.q = q → R.ActAt ω j →
      0 ≤ (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ∧
      (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ≤ Ng ^ (-(17 : ℝ)) ∧
      (∀ a, |Real.log (((R.legTrack Gr ω).pre (j + 1)).c a / ((R.legTrack Gr ω).dat j).c a) +
        ((R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j)| ≤ 2 * Ng ^ (-(17 : ℝ))) ∧
      ((R.legTrack Gr ω).dat j).IsMarkov ∧ ((R.legTrack Gr ω).pre (j + 1)).IsMarkov := by
  obtain ⟨AF0, h⟩ := uniform_oneStep q hq aH
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, hN⟩ := h AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ R gp Ng D Gr ω j hR hH hgq hact
  set i := R.legIdx (R.ret 0 + j) with hi
  set m := R.ret 0 + j - R.ret i with hm
  have hle : R.ret i ≤ R.ret 0 + j := uniform_ret_legIdx R hR.1 (Nat.le_add_right _ _)
  obtain ⟨hgpi, -, -, hBM, hsz, hE, hT⟩ := hH i
  obtain ⟨hE0, hγ0, hgp0, hg0, hx0⟩ := hR.2.2.1 i
  have hk := hR.2.1 i
  have hguard : (R.leg i).guard ω = Spatial.runFam (l := l) (R.leg 0).E (R.leg 0).γ
      (R.leg 0).gp.q (R.leg 0).gp.J (R.leg 0).gp.Ac (R.leg 0).gp.KV (R.leg 0).gp.K40
      (R.leg 0).g ((R.leg i).H0 ω) := by
    unfold Run.guard Spatial.runFam
    rw [hE0, hγ0, hgp0, hg0]
  have hst : (R.leg i).st ω m = frozenSeq (R.leg 0).g (R.leg 0).γ
      (Spatial.runFam (l := l) (R.leg 0).E (R.leg 0).γ (R.leg 0).gp.q (R.leg 0).gp.J
        (R.leg 0).gp.Ac (R.leg 0).gp.KV (R.leg 0).gp.K40 (R.leg 0).g ((R.leg i).H0 ω))
      (R.leg 0).x (R.ret i) (R.leg i).z₀ ω m := by
    unfold Run.st
    rw [hguard, hg0, hγ0, hx0, hk]
  have hZ : ((R.leg i).st ω m).2 ∈ (R.leg i).guard ω ((R.leg i).k₀ + m) := by
    rw [hst, hguard, hk]
    exact hact.2
  have hq' : (R.leg i).gp.q = q := by rw [hgpi]; exact hgq
  obtain ⟨h1, h2, -, h4, hd0, hd1⟩ := hN l n Ωs (R.leg i) Ng N0 D ω m hsz.2.2.2.1 hsz hE hq'
    (hBM ω) hT hZ
  have hRS : RealSym ((R.leg i).H0 ω) := (hH i).2.1.2 ω
  have hγi : 0 < (R.leg i).γ := hsz.1
  have hs0 : (R.legTrack Gr ω).s j = (R.leg i).t m := by
    change gridTime (R.leg 0).g (R.ret 0 + j) = gridTime (R.leg i).g ((R.leg i).k₀ + m)
    rw [hg0, hk]
    congr 1
    omega
  have hs1 : (R.legTrack Gr ω).s (j + 1) = (R.leg i).t (m + 1) := by
    change gridTime (R.leg 0).g (R.ret 0 + (j + 1)) = gridTime (R.leg i).g ((R.leg i).k₀ + (m + 1))
    rw [hg0, hk]
    congr 1
    omega
  have hpre : ∀ a, ((R.legTrack Gr ω).pre (j + 1)).c a = ((R.leg i).dat ω (m + 1)).mass a := by
    intro a
    change (R.datAt ω (R.legIdx (R.ret 0 + (j + 1) - 1)) (R.ret 0 + (j + 1))).mass a = _
    rw [show R.ret 0 + (j + 1) - 1 = R.ret 0 + j by omega]
    change ((R.leg i).dat ω (R.ret 0 + (j + 1) - R.ret i)).mass a = _
    rw [show R.ret 0 + (j + 1) - R.ret i = m + 1 by omega]
  have hdat : ∀ a, ((R.legTrack Gr ω).dat j).c a = ((R.leg i).dat ω m).mass a := fun a => rfl
  have hpre' : (R.legTrack Gr ω).pre (j + 1) =
      Spatial.SpatialData.ofResp ((R.leg i).dat ω (m + 1)) := by
    change Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + (j + 1) - 1))
      (R.ret 0 + (j + 1))) = _
    rw [show R.ret 0 + (j + 1) - 1 = R.ret 0 + j by omega]
    change Spatial.SpatialData.ofResp ((R.leg i).dat ω (R.ret 0 + (j + 1) - R.ret i)) = _
    rw [show R.ret 0 + (j + 1) - R.ret i = m + 1 by omega]
  refine ⟨by rw [hs0, hs1]; exact h1, by rw [hs0, hs1]; exact h2, fun a => ?_,
    (uniform_state_markov hRS hγi hd0).1, ?_⟩
  · rw [hs0, hs1, hpre, hdat]
    exact h4 a
  · rw [hpre']
    exact (uniform_state_markov hRS hγi hd1).1

end OneStep


/-! ### The band stop and the fed index

The stopping index fed to the comparison along the legs (§18.2 [re:uniform], §10.3.2
[sc-B22-2]): `τ° = min(τ♭, σ_G, σ_B, min(ret J, n) − ret 0)`, with `σ_G` the incoming trace of the
first forbidden return and `σ_B` the first node at which the cell masses (through (9.2) with cutoff
`ρ₁`) or (6.1) leave the half-width band, read at the node itself. -/

section Band

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The half-width band at the track node `j` (§18.2, (18.4) [re:masses], (6.1)): (9.2) with
cutoff `ρ₁` and error `1/4` for the step data and the incoming trace at `ret 0 + j`, and (6.1) with
tolerance `η` between the incoming trace at `j` and the step data at every earlier node `v` with
no return strictly between. -/
def uniform_band (R : LegRun l n Ωs) (m : ℂ) (ρ₁ η : ℝ) (j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  EmpErr (R.datAt ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j)) m ρ₁ (1 / 4) ∧
  EmpErr (R.datAt ω (R.legIdx (R.ret 0 + j - 1)) (R.ret 0 + j)) m ρ₁ (1 / 4) ∧
  ∀ v < j, (∀ i < R.J, ¬ (v < R.ret (i + 1) - R.ret 0 ∧ R.ret (i + 1) - R.ret 0 < j)) → ∀ a,
    |Real.log ((R.datAt ω (R.legIdx (R.ret 0 + j - 1)) (R.ret 0 + j)).mass a /
        (R.datAt ω (R.legIdx (R.ret 0 + v)) (R.ret 0 + v)).mass a) +
      (gridTime (R.leg 0).g (R.ret 0 + j) - gridTime (R.leg 0).g (R.ret 0 + v))| ≤
      η * (1 + (gridTime (R.leg 0).g (R.ret 0 + j) - gridTime (R.leg 0).g (R.ret 0 + v)))

/-- The band stop `σ_B`: the first track node at which the half-width band fails, capped at
`min(ret J, n) − ret 0`. -/
def uniform_sigmaB (R : LegRun l n Ωs) (m : ℂ) (ρ₁ η : ℝ) (ω : GridSpace (Site l) n Ωs) : ℕ :=
  firstBad (fun j ω => ¬ uniform_band R m ρ₁ η j ω) (min (R.ret R.J) n - R.ret 0) ω

/-- The stop `σ_G` at the incoming trace of the first forbidden return `1 ≤ i ≤ J` (`ω ∈ Bd i`),
`min(ret(J+1), n) − ret 0` if there is none. -/
def uniform_sigmaG (R : LegRun l n Ωs) (Bd : ℕ → Set (GridSpace (Site l) n Ωs)) :
    GridSpace (Site l) n Ωs → ℕ :=
  (leg_tauCirc_sigma R Bd).choose

/-- The fed index `τ° = min(τ♭, min(σ_G, min(σ_B, min(ret J, n) − ret 0)))` (§18.2
[re:uniform]). -/
def uniform_tauCirc (R : LegRun l n Ωs) (Bd : ℕ → Set (GridSpace (Site l) n Ωs)) (m : ℂ)
    (ρ₁ η : ℝ) (ω : GridSpace (Site l) n Ωs) : ℕ :=
  min (uniform_tauFlat R ω) (min (uniform_sigmaG R Bd ω)
    (min (uniform_sigmaB R m ρ₁ η ω) (min (R.ret R.J) n - R.ret 0)))

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The leg in force at the node before `ret 0 + j` starts at or before `ret 0 + j`. -/
private theorem uniform_ret_legIdx_pred (R : LegRun l n Ωs) (hret : StrictMono R.ret) (j : ℕ) :
    R.ret (R.legIdx (R.ret 0 + j - 1)) ≤ R.ret 0 + j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h1 : returns_idx R.ret (R.ret 0 + 0 - 1) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le (show R.ret 0 + 0 - 1 < R.ret (0 + 1) by
        have := hret (Nat.zero_lt_one); rw [zero_add]; omega))
    have h2 : R.legIdx (R.ret 0 + 0 - 1) = 0 := by
      unfold LegRun.legIdx
      rw [h1]
      exact Nat.zero_min _
    rw [h2]
    omega
  · have := uniform_ret_legIdx R hret (show R.ret 0 ≤ R.ret 0 + j - 1 by omega)
    omega

/-- The field of the state of leg `i` at a node `k ≥ ret i` is measurable for the past at `k`. -/
theorem uniform_datAt_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) {i k : ℕ}
    (hik : R.ret i ≤ k) : Measurable[gridPast k] fun ω => (R.datAt ω i k).ν := by
  have h := uniform_datν_meas (R.leg i) gp aH Ng N0 AF D (hH i) (k - R.ret i)
  rw [hR.2.1 i, Nat.add_sub_cancel' hik] at h
  exact h

/-- The band at the track node `j` is an event of the past at `ret 0 + j`. -/
theorem uniform_band_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (m : ℂ) (ρ₁ η : ℝ)
    (j : ℕ) : MeasurableSet[gridPast (R.ret 0 + j)] {ω | uniform_band R m ρ₁ η j ω} := by
  classical
  have hret : StrictMono R.ret := hR.1
  have hk1 := uniform_ret_legIdx R hret (Nat.le_add_right (R.ret 0) j)
  have hk2 := uniform_ret_legIdx_pred R hret j
  have hν1 := uniform_datAt_meas R hR gp aH Ng N0 AF D hH hk1
  have hν2 := uniform_datAt_meas R hR gp aH Ng N0 AF D hH hk2
  set i1 := R.legIdx (R.ret 0 + j)
  set i2 := R.legIdx (R.ret 0 + j - 1)
  have hE1 := @uniform_empErr_meas l _ _ (gridPast (R.ret 0 + j)) (1 / (R.leg i1).γ)
    (remVar (R.leg i1).γ ((R.leg i1).t (R.ret 0 + j - R.ret i1)))
    (fun ω => (R.datAt ω i1 (R.ret 0 + j)).G) (fun ω => (R.datAt ω i1 (R.ret 0 + j)).ν) hν1
    m ρ₁ (1 / 4)
  have hE2 := @uniform_empErr_meas l _ _ (gridPast (R.ret 0 + j)) (1 / (R.leg i2).γ)
    (remVar (R.leg i2).γ ((R.leg i2).t (R.ret 0 + j - R.ret i2)))
    (fun ω => (R.datAt ω i2 (R.ret 0 + j)).G) (fun ω => (R.datAt ω i2 (R.ret 0 + j)).ν) hν2
    m ρ₁ (1 / 4)
  have hm2 := @uniform_mass_meas l _ _ (gridPast (R.ret 0 + j)) (1 / (R.leg i2).γ)
    (remVar (R.leg i2).γ ((R.leg i2).t (R.ret 0 + j - R.ret i2)))
    (fun ω => (R.datAt ω i2 (R.ret 0 + j)).G) (fun ω => (R.datAt ω i2 (R.ret 0 + j)).ν) hν2
  have hdrift : MeasurableSet[gridPast (R.ret 0 + j)] {ω | ∀ v < j,
      (∀ i < R.J, ¬ (v < R.ret (i + 1) - R.ret 0 ∧ R.ret (i + 1) - R.ret 0 < j)) → ∀ a,
      |Real.log ((R.datAt ω (R.legIdx (R.ret 0 + j - 1)) (R.ret 0 + j)).mass a /
          (R.datAt ω (R.legIdx (R.ret 0 + v)) (R.ret 0 + v)).mass a) +
        (gridTime (R.leg 0).g (R.ret 0 + j) - gridTime (R.leg 0).g (R.ret 0 + v))| ≤
        η * (1 + (gridTime (R.leg 0).g (R.ret 0 + j) - gridTime (R.leg 0).g (R.ret 0 + v)))} := by
    have e : {ω | ∀ v < j,
        (∀ i < R.J, ¬ (v < R.ret (i + 1) - R.ret 0 ∧ R.ret (i + 1) - R.ret 0 < j)) → ∀ a,
        |Real.log ((R.datAt ω (R.legIdx (R.ret 0 + j - 1)) (R.ret 0 + j)).mass a /
            (R.datAt ω (R.legIdx (R.ret 0 + v)) (R.ret 0 + v)).mass a) +
          (gridTime (R.leg 0).g (R.ret 0 + j) - gridTime (R.leg 0).g (R.ret 0 + v))| ≤
          η * (1 + (gridTime (R.leg 0).g (R.ret 0 + j) - gridTime (R.leg 0).g (R.ret 0 + v)))} =
        ⋂ v ∈ Finset.range j, ⋂ a : Site l, {ω |
          (∀ i < R.J, ¬ (v < R.ret (i + 1) - R.ret 0 ∧ R.ret (i + 1) - R.ret 0 < j)) →
          |Real.log ((R.datAt ω (R.legIdx (R.ret 0 + j - 1)) (R.ret 0 + j)).mass a /
              (R.datAt ω (R.legIdx (R.ret 0 + v)) (R.ret 0 + v)).mass a) +
            (gridTime (R.leg 0).g (R.ret 0 + j) - gridTime (R.leg 0).g (R.ret 0 + v))| ≤
            η * (1 + (gridTime (R.leg 0).g (R.ret 0 + j) -
              gridTime (R.leg 0).g (R.ret 0 + v)))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
      exact ⟨fun h v hv a hc => h v hv hc a, fun h v hv hc a => h v hv a hc⟩
    rw [e]
    refine Finset.measurableSet_biInter _ fun v hv => MeasurableSet.iInter fun a => ?_
    have hvj : v < j := Finset.mem_range.1 hv
    by_cases hc : ∀ i < R.J, ¬ (v < R.ret (i + 1) - R.ret 0 ∧ R.ret (i + 1) - R.ret 0 < j)
    · have e3 : {ω : GridSpace (Site l) n Ωs |
          (∀ i < R.J, ¬ (v < R.ret (i + 1) - R.ret 0 ∧ R.ret (i + 1) - R.ret 0 < j)) →
          |Real.log ((R.datAt ω (R.legIdx (R.ret 0 + j - 1)) (R.ret 0 + j)).mass a /
              (R.datAt ω (R.legIdx (R.ret 0 + v)) (R.ret 0 + v)).mass a) +
            (gridTime (R.leg 0).g (R.ret 0 + j) - gridTime (R.leg 0).g (R.ret 0 + v))| ≤
            η * (1 + (gridTime (R.leg 0).g (R.ret 0 + j) -
              gridTime (R.leg 0).g (R.ret 0 + v)))} = {ω |
          |Real.log ((R.datAt ω (R.legIdx (R.ret 0 + j - 1)) (R.ret 0 + j)).mass a /
              (R.datAt ω (R.legIdx (R.ret 0 + v)) (R.ret 0 + v)).mass a) +
            (gridTime (R.leg 0).g (R.ret 0 + j) - gridTime (R.leg 0).g (R.ret 0 + v))| ≤
            η * (1 + (gridTime (R.leg 0).g (R.ret 0 + j) -
              gridTime (R.leg 0).g (R.ret 0 + v)))} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun h => h hc, fun h _ => h⟩
      rw [e3]
      have hkv := uniform_ret_legIdx R hret (Nat.le_add_right (R.ret 0) v)
      have hνv := uniform_datAt_meas R hR gp aH Ng N0 AF D hH hkv
      set iv := R.legIdx (R.ret 0 + v)
      have hmv := @uniform_mass_meas l _ _ (gridPast (R.ret 0 + v)) (1 / (R.leg iv).γ)
        (remVar (R.leg iv).γ ((R.leg iv).t (R.ret 0 + v - R.ret iv)))
        (fun ω => (R.datAt ω iv (R.ret 0 + v)).G) (fun ω => (R.datAt ω iv (R.ret 0 + v)).ν) hνv
      have hmv' : Measurable[gridPast (R.ret 0 + j)] fun ω => (R.datAt ω iv (R.ret 0 + v)).mass a :=
        (measurable_pi_apply a).comp (hmv.mono (gridPast_mono (by omega)) le_rfl)
      have hm2' : Measurable[gridPast (R.ret 0 + j)] fun ω =>
          (R.datAt ω i2 (R.ret 0 + j)).mass a := (measurable_pi_apply a).comp hm2
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (R.ret 0 + j)
      exact measurableSet_le ((((hm2'.div hmv').log).add measurable_const).norm) measurable_const
    · simp only [hc, IsEmpty.forall_iff, Set.ofPred_true]
      exact @MeasurableSet.univ _ (gridPast (R.ret 0 + j))
  exact hE1.inter (hE2.inter hdrift)

/-- The fed index `τ°` (§18.2 [re:uniform]): `{τ° ≤ j}` is known at `ret 0 + j`,
`ret 0 + τ° ≤ n`, `ret 0 + τ° ≤ ret(J+1)`, `τ° ≤ min(ret J, n) − ret 0`, the leg in force is active
at `ret 0 + j` and the band holds at `j` for `j < τ°`, and no return `i ≥ 1` with
`ret i − ret 0 < τ°` is forbidden. -/
theorem uniform_tauCirc_feeds (R : LegRun l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (hR : R.OK) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (h0n : R.ret 0 ≤ n)
    (Bd : ℕ → Set (GridSpace (Site l) n Ωs))
    (hBd : ∀ i, 1 ≤ i → MeasurableSet[gridPast (R.ret i)] (Bd i)) (m : ℂ) (ρ₁ η : ℝ) :
    (∀ j, MeasurableSet[gridPast (R.ret 0 + j)] {ω | uniform_tauCirc R Bd m ρ₁ η ω ≤ j}) ∧
      (∀ ω, R.ret 0 + uniform_tauCirc R Bd m ρ₁ η ω ≤ n) ∧
      (∀ ω, R.ret 0 + uniform_tauCirc R Bd m ρ₁ η ω ≤ R.ret (R.J + 1)) ∧
      (∀ ω, uniform_tauCirc R Bd m ρ₁ η ω ≤ min (R.ret R.J) n - R.ret 0) ∧
      (∀ ω j, j < uniform_tauCirc R Bd m ρ₁ η ω → R.ActAt ω j) ∧
      (∀ ω j, j < uniform_tauCirc R Bd m ρ₁ η ω → uniform_band R m ρ₁ η j ω) ∧
      ∀ ω i, 1 ≤ i → R.ret i - R.ret 0 < uniform_tauCirc R Bd m ρ₁ η ω → ω ∉ Bd i := by
  have hret : StrictMono R.ret := hR.1
  obtain ⟨hσ0, hσ1⟩ := (leg_tauCirc_sigma R Bd).choose_spec
  set τc : GridSpace (Site l) n Ωs → ℕ := fun ω =>
    min (uniform_tauFlat R ω) (uniform_sigmaG R Bd ω) with hτc
  obtain ⟨hm, hn, hJ, hact, hfree⟩ := leg_tauCirc_feeds R gp aH Ng N0 AF D hR hH h0n
    (fun ω => firstBad (fun j ω => ¬ R.ActAt ω j) (min (R.ret (R.J + 1)) n - R.ret 0) ω)
    R.uStop (uniform_tauFlat R) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) Bd hBd
    (uniform_sigmaG R Bd) τc hσ0 hσ1 (fun _ => rfl)
  have e : ∀ ω, uniform_tauCirc R Bd m ρ₁ η ω =
      min (τc ω) (min (uniform_sigmaB R m ρ₁ η ω) (min (R.ret R.J) n - R.ret 0)) := by
    intro ω
    simp only [uniform_tauCirc, hτc, min_assoc]
  have hle : ∀ ω, uniform_tauCirc R Bd m ρ₁ η ω ≤ τc ω := fun ω => by
    rw [e]
    exact min_le_left _ _
  have hσB : ∀ j, MeasurableSet[gridPast (R.ret 0 + j)] {ω | uniform_sigmaB R m ρ₁ η ω ≤ j} :=
    fun j => firstBad_measurable gridPast gridPast_mono _ _ (R.ret 0)
      (fun j' => (uniform_band_meas R hR gp aH Ng N0 AF D hH m ρ₁ η j').compl) j
  refine ⟨fun j => ?_, fun ω => (Nat.add_le_add_left (hle ω) _).trans (hn ω),
    fun ω => (Nat.add_le_add_left (hle ω) _).trans (hJ ω), fun ω => ?_,
    fun ω j hj => hact ω j (lt_of_lt_of_le hj (hle ω)), fun ω j hj => ?_,
    fun ω i hi hlt => hfree ω i hi (lt_of_lt_of_le hlt (hle ω))⟩
  · have e2 : {ω | uniform_tauCirc R Bd m ρ₁ η ω ≤ j} = {ω | τc ω ≤ j} ∪
        ({ω | uniform_sigmaB R m ρ₁ η ω ≤ j} ∪ {ω | min (R.ret R.J) n - R.ret 0 ≤ j}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, e, min_le_iff]
    rw [e2]
    exact (hm j).union ((hσB j).union (MeasurableSet.const _))
  · rw [e]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · have h1 : j < uniform_sigmaB R m ρ₁ η ω := by
      have := e ω
      have h2 : uniform_tauCirc R Bd m ρ₁ η ω ≤ uniform_sigmaB R m ρ₁ η ω := by
        rw [this]
        exact (min_le_right _ _).trans (min_le_left _ _)
      omega
    have hnot : ¬ uniform_sigmaB R m ρ₁ η ω ≤ j := by omega
    unfold uniform_sigmaB at hnot
    rw [firstBad_le_iff] at hnot
    push Not at hnot
    exact hnot.2 j le_rfl hnot.1.le

end Band

/-! ### The basic data of the stopped track

The premises of the comparison stopped at the incoming trace of the fed index, on every history of
the warm entrance (§6.1.3, §18.2 [re:uniform], (18.4) [re:masses]): Markov data, the cell masses
from the band (9.2) with cutoff `ρ₁` and `Im m ≥ 1`, the window up to the last return, the entrance
forms and moments, (6.1), and the returns (6.2). -/

section Stopped

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Before the first return the leg in force is leg `0`. -/
private theorem uniform_legIdx_zero (R : LegRun l n Ωs) {k : ℕ} (hk : k < R.ret 1) :
    R.legIdx k = 0 := by
  unfold LegRun.legIdx
  have : returns_idx R.ret k = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le (show k < R.ret (0 + 1) by rwa [zero_add]))
  rw [this]
  exact Nat.zero_min _

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Node `0` of the track of the legs carries the entrance state, as step data and incoming
trace. -/
theorem uniform_track_zero (R : LegRun l n Ωs) (hret : StrictMono R.ret)
    (Gr : ℕ → Spatial.CellGrid l) (ω : GridSpace (Site l) n Ωs) :
    (R.legTrack Gr ω).dat 0 = Spatial.SpatialData.ofResp (R.datAt ω 0 (R.ret 0)) ∧
      (R.legTrack Gr ω).pre 0 = Spatial.SpatialData.ofResp (R.datAt ω 0 (R.ret 0)) := by
  have h01 : R.ret 0 < R.ret 1 := hret Nat.zero_lt_one
  constructor
  · change Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + 0)) (R.ret 0 + 0)) = _
    rw [uniform_legIdx_zero R (by omega)]
    rfl
  · change Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + 0 - 1)) (R.ret 0 + 0)) = _
    rw [uniform_legIdx_zero R (by omega)]
    rfl

/-- Pointwise comparison of masses passes to the cell masses. -/
private theorem uniform_cellMass_le_of (G : Spatial.CellGrid l) {c c' : Site l → ℝ} {t : ℝ}
    (h : ∀ a, c' a ≤ t * c a) (I : Fin G.k₁ × Fin G.k₂) :
    G.cellMass c' I ≤ t * G.cellMass c I := by
  unfold Spatial.CellGrid.cellMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs
  · exact h a
  · simp

omit [NeZero l] in
/-- A grid comparable at `ℓ'` with `ℓ ≤ ℓ' ≤ 2ℓ` is comparable at `ℓ` with `κ₊` doubled. -/
private theorem uniform_comp_scale (G : Spatial.CellGrid l) {κm κp ℓ ℓ' : ℝ} (hκm : 0 ≤ κm)
    (hκp : 0 ≤ κp) (h1 : ℓ ≤ ℓ') (h2 : ℓ' ≤ 2 * ℓ) (h : G.Comparable κm κp ℓ') :
    G.Comparable κm (2 * κp) ℓ := by
  have key : ∀ {k : ℕ} (cz : ZMod l → Fin k), Spatial.ArcComparable cz κm κp ℓ' →
      Spatial.ArcComparable cz κm (2 * κp) ℓ := by
    intro k cz hc i
    obtain ⟨a, len, h0, hl, hiff, hor, hle⟩ := hc i
    refine ⟨a, len, h0, hl, hiff, hor.imp_left fun h' => ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left h1 hκm).trans h'
    · calc (len : ℝ) ≤ κp * ℓ' := hle
        _ ≤ κp * (2 * ℓ) := mul_le_mul_of_nonneg_left h2 hκp
        _ = 2 * κp * ℓ := by ring
  exact ⟨key _ h.1, key _ h.2⟩

/-- The scale of the state of leg `i` at a node `k ≤ ret J` of the window: `ℓ = 𝔪e^{s/2}` with
`1 ≤ ρ₁ℓ`, `ℓ ≤ L` and `h > 0`. -/
private theorem uniform_node_scale (R : LegRun l n Ωs) (hR : R.OK) (hγ : 0 < (R.leg 0).γ)
    {i k : ℕ} (hik : R.ret i ≤ k) (hkJ : k ≤ R.ret R.J) (ω : GridSpace (Site l) n Ωs)
    (ρ₁ : ℝ) (hρ : 0 < ρ₁) (hγ1 : 1 ≤ ρ₁ * (1 / (R.leg 0).γ))
    (hlog : Real.log (1 / (R.leg 0).γ) ≤ gridTime (R.leg 0).g (R.ret R.J))
    (hTJ : gridTime (R.leg 0).g (R.ret R.J) ≤ pVol l / 100) (hl2 : 2 ≤ (l : ℝ)) :
    ellOf (R.datAt ω i k) = Spatial.ellAt (1 / (R.leg 0).γ) (gridTime (R.leg 0).g k) ∧
      1 ≤ ρ₁ * ellOf (R.datAt ω i k) ∧ ellOf (R.datAt ω i k) ≤ l ∧ 0 < (R.datAt ω i k).h := by
  have he := uniform_ellOf_datAt R hR hγ hik ω
  have hs0 := chain_time_nonneg (R.leg 0).g k
  have hm0 : 0 < 1 / (R.leg 0).γ := by positivity
  have hge : 1 / (R.leg 0).γ ≤ Spatial.ellAt (1 / (R.leg 0).γ) (gridTime (R.leg 0).g k) := by
    unfold Spatial.ellAt
    exact le_mul_of_one_le_right hm0.le (Real.one_le_exp (by linarith))
  have hpos : 0 < ellOf (R.datAt ω i k) := by rw [he]; linarith
  refine ⟨he, ?_, ?_, uniform_h_pos _ hpos⟩
  · rw [he]
    exact hγ1.trans (mul_le_mul_of_nonneg_left hge hρ.le)
  · rw [he]
    exact uniform_window l _ _ _ hm0 hlog hTJ hl2 (chain_time_mono _ hkJ)

/-- The cell masses of a state in the band, `Im m ≥ y_m ≥ 1`: `[(9/16)ρ₁², (C_m + 1)²(κ + 1)²]`
on every grid comparable at its scale with `(κ₋, κ)`. -/
private theorem uniform_mass_band (d : RespData l) (m : ℂ) (ρ₁ Cm ym κm κ : ℝ)
    (hh : 0 < d.h) (hρ : 0 < ρ₁) (hρκ : ρ₁ ≤ κm) (hκ : κm ≤ κ) (hρ1 : ρ₁ ≤ 1)
    (hℓ1 : 1 ≤ ρ₁ * ellOf d) (hℓl : ellOf d ≤ l) (hE : EmpErr d m ρ₁ (1 / 4)) (hym : ym ≤ m.im)
    (hym1 : 1 ≤ ym) (hCm : ‖m‖ ≤ Cm) (G : Spatial.CellGrid l)
    (hG : G.Comparable κm κ (ellOf d)) (I : Fin G.k₁ × Fin G.k₂) :
    9 / 16 * ρ₁ ^ 2 ≤ G.cellMass d.mass I ∧ G.cellMass d.mass I ≤ (Cm + 1) ^ 2 * (κ + 1) ^ 2 := by
  obtain ⟨h1, h2⟩ := uniform_cellMass_bounds d m ρ₁ (1 / 4) ym Cm κm κ G hh hρ hρκ hκ hρ1 hℓ1
    hℓl hG hE (by norm_num) hym (by linarith) hCm I
  have hCm0 : 0 ≤ Cm := (norm_nonneg _).trans hCm
  constructor
  · refine le_trans ?_ h1
    have : (3 / 4 : ℝ) ^ 2 ≤ (ym - 1 / 4) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith [sq_nonneg ρ₁]
  · refine h2.trans ?_
    have : (Cm + 1 / 4) ^ 2 ≤ (Cm + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [sq_nonneg (κ + 1)]

/-- The basic data of §6.1.3 on the track stopped at the incoming trace of a node `k` with
`ret 0 + k ≤ ret J` (§18.2 [re:uniform], (18.4) [re:masses]): with the leg in force active and the
band at every node `j < k`, the one-step bound with `3ε ≤ log 2` at the active nodes, and the warm
entrance with `Im m ≥ y_m ≥ 1`, `ρ₁ ≤ κ₋`, `1 ≤ ρ₁𝔪`, `2 ≤ 𝔪`, `log 𝔪 ≤ T_J ≤ p/100` and `L ≥ 2`:
Markov data, cell masses in `[(9/32)ρ₁², 2(C_m + 1)²(2κ₊ + 1)²]`, the window, the entrance forms
`b, B` and the moments `J₀ ≤ K₀`, `J₆₀ ≤ K₆₀`. -/
theorem uniform_stop_basic (R : LegRun l n Ωs) (hR : R.OK) (hγ : 0 < (R.leg 0).γ)
    (Gr : ℕ → Spatial.CellGrid l) (ω : GridSpace (Site l) n Ωs) (k : ℕ) (m : ℂ)
    (ρ₁ η ε tw qin εi Kf Cm ym ρ₀ b B κm κp : ℝ) (G0 : Spatial.CellGrid l) (low : Finset ℕ)
    (K : ℕ → ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ₁ : 0 < ρ₁ ∧ ρ₁ ≤ κm) (hym : 1 ≤ ym)
    (hγ1 : 1 ≤ ρ₁ * (1 / (R.leg 0).γ)) (hγ2 : 2 ≤ 1 / (R.leg 0).γ)
    (hlog : Real.log (1 / (R.leg 0).γ) ≤ gridTime (R.leg 0).g (R.ret R.J))
    (hTJ : gridTime (R.leg 0).g (R.ret R.J) ≤ pVol l / 100) (hl2 : 2 ≤ (l : ℝ))
    (hε2 : 3 * ε ≤ Real.log 2) (hk : R.ret 0 + k ≤ R.ret R.J)
    (hact : ∀ j < k, R.ActAt ω j) (hband : ∀ j < k, uniform_band R m ρ₁ η j ω)
    (hstep : ∀ j, R.ActAt ω j →
      0 ≤ (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ∧
      (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ≤ ε ∧
      (∀ a, |Real.log (((R.legTrack Gr ω).pre (j + 1)).c a / ((R.legTrack Gr ω).dat j).c a) +
        ((R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j)| ≤ 2 * ε) ∧
      ((R.legTrack Gr ω).dat j).IsMarkov ∧ ((R.legTrack Gr ω).pre (j + 1)).IsMarkov)
    (hent : EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0
      low K ∧ ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8)
    (hroot : (((R.leg 0).st ω 0).2, (R.leg 0).t 0) ∈
      rootDomain' ((R.leg 0).H0 ω) (R.leg 0).E (R.leg 0).γ)
    (hRS : RealSym ((R.leg 0).H0 ω)) (hlow : 0 ∈ low ∧ 60 ∈ low) :
    (trackStopAt (R.legTrack Gr ω) k).BasicHyp (1 / (R.leg 0).γ) κm κp (9 / 32 * ρ₁ ^ 2)
      (2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2) b B (K 0) (K 60) k := by
  have hret : StrictMono R.ret := hR.1
  set T := R.legTrack Gr ω with hTdef
  obtain ⟨hκ0, hκ14, hκp⟩ := hκ
  obtain ⟨hρ0, hρκ⟩ := hρ₁
  have hρ1 : ρ₁ ≤ 1 := by linarith
  obtain ⟨hEL, hpt⟩ := hent
  obtain ⟨-, -, ⟨hCm, hymm, -⟩, hG0, hFB, hJ⟩ := hEL
  have hCm0 : 0 ≤ Cm := (norm_nonneg _).trans hCm
  set d0 := R.datAt ω 0 (R.ret 0) with hd0def
  obtain ⟨hTd0, hTp0⟩ := uniform_track_zero R hret Gr ω
  have hd0leg : d0 = (R.leg 0).dat ω 0 := by
    rw [hd0def]
    unfold LegRun.datAt
    rw [Nat.sub_self]
  have hγ0' : 0 < (R.leg 0).γ := hγ
  obtain ⟨hM0, -⟩ := uniform_state_markov hRS hγ0' hroot
  have hM0' : (Spatial.SpatialData.ofResp d0).IsMarkov := by rw [hd0leg]; exact hM0
  have hdatne : ∀ j, j ≠ k → (trackStopAt T k).dat j = T.dat j := fun j h =>
    Function.update_of_ne h _ _
  have hdatk : (trackStopAt T k).dat k = T.pre k := Function.update_self _ _ _
  have hpreT : (trackStopAt T k).pre = T.pre := rfl
  have hsT : (trackStopAt T k).s = T.s := rfl
  have hT0 : (trackStopAt T k).dat 0 = Spatial.SpatialData.ofResp d0 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      rw [hdatk, hTp0]
    · rw [hdatne 0 (by omega), hTd0]
  have hs0 : T.s 0 = gridTime (R.leg 0).g (R.ret 0) := rfl
  -- the scale at node `0`
  obtain ⟨he0, -, -, -⟩ := uniform_node_scale R hR hγ (i := 0) le_rfl
    (hret.monotone (Nat.zero_le _)) ω ρ₁ hρ0 hγ1 hlog hTJ hl2
  -- Markov data
  have hMd : ∀ j < k, (T.dat j).IsMarkov := fun j hj => (hstep j (hact j hj)).2.2.2.1
  have hMp : ∀ j ≤ k, (T.pre j).IsMarkov := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [hTp0]
      exact hM0'
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact (hstep j' (hact j' (by omega))).2.2.2.2
  -- masses of a band state at a node `j` with `ret 0 + j ≤ ret J`
  have hmassd : ∀ j, R.ret 0 + j ≤ R.ret R.J → ∀ i, R.ret i ≤ R.ret 0 + j →
      EmpErr (R.datAt ω i (R.ret 0 + j)) m ρ₁ (1 / 4) → ∀ κ, κm ≤ κ →
      ∀ G : Spatial.CellGrid l, G.Comparable κm κ (Spatial.ellAt (1 / (R.leg 0).γ) (T.s j)) →
      ∀ I, 9 / 16 * ρ₁ ^ 2 ≤ G.cellMass (R.datAt ω i (R.ret 0 + j)).mass I ∧
        G.cellMass (R.datAt ω i (R.ret 0 + j)).mass I ≤ (Cm + 1) ^ 2 * (κ + 1) ^ 2 := by
    intro j hjJ i hi hE κ hκκ G hG I
    obtain ⟨he, h1, h2, hh⟩ := uniform_node_scale R hR hγ hi hjJ ω ρ₁ hρ0 hγ1 hlog hTJ hl2
    have hG' : G.Comparable κm κ (ellOf (R.datAt ω i (R.ret 0 + j))) := by rw [he]; exact hG
    exact uniform_mass_band _ m ρ₁ Cm ym κm κ hh hρ0 hρκ hκκ hρ1 h1 h2 hE hymm hym hCm G hG' I
  have hκκ : κm ≤ κp := by linarith
  have hκ2 : κm ≤ 2 * κp := by linarith
  have hb1 : (Cm + 1) ^ 2 * (κp + 1) ^ 2 ≤ 2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2 := by
    have : (κp + 1) ^ 2 ≤ (2 * κp + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [sq_nonneg (Cm + 1), sq_nonneg (2 * κp + 1)]
  have hb2 : (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2 ≤ 2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2 := by
    nlinarith [sq_nonneg (Cm + 1), sq_nonneg (2 * κp + 1)]
  have hl1 : 9 / 32 * ρ₁ ^ 2 ≤ 9 / 16 * ρ₁ ^ 2 := by nlinarith [sq_nonneg ρ₁]
  -- the step data at `j < k`
  have hdatm : ∀ j < k, ∀ G : Spatial.CellGrid l,
      G.Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T.s j)) → ∀ I,
      9 / 32 * ρ₁ ^ 2 ≤ G.cellMass (T.dat j).c I ∧
        G.cellMass (T.dat j).c I ≤ 2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2 := by
    intro j hj G hG I
    have h := hmassd j (by omega) _ (uniform_ret_legIdx R hret (Nat.le_add_right _ _))
      (hband j hj).1 κp hκκ G hG I
    exact ⟨hl1.trans h.1, h.2.trans hb1⟩
  -- the incoming trace at `j < k`
  have hprem : ∀ j < k, ∀ G : Spatial.CellGrid l,
      G.Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T.s j)) → ∀ I,
      9 / 32 * ρ₁ ^ 2 ≤ G.cellMass (T.pre j).c I ∧
        G.cellMass (T.pre j).c I ≤ 2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2 := by
    intro j hj G hG I
    have h := hmassd j (by omega) _ (uniform_ret_legIdx_pred R hret j) (hband j hj).2.1 κp hκκ G
      hG I
    exact ⟨hl1.trans h.1, h.2.trans hb1⟩
  -- the incoming trace at `k`
  have hprek : ∀ G : Spatial.CellGrid l,
      G.Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T.s k)) → ∀ I,
      9 / 32 * ρ₁ ^ 2 ≤ G.cellMass (T.pre k).c I ∧
        G.cellMass (T.pre k).c I ≤ 2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2 := by
    intro G hG I
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      have hE0 : EmpErr d0 m ρ₁ (1 / 4) :=
        i9_empErr_mono (uniform_empErr_of_pointwise d0 m ρ₁ (1 / 8) (by norm_num) hpt)
          (by norm_num)
      have h := hmassd 0 (by omega) 0 (by omega) hE0 κp hκκ G hG I
      rw [hTp0]
      exact ⟨hl1.trans h.1, h.2.trans hb1⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨hΔ0, hΔε, hrat, hMj, hMj1⟩ := hstep j (hact j (by omega))
      have hcpos : ∀ a, 0 < (T.dat j).c a := hMj.1
      have hcpos' : ∀ a, 0 < (T.pre (j + 1)).c a := hMj1.1
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlo : ∀ a, (T.dat j).c a ≤ 2 * (T.pre (j + 1)).c a := by
        intro a
        have h := (abs_le.1 (hrat a)).1
        have h2 : -Real.log 2 ≤ Real.log ((T.pre (j + 1)).c a / (T.dat j).c a) := by linarith
        have h3 : (1 / 2 : ℝ) ≤ (T.pre (j + 1)).c a / (T.dat j).c a := by
          rw [← Real.exp_log (div_pos (hcpos' a) (hcpos a)), ← Real.exp_log (by norm_num :
            (0 : ℝ) < 1 / 2), Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
          exact Real.exp_le_exp.2 h2
        rw [le_div_iff₀ (hcpos a)] at h3
        linarith
      have hhi : ∀ a, (T.pre (j + 1)).c a ≤ 2 * (T.dat j).c a := by
        intro a
        have h := (abs_le.1 (hrat a)).2
        have h2 : Real.log ((T.pre (j + 1)).c a / (T.dat j).c a) ≤ Real.log 2 := by linarith
        have h3 : (T.pre (j + 1)).c a / (T.dat j).c a ≤ 2 := by
          rw [← Real.exp_log (div_pos (hcpos' a) (hcpos a)), ← Real.exp_log (by norm_num :
            (0 : ℝ) < 2)]
          exact Real.exp_le_exp.2 h2
        rw [div_le_iff₀ (hcpos a)] at h3
        linarith
      -- the grid at the scale of node `j + 1` is comparable at the scale of node `j`
      have hsc1 : Spatial.ellAt (1 / (R.leg 0).γ) (T.s j) ≤
          Spatial.ellAt (1 / (R.leg 0).γ) (T.s (j + 1)) := by
        unfold Spatial.ellAt
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
      have hsc2 : Spatial.ellAt (1 / (R.leg 0).γ) (T.s (j + 1)) ≤
          2 * Spatial.ellAt (1 / (R.leg 0).γ) (T.s j) := by
        unfold Spatial.ellAt
        have e : T.s (j + 1) / 2 = T.s j / 2 + (T.s (j + 1) - T.s j) / 2 := by ring
        rw [e, Real.exp_add]
        have : Real.exp ((T.s (j + 1) - T.s j) / 2) ≤ 2 := by
          have h := Real.exp_le_exp.2 (show (T.s (j + 1) - T.s j) / 2 ≤ Real.log 2 by linarith)
          rwa [Real.exp_log (by norm_num)] at h
        have h0 : 0 ≤ 1 / (R.leg 0).γ * Real.exp (T.s j / 2) := by positivity
        nlinarith [Real.exp_pos (T.s j / 2)]
      have hG' := uniform_comp_scale G hκ0.le (by linarith) hsc1 hsc2 hG
      have h := hmassd j (by omega) _ (uniform_ret_legIdx R hret (Nat.le_add_right _ _))
        (hband j (by omega)).1 (2 * κp) hκ2 G hG' I
      have hA := uniform_cellMass_le_of G hlo I
      have hB := uniform_cellMass_le_of G hhi I
      change 9 / 32 * ρ₁ ^ 2 ≤ G.cellMass (T.pre (j + 1)).c I ∧
        G.cellMass (T.pre (j + 1)).c I ≤ 2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2
      have e1 : G.cellMass (T.dat j).c I = G.cellMass (R.datAt ω (R.legIdx (R.ret 0 + j))
          (R.ret 0 + j)).mass I := rfl
      rw [e1] at hA hB
      constructor <;> nlinarith
  refine ⟨fun j hj => ?_, fun j hj G hG I => ?_, ?_, ?_, ⟨G0, ?_, fun f => ?_⟩, ?_, ?_⟩
  · rw [hpreT]
    rcases lt_or_eq_of_le hj with hjk | rfl
    · rw [hdatne j hjk.ne]
      exact ⟨hMd j hjk, hMp j hj⟩
    · rw [hdatk]
      exact ⟨hMp _ hj, hMp _ hj⟩
  · rw [hsT] at hG
    rw [hpreT]
    rcases lt_or_eq_of_le hj with hjk | rfl
    · rw [hdatne j hjk.ne]
      exact ⟨(hdatm j hjk G hG I).1, (hdatm j hjk G hG I).2, (hprem j hjk G hG I).1,
        (hprem j hjk G hG I).2⟩
    · rw [hdatk]
      exact ⟨(hprek G hG I).1, (hprek G hG I).2, (hprek G hG I).1, (hprek G hG I).2⟩
  · rw [hsT]
    have := chain_time_nonneg (R.leg 0).g (R.ret 0 + 0)
    unfold Spatial.ellAt
    have h1 : 1 ≤ Real.exp (T.s 0 / 2) := Real.one_le_exp (by
      change 0 ≤ gridTime (R.leg 0).g (R.ret 0 + 0) / 2
      linarith)
    nlinarith
  · rw [hsT]
    exact uniform_window l _ _ _ (by positivity) hlog hTJ hl2 (chain_time_mono _ hk)
  · rw [hsT, hs0, ← he0]
    exact hG0
  · rw [hT0, i9_lap_energy _ hM0'.1]
    exact hFB f
  · rw [hT0, hsT, hs0, ← he0, uniform_Jmom]
    exact hJ 0 hlow.1
  · rw [hT0, hsT, hs0, ← he0, uniform_Jmom]
    exact hJ 60 hlow.2

/-- (6.1) on the track stopped at the incoming trace of a node `k` (§6.1.3, §18.2 [re:uniform]):
with the leg in force active and the band of tolerance `η` at every node `j < k`, and the one-step
bound with `0 ≤ 2ε ≤ η` at the active nodes, (6.1) holds with tolerance `2η` up to `k`. -/
theorem uniform_stop_drift (R : LegRun l n Ωs) (Gr : ℕ → Spatial.CellGrid l)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) (m : ℂ) (ρ₁ η ε : ℝ) (hε : 0 ≤ ε) (hη : 2 * ε ≤ η)
    (hcons : (R.legTrack Gr ω).Consistent)
    (hact : ∀ j < k, R.ActAt ω j) (hband : ∀ j < k, uniform_band R m ρ₁ η j ω)
    (hstep : ∀ j, R.ActAt ω j →
      0 ≤ (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ∧
      (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ≤ ε ∧
      (∀ a, |Real.log (((R.legTrack Gr ω).pre (j + 1)).c a / ((R.legTrack Gr ω).dat j).c a) +
        ((R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j)| ≤ 2 * ε) ∧
      ((R.legTrack Gr ω).dat j).IsMarkov ∧ ((R.legTrack Gr ω).pre (j + 1)).IsMarkov) :
    (trackStopAt (R.legTrack Gr ω) k).MassDrift (2 * η) k := by
  set T := R.legTrack Gr ω with hTdef
  have hη0 : 0 ≤ η := by linarith
  intro v u hvu huk hnr a
  have hdv : (trackStopAt T k).dat v = T.dat v := Function.update_of_ne (by omega) _ _
  have hpre : (trackStopAt T k).pre = T.pre := rfl
  have hs : (trackStopAt T k).s = T.s := rfl
  rw [hdv, hpre, hs]
  have hnr' : ∀ i < R.J, ¬ (v < R.ret (i + 1) - R.ret 0 ∧ R.ret (i + 1) - R.ret 0 < u) :=
    fun i hi => hnr _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)
  have hsvu : T.s v ≤ T.s u := chain_time_mono _ (by omega)
  rcases lt_or_eq_of_le huk with hlt | rfl
  · have h := (hband u hlt).2.2 v hvu hnr' a
    refine h.trans ?_
    change η * (1 + (T.s u - T.s v)) ≤ 2 * η * (1 + (T.s u - T.s v))
    nlinarith
  · obtain ⟨j, rfl⟩ : ∃ j, u = j + 1 := ⟨u - 1, by omega⟩
    obtain ⟨hΔ0, hΔε, hrat, hMj, hMj1⟩ := hstep j (hact j (by omega))
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hvu) with hvj | rfl
    · -- `j` is not a return, so the incoming trace at `j` is the step data at `j`
      have hjr : j ∉ T.ret := fun hj => hnr j hj ⟨hvj, Nat.lt_succ_self j⟩
      have hcj : T.pre j = T.dat j := hcons j hjr
      have hnr2 : ∀ i < R.J, ¬ (v < R.ret (i + 1) - R.ret 0 ∧ R.ret (i + 1) - R.ret 0 < j) :=
        fun i hi h => hnr' i hi ⟨h.1, by omega⟩
      have hb := (hband j (Nat.lt_succ_self j)).2.2 v hvj hnr2 a
      change |Real.log ((T.pre j).c a / (T.dat v).c a) + (T.s j - T.s v)| ≤
        η * (1 + (T.s j - T.s v)) at hb
      have hMv : (T.dat v).IsMarkov := (hstep v (hact v (by omega))).2.2.2.1
      have hx : 0 < (T.pre (j + 1)).c a := hMj1.1 a
      have hy : 0 < (T.dat j).c a := hMj.1 a
      have hz : 0 < (T.dat v).c a := hMv.1 a
      have e : Real.log ((T.pre (j + 1)).c a / (T.dat v).c a) =
          Real.log ((T.pre (j + 1)).c a / (T.dat j).c a) +
            Real.log ((T.pre j).c a / (T.dat v).c a) := by
        rw [hcj, Real.log_div hx.ne' hz.ne', Real.log_div hx.ne' hy.ne',
          Real.log_div hy.ne' hz.ne']
        ring
      rw [e]
      have h1 := hrat a
      have hsj : T.s v ≤ T.s j := chain_time_mono _ (by omega)
      rw [abs_le] at h1 hb ⊢
      constructor <;> nlinarith [h1.1, h1.2, hb.1, hb.2]
    · have h1 := hrat a
      refine h1.trans ?_
      nlinarith

/-- (6.2) for the identity jump with any error `λ ≥ 0`: `ReturnHyp d d λ` for data with positive
masses. -/
private theorem uniform_returnHyp_self (G : Spatial.CellGrid l) (d : Spatial.SpatialData l)
    (hd : ∀ a, 0 < d.c a) {lam : ℝ} (hlam : 0 ≤ lam) : G.ReturnHyp d d lam := by
  obtain ⟨h1, h2⟩ := (leg_returnHyp_self G d hd).1
  refine ⟨fun I => (h1 I).trans hlam, fun f => (h2 f).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hlam (i9_form_nonneg G (fun a => (hd a).le) f)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The returns (6.2) on the track stopped at the incoming trace of a node `k` (§6.2.1
[sc-B3-1], §18.2 [re:uniform]): at a return `j < k` the step data is the outgoing state and (6.2)
holds with error `λ_j` whenever the return is not forbidden and the incoming trace is in the band
(9.2); at `j = k` the jump is the identity. With comparable grids, gaps `d₀` and `∑λ ≤ Λ` on the
returns. -/
theorem uniform_stop_returns (R : LegRun l n Ωs) (hret : StrictMono R.ret)
    (Gr : ℕ → Spatial.CellGrid l) (ω : GridSpace (Site l) n Ωs) (k : ℕ) (m : ℂ)
    (ρ₁ η κm κp d₀ Λ : ℝ) (lam : ℕ → ℝ) (Bd : ℕ → Set (GridSpace (Site l) n Ωs))
    (hlam : ∀ j, 0 ≤ lam j) (hsum : ∑ j ∈ (R.legTrack Gr ω).ret, lam j ≤ Λ)
    (hGr : ∀ i < R.J, (Gr (R.ret (i + 1) - R.ret 0)).Comparable κm κp
      (Spatial.ellAt (1 / (R.leg 0).γ)
        (gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0)))))
    (hgap : ∀ i i', i < R.J → i' < R.J → i < i' →
      d₀ ≤ gridTime (R.leg 0).g (R.ret 0 + (R.ret (i' + 1) - R.ret 0)) -
        gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0)))
    (hfree : ∀ i, 1 ≤ i → R.ret i - R.ret 0 < k → ω ∉ Bd i)
    (hband : ∀ j < k, uniform_band R m ρ₁ η j ω)
    (hRH : ∀ i < R.J, ω ∉ Bd (i + 1) →
      EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (R.ret (i + 1) - R.ret 0) - 1))
        (R.ret 0 + (R.ret (i + 1) - R.ret 0))) m ρ₁ (1 / 4) →
      (Gr (R.ret (i + 1) - R.ret 0)).ReturnHyp ((R.legTrack Gr ω).pre (R.ret (i + 1) - R.ret 0))
        ((R.legTrack Gr ω).dat (R.ret (i + 1) - R.ret 0)) (lam (R.ret (i + 1) - R.ret 0)))
    (hMk : ∀ a, 0 < ((R.legTrack Gr ω).pre k).c a) :
    (trackStopAt (R.legTrack Gr ω) k).Returns (1 / (R.leg 0).γ) κm κp d₀ Λ lam k := by
  set T := R.legTrack Gr ω with hTdef
  have hretT : (trackStopAt T k).ret = T.ret := rfl
  have hTret : T.ret = (Finset.range R.J).image fun i => R.ret (i + 1) - R.ret 0 := rfl
  refine ⟨fun j hj hj0 hjk => ?_, fun j hj j' hj' hjj' => ?_, ?_⟩
  · rw [hretT, hTret] at hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    have hi' : i < R.J := Finset.mem_range.1 hi
    refine ⟨hGr i hi', ?_⟩
    change (Gr (R.ret (i + 1) - R.ret 0)).ReturnHyp (T.pre (R.ret (i + 1) - R.ret 0))
      ((trackStopAt T k).dat (R.ret (i + 1) - R.ret 0)) (lam (R.ret (i + 1) - R.ret 0))
    rcases lt_or_eq_of_le hjk with hlt | heq
    · rw [show (trackStopAt T k).dat (R.ret (i + 1) - R.ret 0) = T.dat (R.ret (i + 1) - R.ret 0)
        from Function.update_of_ne hlt.ne _ _]
      exact hRH i hi' (hfree (i + 1) (by omega) hlt) (hband _ hlt).2.1
    · rw [heq, show (trackStopAt T k).dat k = T.pre k from Function.update_self _ _ _]
      exact uniform_returnHyp_self _ _ hMk (hlam k)
  · rw [hretT, hTret] at hj hj'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hj'
    have hii : i < i' := by
      by_contra h
      have := hret.monotone (show i' + 1 ≤ i + 1 by omega)
      omega
    exact hgap i i' (Finset.mem_range.1 hi) (Finset.mem_range.1 hi') hii
  · rw [hretT]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => hlam j).trans hsum

end Stopped

/-! ### The comparison along the joint stop

(6.3) with (6.14) along the legs up to the incoming trace of every return reached before the joint
stop with no earlier forbidden return (§18.2 [re:uniform], §10.3.2 [sc-B22-2]): the comparison
stopped at the fed index `τ°`, whose premises hold on every history of the warm entrance, and the
band stop, which comes before such a return only on the failure events of (18.4) [re:masses] and
(6.1). -/

section Compare

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The run-level hypotheses are monotone in the threshold `N₀`. -/
private theorem uniform_runHyps_mono {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF D : ℝ}
    (h : RunHyps r gp aH Ng N0 AF D) (hN : N0' ≤ N0) : RunHyps r gp aH Ng N0' AF D := by
  obtain ⟨h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5⟩, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨s1, s2, s3, hN.trans s4, s5⟩, h6, h7⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Alive through leg `i` up to `j` gives alive through leg `i` up to every `j' ≤ j`. -/
private theorem uniform_aliveTo_mono (R : LegRun l n Ωs) {ω : GridSpace (Site l) n Ωs}
    {i j j' : ℕ} (h : R.AliveTo ω i j) (hj : j' ≤ j) : R.AliveTo ω i j' := by
  intro i' hi' j'' h1 h2
  refine h i' hi' j'' h1 (h2.trans ?_)
  split_ifs
  · exact le_rfl
  · exact min_le_min_left _ hj

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Before the joint stop the leg in force is alive through the next node. -/
private theorem uniform_alive_of_uStop (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs)
    {j : ℕ} (hj : j < R.uStop ω) :
    R.AliveTo ω (R.legIdx (R.ret 0 + j)) (R.ret 0 + j + 1) := by
  have hcap : R.uStop ω ≤ min (R.ret (R.J + 1)) n - R.ret 0 := by
    unfold LegRun.uStop
    exact firstBad_le _ _ _
  have hnot : ¬ R.uStop ω ≤ j := by omega
  unfold LegRun.uStop at hnot
  rw [firstBad_le_iff] at hnot
  push Not at hnot
  exact hnot.2 j le_rfl (by omega)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The leg in force is at most `J`, and before the end node of the last leg it ends after `k`. -/
private theorem uniform_legIdx_spec (R : LegRun l n Ωs) (hret : StrictMono R.ret) {k : ℕ}
    (h0 : R.ret 0 ≤ k) (hJ : k < R.ret (R.J + 1)) :
    R.legIdx k ≤ R.J ∧ R.ret (R.legIdx k) ≤ k ∧ k < R.ret (R.legIdx k + 1) := by
  have hle : returns_idx R.ret k ≤ R.J := Nat.sInf_le hJ
  have he : R.legIdx k = returns_idx R.ret k := min_eq_left hle
  refine ⟨min_le_right _ _, uniform_ret_legIdx R hret h0, ?_⟩
  rw [he]
  exact Nat.sInf_mem (s := {i | k < R.ret (i + 1)}) ⟨R.J, hJ⟩

/-- The jump bound of the field at the return `ret(i + 1)` on squares of side `R ≥ ρ₁ℓ` is an
event of the past at `ret(i + 1)`. -/
theorem uniform_jump_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (ρ₁ Cj : ℝ) (rk : ℕ → ℕ)
    (i : ℕ) : MeasurableSet[gridPast (R.ret (i + 1))] {ω | ∀ (x₀ y₀ : ZMod l) (Rr : ℕ),
      ρ₁ * ellOf (R.datAt ω i (R.ret (i + 1))) ≤ Rr →
      Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(R.datAt ω (i + 1) (R.ret (i + 1))).ν a -
        (R.datAt ω i (R.ret (i + 1))).ν a‖ ^ 2) ≤ Cj * ((rk i : ℝ) * (R.leg 0).γ) * Rr} := by
  have hret : StrictMono R.ret := hR.1
  have h1 := uniform_datAt_meas R hR gp aH Ng N0 AF D hH (le_refl (R.ret (i + 1)))
  have h2 := uniform_datAt_meas R hR gp aH Ng N0 AF D hH (hret.monotone (Nat.le_succ i))
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (R.ret (i + 1))
  have hell : Measurable fun ω => ellOf (R.datAt ω i (R.ret (i + 1))) := by
    have e : (fun ω => ellOf (R.datAt ω i (R.ret (i + 1)))) = fun _ =>
        1 / Real.sqrt (remVar (R.leg i).γ ((R.leg i).t (R.ret (i + 1) - R.ret i)) /
          (1 / (R.leg i).γ)) := by
      funext ω
      rfl
    rw [e]
    exact measurable_const
  have hm1 : ∀ a, Measurable fun ω => (R.datAt ω (i + 1) (R.ret (i + 1))).ν a :=
    fun a => (measurable_pi_apply a).comp h1
  have hm2 : ∀ a, Measurable fun ω => (R.datAt ω i (R.ret (i + 1))).ν a :=
    fun a => (measurable_pi_apply a).comp h2
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun x₀ => MeasurableSet.iInter fun y₀ => MeasurableSet.iInter
    fun Rr => ?_
  have e : {ω : GridSpace (Site l) n Ωs | ρ₁ * ellOf (R.datAt ω i (R.ret (i + 1))) ≤ Rr →
      Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(R.datAt ω (i + 1) (R.ret (i + 1))).ν a -
        (R.datAt ω i (R.ret (i + 1))).ν a‖ ^ 2) ≤ Cj * ((rk i : ℝ) * (R.leg 0).γ) * Rr} =
      {ω | ρ₁ * ellOf (R.datAt ω i (R.ret (i + 1))) ≤ Rr}ᶜ ∪
        {ω | Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(R.datAt ω (i + 1) (R.ret (i + 1))).ν a -
          (R.datAt ω i (R.ret (i + 1))).ν a‖ ^ 2) ≤ Cj * ((rk i : ℝ) * (R.leg 0).γ) * Rr} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
    tauto
  rw [e]
  refine (measurableSet_le (hell.const_mul ρ₁) measurable_const).compl.union ?_
  refine measurableSet_le ?_ measurable_const
  exact (Finset.measurable_sum _ fun a _ => (((hm1 a).sub (hm2 a)).norm.pow_const 2)).sqrt

/-- A conditional failure bound passes to a smaller event on `A`. -/
theorem uniform_condFail_mono (l : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A bad bad' : Set Ω} {D : ℝ} (h : CondFail l μ A bad' D)
    (hsub : ∀ ω ∈ A, ω ∈ bad → ω ∈ bad') : CondFail l μ A bad D := by
  unfold CondFail at h ⊢
  refine le_trans (measure_mono fun ω (hω : ω ∈ A ∩ bad) => ?_) h
  exact ⟨hω.1, hsub ω hω.1 hω.2⟩

/-- (6.3) with (6.14) along the legs up to the incoming trace of every return `1 ≤ i ≤ J`
reached before the joint stop with no forbidden return before it (§18.2 [re:uniform], §10.3.2
[sc-B22-2], (18.4) [re:masses]), outside conditional probability `V^{−(D−1)}` on the warm entrance
with `Im m ≥ y_m ≥ 1`. The comparison is the one stopped at the incoming trace of the fed index
`τ°`; a forbidden return `Bd i ∈ ℱ_{ret i}` is one where, with the incoming trace in the band (9.2),
(6.2) with error `λ` or the jump bound of the field could fail. The constants `η₀, Λ₀, C_M, m₀`
(of the stopped comparison), `C_s, c_vol` (of (18.4)) and `C_M'` (of (6.1)) are fixed before the
run. -/
theorem uniform_compare (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH κm κp ρ₁ Cm b B d₀ D Cj : ℝ) (K : ℕ → ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hρ₁ : 0 < ρ₁ ∧ ρ₁ ≤ κm) (hCm : 0 ≤ Cm) (hb : 0 < b ∧ b ≤ B) (hd₀ : 0 < d₀) (hD : 0 < D) :
    ∃ η₀ Λ₀ CM m₀ Cs CMd cvol : ℝ, 0 < η₀ ∧ 0 < Λ₀ ∧ 0 < CM ∧ 0 < Cs ∧ 0 < CMd ∧ 0 < cvol ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs)
      (Ng Λ : ℝ) (Gr : ℕ → Spatial.CellGrid l) (lam : ℕ → ℝ) (rk : ℕ → ℕ) (m : ℂ)
      (Bd : ℕ → Set (GridSpace (Site l) n Ωs)) (A : Set (GridSpace (Site l) n Ωs))
      (tw qin εi Kf ym ρ₀ : ℝ) (G0 : Spatial.CellGrid l) (low : Finset ℕ),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) → m₀ ≤ 1 / (R.leg 0).γ →
      pVol l ≤ cvol / (R.leg 0).γ → (R.J : ℝ) + 1 ≤ (l : ℝ) ^ 2 → 2 ≤ (l : ℝ) →
      0 ≤ Λ → Λ ≤ Λ₀ →
      Cs * (Real.sqrt (pVol l * (R.leg 0).γ) +
        (∑ i ∈ Finset.range R.J, (rk i : ℝ)) * (R.leg 0).γ) ≤ 1 / 8 →
      CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ) ≤ η₀ / 2 →
      1 ≤ ρ₁ * (1 / (R.leg 0).γ) → 2 ≤ 1 / (R.leg 0).γ →
      Real.log (1 / (R.leg 0).γ) ≤ gridTime (R.leg 0).g (R.ret R.J) →
      gridTime (R.leg 0).g (R.ret R.J) ≤ pVol l / 100 →
      (∀ j, 0 ≤ lam j) →
      ∑ j ∈ (Finset.range R.J).image (fun i => R.ret (i + 1) - R.ret 0), lam j ≤ Λ →
      (∀ i < R.J, (Gr (R.ret (i + 1) - R.ret 0)).Comparable κm κp
        (Spatial.ellAt (1 / (R.leg 0).γ)
          (gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0))))) →
      (∀ i i', i < R.J → i' < R.J → i < i' →
        d₀ ≤ gridTime (R.leg 0).g (R.ret 0 + (R.ret (i' + 1) - R.ret 0)) -
          gridTime (R.leg 0).g (R.ret 0 + (R.ret (i + 1) - R.ret 0))) →
      (∀ i, 1 ≤ i → MeasurableSet[gridPast (R.ret i)] (Bd i)) →
      (∀ ω, ∀ i < R.J, ω ∉ Bd (i + 1) →
        EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (R.ret (i + 1) - R.ret 0) - 1))
          (R.ret 0 + (R.ret (i + 1) - R.ret 0))) m ρ₁ (1 / 4) →
        (Gr (R.ret (i + 1) - R.ret 0)).ReturnHyp ((R.legTrack Gr ω).pre (R.ret (i + 1) - R.ret 0))
          ((R.legTrack Gr ω).dat (R.ret (i + 1) - R.ret 0)) (lam (R.ret (i + 1) - R.ret 0)) ∧
        ∀ (x₀ y₀ : ZMod l) (Rr : ℕ), ρ₁ * ellOf (R.datAt ω i (R.ret (i + 1))) ≤ Rr →
          Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(R.datAt ω (i + 1) (R.ret (i + 1))).ν a -
            (R.datAt ω i (R.ret (i + 1))).ν a‖ ^ 2) ≤ Cj * ((rk i : ℝ) * (R.leg 0).γ) * Rr) →
      MeasurableSet[gridPast (R.ret 0)] A → 1 ≤ ym → 0 ∈ low ∧ 60 ∈ low →
      (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0
          low K ∧ ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8) →
      CondFail l (gridMeasure P) A {ω | ∃ i ∈ Finset.Icc 1 R.J, R.ret i - R.ret 0 ≤ R.uStop ω ∧
        (∀ i', 1 ≤ i' → i' < i → ω ∉ Bd i') ∧
        ¬ (R.legTrack Gr ω).CompareHyp
          (CM * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ + Λ))
          (R.ret i - R.ret 0)} (D - 1) := by
  obtain ⟨hκ0, hκ14, hκp⟩ := hκ
  have hmlo : 0 < 9 / 32 * ρ₁ ^ 2 ∧ 9 / 32 * ρ₁ ^ 2 ≤ 2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2 := by
    refine ⟨by have := hρ₁.1; positivity, ?_⟩
    have h1 : ρ₁ ^ 2 ≤ 1 := by nlinarith [hρ₁.1, hρ₁.2]
    have h2 : (1 : ℝ) ≤ (Cm + 1) ^ 2 := by nlinarith
    have h3 : (1 : ℝ) ≤ (2 * κp + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul h2 h3 zero_le_one (by positivity)]
  obtain ⟨η₀, Λ₀, CM, m₀, hη₀, hΛ₀, hCM, AFa, hSC⟩ := legs_stoppedCompare'' gp hgp aH κm κp
    (9 / 32 * ρ₁ ^ 2) (2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2) b B (K 0) (K 60) d₀ D
    ⟨hκ0, hκ14, hκp⟩ hmlo hb hd₀ hD
  obtain ⟨Cs, hCs, cvol, hcvol, AFb, hMR⟩ := masses_returns' gp hgp aH D ρ₁ Cj hD
    ⟨hρ₁.1, by linarith [hρ₁.2]⟩
  obtain ⟨CMd, hCMd, AFc, hMD⟩ := legs_massDrift gp hgp aH D hD
  obtain ⟨AFd, hOS⟩ := uniform_oneStep_leg gp.q ⟨hgp.1.le, hgp.2.1⟩ aH
  refine ⟨η₀, Λ₀, CM, m₀, Cs, CMd, cvol, hη₀, hΛ₀, hCM, hCs, hCMd, hcvol,
    max (max (max AFa AFb) (max AFc AFd)) 0, fun AF hAF => ?_⟩
  have hAF0 : 0 ≤ AF := (le_max_right _ _).trans hAF
  have hAFm : max (max AFa AFb) (max AFc AFd) ≤ AF := (le_max_left _ _).trans hAF
  obtain ⟨Na, hNa⟩ := hSC AF (((le_max_left _ _).trans (le_max_left _ _)).trans hAFm)
  obtain ⟨Nb, hNb⟩ := hMR AF (((le_max_right _ _).trans (le_max_left _ _)).trans hAFm)
  obtain ⟨Nc, hNc⟩ := hMD AF (((le_max_left _ _).trans (le_max_right _ _)).trans hAFm)
  obtain ⟨Nd, hNd⟩ := hOS AF (((le_max_right _ _).trans (le_max_right _ _)).trans hAFm)
  refine ⟨max (max (max Na Nb) (max Nc Nd)) (max 5 (4 / η₀)), ?_⟩
  intro l _ n Ωs _ P _ R Ng Λ Gr lam rk m Bd A tw qin εi Kf ym ρ₀ G0 low hR hH hm₀ hvol hJl hl2
    hΛ0 hΛ hCsb hCMb hγ1 hγ2 hlog hTJ hlam hsum hGr hgap hBd hRJ hAm hym hlow hent
  set N0 := max (max (max Na Nb) (max Nc Nd)) (max 5 (4 / η₀)) with hN0
  have hret : StrictMono R.ret := hR.1
  have hHa : ∀ i, RunHyps (R.leg i) gp aH Ng Na AF D := fun i =>
    uniform_runHyps_mono (hH i) (((le_max_left _ _).trans (le_max_left _ _)).trans
      (le_max_left _ _))
  have hHb : ∀ i, RunHyps (R.leg i) gp aH Ng Nb AF D := fun i =>
    uniform_runHyps_mono (hH i) (((le_max_right _ _).trans (le_max_left _ _)).trans
      (le_max_left _ _))
  have hHc : ∀ i, RunHyps (R.leg i) gp aH Ng Nc AF D := fun i =>
    uniform_runHyps_mono (hH i) (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_left _ _))
  have hHd : ∀ i, RunHyps (R.leg i) gp aH Ng Nd AF D := fun i =>
    uniform_runHyps_mono (hH i) (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_left _ _))
  obtain ⟨-, hBase, -, -, ⟨hγ, -, -, hN0Ng, -, -⟩, -, -⟩ := hH 0
  have hNg5 : 5 ≤ Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hN0Ng
  have hNgη : 4 / η₀ ≤ Ng := ((le_max_right _ _).trans (le_max_right _ _)).trans hN0Ng
  -- the one-step size `ε = N_g^{−17}`
  set ε : ℝ := Ng ^ (-(17 : ℝ)) with hεdef
  have hNg0 : 0 < Ng := by linarith
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hNg0.le _
  have hεinv : ε ≤ Ng⁻¹ := by
    rw [hεdef, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hinv5 : Ng⁻¹ ≤ 1 / 5 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hNg5
  have hinvη : Ng⁻¹ ≤ η₀ / 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hNg0]
    have := (div_le_iff₀ hη₀).1 hNgη
    linarith
  have hε3 : 3 * ε ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hε2 : 2 * ε ≤ η₀ / 2 := by linarith
  have hstep : ∀ ω j, R.ActAt ω j →
      0 ≤ (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ∧
      (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ≤ ε ∧
      (∀ a, |Real.log (((R.legTrack Gr ω).pre (j + 1)).c a / ((R.legTrack Gr ω).dat j).c a) +
        ((R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j)| ≤ 2 * ε) ∧
      ((R.legTrack Gr ω).dat j).IsMarkov ∧ ((R.legTrack Gr ω).pre (j + 1)).IsMarkov :=
    fun ω j hj => hNd l n Ωs R gp Ng D Gr ω j hR hHd rfl hj
  -- the empty case `n < ret 0`
  rcases lt_or_ge n (R.ret 0) with hn0 | h0n
  · have hnone := (uniform_tauFlat_feeds R gp aH Ng N0 AF D hR hH).1 hn0
    unfold CondFail
    have he : A ∩ {ω | ∃ i ∈ Finset.Icc 1 R.J, R.ret i - R.ret 0 ≤ R.uStop ω ∧
        (∀ i', 1 ≤ i' → i' < i → ω ∉ Bd i') ∧
        ¬ (R.legTrack Gr ω).CompareHyp
          (CM * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ + Λ))
          (R.ret i - R.ret 0)} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, i, hi, hle, -⟩
      exact hnone ω i hi hle
    rw [he, measure_empty]
    exact zero_le
  set η := η₀ / 2 with hηdef
  set τ : GridSpace (Site l) n Ωs → ℕ := uniform_tauCirc R Bd m ρ₁ η with hτdef
  obtain ⟨hτm, hτn, hτJ1, hτcap, hτact, hτband, hτfree⟩ :=
    uniform_tauCirc_feeds R gp aH Ng N0 AF D hR hH h0n Bd hBd m ρ₁ η
  have hroot := uniform_entrance_root R A tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0 low K
    (fun ω hω => (hent ω hω).1)
  have hτk : ∀ ω, R.ret 0 + τ ω ≤ R.ret R.J := fun ω => by
    have h1 : τ ω ≤ min (R.ret R.J) n - R.ret 0 := hτcap ω
    have h2 : min (R.ret R.J) n ≤ R.ret R.J := min_le_left _ _
    have h3 : R.ret 0 ≤ min (R.ret R.J) n := le_min (hret.monotone (Nat.zero_le _)) h0n
    omega
  -- the premises of the stopped comparison on the warm entrance
  have hbasic : ∀ ω ∈ A, (trackStopAt (R.legTrack Gr ω) (τ ω)).BasicHyp (1 / (R.leg 0).γ) κm κp
      (9 / 32 * ρ₁ ^ 2) (2 * (Cm + 1) ^ 2 * (2 * κp + 1) ^ 2) b B (K 0) (K 60) (τ ω) :=
    fun ω hω => uniform_stop_basic R hR hγ Gr ω (τ ω) m ρ₁ η ε tw qin εi Kf Cm ym ρ₀ b B κm κp G0
      low K ⟨hκ0, hκ14, hκp⟩ hρ₁ hym hγ1 hγ2 hlog hTJ hl2 hε3 (hτk ω)
      (fun j hj => hτact ω j hj) (fun j hj => hτband ω j hj) (hstep ω) (hent ω hω) (hroot ω hω)
      (hBase.2 ω) hlow
  have hdrift : ∀ ω ∈ A, (trackStopAt (R.legTrack Gr ω) (τ ω)).MassDrift η₀ (τ ω) := by
    intro ω _
    have h := uniform_stop_drift R Gr ω (τ ω) m ρ₁ η ε hε0 hε2
      (R.legTrack_consistent Gr gp aH Ng N0 AF D hR (hH 0) hAF0 ω).1
      (fun j hj => hτact ω j hj) (fun j hj => hτband ω j hj) (hstep ω)
    rwa [show 2 * η = η₀ by rw [hηdef]; ring] at h
  have hrets : ∀ ω ∈ A, (trackStopAt (R.legTrack Gr ω) (τ ω)).Returns (1 / (R.leg 0).γ) κm κp d₀
      Λ lam (τ ω) := by
    intro ω hω
    have hM := ((hbasic ω hω).1 (τ ω) le_rfl).2
    exact uniform_stop_returns R hret Gr ω (τ ω) m ρ₁ η κm κp d₀ Λ lam Bd hlam hsum hGr hgap
      (fun i hi hlt => hτfree ω i hi hlt) (fun j hj => hτband ω j hj)
      (fun i hi hB hE => (hRJ ω i hi hB hE).1) hM.1
  have hC := hNa l n Ωs P R Ng η₀ Λ Gr (fun j _ => lam j) τ A hR hHa hm₀ hη₀.le le_rfl hΛ0 hΛ
    hτm hτn hτJ1 hτact (fun j => measurable_const) hAm hbasic hdrift hrets
  -- the failure events of (18.4) and (6.1)
  set Gj : ℕ → Set (GridSpace (Site l) n Ωs) := fun i => {ω | ∀ (x₀ y₀ : ZMod l) (Rr : ℕ),
      ρ₁ * ellOf (R.datAt ω i (R.ret (i + 1))) ≤ Rr →
      Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr, ‖(R.datAt ω (i + 1) (R.ret (i + 1))).ν a -
        (R.datAt ω i (R.ret (i + 1))).ν a‖ ^ 2) ≤ Cj * ((rk i : ℝ) * (R.leg 0).γ) * Rr} with hGj
  have hFM := hNb l n Ωs P R Ng (1 / 8) m rk Gj A hR hHb hvol
    (fun i => uniform_jump_meas R hR gp aH Ng N0 AF D hH ρ₁ Cj rk i) (fun i ω hω => hω) hAm
    (fun ω hω => (hent ω hω).2)
  have hFD := hNc l n Ωs P R Ng Gr A hR hHc hJl hAm
  set rate := CM * (Real.sqrt (pVol l * (R.leg 0).γ) + pVol l * (R.leg 0).γ + Λ) with hrate
  set B0 : Set (GridSpace (Site l) n Ωs) :=
    {ω | ¬ (R.legTrack Gr ω).CompareHyp rate (τ ω)} with hB0
  set B1 : Set (GridSpace (Site l) n Ωs) := {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧
    j ≤ R.ret (i + 1) ∧ (∀ i' < i, ω ∈ Gj i') ∧ R.AliveTo ω i j ∧
    ¬ EmpErr (R.datAt ω i j) m ρ₁ (1 / 8 + Cs * (Real.sqrt (pVol l * (R.leg 0).γ) +
      (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ))} with hB1
  set B2 : Set (GridSpace (Site l) n Ωs) := {ω | ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧
    j ≤ R.ret (i + 1) ∧ R.AliveTo ω i j ∧ ¬ (R.legTrack Gr ω).MassDrift
      (CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ)) (j - R.ret 0)} with hB2
  set Bk : ℕ → Set (GridSpace (Site l) n Ωs) := fun k =>
    if k = 0 then B0 else if k = 1 then B1 else B2 with hBk
  have hl1 : (1 : ℝ) ≤ l := by linarith
  have hV : (4 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hU := uniform_condFail_biUnion l (gridMeasure P) A Bk (Finset.range 3) D (D - 1)
    (fun k hk => by
      have hk3 : k < 3 := Finset.mem_range.1 hk
      interval_cases k
      · exact hC
      · exact hFM
      · exact hFD) (by
      have hV0 : 0 < (l : ℝ) ^ 2 := by linarith
      rw [Finset.card_range, show -(D - 1) = 1 + -D by ring, Real.rpow_add hV0, Real.rpow_one]
      have : 0 ≤ ((l : ℝ) ^ 2) ^ (-D) := Real.rpow_nonneg hV0.le _
      push_cast
      nlinarith)
  -- the rate of (18.4) on the leg `i ≤ J`
  have hrateM : ∀ i' ≤ R.J, 1 / 8 + Cs * (Real.sqrt (pVol l * (R.leg 0).γ) +
      (∑ i'' ∈ Finset.range i', (rk i'' : ℝ)) * (R.leg 0).γ) ≤ 1 / 4 := by
    intro i' hi'
    have hs : (∑ i'' ∈ Finset.range i', (rk i'' : ℝ)) ≤ ∑ i'' ∈ Finset.range R.J, (rk i'' : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hi')
        fun _ _ _ => Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right hs hγ.le)
      (Real.sqrt (pVol l * (R.leg 0).γ))) hCs.le
    linarith
  refine uniform_condFail_mono l (gridMeasure P) hU ?_
  rintro ω hωA ⟨i, hi, hreach, hfr, hnot⟩
  obtain ⟨hi1, hiJ⟩ := Finset.mem_Icc.1 hi
  simp only [Set.mem_ofPred_eq, Finset.mem_range]
  by_cases hτi : R.ret i - R.ret 0 ≤ τ ω
  · refine ⟨0, by norm_num, ?_⟩
    simp only [hBk, ↓reduceIte, hB0, Set.mem_ofPred_eq]
    intro hCH
    exact hnot fun t ht htk => hCH t ht (htk.trans hτi)
  -- the band stop comes before the return
  have hUcap : R.uStop ω ≤ min (R.ret (R.J + 1)) n - R.ret 0 := by
    unfold LegRun.uStop
    exact firstBad_le _ _ _
  have h0i : R.ret 0 ≤ R.ret i := hret.monotone (Nat.zero_le _)
  have hiJr : R.ret i ≤ R.ret R.J := hret.monotone hiJ
  have hJJ : R.ret R.J < R.ret (R.J + 1) := hret (Nat.lt_succ_self _)
  have hin : R.ret i ≤ n := by
    have : R.ret i - R.ret 0 ≤ n - R.ret 0 := hreach.trans (hUcap.trans (by omega))
    omega
  have hflat := (uniform_tauFlat_feeds R gp aH Ng N0 AF D hR hH).2 h0n
  obtain ⟨hσ0, hσ1⟩ := (leg_tauCirc_sigma R Bd).choose_spec
  have hcirc := leg_tauCirc_lower R gp aH Ng N0 AF D hR hH h0n
    (fun ω => firstBad (fun j ω => ¬ R.ActAt ω j) (min (R.ret (R.J + 1)) n - R.ret 0) ω)
    R.uStop (uniform_tauFlat R) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) Bd
    (uniform_sigmaG R Bd) (fun ω => min (uniform_tauFlat R ω) (uniform_sigmaG R Bd ω)) hσ0 hσ1
    (fun _ => rfl) ω i hreach hfr
  have hσB : uniform_sigmaB R m ρ₁ η ω < R.ret i - R.ret 0 := by
    by_contra hge
    push Not at hge
    apply hτi
    change R.ret i - R.ret 0 ≤ min (uniform_tauFlat R ω) (min (uniform_sigmaG R Bd ω)
      (min (uniform_sigmaB R m ρ₁ η ω) (min (R.ret R.J) n - R.ret 0)))
    refine le_min (hflat.2.2.2.2 ω i hreach) (le_min ((hcirc.trans (min_le_right _ _)))
      (le_min hge ?_))
    have : R.ret i ≤ min (R.ret R.J) n := le_min hiJr hin
    omega
  have hfb := (firstBad_le_iff (fun j ω => ¬ uniform_band R m ρ₁ η j ω)
    (min (R.ret R.J) n - R.ret 0) ω (uniform_sigmaB R m ρ₁ η ω)).1 le_rfl
  rcases hfb with hcap' | ⟨j₁, hj₁σ, hj₁cap, hbad⟩
  · exfalso
    have : R.ret i ≤ min (R.ret R.J) n := le_min hiJr hin
    omega
  have hbefore : ∀ j < j₁, uniform_band R m ρ₁ η j ω := by
    intro j hj
    have hn : ¬ uniform_sigmaB R m ρ₁ η ω ≤ j := by omega
    unfold uniform_sigmaB at hn
    rw [firstBad_le_iff] at hn
    push Not at hn
    exact hn.2 j le_rfl (by omega)
  -- the band holds at node `0` on the warm entrance
  have h01 : R.ret 0 < R.ret 1 := hret Nat.zero_lt_one
  have hband0 : uniform_band R m ρ₁ η 0 ω := by
    have hE : EmpErr (R.datAt ω 0 (R.ret 0)) m ρ₁ (1 / 4) :=
      i9_empErr_mono (uniform_empErr_of_pointwise _ m ρ₁ (1 / 8) (by norm_num) (hent ω hωA).2)
        (by norm_num)
    refine ⟨?_, ?_, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
    · rw [uniform_legIdx_zero R (show R.ret 0 + 0 < R.ret 1 by omega)]
      exact hE
    · rw [uniform_legIdx_zero R (show R.ret 0 + 0 - 1 < R.ret 1 by omega)]
      exact hE
  rcases Nat.eq_zero_or_pos j₁ with hj0 | hjpos
  · subst hj0
    exact absurd hband0 hbad
  obtain ⟨p, rfl⟩ : ∃ p, j₁ = p + 1 := ⟨j₁ - 1, by omega⟩
  have hpi : R.ret 0 + (p + 1) < R.ret i := by omega
  have hpU : p + 1 < R.uStop ω := by omega
  obtain ⟨hi₂J, hi₂lo, hi₂hi⟩ := uniform_legIdx_spec R hret (k := R.ret 0 + p) (by omega)
    (by omega)
  have hal2 : R.AliveTo ω (R.legIdx (R.ret 0 + p)) (R.ret 0 + (p + 1)) := by
    have := uniform_alive_of_uStop R ω (j := p) (by omega)
    rwa [show R.ret 0 + p + 1 = R.ret 0 + (p + 1) by omega] at this
  have hpidx : R.ret 0 + (p + 1) - 1 = R.ret 0 + p := by omega
  -- the good jumps at the returns up to node `ret 0 + p + 1`
  have hGjmem : ∀ i', i' < R.J → R.ret (i' + 1) ≤ R.ret 0 + (p + 1) →
      EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (R.ret (i' + 1) - R.ret 0) - 1))
        (R.ret 0 + (R.ret (i' + 1) - R.ret 0))) m ρ₁ (1 / 4) → ω ∈ Gj i' := by
    intro i' hi'J hle hE
    have hlt : i' + 1 < i := hret.lt_iff_lt.1 (lt_of_le_of_lt hle hpi)
    exact (hRJ ω i' hi'J (hfr (i' + 1) (by omega) hlt) hE).2
  have hGjb : ∀ i', i' < R.J → R.ret (i' + 1) - R.ret 0 < p + 1 → ω ∈ Gj i' := by
    intro i' hi'J hlt
    have h1 : R.ret 0 ≤ R.ret (i' + 1) := hret.monotone (Nat.zero_le _)
    exact hGjmem i' hi'J (by omega) (hbefore _ hlt).2.1
  by_cases hE2 : EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (p + 1) - 1)) (R.ret 0 + (p + 1))) m ρ₁
    (1 / 4)
  · by_cases hE1 : EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (p + 1))) (R.ret 0 + (p + 1))) m ρ₁
      (1 / 4)
    · -- (6.1) leaves the band: the failure event of (6.1)
      refine ⟨2, by norm_num, ?_⟩
      simp only [hBk, show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte, hB2,
        Set.mem_ofPred_eq]
      refine ⟨R.legIdx (R.ret 0 + p), hi₂J, R.ret 0 + (p + 1), by omega, by omega, hal2, ?_⟩
      intro hMD
      apply hbad
      refine ⟨hE1, hE2, fun v hv hnr a => ?_⟩
      rw [show R.ret 0 + (p + 1) - R.ret 0 = p + 1 by omega] at hMD
      have hnr' : ∀ j ∈ (R.legTrack Gr ω).ret, ¬ (v < j ∧ j < p + 1) := by
        intro j hj
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hj
        exact hnr i' (Finset.mem_range.1 hi')
      have h := hMD v (p + 1) hv le_rfl hnr' a
      have hΔ : 0 ≤ gridTime (R.leg 0).g (R.ret 0 + (p + 1)) - gridTime (R.leg 0).g (R.ret 0 + v) :=
        sub_nonneg.2 (chain_time_mono _ (by omega))
      change |Real.log ((R.datAt ω (R.legIdx (R.ret 0 + (p + 1) - 1)) (R.ret 0 + (p + 1))).mass a /
          (R.datAt ω (R.legIdx (R.ret 0 + v)) (R.ret 0 + v)).mass a) +
        (gridTime (R.leg 0).g (R.ret 0 + (p + 1)) - gridTime (R.leg 0).g (R.ret 0 + v))| ≤
        CMd * (Real.sqrt (pVol l * (R.leg 0).γ) + Real.sqrt (R.leg 0).γ) *
          (1 + (gridTime (R.leg 0).g (R.ret 0 + (p + 1)) -
            gridTime (R.leg 0).g (R.ret 0 + v))) at h
      exact h.trans (mul_le_mul_of_nonneg_right hCMb (by linarith))
    · -- (9.2) fails for the step data: the failure event of (18.4) on the leg in force
      refine ⟨1, by norm_num, ?_⟩
      simp only [hBk, show (1 : ℕ) ≠ 0 by norm_num, ↓reduceIte, hB1, Set.mem_ofPred_eq]
      obtain ⟨hi₁J, hi₁lo, hi₁hi⟩ := uniform_legIdx_spec R hret (k := R.ret 0 + (p + 1))
        (by omega) (by omega)
      have hal1 : R.AliveTo ω (R.legIdx (R.ret 0 + (p + 1))) (R.ret 0 + (p + 1)) :=
        uniform_aliveTo_mono R (uniform_alive_of_uStop R ω (j := p + 1) hpU) (by omega)
      refine ⟨R.legIdx (R.ret 0 + (p + 1)), hi₁J, R.ret 0 + (p + 1), hi₁lo, hi₁hi.le,
        fun i' hi' => ?_, hal1, fun hE => hE1 (i9_empErr_mono hE (hrateM _ hi₁J))⟩
      have hi'J : i' < R.J := lt_of_lt_of_le hi' hi₁J
      have hle : R.ret (i' + 1) ≤ R.ret 0 + (p + 1) :=
        (hret.monotone (show i' + 1 ≤ R.legIdx (R.ret 0 + (p + 1)) by omega)).trans hi₁lo
      have h1 : R.ret 0 ≤ R.ret (i' + 1) := hret.monotone (Nat.zero_le _)
      rcases lt_or_eq_of_le (show R.ret (i' + 1) - R.ret 0 ≤ p + 1 by omega) with hlt | heq
      · exact hGjb i' hi'J hlt
      · refine hGjmem i' hi'J hle ?_
        rw [heq]
        exact hE2
  · -- (9.2) fails for the incoming trace: the failure event of (18.4) on the previous leg
    refine ⟨1, by norm_num, ?_⟩
    simp only [hBk, show (1 : ℕ) ≠ 0 by norm_num, ↓reduceIte, hB1, Set.mem_ofPred_eq]
    refine ⟨R.legIdx (R.ret 0 + p), hi₂J, R.ret 0 + (p + 1), by omega, by omega,
      fun i' hi' => ?_, hal2, fun hE => hE2 ?_⟩
    · have hi'J : i' < R.J := lt_of_lt_of_le hi' hi₂J
      have hle : R.ret (i' + 1) ≤ R.ret 0 + p :=
        (hret.monotone (show i' + 1 ≤ R.legIdx (R.ret 0 + p) by omega)).trans hi₂lo
      have h1 : R.ret 0 ≤ R.ret (i' + 1) := hret.monotone (Nat.zero_le _)
      exact hGjb i' hi'J (by omega)
    · rw [hpidx]
      exact i9_empErr_mono hE (hrateM _ hi₂J)

end Compare



end Anderson2D.Unif
