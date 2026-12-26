module

public import AndersonEdge.Leg.Compare

/-!
# The form, the compactness and the shells along the interval

§15.4 [sub:continuation-4]: the three goals of the spatial comparison, with constants from the low
data and the accuracies, for a tolerance `p/u` that may depend on the whole stop.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

/-! ### Three exceptional events, and the sizes -/

/-- The union of three events of conditional probability `e^{−(D+2)p}`, `p ≥ 1`. -/
private theorem spatialLeg_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p D : ℝ}
    (hp : 1 ≤ p) {A S S₁ S₂ S₃ : Set Ω} (h1 : CondFailP μ p A S₁ (D + 2))
    (h2 : CondFailP μ p A S₂ (D + 2)) (h3 : CondFailP μ p A S₃ (D + 2))
    (hS : ∀ ω ∈ A, ω ∈ S → ω ∈ S₁ ∨ ω ∈ S₂ ∨ ω ∈ S₃) : CondFailP μ p A S D := by
  unfold CondFailP at h1 h2 h3 ⊢
  have hsub : A ∩ S ⊆ A ∩ S₁ ∪ A ∩ S₂ ∪ A ∩ S₃ := by
    rintro ω ⟨hA, h⟩
    rcases hS ω hA h with h | h | h
    exacts [Or.inl (Or.inl ⟨hA, h⟩), Or.inl (Or.inr ⟨hA, h⟩), Or.inr ⟨hA, h⟩]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    (measure_union_le _ _) le_rfl).trans ((add_le_add (add_le_add h1 h2) h3).trans ?_)))
  simp only [← add_mul]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  have he : 3 ≤ Real.exp (2 * p) := by
    have := Real.add_one_le_exp (2 * p); linarith
  have e1 : Real.exp (-(D * p)) = Real.exp (-((D + 2) * p)) * Real.exp (2 * p) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1]
  nlinarith [Real.exp_pos (-((D + 2) * p))]

section Interval

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The hypotheses along the interval at a larger `ε`, a smaller `N₀` and another power `D′` with
`D′ + 2 ≤ A_F + 4`. -/
private theorem spatialLeg_run_change {c : LegLow} {gp : GuardPar} {η ε ε' N0 N AF D D' : ℝ}
    {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ} (hε : ε ≤ ε') (hN : N ≤ N0)
    (hD : D' + 2 ≤ AF + 4) (h : LegRun c gp η ε N0 AF D L τ) :
    LegRun c gp η ε' N AF D' L τ := by
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx, hcap, hxN⟩ := id h.adm.grid
  have hu : 0 ≤ L.uSize := (one_div_pos.2 hγ).le
  have hp : 0 ≤ L.p := zero_le_one.trans h.adm.one_le_p
  have h1 := mul_le_mul_of_nonneg_right hε hp
  have hNg : 1 ≤ L.Ng := (i9_probeSizes h.adm.grid).1
  have hcap' : truncCap (Fintype.card (Site l)) n L.Ng (max (D' + 2) (AF + 4)) ≤ L.x := by
    refine le_trans (i9_truncCap_mono _ _ hNg ?_) hcap
    exact (max_le hD le_rfl).trans (le_max_right _ _)
  exact { h with adm := { h.adm with
    grid := ⟨hγ, hγ1, hγl, hN.trans hN0, hlN, hmesh, hx, hcap', hxN⟩
    p_small := h.adm.p_small.trans (mul_le_mul_of_nonneg_right hε hu)
    log_small := h.adm.log_small.trans h1
    bi_small := ⟨h.adm.bi_small.1, h.adm.bi_small.2.trans h1⟩
    bs_small := ⟨h.adm.bs_small.1, h.adm.bs_small.2.trans h1⟩
    ei_small := ⟨h.adm.ei_small.1, h.adm.ei_small.2.trans hε⟩ } }

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A run that is alive at `j` is alive at every earlier index. -/
private theorem spatialLeg_alive (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) {i j : ℕ}
    (hij : i ≤ j) (h : (r.st ω j).1 = true) : (r.st ω i).1 = true := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    refine ih ?_
    by_contra hc
    have e : r.st ω (j + 1) = (false, (r.st ω j).2) := ite_eq_right fun h' => hc h'.1
    rw [e] at h
    exact Bool.false_ne_true h

/-- `p/u ≤ w²` when `ε ≤ w²`. -/
private theorem spatialLeg_small {c : LegLow} {ε N0 AF D w : ℝ} (L : Leg l n Ωs)
    (h : L.Adm c ε N0 AF D) (hw : 0 ≤ w) (hε : ε ≤ w ^ 2) : Real.sqrt (L.p / L.uSize) ≤ w := by
  have hu : 0 < L.uSize := one_div_pos.2 h.grid.1
  rw [Real.sqrt_le_left hw, div_le_iff₀ hu]
  exact h.p_small.trans (mul_le_mul_of_nonneg_right hε hu.le)

end Interval

/-- An estimate that follows, for `ε ≤ ε₀` and `A_F ≥ 0`, from three estimates at the failure power
`D + 2` by a deterministic argument at one node. -/
private theorem spatialLeg_fails {c : LegLow} {gp : GuardPar} {η D ε₀ : ℝ}
    {bad bad₁ bad₂ bad₃ : ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (_ : Leg l n Ωs) (_ : GridSpace (Site l) n Ωs) (_ : ℕ), Prop}
    (hε₀ : 0 < ε₀) (hD : 0 < D)
    (h₁ : LegFails c gp η (D + 2) (fun _ _ _ _ _ _ _ => True) bad₁)
    (h₂ : LegFails c gp η (D + 2) (fun _ _ _ _ _ _ _ => True) bad₂)
    (h₃ : LegFails c gp η (D + 2) (fun _ _ _ _ _ _ _ => True) bad₃)
    (hdet : ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (L : Leg l n Ωs) (τ : GridSpace (Site l) n Ωs → ℕ) (ε N0 AF : ℝ), 0 < ε → ε ≤ ε₀ → 0 ≤ AF →
      LegRun c gp η ε N0 AF D L τ → ∀ ω ∈ L.A, ∀ j ≤ τ ω,
      (∀ i ≤ j, ¬ bad₁ l n Ωs L ω i) → (∀ i ≤ j, ¬ bad₂ l n Ωs L ω i) →
      (∀ i ≤ j, ¬ bad₃ l n Ωs L ω i) → ¬ bad l n Ωs L ω j) :
    LegFails c gp η D (fun _ _ _ _ _ _ _ => True) bad := by
  obtain ⟨ε1, hε1, A1, H1⟩ := h₁
  obtain ⟨ε2, hε2, A2, H2⟩ := h₂
  obtain ⟨ε3, hε3, A3, H3⟩ := h₃
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min ε₀ (min ε1 (min ε2 ε3)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min hε₀ (lt_min hε1 (lt_min hε2 hε3))
  have e0 : ε ≤ ε₀ := hε ▸ min_le_left _ _
  have e1 : ε ≤ ε1 := hε ▸ (min_le_right _ _).trans (min_le_left _ _)
  have e2 : ε ≤ ε2 := hε ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : ε ≤ ε3 := hε ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, hε0, max (max A1 A2) (max A3 D), fun AF hAF => ?_⟩
  obtain ⟨N1, H1⟩ := H1 AF (((le_max_left _ _).trans (le_max_left _ _)).trans hAF)
  obtain ⟨N2, H2⟩ := H2 AF (((le_max_right _ _).trans (le_max_left _ _)).trans hAF)
  obtain ⟨N3, H3⟩ := H3 AF (((le_max_left _ _).trans (le_max_right _ _)).trans hAF)
  have hDAF : D ≤ AF := ((le_max_right _ _).trans (le_max_right _ _)).trans hAF
  have hDA : D + 2 + 2 ≤ AF + 4 := by linarith
  refine ⟨max N1 (max N2 N3), fun l _ n Ωs _ P _ L τ h _ => ?_⟩
  have b1 := H1 l n Ωs P L τ (spatialLeg_run_change e1 (le_max_left _ _) hDA h) trivial
  have b2 := H2 l n Ωs P L τ
    (spatialLeg_run_change e2 ((le_max_left _ _).trans (le_max_right _ _)) hDA h) trivial
  have b3 := H3 l n Ωs P L τ
    (spatialLeg_run_change e3 ((le_max_right _ _).trans (le_max_right _ _)) hDA h) trivial
  refine spatialLeg_union (gridMeasure P) h.adm.one_le_p b1 b2 b3 fun ω hωA hω => ?_
  obtain ⟨hωH, j, hjτ, halive, hbad⟩ := hω
  by_contra hno
  obtain ⟨n1, hno⟩ := not_or.1 hno
  obtain ⟨n2, n3⟩ := not_or.1 hno
  have hal : ∀ i ≤ j, (L.st ω i).1 = true := fun i hi => spatialLeg_alive L.toRun ω hi halive
  exact hdet l n Ωs L τ ε _ AF hε0 e0 (hD.le.trans hDAF) h ω hωA j hjτ
    (fun i hi hb => n1 ⟨hωH, i, hi.trans hjτ, hal i hi, hb⟩)
    (fun i hi hb => n2 ⟨hωH, i, hi.trans hjτ, hal i hi, hb⟩)
    (fun i hi hb => n3 ⟨hωH, i, hi.trans hjτ, hal i hi, hb⟩) hbad

/-! ### The path of the data along one interval -/

section Path

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs)

/-- The data of the path at the node `j` are the masses and the kernel of the state. -/
private theorem spatialLeg_dat (j : ℕ) :
    (L.track ω).dat j = Spatial.SpatialData.ofResp (L.dat ω j) := by
  simp only [Leg.track, Spatial.respTrack, Spatial.famDat, Spatial.famSt, Run.dat, Run.st,
    Run.guard, Run.t]

/-- The incoming trace of the path is the step data. -/
private theorem spatialLeg_pre (j : ℕ) :
    (L.track ω).pre j = Spatial.SpatialData.ofResp (L.dat ω j) := by
  simp only [Leg.track, Spatial.respTrack, Spatial.famDat, Spatial.famSt, Run.dat, Run.st,
    Run.guard, Run.t]

/-- The node times of the path. -/
private theorem spatialLeg_time (j : ℕ) : (L.track ω).s j = L.t j := by
  simp only [Leg.track, Spatial.respTrack, Run.t]

/-- The path has no returns. -/
private theorem spatialLeg_ret : (L.track ω).ret = ∅ := by
  simp only [Leg.track, Spatial.respTrack]

/-- Without returns the incoming trace is the step data at every node. -/
private theorem spatialLeg_consistent : (L.track ω).Consistent := fun j _ => by
  rw [spatialLeg_pre, spatialLeg_dat]

/-- Without returns the hypotheses on the returns hold with `Λ = 0`. -/
private theorem spatialLeg_returns (m κm κp d₀ : ℝ) (j : ℕ) :
    (L.track ω).Returns m κm κp d₀ 0 (fun _ => 0) j := by
  unfold Spatial.Track.Returns
  rw [spatialLeg_ret]
  simp

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The length of the state data is `ℓ_s = ue^{s/2}`. -/
private theorem spatialLeg_ellOf (hγ : 0 < L.γ) (j : ℕ) :
    ellOf (L.dat ω j) = Spatial.ellAt L.uSize (L.t j) := by
  simp only [Run.dat, Spatial.empiricalLineRun_ellOf (L.H0 ω) L.E hγ, Leg.uSize]

/-- The moments of the path are the moments `J_k` of the state. -/
private theorem spatialLeg_jmom (hγ : 0 < L.γ) (j k : ℕ) :
    ((L.track ω).dat j).Jmom (Spatial.ellAt L.uSize (L.t j)) k = (L.dat ω j).J k := by
  have hsqh : Real.sqrt (L.dat ω j).h = 1 / Spatial.ellAt L.uSize (L.t j) := by
    simp only [Run.dat, Spatial.empiricalStep_sqrt_h (L.H0 ω) L.E hγ, Leg.uSize]
  rw [spatialLeg_dat]
  unfold Spatial.SpatialData.Jmom RespData.J
  refine iSup_congr fun a => Finset.sum_congr rfl fun b _ => ?_
  simp only [Spatial.SpatialData.ofResp, Matrix.of_apply, Spatial.SpatialData.rho, RespData.rho,
    hsqh]
  ring

/-- (15.6) [eq:F1] between all nodes up to `j`, with a tolerance at most `η`, gives the drift of the
masses of the path. -/
private theorem spatialLeg_drift {e η : ℝ} (he : e ≤ η) {j : ℕ}
    (hp : ∀ w ≤ j, ∀ i ≤ w, MassPair (L.dat ω i) (L.dat ω w) (L.t i) (L.t w) e) :
    (L.track ω).MassDrift η j := by
  intro v w hvw hwj _ a
  have h1 := hp w hwj v hvw.le a
  have h2 : L.t v ≤ L.t w := chain_time_mono L.g (by omega)
  rw [spatialLeg_pre, spatialLeg_dat, spatialLeg_time, spatialLeg_time]
  simp only [Spatial.SpatialData.ofResp]
  exact h1.trans (mul_le_mul_of_nonneg_right he (by linarith))

/-- The node times of the path increase strictly, by steps of length at most one. -/
private theorem spatialLeg_steps {c : LegLow} {gp : GuardPar} {η ε N0 AF D : ℝ}
    {τ : GridSpace (Site l) n Ωs → ℕ} (h : LegRun c gp η ε N0 AF D L τ) (hAF : 0 ≤ AF) {j : ℕ}
    (hj : j ≤ L.nT) :
    (∀ i < j, (L.track ω).s i < (L.track ω).s (i + 1)) ∧
      ∀ i < j, (L.track ω).s (i + 1) - (L.track ω).s i ≤ 1 := by
  have key : ∀ i < j, L.t i < L.t (i + 1) ∧ L.t (i + 1) - L.t i ≤ 1 := by
    intro i hi
    have hn := h.adm.nodes
    obtain ⟨k, hk⟩ : ∃ k : Fin n, (k : ℕ) = L.k₀ + i := ⟨⟨L.k₀ + i, by omega⟩, rfl⟩
    have e1 : L.t i = L.g.time k.castSucc := by
      unfold Run.t gridTime
      refine congrArg L.g.time (Fin.ext ?_)
      simp only [Fin.val_castSucc, hk]
      exact min_eq_left (by omega)
    have e2 : L.t (i + 1) = L.g.time k.succ := by
      unfold Run.t gridTime
      refine congrArg L.g.time (Fin.ext ?_)
      simp only [Fin.val_succ, hk]
      exact min_eq_left (by omega)
    rw [e1, e2]
    refine ⟨L.g.strictMono Fin.castSucc_lt_succ, ?_⟩
    have hNg : 1 ≤ L.Ng := (i9_probeSizes h.adm.grid).1
    obtain ⟨-, -, -, -, -, hmesh, -⟩ := h.adm.grid
    have h1 : L.g.time k.succ - L.g.time k.castSucc ≤ L.g.mesh :=
      le_ciSup (f := fun k : Fin n => L.g.time k.succ - L.g.time k.castSucc)
        (Set.finite_range _).bddAbove k
    exact h1.trans (le_trans hmesh (Real.rpow_le_one_of_one_le_of_nonpos hNg (by linarith)))
  simp only [spatialLeg_time]
  exact ⟨fun i hi => (key i hi).1, fun i hi => (key i hi).2⟩

end Path

/-! ### Facts on one state and on finite lists -/

section State

variable {l : ℕ} [NeZero l]

/-- The masses of the data of a state are the masses of the state. -/
private theorem spatialLeg_ofResp_c (d : RespData l) :
    (Spatial.SpatialData.ofResp d).c = d.mass := by
  simp only [Spatial.SpatialData.ofResp]

/-- Markov data of a state give `c > 0`, `∑_b P_ab = 1` and a symmetric `D`. -/
private theorem spatialLeg_markov (d : RespData l)
    (h : (Spatial.SpatialData.ofResp d).IsMarkov) :
    (∀ a, 0 < d.mass a) ∧ (∀ a, ∑ b, d.P a b = 1) ∧ ∀ a b, d.D a b = d.D b a := by
  obtain ⟨h1, h2, -, h4⟩ := h
  rw [spatialLeg_ofResp_c] at h1
  refine ⟨h1, fun a => ?_, fun a b => ?_⟩
  · refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (h4 a)
    simp only [Spatial.SpatialData.ofResp, of_apply, RespData.P]
    ring
  · have := congrFun (congrFun h2 b) a
    simpa only [Matrix.transpose_apply, Spatial.SpatialData.ofResp, of_apply] using this

/-- A state with `ℓ_s > 0` has `h > 0`. -/
private theorem spatialLeg_h_pos (d : RespData l) (h : 0 < ellOf d) : 0 < d.h := by
  unfold ellOf at h
  exact Real.sqrt_pos.1 (one_div_pos.1 h)

/-- The cell form of nonnegative masses is nonnegative. -/
private theorem spatialLeg_form_nonneg (G : Spatial.CellGrid l) (c : Site l → ℝ)
    (hc : ∀ a, 0 ≤ c a) (f : Site l → ℝ) : 0 ≤ G.form c f := by
  unfold Spatial.CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- The two bounds of the compactness, each from its own constants, with a larger `C_ε` and a
larger radius. -/
private theorem spatialLeg_compact_mono {d : RespData l} {G : Spatial.CellGrid l}
    {ε C C₂ C' ω ω₁ R₁ R₂ R' : ℝ} (h1 : Compact d G ε C ω₁ R₁) (h2 : Compact d G ε C₂ ω R₂)
    (hC : C ≤ C') (hR : R₂ ≤ R') : Compact d G ε C' ω R' :=
  ⟨fun f => (h1.1 f).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hC
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))), fun R hR' => h2.2 R (hR.trans hR')⟩

end State

/-- A positive function on a finite set has a positive lower bound there. -/
private theorem spatialLeg_inf (W : Finset ℝ) (f : ℝ → ℝ) (hf : ∀ w ∈ W, 0 < f w) :
    ∃ e : ℝ, 0 < e ∧ ∀ w ∈ W, e ≤ f w := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨e, he, h⟩ := ih fun w hw => hf w (Finset.mem_insert_of_mem hw)
    refine ⟨min (f a) e, lt_min (hf a (Finset.mem_insert_self _ _)) he, fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    exacts [min_le_left _ _, (min_le_right _ _).trans (h w hw)]

/-! ### The form, the compactness and the shells -/

/-- §15.4 [sub:continuation-4]: `E_s(f) ≍ 𝒟_{c_s,s}(f)` on every partition with sides in
`[ℓ/4, 4ℓ]`. -/
theorem leg_form (c : LegLow) (hc : c.Ok) : ∃ bf Bf : ℝ, 0 < bf ∧ bf ≤ Bf ∧
    ∀ gp : GuardPar, 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac → ∀ η D : ℝ,
      0 < η ∧ η ≤ 1 / 8 → 0 < D →
      LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun l _ _ _ _ L ω j =>
        ¬ ∀ Gr : Spatial.CellGrid l, Gr.Comparable (1 / 4) 4 (ellOf (L.dat ω j)) →
          FormBounds (L.dat ω j) Gr bf Bf := by
  obtain ⟨mlo, mhi, κm, κp, hmlo, hmhi, hκm, hκm1, hκp, H⟩ := leg_basic c hc
  obtain ⟨b, B, η₀, Λ₀, hb, -, -, hΛ₀, HF⟩ := Spatial.spatial_formEquiv κm κp mlo mhi c.b c.B
    (c.K 0) (c.K 60) 1 ⟨hκm, hκm1, hκp⟩ ⟨hmlo, hmhi⟩ hc.form one_pos
  obtain ⟨Cg, hCg, HG⟩ := Spatial.spatial_changeGrid κm κp mlo mhi ⟨hκm, by linarith⟩
    ⟨hmlo, hmhi⟩
  refine ⟨min b (c.b / Cg), max (max B (c.B * Cg)) (min b (c.b / Cg)),
    lt_min hb (div_pos hc.form.1 hCg), le_max_right _ _, fun gp hgp η D hη hD => ?_⟩
  have hD2 : 0 < D + 2 := by linarith
  obtain ⟨CD, hCD, Hp⟩ := leg_pair c hc gp hgp η (D + 2) hD2
  have hw : 0 < 1 / (8 * CD) := by positivity
  refine spatialLeg_fails (ε₀ := min (1 / 2) ((1 / (8 * CD)) ^ 2))
    (lt_min (by norm_num) (pow_pos hw 2)) hD (H gp hgp η (D + 2) hη hD2)
    (leg_accuracy c hc gp hgp η (D + 2) (1 / 4) hη hD2 (by norm_num)) Hp
    fun l _ n Ωs _ L τ ε N0 AF hε hε₀ hAF h ω hωA j hjτ hbasic hacc hpair hbad =>
      hbad fun Gr hGr f => ?_
  have hγ := h.adm.grid.1
  obtain ⟨hu1, -, hel⟩ := Leg.sizes hε L h.adm
  have hu2 : 2 ≤ L.uSize := by
    refine le_trans ?_ hu1
    rw [le_div_iff₀ hε]
    linarith [hε₀.trans (min_le_left _ _)]
  have hjT := hjτ.trans (h.le_nT ω)
  have hℓ := hu2.trans (hel 0 j (Nat.zero_le _) hjT).2.2.2.1
  rw [spatialLeg_ellOf L ω hγ] at hGr
  have hGr' : Gr.Comparable κm κp (Spatial.ellAt L.uSize (L.t j)) :=
    i9_comp_mono Gr (by linarith) hκm1 hκp hGr
  have hbas := not_not.1 (hbasic j le_rfl)
  have hm : ∀ a, 0 < (L.dat ω j).mass a := by
    have h1 := (hbas.1 j le_rfl).1
    rw [spatialLeg_dat] at h1
    exact (spatialLeg_markov _ h1).1
  have hF0 := spatialLeg_form_nonneg Gr _ (fun a => (hm a).le) f
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · obtain ⟨-, hmassB, -, -, ⟨G1, hG1, hform⟩, -⟩ := hbas
    have hcells : ∀ G : Spatial.CellGrid l,
        G.Comparable κm κp (Spatial.ellAt L.uSize (L.t 0)) → ∀ I,
        mlo ≤ G.cellMass (L.dat ω 0).mass I ∧ G.cellMass (L.dat ω 0).mass I ≤ mhi := by
      intro G hG I
      have h1 := hmassB 0 le_rfl G (by rw [spatialLeg_time]; exact hG) I
      rw [spatialLeg_dat, spatialLeg_ofResp_c] at h1
      exact ⟨h1.1, h1.2.1⟩
    rw [spatialLeg_time] at hG1
    have h1 := hform f
    rw [spatialLeg_dat, spatialLeg_ofResp_c, i9_lap_energy _ hm] at h1
    have h2 := (HG l _ _ Gr G1 hm (by linarith) hGr' hG1 (hcells Gr hGr') (hcells G1 hG1) f).1
    have h3 := (HG l _ _ G1 Gr hm (by linarith) hG1 hGr' (hcells G1 hG1) (hcells Gr hGr') f).1
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hF0) (le_trans ?_ h1.1)
      rw [div_mul_eq_mul_div, div_le_iff₀ hCg, mul_assoc, mul_comm _ Cg]
      exact mul_le_mul_of_nonneg_left h2 hc.form.1.le
    · have hB0 : 0 ≤ c.B := hc.form.1.le.trans hc.form.2
      refine le_trans h1.2 (le_trans (mul_le_mul_of_nonneg_left h3 hB0) ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hF0
  · have hst := spatialLeg_steps L ω h hAF hjT
    have htol : CD * Real.sqrt (L.p / L.uSize) ≤ 1 / 4 := by
      have h1 := spatialLeg_small L h.adm hw.le (hε₀.trans (min_le_right _ _))
      refine (mul_le_mul_of_nonneg_left h1 hCD.le).trans ?_
      rw [show CD * (1 / (8 * CD)) = 1 / 8 by field_simp]
      norm_num
    have h1 := HF l (L.track ω) L.uSize (1 / 4) 0 (1 / 4) (fun _ => 0) j
      (spatialLeg_consistent L ω) hj0 hst.1 hst.2 hbas (by norm_num)
      (Or.inr ⟨spatialLeg_ret L ω, le_rfl⟩)
      (spatialLeg_drift L ω htol fun w hw => not_not.1 (hpair w hw)) le_rfl hΛ₀.le
      (spatialLeg_returns L ω _ _ _ _ _) (by norm_num) (by norm_num) (not_not.1 (hacc j le_rfl))
      Gr (by rw [spatialLeg_time]; exact hGr') f
    rw [spatialLeg_pre, spatialLeg_ofResp_c, i9_lap_energy _ hm] at h1
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hF0).trans h1.1, h1.2.trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hF0)⟩

/-- §15.4 [sub:continuation-4]: the compactness of `P_s` at the accuracy `1/24` and the tail bounds
on a finite list of accuracies. -/
theorem leg_compact (c : LegLow) (hc : c.Ok) : ∃ (Cε : ℝ) (Rst : ℝ → ℝ), 0 < Cε ∧
    (∀ w, 1 ≤ Rst w) ∧ ∀ gp : GuardPar, 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac →
      ∀ (η D : ℝ) (W : Finset ℝ), 0 < η ∧ η ≤ 1 / 8 → 0 < D → (∀ w ∈ W, 0 < w) →
      LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
        j ≤ L.nT ∧ ¬ ∀ w ∈ W, Compact (L.dat ω j) (L.Gs j) (1 / 24) Cε w (Rst w) := by
  obtain ⟨mlo, mhi, κm, κp, hmlo, hmhi, hκm, hκm1, hκp, H⟩ := leg_basic c hc
  have hκκ : 0 < κm ∧ κm ≤ κp := ⟨hκm, by linarith⟩
  obtain ⟨Cξ, hCξ, HC⟩ := Spatial.spatial_compact_resp κm κp mlo mhi c.b c.B (c.K 0) (c.K 60) 1
    (1 / 24) ⟨hκm, hκm1, hκp⟩ ⟨hmlo, hmhi⟩ hc.form one_pos (by norm_num)
  choose Rs e0 η0 Λ0 he0 hη0 hΛ0 HC using fun w : {w : ℝ // 0 < w} => HC w.val w.property
  choose Ci Ri _ _ HI using fun w : {w : ℝ // 0 < w} =>
    flow_compactInit κm κp mlo mhi (c.K 0) (c.K 60) ((2 / κm + 2) ^ 2 * mhi) hκκ ⟨hmlo, hmhi⟩
      (1 / 24) w.val (by norm_num) w.property
  refine ⟨max Cξ (Ci ⟨1, one_pos⟩),
    fun w => if h : 0 < w then max (max (Rs ⟨w, h⟩) (Ri ⟨w, h⟩)) 1 else 1,
    lt_max_of_lt_left hCξ, fun w => ?_, fun gp hgp η D W hη hD hW => ?_⟩
  · dsimp only
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  have hD2 : 0 < D + 2 := by linarith
  obtain ⟨e, he, heW⟩ := spatialLeg_inf W (fun w => if h : 0 < w then e0 ⟨w, h⟩ else 1)
    fun w hw => by rw [dite_eq_left (hW w hw)]; exact he0 _
  obtain ⟨t, ht, htW⟩ := spatialLeg_inf W (fun w => if h : 0 < w then η0 ⟨w, h⟩ else 1)
    fun w hw => by rw [dite_eq_left (hW w hw)]; exact hη0 _
  obtain ⟨CD, hCD, Hp⟩ := leg_pair c hc gp hgp η (D + 2) hD2
  have hw : 0 < t / CD := div_pos ht hCD
  refine spatialLeg_fails (ε₀ := min (1 / 2) ((t / CD) ^ 2))
    (lt_min (by norm_num) (pow_pos hw 2)) hD (H gp hgp η (D + 2) hη hD2)
    (leg_accuracy c hc gp hgp η (D + 2) e hη hD2 he) Hp
    fun l _ n Ωs _ L τ ε N0 AF hε hε₀ hAF h ω hωA j hjτ hbasic hacc hpair hbad =>
      hbad.2 fun w hwW => ?_
  have hjT := hbad.1
  have hw0 := hW w hwW
  dsimp only
  rw [dite_eq_left hw0]
  have hγ := h.adm.grid.1
  obtain ⟨hu1, -, hel⟩ := Leg.sizes hε L h.adm
  have hu2 : 2 ≤ L.uSize := by
    refine le_trans ?_ hu1
    rw [le_div_iff₀ hε]
    linarith [hε₀.trans (min_le_left _ _)]
  have hℓ := hu2.trans (hel 0 j (Nat.zero_le _) hjT).2.2.2.1
  have hG : (L.Gs j).Comparable κm κp (ellOf (L.dat ω j)) := by
    rw [spatialLeg_ellOf L ω hγ]
    exact i9_comp_mono (L.Gs j) (by linarith) (by linarith) (by linarith) (h.adm.cells j hjT)
  have hh : 0 < (L.dat ω j).h :=
    spatialLeg_h_pos _ (by rw [spatialLeg_ellOf L ω hγ]; linarith)
  have hbas := not_not.1 (hbasic j le_rfl)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · obtain ⟨hM, hmassB, -, -, -, hJ0, hJ60⟩ := hbas
    have h1 := (hM 0 le_rfl).1
    rw [spatialLeg_dat] at h1
    obtain ⟨hm, hP, hDs⟩ := spatialLeg_markov _ h1
    have hℓ1 : 1 ≤ ellOf (L.dat ω 0) := by
      rw [spatialLeg_ellOf L ω hγ]; linarith
    have hcells : ∀ I, mlo ≤ (L.Gs 0).cellMass (L.dat ω 0).mass I ∧
        (L.Gs 0).cellMass (L.dat ω 0).mass I ≤ mhi := by
      intro I
      have h2 := hmassB 0 le_rfl (L.Gs 0)
        (by rw [spatialLeg_time, ← spatialLeg_ellOf L ω hγ]; exact hG) I
      rw [spatialLeg_dat, spatialLeg_ofResp_c] at h2
      exact ⟨h2.1, h2.2.1⟩
    have hcap := massCap_of_cells κm κp mhi hκκ (hmlo.le.trans hmhi) l (L.dat ω 0) (L.Gs 0) hm hh
      hℓ1 hG fun I => (hcells I).2
    rw [spatialLeg_time, spatialLeg_jmom L ω hγ] at hJ0 hJ60
    exact spatialLeg_compact_mono
      (HI ⟨1, one_pos⟩ l _ _ hm hP hDs hℓ1 hG hcells hcap hJ0 hJ60)
      (HI ⟨w, hw0⟩ l _ _ hm hP hDs hℓ1 hG hcells hcap hJ0 hJ60)
      (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _))
  · have hst := spatialLeg_steps L ω h hAF hjT
    have htol : CD * Real.sqrt (L.p / L.uSize) ≤ η0 ⟨w, hw0⟩ := by
      have h1 := spatialLeg_small L h.adm hw.le (hε₀.trans (min_le_right _ _))
      have h2 := htW w hwW
      rw [dite_eq_left hw0] at h2
      refine (mul_le_mul_of_nonneg_left h1 hCD.le).trans (le_trans (le_of_eq ?_) h2)
      field_simp
    have heV := heW w hwW
    rw [dite_eq_left hw0] at heV
    have h1 := HC ⟨w, hw0⟩ l (L.track ω) L.uSize (η0 ⟨w, hw0⟩) 0 e (fun _ => 0) j
      (spatialLeg_consistent L ω) hj0 hst.1 hst.2 hbas (hη0 _).le le_rfl
      (spatialLeg_drift L ω htol fun w hw => not_not.1 (hpair w hw)) le_rfl (hΛ0 _).le
      (spatialLeg_returns L ω _ _ _ _ _) he.le heV (not_not.1 (hacc j le_rfl)) (L.dat ω j)
      (spatialLeg_pre L ω j).symm hh (by rw [spatialLeg_ellOf L ω hγ, spatialLeg_time]) (L.Gs j) hG
    exact spatialLeg_compact_mono h1 h1 (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_left _ _))

/-- §15.5 [sub:continuation-5]: the shell bounds of `P_s` from `J_j ≤ K`, for all orders and all
`K`. -/
theorem leg_shell (c : LegLow) (hc : c.Ok) : ∃ Csh : ℕ → ℝ, (∀ i, 0 < Csh i) ∧
    ∀ gp : GuardPar, 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac → ∀ η D : ℝ,
      0 < η ∧ η ≤ 1 / 8 → 0 < D →
      LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
        ¬ ∀ (i : ℕ) (K : ℝ), 0 < K → (L.dat ω j).J i ≤ K → Shell (L.dat ω j) (Csh i) i K := by
  obtain ⟨bf, Bf, hbf, hbB, HF⟩ := leg_form c hc
  obtain ⟨mlo, mhi, κm, κp, hmlo, hmhi, -, hκm1, hκp, H⟩ := leg_basic c hc
  obtain ⟨C, hC, HS⟩ := Spatial.spatial_shell_resp (1 / 4) 4 mlo mhi bf Bf
    ⟨by norm_num, le_rfl, le_rfl⟩ ⟨hmlo, hmhi⟩ ⟨hbf, hbB⟩
  refine ⟨fun _ => C, fun _ => hC, fun gp hgp η D hη hD => ?_⟩
  have hD2 : 0 < D + 2 := by linarith
  refine spatialLeg_fails (ε₀ := 1 / 2) (by norm_num) hD (H gp hgp η (D + 2) hη hD2)
    (HF gp hgp η (D + 2) hη hD2) (HF gp hgp η (D + 2) hη hD2)
    fun l _ n Ωs _ L τ ε N0 AF hε hε₀ _ h ω _ j hjτ hbasic hform _ hbad =>
      hbad fun i K hK hJ => ?_
  have hγ := h.adm.grid.1
  obtain ⟨hu1, -, hel⟩ := Leg.sizes hε L h.adm
  have hu2 : 2 ≤ L.uSize := by
    refine le_trans ?_ hu1
    rw [le_div_iff₀ hε]
    linarith
  have hjT := hjτ.trans (h.le_nT ω)
  obtain ⟨-, -, -, hℓu, hℓl⟩ := hel 0 j (Nat.zero_le _) hjT
  have hℓ := hu2.trans hℓu
  have hℓ2 : 2 ≤ ellOf (L.dat ω j) := by rw [spatialLeg_ellOf L ω hγ]; exact hℓ
  have hbas := not_not.1 (hbasic j le_rfl)
  have hmk := (hbas.1 j le_rfl).1
  rw [spatialLeg_dat] at hmk
  refine HS l (L.dat ω j) (spatialLeg_h_pos _ (by linarith)) hmk hℓ2
    (by rw [spatialLeg_ellOf L ω hγ]; exact hℓl) (fun G hG => ⟨fun I => ?_, ?_⟩) i K hK.le hJ
  · rw [spatialLeg_ellOf L ω hγ] at hG
    have h1 := hbas.2.1 j le_rfl G
      (by rw [spatialLeg_time]; exact i9_comp_mono G (by linarith) hκm1 hκp hG) I
    rw [spatialLeg_dat, spatialLeg_ofResp_c] at h1
    exact ⟨h1.1, h1.2.1⟩
  · exact not_not.1 (hform j le_rfl) G hG

end AndersonEdge
