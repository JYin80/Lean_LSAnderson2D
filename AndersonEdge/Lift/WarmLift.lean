module

public import AndersonEdge.Lift.Compare
public import AndersonEdge.Lift.Entrance

/-!
# The endpoint comparison lemma

§23.1 [sub:warm-lift-1], Lemma 21 [lem:warm-lift]: the ranges after the comparison from those of the
edge family, the event of the two endpoint potentials with its failure `e^{−a₀T}`, on which every
residual and root of the primed grid lifts, and the direct mesh.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- `u^{40} ≤ e^{4√u}` for large `u`, the lower bound of the scaled side in §23.1
[sub:warm-lift-1]. -/
private lemma warm_side : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → u ^ 40 ≤ Real.exp (4 * Real.sqrt u) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 10 by norm_num)
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max u₀ 1, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith [(le_max_right u₀ 1).trans hu]
  have h1 := (le_abs_self _).trans (hu₀ u ((le_max_left _ _).trans hu))
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg u)] at h1
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hu0]
  refine Real.exp_le_exp.2 ?_
  push_cast
  linarith

/-- `0 ≤ d ≤ h²` on an edge grid with `h ≤ 1`, from (23.10) [eq:G49] on two equal grids. -/
private lemma warm_energy {u T M d h : ℝ} (hu : 1 ≤ u) (hT : 0 < T) (hg : EdgeGrid u T M d h)
    (h0 : 0 < h) (h1 : h ≤ 1) : 0 ≤ d ∧ d ≤ h ^ 2 := by
  have H := (lift_scalar hu hT hg hg le_rfl h1).2.2.2.2
  rw [div_le_one (pow_pos h0 2)] at H
  exact ⟨hg.nonneg, H⟩

/-- Every fiber of the identity has one site. -/
private lemma warm_card {l : ℕ} [NeZero l] (b : Site l) :
    fibreCard (id : ZMod l → ZMod l) b = 1 := by
  unfold fibreCard fibreSite
  rw [Finset.card_eq_one]
  exact ⟨b, by ext x; simp⟩

/-- The lifted residual of (23.3) [eq:G42] along the identity is the residual. -/
private lemma warm_resid {l : ℕ} [NeZero l] {nl : ℕ} (D : Fin nl → Matrix (Site l) (Site l) ℂ)
    (q : Site l → ℝ) : residSum (fun j => liftMat (id : ZMod l → ZMod l) (D j)) (liftDiag id q) =
      residSum D q := by
  have hU : liftU (id : ZMod l → ZMod l) = (1 : Matrix (Site l) (Site l) ℂ) := by
    ext x b
    simp only [liftU, Matrix.of_apply, warm_card, Nat.cast_one, inv_one, Matrix.one_apply,
      fibreSite, id_eq, Prod.mk.eta]
  have hD : (fun j => liftMat (id : ZMod l → ZMod l) (D j)) = D := funext fun j => by
    rw [liftMat, hU, one_mul, transpose_one, mul_one]
  have hq : liftDiag (id : ZMod l → ZMod l) q = q := funext fun x => by
    simp only [liftDiag, warm_card, Nat.cast_one, div_one, fibreSite, id_eq, Prod.mk.eta]
  rw [hD, hq]

/-- The ranges of §23.3 [sub:warm-lift-3] from the choice of `l, δ, p, L', h'` in §23.1
[sub:warm-lift-1], with `C_l = 6c_T + 7`. -/
theorem warm_grid (c : LiftPar) (cT b B : ℝ) (hcT : 0 < cT) (hc : 6 * cT + 7 ≤ c.Cl)
    (hB : 1 ≤ B) : ∃ u₀ : ℝ, ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (P : LiftData l l')
    (T M M' : ℝ), u₀ ≤ P.u → LiftScale cT b B P.u T M P.d P.h M' P.d' P.h' P.δ l l' →
    LiftMap P.h P.h' P.η P.a₀ → P.η ≤ 8 * P.u ^ (-B) → P.Grid c b B := by
  obtain ⟨u₁, hu₁, H⟩ := lift_restart cT b B hcT hB
  obtain ⟨u₂, H₂⟩ := warm_side
  refine ⟨max u₁ u₂, fun l l' _ _ P T M M' hu S hm hη => ?_⟩
  obtain ⟨r1, r2, r3, r4⟩ := H _ _ _ _ _ _ _ _ _ _ _ ((le_max_left _ _).trans hu) S
  have hu1 : 1 ≤ P.u := r1.size
  have hT : 0 < T := (Real.sqrt_pos.2 (by linarith)).trans_le S.clock.1
  obtain ⟨h0, hh, h1⟩ := hm.mesh
  have hC : (6 * cT + 7) * P.u ≤ c.Cl * P.u := mul_le_mul_of_nonneg_right hc (by linarith)
  have e1 := warm_energy hu1 hT S.fine h0 (hh.trans h1)
  have e2 := warm_energy hu1 hT S.coarse (h0.trans_le hh) h1
  have s1 := (lift_scalar hu1 hT S.fine S.coarse hh h1).2
  exact
    { scale := r1
      scale' := r2
      vol := ⟨r3.trans hC, r4.trans hC⟩
      side := (H₂ _ ((le_max_right _ _).trans hu)).trans
        ((Real.exp_le_exp.2 (by linarith [S.clock.1])).trans S.side.1)
      mesh := S.mesh.2
      square := S.square
      map := hm
      tol := hη
      energy := ⟨e1.1, e1.2, e2⟩
      scalar := ⟨s1.1, s1.2.1, ((lift_relation hu1 hT S.fine S.coarse).2 hh h1).2⟩ }

/-- Lemma 21 [lem:warm-lift] on a mesh that is not polynomial. For `b` large after the accuracy `D`
and the failure rate `a₀`, `B` large after `b`, and `u` large after both: on the space of the
physical endpoint `X` and an independent primed field `Y`, the potential `X'` has exactly its
product law, and there is one event of `(X, Y)` with failure at most `e^{−a₀T}` on which **every**
residual and root on the primed grid with the bounds of the lemma satisfies the hypotheses of §23.3
[sub:warm-lift-3]. The residual may depend on the history in any way. -/
theorem warm_lift (c : LiftPar) (cT aT D : ℝ) (hcT : 0 < cT) (hc : 6 * cT + 7 ≤ c.Cl)
    (haT : 0 < aT) (hD : 0 < D) : ∃ b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B →
    ∃ u₀ : ℝ, ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (u T M d h M' d' h' δ η : ℝ)
    (a₀ : ZMod l → ZMod l') (cg' : CellGrid l') (o : Site l → Site l) (o' : Site l' → Site l')
    (p : ℕ), u₀ ≤ u → LiftScale cT b B u T M d h M' d' h' δ l l' → LiftMap h h' η a₀ →
    η ≤ 8 * u ^ (-B) → CellPair h h' δ a₀ cg' o o' p →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Site l → ℝ)
      (Y : Ω → Site l' → ℝ), Measurable X → Measurable Y → IndepFun X Y μ →
    μ.map X = fieldLaw (fun _ => warmVar u h) → μ.map Y = fieldLaw (fun _ => warmVar u h') →
      μ.map (fun ω => coupleField a₀ cg' (δ / h) p (X ω) (Y ω)) =
          fieldLaw (fun _ => warmVar u h') ∧
      ∃ A : Set ((Site l → ℝ) × (Site l' → ℝ)), MeasurableSet A ∧
        μ {ω | (X ω, Y ω) ∉ A} ≤ ENNReal.ofReal (Real.exp (-(aT * T))) ∧
        ∀ ω, (X ω, Y ω) ∈ A → ∀ P : LiftData l l', P.u = u → P.d = d → P.h = h → P.d' = d' →
          P.h' = h' → P.δ = δ → P.η = η → P.a₀ = a₀ → P.X = X ω →
          P.X' = coupleField a₀ cg' (δ / h) p (X ω) (Y ω) → P.Host c → P.Ok c b B D := by
  obtain ⟨b₀, H⟩ := lift_compare cT 7 D aT hcT (by norm_num) hD haT
  refine ⟨b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨max B₀ 1, fun B hB => ?_⟩
  obtain ⟨u₁, H⟩ := H B ((le_max_left _ _).trans hB)
  obtain ⟨u₂, G⟩ := warm_grid c cT b B hcT hc ((le_max_right _ _).trans hB)
  refine ⟨max (max u₁ u₂) 1, ?_⟩
  intro l l' _ _ u T M d h M' d' h' δ η a₀ cg' o o' p hu S hm hη hp Ω _ μ _ X Y hX hY hXY hlX hlY
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have h0 : 0 < h := hm.mesh.1
  have h'0 : 0 < h' := h0.trans_le hm.mesh.2.1
  -- the common variance `v_w` of the two grids
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - Real.exp (-(60 * Real.log u))) / u := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    have := Real.exp_le_one_iff.2 (by linarith [Real.log_nonneg hu1] : -(60 * Real.log u) ≤ 0)
    rw [hv]
    exact div_nonneg (by linarith) hu0.le
  have hw : ∀ k, warmVar u k = k ^ 2 * v := fun k => by
    rw [warmVar, hv]
    ring
  have hlaw := couple_law h0 hv0 hp
  simp only [← hw] at hlaw
  obtain ⟨hΨ, hlaw⟩ := hlaw
  -- the law of the pair
  have hpair : μ.map (fun ω => (X ω, Y ω)) = (fieldLaw fun _ : Site l => warmVar u h).prod
      (fieldLaw fun _ : Site l' => warmVar u h') := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hXY, hlX, hlY]
  have hXYm : Measurable fun ω => (X ω, Y ω) := hX.prodMk hY
  refine ⟨?_, ?_⟩
  · rw [← hlaw, ← hpair, Measure.map_map hΨ hXYm]
    simp only [Function.comp_def]
  -- the event of the pair
  obtain ⟨A, hA⟩ : ∃ A : Set ((Site l → ℝ) × (Site l' → ℝ)), A =
      {q | LiftClose u h h' δ D (u ^ 7) (liftShift h h') (liftScalar u d h (liftShift h h'))
        (d' / h' ^ 2) a₀ q.1 (coupleField a₀ cg' (δ / h) p q.1 q.2)} := ⟨_, rfl⟩
  have hAm : MeasurableSet A := by
    rw [hA]
    exact (measurable_fst.prodMk hΨ) (liftClose_measurable h0 h'0 (pow_pos hu0 7) a₀)
  refine ⟨A, hAm, ?_, fun ω hω P e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 hP => ⟨?_, ?_, hP⟩⟩
  · have h7 : u ^ 7 ≤ u ^ (7 : ℝ) := by
      rw [← Real.rpow_natCast]
      norm_num
    have K := H l l' u T M d h M' d' h' δ η (u ^ 7) a₀ cg' o o' p
      (((le_max_left _ _).trans (le_max_left _ _)).trans hu) S hm hη hp (one_le_pow₀ hu1) h7
    rw [← hpair] at K
    refine le_trans (le_trans (measure_mono fun ω hω => ?_) (Measure.le_map_apply
      hXYm.aemeasurable _)) K
    rw [hA] at hω
    exact hω
  · refine G l l' P T M M' ?_ ?_ ?_ ?_
    · rw [e1]
      exact ((le_max_right _ _).trans (le_max_left _ _)).trans hu
    · rw [e1, e2, e3, e4, e5, e6]
      exact S
    · rw [e3, e5, e7, e8]
      exact hm
    · rw [e7, e1]
      exact hη
  · rw [hA] at hω
    rw [LiftData.aS, LiftData.c, e1, e2, e3, e4, e5, e6, e8, e9, e10]
    exact hω

/-- The direct mesh of §23.1 [sub:warm-lift-1], `h⁻¹ ≤ 2u^{2B}`: with the identity as the map, the
same mesh, energy and potential, the constant is `c = 0`, the lifted residual is the residual
itself, and the two states are equal; no comparison is used. -/
theorem warm_direct {l : ℕ} [NeZero l] (P : LiftData l l) (hh : 0 < P.h) (ha : P.a₀ = id)
    (h1 : P.h' = P.h) (h2 : P.d' = P.d) (h3 : P.X' = P.X) :
    P.c = 0 ∧ P.resid = residSum P.Bl P.q ∧ P.dat = P.dat' ∧
      ∀ cg : CellGrid l, liftCells P.a₀ cg = cg := by
  have hr : P.resid = residSum P.Bl P.q := by
    rw [LiftData.resid, ha, warm_resid]
  have hb : P.base = P.base' := by
    rw [LiftData.base, LiftData.base', hr]
  refine ⟨?_, hr, ?_, fun cg => ?_⟩
  · rw [LiftData.c, liftShift, h1, div_self hh.ne', Real.log_one, zero_div, neg_zero]
  · rw [LiftData.dat, LiftData.dat', hb, h1, h2, h3]
  · rw [ha]
    simp only [liftCells, id_eq]

end AndersonEdge
