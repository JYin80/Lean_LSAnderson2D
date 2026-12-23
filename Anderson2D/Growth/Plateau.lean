module

public import Anderson2D.Growth.Schedule
public import Anderson2D.Resp.Defs
public import Anderson2D.Unif.UnifLegGood

/-!
# The node bounds of a leg at a reference schedule

The passage from the schedule of one leg to a schedule that does not depend on the leg, and the
common stop of one leg, for §§30 and 32.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.TwoGauss Anderson2D.Resp
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Anderson2D.Growth

/-- The reference schedule: order `k` alone, weight `δ`, amplitude the constant `A_max`, `λ_op =
1`. -/
def refSched (k : ℕ) (δ Amax : ℝ) : Schedule :=
  ⟨k, {k}, fun _ _ => δ, fun _ => Amax, 1⟩

/-- The reference schedule is valid with weight `δ` and floor `A_max`. -/
theorem refSched_valid {k : ℕ} {δ Amax : ℝ} (hk : 600 ≤ k) (hδ : 0 < δ) (hA : 1 ≤ Amax) :
    (refSched k δ Amax).Valid δ Amax := by
  refine ⟨hk, Or.inl rfl, hδ, fun _ => rfl, fun m hm hmk => ?_, fun m hm hmk => ?_,
    continuous_const, fun _ _ _ => le_rfl, ⟨Amax, ?_⟩, hA, fun _ => le_rfl, one_pos, le_rfl⟩
  · exact absurd (Finset.mem_singleton.1 hm) hmk
  · exact absurd (Finset.mem_singleton.1 hm) hmk
  · rintro _ ⟨s, rfl⟩
    exact le_rfl

/-- The fixed data of §30 at the parameters of §32, with the reference schedule. -/
def GrowPar.resp (pr : GrowPar) (Amax : ℝ) : RespPar :=
  ⟨pr.gp, pr.aH, pr.CX, pr.K0, pr.K60, pr.K120, pr.κm, pr.κp, refSched pr.k pr.δ Amax, pr.δ, Amax,
    pr.Ck⟩

/-- The data of §30 so obtained are admissible. -/
theorem GrowPar.resp_OK {pr : GrowPar} (hpr : pr.OK) {Amax : ℝ} (hA : 1 ≤ Amax) :
    (pr.resp Amax).OK := by
  obtain ⟨hq, hJ, hAc, hκ, hκ', hδ, hδ1, hk, -, hCX, -⟩ := hpr
  refine ⟨⟨?_, ?_, hJ, hAc⟩, one_pos.trans_le hCX, hκ, hκ', refSched_valid hk hδ hA, hδ1, ?_⟩
  · change 0 < pr.gp.q
    rw [hq]
    norm_num
  · change pr.gp.q ≤ 1 / 8
    rw [hq]
  · change 264 < pr.k
    omega

/-- The plateau at order `k`: the matrix bounds (7.1)–(7.2) of a valid schedule of order `k` with
amplitude at most `A_max` give those of the reference schedule. -/
def PlateauPointStmt : Prop :=
  ∀ (l : ℕ) [NeZero l] (sc : Schedule) (δ Amin Amax s : ℝ) (d : RespData l)
    (G : Spatial.CellGrid l), sc.Valid δ Amin → sc.A s ≤ Amax → (∀ a, 0 < d.mass a) →
    MatrixBounds sc d s G → MatrixBounds (refSched sc.k δ Amax) d s G

/-- The plateau at order `4k` of the leg schedule (9.18), (9.19): from `s ≥ (1 + 100C_init)i` and
`log(1 + A₊) ≤ λ_A(s − i)` on, the matrix bounds of the leg give those of the reference schedule
of order `4k`, weight `δ_n` and amplitude `A_∘ + 1`, and `J_{8k} ≤ 4/δ_n^{16k}`. -/
def PlateauHighStmt : Prop :=
  ∀ (l : ℕ) [NeZero l] (k : ℕ) (δk δn Cinit i A0 Ap lamA lamOp s : ℝ) (d : RespData l)
    (G : Spatial.CellGrid l), 600 ≤ k → 0 < δn → δn ≤ 1 → 1 ≤ A0 → 0 ≤ Ap → 0 ≤ lamA →
    0 < lamOp → lamOp ≤ 1 → i ≤ s → Cinit * i ≤ (s - i) / 100 →
    Real.log (1 + Ap) ≤ lamA * (s - i) → (∀ a, 0 < d.mass a) →
    MatrixBounds (legSched k δk δn Cinit i A0 Ap lamA lamOp) d s G →
    MatrixBounds (refSched (4 * k) δn (A0 + 1)) d s G ∧ d.J (8 * k) ≤ 4 / δn ^ (16 * k)

/-- The adapted stop of one leg. For a leg schedule that is valid of order `k` with
amplitude at most `A_max` there is a stopping index `τ` with `StopBounds` for the reference
schedule from the restart node `j'` on, for every realization. On a realization with the good leg,
its node bounds from `203i` on, `203i ≤ t_{j'}` and the entry logarithm at `j'` at most `2t_{j'}`,
the stop is after the last node `je`, and the envelope at `j'` holds with exponents `(2t_{j'},
0)`. -/
def PlateauStopStmt : Prop :=
  ∀ (pr : GrowPar) (Amax : ℝ), pr.OK → 1 ≤ Amax →
  ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (Ng N0 AF D : ℝ) (sc : Schedule) (Gs : ℕ → Spatial.CellGrid l) (j' je : ℕ),
    RunHyps r pr.gp pr.aH Ng N0 AF D → r.k₀ + je < n → sc.Valid pr.δ pr.Amin → sc.k = pr.k →
    (∀ s, sc.A s ≤ Amax) →
    ∃ τ : GridSpace (Site l) n Ωs → ℕ, r.IsStop τ ∧ r.AliveBefore τ ∧
      StopBounds (pr.resp Amax) r τ j' Gs ∧
      MeasurableSet[gridPast (r.k₀ + j')]
        {ω | j' < τ ω ∧ EnvLe (r.dat ω j') (2 * r.t j') 0} ∧
      ∀ (ω : GridSpace (Site l) n Ωs) (Lam : ℝ), 0 ≤ Lam → j' ≤ je → 203 * r.t 0 ≤ r.t j' →
        pr.Cent * (1 + r.t 0 + Lam) + pr.CX * (√(r.t j' - r.t 0) + (r.t j' - r.t 0) * √r.γ) ≤
          2 * r.t j' →
        LegGood pr r ω (r.t 0) Lam je → LegNodes pr r ω (r.t 0) sc Gs je →
        τ ω = je + 1 ∧ EnvLe (r.dat ω j') (2 * r.t j') 0

/-- The passage of the matrix bounds (7.1)–(7.2) of a schedule to the reference schedule of the
same order. -/
theorem plateau_point : PlateauPointStmt := by
  intro l _ sc δ Amin Amax s d G hv hA hc h
  obtain ⟨-, hord, -, hdw, -, -, -, -, -, hA1, hAm, hl, hl1⟩ := hv
  refine unifLegGood_mb_mono sc _ d hc s s G ?_ ?_ hl.le hl1 (by linarith [hAm s]) hA h
  · intro m hm
    rw [show m = sc.k from Finset.mem_singleton.1 hm]
    rcases hord with e | e <;> simp [e]
  · intro m hm
    rw [show m = sc.k from Finset.mem_singleton.1 hm, hdw]
    rfl

/-- The passage of the matrix bounds of the leg schedule (9.18), (9.19) to the reference schedule of
order `4k`. -/
theorem plateau_high : PlateauHighStmt := by
  intro l _ k δk δn Cinit i A0 Ap lamA lamOp s d G hk hδ hδ1 hA0 hAp hlA hl hl1 his hC hA hc h
  have hne : 4 * k ≠ k := by omega
  have hw : (legSched k δk δn Cinit i A0 Ap lamA lamOp).dw (4 * k) s = δn := by
    change (if 4 * k = k then δk else dWeight δn Cinit i s) = δn
    rw [ite_eq_right hne]
    exact unifLegGood_dWeight_plat hδ1 hC
  have hmem : 4 * k ∈ (legSched k δk δn Cinit i A0 Ap lamA lamOp).orders := by
    change 4 * k ∈ ({k, 4 * k} : Finset ℕ)
    simp
  refine ⟨unifLegGood_mb_mono _ _ d hc s s G ?_ ?_ hl.le hl1
    (unifLegGood_sched_A k δk δn Cinit i A0 Ap lamA lamOp s hA0 hAp hlA).1
    (unifLegGood_sched_A_plat k δk δn Cinit i A0 Ap lamA lamOp s hAp his hA) h, ?_⟩
  · intro m hm
    rw [show m = 4 * k from Finset.mem_singleton.1 hm]
    exact hmem
  · intro m hm
    rw [show m = 4 * k from Finset.mem_singleton.1 hm, hw]
    rfl
  · have h1 := h.1 (4 * k) hmem
    rw [hw, show 4 * (4 * k) = 16 * k by ring, show 2 * (4 * k) = 8 * k by ring] at h1
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h1

/-- An entry cap `c ≥ 0` gives the envelope with exponents `(t, c')` for `c ≤ t`, `0 ≤ c'`, where
`y > 0`. -/
private theorem plateau_envLe_of_cap {l : ℕ} [NeZero l] {d : RespData l} {c t c' : ℝ}
    (h : LogCapLe d c) (hy : ∀ a, 0 < d.y a) (hc : 0 ≤ c) (ht : c ≤ t) (hc' : 0 ≤ c') :
    EnvLe d t c' := by
  intro x
  have h1 : ‖d.ν x‖ + 1 / d.y x ≤ Real.exp c :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (h x x x))
  have h2 : d.y x ≤ ‖d.ν x‖ := (le_abs_self _).trans (Complex.abs_im_le_norm (d.ν x))
  have h3 : 0 < 1 / d.y x := one_div_pos.2 (hy x)
  have h4 : 0 ≤ ‖d.ν x‖ := norm_nonneg _
  have h5 : Real.exp c ≤ Real.exp t := Real.exp_le_exp.2 ht
  have h6 : Real.exp c ≤ Real.exp (t + c') := Real.exp_le_exp.2 (by linarith)
  exact ⟨max_le (by linarith) (by linarith), max_le (by linarith)
    ((Real.one_le_exp hc).trans h6)⟩

/-- The common stop of one leg, used in §30 for the parameters of §32. -/
theorem plateau_stop : PlateauStopStmt := by
  intro pr Amax hpr hAm l _ n Ωs _ r Ng N0 AF D sc Gs j' je hR hjn hv hk hA
  have hγ : 0 < r.γ := hR.2.2.2.2.1.1
  have hB := hR.2.1
  have hCX : 1 ≤ pr.CX := hpr.2.2.2.2.2.2.2.2.2.1
  have hCe : 1 ≤ pr.Cent := hpr.2.2.2.2.2.2.2.2.1
  have hmono : Monotone r.t := fun a b hab =>
    r.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (by omega)))
  set sc₀ := refSched pr.k pr.δ Amax with hsc₀
  let e1 : ℕ → ℝ := fun j => 2 * r.t j' + pr.CX * (√(1 + (r.t j - r.t j')) +
    (r.t j - r.t j') * √r.γ)
  let e2 : ℕ → ℝ := fun j => pr.CX * (1 + Real.log (2 + (r.t j - r.t j')))
  -- the tests of node `j`
  let Q : ℕ → GridSpace (Site l) n Ωs → Prop := fun j ω =>
    ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
      (j' ≤ j → (Gs j).Comparable pr.κm pr.κp (ellOf (r.dat ω j)) ∧ (r.dat ω j).J 0 ≤ pr.K0 ∧
        (r.dat ω j).J 60 ≤ pr.K60 ∧ (r.dat ω j).J 120 ≤ pr.K120 ∧
        (r.dat ω j).J (2 * pr.k) ≤ pr.Ck ∧ MatrixBounds sc₀ (r.dat ω j) (r.t j) (Gs j) ∧
        EnvLe (r.dat ω j) (e1 j) (e2 j))
  have hQm : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | Q j ω} := by
    intro j
    have m0 := unifLegGood_aliveGuard_meas r pr.gp pr.aH Ng N0 AF D hR j
    have m1 := fun (a : ℕ) (b : ℝ) =>
      unifLegGood_nt_meas r pr.gp pr.aH Ng N0 AF D hR j sc₀ (Gs j) {a} fun _ => b
    have m2 := unifLegGood_envLe_meas r pr.gp pr.aH Ng N0 AF D hR j (e1 j) (e2 j)
    have m3 : MeasurableSet[gridPast (r.k₀ + j)]
        {ω : GridSpace (Site l) n Ωs | (Gs j).Comparable pr.κm pr.κp (ellOf (r.dat ω j))} :=
      @MeasurableSet.const _ (gridPast (r.k₀ + j))
        ((Gs j).Comparable pr.κm pr.κp (1 / √(remVar r.γ (r.t j) / (1 / r.γ))))
    by_cases hj : j' ≤ j
    · have e : {ω | Q j ω} = {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} ∩
          ({ω | (Gs j).Comparable pr.κm pr.κp (ellOf (r.dat ω j))} ∩
          ({ω | (∀ jj ∈ ({0} : Finset ℕ), (r.dat ω j).J jj ≤ pr.K0) ∧
              MatrixBounds sc₀ (r.dat ω j) (r.t j) (Gs j)} ∩
          ({ω | (∀ jj ∈ ({60} : Finset ℕ), (r.dat ω j).J jj ≤ pr.K60) ∧
              MatrixBounds sc₀ (r.dat ω j) (r.t j) (Gs j)} ∩
          ({ω | (∀ jj ∈ ({120} : Finset ℕ), (r.dat ω j).J jj ≤ pr.K120) ∧
              MatrixBounds sc₀ (r.dat ω j) (r.t j) (Gs j)} ∩
          ({ω | (∀ jj ∈ ({2 * pr.k} : Finset ℕ), (r.dat ω j).J jj ≤ pr.Ck) ∧
              MatrixBounds sc₀ (r.dat ω j) (r.t j) (Gs j)} ∩
          {ω | EnvLe (r.dat ω j) (e1 j) (e2 j)}))))) := by
        ext ω
        simp only [Q, hj, true_imp_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Finset.mem_singleton, forall_eq]
        constructor
        · rintro ⟨a, b, c0, c1, c2, c3, c4, c5⟩
          exact ⟨a, b, ⟨c0, c4⟩, ⟨c1, c4⟩, ⟨c2, c4⟩, ⟨c3, c4⟩, c5⟩
        · rintro ⟨a, b, ⟨c0, c4⟩, ⟨c1, -⟩, ⟨c2, -⟩, ⟨c3, -⟩, c5⟩
          exact ⟨a, b, c0, c1, c2, c3, c4, c5⟩
      rw [e]
      exact m0.inter (m3.inter ((m1 0 _).inter ((m1 60 _).inter ((m1 120 _).inter
        ((m1 (2 * pr.k) _).inter m2)))))
    · have e : {ω | Q j ω} =
          {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} := by
        ext ω
        simp [Q, hj]
      rw [e]
      exact m0
  obtain ⟨τ, hτ, hal, hbef, hfull⟩ :=
    unifLegGood_stop r Q (je + 1) hQm (by omega) fun j ω h => h.1
  refine ⟨τ, hτ, hal, fun ω j hj hjτ => (hbef ω j hjτ).2 hj, ?_, ?_⟩
  · exact (unifLegGood_lt_meas r hτ j').inter
      (unifLegGood_envLe_meas r pr.gp pr.aH Ng N0 AF D hR j' _ _)
  · intro ω Lam hLam hj'e h203 hrow hgood hnodes
    have ht0 : 0 ≤ r.t 0 := chain_time_nonneg _ _
    have hsγ : 0 ≤ √r.γ := Real.sqrt_nonneg _
    have hE0 : 0 ≤ pr.Cent * (1 + r.t 0 + Lam) := by positivity
    -- the entry cap at a node is nonnegative
    have hcap : ∀ j, 0 ≤ pr.Cent * (1 + r.t 0 + Lam) +
        pr.CX * (√(r.t j - r.t 0) + (r.t j - r.t 0) * √r.γ) := fun j => by
      have := hmono (Nat.zero_le j)
      have h1 : 0 ≤ (r.t j - r.t 0) * √r.γ := mul_nonneg (by linarith) hsγ
      have := Real.sqrt_nonneg (r.t j - r.t 0)
      positivity
    have hy : ∀ j ≤ je, ∀ a, 0 < (r.dat ω j).y a := fun j hj =>
      (unifLegGood_guard_pos r hB hγ ω j (hgood j hj).2.1).1
    refine ⟨hfull ω fun j hj => ⟨⟨(hgood j (by omega)).1, (hgood j (by omega)).2.1⟩, fun hj' => ?_⟩,
      plateau_envLe_of_cap (hgood j' hj'e).2.2 (hy j' hj'e) (hcap j') hrow le_rfl⟩
    have hjj : r.t j' ≤ r.t j := hmono hj'
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hnodes j (by omega) (h203.trans hjj)
    have hc := (unifLegGood_guard_pos r hB hγ ω j (hgood j (by omega)).2.1).2.1
    refine ⟨n1, n2, n3, n4, n5, ?_, ?_⟩
    · have := plateau_point l sc pr.δ pr.Amin Amax (r.t j) (r.dat ω j) (Gs j) hv (hA _) hc n6
      rwa [hk] at this
    · refine plateau_envLe_of_cap (hgood j (by omega)).2.2 (hy j (by omega)) (hcap j) ?_ ?_
      · set u := r.t j - r.t j' with hu
        set v := r.t j' - r.t 0 with hv'
        have hu0 : 0 ≤ u := by linarith
        have hv0 : 0 ≤ v := by linarith [hmono (Nat.zero_le j')]
        have e3 : r.t j - r.t 0 = v + u := by
          rw [hu, hv']
          ring
        have e4 : √(v + u) ≤ √v + √(1 + u) := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          have q1 := Real.sq_sqrt hv0
          have q2 := Real.sq_sqrt (by linarith : 0 ≤ 1 + u)
          nlinarith [mul_nonneg (Real.sqrt_nonneg v) (Real.sqrt_nonneg (1 + u))]
        rw [e3]
        change _ ≤ 2 * r.t j' + pr.CX * (√(1 + u) + u * √r.γ)
        have e5 := mul_le_mul_of_nonneg_left e4 (by linarith : 0 ≤ pr.CX)
        nlinarith
      · have : 0 ≤ Real.log (2 + (r.t j - r.t j')) := Real.log_nonneg (by linarith)
        change 0 ≤ pr.CX * (1 + Real.log (2 + (r.t j - r.t j')))
        positivity

end Anderson2D.Growth
