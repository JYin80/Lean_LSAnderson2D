module

public import Anderson2D.Growth.Required
public import Anderson2D.Inner.Candidates
public import Anderson2D.Inner.Compare
public import Anderson2D.Inner.FirstContact
public import Anderson2D.Inner.HostAdapter
public import Anderson2D.Inner.LastEntries
public import Anderson2D.Inner.LastResponse
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Inner.Run
public import Anderson2D.Inner.RunEst

/-!
# A run with all its estimates

One central evolution on a large torus with a history on which the uniform estimates, the last leg
and the common event of §32 hold together.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Trans
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Inner

/-! ### A history outside finitely many small events -/

/-- `V = L² ≥ 100` when `T ≥ 1` and `100T ≤ p`. -/
private theorem runInstance_vol {L : ℕ} [NeZero L] {M : ℝ} (hT : 1 ≤ lastTime M)
    (hv : 100 * lastTime M ≤ pVol L) : (100 : ℝ) ≤ (L : ℝ) ^ 2 := by
  have hV0 : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : 0 < L := Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  unfold pVol at hv
  linarith [Real.log_le_sub_one_of_pos hV0]

/-- Six events of probability at most `V^{−61}`, `V ≥ 100`, leave a history outside all of them. -/
private theorem runInstance_outside {h : CenHost} (hV : (100 : ℝ) ≤ (h.L : ℝ) ^ 2)
    {B : Fin 6 → Set h.Ω} (hB : ∀ i, h.μ (B i) ≤ h.small) : ∃ ω, ∀ i, ω ∉ B i := by
  by_contra hn
  push Not at hn
  have hP : IsProbabilityMeasure h.μ := by unfold CenHost.μ gridMeasure stdGauss; infer_instance
  have h1 : (Set.univ : Set h.Ω) ⊆ ⋃ i, B i := fun ω _ => Set.mem_iUnion.2 (hn ω)
  have h2 := (measure_mono h1).trans ((measure_iUnion_fintype_le h.μ B).trans
    (Finset.sum_le_sum fun i _ => hB i))
  have h3 : ((h.L : ℝ) ^ 2) ^ (-61 : ℝ) ≤ 1 / 100 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (show (-61 : ℝ) ≤ -1 by norm_num)).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by norm_num) hV
  have p : 0 ≤ ((h.L : ℝ) ^ 2) ^ (-61 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  unfold CenHost.small at h2
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.one_le_ofReal] at h2
  push_cast at h2
  linarith

/-- On every central evolution some history of the warm event reaches every return with its
estimates, has the bounds of the last leg and the common event of §32, and has any further property
`P` that fails on these histories with probability at most `V^{−61}`. The excluded events are the
complement of the warm event, the truncated draws, the failures of `inner_run'`, `inner_compare'`
and `inner_entry'`, and the failure of `P`. -/
theorem runInstance_history (lo : LowPar) (hlo : lo.OK)
    {P : LowPar → CenPar → ℝ → ℝ → (h : CenHost) → h.Ω → Prop}
    (hP : ForHosts' lo fun lo pr e M h => h.μ {ω | ω ∈ h.warm ∧ h.RunGood lo pr M ω ∧
      h.GrowGood lo pr M ω ∧ ¬ P lo pr e M h ω} ≤ h.small) :
    ForHosts' lo fun lo pr e M h => ∃ ω ∈ h.warm, h.RunGood lo pr M ω ∧ h.GrowGood lo pr M ω ∧
      P lo pr e M h ω := by
  refine (InLow.and (first_constants lo hlo) (InLow.and (inner_run' lo hlo)
    (InLow.and (inner_compare' lo hlo) (InLow.and (inner_native_id' lo hlo)
      (InLow.and (inner_entry' lo hlo) hP))))).mono fun kt sl c cx pr e M H h ok => ?_
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hΛ, -, -, hΛT, -⟩ := h0
  have hV := runInstance_vol (hΛ.trans hΛT) ok.vol.2
  obtain ⟨ω, hω⟩ := runInstance_outside hV (B := ![h.warmᶜ, h.Untrᶜ, _, _, _, _]) (by
    intro i
    fin_cases i
    · exact ok.warmP
    · exact (h3 h ok).1
    · exact h1 h ok
    · exact h2 h ok
    · exact (h4 h ok).1
    · exact h5 h ok)
  have w : ω ∈ h.warm := Set.notMem_compl_iff.1 (hω 0)
  have hu : ω ∈ h.Untr := Set.notMem_compl_iff.1 (hω 1)
  have n1 := hω 2
  have n2 := hω 3
  have n3 := hω 4
  have n4 := hω 5
  have hg : ∀ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i →
      RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀
        lo.κm i := fun i hi hr => by
    by_contra hc
    exact n1 ⟨w, i, hi, hr, hc⟩
  have hr : ∀ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i := by
    by_contra hc
    exact n2 ⟨w, hg, fun hh => hc hh.1⟩
  have hrun : h.RunGood (lo.out kt sl c cx pr.H₂) pr M ω := fun i hi =>
    ⟨hr i hi, hg i hi (hr i hi)⟩
  have hgrow : h.GrowGood (lo.out kt sl c cx pr.H₂) pr M ω := by
    by_contra hc
    exact n3 ⟨w, hu, hrun, fun hh => hc hh.1⟩
  refine ⟨ω, w, hrun, hgrow, ?_⟩
  by_contra hc
  exact n4 ⟨w, hrun, hgrow, hc⟩

/-- The empty exceptional event. -/
private theorem runInstance_true (lo : LowPar) : ForHosts' lo fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ h.RunGood lo pr M ω ∧ h.GrowGood lo pr M ω ∧ ¬ True} ≤ h.small := by
  refine inLow_range.mono fun kt sl c cx pr e M _ h _ => ?_
  simp

/-- The energy `0` is central. -/
private theorem runInstance_zero {M : ℝ} (hM : 1 ≤ M) : CenEnergy M 0 := by
  unfold CenEnergy dPow
  rw [abs_zero]
  have h0 : 0 ≤ Transmission.transD M := Real.rpow_nonneg (by linarith) _
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg h0 _)

/-- One evolution for the transmission at the energy `0`, at one point of the constants with
`J ≥ 2`, `M ≥ 1` and order at least `600`, on which a statement `Q` about every evolution holds. -/
theorem runInstance_point {Q : LowPar → LowPar → CenPar → ℝ → ℝ → CenHost → Prop}
    (hQ : ∀ lo : LowPar, lo.OK → InLow fun kt sl c cx pr e M => ∀ h : CenHost,
      h.OK (lo.warm kt c pr.H₂) pr e M → Q lo (lo.out kt sl c cx pr.H₂) pr e M h) :
    ∃ (lo : LowPar) (kt sl c cx : ℝ) (pr : CenPar) (e M : ℝ) (h : CenHost), lo.OK ∧ 0 < e ∧
      600 ≤ pr.k ∧ 1 ≤ M ∧ 2 ≤ pr.J M ∧ h.OK (lo.warm kt c pr.H₂) pr e M ∧ h.o = .transmission ∧
        h.u = 0 ∧ Q lo (lo.out kt sl c cx pr.H₂) pr e M h := by
  obtain ⟨lo, C, hlo, -, H⟩ := host_stmt_holds 0
  obtain ⟨kt, sl, c, cx, pr, e, M, he, ⟨h1, h2⟩, h3, h4⟩ := lowOrder_point
    ((H.and (hQ lo hlo)).and ((first_constants lo hlo).and (.of_order (inner_order lo hlo))))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hM, -, hJ, -⟩ := h3
  obtain ⟨h, ok, ho, hu⟩ := h1 .transmission 0 (runInstance_zero hM) trivial
  exact ⟨lo, kt, sl, c, cx, pr, e, M, h, hlo, he, h4.1, hM, hJ, ok, ho, hu, h2 h ok⟩

/-! ### The run -/

/-- At every large point of the order of the constants, and for both observations, a central
evolution has a history in the warm event on which every return is reached with its estimates, and
the bounds of the last leg and the common event of §32 hold. -/
theorem run_instance : ∃ (lo : LowPar) (C kt sl c cx : ℝ), lo.OK ∧ 1 ≤ C ∧
    2 * kt ≤ c ∧ InOrder fun pr e M => ∀ (o : Obs) (u : ℝ), CenEnergy M u → ObsVol C pr.cv 0 M u o →
      ∃ h : CenHost, h.OK (lo.warm kt c pr.H₂) pr e M ∧ h.o = o ∧ h.u = u ∧
        ∃ ω ∈ h.warm, h.RunGood (lo.out kt sl c cx pr.H₂) pr M ω ∧
          h.GrowGood (lo.out kt sl c cx pr.H₂) pr M ω := by
  obtain ⟨lo, C, hlo, hC, H⟩ := host_stmt_holds 0
  have key := H.and (runInstance_history lo hlo (P := fun _ _ _ _ _ _ => True)
    (runInstance_true lo))
  unfold InLow at key
  obtain ⟨kt, key⟩ := key.exists
  obtain ⟨sl, key⟩ := key.exists
  obtain ⟨c, key, hc⟩ := (key.and (eventually_ge_atTop (2 * kt))).exists
  obtain ⟨cx, key⟩ := key.exists
  refine ⟨lo, C, kt, sl, c, cx, hlo, hC, hc, key.mono fun pr e M h o u hu ho => ?_⟩
  obtain ⟨k, ok, h1, h2⟩ := h.1 o u hu ho
  obtain ⟨ω, w, g1, g2, -⟩ := h.2 k ok
  exact ⟨k, ok, h1, h2, ω, w, g1, g2⟩

/-- One such evolution, at one point of the constants. -/
theorem run_instance_exists : ∃ (lo : LowPar) (kt sl c cx : ℝ) (pr : CenPar) (e M : ℝ)
    (h : CenHost), lo.OK ∧ h.OK (lo.warm kt c pr.H₂) pr e M ∧ 2 ≤ pr.J M ∧ ∃ ω ∈ h.warm,
      h.RunGood (lo.out kt sl c cx pr.H₂) pr M ω ∧ h.GrowGood (lo.out kt sl c cx pr.H₂) pr M ω := by
  obtain ⟨lo, kt, sl, c, cx, pr, e, M, h, hlo, -, -, -, hJ, ok, -, -, ω, w, g1, g2, -⟩ :=
    runInstance_point (Q := fun _ lo pr _ M h => ∃ ω ∈ h.warm, h.RunGood lo pr M ω ∧
      h.GrowGood lo pr M ω ∧ True) fun lo hlo => runInstance_history lo hlo
        (P := fun _ _ _ _ _ _ => True) (runInstance_true lo)
  exact ⟨lo, kt, sl, c, cx, pr, e, M, h, hlo, ok, hJ, ω, w, g1, g2⟩

/-! ### The state at a return -/

/-- §18: a coherent run of energy `0` with `γ = 1/K` whose base matrix at the first return has a
positive root of analytic gap `q < 1` starts from the response of that root. -/
theorem runInstance_start : ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (R : Unif.LegRun l n Ωs) (K β : ℝ)
    (H : Matrix (Site l) (Site l) ℂ) (ν : Site l → ℂ) (ω : GridSpace (Site l) n Ωs) (q : ℝ),
    R.OK → (R.leg 0).E = 0 → (R.leg 0).γ = 1 / K →
    remVar (1 / K) (gridTime (R.leg 0).g (R.ret 0)) = β →
    0 < β → respHam' ((R.leg 0).H0 ω) ((R.leg 0).z₀ ω) = H → RealSym H →
    IsPositiveRoot H 0 β ν → 0 ≤ q → q < 1 → AnalyticGap (analyticQ (Host.green H β ν) β) q →
    R.datAt ω 0 (R.ret 0) = Host.resp K β H ν := by
  intro l _ n Ωs _ R K β H ν ω q hR hE hγ hβ hβ0 hH hs hν hq0 hq1 hg
  subst hH hβ
  have hroot : rootField' ((R.leg 0).H0 ω) 0 (1 / K)
      ((R.leg 0).z₀ ω, gridTime (R.leg 0).g (R.ret 0)) = ν := by
    have hd : ((R.leg 0).z₀ ω, gridTime (R.leg 0).g (R.ret 0)) ∈
        rootDomain' ((R.leg 0).H0 ω) 0 (1 / K) := by
      exact ⟨ν, q, hν, hq0, hq1, hg⟩
    rw [rootField', dite_eq_left hd]
    obtain ⟨q', hq'⟩ := (show ∃ ν q, _ from hd).choose_spec
    exact positiveRoot_unique hs.1 hs.2 hβ0 ⟨hq0, hq1⟩ hν hg hq'.1
  rw [LegRun.datAt, Nat.sub_self]
  change stateData' ((R.leg 0).H0 ω) (R.leg 0).E (R.leg 0).γ
    ((R.leg 0).z₀ ω, gridTime (R.leg 0).g ((R.leg 0).k₀ + 0)) = _
  rw [hE, hγ, hR.2.1 0, Nat.add_zero, stateData', stateG', hroot, one_div_one_div]
  rfl

/-- The run that starts at the leg `j`. -/
def runInstance_shift {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (R : LegRun L n Ωs) (j : ℕ) : LegRun L n Ωs :=
  ⟨R.J - j, fun i => R.ret (i + j), fun i => R.leg (i + j), fun i => R.nc (i + j),
    fun i => R.comp (i + j), fun i => R.supp (i + j), fun i => R.acc (i + j)⟩

/-- The run that starts at the leg `j` is coherent. -/
theorem runInstance_shift_ok {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {R : LegRun L n Ωs} (hR : R.OK) (j : ℕ) :
    (runInstance_shift R j).OK := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR
  have e : ∀ i, i + 1 + j = i + j + 1 := fun i => by omega
  refine ⟨fun a b hab => h1 (Nat.add_lt_add_right hab j), fun i => h2 (i + j), fun i => ?_,
    fun i c => ?_, fun i ω => ?_, fun i ω => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h3 (i + j)
    obtain ⟨b1, b2, b3, b4, b5⟩ := h3 (0 + j)
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm,
      a5.trans b5.symm⟩
  · change Measurable[gridPast (R.ret (i + 1 + j))] (R.comp (i + j) c) ∧
      MeasurableSet[gridPast (R.ret (i + 1 + j))] {ω | R.acc (i + j) c ω}
    rw [e]
    exact h4 (i + j) c
  · change (R.leg (i + 1 + j)).H0 ω = _
    rw [e]
    exact h5 (i + j) ω
  · change (R.leg (i + 1 + j)).z₀ ω =
      ((R.leg (i + j)).st ω (R.ret (i + 1 + j) - R.ret (i + j))).2
    rw [e]
    exact h6 (i + j) ω

/-- The premises of `runInstance_start` at the leg `j ≤ J` of a central evolution, on a history of
the common event of §32, and its conclusion: the reference matrix at the return `j` is real
symmetric, the guard gives a positive root of gap below one, and the state is its response. -/
theorem runInstance_return {h : CenHost} {lw lo : LowPar} {pr : CenPar} {e M : ℝ}
    (ok : h.OK lw pr e M) {ω : h.Ω} (hg : h.GrowGood lo pr M ω) {j : ℕ} (hj : j ≤ pr.J M) :
    0 < remVar (1 / h.K M) (tN h.R j) ∧ RealSym (h.Href ω j (h.R.ret j)) ∧
      ∃ (ν : Site h.L → ℂ) (q : ℝ),
        IsPositiveRoot (h.Href ω j (h.R.ret j)) 0 (remVar (1 / h.K M) (tN h.R j)) ν ∧ 0 ≤ q ∧
        q < 1 ∧ AnalyticGap (analyticQ (Host.green (h.Href ω j (h.R.ret j))
          (remVar (1 / h.K M) (tN h.R j)) ν) (remVar (1 / h.K M) (tN h.R j))) q ∧
        h.R.datAt ω j (h.R.ret j) =
          Host.resp (h.K M) (remVar (1 / h.K M) (tN h.R j)) (h.Href ω j (h.R.ret j)) ν := by
  obtain ⟨Ng, hN⟩ := ok.hyps
  obtain ⟨c1, c2, c3, -, -, -⟩ := id ok.coh
  obtain ⟨hE, hγ, -, hgr, -⟩ := c3 j
  have hE0 : (h.R.leg j).E = 0 := hE.trans ok.scale.1
  have hγ0 : (h.R.leg j).γ = 1 / h.K M := hγ.trans ok.scale.2
  have hH : h.Href ω j (h.R.ret j) = respHam' ((h.R.leg j).H0 ω) ((h.R.leg j).z₀ ω) := by
    unfold CenHost.Href
    rw [Nat.sub_self]
    rfl
  have hβ0 : 0 < remVar (1 / h.K M) (tN h.R j) := by
    rw [← hγ0]
    exact mul_pos (hN j).2.2.2.2.1.1 (Real.exp_pos _)
  have hs : RealSym (h.Href ω j (h.R.ret j)) := by
    rw [hH]
    obtain ⟨s1, s2⟩ := ((hN j).2.2.2.1 ω).1
    refine ⟨s1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal _)), fun x z => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, s2, zero_add, diagonal_apply]
    split_ifs <;> simp
  obtain ⟨-, hmem, -⟩ := hg.1.1 j (Nat.lt_succ_of_le hj) 0 (Nat.zero_le _)
  obtain ⟨ν, q, hν, hq0, hq1, hq⟩ := hmem.1
  have e1 : remVar (h.R.leg j).γ (gridTime (h.R.leg j).g ((h.R.leg j).k₀ + 0)) =
      remVar (1 / h.K M) (tN h.R j) := by
    rw [hγ0, c2 j, Nat.add_zero, hgr]
    rfl
  change IsPositiveRoot (respHam' ((h.R.leg j).H0 ω) ((h.R.leg j).z₀ ω)) _ _ ν at hν
  change AnalyticGap (analyticQ (fieldPencil (respHam' ((h.R.leg j).H0 ω)
    ((h.R.leg j).z₀ ω)) _ _ ν)⁻¹ _) q at hq
  rw [e1, hE0, ← hH] at hν hq
  refine ⟨hβ0, hs, ν, q, hν, hq0, hq1, hq, ?_⟩
  have key := runInstance_start h.L h.n h.Ωs (runInstance_shift h.R j) (h.K M)
    (remVar (1 / h.K M) (tN h.R j)) (h.Href ω j (h.R.ret j)) ν ω q (runInstance_shift_ok ok.coh j)
    (by change (h.R.leg (0 + j)).E = 0; rw [Nat.zero_add]; exact hE0)
    (by change (h.R.leg (0 + j)).γ = _; rw [Nat.zero_add]; exact hγ0)
    (by
      change remVar _ (gridTime (h.R.leg (0 + j)).g (h.R.ret (0 + j))) = _
      rw [Nat.zero_add, hgr]
      rfl)
    hβ0
    (by
      change respHam' ((h.R.leg (0 + j)).H0 ω) ((h.R.leg (0 + j)).z₀ ω) = _
      rw [Nat.zero_add, hH])
    hs hν hq0 hq1 hq
  change h.R.datAt ω (0 + j) (h.R.ret (0 + j)) = _ at key
  rw [Nat.zero_add] at key
  exact key

/-! ### The growth of the candidates -/

/-- The premises of `growth_required'` on every central evolution at the observation `J + 1`, for
the family of all nonempty sets of supertiles of tree cost at most `83p` with the supports and
weights of §33, and its conclusion (32.3) [growth:required] at the power `88`. -/
theorem runInstance_growth (lo : LowPar) (hlo : lo.OK) : ForHosts' lo fun lo pr _ M h =>
    ∃ (m : ℕ → ℕ) (Ng : ℝ), (pr.grow lo).OK ∧
      RunBase (pr.grow lo) pr.AF pr.N0 (88 + lo.CF + 3) h.R Ng M (tN h.R) h.sc (pr.J M + 1) ∧
      GrowthRegion (lo.Cq + 1) pr.C₁ pr.Rs (h.K M) (pVol h.L) M
        (M ^ 2 * Dq M ^ (-0.0006 : ℝ)) (tN h.R) m (pr.J M + 1) ∧
      tN h.R (pr.J M + 1) ≤ pVol h.L / 100 ∧
      (({S : Finset (TileIndex h.N₁ h.N₂) | S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L}.ncard : ℕ) :
        ℝ) ≤ Real.exp (lo.CF * pVol h.L) ∧
      (∀ S, WarmMeas h.R (fun ω => h.nb M ω S) fun ω => h.w0 lo M ω S) ∧
      (∀ j s, (h.sc j).A s ≤ pr.H₂) ∧
      h.μ {ω | GrowthGood (pr.grow lo) h.R ω (tN h.R) (Real.log M) h.sc h.Gl (pr.J M + 1) ∧
        ∃ S : Finset (TileIndex h.N₁ h.N₂), S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L ∧
          CandOK (2 * lo.D₂) (30 * pr.C₁ + lo.D₂) (h.K M) M (tN h.R) m (pr.J M + 1)
            (h.nb M ω S) (h.w0 lo M ω S) ∧
          Survives h.R ω (tN h.R) (pr.J M + 1) (h.nb M ω S) ∧
          ¬ RequiredFact (h.K M) (M ^ 2 * Dq M ^ (-0.0006 : ℝ)) h.R ω (pr.J M + 1)
            (h.nb M ω S) (h.w0 lo M ω S)} ≤
        ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-88 : ℝ)) := by
  have hcand := inner_candOK' lo hlo
  obtain ⟨a1, -, -, a4, a5, a6, -, -, -, -, -, -, -, -, -, hCq, -, -, hD₂, hCF, -, -, -, -,
    hcount⟩ := hlo
  unfold ForHosts' InLow at hcand ⊢
  filter_upwards [hcand] with kt hc
  filter_upwards [hc] with sl hc
  filter_upwards [hc, eventually_ge_atTop (1 : ℝ)] with c hc hc1
  filter_upwards [hc] with cx hc
  unfold InOrder at hc ⊢
  filter_upwards [hc, eventually_ge_atTop 600] with k hc hk
  filter_upwards [hc] with H₁ hc
  filter_upwards [hc] with τ hc
  filter_upwards [hc] with α hc
  filter_upwards [hc, eventually_ge_atTop (1 : ℝ)] with H₂ hc hH₂
  filter_upwards [hc] with Hs hc
  filter_upwards [hc, eventually_ge_atTop (2 : ℝ)] with C₁ hc hC₁
  filter_upwards [hc] with D₁ hc
  let gp : GrowPar := ⟨⟨lo.gp.q, c, H₂, kt, c⟩, lo.aH, lo.κm, lo.κp, 1 / H₂, 1, kt, kt, kt, 4 * k,
    H₂, H₂, H₂, H₂, H₂, lo.Cq + 1⟩
  have hgp : gp.OK := ⟨a1, hc1, hH₂, a4, by change lo.κm ≤ lo.κp; linarith,
    by change 0 < 1 / H₂; positivity, (div_le_one (by linarith)).2 hH₂,
    by change 600 ≤ 4 * k; omega, hH₂, hH₂, hH₂, hH₂, by change 1 ≤ lo.Cq + 1; linarith⟩
  obtain ⟨Rs0, -, HG⟩ := growth_required' gp hgp H₂ hH₂
    (fun D hD => lowE1_of_resp resp_singular_chain plateau_stop gp hgp H₂ hH₂ D hD)
    C₁ (2 * lo.D₂) (30 * C₁ + lo.D₂) 88 lo.CF hC₁ (by linarith) (by linarith) (by norm_num) hCF
  filter_upwards [hc, eventually_ge_atTop Rs0] with Rs hc hRs
  obtain ⟨cvol, hcvol, AF0, HG⟩ := HG Rs hRs (lo.Cq + 1) (by linarith)
  filter_upwards [hc] with c₂ hc
  filter_upwards [hc] with c₃ hc
  filter_upwards [hc] with H₃ hc e he
  filter_upwards [hc e he, Ioc_mem_nhdsGT hcvol] with cv hc hcv
  filter_upwards [hc, eventually_ge_atTop AF0] with AF hc hAF
  obtain ⟨N0', M0, HG⟩ := HG AF hAF
  filter_upwards [hc, eventually_ge_atTop N0'] with N0 hc hN0
  filter_upwards [hc, eventually_ge_atTop M0] with M hc hM0 h hok
  obtain ⟨m, Ng, hreg, hrun, hmeas, -⟩ := hc h hok
  set pr : CenPar := ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ with hpr
  have hγ : 1 / (h.R.leg 0).γ = h.K M := by rw [hok.scale.2, one_div_one_div]
  have hK0 : 0 ≤ h.K M := by
    rw [← hγ]
    obtain ⟨Ng, hN⟩ := hok.hyps
    exact (one_div_pos.2 (hN 0).2.2.2.2.1.1).le
  have hp0 : 1 ≤ pVol h.L := hok.range.1.2.2.2.1
  have hT : tN h.R (pr.J M + 1) ≤ pVol h.L / 100 := by
    rw [hok.nodes.2.1]
    linarith [hok.vol.2]
  have hcard := hcount h.N₁ h.N₂ (pVol h.L) (by
    unfold pVol
    have h2 : (0 : ℝ) < (h.N₁ : ℝ) * h.N₂ := by
      have a := Nat.pos_of_ne_zero (NeZero.ne h.N₁)
      have b := Nat.pos_of_ne_zero (NeZero.ne h.N₂)
      positivity
    linarith [Real.log_le_log h2 hok.count]) (by linarith)
  have hA : ∀ j s, (h.sc j).A s ≤ pr.H₂ := fun j s => by
    rw [hok.sched.1 j]
    exact le_rfl
  refine ⟨m, Ng, hgp, hrun, hreg, hT, hcard, hmeas, hA, ?_⟩
  classical
  have hcard' : (Fintype.card {S : Finset (TileIndex h.N₁ h.N₂) //
      S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L} : ℝ) ≤ Real.exp (lo.CF * pVol h.L) := by
    rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hcard
  have key := HG h.L h.n h.Ωs h.P h.R Ng M (M ^ 2 * Dq M ^ (-0.0006 : ℝ)) (tN h.R) h.sc h.Gl
    {pr.J M + 1} m {S : Finset (TileIndex h.N₁ h.N₂) // S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L}
    (fun S ω => h.nb M ω S.val) (fun S ω => h.w0 (lo.out kt sl c cx H₂) M ω S.val) hM0
    (by
      rw [hγ]
      exact hok.vol.1.trans (mul_le_mul_of_nonneg_right hcv.2 hK0))
    (by simp)
    (by
      intro ell hell
      rw [Finset.mem_singleton.1 hell, hγ]
      exact ⟨runBase_mono hN0 hrun, hreg, hT⟩)
    hcard' (fun S => hmeas S.val) hA
  rw [hγ] at key
  refine (measure_mono ?_).trans key
  rintro ω ⟨hG, S, s1, s2, h1, h2, h3⟩
  exact ⟨_, Finset.mem_singleton_self _, hG, ⟨S, s1, s2⟩, h1, h2, h3⟩

/-- At the history `ω`: the premises of `growth_required'` for the run at the observation `J + 1`,
with the family of all nonempty sets of supertiles of tree cost at most `83p`, and its conclusion
for every candidate of the family that survives. -/
def runInstance_GrowAt (lo : LowPar) (pr : CenPar) (M : ℝ) (h : CenHost) (ω : h.Ω) : Prop :=
  ∃ (m : ℕ → ℕ) (Ng : ℝ), (pr.grow lo).OK ∧
    RunBase (pr.grow lo) pr.AF pr.N0 (88 + lo.CF + 3) h.R Ng M (tN h.R) h.sc (pr.J M + 1) ∧
    GrowthRegion (lo.Cq + 1) pr.C₁ pr.Rs (h.K M) (pVol h.L) M
      (M ^ 2 * Dq M ^ (-0.0006 : ℝ)) (tN h.R) m (pr.J M + 1) ∧
    tN h.R (pr.J M + 1) ≤ pVol h.L / 100 ∧
    (({S : Finset (TileIndex h.N₁ h.N₂) | S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L}.ncard : ℕ) :
      ℝ) ≤ Real.exp (lo.CF * pVol h.L) ∧
    (∀ S, WarmMeas h.R (fun ω => h.nb M ω S) fun ω => h.w0 lo M ω S) ∧
    (∀ j s, (h.sc j).A s ≤ pr.H₂) ∧
    GrowthGood (pr.grow lo) h.R ω (tN h.R) (Real.log M) h.sc h.Gl (pr.J M + 1) ∧
    ∀ S : Finset (TileIndex h.N₁ h.N₂), S.Nonempty → treeCost S ≤ 83 * pVol h.L →
      CandOK (2 * lo.D₂) (30 * pr.C₁ + lo.D₂) (h.K M) M (tN h.R) m (pr.J M + 1)
        (h.nb M ω S) (h.w0 lo M ω S) →
      Survives h.R ω (tN h.R) (pr.J M + 1) (h.nb M ω S) →
      RequiredFact (h.K M) (M ^ 2 * Dq M ^ (-0.0006 : ℝ)) h.R ω (pr.J M + 1)
        (h.nb M ω S) (h.w0 lo M ω S)

/-- On every central evolution some history of the run has the estimates at every return, the common
event of §32, and the growth estimate (32.3) [growth:required] for every candidate. -/
theorem runInstance_growAt (lo : LowPar) (hlo : lo.OK) : ForHosts' lo fun lo pr _ M h =>
    ∃ ω ∈ h.warm, h.RunGood lo pr M ω ∧ h.GrowGood lo pr M ω ∧ runInstance_GrowAt lo pr M h ω := by
  refine runInstance_history lo hlo (P := fun lo pr _ M h ω => runInstance_GrowAt lo pr M h ω)
    ((runInstance_growth lo hlo).mono fun lo pr e M h H => ?_)
  obtain ⟨m, Ng, q1, q2, q3, q4, q5, q6, q7, H⟩ := H
  refine (measure_mono ?_).trans (H.trans (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le ?_ (by norm_num))))
  · rintro ω ⟨-, -, g, n⟩
    refine ⟨g.1, ?_⟩
    by_contra hc
    refine n ⟨m, Ng, q1, q2, q3, q4, q5, q6, q7, g.1, fun S s1 s2 s3 s4 => ?_⟩
    by_contra hr
    exact hc ⟨S, s1, s2, s3, s4, hr⟩
  · exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne h.L))

/-! ### The scales and the stop of the last leg -/

/-- `D^x = M^{x/10^4}` for `M ≥ 0`. -/
private theorem runInstance_dPow_eq {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]
  congr 1
  ring

/-- A constant multiple of `1 + log M` is eventually at most `M^r`, `r > 0`. -/
private theorem runInstance_log_le {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    ∀ᶠ M in atTop, c * (1 + Real.log M) ≤ M ^ r := by
  have hK : (0 : ℝ) < 2 * c + 1 := by linarith
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound (one_div_pos.2 hK),
    eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with M hM h1 hΛ
  have hpow : 0 ≤ M ^ r := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hpow, one_div, inv_mul_eq_div,
    le_div_iff₀ hK] at hM
  nlinarith

/-- The scale rows of the last leg: the number of parts, `a_*`, `a_*²T`, and the start of the leg,
the logarithm, `√T` and `T/√K` against `a_*T`. -/
private theorem runInstance_rows {C₁ Rs C ε : ℝ} (hC₁ : 0 < C₁) (hRs : 1 < Rs) (hC : 0 < C)
    (hε : 0 < ε) : ∀ᶠ M in atTop, 1 ≤ M ∧ 1 ≤ Real.log M ∧ 2 ≤ cenJ C₁ Rs M ∧
      dPow M (73 / 1000000) * aStar M ≤ ε ∧ dPow M (73 / 1000000) ≤ M ∧
      1 ≤ dPow M (73 / 1000000) ∧ 0 < aStar M ∧ aStar M ≤ 1 ∧ aStar M ≤ ε ∧ 0 < lastTime M ∧
      1 / ε ≤ aStar M ^ 2 * lastTime M ∧
      ∀ K : ℝ, 0 < K → M / Real.log M ≤ C * K →
        1 + levelTime C₁ Rs M (cenJ C₁ Rs M) + Real.log M + √(lastTime M) +
          lastTime M * √(1 / K) ≤ ε * (aStar M * lastTime M) := by
  have hc1 : (0 : ℝ) ≤ 4 / ε := by positivity
  have hc2 : (0 : ℝ) ≤ 4 * Rs / ε := by positivity
  have hc3 : (0 : ℝ) ≤ 16 * C / ε ^ 2 := by positivity
  filter_upwards [cen_schedule_eventually one_pos hC₁ hRs, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    runInstance_log_le hc1 (show (0 : ℝ) < 7 / 10 ^ 10 by norm_num),
    runInstance_log_le hc2 (show (0 : ℝ) < 118 / 10 ^ 9 by norm_num),
    runInstance_log_le hc3 (show (0 : ℝ) < 1 / 4 by norm_num)] with M hS hM hΛ h1 h2 h3
  obtain ⟨hJ, -, -, -, hTJ, -⟩ := hS
  have hM0 : 0 < M := by linarith
  have hp : ∀ x : ℝ, 0 < M ^ x := fun x => Real.rpow_pos_of_pos hM0 x
  have hmono : ∀ {x y : ℝ}, x ≤ y → M ^ x ≤ M ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le hM h
  have hm : dPow M (73 / 1000000) = M ^ (73 / 10 ^ 10 : ℝ) := by
    rw [runInstance_dPow_eq hM0.le]; norm_num
  have ha : aStar M = M ^ (-(8 / 10 ^ 9) : ℝ) := by
    unfold aStar; rw [runInstance_dPow_eq hM0.le]; norm_num
  have hT : lastTime M = M ^ (1 - 1 / 10 ^ 8 : ℝ) := by
    unfold lastTime
    rw [runInstance_dPow_eq hM0.le, sub_eq_add_neg, Real.rpow_add hM0, Real.rpow_one]
    norm_num
  have h1' : 4 / ε ≤ M ^ (7 / 10 ^ 10 : ℝ) := by nlinarith
  have hr : dPow M (-(126 / 100000)) = M ^ (-(126 / 10 ^ 9) : ℝ) := by
    rw [runInstance_dPow_eq hM0.le]; norm_num
  have ha0 : 0 < aStar M := by rw [ha]; exact hp _
  have hT0 : 0 < lastTime M := by rw [hT]; exact hp _
  have hε1 : ∀ {y z : ℝ}, 4 / ε ≤ M ^ z → y * M ^ z ≤ 1 → 0 ≤ y → y ≤ ε / 4 := by
    intro y z h4 hy hy0
    rw [div_le_iff₀ hε] at h4
    nlinarith [mul_le_mul_of_nonneg_left h4 hy0]
  have ha1 : aStar M ≤ ε / 4 := by
    refine hε1 h1' ?_ ha0.le
    rw [ha, ← Real.rpow_add hM0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
  have haT : aStar M * lastTime M = M ^ (1 - 18 / 10 ^ 9 : ℝ) := by
    rw [ha, hT, ← Real.rpow_add hM0]; norm_num
  refine ⟨hM, hΛ, hJ, ?_, ?_, ?_, ha0, ?_, by linarith, hT0, ?_, fun K hK hKM => ?_⟩
  · refine (hε1 h1' ?_ ?_).trans (by linarith)
    · rw [hm, ha, ← Real.rpow_add hM0, ← Real.rpow_add hM0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
    · rw [hm]; exact (mul_pos (hp _) ha0).le
  · rw [hm]
    calc M ^ (73 / 10 ^ 10 : ℝ) ≤ M ^ (1 : ℝ) := hmono (by norm_num)
      _ = M := Real.rpow_one M
  · rw [hm]; exact Real.one_le_rpow hM (by norm_num)
  · rw [ha]; exact Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
  · have e : aStar M ^ 2 * lastTime M = M ^ (1 - 26 / 10 ^ 9 : ℝ) := by
      rw [sq, mul_assoc, haT, ha, ← Real.rpow_add hM0]; norm_num
    rw [e]
    refine le_trans ?_ (h1'.trans (hmono (by norm_num)))
    rw [div_le_div_iff_of_pos_right hε]; norm_num
  · -- the four terms
    have b1 : 1 + Real.log M ≤ ε / 4 * (aStar M * lastTime M) := by
      rw [haT]
      have h := h1.trans (hmono (show (7 / 10 ^ 10 : ℝ) ≤ 1 - 18 / 10 ^ 9 by norm_num))
      rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h
      linarith
    have b2 : levelTime C₁ Rs M (cenJ C₁ Rs M) ≤ ε / 4 * (aStar M * lastTime M) := by
      rw [div_lt_iff₀ hT0] at hTJ
      refine hTJ.le.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hT0.le
      have h : 4 * Rs / ε ≤ M ^ (118 / 10 ^ 9 : ℝ) := by nlinarith
      rw [div_le_iff₀ hε] at h
      have e : aStar M = M ^ (118 / 10 ^ 9 : ℝ) * M ^ (-(126 / 10 ^ 9) : ℝ) := by
        rw [ha, ← Real.rpow_add hM0]; norm_num
      rw [e, hr]
      nlinarith [mul_le_mul_of_nonneg_right h (hp (-(126 / 10 ^ 9))).le]
    have b3 : √(lastTime M) ≤ ε / 4 * (aStar M * lastTime M) := by
      have e : √(lastTime M) = M ^ (1 / 2 - 1 / 2 / 10 ^ 8 : ℝ) := by
        rw [hT, Real.sqrt_eq_rpow, ← Real.rpow_mul hM0.le]; norm_num
      have e2 : M ^ (1 - 18 / 10 ^ 9 : ℝ) =
          M ^ (1 / 2 - 13 / 10 ^ 9 : ℝ) * M ^ (1 / 2 - 1 / 2 / 10 ^ 8 : ℝ) := by
        rw [← Real.rpow_add hM0]; norm_num
      have h := h1'.trans (hmono (show (7 / 10 ^ 10 : ℝ) ≤ 1 / 2 - 13 / 10 ^ 9 by norm_num))
      rw [div_le_iff₀ hε] at h
      rw [haT, e, e2]
      nlinarith [mul_le_mul_of_nonneg_right h (hp (1 / 2 - 1 / 2 / 10 ^ 8)).le]
    have b4 : lastTime M * √(1 / K) ≤ ε / 4 * (aStar M * lastTime M) := by
      have h5 : √(1 / K) ≤ ε / 4 * aStar M := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have hΛ0 : 0 < Real.log M := by linarith
        have h6 : 1 / K ≤ C * Real.log M / M := by
          rw [div_le_div_iff₀ hK hM0, one_mul]
          rw [div_le_iff₀ hΛ0] at hKM
          linarith
        refine h6.trans ?_
        rw [div_le_iff₀ hM0]
        have e : (ε / 4 * aStar M) ^ 2 * M = ε ^ 2 / 16 * M ^ (1 - 16 / 10 ^ 9 : ℝ) := by
          have : aStar M ^ 2 * M = M ^ (1 - 16 / 10 ^ 9 : ℝ) := by
            nth_rewrite 2 [← Real.rpow_one M]
            rw [sq, ha, ← Real.rpow_add hM0, ← Real.rpow_add hM0]; norm_num
          rw [← this]; ring
        have h7 := h3.trans (hmono (show (1 / 4 : ℝ) ≤ 1 - 16 / 10 ^ 9 by norm_num))
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h7
        rw [e]
        nlinarith
      calc lastTime M * √(1 / K) ≤ lastTime M * (ε / 4 * aStar M) :=
            mul_le_mul_of_nonneg_left h5 hT0.le
        _ = _ := by ring
    linarith

/-- The envelope is monotone in its two exponents. -/
private theorem runInstance_env_mono {l : ℕ} [NeZero l] {d : RespData l} {t c t' c' : ℝ}
    (h : EnvLe d t c) (h1 : t ≤ t') (h2 : t + c ≤ t' + c') : EnvLe d t' c' := fun x =>
  ⟨(h x).1.trans (Real.exp_le_exp.2 h1), (h x).2.trans (Real.exp_le_exp.2 h2)⟩

/-- The exponents of the envelope from the start `s` of a leg against those from the later node
`s + u`: `u ≥ 12C_X²` and `4C_X√γ ≤ 1`. -/
private theorem runInstance_env_row {cx s u v g : ℝ} (hcx : 1 ≤ cx) (hs : 0 ≤ s)
    (hu : 12 * cx ^ 2 ≤ u) (hv : 0 ≤ v) (hg : 4 * cx * g ≤ 1) :
    s + cx * (√(1 + (u + v)) + (u + v) * g) ≤ 2 * (s + u) + cx * (√(1 + v) + v * g) ∧
      s + cx * (√(1 + (u + v)) + (u + v) * g) + cx * (1 + Real.log (2 + (u + v))) ≤
        2 * (s + u) + cx * (√(1 + v) + v * g) + cx * (1 + Real.log (2 + v)) ∧
      s + cx * (√(1 + u) + u * g) + cx * (1 + Real.log (2 + u)) ≤ 2 * (s + u) + 0 := by
  have hcx0 : 0 < cx := by linarith
  have hu12 : 12 * cx ≤ u := by nlinarith
  have hu0 : 0 < u := by nlinarith
  have hq : 0 ≤ √u := Real.sqrt_nonneg u
  have hqq := Real.sq_sqrt hu0.le
  have h1 : 2 * cx ≤ √u := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have h2 : cx * √u ≤ u / 2 := by nlinarith
  have h3 : cx * (u * g) ≤ u / 4 := by nlinarith [mul_le_mul_of_nonneg_right hg hu0.le]
  have h4 : ∀ w : ℝ, 0 ≤ w → √(1 + (u + w)) ≤ √u + √(1 + w) := fun w hw => by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have q2 := Real.sq_sqrt (by linarith : 0 ≤ 1 + w)
    nlinarith [mul_nonneg hq (Real.sqrt_nonneg (1 + w))]
  have h5 : Real.log (1 + u) ≤ 2 * √u := by
    have e : Real.log (1 + u) = 2 * Real.log √(1 + u) := by
      rw [Real.log_sqrt (by linarith)]; ring
    have q := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : 0 < 1 + u))
    have q2 := h4 0 le_rfl
    rw [add_zero, add_zero, Real.sqrt_one] at q2
    rw [e]; linarith
  have h6 : ∀ w : ℝ, 0 ≤ w → Real.log (2 + (u + w)) ≤ Real.log (2 + w) + 2 * √u := fun w hw => by
    refine le_trans ?_ (add_le_add le_rfl h5)
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have m1 := mul_le_mul_of_nonneg_left (h4 v hv) hcx0.le
  have m2 := mul_le_mul_of_nonneg_left (h6 v hv) hcx0.le
  have m3 := mul_le_mul_of_nonneg_left (h4 0 le_rfl) hcx0.le
  have m4 := mul_le_mul_of_nonneg_left (h6 0 le_rfl) hcx0.le
  have h7 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have m5 := mul_le_mul_of_nonneg_left h7 hcx0.le
  rw [add_zero, add_zero, Real.sqrt_one] at m3
  rw [add_zero, add_zero] at m4
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

section Stop

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The common stop of a leg at the data `p`: the first node at which the run is dead or outside
the guard or, from the node `j'` on, one of the bounds of `StopBounds` fails. It is after the last
node `je` where all of them hold. -/
private theorem runInstance_stop (p : RespPar) (r : Run l n Ωs) {gp : GuardPar}
    {aH Ng N0 AF D : ℝ} (hR : RunHyps r gp aH Ng N0 AF D) (Gs : ℕ → Spatial.CellGrid l)
    (j' je : ℕ) (hjn : r.k₀ + je < n) :
    ∃ τ : GridSpace (Site l) n Ωs → ℕ, r.IsStop τ ∧ r.AliveBefore τ ∧ StopBounds p r τ j' Gs ∧
      ∀ ω, (∀ j ≤ je, ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
        (j' ≤ j → (Gs j).Comparable p.κm p.κp (ellOf (r.dat ω j)) ∧ (r.dat ω j).J 0 ≤ p.K0 ∧
          (r.dat ω j).J 60 ≤ p.K60 ∧ (r.dat ω j).J 120 ≤ p.K120 ∧
          (r.dat ω j).J (2 * p.sc.k) ≤ p.Ck ∧ MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j) ∧
          EnvLe (r.dat ω j) (2 * r.t j' + p.CX * (√(1 + (r.t j - r.t j')) +
            (r.t j - r.t j') * √r.γ)) (p.CX * (1 + Real.log (2 + (r.t j - r.t j')))))) →
        τ ω = je + 1 := by
  let e1 : ℕ → ℝ := fun j => 2 * r.t j' + p.CX * (√(1 + (r.t j - r.t j')) +
    (r.t j - r.t j') * √r.γ)
  let e2 : ℕ → ℝ := fun j => p.CX * (1 + Real.log (2 + (r.t j - r.t j')))
  let Q : ℕ → GridSpace (Site l) n Ωs → Prop := fun j ω =>
    ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) ∧
      (j' ≤ j → (Gs j).Comparable p.κm p.κp (ellOf (r.dat ω j)) ∧ (r.dat ω j).J 0 ≤ p.K0 ∧
        (r.dat ω j).J 60 ≤ p.K60 ∧ (r.dat ω j).J 120 ≤ p.K120 ∧
        (r.dat ω j).J (2 * p.sc.k) ≤ p.Ck ∧ MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j) ∧
        EnvLe (r.dat ω j) (e1 j) (e2 j))
  have hQm : ∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | Q j ω} := by
    intro j
    have m0 := unifLegGood_aliveGuard_meas r gp aH Ng N0 AF D hR j
    have m1 := fun (a : ℕ) (b : ℝ) =>
      unifLegGood_nt_meas r gp aH Ng N0 AF D hR j p.sc (Gs j) {a} fun _ => b
    have m2 := unifLegGood_envLe_meas r gp aH Ng N0 AF D hR j (e1 j) (e2 j)
    have m3 : MeasurableSet[gridPast (r.k₀ + j)]
        {ω : GridSpace (Site l) n Ωs | (Gs j).Comparable p.κm p.κp (ellOf (r.dat ω j))} :=
      @MeasurableSet.const _ (gridPast (r.k₀ + j))
        ((Gs j).Comparable p.κm p.κp (1 / √(remVar r.γ (r.t j) / (1 / r.γ))))
    by_cases hj : j' ≤ j
    · have e : {ω | Q j ω} = {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} ∩
          ({ω | (Gs j).Comparable p.κm p.κp (ellOf (r.dat ω j))} ∩
          ({ω | (∀ jj ∈ ({0} : Finset ℕ), (r.dat ω j).J jj ≤ p.K0) ∧
              MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j)} ∩
          ({ω | (∀ jj ∈ ({60} : Finset ℕ), (r.dat ω j).J jj ≤ p.K60) ∧
              MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j)} ∩
          ({ω | (∀ jj ∈ ({120} : Finset ℕ), (r.dat ω j).J jj ≤ p.K120) ∧
              MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j)} ∩
          ({ω | (∀ jj ∈ ({2 * p.sc.k} : Finset ℕ), (r.dat ω j).J jj ≤ p.Ck) ∧
              MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j)} ∩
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
        ((m1 (2 * p.sc.k) _).inter m2)))))
    · have e : {ω | Q j ω} =
          {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} := by
        ext ω
        simp [Q, hj]
      rw [e]
      exact m0
  obtain ⟨τ, hτ, hal, hbef, hfull⟩ :=
    unifLegGood_stop r Q (je + 1) hQm (by omega) fun j ω h => h.1
  exact ⟨τ, hτ, hal, fun ω j hj hjτ => (hbef ω j hjτ).2 hj, fun ω h =>
    hfull ω fun j hj => h j (by omega)⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The first node of a leg from `203` times its start time on, on a grid of mesh at most one. -/
private theorem runInstance_node (r : Run l n Ωs) {jT : ℕ} (hmesh : r.g.mesh ≤ 1)
    (h0 : 0 < r.t 0) (hT : 203 * r.t 0 ≤ r.t jT) :
    ∃ j' ≤ jT, 203 * r.t 0 ≤ r.t j' ∧ r.t j' ≤ 203 * r.t 0 + 1 := by
  classical
  have hex : ∃ j, 203 * r.t 0 ≤ r.t j := ⟨jT, hT⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hT, Nat.find_spec hex, ?_⟩
  have h1 : Nat.find hex ≠ 0 := fun h => by
    have := Nat.find_spec hex
    rw [h] at this
    linarith
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h1
  have h2 := Nat.find_min hex (m := i) (by omega)
  have h3 := step_le_mesh r.g (r.k₀ + i)
  rw [hi]
  change r.t (i + 1) - r.t i ≤ _ at h3
  change r.t (i + 1) ≤ _
  linarith [not_le.1 h2]

end Stop

/-! ### A square of side at least `M` -/

private theorem runInstance_cyc {L N : ℕ} [NeZero L] (hN : N ≤ L) {i j : ℕ} (hi : i < N)
    (hj : j < N) : cyclicDist (i : ZMod L) (j : ZMod L) ≤ N := by
  have key : ∀ a b : ℕ, a ≤ b → b < N → ((b : ZMod L) - (a : ZMod L)).val ≤ N := by
    intro a b hab hb
    rw [← Nat.cast_sub hab, ZMod.val_cast_of_lt (by omega)]
    omega
  unfold cyclicDist
  rcases le_total i j with h | h
  · exact (min_le_right _ _).trans (key i j h hj)
  · exact (min_le_left _ _).trans (key j i h hi)

/-- A square of `N²` sites and of diameter at most `N`, for `N ≤ L`. -/
private theorem runInstance_square {L N : ℕ} [NeZero L] (hN : N ≤ L) :
    ∃ S : Finset (Site L), S.card = N * N ∧ ∀ x ∈ S, ∀ z ∈ S, torusDist x z ≤ N := by
  classical
  refine ⟨Finset.univ.image fun p : Fin N × Fin N => (((p.1 : ℕ) : ZMod L), ((p.2 : ℕ) : ZMod L)),
    ?_, ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hv : ∀ i : Fin N, (((i : ℕ) : ZMod L)).val = i := fun i =>
      ZMod.val_cast_of_lt (i.isLt.trans_le hN)
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h1' := congrArg ZMod.val h1
    have h2' := congrArg ZMod.val h2
    simp only [hv] at h1' h2'
    exact Prod.ext (Fin.ext h1') (Fin.ext h2')
  · intro x hx z hz
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 hz
    unfold torusDist
    exact max_le (runInstance_cyc hN p.1.isLt p'.1.isLt) (runInstance_cyc hN p.2.isLt p'.2.isLt)

/-! ### The singular values on the last leg -/

/-- The parameters of §30 for a leg of the evolution at `lo, pr`. -/
def runInstance_par (lo : LowPar) (pr : CenPar) : RespPar :=
  ⟨lo.gp, lo.aH, lo.CX, lo.Kt, lo.Kt, lo.Kt, lo.κm, lo.κp,
    refSched (4 * pr.k) (1 / pr.H₂) pr.H₂, 1 / pr.H₂, pr.H₂, pr.H₂⟩

/-- The premises of (30.1) [low:E:1] on the last leg at the constants `η, C_a, a_max, c_vol, N₀`:
the run with a stop `σ`, a restart node `j'` and an event `A`, the end node `T`, and a square patch
`S`, larger than `a_*K`; the history `ω` lies in `A`, is not stopped up to `T`, and has the entry
bounds before `T`. -/
def runInstance_SingPrem (lo : LowPar) (pr : CenPar) (M η Ca amax cvol N0 : ℝ) (h : CenHost)
    (ω : h.Ω) (S : Finset (Site h.L)) : Prop :=
  ∃ (Ng : ℝ) (σ : h.Ω → ℕ) (j' jT : ℕ) (A : Set h.Ω),
    RunInput (runInstance_par lo pr) lo.pow cvol Ng N0 pr.AF (h.R.leg (pr.J M)) σ j'
      (h.Gl (pr.J M)) A ∧
    ScaleOK (h.R.leg (pr.J M)) j' jT (aStar M) η Ca amax ∧
    PatchOK (h.R.leg (pr.J M)).γ ((h.R.leg (pr.J M)).t jT) (aStar M) η S ∧
    (h.R.leg (pr.J M)).k₀ + jT = h.kT pr M ∧ ω ∈ A ∧ jT < σ ω ∧
    CapOn (h.R.leg (pr.J M)) ω jT (1 / 2) (η * aStar M * (h.R.leg (pr.J M)).t jT) ∧
    ⌊aStar M * h.K M⌋₊ < S.card

set_option maxHeartbeats 1000000 in
-- one proof: the order of the constants, the stop, the event and the patch share one context
/-- (30.1) [low:E:1] at the last time on every central evolution: on a history of the common event
of §32 its premises hold for one square patch `S` of more than `a_*K` sites, at the constants of
`resp_singular_chain`, and outside a small event at most `a_*K` singular values on `S` exceed
`e^{−c_s a_* T}`. -/
theorem runInstance_sing (lo : LowPar) (hlo : lo.OK) : ForHosts' lo fun lo pr _ M h =>
    (runInstance_par lo pr).OK ∧
    ∃ (cs η Ca amax cvol N0 : ℝ) (S : Finset (Site h.L)), 0 < cs ∧ 0 < η ∧ 1 ≤ Ca ∧ 0 < amax ∧
      0 < cvol ∧
      (∀ ω ∈ h.warm, h.GrowGood lo pr M ω →
        runInstance_SingPrem lo pr M η Ca amax cvol N0 h ω S) ∧
      h.μ {ω | ω ∈ h.warm ∧ h.GrowGood lo pr M ω ∧ ¬ SingLe (h.dT pr M ω) S ⌊aStar M * h.K M⌋₊
        (Real.exp (-(cs * aStar M * lastTime M)))} ≤ h.small := by
  classical
  obtain ⟨a1, -, -, a4, a5, a6, -, -, -, -, -, -, -, -, -, hCq, -, -, -, hCF, -⟩ := hlo
  unfold ForHosts' InLow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with kt hkt
  refine Eventually.of_forall fun sl => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with cx hcx
  unfold InOrder
  filter_upwards [eventually_ge_atTop 600] with k hk
  refine Eventually.of_forall fun H₁ => Eventually.of_forall fun τ =>
    Eventually.of_forall fun α => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ hH₂
  have hp : (runInstance_par (lo.out kt sl c cx H₂)
      ⟨k, H₁, τ, α, H₂, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).OK :=
    ⟨⟨by change 0 < lo.gp.q; rw [a1]; norm_num, a1.le, hc, hH₂⟩, by change 0 < cx; linarith, a4,
      by change lo.κm ≤ lo.κp; linarith,
      refSched_valid (by change 600 ≤ 4 * k; omega) (by positivity) hH₂,
      (div_le_one (by linarith)).2 hH₂, by change 264 < 4 * k; omega⟩
  obtain ⟨cs, η, Ca, amax, cvol, hcs, -, hη, hCa, hamax, -, hcvol, AF0, HS⟩ :=
    resp_singular_chain _ lo.pow hp (by unfold LowPar.pow; linarith)
  refine Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_ge_atTop (lo.Cq + 1 + 12 * cx ^ 2)] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with Rs hRs
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ =>
    Eventually.of_forall fun H₃ e _ => ?_
  filter_upwards [Ioc_mem_nhdsGT hcvol] with cv hcv
  filter_upwards [eventually_ge_atTop AF0, eventually_ge_atTop (0 : ℝ)] with AF hAF hAF0
  obtain ⟨N0', HS⟩ := HS AF hAF
  filter_upwards [eventually_ge_atTop N0'] with N0 hN0
  have hC₁0 : 1 ≤ C₁ := by nlinarith
  obtain ⟨B, hBdef⟩ : ∃ B, B = 300 + H₂ := ⟨_, rfl⟩
  have hB : 300 ≤ B := by linarith
  have hB1 : 0 < B := by linarith
  have hmin : 0 < min η 1 := lt_min hη one_pos
  obtain ⟨ε, hε, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ B * ε ≤ min η 1 ∧ 4 * cx * ε ≤ 1 ∧
      Ca * ε ≤ 1 ∧ ε ≤ amax := by
    have p1 : 0 < min η 1 / B := by positivity
    have p2 : 0 < 1 / (4 * cx) := by positivity
    have p3 : 0 < 1 / Ca := by positivity
    have hle : ∀ {x y z : ℝ}, 0 < x → y ≤ z / x → x * y ≤ z := fun hx hy => by
      rwa [le_div_iff₀ hx, mul_comm] at hy
    refine ⟨min (min η 1 / B) (min (1 / (4 * cx)) (min (1 / Ca) amax)),
      lt_min p1 (lt_min p2 (lt_min p3 hamax)),
      hle hB1 (min_le_left _ _), hle (by positivity) ?_, hle (by positivity) ?_, ?_⟩ <;> simp
  filter_upwards [runInstance_rows (C₁ := C₁) (Rs := Rs) (C := lo.Cq + 1) (by linarith)
    (by linarith) (by linarith) hε, eventually_ge_atTop (4 * (lo.Cq + 1)),
    Real.tendsto_log_atTop.eventually_ge_atTop (lo.Cq + 1)] with M hrows hM4 hΛC h hok
  obtain ⟨hM, hΛ, hJ, -, -, -, ha0, haone, r4, hT, r5, r6⟩ := hrows
  set pr : CenPar := ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ with hpr
  refine ⟨hp, ?_⟩
  have hKr : CenRange (lo.Cq + 1) M (h.K M) (pVol h.L) := hok.range.1
  obtain ⟨-, hK1, hK2, -, -⟩ := hKr
  have hM0 : 0 < M := by linarith
  obtain ⟨Ng, hhyp⟩ := id hok.hyps
  -- the leg
  set r := h.R.leg (pr.J M) with hr
  set jT := h.R.ret (pr.J M + 1) - h.R.ret (pr.J M) with hjT
  have hcoh := hok.coh
  have hk0 : r.k₀ = h.R.ret (pr.J M) := hcoh.2.1 _
  have hg : r.g = (h.R.leg 0).g := (hcoh.2.2.1 (pr.J M)).2.2.2.1
  have hγ : r.γ = 1 / h.K M := (hcoh.2.2.1 (pr.J M)).2.1.trans hok.scale.2
  have hret : h.R.ret (pr.J M) < h.R.ret (pr.J M + 1) := hcoh.1 (Nat.lt_succ_self _)
  have hkT : r.k₀ + jT = h.R.ret (pr.J M + 1) := by omega
  have ht0 : r.t 0 = tN h.R (pr.J M) := by
    unfold Run.t tN
    rw [hg, hk0, add_zero]
  have htT : r.t jT = lastTime M := by
    rw [← hok.nodes.2.1]
    unfold Run.t tN
    rw [hg, hkT]
  have hRH := hhyp (pr.J M)
  rw [← hr] at hRH
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  have hK0 : 0 < h.K M := by rw [hγ] at hγ0; exact one_div_pos.1 hγ0
  have hmono : Monotone r.t := fun a b hab => chain_time_mono _ (by omega)
  -- the scales
  have hrow := r6 (h.K M) hK0 hK1
  set TJ := tN h.R (pr.J M) with hTJ
  have hTJe : TJ = levelTime C₁ Rs M (cenJ C₁ Rs M) :=
    hok.nodes.1 _ (by change 1 ≤ cenJ C₁ Rs M; omega) le_rfl
  rw [← hTJe] at hrow
  set T := lastTime M with hTd
  set a := aStar M with ha
  have hTJ1 : C₁ * Real.log M ≤ TJ := by
    rw [hTJe]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  have hTJ2 : lo.Cq + 1 + 12 * cx ^ 2 ≤ TJ :=
    hC₁.trans (le_trans (le_mul_of_one_le_right (by linarith) hΛ) hTJ1)
  have hTJ0 : 1 ≤ TJ := by nlinarith
  have hΛTJ : Real.log M ≤ TJ := (le_mul_of_one_le_left (by linarith) hC₁0).trans hTJ1
  have hKM : h.K M ≤ M := by
    refine hK2.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  have hlogK : Real.log (h.K M) ≤ TJ := (Real.log_le_log hK0 hKM).trans hΛTJ
  have hsT : 0 ≤ √T := Real.sqrt_nonneg _
  have hsK : 0 ≤ √(1 / h.K M) := Real.sqrt_nonneg _
  have hTK : 0 ≤ T * √(1 / h.K M) := mul_nonneg hT.le hsK
  obtain ⟨E, hEdef⟩ : ∃ E, E = 1 + TJ + Real.log M + √T + T * √(1 / h.K M) := ⟨_, rfl⟩
  rw [← hEdef] at hrow
  have hE1 : 1 ≤ E := by linarith
  have haT0 : 0 < a * T := mul_pos ha0 hT
  have haTT : a * T ≤ T := mul_le_of_le_one_left hT.le haone
  have hbig : ∀ y : ℝ, y ≤ B → y * E ≤ min η 1 * (a * T) := fun y hy =>
    calc y * E ≤ B * E := mul_le_mul_of_nonneg_right hy (by linarith)
      _ ≤ B * (ε * (a * T)) := mul_le_mul_of_nonneg_left hrow hB1.le
      _ = B * ε * (a * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e1 haT0.le
  have hηa : min η 1 * (a * T) ≤ η * (a * T) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) haT0.le
  have h204 : 203 * TJ + 1 ≤ min η 1 * (a * T) := by
    have := hbig 204 (by linarith)
    linarith
  have h204η : 203 * TJ + 1 ≤ η * T :=
    h204.trans (mul_le_mul (min_le_left _ _) haTT haT0.le hη.le)
  have h204T : 203 * TJ + 1 ≤ T :=
    h204.trans ((mul_le_mul (min_le_right _ _) haTT haT0.le zero_le_one).trans_eq (one_mul T))
  have hsKa : √(1 / h.K M) ≤ ε * a := by
    have q : T * √(1 / h.K M) ≤ T * (ε * a) := by linarith
    exact le_of_mul_le_mul_left q hT
  have hrow2 : 4 * cx * √(1 / h.K M) ≤ 1 := by
    have q1 : 4 * cx * √(1 / h.K M) ≤ 4 * cx * (ε * a) :=
      mul_le_mul_of_nonneg_left hsKa (by linarith)
    have q2 : 4 * cx * ε * a ≤ 1 := (mul_le_of_le_one_left ha0.le e2).trans haone
    linarith
  have hCa1 : Ca * √(1 / h.K M) ≤ a := by
    have q1 : Ca * √(1 / h.K M) ≤ Ca * (ε * a) :=
      mul_le_mul_of_nonneg_left hsKa (by linarith)
    have q2 : Ca * ε * a ≤ a := mul_le_of_le_one_left ha0.le e3
    linarith
  have hCa2 : Ca ≤ a ^ 2 * T := by
    have q : Ca ≤ 1 / ε := by rw [le_div_iff₀ hε]; exact e3
    exact q.trans r5
  -- the patch
  set N := ⌈M⌉₊ with hN
  have hNM : M ≤ N := Nat.le_ceil M
  have hN2 : (N : ℝ) ≤ 2 * M := by linarith [Nat.ceil_lt_add_one hM0.le]
  have hNp : (0 : ℝ) < N := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlogN : Real.log N ≤ 1 + Real.log M := by
    refine (Real.log_le_log hNp hN2).trans ?_
    rw [Real.log_mul two_ne_zero hM0.ne']
    linarith
  have hL0 : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
  have hNL : N ≤ h.L := by
    have h1 := hok.vol.2
    unfold pVol at h1
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 : Real.log N ≤ Real.log h.L := by linarith
    exact_mod_cast (Real.log_le_log_iff hNp hL0).1 h2
  obtain ⟨S, hSc, hSd⟩ := runInstance_square hNL
  have hSbig : ⌊a * h.K M⌋₊ < S.card := by
    refine (Nat.floor_lt (mul_pos ha0 hK0).le).2 ?_
    rw [hSc]
    push_cast
    have h1 : a * h.K M ≤ M := (mul_le_of_le_one_left hK0.le haone).trans hKM
    have h2 : 4 ≤ M := by linarith
    nlinarith
  have hpatch : PatchOK r.γ (r.t jT) a η S := by
    rw [hγ, htT]
    have q0 := (hbig 5 (by linarith)).trans hηa
    refine ⟨fun x hx z hz => ?_, ?_⟩
    · have h1 : (torusDist x z : ℝ) ≤ N := by exact_mod_cast hSd x hx z hz
      have h2 : Real.log (1 + (torusDist x z : ℝ)) ≤ Real.log (2 * N) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul two_ne_zero hNp.ne'] at h2
      have h3 : η * (a * T) ≤ η * T := mul_le_mul_of_nonneg_left haTT hη.le
      linarith
    · rw [hSc, one_div_one_div, Nat.cast_mul, Real.log_mul hNp.ne' hNp.ne', mul_assoc]
      linarith
  -- the node after `203T_J`
  have hNg : 1 ≤ Ng := by
    obtain ⟨-, -, -, -, h5, -⟩ := hRH.2.2.2.2.1
    refine le_trans ?_ h5
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne h.L))
  have hmesh : r.g.mesh ≤ 1 := by
    obtain ⟨-, -, -, -, -, h6, -⟩ := hRH.2.2.2.2.1
    exact h6.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg
      (by have : 0 ≤ pr.AF := hAF0; linarith))
  obtain ⟨j', hj', hj1, hj2⟩ := runInstance_node r hmesh (by rw [ht0]; linarith)
    (jT := jT) (by rw [ht0, htT]; linarith)
  rw [ht0] at hj1 hj2
  -- the stop
  set lo' := lo.out kt sl c cx H₂ with hlo'
  obtain ⟨σ, hσ, hal, hsb, hfull⟩ := runInstance_stop (runInstance_par lo' pr) r hRH
    (h.Gl (pr.J M)) j' jT (by rw [hkT]; exact hok.nodes.2.2)
  -- the event
  have h0k : h.R.ret 0 ≤ r.k₀ + j' := by
    have := hcoh.1.monotone (Nat.zero_le (pr.J M))
    omega
  have hpast := gridPast_mono (ι := Site h.L) (n := h.n) (Ωs := h.Ωs) h0k
  set A : Set h.Ω := h.warm ∩ ({ω | j' < σ ω} ∩ {ω | EnvLe (r.dat ω j') (2 * r.t j') 0}) with hA
  have hAm : MeasurableSet[gridPast (r.k₀ + j')] A :=
    MeasurableSet.inter (hpast _ hok.warmData.2.2) ((unifLegGood_lt_meas r hσ j').inter
      (unifLegGood_envLe_meas r lo'.gp lo'.aH Ng pr.N0 pr.AF lo'.pow hRH j' _ _))
  have hin : RunInput (runInstance_par lo' pr) lo'.pow cvol Ng N0' pr.AF r σ j'
      (h.Gl (pr.J M)) A := by
    refine RunInput.mono (N0 := pr.N0) (cv := pr.cv) (D := lo'.pow) (A := A)
      ⟨hRH, ?_, hσ, hal, ?_, hAm, fun ω hω => hω.2, hsb⟩ subset_rfl hAm hN0 hcv.2 le_rfl
    · rw [hγ, div_div_eq_mul_div, div_one]
      exact hok.vol.1
    · rw [hγ, one_div_one_div]
      linarith
  have hsc : ScaleOK r j' jT a η Ca amax := by
    refine ⟨hj', ?_, r4.trans e4, ?_, ?_⟩
    · rw [hγ]; exact hCa1
    · rw [htT]; exact hCa2
    · rw [htT]; linarith
  -- a history of the common event
  have hhist : ∀ ω ∈ h.warm, h.GrowGood lo' pr M ω → ω ∈ A ∧ jT < σ ω ∧
      CapOn r ω jT (1 / 2) (η * a * r.t jT) := by
    rintro ω hwarm ⟨hgg, hln, henv⟩
    have hleg := hgg.1 (pr.J M) (Nat.lt_succ_self _)
    have hcap : ∀ j ≤ jT, LogCapLe (r.dat ω j) (η * a * T) := by
      intro j hj x x' z
      refine ((hleg j hj).2.2 x x' z).trans (Real.exp_le_exp.2 ?_)
      change H₂ * (1 + TJ + Real.log M) +
        H₂ * (√(r.t j - r.t 0) + (r.t j - r.t 0) * √r.γ) ≤ _
      have q1 : r.t j - r.t 0 ≤ T := by
        have := hmono hj
        rw [htT] at this
        linarith
      have q2 := Real.sqrt_le_sqrt q1
      have q3 := mul_le_mul_of_nonneg_right q1 hsK
      rw [hγ]
      have q4 : (1 + TJ + Real.log M) +
          (√(r.t j - r.t 0) + (r.t j - r.t 0) * √(1 / h.K M)) ≤ E := by
        linarith
      have q5 := mul_le_mul_of_nonneg_left q4 (by linarith : 0 ≤ H₂)
      have q6 := hbig H₂ (by linarith)
      linarith
    -- the envelopes
    set u := r.t j' - TJ with hu
    have hu1 : 12 * cx ^ 2 ≤ u := by
      rw [hu]
      nlinarith
    have henvj : ∀ j ≤ jT, EnvLe (r.dat ω j) (TJ + cx * (√(1 + (r.t j - r.t 0)) +
        (r.t j - r.t 0) * √r.γ)) (cx * (1 + Real.log (2 + (r.t j - r.t 0)))) := henv
    have hσ1 : σ ω = jT + 1 := by
      refine hfull ω fun j hj => ⟨⟨(hleg j hj).1, (hleg j hj).2.1⟩, fun hjj => ?_⟩
      have hjj' := hmono hjj
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hln j hj (hj1.trans hjj')
      rw [hok.sched.1] at n6
      refine ⟨n1, n2, n3, n4, n5, n6, ?_⟩
      have hv : 0 ≤ r.t j - r.t j' := by linarith
      have e : r.t j - r.t 0 = u + (r.t j - r.t j') := by rw [hu, ht0]; ring
      have e2 : r.t j' = TJ + u := by rw [hu]; ring
      have q := henvj j hj
      rw [e] at q
      obtain ⟨w1, w2, -⟩ := runInstance_env_row (s := TJ) (g := √r.γ) hcx (by linarith) hu1 hv
        (by rw [hγ]; exact hrow2)
      rw [← e2] at w1 w2
      exact runInstance_env_mono q w1 w2
    have hen0 : EnvLe (r.dat ω j') (2 * r.t j') 0 := by
      have e : r.t j' - r.t 0 = u := by rw [hu, ht0]
      have e2 : r.t j' = TJ + u := by rw [hu]; ring
      have q := henvj j' hj'
      rw [e] at q
      obtain ⟨-, -, w3⟩ := runInstance_env_row (s := TJ) (g := √r.γ) hcx (by linarith) hu1 le_rfl
        (by rw [hγ]; exact hrow2)
      rw [← e2] at w3
      refine runInstance_env_mono q ?_ w3
      have : 0 ≤ cx * (1 + Real.log (2 + u)) := by
        have := Real.log_nonneg (by nlinarith : 1 ≤ 2 + u)
        exact mul_nonneg (by linarith) (by linarith)
      linarith
    exact ⟨⟨hwarm, by change j' < σ ω; omega, hen0⟩, by omega, fun j hj _ => by
      rw [htT]; exact hcap j hj⟩
  refine ⟨cs, η, Ca, amax, cvol, N0', S, hcs, hη, hCa, hamax, hcvol, fun ω hw hG => ?_, ?_⟩
  · obtain ⟨g1, g2, g3⟩ := hhist ω hw hG
    exact ⟨Ng, σ, j', jT, A, hin, hsc, hpatch, hkT, g1, g2, g3, hSbig⟩
  · have key := HS h.L h.n h.Ωs h.P r Ng σ j' jT (h.Gl (pr.J M)) A a (fun _ => S) hin hsc
      (fun U => @MeasurableSet.const _ (gridPast (r.k₀ + j')) (S = U)) fun _ _ => hpatch
    have hprob : IsProbabilityMeasure (gridMeasure (ι := Site h.L) h.P) := by
      unfold gridMeasure stdGauss; infer_instance
    have hL2 : (1 : ℝ) ≤ (h.L : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne h.L))
    refine (measure_mono ?_).trans (key.trans ((mul_le_of_le_one_right' prob_le_one).trans
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hL2 ?_))))
    · rintro ω ⟨hw, hG, hn⟩
      obtain ⟨g1, g2, g3⟩ := hhist ω hw hG
      refine ⟨g1, g2, g3, fun hs => hn ?_⟩
      rw [htT, hγ, div_div_eq_mul_div, div_one] at hs
      exact hs
    · unfold LowPar.pow
      linarith

/-- On every central evolution some history of the run has the estimates at every return and the
common event of §32, and on the last leg all premises and the conclusion of (30.1) [low:E:1] for a
square patch of more than `a_*K` sites. -/
theorem runInstance_singAt (lo : LowPar) (hlo : lo.OK) : ForHosts' lo fun lo pr _ M h =>
    ∃ ω ∈ h.warm, h.RunGood lo pr M ω ∧ h.GrowGood lo pr M ω ∧ (runInstance_par lo pr).OK ∧
      ∃ (cs η Ca amax cvol N0 : ℝ) (S : Finset (Site h.L)), 0 < cs ∧ 0 < η ∧ 1 ≤ Ca ∧
        0 < amax ∧ 0 < cvol ∧ runInstance_SingPrem lo pr M η Ca amax cvol N0 h ω S ∧
        SingLe (h.dT pr M ω) S ⌊aStar M * h.K M⌋₊
          (Real.exp (-(cs * aStar M * lastTime M))) := by
  refine runInstance_history lo hlo (P := fun lo pr _ M h ω => (runInstance_par lo pr).OK ∧
    ∃ (cs η Ca amax cvol N0 : ℝ) (S : Finset (Site h.L)), 0 < cs ∧ 0 < η ∧ 1 ≤ Ca ∧
      0 < amax ∧ 0 < cvol ∧ runInstance_SingPrem lo pr M η Ca amax cvol N0 h ω S ∧
      SingLe (h.dT pr M ω) S ⌊aStar M * h.K M⌋₊ (Real.exp (-(cs * aStar M * lastTime M))))
    ((runInstance_sing lo hlo).mono fun lo pr e M h H => ?_)
  obtain ⟨hp, cs, η, Ca, amax, cvol, N0, S, q1, q2, q3, q4, q5, H1, H2⟩ := H
  refine (measure_mono ?_).trans H2
  rintro ω ⟨w, -, g, n⟩
  exact ⟨w, g, fun hs => n ⟨hp, cs, η, Ca, amax, cvol, N0, S, q1, q2, q3, q4, q5, H1 ω w g, hs⟩⟩

/-! ### Checks -/

/-- `run_instance` at one point of the constants with `M ≥ 1` and order at least `600`: the premises
on the energy and on the observation hold at the energy `0` for the transmission and for the density
of states at the center `1/M ≠ 0`, and each has its evolution and its history. -/
example : ∃ (lo : LowPar) (C kt sl c cx : ℝ) (pr : CenPar) (e M : ℝ), lo.OK ∧ 0 < e ∧ 600 ≤ pr.k ∧
    1 ≤ M ∧ 0 < pr.cv / C ∧ CenEnergy M 0 ∧ ObsVol C pr.cv 0 M 0 (.spectral (pr.cv / C) M⁻¹) ∧
    ∀ o ∈ ({.transmission, .spectral (pr.cv / C) M⁻¹} : Set Obs),
      ∃ h : CenHost, h.OK (lo.warm kt c pr.H₂) pr e M ∧ h.o = o ∧ h.u = 0 ∧
        ∃ ω ∈ h.warm, h.RunGood (lo.out kt sl c cx pr.H₂) pr M ω ∧
          h.GrowGood (lo.out kt sl c cx pr.H₂) pr M ω := by
  obtain ⟨lo, C, kt, sl, c, cx, hlo, hC, -, H⟩ := run_instance
  obtain ⟨_, _, _, _, pr, e, M, he, ⟨h1, h2⟩, h3⟩ := lowOrder_point
    ((InLow.of_order (H.and (inner_order lo hlo))).and (first_constants lo hlo))
  obtain ⟨-, -, hcv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hM, -⟩ := h3
  have hu := runInstance_zero hM
  have ho : ObsVol C pr.cv 0 M 0 (.spectral (pr.cv / C) M⁻¹) := by
    refine ⟨mul_div_cancel₀ _ (by linarith), ?_⟩
    have h3 : 1 ≤ height M (1 / M) := le_add_of_nonneg_right (le_max_right _ _)
    have h4 : 0 < M := by linarith
    rw [zero_sub, abs_neg, abs_of_pos (by positivity), scale, div_div_eq_mul_div, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) h4.le
  refine ⟨lo, C, kt, sl, c, cx, pr, e, M, hlo, he, h2.1, hM, by positivity, hu, ho, ?_⟩
  rintro o (rfl | rfl)
  · exact h1 _ 0 hu trivial
  · exact h1 _ 0 hu ho

/-- The uniform estimates of §18.2 [re:uniform] on one evolution of `run_instance`, for the
transmission at the energy `0`, with `J ≥ 2`. The constants are those of `runUnif_retGood_all'`: at
them its statement `runEst_UnifAt` holds for every run, with thresholds below the constants of the
order. The start event is the warm event, which has positive probability; `runEst_host'` supplies
every premise on the run, and the bound holds with the low source ceilings through order 30. The
same evolution has a warm history with the estimates at every return and the common event of
§32. -/
example : ∃ (lo : LowPar) (kt sl c cx : ℝ) (pr : CenPar) (e M : ℝ) (h : CenHost), lo.OK ∧ 0 < e ∧
    600 ≤ pr.k ∧ 1 ≤ M ∧ 2 ≤ pr.J M ∧ h.OK (lo.warm kt c pr.H₂) pr e M ∧ h.o = .transmission ∧
    h.u = 0 ∧
    (∃ (S : ℕ → ℝ) (Hn An C1 Rs cp δj a0 : ℝ), (∀ j ≤ pr.k + 10, S j ≤ srcOf sl pr.H₁ j) ∧
      Hn ≤ pr.H₂ ∧ An ≤ pr.H₂ ∧ 62 * C1 ≤ pr.C₁ ∧ Rs ≤ pr.Rs ∧ pr.cv ≤ cp ∧ 0 < δj ∧ 0 < a0 ∧
      runEst_UnifAt (lo.warm kt c pr.H₂) pr.k pr.H₁ pr.τ pr.α Hn An C1 Rs cp δj a0 pr.AF pr.N0 S) ∧
    MeasurableSet[gridPast (h.R.ret 0)] h.warm ∧ 0 < h.μ h.warm ∧
    h.μ {ω | ω ∈ h.warm ∧ ∃ i ∈ Finset.Icc 1 (pr.J M + 1), h.Reach ω i ∧
      ¬ RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (srcOf sl pr.H₁) h.ms lo.ρ₀ lo.κm
        i} ≤ h.small ∧
    ∃ ω ∈ h.warm, h.RunGood (lo.out kt sl c cx pr.H₂) pr M ω ∧
      h.GrowGood (lo.out kt sl c cx pr.H₂) pr M ω := by
  obtain ⟨lo, C, hlo, -, H⟩ := host_stmt_holds 0
  obtain ⟨kt, sl, c, cx, pr, e, M, he, ⟨h1, h2⟩, h3, h4⟩ := lowOrder_point
    ((H.and (runInstance_history lo hlo (P := fun _ _ _ _ _ _ => True) (runInstance_true lo))).and
      ((runEst_constants' lo hlo).and (.of_order (inner_order lo hlo))))
  obtain ⟨hC₁, hRs1, -, hcv8, S, Hn, An, C1, Rs, cp, δj, a0, δ, hS, hHn, hAn, hC1, hC1C, hRs, hcv,
    ha0, hδ0, hδ1, hδj, hδa, hU, hM, hΛ, hJ, hlast, hΛT, hrow⟩ := h3
  obtain ⟨h, ok, ho, hu⟩ := h1 .transmission 0 (runInstance_zero hM) trivial
  obtain ⟨ω, w, g1, g2, -⟩ := h2 h ok
  have hV := runInstance_vol (hΛ.trans hΛT) ok.vol.2
  have hpos : 0 < h.μ h.warm := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    obtain ⟨ω', hω'⟩ := runInstance_outside hV (B := fun i => if i = 0 then h.warm else h.warmᶜ)
      fun i => by
        split_ifs
        · rw [h0]; exact zero_le
        · exact ok.warmP
    exact hω' 1 (hω' 0)
  exact ⟨lo, kt, sl, c, cx, pr, e, M, h, hlo, he, h4.1, hM, hJ, ok, ho, hu,
    ⟨S, Hn, An, C1, Rs, cp, δj, a0, hS, hHn, hAn, hC1C, hRs, hcv, hδ0.trans_le hδj, ha0, hU⟩,
    ok.warmData.2.2, hpos,
    runEst_host' ok hC₁ hRs1 hcv8 hS hHn hAn hC1 hC1C hRs hcv ha0 hδ1 hδj hδa hU hM hΛ hJ hlast
      hΛT hrow, ω, w, g1, g2⟩

/-- The growth estimate (32.3) [growth:required] on one evolution of `run_instance`, for the
transmission at the energy `0`, with `J ≥ 2`: one warm history of the run has the estimates at every
return and the common event of §32, the premises of `growth_required'` hold, and so does its
conclusion for every candidate of the family. -/
example : ∃ (lo : LowPar) (kt sl c cx : ℝ) (pr : CenPar) (e M : ℝ) (h : CenHost), lo.OK ∧ 0 < e ∧
    600 ≤ pr.k ∧ 1 ≤ M ∧ 2 ≤ pr.J M ∧ h.OK (lo.warm kt c pr.H₂) pr e M ∧ h.o = .transmission ∧
    h.u = 0 ∧ ∃ ω ∈ h.warm, h.RunGood (lo.out kt sl c cx pr.H₂) pr M ω ∧
      h.GrowGood (lo.out kt sl c cx pr.H₂) pr M ω ∧
      runInstance_GrowAt (lo.out kt sl c cx pr.H₂) pr M h ω :=
  runInstance_point (Q := fun _ lo pr _ M h => ∃ ω ∈ h.warm, h.RunGood lo pr M ω ∧
    h.GrowGood lo pr M ω ∧ runInstance_GrowAt lo pr M h ω) fun lo hlo => runInstance_growAt lo hlo

/-- The estimate (30.1) [low:E:1] on the last leg of one evolution of `run_instance`, for the
transmission at the energy `0`, with `J ≥ 2`: at one warm history of the run with the estimates at
every return and the common event of §32, all premises of `resp_singular_chain` hold for a square
patch of more than `a_*K` sites, and at most `a_*K` singular values on the patch exceed
`e^{−c_s a_* T}`. -/
example : ∃ (lo : LowPar) (kt sl c cx : ℝ) (pr : CenPar) (e M : ℝ) (h : CenHost), lo.OK ∧ 0 < e ∧
    600 ≤ pr.k ∧ 1 ≤ M ∧ 2 ≤ pr.J M ∧ h.OK (lo.warm kt c pr.H₂) pr e M ∧ h.o = .transmission ∧
    h.u = 0 ∧ ∃ ω ∈ h.warm, h.RunGood (lo.out kt sl c cx pr.H₂) pr M ω ∧
      h.GrowGood (lo.out kt sl c cx pr.H₂) pr M ω ∧
      (runInstance_par (lo.out kt sl c cx pr.H₂) pr).OK ∧
      ∃ (cs η Ca amax cvol N0 : ℝ) (S : Finset (Site h.L)), 0 < cs ∧ 0 < η ∧ 1 ≤ Ca ∧
        0 < amax ∧ 0 < cvol ∧
        runInstance_SingPrem (lo.out kt sl c cx pr.H₂) pr M η Ca amax cvol N0 h ω S ∧
        SingLe (h.dT pr M ω) S ⌊aStar M * h.K M⌋₊
          (Real.exp (-(cs * aStar M * lastTime M))) :=
  runInstance_point (Q := fun _ lo pr _ M h => ∃ ω ∈ h.warm, h.RunGood lo pr M ω ∧
    h.GrowGood lo pr M ω ∧ (runInstance_par lo pr).OK ∧
      ∃ (cs η Ca amax cvol N0 : ℝ) (S : Finset (Site h.L)), 0 < cs ∧ 0 < η ∧ 1 ≤ Ca ∧
        0 < amax ∧ 0 < cvol ∧ runInstance_SingPrem lo pr M η Ca amax cvol N0 h ω S ∧
        SingLe (h.dT pr M ω) S ⌊aStar M * h.K M⌋₊
          (Real.exp (-(cs * aStar M * lastTime M)))) fun lo hlo => runInstance_singAt lo hlo

/-- The state at a return of one run of `run_instance_exists`, `J ≥ 2`: at every return
`1 ≤ j ≤ J` the reference matrix `h.Href ω j (ret j)` satisfies all premises of
`runInstance_start`, the root and the gap `q < 1` included, and the state is its response. -/
example : ∃ (lo : LowPar) (kt sl c cx : ℝ) (pr : CenPar) (e M : ℝ) (h : CenHost), lo.OK ∧
    h.OK (lo.warm kt c pr.H₂) pr e M ∧ 2 ≤ pr.J M ∧ ∃ ω ∈ h.warm,
      h.RunGood (lo.out kt sl c cx pr.H₂) pr M ω ∧ h.GrowGood (lo.out kt sl c cx pr.H₂) pr M ω ∧
      ∀ j ∈ Finset.Icc 1 (pr.J M), h.R.ret 0 < h.R.ret j ∧
        0 < remVar (1 / h.K M) (tN h.R j) ∧ RealSym (h.Href ω j (h.R.ret j)) ∧
        ∃ (ν : Site h.L → ℂ) (q : ℝ),
          IsPositiveRoot (h.Href ω j (h.R.ret j)) 0 (remVar (1 / h.K M) (tN h.R j)) ν ∧ 0 ≤ q ∧
          q < 1 ∧ AnalyticGap (analyticQ (Host.green (h.Href ω j (h.R.ret j))
            (remVar (1 / h.K M) (tN h.R j)) ν) (remVar (1 / h.K M) (tN h.R j))) q ∧
          h.R.datAt ω j (h.R.ret j) =
            Host.resp (h.K M) (remVar (1 / h.K M) (tN h.R j)) (h.Href ω j (h.R.ret j)) ν := by
  obtain ⟨lo, kt, sl, c, cx, pr, e, M, h, hlo, ok, hJ, ω, w, g1, g2⟩ := run_instance_exists
  refine ⟨lo, kt, sl, c, cx, pr, e, M, h, hlo, ok, hJ, ω, w, g1, g2, fun j hj => ?_⟩
  obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
  exact ⟨ok.coh.1 (by omega), runInstance_return ok g2 j2⟩

end Anderson2D.Inner

end

end
