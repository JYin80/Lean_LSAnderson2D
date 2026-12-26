module

public import AndersonEdge.Assembly.GrowthRun
public import AndersonEdge.Assembly.ChangeIn
public import AndersonEdge.Restoration.OnPath
public import AndersonEdge.Assembly.Late

/-!
# The realizations of Lemma 26 for a tested component

§38 [sec:growth] on the path of §43 [sec:joint]: the states at the observations, the numbers of the
parts, and the hypotheses of Lemma 26 [lem:volume] at one realization for a component that is tested
at a late round.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.TwoGauss Anderson2D.Growth AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The powers of the size that §38 [sec:growth] uses on a host with `T = c_*u`. -/
theorem growth_sizes (Ct CA cs : ℝ) (hcs : 0 < cs) : ∃ u₀ : ℝ, 6 ≤ u₀ ∧
    ∀ u : ℝ, u₀ ≤ u → Ct * (1 + Real.log u + sizeCut u) * u ^ (1.1 : ℝ) ≤ u ^ (1.2 : ℝ) ∧
      1 ≤ cs * u / actFloor u ∧ 1 ≤ cs * Real.log u ^ 2 ∧ (listCut u : ℝ) ≤ u ∧
      ∀ T : ℝ, 0 ≤ T → T ≤ u → 2 * CA * T / actFloor u ≤ u := by
  obtain ⟨u₁, hu₁, h₁⟩ := AsmPath.component_size (2 * CA)
  have h2 := (isLittleO_log_rpow_atTop (r := 0.1) (by norm_num)).bound
    (c := 1 / (3 * (|Ct| + 1))) (by positivity)
  have h3 := (tendsto_rpow_atTop (y := 0.1 - 4 * fineExp)
    (by unfold fineExp; norm_num)).eventually_ge_atTop (3 * (|Ct| + 1))
  have h4 := (tendsto_rpow_atTop (y := 0.1) (by norm_num)).eventually_ge_atTop (3 * (|Ct| + 1))
  have h5 := (tendsto_rpow_atTop (y := (0.5 : ℝ)) (by norm_num)).eventually_ge_atTop (1 / cs)
  have h6 := Real.tendsto_log_atTop.eventually_ge_atTop (1 / cs + 1)
  obtain ⟨u₂, hu₂⟩ := Filter.eventually_atTop.1 (h2.and (h3.and (h4.and (h5.and h6))))
  refine ⟨max 6 (max u₁ u₂), le_max_left _ _, fun u hu => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨g₁, g₂, g₃⟩ := hu
  obtain ⟨h2, h3, h4, h5, h6⟩ := hu₂ u g₃
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hD : 1 ≤ scaleD u := by unfold scaleD; exact Real.one_le_rpow hu1 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, fun T hT hTu => (h₁ u T g₂ hT hTu).1⟩
  · rw [Real.norm_of_nonneg (Real.log_nonneg hu1),
      Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)] at h2
    obtain ⟨v, hv⟩ : ∃ v, v = u ^ (0.1 : ℝ) := ⟨_, rfl⟩
    have hc : 0 < |Ct| + 1 := by positivity
    have k1 : (|Ct| + 1) * Real.log u ≤ v / 3 := by
      rw [← hv] at h2
      calc (|Ct| + 1) * Real.log u ≤ (|Ct| + 1) * (1 / (3 * (|Ct| + 1)) * v) := by gcongr
        _ = _ := by field_simp
    have k2 : (|Ct| + 1) * sizeCut u ≤ v / 3 := by
      have e : v = u ^ (0.1 - 4 * fineExp) * sizeCut u := by
        rw [hv]; unfold sizeCut; rw [← Real.rpow_add hu0]; ring_nf
      have h7 : 0 ≤ sizeCut u := Real.rpow_nonneg hu0.le _
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right h3 h7]
    have k3 : |Ct| + 1 ≤ v / 3 := by rw [← hv] at h4; linarith
    have k4 : 0 ≤ 1 + Real.log u + sizeCut u := by
      have := Real.log_nonneg hu1
      have : 0 ≤ sizeCut u := Real.rpow_nonneg hu0.le _
      positivity
    have k5 : Ct * (1 + Real.log u + sizeCut u) ≤ v := by
      calc _ ≤ (|Ct| + 1) * (1 + Real.log u + sizeCut u) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self Ct]) k4
        _ ≤ _ := by linarith
    calc _ ≤ v * u ^ (1.1 : ℝ) := mul_le_mul_of_nonneg_right k5 (Real.rpow_nonneg hu0.le _)
      _ = _ := by rw [hv, ← Real.rpow_add hu0]; norm_num
  · have e : actFloor u = u ^ (0.00014 : ℝ) := by
      unfold actFloor scaleD
      rw [← Real.rpow_mul hu0.le]; norm_num
    have hact : 0 < actFloor u := by rw [e]; exact Real.rpow_pos_of_pos hu0 _
    rw [le_div_iff₀ hact, one_mul, e]
    have k1 : u ^ (0.00014 : ℝ) ≤ u ^ (0.5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by
      norm_num)
    have k2 : u = u ^ (0.5 : ℝ) * u ^ (0.5 : ℝ) := by rw [← Real.rpow_add hu0]; norm_num
    have k3 : 1 ≤ cs * u ^ (0.5 : ℝ) := by
      rwa [div_le_iff₀ hcs, mul_comm] at h5
    have k4 : 0 ≤ u ^ (0.5 : ℝ) := Real.rpow_nonneg hu0.le _
    calc _ ≤ 1 * u ^ (0.5 : ℝ) := by linarith
      _ ≤ cs * u ^ (0.5 : ℝ) * u ^ (0.5 : ℝ) := mul_le_mul_of_nonneg_right k3 k4
      _ = cs * u := by rw [mul_assoc, ← k2]
  · have k1 : 0 < 1 / cs := one_div_pos.2 hcs
    have k2 : 1 / cs ≤ Real.log u ^ 2 := by nlinarith
    rwa [div_le_iff₀ hcs, mul_comm] at k2
  · refine (Nat.floor_le (mul_nonneg hu0.le (Real.rpow_nonneg (by linarith) _))).trans ?_
    exact mul_le_of_le_one_right hu0.le (Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num))

/-- (38.2) [eq:D11] at the orders up to the number of labels gives it at every order. -/
theorem budget_all {N k : ℕ} {C : Matrix (Fin N) (Fin N) ℂ} {w : Fin N → ℝ} {g H : ℝ}
    (h : CenteredBudget (min k N) C w g H) : CenteredBudget k C w g H := by
  intro D₀ hD j hj
  rcases Nat.le_total j N with h1 | h1
  · exact h D₀ hD j (le_min hj h1)
  · have h2 := h D₀ hD N (le_min (h1.trans hj) le_rfl)
    rwa [Nat.sub_eq_zero_of_le h1, ← Nat.sub_self N]

/-- The compression by the point columns is the matrix `W^{1/2}CW^{1/2}` on the sites. -/
theorem centM_eq {l N : ℕ} [NeZero l] (w : Fin N → ℝ) (x : Fin N → Site l)
    (G : Matrix (Site l) (Site l) ℂ) (g : ℝ) : centM w x G g = cenA w (G.submatrix x x) g := by
  ext i j
  simp only [centM, cenA, compr, weightA, rdiag, Matrix.sub_apply, Matrix.of_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply]
  push_cast
  ring

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The leg `L` and its guards at a realization, as Lemma 26 [lem:volume] reads them. -/
structure AsmPath.LegRun (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (E : EvoPar) (m : ℕ)
    (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) : Prop where
  /-- The leg is the interval of the path. -/
  leg : Q.IsLeg K H m L
  /-- Its last node is on the grid. -/
  last : L.k₀ + L.nT ≤ n
  /-- The run is alive. -/
  alive : ∀ j ≤ L.nT, (L.st ω j).1 = true
  /-- The root. -/
  root : ∀ j ≤ L.nT, L.pt ω j ∈ rootDomain' (L.H0 ω) L.E L.γ
  /-- The guards. -/
  guard : ∀ j ≤ L.nT, RankGuard (E.c m) (E.S m) E.KV E.KJ E.Ce E.ν L ω j

section Obs

variable {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {C₀ R : ℝ} {jI jT : ℕ} {ob : ℕ → ℕ}

/-- The states at the two ends of an interval are the states of the path with the operator of the
stage. -/
theorem evo_states (hob : Q.ObsGrid H C₀ R jI jT ob) {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ lastLevel)
    {E : EvoPar} {L : ℕ → Leg l n Ωs} {ω : GridSpace (Site l) n Ωs}
    (hL : ∀ m ≤ r, Q.LegRun K H E m (L m) ω) {k : ℕ} (hk : k < jT + r - 1) :
    (Q.evo H jI jT (jT + r - 1) ob L).dp ω k =
        nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H (obsStage jI jT k) ω) (ob k) ω ∧
      (Q.evo H jI jT (jT + r - 1) ob L).dm ω k =
        nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H (obsStage jI jT k) ω) (ob (k + 1)) ω := by
  have h1 := obsStage_le (jI := jI) hr hk
  have hlast : jT + r - 1 ≤ obsLast jT := by unfold obsLast; omega
  obtain ⟨h2, h3, -⟩ := obs_nodes hob (lt_of_lt_of_le hk hlast)
  have h4 := hob.mono k (lt_of_lt_of_le hk hlast)
  have h := hL _ h1
  have h5 := h.leg.nodes.2.2
  rw [h.leg.nodes.2.1, AsmPath.stop, ite_eq_left (h1.trans hr')] at h5
  have h6 : ob k - Q.nd (obsStage jI jT k) ≤ (L (obsStage jI jT k)).nT := by omega
  have h7 : ob (k + 1) - Q.nd (obsStage jI jT k) ≤ (L (obsStage jI jT k)).nT := by omega
  constructor
  · have h8 := leg_state h.leg h.last h6 (h.alive _ h6)
    rw [Nat.add_sub_cancel' h2] at h8
    exact h8
  · have h8 := leg_state h.leg h.last h7 (h.alive _ h7)
    rw [Nat.add_sub_cancel' (h2.trans h4)] at h8
    exact h8

/-- The numbers of parts as functions of the constants satisfy (31.12) [eq:R12] and are at most
`u`. -/
theorem partCap_counts {CA T u : ℝ} {jT : ℕ} {o : ℕ → ℝ} (hCA : 1 ≤ CA)
    (h1 : 1 ≤ T / actFloor u) {K : ℕ}
    (h2 : ∀ k, jT < k → k < K → 1 ≤ T * Real.log u ^ 2 / o (k - 1))
    (h3 : 2 * CA * T / actFloor u ≤ u) :
    (CoverCounts CA T u jT K o fun k => (partCap CA T u jT o k : ℝ)) ∧
      ∀ k < K, (partCap CA T u jT o k : ℝ) ≤ u := by
  have h4 : ∀ k < K, 1 ≤ partBound CA T u jT o k := by
    intro k hk
    unfold partBound
    split_ifs with h
    · nlinarith
    · have h5 := le_min h1 (h2 k (Nat.not_le.1 h) hk)
      nlinarith
  have h5 : ∀ k < K, (partCap CA T u jT o k : ℝ) ≤ partBound CA T u jT o k := by
    intro k hk
    unfold partCap
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (h4 k hk) (Nat.floor_le (by linarith [h4 k hk]))
  refine ⟨⟨fun k => Nat.cast_nonneg _, fun k _ hK hk => ?_, fun k hK hk => ?_⟩, fun k hK => ?_⟩
  · have := h5 k hK
    rwa [partBound, ite_eq_left hk] at this
  · have := h5 k hK
    rwa [partBound, ite_eq_right (Nat.not_le.2 hk)] at this
  · refine (h5 k hK).trans (le_trans ?_ h3)
    unfold partBound
    split_ifs with h
    · rw [← mul_div_assoc]
      have : 0 ≤ CA * T / actFloor u := by
        rw [mul_div_assoc]; exact mul_nonneg (by linarith) (by linarith)
      have e : 2 * CA * T / actFloor u = 2 * (CA * T / actFloor u) := by ring
      rw [e]; linarith
    · calc _ ≤ 2 * CA * (T / actFloor u) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by
        linarith)
        _ = _ := by ring

/-- (31.12) [eq:R12] for a late component in terms of the numbers of parts of the constants. -/
theorem parts_le {CA T u a b Γ : ℝ} {jT K : ℕ} {o : ℕ → ℝ} {c : ℕ → ℕ} (hCA : Γ / min a b ≤ CA)
    (h : CoverCounts (Γ / min a b) T u jT K o fun k => (c k : ℝ)) (h1 : 0 ≤ T / actFloor u)
    (h2 : ∀ k, jT < k → k < K → 0 ≤ T * Real.log u ^ 2 / o (k - 1)) :
    ∀ k, 1 ≤ k → k < K → c k ≤ partCap CA T u jT o k := by
  intro k hk hK
  refine le_trans (Nat.le_floor ?_) (le_max_right _ _)
  unfold partBound
  split_ifs with h3
  · exact (h.early k hk hK h3).trans (mul_le_mul_of_nonneg_right hCA h1)
  · refine (h.late k hK (Nat.not_le.1 h3)).trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    exact le_min h1 (h2 k (Nat.not_le.1 h3) hK)

/-- What §38.1 [sub:growth-1] keeps of a component at `s_w` and at `i` follows from the choice of
§36 [sec:centers] and the bounds of a late component. -/
theorem cand_of_good {κ C₁ : ℝ} {𝒞 : SiteFam} {S : Finset (TileIndex kt kt)}
    {ω : GridSpace (Site l) n Ωs} (h : Q.Good H κ 𝒞 S ω) (hκ : κ ≤ C₁) (hC : 2 ≤ C₁) (hu : 2 ≤ H.u)
    (hm₀ : |Q.m₀.re| ≤ 2 * H.u) (hS : (S.card : ℝ) ≤ H.u) {N : ℕ} {m : ℕ → ℕ}
    (hN : ∀ i, 1 ≤ i → i < N → (tileCover (schedLevels H.u Q.τ) Q.ds
      (markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω)) S jT i).card ≤ m i) :
    Q.CandStart H κ C₁ jT N m S ω ∧ Q.CandSites H S ω := by
  have hu0 : 0 < H.u := by linarith
  have hu1 : 1 ≤ H.u := by linarith
  have hh : 0 < H.h := Real.exp_pos _
  have hL : 0 ≤ listCost H.u := Real.rpow_nonneg hu0.le _
  have hL1 : Real.exp (-listCost H.u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hpow : H.u ^ κ ≤ H.u ^ C₁ := Real.rpow_le_rpow_of_exponent_le hu1 hκ
  have hsize : 0 ≤ Real.log H.u + sizeCut H.u :=
    add_nonneg (Real.log_nonneg hu1) (Real.rpow_nonneg hu0.le _)
  have hnear : ∀ j, H.h * torusDist (Q.Y.site S ω j) (Q.Y.nom S j) ≤ 4 := fun j =>
    (h.near j).trans (by linarith)
  refine ⟨⟨⟨fun j => (Real.exp_pos _).trans_le (h.floor j), h.sum.trans (by norm_num), ?_, ?_, ?_⟩,
    ?_, fun j => ?_, hS, hN⟩, h.inj, hnear⟩
  · rcases Nat.eq_zero_or_pos (Q.Y.num S) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact mul_nonneg (by linarith) hsize
    · refine ((Real.log_le_iff_le_exp (by exact_mod_cast h0)).2 h.count).trans ?_
      rw [add_comm (sizeCut H.u)]
      exact mul_le_mul_of_nonneg_right hκ hsize
  · have h1 : H.u ^ (2 : ℝ) ≤ H.u ^ C₁ := Real.rpow_le_rpow_of_exponent_le hu1 hC
    rw [Real.rpow_two] at h1
    unfold AsmPath.gRe
    split_ifs
    · nlinarith
    · rw [abs_zero]; exact Real.rpow_nonneg hu0.le _
  · unfold AsmPath.gRe
    split_ifs with hf
    · exact Or.inl fun j => (h.top hf j).trans (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
    · exact Or.inr rfl
  · rcases lt_or_ge H.h (Real.exp (-sizeCut H.u)) with hf | hf
    · intro i j hij
      by_contra hne
      have h1 := (h.sep hf i j hne).2
      have h0 : AndersonEdge.torusDist (Q.Y.nom S j) (Q.Y.nom S j) = 0 := by
        simp [AndersonEdge.torusDist, AndersonEdge.cyclicDist]
      rw [hij, h0, Nat.cast_zero, mul_zero] at h1
      linarith [Real.exp_pos (-listCost H.u)]
    · rw [← h.literal hf]; exact h.inj
  · obtain ⟨a, ha, z, hz, hz'⟩ := h.mem j
    refine ⟨a, ha, z, hz, ?_⟩
    have h1 : (AndersonEdge.torusDist (Q.Y.nom S j) z : ℝ) ≤
        AndersonEdge.torusDist (Q.Y.nom S j) (Q.Y.site S ω j) +
          AndersonEdge.torusDist (Q.Y.site S ω j) z := by exact_mod_cast torusDist_tri _ _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hh.le
    rw [mul_add, torusDist_symm (Q.Y.nom S j) (Q.Y.site S ω j)] at h2
    linarith [hnear j]

/-- **(33.4) [eq:L14] at `s_w` for the labels of a component**: the nominal sites, the weights and
the scalar are one of the families of `WarmState.trace`. -/
theorem init_of_warm {κ : ℝ} {𝒞 : SiteFam} {S : Finset (TileIndex kt kt)}
    {ω : GridSpace (Site l) n Ωs} (h : Q.Good H κ 𝒞 S ω) (hw : K.w.Ok κ) (hu : 1 ≤ H.u)
    (hinj : Function.Injective (Q.Y.nom S)) (hW : Q.WarmRec K H ω)
    (hsm : K.w.Ct * (1 + Real.log H.u + sizeCut H.u) * H.u ^ (1.1 : ℝ) ≤ H.u ^ (1.2 : ℝ)) :
    let d := nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 0) ω
    smoothTrace (cenA (Q.Y.wt S ω) (d.G.submatrix (Q.Y.nom S) (Q.Y.nom S)) (Q.gRe H)) +
      diagSum (cenA (Q.Y.wt S ω) (d.G.submatrix (Q.Y.nom S) (Q.Y.nom S)) (Q.gRe H)) ≤
        H.u ^ (1.2 : ℝ) := by
  intro d
  have hu0 : 0 < H.u := by linarith
  have hh : 0 < H.h := Real.exp_pos _
  have hfam : WarmFam K.w.c₁ K.w.C₁ H.u H.h Q.m₀.re (Q.Y.wt S ω) (Q.Y.nom S) (Q.gRe H) := by
    refine ⟨hinj, fun j => (Real.exp_pos _).le.trans (h.floor j), h.sum.trans (by norm_num), ?_⟩
    have hlog : Real.log (1 / H.h) = -Real.log H.h := by rw [one_div, Real.log_inv]
    rcases lt_or_ge H.h (Real.exp (-sizeCut H.u)) with hf | hf
    · refine Or.inl ⟨?_, ?_, fun i j hij => ?_, fun j => (h.top hf j).trans ?_⟩
      · have := (Real.log_lt_iff_lt_exp hh).2 hf
        rw [hlog]; linarith
      · unfold AsmPath.gRe; rw [ite_eq_left hf]
      · refine le_trans ?_ (h.sep hf i j hij).2
        have := mul_le_mul_of_nonneg_right hw.2.2.2.1 (Real.exp_pos (-listCost H.u)).le
        linarith
      · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hu hw.2.2.2.2)
          (Real.exp_pos _).le
    · refine Or.inr ⟨?_, ?_⟩
      · have := (Real.le_log_iff_exp_le hh).2 hf
        rw [hlog]; linarith
      · unfold AsmPath.gRe; rw [ite_eq_right (not_lt.2 hf)]
  have h1 := hW.trace _ _ _ _ hfam
  rw [centM_eq] at h1
  exact h1.trans hsm

/-- **A tested component is a realization of Lemma 26 [lem:volume]**: every condition of
the candidate path through the interval before the round `r`. The guards come from the legs, the
kernel from (34.4) [eq:L17] at the observations, the start from the record at `s_w`, the change at
`i` from (35.5) [eq:I5], and the returns from `ReturnAt`. -/
theorem cand_path (hob : Q.ObsGrid H C₀ R jI jT ob) {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ lastLevel)
    {E : EvoPar} {L : ℕ → Leg l n Ωs} {ω : GridSpace (Site l) n Ωs}
    (hL : ∀ m ≤ r, Q.LegRun K H E m (L m) ω) (hω : ω ∈ Q.Reach K H r)
    (hker : ∀ k < jT + r - 1, KernelStart (nodeSt Q.g H.u (4 - H.d) Q.n₀
      (Q.op K H (obsStage jI jT k) ω) (ob k) ω) E.CG (physTime Q.g H.h (ob k))
        (-(2 * Real.log H.h)))
    {κ C₁ B₀ : ℝ} {m : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k) {S : Finset (TileIndex kt kt)}
    (hS : Q.CandStart H κ C₁ jT (jT + r - 1) m S ω ∧ Q.CandSites H S ω)
    (hinit : let d := nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 0) ω
      smoothTrace (cenA (Q.Y.wt S ω) (d.G.submatrix (Q.Y.nom S) (Q.Y.nom S)) (Q.gRe H)) +
        diagSum (cenA (Q.Y.wt S ω) (d.G.submatrix (Q.Y.nom S) (Q.Y.nom S)) (Q.gRe H)) ≤
          H.u ^ (1.2 : ℝ))
    (hstart : let d := nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 0) ω
      ∀ x z, |Real.log (d.y x)| ≤ B₀ ∧ ‖d.G x z‖ ≤ H.u ^ B₀)
    (hins : let d := nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 1) ω
      let d' := nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 1 ω) (Q.nd 1) ω
      InsStep d d' (Q.Y.wt S ω) (Q.Y.nom S) (Q.Y.site S ω) (listCost H.u / 1000)
        (Real.exp (-(listCost H.u / 40))) ∧
      ∀ x z, |Real.log (d'.y x) - Real.log (d.y x)| ≤ 1 ∧ ‖d'.G x z - d.G x z‖ ≤ 1)
    (hret : ∀ m, 1 ≤ m → m < r → Q.ReturnAt K H m S ω) :
    (Q.cand H κ C₁ jI jT (jT + r - 1) m hm S).Path (Q.evo H jI jT (jT + r - 1) ob L) E B₀ H.u jI
      (jT + r - 1) ω := by
  classical
  obtain ⟨h1, h2, -⟩ := hob.times.insert
  have hlast : jT + r - 1 ≤ obsLast jT := by unfold obsLast; omega
  have hst := fun k (hk : k < jT + r - 1) => evo_states hob hr hr' hL hk
  have hs0 : obsStage jI jT 0 = 0 := by simp [obsStage, (by omega : 0 < jI)]
  have hdp0 := (hst 0 (by omega)).1
  rw [hs0, hob.warm] at hdp0
  have hmem : ∀ y ∈ (Q.cand H κ C₁ jI jT (jT + r - 1) m hm S).nbhd ω, y ∈ Q.labSites S ω := by
    intro y hy
    change y ∈ Finset.univ.image (Q.Y.nom S) ∪ Finset.univ.image (Q.Y.site S ω) at hy
    rcases Finset.mem_union.1 hy with h | h
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h; exact ⟨j, Or.inl hj.symm⟩
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h; exact ⟨j, Or.inr hj.symm⟩
  -- the three kinds of observations
  have hcase : ∀ k, k + 1 < jT + r - 1 →
      (k + 1 ≠ jI ∧ obsStage jI jT (k + 1) = obsStage jI jT k) ∨
      (k + 1 = jI ∧ obsStage jI jT k = 0 ∧ obsStage jI jT (k + 1) = 1 ∧ ob (k + 1) = Q.nd 1) ∨
      (jI < k + 1 ∧ ∃ m, 1 ≤ m ∧ m < r ∧ obsStage jI jT k = m ∧ obsStage jI jT (k + 1) = m + 1 ∧
        ob (k + 1) = Q.nd (m + 1)) := by
    intro k hk
    have hk' : k < obsLast jT := by omega
    have h3 := (obs_nodes hob hk').2.2
    by_cases h4 : k + 1 = jI
    · right; left
      refine ⟨h4, by simp [obsStage, (by omega : k < jI)], ?_, by rw [h4, hob.insert]⟩
      simp [obsStage, h4, h2]
    · rcases h3 with h3 | ⟨h3, h5⟩
      · exact Or.inl ⟨h4, h3⟩
      · have h6 : jI < k + 1 := by
          by_contra h7
          have e1 : obsStage jI jT k = 0 := by simp [obsStage, (by omega : k < jI)]
          have e2 : obsStage jI jT (k + 1) = 0 := by simp [obsStage, (by omega : k + 1 < jI)]
          omega
        refine Or.inr (Or.inr ⟨h6, _, ?_, ?_, rfl, h3, h5⟩)
        · unfold obsStage; split_ifs <;> omega
        · have := obsStage_le (jI := jI) hr hk
          omega
  refine ⟨fun k _ => ⟨hS.1, fun _ => hS.2⟩, fun k hk => ?_, ?_, fun k hk => ?_, fun y hy z hz => ?_⟩
  · -- the guards
    have h3 := obsStage_le (jI := jI) hr hk
    have h4 := hL _ h3
    obtain ⟨h5, h6, -⟩ := obs_nodes hob (lt_of_lt_of_le hk hlast)
    have h7 := hob.mono k (lt_of_lt_of_le hk hlast)
    have h8 := h4.leg.nodes.2.2
    rw [h4.leg.nodes.2.1, AsmPath.stop, ite_eq_left (h3.trans hr')] at h8
    refine ⟨⟨?_, fun j hj => h4.guard j ?_, ?_⟩, fun j hj => h4.guard j ?_⟩
    · change ω ∈ (L (obsStage jI jT k)).A
      rw [h4.leg.event]
      exact fun j hj => hω j (hj.trans h3)
    · change j ≤ ob k - Q.nd (obsStage jI jT k) at hj; omega
    · rw [(hst k hk).1]; exact hker k hk
    · change j ≤ ob (k + 1) - Q.nd (obsStage jI jT k) at hj; omega
  · -- the start
    rw [hdp0]
    have e : (Q.cand H κ C₁ jI jT (jT + r - 1) m hm S).x 0 ω = Q.Y.nom S := by
      change (if 0 < jI then Q.Y.nom S else Q.Y.site S ω) = _
      rw [ite_eq_left (by omega)]
    rw [e]
    exact hinit
  · -- the changes
    have hk0 : k < jT + r - 1 := by omega
    have hx : ∀ i, (Q.cand H κ C₁ jI jT (jT + r - 1) m hm S).x i ω =
        if i < jI then Q.Y.nom S else Q.Y.site S ω := fun i => rfl
    unfold GrowthCand.Jump
    rw [(hst k hk0).2, (hst (k + 1) hk).1, hx, hx]
    rcases hcase k hk with ⟨h3, h4⟩ | ⟨h3, h4, h5, h6⟩ | ⟨h3, m', h4, h5, h6, h7, h8⟩
    · rw [ite_eq_right h3, h4]
      refine ⟨?_, retStep_refl _ _ _ (Real.exp_pos _).le⟩
      by_cases h5 : k < jI
      · rw [ite_eq_left h5, ite_eq_left (by omega)]
      · rw [ite_eq_right h5, ite_eq_right (by omega)]
    · rw [ite_eq_left h3, h4, h5, h6, ite_eq_left (by omega), ite_eq_right (by omega)]
      exact hins.1
    · rw [ite_eq_right (by omega : ¬ k + 1 = jI), h6, h7, h8, ite_eq_right (by omega),
        ite_eq_right (by omega)]
      refine ⟨rfl, ?_⟩
      have h9 := (hret m' h4 h5).1
      have e : (Q.evo H jI jT (jT + r - 1) ob L).o (k + 1) = Q.t H (m' + 1) := by
        change physTime Q.g H.h (ob (k + 1)) = _
        rw [h8]; rfl
      rw [e]
      exact h9
  · -- the sites
    have hy' := hmem y hy
    have hz' := hmem z hz
    have key : ∀ k, k < jT + r - 1 - 1 → ∀ y ∈ Q.labSites S ω, ∀ z ∈ Q.labSites S ω,
        |Real.log (((Q.evo H jI jT (jT + r - 1) ob L).dp ω (k + 1)).y y) -
          Real.log (((Q.evo H jI jT (jT + r - 1) ob L).dm ω k).y y)| ≤ 1 ∧
        ‖((Q.evo H jI jT (jT + r - 1) ob L).dp ω (k + 1)).G y z -
          ((Q.evo H jI jT (jT + r - 1) ob L).dm ω k).G y z‖ ≤ 1 := by
      intro k hk y hy z hz
      rw [(hst k (by omega)).2, (hst (k + 1) (by omega)).1]
      rcases hcase k (by omega) with ⟨h3, h4⟩ | ⟨h3, h4, h5, h6⟩ | ⟨h3, m', h4, h5, h6, h7, h8⟩
      · rw [h4]; simp
      · rw [h4, h5, h6]; exact hins.2 y z
      · rw [h6, h7, h8]; exact (hret m' h4 h5).2 y hy z hz
    refine ⟨?_, ?_, fun i hi => ⟨(key i hi y hy' y hy').1, (key i hi z hz' z hz').1⟩,
      fun i hi => (key i hi y hy' z hz').2⟩
    · rw [hdp0]; exact ⟨(hstart y z).1, (hstart z y).1⟩
    · rw [hdp0]; exact (hstart y z).2

end Obs

end AndersonEdge
