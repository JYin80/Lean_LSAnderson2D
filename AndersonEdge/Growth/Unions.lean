module

public import AndersonEdge.Growth.Candidate
public import AndersonEdge.Growth.Initial

/-!
# All candidates, intervals and parts at once

The union bounds of §38.4 [sub:growth-4]: the failure of one candidate over the intervals and the
parts of its covers, and the family of `e^{C_FT}` candidates for `c_*` sufficiently small.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-- The choice of `c_*` in §38.4 [sub:growth-4]: `e^{C_FT}` tests of failure `C(1 + u)³e^{−bu}`,
`T = c_*u`, have the total `e^{−(A₀+3)T}` when `(C_F + A₀ + 3)c_* ≤ b/2`. -/
theorem union_numbers (CF A₀ b C : ℝ) (hb : 0 < b) (hC : 0 < C) (hF : 0 ≤ CF) (hA : 0 < A₀)
    (cst : ℝ) (hc : 0 < cst) (hs : (CF + A₀ + 3) * cst ≤ b / 2) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ u : ℝ, u₀ ≤ u → Real.exp (CF * (cst * u)) * (C * (1 + u) ^ 3 * Real.exp (-(b * u))) ≤
      Real.exp (-((A₀ + 3) * (cst * u))) := by
  refine ⟨max 1 (max (576 / b ^ 2) (4 * Real.log C / b)), le_max_left _ _, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have h576 : 576 / b ^ 2 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hlogC : 4 * Real.log C / b ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  rw [div_le_iff₀ (by positivity)] at h576
  rw [div_le_iff₀ hb] at hlogC
  have hsq : √u * √u = u := Real.mul_self_sqrt hu0.le
  have h24 : 24 ≤ b * √u := by
    have h : √576 ≤ √(u * b ^ 2) := Real.sqrt_le_sqrt h576
    rw [Real.sqrt_mul hu0.le, Real.sqrt_sq hb.le,
      show (576 : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    rwa [mul_comm]
  have hlog : Real.log (1 + u) ≤ 2 * √u := by
    have h1 : 0 < √(1 + u) := Real.sqrt_pos.2 (by linarith)
    have h2 := Real.log_le_sub_one_of_pos h1
    rw [Real.log_sqrt (by linarith)] at h2
    have h3 : √(1 + u) ≤ √u + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sqrt_nonneg u]
    linarith
  have h3log : 3 * Real.log (1 + u) ≤ b * u / 4 := by
    have h := mul_le_mul_of_nonneg_right h24 (Real.sqrt_nonneg u)
    rw [mul_assoc, hsq] at h
    linarith
  have hpow : C * (1 + u) ^ 3 = Real.exp (Real.log C + 3 * Real.log (1 + u)) := by
    rw [Real.exp_add, Real.exp_log hC, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.exp_natCast_mul, Real.exp_log (by linarith)]
  rw [hpow, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hsu := mul_le_mul_of_nonneg_right hs hu0.le
  nlinarith

/-! ### Tools for the legs and the evolution -/

section Tools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A bound for finitely many real numbers. -/
private theorem unions_max (H : ℕ) (f : ℕ → ℝ) : ∃ M : ℝ, 0 < M ∧ ∀ h ≤ H, f h ≤ M := by
  refine ⟨(∑ h ∈ Finset.range (H + 1), |f h|) + 1, by positivity, fun h hh => ?_⟩
  have h1 := Finset.single_le_sum (f := fun h => |f h|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hh))
  have h2 := le_abs_self (f h)
  linarith

/-- A positive lower bound for finitely many positive numbers. -/
private theorem unions_min (H : ℕ) (f : ℕ → ℝ) (hf : ∀ h ≤ H, 0 < f h) :
    ∃ m : ℝ, 0 < m ∧ ∀ h ≤ H, m ≤ f h := by
  obtain ⟨M, hM, h⟩ := unions_max H fun h => 1 / f h
  refine ⟨1 / M, one_div_pos.2 hM, fun k hk => ?_⟩
  rw [one_div_le hM (hf k hk)]
  exact h k hk

/-- The size of a leg is at least one. -/
private theorem unions_one_le {c : LegLow} {ε N0 AF D : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF D) : 1 ≤ L.uSize := by
  unfold Leg.uSize; rw [le_div_iff₀ h.grid.1, one_mul]; exact h.grid.2.1

/-- The sizes of a leg weaken when `ε` grows and `N₀` decreases. -/
private theorem unions_adm {c : LegLow} {ε ε' N0 N0' AF D : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF D) (hε : ε ≤ ε') (hN : N0' ≤ N0) : L.Adm c ε' N0' AF D := by
  have hp : 0 ≤ L.p := by linarith [h.one_le_p]
  have hu : 0 ≤ L.uSize := by linarith [unions_one_le h]
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.grid
  exact { h with
    grid := ⟨a1, a2, a3, hN.trans a4, a5⟩
    p_small := h.p_small.trans (mul_le_mul_of_nonneg_right hε hu)
    log_small := h.log_small.trans (mul_le_mul_of_nonneg_right hε hp)
    bi_small := ⟨h.bi_small.1, h.bi_small.2.trans (mul_le_mul_of_nonneg_right hε hp)⟩
    bs_small := ⟨h.bs_small.1, h.bs_small.2.trans (mul_le_mul_of_nonneg_right hε hp)⟩
    ei_small := ⟨h.ei_small.1, h.ei_small.2.trans hε⟩ }

/-- The hypotheses on an evolution weaken when `ε` grows and `N₀` decreases. -/
private theorem unions_evo {Q : EvoPar} {V : Evo l n Ωs} {ε ε' N0 N0' AF D cst u : ℝ}
    (h : V.Ok Q ε N0 AF D cst u) (hε : ε ≤ ε') (hN : N0' ≤ N0) : V.Ok Q ε' N0' AF D cst u :=
  { h with adm := fun k hk => ⟨unions_adm (h.adm k hk).1 hε hN, (h.adm k hk).2⟩ }

/-- The observation times are in `[60 log u, u]`. -/
private theorem unions_times {Q : EvoPar} {V : Evo l n Ωs} {ε N0 AF D cst u : ℝ}
    (h : V.Ok Q ε N0 AF D cst u) (h60 : 60 * Real.log u ≤ V.o 0) :
    1 ≤ u ∧ ∀ k ≤ V.K, 60 * Real.log u ≤ V.o k ∧ 0 ≤ V.o k ∧ V.o k ≤ u := by
  have hu : 1 ≤ u := (h.adm 0 h.first.1).2.2.1 ▸ unions_one_le (h.adm 0 h.first.1).1
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu
  have h1 : ∀ k ≤ V.K, 60 * Real.log u ≤ V.o k := by
    intro k
    induction k with
    | zero => exact fun _ => h60
    | succ k ih => intro hk; have := ih (by omega); have := h.times.1 k hk; linarith
  exact ⟨hu, fun k hk => ⟨h1 k hk, by linarith [h1 k hk], h.times.2 k hk⟩⟩

/-- The first node of an interval is not before the node `s_w`. -/
private theorem unions_node {Q : EvoPar} {V : Evo l n Ωs} {ε N0 AF D cst u : ℝ}
    (h : V.Ok Q ε N0 AF D cst u) : ∀ k < V.K, V.node 0 ≤ V.node k := by
  intro k
  induction k with
  | zero => exact fun _ => le_rfl
  | succ k ih =>
    intro hk
    refine (ih (by omega)).trans ?_
    obtain ⟨-, hab, hbn, -, -⟩ := h.interval k (by omega)
    unfold Evo.node
    rcases h.link k hk with ⟨h1, h2⟩ | ⟨-, h2, h3, h4, -⟩
    · rw [h1, h2]; omega
    · rw [h3, h4]; omega

/-- The state at a node inside the guards, (38.1) [eq:L28]. -/
private theorem unions_state {c : LegLow} {S : LegStop} {KV KJ Ce ε N0 AF D : ℝ} {ν : ℕ}
    {L : Leg l n Ωs} (h : L.Adm c ε N0 AF D) {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (hG : RankGuard c S KV KJ Ce ν L ω j) :
    StatePt (respHam' (L.H0 ω) (L.st ω j).2) L.E (L.dat ω j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := commOps_root (h.base.2 ω) h.grid.1 hG.node.guard.1
  exact ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The mass of the state of a leg at a node is the size of the leg. -/
private theorem unions_m (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (L.dat ω j).m = L.uSize := by
  simp only [Run.dat, stateData', Leg.uSize]

/-- The entry bound of the guard at the end of an interval, in the elapsed times of the two
observations, (34.1) [eq:L15]. -/
private theorem unions_entry {Q : EvoPar} {V : Evo l n Ωs} {ε N0 AF D cst u : ℝ}
    (hV : V.Ok Q ε N0 AF D cst u) (h60 : 60 * Real.log u ≤ V.o 0) (hQ : Q.Ok) {k : ℕ}
    (hk : k < V.K) {ω : GridSpace (Site l) n Ωs} (hG : V.Run Q ω k) (y z : Site l) :
    Real.log (2 + (‖(V.dm ω k).G y z‖ + 1 / (V.dm ω k).y y)) ≤
      Q.Ce * (1 + Q.Cb * (1 + V.o k) + √(1 + V.o (k + 1)) + (1 + V.o (k + 1)) / √u) := by
  obtain ⟨-, -, -, hta, htb⟩ := hV.interval k hk
  obtain ⟨-, -, huS, -⟩ := hV.adm k hk
  obtain ⟨-, hfr, hbi⟩ := hV.starts k hk
  obtain ⟨hu1, -⟩ := unions_times hV h60
  have hr0 : 0 ≤ V.r₀ (V.lg k) := by
    have := hfr.late; rw [huS] at this; linarith [Real.log_nonneg hu1]
  have hrk : V.r₀ (V.lg k) ≤ V.o k := by
    have h1 : (V.L (V.lg k)).t 0 ≤ (V.L (V.lg k)).t (V.a k) := RLists.gridTime_mono _ (by omega)
    rw [hta, hfr.clock.2] at h1; linarith
  refine ((hG.upto (V.b k) le_rfl).entry y z).trans ?_
  have hel : (V.L (V.lg k)).el (V.b k) ≤ V.o (k + 1) := by
    unfold Leg.el; rw [htb, hfr.clock.2]; linarith
  have h2 : (V.L (V.lg k)).bi ≤ Q.Cb * (1 + V.o k) :=
    hbi.trans (mul_le_mul_of_nonneg_left (by linarith) hQ.entry.2.2)
  rw [huS]
  refine mul_le_mul_of_nonneg_left ?_ hQ.entry.1
  gcongr

/-- The hypotheses of the projection on the interval `k`, from the evolution. -/
private theorem unions_pair {Q : EvoPar} {V : Evo l n Ωs} {ε N0 AF Dt cst u R C₀ : ℝ}
    (hV : V.Ok Q ε N0 AF Dt cst u) {k : ℕ} (hk : k < V.K) (h60 : 60 * Real.log u ≤ V.o 0)
    (hR : R * V.o k ≤ V.o (k + 1)) (hC : C₀ * Real.log u ≤ V.o (k + 1)) :
    ObsPair (Q.c (V.lg k)) (Q.S (V.lg k)) ε N0 AF Dt Q.Cb R C₀ (V.r₀ (V.lg k)) (V.o k)
      (V.o (k + 1)) V.X (V.L (V.lg k)) (V.a k) (V.b k) := by
  obtain ⟨-, hab, hbn, hta, htb⟩ := hV.interval k hk
  obtain ⟨hadm, hgp, huS, hp⟩ := hV.adm k hk
  obtain ⟨-, hfr, hbi⟩ := hV.starts k hk
  have ht := (unions_times hV h60).2
  refine ⟨hadm, hgp, hp, ⟨hfr.clock.1, ?_, hfr.clock.2, hbi⟩, ⟨hab, hbn, hta, htb⟩, ?_⟩
  · have := hfr.late
    rw [huS] at this; linarith [Real.log_nonneg (unions_times hV h60).1]
  · rw [huS]; exact ⟨(ht k hk.le).1, hR, hC, (ht (k + 1) hk).2.2⟩

/-- There are at most `(4 + H)(1 + u)` intervals, `H` the number of levels of the late schedule. -/
private theorem unions_steps {jT K : ℕ} {u : ℝ} (hu : 1 ≤ u) (h : (jT : ℝ) ≤ 4 * (1 + Real.log u))
    (hK : K ≤ obsLast jT) : (K : ℝ) ≤ (4 + Lower.lastLevel) * (1 + u) := by
  have h1 : (K : ℝ) ≤ jT + Lower.lastLevel := by
    have : K ≤ jT + Lower.lastLevel := hK.trans (Nat.sub_le _ _)
    exact_mod_cast this
  have h2 := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
  have h3 : (0 : ℝ) ≤ Lower.lastLevel := Nat.cast_nonneg _
  nlinarith

end Tools

/-- A set covered by two sets has at most the sum of their bounds. -/
private theorem unions_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S S₁ S₂ : Set Ω}
    {a b c : ℝ} (h : S ⊆ S₁ ∪ S₂) (h1 : μ S₁ ≤ ENNReal.ofReal a) (h2 : μ S₂ ≤ ENNReal.ofReal b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b ≤ c) : μ S ≤ ENNReal.ofReal c :=
  (measure_mono h).trans <| (measure_union_le _ _).trans <| (add_le_add h1 h2).trans <| by
    rw [← ENNReal.ofReal_add ha hb]; exact ENNReal.ofReal_le_ofReal hc

/-! ### One candidate -/

/-- One candidate, §38.4 [sub:growth-4]: on its paths and on (38.1) [eq:L28] the tests
of §38.4 fail with probability at most `C(1 + u)³e^{−bu}`, over all intervals and all
parts. The order of the constants: the rate `c₁` and the projection rule; `a₀`; the slope `a`, which
fixes `γ`; the ratio `R` and `C₀`; then `b, C, ε`; then `c_*` and the size. -/
theorem cand_fail (Q : EvoPar) (hQ : Q.Ok) (C₁ B₀ Cs : ℝ) (hC₁ : 0 ≤ C₁) (hCs : 0 ≤ Cs) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ Pr : ∀ N : ℕ, ℝ → Matrix (Fin N) (Fin N) ℝ →
      Matrix (Fin N) (Fin N) ℝ, ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∃ R₀ C₂ : ℝ, 2 ≤ R₀ ∧ ∀ R C₀ : ℝ, R₀ ≤ R → C₂ ≤ C₀ → 61 * R ≤ C₀ →
    ∃ b C ε : ℝ, 0 < b ∧ 0 < C ∧ 0 < ε ∧ ∀ cst : ℝ, 0 < cst → ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ Dt : ℝ, 0 < Dt → ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (V : Evo l n Ωs)
        (Y : GrowthCand l n Ωs) (u : ℝ) (τ : ℕ → ℝ) (jI jT : ℕ), u₀ ≤ u →
        V.Ok Q ε N0 AF Dt cst u → Y.Ok V C₁ u → Lower.RoundedTimes u τ →
        ObsTimes u C₀ R τ jI jT V.o → V.K ≤ obsLast jT →
      gridMeasure P {ω | ∃ K', 1 ≤ K' ∧ K' ≤ V.K ∧ Y.Path V Q B₀ u jI K' ω ∧
          (∀ i, ∀ j ≤ V.b 0, SiteBound Cs u ((V.L (V.lg 0)).t j - V.X) (V.dp ω 0)
            ((V.L (V.lg 0)).dat ω j) (Y.x 0 ω i) (Y.x 0 ω i)) ∧
          ¬ Y.Good V c₁ a Pr u jI K' ω} ≤
        ENNReal.ofReal (C * (1 + u) ^ 3 * Real.exp (-(b * u))) := by
  -- the natural power of the diameter
  obtain ⟨e, he2, heC⟩ : ∃ e : ℕ, 2 ≤ e ∧ C₁ ≤ e :=
    ⟨max 2 ⌈C₁⌉₊, le_max_left _ _, (Nat.le_ceil C₁).trans (by exact_mod_cast le_max_right _ _)⟩
  -- the rate, the rule and `a₀`
  obtain ⟨c₁, hc₁, Pr, hPr, H1⟩ := obs_project Q.KV Q.KJ Q.ν hQ.source.1 hQ.source.2.2
  have H1 := fun h (hh : h ≤ Q.H) => H1 (Q.S h) (Q.c h).low (hQ.legs h hh).2
  choose! a₀ ha₀ ha₁ H1 using H1
  obtain ⟨a₀', ha₀', ham⟩ := unions_min Q.H a₀ ha₀
  refine ⟨c₁, hc₁, Pr, min a₀' 1, lt_min ha₀' one_pos, min_le_right _ _, fun a ha haa => ?_⟩
  have ha1 : a ≤ 1 := haa.trans (min_le_right _ _)
  have hca : 0 < c₁ * a := by positivity
  -- `γ`, the discarded part and `ε₂`
  have hγ : 0 < growGam c₁ a ∧ growGam c₁ a ≤ 1 :=
    ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  obtain ⟨Cd, cd, ε₂, εd, hCd, hcd, hε₂, hεd, H2⟩ := interval_disc Q hQ (growGam c₁ a) hγ
  -- `R` and `C₀`
  have H1 := fun h (hh : h ≤ Q.H) => H1 h hh a ha ((haa.trans (min_le_left _ _)).trans (ham h hh))
    Q.CG Q.Ce Q.Cb e he2 hQ.entry.2.1 hQ.entry.1 hQ.entry.2.2
  choose! c₀ Rp Cp hc₀ H1 using H1
  obtain ⟨c₀', hc₀', hc₀m⟩ := unions_min Q.H c₀ hc₀
  obtain ⟨Rp', -, hRpm⟩ := unions_max Q.H Rp
  obtain ⟨Cp', -, hCpm⟩ := unions_max Q.H Cp
  obtain ⟨Rs, Cs', hRs, H3⟩ := start_late c₁ a Q.Ce Q.Cb hca ⟨ha.le, ha1⟩ hQ.entry.1 hQ.entry.2.2
  refine ⟨max Rs Rp', max Cs' Cp', hRs.trans (le_max_left _ _), fun R C₀ hR hC hRC => ?_⟩
  have hR2 : 2 ≤ R := hRs.trans ((le_max_left _ _).trans hR)
  have H1 := fun h (hh : h ≤ Q.H) => H1 h hh R C₀ ((hRpm h hh).trans ((le_max_right _ _).trans hR))
    ((hCpm h hh).trans ((le_max_right _ _).trans hC))
  choose! εp hεp H1 using H1
  obtain ⟨εp', hεp', hεpm⟩ := unions_min Q.H εp hεp
  obtain ⟨εi, hεi, H4⟩ := initial_trace Q hQ Cs C₀ C₁ ⟨hCs, hC₁⟩
  obtain ⟨u₁, -, H3⟩ := H3 R C₀ ((le_max_left _ _).trans hR) ((le_max_left _ _).trans hC)
  obtain ⟨u₂, -, H5⟩ := start_insert c₁ a hca ⟨ha.le, ha1⟩
  obtain ⟨u₃, -, H6⟩ := discCols_first
  obtain ⟨u₄, -, H7⟩ := obsTimes_steps C₀ R hR2 hRC
  refine ⟨min 1 (min c₀' cd), 1 + (4 + Lower.lastLevel) * (1 + Cd), min εi (min εp' εd),
    lt_min one_pos (lt_min hc₀' hcd), by positivity, lt_min hεi (lt_min hεp' hεd),
    fun cst hcst => ?_⟩
  obtain ⟨u₅, -, H8⟩ := obs_ratios C₀ R (growGam c₁ a) ε₂ cst hR2 hRC hγ hε₂ hcst
  refine ⟨max 1 (max u₁ (max u₂ (max u₃ (max u₄ u₅)))), le_max_left _ _, fun Dt hDt => ?_⟩
  -- the grid
  obtain ⟨F1, H4⟩ := H4 Dt hDt
  obtain ⟨F2, H2⟩ := H2 Dt
  have H1 := fun h (hh : h ≤ Q.H) => H1 h hh (Q.c h) Dt hDt
  choose! F3 H1 using H1
  obtain ⟨F3', -, hF3⟩ := unions_max Q.H F3
  refine ⟨max F1 (max F2 F3'), fun AF hAF => ?_⟩
  simp only [max_le_iff] at hAF
  obtain ⟨N1, H4⟩ := H4 AF hAF.1
  obtain ⟨N2, H2⟩ := H2 AF hAF.2.1
  have H1 := fun h (hh : h ≤ Q.H) => H1 h hh AF ((hF3 h hh).trans hAF.2.2)
  choose! N3 H1 using H1
  obtain ⟨N3', -, hN3⟩ := unions_max Q.H N3
  refine ⟨max N1 (max N2 N3'), ?_⟩
  intro l _ n Ωs _ P _ V Y u τ jI jT hu hV hY hτ ho hK
  simp only [max_le_iff] at hu
  obtain ⟨hu0, hu1, hu2, hu3, hu4, hu5⟩ := hu
  have h60 : 60 * Real.log u ≤ V.o 0 := ho.warm.1
  obtain ⟨-, ht⟩ := unions_times hV h60
  obtain ⟨hjT, -, hrat, -⟩ := H7 u hu4 τ jI jT V.o hτ ho
  have hV1 := unions_evo hV (min_le_left _ _) (le_max_left N1 (max N2 N3'))
  have hV2 := unions_evo hV ((min_le_right _ _).trans (min_le_right _ _))
    ((le_max_left N2 N3').trans (le_max_right N1 _))
  have hV3 := unions_evo hV ((min_le_right _ _).trans (min_le_left _ _))
    ((le_max_right N2 N3').trans (le_max_right N1 _))
  -- the three families of failures
  let badP : ℕ → Set (GridSpace (Site l) n Ωs) := fun k => Y.alive k ∩ {ω |
    KernelStart ((V.L (V.lg k)).dat ω (V.a k)) Q.CG (V.o k) V.X ∧ (∀ j, 0 ≤ Y.w ω j) ∧
    ∑ j, Y.w ω j ≤ (V.L (V.lg k)).uSize ^ (1.1 : ℝ) ∧
    (∀ j j', Y.pt (k + 1) ω j = Y.pt (k + 1) ω j' → Real.exp (-V.X / 2) *
      Anderson2D.torusDist (Y.x k ω j) (Y.x k ω j') ≤
        (V.L (V.lg k)).uSize ^ e * Real.exp (12 * V.o k)) ∧
    (∀ j ≤ V.b k, RankGuard (Q.c (V.lg k)) (Q.S (V.lg k)) Q.KV Q.KJ Q.Ce Q.ν (V.L (V.lg k)) ω j) ∧
    ¬ ProjGood ((V.L (V.lg k)).dat ω (V.b k)) (pointCols (Y.w ω) (Y.x k ω)) (Y.pt (k + 1) ω)
      (coverProj (Pr Y.N (Real.exp (-(c₁ * (a * V.o (k + 1))))))
        ((V.L (V.lg k)).dat ω (V.b k)) (pointCols (Y.w ω) (Y.x k ω)) (Y.pt (k + 1) ω))
      (Y.m (k + 1) * (a * (V.L (V.lg k)).uSize))
      (Y.m (k + 1) * Real.exp (-(c₁ * (a * V.o (k + 1)) / 2)))}
  let badD : ℕ → Set (GridSpace (Site l) n Ωs) := fun k => {ω | V.Run Q ω (k + 1) ∧
    firstSq (Y.disc V c₁ a Pr ω k) ≤ u ^ 4 ∧
    zeroOut (V.dp ω (k + 1)) (Y.disc V c₁ a Pr ω k) ≤
      Real.exp (-(growGam c₁ a * obsScale u jI V.o (k + 1))) ∧
    Real.exp (-(growGam c₁ a * obsScale u jI V.o (k + 1) / 2)) <
      errSize (gramMat (V.dm ω (k + 1)) (Y.disc V c₁ a Pr ω k) -
        gramMat (V.dp ω (k + 1)) (Y.disc V c₁ a Pr ω k))}
  have hstepC : ∀ k < V.K, C₀ * Real.log u ≤ V.o (k + 1) := by
    intro k hk
    have : ∀ i, i + 1 ≤ V.K → V.o 1 ≤ V.o (i + 1) := by
      intro i
      induction i with
      | zero => exact fun _ => le_rfl
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hV.times.1 (i + 1) (by omega)
        have h3 := (ht (i + 1) (by omega)).2.1
        linarith
    exact ho.first.1.trans (this k hk)
  have PP : ∀ k, k + 1 < V.K → gridMeasure P (badP k) ≤
      ENNReal.ofReal (u * Real.exp (-(c₀' * u))) := by
    intro k hk
    have hk' : k < V.K := by omega
    have hh := (hV.interval k hk').1
    have huS := (hV.adm k hk').2.2.1
    have hpair := unions_pair hV3 hk' h60 (hrat k (by omega)) (hstepC k hk')
    have hpair' : ObsPair (Q.c (V.lg k)) (Q.S (V.lg k)) (εp (V.lg k)) (N3 (V.lg k)) AF Dt Q.Cb R C₀
        (V.r₀ (V.lg k)) (V.o k) (V.o (k + 1)) V.X (V.L (V.lg k)) (V.a k) (V.b k) :=
      { hpair with adm := unions_adm hpair.adm (hεpm _ hh) (hN3 _ hh) }
    have hmw : Measurable[gridPast (V.node k)] Y.w :=
      hY.meas_w.mono (gridPast_mono (unions_node hV k hk')) le_rfl
    have h1 := H1 (V.lg k) hh l n Ωs P (V.L (V.lg k)) (V.a k) (V.b k) Y.N (Y.m (k + 1))
      (V.r₀ (V.lg k)) (V.o k) (V.o (k + 1)) V.X (Y.alive k) Y.w (Y.x k) (Y.pt (k + 1)) hpair'
      (hY.meas_alive k hk') hmw (hY.meas_x k hk') (hY.meas_pt k hk)
    have hPm : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
      have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
      unfold gridMeasure; infer_instance
    refine h1.trans ((mul_le_of_le_one_right' prob_le_one).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [huS]
    have h2 := hY.parts (k + 1) (by omega) hk
    have h3 : Real.exp (-(c₀ (V.lg k) * u)) ≤ Real.exp (-(c₀' * u)) :=
      Real.exp_le_exp.2 (by
        have hu' : 0 ≤ u := by linarith
        nlinarith [hc₀m _ hh])
    have hu' : 0 ≤ u := by linarith
    gcongr
  have PD : ∀ k, k + 1 < V.K → gridMeasure P (badD k) ≤
      ENNReal.ofReal (Cd * (1 + u) * Real.exp (-(cd * u))) := by
    intro k hk
    have hr := H8 u (pVol l) hu5 hV.volume.2.1 τ jI jT V.o hτ ho (k + 1) (by omega) (by omega)
    exact H2 l n Ωs P V cst u hV2 h60 (k + 1) hk _ hr _ _
      (discMap_past Q Y V hV hY c₁ a Pr (fun N θ => (hPr N θ).1) hk)
  have PI := H4 l n Ωs P V cst u hV1 ho.first.2 h60 Y.N Y.w (Y.x 0) Y.g hY.meas_w
    (hY.meas_x 0 hV.first.1)
  have hsum : gridMeasure P (⋃ k ∈ Finset.range (V.K - 1), (badP k ∪ badD k)) ≤
      ENNReal.ofReal (V.K * (u * Real.exp (-(c₀' * u)) + Cd * (1 + u) * Real.exp (-(cd * u)))) := by
    have hu' : 0 ≤ u := by linarith
    refine (measure_biUnion_finset_le _ _).trans ?_
    have : ∀ k ∈ Finset.range (V.K - 1), gridMeasure P (badP k ∪ badD k) ≤
        ENNReal.ofReal (u * Real.exp (-(c₀' * u)) + Cd * (1 + u) * Real.exp (-(cd * u))) := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      exact unions_two subset_rfl (PP k (by omega)) (PD k (by omega)) (by positivity)
        (by positivity) le_rfl
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    gcongr
    exact Nat.sub_le _ _
  have hu' : 0 ≤ u := by linarith
  refine unions_two ?_ PI hsum (by positivity) (by positivity) ?_
  · rintro ω ⟨K', h1, h2, hp, hs, hbad⟩
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hno
    obtain ⟨hn0, hn⟩ := hno
    have hfam := hY.fam ω (hp.alive 0 h1)
    have hw : ∀ j, 0 ≤ Y.w ω j := fun j => (hfam.pos j).le
    have hproj : ∀ k, k + 1 < K' → ProjGood (V.dm ω k) (pointCols (Y.w ω) (Y.x k ω))
        (Y.pt (k + 1) ω) (Y.proj V c₁ a Pr ω k) (Y.m (k + 1) * (a * u))
        (Y.m (k + 1) * Real.exp (-(c₁ * (a * V.o (k + 1)) / 2))) := by
      intro k hk
      by_contra hc
      have huS := (hV.adm k (by omega)).2.2.1
      refine (hn k (Finset.mem_range.2 (by omega))).1 ⟨hp.alive k (by omega),
        (hp.run k (by omega)).kernel, hw, ?_, ?_, (hp.run k (by omega)).upto, ?_⟩
      · rw [huS]; exact hfam.total
      · intro j j' hj
        rw [huS]
        refine (hY.diam k (by omega) ω (hp.alive k (by omega)) j j' hj).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [← Real.rpow_natCast u e]
        exact Real.rpow_le_rpow_of_exponent_le hu0 heC
      · rw [huS]; exact hc
    have hin := hp.init
    have htr : Anderson2D.Growth.smoothTrace
          (cenA (Y.w ω) ((V.dm ω 0).G.submatrix (Y.x 0 ω) (Y.x 0 ω)) Y.g) ≤ 2 * u ^ (1.3 : ℝ) ∧
        diagSum (cenA (Y.w ω) ((V.dm ω 0).G.submatrix (Y.x 0 ω) (Y.x 0 ω)) Y.g) ≤
          2 * u ^ (1.3 : ℝ) := by
      by_contra hc
      exact hn0 ⟨hp.run 0 h1, hfam, (hY.sites 0 (by omega) ω (hp.alive 0 h1)).1, hin, hs, hc⟩
    refine hbad ⟨htr.1, htr.2, hproj, fun k hk => ?_⟩
    by_contra hc
    refine (hn k (Finset.mem_range.2 (by omega))).2 ⟨hp.run (k + 1) hk, ?_, ?_, not_le.1 hc⟩
    · have hP := hproj k hk
      refine H6 l _ _ u _ _ _ _ hu3 hw hfam.total (hY.parts (k + 1) (by omega) (by omega)) hP.proj
        (hP.rank.trans ?_)
      have : (0 : ℝ) ≤ Y.m (k + 1) * u := by positivity
      nlinarith
    · have hP := hproj k hk
      have hj := hp.jump k hk
      have hm := hY.parts (k + 1) (by omega) (by omega)
      have hk1 : k < V.K := by omega
      -- the states of the kernel at both sides
      have hd : StatePt _ _ (V.dm ω k) :=
        unions_state (hV.adm k hk1).1 ((hp.run k (by omega)).upto (V.b k) le_rfl)
      have hd' : StatePt _ _ (V.dp ω (k + 1)) :=
        unions_state (hV.adm (k + 1) (by omega)).1 ((hp.run (k + 1) hk).guard _ le_rfl)
      unfold GrowthCand.Jump at hj
      unfold obsScale
      split_ifs at hj ⊢ with hI
      · have hs' : Lower.insertTime u ≤ V.o (k + 1) := hI ▸ ho.insert.2.2.1
        have hmu : (V.dp ω (k + 1)).m = u :=
          (unions_m _ _ _).trans (hV.adm (k + 1) (by omega)).2.2.1
        exact H5 l _ _ u (V.o (k + 1)) _ _ _ _ (V.dm ω k) (V.dp ω (k + 1)) (Y.w ω) (Y.x k ω)
          (Y.x (k + 1) ω) (Y.pt (k + 1) ω) _ hu2 hmu hd hd' hs' hw hfam.total hm hP hj
      · have hmu : (V.dm ω k).m = u := (unions_m _ _ _).trans (hV.adm k hk1).2.2.1
        have hb : ∀ y z, Real.log (2 + (‖(V.dm ω k).G y z‖ + 1 / (V.dm ω k).y y)) ≤
            Q.Ce * (1 + Q.Cb * (1 + V.o k) + √(1 + V.o (k + 1)) + (1 + V.o (k + 1)) / √u) :=
          unions_entry hV h60 hQ hk1 (hp.run k (by omega))
        have := H3 l _ _ u (V.o k) (V.o (k + 1)) _ _ _ _ (V.dm ω k) (V.dp ω (k + 1)) (Y.w ω)
          (Y.x k ω) (Y.pt (k + 1) ω) _ hu1 hmu hd hd' (ht k hk1.le).2.1
          (hrat k (by omega)) (hstepC k hk1) (ht (k + 1) hk1).2.2 hw hfam.total hm hP hb hj.2
        unfold GrowthCand.disc
        rw [hj.1]; exact this
  · have hKb := unions_steps hu0 hjT hK
    have hL : (0 : ℝ) ≤ Lower.lastLevel := Nat.cast_nonneg _
    set m := min 1 (min c₀' cd) with hm
    have e1 : Real.exp (-(u ^ (1.2 : ℝ))) ≤ Real.exp (-(m * u)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have : u ≤ u ^ (1.2 : ℝ) := Real.self_le_rpow_of_one_le hu0 (by norm_num)
      nlinarith [min_le_left 1 (min c₀' cd)]
    have e2 : Real.exp (-(c₀' * u)) ≤ Real.exp (-(m * u)) := Real.exp_le_exp.2 (by
      nlinarith [(min_le_right 1 (min c₀' cd)).trans (min_le_left _ _)])
    have e3 : Real.exp (-(cd * u)) ≤ Real.exp (-(m * u)) := Real.exp_le_exp.2 (by
      nlinarith [(min_le_right 1 (min c₀' cd)).trans (min_le_right _ _)])
    have hE := Real.exp_pos (-(m * u))
    set E := Real.exp (-(m * u))
    have h1 : u * Real.exp (-(c₀' * u)) + Cd * (1 + u) * Real.exp (-(cd * u)) ≤
        (1 + Cd) * (1 + u) * E := by
      have a1 : u * Real.exp (-(c₀' * u)) ≤ (1 + u) * E := by gcongr; linarith
      have a2 : Cd * (1 + u) * Real.exp (-(cd * u)) ≤ Cd * (1 + u) * E := by gcongr
      linarith
    have h2 : (V.K : ℝ) * (u * Real.exp (-(c₀' * u)) + Cd * (1 + u) * Real.exp (-(cd * u))) ≤
        (4 + Lower.lastLevel) * (1 + u) * ((1 + Cd) * (1 + u) * E) := by gcongr
    have h3 : (1 : ℝ) ≤ (1 + u) ^ 3 := one_le_pow₀ (by linarith)
    have h4 : (1 + u) ^ 2 ≤ (1 + u) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc _ ≤ 1 * E + (4 + Lower.lastLevel) * (1 + Cd) * (1 + u) ^ 2 * E := by
          refine add_le_add (by linarith) (h2.trans (le_of_eq (by ring)))
      _ ≤ (1 + u) ^ 3 * E + (4 + Lower.lastLevel) * (1 + Cd) * (1 + u) ^ 3 * E := by gcongr
      _ = _ := by ring

/-- The union over a finite family of candidates, §38.4 [sub:growth-4]: a failure `δ` of each, and
at most `e^{C_FT}` of them. No event depends on the retained set, on the order or on the shifts. -/
theorem cand_union {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) (bad : ι → Set Ω)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hM : (Fintype.card ι : ℝ) ≤ M)
    (h : ∀ i, μ (bad i) ≤ ENNReal.ofReal δ) : μ {ω | ∃ i, ω ∈ bad i} ≤ ENNReal.ofReal (M * δ) := by
  have e : {ω | ∃ i, ω ∈ bad i} = ⋃ i, bad i := by ext ω; simp
  rw [e]
  refine (measure_iUnion_fintype_le μ bad).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hM hδ)

end AndersonEdge
