module

public import AndersonEdge.Response.Const
public import AndersonEdge.Response.Record
public import AndersonEdge.Leg.Gap
public import AndersonEdge.Sources.Stop

/-!
# The ordinary leg with fixed tolerances

§34.1 [sub:response-1]: Proposition 17 [pr:continuation] for all sites at `p ≤ C_J T`, `T = c_*u`,
with failure `e^{−AT}`, the kept gap `1/8`, the gap `1/16` after elapsed time one, and the entry
bound (34.1) [eq:L15].
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The conclusions of an ordinary leg at the relative index `j`, §34.1 [sub:response-1]: the
conclusions and the tests of Proposition 17 [pr:continuation], the fixed tolerance `e_m` of the
empirical error, the gap, and (34.1) [eq:L15]. -/
structure RespGood (c : LegLow) (O : LegOut) (S : LegStop) (q : ℝ) (Ch CD eM : ℝ)
    (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop where
  /-- The conclusions of Proposition 17 [pr:continuation]. -/
  good : LegGood c O q S.k Ch CD L ω j
  /-- The tests of the common stop. -/
  node : L.NodeOK c S ω j
  /-- The empirical error grows by at most `e_m`. -/
  emp : EmpErr (L.dat ω j) L.m₀ c.ρ₀ (L.ei + eM)
  /-- The gap `1/8` is kept, and it is `1/16` after elapsed time one, from the gap `1/16`. -/
  gap : c.qin ≤ 1 / 16 → q = 1 / 8 → OpNormLe (analyticQ (L.dat ω j).G (L.dat ω j).β) (1 / 8) ∧
    (1 ≤ L.el j → OpNormLe (analyticQ (L.dat ω j).G (L.dat ω j).β) (1 / 16))
  /-- (34.1) [eq:L15] at the elapsed time `v` of the leg. -/
  entry : ∀ x z, Real.log (2 + (‖(L.dat ω j).G x z‖ + 1 / (L.dat ω j).y x)) ≤
    O.C * (1 + L.bi) +
      CD * (√((1 + L.el j) * L.p / L.uSize) + (1 + L.el j) / √L.uSize)

/-! ### One node -/

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The node times increase. -/
private theorem ordinary_t_mono (L : Leg l n Ωs) {i j : ℕ} (h : i ≤ j) : L.t i ≤ L.t j :=
  L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left h _)))

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The correlation length of the state at a node is `ue^{s/2}`, so `h > 0` and `1/h` is its
square. -/
private theorem ordinary_length (L : Leg l n Ωs) (hγ : 0 < L.γ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : ellOf (L.dat ω j) = Spatial.ellAt L.uSize (L.t j) ∧ 0 < (L.dat ω j).h ∧
      1 / (L.dat ω j).h = Spatial.ellAt L.uSize (L.t j) ^ 2 := by
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  have hm : (L.dat ω j).m = L.uSize := by rw [Run.dat, stateData', Leg.uSize]
  have hβ : (L.dat ω j).β = Real.exp (-L.t j) / L.uSize := by
    rw [Run.dat, stateData', remVar, Leg.uSize]
    field_simp
  have hell : ellOf (L.dat ω j) = Spatial.ellAt L.uSize (L.t j) := by
    rw [Return.ellOf_eq_ellAt (L.dat ω j) (L.t j) (by rwa [hm]) (by rw [hβ, hm]), hm]
  have hh : 0 < (L.dat ω j).h := by
    rw [RespData.h, hβ, hm]
    positivity
  refine ⟨hell, hh, ?_⟩
  rw [← hell, ellOf, div_pow, one_pow, Real.sq_sqrt hh.le]

/-- The conclusions of an ordinary leg at a node, from the conclusions of Proposition 17
[pr:continuation] and its tests, if `b_* = 0`, `C_D√(p/u) ≤ 1/40` and `C_D√(p/u) ≤ e_m`. -/
private theorem ordinary_node {c : LegLow} (hc : c.Ok) {O : LegOut} {S : LegStop}
    {q Ch CD eM : ℝ} {L : Leg l n Ωs} {ω : GridSpace (Site l) n Ωs} {j : ℕ} (hbs : L.bs = 0)
    (hCD : 0 ≤ CD) (h1 : CD * √(L.p / L.uSize) ≤ 1 / 40) (h2 : CD * √(L.p / L.uSize) ≤ eM)
    (hG : LegGood c O q S.k Ch CD L ω j) (hN : L.NodeOK c S ω j) :
    RespGood c O S q Ch CD eM L ω j := by
  refine ⟨hG, hN, i9_empErr_mono hG.emp (by linarith), fun hqi hq => ?_, fun x z => ?_⟩
  · have ht : 0 ≤ L.el j := sub_nonneg.2 (ordinary_t_mono L (Nat.zero_le j))
    have h3 := hG.gap_short
    rw [hq] at h3
    obtain ⟨a1, a2⟩ := gap_sixteenth ht h1
    have h4 := mul_le_mul_of_nonneg_left hqi (Real.exp_pos (-L.el j)).le
    refine ⟨hq ▸ hG.gap, fun h5 => ?_⟩
    have h6 : Real.exp (-L.el j) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    refine continuationTheoremSteps_opNorm_mono h3 ?_ (by linarith [a2 h5])
    have h7 := mul_nonneg (Real.exp_pos (-L.el j)).le hc.gap.1
    have h8 := mul_nonneg hCD (Real.sqrt_nonneg (L.p / L.uSize))
    linarith
  · have h3 := hG.entry x z
    rwa [hbs, add_zero, Leg.dev] at h3

/-! ### The ordinary leg -/

/-- The ordinary leg of §34.1 [sub:response-1]. The low output depends on the low data and the
guard, the stop on the high input; then `C_J`, the failure power `A` and the tolerance `e_m` are
given, and `c_*` is chosen after the constants of Proposition 17 [pr:continuation]. For
`T = c_*u ≤ p ≤ C_J T` all conclusions hold at every node of the leg except with probability
`e^{−AT}`, conditionally on the start event. -/
theorem resp_leg (c : LegLow) (hc : c.Ok) (q : ℝ) (hq : c.qin < q ∧ q < 1) :
    ∃ O : LegOut, O.Holds ∧ ∀ kmin : ℕ, ∃ k : ℕ, kmin ≤ k ∧ 600 ≤ k ∧ (∀ j ∈ c.low, j < k) ∧
    ∀ Ck : ℝ, ∃ (S : LegStop) (Ch : ℝ), S.gp.q = q ∧ S.k = k ∧ S.Ok c.low ∧
    ∀ CJ A eM : ℝ, 1 ≤ CJ → 0 < A → 0 < eM → ∃ CD ε c₁ : ℝ, 0 < CD ∧ 0 < ε ∧ 0 < c₁ ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ cs : ℝ, 0 < cs → cs ≤ c₁ →
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (r X : ℝ),
        L.gp = S.gp → L.Adm c ε N0 AF A → L.FromRest r X → L.Starts c k Ck →
        cs * L.uSize ≤ pVol l → pVol l ≤ CJ * (cs * L.uSize) →
        gridMeasure P (L.A ∩ {ω | ∃ j ≤ L.nT, ¬ RespGood c O S q Ch CD eM L ω j}) ≤
          ENNReal.ofReal (Real.exp (-(A * (cs * L.uSize)))) * gridMeasure P L.A := by
  obtain ⟨O, hO, H⟩ := leg_continuation c hc q hq
  refine ⟨O, hO, fun kmin => ?_⟩
  obtain ⟨k, hk, hk6, hkl, H⟩ := H kmin
  refine ⟨k, hk, hk6, hkl, fun Ck => ?_⟩
  obtain ⟨S, Ch, hSq, rfl, hS, H⟩ := H Ck
  refine ⟨S, Ch, hSq, rfl, hS, fun CJ A eM hCJ hA heM => ?_⟩
  obtain ⟨CD, ε, hCD, hε, AF0, H⟩ := H A hA
  -- `c_*` for one leg, with the tolerance `e_m`; the rates `b₀, c₀, J_ref` do not occur
  have hR : (StarData.mk CJ A CD ε 1 eM 1 1 1).Ok :=
    ⟨hCJ, hA.le, ⟨hCD, hε⟩, ⟨le_rfl, heM⟩, ⟨one_pos, one_pos⟩, le_rfl⟩
  obtain ⟨c₁, hc₁, Hs⟩ := star_exists _ hR
  refine ⟨CD, ε, c₁, hCD, hε, hc₁, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, ?_⟩
  intro cs h0 h1 l _ n Ωs _ P _ L r X hgp hadm hF hSt hT hp
  obtain ⟨-, hlow, hhigh⟩ := (starts_low L).1 hSt
  have hfail := H l n Ωs P L hgp hadm hlow hhigh (starts_cmp L hF _ _)
  have hu : 0 < L.uSize := one_div_pos.2 hadm.grid.1
  have hp0 : 0 ≤ L.p := zero_le_one.trans hadm.one_le_p
  obtain ⟨-, h2, h3⟩ := star_leg hR (Hs cs h0 h1) hu rfl ⟨hp0, hF.volume.trans_le hp⟩
  dsimp only at h2 h3
  rw [one_mul] at h3
  unfold CondFailP at hfail
  refine (measure_mono ?_).trans (hfail.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hA.le)))) _))
  · rintro ω ⟨hω, j, hj, hbad⟩
    exact ⟨hω, by rw [hF.sure]; exact Set.mem_univ ω, j, hj, fun h =>
      hbad (ordinary_node hc hF.bs hCD.le h2 (by linarith) h.1 h.2)⟩
  · rw [hF.volume]
    exact hT

/-- The bounds of a leg give the hypotheses of the source estimates at the node: the mass constant
`K_V` and `J₀, J_ν ≤ K_J`, with constants of the low output only. -/
theorem respGood_source : ∃ CV : ℝ, 0 < CV ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ)
    (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (c : LegLow) (O : LegOut)
    (S : LegStop) (q Ch CD eM ε N0 AF D : ℝ) (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ),
    L.Adm c ε N0 AF D → j ≤ L.nT → RespGood c O S q Ch CD eM L ω j → ∀ ν ∈ c.low, 0 ∈ c.low →
      (∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if (L.dat ω j).rho a b ≤ R then (L.dat ω j).mass b else 0) ≤
        CV * O.mhi * R ^ 2) ∧
      (L.dat ω j).J 0 ≤ max (O.K 0) (O.K ν) ∧ (L.dat ω j).J ν ≤ max (O.K 0) (O.K ν) := by
  obtain ⟨CV, hCV, H⟩ := mass_of_cells
  refine ⟨CV, hCV, ?_⟩
  intro l _ n Ωs _ c O S q Ch CD eM ε N0 AF D L ω j hadm hj hG ν hν h0
  have hu : 0 < L.uSize := one_div_pos.2 hadm.grid.1
  obtain ⟨hell, hh, hinv⟩ := ordinary_length L hadm.grid.1 ω j
  have hpos : 0 < Spatial.ellAt L.uSize (L.t j) := mul_pos hu (Real.exp_pos _)
  have hle : Spatial.ellAt L.uSize (L.t j) ≤ l := by
    refine le_trans ?_ hadm.range
    unfold Spatial.ellAt
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [ordinary_t_mono L hj])) hu.le
  have hcmp : (L.Gs j).Comparable (1 / 4) 4 (ellOf (L.dat ω j)) := by
    rw [hell]
    exact i9_comp_mono (L.Gs j) hpos.le (by norm_num) (by norm_num) (hadm.cells j hj)
  refine ⟨H l (L.dat ω j) (L.Gs j) O.mhi hh ?_ hcmp fun I => (hG.good.cells _ hcmp I).2,
    (hG.good.moments 0 h0).trans (le_max_left _ _), (hG.good.moments ν hν).trans (le_max_right _ _)⟩
  rw [hinv]
  exact pow_le_pow_left₀ hpos.le hle 2

end AndersonEdge
