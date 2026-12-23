module

public import Anderson2D.Assign.Past
public import Anderson2D.Assign.Moment
public import Anderson2D.Growth.Schedule
public import Anderson2D.HostWarm.AuxRun
public import Anderson2D.ListTests.Geometry

/-!
# The statements on the warm host

The output of the warm construction on one frame, and the statements of Propositions 19 and 20 with
the lists of the host, §§27, 28.

§27 [startC] is the central case: the residuals (27.2) [low:C:2], the sources of §27.6 [low:C:s6]
on the lists of the host, and the budget event of the costs (27.8) [low:C:8]. §28 has the transition
case, Proposition 20 [low:M:warm].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder
open Anderson2D.Growth (LowC11)

noncomputable section

namespace Anderson2D.Assign

/-- The rejection exponent `H_rej` is admissible: a power `M^{−D_*}` is below `e^{−H_rej}/2`, and
every acceptance set has mass at least `1/2`. -/
def RejOK (Hr : ℝ → ℝ) : Prop := ∃ DS M₀ : ℝ, 0 < DS ∧ ∀ M : ℝ, M₀ ≤ M →
  M ^ (-DS) ≤ Real.exp (-Hr M) / 2 ∧ 9 * Real.exp (-Hr M / 2 ^ 19) ≤ 1 / 2

/-- Central: `H_rej = 2^{19}(2D₁ + 34) log M`. -/
theorem rejOK_C (D₁ : ℝ) (hD : 0 < D₁) : RejOK fun M => 2 ^ 19 * (2 * D₁ + 34) * Real.log M := by
  refine ⟨2 ^ 19 * (2 * D₁ + 34) + 1, 18, by positivity, fun M hM => ?_⟩
  have h0 : 0 < M := by linarith
  have h2 : Real.exp (-Real.log M) ≤ 1 / 18 := by
    rw [Real.exp_neg, Real.exp_log h0, one_div]
    exact inv_anti₀ (by norm_num) hM
  constructor
  · rw [Real.rpow_def_of_pos h0, show Real.log M * -(2 ^ 19 * (2 * D₁ + 34) + 1) =
      -(2 ^ 19 * (2 * D₁ + 34) * Real.log M) + -Real.log M by ring, Real.exp_add]
    have := Real.exp_pos (-(2 ^ 19 * (2 * D₁ + 34) * Real.log M))
    change _ ≤ Real.exp (-(2 ^ 19 * (2 * D₁ + 34) * Real.log M)) / 2
    generalize Real.exp (-(2 ^ 19 * (2 * D₁ + 34) * Real.log M)) = a at this ⊢
    generalize Real.exp (-Real.log M) = b at h2 ⊢
    nlinarith
  · have hl : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    have h3 : Real.exp (-(2 ^ 19 * (2 * D₁ + 34) * Real.log M) / 2 ^ 19) ≤
        Real.exp (-Real.log M) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_le_neg_iff, mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
      nlinarith
    linarith

/-- Transition: `H_rej = 2^{19}·4`, a constant. -/
theorem rejOK_T : RejOK fun _ => 2 ^ 19 * 4 := by
  have h0 : 0 < Real.exp (-(2 ^ 19 * 4 : ℝ)) / 2 := by positivity
  refine ⟨1, max 1 (Real.exp (-(2 ^ 19 * 4 : ℝ)) / 2)⁻¹, one_pos, fun M hM => ⟨?_, ?_⟩⟩
  · have h1 : 0 < M := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hM)
    rw [Real.rpow_neg h1.le, Real.rpow_one]
    exact inv_le_of_inv_le₀ h0 ((le_max_right _ _).trans hM)
  · rw [neg_div, mul_div_cancel_left₀ _ (by positivity)]
    have h1 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 4 := by
      have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [this]
      exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
    have h2 : (18 : ℝ) ≤ Real.exp 4 := le_trans (by norm_num) h1
    rw [Real.exp_neg]
    have h3 := inv_anti₀ (by norm_num : (0 : ℝ) < 18) h2
    linarith

/-- The property of a primary run reads the past only. -/
theorem PastProp.primW {l n : ℕ} [NeZero l] {F : Fr n} {Mt : HistProp l n} (h : PastProp F Mt)
    (hk : StrictMono F.k) {Z Yo δ CP am ap : ℝ} {w : ℂ} {Mo : ℕ} {Cb Cv : ℕ → ℝ} :
    PastProp F (PrimW F Mt Z Yo w δ CP Mo Cb Cv am ap) := by
  exact fun κ a b H hW => ⟨h κ a b H hW.1, fun e => (hist_past hk H).2.2 Yo ▸ hW.2 e⟩

/-- The property of an auxiliary run reads the past only. -/
theorem PastProp.auxEnd {l n kk : ℕ} [NeZero l] {F : Fr n} {Mt : HistProp l n}
    (h : PastProp F Mt) (hk : StrictMono F.k) {δ Cw dim : ℝ} {p : Fin kk → Site l} :
    PastProp F (AuxEnd F Mt δ Cw dim p) := by
  intro κ a b H hW
  refine ⟨h κ a b H hW.1, fun e => ?_⟩
  obtain ⟨-, h2, h3⟩ := hist_past hk H
  rw [← h2, ← h3]
  exact hW.2 e

/-- The central lines read the past only. -/
theorem mtC_past (Cc : ℝ) (θ : ℝ × ℝ) (n : ℕ) (F : Fr n) (l : ℕ) [NeZero l]
    (hk : StrictMono F.k) : PastProp F (MtC Cc θ F l) := by
  intro κ a b H hW j hj
  have h := hW j hj
  rwa [(hist_past hk H).1 j hj, H.cell j hj] at h

/-- The width of an incoming state is `β_j/K`. -/
theorem pre_h {l n : ℕ} [NeZero l] {κ : Type} (F : Fr n) (h : Hist l n κ) (j : ℕ) :
    (h.pre F j).h = F.bet j / F.K := by
  change F.m.im ^ 2 * remVar (1 / F.𝔪) (gridTime F.g (F.k j)) / (1 / (1 / F.𝔪 * F.m.im)) = _
  rw [Fr.bet, Fr.K, one_div_mul_eq_div, one_div_div]

section Host

variable {n L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type} [Fintype I]
  {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- **The output of the warm construction on one frame**, for all masks `mk`: `HostWarm`;
`Residuals` where the cost of every tile is at most `a_cap K`; and one measurable root of the
reference host with `LowC11` and, for every member `i` of the family, a source of dimension `d₁k −
2pr(3B_u + 4F)` where `4B_u + 4F ≤ bmax`. -/
structure WarmOut (F : Fr n) (Hact pr pu bmax acap M Yo δ CP C27 C' d₁ : ℝ) (w : ℂ) (Mo : ℕ)
    (Cb Cv : ℕ → ℝ) (am ap : ℝ) (la : I → Tl k) (kk : I → ℕ) (pS : ∀ i, Fin (kk i) → Site L)
    (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I)
    (Aw : Set (GridSpace (Site L) n Ωs)) : Prop where
  /-- The host and its primary squares meet the premises of the entrance. -/
  host : ∀ ω ∈ Aw, ∀ mk, HostWarm L k np (M ^ 100) (F.Ko Yo) (F.bo Yo) w δ CP Mo Cb Cv am ap
    ((As mk).host Yo F ω) ((As mk).prim Yo F ω)
  /-- The residual bounds, where every tile cost is at most `a_cap K`. -/
  resid : ∀ ω ∈ Aw, ∀ mk, (∀ a, (As mk).tc F natD Hact ω a ≤ acap * F.K) →
    Residuals F Hact pr pu bmax Yo M mk natD (As mk) ω
  /-- A nonzero diagonal residual on a marked tile is an unclipped discrepancy. -/
  site : ∀ ω ∈ Aw, ∀ mk, ∀ j ≤ F.N, ∀ a ∈ mk, ∀ x, InTile L k a x →
    (As mk).res F natD ω j ((As mk).c.cell j x) x x ≠ 0 →
      F.clp j < |F.sig j * (As mk).dv F natD ω j x|
  /-- A measurable root of the host, the passive bound, and the transferred sources. -/
  trans : ∀ mk, ∃ ν : GridSpace (Site L) n Ωs → Site L → ℂ, Measurable[gridPast (F.k F.N)] ν ∧
    (∀ ω ∈ Aw, IsPositiveRoot ((As mk).host Yo F ω) 0 (F.bo Yo) (ν ω) ∧
      (∀ x, ‖ν ω x - w‖ ≤ 1 / 2) ∧
      LowC11 C27 (Host.resp (F.Ko Yo) (F.bo Yo) ((As mk).host Yo F ω) (ν ω))) ∧
    ∀ i, ∃ q : GridSpace (Site L) n Ωs → Src L (kk i), Measurable[gridPast (F.k F.N)] q ∧
      ∀ ω ∈ Aw, 4 * (As mk).Bu F natD Hact mk ω (la i) + 4 * (As mk).Fx F la ω i ≤ bmax →
        WarmEnd (Host.resp (F.Ko Yo) (F.bo Yo) ((As mk).host Yo F ω) (ν ω)) (pS i) C' Yo
          (d₁ * kk i - 2 * (pr * (3 * (As mk).Bu F natD Hact mk ω (la i) +
            4 * (As mk).Fx F la ω i))) (q ω)

/-- **`WarmLists`** from the sources on the host, for a family that contains the site list of
every list of the levels `r`, with one root for all levels: `Bud` is the assigned event of
probability `1`, and a list is eligible where `B_u ≤ U_r` in the window of its tile. -/
theorem warmLists_out (F : Fr n) (hk : StrictMono F.k) (hN : F.k F.N ≤ n)
    {Hact Hrej pr pu bmax acap M Yo δ CP C27 C' d₁ am ap : ℝ} {w : ℂ} {Mo : ℕ} {Cb Cv : ℕ → ℝ}
    {la : I → Tl k} {lev kk : I → ℕ} {pS : ∀ i, Fin (kk i) → Site L} {W : HistProp np n}
    {Wx : I → HistProp np n} (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I}
    {Aw : Set (GridSpace (Site L) n Ωs)} (h : AsgOut F Hact Hrej la lev W Wx P As Aw)
    (hO : WarmOut F Hact pr pu bmax acap M Yo δ CP C27 C' d₁ w Mo Cb Cv am ap la kk pS As Aw)
    (hpr : 0 ≤ pr) (mk : Finset (Tl k)) {J : Type} (S : J → I → Prop) (nn hh H : J → ℕ)
    (U Fm : J → ℝ)
    (hF : ∀ r, ∀ ω ∈ Aw, ∀ i, S r i → (As mk).Fx F la ω i ≤ Fm r)
    (hb : ∀ r, 4 * U r + 4 * Fm r ≤ bmax)
    (hd : ∀ r i, S r i →
      (1 - 1 / 200) * (kk i : ℝ) ≤ d₁ * kk i - 2 * (pr * (3 * U r + 4 * Fm r)))
    (hcov : ∀ r (root : ℤ × ℤ) (D : List (ℤ × ℤ)), IsListFrom root (nn r) (hh r) (H r) D →
      ∃ (i : I), S r i ∧ ∃ (e : D.length = kk i), ∀ s, pS i (Fin.cast e s) = listSite L D s) :
    ∃ ν : GridSpace (Site L) n Ωs → Site L → ℂ,
      (∀ ω ∈ Aw, IsPositiveRoot ((As mk).host Yo F ω) 0 (F.bo Yo) (ν ω)) ∧
      ∀ r, ∃ Elig : List (ℤ × ℤ) → Set (GridSpace (Site L) n Ωs),
        (∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)), IsListFrom root (nn r) (hh r) (H r) D →
          ∃ i : I, S r i ∧ Elig D = {ω | (As mk).Bu F natD Hact mk ω (la i) ≤ U r} ∧
            ∃ e : D.length = kk i, ∀ s, pS i (Fin.cast e s) = listSite L D s) ∧
        WarmLists (F.k F.N)
          (fun ω => Host.resp (F.Ko Yo) (F.bo Yo) ((As mk).host Yo F ω) (ν ω)) C' Yo (nn r) (hh r)
          (H r) Aw Elig := by
  classical
  obtain ⟨ν, hν, h1, h2⟩ := hO.trans mk
  refine ⟨ν, fun ω hω => (h1 ω hω).1, fun r => ?_⟩
  let In : List (ℤ × ℤ) → I → Prop := fun D i =>
    S r i ∧ ∃ e : D.length = kk i, ∀ s, pS i (Fin.cast e s) = listSite L D s
  let Elig : List (ℤ × ℤ) → Set (GridSpace (Site L) n Ωs) := fun D =>
    if hD : ∃ i : I, In D i then {ω | (As mk).Bu F natD Hact mk ω (la hD.choose) ≤ U r} else ∅
  have hE : ∀ D (hD : ∃ i : I, In D i),
      Elig D = {ω | (As mk).Bu F natD Hact mk ω (la hD.choose) ≤ U r} := fun D hD => dite_eq_left hD
  refine ⟨Elig, fun root D hD => ?_, h.aw.1, fun root D hD => ?_⟩
  · have hc : ∃ i : I, In D i := hcov r root D hD
    exact ⟨_, hc.choose_spec.1, hE D hc, hc.choose_spec.2⟩
  · have hc : ∃ i : I, In D i := hcov r root D hD
    rw [hE D hc]
    obtain ⟨hSi, e, he⟩ := hc.choose_spec
    generalize hc.choose = i at hSi e he ⊢
    refine ⟨measurableSet_le (cost_meas F hk hN P h mk (la i)) measurable_const, ?_⟩
    obtain ⟨q, hq, hq'⟩ := h2 i
    have key : ∀ (K : ℕ) (e : D.length = K) (p : Fin K → Site L)
        (_ : ∀ s, p (Fin.cast e s) = listSite L D s)
        (q : GridSpace (Site L) n Ωs → Src L K) (_ : Measurable[gridPast (F.k F.N)] q)
        (T : Set (GridSpace (Site L) n Ωs)) (dim : ℝ) (d : GridSpace (Site L) n Ωs → RespData L),
        (∀ ω ∈ T, WarmEnd (d ω) p C' Yo dim (q ω)) →
        ∃ q' : GridSpace (Site L) n Ωs → Src L D.length, Measurable[gridPast (F.k F.N)] q' ∧
          ∀ ω ∈ T, WarmEnd (d ω) (listSite L D) C' Yo dim (q' ω) := by
      intro K e p hp q hq T dim d hT
      subst e
      have : p = listSite L D := funext hp
      subst this
      exact ⟨q, hq, hT⟩
    refine key (kk i) e (pS i) he q hq _ _ _ fun ω hω => warmEnd_mono (hq' ω hω.1 ?_) ?_
    · have a1 := hF r ω hω.1 i hSi
      have a2 : (As mk).Bu F natD Hact mk ω (la i) ≤ U r := hω.2
      linarith [hb r]
    · have a1 := hF r ω hω.1 i hSi
      have a2 : (As mk).Bu F natD Hact mk ω (la i) ≤ U r := hω.2
      have a3 : pr * (3 * (As mk).Bu F natD Hact mk ω (la i) + 4 * (As mk).Fx F la ω i) ≤
          pr * (3 * U r + 4 * Fm r) := mul_le_mul_of_nonneg_left (by linarith) hpr
      have a4 := hd r i hSi
      have a5 : (D.length : ℝ) = kk i := by exact_mod_cast e
      rw [a5]
      linarith

end Host

/-- The conclusion of the assembly with its binders, for one window, family class and pair of prices
(`pr` up to the ceiling `bmax`, `pu` with no ceiling). -/
def WarmStmt (win : ℝ → ℝ → Prop)
    (Adm : ℝ → ℝ → ∀ (l : ℕ) [NeZero l] (kk : ℕ), (Fin kk → Site l) → Prop)
    (Hact pr pu bmax : ℝ → ℝ → ℝ) (Mo : ℕ) (CP d₁ am ap : ℝ) (Cb Cv : ℕ → ℝ) : Prop :=
  ∃ C27 C' : ℝ, 0 < C27 ∧ 1 ≤ C' ∧ ∀ B₀ aρ acap : ℝ, 4000 < B₀ → 19 ≤ aρ →
  ∀ Hr : ℝ → ℝ, RejOK Hr → ∀ δ : ℝ, 0 < δ → ∃ (δ' L₀s : ℝ), 0 < δ' ∧ δ' ≤ δ ∧ ∀ L₀ : ℝ,
    L₀s ≤ L₀ →
  ∃ Ag M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ (n : ℕ) (F : Fr n) (L k np : ℕ) [NeZero L] [NeZero np]
    [NeZero k], k = Host.tileCount L (Host.tileTarget M B₀) → 4 ≤ k →
    np = 6 * Host.tileLen L k → F.At win aρ B₀ L₀ Ag M np → ∀ (Yo : ℝ) (w : ℂ), F.Near Yo w →
  ∀ (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)], SeedRich F Ωs P →
  ∀ (I : Type) [Fintype I] (la : I → Tl k) (lev : I → ℕ) (kk : I → ℕ)
    (pS : ∀ i, Fin (kk i) → Site L),
    (∀ i s, Host.NearTile L k (ix (la i)) (Host.tileLen L k / 4) (pS i s)) →
    (∀ i, (kk i : ℝ) ≤ M) →
    (∀ i, Adm F.𝔪 F.𝔟 np (kk i) fun s => Host.primEmb L k np (ix (la i)) (pS i s)) →
  ∃ (W : HistProp np n) (Wx : I → HistProp np n)
    (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) (Site L ⊕ Site np) I)
    (Aw : Set (GridSpace (Site L) n Ωs)),
    AsgOut F (Hact M F.𝔟) (Hr M) la lev W Wx P As Aw ∧
    WarmOut F (Hact M F.𝔟) (pr M F.𝔟) (pu M F.𝔟)
      (bmax M F.𝔟) acap M Yo δ' CP C27 C' d₁ w Mo Cb Cv am ap
      la kk pS As Aw

/-- The size window of one level of lists of Definition 11 [pa:lists], uniform in the length: `n ≥
c log M`, the window of `ListWin` at the largest length `nH`, and the threshold `U ≤ 𝔟^{−.00006}
nH` of eligibility. -/
def LevOK (cl M 𝔪 𝔟 : ℝ) (nn h H : ℕ) (U : ℝ) : Prop :=
  cl * Real.log M ≤ nn ∧ ListWin 0.0013 9e-6 𝔪 𝔟 nn h H (nn * H) ∧
    U ≤ 𝔟 ^ (-(0.00006 : ℝ)) * (nn * H : ℕ)

end Anderson2D.Assign
