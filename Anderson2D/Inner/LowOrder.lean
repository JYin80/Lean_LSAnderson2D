module

public import Anderson2D.Inner.Host

/-!
# One order of the low constants

The low data of the start and of the outputs, and the statements about every central evolution in
the order of §33.7: the terminal ceilings, the sources, the starting ceilings, the envelope, and
then the constants of §33.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-! ### The two instances of the low data -/

/-- The low data of the start with the guard `(q, c, H, kt, c)`. -/
def LowPar.warm (lo : LowPar) (kt c H : ℝ) : LowPar :=
  { lo with gp := ⟨lo.gp.q, c, H, kt, c⟩ }

/-- The low data of the output. -/
def LowPar.out (lo : LowPar) (kt sl c cx H : ℝ) : LowPar :=
  { lo.warm kt c H with Kt := kt, CX := cx, Sl := sl, Cent := c, qg := 1 / 4, b := 1 / c, B := c }

/-- The low data of the start with the four ceilings; the incoming `q_g, b, B` stay. -/
def LowPar.mid (lo : LowPar) (kt sl c cx H : ℝ) : LowPar := (lo.warm kt c H).low kt cx sl c

/-- The ranges hold for the low data of the start. -/
theorem LowPar.OK.warm {lo : LowPar} (h : lo.OK) (kt : ℝ) {c H : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) :
    (lo.warm kt c H).OK := by
  obtain ⟨a1, -, -, a4⟩ := h
  exact ⟨a1, hc, hH, a4⟩

/-- The ranges hold for the low data of the start with the four ceilings. -/
theorem LowPar.OK.mid {lo : LowPar} (h : lo.OK) {kt sl c cx H : ℝ} (h1 : 1 ≤ kt) (h2 : 1 ≤ sl)
    (h3 : 2 * kt ≤ c) (h4 : 1 ≤ cx) (hH : 1 ≤ H) : (lo.mid kt sl c cx H).OK :=
  (h.warm kt (by linarith) hH).low h1 h4 h2 h3

/-- What the outputs read of the low data, at the output instance. -/
theorem LowPar.OK.out {lo : LowPar} (h : lo.OK) {kt sl c cx H : ℝ} (h1 : 1 ≤ kt)
    (h3 : 2 * kt ≤ c) :
    0 ≤ (lo.out kt sl c cx H).qg ∧ (lo.out kt sl c cx H).qg < 1 ∧ 0 ≤ (lo.out kt sl c cx H).Cent ∧
    0 < (lo.out kt sl c cx H).ρ₀ ∧ (lo.out kt sl c cx H).ρ₀ ≤ 1 / 16 ∧
    0 < (lo.out kt sl c cx H).b ∧ (lo.out kt sl c cx H).b ≤ (lo.out kt sl c cx H).B ∧
    0 < (lo.out kt sl c cx H).κm ∧ (lo.out kt sl c cx H).κm ≤ (lo.out kt sl c cx H).κp ∧
    2 * (lo.out kt sl c cx H).Kt ≤ (lo.out kt sl c cx H).Cent := by
  obtain ⟨-, -, -, a4, a5, a6, a7, a8, -⟩ := h
  have hc : 1 ≤ c := by linarith
  refine ⟨by change (0 : ℝ) ≤ 1 / 4; norm_num, by change (1 / 4 : ℝ) < 1; norm_num,
    by change 0 ≤ c; linarith, a7, a8, by change 0 < 1 / c; positivity, ?_, a4,
    by change lo.κm ≤ lo.κp; linarith, h3⟩
  change 1 / c ≤ c
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-! ### The wrapper -/

/-- The order of the four ceilings: `kt`, `sl`, `c`, `cx`, then the order of §33. -/
def InLow (Q : ℝ → ℝ → ℝ → ℝ → CenPar → ℝ → ℝ → Prop) : Prop :=
  ∀ᶠ kt : ℝ in atTop, ∀ᶠ sl : ℝ in atTop, ∀ᶠ c : ℝ in atTop, ∀ᶠ cx : ℝ in atTop,
    InOrder (Q kt sl c cx)

/-- Two statements in the new order hold together. -/
theorem InLow.and {Q Q' : ℝ → ℝ → ℝ → ℝ → CenPar → ℝ → ℝ → Prop} (h : InLow Q) (h' : InLow Q') :
    InLow fun kt sl c cx pr e M => Q kt sl c cx pr e M ∧ Q' kt sl c cx pr e M := by
  unfold InLow at *
  filter_upwards [h, h'] with kt h h'
  filter_upwards [h, h'] with sl h h'
  filter_upwards [h, h'] with c h h'
  filter_upwards [h, h'] with cx h h'
  exact h.and h'

/-- A weaker statement holds in the new order. -/
theorem InLow.mono {Q Q' : ℝ → ℝ → ℝ → ℝ → CenPar → ℝ → ℝ → Prop} (h : InLow Q)
    (hQ : ∀ kt sl c cx pr e M, Q kt sl c cx pr e M → Q' kt sl c cx pr e M) : InLow Q' := by
  unfold InLow at *
  filter_upwards [h] with kt h
  filter_upwards [h] with sl h
  filter_upwards [h] with c h
  filter_upwards [h] with cx h
  exact h.mono fun pr e M => hQ kt sl c cx pr e M

/-- A statement on the constants alone holds in the new order. -/
theorem InLow.of_order {Q : CenPar → ℝ → ℝ → Prop} (h : InOrder Q) :
    InLow fun _ _ _ _ => Q :=
  Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => h

/-- The ranges of the ceilings and of `H₂`. -/
theorem inLow_range : InLow fun kt sl c cx pr _ _ =>
    1 ≤ kt ∧ 1 ≤ sl ∧ 2 * kt ≤ c ∧ 1 ≤ cx ∧ 1 ≤ pr.H₂ := by
  unfold InLow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with kt h1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with sl h2
  filter_upwards [eventually_ge_atTop (2 * kt)] with c h3
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with cx h4
  unfold InOrder
  refine Eventually.of_forall fun k => Eventually.of_forall fun H₁ => Eventually.of_forall fun τ =>
    Eventually.of_forall fun α => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ h5
  exact Eventually.of_forall fun Hs => Eventually.of_forall fun C₁ => Eventually.of_forall fun D₁ =>
    Eventually.of_forall fun Rs => Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ =>
    Eventually.of_forall fun H₃ => fun e _ => Eventually.of_forall fun cv =>
    Eventually.of_forall fun AF => Eventually.of_forall fun N0 => Eventually.of_forall fun M =>
    ⟨h1, h2, h3, h4, h5⟩

/-- A statement about every central evolution, asked at the start with `lo.warm` and at the outputs
with `lo.out`. -/
def ForHosts' (lo : LowPar) (Q : LowPar → CenPar → ℝ → ℝ → CenHost → Prop) : Prop :=
  InLow fun kt sl c cx pr e M => ∀ h : CenHost, h.OK (lo.warm kt c pr.H₂) pr e M →
    Q (lo.out kt sl c cx pr.H₂) pr e M h

/-- Two statements in the new order hold together. -/
theorem ForHosts'.and {lo : LowPar} {Q Q' : LowPar → CenPar → ℝ → ℝ → CenHost → Prop}
    (h : ForHosts' lo Q) (h' : ForHosts' lo Q') :
    ForHosts' lo fun lo pr e M h => Q lo pr e M h ∧ Q' lo pr e M h :=
  (InLow.and h h').mono fun _ _ _ _ _ _ _ H k hk => ⟨H.1 k hk, H.2 k hk⟩

/-- A weaker conclusion holds in the new order. -/
theorem ForHosts'.mono {lo : LowPar} {Q Q' : LowPar → CenPar → ℝ → ℝ → CenHost → Prop}
    (h : ForHosts' lo Q) (hQ : ∀ lo pr e M h, Q lo pr e M h → Q' lo pr e M h) :
    ForHosts' lo Q' :=
  InLow.mono h fun _ _ _ _ _ _ _ H k hk => hQ _ _ _ _ _ (H k hk)

/-- A statement on the constants alone holds in the new order. -/
theorem ForHosts'.of_order {lo : LowPar} {Q : CenPar → ℝ → ℝ → Prop} (h : InOrder Q) :
    ForHosts' lo fun _ pr e M _ => Q pr e M :=
  (InLow.of_order h).mono fun _ _ _ _ _ _ _ H _ _ => H

/-- The hypotheses of the evolution and the row `2K_t ≤ C_ent` of the output instance. -/
theorem forHosts'_ok (lo : LowPar) : ForHosts' lo fun lo' pr e M h =>
    (∃ lw : LowPar, h.OK lw pr e M) ∧ 2 * lo'.Kt ≤ lo'.Cent :=
  inLow_range.mono fun _ _ _ _ _ _ _ H _ hk => ⟨⟨_, hk⟩, H.2.2.1⟩

/-- The input of §§24–28 and of the volumes. -/
def HostStmt' (a : ℝ) : Prop :=
  ∃ (lo : LowPar) (C : ℝ), lo.OK ∧ 1 ≤ C ∧ InLow fun kt _ c _ pr e M =>
    ∀ (o : Obs) (u : ℝ), CenEnergy M u → ObsVol C pr.cv a M u o →
      ∃ h : CenHost, h.OK (lo.warm kt c pr.H₂) pr e M ∧ h.o = o ∧ h.u = u

/-! ### Hosts at the three instances -/

/-- The cell form is nonnegative. -/
private theorem lowOrder_form_nonneg {l : ℕ} [NeZero l] (G : Spatial.CellGrid l) {c : Site l → ℝ}
    (hc : ∀ a, 0 ≤ c a) (f : Site l → ℝ) : 0 ≤ G.form c f := by
  unfold Spatial.CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- The data (23.4) [re:data] at weaker constants. -/
theorem lowAt_weaker {l : ℕ} [NeZero l] {d : RespData l} {G : Spatial.CellGrid l}
    {s θ e qg qg' C C' Cm ρ₀ b b' B B' κm κp : ℝ} {m : ℂ} (hθ : 0 < θ) (hs : 0 ≤ s)
    (hd : ∀ a, 0 ≤ d.mass a) (hq : 0 ≤ qg) (hqq : qg ≤ qg') (hC : C ≤ C') (hb : b' ≤ b)
    (hB : B ≤ B')
    (H : EntranceLow d s (θ * qg) C (Real.exp C) Cm 1 m ρ₀ e (b / θ) (θ * B) κm κp G {0, 60}
      fun _ => θ * C) :
    EntranceLow d s (θ * qg') C' (Real.exp C') Cm 1 m ρ₀ e (b' / θ) (θ * B') κm κp G {0, 60}
      fun _ => θ * C' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  refine ⟨fun x => (h1 x).trans ?_, fun a => ⟨(h2 a).1, (h2 a).2.trans ?_⟩, h3, h4,
    fun f => ⟨le_trans ?_ (h5 f).1, (h5 f).2.trans ?_⟩,
    fun j hj => (h6 j hj).trans (mul_le_mul_of_nonneg_left hC hθ.le)⟩
  · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun a _ => sq_nonneg _)
    exact pow_le_pow_left₀ (mul_nonneg hθ.le hq) (mul_le_mul_of_nonneg_left hqq hθ.le) 2
  · exact mul_le_mul (Real.exp_le_exp.2 hC)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC hs)) (Real.exp_pos _).le (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hθ).2 hb)
      (lowOrder_form_nonneg G hd f)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hθ.le)
      (lowOrder_form_nonneg G hd f)

/-- The masses of a leg are nonnegative. -/
theorem mass_nonneg_of_hyps {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {R : LegRun l n Ωs} (hγ : 0 ≤ (R.leg 0).γ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (a : Site l) : 0 ≤ (R.datAt ω 0 j).mass a := by
  change 0 ≤ remVar (R.leg 0).γ _ / (1 / (R.leg 0).γ) * _ ^ 2
  unfold remVar
  positivity

end Anderson2D.Inner

section Hosts

open Anderson2D.Inner

/-- A host at the warm instance is a host at the output instance, for `c` beyond the constants of
the start. -/
theorem _root_.Anderson2D.Inner.CenHost.OK.out {h : CenHost} {lo : LowPar} {pr : CenPar}
    {e M kt c H : ℝ} (ok : h.OK (lo.warm kt c H) pr e M) (sl cx : ℝ) (hq : 0 ≤ lo.qg)
    (hqq : lo.qg ≤ 1 / 4) (hC : lo.Cent ≤ c) (hb : 1 / c ≤ lo.b) (hB : lo.B ≤ c) :
    h.OK (lo.out kt sl c cx H) pr e M := by
  obtain ⟨Ng, hN⟩ := ok.hyps
  have hγ : 0 ≤ (h.R.leg 0).γ := (hN 0).2.2.2.2.1.1.le
  exact { ok with
    hyps := ok.hyps
    entrance := fun ω hω => ⟨lowAt_weaker (by norm_num) (chain_time_nonneg _ _)
      (mass_nonneg_of_hyps hγ ω _) hq hqq hC hb hB (ok.entrance ω hω).1, (ok.entrance ω hω).2⟩ }

/-- A host at the warm data is a host at the warm data with the four ceilings. -/
theorem _root_.Anderson2D.Inner.CenHost.OK.mid {h : CenHost} {lo : LowPar} {pr : CenPar}
    {e M kt c H : ℝ} (ok : h.OK (lo.warm kt c H) pr e M) (sl cx : ℝ) (hq : 0 ≤ lo.qg)
    (hC : lo.Cent ≤ c) : h.OK (lo.mid kt sl c cx H) pr e M := by
  obtain ⟨Ng, hN⟩ := ok.hyps
  have hγ : 0 ≤ (h.R.leg 0).γ := (hN 0).2.2.2.2.1.1.le
  exact { ok with
    hyps := ok.hyps
    entrance := fun ω hω => ⟨lowAt_weaker (by norm_num) (chain_time_nonneg _ _)
      (mass_nonneg_of_hyps hγ ω _) hq le_rfl hC le_rfl le_rfl (ok.entrance ω hω).1,
      (ok.entrance ω hω).2⟩ }

end Hosts

namespace Anderson2D.Inner

/-- In the new order every host is one at `lo.mid` and at `lo.out`. -/
theorem inLow_hosts (lo : LowPar) (hlo : lo.OK) : InLow fun kt sl c cx pr e M =>
    ∀ h : CenHost, h.OK (lo.warm kt c pr.H₂) pr e M →
      h.OK (lo.mid kt sl c cx pr.H₂) pr e M ∧ h.OK (lo.out kt sl c cx pr.H₂) pr e M := by
  obtain ⟨-, -, -, -, -, -, -, -, a9, a10, -, a12, -⟩ := hlo
  unfold InLow
  refine Eventually.of_forall fun kt => Eventually.of_forall fun sl => ?_
  filter_upwards [eventually_ge_atTop lo.Cent, eventually_ge_atTop (1 / lo.b),
    eventually_ge_atTop lo.B] with c h1 h2 h3
  refine Eventually.of_forall fun cx => ?_
  exact (InOrder.mono (Q := fun _ _ _ => True) (by
    unfold InOrder
    simp) fun pr e M _ h ok => ⟨ok.mid sl cx a9 h1, ok.out sl cx a9 (by linarith) h1 (by
      have hc : 0 < c := (one_div_pos.2 a12).trans_le h2
      rw [div_le_iff₀ hc, mul_comm, ← div_le_iff₀ a12]
      exact h2) h3⟩)

/-- A statement proved at `lo.mid`. -/
theorem InLow.of_mid {lo : LowPar} (hlo : lo.OK) {Q : LowPar → CenPar → ℝ → ℝ → CenHost → Prop}
    (h : InLow fun kt sl c cx pr e M => ∀ h : CenHost, h.OK (lo.mid kt sl c cx pr.H₂) pr e M →
      Q (lo.mid kt sl c cx pr.H₂) pr e M h) :
    InLow fun kt sl c cx pr e M => ∀ h : CenHost, h.OK (lo.warm kt c pr.H₂) pr e M →
      Q (lo.mid kt sl c cx pr.H₂) pr e M h :=
  (InLow.and (inLow_hosts lo hlo) h).mono fun _ _ _ _ _ _ _ H k ok => H.2 k (H.1 k ok).1

/-- A statement proved at `lo.out`. -/
theorem ForHosts'.of_out {lo : LowPar} (hlo : lo.OK)
    {Q : LowPar → CenPar → ℝ → ℝ → CenHost → Prop}
    (h : InLow fun kt sl c cx pr e M => ∀ h : CenHost, h.OK (lo.out kt sl c cx pr.H₂) pr e M →
      Q (lo.out kt sl c cx pr.H₂) pr e M h) : ForHosts' lo Q :=
  (InLow.and (inLow_hosts lo hlo) h).mono fun _ _ _ _ _ _ _ H k ok => H.2 k (H.1 k ok).2

/-! ### A state on pairs of neighbours

On a torus of even side the sites are paired along the first direction. The base matrix is `2/3` on
the diagonal and `1/2` inside each pair; at `E = 0`, `β = γ = 5/12` the root is the constant
`(2 + 6i)/5`, with gap `3/4`. -/

section Checks

variable {l : ℕ} [NeZero l]

/-- A statement in the order of the constants holds at one point. -/
theorem lowOrder_point {Q : ℝ → ℝ → ℝ → ℝ → CenPar → ℝ → ℝ → Prop} (h : InLow Q) :
    ∃ kt sl c cx pr e M, 0 < e ∧ Q kt sl c cx pr e M := by
  unfold InLow at h
  obtain ⟨kt, h⟩ := h.exists
  obtain ⟨sl, h⟩ := h.exists
  obtain ⟨c, h⟩ := h.exists
  obtain ⟨cx, h⟩ := h.exists
  unfold InOrder at h
  obtain ⟨k, h⟩ := h.exists
  obtain ⟨H₁, h⟩ := h.exists
  obtain ⟨τ, h⟩ := h.exists
  obtain ⟨α, h⟩ := h.exists
  obtain ⟨H₂, h⟩ := h.exists
  obtain ⟨Hs, h⟩ := h.exists
  obtain ⟨C₁, h⟩ := h.exists
  obtain ⟨D₁, h⟩ := h.exists
  obtain ⟨Rs, h⟩ := h.exists
  obtain ⟨c₂, h⟩ := h.exists
  obtain ⟨c₃, h⟩ := h.exists
  obtain ⟨H₃, h⟩ := h.exists
  obtain ⟨cv, h⟩ := (h 1 one_pos).exists
  obtain ⟨AF, h⟩ := h.exists
  obtain ⟨N0, h⟩ := h.exists
  obtain ⟨M, h⟩ := h.exists
  exact ⟨kt, sl, c, cx, _, 1, M, one_pos, h⟩

end Checks

end Anderson2D.Inner
