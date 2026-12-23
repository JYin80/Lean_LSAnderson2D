module

public import Anderson2D.Growth.Plateau
public import Anderson2D.Legs.LastEntry
public import Anderson2D.Trans.LegStarts
public import Anderson2D.Trans.LowOrder
public import Anderson2D.Trans.OrdRun
public import Anderson2D.Trans.Rows
public import Anderson2D.Trans.SegGap

/-!
# The entries on the legs of the rounds

The bound (34.13) [trn:logs] on the leg before a round, with the node bounds and the events of
§32.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.Transmission Anderson2D.PathWarm
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Trans

/-- `log(2 + x) ≤ 3√(1 + x)`. -/
theorem legEntries_log_le {x : ℝ} (hx : 0 ≤ x) : Real.log (2 + x) ≤ 3 * √(1 + x) := by
  have a1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show 0 < 2 + x by linarith))
  rw [Real.log_sqrt (by linarith)] at a1
  have a2 : √(2 + x) ≤ 3 / 2 * √(1 + x) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  linarith

/-- The union of the exceptional events of the legs. -/
theorem legEntries_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l n : ℕ} {D : ℝ} {S X A B₁ B₂ : Set Ω} {St Bd : ℕ → Set Ω}
    (hn : (n : ℝ) + 2 ≤ (l : ℝ) ^ 2) (hD : 88 ≤ D)
    (h0 : μ X ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-75 : ℝ))) (h1 : CondFail l μ A B₁ D)
    (h2 : CondFail l μ A B₂ D)
    (h3 : ∀ p, 1 ≤ p → p ≤ n → CondFail l μ (St p) (Bd p) D)
    (hS : ∀ ω ∈ S, ω ∈ X ∨ ω ∈ A ∩ B₁ ∨ ω ∈ A ∩ B₂ ∨ ∃ p, (1 ≤ p ∧ p ≤ n) ∧ ω ∈ St p ∩ Bd p) :
    μ S ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-61 : ℝ)) := by
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hV2 : 2 ≤ V := by rw [hV]; nlinarith
  have hP := fun a => Real.rpow_nonneg (by linarith : 0 ≤ V) a
  have key : ∀ {A B : Set Ω}, CondFail l μ A B D → μ (A ∩ B) ≤ ENNReal.ofReal (V ^ (-88 : ℝ)) :=
    fun h => (legCompare_condFail_exp (by nlinarith) hD h).trans
      ((mul_le_mul_right prob_le_one _).trans (by rw [mul_one, hV]))
  have hsub : S ⊆ ((X ∪ A ∩ B₁) ∪ A ∩ B₂) ∪ ⋃ p ∈ Finset.Icc 1 n, St p ∩ Bd p := fun ω hω => by
    simpa only [Set.mem_union, Set.mem_iUnion, Finset.mem_Icc, exists_prop, or_assoc] using hS ω hω
  have h4 : μ (⋃ p ∈ Finset.Icc 1 n, St p ∩ Bd p) ≤ ENNReal.ofReal (n * V ^ (-88 : ℝ)) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p hp =>
      key (h3 p (Finset.mem_Icc.1 hp).1 (Finset.mem_Icc.1 hp).2)).trans (le_of_eq ?_))
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  rw [← hV] at h0 hn ⊢
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add h0 (key h1)))
      (key h2))) h4).trans ?_))
  rw [← ENNReal.ofReal_add (hP _) (hP _), ← ENNReal.ofReal_add (add_nonneg (hP _) (hP _)) (hP _),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (hP _) (hP _)) (hP _))
        (mul_nonneg (by simp) (hP _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have a1 : V * V ^ (-88 : ℝ) = V ^ (-87 : ℝ) := by
    nth_rw 1 [← Real.rpow_one V]
    rw [← Real.rpow_add (by linarith)]; norm_num
  have a2 : V * V ^ (-62 : ℝ) = V ^ (-61 : ℝ) := by
    nth_rw 1 [← Real.rpow_one V]
    rw [← Real.rpow_add (by linarith)]; norm_num
  have a3 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ V)
      (show (-75 : ℝ) ≤ -62 by norm_num)
  have a4 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ V)
      (show (-87 : ℝ) ≤ -62 by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hn (hP (-88)), mul_le_mul_of_nonneg_right hV2 (hP (-62))]

/-- The logarithm of a height within `1/8` of one. -/
theorem legEntries_log_one {y : ℝ} (hy : |y - 1| ≤ 1 / 8) : |Real.log y| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  have hy0 : 0 < y := by linarith
  have k1 := Real.log_le_sub_one_of_pos hy0
  have k2 := Real.one_sub_inv_le_log_of_pos hy0
  have k3 : y⁻¹ ≤ 2 := by rw [inv_le_comm₀ hy0 two_pos]; linarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The number of parts of (34.11) [trn:prev] is at most `M²`. -/
theorem legEntries_prev {M H : ℝ} {s : ℕ} (hM : 1 ≤ M) (hH : 0 ≤ H) (hs : s ≤ 500)
    (h : H * mPrev M s * roundA M s ≤ 1) : 0 ≤ mPrev M s ∧ H * mPrev M s ≤ M ^ 2 := by
  have hdp : ∀ x, 0 ≤ dPow M x := fun x => Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _
  have hmp : 0 ≤ mPrev M s := by
    unfold mPrev
    split_ifs
    exacts [mul_nonneg (sq_nonneg _) (hdp _), hdp _, hdp _]
  have a1 : M ^ (-2 : ℝ) ≤ roundA M s := by
    unfold roundA dPow transD
    rw [← Real.rpow_mul (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have : (s : ℝ) ≤ 500 := by exact_mod_cast hs
    linarith
  have a2 := (mul_le_mul_of_nonneg_left a1 (mul_nonneg hH hmp)).trans h
  rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, div_le_one (by positivity)] at a2
  exact ⟨hmp, by exact_mod_cast a2⟩

/-- The low data of the start with the source ceiling `sl`. -/
def legEntries_low (lo : TrnLow) (kt sl c H : ℝ) : TrnLow :=
  { lo.warm kt c H with Sl := sl }

/-- The ranges hold for these data. -/
theorem legEntries_low_ok {lo : TrnLow} (hlo : lo.OK) (kt : ℝ) {sl c H : ℝ} (hsl : 1 ≤ sl)
    (hc : 1 ≤ c) (hH : 1 ≤ H) : (legEntries_low lo kt sl c H).OK := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, -, a24⟩, h2⟩ := hlo.warm kt hc hH
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, hsl, a24⟩, h2⟩

/-- The comparison across a return with a larger constant. -/
theorem legEntries_jump_mono {l : ℕ} [NeZero l] {cg : Spatial.CellGrid l} {ρ₁ c c' : ℝ}
    {d ds : RespData l} (hds : ∀ a, 0 ≤ ds.mass a) (hc : c ≤ c')
    (h : legCompare_jump cg ρ₁ c d ds) : legCompare_jump cg ρ₁ c' d ds :=
  ⟨⟨fun I => (h.1.1 I).trans hc, fun f => (h.1.2 f).trans
    (mul_le_mul_of_nonneg_right hc (i9_form_nonneg cg hds f))⟩,
    fun x₀ y₀ Rr hR => (h.2 x₀ y₀ Rr hR).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))⟩

set_option maxHeartbeats 1000000 in
-- the constants of all legs are fixed in one chain
/-- (34.13) [trn:logs] on the leg before `t_s`, with the node bounds and the common event of §32,
from the local statement and the jump at `t_{s−1}`. -/
theorem trn_entries' (lo : TrnLow) (hlo : lo.OK)
    (hE : TransferRootStmt) : ForTrn' lo fun lo pr e M h => ∀ s, 1 ≤ s → s ≤ 500 →
    h.μ {ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ h.Arr lo pr e M s ω ∧
      ¬ h.Ent lo pr M s ω} ≤ h.small := by
  classical
  obtain ⟨hq, -, -, hκm, hκm4, hκp, hρ, hρ1, hqg0, hqg1, hCe, hb0, hbB, hcq, -, hCq, -, -, hD₂,
    hCF, -⟩ := id hlo.1
  have hκ : 0 < lo.κm ∧ lo.κm ≤ 1 / 4 ∧ 4 ≤ lo.κp := ⟨hκm, hκm4, hκp⟩
  have hκ' : 0 < lo.κm ∧ lo.κm ≤ lo.κp := ⟨hκm, by linarith⟩
  have hD : lo.pow = 91 + lo.CF := by unfold LowPar.pow; ring
  have hρ₁ : 0 < min lo.ρ₀ lo.κm := lt_min hρ hκm
  have hbB' : 0 < lo.b / (1 / 4) ∧ lo.b / (1 / 4) ≤ 1 / 4 * lo.B := ⟨by positivity, by linarith⟩
  obtain ⟨mlo, mhi, b', B', Cε, hm0, hm1, hb1, hb2, hCε, Rst, hRst, ND⟩ := legCompare_nodes lo.κm
    lo.κp (min lo.ρ₀ lo.κm) (max lo.Cm 0) (lo.b / (1 / 4)) (1 / 4 * lo.B)
    (fun _ => 1 / 4 * lo.Cent) hκ ⟨hρ₁, min_le_right _ _⟩ (le_max_right _ _) hbB'
  obtain ⟨Hc, hHc, Dj, Kt, hKt, LG⟩ := legReturns_leg lo.aH lo.pow lo.κm lo.κp mlo mhi b' B' Cε Rst
    (by linarith) hκ ⟨hm0, hm1⟩ ⟨hb1, hb2⟩ hCε hRst
  have hHc0 := hHc 0 (by simp)
  have hchi : 1 / 16 ≤ (max lo.Cm 0 + 1 / 4) ^ 2 := by nlinarith [le_max_right lo.Cm 0]
  have hchi' : 1 ≤ (max lo.Cm 0 + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2 := by nlinarith
  obtain ⟨Xo, OP⟩ := legStarts_pack hE lo.κm lo.κp (ordFailFloor_clo lo) (ordFailFloor_chi lo) hκ'
    ⟨lt_min (by positivity) (by unfold ordFailFloor_chi; linarith), min_le_right _ _⟩
    (min lo.ρ₀ lo.κm) (1 / 8) (2 * lo.D₂) hρ₁ (by norm_num) le_rfl (by linarith)
  obtain ⟨Xr, RP⟩ := legStarts_pack hE lo.κm lo.κp ((1 - 1 / 4) ^ 2 * lo.ρ₀ ^ 2)
    ((max lo.Cm 0 + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2) hκ' ⟨by positivity, by nlinarith⟩
    (min lo.ρ₀ lo.κm) (1 / 8) (2 * lo.D₂ + 4) hρ₁ (by norm_num) le_rfl (by linarith)
  have HB := (InLow.and (trn_run_low lo hlo) (trn_ranks' lo hlo)).and
    ((InLow.of_order (ord_row_order lo hlo)).and (InLow.of_order (trn_order lo hlo)))
  unfold ForTrn' InLow at *
  filter_upwards [HB, eventually_ge_atTop Kt] with kt HB hkt
  have hkt1 : 1 ≤ kt := hKt.trans hkt
  obtain ⟨c₀, hc₀, LG⟩ := LG kt hkt (1 / 8) (by norm_num) (by norm_num)
  filter_upwards [HB, eventually_ge_atTop (1 : ℝ)] with sl HB hsl
  filter_upwards [HB, eventually_ge_atTop c₀] with c HB hc
  have hc1 : 1 ≤ c := hc₀.trans hc
  obtain ⟨CX, hCX, LG⟩ := LG c hc
  obtain ⟨X0, hX0⟩ : ∃ X0 : ℝ, X0 = 1 + |Xo sl| + |Xr sl| + 4 * kt := ⟨_, rfl⟩
  have hX01 : 1 ≤ X0 := by rw [hX0]; linarith [abs_nonneg (Xo sl), abs_nonneg (Xr sl)]
  obtain ⟨Hp, hHp0, hHp60⟩ : ∃ Hp : ℕ → ℝ, Hp 0 = X0 ∧
      Hp 60 = max X0 (max (Dj 60 (Hc 0 + X0)) 0 * X0 / Hc 0) :=
    ⟨fun j => if j = 0 then X0 else max X0 (max (Dj 60 (Hc 0 + X0)) 0 * X0 / Hc 0), by simp,
        by simp⟩
  have hHp : ∀ j ∈ ({0, 60} : Finset ℕ), X0 ≤ Hp j := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [hHp0]
    · rw [hHp60]; exact le_max_left _ _
  obtain ⟨kL, LG⟩ := LG Hp fun j hj => by linarith [hHp j hj]
  obtain ⟨kZ, ZL⟩ := legStarts_zeroLog (1 / 8) c kt (by norm_num) hc1 lo.aH lo.κm lo.κp lo.ρ₀
    (2 * lo.D₂) lo.pow (1 / 4 * lo.qg) lo.Cent (Real.exp lo.Cent) lo.Cm (lo.b / (1 / 4))
    (1 / 4 * lo.B) mlo mhi b' B' Cε Rst (by linarith) hκ ⟨hρ, by linarith⟩
    ⟨by positivity, by linarith⟩ hbB' ⟨hm0, hm1⟩ ⟨hb1, hb2⟩ hCε hRst fun _ => 1 / 4 * lo.Cent
  filter_upwards [HB, eventually_ge_atTop (CX + 7)] with cx HB hcx
  unfold InOrder at *
  filter_upwards [HB, eventually_ge_atTop (600 + kL + kZ)] with k HB hk
  obtain ⟨δn, hδn, hδn1, H₀, hH₀, LG⟩ := LG k (by omega) (by omega)
  obtain ⟨C1z, ZL⟩ := ZL k (by omega) (by omega)
  filter_upwards [HB, eventually_ge_atTop sl] with H₁ HB hH₁
  have hH₁1 : 1 ≤ H₁ := hsl.trans hH₁
  obtain ⟨Wz, hWz1, hWz, ZL⟩ := ZL H₁ (by linarith)
  filter_upwards [HB, self_mem_nhdsWithin] with τ HB hτ
  filter_upwards [HB, self_mem_nhdsWithin] with α HB hα
  rw [Set.mem_Ioi] at hτ hα
  obtain ⟨κz, hκz⟩ : ∃ κz, κz = Real.log (2 * max (Real.exp lo.Cent) 1) := ⟨_, rfl⟩
  filter_upwards [HB, eventually_ge_atTop H₀, eventually_ge_atTop H₁,
    eventually_ge_atTop (35 * (4 + lo.Cent + |κz|))] with H₂ HB hH₂ hH₂1 hH₂z
  have hH₂p : 1 ≤ H₂ := hH₀.trans hH₂
  obtain ⟨C₀o, Co, so, moo, Xo', δo, hC₀o, hCo, hso, hδo, OP⟩ := OP k (by omega) (srcOf sl H₁)
    (srcOf_mono hH₁) (srcOf_one hsl hH₁) H₂ H₂ (by linarith) (by linarith)
  obtain ⟨δs, hδs, SP⟩ := legStarts_same lo.κm lo.κp (kt + H₂) hκ' (by linarith) k (by omega)
  filter_upwards [HB, eventually_ge_atTop sl] with Hs HB hHs
  obtain ⟨C₀r, Cr, sr, mor, Xr', δr, hC₀r, hCr, hsr, hδr, RP⟩ := RP k (by omega) (srcOf sl Hs)
    (srcOf_mono hHs) (srcOf_one hsl hHs) (kt + H₂) H₂ (by linarith) (by linarith)
  obtain ⟨Hx, hHx⟩ : ∃ Hx, Hx = |Xo'| + |Xr'| + 4 * kt + max (Dj 120 (Hc 0 + X0)) 0 * X0 / Hc 0 :=
    ⟨_, rfl⟩
  have hHxr : 0 ≤ max (Dj 120 (Hc 0 + X0)) 0 * X0 / Hc 0 := by positivity
  obtain ⟨WL, hWL1, hWL, δL, hδL, LG⟩ := LG H₂ hH₂ Hx (by rw [hHx]; positivity)
  obtain ⟨δk, hδk, hδk1⟩ := legCompare_small [δL, δo, δs, δr] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hδL, hδo, hδs, hδr⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hδk1
  obtain ⟨lamOp, lamA, hl0, hl1, hlA, A0, hA0, LG⟩ := LG δk hδk hδk1.1
  obtain ⟨Cno, Apo, OP⟩ := OP δk δn lamOp hδk hδk1.2.1 hδn hδn1 hl0 hl1
  obtain ⟨Cns, Aps, SP⟩ := SP δk δn lamOp hδk hδk1.2.2.1 hδn hδn1 hl0
  obtain ⟨Cnr, Apr, RP⟩ := RP δk δn lamOp hδk hδk1.2.2.2 hδn hδn1 hl0 hl1
  obtain ⟨ApL, hApL, LG⟩ := LG (max Cno (max Cns Cnr))
  obtain ⟨C, T₀, cvL, hC, hcvL, AFL, LG⟩ := LG (max ApL (max Apo (max Aps Apr))) (le_max_left _ _)
  obtain ⟨Cz, cvz, hCz, hcvz, AFz, ZL⟩ := ZL ⟨1 / 8, c, H₂, kt, c⟩ rfl rfl rfl rfl hH₂p
  obtain ⟨cpn, δj, hcpn, hδj, AFn, ND⟩ := ND (Wz ∪ WL) (Finset.mem_union_left _ hWz1)
    (fun w hw => (Finset.mem_union.1 hw).elim (hWz w) (hWL w)) ⟨1 / 8, c, H₂, kt, c⟩
    ⟨by norm_num, by norm_num, hc1, hH₂p⟩ lo.aH lo.pow (by linarith)
  filter_upwards [HB, eventually_ge_atTop (max (62 * (|C1z| + lo.Cent)) (max (3 * C₀o / α) 2))] with
      C₁ HB hC₁
  simp only [max_le_iff] at hC₁
  filter_upwards [HB] with D₁ HB
  filter_upwards [HB, eventually_ge_atTop (204 : ℝ)] with Rs HB hRs
  filter_upwards [HB, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 200 by norm_num)] with c₂ HB hc₂
  filter_upwards [HB, Ioc_mem_nhdsGT (show (0 : ℝ) < min (c₂ / 200) (1 / 40000) from
    lt_min (by linarith [hc₂.1]) (by norm_num))] with c₃ HB hc₃
  filter_upwards [HB, eventually_ge_atTop (lo.Cq + 1), eventually_ge_atTop (1000 + 4 * C)]
    with H₃ HB hH₃q hH₃C
  intro e he
  have HB := HB e he
  filter_upwards [HB, Ioc_mem_nhdsGT
      (show (0 : ℝ) < min (min (1 / 8) cvL) (min (min cvz cpn) δj) from
    lt_min (lt_min (by norm_num) hcvL) (lt_min (lt_min hcvz hcpn) hδj))] with cv HB hcv
  filter_upwards [HB, eventually_ge_atTop (max AFL (max AFz AFn))] with AF HB hAF
  simp only [max_le_iff] at hAF
  obtain ⟨NL, LG⟩ := LG AF hAF.1
  obtain ⟨Nz, ZL⟩ := ZL AF hAF.2.1
  obtain ⟨Nn, ND⟩ := ND AF hAF.2.2
  filter_upwards [HB, eventually_ge_atTop (max NL (max Nz Nn))] with N0 HB hN0
  simp only [max_le_iff] at hN0
  obtain ⟨pr, hpr⟩ : ∃ pr : CenPar, pr =
      ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ :=
    ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc, Cc = max Co Cr := ⟨_, rfl⟩
  have hCc0 : 0 < Cc := hCc ▸ lt_max_of_lt_left hCo
  have hH₃1 : 1 ≤ H₃ := by linarith
  have hc₃0 : 0 < c₃ := hc₃.1
  have hlogt := Real.tendsto_log_atTop
  filter_upwards [HB, legStarts_rows pr (B := H₃) (C := max 1 (max C Cz)) hH₃1 (le_max_left _ _)
      (by rw [hpr]; change 1 < C₁; linarith) (by rw [hpr]; exact hRs),
    trn_charges pr (B := H₃) (C := H₃) (δ := min (δj / (4 * Cc)) (min so sr / 2))
      (by rw [hpr]; change 1 < C₁; linarith) (by rw [hpr]; change 1 < Rs; linarith)
      (by rw [hpr]; exact hτ) hH₃1 hH₃1 (by positivity),
    trn_transfer_rows k C₀r sr mor c₂ c₃ H₃ C₁ Rs (by linarith) (by linarith) hC₀r hsr hc₂.1 hc₃0
      (hc₃.2.trans (min_le_left _ _)) hH₃1,
    trn_rows (C₁ := C₁) (Rs := Rs) (c₃ := c₃) (d₁ := 1) (B := H₃) (δ := c₃ / (200 + 10 * lo.D₂))
      (by linarith) (by linarith) hc₃0 one_pos hH₃1 (by positivity),
    hlogt.eventually_ge_atTop (|T₀| + |moo| + |mor| + Real.log (10 ^ 12 * (kt + H₂)) + 8 * H₃)]
    with M HM m1 m2 m3 m4 m5
  rw [← hpr] at HM ⊢
  intro h ok s hs1 hs5
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩ : pr.k = k ∧
      pr.H₁ = H₁ ∧ pr.τ = τ ∧ pr.α = α ∧ pr.H₂ = H₂ ∧ pr.Hs = Hs ∧ pr.C₁ = C₁ ∧ pr.D₁ = D₁ ∧
      pr.Rs = Rs ∧ pr.c₂ = c₂ ∧ pr.c₃ = c₃ ∧ pr.H₃ = H₃ ∧ pr.cv = cv ∧ pr.AF = AF ∧ pr.N0 = N0 := by
    rw [hpr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hpr
  subst p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
  obtain ⟨⟨run, rank⟩, row, ⟨-, -, -, hτ1, -, hα1, -⟩, -⟩ := HM
  replace run := run h ok
  replace rank := rank h ok
  have hlo₁ := legEntries_low_ok hlo kt hsl hc1 hH₂p
  have ok₁ : h.OK (legEntries_low lo kt sl c pr.H₂) pr e M := { ok with }
  have row₁ : OrdFailFloor_Row (legEntries_low lo kt sl c pr.H₂) pr M := { row with }
  have hr : TrnRange pr.H₃ M (h.K M) (pVol h.L) := by
    obtain ⟨r1, r2, r3, r4, r5⟩ := ok.range.1
    have hM0 : 0 ≤ M := by linarith [row.h8]
    have hK0 : 0 ≤ h.K M := (mul_nonneg_iff_of_pos_left (by linarith : 0 < lo.Cq + 1)).1
      ((div_nonneg hM0 (by linarith : 0 ≤ Real.log M)).trans r2)
    exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_right hH₃q hK0),
      r3.trans (mul_le_mul_of_nonneg_right hH₃q hM0), r4,
      r5.trans (mul_le_mul_of_nonneg_right hH₃q hM0)⟩
  obtain ⟨hH2, R1, R0⟩ := m1 _ _ hr
  obtain ⟨hch0, hch⟩ := m2 _ _ hr
  have hΛ := row.hlog
  have hC₁0 : 1 < pr.C₁ := by linarith
  obtain ⟨T, hTd⟩ : ∃ T : ℕ → ℝ, T = tN h.R := ⟨_, rfl⟩
  have hTn : ∀ p, 1 ≤ p → p ≤ lvJ pr M + 500 → T p = lvT pr M p := by rw [hTd]; exact ok.nodes.1
  -- the times of the legs
  have F1 : ∀ p, 1 ≤ p → p ≤ lvJ pr M + 499 → pr.C₁ * Real.log M ≤ T p ∧ 204 * T p ≤ T (p + 1) ∧
      T (p + 1) ≤ lastTime M ∧ max 1 (max C Cz) * (√(1 + T (p + 1)) + T (p + 1) * √(1 / h.K M) +
        Real.log (2 + T (p + 1))) ≤ T p := fun p h1 h2 => by
    rw [hTn p h1 (by omega), hTn (p + 1) (by omega) (by omega)]
    exact R1 p h1 h2
  have hT1 : T 1 = pr.C₁ * Real.log M := by
    rw [hTn 1 le_rfl (by omega), show lvT pr M 1 = levelTime pr.C₁ pr.Rs M 1 from
      ite_eq_left (by omega)]
    simp [levelTime]
  have hF11 := F1 1 le_rfl (by omega)
  have hCΛ : Real.log M ≤ pr.C₁ * Real.log M := le_mul_of_one_le_left (by linarith) hC₁0.le
  obtain ⟨-, -, hKM, hK1, hlK0, hlK, -, hT100, -, -, -⟩ := legStarts_scale hlo₁ row₁ ok₁ hT1.ge
    (by linarith)
  have hK0 : 0 < h.K M := by linarith
  have hvol := ok.vol
  have hT0 := ok.start
  have hT0' := ok.startLate
  rw [← hTd] at hT0 hT0'
  have hpT : ∀ p, 1 ≤ p → p ≤ lvJ pr M + 499 → T (p + 1) ≤ pVol h.L / 100 := fun p h1 h2 => by
    linarith [(F1 p h1 h2).2.2.1]
  have hTp1 : ∀ p, 1 ≤ p → p ≤ lvJ pr M + 500 → (p : ℝ) ≤ T p := by
    intro p h1
    induction p, h1 using Nat.le_induction with
    | base => intro _; push_cast; linarith
    | succ p hp ih =>
      intro h2
      have := ih (by omega)
      push_cast
      linarith [(F1 p hp (by omega)).2.1, (F1 p hp (by omega)).1]
  -- the side of the torus
  have hL0 : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
  have hpv : pVol h.L = 1 + 2 * Real.log h.L := by
    unfold pVol
    rw [Real.log_pow]
    norm_num
  have hlL : 49 * Real.log M ≤ Real.log h.L := by linarith
  have hL32 : (32 : ℝ) ≤ h.L := by
    have := Real.add_one_le_exp (Real.log h.L)
    rw [Real.exp_log hL0] at this
    linarith
  have hKL : h.K M ≤ h.L := (Real.log_le_log_iff hK0 hL0).1 (by linarith)
  have hexpL : ∀ x, x ≤ pVol h.L - 1 → Real.exp x ≤ (h.L : ℝ) ^ 2 := fun x hx => by
    rw [← Real.exp_log (pow_pos hL0 2), Real.log_pow]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  -- the legs
  have hγ : ∀ p, (h.R.leg p).γ = 1 / h.K M := fun p => (ok.coh.2.2.1 p).2.1.trans ok.scale.2
  have hγi : 1 / (1 / h.K M) = h.K M := one_div_one_div _
  have ht : ∀ p m, (h.R.leg p).t m = gridTime (h.R.leg 0).g (h.R.ret p + m) := fun p m => by
    unfold Run.t
    rw [(ok.coh.2.2.1 p).2.2.2.1, ok.coh.2.1 p]
  have hret : ∀ p, h.R.ret p < h.R.ret (p + 1) := fun p => ok.coh.1 (Nat.lt_succ_self _)
  have ht0 : ∀ p, (h.R.leg p).t 0 = T p := fun p => by rw [ht, hTd]; rfl
  have htN : ∀ p, (h.R.leg p).t (h.R.ret (p + 1) - h.R.ret p) = T (p + 1) := fun p => by
    rw [ht, Nat.add_sub_cancel' (hret p).le, hTd]; rfl
  have htb : ∀ p, ∀ j ≤ h.R.ret (p + 1) - h.R.ret p, T p ≤ (h.R.leg p).t j ∧
      (h.R.leg p).t j ≤ T (p + 1) := fun p j hj => by
    rw [← ht0, ← htN]
    exact ⟨chain_time_mono _ (by omega), chain_time_mono _ (by omega)⟩
  have hrn : ∀ p, p ≤ lvJ pr M + 500 → h.R.ret p < h.n := fun p hp =>
    (ok.coh.1.monotone hp).trans_lt ok.nodes.2
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hq8 : (lo.warm kt c pr.H₂).gp = ⟨1 / 8, c, pr.H₂, kt, c⟩ := by rw [← hq]; rfl
  rw [hq8] at hH
  -- the exponents
  have hθ : ∀ p, 0 < lvθ pr M p ∧ lvθ pr M p ≤ 1 / 40000 := fun p => by
    unfold lvθ
    split_ifs
    · exact ⟨hτ, hτ1.trans (min_le_left _ _)⟩
    · have h1 : roundA M (p - lvJ pr M) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (Real.one_le_rpow (by linarith [row.h8]) (by norm_num)) (neg_nonpos.2 (by positivity))
      have h0 : 0 < roundA M (p - lvJ pr M) :=
        Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by linarith [row.h8]) _) _
      exact ⟨mul_pos hc₃0 h0, (mul_le_of_le_one_right hc₃0.le h1).trans
        (hc₃.2.trans (min_le_right _ _))⟩
  have hTΛ : ∀ p, p ≤ lvJ pr M + 499 → Real.log M ≤ T p := fun p hp => by
    rcases Nat.eq_zero_or_pos p with rfl | h1
    · exact hT0.1
    · exact hCΛ.trans (F1 p h1 hp).1
  have hθT : ∀ p, p ≤ lvJ pr M + 499 → 0 ≤ lvθ pr M p * T p ∧ lvθ pr M p * T p ≤ T p / 40000 :=
    fun p hp => ⟨mul_nonneg (hθ p).1.le (by linarith [hTΛ p hp]), by
      linarith [mul_le_mul_of_nonneg_right (hθ p).2 (by linarith [hTΛ p hp] : 0 ≤ T p)]⟩
  have hrow0 : ∀ x, 0 ≤ x → 0 ≤ √(1 + x) + x * √(1 / h.K M) + Real.log (2 + x) := fun x hx =>
    add_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have F2 : ∀ p, 1 ≤ p → p ≤ lvJ pr M + 499 → C * (√(1 + T (p + 1)) + T (p + 1) *
      √(1 / h.K M) + Real.log (2 + T (p + 1))) ≤ T p := fun p h1 h2 =>
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (hrow0 _ (by
      linarith [(F1 p h1 h2).1, (F1 p h1 h2).2.1]))).trans (F1 p h1 h2).2.2.2
  -- the starts
  obtain ⟨i', hi'⟩ : ∃ i' : ℕ → ℝ, i' = fun p => 22 * (lvθ pr M p * T p) + Real.log (h.K M) :=
    ⟨_, rfl⟩
  obtain ⟨St, hSt⟩ : ∃ St : ℕ → Set h.Ω, St = fun p => legStarts_start (h.R.leg p)
      (legSched pr.k δk δn 2 (T p) A0 (max ApL (max Apo (max Aps Apr))) lamA lamOp) Hc
      (Function.update Hp 120 Hx) ((h.L : ℝ) ^ 2) (max Cno (max Cns Cnr)) (T p) (i' p)
      (7 * (lvθ pr M p * T p)) pr.k := ⟨_, rfl⟩
  have hceil : ∀ i, ∀ j ∈ ({60, 120} : Finset ℕ), ∀ s, 2 * Hc 0 < ceilH (Hc 0) (Hp 0) i s →
      Dj j (Hc 0 + Hp 0) ≤ ceilH (Hc j) (Function.update Hp 120 Hx j) i s := by
    intro i j hj s hs
    rw [hHp0] at hs ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [Function.update_of_ne (by norm_num), hHp60]
      exact legReturns_ceil hHc0 (by linarith) (hHc 60 (by simp)).le (le_max_right _ _) _ _ hs
    · rw [Function.update_self]
      exact legReturns_ceil hHc0 (by linarith) (hHc 120 (by simp)).le (by
        rw [hHx]; linarith [abs_nonneg Xo', abs_nonneg Xr']) _ _ hs
  have hcv' : ∀ x, pr.cv ≤ x → pVol h.L ≤ x * h.K M := fun x hx =>
    hvol.1.trans (mul_le_mul_of_nonneg_right hx hK0.le)
  obtain ⟨⟨hcv1, hcv2⟩, ⟨hcv3, hcv4⟩, hcv5⟩ : (pr.cv ≤ 1 / 8 ∧ pr.cv ≤ cvL) ∧
      (pr.cv ≤ cvz ∧ pr.cv ≤ cpn) ∧ pr.cv ≤ δj := by
    have := hcv.2
    simpa only [le_min_iff] using this
  have E1 : ∀ p, 1 ≤ p → p ≤ lvJ pr M + 499 → CondFail h.L h.μ (St p) {ω | legReturns_reach
      (h.R.leg p) (1 / 8) lo.κm lo.κp mlo mhi b' B' Cε Rst WL (h.R.ret (p + 1) - h.R.ret p) ω ∧
      ¬ ∀ j ≤ h.R.ret (p + 1) - h.R.ret p, legReturns_good (h.R.leg p) lo.κm lo.κp kt pr.H₂ C CX
        (T p) (i' p) (7 * (lvθ pr M p * T p)) (4 * pr.k) (h.Gl p) ω j} (lo.pow - 3) := by
    intro p h1 h2
    have f1 := F1 p h1 h2
    have f2 := hTΛ p h2
    have f3 := hθT p h2
    refine LG h.L h.n h.Ωs h.P (h.R.leg p) Ng (T p) (i' p) _ _ (h.Gl p) (St p) hL32
      (legReturns_runHyps_mono (hH p) hN0.1) ?_ ?_ (ht0 p) ?_ ?_ ?_ ?_ ?_ ?_ (fun j => ?_)
      (hceil (T p)) ?_ fun ω hω => ?_
    · rw [hγ, div_div_eq_mul_div, div_one]; exact hcv' _ hcv2
    · rw [ok.coh.2.1, Nat.add_sub_cancel' (hret p).le]; exact hrn _ (by omega)
    · rw [hγ, hγi]; linarith [mul_le_mul_of_nonneg_right hC₁.2.2 (by linarith : 0 ≤ Real.log M)]
    · rw [hγ, hγi, hi']; dsimp only; linarith
    · linarith [le_abs_self T₀, abs_nonneg moo, abs_nonneg mor, Real.log_nonneg
        (show 1 ≤ 10 ^ 12 * (kt + pr.H₂) by linarith)]
    · rw [htN]; linarith
    · rw [htN]; exact hpT p h1 h2
    · rw [htN, hγ]
      have g1 : Real.log 4 ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
      have g2 := legReturns_log_mono (i' := i' p) (γ := 1 / h.K M) hC.le
        (by linarith : 0 ≤ T (p + 1) - T p) (by linarith : _ ≤ T (p + 1))
      refine g2.trans ?_
      unfold legReturns_log
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, hi']
      push_cast
      linarith [F2 p h1 h2]
    · rw [hγ, hγi, ht]; exact ok.sched.2 p j
    · rw [hSt]; exact legStarts_start_meas _ _ _ _ _ _ _ (hH p) _ _ _ _ _ _ _ _ _ (ht0 p)
    · rw [hSt] at hω; exact ⟨hω.2.1, hω.2.2.1, hω.2.2.2⟩
  -- the comparisons
  obtain ⟨rk, hrk⟩ : ∃ rk : ℕ → ℕ, rk = fun p =>
      ⌈Cc * (2 * charge pr.H₃ pr M (h.K M) (p + 1))⌉₊ := ⟨_, rfl⟩
  have hsum : (∑ i ∈ Finset.range h.R.J, (rk i : ℝ)) * (h.R.leg 0).γ ≤ δj := by
    have a1 : ∀ i ∈ Finset.range h.R.J, (rk i : ℝ) ≤
        Cc * (2 * charge pr.H₃ pr M (h.K M) (i + 1)) + 1 := fun i _ => by
      rw [hrk]
      exact (Nat.ceil_lt_add_one (by have := hch0 (i + 1); positivity)).le
    have a2 := Finset.sum_le_sum a1
    have a3 : ∑ i ∈ Finset.range h.R.J, charge pr.H₃ pr M (h.K M) (i + 1) ≤
        δj / (4 * Cc) * h.K M := by
      refine le_trans ?_ (hch.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hK0.le))
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
        show h.R.J = lvJ pr M + 500 from ok.comp.1]
      exact (Finset.sum_congr rfl fun i _ => by rw [add_comm]).le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ok.comp.1] at a2
    have a4 := hTp1 (lvJ pr M + 500) (by omega) le_rfl
    have a5 := hpT (lvJ pr M + 499) (by omega) le_rfl
    have a6 := hcv' _ hcv5
    rw [ok.comp.1] at a3 ⊢
    have a7 := mul_le_mul_of_nonneg_left a3 hCc0.le
    rw [show Cc * (δj / (4 * Cc) * h.K M) = δj / 4 * h.K M by field_simp] at a7
    push_cast at a2 a4
    rw [hγ, mul_one_div, div_le_iff₀ hK0]
    linarith
  obtain ⟨cg, hcg⟩ : ∃ cg : ℕ → Spatial.CellGrid h.L, cg = fun p => if p ≤ lvJ pr M then h.cg p else
      gridOf h.L (Spatial.ellAt (h.K M) (T p)) := ⟨_, rfl⟩
  have hcgc : ∀ p, (cg p).Comparable lo.κm lo.κp (Spatial.ellAt (h.K M) (T p)) := fun p => by
    rw [hcg]
    dsimp only
    split_ifs
    · rw [hTd]; exact (ok.cells p).1
    · refine (gridOf_ok h.L (hK1.trans (le_mul_of_one_le_right hK0.le (Real.one_le_exp ?_))) hκm4
        hκp).1
      rw [hTd]; exact div_nonneg (chain_time_nonneg _ _) zero_le_two
  have hent := ok.entrance
  have E0 : CondFail h.L h.μ h.warm {ω | ∃ p < h.R.J, h.R.ret (p + 1) - h.R.ret 0 ≤ h.R.uStop ω ∧
      (∀ i < p, legCompare_jump (cg (i + 1)) (min lo.ρ₀ lo.κm) ((rk i : ℝ) * (h.R.leg 0).γ)
        (h.R.datAt ω i (h.R.ret (i + 1))) (h.R.datAt ω (i + 1) (h.R.ret (i + 1)))) ∧
      ∃ j ≤ h.R.ret (p + 1) - h.R.ret p, ¬ legCompare_trkAt (h.R.leg p) lo.κm lo.κp mlo mhi b' B'
        Cε Rst (Wz ∪ WL) j ω} (lo.pow - 3) := ND h.L h.n h.Ωs h.P h.R Ng (T 0) (1 / 4 * lo.qg)
            lo.Cent
    (Real.exp lo.Cent) 1 lo.ρ₀ rk cg h.G0 h.ms h.warm ok.coh
    (fun p => legReturns_runHyps_mono (hH p) hN0.2.2) (fun a b h1 h2 h3 => by
      have g1 := chain_time_mono (h.R.leg 0).g (ok.coh.1.monotone h2)
      have g2 := F1 a h1 (by rw [ok.comp.1] at h3; omega)
      rw [hTd] at g2
      change 1 ≤ tN h.R b - tN h.R a
      change tN h.R (a + 1) ≤ tN h.R b at g1
      linarith) (by
      have g1 := hTp1 (lvJ pr M + 500) (by omega) le_rfl
      have g2 := hpT (lvJ pr M + 499) (by omega) le_rfl
      have g3 := Real.add_one_le_exp (pVol h.L - 1)
      have g4 := hexpL _ (le_refl (pVol h.L - 1))
      rw [ok.comp.1]
      push_cast at g1 ⊢
      linarith) (by
      rw [hγ, hγi, ok.comp.1]
      have := hTΛ (lvJ pr M + 499) le_rfl
      change _ ≤ tN h.R (lvJ pr M + 499 + 1)
      rw [← hTd]
      linarith [(F1 (lvJ pr M + 499) (by omega) le_rfl).2.1])
    (by rw [ok.comp.1]; have := hpT _ (by omega) (le_refl (lvJ pr M + 499)); rwa [hTd] at this)
        (by rwa [hγ, hγi])
    (by rw [hγ, mul_one_div, div_le_iff₀ hK0]; exact hcv' _ hcv4) hsum
    (fun p _ _ => by rw [hγ, hγi]; have := hcgc p; rwa [hTd] at this) ok.warmData.2.2 le_rfl
    fun ω hω => by
      obtain ⟨⟨a1, a2, ⟨a3, a4, a5⟩, a6⟩, -, a7, -⟩ := hent ω hω
      rw [hTd]
      exact ⟨⟨a1, a2, ⟨a3.trans (le_max_left _ _), a4, fun x y R hR => (a5 x y R hR).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩, a6⟩,
        fun a => (a7 a).trans (by linarith)⟩
  have Ez : CondFail h.L h.μ h.warm {ω | (∀ j ≤ h.R.ret 1 - h.R.ret 0, (((h.R.leg 0).st ω j).1 =
      true ∧ ((h.R.leg 0).st ω j).2 ∈ (h.R.leg 0).guard ω ((h.R.leg 0).k₀ + j)) ∧
        legCompare_trkAt (h.R.leg 0) lo.κm lo.κp mlo mhi b' B' Cε Rst Wz j ω) ∧
      ¬ ∀ j ≤ h.R.ret 1 - h.R.ret 0, LogCapLe ((h.R.leg 0).dat ω j) (legReturns_log Cz
        ((2 + max lo.Cent 0) * T 0 + Real.log (2 * max (Real.exp lo.Cent) 1))
        ((h.R.leg 0).t j - T 0) (h.R.leg 0).γ)} (lo.pow - 2) := ZL h.L h.n h.Ωs h.P (h.R.leg 0) Ng
            (T 0) h.R.ret h.G0
    h.ms h.warm hL32 ok.coh.1 (ok.coh.2.1 0) (legReturns_runHyps_mono (hH 0) hN0.2.1)
    (by rw [hγ, hγi]; exact ok.hop 0) (by rw [hTd]; rfl) (hrn 1 (by omega)) (by
      change _ ≤ tN h.R 1
      rw [← hTd, hT1]
      have g1 := mul_le_mul_of_nonneg_right (le_abs_self C1z) (by linarith : 0 ≤ 1 + T 0)
      have g2 := mul_le_mul_of_nonneg_left (by linarith : 1 + T 0 ≤ 62 * Real.log M)
          (abs_nonneg C1z)
      have g3 := mul_le_mul_of_nonneg_right hC₁.1 (by linarith : 0 ≤ Real.log M)
      linarith [mul_nonneg hCe (by linarith : 0 ≤ Real.log M)])
    (by rw [hγ, hγi]; linarith) (by change tN h.R 1 ≤ _; rw [← hTd]; exact hT100)
    (by rwa [hγ, hγi]) (by rw [hγ, mul_one_div, div_le_iff₀ hK0]; exact hcv' _ hcv3)
    (by
      rw [← Real.exp_add]
      refine hexpL _ ?_
      have g3 := mul_le_mul_of_nonneg_right hC₁.1 (by linarith : 0 ≤ Real.log M)
      linarith [mul_nonneg (abs_nonneg C1z) (by linarith : 0 ≤ Real.log M),
        mul_le_mul_of_nonneg_left (by linarith : 1 + T 0 ≤ 62 * Real.log M) hCe])
    (by rw [ok.coh.2.1]; exact ok.warmData.2.2) fun ω hω => by
      have g1 := hent ω hω
      unfold LegRun.datAt at g1
      rw [Nat.sub_self] at g1
      obtain ⟨⟨a1, a2, ⟨a3, a4, a5⟩, a6⟩, a8, a7, -⟩ := g1
      rw [hTd]
      exact ⟨⟨a1, a2, ⟨a3, a4, fun x y R hR => (a5 x y R hR).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩, a6⟩, a8,
        fun a => (a7 a).trans (by linarith)⟩
  have hL2 : 1 ≤ (h.L : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  clear hqg0 hqg1 hb0 hbB hchi hchi' hm0 hm1 hb1 hb2 hCε hδn hδn1 hδk hl0 hl1 hcvL hcvz hcpn hsum
    hcv2 hcv3 hcv4 hcv5 hc₀ hc hkt hbB' hρ₁ hκ hκ' hδo hδs hδr hδL hH₀ hN0 hAF hceil
  have : IsProbabilityMeasure h.μ := by unfold CenHost.μ gridMeasure; infer_instance
  refine legEntries_prob (n := lvJ pr M + 499) (by
      have g1 := hTp1 (lvJ pr M + 500) (by omega) le_rfl
      have g2 := hpT (lvJ pr M + 499) (by omega) le_rfl
      have g3 := Real.add_one_le_exp (pVol h.L - 1)
      have g4 := hexpL _ (le_refl (pVol h.L - 1))
      push_cast at g1 ⊢
      linarith) (by linarith : 88 ≤ lo.pow - 3) run E0
    (legCompare_condFail_exp hL2 (by linarith) Ez) E1 ?_
  rintro ω ⟨⟨hw, -, hord, -, hpre⟩, hprev, harr, hnent⟩
  by_contra hcon
  simp only [not_or, not_exists, not_and] at hcon
  obtain ⟨n1, n2, n3, n4⟩ := hcon
  clear E1 E0 Ez run m1 m2 hlogt hpv hlL hL2 hKL hT0' hF11 hrn hCF hD hvol hcv hρ1 hT100
  obtain ⟨I, hI⟩ : ∃ I, I + 1 = lvJ pr M + s := ⟨lvJ pr M + s - 1, by omega⟩
  have hreach : ∀ p ≤ I, h.Reach ω (p + 1) := fun p hp =>
    (Nat.sub_le_sub_right (ok.coh.1.monotone (by omega)) _).trans harr.1
  have hal := ord_alive ok (i := I) (by omega) (hreach I le_rfl)
  obtain ⟨hg1, hg2⟩ := ord_alive_guard h.R ok.coh.1 hal
  unfold legLen at hg1 hg2
  have hg0 : ∀ p ≤ I, ∀ j < h.R.ret (p + 1) - h.R.ret p, ((h.R.leg p).st ω j).1 = true ∧
      ((h.R.leg p).st ω j).2 ∈ (h.R.leg p).guard ω ((h.R.leg p).k₀ + j) := fun p hp j hj => by
    rcases hp.lt_or_eq with h1 | rfl
    · exact hg1 p h1 j hj.le
    · exact hg2 j hj
  have hUS : ∀ s', 1 ≤ s' → s' ≤ s → h.UnifS (legEntries_low lo kt sl c pr.H₂) pr M s' ω :=
    fun s' h1 h2 => by
      rcases h2.lt_or_eq with h3 | rfl
      · exact (hprev s' h1 h3).1.2.1
      · exact harr.2.1
  have hgap : ∀ p ≤ I, OpNormLe (analyticQ (h.dR ω (p + 1)).G (h.dR ω (p + 1)).β) (1 / 8) := by
    intro p hp
    rw [← hq]
    rcases Nat.lt_or_ge (lvJ pr M) (p + 1) with h1 | h1
    · have h2 := (hUS (p + 1 - lvJ pr M) (by omega) (by omega)).2.1.1
      rwa [show lvJ pr M + (p + 1 - lvJ pr M) = p + 1 by omega] at h2
    · exact (hord (p + 1) (Finset.mem_Icc.2 ⟨by omega, h1⟩)).2.1.2.1.1
  -- one leg after its start
  obtain ⟨Jm, hJm⟩ : ∃ Jm : ℕ → Prop, Jm = fun p => legCompare_jump (cg (p + 1))
      (min lo.ρ₀ lo.κm) ((rk p : ℝ) * (h.R.leg 0).γ) (h.R.datAt ω p (h.R.ret (p + 1)))
      (h.R.datAt ω (p + 1) (h.R.ret (p + 1))) := ⟨_, rfl⟩
  have htrk : ∀ p ≤ I, (∀ i < p, Jm i) → ∀ j ≤ h.R.ret (p + 1) - h.R.ret p,
      legCompare_trkAt (h.R.leg p) lo.κm lo.κp mlo mhi b' B' Cε Rst (Wz ∪ WL) j ω := by
    intro p hp hj
    by_contra hc
    push Not at hc
    rw [hJm] at hj
    exact n2 ⟨hw, p, by rw [ok.comp.1]; omega, hreach p hp, hj, hc⟩
  have hW : ∀ {W : Finset ℝ} {p j}, W ⊆ Wz ∪ WL → legCompare_trkAt (h.R.leg p) lo.κm lo.κp mlo mhi
      b' B' Cε Rst (Wz ∪ WL) j ω → legCompare_trkAt (h.R.leg p) lo.κm lo.κp mlo mhi b' B' Cε Rst W j
        ω := fun hW ht G hG => ⟨(ht G hG).1, fun w hw => (ht G hG).2 w (hW hw)⟩
  have hgood : ∀ p, 1 ≤ p → p ≤ I → ω ∈ St p → (∀ i < p, Jm i) →
      ∀ j ≤ h.R.ret (p + 1) - h.R.ret p, legReturns_good (h.R.leg p) lo.κm lo.κp kt pr.H₂ C CX
        (T p) (i' p) (7 * (lvθ pr M p * T p)) (4 * pr.k) (h.Gl p) ω j := by
    intro p h1 h2 h3 h4
    by_contra hc
    refine n4 p ⟨h1, by omega⟩ ⟨h3, ⟨hg0 p h2, hal p h2 _ (hret p).le ?_, fun j hj =>
      hW Finset.subset_union_right (htrk p h2 h4 j hj), hgap p h2⟩, hc⟩
    split_ifs
    · omega
    · exact le_min le_rfl (ok.coh.1.monotone (by omega))
  have hlogT : ∀ p s', p + 1 = lvJ pr M + s' → 1 ≤ s' → s' ≤ 500 →
      ∀ j ≤ h.R.ret (p + 1) - h.R.ret p,
      legReturns_log C (i' p) ((h.R.leg p).t j - T p) (h.R.leg p).γ ≤
        logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) s' ∧
      0 ≤ stL pr.c₃ pr.C₁ pr.Rs M s' ∧ lvθ pr M p * T p ≤ stL pr.c₃ pr.C₁ pr.Rs M s' := by
    intro p s' h1 h2 h3 j hj
    have f1 := hTΛ p (by omega)
    have f3 := hθT p (by omega)
    have f4 : lvθ pr M p * T p ≤ stL pr.c₃ pr.C₁ pr.Rs M s' := by
      rcases h2.eq_or_lt with rfl | h4
      · obtain rfl : p = lvJ pr M := by omega
        have : stL pr.c₃ pr.C₁ pr.Rs M 1 = T (lvJ pr M) := by
          rw [hTn _ (by omega) (by omega)]
          exact (ite_eq_left le_rfl).trans (ite_eq_left le_rfl).symm
        linarith
      · rw [hTn _ (by omega) (by omega)]
        unfold lvθ lvT stL
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          show p - lvJ pr M = s' - 1 by omega]
    refine ⟨?_, f3.1.trans f4, f4⟩
    have hb := htb p j hj
    have hx : roundTime pr.C₁ pr.Rs M s' = T (p + 1) := by
      rw [hTn _ (by omega) (by omega)]
      unfold lvT
      rw [ite_eq_right (by omega), show p + 1 - lvJ pr M = s' by omega]
    have hx0 : 0 ≤ T (p + 1) := by linarith
    refine (legReturns_log_mono hC.le (by linarith) (by linarith : _ ≤ T (p + 1))).trans ?_
    unfold legReturns_log logT
    rw [hγ, hx, hi', Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
    dsimp only
    have g1 := legEntries_log_le hx0
    have g2 : √(1 + T (p + 1)) ≤ 1 + √(T (p + 1)) := by
      rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt hx0]
      linarith [Real.sqrt_nonneg (T (p + 1))]
    have g3 : 0 ≤ T (p + 1) / √(h.K M) := by positivity
    have g4 : C * (√(1 + T (p + 1)) + T (p + 1) / √(h.K M) + Real.log (2 + T (p + 1))) ≤
        C * (4 * (1 + √(T (p + 1)) + T (p + 1) / √(h.K M))) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    have g5 := mul_le_mul_of_nonneg_right hH₃C (by
      linarith [Real.sqrt_nonneg (T (p + 1))] : 0 ≤ 1 + Real.log M + stL pr.c₃ pr.C₁ pr.Rs M s' +
        √(T (p + 1)) + T (p + 1) / √(h.K M))
    have g6 := mul_nonneg hC.le (by linarith : 0 ≤ Real.log M + stL pr.c₃ pr.C₁ pr.Rs M s')
    linarith [Real.sqrt_nonneg (T (p + 1))]
  have hnext : ∀ p < I, (1 ≤ p → ∀ j ≤ h.R.ret (p + 1) - h.R.ret p, legReturns_good (h.R.leg p)
      lo.κm lo.κp kt pr.H₂ C CX (T p) (i' p) (7 * (lvθ pr M p * T p)) (4 * pr.k) (h.Gl p) ω j) →
      Jm p ∧ JumpLocal (h.dR ω (p + 1)) ((h.R.leg (p + 1)).dat ω 0) (h.R.Δacc p ω) (T (p + 1)) ∧
        ω ∈ St (p + 1) := by
    intro p hp hgp
    obtain ⟨gy, gm, gh, -⟩ := unifLegGood_guard_pos (h.R.leg (p + 1)) (hH (p + 1)).2.1
      (hH (p + 1)).2.2.2.2.1.1 ω 0 (hg0 (p + 1) hp 0 (by have := hret (p + 1); omega)).2
    have hg := (hg0 (p + 1) hp 0 (by have := hret (p + 1); omega)).2
    have f1 := F1 (p + 1) (by omega) (by omega)
    have f2 := hTΛ (p + 1) (by omega)
    have f3 := hθT (p + 1) (by omega)
    have hTe : T (p + 1) = tN h.R (p + 1) := by rw [hTd]
    have hpK : pVol h.L ≤ h.K M := (hcv' _ hcv1).trans (by linarith)
    have hT1' : T (p + 1) ≤ pVol h.L / 100 := by linarith [hpT (p + 1) (by omega) (by omega)]
    have hlC : 0 ≤ Real.log (10 ^ 12 * (kt + pr.H₂)) := Real.log_nonneg (by linarith)
    have hmK : ∀ x, |x| ≤ Real.log M → x ≤ h.K M := fun x hx => by
      linarith [le_abs_self x]
    have henv : Real.exp (7 * (lvθ pr M (p + 1) * T (p + 1))) ≤ (h.L : ℝ) ^ 2 :=
      hexpL _ (by linarith)
    have hdat : h.R.datAt ω (p + 1) (h.R.ret (p + 1)) = (h.R.leg (p + 1)).dat ω 0 := by
      unfold LegRun.datAt
      rw [Nat.sub_self]
    have hch1 : 2 * charge pr.H₃ pr M (h.K M) (p + 1) / h.K M ≤ min so sr := by
      have a1 := Finset.single_le_sum (fun i _ => hch0 i)
        (Finset.mem_Icc.2 ⟨by omega, by omega⟩ : p + 1 ∈ Finset.Icc 1 (lvJ pr M + 500))
      have a2 := a1.trans (hch.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hK0.le))
      rw [div_le_iff₀ hK0]
      linarith
    have hJmono : ∀ C' κ, 0 < C' → C' ≤ Cc → κ ≤ 2 * charge pr.H₃ pr M (h.K M) (p + 1) →
        C' * (κ / h.K M) ≤ (rk p : ℝ) * (h.R.leg 0).γ := fun C' κ h1 h2 h3 => by
      rw [hγ, mul_one_div, ← mul_div_assoc, hrk]
      refine div_le_div_of_nonneg_right (le_trans ?_ (Nat.le_ceil _)) hK0.le
      exact (mul_le_mul_of_nonneg_left h3 h1.le).trans
        (mul_le_mul_of_nonneg_right h2 (by linarith [hch0 (p + 1)]))
    have hX : ∀ x, |x| + 1 ≤ X0 → ∀ j ∈ ({0, 60} : Finset ℕ),
        x ≤ Hc j + Function.update Hp 120 Hx j := fun x hx j hj => by
      have h1 := hHp j hj
      have h2 : j ≠ 120 := by
        rintro rfl
        simp at hj
      rw [Function.update_of_ne h2]
      have h3 := hHc j (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
        tauto)
      linarith [le_abs_self x]
    have hHc1 := hHc 120 (by simp)
    rw [hJm, hSt]
    dsimp only
    rw [hdat]
    rcases Nat.lt_or_ge (lvJ pr M) (p + 1) with hc1 | hc1
    · obtain ⟨s', hs', hs1', hss⟩ : ∃ s', p + 1 = lvJ pr M + s' ∧ 1 ≤ s' ∧ s' < s :=
        ⟨p + 1 - lvJ pr M, by omega, by omega, by omega⟩
      have hsub : p + 1 - lvJ pr M = s' := by omega
      have hθ1 : lvθ pr M (p + 1) = pr.c₃ * roundA M s' := by
        rw [← hsub]; exact ite_eq_right (by omega)
      have hcg1 : cg (p + 1) = gridOf h.L (Spatial.ellAt (h.K M) (T (p + 1))) := by
        rw [hcg]; exact ite_eq_right (by omega)
      have hch2 : charge pr.H₃ pr M (h.K M) (p + 1) =
          2 * (pr.H₃ * mPrev M s') * (roundA M s' * h.K M) + 1 := by
        rw [← hsub]; exact ite_eq_right (by omega)
      have hTs : roundTime pr.C₁ pr.Rs M s' = T (p + 1) := by
        rw [hTn _ (by omega) (by omega), ← hsub]
        exact (ite_eq_right (by omega)).symm
      have hgp := hgp (by omega)
      have hge := hgp _ le_rfl
      obtain ⟨⟨-, ge1⟩, ge2, -, ge3⟩ := hge
      obtain ⟨-, j0, j60, j120, j8, -, jc⟩ := ge3 (by
        rw [htN]; linarith [(F1 p (by omega) (by omega)).2.1, hTΛ p (by omega)])
      have hge2 : LogCapLe (h.dR ω (p + 1)) (logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) s') :=
        fun x x' z => (ge2 x x' z).trans (Real.exp_le_exp.2
          (hlogT p s' hs' hs1' (by omega) _ le_rfl).1)
      obtain ⟨-, ra0, -, -, -, rΛ, -, -, rlog, -, -, -, -, -, -, -, -, rm⟩ :=
        m4 _ _ hr s' hs1' (by omega)
      unfold roundRtest at rlog
      rw [hTs] at rΛ rlog
      have hδ3 : pr.c₃ / (200 + 10 * lo.D₂) * (200 + 10 * lo.D₂) = pr.c₃ := by field_simp
      have hδ30 : 0 ≤ pr.c₃ / (200 + 10 * lo.D₂) := by positivity
      have hδ31 : pr.c₃ / (200 + 10 * lo.D₂) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith [hc₃.2.trans (min_le_right _ _)]
      have haT : 0 ≤ roundA M s' * T (p + 1) := mul_nonneg ra0.le (by linarith)
      have hΛT : (200 + 10 * lo.D₂) * Real.log M ≤ pr.c₃ * roundA M s' * T (p + 1) := by
        have := mul_le_mul_of_nonneg_left rΛ (by linarith : 0 ≤ 200 + 10 * lo.D₂)
        calc _ ≤ _ := this
          _ = pr.c₃ / (200 + 10 * lo.D₂) * (200 + 10 * lo.D₂) * (roundA M s' * T (p + 1)) := by ring
          _ = _ := by rw [hδ3, mul_assoc]
      have hc3aT : 0 ≤ pr.c₃ * roundA M s' * T (p + 1) := by
        rw [mul_assoc]; exact mul_nonneg hc₃0.le haT
      obtain ⟨hmp, hm2⟩ := legEntries_prev (by linarith [row.h8]) (by linarith) (by omega)
        (rm.trans hδ31)
      obtain ⟨mm, hmm⟩ : ∃ mm, mm = ⌊pr.H₃ * mPrev M s'⌋₊ := ⟨_, rfl⟩
      have hmm1 : (mm : ℝ) ≤ pr.H₃ * mPrev M s' :=
        hmm ▸ Nat.floor_le (mul_nonneg (by linarith) hmp)
      have hrow := m3 _ _ s' mm hr hs1' (by omega) hmm1 (hmm1.trans hm2)
      dsimp only at hrow
      rw [hTs] at hrow
      have hlt : logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) s' + 1 ≤
          pr.c₃ * roundA M s' / 100 * T (p + 1) := by
        have b1 : 1 ≤ logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) s' := by
          have b2 := (hlogT p s' hs' hs1' (by omega) 0 (Nat.zero_le _)).2.1
          unfold logT
          rw [hTs]
          have b3 : 0 ≤ √(T (p + 1)) + T (p + 1) / √(h.K M) :=
            add_nonneg (Real.sqrt_nonneg _) (div_nonneg (by linarith) (Real.sqrt_nonneg _))
          exact one_le_mul_of_one_le_of_one_le hH₃1 (by linarith)
        have b4 := le_mul_of_one_le_right
            (by linarith : 0 ≤ logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) s')
          (by linarith : 1 ≤ Real.log M)
        have b5 := mul_le_of_le_one_left
            (by positivity : 0 ≤ pr.c₃ * roundA M s' * T (p + 1) / 1000)
          hδ31
        linarith
      have hell : ellOf (h.dR ω (p + 1)) = Spatial.ellAt (h.K M) (T (p + 1)) := by
        rw [ord_dR ok, legPlateau_ellOf _ _ _ (one_div_pos.2 hK0), hγi, hTe]
      have hcc := hcgc (p + 1)
      have hcw := jc (cg (p + 1)) (by
        change (cg (p + 1)).Comparable _ _ (ellOf (h.dR ω (p + 1)))
        rwa [hell])
      have hkK : pr.H₂ ≤ kt + pr.H₂ := by linarith
      have hR := legStarts_round hlo₁ row₁ ok₁ hw (Hn := kt + pr.H₂) (An := pr.H₂) (by omega) hs1'
        (by omega) hs' hTe (by linarith [f1.1]) (by linarith [f1.2.1, f1.2.2.1]) hH₃1
        (by linarith [le_abs_self T₀, abs_nonneg T₀, abs_nonneg moo, abs_nonneg mor])
        hmm hrow ?_ hge2 hlt ge1 (hUS s' hs1' hss.le) (hs' ▸ (hprev s' hs1' hss).2.2) (fun S' hS =>
          ((hprev s' hs1' hss).2.1.2 S' (hs' ▸ hS)).2.1) (fun S' hS =>
          hpre s' (Finset.mem_Icc.2 ⟨hs1', by omega⟩) (fun a h1 h2 =>
            (hprev a h1 (h2.trans hss)).2.2) S' (hs' ▸ hS)) (add_le_add j0 j8) (hcg1 ▸ hcw)
      swap
      · rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hK0 _).ne', Real.log_rpow hK0]
        have b1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
        have b2 := mul_le_mul_of_nonneg_left hlK (by linarith : 0 ≤ 2 * lo.D₂ + 4)
        change 4 * (Real.log 4 + (2 * lo.D₂ + 4) * Real.log (h.K M)) ≤ _
        linarith
      rw [hcg1, hθ1]
      rw [hθ1] at henv f3
      rcases hR with hΔ | ⟨Δc, Sc, hTH⟩
      · have hds := (legStarts_next ok₁ hK0 hg).2 hΔ
        refine (fun H => ⟨H.2.2, H.2.1, H.1⟩)
            (SP _ pr e M h ok₁ ω p (gridOf h.L (Spatial.ellAt (h.K M)
          (T (p + 1)))) (T (p + 1)) (logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) s') (i' (p + 1))
          (7 * (pr.c₃ * roundA M s' * T (p + 1))) ((h.L : ℝ) ^ 2) A0
          (max ApL (max Apo (max Aps Apr))) lamA (max Cno (max Cns Cnr)) (min lo.ρ₀ lo.κm)
          ((rk p : ℝ) * (h.R.leg 0).γ) Hc (Function.update Hp 120 Hx) hTe hg hK0 hΔ
          (by rw [hell, ← hcg1]; exact hcc) (add_le_add j0 j8)
          (continuationTheoremSteps_cellWeighted_mono (hcg1 ▸ hcw) hkK fun a => by
            have := (gm a).le; rwa [hds] at this) hge2 (fun j hj => ?_) ?_ ?_
          ((Real.exp_le_exp.2 ?_).trans henv) ?_ ?_ hA0
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) 
          ((le_max_left _ _).trans (le_max_right _ _)))
        · rw [hds]
          have b1 := abs_nonneg (Xo sl)
          have b2 := abs_nonneg (Xr sl)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl
          · have := hX (4 * kt) (by rw [abs_of_nonneg (by linarith), hX0]; linarith) 0 (by simp)
            exact (mul_le_mul_of_nonneg_left j0 (by norm_num)).trans this
          · have := hX (4 * kt) (by rw [abs_of_nonneg (by linarith), hX0]; linarith) 60 (by simp)
            exact (mul_le_mul_of_nonneg_left j60 (by norm_num)).trans this
          · rw [Function.update_self]
            refine (mul_le_mul_of_nonneg_left j120 (by norm_num)).trans ?_
            rw [hHx]
            linarith [abs_nonneg Xo', abs_nonneg Xr']
        · rw [hi']; dsimp only; rw [hθ1]; linarith
        · linarith
        · linarith
        · have b1 : (10 : ℝ) ^ 12 * (kt + pr.H₂) ≤ Real.exp (T (p + 1)) := by
            rw [← Real.log_le_iff_le_exp (by linarith)]
            linarith [abs_nonneg T₀, abs_nonneg moo, abs_nonneg mor]
          rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
          linarith
        · rw [hγ]; positivity
      · have hfl : (2 * mm * ⌊roundA M s' * h.K M⌋₊ + 1 : ℝ) ≤
            2 * charge pr.H₃ pr M (h.K M) (p + 1) := by
          rw [hch2]
          have b1 := mul_le_mul hmm1 (Nat.floor_le (mul_nonneg ra0.le hK0.le)) (Nat.cast_nonneg _)
            (mul_nonneg (by linarith) hmp)
          have b2 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ pr.H₃) hmp)
              (mul_nonneg ra0.le hK0.le)
          linarith
        have hgr := gridOf_ok h.L (ℓ := Spatial.ellAt (h.K M) (T (p + 1))) (hK1.trans
          (le_mul_of_one_le_right hK0.le (Real.one_le_exp (by linarith)))) hκm4 hκp
        obtain ⟨r1, r2, r3, r4, -, r6, r7, -, r9⟩ := hrow
        rw [show (legEntries_low lo kt sl c pr.H₂).gp.q = 1 / 8 from hq] at hTH
        have o := RP _ _ _ r1 r2 r3 r4 (by positivity) le_rfl _ pr e M h ok₁ ω p _ Δc Sc
          (T (p + 1)) _ (i' (p + 1)) ((h.L : ℝ) ^ 2) A0 (max ApL (max Apo (max Aps Apr))) lamA
          (max Cno (max Cns Cnr)) Hc (Function.update Hp 120 Hx) hTe hg r6 hK1 r7 hT1' hpK hTH
              hgr.2.1
          hgr.2.2 (Or.inl (by
            linarith [show (0 : ℝ) ≤ 2 * mm * ⌊roundA M s' * h.K M⌋₊ by positivity]))
          r9 (hX (Xr sl) (by rw [hX0]; linarith [abs_nonneg (Xo sl)])) ?_ ?_ ?_ hA0
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hlA.le
          ((le_max_right _ _).trans (le_max_right _ _))
        · refine ⟨legEntries_jump_mono (fun a => (gm a).le) (hJmono _ _ hCr
            (hCc ▸ le_max_right _ _) hfl) o.2.2, o.2.1, ?_⟩
          rw [← mul_assoc]; exact o.1
        · rw [Function.update_self, hHx]
          linarith [le_abs_self Xr', abs_nonneg Xo']
        · rw [hi']; dsimp only; rw [hθ1]; linarith
        · rw [← mul_assoc] at henv; exact henv
    · have hθ1 : lvθ pr M (p + 1) = pr.τ := ite_eq_left hc1
      have hcg1 : cg (p + 1) = h.cg (p + 1) := by rw [hcg]; exact ite_eq_left hc1
      have hch2 : charge pr.H₃ pr M (h.K M) (p + 1) = pathRank (cPath pr) pr.C₁ pr.Rs M (p + 1) :=
        ite_eq_left hc1
      have hRet : RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (srcOf sl pr.H₁) h.ms
          lo.ρ₀ lo.κm (p + 1) := by
        by_contra hc
        exact n1 ⟨hw, p + 1, Finset.mem_Icc.2 ⟨by omega, hc1⟩, hreach p (by omega), hc⟩
      obtain ⟨Δc, Sc, hTH, hκ0⟩ := legStarts_ordHyp hlo₁ row₁ ok₁ hw (fun m h1 h2 P hP =>
        have := (rank ω hw m h1 (by omega) P hP).1 h2
        ⟨this.1, this.2.1⟩) hc1 hRet
      rw [← hTe] at hTH
      rw [show (legEntries_low lo kt sl c pr.H₂).gp.q = 1 / 8 from hq] at hTH
      have hfl : (2 * (⌊pathRank (cPath pr) pr.C₁ pr.Rs M (p + 1)⌋₊ : ℝ)) ≤
          2 * charge pr.H₃ pr M (h.K M) (p + 1) := by
        have := hch0 (p + 1)
        rw [hch2] at this ⊢
        linarith [Nat.floor_le this]
      have o := OP (1 / 200) pr.τ pr.α (by norm_num) le_rfl hτ
        (by rw [show (1 : ℝ) / 200 / 200 = 1 / 40000 by norm_num]; exact row.hτ') hα (row.hα'.trans
          (div_le_div_of_nonneg_left hτ.le (by norm_num) (by norm_num)))
        _ pr e M h ok₁ ω p (h.cg (p + 1)) Δc Sc (T (p + 1)) _ (i' (p + 1)) ((h.L : ℝ) ^ 2) A0
        (max ApL (max Apo (max Aps Apr))) lamA (max Cno (max Cns Cnr)) Hc
        (Function.update Hp 120 Hx) hTe hg (hmK _ (by linarith [abs_nonneg T₀, abs_nonneg mor]))
        hK1 ?_ hT1' hpK hTH (ok.cells _).2.1 (ok.cells _).2.2 hκ0
        ((div_le_div_of_nonneg_right hfl hK0.le).trans (hch1.trans (min_le_left _ _)))
        (hX (Xo sl) (by rw [hX0]; linarith [abs_nonneg (Xr sl)])) ?_ ?_ ?_ hA0
        ((le_max_left _ _).trans (le_max_right _ _)) hlA.le (le_max_left _ _)
      · refine ⟨?_, o.2.1, ?_⟩
        · rw [hcg1]
          exact legEntries_jump_mono (fun a => (gm a).le)
              (hJmono _ _ hCo (hCc ▸ le_max_left _ _) hfl) o.2.2
        · rw [hθ1, ← mul_assoc]; exact o.1
      · rw [Real.log_mul (Real.exp_pos 1).ne' hK0.ne', Real.log_exp]
        have h1 := (div_le_iff₀ hα).1 hC₁.2.1
        have h2 := mul_le_mul_of_nonneg_left f1.1 hα.le
        have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.log M)
        have h4 := mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log (h.K M) ≤ 3 * Real.log M)
          (by linarith : 0 ≤ C₀o)
        linarith
      · rw [Function.update_self, hHx]
        linarith [le_abs_self Xo', abs_nonneg Xr']
      · rw [hi']; dsimp only; rw [hθ1]; linarith
      · rw [hθ1, ← mul_assoc] at henv; exact henv
  have hall : ∀ p ≤ I, ∀ i < p, Jm i ∧ JumpLocal (h.dR ω (i + 1)) ((h.R.leg (i + 1)).dat ω 0)
      (h.R.Δacc i ω) (T (i + 1)) ∧ ω ∈ St (i + 1) := by
    intro p
    induction p with
    | zero => exact fun _ i hi => absurd hi (Nat.not_lt_zero i)
    | succ p ih =>
      intro hp i hi
      have ih := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
      · exact ih i h1
      · refine hnext i (by omega) fun h1 => hgood i h1 (by omega) ?_ fun a ha => (ih a ha).1
        have := (ih (i - 1) (by omega)).2.2
        rwa [Nat.sub_add_cancel h1] at this
  have hG : ∀ p, 1 ≤ p → p ≤ I → ∀ j ≤ h.R.ret (p + 1) - h.R.ret p, legReturns_good (h.R.leg p)
      lo.κm lo.κp kt pr.H₂ C CX (T p) (i' p) (7 * (lvθ pr M p * T p)) (4 * pr.k) (h.Gl p) ω j :=
    fun p h1 h2 => hgood p h1 h2 (by
      have := (hall I le_rfl (p - 1) (by omega)).2.2
      rwa [Nat.sub_add_cancel h1] at this) fun a ha => (hall I le_rfl a (by omega)).1
  have hnodes : ∀ p, 1 ≤ p → p ≤ I → LegNodes (pr.grow (lo.out kt sl c cx pr.H₂).toLowPar)
      (h.R.leg p) ω (T p) (h.sc p) (h.Gl p) (h.R.ret (p + 1) - h.R.ret p) := by
    intro p h1 h2 j hj h3
    obtain ⟨-, -, -, g⟩ := hG p h1 h2 j hj
    obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := g h3
    rw [ok.sched.1 p]
    exact ⟨g1, g2, g3, g4, g5, g6⟩
  apply hnent
  unfold TrnHost.Ent
  rw [show lvJ pr M + s - 1 = I by omega]
  dsimp only
  rw [← hTd]
  refine ⟨fun j hj x x' z => ((hG I (by omega) le_rfl j hj).2.1 x x' z).trans (Real.exp_le_exp.2
    (hlogT I s hI hs1 hs5 j hj).1), fun j hj x => ?_, hnodes I (by omega) le_rfl,
    fun p hp j hj => ?_, fun p h1 h2 => hnodes p h1 (by omega), fun j h1 h2 => ?_, fun x => ?_, ?_⟩
  · have g := (hG I (by omega) le_rfl j hj).2.2.1 x
    obtain ⟨-, l2, l3⟩ := hlogT I s hI hs1 hs5 j hj
    have hv : 0 ≤ (h.R.leg I).t j - (h.R.leg I).t 0 := by rw [ht0]; linarith [(htb I j hj).1]
    generalize (h.R.leg I).t j - (h.R.leg I).t 0 = v at g hv ⊢
    have hc7 : CX + 7 ≤ (lo.out kt sl c cx pr.H₂).CX := hcx
    generalize (lo.out kt sl c cx pr.H₂).CX = c7 at hc7 ⊢
    have k1 : 7 * (lvθ pr M I * T I) + CX * (√(1 + v) + v * √(h.R.leg I).γ) ≤
        c7 * (1 + Real.log M + stL pr.c₃ pr.C₁ pr.Rs M s) + c7 * (√(1 + v) + v * √(h.R.leg I).γ) :=
      add_le_add (mul_le_mul (by linarith) (by linarith) (hθT I (by omega)).1 (by linarith))
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have k2 : CX * (1 + Real.log (2 + v)) ≤ c7 * (1 + Real.log (2 + v)) :=
      mul_le_mul_of_nonneg_right (by linarith)
          (by linarith [Real.log_nonneg (by linarith : 1 ≤ 2 + v)])
    exact ⟨g.1.trans (Real.exp_le_exp.2 k1), g.2.trans (Real.exp_le_exp.2 (add_le_add k1 k2))⟩
  · have hb := htb p j hj
    have hp' : p ≤ I := by omega
    have hv : 0 ≤ √((h.R.leg p).t j - (h.R.leg p).t 0) + ((h.R.leg p).t j - (h.R.leg p).t 0) *
        √(h.R.leg p).γ := by
      rw [ht0]
      have : 0 ≤ (h.R.leg p).t j - T p := by linarith
      positivity
    have hv' := mul_nonneg (by linarith : 0 ≤ pr.H₂) hv
    have f1 := hTΛ p (by omega)
    have hH2T := mul_le_mul_of_nonneg_right hH₂z (by linarith : 0 ≤ 1 + T p + Real.log M)
    rcases Nat.eq_zero_or_pos p with rfl | h1
    · obtain ⟨g1, g2⟩ := hg1 0 (by omega) j hj
      refine ⟨g1, g2, ?_⟩
      have g3 : ∀ j ≤ h.R.ret 1 - h.R.ret 0, LogCapLe ((h.R.leg 0).dat ω j) (legReturns_log Cz
          ((2 + max lo.Cent 0) * T 0 + Real.log (2 * max (Real.exp lo.Cent) 1))
          ((h.R.leg 0).t j - T 0) (h.R.leg 0).γ) := by
        by_contra hc
        exact n3 ⟨hw, fun j hj => ⟨hg1 0 (by omega) j hj, hW Finset.subset_union_left
          (htrk 0 (by omega) (fun i hi => absurd hi (Nat.not_lt_zero i)) j hj)⟩, hc⟩
      refine fun x x' z => (g3 j hj x x' z).trans (Real.exp_le_exp.2 (le_trans ?_
        (le_add_of_nonneg_right hv')))
      refine (legReturns_log_mono hCz.le (by linarith) (by linarith : _ ≤ T 1)).trans ?_
      have g4 := (mul_le_mul_of_nonneg_right ((le_max_right C Cz).trans (le_max_right 1 _))
        (hrow0 (T 1) (by linarith))).trans
        (by rw [hT1]; exact R0 : _ ≤ Real.log M)
      unfold legReturns_log
      rw [hγ, ← hκz, max_eq_left hCe]
      refine le_trans ?_ hH2T
      have g5 := le_abs_self κz
      have g6 := mul_nonneg hCe (by linarith : 0 ≤ 1 + Real.log M)
      have g7 := mul_nonneg (abs_nonneg κz) (by linarith : 0 ≤ T 0 + Real.log M)
      linarith
    · obtain ⟨⟨g1, g2⟩, g3, -⟩ := hG p h1 hp' j hj
      refine ⟨g1, g2, fun x x' z => (g3 x x' z).trans (Real.exp_le_exp.2 (le_trans ?_
        (le_add_of_nonneg_right hv')))⟩
      refine (legReturns_log_mono hC.le (by linarith) (by linarith : _ ≤ T (p + 1))).trans ?_
      have g4 := F2 p h1 (by omega)
      have g5 := hθT p (by omega)
      unfold legReturns_log
      rw [hγ, hi']
      dsimp only
      refine le_trans ?_ hH2T
      have g6 := mul_nonneg (by linarith [abs_nonneg κz] : 0 ≤ lo.Cent + |κz|)
        (by linarith : 0 ≤ 1 + T p + Real.log M)
      linarith
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := (hall I le_rfl i (by omega)).2.1
    unfold gOut LegRun.datAt
    rwa [Nat.sub_self]
  · have a7 := (hent ω hw).2.2.1 x
    have him : h.ms.im = 1 := by
      unfold CenHost.ms
      rw [Complex.div_ofReal_im]
      exact div_self (hcq.trans_le ok.range.2.1).ne'
    have hy := (Complex.abs_im_le_norm _).trans (a7.trans hcv1)
    rw [Complex.sub_im, him] at hy
    change |Real.log ((h.R.datAt ω 0 (h.R.ret 0)).ν x).im| ≤ pr.H₂
    generalize ((h.R.datAt ω 0 (h.R.ret 0)).ν x).im = y at hy
    exact (legEntries_log_one hy).trans (by linarith)
  · obtain ⟨Q, q1, q2, q3⟩ := (hent ω hw).2.2.2
    refine ⟨Q, q1, q2, fun x => (q3 x).trans ?_⟩
    obtain ⟨gy, -, gh, -⟩ := unifLegGood_guard_pos (h.R.leg 0) (hH 0).2.1 (hH 0).2.2.2.2.1.1 ω 0
      (hg1 0 (by omega) 0 (Nat.zero_le _)).2
    have ed : h.R.datAt ω 0 (h.R.ret 0) = (h.R.leg 0).dat ω 0 := by
      unfold LegRun.datAt
      rw [Nat.sub_self]
    have em : ((h.R.leg 0).dat ω 0).m = h.K M := by
      change 1 / (h.R.leg 0).γ = _
      rw [hγ, hγi]
    have eb : 0 ≤ ((h.R.leg 0).dat ω 0).β := by
      unfold RespData.h at gh
      rw [em] at gh
      exact ((div_pos_iff_of_pos_right hK0).1 gh).le
    unfold gOut
    rw [ed, em]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH₂1
      hlK0) eb) (gy x).le

end Anderson2D.Trans

end

end
