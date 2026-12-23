module

public import Anderson2D.Unif.LegRecovery
public import Anderson2D.Unif.LegTrack
public import Anderson2D.Flow.Sources
public import Anderson2D.Flow.SitePairsPaper
public import Anderson2D.Unif.LegWeights

/-!
# The entrance of a later leg

The node-0 premises of the leg recovery at the restored state of a return (§9.2.4
[sc-B19-12] with §10.2.4 [sc-B20-4], §10.2.6 [sc-B20-6]), from the conclusions (10.9)–(10.12)
of §10.2.1 at the restored root.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

/-- The node-0 premises of `leg_recovery'` at an entrance at time `i`: the node tests, the
margin four under the ceilings (9.5) [eq-B19-19-706], (9.20) [eq-B19-19-705] at orders `k` and
`4k`, and the incoming cell bounds `C_in`. -/
def LegEntry {l : ℕ} [NeZero l] (sc : Schedule) (d : RespData l) (i : ℝ) (G : Spatial.CellGrid l)
    (C₀ : ℝ) (Hc Hp : ℕ → ℝ) (env Cin : ℝ) (k : ℕ) : Prop :=
  NodeTests sc d i i G C₀ {0, 60, 120} Hc Hp env ∧
    (∀ j ∈ ({0, 60, 120} : Finset ℕ), d.J j ≤ ceilH (Hc j) (Hp j) i i / 4) ∧
    (∀ mm ∈ ({k, 4 * k} : Finset ℕ), sc.dw mm i ^ (4 * mm) * d.J (2 * mm) ≤ 1 / 10 ^ 12) ∧
    InitCells sc d i G Cin

section Helpers

variable {l : ℕ} [NeZero l]

/-- `‖0‖_{p,c} = 0` for `p > 0`. -/
private theorem re_wNorm_zero (p : ℝ) (hp : 0 < p) (c : Site l → ℝ) : wNorm p c 0 = 0 := by
  unfold wNorm
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- `J_n ≥ 0` at positive masses. -/
private theorem re_J_nonneg (d : RespData l) (hc : ∀ a, 0 < d.mass a) (n : ℕ) : 0 ≤ d.J n := by
  unfold RespData.J
  exact Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b).le (pow_nonneg (afterJump_rho_nonneg d a b) _)) (sq_nonneg _)

/-- A weighted bound persists under a weight of smaller modulus. -/
private theorem re_wop_weight (d : RespData l) (hc : ∀ a, 0 < d.mass a) (U : Finset (Site l))
    (w w' : Site l → ℝ) (S : Matrix (Site l) (Site l) ℂ) (A : ℝ) (h : WeightedOpLe d U w S A)
    (hw : ∀ a, |w' a| ≤ w a) (v : Site l → ℂ) (hv : ∀ a ∉ U, v a = 0) :
    wNorm 4 d.mass (fun a => (w' a : ℂ) * (S *ᵥ v) a) ≤ A * wNorm (4 / 3) d.mass v := by
  refine le_trans (transferSquares_w4_mono d.mass hc _ _ fun a => ?_) (h v hv)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hw a).trans (le_abs_self _)) (norm_nonneg _)

/-- A bound stated for `C` and `C*` holds for each element of `{C, C*}`. -/
private theorem re_pick (d : RespData l) (U : Finset (Site l)) (wt : Site l → ℝ) (A : ℝ)
    (S : Matrix (Site l) (Site l) ℂ) (hS : S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)))
    (h : WeightedOpLe d U wt d.C A ∧ WeightedOpLe d U wt d.Cᴴ A) : WeightedOpLe d U wt S A := by
  rcases hS with hS | hS
  · rw [hS]
    exact h.1
  · rw [Set.mem_singleton_iff] at hS
    rw [hS]
    exact h.2

/-- The global bound `‖S‖_{4/3,c→4,c} ≤ A′_k` from the `(1 + ρ_{·U})^k` bound at `U` the whole
torus, where `ρ_{·U} = 0`. -/
private theorem re_global (d : RespData l) (hc : ∀ a, 0 < d.mass a) (k : ℕ) (A : ℝ)
    (h : ∀ U : Finset (Site l), U.Nonempty →
      WeightedOpLe d U (fun a => (1 + rhoSet d U a) ^ k) d.C A ∧
      WeightedOpLe d U (fun a => (1 + rhoSet d U a) ^ k) d.Cᴴ A)
    (S : Matrix (Site l) (Site l) ℂ) (hS : S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)))
    (x : Site l → ℂ) : wNorm 4 d.mass (S *ᵥ x) ≤ A * wNorm (4 / 3) d.mass x := by
  have hWS := re_pick d _ _ A S hS (h Finset.univ Finset.univ_nonempty)
  have h1 := re_wop_weight d hc Finset.univ _ (fun _ => 1) S A hWS (fun a => by
    simp only [afterJump_rhoSet_mem d _ a (Finset.mem_univ a)]
    norm_num) x (fun a ha => absurd (Finset.mem_univ a) ha)
  have e : (fun a => (((fun _ => (1 : ℝ)) a : ℝ) : ℂ) * (S *ᵥ x) a) = S *ᵥ x := by
    funext a
    simp
  rwa [e] at h1

/-- The weighted cell bounds at orders `k` (weight `δ_k`) and `4k` (weight `d ≤ e^{−2T}`) with
constant `A′_k + 1`, from (10.11) and (10.12) at tolerance `10^{−12}`; an empty support
gives `0`. -/
private theorem re_cell (d : RespData l) (hc : ∀ a, 0 < d.mass a) (k : ℕ) (T Ak δk dn : ℝ)
    (hAk : 0 < Ak) (hδk : 0 < δk ∧ δk ≤ 1) (hdn : 0 ≤ dn ∧ dn ≤ Real.exp (-(2 * T)))
    (hW : ∀ U : Finset (Site l), U.Nonempty →
      WeightedOpLe d U (fun a => (1 + rhoSet d U a) ^ k) d.C Ak ∧
      WeightedOpLe d U (fun a => (1 + rhoSet d U a) ^ k) d.Cᴴ Ak)
    (hW8 : ∀ U : Finset (Site l), U.Nonempty →
      ∀ S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      WeightedOpLe d U (fun a => (Real.exp (-(2 * T)) * rhoSet d U a) ^ (4 * k)) S
        (1 / 10 ^ 12) ∧
      WeightedOpLe d U (fun a => (1 + Real.exp (-(2 * T)) * rhoSet d U a) ^ (4 * k)) S
        (2 * Ak + 1))
    (S : Matrix (Site l) (Site l) ℂ) (hS : S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)))
    (U : Finset (Site l)) (v : Site l → ℂ) (hv : ∀ a ∉ U, v a = 0) (m : ℕ) (dm : ℝ)
    (hm : (m = k ∧ dm = δk) ∨ (m = 4 * k ∧ dm = dn)) :
    wNorm 4 d.mass (fun y => (((dm * rhoSet d U y) ^ m : ℝ) : ℂ) * (S *ᵥ v) y) ≤
      (Ak + 1) * wNorm (4 / 3) d.mass v := by
  have hv0 : 0 ≤ wNorm (4 / 3) d.mass v := transferSquares_wp_nonneg _ _ hc _
  rcases U.eq_empty_or_nonempty with hU | hU
  · have hv' : v = 0 := funext fun a => hv a (by rw [hU]; exact Finset.notMem_empty a)
    have e : (fun y => (((dm * rhoSet d U y) ^ m : ℝ) : ℂ) * (S *ᵥ v) y) = 0 := by
      funext y
      simp [hv']
    rw [e, re_wNorm_zero 4 (by norm_num)]
    exact mul_nonneg (by linarith) hv0
  · have hρ : ∀ y, 0 ≤ rhoSet d U y := afterJump_rhoSet_nonneg d U
    rcases hm with ⟨hmk, hdm⟩ | ⟨hmk, hdm⟩
    · rw [hmk, hdm]
      refine (re_wop_weight d hc U _ (fun y => (δk * rhoSet d U y) ^ k) S Ak
        (re_pick d U _ Ak S hS (hW U hU)) (fun y => ?_) v hv).trans
        (mul_le_mul_of_nonneg_right (by linarith) hv0)
      have h0 : 0 ≤ δk * rhoSet d U y := mul_nonneg hδk.1.le (hρ y)
      have h1 : δk * rhoSet d U y ≤ 1 + rhoSet d U y := by
        have := mul_le_mul_of_nonneg_right hδk.2 (hρ y)
        linarith
      rw [abs_of_nonneg (pow_nonneg h0 _)]
      exact pow_le_pow_left₀ h0 h1 _
    · rw [hmk, hdm]
      have h12 : (1 : ℝ) / 10 ^ 12 ≤ Ak + 1 := by
        have : (1 : ℝ) / 10 ^ 12 ≤ 1 := by norm_num
        linarith
      refine (re_wop_weight d hc U _ (fun y => (dn * rhoSet d U y) ^ (4 * k)) S _
        (hW8 U hU S hS).1 (fun y => ?_) v hv).trans (mul_le_mul_of_nonneg_right h12 hv0)
      have h0 : 0 ≤ dn * rhoSet d U y := mul_nonneg hdn.1 (hρ y)
      rw [abs_of_nonneg (pow_nonneg h0 _)]
      exact pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_right hdn.2 (hρ y)) _

end Helpers

/-- The entrance of a later leg (§9.2.4 [sc-B19-12] with §10.2.4 [sc-B20-4], §10.2.6
[sc-B20-6]): at the restored state of a return at time `T`, from the conclusions (10.9)–(10.12)
with `ε₁ = 10^{−12}`, the margin rows `16(D_{j/2} + 1)⁴ ≤ H_j° +
H_j⁺` and (9.20) at order `k` through the bound `4(D_k + 1)⁴`, the node-0 premises of
`leg_recovery'` hold for the leg schedule started at `T`, with `C_in ≥ C_in⁰` and `A₊ ≥ A₊⁰`
chosen after `A′_k`. -/
theorem restart_entry (C₀ : ℝ) (hC₀ : 5 < C₀) (k : ℕ) (hk : 600 ≤ k) (δk δn lamOp Ak : ℝ)
    (hδk : 0 < δk ∧ δk ≤ 1) (hδn : 0 < δn ∧ δn ≤ 1) (hl : 0 < lamOp ∧ lamOp ≤ 1)
    (hAk : 0 < Ak) :
    ∃ Cin₀ Ap₀ : ℝ, 0 ≤ Cin₀ ∧
    ∀ (l : ℕ) [NeZero l] (cg G : Spatial.CellGrid l) (d ds : RespData l) (Dc : ℕ → ℝ)
      (C ρ ρ₀ τ T Cinit A0 Ap lamA env Cin : ℝ) (Hc Hp : ℕ → ℝ),
      TransferConcl cg d ds k C ρ ρ₀ τ T Dc Ak (1 / 10 ^ 12) →
      0 ≤ T → 2 ≤ Cinit → 1 ≤ A0 → Ap₀ ≤ Ap → 0 ≤ lamA → Cin₀ ≤ Cin →
      0 < ds.h → (∀ a, 0 < ds.mass a) →
      (∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc j ∧ 0 ≤ Hp j ∧
        16 * (Dc (j / 2) + 1) ^ 4 ≤ Hc j + Hp j) →
      δk ^ (4 * k) * (4 * (Dc k + 1) ^ 4) ≤ 1 / 10 ^ 12 →
      (∀ a, ‖ds.ν a‖ + 1 / ds.y a ≤ env) →
      LegEntry (legSched k δk δn Cinit T A0 Ap lamA lamOp) ds T G C₀ Hc Hp env Cin k := by
  refine ⟨Ak + 1, (Ak + 1) / lamOp, by linarith, ?_⟩
  intro l _ cg G d ds Dc C ρ ρ₀ τ T Cinit A0 Ap lamA env Cin Hc Hp hTC hT0 hCi hA0 hAp hlamA hCin
    hh hc hH hE henv
  obtain ⟨-, -, -, -, -, -, -, -, hJ, hW, hJ8, hW8⟩ := hTC
  -- the schedule at its start `T`
  set sc := legSched k δk δn Cinit T A0 Ap lamA lamOp with hsc
  have hord : sc.orders = {k, 4 * k} := rfl
  have hdk : sc.dw k T = δk := by simp [hsc, legSched]
  have h4k : sc.dw (4 * k) T = dWeight δn Cinit T T := by
    have : 4 * k ≠ k := by omega
    simp [hsc, legSched, this]
  have hA : sc.A T = A0 + Ap := by simp [hsc, legSched, AWeight]
  have hLop : sc.lamOp = lamOp := rfl
  have hdn0 : 0 ≤ dWeight δn Cinit T T := le_min hδn.1.le (Real.exp_pos _).le
  have hdn1 : dWeight δn Cinit T T ≤ Real.exp (-(2 * T)) :=
    (min_le_right _ _).trans (Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hCi) hT0]))
  have hceil : ∀ j, ceilH (Hc j) (Hp j) T T = Hc j + Hp j := fun j => by simp [ceilH]
  -- the margin four, row M
  have hmarg : ∀ j ∈ ({0, 60, 120} : Finset ℕ), ds.J j ≤ ceilH (Hc j) (Hp j) T T / 4 := by
    intro j hj
    rw [hceil]
    have hj2 : j = 2 * (j / 2) ∧ j / 2 ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      omega
    obtain ⟨-, -, hHj⟩ := hH j hj
    have h1 := hJ (j / 2) hj2.2
    rw [← hj2.1] at h1
    linarith
  -- (9.20) at orders `k` and `4k`, rows E and E′
  have hJn : ∀ n, 0 ≤ ds.J n := re_J_nonneg ds hc
  have hEk : sc.dw k T ^ (4 * k) * ds.J (2 * k) ≤ 1 / 10 ^ 12 := by
    rw [hdk]
    calc δk ^ (4 * k) * ds.J (2 * k) ≤ δk ^ (4 * k) * (4 * (Dc k + 1) ^ 4) :=
          mul_le_mul_of_nonneg_left (hJ k le_rfl) (pow_nonneg hδk.1.le _)
      _ ≤ 1 / 10 ^ 12 := hE
  have hE4k : sc.dw (4 * k) T ^ (4 * (4 * k)) * ds.J (2 * (4 * k)) ≤ 1 / 10 ^ 12 := by
    rw [h4k, show 4 * (4 * k) = 16 * k by ring, show 2 * (4 * k) = 8 * k by ring]
    calc dWeight δn Cinit T T ^ (16 * k) * ds.J (8 * k) ≤
          Real.exp (-(2 * T)) ^ (16 * k) * ds.J (8 * k) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdn0 hdn1 _) (hJn _)
      _ ≤ 1 / 10 ^ 12 := hJ8
  have hEm : ∀ mm ∈ ({k, 4 * k} : Finset ℕ), sc.dw mm T ^ (4 * mm) * ds.J (2 * mm) ≤
      1 / 10 ^ 12 := by
    intro mm hmm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmm
    rcases hmm with h | h
    · rw [h]
      exact hEk
    · rw [h]
      exact hE4k
  -- the operator constants, rows O1, O2, IC
  have hAp1 : Ak + 1 ≤ lamOp * Ap := by
    have h1 := mul_le_mul_of_nonneg_left hAp hl.1.le
    have h2 : lamOp * ((Ak + 1) / lamOp) = Ak + 1 := by
      rw [mul_div_assoc', mul_comm lamOp (Ak + 1), mul_div_assoc, div_self hl.1.ne', mul_one]
    linarith
  have hAp0 : 0 < Ap := pos_of_mul_pos_right (by linarith) hl.1.le
  have hAA' : Ap ≤ (A0 + Ap) ^ 2 := by nlinarith
  have hAA : Ak + 1 ≤ lamOp * (A0 + Ap) ^ 2 :=
    hAp1.trans (mul_le_mul_of_nonneg_left hAA' hl.1.le)
  have hAA2 : Ak + 1 ≤ (A0 + Ap) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hl.2 (sq_nonneg (A0 + Ap))
    linarith
  have hLL : ∀ x, lamOp * (A0 + Ap) ^ 2 * wNorm (4 / 3) ds.mass x ≤
      sc.Lfun T * sc.Lam ds.mass T x := by
    intro x
    have hApos : 0 < A0 + Ap := by linarith
    simp only [Schedule.Lfun, Schedule.Lam, hA, hLop]
    have hpow : (A0 + Ap) ^ (2 + dExp) * (A0 + Ap) ^ (-dExp) = (A0 + Ap) ^ 2 := by
      rw [← Real.rpow_add hApos, show (2 : ℝ) + dExp + -dExp = 2 by ring, Real.rpow_two]
    have e : lamOp * (A0 + Ap) ^ (2 + dExp) *
        (wNorm bStar ds.mass x + (A0 + Ap) ^ (-dExp) * wNorm (4 / 3) ds.mass x) =
        lamOp * (A0 + Ap) ^ (2 + dExp) * wNorm bStar ds.mass x +
          lamOp * ((A0 + Ap) ^ (2 + dExp) * (A0 + Ap) ^ (-dExp)) * wNorm (4 / 3) ds.mass x := by
      ring
    rw [e, hpow]
    have : 0 ≤ lamOp * (A0 + Ap) ^ (2 + dExp) * wNorm bStar ds.mass x :=
      mul_nonneg (mul_nonneg hl.1.le (Real.rpow_nonneg hApos.le _))
        (transferSquares_wp_nonneg _ _ hc _)
    linarith
  have hfin : ∀ x, (Ak + 1) * wNorm (4 / 3) ds.mass x ≤ sc.Lfun T * sc.Lam ds.mass T x :=
    fun x => (mul_le_mul_of_nonneg_right hAA (transferSquares_wp_nonneg _ _ hc _)).trans (hLL x)
  have hglob : ∀ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)), ∀ x,
      wNorm 4 ds.mass (S *ᵥ x) ≤ (Ak + 1) * wNorm (4 / 3) ds.mass x := fun S hS x =>
    (re_global ds hc k Ak hW S hS x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (transferSquares_wp_nonneg _ _ hc _))
  have hcellm : ∀ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ (U : Finset (Site l)) (v : Site l → ℂ), (∀ a ∉ U, v a = 0) → ∀ m ∈ sc.orders,
      wNorm 4 ds.mass (fun y => (((sc.dw m T * rhoSet ds U y) ^ m : ℝ) : ℂ) * (S *ᵥ v) y) ≤
        (Ak + 1) * wNorm (4 / 3) ds.mass v := by
    intro S hS U v hv m hm
    rw [hord] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    refine re_cell ds hc k T Ak δk (dWeight δn Cinit T T) hAk hδk ⟨hdn0, hdn1⟩ hW hW8 S hS U v hv
      m _ ?_
    rcases hm with h | h
    · exact Or.inl ⟨h, by rw [h]; exact hdk⟩
    · exact Or.inr ⟨h, by rw [h]; exact h4k⟩
  have hres : ∀ (I : Fin G.k₁ × Fin G.k₂) (x : Site l → ℂ),
      ∀ a ∉ cellSet G I, restrictTo (cellSet G I) x a = 0 := fun I x a ha => by
    simp [restrictTo, ha]
  -- the node tests, the margin, (9.20) and the incoming cell bounds
  refine ⟨⟨fun j hj => ?_, ⟨fun m hm => ?_, fun S hS => ⟨fun x => ?_, fun I x m hm => ?_⟩⟩,
    fun B _ _ x hx S hS => ⟨?_, fun m hm => ?_⟩, henv⟩, hmarg, hEm, fun S hS I x => ⟨?_, ?_⟩⟩
  · have h1 := hmarg j hj
    obtain ⟨h2, h3, -⟩ := hH j hj
    rw [hceil] at h1 ⊢
    linarith
  · rw [hord] at hm
    exact (hEm m hm).trans (by norm_num)
  · rw [hA]
    exact (hglob S hS x).trans
      (mul_le_mul_of_nonneg_right hAA2 (transferSquares_wp_nonneg _ _ hc _))
  · exact (hcellm S hS _ _ (hres I x) m hm).trans (hfin _)
  · rw [one_mul]
    exact (hglob S hS x).trans (hfin x)
  · rw [one_mul]
    exact (hcellm S hS B x hx m hm).trans (hfin x)
  · exact (hglob S hS _).trans
      (mul_le_mul_of_nonneg_right hCin (transferSquares_wp_nonneg _ _ hc _))
  · exact fun m hm => (hcellm S hS _ _ (hres I x) m hm).trans
      (mul_le_mul_of_nonneg_right hCin (transferSquares_wp_nonneg _ _ hc _))


end Anderson2D.Unif
