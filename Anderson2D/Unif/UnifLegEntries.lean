module

public import Anderson2D.Unif.UniformEst
public import Anderson2D.Unif.WarmEntry
public import Anderson2D.Flow.HighImprove

/-!
# The entrances of the legs of §18.2

§18.2 [re:uniform] with §9.2.2 [sc-B19-4], §9.2.4 [sc-B19-12] and §10.2.6 [sc-B20-6]: the
deterministic start of every leg of a multi-leg run. At the warm entrance, the node-0 premises
of the leg recovery hold for leg 0; at the outgoing trace of a return where the common event and
(9.2) hold, the conclusions (10.9)–(10.12) hold and the node-0 premises hold for the next leg.
Both come with the start bounds (10.26) and the absorption bound on the resolvent.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

/-- The start of a leg at time `i` for the leg schedule (9.18)–(9.19) [eq-B19-19-704]
[eq-B19-19-707]: on every `(1/2, 2)`-comparable grid of rectangles at scale `ℓ_i`, the node-0
premises of the leg recovery (the node tests, the margin four under the ceilings (9.5)
[eq-B19-19-706] with `H₁₂₀⁺`, (9.20) [eq-B19-19-705] at orders `k` and `4k`, the incoming cell
bounds `C_in`); `log 𝔪 ≤ i`; the entry bound (10.26) `log max(2, |ν| + 1/y, |G|) ≤ i_c` with
`log 𝔪 ≤ i_c`; the envelope `log max(y, 1/y) ≤ i_e`, `log max(|ν|, 1) ≤ i_e`; and
`max(|ν|, 1/y) ≤ e^{i_e}`. -/
def LegStart {l : ℕ} [NeZero l] (d : RespData l) (γ i : ℝ) (k : ℕ)
    (δk δn Cinit A0 Ap lamA lamOp C₀ : ℝ) (Hc Hp : ℕ → ℝ) (H120p Cin env ic ie : ℝ) : Prop :=
  (∀ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / γ) i) →
      (∀ I, IsRect (cellSet G I)) →
      LegEntry (legSched k δk δn Cinit i A0 Ap lamA lamOp) d i G C₀ Hc
        (Function.update Hp 120 H120p) env Cin k) ∧
    Real.log (1 / γ) ≤ i ∧ Real.log (1 / γ) ≤ ic ∧ LogCapLe d ic ∧ EnvLe d ie 0 ∧
    ∀ x, max ‖d.ν x‖ (1 / d.y x) ≤ Real.exp ie

/-- The conclusions (10.9)–(10.12) of §10.2.1 from the incoming trace `d` to the outgoing state
`ds` of a return at time `T`, on some grid comparable to `ℓ(d)` at `κ±`, with error `Cρ`, column
constants `D_j`, operator bound `A′_k` and high-order tolerance `10^{−12}`. -/
def LegTransfer {l : ℕ} [NeZero l] (d ds : RespData l) (κm κp : ℝ) (k : ℕ)
    (C ρ ρ₁ τ T : ℝ) (Dc : ℕ → ℝ) (Ak : ℝ) : Prop :=
  ∃ cg' : Spatial.CellGrid l, cg'.Comparable κm κp (ellOf d) ∧
    TransferConcl cg' d ds k C ρ ρ₁ τ T Dc Ak (1 / 10 ^ 12)

/-- The common event of §18.2 [re:uniform] at the incoming trace of the return `i` (entry cap
`e^{α_ret T_i}`, (10.7) at order `4m′`, (6.1) with error `1/4` at `ρ₀`, (10.8) through order
`m′ + 10` on the spaces `ran Δ_c + ℂe_x`), together with (9.2) with error `1/4` at
`ρ₁ = min(ρ₀, κ₋)` and (10.8) through order `m′ + 10` on the singleton spaces `ℂe_x` at every
site `x`. -/
def RetGood {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (cg : ℕ → Spatial.CellGrid l)
    (T : ℕ → ℝ) (αret q Hn An : ℝ) (m' : ℕ) (S : ℕ → ℝ) (m : ℂ) (ρ₀ κm : ℝ) (i : ℕ) : Prop :=
  UnifGood (R.datAt ω (i - 1) (R.ret i)) (cg i) (R.nc (i - 1)) (fun c => R.comp (i - 1) c ω)
      αret (T i) q Hn An (4 * m') (m' + 10) S m ρ₀ (1 / 4) ∧
    EmpErr (R.datAt ω (i - 1) (R.ret i)) m (min ρ₀ κm) (1 / 4) ∧
    ∀ x, SourceBoundOn (R.datAt ω (i - 1) (R.ret i))
      (srcSpace (0 : Matrix (Site l) (Site l) ℂ) x) (Real.exp (-(T i / 200))) (m' + 10) S

/-! ### The change of grid at the high order

The order-`4k` bounds of §9.2.2 [sc-B19-4] at the warm entrance hold on the cells of the grid of
the entrance; on a set `B` meeting at most `N` of these cells (7.9), the triangle inequality
`ρ_{yB} ≤ ρ_{yU} + κ₊` for a cell `U` meeting `B` carries them to `B`. -/

section Regrid

variable {l : ℕ} [NeZero l]

/-- `‖0‖_{p,c} = 0` for `p > 0`. -/
private theorem legEnt_wNorm_zero (p : ℝ) (hp : 0 < p) (c : Site l → ℝ) :
    wNorm p c (0 : Site l → ℂ) = 0 := by
  unfold wNorm
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- A vector is the sum of its restrictions to the cells of a grid. -/
private theorem legEnt_decomp (G : Spatial.CellGrid l) (v : Site l → ℂ) :
    v = ∑ I : Fin G.k₁ × Fin G.k₂, restrictTo (cellSet G I) v := by
  funext a
  rw [Finset.sum_apply]
  simp [restrictTo, cellSet]

omit [NeZero l] in
/-- `(1 + a)^k ≤ 2^k(1 + a^k)` for `a ≥ 0`. -/
private theorem legEnt_pow_le {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (1 + a) ^ k ≤ 2 ^ k * (1 + a ^ k) := by
  rcases le_total a 1 with h | h
  · calc (1 + a) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ ≤ 2 ^ k * (1 + a ^ k) := le_mul_of_one_le_right (by positivity)
          (by linarith [pow_nonneg ha k])
  · calc (1 + a) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * a ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + a ^ k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The change of grid at order `k`: if on the cells `U` of a grid `G` comparable at
`ℓ = h^{−1/2}` both `‖S P_U x‖_{4,c}` and `‖(w₀ρ_{·U})^k S P_U x‖_{4,c}` are at most
`C_w‖P_U x‖_{4/3,c}`, then for `0 ≤ w ≤ w₀ ≤ 1` and `x` supported on a set `B` meeting at most `N`
cells ((7.9) at `b′ = 3`), `‖(wρ_{·B})^k S x‖_{4,c} ≤ (2κ̄)^k · 2C_w · N ‖x‖_{4/3,c}` with
`κ̄ = max(1, κ₊)`. -/
private theorem legEnt_regrid (d : RespData l) (hmass : ∀ a, 0 < d.mass a) (hh : 0 < d.h)
    {κm κp : ℝ} (hκp : 0 ≤ κp) (G : Spatial.CellGrid l)
    (hG : G.Comparable κm κp (1 / Real.sqrt d.h)) (k : ℕ) {w w₀ Cw : ℝ} (hw : 0 ≤ w)
    (hww : w ≤ w₀) (hw₀ : w₀ ≤ 1) (hCw : 0 ≤ Cw) (S : Matrix (Site l) (Site l) ℂ)
    (hcell : ∀ (U : Fin G.k₁ × Fin G.k₂) (x : Site l → ℂ),
      wNorm 4 d.mass (S *ᵥ restrictTo (cellSet G U) x) ≤
          Cw * wNorm (4 / 3) d.mass (restrictTo (cellSet G U) x) ∧
        wNorm 4 d.mass (fun y => (((w₀ * rhoSet d (cellSet G U) y) ^ k : ℝ) : ℂ) *
          (S *ᵥ restrictTo (cellSet G U) x) y) ≤
          Cw * wNorm (4 / 3) d.mass (restrictTo (cellSet G U) x))
    (B : Finset (Site l)) {N : ℝ}
    (hpack : B.Nonempty →
      ∑ I, (⨅ x : {x // G.cell x = I}, (1 + 1 * rhoSet d B x)) ^ (-(3 : ℝ)) ≤ N)
    (x : Site l → ℂ) (hx : ∀ a ∉ B, x a = 0) :
    wNorm 4 d.mass (fun y => (((w * rhoSet d B y) ^ k : ℝ) : ℂ) * (S *ᵥ x) y) ≤
      (2 * max 1 κp) ^ k * (2 * Cw) * N * wNorm (4 / 3) d.mass x := by
  rcases B.eq_empty_or_nonempty with hB | hB
  · have hx0 : x = 0 := funext fun a => hx a (by rw [hB]; exact Finset.notMem_empty a)
    rw [hx0, detect_wNorm_zero_vec, legEnt_wNorm_zero (4 / 3) (by norm_num), mul_zero]
  have hx0 := detect_wNorm_nonneg (4 / 3) d.mass hmass x
  set κb := max 1 κp with hκb
  have hκb1 : 1 ≤ κb := le_max_left _ _
  have hκbp : κp ≤ κb := le_max_right _ _
  set cf := (2 * κb) ^ k with hcf
  have hcf0 : 0 ≤ cf := by positivity
  set f : Site l → ℝ := fun y => (w * rhoSet d B y) ^ k with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => pow_nonneg (mul_nonneg hw (detect_rhoSet_nonneg d B y)) k
  have hsum : (fun y => (f y : ℂ) * (S *ᵥ x) y) = fun y => ∑ U : Fin G.k₁ × Fin G.k₂,
      (f y : ℂ) * (S *ᵥ restrictTo (cellSet G U) x) y := by
    funext y
    conv_lhs => rw [legEnt_decomp G x]
    rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.mul_sum]
  change wNorm 4 d.mass (fun y => (f y : ℂ) * (S *ᵥ x) y) ≤ _
  rw [hsum]
  refine (detect_wNorm_sum Finset.univ 4 (by norm_num) _ hmass _).trans ?_
  have hterm : ∀ U : Fin G.k₁ × Fin G.k₂,
      wNorm 4 d.mass (fun y => (f y : ℂ) * (S *ᵥ restrictTo (cellSet G U) x) y) ≤
        cf * (2 * Cw) * wNorm (4 / 3) d.mass x *
          (⨅ z : {z // G.cell z = U}, (1 + 1 * rhoSet d B z)) ^ (-(3 : ℝ)) := by
    intro U
    by_cases hU : ∃ b ∈ B, G.cell b = U
    · obtain ⟨b, hbB, hbU⟩ := hU
      have hX : (⨅ z : {z // G.cell z = U}, (1 + 1 * rhoSet d B z)) = 1 := by
        have hne : Nonempty {z // G.cell z = U} := ⟨⟨b, hbU⟩⟩
        refine le_antisymm ?_ (le_ciInf fun z => ?_)
        · refine (ciInf_le (Set.finite_range _).bddBelow (⟨b, hbU⟩ : {z // G.cell z = U})).trans ?_
          simp only [detect_rhoSet_self d B b hbB, mul_zero, add_zero, le_refl]
        · have := detect_rhoSet_nonneg d B z
          linarith
      rw [hX, Real.one_rpow, mul_one]
      have hbU' : b ∈ cellSet G U := Finset.mem_filter.2 ⟨Finset.mem_univ _, hbU⟩
      have hdiamU : ∀ a ∈ cellSet G U, ∀ a' ∈ cellSet G U, d.rho a a' ≤ κp :=
        fun a ha a' ha' => detect_cell_diam d G κm κp hG hh a a'
          ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 ha').2.symm)
      have hpt : ∀ y, ‖(f y : ℂ) * (S *ᵥ restrictTo (cellSet G U) x) y‖ ≤
          cf * ‖(S *ᵥ restrictTo (cellSet G U) x) y‖ +
            cf * ‖((((w₀ * rhoSet d (cellSet G U) y) ^ k : ℝ) : ℂ) *
              (S *ᵥ restrictTo (cellSet G U) x) y)‖ := by
        intro y
        set a := w₀ * rhoSet d (cellSet G U) y with ha
        have ha0 : 0 ≤ a := mul_nonneg (hw.trans hww) (detect_rhoSet_nonneg d _ y)
        have hρ := detect_rhoSet_cell d B (cellSet G U) κp b hbB hbU' hdiamU y
        have h1 : w * rhoSet d B y ≤ κb * (1 + a) := by
          have e1 : w * rhoSet d B y ≤ w₀ * rhoSet d B y :=
            mul_le_mul_of_nonneg_right hww (detect_rhoSet_nonneg d B y)
          have e2 : w₀ * rhoSet d B y ≤ a + w₀ * κp := by
            rw [ha, ← mul_add]
            exact mul_le_mul_of_nonneg_left hρ (hw.trans hww)
          have e3 : w₀ * κp ≤ κp := by nlinarith
          have e4 : a ≤ κb * a := le_mul_of_one_le_left ha0 hκb1
          nlinarith
        have h2 : f y ≤ cf * (1 + a ^ k) := by
          calc f y = (w * rhoSet d B y) ^ k := rfl
            _ ≤ (κb * (1 + a)) ^ k :=
                pow_le_pow_left₀ (mul_nonneg hw (detect_rhoSet_nonneg d B y)) h1 k
            _ = κb ^ k * (1 + a) ^ k := mul_pow _ _ _
            _ ≤ κb ^ k * (2 ^ k * (1 + a ^ k)) :=
                mul_le_mul_of_nonneg_left (legEnt_pow_le ha0 k) (by positivity)
            _ = cf * (1 + a ^ k) := by rw [hcf, mul_pow]; ring
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (hf0 y), abs_of_nonneg (pow_nonneg ha0 k)]
        nlinarith [norm_nonneg ((S *ᵥ restrictTo (cellSet G U) x) y)]
      refine (detect_wNorm_comb d.mass hmass _ _ _ cf cf hcf0 hcf0 hpt).trans ?_
      have h1 := (hcell U x).1
      have h2 := (hcell U x).2
      have h3 := detect_wNorm_restrict (4 / 3) (by norm_num) _ hmass (cellSet G U) x
      have h4 := detect_wNorm_nonneg (4 / 3) _ hmass (restrictTo (cellSet G U) x)
      have h5 : Cw * wNorm (4 / 3) d.mass (restrictTo (cellSet G U) x) ≤
          Cw * wNorm (4 / 3) d.mass x := mul_le_mul_of_nonneg_left h3 hCw
      nlinarith
    · have hz : restrictTo (cellSet G U) x = 0 := by
        funext a
        unfold restrictTo
        split_ifs with ha
        · exact hx a fun haB => hU ⟨a, haB, (Finset.mem_filter.1 ha).2⟩
        · rfl
      rw [hz, detect_wNorm_zero_vec]
      have hX : 0 ≤ (⨅ z : {z // G.cell z = U}, (1 + 1 * rhoSet d B z)) ^ (-(3 : ℝ)) :=
        Real.rpow_nonneg (Real.iInf_nonneg fun z => by
          have := detect_rhoSet_nonneg d B z
          linarith) _
      exact mul_nonneg (mul_nonneg (mul_nonneg hcf0 (by linarith)) hx0) hX
  calc ∑ U : Fin G.k₁ × Fin G.k₂,
        wNorm 4 d.mass (fun y => (f y : ℂ) * (S *ᵥ restrictTo (cellSet G U) x) y)
      ≤ ∑ U : Fin G.k₁ × Fin G.k₂, cf * (2 * Cw) * wNorm (4 / 3) d.mass x *
          (⨅ z : {z // G.cell z = U}, (1 + 1 * rhoSet d B z)) ^ (-(3 : ℝ)) :=
        Finset.sum_le_sum fun U _ => hterm U
    _ = cf * (2 * Cw) * wNorm (4 / 3) d.mass x * ∑ U : Fin G.k₁ × Fin G.k₂,
          (⨅ z : {z // G.cell z = U}, (1 + 1 * rhoSet d B z)) ^ (-(3 : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ cf * (2 * Cw) * wNorm (4 / 3) d.mass x * N :=
        mul_le_mul_of_nonneg_left (hpack hB) (mul_nonneg (mul_nonneg hcf0 (by linarith)) hx0)
    _ = cf * (2 * Cw) * N * wNorm (4 / 3) d.mass x := by ring

end Regrid

/-! ### The start bounds and the moments -/

section Start

variable {l : ℕ} [NeZero l]

/-- `J_j ≤ J_0 + J_n` for `j ≤ n` at positive masses (`ρ^{2j} ≤ 1 + ρ^{2n}`). -/
private theorem legEnt_J_le (d : RespData l) (hc : ∀ a, 0 < d.mass a) {j n : ℕ} (hjn : j ≤ n) :
    d.J j ≤ d.J 0 + d.J n := by
  unfold RespData.J
  refine ciSup_le fun a => ?_
  have h0 := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
    (Set.finite_range _).bddAbove a
  have hn := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * n) * d.D a b ^ 2)
    (Set.finite_range _).bddAbove a
  refine le_trans ?_ (add_le_add h0 hn)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hρ := detect_rho_nonneg d a b
  have hp : d.rho a b ^ (2 * j) ≤ d.rho a b ^ (2 * 0) + d.rho a b ^ (2 * n) := by
    rw [Nat.mul_zero, pow_zero]
    rcases le_total (d.rho a b) 1 with h | h
    · have : d.rho a b ^ (2 * j) ≤ 1 := pow_le_one₀ hρ h
      linarith [pow_nonneg hρ (2 * n)]
    · have : d.rho a b ^ (2 * j) ≤ d.rho a b ^ (2 * n) := pow_le_pow_right₀ h (by omega)
      linarith
  have hm := (hc b).le
  have hD := sq_nonneg (d.D a b)
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hm) hD
  linarith

/-- `LΛ ≥ λ_opA²‖x‖_{4/3,c}` for an amplitude `A ≥ 1` (§7.1.1). -/
private theorem legEnt_LLam (sc : Schedule) {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (s : ℝ)
    (hl : 0 < sc.lamOp) (hA : 1 ≤ sc.A s) (x : Site l → ℂ) :
    sc.lamOp * sc.A s ^ 2 * wNorm (4 / 3) c x ≤ sc.Lfun s * sc.Lam c s x := by
  have hA0 : 0 < sc.A s := by linarith
  have e : sc.A s ^ (2 + dExp) * sc.A s ^ (-dExp) = sc.A s ^ 2 := by
    rw [← Real.rpow_add hA0, show (2 + dExp + -dExp) = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hb := detect_wNorm_nonneg bStar c hc x
  have hp : 0 ≤ sc.lamOp * sc.A s ^ (2 + dExp) := mul_nonneg hl.le (Real.rpow_nonneg hA0.le _)
  unfold Schedule.Lfun Schedule.Lam
  calc sc.lamOp * sc.A s ^ 2 * wNorm (4 / 3) c x
      = sc.lamOp * sc.A s ^ (2 + dExp) * (sc.A s ^ (-dExp) * wNorm (4 / 3) c x) := by
        rw [← e]; ring
    _ ≤ sc.lamOp * sc.A s ^ (2 + dExp) *
        (wNorm bStar c x + sc.A s ^ (-dExp) * wNorm (4 / 3) c x) :=
        mul_le_mul_of_nonneg_left (by linarith) hp

/-- `LΛ ≥ 0` for `λ_op > 0`, `A ≥ 1` and positive masses. -/
private theorem legEnt_LLam_nonneg (sc : Schedule) {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (s : ℝ)
    (hl : 0 < sc.lamOp) (hA : 1 ≤ sc.A s) (x : Site l → ℂ) : 0 ≤ sc.Lfun s * sc.Lam c s x :=
  le_trans (mul_nonneg (mul_nonneg hl.le (sq_nonneg _)) (detect_wNorm_nonneg _ c hc x))
    (legEnt_LLam sc hc s hl hA x)

/-- The entry bound (10.26) grows with its exponent. -/
private theorem legEnt_logCap_mono {d : RespData l} {a b : ℝ} (h : LogCapLe d a) (hab : a ≤ b) :
    LogCapLe d b := fun x x' z => (h x x' z).trans (Real.exp_le_exp.2 hab)

/-- The start bounds (10.26) at a state `(Z, t)` of a real symmetric `H₀ + diag Z` with `𝔪 = 1/γ`:
from `|ν_x| + 1/y_x ≤ e^{i_e}` with `y > 0`, the absorption `‖G‖ ≤ 1/(β min y)` with
`β = γe^{−t}` gives `log max(2, |ν| + 1/y, |G|) ≤ i_e + t + log 𝔪 + log 2`, and the envelope
`log max(y, 1/y) ≤ i_e`, `log max(|ν|, 1) ≤ i_e`, `max(|ν|, 1/y) ≤ e^{i_e}` holds. -/
private theorem legEnt_start (H0 : Matrix (Site l) (Site l) ℂ) (E γ t ie : ℝ) (Z : Site l → ℝ)
    (hH : RealSym H0) (hγ : 0 < γ) (hie : 0 ≤ ie) (ht : 0 ≤ t + Real.log (1 / γ))
    (hy : ∀ a, 0 < (stateData' H0 E γ (Z, t)).y a)
    (hΛ : ∀ a, ‖(stateData' H0 E γ (Z, t)).ν a‖ + 1 / (stateData' H0 E γ (Z, t)).y a ≤
      Real.exp ie) :
    LogCapLe (stateData' H0 E γ (Z, t)) (ie + t + Real.log (1 / γ) + Real.log 2) ∧
      EnvLe (stateData' H0 E γ (Z, t)) ie 0 ∧
      ∀ x, max ‖(stateData' H0 E γ (Z, t)).ν x‖ (1 / (stateData' H0 E γ (Z, t)).y x) ≤
        Real.exp ie := by
  set d := stateData' H0 E γ (Z, t) with hd
  have hRS : RealSym (respHam' H0 Z) := by
    refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hyl : ∀ a, Real.exp (-ie) ≤ (d.ν a).im := fun a => by
    have h1 : 1 / d.y a ≤ Real.exp ie := by linarith [hΛ a, norm_nonneg (d.ν a)]
    rw [Real.exp_neg, ← one_div]
    rwa [one_div_le (hy a) (Real.exp_pos _)] at h1
  obtain ⟨-, hop⟩ := pencil_inv_le (E := E) hRS hβ (Real.exp_pos (-ie)) hyl
  have hGe : ∀ x' z, ‖d.G x' z‖ ≤ Real.exp (ie + t + Real.log (1 / γ)) := by
    intro x' z
    have h1 := runHypCaps_entry_le (by positivity) hop x' z
    have e : 1 / (d.β * Real.exp (-ie)) = Real.exp (ie + t + Real.log (1 / γ)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
      change 1 / (remVar γ t * Real.exp (-ie)) = _
      rw [remVar, Real.exp_neg, Real.exp_neg]
      field_simp
    rw [← e]
    exact h1
  have hE1 : Real.exp ie ≤ Real.exp (ie + t + Real.log (1 / γ)) :=
    Real.exp_le_exp.2 (by linarith)
  have hE2 : 1 ≤ Real.exp (ie + t + Real.log (1 / γ)) := Real.one_le_exp (by linarith)
  refine ⟨fun x x' z => ?_, fun x => ⟨max_le ?_ ?_, max_le ?_ ?_⟩, fun x => max_le ?_ ?_⟩
  · rw [Real.exp_add _ (Real.log 2), Real.exp_log (by norm_num)]
    refine max_le (by linarith) (max_le ?_ ?_)
    · linarith [hΛ x]
    · linarith [hGe x' z]
  · have h1 : d.y x ≤ ‖d.ν x‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
    linarith [hΛ x, (one_div_pos.2 (hy x)).le]
  · linarith [hΛ x, norm_nonneg (d.ν x)]
  · rw [add_zero]
    linarith [hΛ x, (one_div_pos.2 (hy x)).le]
  · rw [add_zero]
    exact Real.one_le_exp hie
  · linarith [hΛ x, (one_div_pos.2 (hy x)).le]
  · linarith [hΛ x, norm_nonneg (d.ν x)]

end Start

/-! ### The scalar rows of the later legs -/

/-- The regularizer row of the charge: with `K ≥ 1`, `K ≤ e^a`, `τ ≤ 1/40000`,
`α ≤ τ/10⁵` and `5a + 8 ≤ T/250`, `e^{−T/200}(K + K²e^{5τT})²(Ke^{αT} + e^{−T/200}) ≤ 1`. -/
private theorem legEnt_rowReg {K a τ α T : ℝ} (hK : 1 ≤ K) (hKa : K ≤ Real.exp a) (ha : 0 ≤ a)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 40000) (hα : 0 ≤ α) (hατ : α ≤ τ / 10 ^ 5)
    (hT : 5 * a + 8 ≤ T / 250) :
    Real.exp (-(1 / 200 * T)) * (K + K ^ 2 * Real.exp (5 * τ * T)) ^ 2 *
      (K * Real.exp (α * T) + Real.exp (-(1 / 200 * T))) ≤ 1 := by
  have hT0 : 0 ≤ T := by linarith
  set X := Real.exp (5 * τ * T) with hX
  set Y := Real.exp (α * T) with hY
  set W := Real.exp (-(1 / 200 * T)) with hW
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hY1 : 1 ≤ Y := Real.one_le_exp (by positivity)
  have hW0 : 0 < W := Real.exp_pos _
  have hW1 : W ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hK0 : 0 < K := by linarith
  have h1 : K + K ^ 2 * X ≤ 2 * (K ^ 2 * X) := by nlinarith
  have h2 : K * Y + W ≤ 2 * (K * Y) := by nlinarith
  have h3 : (K + K ^ 2 * X) ^ 2 ≤ (2 * (K ^ 2 * X)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hK5 : K ^ 5 ≤ Real.exp (5 * a) := by
    rw [show 5 * a = (5 : ℕ) * a by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hK0.le hKa 5
  have hexp : X ^ 2 * Y * W ≤ Real.exp (-(T / 250)) := by
    rw [hX, hY, hW, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  have h8 : 8 * Real.exp (-8) ≤ 1 := by
    have := Real.add_one_le_exp 8
    rw [Real.exp_neg]
    rw [mul_inv_le_iff₀ (Real.exp_pos 8)]
    linarith
  calc W * (K + K ^ 2 * X) ^ 2 * (K * Y + W)
      ≤ W * (2 * (K ^ 2 * X)) ^ 2 * (2 * (K * Y)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 hW0.le) h2 (by positivity) (by positivity)
    _ = 8 * K ^ 5 * (X ^ 2 * Y * W) := by ring
    _ ≤ 8 * Real.exp (5 * a) * Real.exp (-(T / 250)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hK5 (by norm_num)) hexp (by positivity)
          (by positivity)
    _ = 8 * Real.exp (5 * a + -(T / 250)) := by rw [Real.exp_add]; ring
    _ ≤ 8 * Real.exp (-8) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
    _ ≤ 1 := h8

/-- The times of the returns increase: `T_1 ≤ T_i ≤ T_j` for `1 ≤ i ≤ j ≤ J`, from
`R_*T_i ≤ T_{i+1}`, `R_* ≥ 1` and `T_1 ≥ 0`. -/
private theorem legEnt_Tmono (T : ℕ → ℝ) (J : ℕ) (Rs : ℝ) (hRs : 1 ≤ Rs) (hT1 : 0 ≤ T 1)
    (hstep : ∀ i, 1 ≤ i → i < J → Rs * T i ≤ T (i + 1)) :
    ∀ i j, 1 ≤ i → i ≤ j → j ≤ J → T 1 ≤ T i ∧ T i ≤ T j := by
  have hlow : ∀ j, 1 ≤ j → j ≤ J → T 1 ≤ T j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro hjJ
      have h1 := ih (by omega)
      have h2 := hstep j hj (by omega)
      have h3 : T j ≤ Rs * T j := le_mul_of_one_le_left (by linarith) hRs
      linarith
  intro i j hi hij hjJ
  refine ⟨hlow i hi (by omega), ?_⟩
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have h1 := ih (by omega)
    have h2 := hstep j (by omega) (by omega)
    have h0 := hlow j (by omega) (by omega)
    have h3 : T j ≤ Rs * T j := le_mul_of_one_le_left (by linarith) hRs
    linarith

/-! ### The node-0 premises at the warm entrance -/

section Warm

variable {l : ℕ} [NeZero l]

/-- The node-0 premises of `leg_recovery'` at the warm entrance (§9.2.2 [sc-B19-4]) on every
`(1/2, 2)`-comparable grid `G`, for the leg schedule with weight `d_{4k}(t_w) ≤ w₀`: from (9.20)
[eq-B19-19-705] at the orders `k` and `4k`, the order-`4k` cell bounds `C_w` with weight `w₀` on the
grid `G₀` of the entrance, the bounds of `highImprove_start` for the constant schedule
`A ≡ A∘ + A₊` at order `k`, the cell counts `N₁`, `N₂` of (7.9) for sets of scaled diameter
`C₀` and `2`, the operator constants `λ_op(A∘ + A₊)²` and `C_in`, and the margin four under the
ceilings (9.5) [eq-B19-19-706]. -/
private theorem legEnt_entry0 (d : RespData l) (hh : 0 < d.h) (hmass : ∀ a, 0 < d.mass a)
    {κm κp C₀ : ℝ} (hκp : 0 ≤ κp) (G0 : Spatial.CellGrid l)
    (hG0 : G0.Comparable κm κp (ellOf d)) (k : ℕ) (hk : 600 ≤ k)
    (δk δn Cinit tw A0 Ap lamA lamOp : ℝ) (Hc Hp : ℕ → ℝ) (env Cin w₀ Cw Cinhi N₁ N₂ : ℝ)
    (hδn : 0 < δn) (hl : 0 < lamOp) (hA0 : 1 ≤ A0) (hAp : 0 ≤ Ap)
    (hww : dWeight δn Cinit tw tw ≤ w₀) (hw₀ : w₀ ≤ 1) (hCw : 0 ≤ Cw)
    (hwarm4 : w₀ ^ (4 * (4 * k)) * d.J (2 * (4 * k)) ≤ 1 / 10 ^ 12)
    (hwarmC : ∀ S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ (U : Fin G0.k₁ × Fin G0.k₂) (x : Site l → ℂ),
      wNorm 4 d.mass (S *ᵥ restrictTo (cellSet G0 U) x) ≤
          Cw * wNorm (4 / 3) d.mass (restrictTo (cellSet G0 U) x) ∧
        wNorm 4 d.mass (fun y => (((w₀ * rhoSet d (cellSet G0 U) y) ^ (4 * k) : ℝ) : ℂ) *
          (S *ᵥ restrictTo (cellSet G0 U) x) y) ≤
          Cw * wNorm (4 / 3) d.mass (restrictTo (cellSet G0 U) x))
    (hHI : ∀ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2 (ellOf d) →
      InitCells ⟨k, {k}, fun _ _ => δk, fun _ => A0 + Ap, lamOp⟩ d tw G Cinhi ∧
        GlobalNorm d ((A0 + Ap) ^ 2) ∧
        LocalTests ⟨k, {k}, fun _ _ => δk, fun _ => A0 + Ap, lamOp⟩ d tw C₀ (1 / 2))
    (hp1 : ∀ B : Finset (Site l), B.Nonempty → (∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ C₀) →
      ∑ I, (⨅ x : {x // G0.cell x = I}, (1 + 1 * rhoSet d B x)) ^ (-(3 : ℝ)) ≤ N₁)
    (hp2 : ∀ B : Finset (Site l), B.Nonempty → (∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ 2) →
      ∑ I, (⨅ x : {x // G0.cell x = I}, (1 + 1 * rhoSet d B x)) ^ (-(3 : ℝ)) ≤ N₂)
    (hCinhi : Cinhi ≤ Cin) (hCG2 : (2 * max 1 κp) ^ (4 * k) * (2 * Cw) * N₂ ≤ Cin)
    (hLhi : Cinhi ≤ lamOp * (A0 + Ap) ^ 2)
    (hL1 : (2 * max 1 κp) ^ (4 * k) * (2 * Cw) * N₁ ≤ lamOp * (A0 + Ap) ^ 2)
    (hL2 : (2 * max 1 κp) ^ (4 * k) * (2 * Cw) * N₂ ≤ lamOp * (A0 + Ap) ^ 2)
    (hmarg : ∀ j ∈ ({0, 60, 120} : Finset ℕ), d.J j ≤ (Hc j + Hp j) / 4 ∧ 0 ≤ Hc j + Hp j)
    (hR1 : δk ^ (4 * k) * d.J (2 * k) ≤ 1 / 10 ^ 12)
    (henv : ∀ a, ‖d.ν a‖ + 1 / d.y a ≤ env) :
    ∀ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2 (ellOf d) →
      LegEntry (legSched k δk δn Cinit tw A0 Ap lamA lamOp) d tw G C₀ Hc Hp env Cin k := by
  intro G hG
  set sc := legSched k δk δn Cinit tw A0 Ap lamA lamOp with hsc
  have hk4 : 4 * k ≠ k := by omega
  have hdk : sc.dw k tw = δk := by simp [hsc, legSched]
  have h4k : sc.dw (4 * k) tw = dWeight δn Cinit tw tw := by simp [hsc, legSched, hk4]
  have hA : sc.A tw = A0 + Ap := by simp [hsc, legSched, AWeight]
  have hLop : sc.lamOp = lamOp := rfl
  have hA1 : 1 ≤ sc.A tw := by rw [hA]; linarith
  have hLf :
      sc.Lfun tw = (⟨k, {k}, fun _ _ => δk, fun _ => A0 + Ap, lamOp⟩ : Schedule).Lfun tw := by
    simp only [Schedule.Lfun, hA]
    rfl
  have hLm : ∀ x, sc.Lam d.mass tw x =
      (⟨k, {k}, fun _ _ => δk, fun _ => A0 + Ap, lamOp⟩ : Schedule).Lam d.mass tw x := fun x => by
    simp only [Schedule.Lam, hA]
  have hLL : ∀ x, lamOp * (A0 + Ap) ^ 2 * wNorm (4 / 3) d.mass x ≤
      sc.Lfun tw * sc.Lam d.mass tw x := fun x => by
    have := legEnt_LLam sc hmass tw hl hA1 x
    rwa [hA, hLop] at this
  have hLL0 : ∀ x, 0 ≤ sc.Lfun tw * sc.Lam d.mass tw x :=
    fun x => legEnt_LLam_nonneg sc hmass tw hl hA1 x
  have hx43 : ∀ x, 0 ≤ wNorm (4 / 3) d.mass x := fun x => detect_wNorm_nonneg _ _ hmass x
  have hw0 : 0 ≤ dWeight δn Cinit tw tw := le_min hδn.le (Real.exp_pos _).le
  -- the order `4k` on a set meeting few cells of `G₀`
  have hreg : ∀ S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)), ∀ (B : Finset (Site l))
      (N : ℝ), (B.Nonempty →
        ∑ I, (⨅ x : {x // G0.cell x = I}, (1 + 1 * rhoSet d B x)) ^ (-(3 : ℝ)) ≤ N) →
      ∀ x : Site l → ℂ, (∀ a ∉ B, x a = 0) →
      wNorm 4 d.mass (fun y => (((dWeight δn Cinit tw tw * rhoSet d B y) ^ (4 * k) : ℝ) : ℂ) *
        (S *ᵥ x) y) ≤ (2 * max 1 κp) ^ (4 * k) * (2 * Cw) * N * wNorm (4 / 3) d.mass x :=
    fun S hS B N hN x hx => legEnt_regrid d hmass hh hκp G0 hG0 (4 * k) hw0 hww hw₀ hCw S
      (hwarmC S hS) B hN x hx
  -- (9.20) at the orders `k` and `4k`
  have hJ : ∀ n, 0 ≤ d.J n := detect_J_nonneg d hmass
  have hE : ∀ mm ∈ ({k, 4 * k} : Finset ℕ), sc.dw mm tw ^ (4 * mm) * d.J (2 * mm) ≤
      1 / 10 ^ 12 := by
    intro mm hmm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmm
    rcases hmm with rfl | rfl
    · rw [hdk]
      exact hR1
    · rw [h4k]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hww _) (hJ _)).trans hwarm4
  obtain ⟨hIC, hGN, hLT⟩ := hHI G hG
  have hcellG : ∀ I, ∀ a ∈ cellSet G I, ∀ b ∈ cellSet G I, d.rho a b ≤ 2 := fun I a ha b hb =>
    detect_cell_diam d G (1 / 2) 2 hG hh a b
      ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  have hres : ∀ (I : Fin G.k₁ × Fin G.k₂) (x : Site l → ℂ),
      ∀ a ∉ cellSet G I, restrictTo (cellSet G I) x a = 0 := fun I x a ha => by
    simp [restrictTo, ha]
  have hceil : ∀ j, ceilH (Hc j) (Hp j) tw tw = Hc j + Hp j := fun j => by simp [ceilH]
  have hcell4 : ∀ S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ (I : Fin G.k₁ × Fin G.k₂) (x : Site l → ℂ),
      wNorm 4 d.mass (fun y => (((dWeight δn Cinit tw tw * rhoSet d (cellSet G I) y) ^ (4 * k) :
        ℝ) : ℂ) * (S *ᵥ restrictTo (cellSet G I) x) y) ≤
        (2 * max 1 κp) ^ (4 * k) * (2 * Cw) * N₂ *
          wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) :=
    fun S hS I x => hreg S hS _ N₂ (fun hB => hp2 _ hB (hcellG I)) _ (hres I x)
  refine ⟨⟨fun j hj => ?_, ⟨fun m hm => ?_, fun S hS => ⟨fun x => ?_, fun I x m hm => ?_⟩⟩,
    fun B hB hadm x hx S hS => ⟨?_, fun m hm => ?_⟩, henv⟩, fun j hj => ?_, hE,
    fun S hS I x => ⟨?_, fun m hm => ?_⟩⟩
  · rw [hceil]
    linarith [hmarg j hj]
  · exact (hE m hm).trans (by norm_num)
  · rw [hA]
    exact hGN S hS x
  · simp only [sc, legSched, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · rw [hdk]
      have h1 := (hIC S hS I x).2 m (Finset.mem_singleton_self m)
      exact h1.trans ((mul_le_mul_of_nonneg_right hLhi (hx43 _)).trans (hLL _))
    · rw [h4k]
      exact (hcell4 S hS I x).trans ((mul_le_mul_of_nonneg_right hL2 (hx43 _)).trans (hLL _))
  · have h1 := (hLT B hB hadm x hx S hS).1
    have h2 := hLL0 x
    have e : 1 / 2 * (⟨k, {k}, fun _ _ => δk, fun _ => A0 + Ap, lamOp⟩ : Schedule).Lfun tw *
        (⟨k, {k}, fun _ _ => δk, fun _ => A0 + Ap, lamOp⟩ : Schedule).Lam d.mass tw x =
        1 / 2 * (sc.Lfun tw * sc.Lam d.mass tw x) := by
      rw [hLf, hLm]
      ring
    rw [e] at h1
    linarith
  · simp only [sc, legSched, Finset.mem_insert, Finset.mem_singleton] at hm
    have h2 := hLL0 x
    rcases hm with rfl | rfl
    · rw [hdk]
      have h1 := (hLT B hB hadm x hx S hS).2 m (Finset.mem_singleton_self m)
      have e : 1 / 2 * (⟨m, {m}, fun _ _ => δk, fun _ => A0 + Ap, lamOp⟩ : Schedule).Lfun tw *
          (⟨m, {m}, fun _ _ => δk, fun _ => A0 + Ap, lamOp⟩ : Schedule).Lam d.mass tw x =
          1 / 2 * (sc.Lfun tw * sc.Lam d.mass tw x) := by
        rw [hLf, hLm]
        ring
      rw [e] at h1
      exact h1.trans (by linarith)
    · rw [h4k]
      have h1 := hreg S hS B N₁ (fun hB' => hp1 B hB' hadm) x hx
      have h3 := (mul_le_mul_of_nonneg_right hL1 (hx43 x)).trans (hLL x)
      linarith
  · rw [hceil]
    exact (hmarg j hj).1
  · exact ((hIC S hS I x).1).trans (mul_le_mul_of_nonneg_right hCinhi (hx43 _))
  · simp only [sc, legSched, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · rw [hdk]
      exact ((hIC S hS I x).2 m (Finset.mem_singleton_self m)).trans
        (mul_le_mul_of_nonneg_right hCinhi (hx43 _))
    · rw [h4k]
      exact (hcell4 S hS I x).trans (mul_le_mul_of_nonneg_right hCG2 (hx43 _))

end Warm

/-- §18.2 [re:uniform], the entrances of the legs, in the order of choices of §9.2.4
[sc-B19-12], §10.2.6 [sc-B20-6] and §18.2: `C_init` and the column constants `C_j` first; then
`m′`, `H_n`, `S`, `τ`, `α_ret`; then `C₁`, `R_*`; then the high warm bound `C_k`, the operator
bound `A_n`, and `A′_k`, `C` of (10.9)–(10.12); then the ceilings `H°`, `H⁺`, `H₁₂₀⁺` with the
margin rows `16(D_{j/2} + 1)⁴ ≤ H_j° + H_j⁺`, the weights `δ_k`, `δ_n` with (9.20)
[eq-B19-19-705] at order `m′`, and `λ_op`; then `C_in`, `A∘`, `A₊`, `λ_A`; then the volume and
rank coefficients. On the warm entrance, leg 0 starts at `t_w` with the envelope `K_f e^{ε_i t_w}`,
`i_c = (2 + ε_i⁺)t_w + log 2K_f⁺` and `i_e = ε_i⁺t_w + log K_f⁺`. At the outgoing trace of every
return `1 ≤ i ≤ J` where the common event and (9.2) at `ρ₁` hold at the incoming trace, the
conclusions (10.9)–(10.12) hold with `ρ = 2r_{i−1}γ`, and leg `i` starts at `T_i` with the
envelope `e^{7τT_i}`, `i_c = (2 + 7τ)T_i + log 2` and `i_e = 7τT_i`. -/
theorem uniform_legEntries' (q : ℝ) (hq : 0 < q ∧ q < 1)
    (aH κm κp ρ₀ cK D qin εi Kf Cm ym b B : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) (hD : 80 ≤ D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2) (hqin : 0 ≤ qin ∧ qin < q)
    (hb : 0 < b ∧ b ≤ B) (hlow : 0 ∈ low ∧ 60 ∈ low) (hym : 1 ≤ ym) (C₀ : ℝ) (hC₀ : 5 < C₀) :
    ∃ Cinit : ℝ, 2 ≤ Cinit ∧ 2 * max εi 0 + 4 ≤ Cinit ∧ ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (m' : ℕ) (Hn : ℝ) (S : ℕ → ℝ), 600 ≤ m' → 0 < Hn → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ τ : ℝ, 0 < τ → τ ≤ min (1 / 40000) (1 / (1000 * ((m' : ℝ) + 15))) →
    ∀ αret : ℝ, 0 < αret → αret ≤ τ / 10 ^ 5 →
    ∃ C1E : ℝ, 1 ≤ C1E ∧
    ∀ Ck : ℝ, 0 ≤ Ck → ∀ An : ℝ, 0 < An → ∃ Ak C : ℝ, 0 < Ak ∧ 0 < C ∧
    ∀ (Hc Hp : ℕ → ℝ) (H120p δk δn lamOp : ℝ),
      (∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc j) →
      (∀ j ∈ ({0, 60} : Finset ℕ), 4 * max (K j) 0 ≤ Hp j) →
      4 * (max (K 0) 0 + Ck) ≤ H120p →
      (∀ j ∈ ({0, 60, 120} : Finset ℕ),
        16 * (Cj (j / 2) * (1 + S (j / 2)) ^ (2 * (j / 2) + 6) + 1) ^ 4 ≤
          Hc j + Function.update Hp 120 H120p j) →
      0 < δk → δk ≤ 1 → 0 < δn → δn ≤ 1 → 0 < lamOp → lamOp ≤ 1 →
      δk ^ (4 * m') * Ck ≤ 1 / 10 ^ 12 →
      δk ^ (4 * m') * (4 * (Cj m' * (1 + S m') ^ (2 * m' + 6) + 1) ^ 4) ≤ 1 / 10 ^ 12 →
    ∃ Cin₀ Ap₀ : ℝ, ∀ Cin A0 Ap lamA : ℝ, Cin₀ ≤ Cin → 1 ≤ A0 → Ap₀ ≤ Ap → 0 ≤ lamA →
    ∃ cpE aE : ℝ, 0 < cpE ∧ 0 < aE ∧ ∀ cp a0 : ℝ, 0 < cp → cp ≤ cpE → 0 < a0 → a0 ≤ aE →
    ∀ gp : GuardPar, gp.q = q → ∀ C1 Rs : ℝ, C1E ≤ C1 → 1 ≤ Rs → ∀ AF N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (R : LegRun l n Ωs)
      (Ng tw : ℝ) (T : ℕ → ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l)
      (G0 : Spatial.CellGrid l) (m : ℂ) (A : Set (GridSpace (Site l) n Ωs)),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) →
      (∀ i ω, HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ cK)) →
      (∀ i, T i = gridTime (R.leg 0).g (R.ret i)) → T 0 = tw → C1 * (1 + tw) ≤ T 1 →
      (∀ i, 1 ≤ i → i < R.J → Rs * T i ≤ T (i + 1)) → Real.log (1 / (R.leg 0).γ) ≤ tw →
      T R.J ≤ pVol l / 100 → 1 / (R.leg 0).γ ≤ l →
      pVol l * (R.leg 0).γ ≤ cp →
      (∀ i, ((rk i : ℝ) + 1) * (R.leg 0).γ ≤ a0) →
      (∀ i c ω, c < R.nc i →
        OrdComp (R.comp i c ω) (R.supp i c ω) (rk i) ((1 / (R.leg 0).γ) ^ cK)) →
      (∀ i c c' ω, c < R.nc i → c' < R.nc i → c ≠ c' →
        Separated (R.supp i c ω) (R.supp i c' ω) (T (i + 1))) →
      (∀ i c ω, c < R.nc i → (R.acc i c ω ↔ ∀ x, InverseTests (R.datAt ω i (R.ret (i + 1)))
        (R.comp i c ω) (R.supp i c ω) x (Real.exp (5 * τ * T (i + 1)))
          (Real.exp (-(2 * τ * T (i + 1)))))) →
      (∀ i, (cg i).Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T i))) →
      (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0
          low K ∧ EntranceHigh (R.datAt ω 0 (R.ret 0)) m' Ck G0 ∧
        ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8) →
      (∀ ω ∈ A, ∀ env : ℝ, Kf * Real.exp (εi * tw) ≤ env →
        LegStart ((R.leg 0).dat ω 0) (R.leg 0).γ tw m' δk δn Cinit A0 Ap lamA lamOp C₀ Hc Hp
          H120p Cin env ((2 + max εi 0) * tw + Real.log (2 * max Kf 1))
          (max εi 0 * tw + Real.log (max Kf 1))) ∧
      ∀ ω ∈ A, ∀ i ∈ Finset.Icc 1 R.J, RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i →
        LegTransfer (R.datAt ω (i - 1) (R.ret i)) ((R.leg i).dat ω 0) κm κp m' C
            (2 * (rk (i - 1) : ℝ) * (R.leg 0).γ) (min ρ₀ κm) τ (T i)
            (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak ∧
          ∀ env : ℝ, Real.exp (7 * τ * T i) ≤ env →
            LegStart ((R.leg i).dat ω 0) (R.leg 0).γ (T i) m' δk δn Cinit A0 Ap lamA lamOp C₀ Hc
              Hp H120p Cin env ((2 + 7 * τ) * T i + Real.log 2) (7 * τ * T i) := by
  obtain ⟨hq0, hq1⟩ := hq
  obtain ⟨hκ0, hκ14, hκp⟩ := hκ
  have hκmp : κm ≤ κp := by linarith only [hκ14, hκp]
  have hκp0 : 0 ≤ κp := by linarith only [hκp]
  set εp := max εi 0 with hεp
  set Kfp := max Kf 1 with hKfp
  have hεp0 : 0 ≤ εp := le_max_right _ _
  have hKfp1 : 1 ≤ Kfp := le_max_right _ _
  -- `C_init` from the warm entrance at `(c_K⁺, ε_i⁺, K_f⁺)`, raised to `2ε_i⁺ + 4`
  obtain ⟨Cw, hCw2, hW⟩ := warm_entry aH (max cK 0) qin εp Kfp Cm ym ρ₀ (1 / 8) b B κm κp low K
    (le_max_right _ _) hεp0 (lt_of_lt_of_le one_pos hKfp1) ⟨hqin.1, hqin.2.trans hq1⟩ hlow.1
  set Cinit := max Cw (2 * εp + 4) with hCinit
  -- the column constants of §10.2.1 at `ρ₁ = min(ρ₀, κ₋)`
  set ρ₁ := min ρ₀ κm with hρ₁
  have hρ₁0 : 0 < ρ₁ := lt_min hρ.1 hκ0
  have hρ₁κ : ρ₁ ≤ κm := min_le_right _ _
  set Cmp := max Cm 0 with hCmp
  have hCmp0 : 0 ≤ Cmp := le_max_right _ _
  have hchi0 : 0 < (Cmp + 1 / 4) ^ 2 * (κp + 1) ^ 2 := by
    have h1 : 0 < Cmp + 1 / 4 := by linarith only [hCmp0]
    have h2 : 0 < κp + 1 := by linarith only [hκp]
    positivity
  have hclo0 : 0 < min ((ym - 1 / 4) ^ 2 * ρ₁ ^ 2) ((Cmp + 1 / 4) ^ 2 * (κp + 1) ^ 2) :=
    lt_min (by
      have : 0 < ym - 1 / 4 := by linarith only [hym]
      have := hρ₁0
      positivity) hchi0
  obtain ⟨Cj, hCj, hTR⟩ := uniform_transfer_root κm κp
    (min ((ym - 1 / 4) ^ 2 * ρ₁ ^ 2) ((Cmp + 1 / 4) ^ 2 * (κp + 1) ^ 2))
    ((Cmp + 1 / 4) ^ 2 * (κp + 1) ^ 2) ⟨hκ0, hκmp⟩ ⟨hclo0, min_le_right _ _⟩
  refine ⟨Cinit, hCw2.trans (le_max_left _ _), le_max_right _ _, Cj, hCj, ?_⟩
  intro m' Hn S hm' hHn hSm hS1 τ hτ hτb αret hα hατ
  have hτ1 : τ ≤ 1 / 40000 := hτb.trans (min_le_left _ _)
  have hατ100 : αret ≤ τ / 100 := hατ.trans (by linarith)
  have hKc0 : 0 < max cK 1 := lt_max_of_lt_right one_pos
  obtain ⟨Clog, hClog, hA⟩ := hTR m' S (by omega) hSm hS1 ρ₁ q Hn (1 / 200) τ αret
    (max cK 1) 1 (1 / 10 ^ 12) hρ₁0 hq0.le hq1 hHn (by norm_num) le_rfl hτ (by
      rw [show (1 : ℝ) / 200 / 200 = 1 / 40000 by norm_num]
      exact hτb) hα hατ100 hKc0 one_pos le_rfl (by norm_num)
  -- `C₁ᴱ`: the transfer threshold, the regularizer, the diameter and the scale rows
  refine ⟨max (max Clog (1250 * max cK 1 + 2000)) (max (2 * κp + 2) (2 / ρ₁)),
    hClog.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro Ck hCk An hAn
  obtain ⟨Ak, C, s, m₀, hAk, hC, hs, hT⟩ := hA An hAn
  refine ⟨Ak, C, hAk, hC, ?_⟩
  intro Hc Hp H120p δk δn lamOp hHc hHp hH120 hmarg hδk hδk1 hδn hδn1 hl hl1 hR1 hR9
  obtain ⟨Cinw, i₀, hCinw, hW'⟩ := hW m' Ck hm' hCk
  obtain ⟨Cinhi, As₀, hCinhi, hHI⟩ := highImprove_start κm κp C₀ ⟨hκ0, hκmp⟩ m' hm' δk lamOp Ck
    hδk hl
  obtain ⟨Cinre, Apre, -, hRE⟩ := restart_entry C₀ hC₀ m' hm' δk δn lamOp Ak ⟨hδk, hδk1⟩
    ⟨hδn, hδn1⟩ ⟨hl, hl1⟩ hAk
  obtain ⟨N₁, hN₁, hpk1⟩ := probe_cellPacking κm κp C₀ 3 ⟨hκ0, hκmp⟩ (by norm_num)
  obtain ⟨N₂, hN₂, hpk2⟩ := probe_cellPacking κm κp 2 3 ⟨hκ0, hκmp⟩ (by norm_num)
  set CG := (2 * max 1 κp) ^ (4 * m') * (2 * Cinw) * max N₁ N₂ with hCG
  have hcoef : 0 ≤ (2 * max 1 κp) ^ (4 * m') * (2 * Cinw) := by
    have : (0 : ℝ) ≤ max 1 κp := le_trans zero_le_one (le_max_left _ _)
    exact mul_nonneg (pow_nonneg (by linarith only [this]) _) (by linarith only [hCinw])
  have hCG1 : (2 * max 1 κp) ^ (4 * m') * (2 * Cinw) * N₁ ≤ CG :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hcoef
  have hCG2 : (2 * max 1 κp) ^ (4 * m') * (2 * Cinw) * N₂ ≤ CG :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hcoef
  refine ⟨max (max Cinre Cinhi) CG, max (max Apre As₀) (max Cinhi CG / lamOp), ?_⟩
  intro Cin A0 Ap lamA hCin hA0 hAp hlamA
  have hCinre : Cinre ≤ Cin := (le_max_left _ _).trans ((le_max_left _ _).trans hCin)
  have hCinhi' : Cinhi ≤ Cin := (le_max_right _ _).trans ((le_max_left _ _).trans hCin)
  have hCGin : CG ≤ Cin := (le_max_right _ _).trans hCin
  have hApre : Apre ≤ Ap := (le_max_left _ _).trans ((le_max_left _ _).trans hAp)
  have hAs : As₀ ≤ Ap := (le_max_right _ _).trans ((le_max_left _ _).trans hAp)
  have hApL : max Cinhi CG / lamOp ≤ Ap := (le_max_right _ _).trans hAp
  have hAp0 : 0 ≤ Ap := le_trans (div_nonneg (le_max_of_le_left hCinhi) hl.le) hApL
  have hLam : max Cinhi CG ≤ lamOp * (A0 + Ap) ^ 2 := by
    have h1 : max Cinhi CG ≤ lamOp * Ap := by
      rw [div_le_iff₀ hl] at hApL
      linarith only [hApL]
    have h2 : Ap ≤ (A0 + Ap) ^ 2 := by
      nlinarith only [mul_nonneg hAp0 (by linarith only [hA0] : (0 : ℝ) ≤ A0 - 1), sq_nonneg Ap,
        hA0, hAp0]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hl.le)
  refine ⟨min (1 / 2) (min (Real.exp (-i₀)) (1 / max m₀ 1)), min (s / 2) ((1 - q) / (8 * C)),
    lt_min (by norm_num) (lt_min (Real.exp_pos _) (one_div_pos.2 (lt_max_of_lt_right one_pos))),
    lt_min (half_pos hs) (div_pos (sub_pos.2 hq1) (by linarith only [hC])), ?_⟩
  intro cp a0 hcp hcpE ha0 haE gp hgq C1 Rs hC1 hRs AF N0 l _ n Ωs _ R Ng tw T rk cg G0 m A hOK
    hRun hHop hTi hT0 hT1 hstep hlogtw hTJ hγl hvol hrk hcomp hsep hacc hcg hent
  subst hgq
  have hC1log : Clog ≤ C1 := (le_max_left _ _).trans ((le_max_left _ _).trans hC1)
  have hC1reg : 1250 * max cK 1 + 2000 ≤ C1 :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hC1)
  have hC1κ : 2 * κp + 2 ≤ C1 := (le_max_left _ _).trans ((le_max_right _ _).trans hC1)
  have hC1ρ : 2 / ρ₁ ≤ C1 := (le_max_right _ _).trans ((le_max_right _ _).trans hC1)
  have hC11 : 1 ≤ C1 := hClog.trans hC1log
  -- the scales of the run
  obtain ⟨hγ, hγ1, -⟩ := (hRun 0).2.2.2.2.1
  have hm1 : 1 ≤ 1 / (R.leg 0).γ := by rw [le_div_iff₀ hγ, one_mul]; exact hγ1
  have htw0 : 0 ≤ tw := (Real.log_nonneg hm1).trans hlogtw
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hpVol : 1 ≤ pVol l := by
    unfold pVol
    have : 0 ≤ Real.log ((l : ℝ) ^ 2) := Real.log_nonneg (one_le_pow₀ hl1)
    linarith only [this]
  have hγcp : (R.leg 0).γ ≤ cp := le_trans (le_mul_of_one_le_left hγ.le hpVol) hvol
  have hcp12 : cp ≤ 1 / 2 := hcpE.trans (min_le_left _ _)
  have hl2 : (2 : ℝ) ≤ l := by
    refine le_trans ?_ hγl
    rw [le_div_iff₀ hγ]
    linarith only [hγcp, hcp12]
  have hi₀ : i₀ ≤ tw := by
    have h1 : (R.leg 0).γ ≤ Real.exp (-i₀) :=
      hγcp.trans (hcpE.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := Real.log_le_log hγ h1
    rw [Real.log_exp] at h2
    have h3 : Real.log (1 / (R.leg 0).γ) = -Real.log (R.leg 0).γ := by
      rw [one_div, Real.log_inv]
    linarith only [h2, h3, hlogtw]
  have hm₀ : m₀ ≤ 1 / (R.leg 0).γ := by
    have h1 : (R.leg 0).γ ≤ 1 / max m₀ 1 :=
      hγcp.trans (hcpE.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : 0 < max m₀ 1 := lt_max_of_lt_right one_pos
    rw [le_div_iff₀ hγ]
    rw [le_div_iff₀ h2] at h1
    have h3 := mul_le_mul_of_nonneg_left (le_max_left m₀ 1) hγ.le
    linarith only [h1, h3]
  have hvol' : pVol l ≤ 1 * (1 / (R.leg 0).γ) := by
    rw [one_mul, le_div_iff₀ hγ]
    linarith only [hvol, hcp12]
  have hT1pos : 0 ≤ T 1 :=
    le_trans (mul_nonneg (by linarith only [hC11]) (by linarith only [htw0])) hT1
  have hTm := legEnt_Tmono T R.J Rs hRs hT1pos hstep
  constructor
  /- leg 0: the warm entrance -/
  · intro ω hω env henv
    obtain ⟨hLow, hHigh, -⟩ := hent ω hω
    have hdat : R.datAt ω 0 (R.ret 0) = (R.leg 0).dat ω 0 := by simp [LegRun.datAt]
    have ht0 : (R.leg 0).t 0 = tw := by
      rw [Run.t, add_zero, hOK.2.1 0, ← hTi 0, hT0]
    have hd0 : (R.leg 0).dat ω 0 = stateData' ((R.leg 0).H0 ω) (R.leg 0).E (R.leg 0).γ
        (((R.leg 0).st ω 0).2, tw) := by
      rw [Run.dat, ht0]
    rw [hdat, hd0] at hLow hHigh
    rw [hd0]
    set d := stateData' ((R.leg 0).H0 ω) (R.leg 0).E (R.leg 0).γ (((R.leg 0).st ω 0).2, tw)
      with hd
    have hRS0 : RealSym ((R.leg 0).H0 ω) := (hRun 0).2.1.2 ω
    have hy : ∀ a, 0 < d.y a := fun a => (hLow.2.1 a).1
    have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
    have hh : 0 < d.h := div_pos hβ (one_div_pos.2 hγ)
    have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
    have hell : ellOf d = Spatial.ellAt (1 / (R.leg 0).γ) tw :=
      Spatial.empiricalLineRun_ellOf _ _ hγ _
    have hKfp0 : 0 < Kfp := lt_of_lt_of_le one_pos hKfp1
    have hKfe' : Real.exp (εp * tw + Real.log Kfp) = Kfp * Real.exp (εp * tw) := by
      rw [Real.exp_add, Real.exp_log hKfp0, mul_comm]
    have hKfe : Kf * Real.exp (εi * tw) ≤ Real.exp (εp * tw + Real.log Kfp) := by
      rw [hKfe']
      have h1 : Real.exp (εi * tw) ≤ Real.exp (εp * tw) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) htw0)
      calc Kf * Real.exp (εi * tw) ≤ Kfp * Real.exp (εi * tw) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Kfp * Real.exp (εp * tw) := mul_le_mul_of_nonneg_left h1 hKfp0.le
    have hΛ : ∀ a, ‖d.ν a‖ + 1 / d.y a ≤ Real.exp (εp * tw + Real.log Kfp) :=
      fun a => (hLow.2.1 a).2.trans hKfe
    -- the warm entrance at `(c_K⁺, ε_i⁺, K_f⁺)`
    have hLow' : EntranceLow d tw qin εp Kfp Cm ym m ρ₀ (1 / 8) b B κm κp G0 low K :=
      ⟨hLow.1, fun a => ⟨hy a, (hΛ a).trans hKfe'.le⟩, hLow.2.2.1, hLow.2.2.2⟩
    have hHop0 : HopRange ((R.leg 0).H0 ω) ((1 / (R.leg 0).γ) ^ max cK 0) :=
      uniform_hopRange_mono (hHop 0 ω) (Real.rpow_le_rpow_of_exponent_le hm1 (le_max_left _ _))
    obtain ⟨hwarm4, hwarmIC⟩ := hW' δk δn A0 Ap lamA lamOp hδk hδk1 hδn hδn1 l m
      ((R.leg 0).H0 ω) (R.leg 0).E (R.leg 0).γ (((R.leg 0).st ω 0).2, tw) tw G0 hRS0
      ((hRun 0).2.2.2.1 ω) (hRun 0).2.2.2.2.2.1 hγ hHop0 rfl hlogtw hi₀ hLow' hHigh
    have hk4 : 4 * m' ≠ m' := by omega
    have hdw0 : (legSched m' δk δn Cw tw A0 Ap lamA lamOp).dw (4 * m') tw =
        dWeight δn Cw tw tw := by simp [legSched, hk4]
    rw [hdw0] at hwarm4
    have hwarmC : ∀ S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
        ∀ (U : Fin G0.k₁ × Fin G0.k₂) (x : Site l → ℂ),
        wNorm 4 d.mass (S *ᵥ restrictTo (cellSet G0 U) x) ≤
            Cinw * wNorm (4 / 3) d.mass (restrictTo (cellSet G0 U) x) ∧
          wNorm 4 d.mass (fun y => (((dWeight δn Cw tw tw * rhoSet d (cellSet G0 U) y) ^
            (4 * m') : ℝ) : ℂ) * (S *ᵥ restrictTo (cellSet G0 U) x) y) ≤
            Cinw * wNorm (4 / 3) d.mass (restrictTo (cellSet G0 U) x) := by
      intro S hS U x
      refine ⟨(hwarmIC S hS U x).1, ?_⟩
      have h := (hwarmIC S hS U x).2 (4 * m') (by simp [legSched])
      rwa [hdw0] at h
    have hww : dWeight δn Cinit tw tw ≤ dWeight δn Cw tw tw := by
      refine min_le_min le_rfl (Real.exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_right (le_max_left Cw (2 * εp + 4)) htw0
      linarith only [this]
    have hw₀ : dWeight δn Cw tw tw ≤ 1 := (min_le_left _ _).trans hδn1
    have hJ := detect_J_nonneg d hmass
    have hJ2k : d.J (2 * m') ≤ Ck := hHigh.1
    have hJ120 : d.J 120 ≤ d.J 0 + d.J (2 * m') := legEnt_J_le d hmass (by omega)
    have hJ0 : d.J 0 ≤ K 0 := hLow.2.2.2.2.2 0 hlow.1
    have hJ60 : d.J 60 ≤ K 60 := hLow.2.2.2.2.2 60 hlow.2
    have hentry := legEnt_entry0 d hh hmass hκp0 G0 hLow.2.2.2.1 m' hm' δk δn Cinit tw A0 Ap lamA
      lamOp Hc (Function.update Hp 120 H120p) env Cin (dWeight δn Cw tw tw) Cinw Cinhi N₁ N₂ hδn hl
      hA0 hAp0 hww hw₀ hCinw.le hwarm4 hwarmC
      (fun G hG => hHI l ⟨m', {m'}, fun _ _ => δk, fun _ => A0 + Ap, lamOp⟩ d tw (A0 + Ap) G0 G
        rfl rfl (fun _ => rfl) rfl (fun _ => rfl) (by linarith only [hAs, hA0]) hh hmass
        hLow.2.2.2.1 hG hHigh)
      (fun B hB hdiam => (hpk1 l d G0 B 1 hh hB one_pos le_rfl hLow.2.2.2.1
        (by simpa using hdiam)).trans (by simp))
      (fun B hB hdiam => (hpk2 l d G0 B 1 hh hB one_pos le_rfl hLow.2.2.2.1
        (by simpa using hdiam)).trans (by simp))
      hCinhi' (hCG2.trans hCGin) ((le_max_left _ _).trans hLam)
      (hCG1.trans ((le_max_right _ _).trans hLam)) (hCG2.trans ((le_max_right _ _).trans hLam))
      (by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · have h1 := hHp 0 (by simp)
          have h2 := hHc 0 (by simp)
          rw [Function.update_of_ne (by norm_num)]
          constructor <;> linarith only [h1, h2, hJ0, le_max_left (K 0) 0, le_max_right (K 0) 0]
        · have h1 := hHp 60 (by simp)
          have h2 := hHc 60 (by simp)
          rw [Function.update_of_ne (by norm_num)]
          constructor <;>
            linarith only [h1, h2, hJ60, le_max_left (K 60) 0, le_max_right (K 60) 0]
        · have h2 := hHc 120 (by simp)
          rw [Function.update_self]
          constructor <;> linarith only [h2, hH120, hJ120, hJ0, hJ2k, hCk, le_max_left (K 0) 0,
            le_max_right (K 0) 0])
      ((mul_le_mul_of_nonneg_left hJ2k (pow_nonneg hδk.le _)).trans hR1)
      (fun a => (hLow.2.1 a).2.trans henv)
    have hie : 0 ≤ εp * tw + Real.log Kfp :=
      add_nonneg (mul_nonneg hεp0 htw0) (Real.log_nonneg hKfp1)
    obtain ⟨hcap, henvle, hmax⟩ := legEnt_start ((R.leg 0).H0 ω) (R.leg 0).E (R.leg 0).γ tw
      (εp * tw + Real.log Kfp) ((R.leg 0).st ω 0).2 hRS0 hγ hie
      (by linarith only [htw0, Real.log_nonneg hm1]) hy hΛ
    refine ⟨fun G hG _ => hentry G (by rw [hell]; exact hG), hlogtw, ?_,
      legEnt_logCap_mono hcap ?_, henvle, hmax⟩
    · have : 0 ≤ Real.log (2 * Kfp) := Real.log_nonneg (by linarith only [hKfp1])
      linarith only [this, hlogtw, mul_nonneg hεp0 htw0, htw0]
    · rw [Real.log_mul (by norm_num) hKfp0.ne']
      linarith only [hlogtw]
  /- the later legs: the transfer at the return and the restart -/
  · intro ω hω i hi hRG
    classical
    obtain ⟨hLow, -, -⟩ := hent ω hω
    have hmC : ‖m‖ ≤ Cmp := hLow.2.2.1.1.trans (le_max_left _ _)
    have hymm : ym ≤ m.im := hLow.2.2.1.2.1
    obtain ⟨hi1, hiJ⟩ := Finset.mem_Icc.1 hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hRG ⊢
    obtain ⟨hUG, hEmp, hsrc⟩ := hRG
    simp only [Nat.add_sub_cancel] at hUG hEmp hsrc
    obtain ⟨e1, e2⟩ := uniform_datAt_ret R hOK j ω
    rw [← hTi (j + 1)] at e1 e2
    have hds : (R.leg (j + 1)).dat ω 0 = R.datAt ω (j + 1) (R.ret (j + 1)) := by
      simp [LegRun.datAt]
    rw [hds, e2]
    rw [e1] at hUG hEmp hsrc ⊢
    -- the time of the return
    obtain ⟨hT1j, hTjJ⟩ := hTm (j + 1) R.J (by omega) hiJ le_rfl
    have hTbig : C1 * (1 + tw) ≤ T (j + 1) := hT1.trans hT1j
    have hTC1 : (1250 * max cK 1 + 2000) * (1 + tw) ≤ T (j + 1) :=
      (mul_le_mul_of_nonneg_right hC1reg (by linarith only [htw0])).trans hTbig
    have hC1tw : 0 ≤ C1 * tw := mul_nonneg (by linarith only [hC11]) htw0
    have hT1' : 1 ≤ T (j + 1) := by linarith only [hTbig, hC11, hC1tw]
    have hTtw : tw ≤ T (j + 1) := by
      linarith only [hTbig, hC11, mul_nonneg (sub_nonneg.2 hC11) htw0]
    have hC1T : C1 ≤ T (j + 1) := by linarith only [hTbig, hC1tw]
    have hTJ' : T (j + 1) ≤ pVol l / 100 := hTjJ.trans hTJ
    have hmexp : 1 / (R.leg 0).γ ≤ Real.exp tw := by
      rw [← Real.exp_log (one_div_pos.2 hγ)]
      exact Real.exp_le_exp.2 hlogtw
    -- the rows of the transfer
    have hdiam : κp * Spatial.ellAt (1 / (R.leg 0).γ) (T (j + 1)) ≤ Real.exp (T (j + 1)) := by
      have hκe : κp ≤ Real.exp κp := by linarith only [Real.add_one_le_exp κp]
      have h2 : (2 * κp + 2) * (1 + tw) ≤ T (j + 1) :=
        (mul_le_mul_of_nonneg_right hC1κ (by linarith only [htw0])).trans hTbig
      unfold Spatial.ellAt
      calc κp * (1 / (R.leg 0).γ * Real.exp (T (j + 1) / 2))
          ≤ Real.exp κp * (Real.exp tw * Real.exp (T (j + 1) / 2)) :=
            mul_le_mul hκe (mul_le_mul_of_nonneg_right hmexp (Real.exp_pos _).le)
              (mul_nonneg (one_div_pos.2 hγ).le (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (κp + tw + T (j + 1) / 2) := by rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ Real.exp (T (j + 1)) :=
            Real.exp_le_exp.2 (by linarith only [h2, mul_nonneg hκp0 htw0])
    have hρℓ : 1 ≤ ρ₁ * Spatial.ellAt (1 / (R.leg 0).γ) (T (j + 1)) := by
      have h1 : T (j + 1) / 2 ≤ Spatial.ellAt (1 / (R.leg 0).γ) (T (j + 1)) := by
        unfold Spatial.ellAt
        have h4 := Real.add_one_le_exp (T (j + 1) / 2)
        have h5 := le_mul_of_one_le_left (Real.exp_pos (T (j + 1) / 2)).le hm1
        linarith only [h4, h5]
      have h2 : 2 / ρ₁ ≤ T (j + 1) := hC1ρ.trans hC1T
      have h3 : 1 / ρ₁ ≤ T (j + 1) / 2 := by
        rw [div_le_iff₀ hρ₁0] at h2 ⊢
        linarith only [h2]
      calc (1 : ℝ) = ρ₁ * (1 / ρ₁) := (mul_one_div_cancel hρ₁0.ne').symm
        _ ≤ ρ₁ * (T (j + 1) / 2) := mul_le_mul_of_nonneg_left h3 hρ₁0.le
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hρ₁0.le
    have hℓl : Spatial.ellAt (1 / (R.leg 0).γ) (T (j + 1)) ≤ l :=
      uniform_window l (1 / (R.leg 0).γ) (T R.J) (T (j + 1)) (one_div_pos.2 hγ)
        (hlogtw.trans (hTtw.trans hTjJ)) hTJ hl2 hTjJ
    have hch : Real.exp (-(1 / 200 * T (j + 1))) * ((1 / (R.leg 0).γ) ^ max cK 1 +
        ((1 / (R.leg 0).γ) ^ max cK 1) ^ 2 * Real.exp (5 * τ * T (j + 1))) ^ 2 *
        ((1 / (R.leg 0).γ) ^ max cK 1 * Real.exp (αret * T (j + 1)) +
          Real.exp (-(1 / 200 * T (j + 1)))) ≤ 1 := by
      refine legEnt_rowReg (Real.one_le_rpow hm1 hKc0.le) ?_ (mul_nonneg hKc0.le htw0) hτ hτ1
        hα.le hατ ?_
      · rw [Real.rpow_def_of_pos (one_div_pos.2 hγ)]
        refine Real.exp_le_exp.2 ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hlogtw hKc0.le
      · linarith only [hTC1, hKc0, htw0]
    -- §10.2.1 at the incoming trace
    obtain ⟨hroot, ⟨Δc, Sc, hTH⟩, hκ01⟩ := uniform_transferHyp κm κp ρ₁ ym Cmp cK
      ⟨hκ0, hκ14, hκp⟩ ⟨hρ₁0, hρ₁κ⟩ hym hCmp0 m' S gp.q Hn An τ αret hτ hα hατ100 l
      ((R.leg j).H0 ω) (R.leg 0).E (R.leg 0).γ (T (j + 1))
      ((R.leg j).st ω (R.ret (j + 1) - R.ret j)).2 (cg (j + 1)) (R.nc j) (rk j)
      (fun c => R.comp j c ω) (fun c => R.supp j c ω) (fun c => R.acc j c ω) m ρ₀
      ((hRun j).2.1.2 ω) hγ hγ1 hT1' hdiam hch hρℓ hℓl (hHop j ω)
      (fun c hc => hcomp j c ω hc) (fun c c' hc hc' hne => hsep j c c' ω hc hc' hne)
      (fun c hc => by rw [← e1]; exact hacc j c ω hc) (hcg (j + 1)) hymm hmC hUG hEmp hsrc
    set d := stateData' ((R.leg j).H0 ω) (R.leg 0).E (R.leg 0).γ
      (((R.leg j).st ω (R.ret (j + 1) - R.ret j)).2, T (j + 1)) with hd
    set H0 := (R.leg j).H0 ω with hH0
    set Z := ((R.leg j).st ω (R.ret (j + 1) - R.ret j)).2 with hZ
    have hdm : d.m = 1 / (R.leg 0).γ := rfl
    have hlog' : Clog * Real.log (Real.exp 1 * d.m) ≤ T (j + 1) := by
      rw [hdm, Real.log_mul (Real.exp_pos 1).ne' (one_div_pos.2 hγ).ne', Real.log_exp]
      have h1 : Clog * (1 + Real.log (1 / (R.leg 0).γ)) ≤ Clog * (1 + tw) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlogtw]) (by linarith only [hClog])
      have h2 : Clog * (1 + tw) ≤ C1 * (1 + tw) :=
        mul_le_mul_of_nonneg_right hC1log (by linarith only [htw0])
      linarith only [h1, h2, hTbig]
    have hr : (rk j : ℝ) * (R.leg 0).γ ≤ a0 := by
      have := hrk j
      linarith only [this, hγ]
    have hρe : (2 * (rk j : ℝ)) / d.m = 2 * (rk j : ℝ) * (R.leg 0).γ := by
      rw [hdm, div_div_eq_mul_div, div_one]
    have hκs : (2 * (rk j : ℝ)) / d.m ≤ s := by
      rw [hρe]
      have := haE.trans (min_le_left _ _)
      linarith only [hr, this]
    obtain ⟨⟨ν', hν', -⟩, e₁, e₂, hcompR, hconc⟩ := hT l (respHam' H0 Z)
      (∑ c ∈ (Finset.range (R.nc j)).filter (fun c => R.acc j c ω), R.comp j c ω)
      (R.leg 0).E d (cg (j + 1)) Δc Sc (T (j + 1)) (2 * (rk j : ℝ)) (hm₀.trans (le_of_eq hdm.symm))
      hlog' hTJ' (by rw [hdm]; exact hvol') hTH hκ01 hκs
    -- the outgoing state is the restored state, at a gapped root
    set Δall := ∑ c ∈ (Finset.range (R.nc j)).filter (fun c => R.acc j c ω), R.comp j c ω
      with hΔall
    have hΔ : R.Δacc j ω = Δall := rfl
    have hρ0 : 0 ≤ C * (2 * (rk j : ℝ) * (R.leg 0).γ) :=
      mul_nonneg hC.le (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hγ.le)
    have hgap : C * (2 * (rk j : ℝ) * (R.leg 0).γ) + gp.q < 1 := by
      have h1 : a0 ≤ (1 - gp.q) / (8 * C) := haE.trans (min_le_right _ _)
      rw [le_div_iff₀ (by linarith only [hC])] at h1
      have h2 := mul_le_mul_of_nonneg_left hr hC.le
      linarith only [h1, h2, hq1]
    have hHam : respHam' (H0 + Δall) Z = respHam' H0 Z + Δall := by
      unfold respHam'
      abel
    have hdom' : (Z, T (j + 1)) ∈ rootDomain' (H0 + Δall) (R.leg 0).E (R.leg 0).γ := by
      refine ⟨ν', C * (2 * (rk j : ℝ) * (R.leg 0).γ) + gp.q, ?_⟩
      have hc4 := (hconc ν' hν').2.2.2.1
      rw [hρe] at hc4
      have hQ := rootFixed_op_add hρ0 hq0.le hc4 hUG.2.1.1
      rw [sub_add_cancel] at hQ
      change IsGappedRoot (respHam' (H0 + Δall) Z) (R.leg 0).E d.β
        (C * (2 * (rk j : ℝ) * (R.leg 0).γ) + gp.q) ν'
      rw [hHam]
      exact ⟨hν', by linarith only [hρ0, hq0], hgap, hQ⟩
    have hν'' : IsPositiveRoot (respHam' H0 Z + Δall) (R.leg 0).E d.β
        (rootField' (H0 + Δall) (R.leg 0).E (R.leg 0).γ (Z, T (j + 1))) := by
      have e : rootField' (H0 + Δall) (R.leg 0).E (R.leg 0).γ (Z, T (j + 1)) = hdom'.choose := by
        unfold rootField'
        exact dite_eq_left_of_eq_true (eq_true hdom')
      rw [e, ← hHam]
      exact hdom'.choose_spec.choose_spec.1
    have hdsr : stateData' (H0 + Δall) (R.leg 0).E (R.leg 0).γ (Z, T (j + 1)) =
        restored (respHam' H0 Z) Δall (R.leg 0).E d
          (rootField' (H0 + Δall) (R.leg 0).E (R.leg 0).γ (Z, T (j + 1))) := by
      simp only [stateData', restored, stateG', hHam]
      rfl
    have hcon := hconc _ hν''
    rw [hρe, ← hdsr] at hcon
    rw [hΔ]
    refine ⟨⟨_, hcompR, hcon⟩, fun env henv => ?_⟩
    -- the restart at the outgoing state
    set ds := stateData' (H0 + Δall) (R.leg 0).E (R.leg 0).γ (Z, T (j + 1)) with hdsdef
    have hy : ∀ a, 0 < ds.y a := hν''.2.2
    have hβ : 0 < ds.β := mul_pos hγ (Real.exp_pos _)
    have hh : 0 < ds.h := div_pos hβ (one_div_pos.2 hγ)
    have hmass : ∀ a, 0 < ds.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
    have hRS : RealSym (H0 + Δall) := by
      have := (hRun (j + 1)).2.1.2 ω
      rwa [hOK.2.2.2.2.1 j ω, hΔ] at this
    have hT0' : 0 ≤ T (j + 1) := by linarith only [hT1']
    have hentry := fun G => hRE l _ G d ds (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) C
      (2 * (rk j : ℝ) * (R.leg 0).γ) ρ₁ τ (T (j + 1)) Cinit A0 Ap lamA env Cin Hc
      (Function.update Hp 120 H120p) hcon hT0' (hCw2.trans (le_max_left _ _)) hA0 hApre hlamA
      hCinre hh hmass (by
        intro i hi
        refine ⟨hHc i hi, ?_, hmarg i hi⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · rw [Function.update_of_ne (by norm_num)]
          linarith only [hHp 0 (by simp), le_max_right (K 0) 0]
        · rw [Function.update_of_ne (by norm_num)]
          linarith only [hHp 60 (by simp), le_max_right (K 60) 0]
        · rw [Function.update_self]
          linarith only [hH120, hCk, le_max_right (K 0) 0]) hR9
        (fun a => (hcon.2.2.2.2.2.1 a).trans henv)
    have hie : 0 ≤ 7 * τ * T (j + 1) := mul_nonneg (mul_nonneg (by norm_num) hτ.le) hT0'
    obtain ⟨hcap, henvle, hmax⟩ := legEnt_start (H0 + Δall) (R.leg 0).E (R.leg 0).γ (T (j + 1))
      (7 * τ * T (j + 1)) Z hRS hγ hie (by linarith only [hT0', Real.log_nonneg hm1]) hy
      hcon.2.2.2.2.2.1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨fun G _ _ => hentry G, hlogtw.trans hTtw, ?_, legEnt_logCap_mono hcap ?_, henvle,
      hmax⟩
    · linarith only [hlogtw, hTtw, hlog2, hie, hT0']
    · linarith only [hlogtw, hTtw]

/-- §18.2 [re:uniform], the entrances of the legs, in the order of choices of §9.2.4
[sc-B19-12], §10.2.6 [sc-B20-6] and §18.2: `C_init` and the column constants `C_j` first; then
`m′`, `H_n`, `S`, `τ`, `α_ret`; then `C₁`, `R_*`; then the high warm bound `C_k`, the operator
bound `A_n`, and `A′_k`, `C` of (10.9)–(10.12); then the ceilings `H°`, `H⁺`, `H₁₂₀⁺` with the
margin rows `16(D_{j/2} + 1)⁴ ≤ H_j° + H_j⁺`, the weights `δ_k`, `δ_n` with (9.20)
[eq-B19-19-705] at order `m′`, and `λ_op`; then `C_in`, `A∘`, `A₊`, `λ_A`; then the volume and
rank coefficients. On the warm entrance, leg 0 starts at `t_w` with the envelope `K_f e^{ε_i t_w}`,
`i_c = (2 + ε_i⁺)t_w + log 2K_f⁺` and `i_e = ε_i⁺t_w + log K_f⁺`. At the outgoing trace of every
return `1 ≤ i ≤ J` where the common event and (9.2) at `ρ₁` hold at the incoming trace, the
conclusions (10.9)–(10.12) hold with `ρ = 2r_{i−1}γ`, and leg `i` starts at `T_i` with the
envelope `e^{7τT_i}`, `i_c = (2 + 7τ)T_i + log 2` and `i_e = 7τT_i`. -/
theorem uniform_legEntries (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH κm κp ρ₀ cK D qin εi Kf Cm ym b B : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) (hD : 80 ≤ D)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 2) (hqin : 0 ≤ qin ∧ qin < gp.q)
    (hb : 0 < b ∧ b ≤ B) (hlow : 0 ∈ low ∧ 60 ∈ low) (hym : 1 ≤ ym) (C₀ : ℝ) (hC₀ : 5 < C₀) :
    ∃ Cinit : ℝ, 2 ≤ Cinit ∧ 2 * max εi 0 + 4 ≤ Cinit ∧ ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (m' : ℕ) (Hn : ℝ) (S : ℕ → ℝ), 600 ≤ m' → 0 < Hn → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ τ : ℝ, 0 < τ → τ ≤ min (1 / 40000) (1 / (1000 * ((m' : ℝ) + 15))) →
    ∀ αret : ℝ, 0 < αret → αret ≤ τ / 10 ^ 5 →
    ∃ C1E : ℝ, 1 ≤ C1E ∧ ∀ C1 Rs : ℝ, C1E ≤ C1 → 1 ≤ Rs →
    ∀ Ck : ℝ, 0 ≤ Ck → ∀ An : ℝ, 0 < An → ∃ Ak C : ℝ, 0 < Ak ∧ 0 < C ∧
    ∀ (Hc Hp : ℕ → ℝ) (H120p δk δn lamOp : ℝ),
      (∀ j ∈ ({0, 60, 120} : Finset ℕ), 0 < Hc j) →
      (∀ j ∈ ({0, 60} : Finset ℕ), 4 * max (K j) 0 ≤ Hp j) →
      4 * (max (K 0) 0 + Ck) ≤ H120p →
      (∀ j ∈ ({0, 60, 120} : Finset ℕ),
        16 * (Cj (j / 2) * (1 + S (j / 2)) ^ (2 * (j / 2) + 6) + 1) ^ 4 ≤
          Hc j + Function.update Hp 120 H120p j) →
      0 < δk → δk ≤ 1 → 0 < δn → δn ≤ 1 → 0 < lamOp → lamOp ≤ 1 →
      δk ^ (4 * m') * Ck ≤ 1 / 10 ^ 12 →
      δk ^ (4 * m') * (4 * (Cj m' * (1 + S m') ^ (2 * m' + 6) + 1) ^ 4) ≤ 1 / 10 ^ 12 →
    ∃ Cin₀ Ap₀ : ℝ, ∀ Cin A0 Ap lamA : ℝ, Cin₀ ≤ Cin → 1 ≤ A0 → Ap₀ ≤ Ap → 0 ≤ lamA →
    ∃ cpE aE : ℝ, 0 < cpE ∧ 0 < aE ∧ ∀ cp a0 : ℝ, 0 < cp → cp ≤ cpE → 0 < a0 → a0 ≤ aE →
    ∀ AF N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (R : LegRun l n Ωs)
      (Ng tw : ℝ) (T : ℕ → ℝ) (rk : ℕ → ℕ) (cg : ℕ → Spatial.CellGrid l)
      (G0 : Spatial.CellGrid l) (m : ℂ) (A : Set (GridSpace (Site l) n Ωs)),
      R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) →
      (∀ i ω, HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ cK)) →
      (∀ i, T i = gridTime (R.leg 0).g (R.ret i)) → T 0 = tw → C1 * (1 + tw) ≤ T 1 →
      (∀ i, 1 ≤ i → i < R.J → Rs * T i ≤ T (i + 1)) → Real.log (1 / (R.leg 0).γ) ≤ tw →
      T R.J ≤ pVol l / 100 → 1 / (R.leg 0).γ ≤ l →
      pVol l * (R.leg 0).γ ≤ cp →
      (∀ i, ((rk i : ℝ) + 1) * (R.leg 0).γ ≤ a0) →
      (∀ i c ω, c < R.nc i →
        OrdComp (R.comp i c ω) (R.supp i c ω) (rk i) ((1 / (R.leg 0).γ) ^ cK)) →
      (∀ i c c' ω, c < R.nc i → c' < R.nc i → c ≠ c' →
        Separated (R.supp i c ω) (R.supp i c' ω) (T (i + 1))) →
      (∀ i c ω, c < R.nc i → (R.acc i c ω ↔ ∀ x, InverseTests (R.datAt ω i (R.ret (i + 1)))
        (R.comp i c ω) (R.supp i c ω) x (Real.exp (5 * τ * T (i + 1)))
          (Real.exp (-(2 * τ * T (i + 1)))))) →
      (∀ i, (cg i).Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T i))) →
      (∀ ω ∈ A, EntranceLow (R.datAt ω 0 (R.ret 0)) tw qin εi Kf Cm ym m ρ₀ (1 / 8) b B κm κp G0
          low K ∧ EntranceHigh (R.datAt ω 0 (R.ret 0)) m' Ck G0 ∧
        ∀ a, ‖(R.datAt ω 0 (R.ret 0)).ν a - m‖ ≤ 1 / 8) →
      (∀ ω ∈ A, ∀ env : ℝ, Kf * Real.exp (εi * tw) ≤ env →
        LegStart ((R.leg 0).dat ω 0) (R.leg 0).γ tw m' δk δn Cinit A0 Ap lamA lamOp C₀ Hc Hp
          H120p Cin env ((2 + max εi 0) * tw + Real.log (2 * max Kf 1))
          (max εi 0 * tw + Real.log (max Kf 1))) ∧
      ∀ ω ∈ A, ∀ i ∈ Finset.Icc 1 R.J, RetGood R ω cg T αret gp.q Hn An m' S m ρ₀ κm i →
        LegTransfer (R.datAt ω (i - 1) (R.ret i)) ((R.leg i).dat ω 0) κm κp m' C
            (2 * (rk (i - 1) : ℝ) * (R.leg 0).γ) (min ρ₀ κm) τ (T i)
            (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak ∧
          ∀ env : ℝ, Real.exp (7 * τ * T i) ≤ env →
            LegStart ((R.leg i).dat ω 0) (R.leg 0).γ (T i) m' δk δn Cinit A0 Ap lamA lamOp C₀ Hc
              Hp H120p Cin env ((2 + 7 * τ) * T i + Real.log 2) (7 * τ * T i) := by
  obtain ⟨Ci, h1, h2, Cj, h3, H⟩ := uniform_legEntries' gp.q ⟨hgp.1, hgp.2.1⟩ aH κm κp ρ₀ cK D qin
    εi Kf Cm ym b B low K hD hκ hρ hqin hb hlow hym C₀ hC₀
  refine ⟨Ci, h1, h2, Cj, h3, fun m' Hn S a1 a2 a3 a4 τ a5 a6 α a7 a8 => ?_⟩
  obtain ⟨C1E, h4, H⟩ := H m' Hn S a1 a2 a3 a4 τ a5 a6 α a7 a8
  refine ⟨C1E, h4, fun C1 Rs b1 b2 Ck b3 An b4 => ?_⟩
  obtain ⟨Ak, C, h5, h6, H⟩ := H Ck b3 An b4
  refine ⟨Ak, C, h5, h6, fun Hc Hp H12 δk δn lo c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 => ?_⟩
  obtain ⟨Cin, Ap, H⟩ := H Hc Hp H12 δk δn lo c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  refine ⟨Cin, Ap, fun Ci' A0 Ap' lA d1 d2 d3 d4 => ?_⟩
  obtain ⟨cpE, aE, h7, h8, H⟩ := H Ci' A0 Ap' lA d1 d2 d3 d4
  exact ⟨cpE, aE, h7, h8, fun cp a0 e1 e2 e3 e4 => H cp a0 e1 e2 e3 e4 gp rfl C1 Rs b1 b2⟩

end Anderson2D.Unif
