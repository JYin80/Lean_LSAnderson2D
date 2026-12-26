module

public import AndersonEdge.Stage.PairStart
public import AndersonEdge.Stage.PairRun
public import AndersonEdge.Stage.StartSlope
public import Anderson2D.Stage.PairTests

/-!
# The mixed pair functionals along the warm stage at the edge (§18.3 [sec:mixture])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The side of the torus from `γ𝔪 ≤ 1` and `𝔪^63 ≤ γl²`: `𝔪^64 ≤ l²` and `𝔪^32 ≤ l`. -/
private theorem pairTests_side {𝔪 γ : ℝ} (h𝔪 : 0 < 𝔪) (hγ𝔪 : γ * 𝔪 ≤ 1)
    (hl : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 ∧ 𝔪 ^ 32 ≤ (l : ℝ) := by
  have h64 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 64 = 𝔪 ^ 63 * 𝔪 := pow_succ 𝔪 63
      _ ≤ γ * (l : ℝ) ^ 2 * 𝔪 := mul_le_mul_of_nonneg_right hl h𝔪.le
      _ = γ * 𝔪 * (l : ℝ) ^ 2 := by ring
      _ ≤ 1 * (l : ℝ) ^ 2 := by gcongr
      _ = _ := one_mul _
  refine ⟨h64, le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg l) ?_⟩
  rwa [← pow_mul]

/-- A state with the bounds `C₀, C_M` is a state with every larger bounds. -/
private theorem pairTests_state_mono {d : RespData l} {C₀ C₀' a M δ ζ b CM CM' A : ℝ} {k : ℕ}
    (S : Pair_State d C₀ a M δ ζ b k CM A) (h0 : 0 ≤ C₀) (h : C₀ ≤ C₀') (h' : CM ≤ CM') :
    Pair_State d C₀' a M δ ζ b k CM' A := by
  refine { S with inv := ⟨S.inv.1, fun f => (S.inv.2 f).trans ?_⟩
                  moment := fun x => (S.moment x).trans h' }
  have hc := (pair_ward d S.root).2.1
  have : 0 ≤ ∑ a, d.mass a * ‖f a‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  gcongr

/-- The bound of a short step increases with the order of the moment. -/
private theorem pairTests_small_mono {p q k : ℕ} {C₀ CM V : ℝ} (hpq : p ≤ q) (hC₀ : 0 ≤ C₀)
    (hCM : 0 ≤ CM) (hV : 1 ≤ V) : pair_small p k C₀ CM V ≤ pair_small q k C₀ CM V := by
  have h1 : (2 : ℝ) ^ p ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hpq
  have h2 : Real.exp p ≤ Real.exp q := Real.exp_le_exp.2 (by exact_mod_cast hpq)
  have h3 : V ^ (k * p + 20) ≤ V ^ (k * q + 20) := pow_le_pow_right₀ hV (by gcongr)
  unfold pair_small
  gcongr

/-- A step of the grid with the moment of order `40` is one with the moment of order `5`. -/
private theorem pairTests_grid_five {d d' : RespData l} {η δ ζ b C₀ CM V : ℝ} {k : ℕ}
    (h : Pair_Grid d d' η δ ζ b 40 k C₀ CM V) (hη : 0 ≤ η) :
    Pair_Grid d d' η δ ζ b 5 k C₀ CM V := by
  refine { h with p_ge := by norm_num, moment := fun x => (Finset.sum_le_sum fun z _ => ?_).trans
                    (h.moment x), small := ?_ }
  · have hc := (pair_ward d h.near.root).2.1 z
    have h1 : 1 ≤ pair_H δ ζ b k (d.rho x z) := pair_one_le_H h.δ_mem.1 (pair_rho_nonneg d x z)
    have h2 : pair_H δ ζ b k (d.rho x z) ^ 5 ≤ pair_H δ ζ b k (d.rho x z) ^ 40 :=
      pow_le_pow_right₀ h1 (by norm_num)
    gcongr
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hη) h.small
    exact pairTests_small_mono (by norm_num) (by linarith [h.C₀_ge]) h.CM_nonneg h.size.one

/-- §18.3 [sec:mixture], the induction along the nodes `a₀ ≤ i ≤ e` of a stage. The states at the
nodes with the allowance `A₀` give the state at the next node with a larger allowance by one grid
step; the tests (`hline`) give back `A₀` there. -/
private theorem pairTests_stage {d : ℕ → RespData l} {ζ A : ℕ → ℝ} {δ b M V η CM : ℝ}
    {p a₀ e : ℕ} (hM : 1 < M) (hη : 0 ≤ η)
    (hG : ∀ i, a₀ ≤ i → i < e → Pair_Grid (d i) (d (i + 1)) η δ (ζ i) b 40 p (4 / 3) CM V)
    (hI : ∀ i, a₀ ≤ i → i < e → InvBound (d i) (4 / 3))
    (hP : ∀ i, a₀ ≤ i → i < e → PolySize (d i) M 1 ∧ 1 / Real.sqrt (d i).h ≤ l ∧
      PolySize (d (i + 1)) M 1 ∧ 1 / Real.sqrt (d (i + 1)).h ≤ l)
    (hζ : ∀ i, a₀ ≤ i → i < e → 0 ≤ ζ (i + 1) ∧
      ζ (i + 1) * Real.sqrt (d (i + 1)).h ≤ ζ i * Real.sqrt (d i).h)
    (hA : ∀ i, a₀ ≤ i → 1 ≤ A i ∧ 6 * A i ≤ 7 * A (i + 1))
    (h0 : PairLine (d a₀) (pair_W δ (ζ a₀) b p) (A a₀))
    (hline : ∀ i₂, a₀ < i₂ → i₂ ≤ e →
      (∀ i, a₀ ≤ i → i ≤ i₂ →
        Pair_State (d i) (8 / 3) 1 M δ (ζ i) b p (256 * (CM + 1)) (7 * A i)) →
      (∀ i, a₀ ≤ i → i < i₂ → PairLine (d i) (pair_W δ (ζ i) b p) (A i)) →
      PairLine (d i₂) (pair_W δ (ζ i₂) b p) (A i₂)) :
    ∀ i, a₀ ≤ i → i ≤ e → PairLine (d i) (pair_W δ (ζ i) b p) (A i) := by
  have hst : ∀ i, a₀ ≤ i → i < e → PairLine (d i) (pair_W δ (ζ i) b p) (A i) →
      Pair_State (d i) (4 / 3) 1 M δ (ζ i) b p CM (A i) := by
    intro i h1 h2 h3
    have G := pairTests_grid_five (hG i h1 h2) hη
    obtain ⟨h4, h5, -, -⟩ := hP i h1 h2
    exact ⟨G.near.root, hI i h1 h2, hM, h4, fun x => by linarith [(abs_le.1 (G.y x)).1],
      fun x => by linarith [(abs_le.1 (G.y x)).2], G.ell, h5, G.moment, h3, (hA i h1).1⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro h1 h2
    rcases h1.eq_or_lt with h3 | h3
    · rw [← h3]; exact h0
    · have hl : ∀ q, a₀ ≤ q → q < i → PairLine (d q) (pair_W δ (ζ q) b p) (A q) :=
        fun q h4 h5 => ih q h5 h4 (h5.le.trans h2)
      refine hline i h3 h2 (fun q h4 h5 => ?_) hl
      rcases h5.lt_or_eq with h6 | h6
      · have hq := hst q h4 (h6.trans_le h2) (hl q h4 h6)
        have hCM := (hG q h4 (h6.trans_le h2)).CM_nonneg
        exact (pairTests_state_mono hq (by norm_num) (by norm_num) (by linarith)).pair_mono
          (by linarith [(hA q h4).1])
      · obtain ⟨o, ho⟩ : ∃ o, q = o + 1 := ⟨q - 1, by omega⟩
        subst ho
        have h7 : a₀ ≤ o := by omega
        have h8 : o < e := by omega
        have G := pairTests_grid_five (hG o h7 h8) hη
        obtain ⟨-, -, h9, h10⟩ := hP o h7 h8
        have S := G.pair_state_step (hst o h7 h8 (hl o h7 (by omega))) (hζ o h7 h8).1
          (hζ o h7 h8).2 h9 h10
        exact (pairTests_state_mono S (by norm_num) (by norm_num) le_rfl).pair_mono (hA o h7).2

/-- The sizes of a state of the process at a time `0 ≤ s ≤ 60Λ`: `24 ≤ ℓ_s ≤ l`, all quantities are
at most `l²`, and they are polynomial in `M = 𝔪^e`. -/
theorem pairTests_sizes (c₀ C₀ B₀ e : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (he : 100 ≤ e)
    (heB : 2 * (B₀ + 1) ≤ e) : ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ : ℝ, 0 < γ → γ * 𝔪 ≤ 1 →
      ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 →
      (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) → ∀ m : ℂ, c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) →
      ∀ s : ℝ, 0 ≤ s → s ≤ 60 * Real.log 𝔪 → ∀ d : RespData l, d.m = pair_K 𝔪 m →
      d.β = m.im ^ 2 * remVar γ s →
      24 ≤ 1 / Real.sqrt d.h ∧ 1 / Real.sqrt d.h ≤ l ∧ Pair_Size d ((l : ℝ) ^ 2) ∧
        (RootState d → (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2) → PolySize d (𝔪 ^ e) 1) := by
  filter_upwards [pair_K_large C₀ hC₀, eventually_ge_atTop (576 ^ 2), eventually_ge_atTop (1 / c₀),
    eventually_ge_atTop (1 / c₀ ^ 2), eventually_ge_atTop (1 / c₀ ^ 3)]
    with 𝔪 hK h1 h2 h3 h4 γ hγ hγ𝔪 l _ hl63 hlB m hYlo hYhi s hs hs' d hdm hdβ
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (by norm_num) h1
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hK := hK m hY hYhi
  have eK : pair_K 𝔪 m = 𝔪 / m.im := pair_K_eq 𝔪 m
  have hrt : 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (1 / 2 : ℝ) = 𝔪 := by
    rw [← Real.rpow_add h𝔪0]; norm_num
  have hr0 : 0 < 𝔪 ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
  have hr576 : 576 ≤ 𝔪 ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le h1
  have hYr : m.im ≤ 𝔪 ^ (1 / 2 : ℝ) := by
    rw [eK, le_div_iff₀ hY] at hK
    have : 𝔪 ^ (1 / 2 : ℝ) * m.im ≤ 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (1 / 2 : ℝ) := by rw [hrt]; exact hK
    exact le_of_mul_le_mul_left this hr0
  have hY2 : m.im ^ 2 ≤ 𝔪 := by
    calc m.im ^ 2 = m.im * m.im := sq _
      _ ≤ 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (1 / 2 : ℝ) := by gcongr
      _ = 𝔪 := hrt
  have hexp1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hexp2 : (𝔪 ^ 60)⁻¹ ≤ Real.exp (-s) := by
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.2 hs').trans (le_of_eq ?_))
    rw [mul_comm, Real.exp_mul, Real.exp_log h𝔪0]
    exact_mod_cast Real.rpow_natCast 𝔪 60
  have hK0 : 0 < pair_K 𝔪 m := by rw [eK]; positivity
  have hc2 : 1 ≤ 𝔪 * c₀ ^ 2 := by rwa [div_le_iff₀ (by positivity)] at h3
  have hc3 : 1 ≤ 𝔪 * c₀ ^ 3 := by rwa [div_le_iff₀ (by positivity)] at h4
  have hβ0 : d.β = m.im ^ 2 * (γ * Real.exp (-s)) := hdβ
  have hhK : d.h = d.β / pair_K 𝔪 m := by change d.β / d.m = _; rw [hdm]
  have hγm : γ ≤ 𝔪⁻¹ := by rwa [← one_div, le_div_iff₀ h𝔪0]
  have hβ1 : d.β ≤ 1 := by
    have h5 : γ * Real.exp (-s) ≤ 𝔪⁻¹ := (mul_le_of_le_one_right hγ.le hexp1).trans hγm
    calc d.β ≤ 𝔪 * 𝔪⁻¹ := by
          rw [hβ0]; exact mul_le_mul hY2 h5 (by positivity) h𝔪0.le
      _ = 1 := mul_inv_cancel₀ h𝔪0.ne'
  have hβpos : 0 < d.β := by rw [hβ0]; positivity
  have hh0 : 0 < d.h := by rw [hhK]; exact div_pos hβpos hK0
  have hh1 : d.h ≤ 1 / 576 := by
    rw [hhK, div_le_div_iff₀ hK0 (by norm_num)]
    linarith
  obtain ⟨hL64, -⟩ := pairTests_side h𝔪0 hγ𝔪 hl63
  -- `c₀^2 𝔪^3 ≤ β l²` and `c₀^3 𝔪^2 ≤ h l²`
  have hβl : c₀ ^ 2 * 𝔪 ^ 3 ≤ d.β * (l : ℝ) ^ 2 := by
    calc c₀ ^ 2 * 𝔪 ^ 3 = c₀ ^ 2 * 𝔪 ^ 63 * (𝔪 ^ 60)⁻¹ := by field_simp
      _ ≤ m.im ^ 2 * (γ * (l : ℝ) ^ 2) * Real.exp (-s) := by gcongr
      _ = d.β * (l : ℝ) ^ 2 := by rw [hβ0]; ring
  have hhl : c₀ ^ 3 * 𝔪 ^ 2 ≤ d.h * (l : ℝ) ^ 2 := by
    calc c₀ ^ 3 * 𝔪 ^ 2 = c₀ ^ 3 * 𝔪 ^ 63 * (𝔪 ^ 60)⁻¹ / 𝔪 := by field_simp
      _ ≤ m.im ^ 3 * (γ * (l : ℝ) ^ 2) * Real.exp (-s) / 𝔪 := by gcongr
      _ = d.h * (l : ℝ) ^ 2 := by rw [hhK, hβ0, eK]; field_simp
  have h4𝔪 : 4 ≤ 𝔪 := le_trans (by norm_num) h1
  have hhl4 : 4 ≤ d.h * (l : ℝ) ^ 2 := by
    refine le_trans ?_ hhl
    calc (4 : ℝ) ≤ 𝔪 * c₀ ^ 3 * 𝔪 := by
          exact h4𝔪.trans (le_mul_of_one_le_left h𝔪0.le hc3)
      _ = c₀ ^ 3 * 𝔪 ^ 2 := by ring
  have hp : ∀ q : ℕ, q ≤ 64 → 𝔪 ^ q ≤ (l : ℝ) ^ 2 := fun q hq =>
    (pow_le_pow_right₀ h𝔪1 hq).trans hL64
  have hl0 : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.one_le
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := stb_card
  have hKup : pair_K 𝔪 m ≤ 𝔪 ^ 2 := by
    have hc1 : 1 ≤ 𝔪 * c₀ := by rwa [div_le_iff₀ hc₀] at h2
    have h5 : 1 ≤ 𝔪 * m.im := hc1.trans (mul_le_mul_of_nonneg_left hYlo h𝔪0.le)
    rw [eK, div_le_iff₀ hY]
    calc 𝔪 = 𝔪 * 1 := (mul_one _).symm
      _ ≤ 𝔪 * (𝔪 * m.im) := mul_le_mul_of_nonneg_left h5 h𝔪0.le
      _ = 𝔪 ^ 2 * m.im := by ring
  refine ⟨?_, ?_, ⟨by simpa using hp 0 (by norm_num), hcard.le, ?_, ?_, ?_⟩, fun hd hy => ?_⟩
  · rw [le_div_iff₀ (Real.sqrt_pos.2 hh0)]
    have : Real.sqrt d.h ≤ 1 / 24 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    linarith
  · rw [div_le_iff₀ (Real.sqrt_pos.2 hh0), ← Real.sqrt_sq hl0.le, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.one_le_sqrt.2 ?_
    rw [mul_comm]
    exact le_trans (by norm_num) hhl4
  · nlinarith
  · rw [hdm]; exact hKup.trans (hp 2 (by norm_num))
  · rw [inv_le_iff_one_le_mul₀' hβpos]
    refine le_trans ?_ hβl
    calc (1 : ℝ) ≤ 𝔪 * c₀ ^ 2 := hc2
      _ ≤ 𝔪 * c₀ ^ 2 * 𝔪 ^ 2 :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ h𝔪1)
      _ = c₀ ^ 2 * 𝔪 ^ 3 := by ring
  · have e1 : (𝔪 ^ e) ^ (1 : ℝ) = 𝔪 ^ e := Real.rpow_one _
    have e3 : 𝔪 ^ 2 ≤ 𝔪 ^ e := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by push_cast; linarith)
    have hlM : (l : ℝ) ^ 2 ≤ 𝔪 ^ e := by
      calc (l : ℝ) ^ 2 ≤ (𝔪 ^ (B₀ + 1)) ^ 2 := by gcongr
        _ = 𝔪 ^ (2 * (B₀ + 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; congr 1; push_cast; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h𝔪1 heB
    have hMpos : 0 < 𝔪 ^ e := Real.rpow_pos_of_pos h𝔪0 _
    have hM1 : 1 ≤ 𝔪 ^ e := Real.one_le_rpow h𝔪1 (by linarith)
    have hr1 : 1 ≤ 𝔪 ^ (1 / 2 : ℝ) := by linarith
    refine pair_polySize hd hy ?_ ?_ ?_
    · rw [e1, hcard]; exact hlM
    · rw [Real.rpow_neg_one, e1, hdm]
      exact ⟨(inv_le_one_of_one_le₀ hM1).trans (hr1.trans hK), hKup.trans e3⟩
    · rw [Real.rpow_neg_one, e1]
      constructor
      · rw [inv_le_iff_one_le_mul₀' hMpos]
        have h5 : d.h * (l : ℝ) ^ 2 ≤ d.h * 𝔪 ^ e := mul_le_mul_of_nonneg_left hlM hh0.le
        linarith
      · linarith

/-- The ratios after the join `r`: if the pair line holds at the incoming state with `A_p ≥ 1` and
`16A_p ≤ A_s`, then both ratios to `A_s` are at most `1/128` at the start of the stage. -/
def Pair_Join {n : ℕ} {Ωs : Fin (n + 1) → Type} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (δ ζm b : ℝ) (p r : ℕ) : Prop :=
  (∀ x, |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y x - 1| ≤ 1 / 1000) → ∀ Ap As : ℝ, 1 ≤ Ap →
    16 * Ap ≤ As → PairLine (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (pair_W δ ζm b p) Ap →
    MixLe (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).mass
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).C (1 / 128 * As ^ 2) ∧
    ∀ I J, Pair_Rect (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) 1 I →
      Pair_Rect (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) 1 J →
      MixLe (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).mass
        (((pair_W δ ζm b p (rhoPair (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) I J) : ℝ) : ℂ) •
          (restr J * (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).C * restr I))
        (1 / 128 * As ^ (2.2 : ℝ))

end

/-! ### The path of one weight -/

section

variable {l : ℕ} [NeZero l]

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The facts on the path of §18.3 [sec:mixture] that do not depend on the weight, for the stages
`j₁ − 1 ≤ r ≤ j`, where `k_{j₁}` is the first stage start after `31Λ`: a run over good nodes is
admissible for the tests, one grid step is short, and the sizes are polynomial in `M`. -/
structure Pair_Hist (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j₁ j : ℕ) (L₀ M η ϖ : ℝ) : Prop where
  /-- The corrections are symmetric. -/
  sym : ∀ j ω, (ℰ j ω).IsSymm
  /-- The joins increase. -/
  mono : StrictMono k
  /-- `𝔪 > 0`. -/
  h𝔪 : 0 < 𝔪
  /-- The variance is positive. -/
  hγ : 0 < γ
  /-- `γ ≤ 1/𝔪`. -/
  hγ𝔪 : γ * 𝔪 ≤ 1
  /-- `Y > 0`. -/
  hY : 0 < m.im
  /-- `𝔟 > 1`. -/
  h𝔟 : 1 < 𝔟
  /-- The first stage of the tests is not the first stage. -/
  one : 1 ≤ j₁
  /-- `L₀ ≥ 2000 log 16`. -/
  L₀_ge : 2000 * Real.log 16 ≤ L₀
  /-- The stages are long. -/
  len : ∀ r ≤ j, L₀ ≤ gridTime g (k (r + 1)) - gridTime g (k r)
  /-- The mesh is at most one. -/
  mesh : g.mesh ≤ 1
  /-- `K ≥ 1`. -/
  K_ge : 1 ≤ pair_K 𝔪 m
  /-- `M > 1`. -/
  M_gt : 1 < M
  /-- `η ≥ 0`. -/
  η_nonneg : 0 ≤ η
  /-- A run over good nodes. -/
  run : ∀ r ≤ j, ∀ e, k r < e → e ≤ k (r + 1) →
    (∀ i, k r ≤ i → i < e → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome) →
    (∀ i, k r ≤ i → i < e → fixed_Good m (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i)) →
    Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r ((l : ℝ) ^ 2) ϖ ϖ (k r) e
  /-- One grid step. -/
  near : ∀ r ≤ j, ∀ i, k r ≤ i → i < k (r + 1) → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome →
    fixed_Good m (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) →
    (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
    Pair_Near (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i)
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)) η
  /-- The sizes. -/
  size : ∀ r ≤ j, ∀ i, k r ≤ i → i ≤ k (r + 1) →
    24 ≤ 1 / Real.sqrt (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).h ∧
    1 / Real.sqrt (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).h ≤ l ∧
    Pair_Size (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) ((l : ℝ) ^ 2) ∧
    (RootState (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) →
      (∀ x, 1 / 2 ≤ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).y x ∧
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).y x ≤ 3 / 2) →
      PolySize (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) M 1)

variable {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {j₁ j : ℕ} {L₀ M η ϖ : ℝ}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A positive field comes from a root. -/
private theorem pairTests_some {r i : ℕ}
    (h : ∀ x, |(stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).y x - 1| ≤ 1 / 1000) :
    (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome := by
  by_contra h0
  have h1 : stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i = none := by simpa using h0
  obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
  have h2 : (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).y x = 0 := by
    simp [stageRunDataE, h1, baseData, RespData.y]
  have h3 := h x
  rw [h2] at h3
  norm_num at h3

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The draws at the nodes of a run are tested: a run up to `i₂` is stopped only from `i₂` on. -/
private theorem pairTests_draws [∀ k, MeasurableSpace (Ωs k)] {V tolχ : ℝ} {r i₀ i₂ : ℕ}
    (h : Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂) :
    ∀ i, i₀ ≤ i → i < i₂ → ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ)) := by
  have h1 := h.start
  have h2 := h.lt
  have h3 := h.stop
  have h4 := h.le_n
  have hcE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ h.sym j ω
  have hOK : ∀ q, q ≤ i₂ - 1 - k r → fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω (k r + q) := by
    intro q hq
    have h5 : k r ≤ k r + q := Nat.le_add_right _ _
    have h6 : k r + q < i₂ := by omega
    refine ⟨?_, ?_⟩
    · rw [stageRoot_eq_E, hcE,
        ← stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k h.mono ω r _ h5 (by omega)]
      exact h.some _ h5 h6
    · rw [stageData_eq_E, hcE, ← stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k h.mono ω r _ h5 (by omega)]
      exact h.good _ h5 h6
  have hst : i₂ - 1 - k r < stageStop (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r :=
    (stepTestProb_lt_stop_iff _ k r (by omega)).2 hOK
  exact fun i hi hi' => h.tests.1 i (by omega) (by omega) (by omega)

/-- The run and its grid steps over the nodes `k_r ≤ i < e` with the bundle. -/
private theorem pairTests_grid (H : Pair_Hist E 𝔪 γ 𝔟 ρ m g ℰ k ω j₁ j L₀ M η ϖ) {δ ζm b CM CL : ℝ}
    {p : ℕ} (hδ : 0 ≤ δ ∧ δ ≤ 1) (hζ : 0 ≤ ζm ∧ ζm ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hCM : 0 ≤ CM)
    (hsmall : pair_small 40 p (4 / 3) CM ((l : ℝ) ^ 2) * η ≤ 1) {r e : ℕ} (hr : r ≤ j)
    (h1 : k r < e) (h2 : e ≤ k (r + 1))
    (hN : ∀ i, k r ≤ i → i < e → Pair_Nd m δ b p CM CL
      (zetaRamp ζm (gridTime g (k r)) (gridTime g i)) (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i)) :
    Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r ((l : ℝ) ^ 2) ϖ ϖ (k r) e ∧
      ∀ i, k r ≤ i → i < e → Pair_Grid (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i)
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)) η δ
        (zetaRamp ζm (gridTime g (k r)) (gridTime g i)) b 40 p (4 / 3) CM ((l : ℝ) ^ 2) := by
  have hrun := H.run r hr e h1 h2 (fun i h3 h4 => pairTests_some (hN i h3 h4).y)
    fun i h3 h4 => (hN i h3 h4).good
  refine ⟨hrun, fun i h3 h4 => ?_⟩
  have hnd := hN i h3 h4
  obtain ⟨h5, -, h6, -⟩ := H.size r hr i h3 (h4.le.trans h2)
  exact ⟨H.near r hr i h3 (h4.trans_le h2) (pairTests_some hnd.y) hnd.good
    (pairTests_draws hrun i h3 h4), h5, fun x => (hnd.y x).trans (by norm_num), hδ,
    ⟨le_min zero_le_one (mul_nonneg hζ.1 (Real.exp_pos _).le), min_le_left _ _⟩, hb, by norm_num,
    h6, hCM, by norm_num, hnd.moment, hsmall⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The width of a grid step. -/
private theorem pairTests_h (r i : ℕ) : (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)).h =
    Real.exp (-(gridTime g (i + 1) - gridTime g i)) *
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).h := by
  simp only [RespData.h, stageRunDataE, baseData, remVar]
  rw [show -gridTime g (i + 1) = -(gridTime g (i + 1) - gridTime g i) + -gridTime g i by ring,
    Real.exp_add]
  ring

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The masses are nonnegative. -/
private theorem pairTests_mass (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hY : 0 < m.im) (r i : ℕ) (a : Site l) :
    0 ≤ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).mass a := by
  refine mul_nonneg (div_nonneg ?_ ?_) (sq_nonneg _)
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le (Real.exp_pos _).le)
  · exact div_nonneg h𝔪.le hY.le

/-- §18.3 [sec:mixture], **the pair line of one weight along the stages from `31Λ`**. Let `k_{j₁}`
be the first stage start after `31Λ`. If the bundle holds at the nodes from `k_{j₁−1}` to a node
and at the incoming states before it, then (18.3) [eq:W12] for the weight `(δ₁r)^ke^{(δ₁ζr)^b}`,
with the allowance `A₀` of the current stage, holds at that node. The start at `k_{j₁}`
(`hstart`), the ratios at most `1/128` after a join (`hjoin`) and the exclusion of a first contact
inside a stage (`hline`) are the three inputs. -/
private theorem pair_line_path (H : Pair_Hist E 𝔪 γ 𝔟 ρ m g ℰ k ω j₁ j L₀ M η ϖ)
    {δ ζm b B CM CL : ℝ}
    {p : ℕ} (hδ : 0 ≤ δ ∧ δ ≤ 1) (hζ : 0 ≤ ζm ∧ ζm ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hB : 1 ≤ B)
    (hCM : 0 ≤ CM) (hsmall : pair_small 40 p (4 / 3) CM ((l : ℝ) ^ 2) * η ≤ 1)
    (hstart : ∀ (d d' : RespData l) (ζ ζ' i₀ j₀ : ℝ), d'.m = pair_K 𝔪 m →
      Pair_Grid d d' η δ ζ b 40 p (4 / 3) CM ((l : ℝ) ^ 2) → 0 ≤ ζ' →
      ζ' * Real.sqrt d'.h ≤ ζ * Real.sqrt d.h →
      PairLine d' (pair_W δ ζ' b p) (pairCap B (pair_K 𝔪 m) i₀ j₀ j₀))
    (hjoin : ∀ r, j₁ ≤ r → r ≤ j + 1 →
      (∀ x, |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y x - 1| ≤ 1 / 1000) → ∀ Ap As : ℝ, 1 ≤ Ap →
      16 * Ap ≤ As → PairLine (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (pair_W δ ζm b p) Ap →
      MixLe (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).mass
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).C (1 / 128 * As ^ 2) ∧
      ∀ I J, Pair_Rect (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) 1 I →
        Pair_Rect (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) 1 J →
        MixLe (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).mass
          (((pair_W δ ζm b p (rhoPair (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) I J) : ℝ) : ℂ) •
            (restr J * (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).C * restr I))
          (1 / 128 * As ^ (2.2 : ℝ)))
    (hline : ∀ r i₂, j₁ ≤ r → r ≤ j → let d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
      let ζ := fun i => zetaRamp ζm (gridTime g (k r)) (gridTime g i)
      let A := fun i => pairCap B (pair_K 𝔪 m) (gridTime g (k r)) (gridTime g (k j₁)) (gridTime g i)
      Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r ((l : ℝ) ^ 2) ϖ ϖ (k r) i₂ →
      (∀ i, k r ≤ i → i ≤ i₂ →
        Pair_State (d i) (8 / 3) 1 M δ (ζ i) b p (256 * (CM + 1)) (7 * A i)) →
      (∀ i, k r ≤ i → i < i₂ → Pair_Low (d i) δ (ζ i) b CL) →
      MixLe (d (k r)).mass (d (k r)).C (1 / 128 * A (k r) ^ 2) →
      (∀ I J, Pair_Rect (d (k r)) 1 I → Pair_Rect (d (k r)) 1 J → MixLe (d (k r)).mass
        (((pair_W δ (ζ (k r)) b p (rhoPair (d (k r)) I J) : ℝ) : ℂ) •
          (restr J * (d (k r)).C * restr I)) (1 / 128 * A (k r) ^ (2.2 : ℝ))) →
      (∀ i, k r ≤ i → i < i₂ → PairLine (d i) (pair_W δ (ζ i) b p) (A i)) →
      PairLine (d i₂) (pair_W δ (ζ i₂) b p) (A i₂)) :
    ∀ r e, j₁ ≤ r + 1 → r ≤ j + 1 → k r ≤ e → e ≤ k (r + 1) → e ≤ k (j + 1) → k j₁ ≤ e →
      (∀ r' i, j₁ ≤ r' + 1 → r' ≤ r → k r' ≤ i → i < k (r' + 1) → i < e →
        Pair_Nd m δ b p CM CL (zetaRamp ζm (gridTime g (k r')) (gridTime g i))
          (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r' i)) →
      (∀ r', j₁ ≤ r' → r' ≤ r →
        ∀ x, |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r').y x - 1| ≤ 1 / 1000) →
      PairLine (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e)
        (pair_W δ (zetaRamp ζm (gridTime g (k r)) (gridTime g e)) b p)
        (pairCap B (pair_K 𝔪 m) (gridTime g (k r)) (gridTime g (k j₁)) (gridTime g e)) := by
  have hk := H.mono
  have hK0 : 0 ≤ pair_K 𝔪 m := zero_le_one.trans H.K_ge
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hramp0 : ∀ s₁ s, 0 ≤ zetaRamp ζm s₁ s := fun s₁ s =>
    le_min zero_le_one (mul_nonneg hζ.1 (Real.exp_pos _).le)
  have hramp : ∀ s, zetaRamp ζm s s = ζm := fun s => by
    unfold zetaRamp; rw [sub_self, zero_div, Real.exp_zero, mul_one, min_eq_right hζ.2]
  have hstep : ∀ i, 0 ≤ gridTime g (i + 1) - gridTime g i ∧
      gridTime g (i + 1) - gridTime g i ≤ 1 := fun i =>
    ⟨(passDiagPath_time_step g i).1, (passDiagPath_time_step g i).2.trans H.mesh⟩
  intro r
  induction r with
  | zero =>
    intro e h1 h2 h3 h4 h5 h6 hN hP
    -- the first stage of the tests ends at `k 1`
    have hj1 : j₁ = 1 := by have := H.one; omega
    subst hj1
    have he : e = k 1 := le_antisymm h4 h6
    subst he
    have h01 : k 0 < k 1 := hk (by norm_num)
    obtain ⟨-, G⟩ := pairTests_grid H hδ hζ hb hCM hsmall (r := 0) (Nat.zero_le j) h01 le_rfl
      fun i h7 h8 => hN 0 i le_rfl le_rfl h7 h8 h8
    obtain ⟨o, ho⟩ : ∃ o, k 1 = o + 1 := ⟨k 1 - 1, by omega⟩
    have G1 := G o (by omega) (by omega)
    rw [ho]
    exact hstart _ _ _ _ _ _ (pair_K_eq 𝔪 m).symm G1 (hramp0 _ _)
      (pair_zeta_step hζ.1 (stb_time_mono g (Nat.le_succ o)) (pairTests_h 0 o))
  | succ r ih =>
    intro e h1 h2 h3 h4 h5 h6 hN hP
    rcases (show j₁ = r + 1 + 1 ∨ j₁ ≤ r + 1 by omega) with hc | hc
    · -- the start at the end of the stage `j₁ − 1`
      have he : e = k (r + 1 + 1) := le_antisymm h4 (hc ▸ h6)
      subst he
      have hrj : r + 1 ≤ j := by have := hk.le_iff_le.1 h5; omega
      have h01 : k (r + 1) < k (r + 1 + 1) := hk (Nat.lt_succ_self _)
      obtain ⟨-, G⟩ := pairTests_grid H hδ hζ hb hCM hsmall (r := r + 1) hrj h01 le_rfl
        fun i h7 h8 => hN (r + 1) i h1 le_rfl h7 h8 h8
      obtain ⟨o, ho⟩ : ∃ o, k (r + 1 + 1) = o + 1 := ⟨k (r + 1 + 1) - 1, by omega⟩
      have G1 := G o (by omega) (by omega)
      rw [hc, ho]
      exact hstart _ _ _ _ _ _ (pair_K_eq 𝔪 m).symm G1 (hramp0 _ _)
        (pair_zeta_step hζ.1 (stb_time_mono g (Nat.le_succ o)) (pairTests_h _ o))
    · -- the incoming state, the join and the stage
      have hrr : k r < k (r + 1) := hk (Nat.lt_succ_self r)
      have hS := ih (k (r + 1)) hc (by omega) hrr.le le_rfl (hk.monotone h2) (hk.monotone hc)
        (fun r' i h7 h8 h9 h10 h11 => hN r' i h7 (by omega) h9 h10 (h11.trans_le h3))
        (fun r' h7 h8 => hP r' h7 (by omega))
      rw [stageRunDataE_eq_pre] at hS
      have hy := hP (r + 1) hc le_rfl
      obtain ⟨-, hroot⟩ := fixed_pre_root (E := E) (𝔪 := 𝔪) (γ := γ) (𝔟 := 𝔟) (ρ := ρ)
        (m := m) (g := g)
        (ω := ω) H.sym hk H.hγ H.h𝔪 H.hY H.h𝔟 (r + 1) hy
      have hlen := H.len r (by omega)
      have hcap := pair_cap_join (B0' := B) (K := pair_K 𝔪 m) (i := gridTime g (k r))
        (j := gridTime g (k j₁)) (s := gridTime g (k (r + 1))) (H.L₀_ge.trans hlen)
      have hζle : ζm ≤ zetaRamp ζm (gridTime g (k r)) (gridTime g (k (r + 1))) := by
        have := (pair_zeta_rate hζ.1 (gridTime g (k r)) (stb_time_mono g hrr.le)).1
        rwa [hramp] at this
      have hlow := pair_line_mono _ (div_pos hroot.1 hroot.2.1).le
        (w₁ := pair_W δ ζm b p)
        (fun r hr => by have := hδ.1; have := hζ.1; unfold pair_W; positivity)
        (fun r hr => by
          have := hδ.1; have := hζ.1; have := hb.1
          unfold pair_W; gcongr) hS
      obtain ⟨hR1, hR2⟩ := hjoin (r + 1) hc h2 hy _ _ (hB.trans (pair_floor_le_cap hB0 hK0))
        hcap.ge hlow
      set A : ℕ → ℝ := fun i => pairCap B (pair_K 𝔪 m) (gridTime g (k (r + 1)))
        (gridTime g (k j₁)) (gridTime g i) with hA
      have hA1 : ∀ i, 1 ≤ A i := fun i => hB.trans (pair_floor_le_cap hB0 hK0)
      have h0 : PairLine (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1) (k (r + 1)))
          (pair_W δ (zetaRamp ζm (gridTime g (k (r + 1))) (gridTime g (k (r + 1)))) b p)
          (A (k (r + 1))) := by
        have hA2 : 0 ≤ A (k (r + 1)) := zero_le_one.trans (hA1 _)
        have hc0 : ∀ a, 0 ≤ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1) (k (r + 1))).mass a :=
          pairTests_mass H.h𝔪 H.hγ H.hY _ _
        have h1le : ∀ t : ℝ, 0 ≤ t → 1 / 128 * t ≤ t := fun t ht => by linarith
        have hmix : ∀ {X : Matrix (Site l) (Site l) ℂ} {t : ℝ}, 0 ≤ t →
            MixLe (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1) (k (r + 1))).mass X (1 / 128 * t) →
            MixLe (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1) (k (r + 1))).mass X t :=
          fun ht h x => (h x).trans (mul_le_mul_of_nonneg_right (h1le _ ht)
            (Real.rpow_nonneg (Finset.sum_nonneg fun z _ => mul_nonneg (Real.rpow_nonneg (hc0 z) _)
              (Real.rpow_nonneg (norm_nonneg _) _)) _))
        rw [hramp]
        refine ⟨hmix (by positivity) hR1, fun x₀ y₀ a b a' b' ha hb ha' hb' =>
          hmix (Real.rpow_nonneg hA2 _) (hR2 _ _ ?_ ?_)⟩
        · exact ⟨x₀, a, b, ha, hb, rfl⟩
        · exact ⟨y₀, a', b', ha', hb', rfl⟩
      rcases h3.eq_or_lt with h7 | h7
      · rw [← h7]; exact h0
      have hrj : r + 1 ≤ j := by have := hk.lt_iff_lt.1 (h7.trans_le h5); omega
      have hNd : ∀ i, k (r + 1) ≤ i → i < e → _ := fun i h8 h9 =>
        hN (r + 1) i h1 le_rfl h8 (h9.trans_le h4) h9
      obtain ⟨-, G⟩ := pairTests_grid H hδ hζ hb hCM hsmall hrj h7 h4 hNd
      refine pairTests_stage (d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1))
        (ζ := fun i => zetaRamp ζm (gridTime g (k (r + 1))) (gridTime g i)) (A := A) H.M_gt
        H.η_nonneg G (fun i h8 h9 => (hNd i h8 h9).inv) (fun i h8 h9 => ?_)
        (fun i h8 h9 => ⟨hramp0 _ _, pair_zeta_step hζ.1 (stb_time_mono g (Nat.le_succ i))
          (pairTests_h _ i)⟩) (fun i h8 => ⟨hA1 i, ?_⟩) h0 (fun i₂ h8 h9 hSt hL => ?_) e h3 le_rfl
      · obtain ⟨-, h10, -, h11⟩ := H.size (r + 1) hrj i h8 (h9.le.trans h4)
        obtain ⟨-, h12, -, h13⟩ := H.size (r + 1) hrj (i + 1) (by omega) (by omega)
        have hy1 := fun x => abs_le.1 ((hNd i h8 h9).y x)
        have hy2 := fun x => abs_le.1 ((G i h8 h9).pair_y x).2.1
        exact ⟨h11 (G i h8 h9).near.root fun x => ⟨by linarith [(hy1 x).1],
            by linarith [(hy1 x).2]⟩,
          h10, h13 (G i h8 h9).near.root' fun x => ⟨by linarith [(hy2 x).1],
            by linarith [(hy2 x).2]⟩, h12⟩
      · have h10 := (pair_cap_rate (B0' := B) (K := pair_K 𝔪 m) (i := gridTime g (k (r + 1)))
          (j := gridTime g (k j₁)) hB0 hK0 (stb_time_mono g (Nat.le_succ i))).2
        have h11 : Real.exp (0.0095 * (gridTime g (i + 1) - gridTime g i)) ≤ 7 / 6 := by
          have h12 : Real.exp (0.0095 * (gridTime g (i + 1) - gridTime g i)) ≤ Real.exp (1 / 8) :=
            Real.exp_le_exp.2 (by linarith [(hstep i).2])
          have h13 := Real.add_one_le_exp (-(1 / 8) : ℝ)
          have h14 : Real.exp (1 / 8) * Real.exp (-(1 / 8)) = 1 := by
            rw [← Real.exp_add]; norm_num
          have h15 := Real.exp_pos (1 / 8 : ℝ)
          nlinarith
        have h16 := hA1 (i + 1)
        have h17 : A i ≤ 7 / 6 * A (i + 1) :=
          h10.trans (mul_le_mul_of_nonneg_right h11 (by linarith))
        linarith
      · obtain ⟨hrun, -⟩ := pairTests_grid H hδ hζ hb hCM hsmall hrj h8 (h9.trans h4)
          fun i h10 h11 => hNd i h10 (h11.trans_le h9)
        refine hline (r + 1) i₂ hc hrj hrun hSt (fun i h10 h11 => (hNd i h10 (h11.trans_le h9)).low)
          hR1 ?_ hL
        beta_reduce
        rw [hramp]
        exact hR2

end

/-! ### The path facts for large `𝔪` -/

section

variable {l : ℕ} [NeZero l]

/-- `Pair_Near` is monotone in the size of the step. -/
private theorem pairTests_near_mono {d d' : RespData l} {η η' : ℝ} (h : Pair_Near d d' η)
    (hη : η ≤ η') : Pair_Near d d' η' := by
  obtain ⟨e, he, he'⟩ := h.rel
  refine ⟨h.root, h.root', h.m_eq, h.β_le, h.β_ge.trans ?_, e, he, fun x => (he' x).trans hη⟩
  have := h.root'.1
  gcongr

/-- The path facts `Pair_Hist` hold for large `𝔪` on a fine grid, at every good history whose draws
are tested: `M = 𝔪^e`, one step is of size at most `(l²)^{−A'}`. -/
private theorem pairTests_hist (c₀ C₀ Ab B₀ L₀ e aρ A' At : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hB₀ : 0 ≤ B₀) (hAb : 1 ≤ Ab) (hL₀ : 2000 * Real.log 16 ≤ L₀) (he : 100 ≤ e)
    (heB : 2 * (B₀ + 1) ≤ e)
    (haρ : 19 ≤ aρ) (hA' : 0 ≤ A') (hAt : 0 ≤ At) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (E Ag : ℝ) (Ns : ℕ) (k : ℕ → ℕ), Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag →
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) Ns k →
    ∀ (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (ω : GridSpace (Site l) n Ωs)
      (j₁ j : ℕ), (∀ j ω, (ℰ j ω).IsSymm) → 1 ≤ j₁ → j < Ns →
      (∀ r ≤ j, StageTestOK E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (oneCell ℰ) k
        (fixed_OK E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k (oneCell ℰ)) [] [fixed_X 0] 1
        (((l : ℝ) ^ 2) ^ (-At)) ω r) →
      Pair_Hist E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω j₁ j L₀ (𝔪 ^ e) (((l : ℝ) ^ 2) ^ (-A'))
        (((l : ℝ) ^ 2) ^ (-At)) := by
  obtain ⟨C₁, A₁, C₂, A₂, hC₁, hA₁, hC₂, hA₂, hnear⟩ := pair_run_near
  have hfC : 1 ≤ fixed_C₁ := Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.1
  have hfA : 18 ≤ fixed_A₁ := Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.2.1
  have hL2 : 2 ≤ L₀ := by
    have h1 : (1 : ℝ) ≤ Real.log 16 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith
  obtain ⟨Kc, hKc1, hKc2, hKc3, hKc4, hKc5⟩ : ∃ Kc : ℝ,
      10 ^ 6 * (Real.exp (2 * L₀) * (1 * ((1 + 0) * (1 + fixed_CW)))) ≤ Kc ∧ 2 * C₀ ≤ Kc ∧
        1 / c₀ ≤ Kc ∧ 10 ^ 6 ≤ Kc ∧ 1024 * (8 * B₀ + 281) ≤ Kc :=
    ⟨max (10 ^ 6 * (Real.exp (2 * L₀) * (1 * ((1 + 0) * (1 + fixed_CW)))))
      (max (2 * C₀) (max (1 / c₀) (max (10 ^ 6) (1024 * (8 * B₀ + 281))))), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _))),
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))⟩
  set C : ℝ := max C₁ C₂ with hC
  set A : ℝ := A₁ + A₂ + A' with hA
  have hC0 : 0 < C := by linarith [le_max_left C₁ C₂]
  have hA0 : 0 ≤ A := by linarith
  refine ⟨4 * (A + aρ + 40) + 4 * (fixed_A₁ + At + aρ + 40), ?_⟩
  filter_upwards [fixed_size Ab Kc hAb (le_trans (by norm_num) hKc4), pair_K_large C₀ hC₀,
    pairTests_sizes c₀ C₀ B₀ e hc₀ hC₀ he heB, eventually_gt_atTop (2 * C),
    eventually_gt_atTop (2 * fixed_C₁), eventually_ge_atTop (4000 : ℝ)]
    with 𝔪 hsize hKl hsz h2C h2f h4 γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl63 hlB m hYlo hYhi hre n Ωs _ g
      E Ag Ns k
      hAg hmesh hdiv ℰ ω j₁ j hs hj₁ hj hT
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have h := fixed_env (Cp := 1) (CP := 0) hc₀ hC₀ (by linarith) haρ le_rfl le_rfl
    (hsize 𝔟 h𝔟0 h𝔟2 h𝔪𝔟) hKc1 hKc2 hKc3 hKc4 hKc5 hB₀ hγ hγ𝔪 hl63 hlB hYlo hYhi hre hdiv
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 :=
    (le_self_pow₀ h𝔪1 (by norm_num : (64 : ℕ) ≠ 0)).trans (pairTests_side h𝔪0 hγ𝔪 hl63).1
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hme : ∀ x ≤ Ag, g.mesh ≤ V ^ (-x) := fun x hx =>
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg hx))
  have hstp := fun i hi => pair_stp (𝔪 := 𝔪) h𝔪1 hγ hγ𝔪 haρ hAt (by linarith) (by linarith)
    (hme _ (by linarith)) ω (i := i) hi
  have hinc := rowNode_steps g ω (L := V) (K := 1) (C₁ := C) (A₁ := A) h𝔪1 hγ hγ𝔪 hV1 one_pos
    hC0 hA0
    haρ
    (by norm_num; linarith) (by rw [Real.one_rpow]; linarith) (hme _ (by linarith))
  have hkN : ∀ r ≤ j, k (r + 1) ≤ k Ns := fun r hr => h.hk.monotone (by omega)
  exact
    { sym := hs
      mono := h.hk
      h𝔪 := h𝔪0
      hγ := hγ
      hγ𝔪 := hγ𝔪
      hY := hY
      h𝔟 := h.h𝔟
      one := hj₁
      L₀_ge := hL₀
      len := fun r hr => (hdiv.2.2.2.2 r (by omega)).1
      mesh := (hme 0 (by linarith)).trans (by rw [neg_zero, Real.rpow_zero])
      K_ge := (Real.one_le_rpow h𝔪1 (by norm_num)).trans (hKl m hY hYhi)
      M_gt := Real.one_lt_rpow (by linarith) (by linarith)
      η_nonneg := Real.rpow_nonneg hV0.le _
      run := fun r hr i h1 h2 h3 h4 =>
        pair_run_of_env h hY (by omega) h1 h2 hs h3 h4 hstp (hT r hr)
      near := fun r hr i h1 h2 h3 h4 h5 => by
        have hin : i < n := h2.trans_le ((hkN r hr).trans hdiv.2.1)
        have h6 := (hinc i hin h5).2.1
        rw [one_mul] at h6
        set I := ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ +
          (gridTime g (i + 1) - gridTime g i) with hI
        have hρ0 : 0 < V ^ (-aρ) := Real.rpow_pos_of_pos hV0 _
        have hρ1 : V ^ (-aρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
        have h7 : 1 / C * V ^ (-A) * V ^ (-aρ) ≤ 1 / C₁ * V ^ (-A₁) * V ^ (-aρ) := by
          have h8 : 1 / C ≤ 1 / C₁ := one_div_le_one_div_of_le (by linarith) (le_max_left _ _)
          have h9 : V ^ (-A) ≤ V ^ (-A₁) :=
            Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
          gcongr
        have h8 := (hnear l E 𝔪 γ 𝔟 (V ^ (-aρ)) V m g ℰ k ω r i hs h.hk h𝔪0 hY h.h𝔟 h1 h2 h.hVY
          h.hYV h.hlV hγ (((le_mul_of_one_le_right hγ.le h𝔪1).trans hγ𝔪).trans hV1)
          (h.hβV i (h2.le.trans (hkN r hr)))
          h.hVm h.hρ h.hρW h3 h4 (h6.trans_le h7)).2
        refine pairTests_near_mono h8 ?_
        calc C₂ * V ^ A₂ * I ≤ C₂ * V ^ A₂ * (1 / C * V ^ (-A) * V ^ (-aρ)) := by gcongr
          _ ≤ C₂ * V ^ A₂ * (1 / C₂ * V ^ (-A) * 1) := by
              have h9 : 1 / C ≤ 1 / C₂ := one_div_le_one_div_of_le (by linarith) (le_max_right _ _)
              gcongr
          _ = V ^ A₂ * V ^ (-A) := by field_simp
          _ = V ^ (A₂ + -A) := (Real.rpow_add hV0 _ _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
      size := fun r hr i h1 h2 => hsz γ hγ hγ𝔪 l hl63 hlB m hYlo hYhi (gridTime g i)
        (stb_time_nonneg g i)
        ((stb_time_mono g (h2.trans (hkN r hr))).trans_eq hdiv.2.2.2.1) _ (pair_K_eq 𝔪 m).symm rfl }

/-- The bound of a short step is absorbed by a power of the volume. -/
private theorem pairTests_small_ev (p : ℕ) (CM A' : ℝ) (hCM : 0 ≤ CM) (hA' : 40 * p + 21 ≤ A') :
    ∀ᶠ V : ℝ in atTop, pair_small 40 p (4 / 3) CM V * V ^ (-A') ≤ 1 := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1024 * 2 ^ 40 * (Real.exp (40 : ℕ) * (CM + 1)) ^ 3 * (4 / 3) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop (1 : ℝ)] with V h1 h2
  have hV0 : 0 < V := by linarith
  have h3 : pair_small 40 p (4 / 3) CM V = D * V ^ (p * 40 + 20) := by
    unfold pair_small; rw [hD]
  rw [h3, ← Real.rpow_natCast V, mul_assoc, ← Real.rpow_add hV0]
  calc _ ≤ V ^ (1 : ℝ) * V ^ ((p * 40 + 20 : ℕ) + -A') := by
        rw [Real.rpow_one]; gcongr
    _ = V ^ (1 + (((p * 40 + 20 : ℕ) : ℝ) + -A')) := (Real.rpow_add hV0 _ _).symm
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2 (by push_cast; linarith)

end

/-! ### One weight for large `𝔪` -/

section

variable {l : ℕ} [NeZero l]

/-- The conclusion of the pair line of one weight along the path: under the bundle bounds `Pair_Nd`
at the nodes from `k_{j₁−1}` on, the pair line (18.3) [eq:W12] holds from `k_{j₁}` on. -/
def Pair_Path {n : ℕ} {Ωs : Fin (n + 1) → Type} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j₁ j : ℕ) (δ ζm b : ℝ) (p : ℕ) (B CM CL : ℝ) : Prop :=
  ∀ r e, j₁ ≤ r + 1 → r ≤ j + 1 → k r ≤ e → e ≤ k (r + 1) → e ≤ k (j + 1) → k j₁ ≤ e →
    (∀ r' i, j₁ ≤ r' + 1 → r' ≤ r → k r' ≤ i → i < k (r' + 1) → i < e →
      Pair_Nd m δ b p CM CL (zetaRamp ζm (gridTime g (k r')) (gridTime g i))
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r' i)) →
    (∀ r', j₁ ≤ r' → r' ≤ r →
      ∀ x, |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r').y x - 1| ≤ 1 / 1000) →
    PairLine (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e)
      (pair_W δ (zetaRamp ζm (gridTime g (k r)) (gridTime g e)) b p)
      (pairCap B (pair_K 𝔪 m) (gridTime g (k r)) (gridTime g (k j₁)) (gridTime g e))

/-- §18.3 [sec:mixture], the order of the constants of one weight: the constant `C₁` of the
brackets on pairs is fixed after the low moment `C_L`; then the power `k`, then `δ₁` and `C_M`,
then the floor `B'₀`. For large `𝔪` the tests of the family give the pair line along the path. -/
private theorem pair_weight_path (CL : ℝ) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (p : ℕ) (δ CM b : ℝ), 200 ≤ p →
    819200 * C₁ * 14 ≤ p → Pair_Par δ 1 b p → 0 ≤ CM → ∃ Cg B : ℝ, 1 ≤ B ∧
    (∀ ζm : ℝ, (⟨δ, ζm, b, p, B, pair_mu b, C₁, Cg⟩ : Pair_Wt).OK) ∧
    ∀ (c₀ C₀ e A' L₀ : ℝ) (P : ℕ), 0 < c₀ → 0 < C₀ → 1 ≤ e → 40 * p + 21 ≤ A' →
      2 * L₀ * p ≤ 20 * P → ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ : ℝ, 0 < γ → γ * 𝔪 ≤ 1 →
      ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 →
      ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) →
      ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
        (E 𝔟 ρ ζm : ℝ) (k : ℕ → ℕ)
        (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
        (ω : GridSpace (Site l) n Ωs) (j₁ j : ℕ) (α : Type) (Ws : α → Pair_Wt) (w : α),
      Ws w = ⟨δ, ζm, b, p, B, pair_mu b, C₁, Cg⟩ → 0 ≤ ζm ∧ ζm ≤ 1 →
      g.mesh ≤ ((l : ℝ) ^ 2) ^ (-1 : ℝ) →
      (∀ r ≤ j, gridTime g (k (r + 1)) - gridTime g (k r) ≤ 2 * L₀) →
      Pair_Hist E 𝔪 γ 𝔟 ρ m g ℰ k ω j₁ j L₀ (𝔪 ^ e) (((l : ℝ) ^ 2) ^ (-A'))
        (((l : ℝ) ^ 2) ^ (-(26 * e + 4))) →
      (∀ r ≤ j, ∀ x, pair_tOK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r
        (pair_fam 𝔪 γ m g k Ws P ⌈2 * L₀ * 𝔪 ^ (14 * e + 1)⌉₊ (pair_N e 𝔪) (𝔪 ^ (14 * e + 1))
          (gridTime g (k j₁)) r x) ω) →
      (∀ r, j₁ ≤ r → r ≤ j + 1 → Pair_Join E 𝔪 γ 𝔟 ρ m g ℰ k ω δ ζm b p r) →
      Pair_Path E 𝔪 γ 𝔟 ρ m g ℰ k ω j₁ j δ ζm b p B CM CL := by
  obtain ⟨C₁, hC₁, hSL⟩ := pair_stage_line (8 / 3) CL 7 (by norm_num) (by norm_num)
  refine ⟨C₁, hC₁, fun p δ CM b hp hpC hPar hCM => ?_⟩
  have hCM' : 0 ≤ 256 * (CM + 1) := by linarith
  obtain ⟨Cg, B, hB, hSL⟩ := hSL p 1 δ (256 * (CM + 1)) b hp hpC one_pos hPar hCM'
  obtain ⟨hOK, hSL⟩ := hSL B le_rfl
  refine ⟨Cg, B, hB, hOK, fun c₀ C₀ e A' L₀ P hc₀ hC₀ he hA' hP => ?_⟩
  obtain ⟨K₁, hK₁, hSL⟩ := hSL (2 + 4 * e) (by linarith)
  obtain ⟨K₂, hK₂, hst⟩ := pair_start_step CM hCM
  obtain ⟨V₀, hV₀⟩ := eventually_atTop.1 (pairTests_small_ev p CM A' hCM hA')
  filter_upwards [pair_num_large c₀ C₀ e (256 * (CM + 1)) K₁ p hc₀ hC₀ he hCM',
    pair_num_large c₀ C₀ e (256 * (CM + 1)) K₂ p hc₀ hC₀ he hCM', eventually_ge_atTop V₀,
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (p : ℝ)]
    with 𝔪 hN₁ hN₂ h1 h2 h3 γ hγ hγ𝔪 l _ hl63 m hYlo hYhi n Ωs _ g E 𝔟 ρ ζm k ℰ ω j₁ j α Ws w
      hw hζ hmesh
      hlen H hT hJ
  have hl64 := (pairTests_side (by linarith : (0 : ℝ) < 𝔪) hγ𝔪 hl63).1
  have hl32 := (pairTests_side (by linarith : (0 : ℝ) < 𝔪) hγ𝔪 hl63).2
  have hnum := hN₁ l hl32 m hYlo hYhi
  have hK2 := (hN₂ l hl32 m hYlo hYhi).K_ge
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h2 (by norm_num : (64 : ℕ) ≠ 0)).trans hl64
  have hp0 : (0 : ℝ) < p := by have : 0 < p := by omega
                               exact_mod_cast this
  have hb := hPar.b_pos
  have hb' := hPar.b_lt
  have hδ : 0 ≤ δ ∧ δ ≤ 1 := ⟨hPar.δ_pos.le, hPar.pair_basic.1⟩
  have hF0 : 0 < 𝔪 ^ (14 * e + 1) := Real.rpow_pos_of_pos (by linarith) _
  refine pair_line_path H hδ hζ ⟨hb.le, hb'.le⟩ hB hCM (hV₀ _ (h1.trans h𝔪L)) ?_ hJ ?_
  · intro d d' ζ ζ' i₀ j₀ hm G h4 h5
    have := hst l d d' _ δ ζ ζ' b (4 / 3) _ B i₀ j₀ p G h4 h5 (by rw [hm]; exact hK2) (by linarith)
    rwa [hm] at this
  · intro r i₂ hr1 hr2 d ζ A hrun hS hL hR1 hR2 hl
    refine hSL l E 𝔪 γ 𝔟 ρ ((l : ℝ) ^ 2) (((l : ℝ) ^ 2) ^ (-(26 * e + 4))) m g ℰ k ω r i₂ (𝔪 ^ e) ζm
      (𝔪 ^ (14 * e + 1)) (gridTime g (k j₁)) α Ws w P _ (pair_N e 𝔪) hw hζ.1 hnum ?_ ?_ ?_
      (stb_time_mono g (H.mono.monotone hr1)) hrun (hT r hr2) hS hL hR1 hR2 hl
    · refine hmesh.trans ?_
      rw [Real.rpow_neg_one, inv_le_comm₀ (by linarith) (by positivity), inv_div]
      have : (p : ℝ) / 10 ≤ p := by linarith
      linarith
    · refine (hlen r hr2).trans ?_
      rw [mul_div_assoc', le_div_iff₀ hp0]
      linarith
    · refine le_trans ?_ (Nat.le_ceil _)
      exact mul_le_mul_of_nonneg_right (hlen r hr2) hF0.le

end

/-! ### The joins -/

section

variable {l : ℕ} [NeZero l]

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The ratios after a join from the outputs of the jump (`JoinOK`) and a transfer statement for
states. -/
theorem pairTests_join {E 𝔪 γ 𝔟 ρ Ab aEnd bS s₀ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {δ ζm b : ℝ} {p r : ℕ} {A : ℝ → ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hγ : 0 < γ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
        (h𝔟 : 1 < 𝔟)
    (hJ : JoinOK 𝔟 Ab aEnd bS A s₀ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) (ℰ r ω) (gridTime g (k r)))
    (h : ∀ (dp d : RespData l) (Ap As : ℝ), RootState dp → RootState d → d.m = dp.m → d.β = dp.β →
      (∀ x, d.ν x = (jumpState dp (ℰ r ω) (tStar 𝔟)).ν x) →
      JoinOK 𝔟 Ab aEnd bS A s₀ dp d (ℰ r ω) (gridTime g (k r)) → 1 ≤ Ap → 16 * Ap ≤ As →
      PairLine dp (pair_W δ ζm b p) Ap → MixLe d.mass d.C (1 / 128 * As ^ 2) ∧
        ∀ I J, Pair_Rect d 1 I → Pair_Rect d 1 J → MixLe d.mass
          (((pair_W δ ζm b p (rhoPair d I J) : ℝ) : ℂ) • (restr J * d.C * restr I))
            (1 / 128 * As ^ (2.2 : ℝ))) :
    Pair_Join E 𝔪 γ 𝔟 ρ m g ℰ k ω δ ζm b p r := by
  intro hy Ap As h1 h2 hl
  obtain ⟨h3, h4, h5, h6, h7⟩ := pair_join_run hs hk hγ h𝔪 hY h𝔟 r hy hJ.1
  rw [stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl (hk (Nat.lt_add_one r))]
  exact h _ _ _ _ h3 h4 h5 h6 h7 hJ h1 h2 hl

end

/-! ### The unit -/

section

variable {l : ℕ} [NeZero l]

/-- `𝔟` is large with `𝔪`. -/
private theorem pairTests_b_large (Ab x : ℝ) (hAb : 0 < Ab) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → x ≤ 𝔟 := by
  filter_upwards [eventually_ge_atTop (max 0 x ^ Ab)] with 𝔪 h𝔪 𝔟 h𝔟 h𝔪𝔟
  exact (le_max_right _ _).trans
    ((Real.rpow_le_rpow_iff (le_max_left _ _) h𝔟.le hAb).1 (h𝔪.trans h𝔪𝔟))

/-- The first stage start at or after a time `x`. -/
private theorem pairTests_firstStart {n : ℕ} (g : GridNodes n) (k : ℕ → ℕ) (hk : Monotone k)
    (N : ℕ) {x : ℝ} (hx : x ≤ gridTime g (k N)) :
    ∃ j ≤ N, firstStart g k N x = gridTime g (k j) ∧ x ≤ gridTime g (k j) ∧
      ∀ i < j, gridTime g (k i) < x := by
  classical
  have hex : ∃ j, x ≤ gridTime g (k j) := ⟨N, hx⟩
  have hN : Nat.find hex ≤ N := Nat.find_min' hex hx
  have hspec := Nat.find_spec hex
  have hmem : gridTime g (k (Nat.find hex)) ∈
      (fun j => gridTime g (k j)) '' {j | j ≤ N ∧ x ≤ gridTime g (k j)} :=
    ⟨Nat.find hex, ⟨hN, hspec⟩, rfl⟩
  have hlow : ∀ y ∈ (fun j => gridTime g (k j)) '' {j | j ≤ N ∧ x ≤ gridTime g (k j)},
      gridTime g (k (Nat.find hex)) ≤ y := by
    rintro y ⟨j, ⟨-, hj⟩, rfl⟩
    exact stb_time_mono g (hk (Nat.find_min' hex hj))
  refine ⟨Nat.find hex, hN, ?_, hspec, fun i hi => not_le.1 (Nat.find_min hex hi)⟩
  exact le_antisymm (csInf_le ⟨_, hlow⟩ hmem) (le_csInf ⟨_, hmem⟩ hlow)

/-- The stage of a node. -/
private theorem pairTests_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {r i : ℕ} (h4 : k r ≤ i)
    (h5 : i < k (r + 1)) : lastJoin k i = r := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hk.le_apply.trans h4, fun _ => h4, fun j' hj' _ h => ?_⟩
  exact absurd (h5.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A node with the bundle at a time after `30Λ` satisfies the bounds read by the pair tests. -/
private theorem pairTests_nd {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8} {c : Ctx} {Δ : ℝ}
    {Fam : Set (Site l → ℝ)} {Mo : ℕ} {d₀ : RespData l} {c₀ : ℝ} {m : ℂ} {dF : RespData l} {sF : ℝ}
    {d : RespData l} {s : ℝ} (hB : ProvBundleF t2 t4 t6 t8 c Δ Fam Mo d₀ c₀ m dF sF d s)
    (hm : 0 < m.im) (hΔ : Δ ≤ 1 / 1000) (hb0 : 0 < c.𝔟) (hq : c.𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4)
    {δ b CM CL ζ : ℝ} {p : ℕ} (hroot : (∀ x, |d.y x - 1| ≤ 1 / 1000) → RootState d)
    (hM : RootState d → ∀ x, ∑ z, d.mass z * pair_H δ ζ b p (d.rho x z) ^ 40 * d.D x z ^ 2 ≤ CM)
    (hL : RootState d → Pair_Low d δ ζ b CL) : Pair_Nd m δ b p CM CL ζ d := by
  have hy : ∀ x, |d.y x - 1| ≤ 1 / 1000 := fun x => (rowNode_y hm hB.1.1 x).trans hΔ
  have hd := hroot hy
  obtain ⟨-, h1, h2⟩ := pair_bundle_state hB hd hm (hΔ.trans (by norm_num)) hb0 hq
  exact ⟨hy, h1, h2, hM hd, hL hd⟩

/-- From the path of one weight to the nodes and the incoming states of the process: the bundle at
the earlier nodes and joins gives the pair line at the node `e` of the run of the stage `r`. -/
private theorem pairTests_apply {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {j₁ j : ℕ} {δ ζm b B CM CL : ℝ} {p : ℕ} (hk : StrictMono k)
    {Prov : RespData l → ℝ → RespData l → ℝ → Prop}
    (hP : Pair_Path E 𝔪 γ 𝔟 ρ m g ℰ k ω j₁ j δ ζm b p B CM CL)
    (hN : ∀ r i dF, j₁ ≤ r + 1 → k r ≤ i → i < k (r + 1) → i < k (j + 1) →
      Prov dF (gridTime g (k r)) (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) (gridTime g i) →
      Pair_Nd m δ b p CM CL (zetaRamp ζm (gridTime g (k r)) (gridTime g i))
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i))
    (hy : ∀ r dF sF, Prov dF sF (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (gridTime g (k r)) →
      ∀ x, |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y x - 1| ≤ 1 / 1000) {r e : ℕ}
    (h1 : j₁ ≤ r + 1) (h2 : r ≤ j + 1) (h3 : k r ≤ e) (h4 : e ≤ k (r + 1)) (h5 : e ≤ k (j + 1))
    (h6 : k j₁ ≤ e)
    (hprov : ∀ i', k 0 ≤ i' → i' < e → Prov (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k i')))
      (gridTime g (k (lastJoin k i'))) (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i') (gridTime g i'))
    (hpre : ∀ r' ≤ r, Prov (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k (k r' - 1))))
      (gridTime g (k (lastJoin k (k r' - 1)))) (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r')
      (gridTime g (k r'))) :
    PairLine (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e)
      (pair_W δ (zetaRamp ζm (gridTime g (k r)) (gridTime g e)) b p)
      (pairCap B (pair_K 𝔪 m) (gridTime g (k r)) (gridTime g (k j₁)) (gridTime g e)) := by
  refine hP r e h1 h2 h3 h4 h5 h6 (fun r' i h7 h8 h9 h10 h11 => ?_) fun r' _ h8 =>
    hy r' _ _ (hpre r' h8)
  have h := hprov i ((hk.monotone (Nat.zero_le r')).trans h9) h11
  rw [pairTests_lastJoin hk h9 h10, ← stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r' i h9 h10] at h
  exact hN r' i _ h7 h9 h10 (h11.trans_le h5) h

end

section

variable {l : ℕ} [NeZero l]

/-- The warm stage, §18.3 [sec:mixture], first part: over every frame with the record
`UnitFrame.OK`, the pair tests hold from `31 log 𝔪` on. -/
theorem pairTests_holds : FrameGen L4b1Unit := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ _ _ _ _ hU
  obtain ⟨hBase, hRoot, -, -, hDelta, -⟩ := hU
  intro t2 ht2 Ab hAb K₀ Cm δl hK₀ hδl
  have hBs : 0 < t2.Bs := ht2.2.2.1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = t2.Bs + 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by linarith
  obtain ⟨C₁, hC₁, hW⟩ := pair_weight_path (pair_CL (δl 100) Q)
  -- the parameters of the polynomial weights
  obtain ⟨kP, hkP⟩ : ∃ kP : ℕ → ℕ, ∀ v, 200 ≤ kP v ∧ v + 3 < kP v ∧ 819200 * C₁ * 14 ≤ kP v :=
    ⟨fun v => max 200 (max (v + 4) ⌈819200 * C₁ * 14⌉₊), fun v => ⟨le_max_left _ _,
      lt_of_lt_of_le (by omega) ((le_max_left (v + 4) _).trans (le_max_right _ _)),
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))⟩⟩
  obtain ⟨CP, hCP⟩ : ∃ CP : ℕ → ℝ, ∀ v,
      CP v = 2 ^ (40 + 1) / δl (100 + 10 * kP v) ^ (40 * kP v) * Q := ⟨_, fun _ => rfl⟩
  have hCP0 : ∀ v, 0 ≤ CP v := fun v => by
    have := (hδl (100 + 10 * kP v)).1
    rw [hCP]; positivity
  have hpar : ∀ v, ∃ δ : ℝ, δ ≤ 1 ∧ Pair_Par δ 1 (1 / 2) (kP v) := fun v => by
    obtain ⟨δ, h1, h2, -, h3, h4, -⟩ := pair_choose_delta (kP v) (d' := 144) (b := 1 / 2) (q := 1)
      (δs := 1) (by norm_num) (by norm_num) one_pos one_pos
    exact ⟨δ, h2, h1, zero_le_one, le_rfl, by norm_num, by norm_num, by have := (hkP v).1; omega,
      h3, h4⟩
  choose δ₁ hδ₁ hpar using hpar
  have hWP := fun v => hW (kP v) (δ₁ v) (CP v) (1 / 2) (hkP v).1 (hkP v).2.2 (hpar v) (hCP0 v)
  choose Cg BP hBP hOKP hWP using hWP
  refine ⟨kP, δ₁, BP, fun v => ⟨(hkP v).1, (hkP v).2.1, (hpar v).δ_pos, hBP v, ?_⟩⟩
  intro t4 ht4 _ _ h4δ h4k h4δ₁ h4B Mo B₀ DS aρ CF Cc h5 τ b δ aac ap aEnd hb hb1 haE
  obtain ⟨h31, hDS, haρ, -, -⟩ := h5
  have hB₀ : 0 ≤ B₀ := by linarith
  -- the parameters of the exponential weight
  obtain ⟨kE, hkE⟩ : ∃ kE, kE = kP 0 := ⟨_, rfl⟩
  have hkE200 : 200 ≤ kE := hkE ▸ (hkP 0).1
  by_cases hpos : 0 < τ ∧ 0 < δ
  swap
  · obtain ⟨δE, h1, -, -, -, -, h2⟩ := pair_choose_delta kE (d' := 144) (b := b) (q := aEnd / 2)
      (δs := 1) (by norm_num) hb (by positivity) one_pos
    exact ⟨kE, δE, 1, hkE200, h1, by linarith, le_rfl, fun t6 ht6 h3 _ h4 => absurd
      ⟨h3 ▸ ht6.2.2.2.2.2.1, h4 ▸ ht6.2.2.2.2.2.2.1⟩ hpos⟩
  obtain ⟨hτ, hδ⟩ := hpos
  obtain ⟨δs₁, CE, hδs₁, hCE, hmomE⟩ := pair_bundle_moment_exp (δR := δ) (τ := τ) (b := b)
    (dl := δl (100 + 10 * kE)) (p := 40) (k := kE) (l' := 100 + 10 * kE) (by omega) (by omega) hδ
    (hδl _).1 (hδl _).2 hb hτ
  obtain ⟨δs₂, hδs₂, hlowE⟩ := pair_low_exp (δR := δ) (τ := τ) (b := b) (dl := δl 100) Q hδ
    (hδl _).1 (hδl _).2 hb hτ hQ0
  obtain ⟨δs₃, hδs₃, 𝔟E, -, hjoinE⟩ := pair_join_ok (CA := 2) hAb haE hb kE
  obtain ⟨δE, hδE, hδE1, hδEs, h3k, h3d, hδEb⟩ := pair_choose_delta kE (d' := 144) (b := b)
    (q := aEnd / 2) (δs := min δs₁ (min δs₂ δs₃)) (by norm_num) hb (by positivity) (by positivity)
  have hδE₁ : δE ≤ δs₁ := hδEs.trans (min_le_left _ _)
  have hδE₂ : δE ≤ δs₂ := hδEs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδE₃ : δE ≤ δs₃ := hδEs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hparE : Pair_Par δE 1 b kE :=
    ⟨hδE, zero_le_one, le_rfl, hb, hb1, by omega, h3k, h3d⟩
  have hCEQ : 0 ≤ CE * Q := by positivity
  obtain ⟨CgE, BE, hBE, hOKE, hWE⟩ := hW kE δE (CE * Q) b hkE200 (hkE ▸ (hkP 0).2.2) hparE hCEQ
  refine ⟨kE, δE, BE, hkE200, hδE, by linarith, hBE, ?_⟩
  intro t6 ht6 h6τ h6b h6δ _ _ h6a h6k h6δE h6B
  obtain ⟨-, -, -, -, -, -, -, hζm, hζm1, -, -, -, -, -, h16, -, -, -⟩ := ht6
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ h8 => ?_⟩⟩
  intro t8
  have hC : 0 < t8.C := lt_of_lt_of_le one_pos h8.2.2.1
  have hϑ : 0 < t8.ϑ := h8.2.2.2.1
  have hL16 : 2000 * Real.log 16 ≤ L₀ := h16.trans hL₀
  have hL1 : 1 ≤ L₀ := by
    have h1 : (1 : ℝ) ≤ Real.log 16 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith
  -- the exponents of the tests
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (B₀ + 1) + 200 := ⟨_, rfl⟩
  obtain ⟨S, hSE, hSP⟩ : ∃ S : ℕ, kE ≤ S ∧ ∀ v ≤ Mo, kP v ≤ S :=
    ⟨kE + ∑ v ∈ Finset.range (Mo + 1), kP v, Nat.le_add_right _ _, fun v hv =>
      (Finset.single_le_sum (f := kP) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hv))).trans (Nat.le_add_left _ _)⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ, 2 * L₀ * S ≤ 20 * P :=
    ⟨⌈2 * L₀ * S⌉₊, (Nat.le_ceil _).trans (by linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * L₀ * S⌉₊])⟩
  have hPp : ∀ p : ℕ, p ≤ S → 2 * L₀ * p ≤ 20 * P := fun p hp =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (by linarith)).trans hP
  have hA'p : ∀ p : ℕ, p ≤ S → (40 * p + 21 : ℝ) ≤ 40 * S + 21 := fun p hp => by
    have : (p : ℝ) ≤ S := by exact_mod_cast hp
    linarith
  obtain ⟨Ws, hWsE, hWsP⟩ : ∃ Ws : Option (Fin (Mo + 1)) → Pair_Wt,
      Ws none = ⟨δE, t6.ζm, b, kE, BE, pair_mu b, C₁, CgE⟩ ∧
      ∀ v : Fin (Mo + 1), Ws (some v) =
        ⟨δ₁ v, 0, 1 / 2, kP v, BP v, pair_mu (1 / 2), C₁, Cg v⟩ :=
    ⟨fun a => a.elim ⟨δE, t6.ζm, b, kE, BE, pair_mu b, C₁, CgE⟩ fun v =>
      ⟨δ₁ v, 0, 1 / 2, kP v, BP v, pair_mu (1 / 2), C₁, Cg v⟩, rfl, fun _ => rfl⟩
  have hWsOK : ∀ a, (Ws a).OK := by
    rintro (_ | v)
    · rw [hWsE]; exact hOKE _
    · rw [hWsP]; exact hOKP _ _
  obtain ⟨Ag₁, hhist⟩ := pairTests_hist c₀ C₀ Ab B₀ L₀ e aρ (40 * S + 21) (26 * e + 4) hc₀ hC₀ hB₀
    hAb hL16 (by linarith) (by linarith) haρ (by positivity) (by linarith)
  obtain ⟨Ag₂, hprob⟩ := pair_tests_prob c₀ C₀ Ab B₀ DS L₀ (14 * e + 1) (26 * e + 4) hc₀ hC₀ hAb
    hDS.le hL1 (by linarith) (by linarith) Ws hWsOK P
  have hEev := hWE c₀ C₀ e (40 * S + 21) L₀ P hc₀ hC₀ (by linarith) (hA'p kE hSE) (hPp kE hSE)
  have hPev := Filter.eventually_all.2 fun v : Fin (Mo + 1) =>
    hWP v c₀ C₀ e (40 * S + 21) L₀ P hc₀ hC₀ (by linarith)
      (hA'p _ (hSP v (Nat.le_of_lt_succ v.isLt))) (hPp _ (hSP v (Nat.le_of_lt_succ v.isLt)))
  have hjP := fun v : Fin (Mo + 1) =>
    pair_join_ok_poly (CA := 2) hAb haE hb (hpar v).δ_pos.le (kP v)
  choose 𝔟P h𝔟P hjoinP using hjP
  have hjev := Filter.eventually_all.2 fun v : Fin (Mo + 1) =>
    pairTests_b_large Ab (𝔟P v) (by linarith)
  obtain ⟨𝔪B, hB⟩ := hBase Ab
  obtain ⟨𝔪R, hR⟩ := hRoot Ab
  obtain ⟨𝔪D, hD⟩ := hDelta t8 hϑ hC (1 / 1000) (by norm_num) Ab
  have hd0 : (0 : ℝ) < dExp / 10000 := by norm_num [dExp]
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (hhist.and (hprob.and (hEev.and (hPev.and (hjev.and
    ((pairTests_b_large Ab 𝔟E (by linarith)).and
    ((pairTests_b_large Ab ((4 : ℝ) ^ (1 / (dExp / 10000))) (by linarith)).and
    ((eventually_ge_atTop (Real.exp (5 * L₀ + 10))).and ((eventually_ge_atTop 𝔪B).and
    ((eventually_ge_atTop 𝔪R).and (eventually_ge_atTop 𝔪D)))))))))))
  refine ⟨max 1 (max Ag₁ Ag₂), 𝔪₀, fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ Pr _ g N k hfr Fam _ => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hhist, hprob, hEev, hPev, hjev, hbE, hb4, hexp, h1, h2, h3⟩ := h𝔪₀ 𝔪 h𝔪
  obtain ⟨⟨hγ, hγ𝔪, h𝔟0, h𝔟2, h𝔪𝔟, -, hl63, hlB, -⟩, hmesh, hdiv⟩ :=
    hB B₀ L₀ (max 1 (max Ag₁ Ag₂)) 𝔪 γ 𝔟 l E m n g N k h1 hfr
  obtain ⟨hYlo, hYhi, hre⟩ := hR B₀ L₀ (max 1 (max Ag₁ Ag₂)) 𝔪 γ 𝔟 l E m n g N k h2 hfr
  obtain ⟨-, hΔ⟩ := hD B₀ L₀ (max 1 (max Ag₁ Ag₂)) 𝔪 γ 𝔟 l E m n g N k h3 hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hk : StrictMono k := hdiv.1
  have h𝔪2 : 2 ≤ 𝔪 := le_trans (by linarith [Real.add_one_le_exp (5 * L₀ + 10)]) hexp
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔟4 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 := by
    have h4 := Real.rpow_le_rpow (by positivity) (hb4 𝔟 h𝔟0 h𝔪𝔟) hd0.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hd0.ne', Real.rpow_one] at h4
    rw [Real.rpow_neg h𝔟0.le, one_div]
    exact inv_anti₀ (by norm_num) h4
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h
    have h' : 𝔟 ^ Ab ≤ 1 := Real.rpow_le_one h𝔟0.le (not_lt.1 h) (by linarith)
    linarith
  have hlL : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
  -- the clock of the stage starts
  have hmono : ∀ {a b : ℕ}, a ≤ b → gridTime g a ≤ gridTime g b := fun h => stb_time_mono g h
  have hs0 : gridTime g (k 0) = s₀ := hdiv.2.2.1
  have hsw : gridTime g (k N) = 60 * Λ := hdiv.2.2.2.1
  have hlen := hdiv.2.2.2.2
  have hΛ : 5 * L₀ + 10 ≤ Λ := by
    have h := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  have hlog𝔟 : 0 < Real.log 𝔟 := Real.log_pos h𝔟1
  have h5s : 5 * (dExp * Real.log 𝔟) ≤ Λ := by
    have h := Real.log_le_log h𝔟0 h𝔟2
    rw [Real.log_mul two_ne_zero h𝔪0.ne'] at h
    have h2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp two_pos]
      linarith [Real.exp_one_gt_d9]
    change _ ≤ Real.log 𝔪
    change _ ≤ Real.log 𝔪 at hΛ
    norm_num [dExp]
    linarith
  have hs₀0 : 0 ≤ dExp * Real.log 𝔟 := mul_nonneg (by norm_num [dExp]) hlog𝔟.le
  obtain ⟨j₀, -, hj30, h30, hlt30⟩ := pairTests_firstStart g k hk.monotone N
    (x := 30 * Λ) (by rw [hsw]; linarith)
  obtain ⟨j₁, hj₁N, hj31, h31, -⟩ := pairTests_firstStart g k hk.monotone N
    (x := 31 * Λ) (by rw [hsw]; linarith)
  have hone : ∀ q, 30 * Λ ≤ gridTime g (k q) → 1 ≤ q := fun q hq => by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, hs0] at hq
      change _ ≤ dExp * Real.log 𝔟 at hq
      linarith
    · exact h
  have hj₀1 := hone j₀ h30
  have hj₁1 := hone j₁ (by linarith)
  have hj30up : gridTime g (k j₀) ≤ 30 * Λ + 2 * L₀ := by
    have h1 := hlt30 (j₀ - 1) (by omega)
    rcases le_total j₀ N with h | h
    · have h2 := (hlen (j₀ - 1) (by omega)).2
      rw [Nat.sub_add_cancel hj₀1] at h2
      linarith
    · have h2 := hlt30 (j₀ - 1) (by omega)
      by_contra h3
      rcases h.eq_or_lt with h4 | h4
      · have h2 := (hlen (j₀ - 1) (by omega)).2
        rw [Nat.sub_add_cancel hj₀1] at h2
        linarith
      · have := hlt30 N h4
        rw [hsw] at this
        linarith
  have hlate : ∀ r i, j₁ ≤ r + 1 → k r ≤ i → 31 * Λ - 2 * L₀ ≤ gridTime g i := fun r i h1 h2 => by
    have h3 := (hlen (j₁ - 1) (by omega)).2
    rw [Nat.sub_add_cancel hj₁1] at h3
    have h4 := hmono ((hk.monotone (show j₁ - 1 ≤ r by omega)).trans h2)
    linarith
  refine ⟨pair_T E 𝔪 γ 𝔟 ρ m g k (pair_fam 𝔪 γ m g k Ws P ⌈2 * L₀ * 𝔪 ^ (14 * e + 1)⌉₊ (pair_N e 𝔪)
    (𝔪 ^ (14 * e + 1)) (firstStart g k N (31 * Λ))) (((l : ℝ) ^ 2) ^ (-(26 * e + 4))),
    hprob γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre n Ωs Pr g E aρ 2 Cc _ _ N _ k
      ((le_max_right _ _).trans (le_max_right _ _)) hmesh hdiv haρ, ?_⟩
  intro ℰ hℰ A B hcap c d₀ c₀' ω j hj _ hT hJn
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  have hH := hhist γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre n Ωs g E _ N k
    ((le_max_left _ _).trans (le_max_right _ _)) hmesh hdiv ℰ ω j₁ j hs hj₁1 hj
    fun r hr => (hT r hr).1
  have hmesh1 : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-1 : ℝ) :=
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hlL (neg_le_neg (le_max_left _ _)))
  have hT2 : ∀ r ≤ j, ∀ x, pair_tOK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r
      (pair_fam 𝔪 γ m g k Ws P ⌈2 * L₀ * 𝔪 ^ (14 * e + 1)⌉₊ (pair_N e 𝔪) (𝔪 ^ (14 * e + 1))
        (gridTime g (k j₁)) r x) ω := fun r hr x => by
    rw [← hj31]; exact (hT r hr).2 x
  have hKc : c.K = pair_K 𝔪 m := by
    rw [pair_K_eq]
    rfl
  -- the joins
  have hAs : ∀ r, j₁ ≤ r → 0 ≤ A (gridTime g (k r)) ∧ A (gridTime g (k r)) ≤ 2 * 𝔟 ^ aExp ∧
      capLen 𝔟 s₀ (gridTime g (k r)) = 1 := fun r hr => by
    have h4 := hlate r _ (by omega) le_rfl
    exact ⟨(Real.rpow_nonneg h𝔟0.le _).trans (hcap.2.1 _ (hs0.ge.trans
      (hmono (hk.monotone (Nat.zero_le r))))).1, (hcap.2.2 _ (by linarith)).2,
      fourth_capLen_one h𝔟0 (by linarith)⟩
  have hJE : ∀ r, j₁ ≤ r → r ≤ j + 1 → Pair_Join E 𝔪 γ 𝔟 ρ m g ℰ k ω δE t6.ζm b kE r :=
    fun r hr1 hr2 => by
      obtain ⟨h4, h5, h6⟩ := hAs r hr1
      have h7 := hJn r hr2
      rw [h6a, h6b] at h7
      exact pairTests_join hs hk hγ h𝔪0 hY h𝔟1 h7 fun dp d Ap As g1 g2 g3 g4 g5 g6 g7 g8 g9 =>
        hjoinE l dp d _ 𝔟 s₀ _ δE t6.ζm Ap As A (hbE 𝔟 h𝔟0 h𝔪𝔟) g1 g2 g3 g4 g5 g6 h6 h4 h5 hδE.le
          hδE₃ hζm.le hζm1 g7 g8 g9
  have hJP : ∀ v : Fin (Mo + 1), ∀ r, j₁ ≤ r → r ≤ j + 1 →
      Pair_Join E 𝔪 γ 𝔟 ρ m g ℰ k ω (δ₁ v) 0 (1 / 2) (kP v) r := fun v r hr1 hr2 => by
    obtain ⟨h4, h5, h6⟩ := hAs r hr1
    have h7 := hJn r hr2
    rw [h6a, h6b] at h7
    have hWW : pair_W (δ₁ v) 0 (1 / 2) (kP v) = pair_W (δ₁ v) 0 b (kP v) := by
      rw [pair_W_zero (by norm_num), pair_W_zero hb.ne']
    refine pairTests_join hs hk hγ h𝔪0 hY h𝔟1 h7 fun dp d Ap As g1 g2 g3 g4 g5 g6 g7 g8 g9 => ?_
    rw [hWW] at g9 ⊢
    exact hjoinP v l dp d _ 𝔟 s₀ _ Ap As A (hjev v 𝔟 h𝔟0 h𝔪𝔟) g1 g2 g3 g4 g5 g6 h6 h4 h5 g7 g8 g9
  have hpathE := hEev γ hγ hγ𝔪 l hl63 m hYlo hYhi n Ωs g E 𝔟 ρ t6.ζm k ℰ ω j₁ j _ Ws none hWsE
    ⟨hζm.le, hζm1⟩ hmesh1 (fun r hr => (hlen r (by omega)).2) hH hT2 hJE
  have hpathP := fun v => hPev v γ hγ hγ𝔪 l hl63 m hYlo hYhi n Ωs g E 𝔟 ρ 0 k ℰ ω j₁ j _ Ws (some v)
    (hWsP v) ⟨le_rfl, zero_le_one⟩ hmesh1 (fun r hr => (hlen r (by omega)).2) hH hT2 (hJP v)
  -- the bundle at a node
  have hnode : ∀ r i, j₁ ≤ r + 1 → k r ≤ i → i < k (r + 1) →
      c.j30 ≤ gridTime g i ∧ capLen c.𝔟 c.s₀ (gridTime g i) = 1 ∧ c.B (gridTime g i) ≤ Q ∧
        rowB4 c.𝔪 c.j30 (gridTime g i) ≤ Q ∧
        ((∀ x, |(stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).y x - 1| ≤ 1 / 1000) →
          RootState (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i)) := fun r i h4 h5 h6 => by
    have h7 := hlate r i h4 h5
    have e30 : c.j30 = gridTime g (k j₀) := hj30
    refine ⟨by rw [e30]; linarith, fourth_capLen_one h𝔟0 (by linarith), ?_, ?_, fun hy =>
      rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪0 hY h𝔟1 r i h5 h6.le (pairTests_some hy)⟩
    · have := (hcap.2.2 (gridTime g i) (by linarith)).1
      change B (gridTime g i) ≤ Q
      linarith
    · refine (fourth_rowB4_le_two (𝔪 := 𝔪) h𝔪0 ?_).trans (by linarith)
      rw [e30]
      change 0.01 * Λ ≤ _
      linarith
  have hΔ' : U.delta t8 𝔟 m.im ≤ 1 / 1000 := hΔ
  have hfm : ∀ v ≤ Mo, 100 + 10 * kP v ≤ fourthMax t4 Mo := fun v hv => by
    have h4 : t4.kP v ≤ (Finset.range (Mo + 1)).sup t4.kP :=
      Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hv))
    rw [h4k] at h4
    unfold fourthMax
    rw [h4k]
    omega
  have hfm0 : 100 ≤ fourthMax t4 Mo := le_trans (Nat.le_add_right _ _) (hfm 0 (Nat.zero_le _))
  have hyP : ∀ (r : ℕ) (dF : RespData l) (sF : ℝ), ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im)
      (↑Fam) Mo d₀ c₀' m dF sF (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (gridTime g (k r)) →
      ∀ x, |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y x - 1| ≤ 1 / 1000 := fun r dF sF h x =>
    (rowNode_y hY h.1.1 x).trans hΔ'
  have hNE : ∀ (r i : ℕ) (dF : RespData l), j₁ ≤ r + 1 → k r ≤ i → i < k (r + 1) → i < k (j + 1) →
      ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m dF (gridTime g (k r))
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) (gridTime g i) →
      Pair_Nd m δE b kE (CE * Q) (pair_CL (δl 100) Q)
        (zetaRamp t6.ζm (gridTime g (k r)) (gridTime g i))
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) := fun r i dF h4 h5 h6 _ hprov => by
    obtain ⟨h7, h8, h9, h10, hroot⟩ := hnode r i h4 h5 h6
    have hz := pair_zeta_mem hζm (gridTime g (k r)) (gridTime g i)
    refine pairTests_nd hprov hY hΔ' h𝔟0 h𝔟4 hroot (fun hd => ?_) fun hd => ?_
    · have := hmomE l t2 t4 t6 t8 c _ _ Mo d₀ c₀' m dF _ _ _ δE _ Q h6δ h6τ h6b (by rw [h4δ])
        hprov (hkE ▸ hfm 0 (Nat.zero_le _)) hd h7 h8 h9 h10 hδE.le hδE₁ hz.1.le le_rfl
      rwa [h6b] at this
    · obtain ⟨g1, g2, g3⟩ := pair_bundle_moments hprov h7 h8 h9 h10
      have g2' := g2 100 le_rfl hfm0
      rw [h4δ] at g2'
      rw [h6δ, h6b, h6τ] at g3
      exact hlowE l _ δE _ _ (fun z => ((pair_ward _ hd).2.1 z).le) hδE.le hδE₂ hz.1.le le_rfl hz.2
        g1 g2' g3
  have hNP : ∀ (v : Fin (Mo + 1)) (r i : ℕ) (dF : RespData l), j₁ ≤ r + 1 → k r ≤ i →
      i < k (r + 1) → i < k (j + 1) →
      ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m dF (gridTime g (k r))
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) (gridTime g i) →
      Pair_Nd m (δ₁ v) (1 / 2) (kP v) (CP v) (pair_CL (δl 100) Q)
        (zetaRamp 0 (gridTime g (k r)) (gridTime g i))
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) := fun v r i dF h4 h5 h6 _ hprov => by
    obtain ⟨h7, h8, h9, h10, hroot⟩ := hnode r i h4 h5 h6
    have hz : zetaRamp 0 (gridTime g (k r)) (gridTime g i) = 0 := by simp [zetaRamp]
    rw [hz]
    refine pairTests_nd hprov hY hΔ' h𝔟0 h𝔟4 hroot (fun hd => ?_) fun hd => ?_
    · have := pair_bundle_moment_poly (δ := δ₁ v) (b := 1 / 2) (p := 40) (k := kP v)
        (l' := 100 + 10 * kP v) hprov (by omega) (hfm v (Nat.le_of_lt_succ v.isLt)) (by omega)
        (by rw [h4δ]; exact (hδl _).1) (by rw [h4δ]; exact (hδl _).2) (by norm_num) hd h7 h8 h9 h10
        (hpar v).δ_pos.le (hδ₁ v)
      rw [h4δ, ← hCP] at this
      exact this
    · obtain ⟨g1, g2, -⟩ := pair_bundle_moments hprov h7 h8 h9 h10
      have g2' := g2 100 le_rfl hfm0
      rw [h4δ] at g2'
      exact pair_low_poly (fun z => ((pair_ward _ hd).2.1 z).le) (hδl _).1 (hδl _).2 (by norm_num) _
        g1 g2'
  -- both lines at a node of a run
  have hmain : ∀ r i, j₁ ≤ r + 1 → r ≤ j + 1 → k r ≤ i → i ≤ k (r + 1) → i ≤ k (j + 1) →
      k j₁ ≤ i → (∀ i', k 0 ≤ i' → i' < i →
        ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
          (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k i'))) (gridTime g (k (lastJoin k i')))
          (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i') (gridTime g i')) →
      (∀ r' ≤ r, ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
          (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k (k r' - 1))))
          (gridTime g (k (lastJoin k (k r' - 1))))
          (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r') (gridTime g (k r'))) →
      PairLine (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i)
        (pairWeightE t6.δE (zetaRamp t6.ζm (gridTime g (k r)) (gridTime g i)) t6.bS t6.kE)
        (pairCap t6.BE c.K (gridTime g (k r)) c.j31 (gridTime g i)) ∧
      ∀ v : ℕ, v ≤ Mo → PairLine (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i)
        (pairWeightP (t4.δ₁ v) (t4.kP v))
        (pairCap (t4.B0' v) c.K (gridTime g (k r)) c.j31 (gridTime g i)) :=
    fun r i g1 g2 g3 g4 g5 g6 hprov hpre => by
      have e31 : c.j31 = gridTime g (k j₁) := hj31
      have hh0 : 0 ≤ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).h := by
        refine div_nonneg ?_ ?_
        · exact mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le (Real.exp_pos _).le)
        · exact div_nonneg h𝔪0.le hY.le
      have hz := pair_zeta_mem hζm (gridTime g (k r)) (gridTime g i)
      rw [hKc, e31, h6δE, h6b, h6k, h6B, h4δ₁, h4k, h4B]
      refine ⟨pair_lineE _ hh0 hδE.le hz.1.le hz.2 (pairTests_apply hk hpathE hNE hyP g1 g2 g3 g4 g5
        g6 hprov hpre), fun v hv => ?_⟩
      have h4 := pairTests_apply hk (hpathP ⟨v, Nat.lt_succ_of_le hv⟩)
        (hNP ⟨v, Nat.lt_succ_of_le hv⟩) hyP g1 g2 g3 g4 g5 g6 hprov hpre
      rw [show zetaRamp 0 (gridTime g (k r)) (gridTime g i) = 0 by simp [zetaRamp]] at h4
      exact (pair_lineP _ (by norm_num)).1 h4
  have hge : ∀ i, c.j31 ≤ gridTime g i → k j₁ ≤ i := fun i h => by
    by_contra h4
    have h4 := not_le.1 h4
    have h5 : k j₁ ≤ n := (hk.monotone hj₁N).trans hdiv.2.1
    have h6 : gridTime g i < gridTime g (k j₁) :=
      g.strictMono (Fin.mk_lt_mk.2 (by rw [min_eq_left (h4.le.trans h5), min_eq_left h5]; exact h4))
    rw [show c.j31 = gridTime g (k j₁) from hj31] at h
    linarith
  refine ⟨fun i hi0 hij hprov hpre h31' => ?_, fun j' hj'1 hj'j hprov hpre h31' => ?_⟩
  · have h4 := hge i h31'
    obtain ⟨r, h5, h6⟩ := passDiagCompare_stageIdx k hk hi0
    have h7 : j₁ < r + 1 := hk.lt_iff_lt.1 (h4.trans_lt h6)
    have h8 := hmain r i h7.le (hk.le_iff_le.1 (h5.trans hij)) h5 h6.le hij h4 hprov
      fun r' hr' => hpre r' ((hk.monotone hr').trans h5)
    rw [stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i h5 h6] at h8
    dsimp only
    rw [pairTests_lastJoin hk h5 h6]
    exact h8
  · obtain ⟨r, rfl⟩ : ∃ r, j' = r + 1 := ⟨j' - 1, by omega⟩
    have h4 := hge _ h31'
    have h5 : k r < k (r + 1) := hk (Nat.lt_succ_self r)
    have h8 := hmain r (k (r + 1)) (hk.le_iff_le.1 h4) (by omega) h5.le le_rfl (hk.monotone hj'j) h4
      hprov fun r' hr' => hpre r' (Nat.lt_succ_of_le hr')
    rw [stageRunDataE_eq_pre] at h8
    dsimp only
    rw [pairTests_lastJoin (r := r) hk (by omega) (by omega)]
    exact h8

end

end AndersonEdge
