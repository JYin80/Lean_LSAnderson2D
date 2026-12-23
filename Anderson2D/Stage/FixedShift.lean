module

public import Anderson2D.Stage.CentralFrame
public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Stage.FixedShiftProb
public import Anderson2D.Stage.FixedShiftPath

/-!
# Fixed shifts along a stage

The step unit of §14.3 of Proposition 8 [wa:prop], (14.8) [wa:fixed] and (14.9) [wa:hs]: the
mixed bounds of (14.2) [wa:ordinary] and the fixed-shift ratios.
-/

@[expose] public section
open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump
noncomputable section
namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- One history of the process along the stages `0, …, j`, with its tests, joins, levels and the
fixed-shift ratios at most `1/2` at the state before the first join. -/
structure fixed_Hist (K₀ L₀ Θ Cp CP vlo vhi : ℝ) (A : ℝ → ℝ) (E 𝔪 𝔟 ρ : ℝ) (m : ℂ)
    (g : GridNodes n) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (N : ℕ) (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop where
  /-- The size of the scales. -/
  size : fixed_Size K₀ 𝔪 𝔟 Θ
  /-- The constants are large. -/
  hK₀ : 10 ^ 4 ≤ K₀
  /-- The numerical record. -/
  env : fixed_Env 𝔪 𝔟 ρ m g k N l L₀ Θ ((l : ℝ) ^ 2) (fixed_ϖ l) (fixed_ϖ l) Cp CP vlo vhi
    (fixed_R 𝔪)
  /-- The stage length is at least two. -/
  hL₀ : 2 ≤ L₀
  /-- The free height is positive. -/
  hY : 0 < m.im
  /-- The passive constant is at least four. -/
  hCP : 4 ≤ CP
  /-- The corrections are symmetric. -/
  sym : ∀ j ω, (ℰ j ω).IsSymm
  /-- Good draws make small steps. -/
  stp : ∀ i < n, fixed_Stp 𝔪 ρ ((l : ℝ) ^ 2) (fixed_ϖ l) g ω i
  /-- The stage `j` exists. -/
  hj : j < N
  /-- The tests of the stages up to `j` hold. -/
  tests : ∀ r ≤ j, ω ∈ fixed_T E 𝔪 𝔟 ρ m g k Θ (fixed_R 𝔪) (fixed_ϖ l) ℰ r
  /-- The joins up to `j + 1` are small. -/
  joins : ∀ r ≤ j + 1, fixed_Jn 𝔟 (A (gridTime g (k r))) (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)
    (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) (ℰ r ω)
  /-- The levels of the stage starts. -/
  lev : ∀ r ≤ j, 1 ≤ Θ * fixed_Tl 𝔪 m (A (gridTime g (k r))) (gridTime g (k r)) ∧
      Θ ^ 1000 * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) *
        fixed_Tl 𝔪 m (A (gridTime g (k r))) (gridTime g (k r)) ^ 2) ≤ 1 ∧
      Θ ^ 1000 * Real.sqrt (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) / (𝔪 / m.im)) ≤
        fixed_Tl 𝔪 m (A (gridTime g (k r))) (gridTime g (k r)) *
          (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)))
  /-- The decay of the allowance `A` between two nodes. -/
  cap : ∀ i i', k 0 ≤ i → i ≤ i' → A (gridTime g i) ≤
    Real.exp ((gridTime g i' - gridTime g i) / 100) * A (gridTime g i')
  /-- The allowance is at least one. -/
  one : ∀ i, k 0 ≤ i → 1 ≤ A (gridTime g i)
  /-- The times are nonnegative. -/
  t0 : ∀ i, k 0 ≤ i → 0 ≤ gridTime g i
  /-- The least shift is below `β/2` at every node. -/
  lo : ∀ i ≤ k N, vlo ≤ m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) / 2
  /-- The ratios at the state before the first join. -/
  start : FixedRatioLine (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) 𝔟
    (A (gridTime g (k 0)) ^ 2) (1 / 2) vlo vhi

variable {K₀ L₀ Θ Cp CP vlo vhi : ℝ} {A : ℝ → ℝ} {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {N : ℕ}
  {ω : GridSpace (Site l) n Ωs} {j : ℕ}

private theorem fs_m {d : RespData l} {H0 : Matrix (Site l) (Site l) ℂ} {p : (Site l → ℝ) × ℝ}
    {ν : Site l → ℂ} (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (hd : d = baseData H0 E (1 / 𝔪) m.im p ν) :
    d.m = 𝔪 / m.im := by
  rw [hd]
  change 1 / (1 / 𝔪 * m.im) = _
  field_simp

/-- A state with ratios at most `θ ≤ 1` against its own or an earlier stage start satisfies the
line of (14.8) [wa:fixed]. -/
private theorem fs_ratio {d₀ d : RespData l} {θ θ' a s : ℝ} (h₀ : RootState d₀) (hd : RootState d)
    (hm : d₀.m = 𝔪 / m.im) (hβ : d₀.β = m.im ^ 2 * remVar (1 / 𝔪) s) (h𝔟 : 0 < 𝔟)
    (hvlo : 0 < vlo) (hθ : 0 ≤ θ) (hθ' : θ ≤ θ')
    (h : fixed_Rt 𝔟 vlo vhi θ (fixed_Tl 𝔪 m a s) d) : FixedRatioLine d₀ d 𝔟 (a ^ 2) θ' vlo vhi := by
  have hT0 : 0 ≤ fixed_Tl 𝔪 m a s := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hS0 : 0 ≤ 𝔟 ^ aExp * fixed_Tl 𝔪 m a s := mul_nonneg (Real.rpow_nonneg h𝔟.le _) hT0
  rw [fixed_ratio_iff h₀ hd (mul_nonneg (hθ.trans hθ') (sq_nonneg _)) h𝔟.le, hm, hβ]
  refine ⟨fixed_mix_mono h.1 (mul_le_mul_of_nonneg_right hθ' hT0), fun v hv => ?_⟩
  have hv0 : 0 ≤ v := by obtain ⟨-, -, h1, -⟩ := hv; linarith
  exact fixed_imPart_of_form (fixed_res hd hv0)
    (fixed_form_mono (h.2 v hv) (mul_le_mul_of_nonneg_right hθ' hS0))

private theorem fs_ratio_rt {d₀ d : RespData l} {θ a s : ℝ} (h₀ : RootState d₀) (hd : RootState d)
    (hm : d₀.m = 𝔪 / m.im) (hβ : d₀.β = m.im ^ 2 * remVar (1 / 𝔪) s) (h𝔟 : 0 < 𝔟) (hθ : 0 ≤ θ)
    (h : FixedRatioLine d₀ d 𝔟 (a ^ 2) θ vlo vhi) : fixed_Rt 𝔟 vlo vhi θ (fixed_Tl 𝔪 m a s) d := by
  rw [fixed_ratio_iff h₀ hd (mul_nonneg hθ (sq_nonneg _)) h𝔟.le, hm, hβ] at h
  exact ⟨h.1, fun v hv => fixed_form_of_imPart (h.2 v hv)⟩

/-- The bundle before the join `r`: at the nodes before `k_r` and the incoming states of the
earlier joins. -/
def fixed_Bun (Θ Cp CP E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r : ℕ) : Prop :=
  (∀ i, k 0 ≤ i → i < k r → fixed_Ln m Θ Cp CP (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i)) ∧
    ∀ r' < r, fixed_Ln m Θ Cp CP (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r')

private theorem fs_bundle_y {d : RespData l} (hY : 0 < m.im) (h : fixed_Ln m Θ Cp CP d)
    (x : Site l) :
    |d.y x - 1| ≤ 1 / 2000 := by
  have h1 := (Complex.abs_im_le_norm _).trans (h.1 x)
  rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne'] at h1
  exact h1

/-- The joins of a history, at the states of the runs. -/
private theorem fs_joins (H : fixed_Hist K₀ L₀ Θ Cp CP vlo vhi A E 𝔪 𝔟 ρ m g ℰ k N ω j) {r : ℕ}
    (hr : r ≤ j + 1) : fixed_Jn 𝔟 (A (gridTime g (k r))) (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)
      (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) (ℰ r ω) := by
  rw [stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k H.env.hk ω r (k r) le_rfl
    (H.env.hk (Nat.lt_add_one r))]
  exact H.joins r hr

/-- The ratios at the incoming states of the joins are at most `1/2` against the level of the next
stage start. -/
theorem fixed_incoming_rt (H : fixed_Hist K₀ L₀ Θ Cp CP vlo vhi A E 𝔪 𝔟 ρ m g ℰ k N ω j) :
    ∀ r ≤ j + 1, fixed_Bun Θ Cp CP E 𝔪 𝔟 ρ m g ℰ k ω r →
      (0 < r → fixed_Near (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (1 / 1000)) ∧
      ((∀ x, |(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).y x - 1| ≤ 1 / 1000) →
        fixed_Rt 𝔟 vlo vhi (1 / 2) (fixed_Tl 𝔪 m (A (gridTime g (k r))) (gridTime g (k r)))
          (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith [H.size.h2]
  have h𝔟0 : 0 < 𝔟 := one_pos.trans H.size.h𝔟
  have hk := H.env.hk
  intro r
  induction r with
  | zero =>
    intro _ _
    refine ⟨fun h => absurd h (lt_irrefl _), fun hy => ?_⟩
    obtain ⟨-, hd⟩ := fixed_pre_root (E := E) (ρ := ρ) (g := g) (ω := ω) H.sym hk h𝔪0 H.hY H.size.h𝔟
      0 hy
    exact fs_ratio_rt hd hd (fs_m h𝔪0 H.hY rfl) rfl h𝔟0 (by norm_num) H.start
  | succ r ih =>
    intro hr hB
    have hkr : k r ≤ k (r + 1) := hk.monotone (Nat.le_succ r)
    have hy := fs_bundle_y H.hY (hB.2 r (Nat.lt_succ_self r))
    have h1 := (ih (by omega) ⟨fun i h1 h2 => hB.1 i h1 (h2.trans_le hkr),
      fun r' h1 => hB.2 r' (by omega)⟩).2 fun x => (hy x).trans (by norm_num)
    have h2 := fixed_in_stage H.size H.hK₀ H.env H.hY H.sym H.stp (r := r) (by have := H.hj; omega)
      (H.tests r (by omega)) (H.lev r (by omega)) hy (fs_joins H (by omega)) h1 (k (r + 1))
      (hk (Nat.lt_succ_self r)) le_rfl fun i h3 h4 =>
        hB.1 i ((hk.monotone (Nat.zero_le r)).trans h3) h4
    rw [stageRunDataE_eq_pre] at h2
    refine ⟨fun _ => h2.1, fun _ => ?_⟩
    have hk0 : k 0 ≤ k r := hk.monotone (Nat.zero_le r)
    have hlen := (H.env.len r (by have := H.hj; omega)).1
    have hL := H.hL₀
    have h3 := (fixed_level_decay h𝔪0 H.hY (one_pos.trans_le (H.one _ hk0))
      (stb_time_mono g hkr) (H.cap _ _ hk0 hkr)).1
    set Δ := gridTime g (k (r + 1)) - gridTime g (k r) with hΔ
    set T' := fixed_Tl 𝔪 m (A (gridTime g (k (r + 1)))) (gridTime g (k (r + 1))) with hT'
    have hT0 : 0 ≤ T' := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    have h4 : Real.exp (-(12 / 25) * Δ) ≤ 2 / 3 := by
      have h5 := Real.add_one_le_exp (12 / 25 * Δ)
      rw [show -(12 / 25) * Δ = -(12 / 25 * Δ) by ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have h6 : 3 / 4 * fixed_Tl 𝔪 m (A (gridTime g (k r))) (gridTime g (k r)) ≤ 1 / 2 * T' := by
      have := h3.trans (mul_le_mul_of_nonneg_right h4 hT0)
      linarith
    have ha0 : 0 ≤ 𝔟 ^ aExp := Real.rpow_nonneg h𝔟0.le _
    refine ⟨fixed_mix_mono h2.2.1 h6, fun v hv => fixed_form_mono (h2.2.2 v hv) ?_⟩
    rw [mul_left_comm, mul_left_comm (1 / 2)]
    exact mul_le_mul_of_nonneg_left h6 ha0

/-- §14.3, the reset at a stage end: at the incoming state of every join `1 ≤ r ≤ j + 1` the
fixed-shift ratios of (14.8) [wa:fixed] are at most `1/2` against `A(s)²` at that state. -/
theorem fixed_incoming (H : fixed_Hist K₀ L₀ Θ Cp CP vlo vhi A E 𝔪 𝔟 ρ m g ℰ k N ω j) {r : ℕ}
    (hr0 : 0 < r) (hr : r ≤ j + 1) (hB : fixed_Bun Θ Cp CP E 𝔪 𝔟 ρ m g ℰ k ω r) :
    FixedRatioLine (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) 𝔟
      (A (gridTime g (k r)) ^ 2) (1 / 2) vlo vhi := by
  have h𝔪0 : 0 < 𝔪 := by linarith [H.size.h2]
  obtain ⟨h1, h2⟩ := fixed_incoming_rt H r hr hB
  have h3 := h1 hr0
  exact fs_ratio h3.1 h3.1 (fs_m h𝔪0 H.hY rfl) rfl (one_pos.trans H.size.h𝔟) H.env.hv.1
    (by norm_num) le_rfl (h2 h3.2.2.2)

/-- The lines of the unit at a node or an incoming state of stage `r`. -/
private theorem fs_lines (H : fixed_Hist K₀ L₀ Θ Cp CP vlo vhi A E 𝔪 𝔟 ρ m g ℰ k N ω j) {r i : ℕ}
    (hr : r ≤ j + 1) (hB : fixed_Bun Θ Cp CP E 𝔪 𝔟 ρ m g ℰ k ω r)
    (hP : fixed_Ln m Θ Cp CP (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)) (h₁ : k r ≤ i) (h₂ : i ≤ k (r + 1))
    (h₃ : i ≤ k (j + 1))
    (hN : ∀ i', k r ≤ i' → i' < i → fixed_Ln m Θ Cp CP (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i')) :
    MixedLines (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) 𝔟 (A (gridTime g i)) CP ∧
      FixedRatioLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) 𝔟
        (A (gridTime g (k r)) ^ 2) 1 vlo vhi := by
  have h𝔪0 : 0 < 𝔪 := by linarith [H.size.h2]
  have h𝔟0 : 0 < 𝔟 := one_pos.trans H.size.h𝔟
  have hk := H.env.hk
  have hk0 : k 0 ≤ k r := hk.monotone (Nat.zero_le r)
  have hy := fs_bundle_y H.hY hP
  have h1 := (fixed_incoming_rt H r hr hB).2 fun x => (hy x).trans (by norm_num)
  obtain ⟨-, hN0, h58⟩ := fixed_at_join H.size H.hK₀ H.sym hk H.hY H.env.hv.1 r hy
    (fs_joins H hr) h1
  set T := fixed_Tl 𝔪 m (A (gridTime g (k r))) (gridTime g (k r)) with hT
  have hT0 : 0 ≤ T := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have ha1 : 1 ≤ 𝔟 ^ aExp := Real.one_le_rpow H.size.h𝔟.le (by norm_num [aExp])
  have hS0 : 0 ≤ 𝔟 ^ aExp * T := by positivity
  have h34 : fixed_Near (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) (1 / 1000) ∧
      fixed_Rt 𝔟 vlo vhi (3 / 4) T (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) := by
    rcases h₁.eq_or_lt with h2 | h2
    · rw [← h2]
      exact ⟨hN0, fixed_mix_mono h58.1 (by linarith), fun v hv => fixed_form_mono (h58.2 v hv)
        (by linarith)⟩
    · have hrj : r < j + 1 := hk.lt_iff_lt.1 (h2.trans_le h₃)
      exact fixed_in_stage H.size H.hK₀ H.env H.hY H.sym H.stp (by have := H.hj; omega)
        (H.tests r (by omega)) (H.lev r (by omega)) hy (fs_joins H hr) h1 i h2 h₂ hN
  have hdm : (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).m = 𝔪 / m.im := fs_m h𝔪0 H.hY rfl
  have hdβ : (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).β =
      m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) := rfl
  have hiN : i ≤ k N := h₃.trans (hk.monotone (Nat.succ_le_of_lt H.hj))
  obtain ⟨q, -, -, hq⟩ := H.env.dyad
  have hK₀ := H.hK₀
  have hΘ1 : 1 ≤ Θ := le_trans (by linarith) ((le_add_of_nonneg_right
    (mul_nonneg (by linarith) (Real.log_nonneg (by linarith [H.size.h2])))).trans H.size.log)
  constructor
  · refine fixed_mixedLines h34.1 le_rfl H.hCP ha1 (H.one i (hk0.trans h₁))
      (T := 3 / 4 * T) (vlo := vlo) (vhi := vhi)
      (by positivity) ?_ ?_ H.env.hv.2 ?_ h34.2.1 fun v hv => ?_
    · rw [hdm, hdβ]
      have h2 := (fixed_level_decay h𝔪0 H.hY (one_pos.trans_le (H.one _ hk0))
        (stb_time_mono g h₁) (H.cap _ _ hk0 h₁)).2
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    · rw [hdβ]; exact H.lo i hiN
    · rw [hdm, hdβ, fixed_kb h𝔪0 H.hY]
      have h3 : Real.sqrt m.im * Real.exp (-gridTime g i / 2) ≤ Θ * 1 := by
        refine mul_le_mul ?_ (Real.exp_le_one_iff.2 ?_) (Real.exp_pos _).le (by linarith)
        · refine Real.sqrt_le_iff.2 ⟨by linarith, H.env.hYΘ.trans ?_⟩
          exact le_self_pow₀ hΘ1 two_ne_zero
        · have := H.t0 i (hk0.trans h₁); linarith
      rw [mul_div_assoc', div_le_one H.env.hv.2]
      linarith
    · exact fixed_form_mono (h34.2.2 v hv) (by linarith)
  · have hdF := stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl (hk (Nat.lt_add_one r))
    rw [← hdF]
    exact fs_ratio hN0.1 h34.1.1 (fs_m h𝔪0 H.hY rfl) rfl h𝔟0 H.env.hv.1 (by norm_num)
      (by norm_num) h34.2

/-- The provisional bundle gives the bounds `fixed_Ln` read along a stage. -/
private theorem fs_ln (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (c : Ctx) {Δ : ℝ}
    (hΔ : Δ ≤ 1 / 2000) (Fam : Set (Site l → ℝ)) (Mo : ℕ) (d₀ : RespData l) (c₀ : ℝ)
    (dF : RespData l) (sF : ℝ) (d : RespData l) (s : ℝ) (hS : fixed_Size K₀ 𝔪 𝔟 Θ)
    (hc : c.𝔪 = 𝔪) (hc' : c.𝔟 = 𝔟) (hK₀ : 10 ^ 4 ≤ K₀) (hC : 0 ≤ t8.C) (hCK : t8.C ≤ K₀)
    (hm : 0 < d.m) (hβ : 0 < d.β)
    (h : ProvBundleF t2 t4 t6 t8 c Δ Fam Mo d₀ c₀ m dF sF d s) :
    fixed_Ln m Θ (max 1 t2.Cpass) t2.CP d := by
  obtain ⟨hord, -, -, hP, -⟩ := h
  rw [ordinary_split] at hord
  obtain ⟨⟨h1, -, -, h4, -, h6, h7, h8, h9⟩, -⟩ := hord
  rw [hc'] at h4 h7 h9
  have hΛ : c.Λ = Real.log 𝔪 := by rw [Ctx.Λ, hc]
  rw [hΛ] at h8
  have h𝔟0 : 0 < 𝔟 := one_pos.trans hS.h𝔟
  have hL0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith [hS.h2])
  have hK₀Θ : K₀ ≤ Θ := (le_add_of_nonneg_right (mul_nonneg (by linarith) hL0)).trans hS.log
  have hΘ1 : 1 ≤ Θ := by linarith
  have hsmall : (Θ ^ 2000)⁻¹ ≤ 1 / 4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by linarith) (le_self_pow₀ hΘ1 (by norm_num)))
  have hn1 := hS.neg (dExp / 10000) (by norm_num [dExp])
  have hn2 := hS.neg (dExp / 12) (by norm_num [dExp])
  refine ⟨fun x => (h1 x).trans hΔ, fun f => (h4 f).trans ?_, fun w hw x =>
    (hP w hw x).trans (le_max_right _ _), ?_, fun f => (h8 f).trans ?_, fun f => (h9 f).trans ?_⟩
  · have := hn1.trans hsmall
    gcongr
  · rw [div_le_iff₀ hm]
    calc d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12)) := h6.trans h7
      _ ≤ d.m * (Θ ^ 2000)⁻¹ := by gcongr
      _ = _ := mul_comm _ _
  · have : t8.C * (1 + Real.log 𝔪) ≤ Θ := by
      refine le_trans ?_ hS.log
      nlinarith
    gcongr
  · have h10 : 0 ≤ fieldNorm 2 d.mass f := by
      refine Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg ?_
        (Real.rpow_nonneg (abs_nonneg _) _)) _
      exact mul_nonneg (div_pos hβ hm).le (sq_nonneg _)
    gcongr

/-- L2-b with the reset of the stage ends: over every frame with the record `UnitFrame.OK`, the
lines of `L2bStmtF` hold and, at every incoming state, the fixed-shift ratios of (14.8) [wa:fixed]
against `A(s)²` at that state are at most `1/2`. -/
theorem fixedShift_reset : FrameGen fun U => ∃ CPb : ℝ, 0 < CPb ∧ ∀ t2 : Tier2, t2.OK →
    CPb ≤ t2.CP → ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
    ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
    UnitTailMF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
      (fun _ _ _ t2 _ _ _ c _ _ dF sF d s => MixedLines d c.𝔟 (c.A s) t2.CP ∧
        FixedRatioLine dF d c.𝔟 (c.A sF ^ 2) 1 c.vlo c.vhi)
      (fun _ _ _ t2 _ _ _ c _ _ dF sF d s => (MixedLines d c.𝔟 (c.A s) t2.CP ∧
        FixedRatioLine dF d c.𝔟 (c.A sF ^ 2) 1 c.vlo c.vhi) ∧
          FixedRatioLine d d c.𝔟 (c.A s ^ 2) (1 / 2) c.vlo c.vhi) := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ _ _ _ hU
  obtain ⟨hBase, hRoot, -, -, hDelta, -⟩ := hU
  refine ⟨4, by norm_num, fun t2 _ hCP Ab hAb t4 _ Mo B₀ DS aρ CF Cc h5 t6 ht6 => ?_⟩
  obtain ⟨hB₀, hDS, haρ, -, -⟩ := h5
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ h8 => ?_⟩⟩
  intro t8
  have hC : 0 < t8.C := lt_of_lt_of_le one_pos h8.2.2.1
  have hϑ : 0 < t8.ϑ := h8.2.2.2.1
  have hL2 : 2 ≤ L₀ := by
    have h1 : 2000 * Real.log 16 ≤ t6.L₀s := ht6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : Real.log 2 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    linarith
  have hC1 : 1 ≤ fixed_C₁ := fixed_runStep.choose_spec.choose_spec.choose_spec.1
  have hA1 : 18 ≤ fixed_A₁ := fixed_runStep.choose_spec.choose_spec.choose_spec.2.1
  have hCW : 0 < fixed_CW := fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.1
  set Cp : ℝ := max 1 t2.Cpass with hCp
  have hCp1 : 1 ≤ Cp := le_max_left _ _
  have hCP0 : 0 ≤ t2.CP := by linarith
  obtain ⟨x₁, hx₁⟩ : ∃ x, x = 10 ^ 6 * (Real.exp (2 * L₀) *
    (Cp * ((1 + t2.CP) * (1 + fixed_CW)))) := ⟨_, rfl⟩
  have hx₁0 : 0 ≤ x₁ := by rw [hx₁]; positivity
  have hx₂ : 0 < 1 / c₀ := by positivity
  have hx₃ : 0 ≤ 6144 * fixed_C₁ ^ 2 := by positivity
  have hx₃' : 2 * fixed_C₁ < 6144 * fixed_C₁ ^ 2 := by nlinarith
  obtain ⟨K₀, hKx, hKC, hKc, hK30, hKC1, hKD, hKt⟩ : ∃ K₀ : ℝ, x₁ ≤ K₀ ∧ 2 * C₀ ≤ K₀ ∧
      1 / c₀ ≤ K₀ ∧ 2 ^ 30 ≤ K₀ ∧ 6144 * fixed_C₁ ^ 2 ≤ K₀ ∧ DS + 4 * B₀ + 10 ≤ K₀ ∧
      t8.C ≤ K₀ := by
    refine ⟨x₁ + 2 * C₀ + 1 / c₀ + 2 ^ 30 + 6144 * fixed_C₁ ^ 2 + (DS + 4 * B₀ + 10) + t8.C,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [show (0 : ℝ) < 2 ^ 30 by norm_num]
  have hK4 : (10 : ℝ) ^ 6 ≤ K₀ := le_trans (by norm_num) hK30
  obtain ⟨𝔪B, hB⟩ := hBase Ab
  obtain ⟨𝔪R, hR⟩ := hRoot Ab
  obtain ⟨𝔪D, hD⟩ := hDelta t8 hϑ hC (1 / 2000) (by norm_num) Ab
  obtain ⟨𝔪₀, h𝔪₀⟩ := Filter.eventually_atTop.1 ((fixed_size Ab K₀ hAb (by linarith)).and
    ((Filter.eventually_ge_atTop 𝔪B).and ((Filter.eventually_ge_atTop 𝔪R).and
      (Filter.eventually_ge_atTop 𝔪D))))
  obtain ⟨Ag, hAg⟩ : ∃ Ag, Ag = 4 * (fixed_A₁ + aρ + 40) + (2 * fixed_A₁ + 12 + DS) := ⟨_, rfl⟩
  refine ⟨Ag, 𝔪₀, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam _ => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hsize, h1, h2, h3⟩ := h𝔪₀ 𝔪 h𝔪
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, -, hl32, hlB, -, hmesh, hdiv⟩ := hB B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h1 hfr
  obtain ⟨hYlo, hYhi, hre⟩ := hR B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h2 hfr
  obtain ⟨-, hΔ⟩ := hD B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h3 hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hS := hsize 𝔟 h𝔟0 h𝔟2 h𝔪𝔟
  set Θ := 𝔟 ^ fixed_θ with hΘ
  have h𝔪2 := hS.h2
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h4 : 𝔪 ≤ 𝔪 ^ 32 := le_self_pow₀ (by linarith) (by norm_num)
    have h5 : (1 : ℝ) ≤ l := by linarith
    nlinarith
  have hL1 : 1 ≤ (l : ℝ) ^ 2 := by linarith
  have hme : ∀ x ≤ Ag, g.mesh ≤ ((l : ℝ) ^ 2) ^ (-x) := fun x hx =>
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hx))
  have hmesh1 := hme (4 * (fixed_A₁ + aρ + 40)) (by linarith)
  have hmesh2 := hme (2 * fixed_A₁ + 12 + DS) (by linarith)
  have henv := fixed_env (Cp := Cp) (CP := t2.CP) hc₀ hC₀ (by linarith) haρ hCp1 hCP0 hS
    (by rw [← hx₁]; exact hKx) hKC hKc hK4 hl32 hYlo hYhi hre hdiv
  refine ⟨fixed_T E 𝔪 𝔟 ρ m g k Θ (fixed_R 𝔪) (fixed_ϖ l),
    fixed_tests P henv hS hY (by linarith) hDS hK30 hKC1 hKD
      hl32 hlB hmesh2, ?_⟩
  intro ℰ hℰ A B hcap hM2 c d₀ c₀' M1 ω j hj hω hT hJn
  obtain ⟨-, hM1⟩ := hω
  have hK₀Θ : K₀ ≤ Θ := (le_add_of_nonneg_right (mul_nonneg (by linarith) hΛ)).trans hS.log
  have hΘ1 : 1 ≤ Θ := by linarith
  have hΘA : 1 ≤ 𝔟 ^ aExp := (one_le_pow₀ hΘ1).trans hS.pos
  have hYΘ := henv.hYΘ
  have hs00 : 0 ≤ s₀ := mul_nonneg (by norm_num [dExp]) (Real.log_nonneg hS.h𝔟.le)
  have ht0 : ∀ i, k 0 ≤ i → s₀ ≤ gridTime g i := fun i hi =>
    hdiv.2.2.1.symm.le.trans (stb_time_mono g hi)
  have hk0 : ∀ r, k 0 ≤ k r := fun r => hdiv.1.monotone (Nat.zero_le r)
  have H : fixed_Hist K₀ L₀ Θ Cp t2.CP c.vlo c.vhi A E 𝔪 𝔟 ρ m g ℰ k N ω j :=
    { size := hS
      hK₀ := by linarith
      env := henv
      hL₀ := hL2
      hY := hY
      hCP := hCP
      sym := hℰ.1.1
      stp := fun i hi => fixed_stp (by linarith) haρ (by linarith [hS.h𝔪])
        (by linarith [hS.h𝔪]) hmesh1 ω hi
      hj := hj
      tests := hT
      joins := fun r hr => by
        obtain ⟨h4, -, h5, h6⟩ := hJn r hr
        exact ⟨h4, h5, 0, _, _, (h6 0 le_rfl (div_nonneg (mul_nonneg
          (ht6.1.trans ht6.2.1).le (by norm_num [kwExp])) (by linarith))).2⟩
      lev := fun r _ => fixed_levels hS (by linarith) hY hYΘ (hs00.trans (ht0 _ (hk0 r)))
        (hcap.2.1 _ (ht0 _ (hk0 r))).1 (hcap.1 s₀ _ le_rfl (ht0 _ (hk0 r))).1 hM2
      cap := fun i i' h4 h5 => (hcap.1 _ _ (ht0 i h4) (stb_time_mono g h5)).2.1
      one := fun i h4 => hΘA.trans (hcap.2.1 _ (ht0 i h4)).1
      t0 := fun i h4 => hs00.trans (ht0 i h4)
      lo := fun i h4 => by
        have h5 : gridTime g i ≤ 60 * Real.log 𝔪 := (stb_time_mono g h4).trans_eq hdiv.2.2.2.1
        have h6 : remVar (1 / 𝔪) (60 * Real.log 𝔪) ≤ remVar (1 / 𝔪) (gridTime g i) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h5)) (one_div_pos.2 h𝔪0).le
        change m.im ^ 2 * remVar (1 / 𝔪) (60 * Real.log 𝔪) / 2 ≤ _
        gcongr
      start := by rw [hdiv.2.2.1]; exact hM1 }
  have hln : ∀ (H0 : Matrix (Site l) (Site l) ℂ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ)
      (dF : RespData l) (sF s : ℝ), ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
        dF sF (baseData H0 E (1 / 𝔪) m.im p ν) s →
      fixed_Ln m Θ Cp t2.CP (baseData H0 E (1 / 𝔪) m.im p ν) := fun H0 p ν dF sF s h =>
    fs_ln t2 t4 t6 t8 c hΔ _ Mo d₀ c₀' dF sF _ s hS rfl rfl (by linarith) hC.le (by linarith)
      (one_div_pos.2 (mul_pos (one_div_pos.2 h𝔪0) hY))
      (mul_pos (pow_pos hY 2) (mul_pos (one_div_pos.2 h𝔪0) (Real.exp_pos _))) h
  have hlnD : ∀ i, k 0 ≤ i → ∀ dF sF,
      ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m dF sF
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i) →
      fixed_Ln m Θ Cp t2.CP (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) := fun i hi dF sF h => by
    unfold stageDataE at h ⊢
    rw [ite_eq_right (not_lt.2 hi)] at h ⊢
    exact hln _ _ _ dF sF _ h
  have hlnP : ∀ r dF sF, ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
      dF sF (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (gridTime g (k r)) →
      fixed_Ln m Θ Cp t2.CP (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) := fun r dF sF h =>
    hln _ _ _ dF sF _ h
  have hlast : ∀ r i, k r ≤ i → i < k (r + 1) → lastJoin k i = r := fun r i h4 h5 => by
    unfold lastJoin
    rw [Nat.findGreatest_eq_iff]
    refine ⟨(hdiv.1.le_apply).trans h4, fun _ => h4, fun j' hj' _ h => ?_⟩
    exact absurd (h5.trans_le ((hdiv.1.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)
  refine ⟨fun i hi0 hij hprov hpre => ?_, fun j' hj'1 hj'j hprov hpre => ?_⟩
  · obtain ⟨r, h4, h5⟩ := passDiagCompare_stageIdx k hdiv.1 hi0
    have hr : r ≤ j + 1 := hdiv.1.le_iff_le.1 (h4.trans hij)
    have h6 := fs_lines H hr
      ⟨fun i' h6 h7 => hlnD i' h6 _ _ (hprov i' h6 (h7.trans_le h4)),
        fun r' h6 => hlnP r' _ _ (hpre r' ((hdiv.1 h6).le.trans h4))⟩
      (hlnP r _ _ (hpre r h4)) h4 h5.le hij
      fun i' h6 h7 => hlnD i' ((hk0 r).trans h6) _ _ (hprov i' ((hk0 r).trans h6) h7)
    rw [stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hdiv.1 ω r i h4 h5] at h6
    dsimp only
    rw [hlast r i h4 h5]
    exact h6
  · obtain ⟨r, rfl⟩ : ∃ r, j' = r + 1 := ⟨j' - 1, by omega⟩
    have h4 : k r < k (r + 1) := hdiv.1 (Nat.lt_succ_self r)
    have hB1 : fixed_Bun Θ Cp t2.CP E 𝔪 𝔟 ρ m g ℰ k ω (r + 1) :=
      ⟨fun i' h6 h7 => hlnD i' h6 _ _ (hprov i' h6 h7), fun r' h6 => hlnP r' _ _ (hpre r' h6)⟩
    have h6 := fs_lines H (r := r) (i := k (r + 1)) (by omega)
      ⟨fun i' h6 h7 => hB1.1 i' h6 (h7.trans h4), fun r' h6 => hB1.2 r' (by omega)⟩
      (hB1.2 r (Nat.lt_succ_self r)) h4.le le_rfl (hdiv.1.monotone hj'j)
      fun i' h6 h7 => hB1.1 i' ((hk0 r).trans h6) h7
    rw [stageRunDataE_eq_pre] at h6
    dsimp only
    rw [hlast r (k (r + 1) - 1) (by omega) (by omega)]
    exact ⟨h6, fixed_incoming H (Nat.succ_pos r) hj'j hB1⟩

/-- Proposition 8 [wa:prop], §14.3: over every frame with the record `UnitFrame.OK`, the mixed
bounds and the fixed-shift ratios hold along a stage. -/
theorem fixedShift_holds : FrameGen L2bStmtF := by
  intro U c₀ C₀ cf Cf cg h1 h2 h3 h4 h5 hU
  obtain ⟨CPb, hCPb, h⟩ := fixedShift_reset U c₀ C₀ cf Cf cg h1 h2 h3 h4 h5 hU
  refine ⟨CPb, hCPb, fun t2 ht2 hCP Ab hAb t4 ht4 Mo B₀ DS aρ CF Cc hs t6 ht6 => ?_⟩
  obtain ⟨js, h⟩ := h t2 ht2 hCP Ab hAb t4 ht4 Mo B₀ DS aρ CF Cc hs t6 ht6
  refine ⟨js, fun L₀ hL Cs jmax hCs hj => ?_⟩
  obtain ⟨C₀', ϑ₀, h1, h2, h⟩ := h L₀ hL Cs jmax hCs hj
  refine ⟨C₀', ϑ₀, h1, h2, fun C ϑ hok => ?_⟩
  obtain ⟨Ag, 𝔪₀, h⟩ := h C ϑ hok
  refine ⟨Ag, 𝔪₀, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam => ?_⟩
  obtain ⟨T, hT, h⟩ := h 𝔪 𝔟 h𝔪 l E m n Ωs P g N k hfr Fam hFam
  refine ⟨T, hT, fun ℰ hℰ A B hAB hM ω j hj hω hTω hJ => ?_⟩
  obtain ⟨hN, hJ'⟩ := h ℰ hℰ A B hAB hM ω j hj hω hTω hJ
  exact ⟨hN, fun j' h1 h2 h3 h4 => (hJ' j' h1 h2 h3 h4).1⟩

end Anderson2D.Stage
