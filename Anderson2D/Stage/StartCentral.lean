module

public import Anderson2D.Stage.AsmTail
public import Anderson2D.Stage.CentralFrame
public import Anderson2D.Stage.RowClean
public import Anderson2D.Stage.FixedShiftState
public import Anderson2D.PathWarm.StartPot

/-!
# The ordinary bounds before the first join

(14.2) [wa:ordinary] and the two margins of the fixed shifts at the state before the first join of
Proposition 8 [wa:prop], from the start event of §13 [cl:sec].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Large scales -/

/-- `𝔟` is large when `𝔪` is, since `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem start_large {Ab : ℝ} (hAb : 1 ≤ Ab) (M : ℝ) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ,
    𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → M ≤ 𝔟 := by
  refine ⟨(max 1 M) ^ Ab, fun 𝔪 𝔟 h𝔪 h𝔟 hb => ?_⟩
  have h1 : (0 : ℝ) ≤ max 1 M := zero_le_one.trans (le_max_left _ _)
  have h2 := (Real.rpow_le_rpow_iff h1 h𝔟.le (by linarith : 0 < Ab)).1 (h𝔪.trans hb)
  exact (le_max_right _ _).trans h2

/-- A negative power of `𝔟` absorbs a constant for all large `𝔪`. -/
private theorem start_small {Ab : ℝ} (hAb : 1 ≤ Ab) (K : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → K * 𝔟 ^ (-e) ≤ 1 := by
  obtain ⟨𝔪₀, h⟩ := start_large hAb ((max 1 K) ^ (1 / e))
  refine ⟨𝔪₀, fun 𝔪 𝔟 h𝔪 h𝔟 hb => ?_⟩
  have h1 : (0 : ℝ) < max 1 K := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h1.le _) (h 𝔪 𝔟 h𝔪 h𝔟 hb) he.le
  rw [← Real.rpow_mul h1.le, one_div_mul_cancel he.ne', Real.rpow_one] at h2
  rw [Real.rpow_neg h𝔟.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔟 _)]
  exact (le_max_right _ _).trans h2

/-- The sizes at the central frame for all large `𝔪`: `Y ≥ 1`, `C_sY^{−.15} ≤ 1/50`,
`𝔪^{1/2} ≤ K ≤ 𝔪`, and the first join at the time `s₀`. -/
private theorem start_sizes (aE cg Cg : ℝ) (haE : 0 < aE) {Ab : ℝ} (hAb : 1 ≤ Ab) (Cs : ℝ) :
    ∃ 𝔪₀ : ℝ, ∀ (B₀ L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), 𝔪₀ ≤ 𝔪 →
      (centralFrame aE cg Cg).frame Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
      2 ≤ 𝔪 ∧ 1 < 𝔟 ∧ 𝔟 ≤ 𝔪 ^ (2 : ℝ) ∧ 1 ≤ m.im ∧ Cs * m.im ^ (-(0.15 : ℝ)) ≤ 1 / 50 ∧
        𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 / m.im ∧ 𝔪 / m.im ≤ 𝔪 ∧ k 0 ≤ n ∧
        gridTime g (k 0) = dExp * Real.log 𝔟 := by
  have hYt : Filter.Tendsto (fun Y : ℝ => Cs * Y ^ (-(0.15 : ℝ))) Filter.atTop (nhds (Cs * 0)) :=
    (tendsto_rpow_neg_atTop (by norm_num)).const_mul Cs
  rw [mul_zero] at hYt
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.1
    (hYt.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 50)))
  obtain ⟨𝔪₁, h𝔪₁, h1⟩ := typicalImproveSteps_largeY aE haE Y₀
  obtain ⟨𝔪₂, -, h2⟩ := stb_log_large (K0 := 0) (K1 := 1) (K2 := 1) (e := 1 / 2) le_rfl
    zero_le_one one_pos (by norm_num)
  obtain ⟨𝔪₃, h3⟩ := start_large hAb 2
  refine ⟨max 𝔪₁ (max 𝔪₂ 𝔪₃), fun B₀ L₀ Ag 𝔪 𝔟 l _ E m n g N k h𝔪 hf => ?_⟩
  simp only [max_le_iff] at h𝔪
  obtain ⟨m1, m2, m3⟩ := h𝔪
  obtain ⟨h𝔟, h𝔟2, h𝔪𝔟, -, hl32, -, hE, hm, -, -, hk⟩ := hf
  have h𝔪2 : 2 ≤ 𝔪 := h𝔪₁.trans m1
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hb2 := h3 𝔪 𝔟 m3 h𝔟 h𝔪𝔟
  obtain ⟨a1, a2, a3, -, -⟩ := h1 𝔪 m1 l ((pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32) E hE
    m hm
  have hY0 : 0 < m.im := by linarith
  have hlog := h2 𝔪 m2
  rw [zero_add, one_mul, div_one] at hlog
  refine ⟨h𝔪2, by linarith, ?_, a2, hY₀ _ a1, ?_, div_le_self h𝔪0.le a2,
    (hk.1.monotone (Nat.zero_le N)).trans hk.2.1, hk.2.2.1⟩
  · rw [Real.rpow_two]; nlinarith
  · rw [le_div_iff₀ hY0]
    calc 𝔪 ^ (1 / 2 : ℝ) * m.im ≤ 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (1 / 2 : ℝ) := by
          gcongr
          linarith
      _ = 𝔪 := by rw [← Real.rpow_add h𝔪0]; norm_num

/-! ### The allowances at `s₀` -/

/-- `√K𝔟^{−d/500} ≤ A(s₀)²` for (14.1) [wa:caps]. -/
private theorem start_capA {K 𝔟 s₀ : ℝ} (hK : 0 < K) (h𝔟 : 0 < 𝔟) :
    Real.sqrt K * 𝔟 ^ (-(dExp / 500)) ≤ capA K 𝔟 s₀ s₀ ^ 2 := by
  have e : Real.sqrt K * 𝔟 ^ (-(dExp / 500)) =
      (K ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000))) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hK.le,
      ← Real.rpow_mul h𝔟.le, Real.sqrt_eq_rpow]
    congr 2 <;> push_cast <;> ring
  rw [e]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  unfold capA
  rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
  exact le_add_of_nonneg_right (Real.rpow_nonneg h𝔟.le _)

/-- `K𝔟^{−d/10} ≤ B(s₀)` for (14.1) [wa:caps]. -/
private theorem start_capB {Bs K 𝔟 s₀ : ℝ} (hBs : 0 ≤ Bs) (hK : 0 < K) (h𝔟 : 0 < 𝔟) :
    K * 𝔟 ^ (-(dExp / 10)) ≤ capB Bs K 𝔟 s₀ s₀ := by
  have h1 : 0 ≤ capA K 𝔟 s₀ s₀ ^ 4 := by unfold capA; positivity
  have h2 : 0 ≤ 𝔟 ^ (-bjExp) * capA K 𝔟 s₀ s₀ ^ 4 := mul_nonneg (Real.rpow_nonneg h𝔟.le _) h1
  unfold capB
  rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
  linarith

/-- `ε(s₀) ≤ 𝔟^{−d/10}` from the two ranges of (13.4) [cl:envelope]. -/
private theorem start_eps {ε K Y 𝔟 𝔪 Ca Bc : ℝ} (hK : 0 < K) (hY : 1 ≤ Y) (h𝔟 : 1 < 𝔟)
    (h𝔪 : 2 ≤ 𝔪) (h𝔟𝔪 : 𝔟 ≤ 𝔪 ^ (2 : ℝ)) (hKm : 𝔪 ^ (1 / 2 : ℝ) ≤ K)
    (h1 : dExp * Real.log 𝔟 ≤ 3 * Real.log Y → ε ≤ Ca * Real.exp (-(dExp * Real.log 𝔟)) / Y ^ 2)
    (h2 : 3 * Real.log Y ≤ dExp * Real.log 𝔟 →
      ε ≤ envPlus Bc K Y (3 * Real.log Y) (dExp * Real.log 𝔟))
    (hCa0 : 0 < Ca) (hCa : Ca * 𝔟 ^ (-(9 * dExp / 10)) ≤ 1) (hBc : (2 * Bc) ^ 4 ≤ 𝔪)
    (hBc0 : 0 < Bc) (h8 : 8 * 𝔟 ^ (-(3 * dExp / 20)) ≤ 1) : ε ≤ 𝔟 ^ (-(dExp / 10)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < Y := by linarith
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hu : 0 < 𝔟 ^ (-(dExp / 10)) := Real.rpow_pos_of_pos h𝔟0 _
  have he : ∀ c : ℝ, Real.exp (-(c * Real.log 𝔟)) = 𝔟 ^ (-c) := fun c => by
    rw [Real.rpow_def_of_pos h𝔟0]; ring_nf
  rcases le_total (dExp * Real.log 𝔟) (3 * Real.log Y) with hc | hc
  · refine (h1 hc).trans ((div_le_self (by positivity) (one_le_pow₀ hY)).trans ?_)
    have e : (𝔟 : ℝ) ^ (-dExp) = 𝔟 ^ (-(9 * dExp / 10)) * 𝔟 ^ (-(dExp / 10)) := by
      rw [← Real.rpow_add h𝔟0]; ring_nf
    rw [he, e, ← mul_assoc]
    exact mul_le_of_le_one_left hu.le hCa
  · refine (h2 hc).trans ?_
    have t1 : Bc / K ≤ 1 / 2 * 𝔟 ^ (-(dExp / 10)) := by
      have q1 : 2 * Bc ≤ 𝔪 ^ (1 / 4 : ℝ) := by
        have q := Real.rpow_le_rpow (by positivity) hBc (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at q
      have q2 : 𝔪 ^ (-(1 / 4 : ℝ)) ≤ 𝔟 ^ (-(dExp / 10)) := by
        have q := Real.rpow_le_rpow_of_nonpos h𝔟0 h𝔟𝔪 (show -(dExp / 10) ≤ 0 by norm_num [dExp])
        rw [← Real.rpow_mul h𝔪0.le] at q
        exact (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num [dExp])).trans q
      have q3 : 𝔪 ^ (1 / 4 : ℝ) = 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add h𝔪0]; norm_num
      have q4 : 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (-(1 / 4 : ℝ)) ≤ K * 𝔟 ^ (-(dExp / 10)) :=
        mul_le_mul hKm q2 (Real.rpow_nonneg h𝔪0.le _) hK.le
      rw [div_le_iff₀ hK]
      linarith
    have t2 : 4 * Y ^ (-4 : ℝ) * Real.exp (-(dExp * Real.log 𝔟 - 3 * Real.log Y) / 4) ≤
        1 / 2 * 𝔟 ^ (-(dExp / 10)) := by
      have e1 : Y ^ (-4 : ℝ) * Real.exp (-(dExp * Real.log 𝔟 - 3 * Real.log Y) / 4) =
          Real.exp (-(13 / 4 * Real.log Y)) * 𝔟 ^ (-(dExp / 4)) := by
        rw [Real.rpow_def_of_pos hY0, ← he, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have e2 : (𝔟 : ℝ) ^ (-(dExp / 4)) = 𝔟 ^ (-(3 * dExp / 20)) * 𝔟 ^ (-(dExp / 10)) := by
        rw [← Real.rpow_add h𝔟0]; ring_nf
      have e3 : Real.exp (-(13 / 4 * Real.log Y)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have e4 := mul_le_mul_of_nonneg_right h8 hu.le
      have e5 := mul_le_of_le_one_left (Real.rpow_nonneg h𝔟0.le (-(dExp / 4))) e3
      rw [mul_assoc, e1]
      rw [e2] at e5 ⊢
      linarith
    unfold envPlus
    linarith

/-! ### The state before the first join -/

/-- A mixed bound at a larger constant, for nonnegative masses. -/
private theorem start_mix_mono {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x)
    {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hst : s ≤ t) (h : MixLe c M s) : MixLe c M t :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right hst
    (Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (Real.rpow_nonneg (hc x) _) (Real.rpow_nonneg (norm_nonneg _) _)) _))

/-- The clauses of the start event at the node `k₀`, read at the state before the first join:
a positive solution with `K = 𝔪/Y`, (13.3) [cl:comparison], the two ranges of
(13.4) [cl:envelope], (13.5) [cl:smooth] and (13.6) [cl:passive]. -/
private theorem start_clauses {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 cg ρ Ca Cs Bc : ℝ} {jmax : ℕ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    (hkn : k 0 ≤ n) (hks : gridTime g (k 0) = dExp * Real.log 𝔟)
    (hω : ω ∈ startEvent' (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg ρ Ca Cs Bc jmax m g (k 0))
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) :
    let d := stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0
    let L := refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m) (dExp * Real.log 𝔟)
    RootState d ∧ d.m = 𝔪 / m.im ∧
      (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Cs * m.im ^ (-(0.15 : ℝ))) ∧
      LoewnerLe ((1 - Cs * m.im ^ (-(0.15 : ℝ))) • L) d.Lap ∧
      LoewnerLe d.Lap ((1 + Cs * m.im ^ (-(0.15 : ℝ))) • L) ∧
      (dExp * Real.log 𝔟 ≤ 3 * Real.log m.im →
        d.J 0 / d.m ≤ Ca * Real.exp (-(dExp * Real.log 𝔟)) / m.im ^ 2) ∧
      (3 * Real.log m.im ≤ dExp * Real.log 𝔟 →
        d.J 0 / d.m ≤ envPlus Bc d.m m.im (3 * Real.log m.im) (dExp * Real.log 𝔟)) ∧
      SmoothSplit d Ca (𝔟 ^ (-(dExp / 4000))) ∧ PassiveBound d Ca := by
  intro d L
  have hmin : min (k 0) n = k 0 := min_eq_left hkn
  obtain ⟨hroot, hν, hL1, hL2⟩ := rowNode_start (𝔟 := 𝔟) (ρ := ρ) g ℰ k ω hkn hω.1
  have hRS : RootState (stagePreE E 𝔪 𝔟 ρ m g
      (fun (_ : ℕ) (_ : GridSpace (Site l) n Ωs) => (0 : Matrix (Site l) (Site l) ℝ)) k ω 0) :=
    rowBarrier_preRS (fun _ _ => isSymm_zero) hk h𝔪 hY h𝔟 0 hroot
  obtain ⟨⟨⟨hnode, -, -⟩, hsm, -, hpass⟩, -⟩ := hω.1
  obtain ⟨-, -, -, -, -, -, hJ1, hJ2⟩ := hnode _ le_rfl
  have hs0 : 0 < dExp * Real.log 𝔟 := mul_pos (by norm_num [dExp]) (Real.log_pos h𝔟)
  have hsm := hsm _ le_rfl (by
    rw [trunc_time g (k 0) _ le_rfl, hmin, hks]
    change dExp * Real.log 𝔟 / 2 ≤ _
    linarith)
  simp only at hJ1 hJ2 hsm hpass
  rw [trunc_X g (k 0) (1 / 𝔪) ω _ le_rfl, trunc_time g (k 0) _ le_rfl,
    trunc_root E (1 / 𝔪) ρ m g (k 0) ω _ le_rfl, hmin] at hJ1 hJ2 hsm hpass
  rw [hks] at hL1 hL2
  have hd : d = _ := stagePreE_zero E 𝔪 𝔟 ρ m g ℰ k ω
  rw [stagePreE_zero, ← hd] at hRS
  rw [← hd] at hJ1 hJ2 hsm hpass
  rw [hks] at hJ1 hJ2
  refine ⟨hRS, ?_, hν, hL1, hL2, fun h => (hJ1 h).1, fun h => (hJ2 h).1, hsm, hpass⟩
  rw [hd]
  change 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im
  field_simp

/-- `J₀ ≥ 0` for positive masses. -/
private theorem start_J_nonneg {d : RespData l} (hc : ∀ x, 0 < d.mass x) :
    0 ≤ d.J 0 := by
  unfold RespData.J
  refine Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ => ?_
  have h1 : 0 ≤ d.rho x z ^ (2 * 0) := by rw [mul_zero, pow_zero]; exact zero_le_one
  exact mul_nonneg (mul_nonneg (hc z).le h1) (sq_nonneg _)

/-- The active mixed bound of (14.7) [wa:scalar] against `A(s₀)²` when `ε ≤ 𝔟^{−d/10}`. -/
private theorem startCentral_active {Cw K 𝔟 ε κ s₀ : ℝ} (hCw : 0 ≤ Cw) (hK : 0 < K) (h𝔟 : 0 < 𝔟)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 𝔟 ^ (-(dExp / 10)))
    (h : κ * Cw * 𝔟 ^ (-(dExp / 60 - dExp / 500)) ≤ 1) (hκ : 0 ≤ κ) :
    κ * (Cw * Real.sqrt K * ε ^ (1 / 6 : ℝ)) ≤ capA K 𝔟 s₀ s₀ ^ 2 := by
  have h1 : ε ^ (1 / 6 : ℝ) ≤ 𝔟 ^ (-(dExp / 60 - dExp / 500)) * 𝔟 ^ (-(dExp / 500)) := by
    refine (Real.rpow_le_rpow hε0 hε (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul h𝔟.le, ← Real.rpow_add h𝔟]
    congr 1
    ring
  have h2 : 0 ≤ Real.sqrt K * 𝔟 ^ (-(dExp / 500)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h𝔟.le _)
  have h3 : 0 ≤ κ * Cw * Real.sqrt K := by positivity
  calc κ * (Cw * Real.sqrt K * ε ^ (1 / 6 : ℝ)) = κ * Cw * Real.sqrt K * ε ^ (1 / 6 : ℝ) := by ring
    _ ≤ κ * Cw * Real.sqrt K * (𝔟 ^ (-(dExp / 60 - dExp / 500)) * 𝔟 ^ (-(dExp / 500))) :=
        mul_le_mul_of_nonneg_left h1 h3
    _ = κ * Cw * 𝔟 ^ (-(dExp / 60 - dExp / 500)) * (Real.sqrt K * 𝔟 ^ (-(dExp / 500))) := by ring
    _ ≤ Real.sqrt K * 𝔟 ^ (-(dExp / 500)) := mul_le_of_le_one_left h2 h
    _ ≤ _ := start_capA hK h𝔟

/-- (14.2) [wa:ordinary] before the first join at the central frame, for `C_P` above a constant of
the start constant `C_a`. -/
theorem start_ordinary (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) (Ca : ℝ)
    (hCa : 0 < Ca) : ∃ CPs : ℝ, 0 < CPs ∧
    ∀ (Ab B₀ DS aρ CF Cc : ℝ) (t2 : Tier2) (t6 : Tier6), 1 ≤ Ab → Step5 B₀ DS aρ CF Cc → t2.OK →
      t6.OK → t2.Ca = Ca → CPs ≤ t2.CP →
      StartAt (centralFrame aE cg Cg) centralCaps Ab B₀ DS aρ CF t2 t6 (ordLine t2.CP) := by
  refine ⟨Ca, hCa, fun Ab B₀ DS aρ CF Cc t2 t6 hAb h5 h2 _ hCat hCP => ?_⟩
  obtain ⟨-, hBc, hBs, -, -⟩ := h2
  subst hCat
  obtain ⟨hB₀, -, haρ, -, -⟩ := h5
  obtain ⟨Cb, hCb, hbas⟩ := ord_basic
  obtain ⟨Cw, hCw, hsc⟩ := wa_scalar
  obtain ⟨jstar, hrow⟩ := rowClean_pre aE cg Cg haE hcg hCg B₀ Ab aρ hB₀ hAb haρ
  obtain ⟨m₁, h1⟩ := caps_capHyp t2.Bs Ab hBs hAb
  obtain ⟨m₂, h2⟩ := start_small hAb t2.Ca (e := 9 * dExp / 10) (by norm_num [dExp])
  obtain ⟨m₃, h3⟩ := start_small hAb 8 (e := 3 * dExp / 20) (by norm_num [dExp])
  obtain ⟨m₄, h4⟩ := start_small hAb (1 * Cw) (e := dExp / 60 - dExp / 500) (by norm_num [dExp])
  obtain ⟨m₅, h5⟩ := start_small hAb 4 (e := dExp / 10000) (by norm_num [dExp])
  refine ⟨jstar, fun L₀ _ Cs jmax hCs hj => ⟨max Cs (Cb * (B₀ + 1)), dExp / 150,
    lt_max_of_lt_left hCs, by norm_num [dExp], fun C ϑ hok => ?_⟩⟩
  obtain ⟨-, -, hC, hϑ0, hϑ⟩ := hok
  simp only at hC hϑ0 hϑ
  obtain ⟨Ag, m₆, h6⟩ := hrow t2.Ca Cs t2.Bc hCa hCs hBc jmax hj
  obtain ⟨m₇, h7⟩ := start_sizes aE cg Cg haE hAb Cs
  refine ⟨Ag, max (max (max m₁ m₂) (max m₃ m₄)) (max (max m₅ m₆) (max m₇ ((2 * t2.Bc) ^ 4))), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _ t8 A B c ω hω ℰ
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨m1, m2⟩, m3, m4⟩, ⟨m5, m6⟩, m7, m8⟩ := h𝔪
  obtain ⟨h𝔪2, h𝔟1, h𝔟𝔪, hY1, hΔ50, hKlo, hKhi, hkn, hks⟩ :=
    h7 B₀ L₀ Ag 𝔪 𝔟 l E m n g N k m7 hf
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, -, hl32, hlB, hE, hm, hgap, hmesh, hk⟩ := hf
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := by linarith
  have hK0 : 0 < 𝔪 / m.im := div_pos h𝔪0 hY0
  have hcap := h1 𝔪 𝔟 (𝔪 / m.im) m1 h𝔟0 h𝔟2 h𝔪𝔟 hKlo hKhi
  have hQd := h6 𝔪 𝔟 m6 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB E hE m hm hgap n Ωs g hmesh k hkn hks ℰ ω hω.1 1
    le_rfl
  obtain ⟨hRS, hdm, hν, hL1, hL2, hJ1, hJ2, hsm, hpass⟩ :=
    start_clauses hk.1 h𝔪0 hY0 h𝔟1 hkn hks hω.1 ℰ
  rw [hks]
  set d := stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0 with hd
  set s₀ := dExp * Real.log 𝔟 with hs₀
  set K := 𝔪 / m.im with hK
  change Ordinary d (clData E (1 / 𝔪) m.im (0, 0) (fun _ : Site l => m)) _ _ m 𝔟 (Real.log 𝔪)
    (capA K 𝔟 s₀ s₀) (capB t2.Bs K 𝔟 s₀ s₀) t2.CP C
    (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ))
  -- the errors
  have hYp : 0 < m.im ^ (-(0.15 : ℝ)) := Real.rpow_pos_of_pos hY0 _
  obtain ⟨Δ₀, hΔ₀⟩ : ∃ Δ₀ : ℝ, Δ₀ = Cs * m.im ^ (-(0.15 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) := ⟨_, rfl⟩
  rw [← hΔ]
  rw [← hΔ₀] at hν hL1 hL2 hΔ50
  have hΔ₀0 : 0 < Δ₀ := by rw [hΔ₀]; positivity
  have hbϑ : 0 < 𝔟 ^ (-ϑ) := Real.rpow_pos_of_pos h𝔟0 _
  have hC0 : 0 < C := hCs.trans_le ((le_max_left _ _).trans hC)
  have hΔΔ : Δ₀ ≤ Δ := by
    have := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC) hYp.le
    linarith
  -- positivity at the state
  have hmpos : 0 < d.m := hRS.2.1
  have hy : ∀ x, 0 < d.y x := fixed_y_pos hRS
  have hmass : ∀ x, 0 < d.mass x := fun x =>
    mul_pos (div_pos hRS.1 hmpos) (pow_pos (hy x) 2)
  have hop : ∀ M : Matrix (Site l) (Site l) ℂ, 0 ≤ opNorm M := fun _ =>
    Real.sInf_nonneg fun _ h => h.1
  have hyΔ : ∀ x, |d.y x - 1| ≤ Δ₀ := fun x => by
    have h1 : (d.ν x - m / (m.im : ℂ)).im = d.y x - 1 := by
      rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY0.ne']
      rfl
    rw [← h1]
    exact (Complex.abs_im_le_norm _).trans (hν x)
  -- the analytic gap
  obtain ⟨T, R, e, hPTR, -, hTsym, -, hTsup, hRb, he, hsum⟩ := hsm
  have h𝔟q : 𝔟 ^ (-(dExp / 4000)) ≤ 𝔟 ^ (-(dExp / 10000)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp])
  have hQle : opNorm (analyticQ d.G d.β) ≤ 𝔟 ^ (-(dExp / 10000)) := by linarith
  have hele : e ≤ 𝔟 ^ (-(dExp / 10000)) := by
    have := hop (analyticQ d.G d.β)
    linarith
  have hQmono : ∀ t : ℝ, opNorm (analyticQ d.G d.β) ≤ t → OpNormLe (analyticQ d.G d.β) t :=
    fun t ht v => (opNormLe_opNorm (analyticQ d.G d.β) v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hop _) ht 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hQ4 : OpNormLe (analyticQ d.G d.β) (1 / 4) := hQmono _ (by
    have := h5 𝔪 𝔟 m5 h𝔟0 h𝔪𝔟
    linarith)
  -- the comparison with the reference Laplacian
  set L := refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap
    ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m) s₀ with hL
  have hR0 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (L *ᵥ f) := fun f => by
    have h1 := hL1 f
    have h2 := hL2 f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2
    by_contra h4
    push Not at h4
    nlinarith [mul_neg_of_pos_of_neg hΔ₀0 h4]
  have hL1' : LoewnerLe ((1 - Δ) • L) d.Lap := fun f => by
    refine le_trans ?_ (hL1 f)
    rw [smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (hR0 f)
  have hL2' : LoewnerLe d.Lap ((1 + Δ) • L) := fun f => by
    refine (hL2 f).trans ?_
    rw [smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (hR0 f)
  -- the scalar moment
  rw [hdm] at hJ1 hJ2
  have hε := start_eps hK0 hY1 h𝔟1 h𝔪2 h𝔟𝔪 hKlo hJ1 hJ2 hCa (h2 𝔪 𝔟 m2 h𝔟0 h𝔪𝔟) m8 hBc
    (h3 𝔪 𝔟 m3 h𝔟0 h𝔪𝔟)
  have hJB : d.J 0 ≤ capB t2.Bs K 𝔟 s₀ s₀ := by
    refine le_trans ?_ (start_capB hBs.le hK0 h𝔟0)
    rwa [div_le_iff₀ hK0, mul_comm] at hε
  have hVc : OpNormLe d.Vc (C * (1 + Real.log 𝔪) * Real.sqrt (d.J 0 / d.m)) := by
    have h1 := (hbas l d hRS hQ4 Δ₀ (by linarith) fun x => by
      have := abs_le.1 (hyΔ x)
      exact ⟨by linarith, by linarith⟩).2
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have h2 : 0 ≤ Real.log l := Real.log_nonneg hl1
    have h𝔪l : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
    have hlogl : Real.log l ≤ (B₀ + 1) * Real.log 𝔪 := by
      rw [← Real.log_rpow h𝔪0]
      exact Real.log_le_log (by linarith) hlB
    have h3 : Cb * (1 + Real.log l) ≤ C * (1 + Real.log 𝔪) := by
      have h4 : Cb * (1 + Real.log l) ≤ Cb * ((B₀ + 1) * (1 + Real.log 𝔪)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCb.le
      have h5 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC)
        (by linarith : 0 ≤ 1 + Real.log 𝔪)
      linarith
    have h5 : 0 ≤ Cb * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m) :=
      mul_nonneg (mul_nonneg hCb.le (by linarith)) (Real.sqrt_nonneg _)
    exact fun v => (h1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h5
      (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)) 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- the mixed norms
  have hA := start_capA (s₀ := s₀) hK0 h𝔟0
  have hmixC₀ := (hsc l d hRS).2
  rw [hdm] at hmixC₀
  have hmixC : MixLe d.mass d.C (capA K 𝔟 s₀ s₀ ^ 2) :=
    start_mix_mono (fun x => (hmass x).le) (by
      have q := startCentral_active (s₀ := s₀) hCw.le hK0 h𝔟0
        (div_nonneg (start_J_nonneg hmass) hK0.le) hε (h4 𝔪 𝔟 m4 h𝔟0 h𝔪𝔟) zero_le_one
      rwa [one_mul] at q) hmixC₀
  have hmixN : ∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w)
      (t2.CP * 𝔟 ^ aExp * capA K 𝔟 s₀ s₀ ^ 2) := fun w hw => by
    refine start_mix_mono (fun x => (hmass x).le) ?_ (hpass w hw 0).2.1
    rw [hdm]
    have q1 : Real.sqrt (K / w) ≤ Real.sqrt K := Real.sqrt_le_sqrt (div_le_self hK0.le hw)
    have q2 : 1 ≤ 𝔟 ^ aExp * 𝔟 ^ (-(dExp / 500)) := by
      rw [← Real.rpow_add h𝔟0]
      exact Real.one_le_rpow h𝔟1.le (by norm_num [aExp, dExp])
    have q3 : Real.sqrt K ≤ 𝔟 ^ aExp * capA K 𝔟 s₀ s₀ ^ 2 := by
      have q4 := mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg h𝔟0.le aExp)
      have q5 := mul_le_mul_of_nonneg_left q2 (Real.sqrt_nonneg K)
      linarith
    calc t2.Ca * Real.sqrt (K / w) ≤ t2.CP * (𝔟 ^ aExp * capA K 𝔟 s₀ s₀ ^ 2) :=
          mul_le_mul hCP (q1.trans q3) (Real.sqrt_nonneg _) (hCa.le.trans hCP)
      _ = _ := by ring
  -- the smoothing line
  have hPline : ∀ f : Site l → ℝ, fieldNorm 2 d.mass (pKer d *ᵥ f) ≤
      t2.CP * fieldNorm 1 d.mass f + 𝔟 ^ (-(dExp / 10000)) * fieldNorm 2 d.mass f := fun f => by
    have h := smooth_line_of_split (M := pKer d) hmass hCa.le he
      (fun a b => by simp only [pKer, of_apply]; exact hPTR a b) hTsym hTsup hRb f
    have h0 : ∀ p : ℝ, 0 ≤ fieldNorm p d.mass f := fun p => Real.rpow_nonneg (Finset.sum_nonneg
      fun x _ => mul_nonneg (hmass x).le (Real.rpow_nonneg (abs_nonneg _) _)) _
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hCP (h0 1))
      (mul_le_mul_of_nonneg_right hele (h0 2)))
  refine ⟨fun x => (hν x).trans hΔΔ, hL1', hL2', hQmono _ hQle, fun x => ?_, hJB, ?_, hVc, hmixC,
    fun w hw x => (hpass w hw x).1.trans hCP, hmixN, hPline⟩
  · have q := hQd x
    rw [pow_one] at q
    refine q.trans ((Real.rpow_le_rpow_of_exponent_le h𝔟1.le (neg_le_neg hϑ)).trans ?_)
    rw [hΔ]
    exact le_add_of_nonneg_left (mul_pos hC0 hYp).le
  · rw [hdm]
    exact (hcap.2.1 s₀ le_rfl).2.2.2

/-- The margin of the fixed shifts before the first join at the central frame: the ratios are at
most `1/2` against `A(s₀)²`. -/
theorem start_M1 (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg)
    (Ab B₀ DS aρ CF Cc : ℝ) (t2 : Tier2) (t6 : Tier6) (hAb : 1 ≤ Ab)
    (h5 : Step5 B₀ DS aρ CF Cc) (h2 : t2.OK) (h6 : t6.OK) :
    StartAt (centralFrame aE cg Cg) centralCaps Ab B₀ DS aρ CF t2 t6 (fun _ _ _ _ c _ d _ =>
      FixedRatioLine d d c.𝔟 (c.A c.s₀ ^ 2) (1 / 2) c.vlo c.vhi) := by
  obtain ⟨hCa, hBc, hBs, -, -⟩ := h2
  obtain ⟨Cw, hCw, hsc⟩ := wa_scalar
  obtain ⟨m₂, h2⟩ := start_small hAb t2.Ca (e := 9 * dExp / 10) (by norm_num [dExp])
  obtain ⟨m₃, h3⟩ := start_small hAb 8 (e := 3 * dExp / 20) (by norm_num [dExp])
  obtain ⟨m₄, h4⟩ := start_small hAb (2 * Cw) (e := dExp / 60 - dExp / 500) (by norm_num [dExp])
  obtain ⟨m₅, h5⟩ := start_small hAb (2.72 * t2.Ca) (e := aExp - dExp / 500)
    (by norm_num [aExp, dExp])
  refine ⟨0, fun L₀ _ Cs jmax hCs _ => ⟨1, 1, one_pos, one_pos, fun C ϑ _ => ?_⟩⟩
  obtain ⟨m₇, h7⟩ := start_sizes aE cg Cg haE hAb Cs
  refine ⟨0, max (max m₂ m₃) (max (max m₄ m₅) (max m₇ ((2 * t2.Bc) ^ 4))), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _ t8 A B c ω hω ℰ
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨m2, m3⟩, ⟨m4, m5⟩, m7, m8⟩ := h𝔪
  obtain ⟨h𝔪2, h𝔟1, h𝔟𝔪, hY1, hΔ50, hKlo, -, hkn, hks⟩ :=
    h7 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m7 hf
  obtain ⟨h𝔟0, -, h𝔪𝔟, -, -, -, -, -, -, -, hk⟩ := hf
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := by linarith
  have hK0 : 0 < 𝔪 / m.im := div_pos h𝔪0 hY0
  obtain ⟨hRS, hdm, hν, -, -, hJ1, hJ2, -, hpass⟩ :=
    start_clauses hk.1 h𝔪0 hY0 h𝔟1 hkn hks hω.1 ℰ
  set d := stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0 with hd
  set s₀ := dExp * Real.log 𝔟 with hs₀
  set K := 𝔪 / m.im with hK
  change FixedRatioLine d d 𝔟 (capA K 𝔟 s₀ s₀ ^ 2) (1 / 2) c.vlo c.vhi
  have hmpos : 0 < d.m := hRS.2.1
  have hy : ∀ x, 0 < d.y x := fixed_y_pos hRS
  have hmass : ∀ x, 0 < d.mass x := fun x =>
    mul_pos (div_pos hRS.1 hmpos) (pow_pos (hy x) 2)
  have hβ : 0 < d.β := hRS.1
  have hyΔ : ∀ x, |d.y x - 1| ≤ 1 / 50 := fun x => by
    have h1 : (d.ν x - m / (m.im : ℂ)).im = d.y x - 1 := by
      rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY0.ne']
      rfl
    rw [← h1]
    exact ((Complex.abs_im_le_norm _).trans (hν x)).trans hΔ50
  have hnear : fixed_Near d (1 / 50) := ⟨hRS, by norm_num, le_rfl, hyΔ⟩
  have hsq : 0 < Real.sqrt (d.m * d.β) := Real.sqrt_pos.2 (mul_pos hmpos hβ)
  have hA0 : 0 ≤ capA K 𝔟 s₀ s₀ ^ 2 := sq_nonneg _
  rw [fixed_ratio_iff hRS hRS (by positivity) h𝔟0.le]
  constructor
  · -- the shift zero
    rw [hdm] at hJ1 hJ2
    have hε := start_eps hK0 hY1 h𝔟1 h𝔪2 h𝔟𝔪 hKlo hJ1 hJ2 hCa (h2 𝔪 𝔟 m2 h𝔟0 h𝔪𝔟) m8 hBc
      (h3 𝔪 𝔟 m3 h𝔟0 h𝔪𝔟)
    have q := startCentral_active (s₀ := s₀) hCw.le hK0 h𝔟0
      (div_nonneg (start_J_nonneg hmass) hK0.le) hε (h4 𝔪 𝔟 m4 h𝔟0 h𝔪𝔟) zero_le_two
    have q0 := (hsc l d hRS).2
    rw [hdm] at q0
    have h1 : MixLe d.mass d.C (1 / 2 * capA K 𝔟 s₀ s₀ ^ 2) :=
      start_mix_mono (fun x => (hmass x).le) (by linarith) q0
    rw [fixed_C_iff hRS (by positivity), mul_div_assoc] at h1
    exact h1
  · -- the positive shifts
    intro v hv
    have hv0 : 0 < v := by
      obtain ⟨e, rfl, -⟩ := hv
      positivity
    have hw : 1 ≤ 1 + v / d.β := le_add_of_nonneg_right (div_pos hv0 hβ).le
    have hwβ : (1 + v / d.β) * d.β = d.β + v := by field_simp
    have hN : MixLe d.mass (passiveN d.C (1 + v / d.β)) (t2.Ca * Real.sqrt K) := by
      refine start_mix_mono (fun x => (hmass x).le) ?_ (hpass _ hw 0).2.1
      rw [hdm]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_self hK0.le hw)) hCa.le
    have h1 := fixed_form_passive hnear hv0.le hw hwβ.le
      (mul_nonneg hCa.le (Real.sqrt_nonneg _)) hN
    rw [hwβ, div_self (by linarith : d.β + v ≠ 0), one_mul] at h1
    refine fixed_mix_mono (fixed_imPart_of_form (fixed_res hRS hv0.le) h1) ?_
    have q1 := h5 𝔪 𝔟 m5 h𝔟0 h𝔪𝔟
    have q2 : 𝔟 ^ aExp * 𝔟 ^ (-(aExp - dExp / 500)) * 𝔟 ^ (-(dExp / 500)) = 1 := by
      rw [← Real.rpow_add h𝔟0, ← Real.rpow_add h𝔟0, ← Real.rpow_zero 𝔟]
      congr 1
      ring
    have q3 : 2.72 * t2.Ca * Real.sqrt K ≤ 𝔟 ^ aExp * capA K 𝔟 s₀ s₀ ^ 2 := by
      calc 2.72 * t2.Ca * Real.sqrt K = 2.72 * t2.Ca * Real.sqrt K *
            (𝔟 ^ aExp * 𝔟 ^ (-(aExp - dExp / 500)) * 𝔟 ^ (-(dExp / 500))) := by rw [q2, mul_one]
        _ = 2.72 * t2.Ca * 𝔟 ^ (-(aExp - dExp / 500)) *
            (𝔟 ^ aExp * (Real.sqrt K * 𝔟 ^ (-(dExp / 500)))) := by ring
        _ ≤ 𝔟 ^ aExp * (Real.sqrt K * 𝔟 ^ (-(dExp / 500))) :=
            mul_le_of_le_one_left (by positivity) q1
        _ ≤ _ := mul_le_mul_of_nonneg_left (start_capA hK0 h𝔟0) (by positivity)
    have q4 := div_le_div_of_nonneg_right q3 hsq.le
    calc (1 + 18 * (1 / 50)) * (t2.Ca * Real.sqrt K / Real.sqrt (d.m * d.β)) =
          1 / 2 * (2.72 * t2.Ca * Real.sqrt K / Real.sqrt (d.m * d.β)) := by ring
      _ ≤ 1 / 2 * (𝔟 ^ aExp * capA K 𝔟 s₀ s₀ ^ 2 / Real.sqrt (d.m * d.β)) := by linarith
      _ = _ := by ring

end Anderson2D.Stage
