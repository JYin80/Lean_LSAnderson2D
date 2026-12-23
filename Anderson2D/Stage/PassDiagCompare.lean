module

public import Anderson2D.Stage.PassDiagPath
public import Anderson2D.Stage.RowNode

/-!
# The comparison of the passive diagonals along a stage

The path comparison of §14.2 of Proposition 8 [wa:prop]: the increments of
`log(p_{λ,x} + .01)` are summed from the first node with `λ ≥ 2`, over the stages of the path, and
closed by `F_i ≤ 220 F_{i'}`; the dyadic shifts give every width.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Elementary facts -/

/-- A power of `log 𝔟` against a negative power of `𝔟 ≥ 𝔪^{1/A_b}` is small for large `𝔪`. -/
private theorem pc_decay (Ab K s ε : ℝ) (hAb : 1 ≤ Ab) (hK : 0 ≤ K) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
      1 ≤ 𝔟 ∧ K * (1 + Real.log 𝔟) ^ 2 * 𝔟 ^ (-s) ≤ ε := by
  set M : ℝ := max 1 (((K * (1 + 4 / s) ^ 2 + 1) / ε) ^ (2 / s)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  filter_upwards [eventually_ge_atTop (M ^ Ab)] with 𝔪 h𝔪 𝔟 h𝔟 h𝔪𝔟
  have h𝔟M : M ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff (by linarith) h𝔟.le (by linarith : (0 : ℝ) < Ab)).1 (h𝔪.trans h𝔪𝔟)
  have h𝔟1 : 1 ≤ 𝔟 := hM1.trans h𝔟M
  refine ⟨h𝔟1, ?_⟩
  have hlog0 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
  have hlog : 1 + Real.log 𝔟 ≤ (1 + 4 / s) * 𝔟 ^ (s / 4) := by
    have h1 := Real.log_le_rpow_div h𝔟.le (show 0 < s / 4 by positivity)
    have h2 : 1 ≤ 𝔟 ^ (s / 4) := Real.one_le_rpow h𝔟1 (by positivity)
    have h3 : 𝔟 ^ (s / 4) / (s / 4) = 4 / s * 𝔟 ^ (s / 4) := by
      field_simp
    rw [h3] at h1
    linarith
  have hsq : (1 + Real.log 𝔟) ^ 2 * 𝔟 ^ (-s) ≤ (1 + 4 / s) ^ 2 * 𝔟 ^ (-(s / 2)) := by
    have h1 := pow_le_pow_left₀ (by linarith) hlog 2
    have h2 : (𝔟 ^ (s / 4)) ^ 2 * 𝔟 ^ (-s) = 𝔟 ^ (-(s / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le, ← Real.rpow_add h𝔟]
      congr 1
      push_cast
      ring
    refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h𝔟.le _)).trans (le_of_eq ?_)
    rw [mul_pow, mul_assoc, h2]
  have hQ : 0 < (K * (1 + 4 / s) ^ 2 + 1) / ε := div_pos (by positivity) hε
  have hhalf : 𝔟 ^ (-(s / 2)) ≤ ε / (K * (1 + 4 / s) ^ 2 + 1) := by
    have h1 : ((K * (1 + 4 / s) ^ 2 + 1) / ε) ^ (2 / s) ≤ 𝔟 := (le_max_right _ _).trans h𝔟M
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hQ.le _) h1 (show 0 ≤ s / 2 by positivity)
    rw [← Real.rpow_mul hQ.le, show 2 / s * (s / 2) = 1 by field_simp, Real.rpow_one] at h2
    rw [Real.rpow_neg h𝔟.le]
    refine (inv_anti₀ hQ h2).trans (le_of_eq ?_)
    rw [inv_div]
  calc K * (1 + Real.log 𝔟) ^ 2 * 𝔟 ^ (-s)
      = K * ((1 + Real.log 𝔟) ^ 2 * 𝔟 ^ (-s)) := by ring
    _ ≤ K * ((1 + 4 / s) ^ 2 * 𝔟 ^ (-(s / 2))) := mul_le_mul_of_nonneg_left hsq hK
    _ = (K * (1 + 4 / s) ^ 2) * 𝔟 ^ (-(s / 2)) := by ring
    _ ≤ (K * (1 + 4 / s) ^ 2) * (ε / (K * (1 + 4 / s) ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ ≤ (K * (1 + 4 / s) ^ 2 + 1) * (ε / (K * (1 + 4 / s) ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (div_nonneg hε.le (by positivity))
    _ = ε := by
        have : K * (1 + 4 / s) ^ 2 + 1 ≠ 0 := by positivity
        field_simp

/-- A sum over `[a, b)` with `k 0 ≤ a` and `b ≤ k M` splits over the stages `J < M`. -/
private theorem pc_split (k : ℕ → ℕ) (hk : StrictMono k) (f : ℕ → ℝ) {a b : ℕ} (ha : k 0 ≤ a)
    (M : ℕ) :
    ∑ J ∈ Finset.range M, ∑ q ∈ Finset.Ico (max a (k J)) (min b (k (J + 1))), f q =
      ∑ q ∈ Finset.Ico a (min b (k M)), f q := by
  induction M with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  | succ M ih =>
    have hkM : k M < k (M + 1) := hk (Nat.lt_add_one M)
    have h0 : k 0 ≤ k M := hk.monotone (Nat.zero_le M)
    rw [Finset.sum_range_succ, ih]
    rcases le_or_gt b (k M) with h | h
    · rw [Finset.Ico_eq_empty (show ¬ max a (k M) < min b (k (M + 1)) by omega),
        Finset.sum_empty, add_zero, min_eq_left h, min_eq_left (by omega)]
    · rcases le_or_gt a (k M) with h' | h'
      · rw [max_eq_right h', min_eq_right h.le]
        exact Finset.sum_Ico_consecutive f h' (by omega)
      · rw [Finset.Ico_eq_empty (show ¬ a < min b (k M) by omega), Finset.sum_empty, zero_add,
          max_eq_left h'.le]

/-- Every node from `k 0` on lies in a stage. -/
theorem passDiagCompare_stageIdx (k : ℕ → ℕ) (hk : StrictMono k) {q : ℕ} (hq : k 0 ≤ q) :
    ∃ J, k J ≤ q ∧ q < k (J + 1) := by
  classical
  refine ⟨Nat.findGreatest (fun j => k j ≤ q) q,
    Nat.findGreatest_spec (P := fun j => k j ≤ q) (Nat.zero_le q) hq, ?_⟩
  by_contra h
  rw [not_lt] at h
  have h1 : Nat.findGreatest (fun j => k j ≤ q) q + 1 ≤ q := (hk.le_apply).trans h
  have h2 := Nat.le_findGreatest (P := fun j => k j ≤ q) h1 h
  omega

/-- At a symmetric `C`, `(C²)_{xx} = a_x (𝒬1)_x` with `a_x = β y_x²`. -/
private theorem pc_C_sq (d : RespData l) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.C a b = d.C b a) (x : Site l) :
    (d.C * d.C) x x = ((d.β * d.y x ^ 2 : ℝ) : ℂ) * (d.Qd *ᵥ fun _ => 1) x := by
  rw [Matrix.mul_apply, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hsym x z, mul_one]
  simp only [RespData.C, RespData.Qd, of_apply]
  have hx : (((Real.sqrt (d.y x)) : ℝ) : ℂ) * ((Real.sqrt (d.y x) : ℝ) : ℂ) = (d.y x : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  have hz : (((Real.sqrt (d.y z)) : ℝ) : ℂ) * ((Real.sqrt (d.y z) : ℝ) : ℂ) = (d.y z : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy z).le]
  have h0 : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
  push_cast
  calc (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * d.G x z * (Real.sqrt (d.y z) : ℂ) *
        ((d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * d.G x z * (Real.sqrt (d.y z) : ℂ))
      = (d.β : ℂ) ^ 2 * d.G x z ^ 2 * ((Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ)) *
          ((Real.sqrt (d.y z) : ℂ) * (Real.sqrt (d.y z) : ℂ)) := by ring
    _ = (d.β : ℂ) * (d.y x : ℂ) ^ 2 * ((d.β : ℂ) * d.G x z ^ 2 *
          ((d.y z : ℂ) / (d.y x : ℂ))) := by
        rw [hx, hz]
        field_simp

/-- At a root state `a_x = Kc_x = β y_x²`, `C` is symmetric, and `Re (C²)_{xx} ≤ .6 a_x` once
`‖(𝒬1)_x‖ ≤ 1/4`. -/
private theorem pc_root (d : RespData l) (hd : RootState d) :
    0 < d.β ∧ (∀ x, 0 < d.y x) ∧ (∀ x, d.m * d.mass x = d.β * d.y x ^ 2) ∧
      ∀ x, ‖(d.Qd *ᵥ fun _ => 1) x‖ ≤ 1 / 4 →
        ((d.C * d.C) x x).re ≤ 0.6 * (d.m * d.mass x) := by
  obtain ⟨hβ, hm, H, E, hH, hroot, hG⟩ := hd
  have hy : ∀ a, 0 < d.y a := fun a => hroot.2.2 a
  have ha : ∀ x, d.m * d.mass x = d.β * d.y x ^ 2 := fun x => by
    rw [RespData.mass, RespData.h]
    have := hm.ne'
    field_simp
  refine ⟨hβ, hy, ha, fun x hQ => ?_⟩
  have hGdet : IsUnit d.G.det := by rw [hG]; exact isUnit_nonsing_inv_det _ hroot.1
  have hsym : ∀ a b, d.C a b = d.C b a := by
    intro a b
    have h1 := (passDiagStep_ward H E 0 d hH.1 hH.2 hβ hroot hG le_rfl).2.2 a b
    have h0 : wideC d 0 = d.C := by
      ext u w
      simp only [wideC, RespData.C, of_apply, passDiagCaps_wideG_zero d hGdet]
    rwa [h0] at h1
  have hre : ((d.C * d.C) x x).re = d.β * d.y x ^ 2 * ((d.Qd *ᵥ fun _ => 1) x).re := by
    rw [pc_C_sq d hy hsym x, Complex.re_ofReal_mul]
  rw [hre, ha x]
  have h1 := (Complex.re_le_norm _).trans hQ
  have h2 : 0 ≤ d.β * d.y x ^ 2 := mul_nonneg hβ.le (sq_nonneg _)
  have := mul_le_mul_of_nonneg_left h1 h2
  linarith

/-- The growth `log(p' + .01) ≤ log(p + .01) + 100ξ` for `p' ≤ (1 + ξ)p + ξ`. -/
private theorem pc_log_jump {p p' ξ : ℝ} (hp : 0 ≤ p) (hp' : 0 ≤ p') (hξ : 0 ≤ ξ)
    (h : p' ≤ (1 + ξ) * p + ξ) : Real.log (p' + 0.01) ≤ Real.log (p + 0.01) + 100 * ξ := by
  have h0 : 0 < p + 0.01 := by linarith
  have h1 : p' + 0.01 ≤ (p + 0.01) * (1 + 100 * ξ) := by
    nlinarith [mul_nonneg hξ hp]
  have h2 := Real.log_le_log (by linarith : 0 < p' + 0.01) h1
  rw [Real.log_mul h0.ne' (by positivity)] at h2
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + 100 * ξ by positivity)
  linarith

/-! ### The comparison -/

set_option maxHeartbeats 1000000 in
-- the node facts, the telescoping and the closing lemma share one context
/-- The passive diagonals after one step from a node under the stop (§14.2): for large `𝔪` and a
fine grid, if the tests of the stages `J ≤ j` hold, the joins `J ≤ j` satisfy `JumpPassive`, the
start satisfies `p ≤ C_a`, and the node condition holds at `k_0, …, i < k_{j+1}`, then the state
after the step from `i` is a root state with `p_{ω,x} ≤ 440(C_a + 2.11)` at every width. -/
theorem passDiagCompare_inc (c₀ C₀ Ab B₀ Ca L₀ aρ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hCa : 0 < Ca) (hL₀ : 0 < L₀) (haρ : 19 ≤ aρ) :
    ∃ Ag₁ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) (g : GridNodes n) (E CP C Δ Ag : ℝ)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (N : ℕ),
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
      (∀ j ω, (ℰ j ω).IsSymm) → Δ ≤ 1 / 4 → Ag₁ ≤ Ag → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
    ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), j < N →
      (∀ J ≤ j, StageTestOKE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k
        (passDiagTests_stop E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ (440 * (Ca + 3)) m g ℰ k)
        (passDiagTests_list l (passDiagTests_low 𝔪)) (passDiagTests_list l (passDiagTests_low 𝔪))
        (𝔟 ^ (-(dExp / 1000))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω J) →
      (∀ J ≤ j, ∃ A : ℝ, JumpPassive
        (stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω J)
        (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω (k J)) (𝔟 ^ (-bjExp)) A) →
      PassiveDiagLine (stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0) Ca →
    ∀ i J : ℕ, k J ≤ i → i < k (J + 1) → i < k (j + 1) →
      (∀ i', k 0 ≤ i' → i' ≤ i → passDiagTests_stop E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ
        (440 * (Ca + 3)) m g ℰ k ω i') →
      ∃ ν ν' : Site l → ℂ,
        stageRootE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i = some ν ∧
        baseStep (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ))
          (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν = some ν' ∧
        RootState (baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν') ∧
        PassiveDiagLine (baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν') (440 * (Ca + 2.11)) := by
  set Cp : ℝ := 440 * (Ca + 3) with hCpdef
  have hCp1 : 1 ≤ Cp := by linarith
  obtain ⟨C₁, A₁, Cst, Ag₀, hCst, hC₁, hA₁, hAg₀, hstepF⟩ :=
    passDiagPath_step c₀ C₀ Ab B₀ Cp aρ hc₀ hC₀ hAb hB₀ hCp1 haρ
  refine ⟨max Ag₀ 1, ?_⟩
  set P2 : ℝ := 2 * Cp with hP2
  set W : ℝ := 2 + Real.sqrt P2 + P2 ^ 3 with hW
  have hP20 : 0 ≤ P2 := by linarith
  have hW0 : 0 ≤ W := by
    have h1 := Real.sqrt_nonneg P2
    have h2 := pow_nonneg hP20 3
    linarith
  have hdE : 0 < dExp := by norm_num [dExp]
  have hbj : 0 < bjExp := by norm_num [bjExp]
  filter_upwards [hstepF, passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀,
    pc_decay Ab (Ca + 1) bjExp (1 / 1000) hAb (by linarith) hbj (by norm_num),
    pc_decay Ab (60 * Ab * Cst * W) (dExp / 180) (1 / 400) hAb
      (mul_nonneg (mul_nonneg (by linarith) hCst.le) hW0) (by positivity) (by norm_num),
    pc_decay Ab (60 * Ab / L₀) (dExp / 1000) (1 / 800) hAb (div_nonneg (by linarith) hL₀.le)
      (by positivity) (by norm_num),
    pc_decay Ab ((60 * Ab / L₀ + 1) * 100) bjExp (1 / 400) hAb
      (mul_nonneg (by have := div_nonneg (show (0 : ℝ) ≤ 60 * Ab by linarith) hL₀.le; linarith)
        (by norm_num)) hbj (by norm_num),
    eventually_ge_atTop (1000000 : ℝ), eventually_ge_atTop (1 / c₀ ^ 2),
    eventually_ge_atTop (48000 * C₁), eventually_ge_atTop (48000 / L₀)]
    with 𝔪 hstep hnode hξa hdr htolD hjn h𝔪6 h𝔪c h𝔪C h𝔪L
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs g E CP C Δ Ag ℰ k N hdiv hs hΔ hAg
    hmesh ω j hjN htests hjumps hstart i J hJi hiJ hij hstop
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hk : StrictMono k := hdiv.1
  have hkN : k N ≤ n := hdiv.2.1
  set Λ : ℝ := Real.log 𝔪 with hΛ
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg h𝔪1
  set V : ℝ := (l : ℝ) ^ 2 with hVdef
  have hl2 : 𝔪 ^ 64 ≤ V := by
    have := pow_le_pow_left₀ (by positivity) hl32 2
    rwa [← pow_mul] at this
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl2
  have hV1 : 1 ≤ V := h𝔪1.trans h𝔪V
  have hV0 : 0 < V := by linarith
  set ρ := V ^ (-aρ) with hρdef
  obtain ⟨h𝔟1, hξ1⟩ := hξa 𝔟 h𝔟0 h𝔪𝔟
  set ξ : ℝ := 𝔟 ^ (-bjExp) with hξdef
  have hξ0 : 0 < ξ := Real.rpow_pos_of_pos h𝔟0 _
  have hlog0 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
  have hsq1 : 1 ≤ (1 + Real.log 𝔟) ^ 2 := one_le_pow₀ (by linarith)
  have hξC : ξ * (Ca + 1) ≤ 1 / 1000 := by
    refine le_trans ?_ hξ1
    have h1 : (Ca + 1) * 1 ≤ (Ca + 1) * (1 + Real.log 𝔟) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq1 (by linarith)
    rw [mul_comm ξ]
    exact mul_le_mul_of_nonneg_right (by linarith) hξ0.le
  have hΛb : Λ ≤ Ab * (1 + Real.log 𝔟) := by
    have h1 := Real.log_le_log h𝔪0 h𝔪𝔟
    rw [Real.log_rpow h𝔟0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  -- the times
  have ht0 : gridTime g (k 0) = dExp * Real.log 𝔟 := hdiv.2.2.1
  have htN : gridTime g (k N) = 60 * Λ := hdiv.2.2.2.1
  have htime : ∀ q, k 0 ≤ q → q ≤ k N → 0 ≤ gridTime g q ∧ gridTime g q ≤ 60 * Λ := by
    intro q h1 h2
    refine ⟨stb_time_nonneg g q, ?_⟩
    rw [← htN]
    exact stb_time_mono g h2
  have hkj : k (j + 1) ≤ k N := hk.monotone (by omega)
  have hi0 : k 0 ≤ i := (hk.monotone (Nat.zero_le J)).trans hJi
  have hiN : i < k N := lt_of_lt_of_le hij hkj
  have hNL : (N : ℝ) * L₀ ≤ 60 * Λ := by
    have h1 : ∀ M ≤ N, (M : ℝ) * L₀ ≤ gridTime g (k M) - gridTime g (k 0) := by
      intro M
      induction M with
      | zero => intro _; simp
      | succ M ih =>
        intro hM
        have h2 := (hdiv.2.2.2.2 M (by omega)).1
        have h3 := ih (by omega)
        push_cast
        linarith
    have h2 := h1 N le_rfl
    rw [htN] at h2
    have h3 := stb_time_nonneg g (k 0)
    linarith
  have hNle : (N : ℝ) ≤ 60 * Λ / L₀ := by rwa [le_div_iff₀ hL₀]
  have hjJ : ∀ q J', k J' ≤ q → q ≤ i → J' ≤ j := by
    intro q J' h1 h2
    by_contra h3
    have h4 : k (j + 1) ≤ k J' := hk.monotone (by omega)
    omega
  have hJj : J ≤ j := hjJ i J hJi le_rfl
  -- the node facts and the step from every node up to `i`
  have hnodes : ∀ q, k 0 ≤ q → q ≤ i → ∀ J', k J' ≤ q → q < k (J' + 1) →
      ∀ y, |drawAt ω q y| ≤ g.stepVarN (1 / 𝔪) q ^ (-(1 / 12 : ℝ)) := by
    intro q _ hqi J' h1 h2 y
    have hJ' := hjJ q J' h1 hqi
    have hq : q < k J' + stageStop (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω) k J' := by
      have h3 := (stepTestProb_lt_stop_iff (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω) k J'
        (r := q - k J') (by omega)).2 fun r' hr' => hstop _
        (le_trans (hk.monotone (Nat.zero_le J')) (Nat.le_add_right _ _)) (by omega)
      omega
    exact (htests J' hJ').1 q h1 hq (by omega) y
  set X : ℕ → RespData l := fun q => stageDataE E 𝔪 𝔟 ρ m g ℰ k ω q with hXdef
  have hstepAt : ∀ q, k 0 ≤ q → q ≤ i → ∀ J', k J' ≤ q → q < k (J' + 1) → _ :=
    fun q h0 hqi J' h1 h2 =>
      hstep 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E CP C Δ Ag ℰ k hk hs hΔ
        ((le_max_left _ _).trans hAg) hmesh ω J' q h1 h2 (by omega)
        (htime q h0 (by omega)).1 (htime q h0 (by omega)).2
        (htime (q + 1) (by omega) (by omega)).2 (hstop q h0 hqi) (hnodes q h0 hqi J' h1 h2)
  have hnodeAt : ∀ q, k 0 ≤ q → q ≤ i → RootState (X q) ∧ PassiveDiagLine (X q) P2 ∧
      (X q).β = m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q) ∧
      (∀ x, 3 / 4 ≤ (X q).y x) ∧ (∀ x, ‖((X q).Qd *ᵥ fun _ => 1) x‖ ≤ 1 / 4) := by
    intro q h0 hqi
    obtain ⟨J', h1, h2⟩ := passDiagCompare_stageIdx k hk h0
    have hq := hstop q h0 hqi
    obtain ⟨ν, -, hP, hD⟩ := hnode 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E aρ CP C
      Δ Cp ℰ k hk hs haρ hΔ hCp1 ω J' q h1 h2 (htime q h0 (by omega)).1
      (htime q h0 (by omega)).2 hq
    obtain ⟨-, ⟨hν, -, -, -, hQ1, -⟩, -⟩ := hq
    have hXq : X q = baseData (stageBaseE m.im ℰ ω (J' + 1)) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) q ω, gridTime g q) ν := hD
    refine ⟨?_, ?_, ?_, fun x => ?_, fun x => (hQ1 x).trans hΔ⟩
    · rw [hXq]
      exact passDiagNode_baseRoot hP.realSym hγ hY _ _ hP.root
    · rw [hXq]
      exact hP.passive
    · rw [hXq]
      rfl
    · have h3 := (Complex.abs_im_le_norm _).trans ((hν x).trans hΔ)
      have him1 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
      rw [Complex.sub_im, him1, abs_le] at h3
      change 3 / 4 ≤ ((X q).ν x).im
      linarith [h3.1]
  -- the step from `i`
  obtain ⟨ν, ν', hν, hstep', hRS, hy', -⟩ := hstepAt i hi0 le_rfl J hJi hiJ
  refine ⟨ν, ν', hν, hstep', hRS, ?_⟩
  set S' := baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
    (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν' with hS'
  set Z : ℕ → RespData l := fun q => if q ≤ i then X q else S' with hZdef
  have hZX : ∀ q ≤ i, Z q = X q := fun q h => by simp only [hZdef, h, ↓reduceIte]
  have hZS : Z (i + 1) = S' := by
    have : ¬ i + 1 ≤ i := by omega
    simp only [hZdef, this, ↓reduceIte]
  have hZroot : ∀ q, k 0 ≤ q → q ≤ i + 1 → RootState (Z q) := by
    intro q h0 hq
    rcases Nat.lt_or_ge i q with h | h
    · have e : q = i + 1 := by omega
      rw [e, hZS]
      exact hRS
    · rw [hZX q h]
      exact (hnodeAt q h0 h).1
  have hZβ : ∀ q, k 0 ≤ q → q ≤ i + 1 →
      (Z q).β = m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q) := by
    intro q h0 hq
    rcases Nat.lt_or_ge i q with h | h
    · have e : q = i + 1 := by omega
      rw [e, hZS]
      rfl
    · rw [hZX q h]
      exact (hnodeAt q h0 h).2.2.1
  have hβpos : ∀ q, 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q) := fun q =>
    mul_pos (pow_pos hY 2) (mul_pos hγ (Real.exp_pos _))
  set p : ℕ → ℝ → Site l → ℝ := fun q w x =>
    (passiveN (Z q).C w x x).re / ((Z q).m * (Z q).mass x) with hpdef
  have hR : ∀ q, k 0 ≤ q → q ≤ i + 1 →
      ∃ R : Matrix (Site l) (Site l) ℂ, R.IsHermitian ∧
        (Z q).C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ ∧
        (∀ x, 0 < (Z q).m * (Z q).mass x) ∧
        ∀ x, (passiveN (Z q).C 1 x x).re = (Z q).m * (Z q).mass x :=
    fun q h0 hq => passDiagNode_rootState _ (hZroot q h0 hq)
  have hpw : ∀ q, k 0 ≤ q → q ≤ i + 1 → ∀ w : ℝ, 1 ≤ w → ∀ x, p q w x ≤ w := by
    intro q h0 hq w hw x
    obtain ⟨R, hRh, hC, ha, hp1⟩ := hR q h0 hq
    exact passDiagBase_p_le_width R hRh _ hC (fun z => (Z q).m * (Z q).mass z) x (ha x) (hp1 x) hw
  -- the shifts
  have hshift : ∀ e : ℤ, passDiagTests_low 𝔪 ≤ e → e ≤ 0 → ∀ x,
      p (i + 1) (wideLam S' ((2 : ℝ) ^ e)) x ≤ 220 * (Ca + 2.11) := by
    intro e he0 he x
    set v : ℝ := (2 : ℝ) ^ e with hvdef
    have hv0 : 0 < v := zpow_pos (by norm_num) e
    have hv1 : v ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) he
    set lam : ℕ → ℝ := fun q => 1 + v / (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q)) with hlam
    have hlam1 : ∀ q, 1 ≤ lam q := fun q => by
      have := div_nonneg hv0.le (hβpos q).le
      simp only [hlam]
      linarith
    have hwide : ∀ q, k 0 ≤ q → q ≤ i + 1 → wideLam (Z q) v = lam q := by
      intro q h0 hq
      unfold wideLam
      rw [hZβ q h0 hq]
    have hwS : wideLam S' v = lam (i + 1) := by
      rw [← hZS]
      exact hwide (i + 1) (by omega) le_rfl
    rw [hwS]
    -- growth of the widths
    have hgrow : ∀ q, lam (q + 1) - 1 =
        (lam q - 1) * Real.exp (gridTime g (q + 1) - gridTime g q) := by
      intro q
      have e1 : ∀ t : ℝ, 1 + v / (m.im ^ 2 * remVar (1 / 𝔪) t) - 1 =
          v / (m.im ^ 2 * (1 / 𝔪)) * Real.exp t := by
        intro t
        rw [remVar, Real.exp_neg]
        have := (Real.exp_pos t).ne'
        field_simp
        ring
      simp only [hlam]
      rw [e1, e1, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hmono : ∀ q, lam q ≤ lam (q + 1) := by
      intro q
      have h1 := hgrow q
      have h2 := Real.one_le_exp (passDiagPath_time_step g q).1
      have h3 : 0 ≤ lam q - 1 := by linarith [hlam1 q]
      have h4 := le_mul_of_one_le_right h3 h2
      linarith
    have hmesh0 : 0 ≤ g.mesh := (passDiagPath_time_step g 0).1.trans (passDiagPath_time_step g 0).2
    have hmesh6 : g.mesh ≤ 1 / 1000000 := by
      refine hmesh.trans ?_
      have h1 : V ^ (-Ag) ≤ V ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg ((le_max_right _ _).trans hAg))
      refine h1.trans ?_
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by norm_num) (h𝔪6.trans h𝔪V)
    have hexpH : Real.exp g.mesh ≤ 1.01 := by
      have h1 : |g.mesh| ≤ 1 := by
        rw [abs_of_nonneg hmesh0]
        linarith
      have h2 := Real.abs_exp_sub_one_le h1
      rw [abs_of_nonneg hmesh0] at h2
      have h3 := (le_abs_self _).trans h2
      linarith
    rcases le_or_gt (lam (i + 1)) 2.05 with hsmall | hbig
    · refine (hpw (i + 1) (by omega) le_rfl _ (hlam1 _) x).trans (hsmall.trans ?_)
      linarith
    have hex : ∃ q, k 0 ≤ q ∧ 2 ≤ lam q := ⟨i + 1, by omega, by linarith⟩
    classical
    obtain ⟨i', hi'def⟩ : ∃ i', i' = Nat.find hex := ⟨_, rfl⟩
    have hi'0 : k 0 ≤ i' := hi'def ▸ (Nat.find_spec hex).1
    have hi'2 : 2 ≤ lam i' := hi'def ▸ (Nat.find_spec hex).2
    have hi'min : ∀ q < i', k 0 ≤ q → lam q < 2 := by
      intro q hq h0
      have := Nat.find_min hex (hi'def ▸ hq)
      rw [not_and] at this
      exact not_le.1 (this h0)
    have hjump2 : ∀ q, lam q < 2 → lam (q + 1) ≤ 2.01 := by
      intro q hq
      have h1 := hgrow q
      have h2 : Real.exp (gridTime g (q + 1) - gridTime g q) ≤ 1.01 :=
        (Real.exp_le_exp.2 (passDiagPath_time_step g q).2).trans hexpH
      have h3 : 0 ≤ lam q - 1 := by linarith [hlam1 q]
      have h4 := mul_le_mul (show lam q - 1 ≤ 1 by linarith) h2 (Real.exp_pos _).le
        (by norm_num)
      linarith
    have hi'i : i' ≤ i := by
      have h1 : i' ≤ i + 1 := hi'def ▸ Nat.find_min' hex ⟨by omega, by linarith⟩
      by_contra h2
      have e1 : i' = i + 1 := by omega
      have h3 := hi'min i (by omega) hi0
      have h4 := hjump2 i h3
      linarith
    -- the maximum over the sites
    set M : ℕ → ℝ := fun q => Finset.univ.sup' Finset.univ_nonempty
      fun z => p q (lam q) z + 0.01 with hMdef
    have hMle : ∀ q z, p q (lam q) z + 0.01 ≤ M q := fun q z =>
      Finset.le_sup' (fun z => p q (lam q) z + 0.01) (Finset.mem_univ z)
    set A : ℕ → Site l → ℝ := fun q z => (passDiagCaps_obs v (Z q) z z).re with hAdef
    have hA : ∀ q, k 0 ≤ q → q ≤ i + 1 → ∀ z, A q z = Real.log (p q (lam q) z + 0.01) ∧
        0 ≤ p q (lam q) z := by
      intro q h0 hq z
      obtain ⟨h1, h2⟩ := passDiagPath_obs_root (Z q) (hZroot q h0 hq) hv0.le z
      rw [hwide q h0 hq] at h1 h2
      refine ⟨?_, h2⟩
      simp only [hAdef]
      rw [h1, Complex.ofReal_re]
    have hexpA : ∀ q, k 0 ≤ q → q ≤ i + 1 → ∀ z, Real.exp (A q z) = p q (lam q) z + 0.01 := by
      intro q h0 hq z
      obtain ⟨h1, h2⟩ := hA q h0 hq z
      rw [h1, Real.exp_log (by linarith)]
    have hM0 : ∀ q, k 0 ≤ q → q ≤ i + 1 → 0 ≤ M q := by
      intro q h0 hq
      obtain ⟨z⟩ : Nonempty (Site l) := inferInstance
      have := (hA q h0 hq z).2
      linarith [hMle q z]
    -- the increments
    set c : ℕ → ℝ := fun q => (lam q - 1) / (lam q * Real.sqrt (lam q)) with hcdef
    set h : ℕ → ℝ := fun q => gridTime g (q + 1) - gridTime g q with hhdef
    set err : ℝ := Cst * passDiagNode_err 𝔟 P2 (𝔟 ^ (-(dExp / 12))) +
      2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) with herr
    have hc0 : ∀ q, 0 ≤ c q := fun q => by
      have h1 := hlam1 q
      refine div_nonneg (by linarith) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    have hh0 : ∀ q, 0 ≤ h q := fun q => (passDiagPath_time_step g q).1
    have herr0 : 0 ≤ err := by
      have h1 : 0 ≤ passDiagNode_err 𝔟 P2 (𝔟 ^ (-(dExp / 12))) := by
        unfold passDiagNode_err
        have h2 : 0 ≤ 𝔟 ^ (-(dExp / 12)) := Real.rpow_nonneg h𝔟0.le _
        have h3 : 0 ≤ (𝔟 ^ (-(dExp / 12))) ^ (1 / 15 : ℝ) := Real.rpow_nonneg h2 _
        have h4 := Real.sqrt_nonneg (𝔟 ^ (-(dExp / 12)))
        have h5 := Real.sqrt_nonneg (𝔟 ^ (-(dExp / 12)) * P2)
        have h6 := mul_nonneg (pow_nonneg hP20 3) h3
        have h7 := mul_nonneg (show 0 ≤ 1 + Real.log 𝔟 by linarith) h4
        linarith
      have h2 : 0 ≤ 2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) := by
        have := Real.rpow_nonneg hV0.le A₁
        have := Real.rpow_nonneg hmesh0 (1 / 4 : ℝ)
        have : 0 ≤ C₁ := by linarith
        positivity
      exact add_nonneg (mul_nonneg hCst.le h1) h2
    set JJ : ℕ → ℕ := fun q => Nat.findGreatest (fun J' => k J' ≤ q) q with hJJdef
    have hJJ : ∀ q J', k J' ≤ q → q < k (J' + 1) → JJ q = J' := by
      intro q J' h1 h2
      simp only [hJJdef]
      rw [Nat.findGreatest_eq_iff]
      refine ⟨(hk.le_apply).trans h1, fun _ => h1, fun j' hj' _ h3 => ?_⟩
      exact absurd (h2.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h3)) (lt_irrefl _)
    set F : ℕ → ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ := fun J' q =>
      stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J' (fun _ d => passDiagCaps_obs v d) q with hFdef
    set Nz : ℕ → Site l → ℂ := fun q z => ((Real.sqrt (g.stepVarN (1 / 𝔪) q) : ℝ) : ℂ) *
      ∑ y, ((drawAt ω q y : ℝ) : ℂ) *
        fderiv ℝ (fun Y => F (JJ q) q Y z z) (gridX g (1 / 𝔪) q ω) (Pi.single y 1) with hNz
    set Qz : ℕ → Site l → ℂ := fun q z => ((g.stepVarN (1 / 𝔪) q / 2 : ℝ) : ℂ) *
      ((fun y => ((drawAt ω q y : ℝ) : ℂ)) ⬝ᵥ
          (stageHess (F (JJ q) q) (gridX g (1 / 𝔪) q ω) z z *ᵥ
            fun y => ((drawAt ω q y : ℝ) : ℂ)) -
        (stageHess (F (JJ q) q) (gridX g (1 / 𝔪) q ω) z z).trace) with hQz
    set jn : ℕ → ℝ := fun q => by
      classical
      exact if q + 1 ∈ (Finset.range (j + 2)).image k then 100 * ξ else 0 with hjndef
    have hjn0 : ∀ q, 0 ≤ jn q := fun q => by
      simp only [hjndef]
      split_ifs
      · positivity
      · exact le_rfl
    have hinc : ∀ q, i' ≤ q → q ≤ i → ∀ z, A (q + 1) z ≤ A q z +
        (h q * (c q * Real.sqrt (M q) + err) + (Nz q z).re + (Qz q z).re + jn q) := by
      intro q hq1 hqi z
      have hq0 : k 0 ≤ q := hi'0.trans hq1
      obtain ⟨J', h1, h2⟩ := passDiagCompare_stageIdx k hk hq0
      obtain ⟨νq, νq', hνq, hstq, hRSq, -, hincq⟩ := hstepAt q hq0 hqi J' h1 h2
      set Sq := baseData (stageBaseE m.im ℰ ω (J' + 1)) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) (q + 1) ω, gridTime g (q + 1)) νq' with hSq
      have hZq := hZX q hqi
      have hMq : M q - 0.01 ≤ P2 := by
        have : M q ≤ P2 + 0.01 := by
          refine Finset.sup'_le _ _ fun z' _ => ?_
          have h3 := (hnodeAt q hq0 hqi).2.1 (lam q) (hlam1 q) z'
          simp only [hpdef]
          rw [hZq]
          linarith
        linarith
      have hPz : ∀ z', (passiveN (X q).C (wideLam (X q) v) z' z').re /
          ((X q).m * (X q).mass z') ≤ M q - 0.01 := by
        intro z'
        have h3 := hMle q z'
        have h4 := hwide q hq0 (by omega)
        rw [hZq] at h4
        simp only [hpdef] at h3
        rw [hZq] at h3
        rw [h4]
        linarith
      have h3 := hincq v (M q - 0.01) hv0.le hv1 (by linarith) hPz z
      have hw := hwide q hq0 (by omega)
      rw [hZq] at hw
      have hXq : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω q = X q := rfl
      rw [hXq, hw] at h3
      have hAq : (passDiagCaps_obs v (X q) z z).re = A q z := by
        simp only [hAdef]
        rw [hZq]
      rw [hAq] at h3
      -- the drift in terms of the maximum
      have hMq0 : 0 ≤ M q := hM0 q hq0 (by omega)
      have hdrift : (lam q - 1) / lam q * Real.sqrt ((M q - 0.01) / lam q) ≤
          c q * Real.sqrt (M q) := by
        have hl0 : 0 < lam q := lt_of_lt_of_le one_pos (hlam1 q)
        rw [Real.sqrt_div' _ hl0.le]
        have e1 : c q * Real.sqrt (M q) =
            (lam q - 1) / lam q * (Real.sqrt (M q) / Real.sqrt (lam q)) := by
          simp only [hcdef]
          ring_nf
        rw [e1]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)) ?_
        exact div_nonneg (by linarith [hlam1 q]) hl0.le
      have hNQ : A q z + (gridTime g (q + 1) - gridTime g q) *
            ((lam q - 1) / lam q * Real.sqrt ((M q - 0.01) / lam q) +
              Cst * passDiagNode_err 𝔟 P2 (𝔟 ^ (-(dExp / 12))) +
              2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ)) +
            (Nz q z).re + (Qz q z).re ≤
          A q z + (h q * (c q * Real.sqrt (M q) + err) + (Nz q z).re + (Qz q z).re) := by
        have h4 := mul_le_mul_of_nonneg_left (add_le_add hdrift (le_refl err)) (hh0 q)
        have h5 : gridTime g (q + 1) - gridTime g q = h q := rfl
        rw [h5, add_assoc ((lam q - 1) / lam q * _), ← herr]
        linarith
      have hN : (passDiagCaps_obs v Sq z z).re ≤
          A q z + (h q * (c q * Real.sqrt (M q) + err) + (Nz q z).re + (Qz q z).re) := by
        refine le_trans ?_ hNQ
        simp only [hNz, hQz, hFdef, hJJ q J' h1 h2]
        exact h3
      -- the state at `q + 1`
      rcases Nat.lt_or_ge q i with hlt | hge
      · have hq1i : q + 1 ≤ i := hlt
        have hZq1 := hZX (q + 1) hq1i
        have hnext := passDiagPath_next E 𝔪 𝔟 ρ m g ℰ k hk ω h1 h2 hνq hstq
        rcases Nat.lt_or_ge (q + 1) (k (J' + 1)) with hin | hjoin
        · have e1 : X (q + 1) = Sq := hnext.1 hin
          have e2 : A (q + 1) z = (passDiagCaps_obs v Sq z z).re := by
            simp only [hAdef]
            rw [hZq1, e1]
          rw [e2]
          linarith [hjn0 q]
        · have hjoin' : q + 1 = k (J' + 1) := by omega
          have hpre : stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (J' + 1) = Sq := hnext.2 hjoin'
          have hJ'j : J' + 1 ≤ j := hjJ (q + 1) (J' + 1) hjoin'.ge hq1i
          obtain ⟨Aj, hJP⟩ := hjumps (J' + 1) hJ'j
          rw [hpre, ← hjoin'] at hJP
          have hjnq : jn q = 100 * ξ := by
            have : q + 1 ∈ (Finset.range (j + 2)).image k :=
              Finset.mem_image.2 ⟨J' + 1, Finset.mem_range.2 (by omega), hjoin'.symm⟩
            simp only [hjndef, this, ↓reduceIte]
          have hSqβ : wideLam Sq v = lam (q + 1) := rfl
          obtain ⟨hS1, hS2⟩ := passDiagPath_obs_root Sq hRSq hv0.le z
          rw [hSqβ] at hS1 hS2
          obtain ⟨hA1, hA2⟩ := hA (q + 1) (by omega) (by omega) z
          have hw1 := hlam1 (q + 1)
          have h4 := (hJP (lam (q + 1)) hw1).1 z
          have h5 : (lam (q + 1)) ^ (-(0.015 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hw1 (by norm_num)
          have hpX : p (q + 1) (lam (q + 1)) z =
              (passiveN (X (q + 1)).C (lam (q + 1)) z z).re /
                ((X (q + 1)).m * (X (q + 1)).mass z) := by
            simp only [hpdef]
            rw [hZq1]
          have h6 : p (q + 1) (lam (q + 1)) z ≤
              (1 + ξ) * ((passiveN Sq.C (lam (q + 1)) z z).re / (Sq.m * Sq.mass z)) + ξ := by
            rw [hpX]
            have h7 := (le_abs_self _).trans h4
            have h8 := mul_le_mul_of_nonneg_left h5 hξ0.le
            have h9 : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (q + 1) = X (q + 1) := rfl
            rw [h9] at h7
            linarith
          have h10 := pc_log_jump hS2 hA2 hξ0.le h6
          have e2 : (passDiagCaps_obs v Sq z z).re = Real.log
              ((passiveN Sq.C (lam (q + 1)) z z).re / (Sq.m * Sq.mass z) + 0.01) := by
            rw [hS1, Complex.ofReal_re]
          rw [hA1, hjnq]
          linarith
      · have e : q = i := by omega
        have hJJ' : J' = J := by
          rw [← hJJ q J' h1 h2, e, hJJ i J hJi hiJ]
        have e1 : Z (q + 1) = Sq := by
          have h4 : νq' = ν' := by
            have h5 : νq = ν := by
              rw [e] at hνq
              exact Option.some.inj (hνq.symm.trans hν)
            rw [e, hJJ', h5] at hstq
            exact Option.some.inj (hstq.symm.trans hstep')
          rw [e, hZS, hS', hSq, hJJ', h4, e]
        have e2 : A (q + 1) z = (passDiagCaps_obs v Sq z z).re := by
          simp only [hAdef]
          rw [e1]
        rw [e2]
        linarith [hjn0 q]
    -- the telescoping sum
    have htel : ∀ q, i' ≤ q → q ≤ i + 1 → ∀ z, A q z ≤ A i' z +
        ∑ r ∈ Finset.Ico i' q,
          (h r * (c r * Real.sqrt (M r) + err) + (Nz r z).re + (Qz r z).re + jn r) := by
      intro q hq
      induction q, hq using Nat.le_induction with
      | base => intro _ z; simp
      | succ q hq ih =>
        intro hqi z
        rw [Finset.sum_Ico_succ_top hq]
        have h1 := ih (by omega) z
        have h2 := hinc q hq (by omega) z
        linarith
    -- the martingale and second-order sums
    have hNQ : ∀ q, i' ≤ q → q ≤ i + 1 → ∀ z,
        ∑ r ∈ Finset.Ico i' q, ((Nz r z).re + (Qz r z).re) ≤
          (N : ℝ) * (𝔟 ^ (-(dExp / 1000)) + V ^ (-(4 : ℝ))) := by
      intro q _ hqi z
      have htol0 : 0 ≤ 𝔟 ^ (-(dExp / 1000)) + V ^ (-(4 : ℝ)) :=
        add_nonneg (Real.rpow_nonneg h𝔟0.le _) (Real.rpow_nonneg hV0.le _)
      have hqk : min q (k (j + 1)) = q := min_eq_left (by omega)
      have hsplit := pc_split k hk (fun r => (Nz r z).re + (Qz r z).re) (a := i') (b := q)
        hi'0 (j + 1)
      rw [hqk] at hsplit
      rw [← hsplit]
      refine le_trans (Finset.sum_le_card_nsmul (Finset.range (j + 1)) _
        (𝔟 ^ (-(dExp / 1000)) + V ^ (-(4 : ℝ))) fun J' hJ' => ?_) ?_
      swap
      · rw [Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j + 1 ≤ N by omega)) htol0
      have hJ'j : J' ≤ j := by
        have := Finset.mem_range.1 hJ'
        omega
      set a := max i' (k J') with ha
      set b := min q (k (J' + 1)) with hb
      rcases le_or_gt b a with hab | hab
      · rw [Finset.Ico_eq_empty (not_lt.2 hab), Finset.sum_empty]
        exact htol0
      have hmemF : ∀ r ∈ Finset.Ico a b, JJ r = J' := by
        intro r hr
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr
        exact hJJ r J' (by omega) (by omega)
      have hkJa : k J' ≤ a := le_max_right _ _
      have hbstop : b ≤ k J' + stageStop (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω) k J' := by
        have h3 := (stepTestProb_lt_stop_iff (passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω) k J'
          (r := b - 1 - k J') (by omega)).2 fun r' hr' => hstop _
          (le_trans (hk.monotone (Nat.zero_le J')) (Nat.le_add_right _ _)) (by omega)
        omega
      have hmem := passDiagTests_list_mem_of (l := l) he0 he
      have h1 := (htests J' hJ'j).2.1 _ hmem a b hkJa hab.le hbstop
      have h2 := (htests J' hJ'j).2.2 _ hmem a b hkJa hab.le hbstop z z
      have eN : ∑ r ∈ Finset.Ico a b, (Nz r z).re =
          (gridPrimitive g (1 / 𝔪) (F J') ω a b z z).re := by
        unfold gridPrimitive
        rw [Matrix.sum_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [hNz, hmemF r hr, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, of_apply]
      have eQ : ∑ r ∈ Finset.Ico a b, (Qz r z).re = (∑ r ∈ Finset.Ico a b,
          ((g.stepVarN (1 / 𝔪) r / 2 : ℝ) : ℂ) *
            ((fun y => ((drawAt ω r y : ℝ) : ℂ)) ⬝ᵥ
                (stageHess (F J' r) (gridX g (1 / 𝔪) r ω) z z *ᵥ
                  fun y => ((drawAt ω r y : ℝ) : ℂ)) -
              (stageHess (F J' r) (gridX g (1 / 𝔪) r ω) z z).trace)).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [hQz, hmemF r hr]
      rw [Finset.sum_add_distrib, eN, eQ]
      refine add_le_add ?_ ((Complex.re_le_norm _).trans h2)
      exact (Complex.re_le_norm _).trans ((rowNode_entry_le_opNorm _ z z).trans h1)
    have hjsum : ∀ q, ∑ r ∈ Finset.Ico i' q, jn r ≤ ((j : ℝ) + 2) * (100 * ξ) := by
      intro q
      classical
      have e1 : ∑ r ∈ Finset.Ico i' q, jn r = ((Finset.Ico i' q).filter
          fun r => r + 1 ∈ (Finset.range (j + 2)).image k).card * (100 * ξ) := by
        simp only [hjndef]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have e2 : ((Finset.Ico i' q).filter
          fun r => r + 1 ∈ (Finset.range (j + 2)).image k).card ≤ j + 2 := by
        have e3 : ((Finset.Ico i' q).filter
            fun r => r + 1 ∈ (Finset.range (j + 2)).image k).card ≤
            ((Finset.range (j + 2)).image k).card :=
          Finset.card_le_card_of_injOn (fun r => r + 1) (fun r hr => (Finset.mem_filter.1 hr).2)
            (fun r _ r' _ h => Nat.succ_injective h)
        exact e3.trans (Finset.card_image_le.trans_eq (Finset.card_range (j + 2)))
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast e2
    -- the total error
    set δ : ℝ := 60 * Λ * err + (N : ℝ) * (𝔟 ^ (-(dExp / 1000)) + V ^ (-(4 : ℝ))) +
      ((N : ℝ) + 1) * (100 * ξ) with hδdef
    have hδ0 : 0 ≤ δ := by
      have h1 : 0 ≤ 𝔟 ^ (-(dExp / 1000)) := Real.rpow_nonneg h𝔟0.le _
      have h2 : 0 ≤ V ^ (-(4 : ℝ)) := Real.rpow_nonneg hV0.le _
      positivity
    have hδ : δ ≤ 1 / 100 := by
      have hdrift : 60 * Λ * (Cst * passDiagNode_err 𝔟 P2 (𝔟 ^ (-(dExp / 12)))) ≤ 1 / 400 := by
        obtain ⟨-, h1⟩ := hdr 𝔟 h𝔟0 h𝔪𝔟
        set η := 𝔟 ^ (-(dExp / 12)) with hη
        set u := 𝔟 ^ (-(dExp / 180)) with hu
        have hu0 : 0 < u := Real.rpow_pos_of_pos h𝔟0 _
        have hη0 : 0 < η := Real.rpow_pos_of_pos h𝔟0 _
        have hηu : η ≤ u := Real.rpow_le_rpow_of_exponent_le h𝔟1 (by linarith)
        have hsη : Real.sqrt η ≤ u := by
          rw [Real.sqrt_eq_rpow, hη, ← Real.rpow_mul h𝔟0.le]
          exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by linarith)
        have hη15 : η ^ (1 / 15 : ℝ) = u := by
          rw [hη, ← Real.rpow_mul h𝔟0.le, hu]
          congr 1
          ring
        have herrle : passDiagNode_err 𝔟 P2 η ≤ (1 + Real.log 𝔟) * (W * u) := by
          unfold passDiagNode_err
          rw [Real.sqrt_mul hη0.le, hη15]
          have h2 : Real.sqrt η * Real.sqrt P2 ≤ u * Real.sqrt P2 :=
            mul_le_mul_of_nonneg_right hsη (Real.sqrt_nonneg _)
          have h3 : (1 + Real.log 𝔟) * Real.sqrt η ≤ (1 + Real.log 𝔟) * u :=
            mul_le_mul_of_nonneg_left hsη (by linarith)
          have h4 : u * Real.sqrt P2 + u + P2 ^ 3 * u ≤
              (1 + Real.log 𝔟) * (u * Real.sqrt P2 + u + P2 ^ 3 * u) := by
            refine le_mul_of_one_le_left ?_ (by linarith)
            have := Real.sqrt_nonneg P2
            positivity
          have h5 : (1 + Real.log 𝔟) * (W * u) =
              (1 + Real.log 𝔟) * u + (1 + Real.log 𝔟) * (u * Real.sqrt P2 + u + P2 ^ 3 * u) := by
            rw [hW]
            ring
          rw [h5]
          linarith
        have h6 : 60 * Λ * (Cst * passDiagNode_err 𝔟 P2 η) ≤
            60 * (Ab * (1 + Real.log 𝔟)) * (Cst * ((1 + Real.log 𝔟) * (W * u))) := by
          have h7 : 0 ≤ passDiagNode_err 𝔟 P2 η := by
            unfold passDiagNode_err
            have h8 : 0 ≤ η ^ (1 / 15 : ℝ) := Real.rpow_nonneg hη0.le _
            have h9 := Real.sqrt_nonneg η
            have h10 := Real.sqrt_nonneg (η * P2)
            have h11 := mul_nonneg (pow_nonneg hP20 3) h8
            have h12 := mul_nonneg (show 0 ≤ 1 + Real.log 𝔟 by linarith) h9
            linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left hΛb (by norm_num))
            (mul_le_mul_of_nonneg_left herrle hCst.le) (mul_nonneg hCst.le h7)
            (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith)))
        refine h6.trans (le_trans (le_of_eq ?_) h1)
        ring
      have hrem : 60 * Λ * (2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ)) ≤ 1 / 400 := by
        have h1 : g.mesh ^ (1 / 4 : ℝ) ≤ V ^ (-(A₁ + 2)) := by
          refine (Real.rpow_le_rpow hmesh0 hmesh (by norm_num)).trans ?_
          rw [← Real.rpow_mul hV0.le]
          refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
          have := (le_max_left _ _).trans hAg
          linarith
        have h2 : V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) ≤ (V ^ 2)⁻¹ := by
          refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hV0.le _)).trans (le_of_eq ?_)
          rw [← Real.rpow_add hV0, show A₁ + -(A₁ + 2) = -((2 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg hV0.le, Real.rpow_natCast]
        have h3 : Λ ≤ V := (Real.log_le_self h𝔪0.le).trans h𝔪V
        have h4 : 60 * Λ * (2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ)) ≤
            120 * C₁ * V * (V ^ 2)⁻¹ := by
          have h5 : 0 ≤ C₁ := by linarith
          have h6 : 0 ≤ V ^ A₁ * g.mesh ^ (1 / 4 : ℝ) :=
            mul_nonneg (Real.rpow_nonneg hV0.le _) (Real.rpow_nonneg hmesh0 _)
          have h7 := mul_le_mul h3 h2 h6 hV0.le
          have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 120 * C₁ by linarith)
          linear_combination h8
        refine h4.trans ?_
        have e1 : 120 * C₁ * V * (V ^ 2)⁻¹ = 120 * C₁ / V := by
          field_simp
        rw [e1, div_le_iff₀ hV0]
        linarith [h𝔪C.trans h𝔪V]
      have htolS : (N : ℝ) * 𝔟 ^ (-(dExp / 1000)) ≤ 1 / 800 := by
        obtain ⟨-, h1⟩ := htolD 𝔟 h𝔟0 h𝔪𝔟
        have h2 : (N : ℝ) ≤ 60 * Ab / L₀ * (1 + Real.log 𝔟) ^ 2 := by
          refine hNle.trans ?_
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ hL₀.le
          have h3 : 1 + Real.log 𝔟 ≤ (1 + Real.log 𝔟) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
          have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ Ab by linarith)
          linarith
        exact (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h𝔟0.le _)).trans h1
      have htolχ : (N : ℝ) * V ^ (-(4 : ℝ)) ≤ 1 / 800 := by
        have h1 : (N : ℝ) ≤ 60 / L₀ * V := by
          refine hNle.trans ?_
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ hL₀.le
          exact mul_le_mul_of_nonneg_left ((Real.log_le_self h𝔪0.le).trans h𝔪V) (by norm_num)
        have h2 : V ^ (-(4 : ℝ)) ≤ (V ^ 2)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg hV0.le]
          exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
        refine (mul_le_mul h1 h2 (Real.rpow_nonneg hV0.le _)
          (mul_nonneg (div_nonneg (by norm_num) hL₀.le) hV0.le)).trans ?_
        have e1 : 60 / L₀ * V * (V ^ 2)⁻¹ = 60 / L₀ / V := by
          field_simp
        rw [e1, div_le_iff₀ hV0, div_le_iff₀ hL₀]
        have h3 := h𝔪L.trans h𝔪V
        rw [div_le_iff₀ hL₀] at h3
        linarith
      have hjoin : ((N : ℝ) + 1) * (100 * ξ) ≤ 1 / 400 := by
        obtain ⟨-, h1⟩ := hjn 𝔟 h𝔟0 h𝔪𝔟
        have h2 : (N : ℝ) + 1 ≤ (60 * Ab / L₀ + 1) * (1 + Real.log 𝔟) ^ 2 := by
          have h3 : (N : ℝ) ≤ 60 * Ab / L₀ * (1 + Real.log 𝔟) ^ 2 := by
            refine hNle.trans ?_
            rw [div_mul_eq_mul_div]
            refine div_le_div_of_nonneg_right ?_ hL₀.le
            have h4 : 1 + Real.log 𝔟 ≤ (1 + Real.log 𝔟) ^ 2 :=
              le_self_pow₀ (by linarith) two_ne_zero
            have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ Ab by linarith)
            linarith
          linarith
        have h6 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 100 * ξ by positivity)
        refine h6.trans (le_trans (le_of_eq ?_) h1)
        ring
      have e1 : δ = 60 * Λ * (Cst * passDiagNode_err 𝔟 P2 (𝔟 ^ (-(dExp / 12)))) +
          60 * Λ * (2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ)) +
          ((N : ℝ) * 𝔟 ^ (-(dExp / 1000)) + (N : ℝ) * V ^ (-(4 : ℝ))) +
          ((N : ℝ) + 1) * (100 * ξ) := by
        simp only [hδdef, herr]
        ring
      rw [e1]
      linarith
    -- the comparison
    have hsumh : ∀ q, i' ≤ q → ∑ r ∈ Finset.Ico i' q, h r = gridTime g q - gridTime g i' := by
      intro q hq
      exact Finset.sum_Ico_sub (fun r => gridTime g r) hq
    have hMbound : ∀ q, i' ≤ q → q ≤ i + 1 → M q ≤ M i' * Real.exp δ *
        Real.exp (∑ r ∈ Finset.Ico i' q, h r * c r * Real.sqrt (M r)) := by
      intro q hq hqi
      refine Finset.sup'_le _ _ fun z _ => ?_
      rw [← hexpA q (hi'0.trans hq) hqi z]
      have h1 := htel q hq hqi z
      have h2 : ∑ r ∈ Finset.Ico i' q,
          (h r * (c r * Real.sqrt (M r) + err) + (Nz r z).re + (Qz r z).re + jn r) =
          (∑ r ∈ Finset.Ico i' q, h r * c r * Real.sqrt (M r)) +
            (∑ r ∈ Finset.Ico i' q, h r) * err +
            (∑ r ∈ Finset.Ico i' q, ((Nz r z).re + (Qz r z).re)) +
            ∑ r ∈ Finset.Ico i' q, jn r := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      have h3 : (∑ r ∈ Finset.Ico i' q, h r) * err ≤ 60 * Λ * err := by
        refine mul_le_mul_of_nonneg_right ?_ herr0
        rw [hsumh q hq]
        have h4 := (htime q (hi'0.trans hq) (by omega)).2
        have h5 := stb_time_nonneg g i'
        linarith
      have h6 := hNQ q hq hqi z
      have h7 : ∑ r ∈ Finset.Ico i' q, jn r ≤ ((N : ℝ) + 1) * (100 * ξ) := by
        refine (hjsum q).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
        linarith
      have h8 : A q z ≤ A i' z + δ + ∑ r ∈ Finset.Ico i' q, h r * c r * Real.sqrt (M r) := by
        rw [h2] at h1
        simp only [hδdef]
        linarith
      refine (Real.exp_le_exp.2 h8).trans ?_
      rw [Real.exp_add, Real.exp_add, hexpA i' hi'0 (by omega) z]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hMle i' z) (Real.exp_pos _).le) (Real.exp_pos _).le
    -- the start of the comparison
    have hMi' : M i' ≤ Ca + 2.11 ∧ M i' / lam i' ≤ 0.86 := by
      have hzroot := hnodeAt i' hi'0 hi'i
      obtain ⟨R, hRh, hC, ha, hp1⟩ := hR i' hi'0 (by omega)
      have hQ : ∀ z, (((Z i').C * (Z i').C) z z).re ≤ 0.6 * ((Z i').m * (Z i').mass z) := by
        intro z
        have h1 := (pc_root (Z i') (hZroot i' hi'0 (by omega))).2.2.2 z
        refine h1 ?_
        rw [hZX i' hi'i]
        exact hzroot.2.2.2.2 z
      have hratio : ∀ z, (p i' (lam i') z + 0.01) / lam i' ≤ 0.86 := by
        intro z
        have h1 := passDiagBase_N1sq_lower R hRh _ hC (fun z => (Z i').m * (Z i').mass z) z (hp1 z)
          (hQ z)
        exact passDiagBase_F_ratio R hRh _ hC (fun z => (Z i').m * (Z i').mass z) z (ha z) (hp1 z)
          h1 hi'2
      have hlam0 : 0 < lam i' := lt_of_lt_of_le one_pos (hlam1 i')
      refine ⟨Finset.sup'_le _ _ fun z _ => ?_, ?_⟩
      swap
      · rw [div_le_iff₀ hlam0]
        refine Finset.sup'_le _ _ fun z _ => ?_
        exact (div_le_iff₀ hlam0).1 (hratio z)
      rcases eq_or_lt_of_le hi'0 with h0 | h0
      · obtain ⟨Aj, hJP⟩ := hjumps 0 (Nat.zero_le j)
        have h1 := (hJP (lam i') (hlam1 i')).1 z
        have h2 := hstart (lam i') (hlam1 i') z
        have h3 : (lam i') ^ (-(0.015 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (hlam1 i') (by norm_num)
        have h4 : p i' (lam i') z =
            (passiveN (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k 0)).C (lam i') z z).re /
              ((stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k 0)).m *
                (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k 0)).mass z) := by
          simp only [hpdef]
          rw [hZX i' hi'i, ← h0]
        have h5 := (le_abs_self _).trans h1
        rw [← h4] at h5
        have h6 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hξ0.le
        have h7 : ξ * (Ca + 1) ≤ 1 / 1000 := hξC
        linarith
      · have h1 : k 0 ≤ i' - 1 := by omega
        have h2 := hi'min (i' - 1) (by omega) h1
        have h3 := hjump2 (i' - 1) h2
        rw [show i' - 1 + 1 = i' by omega] at h3
        have h4 := hpw i' hi'0 (by omega) (lam i') (hlam1 i') z
        linarith
    -- the closing lemma
    set nn : ℕ := i + 1 - i' with hnn
    set ωs : ℕ → ℝ := fun t => lam (min (i' + t) (i + 1)) with hωs
    set hs' : ℕ → ℝ := fun t => if t < nn then h (i' + t) else 0 with hhs
    set Fs : ℕ → ℝ := fun t => M (min (i' + t) (i + 1)) with hFs
    have hmin : ∀ t ≤ nn, min (i' + t) (i + 1) = i' + t := fun t ht => min_eq_left (by omega)
    have hFs0 : Fs 0 = M i' := by
      simp only [hFs, add_zero]
      rw [min_eq_left (by omega)]
    have hωs0 : ωs 0 = lam i' := by
      simp only [hωs, add_zero]
      rw [min_eq_left (by omega)]
    have hstepω : ∀ t, ωs t + hs' t * (ωs t - 1) ≤ ωs (t + 1) := by
      intro t
      rcases Nat.lt_or_ge t nn with ht | ht
      · have e1 := hmin t ht.le
        have e2 := hmin (t + 1) ht
        simp only [hωs, hhs, ht, ↓reduceIte, e1, e2]
        rw [show i' + (t + 1) = i' + t + 1 by ring]
        have h1 := hgrow (i' + t)
        have h2 := Real.add_one_le_exp (gridTime g (i' + t + 1) - gridTime g (i' + t))
        have h3 : 0 ≤ lam (i' + t) - 1 := by linarith [hlam1 (i' + t)]
        have h4 := mul_le_mul_of_nonneg_left h2 h3
        have h5 : h (i' + t) = gridTime g (i' + t + 1) - gridTime g (i' + t) := rfl
        rw [h5]
        linarith
      · have h1 : ¬ t < nn := not_lt.2 ht
        have e1 : min (i' + t) (i + 1) = i + 1 := min_eq_right (by omega)
        have e2 : min (i' + (t + 1)) (i + 1) = i + 1 := min_eq_right (by omega)
        simp only [hωs, hhs, h1, ↓reduceIte, e1, e2, zero_mul, add_zero, le_refl]
    have hupω : ∀ t, ωs (t + 1) ≤ Real.exp g.mesh * ωs t := by
      intro t
      have hE1 := Real.one_le_exp hmesh0
      rcases Nat.lt_or_ge t nn with ht | ht
      · have e1 := hmin t ht.le
        have e2 := hmin (t + 1) ht
        simp only [hωs, e1, e2]
        rw [show i' + (t + 1) = i' + t + 1 by ring]
        have h1 := hgrow (i' + t)
        have h2 : Real.exp (gridTime g (i' + t + 1) - gridTime g (i' + t)) ≤ Real.exp g.mesh :=
          Real.exp_le_exp.2 (passDiagPath_time_step g _).2
        have h3 : 0 ≤ lam (i' + t) - 1 := by linarith [hlam1 (i' + t)]
        have h4 := mul_le_mul_of_nonneg_left h2 h3
        linarith
      · have e1 : min (i' + t) (i + 1) = i + 1 := min_eq_right (by omega)
        have e2 : min (i' + (t + 1)) (i + 1) = i + 1 := min_eq_right (by omega)
        simp only [hωs, e1, e2]
        exact le_mul_of_one_le_left (le_trans zero_le_one (hlam1 _)) hE1
    have hF : ∀ t ≤ nn, Fs t ≤ Fs 0 * Real.exp δ * Real.exp (∑ r ∈ Finset.range t,
        hs' r * (ωs r - 1) / (ωs r * Real.sqrt (ωs r)) * Real.sqrt (Fs r)) := by
      intro t ht
      have h1 := hMbound (i' + t) (Nat.le_add_right _ _) (by omega)
      have h2 : ∑ r ∈ Finset.Ico i' (i' + t), h r * c r * Real.sqrt (M r) =
          ∑ r ∈ Finset.range t, hs' r * (ωs r - 1) / (ωs r * Real.sqrt (ωs r)) *
            Real.sqrt (Fs r) := by
        rw [Finset.sum_Ico_eq_sum_range, show i' + t - i' = t by omega]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' : r < nn := lt_of_lt_of_le (Finset.mem_range.1 hr) ht
        simp only [hωs, hhs, hFs, hr', ↓reduceIte, hmin r hr'.le, hcdef]
        ring
      rw [h2, ← hFs0] at h1
      have e1 : Fs t = M (i' + t) := by
        simp only [hFs, hmin t ht]
      rw [e1]
      exact h1
    have hclose := passDiagBase_close_numeric ωs hs' Fs g.mesh δ nn
      (by rw [hFs0]; exact hM0 i' hi'0 (by omega)) (fun t => hlam1 _)
      (fun t => by
        simp only [hhs]
        split_ifs
        · exact hh0 _
        · exact le_rfl)
      hstepω hupω hmesh0 hmesh6 hδ0 hδ (by rw [hFs0, hωs0]; exact hMi'.2) hF nn le_rfl
    have e1 : Fs nn = M (i + 1) := by
      simp only [hFs, hmin nn le_rfl]
      rw [show i' + nn = i + 1 by omega]
    rw [e1, hFs0] at hclose
    have h1 := hMle (i + 1) x
    have h2 := hMi'.1
    linarith
  -- every width
  obtain ⟨R, hRh, hC, ha, hp1⟩ := hR (i + 1) (by omega) le_rfl
  rw [hZS] at hC ha hp1
  intro w hw x
  have hroot := pc_root S' hRS
  have hβ := hroot.1
  have he0 : (2 : ℝ) ^ passDiagTests_low 𝔪 ≤ S'.β := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : (2 : ℝ) ^ passDiagTests_low 𝔪 ≤ (𝔪 ^ (62 : ℕ))⁻¹ := by
      have e62 : 𝔪 ^ (62 : ℕ) = Real.exp (((62 : ℕ) : ℝ) * Λ) := by
        rw [Real.exp_natCast_mul, hΛ, Real.exp_log h𝔪0]
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos two_pos, e62, ← Real.exp_neg]
      refine Real.exp_le_exp.2 ?_
      have h2 : 124 * Λ ≤ (⌈124 * Λ⌉ : ℝ) := Int.le_ceil _
      have h3 : ((passDiagTests_low 𝔪 : ℤ) : ℝ) = -(⌈124 * Λ⌉ : ℝ) := by
        unfold passDiagTests_low
        push_cast
        rfl
      rw [h3]
      have h4 := mul_le_mul h2 hlog2 (by norm_num) (le_trans (by positivity) h2)
      push_cast
      linarith
    refine h1.trans ?_
    have hSβ : S'.β = m.im ^ 2 * (1 / 𝔪 * Real.exp (-gridTime g (i + 1))) := rfl
    have ht := (htime (i + 1) (by omega) (by omega)).2
    have h5 : (𝔪 ^ (60 : ℕ))⁻¹ ≤ Real.exp (-gridTime g (i + 1)) := by
      rw [Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.2 ht).trans (le_of_eq ?_))
      rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, hΛ,
        Real.exp_log h𝔪0]
    have h6 : (𝔪 : ℝ)⁻¹ ≤ m.im ^ 2 := by
      have h7 : c₀ ^ 2 ≤ m.im ^ 2 := pow_le_pow_left₀ hc₀.le hYlo 2
      refine le_trans ?_ h7
      rw [inv_le_comm₀ h𝔪0 (pow_pos hc₀ 2), ← one_div]
      exact h𝔪c
    rw [hSβ, one_div]
    have e2 : (𝔪 ^ (62 : ℕ))⁻¹ = 𝔪⁻¹ * (𝔪⁻¹ * (𝔪 ^ (60 : ℕ))⁻¹) := by
      rw [show 62 = 1 + (1 + 60) from rfl, pow_add, pow_add, pow_one, mul_inv, mul_inv]
    rw [e2]
    exact mul_le_mul h6 (mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 h𝔪0.le))
      (by positivity) (sq_nonneg _)
  have hQfin : 1 / ((1 + (2 : ℝ) ^ ((0 : ℤ) + 1) / S'.β) * (S'.m * S'.mass x)) ≤ 2 := by
    have hyx := hy' x
    have e1 : (1 + (2 : ℝ) ^ ((0 : ℤ) + 1) / S'.β) * (S'.m * S'.mass x) =
        (S'.β + 2) * S'.y x ^ 2 := by
      rw [hroot.2.2.1 x, zero_add, zpow_one]
      field_simp
    have h1 : 1 / 4 ≤ S'.y x ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hyx 2
      exact le_trans (by norm_num) this
    have h2 : 1 / 2 ≤ (S'.β + 2) * S'.y x ^ 2 := by
      have := mul_le_mul (show (2 : ℝ) ≤ S'.β + 2 by linarith) h1 (by norm_num)
        (by linarith : (0 : ℝ) ≤ S'.β + 2)
      linarith
    rw [e1, div_le_iff₀ (lt_of_lt_of_le (by norm_num) h2)]
    linarith
  have hall := passDiagBase_all_widths R hRh S'.C hC (fun z => S'.m * S'.mass z) x (ha x) (hp1 x)
    S'.β (220 * (Ca + 2.11)) 2 (passDiagTests_low 𝔪) 0 hβ he0 (fun e he1 he2 => by
      have h1 := hshift e he1 he2 x
      simp only [hpdef] at h1
      rw [hZS] at h1
      exact h1) hQfin hw
  refine hall.trans (max_le (max_le (by linarith) (by linarith)) (by linarith))

end Anderson2D.Stage
