module

public import Anderson2D.Inner.LastExchange
public import Anderson2D.ListTests.Frames
public import Anderson2D.Trans.Host
public import Anderson2D.Trans.Rows

/-!
# Tools for the tests of a round

The scalar bounds of a round, the residuals of a component, the exchange of two increments of the
grid with a gap between them, the frames on a path, and the data frozen at one realization, for
the measure (34.15) [trn:section] of a failure section.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.Transmission Anderson2D.PathWarm
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-! ### Measurability -/

/-- An event which for each value of a finite measurable function is a measurable event. -/
theorem diag_fin_meas {Ω β : Type*} [MeasurableSpace Ω] [Finite β] {f : Ω → β}
    (hf : ∀ b, MeasurableSet {ω | f ω = b}) {p : Ω → Prop}
    (hp : ∀ ω₀, ∃ E, MeasurableSet E ∧ ∀ ω, f ω = f ω₀ → (p ω ↔ ω ∈ E)) :
    MeasurableSet {ω | p ω} := by
  classical
  have h : ∀ b, MeasurableSet {ω | f ω = b ∧ p ω} := by
    intro b
    by_cases hb : ∃ ω₀, f ω₀ = b
    · obtain ⟨ω₀, rfl⟩ := hb
      obtain ⟨E, hE, hpE⟩ := hp ω₀
      have e : {ω | f ω = f ω₀ ∧ p ω} = {ω | f ω = f ω₀} ∩ E := by
        ext ω
        exact and_congr_right (hpE ω)
      rw [e]
      exact (hf _).inter hE
    · have e : {ω | f ω = b ∧ p ω} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => hb ⟨ω, hω.1⟩
      rw [e]
      exact MeasurableSet.empty
  have e : {ω | p ω} = ⋃ b, {ω | f ω = b ∧ p ω} := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iUnion h

/-- `B_G^F` of a measurable family of states of constant width is measurable. -/
theorem diag_bF_meas {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} [NeZero L]
    {d : Ω → RespData L} (β₀ : ℝ) (hG : Measurable fun ω => (d ω).G)
    (hν : Measurable fun ω => (d ω).ν) (hβ : ∀ ω, (d ω).β = β₀) {N : ℕ} (e : Fin N → Site L) :
    Measurable fun ω => bF (d ω) e := by
  have h1 : Measurable fun ω => Rmat (d ω) := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    unfold Rmat
    by_cases hab : a = b
    · subst hab
      simp only [diagonal_apply_eq, hβ]
      have h2 : Measurable fun ω => (d ω).y a :=
        Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
      exact Complex.measurable_ofReal.comp (h2.const_mul β₀).sqrt
    · simp only [diagonal_apply_ne _ hab]
      exact measurable_const
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [bF, submatrix_apply, Matrix.mul_apply, id]
  exact Finset.measurable_sum _ fun z _ => (Finset.measurable_sum _ fun w _ =>
    h1.eval_matrix.mul hG.eval_matrix).mul_const _

/-! ### The scalar bounds -/

/-- `D^x = M^{x/10^4}` for `M ≥ 0`. -/
theorem diag_dPow {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]
  congr 1
  ring

/-- The scalar bounds of one round at the size `M`: `R` and `k₀` against the thresholds of the
failure section, the logarithms of the sizes, the budget `𝓗`, the floor `ℓ` and the rank `r`
against `R` and `k₀R`, the scales of the exact equation at `θ = τ_s`, `T = t_s`, and the union over
sites and candidates. Here `m` is the number of sites of a path. -/
structure diag_Num (D₂ H₃ Cx ε₀ c₄ CF R₀ : ℝ) (n₀ : ℕ) (M K p lZ R τ T HH l r : ℝ) (k₀ m : ℕ) :
    Prop where
  /-- `M ≥ 1`. -/
  one : 1 ≤ M
  /-- `Λ ≥ 1`. -/
  log : 1 ≤ Real.log M
  /-- `K ≥ 1`. -/
  mass : 1 ≤ K
  /-- `K ≤ M²`. -/
  sqK : K ≤ M ^ (2 : ℝ)
  /-- `log K ≤ 2Λ`. -/
  logK : Real.log K ≤ 2 * Real.log M
  /-- `R` is above the threshold. -/
  largeR : R₀ ≤ R ∧ 4 ≤ R ∧ R ≤ M
  /-- `k₀` is above the threshold. -/
  largek : n₀ ≤ k₀ ∧ 1 ≤ k₀
  /-- `0 < τ_s ≤ 1`. -/
  tau : 0 < τ ∧ τ ≤ 1
  /-- `R = τ_sT/1000`. -/
  scale : R = τ * T / 1000
  /-- `log Z` is above the logarithms of the sizes. -/
  sizes : (D₂ + 18) * Real.log M ≤ lZ
  /-- The entries and the sizes on the scale `R`. -/
  cap : lZ + (D₂ + 18) * Real.log M ≤ ε₀ * R
  /-- The deviation `σ` against `e^{−20R}`. -/
  dev : (2 * D₂ + 130) * Real.log M ≤ 20 * R
  /-- The number of families of sites. -/
  count : m * ((D₂ + 7) * Real.log M) ≤ ε₀ * k₀ * R
  /-- The exterior budget. -/
  budget : 0 ≤ HH ∧ (HH + 1) * ((4 * D₂ + 141) * Real.log M) ≤ ε₀ * k₀ * R
  /-- The floor. -/
  floor : 0 ≤ l ∧
    (1 + (lZ + (2 * D₂ + 30) * Real.log M) + l) * ((4 * D₂ + 141) * Real.log M) ≤ ε₀ * R
  /-- The low rank part. -/
  rank : 300 * (r + 1) ≤ k₀
  /-- The scale of the exact equation. -/
  exact : Cx * (2 * lZ) ≤ τ * T
  /-- The volume against the time. -/
  vol : p ≤ Real.exp T ∧ 1 ≤ p
  /-- The range of the reference matrix. -/
  hop : K ^ (2 * D₂) ≤ Real.exp (T / 8)
  /-- The number of sites of a buffer. -/
  sites : M ^ D₂ * (H₃ * p + H₃ * p) * (2 * M ^ 2 + 1) ^ 2 + 1 ≤ M ^ (D₂ + 6)
  /-- The norm of a change. -/
  change : 2 * M ^ D₂ * (H₃ * p) ≤ M ^ (D₂ + 2)
  /-- The union bound. -/
  union : (CF + 62) * p + Real.log 2 ≤ c₄ * k₀ * R ∧ (CF + 62) * p + Real.log 2 ≤ R ^ 2 / 4

/-- A larger constant in the range of the volumes. -/
theorem diag_range {C B M K p : ℝ} (hC : 0 < C) (hCB : C ≤ B) (h : TrnRange C M K p) :
    0 < M ∧ 0 < K ∧ TrnRange B M K p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hM0 : 0 < M := by
    by_contra hM
    have h6 : C * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC.le (not_lt.1 hM)
    linarith
  have hq : 0 < M / Real.log M := div_pos hM0 (by linarith)
  have hK : 0 < K := by
    by_contra hK
    nlinarith
  exact ⟨hM0, hK, h1, h2.trans (by gcongr), h3.trans (by gcongr), h4, h5.trans (by gcongr)⟩

/-- `D^x ≥ 0` for `M ≥ 0`. -/
theorem diag_dPow_nonneg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : 0 ≤ dPow M x := by
  rw [diag_dPow hM]
  exact Real.rpow_nonneg hM _

/-- The rank bound of a component: `D^{.000016}U_* = MD^{−1.2+.000016}`. -/
theorem diag_rank_eq {M : ℝ} (hM : 0 < M) : dPow M (16 / 1000000) * termU M =
    M * dPow M (-(12 / 10) + 16 / 1000000) := by
  unfold termU
  rw [diag_dPow hM.le, diag_dPow hM.le, diag_dPow hM.le, mul_left_comm, ← Real.rpow_add hM]
  congr 2
  ring

/-- The number of sites of a buffer and the norm of a change at large `M`. -/
theorem diag_sizes {M D₂ H₃ C p : ℝ} (hM1 : 1 ≤ M) (hMs : 18 * H₃ * C + 1 ≤ M) (hC : 1 ≤ C)
    (hD : 10 ≤ D₂) (hH0 : 0 ≤ H₃) (hp1 : 1 ≤ p) (hpM : p ≤ C * M) :
    M ^ D₂ * (H₃ * p + H₃ * p) * (2 * M ^ 2 + 1) ^ 2 + 1 ≤ M ^ (D₂ + 6) ∧
      2 * M ^ D₂ * (H₃ * p) ≤ M ^ (D₂ + 2) := by
  have hM0 : 0 < M := by linarith
  have hP : 0 < M ^ D₂ := Real.rpow_pos_of_pos hM0 _
  constructor
  · have h1 : (2 * M ^ 2 + 1) ^ 2 ≤ 9 * M ^ 4 := by
      have h2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
      calc (2 * M ^ 2 + 1) ^ 2 ≤ (3 * M ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith only [h2]) 2
        _ = 9 * M ^ 4 := by ring
    have h2 : M ^ (D₂ + 6) = M ^ D₂ * (M * M ^ 5) := by
      rw [Real.rpow_add hM0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have h3 : 1 ≤ M ^ D₂ * M ^ 5 :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hM1 (by linarith)) (one_le_pow₀ hM1)
    have h4 : H₃ * p ≤ H₃ * (C * M) := mul_le_mul_of_nonneg_left hpM hH0
    have h5 : 0 ≤ H₃ * p := mul_nonneg hH0 (by linarith)
    calc M ^ D₂ * (H₃ * p + H₃ * p) * (2 * M ^ 2 + 1) ^ 2 + 1
        ≤ M ^ D₂ * (H₃ * (C * M) + H₃ * (C * M)) * (9 * M ^ 4) + M ^ D₂ * M ^ 5 := by gcongr
      _ = (18 * H₃ * C + 1) * (M ^ D₂ * M ^ 5) := by ring
      _ ≤ M * (M ^ D₂ * M ^ 5) := mul_le_mul_of_nonneg_right hMs (by positivity)
      _ = _ := by rw [h2]; ring
  · have h2 : M ^ (D₂ + 2) = M ^ D₂ * (M * M) := by
      rw [Real.rpow_add hM0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have h4 : H₃ * p ≤ H₃ * (C * M) := mul_le_mul_of_nonneg_left hpM hH0
    have h5 : 0 ≤ H₃ * C := mul_nonneg hH0 (by linarith)
    calc 2 * M ^ D₂ * (H₃ * p) ≤ 2 * M ^ D₂ * (H₃ * (C * M)) := by gcongr
      _ = M ^ D₂ * (2 * H₃ * C * M) := by ring
      _ ≤ M ^ D₂ * (M * M) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hM0.le) hP.le
          linarith
      _ = _ := h2.symm

set_option maxHeartbeats 400000 in
-- the bounds share one choice of the constants and are proved in one declaration
/-- The scalar bounds of all rounds hold eventually, uniformly in the range of the volumes, when
`H₃` is large in terms of `D₂` and `ε₀`. -/
theorem diag_num {C₁ Rs c₃ d₁ H₃ C D₂ Cx ε₀ c₄ CF : ℝ} (R₀ : ℝ) (n₀ : ℕ) (hC₁ : 1 < C₁)
    (hRs : 1 < Rs) (hc₃ : 0 < c₃) (hd₁ : 0 < d₁) (hC : 1 ≤ C) (hD : 10 ≤ D₂)
    (hCx : 1 ≤ Cx) (hε : 0 < ε₀) (hc₄ : 0 < c₄) (hCF : 0 ≤ CF) (hHD : D₂ + 18 ≤ H₃)
    (hHε : 4 * D₂ + 141 ≤ ε₀ * H₃) :
    ∀ᶠ M in atTop, ∀ K p : ℝ, TrnRange C M K p → ∀ s : ℕ, 1 ≤ s → s ≤ 500 →
      diag_Num D₂ H₃ Cx ε₀ c₄ CF R₀ n₀ M K p (logT H₃ c₃ C₁ Rs M K s) (roundRtest c₃ C₁ Rs M s)
        (c₃ * roundA M s) (roundTime C₁ Rs M s) (trnH M)
        (roundRtest c₃ C₁ Rs M s / (H₃ * Real.log M) / 2) (dPow M (16 / 1000000) * termU M)
        (trnK0 d₁ M) (termLen M) := by
  have hH : 1 ≤ H₃ := by linarith
  have hH0 : 0 < H₃ := by linarith
  have h4d : 0 < 4 / d₁ := by positivity
  obtain ⟨B, hBdef⟩ : ∃ B, B = (H₃ + 2 * D₂ + 131) * (4 * D₂ + 141) + C + 4 / d₁ * (D₂ + 7) + CF +
    |R₀| + n₀ + 300 := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (min (ε₀ / 2) c₄) (min (1 / (32 * D₂ + 2))
    (min (1 / (2 * Cx)) (1 / c₃))) := ⟨_, rfl⟩
  have hX : H₃ + 2 * D₂ + 131 ≤ (H₃ + 2 * D₂ + 131) * (4 * D₂ + 141) :=
    le_mul_of_one_le_right (by linarith) (by linarith)
  have hY1 : 4 * D₂ + 141 ≤ (H₃ + 2 * D₂ + 131) * (4 * D₂ + 141) :=
    le_mul_of_one_le_left (by linarith) (by linarith)
  have hd7 : 0 ≤ 4 / d₁ * (D₂ + 7) := mul_nonneg h4d.le (by linarith)
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hR0a := abs_nonneg R₀
  have hBX : (H₃ + 2 * D₂ + 131) * (4 * D₂ + 141) ≤ B := by rw [hBdef]; linarith
  have hBC : C ≤ B := by rw [hBdef]; linarith
  have hBd : 4 / d₁ * (D₂ + 7) ≤ B := by rw [hBdef]; linarith
  have hBF : CF + 63 ≤ B := by rw [hBdef]; linarith
  have hBR : |R₀| + 4 ≤ B := by rw [hBdef]; linarith
  have hBn : (n₀ : ℝ) + 300 ≤ B := by rw [hBdef]; linarith
  have hB : 1 ≤ B := by linarith
  have hD32 : 0 < 32 * D₂ + 2 := by linarith
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (lt_min (by linarith) hc₄) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity)))
  have hδε : δ ≤ ε₀ / 2 := hδdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hδc : δ ≤ c₄ := hδdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hδD : (32 * D₂ + 2) * δ ≤ 1 := by
    have h1 : δ ≤ 1 / (32 * D₂ + 2) := hδdef ▸ (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ hD32, mul_comm] at h1
  have hδx : 2 * Cx * δ ≤ 1 := by
    have h1 : δ ≤ 1 / (2 * Cx) :=
      hδdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ (by positivity), mul_comm] at h1
  have hδ3 : c₃ * δ ≤ 1 := by
    have h1 : δ ≤ 1 / c₃ :=
      hδdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hc₃, mul_comm] at h1
  have hδ4 : δ ≤ 1 / 4 := by nlinarith
  filter_upwards [trn_rows hC₁ hRs hc₃ hd₁ hB hδ, eventually_ge_atTop (18 * H₃ * C + 1),
    eventually_ge_atTop C] with M hr hMs hMC K p hKp s hs1 hs2
  obtain ⟨hM0, hK0, hr'⟩ := diag_range (B := B) (by linarith) hBC hKp
  obtain ⟨hT0, ha0, haδ, -, -, r6, -, r8, r9, -, r11, r12, -, r14, -, r16, r17, -⟩ :=
    hr K p hr' s hs1 hs2
  obtain ⟨hΛ, hK1, hK2, hp1, hp2⟩ := hKp
  have hM1 : 1 ≤ M := by nlinarith [mul_nonneg hH0.le (show 0 ≤ C by linarith)]
  have hexpM : Real.exp (2 * Real.log M) = M * M := by
    rw [two_mul, Real.exp_add, Real.exp_log hM0]
  set Λ := Real.log M with hΛdef
  set T := roundTime C₁ Rs M s with hTdef
  set a := roundA M s with hadef
  set R := roundRtest c₃ C₁ Rs M s with hRdef
  have hRT : 1000 * R = c₃ * a * T := by
    rw [hRdef]
    unfold roundRtest
    ring
  have hR0 : 0 < R := by
    have : 0 < c₃ * a * T := by positivity
    linarith
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + Λ + stL c₃ C₁ Rs M s + √T + T / √K := ⟨_, rfl⟩
  have hlT : ∀ C', logT C' c₃ C₁ Rs M K s = C' * S := fun C' => by rw [hS]; rfl
  rw [hlT] at r9 ⊢
  have hst : 0 ≤ stL c₃ C₁ Rs M s := by
    have h1 := fun x => diag_dPow_nonneg hM0.le x
    have h2 : 0 ≤ levelTime C₁ Rs M (pathH C₁ Rs M) := by
      unfold levelTime
      have : 0 ≤ Real.log M := by linarith
      positivity
    unfold stL
    split_ifs
    · exact h2
    · unfold roundA roundTime
      exact mul_nonneg (mul_nonneg hc₃.le (h1 _)) (mul_nonneg h2 (h1 _))
  have hS1 : 1 + Λ ≤ S := by
    have h1 : 0 ≤ T / √K := by positivity
    have h2 : 0 ≤ √T := Real.sqrt_nonneg _
    linarith
  have hSΛ : Λ ≤ S := by linarith
  have hk0 : (0 : ℝ) ≤ trnK0 d₁ M := Nat.cast_nonneg _
  have hkR : 0 ≤ (trnK0 d₁ M : ℝ) * R := mul_nonneg hk0 hR0.le
  have hSΛ0 : 0 ≤ S * Λ := mul_nonneg (by linarith) (by linarith)
  have hBSΛ : ∀ c, c ≤ B → c * (S * Λ) ≤ δ * R := fun c h2 =>
    (mul_le_mul_of_nonneg_right h2 hSΛ0).trans (by linarith)
  have hBS : ∀ c, 0 ≤ c → c ≤ B → c * S ≤ δ * R := fun c h1 h2 =>
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hΛ) h1).trans (hBSΛ c h2)
  have hδR : δ * R ≤ ε₀ / 2 * R := mul_le_mul_of_nonneg_right hδε hR0.le
  have hδR1 : δ * R ≤ R := mul_le_of_le_one_left hR0.le (hδ4.trans (by norm_num))
  have hεR : 0 ≤ ε₀ * R := by positivity
  have hDS : ∀ c, 0 ≤ c → c * Λ ≤ c * S := fun c h => mul_le_mul_of_nonneg_left hSΛ h
  have hKM : K ≤ C * M := hK2
  have hpM : p ≤ C * M := hp2
  have hCM : C * M ≤ M * M := mul_le_mul_of_nonneg_right hMC hM0.le
  have hKMM : K ≤ M * M := hKM.trans hCM
  have hlogK : Real.log K ≤ 2 * Λ := (Real.log_le_iff_le_exp hK0).2 (hexpM ▸ hKMM)
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hBp : (CF + 62) * p + Real.log 2 ≤ B * p := by
    have h1 : (CF + 63) * p ≤ B * p := mul_le_mul_of_nonneg_right hBF (by linarith)
    linarith
  have hrk : 0 ≤ M * dPow M (-(12 / 10) + 16 / 1000000) :=
    mul_nonneg hM0.le (diag_dPow_nonneg hM0.le _)
  have hk1' : B * (M * dPow M (-(12 / 10) + 16 / 1000000) + 1) ≤ trnK0 d₁ M :=
    r16.trans (mul_le_of_le_one_left hk0 (hδ4.trans (by norm_num)))
  have hkB : B ≤ trnK0 d₁ M :=
    (le_mul_of_one_le_right (by linarith) (by linarith)).trans hk1'
  have hk1 : (1 : ℝ) ≤ trnK0 d₁ M := hB.trans hkB
  -- the times
  have hτ : c₃ * a ≤ 1 := (mul_le_mul_of_nonneg_left haδ hc₃.le).trans hδ3
  have hΛT : (32 * D₂ + 2) * Λ ≤ T := by
    have h1 : a * T ≤ T := mul_le_of_le_one_left hT0.le (haδ.trans (hδ4.trans (by norm_num)))
    have h2 : Λ ≤ δ * T := r6.trans (mul_le_mul_of_nonneg_left h1 hδ.le)
    calc (32 * D₂ + 2) * Λ ≤ (32 * D₂ + 2) * (δ * T) := mul_le_mul_of_nonneg_left h2 hD32.le
      _ = (32 * D₂ + 2) * δ * T := by ring
      _ ≤ 1 * T := mul_le_mul_of_nonneg_right hδD hT0.le
      _ = T := one_mul _
  have hH0' : 0 ≤ trnH M := mul_nonneg (sq_nonneg _) (diag_dPow_nonneg hM0.le _)
  have hsz := diag_sizes hM1 hMs hC hD hH0.le hp1 hpM
  have hDΛ : 0 ≤ D₂ * Λ := mul_nonneg (by linarith) (by linarith)
  refine ⟨hM1, hΛ, hk1.trans r17, by rw [Real.rpow_two, sq]; exact hKMM, hlogK, ⟨?_, ?_, ?_⟩,
    ⟨?_, by exact_mod_cast hk1⟩, ⟨mul_pos hc₃ ha0, hτ⟩, by linarith, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩,
    ⟨by have := mul_pos hH0 (zero_lt_one.trans_le hΛ); positivity, ?_⟩, ?_, ?_,
    ⟨?_, hp1⟩, ?_, hsz.1, hsz.2, ⟨?_, ?_⟩⟩
  · have h1 := hBS (|R₀| + 4) (by linarith) hBR
    have h2 : |R₀| + 4 ≤ (|R₀| + 4) * S := le_mul_of_one_le_right (by linarith) (by linarith)
    linarith [le_abs_self R₀]
  · have h1 := hBS (|R₀| + 4) (by linarith) hBR
    have h2 : |R₀| + 4 ≤ (|R₀| + 4) * S := le_mul_of_one_le_right (by linarith) (by linarith)
    linarith
  · have h1 : c₃ * a * T ≤ T := mul_le_of_le_one_left hT0.le hτ
    have h2 : lastTime M ≤ M := by
      unfold lastTime
      rw [diag_dPow hM0.le]
      exact mul_le_of_le_one_right hM0.le
        (Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num))
    linarith
  · have h1 : (n₀ : ℝ) ≤ trnK0 d₁ M := by linarith
    exact_mod_cast h1
  · exact (hDS _ (by linarith)).trans (mul_le_mul_of_nonneg_right hHD (by linarith))
  · have h1 := hBS (H₃ + (D₂ + 18)) (by linarith) (by linarith)
    have h2 := hDS (D₂ + 18) (by linarith)
    linarith
  · have h1 := hBS (2 * D₂ + 130) (by linarith) (by linarith)
    have h2 := hDS (2 * D₂ + 130) (by linarith)
    linarith
  · have h1 : (termLen M : ℝ) ≤ 4 / d₁ * trnK0 d₁ M := by
      have h2 := Nat.lt_floor_add_one (d₁ * termLen M / 2)
      have h3 : d₁ * termLen M / 2 < trnK0 d₁ M + 1 := h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hd₁]
      linarith
    have h2 := hBS (4 / d₁ * (D₂ + 7)) hd7 hBd
    have h3 := hDS (4 / d₁ * (D₂ + 7)) hd7
    calc (termLen M : ℝ) * ((D₂ + 7) * Λ) ≤ 4 / d₁ * trnK0 d₁ M * ((D₂ + 7) * Λ) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (by linarith))
      _ = trnK0 d₁ M * (4 / d₁ * (D₂ + 7) * Λ) := by ring
      _ ≤ trnK0 d₁ M * (ε₀ * R) := mul_le_mul_of_nonneg_left (by linarith) hk0
      _ = _ := by ring
  · exact hH0'
  · have h1 : (trnH M + 1) * ((4 * D₂ + 141) * Λ) ≤ B * (trnH M + 1) * Λ := by
      have h2 : 0 ≤ (trnH M + 1) * Λ := mul_nonneg (by linarith) (by linarith)
      have h4 := mul_le_mul_of_nonneg_right (hY1.trans hBX) h2
      linarith
    refine (h1.trans r11).trans ?_
    rw [mul_assoc ε₀]
    exact mul_le_mul_of_nonneg_right (by linarith) hkR
  · have h1 : (1 + (H₃ * S + (2 * D₂ + 30) * Λ)) * ((4 * D₂ + 141) * Λ) ≤ ε₀ / 2 * R := by
      have h2 := hDS (2 * D₂ + 30) (by linarith)
      have h3 : 1 + (H₃ * S + (2 * D₂ + 30) * Λ) ≤ (H₃ + 2 * D₂ + 131) * S := by linarith
      have h4 : 0 ≤ (4 * D₂ + 141) * Λ := mul_nonneg (by linarith) (by linarith)
      have h5 := hBSΛ _ hBX
      have h6 := mul_le_mul_of_nonneg_right h3 h4
      linarith
    have h2 : R / (H₃ * Λ) / 2 * ((4 * D₂ + 141) * Λ) ≤ ε₀ / 2 * R := by
      have hΛ0 : 0 < Λ := by linarith
      have e1 : R / (H₃ * Λ) / 2 * ((4 * D₂ + 141) * Λ) = R / 2 * ((4 * D₂ + 141) / H₃) := by
        field_simp
      have h3 : (4 * D₂ + 141) / H₃ ≤ ε₀ := (div_le_iff₀ hH0).2 hHε
      rw [e1]
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ R / 2 by linarith)
      linarith
    rw [add_mul]
    linarith
  · rw [diag_rank_eq hM0]
    exact (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hk1'
  · have h1 := hBS H₃ hH0.le (by linarith)
    rw [← hRT]
    calc Cx * (2 * (H₃ * S)) = 2 * Cx * (H₃ * S) := by ring
      _ ≤ 2 * Cx * (δ * R) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 2 * Cx * δ * R := by ring
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right hδx hR0.le
      _ ≤ 1000 * R := by linarith
  · refine (hpM.trans hCM).trans ?_
    rw [← hexpM]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [Real.rpow_def_of_pos hK0]
    refine Real.exp_le_exp.2 ?_
    have h1 : Real.log K * (2 * D₂) ≤ 2 * Λ * (2 * D₂) :=
      mul_le_mul_of_nonneg_right hlogK (by linarith)
    linarith
  · have h1 : B * p ≤ B * (p + Λ + termLen M) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have h2 : (0 : ℝ) ≤ termLen M := Nat.cast_nonneg _
      linarith
    refine (hBp.trans (h1.trans r12)).trans ?_
    rw [mul_assoc c₄]
    exact mul_le_mul_of_nonneg_right hδc hkR
  · have h1 : δ * R ^ 2 ≤ 1 / 4 * R ^ 2 := mul_le_mul_of_nonneg_right hδ4 (sq_nonneg _)
    linarith

/-! ### The residuals of a component -/

/-- A ball of the torus has at most `(2r + 1)²` sites. -/
theorem diag_ball {L : ℕ} [NeZero L] (z : Site L) (r : ℕ) :
    (Finset.univ.filter fun x : Site L => torusDist x z ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  have h1 : (Finset.univ.filter fun x : Site L => torusDist x z ≤ r) ⊆
      (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).image
        fun k => (z.1 + (k.1 : ZMod L), z.2 + (k.2 : ZMod L)) := by
    have key : ∀ a b : ZMod L, cyclicDist a b ≤ r →
        ∃ k : ℤ, k ∈ Finset.Icc (-(r : ℤ)) r ∧ b + (k : ZMod L) = a := by
      intro a b hab
      unfold cyclicDist at hab
      rcases min_le_iff.1 hab with h | h
      · refine ⟨((a - b).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
      · refine ⟨-((b - a).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
    intro x hx
    have h2 : torusDist x z ≤ r := (Finset.mem_filter.1 hx).2
    unfold torusDist at h2
    obtain ⟨k, hk, hk'⟩ := key x.1 z.1 ((le_max_left _ _).trans h2)
    obtain ⟨m, hm, hm'⟩ := key x.2 z.2 ((le_max_right _ _).trans h2)
    exact Finset.mem_image.2 ⟨(k, m), Finset.mem_product.2 ⟨hk, hm⟩, Prod.ext hk' hm'⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

/-- A sum of real symmetric matrices is real symmetric. -/
theorem diag_realSym_sum {L : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Site L) (Site L) ℂ) (hf : ∀ i ∈ s, RealSym (f i)) :
    RealSym (∑ i ∈ s, f i) := by
  refine ⟨?_, fun x z => ?_⟩
  · unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).1
  · rw [Matrix.sum_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i hi => (hf i hi).2 x z

/-- A real diagonal is real symmetric. -/
theorem diag_realSym_diag {L : ℕ} (v : Site L → ℝ) : RealSym (rdiag v) := by
  refine ⟨isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (v x)),
    fun x z => ?_⟩
  unfold rdiag
  rw [diagonal_apply]
  split_ifs <;> simp

/-- A sum of two real symmetric matrices is real symmetric. -/
theorem diag_realSym_add {L : ℕ} {A B : Matrix (Site L) (Site L) ℂ}
    (hA : RealSym A) (hB : RealSym B) : RealSym (A + B) :=
  ⟨hA.1.add hB.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]⟩

section Resid

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} {D₂ M K : ℝ}
  {tile : Site L → TileIndex N₁ N₂} {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}

/-- The change of a component is real symmetric. -/
theorem diag_resid_real (hr : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂)) :
    RealSym (r.Δ S) :=
  diag_realSym_sum _ _ fun A _ => diag_realSym_add (hr A).2.1 (diag_realSym_diag _)

/-- The residual of one supertile lives on its cells. -/
theorem diag_resid_cell (hr : ResidOK D₂ M K tile C r) (A : TileIndex N₁ N₂)
    {x z : Site L} (h : x ∉ r.cells A ∨ z ∉ r.cells A) :
    (r.lr A + rdiag (r.dg A)) x z = 0 := by
  obtain ⟨-, -, -, h1, h2, -⟩ := hr A
  rw [Matrix.add_apply, h1 x z h, zero_add, rdiag, diagonal_apply]
  split_ifs with hx
  · subst hx
    rw [h2 x (h.elim id id), Complex.ofReal_zero]
  · rfl

/-- The change of a component lives on its residual cells. -/
theorem diag_resid_supp (hr : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    {x z : Site L} (h : x ∉ r.supp S ∨ z ∉ r.supp S) : r.Δ S x z = 0 := by
  unfold Resid.Δ
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun A hA => diag_resid_cell hr A (h.imp ?_ ?_) <;>
  · intro h1 h2
    exact h1 (Finset.mem_biUnion.2 ⟨A, hA, h2⟩)

/-- The number of residual cells of a component. -/
theorem diag_resid_card (hr : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂)) :
    ((r.supp S).card : ℝ) ≤ M ^ D₂ * (S.card + ∑ A ∈ S, r.B A) := by
  have h1 : ((r.supp S).card : ℝ) ≤ ∑ A ∈ S, ((r.cells A).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  refine h1.trans ?_
  calc ∑ A ∈ S, ((r.cells A).card : ℝ) ≤ ∑ A ∈ S, M ^ D₂ * (1 + r.B A) :=
        Finset.sum_le_sum fun A _ => (hr A).2.2.2.2.2.2.2.2.1
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp

/-- The sizes of the low rank part and of the diagonal of a component. -/
theorem diag_resid_sizes (hr : ResidOK D₂ M K tile C r) (hM : 1 ≤ M) (hK : 0 < K)
    (hKM : K ≤ M ^ (2 : ℝ)) (hD : 10 ≤ D₂) (S : Finset (TileIndex N₁ N₂)) :
    ‖r.D S‖ ≤ M ^ D₂ * ∑ A ∈ S, r.B A ∧ ∀ x, |r.d S x| ≤ M ^ D₂ * ∑ A ∈ S, r.B A := by
  have hM0 : 0 < M := by linarith
  have h2 : K ^ (0.02 : ℝ) * dPow M (1 / 320000) ≤ M ^ D₂ := by
    have h3 : K ^ (0.02 : ℝ) ≤ M ^ (0.04 : ℝ) := by
      refine (Real.rpow_le_rpow hK.le hKM (by norm_num)).trans (le_of_eq ?_)
      rw [← Real.rpow_mul hM0.le]
      norm_num
    calc K ^ (0.02 : ℝ) * dPow M (1 / 320000)
        ≤ M ^ (0.04 : ℝ) * M ^ (1 / 320000 / 10000 : ℝ) := by
          rw [diag_dPow hM0.le]
          gcongr
      _ = M ^ (0.04 + 1 / 320000 / 10000 : ℝ) := (Real.rpow_add hM0 _ _).symm
      _ ≤ M ^ D₂ := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  constructor
  · unfold Resid.D
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => (hr A).2.2.2.2.2.2.2.2.2.2.1)
  · intro x
    unfold Resid.d
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
    obtain ⟨h0, -, -, -, -, h3, h4, -⟩ := hr A
    by_cases hA : A ∈ C
    · refine (Finset.single_le_sum (f := fun x => |r.dg A x|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ x)).trans ((h3 hA).2.trans (mul_le_mul_of_nonneg_right h2 h0))
    · rw [(h4 hA).1]
      simp only [Pi.zero_apply, abs_zero]
      positivity

/-- The change of a component is its low rank part plus its diagonal. -/
theorem diag_change_eq (r : Resid L N₁ N₂) (S : Finset (TileIndex N₁ N₂)) :
    r.Δ S = r.D S + rdiag (r.d S) := by
  unfold Resid.Δ Resid.D
  rw [Finset.sum_add_distrib]
  congr 1
  ext x z
  rw [Matrix.sum_apply]
  simp only [rdiag, diagonal_apply]
  split_ifs
  · unfold Resid.d
    push_cast
    rfl
  · simp

/-- The norm of the change of a component. -/
theorem diag_change_norm (hr : ResidOK D₂ M K tile C r) (hM : 1 ≤ M) (hK : 0 < K)
    (hKM : K ≤ M ^ (2 : ℝ)) (hD : 10 ≤ D₂) (S : Finset (TileIndex N₁ N₂)) :
    ‖r.Δ S‖ ≤ 2 * M ^ D₂ * ∑ A ∈ S, r.B A := by
  obtain ⟨h1, h2⟩ := diag_resid_sizes hr hM hK hKM hD S
  rw [diag_change_eq]
  have h0 : 0 ≤ M ^ D₂ * ∑ A ∈ S, r.B A := (norm_nonneg _).trans h1
  have h3 : ‖(rdiag (r.d S) : Matrix (Site L) (Site L) ℂ)‖ ≤ M ^ D₂ * ∑ A ∈ S, r.B A := by
    unfold rdiag
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg h0).2 fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact h2 x
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The low rank part and the diagonal live on the residual cells. -/
theorem diag_parts_supp (hr : ResidOK D₂ M K tile C r)
    (S : Finset (TileIndex N₁ N₂)) : (∀ x z, x ∉ r.supp S ∨ z ∉ r.supp S → r.D S x z = 0) ∧
      ∀ x ∉ r.supp S, r.d S x = 0 := by
  constructor
  · intro x z h
    unfold Resid.D
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun A hA => (hr A).2.2.2.1 x z (h.imp ?_ ?_) <;>
    · intro h1 h2
      exact h1 (Finset.mem_biUnion.2 ⟨A, hA, h2⟩)
  · intro x hx
    unfold Resid.d
    exact Finset.sum_eq_zero fun A hA => (hr A).2.2.2.2.1 x fun h =>
      hx (Finset.mem_biUnion.2 ⟨A, hA, h⟩)

/-- The change of a component in the coordinates of a patch that contains its cells. -/
theorem diag_change_patch (hr : ResidOK D₂ M K tile C r)
    (S : Finset (TileIndex N₁ N₂)) {N : ℕ} {e : Fin N → Site L} (he : Function.Injective e)
    (hs : r.supp S ⊆ Finset.univ.image e) :
    inc e * ((r.D S).submatrix e e + rdiag fun i => r.d S (e i)) * (inc e)ᴴ = r.Δ S := by
  have hE : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (x z : Site L), (inc e * A * (inc e)ᴴ) x z =
      ∑ i, ∑ j, (if e i = x then 1 else 0) * A i j * (if e j = z then 1 else 0) := by
    intro A x z
    simp only [Matrix.mul_apply, inc, of_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  obtain ⟨h1, h2⟩ := diag_parts_supp hr S
  ext x z
  rw [hE, diag_change_eq, Matrix.add_apply]
  by_cases hx : ∃ i, e i = x
  · obtain ⟨i, rfl⟩ := hx
    rw [Finset.sum_eq_single i (fun i' _ h => by simp [he.ne h]) (by simp)]
    by_cases hz : ∃ j, e j = z
    · obtain ⟨j, rfl⟩ := hz
      rw [Finset.sum_eq_single j (fun j' _ h => by simp [he.ne h]) (by simp)]
      simp only [ite_true, one_mul, mul_one, Matrix.add_apply, submatrix_apply, rdiag,
        diagonal_apply, he.eq_iff]
    · push Not at hz
      have hz' : z ∉ r.supp S := fun h => by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hs h)
        exact hz j hj
      rw [Finset.sum_eq_zero fun j _ => by simp [hz j], h1 _ _ (Or.inr hz'), rdiag,
        diagonal_apply_ne _ (hz i), add_zero]
  · push Not at hx
    have hx' : x ∉ r.supp S := fun h => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hs h)
      exact hx j hj
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hx i],
      h1 _ _ (Or.inl hx'), rdiag, diagonal_apply, h2 x hx']
    simp

end Resid

/-! ### The sizes of the weights -/

/-- `log⁺ x ≤ c` for `x ≤ e^c`. -/
theorem diag_posLog_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ≤ Real.exp c) :
    Real.posLog x ≤ c := by
  rw [Real.posLog_apply]
  refine max_le hc ?_
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    exact hc
  · exact (Real.log_le_iff_le_exp h0).2 h

/-- The sizes of the weights `w = 2|d_S| + M^{−(D_2+17)}` and of the factor `log Q`. -/
theorem diag_weights {M D₂ : ℝ} (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M) (hD : 10 ≤ D₂)
    {N : ℕ} (hN : 1 ≤ N) (hNM : (N : ℝ) ≤ M ^ (D₂ + 6)) {dS : Fin N → ℝ}
    (hd : ∀ i, |dS i| ≤ M ^ (D₂ + 2)) :
    let w : Fin N → ℝ := fun i => 2 * |dS i| + M ^ (-(D₂ + 17))
    ‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ ≤ M ^ (D₂ + 4) ∧
      ‖((rdiag w)⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖ ≤ M ^ (D₂ + 17) ∧
      ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖ ≤ M ^ (D₂ + 17) ∧
      Real.posLog (‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ +
        ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖) ≤ (D₂ + 18) * Real.log M ∧
      logQ (M ^ (-(2 * D₂ + 130))) w ≤ (4 * D₂ + 141) * Real.log M ∧
      Real.log N ≤ (D₂ + 6) * Real.log M := by
  intro w
  have hM0 : 0 < M := by linarith
  have hM2 : 2 ≤ M := by
    have h1 := Real.add_one_le_exp (Real.log M)
    rw [Real.exp_log hM0] at h1
    linarith
  have hexp : ∀ a : ℝ, M ^ a = Real.exp (a * Real.log M) := fun a => by
    rw [Real.rpow_def_of_pos hM0, mul_comm]
  have hw0 : ∀ i, M ^ (-(D₂ + 17)) ≤ w i := fun i =>
    le_add_of_nonneg_left (mul_nonneg zero_le_two (abs_nonneg _))
  have hP : 0 < M ^ (-(D₂ + 17)) := Real.rpow_pos_of_pos hM0 _
  have h1 : ‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ ≤ M ^ (D₂ + 4) := by
    unfold rdiag
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_pos_of_pos hM0 _).le).2 fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.le.trans (hw0 i))]
    have h2 : M ^ (-(D₂ + 17)) ≤ M ^ (D₂ + 2) :=
      Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    have h3 : M ^ (D₂ + 4) = M ^ (D₂ + 2) * (M * M) := by
      rw [show D₂ + 4 = D₂ + 2 + ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hM0,
        Real.rpow_natCast]
      ring
    have h4 : 0 < M ^ (D₂ + 2) := Real.rpow_pos_of_pos hM0 _
    have h5 : 4 ≤ M * M := by nlinarith
    calc w i ≤ 2 * M ^ (D₂ + 2) + M ^ (D₂ + 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hd i) zero_le_two) h2
      _ ≤ M ^ (D₂ + 2) * 4 := by linarith
      _ ≤ _ := by rw [h3]; exact mul_le_mul_of_nonneg_left h5 h4.le
  have h2 : ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖ ≤ M ^ (D₂ + 17) := by
    unfold rdiag
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_pos_of_pos hM0 _).le).2 fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, Pi.inv_apply,
      abs_of_nonneg (inv_nonneg.2 (hP.le.trans (hw0 i))), ← neg_neg (D₂ + 17), Real.rpow_neg hM0.le]
    exact inv_anti₀ hP (hw0 i)
  have h3 : (rdiag w)⁻¹ = (rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ) := by
    refine Matrix.inv_eq_left_inv ?_
    unfold rdiag
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [Pi.inv_apply, ← Complex.ofReal_mul, inv_mul_cancel₀ (hP.trans_le (hw0 i)).ne',
      Complex.ofReal_one]
  have hlogN : Real.log N ≤ (D₂ + 6) * Real.log M := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.log_le_iff_le_exp hN0, ← hexp]
    exact hNM
  refine ⟨h1, by rw [h3]; exact h2, h2, ?_, ?_, hlogN⟩
  · refine diag_posLog_le (by positivity) (mul_nonneg (by linarith) (by linarith)) ?_
    rw [← hexp]
    have h4 : M ^ (D₂ + 18) = M ^ (D₂ + 17) * M := by
      rw [show D₂ + 18 = D₂ + 17 + 1 by ring, Real.rpow_add hM0, Real.rpow_one]
    have h5 : M ^ (D₂ + 4) ≤ M ^ (D₂ + 17) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    have h6 : 0 < M ^ (D₂ + 17) := Real.rpow_pos_of_pos hM0 _
    rw [h4]
    nlinarith
  · unfold logQ
    have h4 : Real.posLog (‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ / M ^ (-(2 * D₂ + 130))) ≤
        (3 * D₂ + 134) * Real.log M := by
      refine diag_posLog_le (div_nonneg (norm_nonneg _) (Real.rpow_nonneg hM0.le _))
        (mul_nonneg (by linarith) (by linarith)) ?_
      have h5 : M ^ (3 * D₂ + 134) = M ^ (D₂ + 4) * M ^ (2 * D₂ + 130) := by
        rw [← Real.rpow_add hM0]
        congr 1
        ring
      rw [Real.rpow_neg hM0.le, div_inv_eq_mul, ← hexp, h5]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hM0.le _)
    linarith

/-! ### The buffer -/

/-- The buffer of radius `M²` of a set of sites. -/
def diag_buf {L : ℕ} [NeZero L] (M : ℝ) (F₀ : Finset (Site L)) : Finset (Site L) := by
  classical
  exact Finset.univ.filter fun x => ∃ z ∈ F₀, (torusDist x z : ℝ) ≤ M ^ 2

/-- The buffer contains the set. -/
theorem diag_buf_sub {L : ℕ} [NeZero L] (M : ℝ) (F₀ : Finset (Site L)) :
    F₀ ⊆ diag_buf M F₀ := fun x hx => by
  classical
  unfold diag_buf
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, by
    rw [torusDist_self, Nat.cast_zero]; positivity⟩

/-- The buffer has at most `(2M² + 1)²` sites per site. -/
theorem diag_buf_card {L : ℕ} [NeZero L] (M : ℝ) (F₀ : Finset (Site L)) :
    ((diag_buf M F₀).card : ℝ) ≤ F₀.card * (2 * M ^ 2 + 1) ^ 2 := by
  classical
  have h1 : diag_buf M F₀ ⊆ F₀.biUnion fun z =>
      Finset.univ.filter fun x : Site L => torusDist x z ≤ ⌊M ^ 2⌋₊ := by
    intro x hx
    unfold diag_buf at hx
    obtain ⟨z, hz, hd⟩ := (Finset.mem_filter.1 hx).2
    exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_floor hd⟩⟩
  have h2 := (Finset.card_le_card h1).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => diag_ball z ⌊M ^ 2⌋₊)
  have h3 : ((diag_buf M F₀).card : ℝ) ≤ F₀.card * (2 * (⌊M ^ 2⌋₊ : ℝ) + 1) ^ 2 := by
    exact_mod_cast h2
  refine h3.trans ?_
  have h4 : (⌊M ^ 2⌋₊ : ℝ) ≤ M ^ 2 := Nat.floor_le (by positivity)
  gcongr

/-- An enumeration of a set of sites. -/
def diag_enum {L : ℕ} (A : Finset (Site L)) (i : Fin A.card) : Site L :=
  (A.equivFin.symm i).val

/-- The enumeration is injective. -/
theorem diag_enum_inj {L : ℕ} (A : Finset (Site L)) :
    Function.Injective (diag_enum A) :=
  Subtype.val_injective.comp A.equivFin.symm.injective

/-- The enumeration lists the set. -/
theorem diag_enum_image {L : ℕ} (A : Finset (Site L)) :
    Finset.univ.image (diag_enum A) = A := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ => hi ▸ (A.equivFin.symm i).property, fun hx => ⟨A.equivFin ⟨x, hx⟩, ?_⟩⟩
  simp [diag_enum]

/-! ### The exchange of two increments with a gap -/

section Gap

variable {ι : Type} {n N : ℕ} {Ωs : Fin (n + 1) → Type}

/-- At a replaced site. -/
theorem diag_put_at (σ s : ℝ) (a b : Fin n → ℝ) {e : Fin N → ι}
    (he : Function.Injective e) (g : Fin n → ι → ℝ) (p : (Fin N → ℝ) × (Fin N → ℝ)) (j : Fin n)
    (i : Fin N) : last_put σ s a b e g p j (e i) = g j (e i) +
      (a j * (p.1 i / σ - ∑ k, a k * g k (e i)) + b j * (p.2 i / s - ∑ k, b k * g k (e i))) := by
  unfold last_put
  rw [Finset.sum_eq_single i (fun i' _ h => ite_eq_right fun h' => h (he h')) (by simp),
    ite_eq_left rfl]

/-- At the other sites nothing changes. -/
theorem diag_put_off (σ s : ℝ) (a b : Fin n → ℝ) {e : Fin N → ι}
    (g : Fin n → ι → ℝ) (p : (Fin N → ℝ) × (Fin N → ℝ)) (j : Fin n) {z : ι}
    (hz : ∀ i, e i ≠ z) : last_put σ s a b e g p j z = g j z := by
  unfold last_put
  rw [Finset.sum_eq_zero fun i _ => ite_eq_right (hz i), add_zero]

/-- A second replacement forgets the first one. -/
theorem diag_put_put (σ s : ℝ) {a b : Fin n → ℝ} (ha : ∑ j, a j ^ 2 = 1)
    (hb : ∑ j, b j ^ 2 = 1) (hab : ∑ j, a j * b j = 0) {e : Fin N → ι}
    (he : Function.Injective e) (g : Fin n → ι → ℝ) (p q : (Fin N → ℝ) × (Fin N → ℝ)) :
    last_put σ s a b e (last_put σ s a b e g p) q = last_put σ s a b e g q := by
  funext j z
  by_cases hz : ∃ i, e i = z
  · obtain ⟨i, rfl⟩ := hz
    simp only [diag_put_at σ s a b he]
    set x := p.1 i / σ
    set y := p.2 i / s
    set α := ∑ k, a k * g k (e i)
    set β := ∑ k, b k * g k (e i)
    have h1 : ∑ k, a k * (g k (e i) + (a k * (x - α) + b k * (y - β))) = x := by
      have h : ∀ k, a k * (g k (e i) + (a k * (x - α) + b k * (y - β))) =
          a k * g k (e i) + a k ^ 2 * (x - α) + a k * b k * (y - β) := fun k => by ring
      simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, ha, hab]
      ring
    have h2 : ∑ k, b k * (g k (e i) + (a k * (x - α) + b k * (y - β))) = y := by
      have h : ∀ k, b k * (g k (e i) + (a k * (x - α) + b k * (y - β))) =
          b k * g k (e i) + a k * b k * (x - α) + b k ^ 2 * (y - β) := fun k => by ring
      simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, hb, hab]
      ring
    rw [h1, h2]
    ring
  · push Not at hz
    rw [diag_put_off σ s a b _ _ _ hz, diag_put_off σ s a b _ _ _ hz,
      diag_put_off σ s a b _ _ _ hz]

/-- The step variances are nonnegative. -/
theorem diag_step_nonneg (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (j : Fin n) :
    0 ≤ g.stepVar γ j := by
  have h : g.time j.castSucc ≤ g.time j.succ := (g.strictMono (Fin.castSucc_lt_succ (i := j))).le
  unfold GridNodes.stepVar remVar
  exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h)) hγ.le)

/-- The step variances between two nodes telescope. -/
theorem diag_step_sum (g : GridNodes n) (γ : ℝ) {k k' : ℕ} (hk : k ≤ k')
    (hn : k' ≤ n) : ∑ j : Fin n, (if k ≤ (j : ℕ) ∧ (j : ℕ) < k' then g.stepVar γ j else 0) =
      remVar γ (gridTime g k) - remVar γ (gridTime g k') := by
  have hstep : ∀ j : Fin n, g.stepVar γ j =
      remVar γ (gridTime g j) - remVar γ (gridTime g (j + 1)) := fun j => by
    unfold GridNodes.stepVar gridTime
    congr 3 <;> ext <;> simp
  have hset : (Finset.range n).filter (fun i => k ≤ i ∧ i < k') = Finset.Ico k k' := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [Finset.sum_congr rfl fun j _ => by rw [hstep j],
    Fin.sum_univ_eq_sum_range (fun i => if k ≤ i ∧ i < k' then
      remVar γ (gridTime g i) - remVar γ (gridTime g (i + 1)) else 0) n,
    ← Finset.sum_filter, hset, Finset.sum_Ico_eq_sum_range]
  have htel := Finset.sum_range_sub' (fun i => remVar γ (gridTime g (k + i))) (k' - k)
  simp only [← add_assoc, add_zero, Nat.add_sub_cancel' hk] at htel
  exact htel

/-- The sum of the weighted coefficients. -/
theorem diag_dir_sum (g : GridNodes n) {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s)
    {k k' m : ℕ} (hk : k ≤ k') (hn : k' ≤ n) (hm : k' ≤ m)
    (h : remVar γ (gridTime g k) - remVar γ (gridTime g k') = s ^ 2) :
    ∑ j : Fin n, (if (j : ℕ) < m then √(g.stepVar γ j) * last_dir g γ k k' s j else 0) =
      s := by
  have h1 : ∀ j : Fin n, (if (j : ℕ) < m then √(g.stepVar γ j) * last_dir g γ k k' s j
      else 0) = (if k ≤ (j : ℕ) ∧ (j : ℕ) < k' then g.stepVar γ j else 0) / s := fun j => by
    unfold last_dir
    by_cases h2 : k ≤ (j : ℕ) ∧ (j : ℕ) < k'
    · rw [ite_eq_left (h2.2.trans_le hm), ite_eq_left h2, ite_eq_left h2, mul_div_assoc',
        Real.mul_self_sqrt (diag_step_nonneg g hγ j)]
    · rw [ite_eq_right h2, ite_eq_right h2, mul_zero, zero_div, ite_self]
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_div, diag_step_sum g γ hk hn, h, sq,
    mul_div_assoc, div_self hs.ne', mul_one]

/-- Two intervals of the grid, the second after the first, have orthogonal coefficients. -/
theorem diag_dir_orth (g : GridNodes n) (γ s s' : ℝ) {k₁ k₂ k₃ k₄ : ℕ} (h : k₂ ≤ k₃) :
    ∑ j, last_dir g γ k₁ k₂ s j * last_dir g γ k₃ k₄ s' j = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold last_dir
  split_ifs with h1 h2
  · omega
  all_goals simp

/-- The native potential after the exchange: at the exchanged sites the two increments are `X` and
`Z`. -/
theorem diag_swap_X (g : GridNodes n) {γ σ s : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hs : 0 < s)
    {k₁ k₂ k₃ k₄ m : ℕ} (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) (h34 : k₃ ≤ k₄) (h4 : k₄ ≤ n)
    (hm : k₄ ≤ m) (hv : remVar γ (gridTime g k₁) - remVar γ (gridTime g k₂) = σ ^ 2)
    (hw : remVar γ (gridTime g k₃) - remVar γ (gridTime g k₄) = s ^ 2) {e : Fin N → ι}
    (he : Function.Injective e) (ω : GridSpace ι n Ωs) (p q : (Fin N → ℝ) × (Fin N → ℝ))
    (i : Fin N) :
    gridX g γ m (last_swap σ s (last_dir g γ k₁ k₂ σ) (last_dir g γ k₃ k₄ s) e ω p) (e i) -
      gridX g γ m (last_swap σ s (last_dir g γ k₁ k₂ σ) (last_dir g γ k₃ k₄ s) e ω q) (e i) =
        p.1 i - q.1 i + (p.2 i - q.2 i) := by
  set a := last_dir g γ k₁ k₂ σ
  set b := last_dir g γ k₃ k₄ s
  have h1 := diag_dir_sum g hγ hσ h12 (h23.trans (h34.trans h4)) (h23.trans (h34.trans hm)) hv
  have h2 := diag_dir_sum g hγ hs h34 h4 hm hw
  unfold gridX last_swap
  rw [← Finset.sum_sub_distrib]
  simp only [diag_put_at σ s a b he]
  have h4 : ∀ j : Fin n, ((if (j : ℕ) < m then √(g.stepVar γ j) * (ω.2.1 j (e i) +
        (a j * (p.1 i / σ - ∑ k, a k * ω.2.1 k (e i)) +
          b j * (p.2 i / s - ∑ k, b k * ω.2.1 k (e i)))) else 0) -
      if (j : ℕ) < m then √(g.stepVar γ j) * (ω.2.1 j (e i) +
        (a j * (q.1 i / σ - ∑ k, a k * ω.2.1 k (e i)) +
          b j * (q.2 i / s - ∑ k, b k * ω.2.1 k (e i)))) else 0) =
      (if (j : ℕ) < m then √(g.stepVar γ j) * a j else 0) * ((p.1 i - q.1 i) / σ) +
      (if (j : ℕ) < m then √(g.stepVar γ j) * b j else 0) * ((p.2 i - q.2 i) / s) := fun j => by
    split_ifs
    · ring
    · ring
  rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, h1, h2, mul_div_cancel₀ _ hσ.ne', mul_div_cancel₀ _ hs.ne']

/-- The draws before the first interval do not change. -/
theorem diag_swap_past (g : GridNodes n) (γ σ s : ℝ) {k₁ k₂ k₃ k₄ : ℕ} (h12 : k₁ ≤ k₂)
    (h23 : k₂ ≤ k₃) {e : Fin N → ι} (ω : GridSpace ι n Ωs) (p : (Fin N → ℝ) × (Fin N → ℝ))
    (j : Fin n) (hj : (j : ℕ) < k₁) :
    (last_swap σ s (last_dir g γ k₁ k₂ σ) (last_dir g γ k₃ k₄ s) e ω p).2.1 j = ω.2.1 j := by
  funext z
  have h1 : last_dir g γ k₁ k₂ σ j = 0 := by
    unfold last_dir
    exact ite_eq_right fun h => by omega
  have h2 : last_dir g γ k₃ k₄ s j = 0 := by
    unfold last_dir
    exact ite_eq_right fun h => by omega
  change last_put _ _ _ _ _ _ _ _ _ = _
  unfold last_put
  simp [h1, h2]

/-- A second exchange forgets the first one. -/
theorem diag_swap_swap (g : GridNodes n) {γ σ s : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hs : 0 < s)
    {k₁ k₂ k₃ k₄ : ℕ} (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) (h34 : k₃ ≤ k₄) (h4 : k₄ ≤ n)
    (hv : remVar γ (gridTime g k₁) - remVar γ (gridTime g k₂) = σ ^ 2)
    (hw : remVar γ (gridTime g k₃) - remVar γ (gridTime g k₄) = s ^ 2) {e : Fin N → ι}
    (he : Function.Injective e) (ω : GridSpace ι n Ωs) (p q : (Fin N → ℝ) × (Fin N → ℝ)) :
    last_swap σ s (last_dir g γ k₁ k₂ σ) (last_dir g γ k₃ k₄ s) e
        (last_swap σ s (last_dir g γ k₁ k₂ σ) (last_dir g γ k₃ k₄ s) e ω p) q =
      last_swap σ s (last_dir g γ k₁ k₂ σ) (last_dir g γ k₃ k₄ s) e ω q := by
  unfold last_swap
  rw [diag_put_put σ s (last_dir_sq g hγ hσ h12 (h23.trans (h34.trans h4)) hv)
    (last_dir_sq g hγ hs h34 h4 hw) (diag_dir_orth g γ σ s h23) he]

end Gap

/-! ### The frames on a path -/

/-- A lower bound of `‖Mv‖/‖v‖` on all vectors is a lower bound for every singular value. -/
theorem diag_le_sv {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) {k : ℕ} (hk : k < n)
    {c : ℝ} (h : ∀ v, c * ‖v‖ ≤ ‖Matrix.toEuclideanLin M v‖) : c ≤ sv M k := by
  obtain ⟨W, hW, hle⟩ := singularValues_exists_le (Matrix.toEuclideanLin M) k
  rw [finrank_euclideanSpace_fin] at hW
  have hne : W ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hW
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact le_of_mul_le_mul_right ((h v).trans (hle v hv)) (norm_pos_iff.mpr hv0)

/-- For a symmetric matrix `Im(ξ*Gξ) = ξ*(Im G)ξ` at every complex vector `ξ`. -/
theorem diag_form {ι : Type*} [Fintype ι] {G : Matrix ι ι ℂ} (hG : Gᵀ = G)
    (ξ : ι → ℂ) : (star ξ ⬝ᵥ (G *ᵥ ξ)).im =
      (star ξ ⬝ᵥ (((G.map Complex.im).map Complex.ofReal) *ᵥ ξ)).re := by
  have hsym : ∀ x z, G z x = G x z := fun x z => by
    conv_lhs => rw [← hG]
    rfl
  obtain ⟨S, hS⟩ : ∃ S : ℂ, S = ∑ x, ∑ z, star (ξ x) * G x z * ξ z := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℂ, T = ∑ x, ∑ z, star (ξ x) * ((G x z).im : ℂ) * ξ z := ⟨_, rfl⟩
  have e1 : star ξ ⬝ᵥ (G *ᵥ ξ) = S := by
    rw [hS]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  have e2 : star ξ ⬝ᵥ (((G.map Complex.im).map Complex.ofReal) *ᵥ ξ) = T := by
    rw [hT]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, map_apply, mul_assoc]
  have hS' : star S = ∑ x, ∑ z, star (ξ x) * star (G x z) * ξ z := by
    rw [hS]
    simp only [star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [hsym]
    ring
  have key : S - star S = 2 * Complex.I * T := by
    rw [hS', hS, hT, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h : G x z - star (G x z) = 2 * Complex.I * ((G x z).im : ℂ) := by
      rw [Complex.star_def, Complex.sub_conj]
      push_cast
      ring
    linear_combination (star (ξ x) * ξ z) * h
  have k1 := congrArg Complex.im key
  rw [Complex.sub_im] at k1
  have k2 : (star S).im = -S.im := by rw [Complex.star_def, Complex.conj_im]
  have k3 : (2 * Complex.I * T).im = 2 * T.re := by simp [Complex.mul_im]
  rw [e1, e2]
  linarith

/-- A real space on the sites of a path with the floor `e^{−λ}` of (34.16) [trn:gram], and an index
set `t` of these sites in an enumerated patch, give a frame on `t` with `k₀` vectors and
`s_{k₀}(B_G^FU) ≥ e^{−λ/2}`. -/
theorem diag_frames {L : ℕ} [NeZero L] {H : Matrix (Site L) (Site L) ℂ} {E : ℝ} {d : RespData L}
    (hst : StatePt H E d) {N : ℕ} {e : Fin N → Site L} (he : Function.Injective e) {kk k₀ : ℕ}
    {p : Fin kk → Site L} {t : Finset (Fin N)} (ht : t.image e = Finset.univ.image p)
    {dm lam : ℝ} (hP : PathSpace d p dm lam) (hk : (k₀ : ℝ) ≤ dm) (h1 : 1 ≤ k₀) :
    ∃ U : Matrix (Fin N) (Fin k₀) ℂ, TwoGauss.IsFrame U t ∧
      Real.exp (-(lam / 2)) ≤ sv (bF d e * U) (k₀ - 1) := by
  obtain ⟨hH, -, hβ, hν, hG⟩ := hst
  obtain ⟨W, hW, hdim, hfloor⟩ := hP
  have hGs : d.Gᵀ = d.G := dynGenR_G_symm hH.1 hH.2 d hν hG
  have hfl : ∀ v ∈ W, Real.exp (-lam) * ∑ z, v z ^ 2 ≤ v ⬝ᵥ (d.G.map Complex.im *ᵥ v) := by
    intro v hv
    refine (hfloor v hv).trans (le_of_eq ?_)
    rw [dynGenR_ward_data hH.1 d hβ hν hG, diag_form hGs]
    have h2 : ((v ⬝ᵥ (d.G.map Complex.im *ᵥ v) : ℝ) : ℂ) =
        star (realVec v) ⬝ᵥ (((d.G.map Complex.im).map Complex.ofReal) *ᵥ realVec v) := by
      simp [dotProduct, mulVec, realVec, Complex.conj_ofReal]
    rw [← h2, Complex.ofReal_re]
  have hk' : k₀ ≤ Module.finrank ℝ W := by exact_mod_cast hk.trans hdim
  obtain ⟨V, hV1, hV0, hVf⟩ := frame_exists (m := k₀) hGs hW (subset_refl _) hfl (by omega)
  rw [← ht] at hV0
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin N) (Fin (k₀)) ℂ, U = of fun i j => V (e i) j :=
    ⟨_, rfl⟩
  have hinc : inc e * U = V := by
    ext z j
    rw [Matrix.mul_apply]
    by_cases hz : ∃ i, e i = z
    · obtain ⟨i, rfl⟩ := hz
      rw [Finset.sum_eq_single i]
      · simp [inc, hU]
      · intro i' _ hi'
        simp [inc, he.ne hi']
      · simp
    · have h2 : z ∉ t.image e := fun h => hz <| by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
        exact ⟨i, hi⟩
      rw [hV0 z h2 j]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [inc, show e i ≠ z from fun h => hz ⟨i, h⟩]
  have hinc1 : (inc e)ᴴ * inc e = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i i'
    rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
    · by_cases h : i = i'
      · subst h
        simp [inc, conjTranspose_apply]
      · have : e i' ≠ e i := fun h' => h (he h'.symm)
        simp [inc, conjTranspose_apply, one_apply_ne h, this]
    · intro z _ hz
      simp [inc, conjTranspose_apply, Ne.symm hz]
    · simp
  have hUU : Uᴴ * U = 1 := by
    have h2 : (inc e * U)ᴴ * (inc e * U) = Uᴴ * U := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (inc e)ᴴ, hinc1, Matrix.one_mul]
    rw [← h2, hinc, hV1]
  refine ⟨U, ⟨hUU, fun i hi a => ?_⟩, ?_⟩
  · rw [hU]
    refine hV0 (e i) (fun h => hi ?_) a
    obtain ⟨i', hi', h'⟩ := Finset.mem_image.1 h
    exact he h' ▸ hi'
  have hbF : bF d e * U = (Rmat d * d.G * V).submatrix (Fintype.equivFin (Site L)).symm id := by
    have h2 : bF d e * U =
        (Rmat d * d.G * inc e * U).submatrix (Fintype.equivFin (Site L)).symm id := by
      ext a j
      simp only [bF, Matrix.mul_apply, submatrix_apply, id]
    rw [h2, Matrix.mul_assoc (Rmat d * d.G), hinc]
  refine diag_le_sv _ (by omega) fun v => ?_
  have key : ‖Matrix.toEuclideanLin (bF d e * U) v‖ ^ 2 = Rq d (V *ᵥ v.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.toLpLin_apply, hbF]
    unfold Rq l2sq
    rw [mulVec_mulVec]
    exact Fintype.sum_equiv (Fintype.equivFin (Site L)).symm _ _ fun a => rfl
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [key, dynGenR_ward_data hH.1 d hβ hν hG, diag_form hGs, mul_pow, ← Real.exp_natCast_mul,
    EuclideanSpace.norm_sq_eq]
  refine le_trans (le_of_eq ?_) (hVf v.ofLp)
  congr 2
  push_cast
  ring

/-! ### The data frozen at one realization -/

/-- The data at one realization with the joint conditions satisfy the premises of (31.4) [low:H:4]
in the variant (31.8) [low:H:8]. -/
theorem diag_frozen {D₂ H₃ Cx ε₀ c₄ CF R₀ : ℝ} {n₀ : ℕ} {M K p lZ R τ T HH l r : ℝ} {k₀ m : ℕ}
    (num : diag_Num D₂ H₃ Cx ε₀ c₄ CF R₀ n₀ M K p lZ R τ T HH l r k₀ m) (hD : 10 ≤ D₂)
    {L : ℕ} [NeZero L] {N : ℕ} {e : Fin N → Site L} (he : Function.Injective e) (hN : 1 ≤ N)
    (hNM : (N : ℝ) ≤ M ^ (D₂ + 6)) {H : Matrix (Site L) (Site L) ℂ} {d : RespData L}
    (hd : StatePt H 0 d) (hcap : LogCapLe d lZ) {dS : Fin N → ℝ}
    (hdS : ∀ i, |dS i| ≤ M ^ (D₂ + 2)) {𝒟 : Finset (Finset (Fin N))}
    (hU : ∀ t ∈ 𝒟, ∃ U : Matrix (Fin N) (Fin k₀) ℂ, TwoGauss.IsFrame U t ∧
      Real.exp (-l) ≤ sv (bF d e * U) (k₀ - 1))
    (hE : ExteriorBudget k₀ (patchC d e) (fun i => 2 * |dS i| + M ^ (-(D₂ + 17)))
      HH) {𝒰 : Submodule ℂ (EuclideanSpace ℂ (Fin N))}
    (h𝒰 : 300 * Module.finrank ℂ 𝒰 ≤ k₀) :
    Frozen ε₀ R k₀ (M ^ (-(2 * D₂ + 130))) dS
      (fun i => 2 * |dS i| + M ^ (-(D₂ + 17))) HH
      l 𝒟 (patchC d e) (bF d e) 𝒰 := by
  have hM1 := num.one
  have hM0 : 0 < M := by linarith
  have hΛ := num.log
  have hM2 : 2 ≤ M := by
    have h1 := Real.add_one_le_exp (Real.log M)
    rw [Real.exp_log hM0] at h1
    linarith
  have hexp : ∀ a : ℝ, M ^ a = Real.exp (a * Real.log M) := fun a => by
    rw [Real.rpow_def_of_pos hM0, mul_comm]
  obtain ⟨w1, -, w2, -, w5, -⟩ := diag_weights hM1 hΛ hD hN hNM hdS
  set w : Fin N → ℝ := fun i => 2 * |dS i| + M ^ (-(D₂ + 17)) with hw
  have hlZ : 0 ≤ lZ := le_trans (mul_nonneg (by linarith) (by linarith)) num.sizes
  have hG : ∀ x z, ‖d.G x z‖ ≤ Real.exp lZ := fun x z =>
    (le_max_right _ _).trans ((le_max_right _ _).trans (hcap x x z))
  obtain ⟨hC, hB⟩ := last_patch_norm hd (Real.one_le_exp hlZ) hG he hN
  have hNZ : N * Real.exp lZ ≤ Real.exp (lZ + (D₂ + 6) * Real.log M) := by
    rw [Real.exp_add, ← hexp, mul_comm]
    exact mul_le_mul_of_nonneg_left hNM (Real.exp_pos _).le
  have hDΛ : 0 ≤ D₂ * Real.log M := mul_nonneg (by linarith) (by linarith)
  choose! U hU using hU
  refine ⟨?_, ⟨U, hU⟩, ?_, hE, h𝒰, fun i => ?_⟩
  · refine le_trans (diag_posLog_le (by positivity) (add_nonneg hlZ (mul_nonneg (by linarith)
      (by linarith))) ?_) num.cap
    have h1 : Real.exp (lZ + (D₂ + 7) * Real.log M) =
        Real.exp (lZ + (D₂ + 6) * Real.log M) * M := by
      nth_rw 3 [← Real.exp_log hM0]
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (lZ + (D₂ + 7) * Real.log M) ≤ Real.exp (lZ + (D₂ + 18) * Real.log M) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : 0 < Real.exp (lZ + (D₂ + 6) * Real.log M) := Real.exp_pos _
    have h4 := mul_le_mul_of_nonneg_left hM2 h3.le
    linarith
  · have h1 : Real.posLog (‖bF d e‖ * √(‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ *
        ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖)) ≤ lZ + (2 * D₂ + 30) * Real.log M := by
      refine diag_posLog_le (by positivity) (add_nonneg hlZ (mul_nonneg (by linarith)
        (by linarith))) ?_
      have h2 : √(‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ *
          ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖) ≤ Real.exp ((D₂ + 17) * Real.log M) := by
        refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
        rw [← hexp, sq]
        refine mul_le_mul (w1.trans ?_) w2 (norm_nonneg _) (Real.rpow_nonneg hM0.le _)
        exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      refine (mul_le_mul (hB.trans hNZ) h2 (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hl : 0 ≤ l := num.floor.1
    have h3 := Real.posLog_nonneg (x := ‖bF d e‖ * √(‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ *
        ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖))
    have h4 : (1 + Real.posLog (‖bF d e‖ * √(‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ *
        ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖)) + l) *
        logQ (M ^ (-(2 * D₂ + 130))) w ≤ ε₀ * R :=
      (mul_le_mul_of_nonneg_left w5 (by linarith)).trans ((mul_le_mul_of_nonneg_right
        (by linarith) (mul_nonneg (by linarith) (by linarith))).trans num.floor.2)
    calc _ = (k₀ : ℝ) * ((1 + Real.posLog (‖bF d e‖ *
          √(‖(rdiag w : Matrix (Fin N) (Fin N) ℂ)‖ *
          ‖(rdiag w⁻¹ : Matrix (Fin N) (Fin N) ℂ)‖)) + l) *
          logQ (M ^ (-(2 * D₂ + 130))) w) := by ring
      _ ≤ k₀ * (ε₀ * R) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
      _ = _ := by ring
  · have hR := num.largeR
    have h1 : R * N ≤ M * M ^ (D₂ + 6) :=
      mul_le_mul hR.2.2 hNM (Nat.cast_nonneg _) hM0.le
    have h2 : 3 * (M ^ (-(2 * D₂ + 130)) * R * N) ≤ M ^ (-(D₂ + 17)) := by
      have h3 : 0 ≤ M ^ (-(2 * D₂ + 130)) := Real.rpow_nonneg hM0.le _
      calc 3 * (M ^ (-(2 * D₂ + 130)) * R * N)
          = 3 * (M ^ (-(2 * D₂ + 130)) * (R * N)) := by ring
        _ ≤ (M * M) * (M ^ (-(2 * D₂ + 130)) * (M * M ^ (D₂ + 6))) := by
            refine mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left h1 h3)
              (mul_nonneg h3 (mul_nonneg (by linarith) (Nat.cast_nonneg _))) (by positivity)
        _ = M ^ (2 : ℝ) * (M ^ (-(2 * D₂ + 130)) * (M ^ (1 : ℝ) * M ^ (D₂ + 6))) := by
            rw [Real.rpow_one, Real.rpow_two]
            ring
        _ = M ^ (2 + (-(2 * D₂ + 130) + (1 + (D₂ + 6)))) := by
            rw [← Real.rpow_add hM0, ← Real.rpow_add hM0, ← Real.rpow_add hM0]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have h4 := abs_nonneg (dS i)
    linarith

/-- A diagonal supported on the patch in the coordinates of the patch. -/
theorem diag_diag_patch {L : ℕ} {N : ℕ} {e : Fin N → Site L}
    (he : Function.Injective e) {u : Site L → ℝ} {q : Fin N → ℝ} (h1 : ∀ i, u (e i) = q i)
    (h2 : ∀ z, (∀ i, e i ≠ z) → u z = 0) :
    (rdiag u : Matrix (Site L) (Site L) ℂ) = inc e * rdiag q * (inc e)ᴴ := by
  ext x z
  have hE : (inc e * rdiag q * (inc e)ᴴ) x z =
      ∑ j, (if e j = x then (q j : ℂ) else 0) * (if e j = z then 1 else 0) := by
    simp only [Matrix.mul_apply, inc, of_apply, conjTranspose_apply, rdiag, diagonal_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp), ite_eq_left rfl]
    split_ifs <;> simp
  rw [hE]
  by_cases hx : ∃ i, e i = x
  · obtain ⟨i, rfl⟩ := hx
    rw [Finset.sum_eq_single i (fun j _ h => by simp [he.ne h]) (by simp)]
    simp only [rdiag, diagonal_apply, h1, ite_true]
    split_ifs <;> simp
  · push Not at hx
    rw [Finset.sum_eq_zero fun j _ => by simp [hx j], rdiag, diagonal_apply, h2 x hx]
    simp

/-- The union bound: `e^{C_Fp}` candidates and `L²` sites against `e^{−c_4k_0R} + e^{−R²/4}`. -/
theorem diag_total {CF p a b n : ℝ} {L : ℕ} [NeZero L] (hp : p = pVol L)
    (hn : n ≤ Real.exp (CF * p)) (ha : (CF + 62) * p + Real.log 2 ≤ a)
    (hb : (CF + 62) * p + Real.log 2 ≤ b) :
    n * (L : ℝ) ^ 2 * (Real.exp (-a) + Real.exp (-b)) ≤ ((L : ℝ) ^ 2) ^ (-61 : ℝ) := by
  have hL : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    positivity
  have hLe : (L : ℝ) ^ 2 = Real.exp (p - 1) := by
    rw [hp]
    unfold pVol
    rw [add_sub_cancel_left, Real.exp_log hL]
  have h1 : Real.exp (-a) + Real.exp (-b) ≤ Real.exp (-((CF + 62) * p)) := by
    have h2 : Real.exp (-((CF + 62) * p)) =
        Real.exp (-((CF + 62) * p + Real.log 2)) + Real.exp (-((CF + 62) * p + Real.log 2)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos]
      ring
    rw [h2]
    exact add_le_add (Real.exp_le_exp.2 (neg_le_neg ha)) (Real.exp_le_exp.2 (neg_le_neg hb))
  calc n * (L : ℝ) ^ 2 * (Real.exp (-a) + Real.exp (-b))
      ≤ Real.exp (CF * p) * Real.exp (p - 1) * Real.exp (-((CF + 62) * p)) := by
        rw [hLe]
        gcongr
    _ = Real.exp (-61 * p - 1) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (-61 * (p - 1)) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by
        rw [Real.rpow_def_of_pos hL, hLe, Real.log_exp]
        congr 1
        ring

end Anderson2D.Trans
