module

public import Anderson2D.PathWarm.TwUnitFrame
public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.PathWarm.TwLines
public import Anderson2D.PathWarm.TwScalarQ
public import Anderson2D.Return.TransferSquares
public import Anderson2D.Stage.CellsJoin

/-!
# The scalar lines at the transition

§20, "Propagation through the scalar and form tests": the field, the two form lines and the analytic
bound `‖Q‖ ≤ 𝔟^{−d/10⁴}`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

/-! ### The sizes of the errors -/

private theorem twsc_pow {q e 𝔟 : ℝ} (hq : 0 < q) (he : 0 < e) (h𝔟 : 0 < 𝔟)
    (h : q ^ (1 / e) ≤ 𝔟) : q * 𝔟 ^ (-e) ≤ 1 := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hq.le _) h he.le
  rw [← Real.rpow_mul hq.le, one_div_mul_cancel he.ne', Real.rpow_one] at h1
  rw [Real.rpow_neg h𝔟.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔟 _)]
  exact h1

/-- The errors of the field, form and analytic lines over the window `T = 60 log 𝔪` are at most
`ε = 𝔟^{−d/200}` for large `𝔟`, and `ε` is small against `𝔟^{−ϑ}` and `x = 𝔟^{−d/10⁴}`. -/
private theorem twsc_num {Cf CF CI Cg Co CQ E₂ B₀ Ab ϑ : ℝ} (h1 : 0 < Cf) (h2 : 0 < CF)
    (h3 : 0 < CI) (h4 : 0 < Cg) (h5 : 0 < Co) (h6 : 0 < CQ) (h7 : 0 ≤ E₂) (hB₀ : 0 ≤ B₀)
    (hAb : 1 ≤ Ab) (hϑ : ϑ ≤ dExp / 400) :
    ∃ M : ℝ, ∀ 𝔪 𝔟 L w : ℝ, M ≤ 𝔟 → 1 < 𝔟 → 𝔟 ≤ L → 1 ≤ 𝔪 → 𝔟 ≤ 𝔪 ^ 2 →
      Real.log 𝔪 ≤ Ab * Real.log 𝔟 → 0 ≤ w → w ≤ (B₀ + 1) * Real.log 𝔪 →
      let β := 𝔟 ^ (-(dExp / 100))
      let ε := 𝔟 ^ (-(dExp / 200))
      let x := 𝔟 ^ (-(dExp / 10000))
      let T := 60 * Real.log 𝔪
      ((3 / 2 * (Cf * (1 + w) * 𝔟 ^ (-(dExp / 24))) + L ^ (-(3 : ℝ))) * T +
          (3 / 2 * tStar 𝔟 + (β + L ^ (-(4 : ℝ)))) * (T + 1) ≤ ε ∧
        L⁻¹ + (2 * CF * (Cg * (1 + w) + 2) + 16 * CI) * β * T +
          (8 * E₂ * β + 2 * L⁻¹ + 4 * 𝔟 ^ (-bjExp)) * (T + 1) ≤ ε ∧
        CQ * ((Co * (1 + w) + 2) * 𝔟 ^ (-(dExp / 24))) +
          2 * (β + L * (L ^ (-(3 : ℝ)) * T + L ^ (-(4 : ℝ)))) ≤ ε) ∧
      14 * ε ≤ 𝔟 ^ (-ϑ) ∧ 64 * ε ≤ x ∧ x ≤ 1 / 32 ∧ 𝔪 ^ (-(0.19 : ℝ)) ≤ ε ∧
      𝔪 ^ (-(0.45 : ℝ)) ≤ ε ∧ 𝔟 ^ (-((1e-10 : ℝ) / 4000)) ≤ x / 32 := by
  set K₁ : ℝ := 90 * Cf * (B₀ + 2) + 274 with hK₁
  set K₂ : ℝ := 1 + 120 * CF * (Cg * (B₀ + 2) + 2) + 960 * CI + 61 * (8 * E₂ + 6) with hK₂
  set K₃ : ℝ := CQ * (Co * (B₀ + 2) + 2) + 124 with hK₃
  have hK1 : 0 ≤ K₁ := by positivity
  have hK2 : 0 ≤ K₂ := by positivity
  have hK3 : 0 ≤ K₃ := by positivity
  obtain ⟨M, -, hM⟩ := tw_scalar_small ((K₁ + K₂ + K₃) * Ab ^ 2) (by positivity)
  have hd : 0 < dExp := by norm_num [dExp]
  have he₀ : 0 < dExp / 200 - dExp / 10000 := by linarith
  refine ⟨max M (max ((14 : ℝ) ^ (1 / (dExp / 400))) (max
    ((64 : ℝ) ^ (1 / (dExp / 200 - dExp / 10000))) ((32 : ℝ) ^ (1 / (dExp / 10000))))), ?_⟩
  intro 𝔪 𝔟 L w hMb h𝔟 h𝔟L h𝔪 h𝔟𝔪 hlog hw0 hw β ε x T
  simp only [max_le_iff] at hMb
  obtain ⟨m1, m2, m3, m4⟩ := hMb
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hL0 : 0 < L := by linarith
  have hmono : ∀ {a b : ℝ}, a ≤ b → 𝔟 ^ a ≤ 𝔟 ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le h𝔟.le h
  have h𝔪ε : ∀ e : ℝ, dExp / 100 ≤ e → 𝔪 ^ (-e) ≤ ε := fun e he => by
    calc 𝔪 ^ (-e) ≤ 𝔪 ^ (-(dExp / 100)) := Real.rpow_le_rpow_of_exponent_le h𝔪 (by linarith)
      _ = (𝔪 ^ 2) ^ (-(dExp / 200)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; congr 1; push_cast; ring
      _ ≤ ε := Real.rpow_le_rpow_of_nonpos h𝔟0 h𝔟𝔪 (by linarith)
  have hx0 : 0 < x := Real.rpow_pos_of_pos h𝔟0 _
  have hx32 : x ≤ 1 / 32 := by have := twsc_pow (by norm_num) (by positivity) h𝔟0 m4; linarith
  refine ⟨?_, ?_, ?_, hx32, h𝔪ε _ (by norm_num [dExp]), h𝔪ε _ (by norm_num [dExp]), ?_⟩
  · obtain ⟨b24, bt, bt0, bL⟩ : 𝔟 ^ (-(dExp / 24)) ≤ β ∧ tStar 𝔟 ≤ β ∧ 0 ≤ tStar 𝔟 ∧
        ∀ e : ℝ, e ≤ -1 → L ^ e ≤ β := tw_scalar_beta h𝔟 h𝔟L
    have hβ0 : 0 ≤ β := Real.rpow_nonneg h𝔟0.le _
    have h240 : 0 ≤ 𝔟 ^ (-(dExp / 24)) := Real.rpow_nonneg h𝔟0.le _
    have hinv : L⁻¹ ≤ β := by rw [← Real.rpow_neg_one]; exact bL _ le_rfl
    have hξ : 𝔟 ^ (-bjExp) ≤ β := hmono (by norm_num [bjExp, dExp])
    have hξ0 : 0 ≤ 𝔟 ^ (-bjExp) := Real.rpow_nonneg h𝔟0.le _
    have hlogb := Real.log_nonneg h𝔟.le
    have hlogm := Real.log_nonneg h𝔪
    set u : ℝ := Ab * (1 + Real.log 𝔟) with hu
    have hu1 : 1 ≤ u := by nlinarith
    have hau : Real.log 𝔪 ≤ u := by nlinarith
    have hT0 : 0 ≤ T := by positivity
    have hT : T ≤ 60 * u := by linarith
    have hT1 : T + 1 ≤ 61 * u := by linarith
    have hw1 : 1 + w ≤ (B₀ + 2) * u := by nlinarith
    have hu2 : u ≤ u ^ 2 := by nlinarith
    have hsm : (K₁ + K₂ + K₃) * (u ^ 2 * β) ≤ ε := by
      refine le_trans (le_of_eq ?_) (hM 𝔟 m1)
      rw [hu]; ring
    clear_value β ε T u
    have hu0 : 0 ≤ u := by linarith
    have hB2 : 0 ≤ B₀ + 2 := by linarith
    have hu2β : 0 ≤ u ^ 2 * β := by positivity
    have hcu : ∀ c : ℝ, 0 ≤ c → c * β * u ≤ c * (u ^ 2 * β) ∧ c * β ≤ c * (u ^ 2 * β) :=
      fun c hc => ⟨by linarith [mul_le_mul_of_nonneg_left hu2 (mul_nonneg hc hβ0)],
        by linarith [mul_le_mul_of_nonneg_left (hu1.trans hu2) (mul_nonneg hc hβ0)]⟩
    have k1 := mul_nonneg hK1 hu2β
    have k2 := mul_nonneg hK2 hu2β
    have k3 := mul_nonneg hK3 hu2β
    have hpos : ∀ e : ℝ, 0 ≤ L ^ e := fun e => Real.rpow_nonneg hL0.le _
    refine ⟨?_, ?_, ?_⟩
    · have a1 : (3 / 2 * (Cf * (1 + w) * 𝔟 ^ (-(dExp / 24))) + L ^ (-(3 : ℝ))) * T ≤
          (3 / 2 * (Cf * ((B₀ + 2) * u) * β) + β) * (60 * u) := by
        have := bL (-3) (by norm_num)
        have := hpos (-3)
        gcongr
      have a2 : (3 / 2 * tStar 𝔟 + (β + L ^ (-(4 : ℝ)))) * (T + 1) ≤
          (3 / 2 * β + (β + β)) * (61 * u) := by
        have := bL (-4) (by norm_num)
        have := hpos (-4)
        gcongr
      have a3 := (hcu (547 / 2) (by norm_num)).1
      rw [hK₁] at hsm k1
      linarith
    · have a1 : (2 * CF * (Cg * (1 + w) + 2) + 16 * CI) * β * T ≤
          (2 * CF * (Cg * ((B₀ + 2) * u) + 2 * u) + 16 * CI) * β * (60 * u) := by
        gcongr
        linarith
      have a2 : (8 * E₂ * β + 2 * L⁻¹ + 4 * 𝔟 ^ (-bjExp)) * (T + 1) ≤
          (8 * E₂ * β + 2 * β + 4 * β) * (61 * u) := by gcongr
      have a3 := (hcu (960 * CI + 61 * (8 * E₂ + 6)) (by positivity)).1
      have a4 := (hcu 1 zero_le_one).2
      rw [hK₂] at hsm k2
      linarith
    · have hL3 : L * (L ^ (-(3 : ℝ)) * T + L ^ (-(4 : ℝ))) =
          L ^ (-(2 : ℝ)) * T + L ^ (-(3 : ℝ)) := by
        have e1 : L ^ (-(2 : ℝ)) = L * L ^ (-(3 : ℝ)) := by
          rw [show (-(2 : ℝ)) = 1 + (-(3 : ℝ)) by norm_num, Real.rpow_add hL0, Real.rpow_one]
        have e2 : L ^ (-(3 : ℝ)) = L * L ^ (-(4 : ℝ)) := by
          rw [show (-(3 : ℝ)) = 1 + (-(4 : ℝ)) by norm_num, Real.rpow_add hL0, Real.rpow_one]
        rw [mul_add, ← mul_assoc, ← e1, ← e2]
      have a1 : CQ * ((Co * (1 + w) + 2) * 𝔟 ^ (-(dExp / 24))) ≤
          CQ * ((Co * ((B₀ + 2) * u) + 2) * β) := by gcongr
      have a2 : L ^ (-(2 : ℝ)) * T ≤ β * (60 * u) :=
        mul_le_mul (bL _ (by norm_num)) hT hT0 hβ0
      have a3 := bL (-3) (by norm_num)
      have a4 := (hcu (CQ * (Co * (B₀ + 2)) + 120) (by positivity)).1
      have a5 := (hcu (CQ * 2 + 4) (by positivity)).2
      rw [hL3]
      rw [hK₃] at hsm k3
      linarith
  · have e : ε = 𝔟 ^ (-(dExp / 400)) * 𝔟 ^ (-(dExp / 400)) := by
      change 𝔟 ^ (-(dExp / 200)) = _
      rw [← Real.rpow_add h𝔟0]; congr 1; ring
    have a1 := twsc_pow (by norm_num) (by positivity) h𝔟0 m2
    have a2 : 𝔟 ^ (-(dExp / 400)) ≤ 𝔟 ^ (-ϑ) := hmono (by linarith)
    have a3 : 0 ≤ 𝔟 ^ (-(dExp / 400)) := Real.rpow_nonneg h𝔟0.le _
    rw [e]
    clear_value x ε
    nlinarith
  · have e : ε = 𝔟 ^ (-(dExp / 200 - dExp / 10000)) * x := by
      change 𝔟 ^ (-(dExp / 200)) = _ * 𝔟 ^ (-(dExp / 10000))
      rw [← Real.rpow_add h𝔟0]; congr 1; ring
    have a1 := twsc_pow (by norm_num) he₀ h𝔟0 m3
    have a2 := mul_le_mul_of_nonneg_right a1 hx0.le
    rw [e]
    linarith
  · have a1 : 𝔟 ^ (-((1e-10 : ℝ) / 4000)) ≤ x * x := by
      rw [← Real.rpow_add h𝔟0]
      exact hmono (by norm_num [dExp])
    have a2 := mul_le_mul_of_nonneg_left hx32 hx0.le
    linarith

/-! ### The start -/

/-- On the start event the incoming state of the first join has the root, the field and form bounds
of (19.4) [ts:flow] and `‖Q‖ ≤ 𝔟^{−d/4000}` by (13.5) [cl:smooth]. -/
private theorem twsc_start {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {E 𝔪 𝔟 cg ρ Ca ϑ aS bS Csp : ℝ} {jmax : ℕ} {m : ℂ}
    {g : GridNodes n} {Fam : Set (Site l → ℝ)}
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (hk0 : k 0 ≤ n)
    (ht : dExp * Real.log 𝔟 / 2 ≤ gridTime g (k 0))
    (hω : ω ∈ twStart' E 𝔪 𝔟 cg ρ Ca ϑ aS bS Csp jmax m g Fam (k 0)) :
    let d := stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0
    let U := stepTestBound_Uref (l := l) E 𝔪 m (gridTime g (k 0))
    (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome ∧
      (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ 𝔪 ^ (-(0.45 : ℝ))) ∧
      LoewnerLe ((1 - 𝔪 ^ (-(0.19 : ℝ))) • offConstInv U) d.Lap ∧
      LoewnerLe d.Lap ((1 + 𝔪 ^ (-(0.19 : ℝ))) • offConstInv U) ∧
      opNorm (analyticQ d.G d.β) ≤ 𝔟 ^ (-((1e-10 : ℝ) / 4000)) := by
  intro d U
  have hmin : k 0 ≤ min (k 0) n := le_min le_rfl hk0
  obtain ⟨-, hflow, hsplit, -⟩ := hω.1
  have h1 := hflow (k 0) hmin
  have h2 := hsplit (k 0) hmin (by rw [trunc_time g (k 0) _ hmin]; exact ht)
  dsimp only at h1 h2
  rw [trunc_X g (k 0) (1 / 𝔪) ω _ hmin, trunc_time g (k 0) _ hmin,
    trunc_root E (1 / 𝔪) ρ m g (k 0) ω _ hmin, ← stagePreE_zero E 𝔪 𝔟 ρ m g ℰ k ω] at h1 h2
  obtain ⟨hroot, -, -, hν, -, -, -, hlo, hhi⟩ := h1
  obtain ⟨_, _, e, -, -, -, -, -, -, he, hle⟩ := h2
  refine ⟨hroot, fun x => ?_, hlo, hhi, by linarith⟩
  have h3 := le_ciSup (f := fun x => ‖d.ν x - m / (m.im : ℂ)‖) (Finite.bddAbove_range _) x
  refine h3.trans (le_trans ?_ hν)
  exact le_add_of_nonneg_left (add_nonneg (tsEvent_bQty_nonneg _) (tsEvent_bSum_nonneg _ _ _))

/-! ### The lines -/

set_option maxHeartbeats 1000000 in
-- the constants of the three lines, the tests and the frame share one context
/-- §20 [tw:sec]: the scalar lines at the transition frame. -/
theorem twLines_scalar (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) (hϑ₁ : 0 < ϑ₁) :
    TwScLine κ c C ϑ₁ CspF := by
  intro t2 _ Ab hAb t4 _ Mo B₀ DS aρ CF Cc h5 t6 ht6
  obtain ⟨hB31, hDS, haρ, -, -⟩ := h5
  have hB₀ : 0 ≤ B₀ := by linarith
  have hd : 0 < dExp := by norm_num [dExp]
  refine ⟨0, fun L₀ hL₀s Cs jmax _ _ => ⟨1, dExp / 400, one_pos, by positivity, ?_⟩⟩
  intro C' ϑ h8 t8
  obtain ⟨-, -, -, hϑ, hϑd⟩ : 0 < Cs ∧ 0 ≤ jmax ∧ 1 ≤ C' ∧ 0 < ϑ ∧ ϑ ≤ dExp / 400 := h8
  have hL₀ : 1 ≤ L₀ := by
    have h1 : 2000 * Real.log 16 ≤ t6.L₀s := ht6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : 1 / 2 ≤ Real.log 16 := by
      have := Real.log_two_gt_d9
      have := Real.log_le_log two_pos (show (2 : ℝ) ≤ 16 by norm_num)
      linarith
    linarith
  set Cp : ℝ := max 1 t2.CP with hCp
  obtain ⟨C₁, A₁, hC₁, hA₁, htele⟩ := tw_scalar_tele
  obtain ⟨D, 𝔪i, hD, hcl⟩ := tw_scalar_inverse (4 / 3) (1 * (2 * B₀ + 64)) c C c C (B₀ + 1)
    (by norm_num) (by linarith) hc hC hc
  obtain ⟨Cf, hCf, hField⟩ := tw_scalar_field_path htele
  obtain ⟨CK, Cg, hCK, hCg, hForm⟩ := tw_scalar_form_path htele B₀ D hB₀ hD
  obtain ⟨Co, CQ, hCo, hCQ, hQ⟩ := tw_scalar_Q_path htele B₀ hB₀
  obtain ⟨M, hM⟩ := twsc_num hCf hCK hD hCg hCo hCQ (Nat.cast_nonneg ⌈2 * L₀⌉₊) hB₀ hAb hϑd
  obtain ⟨𝔪e, henv⟩ := tw_scalar_env κ c C Ab B₀ aρ ϑ hc hC hAb hB₀ haρ hϑ
  obtain ⟨Ag₀, 𝔪t, htest⟩ := twScalarTests_prob κ c C Ab B₀ DS aρ ϑ Cp L₀ hc hC hAb hB₀ hDS.le
    haρ hϑ (le_max_left _ _) (by linarith)
  set K : ℝ := 2 / c + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨max Ag₀ (4 * (A₁ + aρ + 40)), max (max 𝔪i (max 𝔪e 𝔪t)) (max (max 1 M ^ Ab)
    (max (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁) + 1)), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam _ ρ s₀ Λ Start
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨m1, m2, m3⟩, m4, m5⟩ := h𝔪
  refine ⟨_, htest _ 𝔪 𝔟 l E m n Ωs P g N k (le_max_left _ _) m3 hfr t2.CP C' Cc,
    fun ℰ hℰ => ?_⟩
  intro A B cx d₀ c₀
  have hs := hℰ.1.1
  have h1c : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  obtain ⟨⟨cg, Cγ, h⟩, -, hYlo, hYhi, hsy⟩ := henv _ _ 𝔪 𝔟 l E m n g N k m2 hfr
  obtain ⟨h𝔟0, -, h𝔪b, -, -, hlB, -, hm, -, hmesh, hdiv⟩ := hfr
  obtain ⟨hk, hkN, hk0, hsw, hlen⟩ := hdiv
  have hInv : twScalarTests_Inv l D (1 * (2 * B₀ + 64)) E 𝔪 m := fun H0 ν U p hst hp =>
    hcl 𝔪 m1 l hlB E m hm hYlo hYhi hsy H0 ν U p hst hp
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have h𝔟1 := h.h𝔟
  obtain ⟨h𝔟L, -, hL4, -⟩ := tw_scalar_sizes h
  have hL1 : 1 ≤ (l : ℝ) ^ 2 := by linarith
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans h.hl64
  have hMb : M ≤ 𝔟 := (le_max_right 1 M).trans
    ((Real.rpow_le_rpow_iff (by positivity) h𝔟0.le (by linarith)).1 (m4.trans h𝔪b))
  have hlog : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    rw [← Real.log_rpow h𝔟0]
    exact Real.log_le_log h𝔪0 h𝔪b
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hlogl : Real.log l ≤ (B₀ + 1) * Real.log 𝔪 := by
    rw [← Real.log_rpow h𝔪0]
    exact Real.log_le_log hl0 hlB
  obtain ⟨⟨nF, nK, nQ⟩, nΔ, nx, nx32, n19, n45, nst⟩ := hM 𝔪 𝔟 ((l : ℝ) ^ 2) (Real.log l) hMb
    h𝔟1 h𝔟L h𝔪1 h.h𝔟𝔪 hlog (Real.log_natCast_nonneg l) hlogl
  set ε : ℝ := 𝔟 ^ (-(dExp / 200)) with hε
  have hε0 : 0 ≤ ε := Real.rpow_nonneg h𝔟0.le _
  have hbig := max_le_iff.1 (show max (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁) ≤ 𝔪 - 1 by linarith)
  have hAg := le_max_right Ag₀ (4 * (A₁ + aρ + 40))
  have hsteps := fun ω => tw_scalar_steps (l := l) (Ωs := Ωs) g ω h𝔪1 hL1 hK0
    (by linarith : 0 < C₁) hA₁ haρ (by linarith [hbig.1]) (by linarith [hbig.2])
    (hmesh.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)))
  intro ω j hj hst hts hjn
  have hk0n : k 0 ≤ n := (hk.monotone (Nat.zero_le N)).trans hkN
  obtain ⟨hroot0, hν0, hlo0, hhi0, hQ0⟩ := twsc_start ℰ hk0n (by
    rw [hk0]; have := mul_nonneg hd.le (Real.log_nonneg h𝔟1.le); linarith) hst
  have R : Tw_ScalarRun E 𝔪 𝔟 ρ (𝔟 ^ (-ϑ)) (K * (l : ℝ) ^ 2) t2.CP C' Cp L₀ C₁ A₁ m g ℰ k ω
      N j :=
    { hCp := le_max_left _ _, hs := hs, hk := hk, hj := hj, hkN := hkN, hsw := hsw, hL₀ := hL₀
      hlen := hlen, hroot0 := hroot0
      htests := fun r hr => by have h2 := hts r hr; dsimp only at h2; rwa [h1c] at h2
      hjump := fun r hr => (hjn r hr).1.1, hact := fun r hr => (hjn r hr).1.2.1
      hstep := hsteps ω }
  -- the bundle at an earlier state
  have hOK : ∀ (dF : RespData l) (sF : ℝ) (d : RespData l) (s : ℝ), d.m = 1 / (1 / 𝔪 * m.im) →
      ProvBundleF t2 t4 t6 t8 cx (𝔟 ^ (-ϑ)) (↑Fam) Mo d₀ c₀ m dF sF d s →
      Tw_ScalarOK E 𝔪 𝔟 t2.CP C' (𝔟 ^ (-ϑ)) Cp m d s := by
    intro dF sF d s hdm hP
    obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩, -, o10, -⟩ :=
      (ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1 hP.1
    unfold Tw_ScalarOK passDiagData_OK
    rw [← hdm]
    exact ⟨⟨o1, o2, o3, o4, o5, o6.trans o7, le_rfl, o8, o9⟩, fun w hw x =>
      (o10 w (by exact_mod_cast hw) x).trans (le_max_right _ _)⟩
  have hDm : ∀ i, (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).m = 1 / (1 / 𝔪 * m.im) := fun i => by
    unfold stageDataE
    split_ifs <;> rfl
  -- the start in the form of the lines
  obtain ⟨hUT, hU0, hUP, hUdet⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cγ h.hcg hm h.hfree (gridTime g (k 0))
    (stb_time_nonneg g (k 0))
  have hUb := tw_scalar_inv_nonneg hUT hUP hUdet hU0
  have hwid := fun (a b : ℝ) (hab : a ≤ b) => stb_smul_mono hUb hab
  have hF := fun s i' (hat : Tw_ScalarAt E 𝔪 𝔟 ρ (𝔟 ^ (-ϑ)) t2.CP C' Cp m g ℰ k ω j s i') =>
    hField l h R hat (fun x => (hν0 x).trans n45) h𝔟L nF
  have hK' := hForm l h R hInv hF (fun f => (hwid _ _ (by linarith) f).trans (hlo0 f))
    (fun f => (hhi0 f).trans (hwid _ _ (by linarith) f)) nK nΔ
  have hQ' := hQ l h R (by rw [← lateSmoothSteps_opNorm_eq]; exact hQ0.trans nst) nQ nx nx32
  have hAll : ∀ s i', Tw_ScalarAt E 𝔪 𝔟 ρ (𝔟 ^ (-ϑ)) t2.CP C' Cp m g ℰ k ω j s i' →
      ScalarLines (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i') d₀ c₀ (gridTime g i') m 𝔟
        (𝔟 ^ (-ϑ)) := fun s i' hat =>
    ⟨fun x => (hF s i' hat x).trans (by linarith), (hK' s i' hat).1, (hK' s i' hat).2,
      (lateSmoothSteps_opNormLe_iff (Real.rpow_nonneg h𝔟0.le _)).2 (hQ' s i' hat)⟩
  constructor
  · intro i hi hik hOrd hOrdP
    change ScalarLines (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) d₀ c₀ (gridTime g i) m 𝔟 (𝔟 ^ (-ϑ))
    set s := Nat.findGreatest (fun s => k s ≤ i) (j + 1) with hsdef
    have hsj : s ≤ j + 1 := Nat.findGreatest_le _
    have hks : k s ≤ i := Nat.findGreatest_spec (P := fun s => k s ≤ i) (Nat.zero_le _) hi
    have hlt : i < k (s + 1) := by
      rcases hsj.lt_or_eq with h' | h'
      · by_contra hc
        exact Nat.findGreatest_is_greatest (P := fun s => k s ≤ i) (n := j + 1) (k := s + 1)
          (by omega) (by omega) (not_lt.1 hc)
      · rw [h']
        exact lt_of_le_of_lt hik (hk (Nat.lt_succ_self _))
    rw [← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω s i hks hlt]
    exact hAll s i ⟨hsj, hks, hlt.le, fun h' => le_antisymm (h' ▸ hik) hks,
      fun i' h1 h2 => hOK _ _ _ _ (hDm i') (hOrd i' h1 h2),
      fun r hr => hOK _ _ _ _ rfl (hOrdP r ((hk.monotone hr).trans hks))⟩
  · intro j' hj1 hj' hOrd hOrdP
    obtain ⟨r, rfl⟩ : ∃ r, j' = r + 1 := ⟨j' - 1, by omega⟩
    change ScalarLines (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)) d₀ c₀ (gridTime g (k (r + 1))) m 𝔟
      (𝔟 ^ (-ϑ))
    rw [← stageRunDataE_eq_pre]
    exact hAll r _ ⟨by omega, hk.monotone (Nat.le_succ r), le_rfl, fun h' => by omega,
      fun i' h1 h2 => hOK _ _ _ _ (hDm i') (hOrd i' h1 h2),
      fun r' hr' => hOK _ _ _ _ rfl (hOrdP r' (by omega))⟩

end Anderson2D.PathWarm
