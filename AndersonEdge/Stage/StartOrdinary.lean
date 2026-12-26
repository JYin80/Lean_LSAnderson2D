module

public import AndersonEdge.Stage.StartEvent

/-!
# The first ordinary state of the warm stage (§18.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

/-- The side exponent `B₀` enters the clean hypotheses of §17.3 only through `l ≤ u^{B₀+1}`, so
for `u ≥ 1` they hold at every larger exponent. -/
private theorem startOrdinary_side {Ab B₀ B₁ c C u γ 𝔟 : ℝ} {l : ℕ} [NeZero l] {E : ℝ} {m : ℂ}
    (hB : B₀ ≤ B₁) (hu : 1 ≤ u) (h : EdgeClean Ab B₀ c C u γ 𝔟 l E m) :
    EdgeClean Ab B₁ c C u γ 𝔟 l E m := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, he1, he2, hf⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7,
    h8.trans (Real.rpow_le_rpow_of_exponent_le hu (by linarith)), h9⟩, he1, he2, hf⟩

/-- Lower bounds of `𝔟` from `u ≤ 𝔟^{A_b}` (§17.1). -/
private theorem startOrdinary_base {Ab u 𝔟 x : ℝ} (hAb : 1 ≤ Ab) (h𝔟 : 0 < 𝔟) (hmb : u ≤ 𝔟 ^ Ab)
    (hx : 0 ≤ x) (h : x ^ Ab ≤ u) : x ≤ 𝔟 :=
  (Real.rpow_le_rpow_iff hx h𝔟.le (by linarith)).1 (h.trans hmb)

/-- `𝔟 > 1` from `1 < u ≤ 𝔟^{A_b}` (§17.1). -/
private theorem startOrdinary_one_lt {Ab u 𝔟 : ℝ} (hAb : 1 ≤ Ab) (hu : 1 < u) (h𝔟 : 0 < 𝔟)
    (h : u ≤ 𝔟 ^ Ab) : 1 < 𝔟 := by
  by_contra h1
  exact absurd (h.trans (Real.rpow_le_one h𝔟.le (not_lt.1 h1) (by linarith))) (not_le.2 hu)

/-- The state before the first join on the start event, for every correction: a positive solution
with the comparison of §17.3 for some value `b` of the sum of `b(s)`, `‖Q‖ ≤ 𝔟^{−dExp/4}`,
`J₀ ≤ 𝔟^{.0033}`, the smoothing (17.8) [eq:W8] with error `𝔟^{−dExp/10000}`, the widths (17.6)
[eq:W6] and the spatial bounds of §18.2. -/
theorem edgeStart_state (c C ϑ₁ Ab B₀ aρ Ca : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (haρ : 19 ≤ aρ) (hCa : 0 < Ca) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 l E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (k : ℕ → ℕ), k 0 ≤ n → gridTime g (k 0) = dExp * Real.log 𝔟 →
    ∀ (aS bS Csp : ℝ) (jmax : ℕ) (Fam : Set (Site l → ℝ)),
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ ω ∈ edgeStart (Ωs := Ωs) E u γ 𝔟 c ρ Ca ϑ₁ aS bS Csp jmax m g (k 0) Fam,
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
      let d := stagePreE E u γ 𝔟 ρ m g ℰ k ω 0
      let d₀ := clData E u γ m.im (0, 0) (fun _ => m)
      RootState d ∧ (∃ b : ℝ, 0 ≤ b ∧ TsFlowAt d d₀ m (dExp * Real.log 𝔟) u 𝔟 Ca b) ∧
        opNorm (analyticQ d.G d.β) ≤ 𝔟 ^ (-(dExp / 4)) ∧ d.J 0 ≤ 𝔟 ^ (0.0033 : ℝ) ∧
        SmoothSplit d Ca (𝔟 ^ (-(dExp / 10000))) ∧ TsWidth d u 𝔟 Ca ϑ₁ ∧
        SpatialFirst d Fam aS bS (𝔟 ^ dExp) Csp := by
  have _ := hB₀
  obtain ⟨u₁, hend⟩ := edgeGood_end c C Ab (max B₀ 41) aρ Ca hc hC hAb
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) haρ hCa
  refine ⟨max u₁ 2, fun u γ 𝔟 hu l _ E m hE n Ωs _ g k hk hs aS bS Csp jmax Fam => ?_⟩
  intro ρ ω hω ℰ d d₀
  have hu2 : 2 ≤ u := (le_max_right _ _).trans hu
  obtain ⟨-, -, h𝔟0, -, hub, -⟩ := hE.base
  have h𝔟1 : 1 < 𝔟 := startOrdinary_one_lt hAb (by linarith) h𝔟0 hub
  -- the grid of the first `k 0` steps ends at `s₀`
  have hlast : (truncNodes g (k 0)).time (Fin.last (min (k 0) n)) = dExp * Real.log 𝔟 := by
    rw [← hs, ← trunc_time g (k 0) (k 0) (le_min le_rfl hk), gridTime]
    refine congrArg (truncNodes g (k 0)).time (Fin.ext ?_)
    simp only [Fin.val_last]
    omega
  obtain ⟨-, hR, hQ, hsm, -, -⟩ := hend u γ 𝔟 ((le_max_left _ _).trans hu) l E m
    (startOrdinary_side (le_max_left B₀ 41) (by linarith) hE) (min (k 0) n) (truncΩ Ωs (k 0))
    (truncNodes g (k 0)) hlast ϑ₁ aS bS Csp jmax Fam (truncSpace (k 0) ω) hω
  have hD := (trunc_node E u γ ρ m g ω hk (min (k 0) n) (min_le_left _ _)).2.2.2.1
  rw [hD, min_eq_left hk] at hR hQ hsm
  obtain ⟨hclean, -, -, hwidth, hsp⟩ := edgeStart_node hk hω
  obtain ⟨-, hflow, -⟩ := hclean (k 0) le_rfl
  rw [hs] at hflow
  have hd : d = edgeDk E u γ ρ m g ω (k 0) := (edgeStart_pre E u γ 𝔟 ρ m g ℰ k ω).1
  rw [hd]
  refine ⟨hR, ⟨_, tsEvent_bSum_nonneg _ _ _, hflow⟩, hQ, hflow.1.trans ?_, hsm, hwidth, hsp⟩
  rw [show Real.exp (7 * (dExp * Real.log 𝔟)) = 𝔟 ^ (7 * dExp) by
    rw [Real.rpow_def_of_pos h𝔟0]; ring_nf, ← Real.rpow_add h𝔟0]
  exact Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp])

/-- The field bound at rate `u^{−.45}` from the comparison of §17.3. -/
private theorem startOrdinary_field {l : ℕ} [NeZero l] {d d₀ : RespData l} {m : ℂ}
    {s u 𝔟 Ca bI : ℝ} (hY : 0 < m.im) (hb : 0 ≤ bI) (h : TsFlowAt d d₀ m s u 𝔟 Ca bI) :
    (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ u ^ (-(0.45 : ℝ))) ∧
      ∀ x, |d.y x - 1| ≤ u ^ (-(0.45 : ℝ)) := by
  have hν : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ u ^ (-(0.45 : ℝ)) := fun x => by
    have h1 : ‖d.ν x - m / (m.im : ℂ)‖ ≤ supNorm (fun x => d.ν x - m / (m.im : ℂ)) :=
      le_ciSup (f := fun x => ‖d.ν x - m / (m.im : ℂ)‖) (Set.finite_range _).bddAbove x
    have h2 := h.2.2.1
    have h3 := tsEvent_bQty_nonneg d
    linarith
  refine ⟨hν, fun x => ?_⟩
  have h1 : (d.ν x - m / (m.im : ℂ)).im = d.y x - 1 := by
    rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne']
    rfl
  rw [← h1]
  exact (Complex.abs_im_le_norm _).trans (hν x)

/-- The ordinary bounds of §18.3 at one root state at time `s₀ = dExp log 𝔟` with the comparison of
§17.3, the split (17.8) [eq:W8] and the widths (17.6) [eq:W6], for caps with the margins of the
start of the warm stage. -/
private theorem startOrdinary_ord {l : ℕ} [NeZero l] {C₀ C' B₀ u 𝔟 ϑ ϑ₁ Bs Ca CP bI : ℝ} {m : ℂ}
    {d d₀ : RespData l}
    (hbas : ∀ (l : ℕ) [NeZero l] (d : RespData l), RootState d →
      OpNormLe (analyticQ d.G d.β) (1 / 4) → ∀ Δ : ℝ, Δ ≤ 1 / 2 →
      (∀ x, 1 - Δ ≤ d.y x ∧ d.y x ≤ 1 + Δ) →
      (∀ x, ‖d.v x‖ ≤ C₀ * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m)) ∧
      OpNormLe d.Vc (C₀ * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m)))
    (hC₀ : 0 < C₀) (hB₀ : 0 ≤ B₀ + 1) (hC' : (B₀ + 2) * C₀ ≤ C') (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ ϑ₁)
    (hϑ2 : ϑ ≤ 1 / 20) (hBs : 0 < Bs) (hCa : 0 < Ca) (hCP : Ca ≤ CP) (hCP1 : 1 ≤ CP)
    (hu1 : 1 ≤ u) (h𝔟1 : 1 < 𝔟) (h𝔟u : 𝔟 ≤ u ^ (2 : ℝ)) (hY : 0 < m.im)
    (b2 : 2 ^ (1 / ϑ) ≤ 𝔟) (b4 : 4 ^ ((10 : ℝ) ^ 14) ≤ 𝔟) (hlB : (l : ℝ) ≤ u ^ (B₀ + 1))
    (hRS : RootState d) (hb : 0 ≤ bI)
    (hfl : TsFlowAt d d₀ m (dExp * Real.log 𝔟) u 𝔟 Ca bI)
    (hsm : SmoothSplit d Ca (𝔟 ^ (-(dExp / 10000)))) (hwidth : TsWidth d u 𝔟 Ca ϑ₁)
    (hA2 : u ^ (0.46 : ℝ) ≤ twA u 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) ^ 2)
    (hB0 : 𝔟 ^ (0.0033 : ℝ) ≤
      u ^ (-(0.9 : ℝ)) * twBflat Bs u 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟))
    (hBK : twBflat Bs u 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) ≤ d.m * 𝔟 ^ (-(dExp / 12))) :
    Ordinary d d₀ (d₀.β / d₀.m) (dExp * Real.log 𝔟) m 𝔟 (Real.log u)
      (twA u 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟))
      (twBflat Bs u 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) CP C' (𝔟 ^ (-ϑ)) := by
  obtain ⟨hν', hy'⟩ := startOrdinary_field hY hb hfl
  obtain ⟨hJ, -, -, -, -, -, hlow, hupp⟩ := hfl
  have hu0 : 0 < u := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔟1' : 1 ≤ 𝔟 := h𝔟1.le
  set s₀ := dExp * Real.log 𝔟 with hs₀
  have hmass : ∀ x, 0 < d.mass x := fun x =>
    mul_pos (div_pos hRS.1 hRS.2.1) (pow_pos (fixed_y_pos hRS x) 2)
  have hop : ∀ M : Matrix (Site l) (Site l) ℂ, 0 ≤ opNorm M := fun _ =>
    Real.sInf_nonneg fun _ h => h.1
  obtain ⟨hQd, hmixC, hmixN, hpw, -⟩ := hwidth
  obtain ⟨T, R, e, hPTR, -, hTsym, -, hTsup, hRb, he, hsum⟩ := hsm
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 𝔟 ^ (-ϑ) := ⟨_, rfl⟩
  rw [← hΔ]
  have hΔ2 : Δ ≤ 1 / 2 := by
    have h4 := Real.rpow_le_rpow_of_nonpos (by positivity) b2 (neg_nonpos.2 hϑ0.le)
    have h5 : ((2 : ℝ) ^ (1 / ϑ)) ^ (-ϑ) = 1 / 2 := by
      rw [← Real.rpow_mul zero_le_two, show 1 / ϑ * -ϑ = -1 by field_simp, Real.rpow_neg_one,
        one_div]
    rw [hΔ]
    exact h4.trans_eq h5
  have hpΔ : u ^ (-(0.1 : ℝ)) ≤ Δ := by
    have h4 := Real.rpow_le_rpow_of_nonpos h𝔟0 h𝔟u (neg_nonpos.2 hϑ0.le)
    rw [← Real.rpow_mul hu0.le] at h4
    rw [hΔ]
    exact (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)).trans h4
  have h45 : u ^ (-(0.45 : ℝ)) ≤ Δ :=
    (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)).trans hpΔ
  have h19 : u ^ (-(0.19 : ℝ)) ≤ Δ :=
    (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)).trans hpΔ
  have hν : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ := fun x => (hν' x).trans h45
  have hyΔ : ∀ x, |d.y x - 1| ≤ Δ := fun x => (hy' x).trans h45
  -- the analytic gap
  have hQ : OpNormLe (analyticQ d.G d.β) (𝔟 ^ (-(dExp / 10000))) := fun v =>
    (opNormLe_opNorm (analyticQ d.G d.β) v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hop _) (by linarith) 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hQ4 : OpNormLe (analyticQ d.G d.β) (1 / 4) := by
    have h1 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 := by
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) b4
        (show -(dExp / 10000) ≤ 0 by norm_num [dExp])
      have h3 : ((4 : ℝ) ^ ((10 : ℝ) ^ 14)) ^ (-(dExp / 10000)) = 1 / 4 := by
        rw [← Real.rpow_mul (by norm_num),
          show (10 : ℝ) ^ 14 * -(dExp / 10000) = -1 by norm_num [dExp], Real.rpow_neg_one,
          one_div]
      exact h2.trans_eq h3
    exact fun v => (hQ v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.rpow_nonneg h𝔟0.le _) h1 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- the comparison with the reference Laplacian
  have hR0 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (refL d₀.Lap (d₀.β / d₀.m) s₀ *ᵥ f) := fun f => by
    have h1 := hlow f
    have h2 := hupp f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2
    have h3 : 0 < u ^ (-(0.19 : ℝ)) := Real.rpow_pos_of_pos hu0 _
    by_contra h4
    push Not at h4
    nlinarith [mul_neg_of_pos_of_neg h3 h4]
  have hL1 : LoewnerLe ((1 - Δ) • refL d₀.Lap (d₀.β / d₀.m) s₀) d.Lap := fun f => by
    refine le_trans ?_ (hlow f)
    rw [smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (hR0 f)
  have hL2 : LoewnerLe d.Lap ((1 + Δ) • refL d₀.Lap (d₀.β / d₀.m) s₀) := fun f => by
    refine (hupp f).trans ?_
    rw [smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (hR0 f)
  -- the mixed norms
  have hmix : ∀ {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ}, s ≤ t → MixLe d.mass M s →
      MixLe d.mass M t := fun hst h v => (h v).trans (mul_le_mul_of_nonneg_right hst
    (Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (Real.rpow_nonneg (hmass x).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _))
  have hmixC' : MixLe d.mass d.C (twA u 𝔟 s₀ s₀ ^ 2) :=
    hmix ((Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)).trans hA2) hmixC
  have hmixN' : ∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w)
      (CP * 𝔟 ^ aExp * twA u 𝔟 s₀ s₀ ^ 2) := fun w hw => by
    refine hmix (((Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)).trans hA2).trans ?_)
      (hmixN w hw)
    have h1 : 1 ≤ 𝔟 ^ aExp := Real.one_le_rpow h𝔟1' (by norm_num [aExp])
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hCP1 h1)
  -- the smoothing line
  have hPline : ∀ f : Site l → ℝ, fieldNorm 2 d.mass (pKer d *ᵥ f) ≤
      CP * fieldNorm 1 d.mass f + 𝔟 ^ (-(dExp / 10000)) * fieldNorm 2 d.mass f := fun f => by
    have h := smooth_line_of_split (M := pKer d) hmass hCa.le he
      (fun a b => by simp only [pKer, of_apply]; exact hPTR a b) hTsym hTsup hRb f
    have he' : e ≤ 𝔟 ^ (-(dExp / 10000)) := by
      have h3 := hop (analyticQ d.G d.β)
      linarith
    have h0 : ∀ p : ℝ, 0 ≤ fieldNorm p d.mass f := fun p => Real.rpow_nonneg (Finset.sum_nonneg
      fun x _ => mul_nonneg (hmass x).le (Real.rpow_nonneg (abs_nonneg _) _)) _
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hCP (h0 1))
      (mul_le_mul_of_nonneg_right he' (h0 2)))
  -- the scalar moment
  have hB1 : d.J 0 ≤ twBflat Bs u 𝔟 s₀ s₀ := by
    have h1 : 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * s₀) ≤ 𝔟 ^ (0.0033 : ℝ) := by
      rw [hs₀, show Real.exp (7 * (dExp * Real.log 𝔟)) = 𝔟 ^ (7 * dExp) by
        rw [Real.rpow_def_of_pos h𝔟0]; ring_nf, ← Real.rpow_add h𝔟0]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1' (by norm_num [dExp])
    have hBp : 0 ≤ twBflat Bs u 𝔟 s₀ s₀ := by
      unfold twBflat
      positivity
    have h2 : u ^ (-(0.9 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
    exact ((hJ.trans h1).trans hB0).trans (mul_le_of_le_one_left hBp h2)
  have hVc : OpNormLe d.Vc (C' * (1 + Real.log u) * Real.sqrt (d.J 0 / d.m)) := by
    have h1 := (hbas l d hRS hQ4 Δ hΔ2 fun x => by
      have := abs_le.1 (hyΔ x)
      exact ⟨by linarith, by linarith⟩).2
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have h2 : 0 ≤ Real.log l := Real.log_nonneg hl1
    have hul : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hlogl : Real.log l ≤ (B₀ + 1) * Real.log u := by
      have h2 := Real.log_le_log (by linarith) hlB
      rwa [Real.log_rpow hu0] at h2
    have h3 : C₀ * (1 + Real.log l) ≤ C' * (1 + Real.log u) := by
      have h4 : C₀ * (1 + Real.log l) ≤ C₀ * ((B₀ + 2) * (1 + Real.log u)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₀.le
      have h5 := mul_le_mul_of_nonneg_right hC' (by linarith : 0 ≤ 1 + Real.log u)
      linarith
    have h5 : 0 ≤ C₀ * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m) :=
      mul_nonneg (mul_nonneg hC₀.le (by linarith)) (Real.sqrt_nonneg _)
    exact fun v => (h1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h5
      (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)) 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine ⟨hν, hL1, hL2, hQ, fun x => ?_, hB1, ?_, hVc, hmixC',
    fun w hw x => (hpw w hw x).trans hCP, hmixN', hPline⟩
  · rw [hΔ]
    exact (hQd x).trans (Real.rpow_le_rpow_of_exponent_le h𝔟1' (by linarith))
  · exact hBK

/-- The ordinary bounds of §18.3 before the first join, with the caps `A`, `B_♭` of the warm stage
and the error `𝔟^{−ϑ}`: for `C_P` above a constant of `C_a`, for `C` above and `ϑ` below constants
of `c, C, ϑ₁, B₀`, on the start event and for every correction; and `J₀ ≤ u^{−.9}B_♭(s₀)`. -/
theorem edgeStart_ordinary (c C ϑ₁ B₀ Ca : ℝ) (hc : 0 < c) (hC : 0 < C) (hϑ₁ : 0 < ϑ₁)
    (hB₀ : 0 ≤ B₀) (hCa : 0 < Ca) :
    ∃ CPs C₀ ϑ₀ : ℝ, 0 < CPs ∧ 0 < C₀ ∧ 0 < ϑ₀ ∧ ∀ CP Bs Ab aρ C' ϑ : ℝ, CPs ≤ CP → 0 < Bs →
    1 ≤ Ab → 19 ≤ aρ → C₀ ≤ C' → 0 < ϑ → ϑ ≤ ϑ₀ →
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 l E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (k : ℕ → ℕ), k 0 ≤ n → gridTime g (k 0) = dExp * Real.log 𝔟 →
    ∀ (aS bS Csp : ℝ) (jmax : ℕ) (Fam : Set (Site l → ℝ)),
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let s₀ := dExp * Real.log 𝔟
    ∀ ω ∈ edgeStart (Ωs := Ωs) E u γ 𝔟 c ρ Ca ϑ₁ aS bS Csp jmax m g (k 0) Fam,
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
      let d := stagePreE E u γ 𝔟 ρ m g ℰ k ω 0
      let d₀ := clData E u γ m.im (0, 0) (fun _ => m)
      Ordinary d d₀ (d₀.β / d₀.m) s₀ m 𝔟 (Real.log u) (twA u 𝔟 s₀ s₀) (twBflat Bs u 𝔟 s₀ s₀) CP C'
        (𝔟 ^ (-ϑ)) ∧ d.J 0 ≤ u ^ (-(0.9 : ℝ)) * twBflat Bs u 𝔟 s₀ s₀ := by
  obtain ⟨C₀, hC₀, hbas⟩ := ord_basic
  have hB2 : 0 < B₀ + 2 := by linarith
  refine ⟨max Ca 1, (B₀ + 2) * C₀, min ϑ₁ (1 / 20), lt_max_of_lt_right one_pos,
    mul_pos hB2 hC₀, lt_min hϑ₁ (by norm_num), ?_⟩
  intro CP Bs Ab aρ C' ϑ hCP hBs hAb haρ hC' hϑ0 hϑ
  have hCaP : Ca ≤ CP := (le_max_left _ _).trans hCP
  have hCP1 : 1 ≤ CP := (le_max_right _ _).trans hCP
  obtain ⟨u₁, hst⟩ := edgeStart_state c C ϑ₁ Ab B₀ aρ Ca hc hC hAb hB₀ haρ hCa
  obtain ⟨u₂, h2⟩ := tw_capHyp c C Ab Bs hc hC hAb hBs
  obtain ⟨u₃, h3⟩ := tw_margin c C Ab Bs hc hC hAb hBs
  refine ⟨max (max u₁ u₂) (max u₃ (max 8 (max ((2 ^ (1 / ϑ)) ^ Ab)
    ((4 ^ ((10 : ℝ) ^ 14)) ^ Ab)))), ?_⟩
  intro u γ 𝔟 hu l _ E m hE n Ωs _ g k hk hs aS bS Csp jmax Fam ρ s₀ ω hω ℰ d d₀
  simp only [max_le_iff] at hu
  obtain ⟨⟨h1, h2'⟩, h3', h8, hϑu, h4u⟩ := hu
  obtain ⟨-, -, h𝔟0, h𝔟2, hub, -, -, hlB, -⟩ := hE.base
  have hu1 : 1 ≤ u := by linarith
  have hY : 0 < m.im := hc.trans_le hE.free.im_ge
  have hYup : m.im ≤ C * (2 + Real.log u) := hE.free.im_le.trans
    (le_mul_of_one_le_right hC.le (by linarith [Real.log_nonneg hu1]))
  have hcap := h2 u 𝔟 m.im h2' h𝔟0 h𝔟2 hub hE.free.im_ge hYup
  obtain ⟨-, hA2, hB0⟩ := h3 u 𝔟 m.im h3' h𝔟0 h𝔟2 hub hE.free.im_ge hYup
  have b2 : 2 ^ (1 / ϑ) ≤ 𝔟 := startOrdinary_base hAb h𝔟0 hub (by positivity) hϑu
  have b4 : 4 ^ ((10 : ℝ) ^ 14) ≤ 𝔟 := startOrdinary_base hAb h𝔟0 hub (by positivity) h4u
  have h𝔟1 : 1 < 𝔟 := startOrdinary_one_lt hAb (by linarith) h𝔟0 hub
  have h𝔟u : 𝔟 ≤ u ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  obtain ⟨hRS, ⟨b, hb, hfl⟩, -, hJ, hsm, hwidth, -⟩ :=
    hst u γ 𝔟 h1 l E m hE n Ωs g k hk hs aS bS Csp jmax Fam ω hω ℰ
  have hdm : d.m = u / m.im := by
    have hd : d = edgeDk E u γ ρ m g ω (k 0) := (edgeStart_pre E u γ 𝔟 ρ m g ℰ k ω).1
    rw [hd]
    simp only [edgeDk, clData]
  refine ⟨startOrdinary_ord hbas hC₀ (by linarith) hC' hϑ0 (hϑ.trans (min_le_left _ _))
    (hϑ.trans (min_le_right _ _)) hBs hCa hCaP hCP1 hu1 h𝔟1 h𝔟u hY b2 b4 hlB hRS hb hfl hsm
    hwidth hA2 hB0 ?_, hJ.trans hB0⟩
  rw [hdm]
  exact (hcap.2.1 _ le_rfl).2.2.2

/-- The fixed-shift ratios of §18.3 [sec:mixture] at a state frozen at itself, with ratio `1/2`,
from bounds of `‖C‖_mix` and `‖N_ω‖_mix` that are smaller than `U` by a constant factor. -/
private theorem startOrdinary_fixed {l : ℕ} [NeZero l] {d : RespData l} {η 𝔟 U t₁ t₂ vlo vhi : ℝ}
    (hd : fixed_Near d η) (h𝔟 : 1 ≤ 𝔟) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (h1 : t₁ ≤ 1 / 2 * U)
    (h2 : 34 / 25 * t₂ ≤ 1 / 2 * U) (hC : MixLe d.mass d.C t₁)
    (hN : ∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) t₂) :
    FixedRatioLine d d 𝔟 U (1 / 2) vlo vhi := by
  have hRS := hd.1
  have hβ : 0 < d.β := hRS.1
  have hκ : 0 < Real.sqrt (d.m * d.β) := Real.sqrt_pos.2 (mul_pos hRS.2.1 hβ)
  have hU : 0 ≤ U := by linarith
  have ha : 1 ≤ 𝔟 ^ aExp := Real.one_le_rpow h𝔟 (by norm_num [aExp])
  rw [fixed_ratio_iff hRS hRS (by linarith) (by linarith)]
  refine ⟨fixed_mix_mono ((fixed_C_iff hRS ht₁).1 hC) ?_, fun v hv => ?_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hκ.le
  · have hv0 : 0 ≤ v := by
      obtain ⟨e, rfl, -⟩ := hv
      positivity
    have hw : 1 ≤ 1 + v / d.β := by linarith [div_nonneg hv0 hβ.le]
    have hwβ : (1 + v / d.β) * d.β = d.β + v := by field_simp
    have h3 := fixed_form_passive hd hv0 hw hwβ.le ht₂ (hN _ hw)
    rw [hwβ, div_self (by linarith : d.β + v ≠ 0), one_mul] at h3
    refine fixed_imPart_of_form (fixed_res hRS hv0) (fixed_form_mono h3 ?_)
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hκ.le
    have h4 : (1 + 18 * η) * t₂ ≤ 34 / 25 * t₂ :=
      mul_le_mul_of_nonneg_right (by linarith [hd.2.2.1]) ht₂
    have h5 : U ≤ 𝔟 ^ aExp * U := le_mul_of_one_le_left hU ha
    linarith

/-- The margin of the fixed shifts of §18.3 [sec:mixture] at the start: on the start event, for
every correction, the fixed-shift ratios at the state before the first join are at most `1/2`
against `A(s₀)²`, at every dyadic shift between `β_{s_w}/2` and `u^{199}/γ`. -/
theorem edgeStart_margins (c C ϑ₁ Ab B₀ aρ Ca : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (haρ : 19 ≤ aρ) (hCa : 0 < Ca) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 l E m →
    let s₀ := dExp * Real.log 𝔟
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (k : ℕ → ℕ), k 0 ≤ n → gridTime g (k 0) = dExp * Real.log 𝔟 →
    ∀ (aS bS Csp : ℝ) (jmax : ℕ) (Fam : Set (Site l → ℝ)),
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ ω ∈ edgeStart (Ωs := Ωs) E u γ 𝔟 c ρ Ca ϑ₁ aS bS Csp jmax m g (k 0) Fam,
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
      let d := stagePreE E u γ 𝔟 ρ m g ℰ k ω 0
      FixedRatioLine d d 𝔟 (twA u 𝔟 s₀ s₀ ^ 2) (1 / 2)
        (m.im ^ 2 * remVar γ (60 * Real.log u) / 2) (u ^ (199 : ℝ) / γ) := by
  obtain ⟨u₁, hst⟩ := edgeStart_state c C ϑ₁ Ab B₀ aρ Ca hc hC hAb hB₀ haρ hCa
  obtain ⟨u₃, h3⟩ := tw_margin c C Ab 1 hc hC hAb one_pos
  refine ⟨max u₁ (max u₃ (4 ^ (100 : ℝ))), fun u γ 𝔟 hu l _ E m hE => ?_⟩
  intro s₀ n Ωs _ g k hk hs aS bS Csp jmax Fam ρ ω hω ℰ d
  simp only [max_le_iff] at hu
  obtain ⟨h1, h3', m4⟩ := hu
  obtain ⟨-, -, h𝔟0, h𝔟2, hub, -⟩ := hE.base
  have hu4 : 4 ≤ u := by
    refine le_trans ?_ m4
    conv_lhs => rw [← Real.rpow_one 4]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have h𝔟1 : 1 < 𝔟 := startOrdinary_one_lt hAb (by linarith) h𝔟0 hub
  have hY : 0 < m.im := hc.trans_le hE.free.im_ge
  have hYup : m.im ≤ C * (2 + Real.log u) := hE.free.im_le.trans
    (le_mul_of_one_le_right hC.le (by linarith [Real.log_nonneg hu1]))
  obtain ⟨-, hA2, -⟩ := h3 u 𝔟 m.im h3' h𝔟0 h𝔟2 hub hE.free.im_ge hYup
  obtain ⟨hRS, ⟨b, hb, hfl⟩, -, -, -, hwidth, -⟩ :=
    hst u γ 𝔟 h1 l E m hE n Ωs g k hk hs aS bS Csp jmax Fam ω hω ℰ
  obtain ⟨-, hy⟩ := startOrdinary_field hY hb hfl
  obtain ⟨-, hmixC, hmixN, -, -⟩ := hwidth
  -- powers of `u` against constants
  have hpow : ∀ p : ℝ, 0 ≤ p → (4 : ℝ) ^ (100 * p) ≤ u ^ p := fun p hp => by
    rw [Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) m4 hp
  have h015 : (4 : ℝ) ≤ u ^ (0.015 : ℝ) := by
    refine le_trans ?_ (hpow 0.015 (by norm_num))
    conv_lhs => rw [← Real.rpow_one 4]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h445 : 4 * u ^ (0.445 : ℝ) ≤ u ^ (0.46 : ℝ) := by
    rw [show (0.46 : ℝ) = 0.015 + 0.445 by norm_num, Real.rpow_add hu0]
    exact mul_le_mul_of_nonneg_right h015 (Real.rpow_nonneg hu0.le _)
  have h334 : u ^ (0.334 : ℝ) ≤ u ^ (0.445 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  have h445p : 0 ≤ u ^ (0.445 : ℝ) := Real.rpow_nonneg hu0.le _
  have h50 : u ^ (-(0.45 : ℝ)) ≤ 1 / 50 := by
    have h4 : (50 : ℝ) ≤ u ^ (0.45 : ℝ) := by
      refine le_trans ?_ (hpow 0.45 (by norm_num))
      calc (50 : ℝ) ≤ 4 ^ (3 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_neg hu0.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  exact startOrdinary_fixed ⟨hRS, Real.rpow_nonneg hu0.le _, h50, hy⟩ h𝔟1.le
    (Real.rpow_nonneg hu0.le _) h445p (by linarith) (by linarith) hmixC hmixN

end AndersonEdge
