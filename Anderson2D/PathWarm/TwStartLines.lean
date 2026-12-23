module

public import Anderson2D.Stage.AsmTail
public import Anderson2D.Stage.FixedShiftState
public import Anderson2D.PathWarm.TwUnitFrame
public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.PathWarm.TsRow
public import Anderson2D.PathWarm.StartPot

/-!
# The ordinary bounds before the first join at the transition

(14.2) [wa:ordinary] and the two margins of the fixed shifts at the state before the first join of
Proposition 16 [tw:warm], from the successful first proposal of Proposition 15 [ts:clean].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- The allowances `A, B_♭` of (20.1) [tw:caps]. -/
def twCaps : CapsFn := fun Bs 𝔪 𝔟 _ =>
  (twA 𝔪 𝔟 (dExp * Real.log 𝔟), twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟))

/-- The transition frame weakens when `A_g` decreases. -/
theorem twUnitFrame_meshMono (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) :
    (twUnitFrame κ c C ϑ₁ CspF).MeshMono := by
  intro Ab B₀ L₀ Ag Ag' 𝔪 𝔟 l _ E m n g N k h hf
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hf
  have hl : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10.trans (Real.rpow_le_rpow_of_exponent_le hl (by linarith)), h11⟩

/-! ### The state before the first join -/

/-- The clauses of the start event of Proposition 16 [tw:warm] at the state before the first join:
a root state at time `s₀ = d log 𝔟` with (19.4) [ts:flow], the split (13.5) [cl:smooth] and
(19.5) [ts:width]. -/
private theorem TwStartLines_state {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 cg ρ Ca ϑ₁ aS bS Csp L₀ T : ℝ} {jmax N : ℕ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ}
    {Fam : Set (Site l → ℝ)} (h𝔪 : 0 < 𝔪) (h𝔟 : 1 < 𝔟) (hY : 0 < m.im)
    (hk : IsStageDiv g L₀ (dExp * Real.log 𝔟) T N k) {ω : GridSpace (Site l) n Ωs}
    (hω : ω ∈ twStart' E 𝔪 𝔟 cg ρ Ca ϑ₁ aS bS Csp jmax m g Fam (k 0))
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) :
    let d := stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0
    RootState d ∧ d.m = 𝔪 / m.im ∧ gridTime g (k 0) = dExp * Real.log 𝔟 ∧
      (∃ bI : ℝ, 0 ≤ bI ∧ TsFlowAt d (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) m
        (dExp * Real.log 𝔟) 𝔪 𝔟 Ca bI) ∧
      SmoothSplit d Ca (𝔟 ^ (-((1e-10 : ℝ) / 4000))) ∧ TsWidth d 𝔪 𝔟 Ca ϑ₁ := by
  have hkn : k 0 ≤ n := (hk.1.monotone (Nat.zero_le N)).trans hk.2.1
  have hmin : min (k 0) n = k 0 := min_eq_left hkn
  have hks : gridTime g (k 0) = dExp * Real.log 𝔟 := hk.2.2.1
  have hs0 : 0 < dExp * Real.log 𝔟 := mul_pos (by norm_num [dExp]) (Real.log_pos h𝔟)
  obtain ⟨hflow, hsmooth, -, hwidth, -⟩ := hω.1.2
  obtain ⟨hsome, hfl'⟩ := hflow _ le_rfl
  have hsm := hsmooth _ le_rfl (by
    rw [trunc_time g (k 0) _ le_rfl, hmin, hks]; linarith)
  obtain ⟨bI, hb, hfl⟩ := (show ∀ {d d₀ : RespData l} {s b : ℝ}, 0 ≤ b →
    TsFlowAt d d₀ m s 𝔪 𝔟 Ca b → ∃ b : ℝ, 0 ≤ b ∧ TsFlowAt d d₀ m s 𝔪 𝔟 Ca b from
      fun h1 h2 => ⟨_, h1, h2⟩) (tsEvent_bSum_nonneg _ _ _) hfl'
  clear hfl'
  simp only at hfl hsm hwidth
  rw [trunc_root E (1 / 𝔪) _ m g (k 0) ω _ le_rfl, hmin] at hsome
  rw [trunc_X g (k 0) (1 / 𝔪) ω _ le_rfl, trunc_time g (k 0) _ le_rfl,
    trunc_root E (1 / 𝔪) _ m g (k 0) ω _ le_rfl, hmin] at hfl hsm hwidth
  have hRS : RootState (stagePreE E 𝔪 𝔟 ρ m g
      (fun (_ : ℕ) (_ : GridSpace (Site l) n Ωs) => (0 : Matrix (Site l) (Site l) ℝ)) k ω 0) :=
    rowBarrier_preRS (fun _ _ => isSymm_zero) hk.1 h𝔪 hY h𝔟 0 hsome
  rw [stagePreE_zero] at hRS
  simp only [stagePreE_zero]
  refine ⟨hRS, ?_, hks, ⟨bI, hb, ?_⟩, hsm, hwidth⟩
  · change 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im
    field_simp
  · rw [hks] at hfl ⊢
    exact hfl

/-- The first clause of (14.2) [wa:ordinary] at rate `𝔪^{−.45}`, from (19.4) [ts:flow]. -/
private theorem TwStartLines_field {d d₀ : RespData l} {m : ℂ} {s 𝔪 𝔟 Ca bI : ℝ} (hY : 0 < m.im)
    (hb : 0 ≤ bI) (h : TsFlowAt d d₀ m s 𝔪 𝔟 Ca bI) :
    (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ 𝔪 ^ (-(0.45 : ℝ))) ∧
      ∀ x, |d.y x - 1| ≤ 𝔪 ^ (-(0.45 : ℝ)) := by
  have hν : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ 𝔪 ^ (-(0.45 : ℝ)) := fun x => by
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

/-- Lower bounds of `𝔟` from `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem TwStartLines_base {Ab 𝔪 𝔟 x : ℝ} (hAb : 1 ≤ Ab) (h𝔟 : 0 < 𝔟) (hmb : 𝔪 ≤ 𝔟 ^ Ab)
    (hx : 0 ≤ x) (h : x ^ Ab ≤ 𝔪) : x ≤ 𝔟 :=
  (Real.rpow_le_rpow_iff hx h𝔟.le (by linarith)).1 (h.trans hmb)

/-! ### The start estimates -/

/-- (14.2) [wa:ordinary] at one root state at time `s₀ = d log 𝔟` with (19.4) [ts:flow], the split
(13.5) [cl:smooth] and (19.5) [ts:width], for the allowances (20.1) [tw:caps] with the margins
(20.3) [tw:margin]. -/
private theorem TwStartLines_ord {C₀ C' B₀ 𝔪 𝔟 ϑ ϑ₁ Bs Ca CP bI : ℝ} {m : ℂ}
    {d d₀ : RespData l}
    (hbas : ∀ (l : ℕ) [NeZero l] (d : RespData l), RootState d →
      OpNormLe (analyticQ d.G d.β) (1 / 4) → ∀ Δ : ℝ, Δ ≤ 1 / 2 →
      (∀ x, 1 - Δ ≤ d.y x ∧ d.y x ≤ 1 + Δ) →
      (∀ x, ‖d.v x‖ ≤ C₀ * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m)) ∧
      OpNormLe d.Vc (C₀ * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m)))
    (hC₀ : 0 < C₀) (hB₀ : 0 ≤ B₀ + 1) (hC' : (B₀ + 2) * C₀ ≤ C') (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ ϑ₁)
    (hϑ2 : ϑ ≤ 1 / 20) (hBs : 0 < Bs) (hCa : 0 < Ca) (hCP : Ca ≤ CP) (hCP1 : 1 ≤ CP)
    (h𝔪1 : 1 ≤ 𝔪) (h𝔟1 : 1 < 𝔟) (h𝔟𝔪 : 𝔟 ≤ 𝔪 ^ (2 : ℝ)) (hY : 0 < m.im)
    (b2 : 2 ^ (1 / ϑ) ≤ 𝔟) (b4 : 4 ^ ((10 : ℝ) ^ 14) ≤ 𝔟) (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1))
    (hRS : RootState d) (hb : 0 ≤ bI)
    (hfl : TsFlowAt d d₀ m (dExp * Real.log 𝔟) 𝔪 𝔟 Ca bI)
    (hsm : SmoothSplit d Ca (𝔟 ^ (-((1e-10 : ℝ) / 4000)))) (hwidth : TsWidth d 𝔪 𝔟 Ca ϑ₁)
    (hA2 : 𝔪 ^ (0.46 : ℝ) ≤ twA 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) ^ 2)
    (hB0 : 𝔟 ^ (0.0033 : ℝ) ≤
      𝔪 ^ (-(0.9 : ℝ)) * twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟))
    (hBK : twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) ≤ d.m * 𝔟 ^ (-(dExp / 12))) :
    Ordinary d d₀ (d₀.β / d₀.m) (dExp * Real.log 𝔟) m 𝔟 (Real.log 𝔪)
      (twA 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟))
      (twBflat Bs 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)) CP C' (𝔟 ^ (-ϑ)) := by
  obtain ⟨hν', hy'⟩ := TwStartLines_field hY hb hfl
  obtain ⟨hJ, -, -, -, -, -, hlow, hupp⟩ := hfl
  have h𝔪0 : 0 < 𝔪 := by linarith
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
  have hpΔ : 𝔪 ^ (-(0.1 : ℝ)) ≤ Δ := by
    have h4 := Real.rpow_le_rpow_of_nonpos h𝔟0 h𝔟𝔪 (neg_nonpos.2 hϑ0.le)
    rw [← Real.rpow_mul h𝔪0.le] at h4
    rw [hΔ]
    exact (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)).trans h4
  have h45 : 𝔪 ^ (-(0.45 : ℝ)) ≤ Δ :=
    (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)).trans hpΔ
  have h19 : 𝔪 ^ (-(0.19 : ℝ)) ≤ Δ :=
    (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)).trans hpΔ
  have hν : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ := fun x => (hν' x).trans h45
  have hyΔ : ∀ x, |d.y x - 1| ≤ Δ := fun x => (hy' x).trans h45
  -- the analytic gap
  have h𝔟q : 𝔟 ^ (-((1e-10 : ℝ) / 4000)) ≤ 𝔟 ^ (-(dExp / 10000)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1' (by norm_num [dExp])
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
    have h3 : 0 < 𝔪 ^ (-(0.19 : ℝ)) := Real.rpow_pos_of_pos h𝔪0 _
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
  have hmixC' : MixLe d.mass d.C (twA 𝔪 𝔟 s₀ s₀ ^ 2) :=
    hmix ((Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)).trans hA2) hmixC
  have hmixN' : ∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w)
      (CP * 𝔟 ^ aExp * twA 𝔪 𝔟 s₀ s₀ ^ 2) := fun w hw => by
    refine hmix (((Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)).trans hA2).trans ?_)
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
  have hB1 : d.J 0 ≤ twBflat Bs 𝔪 𝔟 s₀ s₀ := by
    have h1 : 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * s₀) ≤ 𝔟 ^ (0.0033 : ℝ) := by
      rw [hs₀, show Real.exp (7 * (dExp * Real.log 𝔟)) = 𝔟 ^ (7 * dExp) by
        rw [Real.rpow_def_of_pos h𝔟0]; ring_nf, ← Real.rpow_add h𝔟0]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1' (by norm_num [dExp])
    have hBp : 0 ≤ twBflat Bs 𝔪 𝔟 s₀ s₀ := by
      unfold twBflat
      positivity
    have h2 : 𝔪 ^ (-(0.9 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by norm_num)
    exact ((hJ.trans h1).trans hB0).trans (mul_le_of_le_one_left hBp h2)
  have hVc : OpNormLe d.Vc (C' * (1 + Real.log 𝔪) * Real.sqrt (d.J 0 / d.m)) := by
    have h1 := (hbas l d hRS hQ4 Δ hΔ2 fun x => by
      have := abs_le.1 (hyΔ x)
      exact ⟨by linarith, by linarith⟩).2
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have h2 : 0 ≤ Real.log l := Real.log_nonneg hl1
    have h𝔪l : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
    have hlogl : Real.log l ≤ (B₀ + 1) * Real.log 𝔪 := by
      have h2 := Real.log_le_log (by linarith) hlB
      rwa [Real.log_rpow h𝔪0] at h2
    have h3 : C₀ * (1 + Real.log l) ≤ C' * (1 + Real.log 𝔪) := by
      have h4 : C₀ * (1 + Real.log l) ≤ C₀ * ((B₀ + 2) * (1 + Real.log 𝔪)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₀.le
      have h5 := mul_le_mul_of_nonneg_right hC' (by linarith : 0 ≤ 1 + Real.log 𝔪)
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

/-- (14.2) [wa:ordinary] before the first join at the transition frame, for `C_P` above a constant
of the frame and `C_a` (§20 [tw:sec], the initial values). -/
theorem twStart_ordinary (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) (hϑ₁ : 0 < ϑ₁) (Ca : ℝ) (hCa : 0 < Ca) :
    ∃ CPs : ℝ, 0 < CPs ∧
    ∀ (Ab B₀ DS aρ CF Cc : ℝ) (t2 : Tier2) (t6 : Tier6), 1 ≤ Ab → Step5 B₀ DS aρ CF Cc → t2.OK →
      t6.OK → t2.Ca = Ca → CPs ≤ t2.CP →
      StartAt (twUnitFrame κ c C ϑ₁ CspF) twCaps Ab B₀ DS aρ CF t2 t6 (ordLine t2.CP) := by
  have _ := hκ
  refine ⟨max Ca 1, lt_max_of_lt_right one_pos, ?_⟩
  intro Ab B₀ DS aρ CF Cc t2 t6 hAb h5 h2 _ hCaeq hCPs
  have hCP : t2.Ca ≤ t2.CP := hCaeq ▸ (le_max_left _ _).trans hCPs
  have hCP1 : 1 ≤ t2.CP := (le_max_right _ _).trans hCPs
  have hCa' : 0 < t2.Ca := hCaeq ▸ hCa
  have hBs : 0 < t2.Bs := h2.2.2.1
  have hB₀ : 0 ≤ B₀ + 1 := by linarith [h5.1]
  have hB₀' : 0 < B₀ + 2 := by linarith
  obtain ⟨C₀, hC₀, hbas⟩ := ord_basic
  obtain ⟨𝔪₁, h1⟩ := twUnitFrame_root κ c C ϑ₁ CspF hc hC Ab
  obtain ⟨𝔪₂, h2⟩ := tw_capHyp c C Ab t2.Bs hc hC hAb hBs
  obtain ⟨𝔪₃, h3⟩ := tw_margin c C Ab t2.Bs hc hC hAb hBs
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨(B₀ + 2) * C₀, min ϑ₁ (1 / 20), by positivity,
    lt_min hϑ₁ (by norm_num), fun C' ϑ hok => ?_⟩⟩
  obtain ⟨-, -, hC', hϑ0, hϑ⟩ := hok
  simp only at hC' hϑ0 hϑ
  have hϑ1 : ϑ ≤ ϑ₁ := hϑ.trans (min_le_left _ _)
  have hϑ2 : ϑ ≤ 1 / 20 := hϑ.trans (min_le_right _ _)
  refine ⟨0, max (max 𝔪₁ 𝔪₂) (max 𝔪₃ (max 8 (max ((2 ^ (1 / ϑ)) ^ Ab)
    ((4 ^ ((10 : ℝ) ^ 14)) ^ Ab)))), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _ t8 A B ctx ω hω ℰ
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨m1, m2⟩, m3, m8, mϑ, m4⟩ := h𝔪
  obtain ⟨hYlo, hYup, -⟩ := h1 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m1 hf
  obtain ⟨h𝔟0, h𝔟2, hmb, -, -, hlB, -, -, -, -, hk⟩ := id hf
  have hcap := h2 𝔪 𝔟 m.im m2 h𝔟0 h𝔟2 hmb hYlo hYup
  obtain ⟨-, hA2, hB0⟩ := h3 𝔪 𝔟 m.im m3 h𝔟0 h𝔟2 hmb hYlo hYup
  have b2 := TwStartLines_base hAb h𝔟0 hmb (by positivity) mϑ
  have b4 := TwStartLines_base hAb h𝔟0 hmb (by positivity) m4
  have hY : 0 < m.im := lt_of_lt_of_le hc hYlo
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔟1 : 1 < 𝔟 := (Real.one_lt_rpow one_lt_two (one_div_pos.2 hϑ0)).trans_le b2
  have h𝔟1' : 1 ≤ 𝔟 := h𝔟1.le
  have h𝔟𝔪 : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  obtain ⟨hRS, hdm, hks, ⟨bI, hb, hfl⟩, hsm, hwidth⟩ :=
    TwStartLines_state h𝔪0 h𝔟1 hY hk hω.1 ℰ
  rw [hks]
  exact TwStartLines_ord hbas hC₀ hB₀ hC' hϑ0 hϑ1 hϑ2 hBs hCa' hCP hCP1 (by linarith) h𝔟1 h𝔟𝔪 hY b2
    b4 hlB hRS hb hfl hsm hwidth hA2 hB0 (hdm ▸ (hcap.2.1 _ le_rfl).2.2.2)

/-- (14.8) [wa:fixed] at a state frozen at itself, with ratio `1/2`, from bounds of `‖C‖_mix` and
`‖N_ω‖_mix` that are smaller than `U` by a constant factor. -/
private theorem TwStartLines_fixed {d : RespData l} {η 𝔟 U t₁ t₂ vlo vhi : ℝ}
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

/-- The two margins of the fixed shifts before the first join at the transition frame. -/
theorem twStart_margins (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) (hϑ₁ : 0 < ϑ₁) (Ab B₀ DS aρ CF Cc : ℝ)
    (t2 : Tier2) (t6 : Tier6) (hAb : 1 ≤ Ab) (h5 : Step5 B₀ DS aρ CF Cc) (h2 : t2.OK)
    (h6 : t6.OK) :
    StartAt (twUnitFrame κ c C ϑ₁ CspF) twCaps Ab B₀ DS aρ CF t2 t6 (fun _ _ _ _ c' _ d _ =>
      FixedRatioLine d d c'.𝔟 (c'.A c'.s₀ ^ 2) (1 / 2) c'.vlo c'.vhi ∧
        c'.A c'.s₀ ^ 4 ≤ 16 * c'.K * c'.𝔟 ^ (-(dExp / 250))) := by
  have _ := hκ
  have _ := hϑ₁
  have _ := h5
  have _ := h6
  have hBs : 0 < t2.Bs := h2.2.2.1
  obtain ⟨𝔪₁, h1⟩ := twUnitFrame_root κ c C ϑ₁ CspF hc hC Ab
  obtain ⟨𝔪₃, h3⟩ := tw_margin c C Ab t2.Bs hc hC hAb hBs
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C' ϑ _ => ?_⟩⟩
  refine ⟨0, max 𝔪₁ (max 𝔪₃ (max (4 ^ (100 : ℝ)) (2 ^ Ab))), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _ t8 A B ctx ω hω ℰ
  simp only [max_le_iff] at h𝔪
  obtain ⟨m1, m3, m4, mb⟩ := h𝔪
  obtain ⟨hYlo, hYup, -⟩ := h1 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m1 hf
  obtain ⟨h𝔟0, h𝔟2, hmb, -, -, -, -, -, -, -, hk⟩ := id hf
  obtain ⟨hBK, hA2, -⟩ := h3 𝔪 𝔟 m.im m3 h𝔟0 h𝔟2 hmb hYlo hYup
  have b2 := TwStartLines_base hAb h𝔟0 hmb zero_le_two mb
  have hY : 0 < m.im := lt_of_lt_of_le hc hYlo
  have h𝔪4 : 4 ≤ 𝔪 := by
    refine le_trans ?_ m4
    conv_lhs => rw [← Real.rpow_one 4]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔟1 : 1 < 𝔟 := by linarith
  have h𝔟𝔪 : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  obtain ⟨hRS, -, -, ⟨bI, hb, hfl⟩, -, hwidth⟩ := TwStartLines_state h𝔪0 h𝔟1 hY hk hω.1 ℰ
  obtain ⟨-, hy⟩ := TwStartLines_field hY hb hfl
  obtain ⟨-, hmixC, hmixN, -, -⟩ := hwidth
  -- powers of `𝔪` against constants
  have hpow : ∀ p : ℝ, 0 ≤ p → (4 : ℝ) ^ (100 * p) ≤ 𝔪 ^ p := fun p hp => by
    rw [Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) m4 hp
  have h015 : (4 : ℝ) ≤ 𝔪 ^ (0.015 : ℝ) := by
    refine le_trans ?_ (hpow 0.015 (by norm_num))
    conv_lhs => rw [← Real.rpow_one 4]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h445 : 4 * 𝔪 ^ (0.445 : ℝ) ≤ 𝔪 ^ (0.46 : ℝ) := by
    rw [show (0.46 : ℝ) = 0.015 + 0.445 by norm_num, Real.rpow_add h𝔪0]
    exact mul_le_mul_of_nonneg_right h015 (Real.rpow_nonneg h𝔪0.le _)
  have h334 : 𝔪 ^ (0.334 : ℝ) ≤ 𝔪 ^ (0.445 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
  have h445p : 0 ≤ 𝔪 ^ (0.445 : ℝ) := Real.rpow_nonneg h𝔪0.le _
  have h50 : 𝔪 ^ (-(0.45 : ℝ)) ≤ 1 / 50 := by
    have h4 : (50 : ℝ) ≤ 𝔪 ^ (0.45 : ℝ) := by
      refine le_trans ?_ (hpow 0.45 (by norm_num))
      calc (50 : ℝ) ≤ 4 ^ (3 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_neg h𝔪0.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  change FixedRatioLine _ _ 𝔟 (twA 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) ^ 2) (1 / 2) _ _ ∧
    twA 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) ^ 4 ≤
      16 * (𝔪 / m.im) * 𝔟 ^ (-(dExp / 250))
  set s₀ := dExp * Real.log 𝔟 with hs₀
  refine ⟨TwStartLines_fixed ⟨hRS, Real.rpow_nonneg h𝔪0.le _, h50, hy⟩ h𝔟1.le
    (Real.rpow_nonneg h𝔪0.le _) h445p (by linarith) (by linarith) hmixC hmixN, ?_⟩
  -- the margin `A(s₀)⁴ ≤ 16K𝔟^{−d/250}`
  obtain ⟨hB1, hB2⟩ := hBK s₀ le_rfl
  have hK : 0 < 𝔪 / m.im := div_pos h𝔪0 hY
  rw [div_le_iff₀ hK] at hB2
  have hj : 𝔟 ^ (-bjExp) * twA 𝔪 𝔟 s₀ s₀ ^ 4 ≤ 𝔪 ^ (-(0.069 : ℝ)) * (𝔪 / m.im) := by
    refine le_trans ?_ (hB1.trans hB2)
    unfold twBflat
    linarith
  have hjj : 𝔟 ^ bjExp * 𝔟 ^ (-bjExp) = 1 := by
    rw [← Real.rpow_add h𝔟0, add_neg_cancel, Real.rpow_zero]
  have hbd : 𝔟 ^ bjExp * 𝔪 ^ (-(0.069 : ℝ)) ≤ 𝔟 ^ (-(dExp / 250)) := by
    have h4 : 𝔟 ^ (bjExp + dExp / 250) ≤ 𝔪 ^ (0.069 : ℝ) := by
      refine (Real.rpow_le_rpow h𝔟0.le h𝔟𝔪 (by norm_num [bjExp, dExp])).trans ?_
      rw [← Real.rpow_mul h𝔪0.le]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num [bjExp, dExp])
    have h5 : 𝔟 ^ bjExp = 𝔟 ^ (bjExp + dExp / 250) * 𝔟 ^ (-(dExp / 250)) := by
      rw [← Real.rpow_add h𝔟0]; ring_nf
    have h6 : 𝔪 ^ (0.069 : ℝ) * 𝔪 ^ (-(0.069 : ℝ)) = 1 := by
      rw [← Real.rpow_add h𝔪0, add_neg_cancel, Real.rpow_zero]
    have h7 : 0 ≤ 𝔟 ^ (-(dExp / 250)) * 𝔪 ^ (-(0.069 : ℝ)) := by positivity
    calc 𝔟 ^ bjExp * 𝔪 ^ (-(0.069 : ℝ)) =
        𝔟 ^ (bjExp + dExp / 250) * (𝔟 ^ (-(dExp / 250)) * 𝔪 ^ (-(0.069 : ℝ))) := by
          rw [h5]; ring
      _ ≤ 𝔪 ^ (0.069 : ℝ) * (𝔟 ^ (-(dExp / 250)) * 𝔪 ^ (-(0.069 : ℝ))) :=
          mul_le_mul_of_nonneg_right h4 h7
      _ = 𝔟 ^ (-(dExp / 250)) * (𝔪 ^ (0.069 : ℝ) * 𝔪 ^ (-(0.069 : ℝ))) := by ring
      _ = _ := by rw [h6, mul_one]
  have hbp : 0 < 𝔟 ^ (-(dExp / 250)) := Real.rpow_pos_of_pos h𝔟0 _
  calc twA 𝔪 𝔟 s₀ s₀ ^ 4 = 𝔟 ^ bjExp * (𝔟 ^ (-bjExp) * twA 𝔪 𝔟 s₀ s₀ ^ 4) := by
        rw [← mul_assoc, hjj, one_mul]
    _ ≤ 𝔟 ^ bjExp * (𝔪 ^ (-(0.069 : ℝ)) * (𝔪 / m.im)) :=
        mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg h𝔟0.le _)
    _ = 𝔟 ^ bjExp * 𝔪 ^ (-(0.069 : ℝ)) * (𝔪 / m.im) := by ring
    _ ≤ 𝔟 ^ (-(dExp / 250)) * (𝔪 / m.im) := mul_le_mul_of_nonneg_right hbd hK.le
    _ ≤ _ := by nlinarith [mul_pos hbp hK]

end Anderson2D.PathWarm
