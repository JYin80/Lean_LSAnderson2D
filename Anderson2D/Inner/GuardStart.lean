module

public import Anderson2D.Inner.GuardMargin
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Trans.LowOrder

/-!
# The start lies in the margin guard

In the order of the constants of §33.7 every history of the warm event starts in the guard with a
margin, for the evolutions of §33 and of §34.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Native Anderson2D.Probe Anderson2D.Trans Anderson2D.Sharp

noncomputable section

namespace Anderson2D.Inner

/-! ### Facts on the state and on the last time -/

/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem guardStart_herm {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem guardStart_real {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- The state facts of (5.9) at a point of the root domain of `H₀ + diag Z`: positive masses,
`h > 0`, `∑_b P_ab = 1`, `D ≥ 0`, `D` symmetric. -/
private theorem guardStart_state {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    (∀ a, 0 < (stateData' H0 E γ p).mass a) ∧ 0 < (stateData' H0 E γ p).h ∧
      (∀ a, ∑ b, (stateData' H0 E γ p).P a b = 1) ∧
      (∀ a b, 0 ≤ (stateData' H0 E γ p).D a b) ∧
      ∀ a b, (stateData' H0 E γ p).D a b = (stateData' H0 E γ p).D b a := by
  obtain ⟨ν, q, hν⟩ := hp
  obtain ⟨-, hrf⟩ := rootField_eq' hH hν hγ
  have hm : 0 < (stateData' H0 E γ p).m := by
    change (0 : ℝ) < 1 / γ
    positivity
  have hβ : 0 < (stateData' H0 E γ p).β := by
    change 0 < remVar γ p.2
    unfold remVar
    positivity
  have hpos : IsPositiveRoot (respHam' H0 p.1) E (stateData' H0 E γ p).β
      (stateData' H0 E γ p).ν := by
    change IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)
    rw [hrf]
    exact hν.1
  have hgap : AnalyticGap (analyticQ (stateData' H0 E γ p).G (stateData' H0 E γ p).β) q := by
    change AnalyticGap (analyticQ (fieldPencil (respHam' H0 p.1) E (remVar γ p.2)
      (rootField' H0 E γ p))⁻¹ (remVar γ p.2)) q
    rw [hrf]
    exact hν.2.2.2
  obtain ⟨hCT, -, -, -, -, hsum, hmass, -⟩ := resp_markov (guardStart_herm hH p.1)
    (guardStart_real hH p.1) (stateData' H0 E γ p) hm hβ hpos rfl ⟨hν.2.1, hν.2.2.1⟩ hgap
  have hmp : ∀ a, 0 < (stateData' H0 E γ p).mass a := fun a => (hmass a).1
  have hh : 0 < (stateData' H0 E γ p).h := div_pos hβ hm
  refine ⟨hmp, hh, fun a => hsum a, fun a b => ?_, fun a b => ?_⟩
  · exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos hm (hmp a)) (hmp b)).le
  · have e : (stateData' H0 E γ p).C a b = (stateData' H0 E γ p).C b a := by
      have := congrFun (congrFun hCT b) a
      rw [Matrix.transpose_apply] at this
      exact this
    simp only [RespData.D]
    rw [e]
    ring_nf

/-- `ℓ_s = h^{−1/2}` of the state at time `s` is `𝔪e^{s/2}`, `𝔪 = 1/γ`. -/
private theorem guardStart_ellOf {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) :
    ellOf (stateData' H0 E γ p) = Spatial.ellAt (1 / γ) p.2 := by
  unfold ellOf Spatial.ellAt
  change 1 / Real.sqrt (remVar γ p.2 / (1 / γ)) = 1 / γ * Real.exp (p.2 / 2)
  have e : remVar γ p.2 / (1 / γ) = (γ * Real.exp (-(p.2 / 2))) ^ 2 := by
    unfold remVar
    rw [mul_pow, ← Real.exp_natCast_mul]
    push_cast
    field_simp
  rw [e, Real.sqrt_sq (by positivity), Real.exp_neg]
  field_simp

/-- A statement for large `M` holds in the order. -/
private theorem guardStart_order {Q : ℝ → Prop} (h : ∀ᶠ M in atTop, Q M) :
    InOrder fun _ _ M => Q M := by
  unfold InOrder
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    fun _ _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => h

/-- `T ≥ 1` and `T/Λ → ∞`. -/
private theorem guardStart_lastTime (R : ℝ) :
    ∀ᶠ M in atTop, 1 ≤ M ∧ 1 ≤ Real.log M ∧ 1 ≤ lastTime M ∧ R * Real.log M ≤ lastTime M := by
  have h1 : ∀ᶠ M : ℝ in atTop, ‖Real.log M‖ ≤ (max R 1)⁻¹ * ‖M ^ (1 / 2 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def (by positivity)
  filter_upwards [h1, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with M h hM hl
  have hR : 0 < max R 1 := by positivity
  have hM0 : 0 < M := by linarith
  have hD : lastTime M = M ^ (1 - 1 / 10 ^ 8 : ℝ) := by
    unfold lastTime dPow Transmission.transD
    rw [← Real.rpow_mul hM0.le]
    nth_rewrite 1 [← Real.rpow_one M]
    rw [← Real.rpow_add hM0]
    norm_num
  have hhalf : M ^ (1 / 2 : ℝ) ≤ lastTime M := by
    rw [hD]; exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at h
  have h2 : max R 1 * Real.log M ≤ M ^ (1 / 2 : ℝ) := by
    calc max R 1 * Real.log M ≤ max R 1 * ((max R 1)⁻¹ * M ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h hR.le
      _ = _ := by field_simp
  refine ⟨hM, hl, ?_, ?_⟩
  · exact (Real.one_le_rpow hM (by norm_num)).trans hhalf
  · exact ((mul_le_mul_of_nonneg_right (le_max_left R 1) (by linarith)).trans h2).trans hhalf

/-! ### The start lies in the margin guard -/

/-- The start data of one run and the rows of the constants put the start potential in the guard
with the margin: every condition of the guard is a bound of the entrance, or follows from it by
the global bound of §9.1.2, the cell masses and `I₄₀` from `J₆₀`. -/
theorem entrance_innerGuard {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (k₀ : ℕ)
    (hH : RealSym (r.H0 ω)) (hγ : 0 < r.γ) {qg Cent Cm e b B κm κp ρ₀ H₁ As₀ Cin : ℝ} {m : ℂ}
    {k : ℕ} {G : Spatial.CellGrid l} {Z : Site l → ℝ}
    (hκ : 0 < κm ∧ κm ≤ κp) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16) (hk : 600 ≤ k)
    (hstart : ∀ (l : ℕ) [NeZero l] (sc : Schedule) (d : RespData l)
      (s A₀ : ℝ) (G G' : Spatial.CellGrid l),
      sc.k = k → sc.orders = {k} → (∀ t, sc.dw k t = 1) → sc.lamOp = 1 →
      (∀ t, sc.A t = A₀) → As₀ ≤ A₀ → 0 < d.h → (∀ a, 0 < d.mass a) →
      G.Comparable κm κp (ellOf d) → G'.Comparable (1 / 2) 2 (ellOf d) → EntranceHigh d k H₁ G →
      InitCells sc d s G' Cin ∧ GlobalNorm d (A₀ ^ 2) ∧ LocalTests sc d s 6 (1 / 2))
    (hlow : EntranceLow (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g k₀)) (gridTime r.g k₀)
      (1 / 4 * qg) Cent (Real.exp Cent) Cm 1 m ρ₀ e b B κm κp G {0, 60} fun _ => 1 / 4 * Cent)
    (hhigh : EntranceHigh (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g k₀)) k H₁ G)
    (hqg : 0 ≤ qg) (hq : 1 / 4 * qg ≤ 3 / 4 * r.gp.q) (hJ : 1 / 4 * Cent ≤ r.gp.J / 2)
    (hA : As₀ ≤ r.gp.Ac - 1 / 2)
    (hKV : (2 / κm + 2) ^ 2 * mhiM1 1 Cm κm κp ≤ r.gp.KV / 2)
    (hK : 2 ^ 40 + 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) *
      Real.sqrt ((2 / κm + 2) ^ 2 * mhiM1 1 Cm κm κp * (1 / 4 * Cent)) ≤ r.gp.K40 / 2)
    (he : e ≤ egeo 1 κm κp) (hℓ1 : 1 ≤ Spatial.ellAt (1 / r.γ) (gridTime r.g k₀))
    (hℓ2 : Spatial.ellAt (1 / r.γ) (gridTime r.g k₀) ^ 2 ≤ (l : ℝ) ^ 2 / 2)
    (hV : Real.exp Cent * Real.exp (Cent * gridTime r.g k₀) ≤ (l : ℝ) ^ 2 / 2) :
    Z ∈ innerGuard r ω k₀ := by
  set d := stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g k₀) with hd
  obtain ⟨h1, h2, ⟨h3, h3', h3''⟩, h4, -, h6⟩ := hlow
  have hroot : (Z, gridTime r.g k₀) ∈ rootDomain' (r.H0 ω) r.E r.γ := by
    by_contra hn
    have h7 := (h2 0).1
    have h8 : d.ν 0 = 0 := by
      change rootField' (r.H0 ω) r.E r.γ (Z, gridTime r.g k₀) 0 = 0
      unfold rootField'
      rw [dite_eq_right hn]
      rfl
    change 0 < (d.ν 0).im at h7
    rw [h8] at h7
    exact lt_irrefl _ h7
  obtain ⟨hm, hh, hP, hD, -⟩ := guardStart_state hH hγ hroot
  have hell : ellOf d = Spatial.ellAt (1 / r.γ) (gridTime r.g k₀) :=
    guardStart_ellOf (r.H0 ω) r.E r.γ hγ (Z, gridTime r.g k₀)
  have hhℓ : 1 / d.h = ellOf d ^ 2 := by
    unfold ellOf
    rw [div_pow, one_pow, Real.sq_sqrt hh.le]
  have hℓl : ellOf d ≤ l := by
    rw [hell]
    refine le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg _) (hℓ2.trans ?_)
    linarith [sq_nonneg (l : ℝ)]
  have hκ' : κm ≤ 2 * kapE κp := by
    have : κp ≤ kapE κp := le_max_left _ _
    linarith [hκ.1, hκ.2]
  have hcells := cells_M1 1 Cm κm κp ρ₀ one_pos hκ hρ l d m e G hh (by rw [hell]; exact hℓ1) hℓl h3
    h3' he h3'' (i9_comp_mono G (by rw [hell]; linarith) (by
      have : kapW κm ≤ κm := min_le_left _ _
      linarith [hκ.1]) (by
      have : κp ≤ kapE κp := le_max_left _ _
      linarith [hκ.1, hκ.2]) h4)
  have hcap : MassCap d ((2 / κm + 2) ^ 2 * mhiM1 1 Cm κm κp) :=
    massCap_of_cells κm κp _ hκ (sq_nonneg _) l d G hm hh (by rw [hell]; exact hℓ1) h4
      fun I => (hcells I).2
  obtain ⟨G', hG', -⟩ := highImprove_grid l (ellOf d) (by rw [hell]; exact hℓ1)
  have hglob := (hstart l ⟨k, {k}, fun _ _ => 1, fun _ => r.gp.Ac - 1 / 2, 1⟩ d 0 (r.gp.Ac - 1 / 2)
    G G' rfl rfl (fun _ => rfl) rfl (fun _ => rfl) hA hh hm h4 hG' hhigh).2.1
  have hl2 : (0 : ℝ) ≤ (l : ℝ) ^ 2 := sq_nonneg _
  refine ⟨⟨hroot, ⟨continuationTheoremSteps_opNorm_mono h1 (by linarith) hq,
    (h6 0 (by simp)).trans hJ, hglob d.C (Or.inl rfl), ?_, fun a R hR => (hcap a R hR).trans
      (mul_le_mul_of_nonneg_right hKV (sq_nonneg _)), ?_⟩, fun a => (h2 a).2.trans hV⟩, ?_⟩
  · exact (highClosure_I40 d _ _ hm hD hP hcap (h6 60 (by simp))).trans hK
  · change 1 / d.h ≤ _
    rw [hhℓ, hell]
    linarith
  · change 1 / d.h ≤ _
    rw [hhℓ, hell]
    exact hℓ2

/-- In the new order every history of the warm event starts alive in the margin guard: the
guard at `ret 0` is not empty. The hypotheses are fields of `CenHost.OK` and of `TrnHost.OK`. -/
theorem start_innerGuard (lo : LowPar) (hlo : lo.OK) : InLow fun kt _ c _ pr _ M =>
    ∀ h : CenHost, h.R.OK →
      (∃ Ng : ℝ, ∀ i, RunHyps (h.R.leg i) (lo.warm kt c pr.H₂).gp lo.aH Ng pr.N0 pr.AF lo.pow) →
      (h.R.leg 0).γ = 1 / h.K M → tN h.R 0 ≤ 61 * Real.log M →
      M / Real.log M ≤ (lo.Cq + 1) * h.K M → h.K M ≤ (lo.Cq + 1) * M →
      100 * lastTime M ≤ pVol h.L →
      (∀ ω ∈ h.warm, h.LowAt (lo.warm kt c pr.H₂) (1 / 4) pr.cv (tN h.R 0) h.G0
          (h.R.datAt ω 0 (h.R.ret 0)) ∧
        EntranceHigh (h.R.datAt ω 0 (h.R.ret 0)) pr.k pr.H₁ h.G0) →
      ∀ ω ∈ h.warm, ((h.R.leg 0).st ω 0).1 = true ∧
        ((h.R.leg 0).st ω 0).2 ∈ innerGuard (h.R.leg 0) ω (h.R.ret 0 + 0) := by
  obtain ⟨hq, -, -, hκ0, hκ1, hκ2, hρ0, hρ1, hqg0, hqg1, hCe, -, -, -, -, hCq, -⟩ := hlo
  set KV₀ := (2 / lo.κm + 2) ^ 2 * mhiM1 1 lo.Cm lo.κm lo.κp with hKV₀
  unfold InLow
  filter_upwards [eventually_ge_atTop (2 * KV₀)] with kt hkt
  refine Eventually.of_forall fun sl => ?_
  filter_upwards [eventually_ge_atTop lo.Cent, eventually_ge_atTop (2 * (2 ^ 40 +
    2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) * Real.sqrt (KV₀ * (1 / 4 * lo.Cent))))] with c hc1 hc2
  refine Eventually.of_forall fun cx => ?_
  unfold InOrder
  filter_upwards [eventually_ge_atTop 600] with k hk
  refine Eventually.of_forall fun H₁ => ?_
  obtain ⟨Cin, As₀, -, hstart⟩ := highImprove_start lo.κm lo.κp 6 ⟨hκ0, by linarith⟩ k hk 1 1 H₁
    one_pos one_pos
  refine Eventually.of_forall fun τ => Eventually.of_forall fun α => ?_
  filter_upwards [eventually_ge_atTop (As₀ + 1 / 2)] with H₂ hH₂
  refine Eventually.of_forall fun Hs => Eventually.of_forall fun C₁ =>
    Eventually.of_forall fun D₁ =>
    Eventually.of_forall fun Rs => Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ =>
    Eventually.of_forall fun H₃ => fun e _ => ?_
  filter_upwards [Ioc_mem_nhdsGT (egeo_pos (ym := 1) (κp := lo.κp) one_pos hκ0)] with cv ⟨hcv0, hcv⟩
  refine Eventually.of_forall fun AF => Eventually.of_forall fun N0 => ?_
  have hQ : 0 ≤ Real.log (lo.Cq + 1) := Real.log_nonneg (by linarith)
  filter_upwards [guardStart_lastTime (63 + 2 * Real.log (lo.Cq + 1) + 62 * lo.Cent),
    (Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < 1 / (lo.Cq + 1) by positivity)),
    eventually_gt_atTop (0 : ℝ)] with M ⟨hM1, hΛ, hT, hR⟩ hlg hM0
  rintro h hcoh ⟨Ng, hN⟩ hγ hi hK1 hK2 hvol hent ω hω
  obtain ⟨hgp, hB, -, -, hs, -⟩ := hN 0
  have hγ0 := hs.1
  have hKe : 1 / (h.R.leg 0).γ = h.K M := by rw [hγ, one_div_one_div]
  have hK0 : 0 < h.K M := by rw [← hKe]; positivity
  have hΛ0 : 0 < Real.log M := by linarith
  have hi0 : 0 ≤ tN h.R 0 := chain_time_nonneg _ _
  have hK1' : 1 ≤ h.K M := by
    rw [id, Real.norm_of_nonneg hΛ0.le, Real.norm_of_nonneg hM0.le] at hlg
    have h1 : lo.Cq + 1 ≤ M / Real.log M := by
      rw [le_div_iff₀ hΛ0]
      calc (lo.Cq + 1) * Real.log M ≤ (lo.Cq + 1) * (1 / (lo.Cq + 1) * M) :=
            mul_le_mul_of_nonneg_left hlg (by linarith)
        _ = M := by field_simp
    have h2 := h1.trans hK1
    by_contra hc
    nlinarith
  have hV0 : (0 : ℝ) < (h.L : ℝ) ^ 2 := by
    have : 0 < h.L := Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have hVe : ∀ x : ℝ, x ≤ 100 * lastTime M - 2 → Real.exp x ≤ (h.L : ℝ) ^ 2 / 2 := by
    intro x hx
    unfold pVol at hvol
    have h1 : Real.exp x * Real.exp 1 ≤ (h.L : ℝ) ^ 2 := by
      rw [← Real.exp_add, ← Real.le_log_iff_exp_le hV0]
      linarith
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith [Real.exp_pos x]
  have hRt : 63 * Real.log M + 2 * Real.log (lo.Cq + 1) + 62 * lo.Cent * Real.log M ≤ lastTime M
      := by
    have h1 : Real.log (lo.Cq + 1) * 1 ≤ Real.log (lo.Cq + 1) * Real.log M :=
      mul_le_mul_of_nonneg_left hΛ hQ
    linarith
  have hCΛ : 0 ≤ lo.Cent * Real.log M := mul_nonneg hCe hΛ0.le
  refine ⟨rfl, ?_⟩
  obtain ⟨e1, e2⟩ := hent ω hω
  have hdat : h.R.datAt ω 0 (h.R.ret 0) = stateData' ((h.R.leg 0).H0 ω) (h.R.leg 0).E (h.R.leg 0).γ
      (((h.R.leg 0).st ω 0).2, gridTime (h.R.leg 0).g (h.R.ret 0 + 0)) := by
    unfold LegRun.datAt Run.dat Run.t
    rw [Nat.sub_self, hcoh.2.1 0]
  rw [hdat] at e1 e2
  have hℓ : Spatial.ellAt (1 / (h.R.leg 0).γ) (gridTime (h.R.leg 0).g (h.R.ret 0 + 0)) =
      h.K M * Real.exp (tN h.R 0 / 2) := by
    rw [hKe]; rfl
  refine entrance_innerGuard (h.R.leg 0) ω (h.R.ret 0 + 0) (hB.2 ω) hγ0
    (κm := lo.κm) (κp := lo.κp) ⟨hκ0, by linarith⟩ ⟨hρ0, hρ1⟩ hk hstart e1 e2 hqg0 ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · rw [hgp]
    change 1 / 4 * lo.qg ≤ 3 / 4 * lo.gp.q
    rw [hq]; linarith
  · rw [hgp]
    change 1 / 4 * lo.Cent ≤ c / 2
    linarith
  · rw [hgp]
    change As₀ ≤ H₂ - 1 / 2
    linarith
  · rw [hgp]
    change KV₀ ≤ kt / 2
    linarith
  · rw [hgp]
    exact (le_div_iff₀ two_pos).2 ((mul_comm _ _).trans_le hc2)
  · linarith
  · rw [hℓ]
    exact one_le_mul_of_one_le_of_one_le hK1' (Real.one_le_exp (by linarith))
  · have h1 : (h.K M * Real.exp (tN h.R 0 / 2)) ^ 2 =
        Real.exp (2 * Real.log (h.K M) + tN h.R 0) := by
      rw [mul_pow, ← Real.exp_natCast_mul, Real.exp_add, two_mul (Real.log _), Real.exp_add,
        Real.exp_log hK0]
      push_cast
      ring_nf
    rw [hℓ, h1]
    have h2 : Real.log (h.K M) ≤ Real.log (lo.Cq + 1) + Real.log M := by
      rw [← Real.log_mul (by positivity) hM0.ne']
      exact Real.log_le_log hK0 hK2
    exact hVe _ (by linarith)
  · rw [← Real.exp_add]
    change Real.exp (lo.Cent + lo.Cent * tN h.R 0) ≤ _
    have h2 : lo.Cent * tN h.R 0 ≤ lo.Cent * (61 * Real.log M) := mul_le_mul_of_nonneg_left hi hCe
    have h3 : lo.Cent * 1 ≤ lo.Cent * Real.log M := mul_le_mul_of_nonneg_left hΛ hCe
    exact hVe _ (by linarith)

/-- The start of every host of §33 in the new order. -/
theorem inner_start (lo : LowPar) (hlo : lo.OK) : ForHosts' lo fun _ _ _ _ h =>
    ∀ ω ∈ h.warm, ((h.R.leg 0).st ω 0).1 = true ∧
      ((h.R.leg 0).st ω 0).2 ∈ innerGuard (h.R.leg 0) ω (h.R.ret 0 + 0) :=
  (InLow.and (InLow.of_order (guardStart_order (guardStart_lastTime 0)))
    (start_innerGuard lo hlo)).mono fun kt sl c cx pr e M H h ok => by
    obtain ⟨⟨hM, hΛ, -⟩, H⟩ := H
    have hK := ok.range.1.2.2.1
    change h.K M ≤ (lo.Cq + 1) * (M / Real.log M) at hK
    have hC : 0 < lo.Cq + 1 := by linarith [hlo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact H h ok.coh ok.hyps ok.scale.2 ok.start.2 ok.range.1.2.1
      (hK.trans (mul_le_mul_of_nonneg_left (div_le_self (by linarith) hΛ) hC.le)) ok.vol.2
      fun ω hω => ⟨(ok.entrance ω hω).1, (ok.entrance ω hω).2.1⟩

end Anderson2D.Inner

namespace Anderson2D.Trans

open Anderson2D.Inner

/-- The start of every host of §34 in the new order. -/
theorem trn_start (lo : TrnLow) (hlo : lo.OK) : ForTrn' lo fun _ _ _ _ h =>
    ∀ ω ∈ h.warm, ((h.R.leg 0).st ω 0).1 = true ∧
      ((h.R.leg 0).st ω 0).2 ∈ innerGuard (h.R.leg 0) ω (h.R.ret 0 + 0) :=
  (start_innerGuard lo.toLowPar hlo.1).mono fun _ _ _ _ _ _ _ H h ok =>
    H h.toCenHost ok.coh ok.hyps ok.scale.2 ok.start.2 ok.range.1.2.1 ok.range.1.2.2.1 ok.vol.2
      fun ω hω => ⟨(ok.entrance ω hω).1, (ok.entrance ω hω).2.1⟩

end Anderson2D.Trans
