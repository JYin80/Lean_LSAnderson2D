module

public import Anderson2D.Stage.ConjPassiveTail

/-!
# Passive conjugation: one stage

The passive conjugation of §14.6 of Proposition 8 [wa:prop] along one stage, for a fixed base matrix
and a fixed path of potentials. On the tests of the stage, the caps (14.16) [wa:tworates] at the
start of the stage give the cap `L₂` at every node of the stage for the moving exponent, and half
of the start cap at its end. The windows of length in `[1, 2]` carry the shifts of the dyadic grid,
with the reset (8.20) [eq-B11-11-447] between them, and one comparison of resolvents carries every
larger shift.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The moving exponent -/

/-- The signed rate of §14.6 at the shift `v` for the state `d` and the ramp value `ζ`: the grid
rate `ã` at widths `ω ≤ 𝔟^θ` and `ã/10` above, times `ζ^b`. -/
def conjPassivePath_rate (𝔟 ag b ζ : ℝ) (d : RespData l) (v : ℝ) : ℝ :=
  passRate 𝔟 ag (passiveWidth d.β v) * ζ ^ b

/-- The cap `Q` of `ωT_ω` at the state `d`, for the exponent `φ`, both signs of the rate `r` and the
width `ω = 1 + v/β` (14.16) [wa:tworates]. -/
def ConjPassivePath_Cap (d : RespData l) (φ : Site l → ℝ) (r v Q : ℝ) : Prop :=
  ∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpLe (passiveWidth d.β v •
    conjPassiveCol_T (realL d) φ (σ * r) (passiveWidth d.β v)) Q

private theorem cpq_passRate {𝔟 ag w w' : ℝ} (hag : 0 < ag) (hw : w ≤ w') :
    0 < passRate 𝔟 ag w ∧ passRate 𝔟 ag w ≤ ag ∧ passRate 𝔟 ag w' ≤ passRate 𝔟 ag w := by
  unfold passRate
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> linarith
  · split_ifs <;> linarith
  · split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hw.trans h1) h2
    · linarith
    · exact le_rfl

private theorem cpq_mono {d : RespData l} {φ : Site l → ℝ} {r v Q Q' : ℝ} (hQ : 0 ≤ Q)
    (hQQ : Q ≤ Q') (h : ConjPassivePath_Cap d φ r v Q) : ConjPassivePath_Cap d φ r v Q' :=
  fun σ hσ => conjPassiveCol_opLe_mono (h σ hσ) hQ hQQ

/-- The moving exponent of §14.6 at the time `t` of a stage is a multiple `θ` of the one frozen at
the time `i ≤ t`, `0 ≤ θ ≤ e^{−3b(t−i)/16}`, with the rates of the shift `v` at both times. -/
private theorem cpq_own {d₀ d : RespData l} {ζm sF 𝔟 s₀ b ag i t v : ℝ} (hζ : 0 < ζm)
    (h𝔟 : 0 ≤ 𝔟) (hb : 0 < b) (hag : 0 < ag) (hit : i ≤ t) (hh0 : 0 ≤ d₀.h)
    (hh : d.h = d₀.h * Real.exp (-(t - i))) (hβ : 0 < d.β) (hββ : d.β ≤ d₀.β) (hv : 0 ≤ v) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.exp (-(3 * b * (t - i) / 16)) ∧
      ∀ F : Site l → ℝ, (∀ x, 0 ≤ F x) → ∀ (L : Matrix (Site l) (Site l) ℝ) (σ w : ℝ),
        conjPassiveCol_T L (conjPassiveCol_phi d b (capLen 𝔟 s₀ t) F)
          (σ * conjPassivePath_rate 𝔟 ag b (zetaRamp ζm sF t) d v) w =
        conjPassiveCol_T L (conjPassiveCol_phi d₀ b (capLen 𝔟 s₀ i) F)
          (θ * (σ * conjPassivePath_rate 𝔟 ag b (zetaRamp ζm sF i) d₀ v)) w := by
  obtain ⟨θ, h1, h2, h3⟩ := conjPassiveStart_ramp (d₀ := d₀) (d := d) (sF := sF) (s₀ := s₀) hζ h𝔟 hb
    hit hh0 hh
  have hθ0 : 0 < θ := (Real.exp_pos _).trans_le h1
  have hw : passiveWidth d₀.β v ≤ passiveWidth d.β v := by
    unfold passiveWidth
    have : v / d₀.β ≤ v / d.β := div_le_div_of_nonneg_left hv hβ hββ
    linarith
  obtain ⟨hp0, -, hp⟩ := cpq_passRate (𝔟 := 𝔟) hag hw
  obtain ⟨hp0', -, -⟩ := cpq_passRate (𝔟 := 𝔟) hag (le_refl (passiveWidth d.β v))
  set p := passRate 𝔟 ag (passiveWidth d₀.β v) with hpd
  set p' := passRate 𝔟 ag (passiveWidth d.β v) with hpd'
  refine ⟨θ * (p' / p), by positivity, ?_, fun F hF L σ w => ?_⟩
  · refine le_trans ?_ h2
    exact mul_le_of_le_one_right hθ0.le ((div_le_one hp0).2 hp)
  · have e1 : conjPassiveCol_T L (conjPassiveCol_phi d b (capLen 𝔟 s₀ t) F)
        (σ * conjPassivePath_rate 𝔟 ag b (zetaRamp ζm sF t) d v) w =
        conjPassiveCol_T L (fun x => zetaRamp ζm sF t ^ b *
          conjPassiveCol_phi d b (capLen 𝔟 s₀ t) F x) (σ * p') w := by
      rw [conjPassiveStart_T_scale]
      congr 1
      unfold conjPassivePath_rate
      rw [← hpd']
      ring
    have e2 : (fun x => zetaRamp ζm sF t ^ b * conjPassiveCol_phi d b (capLen 𝔟 s₀ t) F x) =
        fun x => (θ * zetaRamp ζm sF i ^ b) * conjPassiveCol_phi d₀ b (capLen 𝔟 s₀ i) F x := by
      funext x
      rw [h3 F hF x]
      ring
    rw [e1, e2, conjPassiveStart_T_scale]
    congr 1
    unfold conjPassivePath_rate
    rw [← hpd]
    field_simp

/-! ### One stage -/

section Stage

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state of the root field over the base `H₀` at a node of a path of potentials. -/
def conjPassivePath_state (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) (t : ℕ) : RespData l :=
  conjPassiveProb_state H0 E (1 / 𝔪) m.im (gridX g (1 / 𝔪) t ω, gridTime g t)

/-- The exponent of §14.6 at a node, for the length factor of (14.1) [wa:caps]. -/
def conjPassivePath_phi (𝔟 b : ℝ) (g : GridNodes n) (d : RespData l) (t : ℕ) (F : Site l → ℝ) :
    Site l → ℝ :=
  conjPassiveCol_phi d b (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g t)) F

/-- The constants of the passive conjugation at one value of `𝔟`, as `conjPassiveStart_chain` gives
them: the reset (8.20) [eq-B11-11-447], the bounded widths and the provisional bounds of
(14.17) [wa:pass4]. -/
structure ConjPassivePath_Const (H₀ b a₀ Cq Lq Lp L₂ L₃ ag 𝔟 : ℝ) : Prop where
  /-- The start cap is at least four. -/
  Lp4 : 4 ≤ Lp
  /-- The frozen bound lies below the cap `L₂`. -/
  cap : 8 * Lp * Real.exp (2 * H₀) ≤ L₂
  /-- `H₀ ≥ 0`. -/
  H0 : 0 ≤ H₀
  /-- `L₃ ≥ 1`. -/
  L31 : 1 ≤ L₃
  /-- The grid rate is positive. -/
  ag0 : 0 < ag
  /-- The rate of the inputs is positive. -/
  a₀0 : 0 < a₀
  /-- `L_q ≥ 0`. -/
  Lq0 : 0 ≤ Lq
  /-- `L₃` lies below half of the threshold `𝔟^θ`. -/
  thr : 2 * L₃ ≤ 𝔟 ^ (1e-16 : ℝ)
  /-- The reset. -/
  reset : ∀ (M : Matrix (Site l) (Site l) ℝ) (φ : Site l → ℝ) (r w θ : ℝ),
    M.IsSymm → 0 < w → 0 ≤ θ → θ ≤ Real.exp (-(3 * b / 16)) →
    OpLe (w • conjPassiveCol_T M φ r w) (8 * Lp * Real.exp (2 * H₀)) →
    OpLe (w • conjPassiveCol_T M φ (θ * r) w) (Lp / 2)
  /-- The bounded widths. -/
  bdd : ∀ (d : RespData l) (φ : Site l → ℝ) (Z w r : ℝ), 0 < Z →
    ConjPassiveStart_Base d φ (a₀ / Real.exp 1 * Z) 𝔟 Cq Lq 4 2 →
    1 ≤ w → w ≤ 8 * L₃ → |r| ≤ 10 * ag * Z → OpLe (w • conjPassiveCol_T (realL d) φ r w) 2
  /-- The provisional bounds. -/
  gate : ∀ (d : RespData l) (φ : Site l → ℝ) (Z r v : ℝ), 0 < Z →
    ConjPassiveStart_Base d φ (a₀ / Real.exp 1 * Z) 𝔟 Cq Lq 4 2 →
    |r| ≤ ag * Z → 0 ≤ v → L₃ ≤ passiveWidth d.β v →
    (∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpLe (passiveWidth d.β v •
      conjPassiveCol_T (realL d) φ (σ * r) (passiveWidth d.β v)) L₂) →
    (passiveWidth d.β v ≤ 8 * 𝔟 ^ (1e-16 : ℝ) ∨ ∃ v' : ℝ, 0 ≤ v' ∧ v' ≤ v ∧
      𝔟 ^ (1e-16 : ℝ) / 2 ≤ passiveWidth d.β v' ∧ ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        OpLe (passiveWidth d.β v' •
          conjPassiveCol_T (realL d) φ (σ * (10 * r)) (passiveWidth d.β v')) L₂) →
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ConjPassiveDil_Caps d φ (σ * r) v L₂ (1 / 4) (2 * 𝔟 ^ (-(dExp / 10 ^ 8)))

/-- What a node `t` of a stage carries (§14.6): the potential is in the domain of the root field,
the field is within `δ₀` of `m/Y`, and the inputs of the step hold for the moving exponent. -/
def ConjPassivePath_Pt (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) (Fam : Finset (Site l → ℝ)) (ζm b a₀ Cq Lq δ₀ sF : ℝ) (t : ℕ) :
    Prop :=
  let d := conjPassivePath_state H0 E 𝔪 m g ω t
  (gridX g (1 / 𝔪) t ω, gridTime g t) ∈ rootDomain' H0 E (1 / 𝔪) ∧
    (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ δ₀) ∧
    ∀ F ∈ Fam, ConjPassiveStart_Base d (conjPassivePath_phi 𝔟 b g d t F)
      (a₀ * zetaRamp ζm sF (gridTime g t) ^ b) 𝔟 Cq Lq 4 2

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The states of a path of potentials at two nodes `i ≤ t`: `β` and `h` decay by `e^{−(s_t−s_i)}`,
the mass scale is the same. -/
theorem conjPassivePath_beta (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) {i t : ℕ} (hit : i ≤ t) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) :
    let d₀ := conjPassivePath_state H0 E 𝔪 m g ω i
    let d := conjPassivePath_state H0 E 𝔪 m g ω t
    0 < d.β ∧ 0 < d₀.β ∧ 0 < d₀.h ∧ d.m = d₀.m ∧
      d.β = d₀.β * Real.exp (-(gridTime g t - gridTime g i)) ∧
      d.h = d₀.h * Real.exp (-(gridTime g t - gridTime g i)) ∧ d.β ≤ d₀.β := by
  intro d₀ d
  have hr : ∀ s : ℝ, 0 < remVar (1 / 𝔪) s := fun s => mul_pos (by positivity) (Real.exp_pos _)
  have e : d.β = d₀.β * Real.exp (-(gridTime g t - gridTime g i)) := by
    change m.im ^ 2 * remVar (1 / 𝔪) (gridTime g t) =
      m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) * _
    unfold remVar
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    ring_nf
  have h0 : 0 < d₀.β := mul_pos (by positivity) (hr _)
  have hm : d.m = d₀.m := Eq.trans (b := 1 / (1 / 𝔪 * m.im)) rfl rfl
  have hm0 : 0 < d₀.m := by
    change 0 < 1 / (1 / 𝔪 * m.im)
    positivity
  refine ⟨mul_pos (by positivity) (hr _), h0, div_pos h0 hm0, hm, e, ?_, ?_⟩
  · rw [RespData.h, RespData.h, e, hm]
    ring
  · rw [e]
    refine mul_le_of_le_one_right h0.le (Real.exp_le_one_iff.2 ?_)
    linarith [stb_time_mono g hit]

omit n Ωs [∀ k, MeasurableSpace (Ωs k)] in
/-- In the domain of the root field its value is a positive root. -/
theorem conjPassivePath_domRoot {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E 𝔪 : ℝ}
    (h𝔪 : 0 < 𝔪) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E (1 / 𝔪)) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar (1 / 𝔪) p.2) (rootField' H0 E (1 / 𝔪) p) := by
  obtain ⟨ν, q, hν⟩ := id hp
  rw [(rootField_eq' hH hν (by positivity)).2]
  exact hν.1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state at a node of the domain of the root field is a root state. -/
theorem conjPassivePath_root {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E 𝔪 : ℝ} {m : ℂ}
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) {g : GridNodes n} {ω : GridSpace (Site l) n Ωs} {t : ℕ}
    (h : (gridX g (1 / 𝔪) t ω, gridTime g t) ∈ rootDomain' H0 E (1 / 𝔪)) :
    RootState (conjPassivePath_state H0 E 𝔪 m g ω t) :=
  passDiagNode_baseRoot hH (by positivity) hY _ _ (conjPassivePath_domRoot hH h𝔪 h)

private theorem cpq_sign {σ : ℝ} (h : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases h with rfl | rfl <;> simp

private theorem cpq_sign_mul {σ σ' : ℝ} (h : σ = 1 ∨ σ = -1) (h' : σ' = 1 ∨ σ' = -1) :
    σ' * σ = 1 ∨ σ' * σ = -1 := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> norm_num

/-- `e² ≤ 8`. -/
private theorem cpq_exp_two : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [e]
  nlinarith [Real.exp_pos 1]

section Window

variable {H₀ b a₀ Cq Lq Lp L₂ L₃ ag 𝔟 ζm δ₀ δ E 𝔪 Cp : ℝ} {m : ℂ} {g : GridNodes n}
  {k : ℕ → ℕ} {ω : GridSpace (Site l) n Ωs} {Fam : Finset (Site l → ℝ)}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
  {Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ)} {e₀ e₁ : ℤ} {J : ℕ}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The width at a later time of a window of length two is at most `8` times the width at its
start, and at least that width. -/
private theorem cpq_width (H0 : Matrix (Site l) (Site l) ℂ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    {i t : ℕ} (hit : i ≤ t) (h2 : gridTime g t - gridTime g i ≤ 2) {v : ℝ} (hv : 0 ≤ v) :
    passiveWidth (conjPassivePath_state H0 E 𝔪 m g ω i).β v ≤
        passiveWidth (conjPassivePath_state H0 E 𝔪 m g ω t).β v ∧
      passiveWidth (conjPassivePath_state H0 E 𝔪 m g ω t).β v ≤
        8 * passiveWidth (conjPassivePath_state H0 E 𝔪 m g ω i).β v := by
  obtain ⟨h1, h3, -, -, h4, -, h5⟩ := conjPassivePath_beta H0 E 𝔪 m g ω hit h𝔪 hY
  unfold passiveWidth
  refine ⟨?_, ?_⟩
  · have := div_le_div_of_nonneg_left hv h1 h5
    linarith
  · have h6 : v / (conjPassivePath_state H0 E 𝔪 m g ω t).β =
        v / (conjPassivePath_state H0 E 𝔪 m g ω i).β *
          Real.exp (gridTime g t - gridTime g i) := by
      rw [h4, Real.exp_neg]
      field_simp
    have h7 : Real.exp (gridTime g t - gridTime g i) ≤ 8 :=
      (Real.exp_le_exp.2 h2).trans cpq_exp_two
    have h8 : 0 ≤ v / (conjPassivePath_state H0 E 𝔪 m g ω i).β := div_nonneg hv h3.le
    rw [h6]
    nlinarith

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One window of the passive conjugation (§14.6): from the caps `L_p` at its start for every shift
of the dyadic grid, the frozen caps `8L_pe^{2H₀}` at every node of the window, by induction over the
nodes. The induction runs over all shifts together, since a width above `𝔟^θ` uses the tenfold rate
at one smaller shift. -/
private theorem cpq_window (hC : ConjPassivePath_Const (l := l) H₀ b a₀ Cq Lq Lp L₂ L₃ ag 𝔟)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 0 < 𝔟) (hb : 0 < b) (hb1 : b ≤ 1) (hζm : 0 < ζm)
    (hδ₀ : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1 / 32) (hδ₀δ : 4 * δ₀ ≤ δ) (hδ8 : δ ≤ 1 / 8)
    (hδL : 5 * Lp * Real.exp (2 * H₀) * δ ≤ 1 / 8) (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hFam : ∀ F ∈ Fam, LipOne F)
    (hω : ω ∈ conjPassiveProb_tests E 𝔪 𝔟 m Cp Lp L₂ L₃ (5 * Lp * Real.exp (2 * H₀)) δ g k Idx ℰ J)
    {a : ℕ} (ha : a < conjPassiveProb_count g k J)
    (hkJ : k J ≤ conjPassiveProb_win g k J a)
    (hlen : gridTime g (conjPassiveProb_win g k J (a + 1)) -
      gridTime g (conjPassiveProb_win g k J a) ≤ 2) {i : ℕ}
    (hpt : ∀ t, k J ≤ t → t ≤ i → ConjPassivePath_Pt (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 𝔟 m g ω Fam
      ζm b a₀ Cq Lq δ₀ (gridTime g (k J)) t)
    (hnode : ∀ t, k J ≤ t → t < i → ConjPassiveProb_Node m (𝔟 ^ (-(dExp / 12))) Cp
      (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 m g ω t))
    (he₀ : (2 : ℝ) ^ e₀ ≤ (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 m g ω
      (conjPassiveProb_win g k J a)).β / 2)
    (hidx : ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → e ≤ e₁ → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let u := conjPassiveProb_win g k J a
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 m g ω u
      (conjPassivePath_phi 𝔟 b g d u F, σ * conjPassivePath_rate 𝔟 ag b
        (zetaRamp ζm (gridTime g (k J)) (gridTime g u)) d ((2 : ℝ) ^ e), (2 : ℝ) ^ e) ∈ Idx u)
    (hstart : ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → e ≤ e₁ →
      let u := conjPassiveProb_win g k J a
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 m g ω u
      ConjPassivePath_Cap d (conjPassivePath_phi 𝔟 b g d u F) (conjPassivePath_rate 𝔟 ag b
        (zetaRamp ζm (gridTime g (k J)) (gridTime g u)) d ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) Lp) :
    ∀ t, conjPassiveProb_win g k J a ≤ t → t ≤ conjPassiveProb_win g k J (a + 1) → t ≤ i →
      ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → e ≤ e₁ →
      let u := conjPassiveProb_win g k J a
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 m g ω u
      L₃ ≤ passiveWidth d.β ((2 : ℝ) ^ e) →
      ConjPassivePath_Cap (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 m g ω t)
        (conjPassivePath_phi 𝔟 b g d u F) (conjPassivePath_rate 𝔟 ag b
          (zetaRamp ζm (gridTime g (k J)) (gridTime g u)) d ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e)
        (8 * Lp * Real.exp (2 * H₀)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro hut htu hti F hF e he he' u d hL₃ σ hσ
  set H0 := stageBaseE m.im ℰ ω (J + 1) with hH0
  have hH : RealSym H0 := passDiagTests_base_realSym m.im ℰ hs ω (J + 1)
  set ζ := zetaRamp ζm (gridTime g (k J)) (gridTime g u) with hζd
  have hζ0 : 0 < ζ := lt_min one_pos (mul_pos hζm (Real.exp_pos _))
  have hZ0 : 0 < ζ ^ b := Real.rpow_pos_of_pos hζ0 _
  have hv0 : (0 : ℝ) ≤ (2 : ℝ) ^ e := by positivity
  have hLp0 : 0 < Lp := by linarith [hC.Lp4]
  have hagr : |σ * conjPassivePath_rate 𝔟 ag b ζ d ((2 : ℝ) ^ e)| ≤ ag * ζ ^ b := by
    obtain ⟨h1, h2, -⟩ := cpq_passRate (𝔟 := 𝔟) hC.ag0 (le_refl (passiveWidth d.β ((2 : ℝ) ^ e)))
    rw [abs_mul, cpq_sign hσ, one_mul, conjPassivePath_rate, abs_of_pos (mul_pos h1 hZ0)]
    exact mul_le_mul_of_nonneg_right h2 hZ0.le
  have hui : u ≤ i := hut.trans hti
  have hroot : ∀ t', k J ≤ t' → t' ≤ i →
      RootState (conjPassivePath_state H0 E 𝔪 m g ω t') := fun t' h1 h2 =>
    conjPassivePath_root hH h𝔪 hY (hpt t' h1 h2).1
  have hratio : ∀ t', u ≤ t' → t' ≤ t → ∀ x, |d.y x /
      (conjPassivePath_state H0 E 𝔪 m g ω t').y x - 1| ≤ δ := fun t' h1 h2 x => by
    obtain ⟨-, -, -, hm, hβ, -, -⟩ := conjPassivePath_beta H0 E 𝔪 m g ω h1 h𝔪 hY
    have h3 := stb_time_mono g h1
    have h4 := stb_time_mono g (h2.trans htu)
    have hwin := (conjPassiveStart_win (hroot u hkJ hui) hY hβ hm (by linarith) (by linarith) hδ₀
      hδ₀1 (hpt u hkJ hui).2.1 (hpt t' (hkJ.trans h1) (h2.trans hti)).2.1).1
    exact (hwin.2.2.2.2.2.2.2.2.2 x).trans hδ₀δ
  refine conjPassiveProb_use h𝔪 hY hLp0.le (by linarith) hδ8 hδL hs hω ha hv0
    (hidx F hF e he he' σ hσ) hlen hut htu (hpt u hkJ hui).1 hL₃ (hstart F hF e he he' σ hσ)
    (fun t' h1 h2 => ⟨(hpt t' (hkJ.trans h1) (by omega)).1, hnode t' (hkJ.trans h1) (by omega),
      hratio t' h1 h2.le, fun σ' hσ' => ?_⟩) (hpt t (hkJ.trans hut) hti).1 (hratio t hut le_rfl)
  -- the provisional bounds at an earlier node of the window
  have ht2 : gridTime g t' - gridTime g u ≤ 2 := by
    have := stb_time_mono g (h2.le.trans htu)
    linarith
  obtain ⟨-, -, hh0, -, -, hh, -⟩ := conjPassivePath_beta H0 E 𝔪 m g ω h1 h𝔪 hY
  have hLip := hFam F hF
  have hbase : ConjPassiveStart_Base (conjPassivePath_state H0 E 𝔪 m g ω t')
      (conjPassivePath_phi 𝔟 b g d u F) (a₀ / Real.exp 1 * ζ ^ b) 𝔟 Cq Lq 4 2 :=
    conjPassiveStart_frozen hζm h𝔟.le hb hb1 (stb_time_mono g h1) (by linarith) hh0.le hh
      hC.a₀0.le hC.Lq0 hLip.1
      ((hpt t' (hkJ.trans h1) (by omega)).2.2 F hF)
  obtain ⟨hw1, hw2⟩ := cpq_width (E := E) (g := g) (ω := ω) H0 h𝔪 hY h1 ht2 hv0
  refine hC.gate _ _ (ζ ^ b) _ _ hZ0 hbase hagr hv0 (hL₃.trans hw1) (fun σ'' hσ'' => ?_) ?_ σ' hσ'
  · have h3 := ih t' h2 h1 (h2.le.trans htu) (by omega) F hF e he he' hL₃ (σ'' * σ)
      (cpq_sign_mul hσ hσ'')
    rw [mul_assoc] at h3
    exact conjPassiveCol_opLe_mono h3 (by positivity) hC.cap
  · rcases le_or_gt (passiveWidth d.β ((2 : ℝ) ^ e)) (𝔟 ^ (1e-16 : ℝ)) with h3 | h3
    · exact Or.inl (hw2.trans (by linarith))
    · -- one smaller shift with a width near `𝔟^θ`
      right
      have hβ : 0 < d.β := (hroot u hkJ hui).1
      have hθ2 : 2 ≤ 𝔟 ^ (1e-16 : ℝ) := by linarith [hC.thr, hC.L31]
      set B := 𝔟 ^ (1e-16 : ℝ) with hB
      have hv1 : 0 < d.β * (B - 1) := mul_pos hβ (by linarith)
      obtain ⟨e', h4, h5⟩ := exists_mem_Ico_zpow hv1 (one_lt_two : (1 : ℝ) < 2)
      rw [zpow_add_one₀ two_ne_zero] at h5
      have hle : (2 : ℝ) ^ e' < (2 : ℝ) ^ e := by
        refine lt_of_le_of_lt h4 ?_
        unfold passiveWidth at h3
        rw [← lt_div_iff₀' hβ]
        linarith
      have hee : e' ≤ e := ((zpow_lt_zpow_iff_right₀ one_lt_two).1 hle).le
      have he0' : e₀ ≤ e' := by
        have h6 : (2 : ℝ) ^ e₀ < (2 : ℝ) ^ (e' + 1) := by
          rw [zpow_add_one₀ two_ne_zero]
          have : d.β / 2 ≤ d.β * (B - 1) := by nlinarith
          linarith [he₀]
        have := (zpow_lt_zpow_iff_right₀ one_lt_two).1 h6
        omega
      have hw3 : passiveWidth d.β ((2 : ℝ) ^ e') ≤ B := by
        unfold passiveWidth
        have : (2 : ℝ) ^ e' / d.β ≤ B - 1 := by
          rw [div_le_iff₀ hβ]
          linarith
        linarith
      have hw4 : B / 2 ≤ passiveWidth d.β ((2 : ℝ) ^ e') := by
        unfold passiveWidth
        have : (B - 1) / 2 ≤ (2 : ℝ) ^ e' / d.β := by
          rw [le_div_iff₀ hβ]
          linarith
        linarith
      obtain ⟨hw5, -⟩ := cpq_width (E := E) (g := g) (ω := ω) H0 h𝔪 hY h1 ht2
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e')
      refine ⟨(2 : ℝ) ^ e', by positivity, hle.le, hw4.trans hw5, fun σ'' hσ'' => ?_⟩
      have h6 := ih t' h2 h1 (h2.le.trans htu) (by omega) F hF e' he0' (hee.trans he')
        (by linarith [hC.thr]) (σ'' * σ) (cpq_sign_mul hσ hσ'')
      have e1 : σ'' * (10 * (σ * conjPassivePath_rate 𝔟 ag b ζ d ((2 : ℝ) ^ e))) =
          σ'' * σ * conjPassivePath_rate 𝔟 ag b ζ d ((2 : ℝ) ^ e') := by
        unfold conjPassivePath_rate passRate
        rw [ite_eq_right (not_le.2 h3), ite_eq_left hw3]
        ring
      rw [e1]
      exact conjPassiveCol_opLe_mono h6 (by positivity) hC.cap

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One stage of the passive conjugation (14.16) [wa:tworates] (§14.6), on the tests of the stage
and the increment test: if every node up to `i` carries its inputs, every earlier node the node
conditions, and the start of the stage the caps `L_p` at every dyadic shift from `2^{e₀}` on, then
the caps `L₂` hold at every node up to `i`, for the moving exponent and its rates, and at the end of
the stage the caps `L_p/2`. -/
theorem conjPassivePath_stage (hC : ConjPassivePath_Const (l := l) H₀ b a₀ Cq Lq Lp L₂ L₃ ag 𝔟)
    (h𝔪 : 1 ≤ 𝔪) (hY : 0 < m.im) (h𝔟 : 0 < 𝔟) (hb : 0 < b) (hb1 : b ≤ 1) (hζm : 0 < ζm)
    (hδ₀ : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1 / 32) (hδ₀δ : 4 * δ₀ ≤ δ) (hδ8 : δ ≤ 1 / 8)
    (hδL : 5 * Lp * Real.exp (2 * H₀) * δ ≤ 1 / 8) (hδLp : 64 * Lp * δ₀ ≤ 1)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hFam : ∀ F ∈ Fam, LipOne F)
    (hω : ω ∈ conjPassiveProb_tests E 𝔪 𝔟 m Cp Lp L₂ L₃ (5 * Lp * Real.exp (2 * H₀)) δ g k Idx ℰ J)
    (hincr : ω ∈ conjPassiveTail_incr (l := l) (Ωs := Ωs) 𝔪 g k J)
    (hw0 : conjPassiveProb_win g k J 0 = k J)
    (hwq : conjPassiveProb_win g k J (conjPassiveProb_count g k J) = k (J + 1))
    (hwin : ∀ a < conjPassiveProb_count g k J, k J ≤ conjPassiveProb_win g k J a ∧
      conjPassiveProb_win g k J a < conjPassiveProb_win g k J (a + 1) ∧
      conjPassiveProb_win g k J (a + 1) ≤ k (J + 1) ∧
      1 ≤ gridTime g (conjPassiveProb_win g k J (a + 1)) -
        gridTime g (conjPassiveProb_win g k J a) ∧
      gridTime g (conjPassiveProb_win g k J (a + 1)) - gridTime g (conjPassiveProb_win g k J a) ≤ 2)
    {i : ℕ} (hJi : k J ≤ i) (hiJ : i ≤ k (J + 1))
    (hlen : 1 ≤ gridTime g (k (J + 1)) - gridTime g (k J))
    (hpt : ∀ t, k J ≤ t → t ≤ i → ConjPassivePath_Pt (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 𝔟 m g ω Fam
      ζm b a₀ Cq Lq δ₀ (gridTime g (k J)) t)
    (hnode : ∀ t, k J ≤ t → t < i → ConjPassiveProb_Node m (𝔟 ^ (-(dExp / 12))) Cp
      (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 m g ω t))
    (he₀ : ∀ t, k J ≤ t → t ≤ i → (2 : ℝ) ^ e₀ ≤
      (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 m g ω t).β / 2)
    (he₁ : ∀ e : ℤ, e₁ < e → 1 + 2 * (‖m‖ + m.im) ≤ (2 : ℝ) ^ e / (32 * Lp * m.im))
    (hidx : ∀ a < conjPassiveProb_count g k J, ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → e ≤ e₁ →
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let u := conjPassiveProb_win g k J a
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 m g ω u
      (conjPassivePath_phi 𝔟 b g d u F, σ * conjPassivePath_rate 𝔟 ag b
        (zetaRamp ζm (gridTime g (k J)) (gridTime g u)) d ((2 : ℝ) ^ e), (2 : ℝ) ^ e) ∈ Idx u)
    (hstart : ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e →
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 m g ω (k J)
      ConjPassivePath_Cap d (conjPassivePath_phi 𝔟 b g d (k J) F) (conjPassivePath_rate 𝔟 ag b
        (zetaRamp ζm (gridTime g (k J)) (gridTime g (k J))) d ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) Lp) :
    (∀ t, k J ≤ t → t ≤ i → ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e →
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 m g ω t
      ConjPassivePath_Cap d (conjPassivePath_phi 𝔟 b g d t F) (conjPassivePath_rate 𝔟 ag b
        (zetaRamp ζm (gridTime g (k J)) (gridTime g t)) d ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) L₂) ∧
    (i = k (J + 1) → ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e →
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 m g ω i
      ConjPassivePath_Cap d (conjPassivePath_phi 𝔟 b g d i F) (conjPassivePath_rate 𝔟 ag b
        (zetaRamp ζm (gridTime g (k J)) (gridTime g i)) d ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e)
          (Lp / 2)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  set H0 := stageBaseE m.im ℰ ω (J + 1) with hH0
  have hH : RealSym H0 := passDiagTests_base_realSym m.im ℰ hs ω (J + 1)
  set q := conjPassiveProb_count g k J with hq
  set u := conjPassiveProb_win g k J with hu
  set D := conjPassivePath_state H0 E 𝔪 m g ω with hD
  set ζ : ℕ → ℝ := fun t => zetaRamp ζm (gridTime g (k J)) (gridTime g t) with hζ
  have hLp0 : 0 < Lp := by linarith [hC.Lp4]
  have hexp1 : 1 ≤ Real.exp (2 * H₀) := Real.one_le_exp (by linarith [hC.H0])
  have h8 : 8 * Lp ≤ 8 * Lp * Real.exp (2 * H₀) := le_mul_of_one_le_right (by positivity) hexp1
  have hL₂ : 8 * Lp ≤ L₂ := h8.trans hC.cap
  have hZ : ∀ t, 0 < ζ t ^ b := fun t =>
    Real.rpow_pos_of_pos (lt_min one_pos (mul_pos hζm (Real.exp_pos _))) _
  have hroot : ∀ t, k J ≤ t → t ≤ i → RootState (D t) := fun t h1 h2 =>
    conjPassivePath_root hH h𝔪0 hY (hpt t h1 h2).1
  have hsym : ∀ t, k J ≤ t → t ≤ i → (realL (D t)).IsSymm := fun t h1 h2 =>
    (conjPassiveCol_lap _ (hroot t h1 h2)).1
  have hW0 : ∀ t, k J ≤ t → t ≤ i → ∀ e : ℤ, 1 ≤ passiveWidth (D t).β ((2 : ℝ) ^ e) :=
    fun t h1 h2 e => by
      unfold passiveWidth
      have : 0 < (2 : ℝ) ^ e / (D t).β := div_pos (by positivity) (hroot t h1 h2).1
      linarith
  -- the passage from a frozen to a moving exponent
  have hmove : ∀ s t, k J ≤ s → s ≤ t → t ≤ i → ∀ e : ℤ, ∃ θ : ℝ, 0 ≤ θ ∧
      θ ≤ Real.exp (-(3 * b * (gridTime g t - gridTime g s) / 16)) ∧
      ∀ F ∈ Fam, ∀ (L : Matrix (Site l) (Site l) ℝ) (σ w : ℝ),
        conjPassiveCol_T L (conjPassivePath_phi 𝔟 b g (D t) t F)
          (σ * conjPassivePath_rate 𝔟 ag b (ζ t) (D t) ((2 : ℝ) ^ e)) w =
        conjPassiveCol_T L (conjPassivePath_phi 𝔟 b g (D s) s F)
          (θ * (σ * conjPassivePath_rate 𝔟 ag b (ζ s) (D s) ((2 : ℝ) ^ e))) w := by
    intro s t h1 h2 h3 e
    obtain ⟨h4, h5, h6, -, -, h7, h9⟩ := conjPassivePath_beta H0 E 𝔪 m g ω h2 h𝔪0 hY
    obtain ⟨θ, h10, h11, h12⟩ := cpq_own (𝔟 := 𝔟) (sF := gridTime g (k J))
      (s₀ := dExp * Real.log 𝔟) (ag := ag) hζm h𝔟.le hb hC.ag0 (stb_time_mono g h2) h6.le h7 h4 h9
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e)
    exact ⟨θ, h10, h11, fun F hF L σ w => h12 F (hFam F hF).1 L σ w⟩
  have hθ1 : ∀ s t, s ≤ t → Real.exp (-(3 * b * (gridTime g t - gridTime g s) / 16)) ≤ 1 :=
    fun s t h => Real.exp_le_one_iff.2 (by
      have := sub_nonneg.2 (stb_time_mono g h)
      have : 0 ≤ 3 * b * (gridTime g t - gridTime g s) := by positivity
      linarith)
  -- the frozen caps move to the moving exponent, and reset after unit time
  have hkeep : ∀ s t, k J ≤ s → s ≤ t → t ≤ i → ∀ F ∈ Fam, ∀ e : ℤ, ∀ Q : ℝ, 1 ≤ Q →
      ConjPassivePath_Cap (D t) (conjPassivePath_phi 𝔟 b g (D s) s F)
        (conjPassivePath_rate 𝔟 ag b (ζ s) (D s) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) Q →
      ConjPassivePath_Cap (D t) (conjPassivePath_phi 𝔟 b g (D t) t F)
        (conjPassivePath_rate 𝔟 ag b (ζ t) (D t) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) Q := by
    intro s t h1 h2 h3 F hF e Q hQ h σ hσ
    obtain ⟨θ, h4, h5, h6⟩ := hmove s t h1 h2 h3 e
    rw [h6 F hF]
    exact conjPassiveStart_rate_le (hsym t (h1.trans h2) h3)
      (by linarith [hW0 t (h1.trans h2) h3 e]) h4 (h5.trans (hθ1 s t h2)) hQ (h σ hσ)
  have hreset : ∀ s t, k J ≤ s → s ≤ t → t ≤ i → 1 ≤ gridTime g t - gridTime g s →
      ∀ F ∈ Fam, ∀ e : ℤ,
      ConjPassivePath_Cap (D t) (conjPassivePath_phi 𝔟 b g (D s) s F)
        (conjPassivePath_rate 𝔟 ag b (ζ s) (D s) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e)
        (8 * Lp * Real.exp (2 * H₀)) →
      ConjPassivePath_Cap (D t) (conjPassivePath_phi 𝔟 b g (D t) t F)
        (conjPassivePath_rate 𝔟 ag b (ζ t) (D t) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) (Lp / 2) := by
    intro s t h1 h2 h3 h1t F hF e h σ hσ
    obtain ⟨θ, h4, h5, h6⟩ := hmove s t h1 h2 h3 e
    rw [h6 F hF]
    refine hC.reset _ _ _ _ _ (hsym t (h1.trans h2) h3) (by linarith [hW0 t (h1.trans h2) h3 e])
      h4 (h5.trans (Real.exp_le_exp.2 ?_)) (h σ hσ)
    have : 3 * b * 1 ≤ 3 * b * (gridTime g t - gridTime g s) :=
      mul_le_mul_of_nonneg_left h1t (by positivity)
    linarith
  -- bounded widths
  have hbdd : ∀ t, k J ≤ t → t ≤ i → ∀ F ∈ Fam, ∀ e : ℤ,
      passiveWidth (D t).β ((2 : ℝ) ^ e) ≤ 8 * L₃ →
      ConjPassivePath_Cap (D t) (conjPassivePath_phi 𝔟 b g (D t) t F)
        (conjPassivePath_rate 𝔟 ag b (ζ t) (D t) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) 2 := by
    intro t h1 h2 F hF e hw σ hσ
    have h3 := (hpt t h1 h2).2.2 F hF
    have h4 : a₀ / Real.exp 1 * ζ t ^ b ≤ a₀ * ζ t ^ b :=
      mul_le_mul_of_nonneg_right (div_le_self hC.a₀0.le (Real.one_le_exp zero_le_one)) (hZ t).le
    obtain ⟨h5, h6, -⟩ := cpq_passRate (𝔟 := 𝔟) hC.ag0
      (le_refl (passiveWidth (D t).β ((2 : ℝ) ^ e)))
    refine hC.bdd _ _ (ζ t ^ b) _ _ (hZ t)
      (conjPassiveStart_mono h𝔟.le hC.Lq0 h3 h4 le_rfl le_rfl le_rfl le_rfl) (hW0 t h1 h2 e) hw ?_
    rw [abs_mul, cpq_sign hσ, one_mul, conjPassivePath_rate, abs_of_pos (mul_pos h5 (hZ t))]
    refine mul_le_mul_of_nonneg_right ?_ (hZ t).le
    linarith [hC.ag0]
  -- the largest shifts
  have htail : ∀ t, k J ≤ t → t ≤ i → ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → e₁ < e →
      ConjPassivePath_Cap (D t) (conjPassivePath_phi 𝔟 b g (D (k J)) (k J) F)
        (conjPassivePath_rate 𝔟 ag b (ζ (k J)) (D (k J)) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) (3 * Lp) := by
    intro t h1 h2 F hF e he he' σ hσ
    have hγ : 0 < 1 / 𝔪 := by positivity
    have hν0 := conjPassivePath_domRoot hH h𝔪0 (hpt (k J) le_rfl hJi).1
    have hν1 := conjPassivePath_domRoot hH h𝔪0 (hpt t h1 h2).1
    set ν0 := rootField' H0 E (1 / 𝔪) (gridX g (1 / 𝔪) (k J) ω, gridTime g (k J)) with hν0d
    set ν1 := rootField' H0 E (1 / 𝔪) (gridX g (1 / 𝔪) t ω, gridTime g t) with hν1d
    have hfield : ∀ ν : Site l → ℂ, (∀ x, ‖ν x / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ δ₀) → ∀ x,
        ‖ν x - m‖ ≤ δ₀ * m.im := fun ν h x => by
      have h3 := h x
      rwa [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY] at h3
    have hf0 := hfield ν0 (hpt (k J) le_rfl hJi).2.1
    have hf1 := hfield ν1 (hpt t h1 h2).2.1
    have him : ∀ ν : Site l → ℂ, (∀ x, ‖ν x - m‖ ≤ δ₀ * m.im) → ∀ x,
        |(ν x).im - m.im| ≤ δ₀ * m.im := fun ν h x => by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (h x)
    have hsz : ∀ (ν : Site l → ℂ) (s : ℝ), 0 ≤ s → (∀ x, ‖ν x - m‖ ≤ δ₀ * m.im) → ∀ x,
        remVar (1 / 𝔪) s * ‖ν x‖ ≤ ‖m‖ + m.im := fun ν s hs0 h x => by
      have h3 : remVar (1 / 𝔪) s ≤ 1 := by
        unfold remVar
        have h4 := Real.exp_le_one_iff.2 (neg_nonpos.2 hs0)
        have h5 : 1 / 𝔪 ≤ 1 := (div_le_one h𝔪0).2 h𝔪
        exact (mul_le_mul h5 h4 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
      have h4 : ‖ν x‖ ≤ ‖ν x - m‖ + ‖m‖ := by simpa using norm_add_le (ν x - m) m
      have h5 := h x
      have h6 : δ₀ * m.im ≤ m.im := mul_le_of_le_one_left hY.le (by linarith)
      calc remVar (1 / 𝔪) s * ‖ν x‖ ≤ 1 * ‖ν x‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ ≤ _ := by linarith
    have hhalf : ∀ x, m.im / 2 ≤ (ν0 x).im := fun x => by
      have h3 := (abs_le.1 (him ν0 hf0 x)).1
      nlinarith
    refine conjPassiveTail_base (Y := m.im) (p := (gridX g (1 / 𝔪) (k J) ω, gridTime g (k J)))
      (p' := (gridX g (1 / 𝔪) t ω, gridTime g t)) hH hγ hY hν0 hν1 (stb_time_mono g h1)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e) (ε := 1 / (8 * Lp)) (by positivity)
      ((div_le_one (by positivity)).2 (by linarith [hC.Lp4])) hLp0.le (le_of_eq (by field_simp))
      (fun x => ?_) (fun x => ?_) _ _ (hstart F hF e he σ hσ)
    · have h3 := hincr t h1 (h2.trans hiJ) x
      have h4 := hsz ν0 _ (stb_time_nonneg g (k J)) hf0 x
      have h5 := hsz ν1 _ (stb_time_nonneg g t) hf1 x
      have h6 := he₁ e he'
      have h7 : (2 : ℝ) ^ e / (32 * Lp * m.im) =
          1 / (8 * Lp) / 2 * ((2 : ℝ) ^ e / m.im ^ 2 * (m.im / 2)) := by
        field_simp
        norm_num
      have h9 : 1 / (8 * Lp) / 2 * ((2 : ℝ) ^ e / m.im ^ 2 * (m.im / 2)) ≤
          1 / (8 * Lp) / 2 * ((2 : ℝ) ^ e / m.im ^ 2 * (ν0 x).im) := by
        have := hhalf x
        gcongr
      have h10 := h7.symm.le.trans' (le_refl _)
      calc _ ≤ 1 + 2 * (‖m‖ + m.im) := by
            change |gridX g (1 / 𝔪) t ω x - gridX g (1 / 𝔪) (k J) ω x| +
              remVar (1 / 𝔪) (gridTime g (k J)) * ‖ν0 x‖ +
              remVar (1 / 𝔪) (gridTime g t) * ‖ν1 x‖ ≤ _
            linarith
        _ ≤ (2 : ℝ) ^ e / (32 * Lp * m.im) := h6
        _ = _ := h7
        _ ≤ _ := h9
    · have h3 := him ν0 hf0 x
      have h4 := him ν1 hf1 x
      have h5 : |(ν1 x).im - (ν0 x).im| ≤ 2 * δ₀ * m.im := by
        have e1 : (ν1 x).im - (ν0 x).im = ((ν1 x).im - m.im) - ((ν0 x).im - m.im) := by ring
        rw [e1]
        refine (abs_sub _ _).trans ?_
        linarith
      refine h5.trans ?_
      have h6 : 1 / (8 * Lp) / 2 * (m.im / 2) ≤ 1 / (8 * Lp) / 2 * (ν0 x).im :=
        mul_le_mul_of_nonneg_left (hhalf x) (by positivity)
      refine le_trans ?_ h6
      have h7 : 1 / (8 * Lp) / 2 * (m.im / 2) = m.im / (32 * Lp) := by
        field_simp
        norm_num
      rw [h7, le_div_iff₀ (by positivity)]
      nlinarith
  -- the starts of the windows
  have hwstart : ∀ a ≤ q, u a ≤ i → ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → e ≤ e₁ →
      ConjPassivePath_Cap (D (u a)) (conjPassivePath_phi 𝔟 b g (D (u a)) (u a) F)
        (conjPassivePath_rate 𝔟 ag b (ζ (u a)) (D (u a)) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) Lp ∧
      (0 < a → ConjPassivePath_Cap (D (u a)) (conjPassivePath_phi 𝔟 b g (D (u a)) (u a) F)
        (conjPassivePath_rate 𝔟 ag b (ζ (u a)) (D (u a)) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e)
          (Lp / 2)) := by
    intro a
    induction a with
    | zero =>
      intro _ _ F hF e he _
      refine ⟨?_, fun h => absurd h (lt_irrefl _)⟩
      rw [hw0]
      exact hstart F hF e he
    | succ a ih =>
      intro haq hai F hF e he he'
      obtain ⟨h1, h2, h3, h4, h5⟩ := hwin a (by omega)
      have h6 : u a ≤ i := h2.le.trans hai
      have hhalf : ConjPassivePath_Cap (D (u (a + 1)))
          (conjPassivePath_phi 𝔟 b g (D (u (a + 1))) (u (a + 1)) F)
          (conjPassivePath_rate 𝔟 ag b (ζ (u (a + 1))) (D (u (a + 1))) ((2 : ℝ) ^ e))
          ((2 : ℝ) ^ e) (Lp / 2) := by
        rcases le_or_gt L₃ (passiveWidth (D (u a)).β ((2 : ℝ) ^ e)) with h7 | h7
        · refine hreset (u a) (u (a + 1)) h1 h2.le hai h4 F hF e ?_
          exact cpq_window hC h𝔪0 hY h𝔟 hb hb1 hζm hδ₀ hδ₀1 hδ₀δ hδ8 hδL hs hFam hω
            (by omega : a < q) h1 h5 hpt hnode (he₀ _ h1 h6) (hidx a (by omega))
            (fun F hF e he he' => (ih (by omega) h6 F hF e he he').1) (u (a + 1)) h2.le le_rfl hai
            F hF e he he' h7
        · refine cpq_mono (by norm_num) (by linarith [hC.Lp4])
            (hbdd (u (a + 1)) (h1.trans h2.le) hai F hF e ?_)
          obtain ⟨-, h8⟩ := cpq_width (E := E) (g := g) (ω := ω) H0 h𝔪0 hY h2.le h5
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e)
          exact h8.trans (by linarith)
      exact ⟨cpq_mono (by positivity) (by linarith) hhalf, fun _ => hhalf⟩
  refine ⟨fun t h1 h2 F hF e he => ?_, fun hi F hF e he => ?_⟩
  · rcases le_or_gt e e₁ with he' | he'
    · -- the window of the node
      obtain ⟨a, haq, h3, h4⟩ : ∃ a < q, u a ≤ t ∧ t ≤ u (a + 1) := by
        have hq0 : 0 < q := by
          rcases Nat.eq_zero_or_pos q with h | h
          · exfalso
            rw [h, hw0] at hwq
            rw [← hwq] at hlen
            linarith
          · exact h
        by_contra hcon
        push Not at hcon
        have h5 : ∀ a ≤ q, u a ≤ t := by
          intro a
          induction a with
          | zero => intro _; rw [hw0]; exact h1
          | succ a ih => intro ha; exact (hcon a (by omega) (ih (by omega))).le
        have h6 := hcon (q - 1) (by omega) (h5 (q - 1) (by omega))
        rw [show q - 1 + 1 = q by omega, hwq] at h6
        omega
      obtain ⟨h5, h6, h7, h8', h9⟩ := hwin a haq
      have h10 : u a ≤ i := h3.trans h2
      rcases le_or_gt L₃ (passiveWidth (D (u a)).β ((2 : ℝ) ^ e)) with h11 | h11
      · refine cpq_mono (by positivity) hC.cap (hkeep (u a) t h5 h3 h2 F hF e _ (by linarith
          [hC.Lp4]) ?_)
        exact cpq_window hC h𝔪0 hY h𝔟 hb hb1 hζm hδ₀ hδ₀1 hδ₀δ hδ8 hδL hs hFam hω haq h5 h9
          hpt hnode (he₀ _ h5 h10) (hidx a haq)
          (fun F hF e he he' => (hwstart a haq.le h10 F hF e he he').1) t h3 h4 h2 F hF e he he' h11
      · refine cpq_mono (by norm_num) (by linarith [hC.Lp4]) (hbdd t h1 h2 F hF e ?_)
        have h12 := stb_time_mono g h4
        obtain ⟨-, h13⟩ := cpq_width (E := E) (g := g) (ω := ω) H0 h𝔪0 hY h3 (by linarith)
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e)
        exact h13.trans (by linarith)
    · exact cpq_mono (by positivity) (by linarith) (hkeep (k J) t le_rfl h1 h2 F hF e _
        (by linarith [hC.Lp4]) (htail t h1 h2 F hF e he he'))
  · rcases le_or_gt e e₁ with he' | he'
    · have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · exfalso
          rw [h, hw0] at hwq
          rw [← hwq] at hlen
          linarith
        · exact h
      have h1 := (hwstart q le_rfl (by rw [hwq, hi]) F hF e he he').2 hq0
      rw [hwq, ← hi] at h1
      exact h1
    · refine hreset (k J) i le_rfl hJi le_rfl (by rw [hi]; exact hlen) F hF e ?_
      exact cpq_mono (by positivity) (by linarith) (htail i hJi le_rfl F hF e he he')

end Window

end Stage

end Anderson2D.Stage
