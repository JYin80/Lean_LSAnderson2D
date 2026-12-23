module

public import Anderson2D.Stage.Defs
public import Anderson2D.Return.Continuation

/-!
# The continued state of Proposition 9

The exponent `κ_w`, the ball radius `t_*`, the scaled correction and weights, the continued state
after adding a correction (the unique fixed point of the diagonal equation in the ball), the
hypotheses of Proposition 9 [co:jump] at one state and its conclusion predicates (15.3)–(15.5).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- `κ_w = 10⁻⁷/32` of §15.1. -/
def kwExp : ℝ := 1e-7 / 32

/-- The ball radius `t_* = δ𝔟^{50κ_w} = 𝔟^{−(b_c − 50κ_w)}` of the fixed point. -/
def tStar (𝔟 : ℝ) : ℝ := 𝔟 ^ (-(bcExp - 50 * kwExp))

/-- The diagonal of `R⁻¹ = diag(√(βy))⁻¹` of §15.1. -/
def jumpRinv (d : RespData l) : Site l → ℝ := fun x => (Real.sqrt (d.β * d.y x))⁻¹

/-- The scaled correction `R⁻¹ℰR⁻¹` of (15.10) [co:wood]. -/
def jumpPhi (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) : Matrix (Site l) (Site l) ℝ :=
  diagonal (jumpRinv d) * ℰ * diagonal (jumpRinv d)

/-- The weights `w_x = Kc_x = βy_x²` of §15.2. -/
def jumpW (d : RespData l) : Site l → ℝ := fun x => d.β * d.y x ^ 2

/-- The diagonal equation `u = Ψ(u)` of (15.10) [co:wood] at `ω = 1` has exactly one solution in
the sup-ball of radius `t`. -/
def JumpOk (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) (t : ℝ) : Prop :=
  ∃! v : Site l → ℂ, (∀ x, ‖v x‖ ≤ t) ∧ fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) v = v

/-- The continued state of Proposition 9 [co:jump] after adding `ℰ` to the scaled matrix:
the field `ν + yu` and the resolvent `R⁻¹L₁(u)R⁻¹` at the unique
fixed point `u` in the `t`-ball; the state itself when there is no unique fixed point. -/
def jumpState (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) (t : ℝ) : RespData l := by
  classical
  exact if h : JumpOk d ℰ t then
    ⟨d.m, d.β, (diagonal (jumpRinv d)).map Complex.ofReal *
        (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) h.exists.choose)⁻¹ *
        (diagonal (jumpRinv d)).map Complex.ofReal,
      fun x => d.ν x + (d.y x : ℂ) * h.exists.choose x⟩
  else d

/-- The hypotheses of Proposition 9 [co:jump] at one incoming state. -/
def JumpHyp (d d₀ : RespData l) (c₀ s 𝔪 𝔟 A B C aS bS R : ℝ) : Prop :=
  (∀ x, ‖d.ν x‖ ≤ C ∧ C⁻¹ ≤ d.y x ∧ d.y x ≤ C) ∧
  OpNormLe (analyticQ d.G d.β) (1 / 2) ∧ LoewnerLe ((1 / 2 : ℝ) • refL d₀.Lap c₀ s) d.Lap ∧
  d.J 0 ≤ C * B ∧ B ≤ C * A ^ 4 ∧ MixLe d.mass d.C (C * A ^ 2) ∧
  (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ C) ∧
  (∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (C * 𝔟 ^ kwExp * A ^ 2)) ∧
  SpatialFirst d distFam aS bS R C ∧
  IsUnit d.G.det ∧ OpNormLe d.G⁻¹ (𝔟 ^ dExp) ∧
  C⁻¹ ≤ 𝔪 / d.m ∧ 𝔪 / d.m ≤ C * Real.log 𝔪 ∧
  1 / Real.sqrt d.h ≤ 𝔪 ^ (31 + dExp) ∧ 1 / d.β ≤ 𝔪 ^ (61 + dExp) ∧ 𝔪 ^ 32 ≤ (l : ℝ)

/-- The field norm `‖f‖_{L^p(c)}` of a complex field. -/
def cFieldNorm (p : ℝ) (c : Site l → ℝ) (f : Site l → ℂ) : ℝ :=
  (∑ x, c x * ‖f x‖ ^ p) ^ (1 / p)

/-- `‖M‖_{L^p(c) → L^p(c)} ≤ t` for a complex kernel acting on fields. -/
def CFieldOpLe (p : ℝ) (c : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (t : ℝ) : Prop :=
  ∀ f : Site l → ℂ, cFieldNorm p c (M *ᵥ f) ≤ t * cFieldNorm p c f

/-- `‖M‖_{∞ → ∞} ≤ t` for a complex kernel acting on fields. -/
def CFieldSupLe (M : Matrix (Site l) (Site l) ℂ) (t : ℝ) : Prop :=
  ∀ f : Site l → ℂ, ∀ x, ‖(M *ᵥ f) x‖ ≤ t * ⨆ z, ‖f z‖

/-- (15.3) [co:active], lines 2–4: `max|G⁺ − G| + ‖Q⁺ − Q‖ ≤ ξ`;
`‖𝒬⁺ − 𝒬‖_{p→p} + ‖𝒫⁺ − 𝒫‖_{p→p} ≤ ξ` on `L^p(c)` for `p = 2, ∞`; and the form order. Each sum
of two norms is written with two bounds `t₁ + t₂ ≤ ξ`. -/
def JumpActive (d d' : RespData l) (ξ : ℝ) : Prop :=
  (∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ ξ ∧ (∀ x z, ‖d'.G x z - d.G x z‖ ≤ t₁) ∧
    OpNormLe (analyticQ d'.G d'.β - analyticQ d.G d.β) t₂) ∧
  (∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ ξ ∧ CFieldOpLe 2 d.mass (d'.Qd - d.Qd) t₁ ∧
    FieldOpLe 2 d.mass (pKer d' - pKer d) t₂) ∧
  (∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ ξ ∧ CFieldSupLe (d'.Qd - d.Qd) t₁ ∧
    FieldSupLe (pKer d' - pKer d) t₂) ∧
  LoewnerLe ((1 - ξ) • d.Lap) d'.Lap ∧ LoewnerLe d'.Lap ((1 + ξ) • d.Lap)

/-- (15.4) [co:passive] at every width `ω ≥ 1`. -/
def JumpPassive (d d' : RespData l) (ξ A : ℝ) : Prop :=
  ∀ w : ℝ, 1 ≤ w →
    (∀ x, |(passiveN d'.C w x x).re / (d'.m * d'.mass x) - (passiveN d.C w x x).re /
      (d.m * d.mass x)| ≤ ξ * ((passiveN d.C w x x).re / (d.m * d.mass x) + w ^ (-(0.015 : ℝ)))) ∧
    (∀ t, MixLe d.mass (passiveN d.C w) t →
      MixLe d'.mass (passiveN d'.C w) ((1 + ξ) * t + ξ * A ^ 2 * w ^ (-(0.02 : ℝ)))) ∧
    MixLe d.mass (passiveN d'.C w - passiveN d.C w) (ξ * A ^ 2)

/-- The column `Y_x = Ce_x/√(Kc_x)` of §14 as a counting vector. -/
def colY (d : RespData l) (x : Site l) : Site l → ℂ :=
  fun z => d.C z x / ((Real.sqrt (d.m * d.mass x) : ℝ) : ℂ)

/-- The weight `w_I = [exp(q r_{·I}^b)]` of (15.5) [co:weighted], `r = ρ/R`. -/
def setWeight (d : RespData l) (q bS R : ℝ) (I : Finset (Site l)) :
    Matrix (Site l) (Site l) ℂ :=
  diagonal fun x => ((Real.exp (q * (rhoSet d x I / R) ^ bS) : ℝ) : ℂ)

/-- (15.5) [co:weighted] for the coefficient `q`, exponent `b`, length factor `R`, with the
weights `c` in the counting-vector norms: `‖Wω(C⁺_ω − C_ω)W⁻¹‖ + sup_x‖w_x(Y⁺_x − Y_x)‖₂ ≤ ξ`,
`sup_x‖w_x(Y⁺_x − Y_x)‖_{4,c} ≤ ξA`, `‖C⁺ − C‖_{mix,c} + sup_I‖w_I(C⁺ − C)1_I‖_{mix,c} ≤ ξA²`
over nonempty `I`. Each sum of two norms is written with two bounds `t₁ + t₂`. -/
def JumpWeighted (c : Site l → ℝ) (d d' : RespData l) (ξ A q bS R : ℝ) : Prop :=
  (∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ ξ ∧
    (∀ w : ℝ, 1 ≤ w → ∀ F : Site l → ℝ, LipOne F → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      OpNormLe (expWeight d q bS R σ F * ((w : ℂ) • (passiveC d'.C w - passiveC d.C w)) *
        expWeight d q bS R (-σ) F) t₁) ∧
    ∀ x, wNorm 2 c (setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) ≤ t₂) ∧
  (∀ x, wNorm 4 c (setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) ≤ ξ * A) ∧
  ∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ ξ * A ^ 2 ∧ MixLe c (d'.C - d.C) t₁ ∧
    ∀ I : Finset (Site l), I.Nonempty →
      MixLe c (setWeight d q bS R I * (d'.C - d.C) * restr I) t₂

/-- The pencil of (15.10) [co:wood] depends on `(J, Φ)` only through `J Φ Jᵀ`. -/
private theorem jump_pencil_eq (L J Φ M : Matrix (Site l) (Site l) ℝ) (hM : M = J * Φ * Jᵀ)
    (v : Site l → ℂ) : CommonJump.pencil L J Φ v = CommonJump.pencil L 1 M v := by
  subst hM
  simp [CommonJump.pencil]

/-- The diagonal map of §15.2 depends on `(J, Φ)` only through `J Φ Jᵀ`. -/
private theorem jump_fieldMap_eq (L J Φ M : Matrix (Site l) (Site l) ℝ) (hM : M = J * Φ * Jᵀ)
    (w : Site l → ℝ) (v : Site l → ℂ) : fieldMap L J Φ w v = fieldMap L 1 M w v := by
  unfold CommonJump.fieldMap
  rw [jump_pencil_eq L J Φ M hM v]

/-- The continued state is the fixed point of `continuation`: under its hypotheses for
`R⁻¹ℰR⁻¹ = JΦJᵀ` and the root identity `C⁻¹ = L − i`, the fixed point is unique in the `t`-ball,
`jumpState` has field `ν + yu` and `C⁺ = rL₁(u)r` with `r = [√(1 + Im u)]`, and
`L₁(u) − C = 𝔥^{1/2}F𝔥^{1/2}` with `‖F‖ ≤ 4ρ(δ + t)` (line 1 of (15.3) [co:active]). -/
theorem jumpState_spec (C₇ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d : RespData l) (ℰ J Φ : Matrix (Site l) (Site l) ℝ) (ρ δ t KQ : ℝ),
      0 < d.β → (∀ x, 0 < d.y x) → IsUnit d.C.det →
      d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) →
      (realL d).IsSymm → Φ.IsSymm → jumpPhi d ℰ = J * Φ * Jᵀ →
      1 ≤ ρ → 0 ≤ δ → 0 ≤ t → 1 ≤ KQ →
      (∀ u : Site l → ℝ, ∑ x, (Jᵀ *ᵥ u) x ^ 2 ≤ ρ * (u ⬝ᵥ (dpow (-0.98) (realL d) *ᵥ u))) →
      (∀ u : Site l → ℝ, ∑ x, (Φ *ᵥ u) x ^ 2 ≤ δ ^ 2 * ∑ x, u x ^ 2) →
      (∀ x, dpow 1.02 (realL d) x x ≤ C₇ * jumpW d x) →
      (∀ (f : Site l → ℂ) (B : ℝ), (∀ x, ‖((1 - transfer (realL d) (jumpW d)) *ᵥ f) x‖ ≤ B) →
        ∀ x, ‖f x‖ ≤ KQ * B) →
      C₀ * KQ * ρ * (δ + t) ≤ 1 → C₀ * KQ * ρ * δ ≤ t →
      JumpOk d ℰ t ∧
      ∃ u : Site l → ℂ, (∀ x, ‖u x‖ ≤ t) ∧ (∀ x, 0 < 1 + (u x).im) ∧
        fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) u = u ∧
        (jumpState d ℰ t).ν = (fun x => d.ν x + (d.y x : ℂ) * u x) ∧
        (jumpState d ℰ t).C =
          diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) *
            (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
            diagonal (fun x => ((Real.sqrt (1 + (u x).im) : ℝ) : ℂ)) ∧
        ∃ F : Matrix (Site l) (Site l) ℂ,
          (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ - d.C =
            (dpow 0.51 (realL d)).map Complex.ofReal * F *
              (dpow 0.51 (realL d)).map Complex.ofReal ∧
          ∀ f : Site l → ℂ, ∑ x, ‖(F *ᵥ f) x‖ ^ 2 ≤ (4 * ρ * (δ + t)) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  classical
  obtain ⟨C₀, hC₀, hcont⟩ := CommonJump.continuation C₇
  refine ⟨C₀, hC₀, ?_⟩
  intro d ℰ J Φ ρ δ t KQ hβ hy hdet hroot hL hΦs hΦJ hρ hδ ht hKQ hJ hΦ h𝔥 hQ hc1 hc2
  have hw : ∀ x, 0 < jumpW d x := fun x => by
    have := hy x
    simp only [jumpW]
    positivity
  obtain ⟨u, hu, hpos, hfix, huniq, -, F, hF, hFn⟩ :=
    hcont (realL d) J Φ (jumpW d) ρ δ t KQ hL hΦs hw hρ hδ ht hKQ hJ hΦ h𝔥 hQ hc1 hc2
  have hres : CommonJump.resolvent (realL d) = d.C := by
    rw [CommonJump.resolvent, ← hroot]
    exact Matrix.nonsing_inv_nonsing_inv _ hdet
  have hFM : ∀ v, fieldMap (realL d) J Φ (jumpW d) v =
      fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) v := fun v =>
    jump_fieldMap_eq _ J Φ _ hΦJ _ v
  have hfix' : fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) u = u := by
    rw [← hFM]
    exact hfix
  have hok : JumpOk d ℰ t :=
    ⟨u, ⟨hu, hfix'⟩, fun v hv => huniq v hv.1 (by rw [hFM]; exact hv.2)⟩
  have hch : hok.exists.choose = u := hok.unique hok.exists.choose_spec ⟨hu, hfix'⟩
  have hjs : jumpState d ℰ t =
      ⟨d.m, d.β, (diagonal (jumpRinv d)).map Complex.ofReal *
        (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
        (diagonal (jumpRinv d)).map Complex.ofReal,
        fun x => d.ν x + (d.y x : ℂ) * u x⟩ := by
    rw [jumpState, dite_eq_left_of_eq_true (eq_true hok)]
    simp only [hch]
  refine ⟨hok, u, hu, hpos, hfix', by rw [hjs], ?_, F, ?_, hFn⟩
  · rw [hjs]
    have hy' : ∀ (G' : Matrix (Site l) (Site l) ℂ) (a : Site l),
        ({ m := d.m, β := d.β, G := G', ν := fun x => d.ν x + (d.y x : ℂ) * u x } :
          RespData l).y a = d.y a * (1 + (u a).im) := fun G' a => by
      change (d.ν a + (d.y a : ℂ) * u a).im = _
      simp [RespData.y]
      ring
    rw [Matrix.diagonal_map (by simp)]
    ext a b
    simp only [RespData.C, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hy', hy']
    have hβs := Real.sqrt_pos.2 hβ
    have ha := Real.sqrt_pos.2 (hy a)
    have hb := Real.sqrt_pos.2 (hy b)
    have hβ' : ((d.β : ℝ) : ℂ) = ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    simp only [jumpRinv, Real.sqrt_mul hβ.le, Real.sqrt_mul (hy a).le, Real.sqrt_mul (hy b).le, hβ']
    have h1 : ((Real.sqrt d.β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβs.ne'
    have h2 : ((Real.sqrt (d.y a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    have h3 : ((Real.sqrt (d.y b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
    push_cast
    field_simp
  · rw [← jump_pencil_eq _ J Φ _ hΦJ, ← hres]
    exact hF

/-- Limit check of Proposition 9 [co:jump] at `ℰ = 0`: at the positive solution (`β > 0`,
`C⁻¹ = L − i`) the zero field is the fixed point in the ball, and the continued state is the state
itself. -/
theorem jumpState_zero (d : RespData l) (t : ℝ) (hβ : 0 < d.β)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (ht : 0 ≤ t) (h : JumpOk d 0 t) : jumpState d 0 t = d := by
  classical
  have hPhi : jumpPhi d 0 = 0 := by simp [jumpPhi]
  have hpen : CommonJump.pencil (realL d) 1 (jumpPhi d 0) 0 = d.C⁻¹ := by
    rw [hroot, hPhi]
    simp [CommonJump.pencil]
  have hfix : fieldMap (realL d) 1 (jumpPhi d 0) (jumpW d) 0 = 0 := by
    funext x
    rw [fieldMap, hpen, CommonJump.resolvent, hroot]
    simp
  have hch : h.exists.choose = 0 :=
    h.unique h.exists.choose_spec ⟨fun x => by simpa using ht, hfix⟩
  have hdet : IsUnit d.C.det := by
    by_contra hn
    rw [Matrix.nonsing_inv_apply_not_isUnit d.C hn] at hroot
    obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
    have := congrArg (fun M => (M x x).im) hroot
    simp at this
  have hy : ∀ x, 0 < d.y x := by
    intro x
    by_contra hn
    push Not at hn
    apply hdet.ne_zero
    apply Matrix.det_eq_zero_of_row_eq_zero x
    intro z
    simp [RespData.C, Real.sqrt_eq_zero'.2 hn]
  have hG : (diagonal (jumpRinv d)).map Complex.ofReal *
      (CommonJump.pencil (realL d) 1 (jumpPhi d 0) 0)⁻¹ *
      (diagonal (jumpRinv d)).map Complex.ofReal = d.G := by
    rw [hpen, Matrix.nonsing_inv_nonsing_inv _ hdet, Matrix.diagonal_map (by simp)]
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hβs := Real.sqrt_pos.2 hβ
    have ha := Real.sqrt_pos.2 (hy a)
    have hb := Real.sqrt_pos.2 (hy b)
    have hβ' : ((d.β : ℝ) : ℂ) = ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    simp only [RespData.C, Matrix.of_apply, jumpRinv, Real.sqrt_mul hβ.le, hβ']
    have h1 : ((Real.sqrt d.β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβs.ne'
    have h2 : ((Real.sqrt (d.y a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    have h3 : ((Real.sqrt (d.y b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
    push_cast
    field_simp
  rw [jumpState, dite_eq_left_of_eq_true (eq_true h)]
  simp only [hch, hG, Pi.zero_apply, mul_zero, add_zero]

end Anderson2D.Stage
