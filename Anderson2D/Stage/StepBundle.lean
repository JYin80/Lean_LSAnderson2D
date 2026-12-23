module

public import Anderson2D.Stage.StartClean
public import Anderson2D.Stage.Caps
public import Anderson2D.Return.JumpDefsSigned
public import Anderson2D.Warm.Wide

/-!
# The shared definitions of the step units of Proposition 8 [wa:prop]

The constant tiers, the frame, the lines of §§14.2–14.9, the stopped provisional bundle, the join
outputs, and the start event `startEvent'` of the step units.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

section Bundle

/-- The constants fixed at step 2 of the chain of Proposition 8 [wa:prop] (§13 and §14.2): the
start constants `C_a`, `B_c`, the cap constant `B_*`, the constant `C_P` of `≲` in
(14.2) [wa:ordinary] and the passive diagonal constant `C_pass` of §14.2. -/
structure Tier2 where
  /-- The start constant `C_a` of (13.3). -/
  Ca : ℝ
  /-- The start constant `B_c` of (13.3). -/
  Bc : ℝ
  /-- The cap constant `B_*` of (14.1) [wa:caps]. -/
  Bs : ℝ
  /-- The constant `C_P` of `≲` in (14.2) [wa:ordinary]. -/
  CP : ℝ
  /-- The passive diagonal constant `C_pass` of §14.2. -/
  Cpass : ℝ

/-- Positivity of the step-2 constants, `C_pass ≤ C_P`. -/
def Tier2.OK (t : Tier2) : Prop := 0 < t.Ca ∧ 0 < t.Bc ∧ 0 < t.Bs ∧ 0 < t.Cpass ∧ t.Cpass ≤ t.CP

/-- The constants fixed at step 4, after `A_b` and before `M_o, B₀, D_*` (§§14.4, 14.8, 14.9):
the order constants `C_{m'}`, `C'_{v'}`, the displacement pair `n₀, K₀` of §14.4, the
fourth-moment parameters `δ_l` of §14.8 and, per order `v'`, the pair parameters `k, δ₁, B'₀` of
§14.9. -/
structure Tier4 where
  /-- The order constants `C_{m'}` of the bound `J_{m'} ≤ C_{m'}`. -/
  Cm : ℕ → ℝ
  /-- The order constants `C'_{v'}` of the second line of (14.4) [wa:terminal]. -/
  Cv : ℕ → ℝ
  /-- The displacement order `n₀` of §14.4. -/
  n₀ : ℕ
  /-- The displacement constant `K₀` of §14.4. -/
  K₀ : ℝ
  /-- The fourth-moment parameters `δ_l` of §14.8. -/
  δl : ℕ → ℝ
  /-- The pair exponents `k` of §14.9, per order `v'`. -/
  kP : ℕ → ℕ
  /-- The pair scales `δ₁` of §14.9, per order `v'`. -/
  δ₁ : ℕ → ℝ
  /-- The pair constants `B'₀` of §14.9, per order `v'`. -/
  B0' : ℕ → ℝ

/-- Positivity of the step-4 constants; `k ≥ 200` and `k > v' + 3` (§14.9). -/
def Tier4.OK (t : Tier4) : Prop :=
  1 ≤ t.n₀ ∧ 0 < t.K₀ ∧ (∀ l, 0 < t.δl l ∧ t.δl l ≤ 1) ∧
    (∀ v, 200 ≤ t.kP v ∧ v + 3 < t.kP v ∧ 0 < t.δ₁ v ∧ 1 ≤ t.B0' v)

/-- The constants fixed at step 6, after `B₀, D_*, A_b` (§§14.5–14.7, 14.9): the spatial rate
`a_*`, the incoming rate `a_end`, the exponent `b`, the stage length `L₀^*`, the row parameters
`τ, δ`, the ramp start `ζ₋`, the active and passive rates `a_ac, a_p`, the conjugation caps
`L₁, L₂`, and the parameters `k, δ₁, B'₀` of the exponential pair weight of §14.9. -/
structure Tier6 where
  /-- The spatial rate `a_*` of (14.3) [wa:spatial]. -/
  aS : ℝ
  /-- The incoming rate `a_end` of §14.7. -/
  aEnd : ℝ
  /-- The exponent `b` of §14.5. -/
  bS : ℝ
  /-- The least stage length `L₀^*`. -/
  L₀s : ℝ
  /-- The row exponent `τ` of §14.5. -/
  τ : ℝ
  /-- The row scale `δ` of §14.5. -/
  δR : ℝ
  /-- The ramp start `ζ₋` of §14.5. -/
  ζm : ℝ
  /-- The active rate `a_ac` of §14.6. -/
  aac : ℝ
  /-- The passive rate `a_p` of §14.6. -/
  ap : ℝ
  /-- The active conjugation cap `L₁` of §14.6. -/
  L₁ : ℝ
  /-- The passive conjugation cap `L₂` of §14.6. -/
  L₂ : ℝ
  /-- The exponent `k` of the exponential pair weight of §14.9. -/
  kE : ℕ
  /-- The scale `δ₁` of the exponential pair weight of §14.9. -/
  δE : ℝ
  /-- The constant `B'₀` of the exponential pair weight of §14.9. -/
  BE : ℝ

/-- The order relations of the step-6 constants (§§14.5, 14.7, 14.9). -/
def Tier6.OK (t : Tier6) : Prop :=
  0 < t.aS ∧ t.aS < t.aEnd ∧ 0 < t.bS ∧ t.bS < 1 ∧ 0 < t.L₀s ∧ 0 < t.τ ∧ 0 < t.δR ∧
    0 < t.ζm ∧ t.ζm ≤ 1 ∧ 0 < t.aac ∧ 0 < t.ap ∧ 0 < t.L₁ ∧ 0 < t.L₂ ∧
    16 * Real.log (1 / t.ζm) ≤ t.L₀s ∧ 2000 * Real.log 16 ≤ t.L₀s ∧ 200 ≤ t.kE ∧ 0 < t.δE ∧
    1 ≤ t.BE

/-- The constants fixed at step 8, after `L₀` (Proposition 8 [wa:prop], (13.3)): the start
constant `C_s`, the start order `j_max`, the constant `C` of `≲_*` and the rate `ϑ` of `Δ`. -/
structure Tier8 where
  /-- The start constant `C_s` of (13.3). -/
  Cs : ℝ
  /-- The start order `j_max`. -/
  jmax : ℕ
  /-- The constant `C` of `≲_*`. -/
  C : ℝ
  /-- The rate `ϑ` of `Δ = CY^{−.15} + 𝔟^{−ϑ}`. -/
  ϑ : ℝ

/-- The step-8 relation (Proposition 8 [wa:prop], (13.3)): `C_s > 0`, `j_max ≥ j_*`, `C ≥ C₀` and
`0 < ϑ ≤ ϑ₀`, against the unit's `j_*` (step 6) and `C₀, ϑ₀` (fixed after `L₀, C_s, j_max`). -/
def Tier8.OK (t : Tier8) (jstar : ℕ) (C₀ ϑ₀ : ℝ) : Prop :=
  0 < t.Cs ∧ jstar ≤ t.jmax ∧ C₀ ≤ t.C ∧ 0 < t.ϑ ∧ t.ϑ ≤ ϑ₀

/-- The deterministic frame of one realization: `𝔪, 𝔟, Y = Im m`, the side `l`, the failure
exponent `D_*`, the first stage starts after `30Λ` and `31Λ`, the allowances `A, B`, the energy
`E` and the free root `m`. -/
structure Ctx where
  /-- The scale `𝔪`. -/
  𝔪 : ℝ
  /-- The scale `𝔟`. -/
  𝔟 : ℝ
  /-- `Y = Im m`. -/
  Y : ℝ
  /-- The side `l` of the torus. -/
  side : ℝ
  /-- The failure exponent `D_*`. -/
  DS : ℝ
  /-- The first stage start at or after `30Λ`. -/
  j30 : ℝ
  /-- The first stage start at or after `31Λ`. -/
  j31 : ℝ
  /-- The allowance `A`. -/
  A : ℝ → ℝ
  /-- The allowance `B`. -/
  B : ℝ → ℝ
  /-- The energy `E`. -/
  E : ℝ
  /-- The free root `m`. -/
  mf : ℂ

/-- `Λ = log 𝔪`. -/
def Ctx.Λ (c : Ctx) : ℝ := Real.log c.𝔪

/-- `K = 𝔪/Y`. -/
def Ctx.K (c : Ctx) : ℝ := c.𝔪 / c.Y

/-- `s₀ = d log 𝔟`. -/
def Ctx.s₀ (c : Ctx) : ℝ := dExp * Real.log c.𝔟

/-- `Δ = CY^{−.15} + 𝔟^{−ϑ}`, the explicit `o(1)` of (14.2) [wa:ordinary]. -/
def Ctx.Δ (c : Ctx) (t8 : Tier8) : ℝ := t8.C * c.Y ^ (-(0.15 : ℝ)) + c.𝔟 ^ (-t8.ϑ)

/-- The first stage start at or after `x` (the deterministic `j₀` of §14.5 and the `j` of
§14.9). -/
def firstStart {n : ℕ} (g : GridNodes n) (k : ℕ → ℕ) (N : ℕ) (x : ℝ) : ℝ :=
  sInf ((fun j => gridTime g (k j)) '' {j | j ≤ N ∧ x ≤ gridTime g (k j)})

/-- The ramp `ζ(s)` of §14.5 on a stage starting at `s₁`: from `ζ₋` at logarithmic rate `1/16`
until it reaches one. -/
def zetaRamp (ζm s₁ s : ℝ) : ℝ := min 1 (ζm * Real.exp ((s - s₁) / 16))

/-- The dyadic shifts `v` of §§14.2–14.3 between `v_lo` and `v_hi`. -/
def dyadGrid (vlo vhi : ℝ) : Set ℝ := {v | ∃ e : ℤ, v = (2 : ℝ) ^ e ∧ vlo ≤ v ∧ v ≤ vhi}

/-- §14.2: `p_{ω,x} ≤ C_pass` at every width `ω ≥ 1`. -/
def PassiveDiagLine (d : RespData l) (Cp : ℝ) : Prop :=
  ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ Cp

/-- The two mixed bounds of (14.2) [wa:ordinary]: `‖C‖_mix ≤ A²` and
`‖N_ω‖_mix ≤ C_P𝔟^aA²` at every width. -/
def MixedLines (d : RespData l) (𝔟 A CP : ℝ) : Prop :=
  MixLe d.mass d.C (A ^ 2) ∧ ∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (CP * 𝔟 ^ aExp * A ^ 2)

/-- §14.3, (14.8) [wa:fixed]: with the stage start `d₀` frozen, the
ratio `θ` of `‖F_s^0‖_{mix,c⁰}` to `U = A(i)²` and of `‖Im F_s^v‖_{mix,c⁰}` to `𝔟^aU` on the
dyadic shifts. -/
def FixedRatioLine (d₀ d : RespData l) (𝔟 U θ vlo vhi : ℝ) : Prop :=
  MixLe d₀.mass (fixedShift d₀ d 0) (θ * U) ∧
    ∀ v ∈ dyadGrid vlo vhi, MixLe d₀.mass (Warm.imPart (fixedShift d₀ d v)) (θ * 𝔟 ^ aExp * U)

/-- §14.4, (14.10) [wa:displacement]: `X_j = V_j/(j²K₀) ≤ θ` for `1 ≤ j ≤ n₀`, with
`V_j(x) = Σ_z (𝒫^j)_{xz} r_{xz}^{400}`. -/
def DisplLine (d : RespData l) (R K₀ : ℝ) (n₀ : ℕ) (θ : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ n₀ → ∀ x,
    ∑ z, (pKer d ^ j) x z * rDist d R x z ^ (400 : ℕ) ≤ θ * (j : ℝ) ^ 2 * K₀

/-- `h(r) = exp((δζr)^b)` of §14.5. -/
def rowH (δ ζ b r : ℝ) : ℝ := Real.exp ((δ * ζ * r) ^ b)

/-- `w(r) = (δζr)^{400}h(r)^τ` of §14.5. -/
def rowWt (δ ζ b τ r : ℝ) : ℝ := (δ * ζ * r) ^ (400 : ℕ) * rowH δ ζ b r ^ τ

/-- `B₄(s) = 1 + 𝔪^{.01}e^{−(s−j₀)}` of (14.12) [wa:decline], in base `𝔪`. -/
def rowB4 (𝔪 j₀ s : ℝ) : ℝ := 1 + 𝔪 ^ (0.01 : ℝ) * Real.exp (-(s - j₀))

/-- §14.5, (14.11) [wa:high] and (14.12) [wa:decline]: `Z_h ≤ 𝔪^{D_*+4}`, the
normalized row test `sup_x Σ_z w(r_xz)²𝒫_xz ≤ θ`, and from the first stage start `j₀ ≥ 30Λ` the
normalized fourth test `sup_x ∫w(r_xz)⁴D_xz² dc_z ≤ θB₄`. -/
def RowLine (d : RespData l) (𝔪 side DS R δ ζ b τ j₀ s θ : ℝ) : Prop :=
  (∑ x, ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖d.C x z‖ ^ 2) / (side ^ 2 * d.β) ≤
      𝔪 ^ (DS + 4) ∧
    (∀ x, ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ θ) ∧
    (j₀ ≤ s → ∀ x, ∑ z, d.mass z * rowWt δ ζ b τ (rDist d R x z) ^ 4 * d.D x z ^ 2 ≤
      θ * rowB4 𝔪 j₀ s)

/-- The conjugation `W = exp(±a'ζ^b(F/(ℓ_sR))^b)` of §14.6. -/
def conjW (d : RespData l) (a ζ b R σ : ℝ) (F : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  expWeight d (a * ζ ^ b) b R σ F

/-- §14.6, the Hilbert cap `L₁` and (14.15) [wa:active]: for every rate
`0 ≤ a' ≤ a_ac` and `T = WCW⁻¹`, `‖T‖ ≤ L₁`, `‖Te_x‖ ≤ C_col√(Kc_x)` and
`‖T‖_{2→4,c} + sup_x‖Te_x‖_{4,c}/√(Kc_x) ≤ K^{1/4}𝔟^{−d/50000}`. -/
def ActiveConjLine (d : RespData l) (Fam : Set (Site l → ℝ)) (𝔟 a ζ b R Ccol L₁ : ℝ) : Prop :=
  ∀ a' : ℝ, 0 ≤ a' → a' ≤ a → ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    let T := conjW d a' ζ b R σ F * d.C * conjW d a' ζ b R (-σ) F
    OpNormLe T L₁ ∧ (∀ x, Real.sqrt (∑ z, ‖T z x‖ ^ 2) ≤ Ccol * Real.sqrt (d.m * d.mass x)) ∧
    ∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) ∧
      (∀ v : Site l → ℂ, wNorm 4 d.mass (T *ᵥ v) ≤ t₁ * Real.sqrt (∑ x, ‖v x‖ ^ 2)) ∧
      ∀ x, wNorm 4 d.mass (fun z => T z x) ≤ t₂ * Real.sqrt (d.m * d.mass x)

/-- The passive rate of §14.6 at width `ω`: `a_p` if `ω ≤ 𝔪^θ`, else `a_p/10`,
with `θ = 10^{−16}`. -/
def passRate (𝔪 ap w : ℝ) : ℝ := if w ≤ 𝔪 ^ (1e-16 : ℝ) then ap else ap / 10

/-- §14.6, the passive cap `L₂` on `‖WωC_ωW⁻¹‖` and (14.17) [wa:pass4] at the passive rate,
with `χ = d/10⁸`, at every width `ω ≥ 1` and every rate up to `passRate`. -/
def PassConjLine (d : RespData l) (Fam : Set (Site l → ℝ)) (𝔪 𝔟 a ζ b R Cp4 L₂ : ℝ) : Prop :=
  ∀ w : ℝ, 1 ≤ w → ∀ a' : ℝ, 0 ≤ a' → a' ≤ passRate 𝔪 a w → ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    let T := conjW d a' ζ b R σ F * passiveC d.C w * conjW d a' ζ b R (-σ) F
    OpNormLe ((w : ℂ) • T) L₂ ∧
    (∀ v : Site l → ℂ, wNorm 4 d.mass (T *ᵥ v) ≤
      Cp4 * d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 10 ^ 8)) / Real.sqrt w *
        Real.sqrt (∑ x, ‖v x‖ ^ 2)) ∧
    ∀ x, wNorm 4 d.mass (fun z => T z x) ≤
      Cp4 * d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 10 ^ 8)) * Real.sqrt (w * d.m * d.mass x)

/-- §14.8: `X_x = B₄⁻¹∫(δ_lρ_xz)^{4l}D_xz² dc_z ≤ θ` for `100 ≤ l ≤ l_max`. -/
def FourthLine (d : RespData l) (δl : ℕ → ℝ) (lmax : ℕ) (B4 θ : ℝ) : Prop :=
  ∀ l' : ℕ, 100 ≤ l' → l' ≤ lmax → ∀ x,
    ∑ z, d.mass z * (δl l' * d.rho x z) ^ (4 * l') * d.D x z ^ 2 ≤ θ * B4

/-- The scaled distance `ρ_{IJ}` between two sets. -/
def rhoPair (d : RespData l) (I J : Finset (Site l)) : ℝ :=
  sInf ((fun z => rhoSet d z I) '' (J : Set (Site l)))

/-- `A₀(s) = max(1, 16e^{−.0005(s−i)})(B'₀ + K^{.17}e^{−.009(s−j)})` of §14.9. -/
def pairCap (B0' K i j s : ℝ) : ℝ :=
  max 1 (16 * Real.exp (-(0.0005 * (s - i)))) *
    (B0' + K ^ (0.17 : ℝ) * Real.exp (-(0.009 * (s - j))))

/-- (14.18) [wa:pair] for the weight `w₁`: `‖C‖_mix ≤ A₀²` and
`w₁(ρ_IJ)‖1_JC1_I‖_mix ≤ A₀^{2.2}` for all rectangles `I, J` of sides at most `ℓ_s`. -/
def PairLine (d : RespData l) (w₁ : ℝ → ℝ) (A0 : ℝ) : Prop :=
  MixLe d.mass d.C (A0 ^ 2) ∧
    ∀ (x₀ y₀ : Site l) (a b a' b' : ℕ), (a : ℝ) ≤ 1 / Real.sqrt d.h → (b : ℝ) ≤ 1 / Real.sqrt d.h →
      (a' : ℝ) ≤ 1 / Real.sqrt d.h → (b' : ℝ) ≤ 1 / Real.sqrt d.h →
      MixLe d.mass (((w₁ (rhoPair d (rect x₀ a b) (rect y₀ a' b')) : ℝ) : ℂ) •
        (restr (rect y₀ a' b') * d.C * restr (rect x₀ a b))) (A0 ^ (2.2 : ℝ))

/-- The exponential pair weight `(δ₁ζr)^k e^{(δ₁ζr)^b}` of §14.9. -/
def pairWeightE (δ₁ ζ b : ℝ) (k : ℕ) (r : ℝ) : ℝ := (δ₁ * ζ * r) ^ k * Real.exp ((δ₁ * ζ * r) ^ b)

/-- The polynomial pair weight `(δ₁r)^k` of §14.9. -/
def pairWeightP (δ₁ : ℝ) (k : ℕ) (r : ℝ) : ℝ := (δ₁ * r) ^ k

/-- The lowest dyadic shift `β_{s_w}/2` of §14.2. -/
def Ctx.vlo (c : Ctx) : ℝ := c.Y ^ 2 * remVar (1 / c.𝔪) (60 * c.Λ) / 2

/-- The highest dyadic shift `𝔪^{200}` of §14.2 (beyond twice the polynomial bound of the
conjugated `C⁻¹` of §14.6). -/
def Ctx.vhi (c : Ctx) : ℝ := c.𝔪 ^ (200 : ℝ)

/-- The largest fourth-moment order `l` of §14.8: `m' ≤ 2l` for `m' ≤ M_o` and order `40k`
for the pair tests of §14.9. -/
def fourthMax (t4 : Tier4) (Mo : ℕ) : ℕ := 100 + Mo + 10 * (Finset.range (Mo + 1)).sup t4.kP

/-- The type of a unit line: at the frozen stage start `(d_F, s_F)`, the state `(d, s)`. -/
abbrev LineFn : Type :=
  ∀ (l : ℕ) [NeZero l], Tier2 → Tier4 → Tier6 → Tier8 → Ctx → Set (Site l → ℝ) → ℕ →
    RespData l → ℝ → RespData l → ℝ → Prop

/-- The stopped provisional bundle of §§14.2–14.9 (Proposition 8 [wa:prop]): (14.2)
[wa:ordinary], the first line of (14.3) [wa:spatial], from `31Λ` the second line and
`J_{m'} ≤ C_{m'}` for `m' ≤ M_o`, and the provisional bounds of every step unit at the frozen
stage start `(d_F, s_F)`. -/
def ProvBundle (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (c : Ctx)
    (Fam : Set (Site l → ℝ)) (Mo : ℕ) (d₀ : RespData l) (c₀ : ℝ) (m : ℂ)
    (dF : RespData l) (sF : ℝ) (d : RespData l) (s : ℝ) : Prop :=
  let R := capLen c.𝔟 c.s₀ s
  let ζ := zetaRamp t6.ζm sF s
  Ordinary d d₀ c₀ s m c.𝔟 c.Λ (c.A s) (c.B s) t2.CP t8.C (c.Δ t8) ∧
    SpatialFirst d Fam t6.aS t6.bS R t8.C ∧
    (31 * c.Λ ≤ s → SpatialLate d t6.aS t6.bS R t8.C ∧ ∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ t4.Cm m') ∧
    PassiveDiagLine d t2.Cpass ∧
    FixedRatioLine dF d c.𝔟 (c.A sF ^ 2) 1 c.vlo c.vhi ∧
    DisplLine d R t4.K₀ t4.n₀ 1 ∧
    RowLine d c.𝔪 c.side c.DS R t6.δR ζ t6.bS t6.τ c.j30 s 1 ∧
    ActiveConjLine d Fam c.𝔟 t6.aac ζ t6.bS R t8.C t6.L₁ ∧
    PassConjLine d Fam c.𝔪 c.𝔟 t6.ap ζ t6.bS R t8.C t6.L₂ ∧
    (c.j30 ≤ s → FourthLine d t4.δl (fourthMax t4 Mo) (rowB4 c.𝔪 c.j30 s) 1) ∧
    (c.j31 ≤ s → PairLine d (pairWeightE t6.δE ζ t6.bS t6.kE) (pairCap t6.BE c.K sF c.j31 s) ∧
      ∀ v : ℕ, v ≤ Mo →
        PairLine d (pairWeightP (t4.δ₁ v) (t4.kP v)) (pairCap (t4.B0' v) c.K sF c.j31 s))

/-- The join outputs of Proposition 9 [co:jump] used by the step units: the unique fixed point,
the signed (15.3) [co:active], (15.4) [co:passive] and the signed (15.5) [co:weighted] in both
masses for `0 ≤ q ≤ a_endκ_w/(1600A_b)`. -/
def JoinOK (𝔟 Ab aEnd bS : ℝ) (A : ℝ → ℝ) (s₀ : ℝ) (dpre d : RespData l)
    (ℰ : Matrix (Site l) (Site l) ℝ) (s : ℝ) : Prop :=
  JumpOk dpre ℰ (tStar 𝔟) ∧ JumpActive' dpre d (𝔟 ^ (-bjExp)) ∧
    JumpPassive dpre d (𝔟 ^ (-bjExp)) (A s) ∧
    ∀ q : ℝ, 0 ≤ q → q ≤ aEnd * kwExp / (1600 * Ab) →
      JumpWeighted' dpre.mass dpre d (𝔟 ^ (-bjExp)) (A s) q bS (capLen 𝔟 s₀ s) ∧
      JumpWeighted' d.mass dpre d (𝔟 ^ (-bjExp)) (A s) q bS (capLen 𝔟 s₀ s)

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The pathwise piece of a step unit (deterministic): on the start event `Start`, the unit's
tests of the stages so far and the joins, if the provisional bundle `Prov` held at every earlier
node and join (the stop of Proposition 8 [wa:prop]), then the unit's line `LineN` holds at the
node and `LineJ` at the incoming state of every join `1 ≤ j' ≤ j + 1`. The frozen stage start of
node `i` is the state at `k_{lastJoin i}`. -/
def StepPathE (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (N : ℕ)
    (Start : Set (GridSpace (Site l) n Ωs)) (T : ℕ → Set (GridSpace (Site l) n Ωs))
    (Jn : RespData l → RespData l → Matrix (Site l) (Site l) ℝ → ℝ → Prop)
    (Prov LineN LineJ : RespData l → ℝ → RespData l → ℝ → Prop) : Prop :=
  let D : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω i => stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i
  let Pre : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω j => stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j
  let t : ℕ → ℝ := fun i => gridTime g i
  let fz : ℕ → ℕ := fun i => k (lastJoin k i)
  ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), j < N → ω ∈ Start → (∀ j' ≤ j, ω ∈ T j') →
    (∀ j' ≤ j + 1, Jn (Pre ω j') (D ω (k j')) (ℰ j' ω) (t (k j'))) →
    (∀ i, k 0 ≤ i → i ≤ k (j + 1) →
      (∀ i', k 0 ≤ i' → i' < i → Prov (D ω (fz i')) (t (fz i')) (D ω i') (t i')) →
      (∀ j', k j' ≤ i → Prov (D ω (fz (k j' - 1))) (t (fz (k j' - 1))) (Pre ω j') (t (k j'))) →
      LineN (D ω (fz i)) (t (fz i)) (D ω i) (t i)) ∧
    ∀ j', 1 ≤ j' → j' ≤ j + 1 →
      (∀ i', k 0 ≤ i' → i' < k j' → Prov (D ω (fz i')) (t (fz i')) (D ω i') (t i')) →
      (∀ j'' < j', Prov (D ω (fz (k j'' - 1))) (t (fz (k j'' - 1))) (Pre ω j'') (t (k j''))) →
      LineJ (D ω (fz (k j' - 1))) (t (fz (k j' - 1))) (Pre ω j') (t (k j'))

/-- The test piece of a step unit: the tests are causal in `ℰ`, measurable for the past at the
end of their stage and fail with probability at most `𝔪^{−D_*}/64` given any past event, for every
`ℰ` with `Hyp ℰ`. -/
def StepTestsE (𝔪 DS : ℝ) (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : ℕ → ℕ) (N : ℕ)
    (Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop)
    (T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs)) : Prop :=
  TestCausalE T ∧ ∀ ℰ, Hyp ℰ →
    (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (T ℰ j)) ∧
    (∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j)) (T ℰ j)ᶜ (𝔪 ^ (-DS) / 64))

end Bundle

/-- The frame of a realization (Proposition 8 [wa:prop]): `𝔟` against `𝔪`, the
even side `𝔪^{32} ≤ l ≤ 𝔪^{B₀+1}`, `E`, the free root, the mesh and the stage division. -/
def StageFrame (aE cg Cg Ab B₀ L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) {n : ℕ}
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ) : Prop :=
  0 < 𝔟 ∧ 𝔟 ≤ 2 * 𝔪 ∧ 𝔪 ≤ 𝔟 ^ Ab ∧ Even l ∧ 𝔪 ^ 32 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) ∧
    |E| ≤ 𝔪 ^ (-aE) ∧ FreeRoot l E (1 / 𝔪) m ∧ FreeGapRange l 𝔪 E cg Cg ∧
    g.MeshCond ((l : ℝ) ^ 2) Ag ∧ IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k

/-- The polynomial family of (14.3) [wa:spatial]: nonnegative 1-Lipschitz
functions, the distances to sites, at most `l^{C_F}` of them. -/
def FamOK {l : ℕ} [NeZero l] (Fam : Finset (Site l → ℝ)) (CF : ℝ) : Prop :=
  (∀ F ∈ Fam, LipOne F) ∧ distFam (l := l) ⊆ (Fam : Set (Site l → ℝ)) ∧
    (Fam.card : ℝ) ≤ (l : ℝ) ^ CF

/-- The step-5 frame of every unit (Proposition 8 [wa:prop], (14.3) [wa:spatial]): `B₀ ≥ 31`,
`D_* > 0`, `a_ρ ≥ 19`, `C_F > 0`, `C_c > 0`. -/
def Step5 (B₀ DS aρ CF Cc : ℝ) : Prop := 31 ≤ B₀ ∧ 0 < DS ∧ 19 ≤ aρ ∧ 0 < CF ∧ 0 < Cc


end Anderson2D.Stage
