module

public import Anderson2D.SiteTest.Weights
public import Anderson2D.Flow.LocalDrift

/-!
# Entrance data of the continuation from a regular matrix

The objects of §9.1.1–9.1.2: the volume exponent, the squares and the empirical error (9.2),
the form bounds (9.1), the cell-weighted bounds (9.3), the entrance data, the field envelope
(9.4), the window, the mass pairing (6.1), the node tests, the compactness (9.7), the shell
bounds, the row functionals of §9.1.4, and the conclusion of the continuation theorem.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-- `p = 1 + log V` with `V = L²` (§9.1.1). -/
def pVol (l : ℕ) : ℝ := 1 + Real.log ((l : ℝ) ^ 2)

/-- `ℓ_s = h_s^{−1/2}` at a state. -/
def ellOf (d : RespData l) : ℝ := 1 / Real.sqrt d.h

/-- The lattice square of side `R` with corner `(x₀, y₀)` on the torus (wrapping). -/
def sqrW (x₀ y₀ : ZMod l) (R : ℕ) : Finset (Site l) :=
  Finset.univ.filter fun a => (a.1 - x₀).val < R ∧ (a.2 - y₀).val < R

/-- The ceiling `H_j(s) = H_j° + H_j⁺e^{−(s−i)/100}` of (9.5). -/
def ceilH (Hc Hp i s : ℝ) : ℝ := Hc + Hp * Real.exp (-(s - i) / 100)

/-- (9.2) on every square of side `R ≥ ρ₀ℓ`: `‖1_U(ν − m)‖₂ ≤ eR`. -/
def EmpErr (d : RespData l) (m : ℂ) (ρ₀ e : ℝ) : Prop :=
  ∀ (x₀ y₀ : ZMod l) (R : ℕ), ρ₀ * ellOf d ≤ R →
    Real.sqrt (∑ a ∈ sqrW x₀ y₀ R, ‖d.ν a - m‖ ^ 2) ≤ e * R

/-- The real quadratic form `⟨f, 𝓛f⟩` of `𝓛 = Γ(I − P)`. -/
def lapForm (d : RespData l) (f : Site l → ℝ) : ℝ := f ⬝ᵥ (d.Lap *ᵥ f)

/-- `b𝒟_c ≤ 𝓛 ≤ B𝒟_c` with the cell form (9.1) of the grid `G`. -/
def FormBounds (d : RespData l) (G : Spatial.CellGrid l) (b B : ℝ) : Prop :=
  ∀ f, b * G.form d.mass f ≤ lapForm d f ∧ lapForm d f ≤ B * G.form d.mass f

/-- The mass cap `c(B_{Rℓ}(a)) ≤ K_V R²` for `R ≥ 1` (§9.1.3). -/
def MassCap (d : RespData l) (KV : ℝ) : Prop :=
  ∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2

/-- (9.3) on the cells of `G`: `‖(1 + ρ_{·U})^k Sx‖_{4,c} ≤ C‖x‖_{4/3,c}`
for `S = C, C*` and `x` supported on a cell `U`. -/
def CellWeighted (d : RespData l) (k : ℕ) (C : ℝ) (G : Spatial.CellGrid l) : Prop :=
  ∀ S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)), ∀ (I : Fin G.k₁ × Fin G.k₂)
    (x : Site l → ℂ),
    wNorm 4 d.mass (fun y => ((1 + rhoSet d (cellSet G I) y) ^ k : ℝ) *
      (S *ᵥ restrictTo (cellSet G I) x) y) ≤ C * wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x)

/-- The global bound `‖S‖_{4/3,c→4,c} ≤ C` in both orientations. -/
def GlobalNorm (d : RespData l) (C : ℝ) : Prop :=
  ∀ S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)), ∀ x : Site l → ℂ,
    wNorm 4 d.mass (S *ᵥ x) ≤ C * wNorm (4 / 3) d.mass x

/-- Items 1–2 of §9.1.2 (the low data) at the state `d` at time `i`: the gap
`‖Q‖ ≤ q_in`, the field bound with prefactor `K_f`, the profile `m` with (9.2), the
comparable partition `G` with the form bounds, and the low moments `J_j ≤ K_j`, `j ∈ low`. -/
def EntranceLow (d : RespData l) (i qin εi Kf Cm ym : ℝ) (m : ℂ) (ρ₀ e b B κm κp : ℝ)
    (G : Spatial.CellGrid l) (low : Finset ℕ) (K : ℕ → ℝ) : Prop :=
  OpNormLe (analyticQ d.G d.β) qin ∧
    (∀ a, 0 < d.y a ∧ ‖d.ν a‖ + 1 / d.y a ≤ Kf * Real.exp (εi * i)) ∧
    (‖m‖ ≤ Cm ∧ ym ≤ m.im ∧ EmpErr d m ρ₀ e) ∧
    G.Comparable κm κp (ellOf d) ∧ FormBounds d G b B ∧ ∀ j ∈ low, d.J j ≤ K j

/-- Item 3 of §9.1.2: `J_{2k} ≤ C_k` and (9.3) at order `k` on the cells
of `G`. -/
def EntranceHigh (d : RespData l) (k : ℕ) (Ck : ℝ) (G : Spatial.CellGrid l) : Prop :=
  d.J (2 * k) ≤ Ck ∧ CellWeighted d k Ck G

/-- The right side of (9.4) at `t = s − i`. -/
def fieldEnv (C εi i Cs p m t : ℝ) : ℝ :=
  Real.exp (C * (1 + εi * i) + Cs * (Real.sqrt ((1 + t) * p / m) + (1 + t) / Real.sqrt m))

/-- The window: `B log 𝔪 ≤ i ≤ T ≤ p`, `i ≤ η_in p`, `ℓ_T ≤ L`. -/
def Window (l : ℕ) (Bw ηin m i T : ℝ) : Prop :=
  Bw * Real.log m ≤ i ∧ i ≤ T ∧ T ≤ pVol l ∧ i ≤ ηin * pVol l ∧ m * Real.exp (T / 2) ≤ l

/-- (6.1) with tolerance `η` between the states `dv` at `v` and `du` at `u`. -/
def MassPair (dv du : RespData l) (v u η : ℝ) : Prop :=
  ∀ a, |Real.log (du.mass a / dv.mass a) + (u - v)| ≤ η * (1 + (u - v))

/-- The deterministic node tests (a), (b), (e) of the common stop (§9.1.3) at a
state `d` at time `s`: the ceilings (9.5) on `low`, (9.6) (matrix and local
bounds) and the field envelope `env`. -/
def NodeTests (sc : Schedule) (d : RespData l) (s i : ℝ) (G : Spatial.CellGrid l) (C₀ : ℝ)
    (low : Finset ℕ) (Hc Hp : ℕ → ℝ) (env : ℝ) : Prop :=
  (∀ j ∈ low, d.J j ≤ ceilH (Hc j) (Hp j) i s) ∧ MatrixBounds sc d s G ∧
    LocalTests sc d s C₀ 1 ∧ ∀ a, ‖d.ν a‖ + 1 / d.y a ≤ env

/-- The second part of (9.7): `‖1_{ρ ≥ R}P‖_{L²(c)} ≤ ω` for `R ≥ R_*`. -/
def FarCut (d : RespData l) (ω Rst : ℝ) : Prop :=
  ∀ R : ℝ, Rst ≤ R →
    L2cLe d.mass (of fun a b => ((if R ≤ d.rho a b then d.P a b else 0 : ℝ) : ℂ)) ω

/-- The compactness (9.7) at accuracies `(ε, C_ε)` and `(ω, R_*)`. -/
def Compact (d : RespData l) (G : Spatial.CellGrid l) (ε Cε ω Rst : ℝ) : Prop :=
  (∀ f : Site l → ℝ, ∑ a, d.mass a * f a * ∑ b, d.P a b * f b ≤
    ε * (∑ a, d.mass a * f a ^ 2) +
      Cε * ∑ I : Fin G.k₁ × Fin G.k₂, (∑ a ∈ cellSet G I, d.mass a * |f a|) ^ 2) ∧
  FarCut d ω Rst

/-- The shell bound of (6.21) at order `j`: on `R ≤ ρ < 2R` the kernel has
`L²(c)` norm at most `C min(1, K^{1/3}R^{−2j/3})`. -/
def Shell (d : RespData l) (C : ℝ) (j : ℕ) (K : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → L2cLe d.mass
    (of fun a b => ((if R ≤ d.rho a b ∧ d.rho a b < 2 * R then d.P a b else 0 : ℝ) : ℂ))
    (C * min 1 (K ^ (1 / 3 : ℝ) * R ^ (-(2 * j : ℝ) / 3)))

/-- The weighted kernel `ρ^{j/2}P` of (9.9). -/
def weightP (d : RespData l) (j : ℕ) : Matrix (Site l) (Site l) ℂ :=
  of fun a b => ((d.rho a b ^ ((j : ℝ) / 2) * d.P a b : ℝ) : ℂ)

/-- `F_{j,a} = ∫_x ρ_{xa}^{2j} f_x²`, `f = D_{·a}` (§9.1.4). -/
def rowF (d : RespData l) (j : ℕ) (a : Site l) : ℝ :=
  ∑ x, d.mass x * d.rho x a ^ (2 * j) * d.D x a ^ 2

/-- The pairing `⟨ρ_{·a}^{2j}f, Pf⟩_c` of (9.8). -/
def rowPair (d : RespData l) (j : ℕ) (a : Site l) : ℝ :=
  ∑ x, d.mass x * d.rho x a ^ (2 * j) * d.D x a * ∑ y, d.P x y * d.D y a

/-- The conclusion of the continuation theorem at one state (§9.1.2): gap `q`,
(9.2) with `e_f` on the currently eligible squares, the form bounds (9.1) and cell masses on the
current cells `G`, the low moments, `J_{2k}`, the global norm, (9.3) at order `k`, and the
field bound `env` of (9.4). -/
def ContGood (d : RespData l) (q : ℝ) (m : ℂ) (ρ₀ ef bf Bf mlo mhi : ℝ) (G : Spatial.CellGrid l)
    (low : Finset ℕ) (Klow : ℕ → ℝ) (k : ℕ) (Chigh env : ℝ) : Prop :=
  OpNormLe (analyticQ d.G d.β) q ∧ EmpErr d m ρ₀ ef ∧ FormBounds d G bf Bf ∧
    (∀ I, mlo ≤ G.cellMass d.mass I ∧ G.cellMass d.mass I ≤ mhi) ∧ (∀ j ∈ low, d.J j ≤ Klow j) ∧
    d.J (2 * k) ≤ Chigh ∧ GlobalNorm d Chigh ∧ CellWeighted d k Chigh G ∧
    ∀ a, ‖d.ν a‖ + 1 / d.y a ≤ env

end Anderson2D.Flow
