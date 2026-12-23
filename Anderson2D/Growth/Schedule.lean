module

public import Anderson2D.Unif.Legs
public import Anderson2D.TwoGauss.Bordered
public import Anderson2D.SiteTest.Weights
public import Anderson2D.Unif.Uniform

/-!
# The growth of a separated patch: schedules and definitions

The regions, schedules, candidates and events of §32, and (32.9) [growth:ratios] for the three
schedules.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.TwoGauss
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Anderson2D.Growth

/-- The parameters fixed before the ratio `R_*`: guard, base exponent, node bounds of the common
stop, entrance and envelope constants, warm constants, comparison constant of `K` and `M`. -/
structure GrowPar where
  /-- The guard parameters. -/
  gp : GuardPar
  /-- The base exponent. -/
  aH : ℝ
  /-- Lower cell comparison. -/
  κm : ℝ
  /-- Upper cell comparison. -/
  κp : ℝ
  /-- The fixed weight. -/
  δ : ℝ
  /-- The amplitude floor. -/
  Amin : ℝ
  /-- Bound on `J₀`. -/
  K0 : ℝ
  /-- Bound on `J₆₀`. -/
  K60 : ℝ
  /-- Bound on `J₁₂₀`. -/
  K120 : ℝ
  /-- The schedule order. -/
  k : ℕ
  /-- Bound on `J_{2k}`. -/
  Ck : ℝ
  /-- Coefficient of `1 + i + Λ` in the entry logarithms. -/
  Cent : ℝ
  /-- Coefficient of `√v + v/√K` in the entry logarithms. -/
  CX : ℝ
  /-- Bound on `|log y|` at the warm endpoint. -/
  Cy : ℝ
  /-- The constant of (27.11). -/
  C27 : ℝ
  /-- The comparison constant of `K` and `M`. -/
  cK : ℝ

/-- Ranges of the fixed parameters; the gap is `1/8`. -/
def GrowPar.OK (pr : GrowPar) : Prop :=
  pr.gp.q = 1 / 8 ∧ 1 ≤ pr.gp.J ∧ 1 ≤ pr.gp.Ac ∧ 0 < pr.κm ∧ pr.κm ≤ pr.κp ∧ 0 < pr.δ ∧
    pr.δ ≤ 1 ∧ 600 ≤ pr.k ∧ 1 ≤ pr.Cent ∧ 1 ≤ pr.CX ∧ 1 ≤ pr.Cy ∧ 1 ≤ pr.C27 ∧ 1 ≤ pr.cK

/-- `M/Λ ≲ K ≲ M`, `Λ = log M ≥ 1`. -/
def MassRel (cK M K : ℝ) : Prop :=
  1 ≤ Real.log M ∧ M / Real.log M ≤ cK * K ∧ K ≤ cK * M

/-- The abstract schedule `T_1 < … < T_ℓ` of §32: (S1) start, ratios and length, (S2) the ratios
(32.9), (S3) the last time against `K` and `p`. -/
def GrowthSched (C1 Rs Cbar ε cvol K p M : ℝ) (T : ℕ → ℝ) (ell : ℕ) : Prop :=
  3 ≤ ell ∧ C1 * Real.log M ≤ T 1 ∧ T 2 ≤ Cbar * Real.log M ∧
    (∀ j, 1 ≤ j → j < ell → Rs * T j ≤ T (j + 1)) ∧ (ell : ℝ) ≤ Cbar * Real.log M ∧
    (∀ h, 2 ≤ h → h < ell → T (h + 1) ≤ ε * (T h * √K) ∧ T (h + 1) ≤ ε * T h ^ 2) ∧
    T ell ≤ K ∧ T ell ≤ p / 100 ∧ p ≤ cvol * K

/-- `D = M^{.0001}`. -/
def Dq (M : ℝ) : ℝ := M ^ (1 / 10000 : ℝ)

/-- The central region of §32.1 with its covers (32.1): `K ≍ M/Λ`, ordinary times up to the first
`T_J ≥ MD^{-.00136}`, `ℓ = J + 1`, `T_ℓ = MD^{-.00010}`. -/
def CentralRegion (Cc C1 Rs K M : ℝ) (T : ℕ → ℝ) (m : ℕ → ℕ) (ell : ℕ) : Prop :=
  2 ≤ ell ∧ K ≤ Cc * (M / Real.log M) ∧
    (∀ j, 1 ≤ j → j < ell → T j = C1 * Real.log M * Rs ^ (j - 1)) ∧
    (∀ j, 1 ≤ j → j + 1 < ell → T j < M * Dq M ^ (-0.00136 : ℝ)) ∧
    M * Dq M ^ (-0.00136 : ℝ) ≤ T (ell - 1) ∧ T ell = M * Dq M ^ (-0.0001 : ℝ) ∧
    (m 1 : ℝ) ≤ Cc * (M * Dq M ^ (-0.00074 : ℝ)) ∧
    ∀ j, 2 ≤ j → j + 2 ≤ ell → (m j : ℝ) ≤ Cc * (M * Dq M ^ (-0.00074 : ℝ) / T j)

/-- The transition region of §32.1 with its covers (32.1): ordinary times up to the first `T_H ≥
θ`, then `T_{H+i} = T_H D^{.00006 i}`, `i ≤ 500`, and any `H < ℓ ≤ H + 500`; `θ = MD^{-.04}`, or
`θ = pD^{-.04}` with `MD^{-.04} < p` on the larger squares of §34. -/
def TransitionRegion (Cc C1 Rs p M : ℝ) (T : ℕ → ℝ) (m : ℕ → ℕ) (H ell : ℕ) : Prop :=
  1 ≤ H ∧ H < ell ∧ ell ≤ H + 500 ∧
    (∀ j, 1 ≤ j → j ≤ H → T j = C1 * Real.log M * Rs ^ (j - 1)) ∧
    (∃ θ : ℝ, (θ = M * Dq M ^ (-0.04 : ℝ) ∨
        (θ = p * Dq M ^ (-0.04 : ℝ) ∧ M * Dq M ^ (-0.04 : ℝ) < p)) ∧
      (∀ j, 1 ≤ j → j < H → T j < θ) ∧ θ ≤ T H) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ 500 → T (H + i) = T H * Dq M ^ (0.00006 * i : ℝ)) ∧
    (m 1 : ℝ) ≤ Cc * (p * Dq M ^ (-1.4 : ℝ)) ∧
    ∀ j, 2 ≤ j → j + 2 ≤ ell →
      (m j : ℝ) ≤ Cc * (p * min (Dq M ^ (-1.4 : ℝ)) (Real.log M ^ 2 / T j))

/-- The two regions with their budgets (32.2). -/
def GrowthRegion (Cc C1 Rs K p M HH : ℝ) (T : ℕ → ℝ) (m : ℕ → ℕ) (ell : ℕ) : Prop :=
  (CentralRegion Cc C1 Rs K M T m ell ∧ HH = M ^ 2 * Dq M ^ (-0.0006 : ℝ)) ∨
    ((∃ H, TransitionRegion Cc C1 Rs p M T m H ell) ∧ HH = M ^ 2 * Dq M ^ (-0.3 : ℝ))

/-- The rank cost `K Σ_{h=2}^{ℓ-1} m_{h-1}(Λ + √T_{h+1})` of (32.12), the factor `2a' ≤ 2`
absorbed in the constant. -/
def rankCost (K M : ℝ) (T : ℕ → ℝ) (m : ℕ → ℕ) (ell : ℕ) : ℝ :=
  K * ∑ h ∈ Finset.Ico 2 ell, (m (h - 1) : ℝ) * (Real.log M + √(T (h + 1)))

section Run

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The incoming trace at `T_j^-`: leg `j - 1` at the node `ret j`. -/
def gIn (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) : RespData l :=
  R.datAt ω (j - 1) (R.ret j)

/-- The outgoing state at `T_j^+`: leg `j` at the node `ret j`. -/
def gOut (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) : RespData l :=
  R.datAt ω j (R.ret j)

/-- The stopped bounds on one leg from time `i`, through the relative node `je`: alive and in the
guard, and the global entry logarithms. -/
def LegGood (pr : GrowPar) (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (i Lam : ℝ) (je : ℕ) :
    Prop :=
  ∀ j ≤ je, (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧
    LogCapLe (r.dat ω j) (pr.Cent * (1 + i + Lam) +
      pr.CX * (√(r.t j - r.t 0) + (r.t j - r.t 0) * √r.γ))

/-- The recovered high bounds on the terminal part `t ≥ 203 i` of one leg. -/
def LegNodes (pr : GrowPar) (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (i : ℝ) (sc : Schedule)
    (Gs : ℕ → Spatial.CellGrid l) (je : ℕ) : Prop :=
  ∀ j ≤ je, 203 * i ≤ r.t j → (Gs j).Comparable pr.κm pr.κp (ellOf (r.dat ω j)) ∧
    (r.dat ω j).J 0 ≤ pr.K0 ∧ (r.dat ω j).J 60 ≤ pr.K60 ∧ (r.dat ω j).J 120 ≤ pr.K120 ∧
    (r.dat ω j).J (2 * pr.k) ≤ pr.Ck ∧ MatrixBounds sc (r.dat ω j) (r.t j) (Gs j)

/-- (32.4) for every set far from the restoration `Δ`: the columns of the two resolvents on `Un`
differ by at most `exp(-e^T/10)`. -/
def JumpLocal (dm dp : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (T : ℝ) : Prop :=
  ∀ Un : Finset (Site l),
    (∀ x z u, (Δ x z ≠ 0 ∨ Δ z x ≠ 0) → u ∈ Un → Real.exp (8 * T) ≤ torusDist x u) →
    OpNormLe ((dp.G - dm.G) * projOn Un) (Real.exp (-(Real.exp T / 10)))

/-- (27.11) at the warm endpoint: `(|RGR|)_xx ≤ C (log K) β y_x`, the modulus given by its
positive semidefinite square root. -/
def LowC11 (C27 : ℝ) (d : RespData l) : Prop :=
  ∃ P : Matrix (Site l) (Site l) ℂ, P.PosSemidef ∧
    P * P = (Rmat d * d.G * Rmat d)ᴴ * (Rmat d * d.G * Rmat d) ∧
    ∀ x, (P x x).re ≤ C27 * Real.log d.m * d.β * d.y x

/-- The common good event through `T_ℓ^-`. -/
def GrowthGood (pr : GrowPar) (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (T : ℕ → ℝ)
    (Lam : ℝ) (sc : ℕ → Schedule) (Gs : ℕ → ℕ → Spatial.CellGrid l) (ell : ℕ) : Prop :=
  (∀ h < ell, LegGood pr (R.leg h) ω (T h) Lam (R.ret (h + 1) - R.ret h)) ∧
    (∀ h, 1 ≤ h → h + 1 < ell →
      LegNodes pr (R.leg h) ω (T h) (sc h) (Gs h) (R.ret (h + 1) - R.ret h)) ∧
    (∀ j, 1 ≤ j → j < ell → JumpLocal (gIn R ω j) (gOut R ω j) (R.Δacc (j - 1) ω) (T j)) ∧
    (∀ x, |Real.log ((gOut R ω 0).y x)| ≤ pr.Cy) ∧ LowC11 pr.C27 (gOut R ω 0)

/-- `F` is covered by at most `m` sets of diameter at most `Dm`. -/
def Covered (F : Finset (Site l)) (Dm : ℝ) (m : ℕ) : Prop :=
  ∃ part : Site l → ℕ, (∀ x ∈ F, part x < m) ∧
    ∀ x ∈ F, ∀ z ∈ F, part x = part z → (torusDist x z : ℝ) ≤ Dm

/-- The warm conditions on a candidate: `|F| ≤ M^A`, `w ≥ 0`, `Σ_F w ≤ K^{1.1}`, and the covers by
`m_j` sets of diameter `M^{A_diam}e^{12T_j}`, `1 ≤ j ≤ ℓ - 2`. -/
def CandOK (A Adiam K M : ℝ) (T : ℕ → ℝ) (m : ℕ → ℕ) (ell : ℕ) (F : Finset (Site l))
    (w : Site l → ℝ) : Prop :=
  (F.card : ℝ) ≤ M ^ A ∧ (∀ x, 0 ≤ w x) ∧ ∑ x ∈ F, w x ≤ K ^ (1.1 : ℝ) ∧
    ∀ j, 1 ≤ j → j + 2 ≤ ell → Covered F (M ^ Adiam * Real.exp (12 * T j)) (m j)

/-- Survival up to `T_ℓ^-`: every restoration at `T_j`, `j < ℓ`, is at distance at least
`e^{9.9T_j}` from `F`. -/
def Survives (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (T : ℕ → ℝ) (ell : ℕ)
    (F : Finset (Site l)) : Prop :=
  ∀ j, 1 ≤ j → j < ell → ∀ x z u, (R.Δacc (j - 1) ω x z ≠ 0 ∨ R.Δacc (j - 1) ω z x ≠ 0) →
    u ∈ F → Real.exp (9.9 * T j) ≤ torusDist x u

/-- The run premises of §32: coherence, the leg hypotheses, node times, validity of the plateau
schedules, and the relation of `K` and `M`. -/
def RunBase (pr : GrowPar) (AF N0 D : ℝ) (R : LegRun l n Ωs) (Ng M : ℝ) (T : ℕ → ℝ)
    (sc : ℕ → Schedule) (ell : ℕ) : Prop :=
  R.OK ∧ (∀ i, RunHyps (R.leg i) pr.gp pr.aH Ng N0 AF D) ∧
    (∀ i, T i = gridTime (R.leg 0).g (R.ret i)) ∧ R.ret ell ≤ n ∧
    (∀ h, (sc h).Valid pr.δ pr.Amin ∧ (sc h).k = pr.k) ∧ MassRel pr.cK M (1 / (R.leg 0).γ)

/-- The run premises with an abstract schedule. -/
def GrowthRun (pr : GrowPar) (C1 Rs Cbar ε cvol AF N0 D : ℝ) (R : LegRun l n Ωs) (Ng M : ℝ)
    (T : ℕ → ℝ) (sc : ℕ → Schedule) (ell : ℕ) : Prop :=
  RunBase pr AF N0 D R Ng M T sc ell ∧
    GrowthSched C1 Rs Cbar ε cvol (1 / (R.leg 0).γ) (pVol l) M T ell

/-- The candidate support and weights are functions of the warm history. -/
def WarmMeas (R : LegRun l n Ωs) (F : GridSpace (Site l) n Ωs → Finset (Site l))
    (w : GridSpace (Site l) n Ωs → Site l → ℝ) : Prop :=
  (∀ S, MeasurableSet[gridPast (R.ret 0)] {ω | F ω = S}) ∧ Measurable[gridPast (R.ret 0)] w

/-- `Φ(Z) = tr((1 + Z*Z)^{1/2} - 1)` of (32.7). -/
def smoothTrace {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i ∈ Finset.range N, (√(1 + sv Z i ^ 2) - 1)

/-- The compression of `G` to an enumerated set of sites. -/
def patchC (d : RespData l) {N : ℕ} (e : Fin N → Site l) : Matrix (Fin N) (Fin N) ℂ :=
  of fun i j => d.G (e i) (e j)

/-- An enumeration of a subset of `F` with weights below `w`: `P`, `W` of the restricted patch. -/
def SubPatch (F : Finset (Site l)) (w : Site l → ℝ) {N : ℕ} (e : Fin N → Site l)
    (w' : Fin N → ℝ) : Prop :=
  Function.Injective e ∧ ∀ i, e i ∈ F ∧ 0 ≤ w' i ∧ w' i ≤ w (e i)

/-- (32.6) on every leg before `T_ℓ^-`, both sides of the earlier returns included. -/
def LocalFact (C0 Lam : ℝ) (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (T : ℕ → ℝ) (ell : ℕ)
    (F : Finset (Site l)) : Prop :=
  ∀ h < ell, ∀ j, R.ret h ≤ j → j ≤ R.ret (h + 1) → ∀ x ∈ F,
    |Real.log ((R.datAt ω h j).y x)| ≤ C0 * (1 + √(T (h + 1))) ∧
    ∀ z ∈ F, Real.log (2 + ‖(R.datAt ω h j).G x z‖) ≤ C0 * (Lam + √(T (h + 1)))

/-- (32.7) at `T_2^-`, for every restricted patch. -/
def TraceFact (K : ℝ) (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (F : Finset (Site l))
    (w : Site l → ℝ) : Prop :=
  ∀ (N : ℕ) (e : Fin N → Site l) (w' : Fin N → ℝ), SubPatch F w e w' →
    smoothTrace (weightA w' (patchC (gIn R ω 2) e)) ≤ K ^ (1.3 : ℝ) ∧
    ∑ i, ‖weightA w' (patchC (gIn R ω 2) e) i i‖ ≤ K ^ (1.11 : ℝ)

/-- (32.10) for every restricted patch. -/
def IncrFact (a A1 Cn K M : ℝ) (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (T : ℕ → ℝ)
    (m : ℕ → ℕ) (ell : ℕ) (F : Finset (Site l)) (w : Site l → ℝ) : Prop :=
  ∀ (N : ℕ) (e : Fin N → Site l) (w' : Fin N → ℝ), SubPatch F w e w' →
    ∃ L E : ℕ → Matrix (Fin N) (Fin N) ℂ,
      (∀ h, 2 ≤ h → h < ell →
        weightA w' (patchC (gIn R ω (h + 1)) e) - weightA w' (patchC (gIn R ω h) e) = L h + E h ∧
        (L h).rank ≤ 2 * ⌊a * K⌋₊ * m (h - 1) ∧
        Real.log (2 + ‖weightA w' (patchC (gIn R ω (h + 1)) e)‖) ≤
          Cn * (Real.log M + √(T (h + 1)))) ∧
      ∑ h ∈ Finset.Ico 2 ell, ‖E h‖ ≤ M ^ (-A1)

/-- A restricted patch with at most one further site `x₀`, of weight at most `K^{1.1}`. -/
def ExtPatch (K : ℝ) (F : Finset (Site l)) (w : Site l → ℝ) (x₀ : Site l) {N : ℕ}
    (e : Fin N → Site l) (w' : Fin N → ℝ) : Prop :=
  Function.Injective e ∧ ∀ i, 0 ≤ w' i ∧
    ((e i ∈ F ∧ w' i ≤ w (e i)) ∨ (e i = x₀ ∧ x₀ ∉ F ∧ w' i ≤ K ^ (1.1 : ℝ)))

/-- (32.12) at `T_ℓ^-` with exponent bound `X`, for every restricted patch and every further site.
-/
def FinalFact (K X : ℝ) (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (ell : ℕ)
    (F : Finset (Site l)) (w : Site l → ℝ) : Prop :=
  ∀ (x₀ : Site l) (N : ℕ) (e : Fin N → Site l) (w' : Fin N → ℝ), ExtPatch K F w x₀ e w' →
    ∀ D' : Fin N → ℂ, (∀ i, ‖D' i‖ ≤ 4) → ∀ r ≤ N,
      ∏ i ∈ Finset.range (N - r), sv (1 + diagonal D' * weightA w' (patchC (gIn R ω ell) e)) i ≤
        2 ^ r * Real.exp X

/-- (32.3) at `T_ℓ^-`: the hypothesis (31.8) of §31 for every order up to `min(n, K)`. -/
def RequiredFact (K HH : ℝ) (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (ell : ℕ)
    (F : Finset (Site l)) (w : Site l → ℝ) : Prop :=
  ∀ (x₀ : Site l) (N : ℕ) (e : Fin N → Site l) (w' : Fin N → ℝ), ExtPatch K F w x₀ e w' →
    ∀ k : ℕ, k ≤ N → (k : ℝ) ≤ K → ExteriorBudget k (patchC (gIn R ω ell) e) w' HH

end Run

/-- `D^x = e^{xΛ/10000}` for `D = M^{.0001}` and `Λ = log M`. -/
private theorem growth_dq_rpow {M : ℝ} (hM : 0 < M) (x : ℝ) :
    Dq M ^ x = Real.exp (Real.log M * x / 10000) := by
  unfold Dq
  rw [← Real.rpow_mul hM.le, Real.rpow_def_of_pos hM]
  congr 1
  ring

/-- `M D^x = e^{Λ(1 + x/10000)}`. -/
private theorem growth_mul_dq {M : ℝ} (hM : 0 < M) (x : ℝ) :
    M * Dq M ^ x = Real.exp (Real.log M * (1 + x / 10000)) := by
  calc M * Dq M ^ x = Real.exp (Real.log M) * Real.exp (Real.log M * x / 10000) := by
        rw [Real.exp_log hM, growth_dq_rpow hM]
    _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- A power of `Λ` of degree one is below `e^{Λ/2}`. -/
private theorem growth_mul_lt_exp {B L x : ℝ} (hB : 8 * B ≤ L) (hL : 0 < L) (hx : L / 2 ≤ x) :
    B * L < Real.exp x := by
  have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ L / 2 by linarith)
  have h2 : B * L < Real.exp (L / 2) := by nlinarith
  exact h2.trans_le (Real.exp_le_exp.2 hx)

/-- A step `u ≤ F s` with `F ≤ ε r` and `F ≤ ε s` satisfies both ratios of (32.9). -/
private theorem growth_ratio_row {u s F ε r : ℝ} (hs : 0 ≤ s) (hu : u ≤ F * s) (h1 : F ≤ ε * r)
    (h2 : F ≤ ε * s) : u ≤ ε * (s * r) ∧ u ≤ ε * s ^ 2 :=
  ⟨hu.trans ((mul_le_mul_of_nonneg_right h1 hs).trans_eq (by ring)),
    hu.trans ((mul_le_mul_of_nonneg_right h2 hs).trans_eq (by ring))⟩

/-- Ratios at least `2` bound the number of steps by the logarithm of the last value. -/
private theorem growth_length {Rs B : ℝ} (hRs : 2 ≤ Rs) (k : ℕ) (hk : Rs ^ k < Real.exp B) :
    (k : ℝ) ≤ 3 / 2 * B := by
  have h2 : (2 : ℝ) ^ k < Real.exp B := (pow_le_pow_left₀ zero_le_two hRs k).trans_lt hk
  have h3 := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow, Real.log_exp] at h3
  have h4 : (k : ℝ) * (2 / 3) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)
  linarith

/-- The size of `Λ = log M` used for (32.9), with `K ≥ M/(c_K Λ)`. -/
private theorem growth_large {cK C1 Rs ε L K : ℝ} (hcK : 1 ≤ cK) (hC1 : 2 ≤ C1) (hRs : 2 ≤ Rs)
    (hε : 0 < ε) (hL : 10 ^ 9 * Rs + 5 * cK / ε ^ 2 + 2 / ε + 8 * C1 * Rs + cK ≤ L)
    (hK : Real.exp L / L ≤ cK * K) :
    Rs ≤ Real.exp (L * (6 / 10 ^ 9)) ∧ Real.exp (L * (126 / 10 ^ 9)) ≤ ε * √K ∧
      1 ≤ ε * C1 * L ∧ Real.exp (L * (8006 / 10 ^ 9)) ≤ ε * Real.exp L ∧
      C1 * Rs * L < Real.exp (L * (1 - 8 / 10 ^ 6)) := by
  have h5 : 0 ≤ 5 * cK / ε ^ 2 := by positivity
  have h2e : 0 ≤ 2 / ε := by positivity
  have hCR : 4 ≤ C1 * Rs := by nlinarith
  have hL9 : 10 ^ 9 * Rs ≤ L := by linarith
  have hL5 : 5 * cK / ε ^ 2 ≤ L := by linarith
  have hL2 : 2 / ε ≤ L := by linarith
  have hL8 : 8 * (C1 * Rs) ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have h2L : 2 ≤ L * ε := (div_le_iff₀ hε).1 hL2
  refine ⟨?_, ?_, ?_, ?_, growth_mul_lt_exp hL8 hL0 (by linarith)⟩
  · linarith [Real.add_one_le_exp (L * (6 / 10 ^ 9))]
  · have h1 : 5 * cK ≤ L * ε ^ 2 := (div_le_iff₀ (by positivity)).1 hL5
    have h3 : 2 * cK ≤ ε ^ 2 * Real.exp (L * (2 / 5)) := by
      have := Real.add_one_le_exp (L * (2 / 5))
      nlinarith [sq_nonneg ε]
    have h4 : L ≤ 2 * Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
    have h6 : Real.exp (L * (126 / 10 ^ 9)) ^ 2 * (cK * L) ≤ ε ^ 2 * Real.exp L :=
      calc Real.exp (L * (126 / 10 ^ 9)) ^ 2 * (cK * L)
          ≤ Real.exp (L * (126 / 10 ^ 9)) ^ 2 * (cK * (2 * Real.exp (L / 2))) := by
            gcongr
        _ = 2 * cK * (Real.exp (L * (126 / 10 ^ 9)) ^ 2 * Real.exp (L / 2)) := by ring
        _ ≤ ε ^ 2 * Real.exp (L * (2 / 5)) *
              (Real.exp (L * (126 / 10 ^ 9)) ^ 2 * Real.exp (L / 2)) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = ε ^ 2 * Real.exp (L * (2 / 5) +
              (L * (126 / 10 ^ 9) + L * (126 / 10 ^ 9) + L / 2)) := by
            rw [sq (Real.exp _), Real.exp_add, Real.exp_add, Real.exp_add]
            ring
        _ ≤ ε ^ 2 * Real.exp L :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (sq_nonneg _)
    have h7 : Real.exp L ≤ cK * K * L := (div_le_iff₀ hL0).1 hK
    have h8 : Real.exp (L * (126 / 10 ^ 9)) ^ 2 ≤ ε ^ 2 * K := by
      refine le_of_mul_le_mul_right ?_ (mul_pos (by linarith : (0 : ℝ) < cK) hL0)
      refine h6.trans ((mul_le_mul_of_nonneg_left h7 (sq_nonneg _)).trans_eq ?_)
      ring
    have h9 := Real.abs_le_sqrt h8
    rwa [abs_of_pos (Real.exp_pos _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε.le] at h9
  · nlinarith
  · have h1 : 1 ≤ ε * Real.exp (L * (1 - 8006 / 10 ^ 9)) := by
      have := Real.add_one_le_exp (L * (1 - 8006 / 10 ^ 9))
      nlinarith
    calc Real.exp (L * (8006 / 10 ^ 9))
        ≤ Real.exp (L * (8006 / 10 ^ 9)) * (ε * Real.exp (L * (1 - 8006 / 10 ^ 9))) :=
          le_mul_of_one_le_right (Real.exp_pos _).le h1
      _ = ε * Real.exp L := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring

/-- (32.9) and (S1)–(S3) for the three schedules: a region schedule is an abstract schedule with
`C̄ = C₁R_*`. -/
theorem growth_sched (Cc cK C1 Rs ε : ℝ) (hCc : 1 ≤ Cc) (hcK : 1 ≤ cK) (hC1 : 2 ≤ C1)
    (hRs : 2 ≤ Rs) (hε : 0 < ε) :
    ∃ M0 : ℝ, ∀ (cvol K p M HH : ℝ) (T : ℕ → ℝ) (m : ℕ → ℕ) (ell : ℕ), M0 ≤ M →
      MassRel cK M K → GrowthRegion Cc C1 Rs K p M HH T m ell → T ell ≤ p / 100 →
      cvol ≤ 1 → p ≤ cvol * K → GrowthSched C1 Rs (C1 * Rs) ε cvol K p M T ell := by
  refine ⟨Real.exp (10 ^ 9 * Rs + 5 * cK / ε ^ 2 + 2 / ε + 8 * C1 * Rs + cK), ?_⟩
  intro cvol K p M HH T m ell hM0 hrel hreg hp hc hpK
  obtain ⟨hL1, hML, hKM⟩ := hrel
  have hM : 0 < M := (Real.exp_pos _).trans_le hM0
  have hbig := (Real.le_log_iff_exp_le hM).2 hM0
  set L := Real.log M with hLd
  have hMe : Real.exp L = M := Real.exp_log hM
  have hL0 : 0 < L := by linarith
  have hK0 : 0 < K := by
    have h1 : 0 < cK * K := (div_pos hM hL0).trans_le hML
    exact (mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < cK)).1 h1
  have hpK' : p ≤ K := hpK.trans (mul_le_of_le_one_left hK0.le hc)
  obtain ⟨hRq, hsK, hεL, hDM, hCL⟩ :=
    growth_large hcK hC1 hRs hε hbig (by rw [hMe]; exact hML)
  have h5 : 0 ≤ 5 * cK / ε ^ 2 := by positivity
  have h2e : 0 ≤ 2 / ε := by positivity
  have hCR : 4 ≤ C1 * Rs := by nlinarith
  have hLbig : 10 ^ 9 * 2 + cK ≤ L := by linarith
  have hC1L : 1 ≤ C1 * L := by nlinarith
  have h4L : 4 * L ≤ C1 * Rs * L := mul_le_mul_of_nonneg_right hCR hL0.le
  have hMD : ∀ x : ℝ, M * Dq M ^ x = Real.exp (L * (1 + x / 10000)) := fun x =>
    growth_mul_dq hM x
  -- `D^{.00006}`, `D^{.00126}`
  have hqF : Real.exp (L * (6 / 10 ^ 9)) ≤ Real.exp (L * (126 / 10 ^ 9)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by norm_num) hL0.le)
  have hRsF : Rs ≤ Real.exp (L * (126 / 10 ^ 9)) := hRq.trans hqF
  have hRs2F : Rs * Rs ≤ Real.exp (L * (126 / 10 ^ 9)) := by
    refine (mul_le_mul hRq hRq (by linarith) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hlow : ∀ a b : ℝ, a + b ≤ 8006 / 10 ^ 9 →
      Real.exp (L * a) ≤ ε * Real.exp (L * (1 - b)) := fun a b hab => by
    have h1 : Real.exp (L * a) ≤ Real.exp (L * (8006 / 10 ^ 9)) * Real.exp (-(L * b)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hab hL0.le
      linarith
    refine h1.trans ((mul_le_mul_of_nonneg_right hDM (Real.exp_pos _).le).trans_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  -- an ordinary step
  have hord : ∀ h : ℕ, 2 ≤ h →
      Rs * (C1 * L * Rs ^ (h - 1)) ≤ ε * (C1 * L * Rs ^ (h - 1) * √K) ∧
        Rs * (C1 * L * Rs ^ (h - 1)) ≤ ε * (C1 * L * Rs ^ (h - 1)) ^ 2 := fun h hh => by
    have hs : C1 * L * Rs ≤ C1 * L * Rs ^ (h - 1) :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by omega)) (by linarith)
    have h0 : 0 ≤ C1 * L * Rs := mul_nonneg (by linarith) (by linarith)
    refine growth_ratio_row (F := Rs) (h0.trans hs) le_rfl (hRsF.trans hsK) ?_
    calc Rs = 1 * Rs := (one_mul _).symm
      _ ≤ (ε * C1 * L) * Rs := mul_le_mul_of_nonneg_right hεL (by linarith)
      _ = ε * (C1 * L * Rs) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hε.le
  suffices hS : 3 ≤ ell ∧ C1 * L ≤ T 1 ∧ T 2 ≤ C1 * Rs * L ∧
      (∀ j, 1 ≤ j → j < ell → Rs * T j ≤ T (j + 1)) ∧ (ell : ℝ) ≤ C1 * Rs * L ∧
      (∀ h, 2 ≤ h → h < ell → T (h + 1) ≤ ε * (T h * √K) ∧ T (h + 1) ≤ ε * T h ^ 2) by
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hS
    exact ⟨s1, s2, s3, s4, s5, s6, by linarith, hp, hpK⟩
  rcases hreg with ⟨hcen, -⟩ | ⟨⟨H, htr⟩, -⟩
  · -- the central region
    obtain ⟨h2, -, hT, hlt, hge, hlast, -, -⟩ := hcen
    rw [hMD] at hge hlast
    simp only [hMD] at hlt
    have h3 : 3 ≤ ell := by
      by_contra hcon
      obtain rfl : ell = 2 := by omega
      rw [show (2 : ℕ) - 1 = 1 from rfl, hT 1 le_rfl one_lt_two, Nat.sub_self, pow_zero,
        mul_one] at hge
      have h1 : C1 * L ≤ C1 * Rs * L :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) (by linarith)) hL0.le
      have h2' : Real.exp (L * (1 - 8 / 10 ^ 6)) ≤ Real.exp (L * (1 + -0.00136 / 10000)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by norm_num) hL0.le)
      linarith
    have hstep : ∀ j, 1 ≤ j → j + 1 < ell → T (j + 1) = Rs * T j := fun j hj hjl => by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hT (i + 1) hj (by omega), hT (i + 1 + 1) (by omega) hjl, Nat.add_sub_cancel,
        Nat.add_sub_cancel, pow_succ]
      ring
    have hpen : T (ell - 1) ≤ Rs * Real.exp (L * (1 + -0.00136 / 10000)) := by
      rw [show ell - 1 = ell - 2 + 1 by omega, hstep (ell - 2) (by omega) (by omega)]
      exact mul_le_mul_of_nonneg_left (hlt (ell - 2) (by omega) (by omega)).le (by linarith)
    have hexp : Real.exp (L * (126 / 10 ^ 9)) * Real.exp (L * (1 + -0.00136 / 10000)) =
        Real.exp (L * (1 + -0.0001 / 10000)) := by
      rw [← Real.exp_add]
      congr 1
      norm_num
      ring
    have hT2 : T 2 = C1 * L * Rs := by
      rw [hT 2 one_le_two (by omega), show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    refine ⟨h3, ?_, ?_, fun j hj hjl => ?_, ?_, fun h hh hhl => ?_⟩
    · rw [hT 1 le_rfl (by omega), Nat.sub_self, pow_zero, mul_one]
    · exact hT2.le.trans_eq (by ring)
    · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjl) with h' | h'
      · exact (hstep j hj h').ge
      · have e : j = ell - 1 := by omega
        have e' : j + 1 = ell := h'
        rw [e', hlast, e, ← hexp]
        calc Rs * T (ell - 1) ≤ Rs * (Rs * Real.exp (L * (1 + -0.00136 / 10000))) :=
              mul_le_mul_of_nonneg_left hpen (by linarith)
          _ = Rs * Rs * Real.exp (L * (1 + -0.00136 / 10000)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hRs2F (Real.exp_pos _).le
    · have hk : Rs ^ (ell - 3) < Real.exp L := by
        have h1 := hlt (ell - 2) (by omega) (by omega)
        rw [hT (ell - 2) (by omega) (by omega), show ell - 2 - 1 = ell - 3 by omega] at h1
        calc Rs ^ (ell - 3) ≤ C1 * L * Rs ^ (ell - 3) :=
              le_mul_of_one_le_left (pow_nonneg (by linarith) _) hC1L
          _ < _ := h1
          _ ≤ Real.exp L := Real.exp_le_exp.2 (mul_le_of_le_one_right hL0.le (by norm_num))
      have := growth_length hRs _ hk
      rw [Nat.cast_sub h3] at this
      push_cast at this
      linarith
    · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hhl) with h' | h'
      · rw [hstep h (by omega) h', hT h (by omega) hhl]
        exact hord h hh
      · have e : h = ell - 1 := by omega
        have e' : h + 1 = ell := h'
        rw [e', hlast, e]
        refine growth_ratio_row (F := Real.exp (L * (126 / 10 ^ 9)))
          ((Real.exp_pos _).le.trans hge) ?_ hsK ?_
        · rw [← hexp]
          exact mul_le_mul_of_nonneg_left hge (Real.exp_pos _).le
        · have h1 := hlow (126 / 10 ^ 9) (136 / 10 ^ 9) (by norm_num)
          rw [show (1 : ℝ) - 136 / 10 ^ 9 = 1 + -0.00136 / 10000 by norm_num] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hge hε.le)
  · -- the transition region, with either threshold
    obtain ⟨hH1, hHell, hell, hT, ⟨θ, hθ, hlt, hθH⟩, hlate, -, -⟩ := htr
    have hθb : Real.exp (L * (1 - 8 / 10 ^ 6)) ≤ θ ∧ θ ≤ cK * Real.exp L := by
      rcases hθ with rfl | ⟨rfl, hpθ⟩
      · rw [hMD]
        refine ⟨Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by norm_num) hL0.le), ?_⟩
        exact (Real.exp_le_exp.2 (mul_le_of_le_one_right hL0.le (by norm_num))).trans
          (le_mul_of_one_le_left (Real.exp_pos _).le hcK)
      · have hd : Dq M ^ (-0.04 : ℝ) = Real.exp (L * (-0.04) / 10000) := growth_dq_rpow hM _
        rw [hMD] at hpθ
        rw [hd]
        have hp0 : 0 ≤ p := (Real.exp_pos _).le.trans hpθ.le
        constructor
        · calc Real.exp (L * (1 - 8 / 10 ^ 6))
                = Real.exp (L * (1 + -0.04 / 10000)) * Real.exp (L * (-0.04) / 10000) := by
                  rw [← Real.exp_add]
                  congr 1
                  norm_num
                  ring
            _ ≤ p * Real.exp (L * (-0.04) / 10000) :=
                mul_le_mul_of_nonneg_right hpθ.le (Real.exp_pos _).le
        · have h1 : Real.exp (L * (-0.04) / 10000) ≤ 1 := by
            refine Real.exp_le_one_iff.2 ?_
            have : L * (-0.04) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL0.le (by norm_num)
            linarith
          refine (mul_le_of_le_one_right hp0 h1).trans ?_
          rw [hMe]
          exact hpK'.trans hKM
    have hH3 : 3 ≤ H := by
      by_contra hcon
      have h1 : T H ≤ C1 * L * Rs := by
        rw [hT H hH1 le_rfl]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        calc Rs ^ (H - 1) ≤ Rs ^ 1 := pow_le_pow_right₀ (by linarith) (by omega)
          _ = Rs := pow_one _
      have : C1 * L * Rs = C1 * Rs * L := by ring
      linarith [hθb.1]
    have hstep : ∀ j, 1 ≤ j → j < H → T (j + 1) = Rs * T j := fun j hj hjH => by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hT (i + 1) hj hjH.le, hT (i + 1 + 1) (by omega) hjH, Nat.add_sub_cancel,
        Nat.add_sub_cancel, pow_succ]
      ring
    have hlate' : ∀ i : ℕ, i ≤ 500 → T (H + i) = T H * Real.exp (L * (6 / 10 ^ 9)) ^ i := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simp
      · rw [hlate i h0 hi, growth_dq_rpow hM, ← Real.exp_natCast_mul]
        congr 2
        rw [← hLd]
        norm_num
        ring
    have hnext : ∀ j, H ≤ j → j < ell → T (j + 1) = Real.exp (L * (6 / 10 ^ 9)) * T j := by
      intro j hj hjl
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [Nat.add_assoc, hlate' (i + 1) (by omega), hlate' i (by omega), pow_succ]
      ring
    have hTH : Real.exp (L * (1 - 8 / 10 ^ 6)) ≤ T H := hθb.1.trans hθH
    have hTge : ∀ j, H ≤ j → j ≤ ell → T H ≤ T j := by
      intro j hj hjl
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [hlate' i (by omega)]
      refine le_mul_of_one_le_right ((Real.exp_pos _).le.trans hTH) (one_le_pow₀ ?_)
      exact Real.one_le_exp (mul_nonneg hL0.le (by norm_num))
    have hT2 : T 2 = C1 * L * Rs := by
      rw [hT 2 one_le_two (by omega), show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    refine ⟨by omega, ?_, ?_, fun j hj hjl => ?_, ?_, fun h hh hhl => ?_⟩
    · rw [hT 1 le_rfl (by omega), Nat.sub_self, pow_zero, mul_one]
    · exact hT2.le.trans_eq (by ring)
    · rcases lt_or_ge j H with h' | h'
      · exact (hstep j hj h').ge
      · rw [hnext j h' hjl]
        exact mul_le_mul_of_nonneg_right hRq
          (((Real.exp_pos _).le.trans hTH).trans (hTge j h' hjl.le))
    · have hk : Rs ^ (H - 2) < Real.exp (Real.log cK + L) := by
        have h1 := hlt (H - 1) (by omega) (by omega)
        rw [hT (H - 1) (by omega) (by omega), show H - 1 - 1 = H - 2 by omega] at h1
        rw [Real.exp_add, Real.exp_log (by linarith : (0 : ℝ) < cK)]
        exact ((le_mul_of_one_le_left (pow_nonneg (by linarith) _) hC1L).trans_lt h1).trans_le
          hθb.2
      have h2 := growth_length hRs _ hk
      rw [Nat.cast_sub (by omega : 2 ≤ H)] at h2
      push_cast at h2
      have h3 : (ell : ℝ) ≤ H + 500 := by exact_mod_cast hell
      have h4 : Real.log cK ≤ cK := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < cK)]
      linarith
    · rcases lt_or_ge h H with h' | h'
      · rw [hstep h (by omega) h', hT h (by omega) h'.le]
        exact hord h hh
      · rw [hnext h h' hhl]
        have hTh := hTH.trans (hTge h h' hhl.le)
        refine growth_ratio_row (F := Real.exp (L * (6 / 10 ^ 9)))
          ((Real.exp_pos _).le.trans hTh) le_rfl (hqF.trans hsK) ?_
        exact (hlow (6 / 10 ^ 9) (8 / 10 ^ 6) (by norm_num)).trans
          (mul_le_mul_of_nonneg_left hTh hε.le)

section Mono

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A schedule increases from `T_1`, so `Λ ≤ T_j` for `1 ≤ j ≤ ℓ`. -/
theorem sched_log_le {C1 Rs Cbar ε cvol K p M : ℝ} {T : ℕ → ℝ} {ell : ℕ} (hC1 : 2 ≤ C1)
    (hRs : 2 ≤ Rs) (hM : 1 ≤ Real.log M) (h : GrowthSched C1 Rs Cbar ε cvol K p M T ell) :
    ∀ j, 1 ≤ j → j ≤ ell → Real.log M ≤ T j := by
  obtain ⟨-, h1, -, hr, -⟩ := h
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; nlinarith
  | succ j hj ih =>
    intro hl
    have := ih (by omega)
    have := hr j hj (by omega)
    nlinarith

/-- The run premises are monotone in the threshold `N₀`. -/
theorem runBase_mono {pr : GrowPar} {AF N0 N0' D : ℝ} {R : LegRun l n Ωs} {Ng M : ℝ}
    {T : ℕ → ℝ} {sc : ℕ → Schedule} {ell : ℕ} (hN : N0' ≤ N0)
    (h : RunBase pr AF N0 D R Ng M T sc ell) : RunBase pr AF N0' D R Ng M T sc ell := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun i => ?_, h3⟩
  obtain ⟨a1, a2, a3, a4, ⟨s1, s2, s3, s4, s5⟩, a6, a7⟩ := h2 i
  exact ⟨a1, a2, a3, a4, ⟨s1, s2, s3, hN.trans s4, s5⟩, a6, a7⟩

/-- The abstract schedule is monotone in the thresholds. -/
theorem growthSched_mono {C1 Rs Cbar ε ε' cvol cvol' K p M : ℝ} {T : ℕ → ℝ} {ell : ℕ}
    (hC1 : 2 ≤ C1) (hRs : 2 ≤ Rs) (hM : 1 ≤ Real.log M) (hK : 0 ≤ K) (hε : ε ≤ ε')
    (hc : cvol ≤ cvol') (h : GrowthSched C1 Rs Cbar ε cvol K p M T ell) :
    GrowthSched C1 Rs Cbar ε' cvol' K p M T ell := by
  have hT := sched_log_le hC1 hRs hM h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun j hj hjl => ?_, h7, h8,
    h9.trans (mul_le_mul_of_nonneg_right hc hK)⟩
  have := hT j (by omega) hjl.le
  exact ⟨(h6 j hj hjl).1.trans (mul_le_mul_of_nonneg_right hε
      (mul_nonneg (by linarith) (Real.sqrt_nonneg _))),
    (h6 j hj hjl).2.trans (mul_le_mul_of_nonneg_right hε (sq_nonneg _))⟩

/-- The run premises with an abstract schedule are monotone in the thresholds. -/
theorem growthRun_mono {pr : GrowPar} {C1 Rs Cbar ε ε' cvol cvol' AF N0 N0' D : ℝ}
    {R : LegRun l n Ωs} {Ng M : ℝ} {T : ℕ → ℝ} {sc : ℕ → Schedule} {ell : ℕ} (hC1 : 2 ≤ C1)
    (hRs : 2 ≤ Rs) (hε : ε ≤ ε') (hc : cvol ≤ cvol') (hN : N0' ≤ N0)
    (h : GrowthRun pr C1 Rs Cbar ε cvol AF N0 D R Ng M T sc ell) :
    GrowthRun pr C1 Rs Cbar ε' cvol' AF N0' D R Ng M T sc ell := by
  obtain ⟨hb, hs⟩ := h
  have hγ : 0 < (R.leg 0).γ := (hb.2.1 0).2.2.2.2.1.1
  exact ⟨runBase_mono hN hb,
    growthSched_mono hC1 hRs hb.2.2.2.2.2.1 (one_div_pos.2 hγ).le hε hc hs⟩

end Mono

end Anderson2D.Growth
