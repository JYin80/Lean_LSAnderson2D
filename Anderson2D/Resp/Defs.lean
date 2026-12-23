module

public import Anderson2D.Unif.RestartSources
public import Anderson2D.Unif.RestartSitePairs
public import Anderson2D.Unif.Envelope
public import Anderson2D.Unif.Dynamics
public import Anderson2D.Unif.Uniform
public import Anderson2D.Unif.UnifLegGood
public import Anderson2D.Unif.LegRecovery
public import Anderson2D.Return.AfterJump
public import Anderson2D.TwoGauss.SingularValues

/-!
# The singular directions of the response: definitions

The frozen state, the regularized frame, the stopped run and the scale conditions of §30, and the
trace norm bound (30.10) [low:E:10].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Unif

noncomputable section

namespace Anderson2D.Resp

section Objects

variable {l : ℕ} [NeZero l]

/-- A frozen state: the positive root of a real symmetric `H` and its resolvent. -/
def StatePt (H : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l) : Prop :=
  RealSym H ∧ 0 < d.m ∧ 0 < d.β ∧ IsPositiveRoot H E d.β d.ν ∧ d.G = (fieldPencil H E d.β d.ν)⁻¹

/-- `s_n(RGP_S) ≤ ε`: the `n`-th singular value in decreasing order, `n ≥ 1`. -/
def SingLe (d : RespData l) (S : Finset (Site l)) (n : ℕ) (ε : ℝ) : Prop :=
  (Matrix.toEuclideanLin (Rmat d * d.G * projOn S)).singularValues (n - 1) ≤ ε

/-- The regularizer `κ₀(𝔪β)^λ = κ₀e^{−λt}` as a function of the state. -/
def regOf (κ₀ lam : ℝ) (d : RespData l) : ℝ := κ₀ * (d.m * d.β) ^ lam

variable {n : ℕ}

/-- `B = Uᵀ(Im G)U + κI`. -/
def frameB (κ₀ lam : ℝ) (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) :
    Matrix (Fin n) (Fin n) ℝ :=
  Uᵀ * d.G.map Complex.im * U + regOf κ₀ lam d • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- `B⁻¹` as a complex matrix. -/
def frameBi (κ₀ lam : ℝ) (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) :
    Matrix (Fin n) (Fin n) ℂ := (frameB κ₀ lam U d)⁻¹.map fun t => (t : ℂ)

/-- `X = RGU`, so that `W = XB^{−1/2}`. -/
def frameX (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) : Matrix (Site l) (Fin n) ℂ :=
  Rmat d * d.G * U.map fun t => (t : ℂ)

/-- `u_x = w_xw_xᵀ`. -/
def frameu (κ₀ lam : ℝ) (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) (x : Site l) : ℂ :=
  (frameX U d * frameBi κ₀ lam U d * (frameX U d)ᵀ) x x

/-- `l_x = ‖w_x‖²`. -/
def framel (κ₀ lam : ℝ) (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) (x : Site l) : ℝ :=
  ((frameX U d * frameBi κ₀ lam U d * (frameX U d)ᴴ) x x).re

/-- `F = ∑|u_x|²/c_x`. -/
def frameF (κ₀ lam : ℝ) (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) : ℝ :=
  ∑ x, ‖frameu κ₀ lam U d x‖ ^ 2 / d.mass x

/-- `f = F/n²`. -/
def frameFn (κ₀ lam : ℝ) (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) : ℝ :=
  frameF κ₀ lam U d / (n : ℝ) ^ 2

/-- `D₂ = ∑ l_x²/c_x`. -/
def frameD (κ₀ lam : ℝ) (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) : ℝ :=
  ∑ x, framel κ₀ lam U d x ^ 2 / d.mass x

/-- `log det B`. -/
def frameLog (κ₀ lam : ℝ) (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) : ℝ :=
  Real.log (frameB κ₀ lam U d).det

/-- The noise `−Im(Xᵀ[ξ_j]X)` of `B` in the direction `j`; `z = ξ` or the bare `z = Z`. -/
def frameN (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) (z : Site l → ℂ) :
    Matrix (Fin n) (Fin n) ℝ := -((frameX U d)ᵀ * diagonal z * frameX U d).map Complex.im

/-- The drift `Im(Xᵀ𝒱X) − λκI` of `B`. -/
def frameDr (κ₀ lam : ℝ) (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((frameX U d)ᵀ * d.Vc * frameX U d).map Complex.im -
    (lam * regOf κ₀ lam d) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- `𝐄₀ Tr E² = ∑_j Tr (B⁻¹N_jB⁻¹N_j)`. -/
def frameQV (κ₀ lam : ℝ) (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) : ℝ :=
  ∑ j, ((frameB κ₀ lam U d)⁻¹ * frameN U d (d.ξ j) *
    ((frameB κ₀ lam U d)⁻¹ * frameN U d (d.ξ j))).trace

/-- The noise `N_x` of (30.4) in the direction `j`. -/
def frameNx (κ₀ lam : ℝ) (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) (j x : Site l) : ℂ :=
  ((2 : ℂ) • (-(d.C * diagonal (d.ξ j) * frameX U d) * frameBi κ₀ lam U d * (frameX U d)ᵀ) -
    frameX U d * (frameBi κ₀ lam U d * (frameN U d (d.ξ j)).map (fun t => (t : ℂ)) *
      frameBi κ₀ lam U d) * (frameX U d)ᵀ : Matrix (Site l) (Site l) ℂ) x x

/-- The drift `D'_x` of (30.4). -/
def frameDx (κ₀ lam : ℝ) (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) (x : Site l) : ℂ :=
  let X := frameX U d
  let Bi := frameBi κ₀ lam U d
  let N : Site l → Matrix (Fin n) (Fin n) ℂ := fun j => (frameN U d (d.ξ j)).map fun t => (t : ℂ)
  let L : Site l → Matrix (Site l) (Fin n) ℂ := fun j => -(d.C * diagonal (d.ξ j) * X)
  let Dr : Matrix (Fin n) (Fin n) ℂ := (frameDr κ₀ lam U d).map fun t => (t : ℂ)
  ((2 : ℂ) • (d.C * d.Vc * X * Bi * Xᵀ) +
    X * ((∑ j, Bi * N j * Bi * N j * Bi) - Bi * Dr * Bi) * Xᵀ +
    (∑ j, L j * Bi * (L j)ᵀ) -
      (2 : ℂ) • ∑ j, L j * (Bi * N j * Bi) * Xᵀ : Matrix (Site l) (Site l) ℂ) x x

/-- `U` is a real orthonormal frame supported in `S`. -/
def IsFrame (U : Matrix (Site l) (Fin n) ℝ) (S : Finset (Site l)) : Prop :=
  Uᵀ * U = 1 ∧ ∀ x ∉ S, ∀ i, U x i = 0

/-- `UUᵀ` as a complex matrix: the change whose range is the span of the frame. -/
def frameP (U : Matrix (Site l) (Fin n) ℝ) : Matrix (Site l) (Site l) ℂ :=
  (U * Uᵀ).map fun t => (t : ℂ)

/-- The least singular value of `RGU` is at most `ε`. -/
def FrameSmall (d : RespData l) (U : Matrix (Site l) (Fin n) ℝ) (ε : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, ∑ i, v i ^ 2 = 1 ∧ l2sq ((Rmat d * d.G) *ᵥ realVec (U *ᵥ v)) ≤ ε ^ 2

/-- The discarded vector `v_y = (P_S − Π)e_y`. -/
def discVec (S : Finset (Site l)) (Pr : Matrix (Site l) (Site l) ℝ) (y : Site l) : Site l → ℝ :=
  fun x => (if x = y ∧ y ∈ S then 1 else 0) - Pr x y

/-- `Π + v_yv_yᵀ + v_zv_zᵀ`, with range `L + ℂv_y + ℂv_z`. -/
def splitMat (S : Finset (Site l)) (Pr : Matrix (Site l) (Site l) ℝ) (y z : Site l) :
    Matrix (Site l) (Site l) ℂ :=
  (Pr + vecMulVec (discVec S Pr y) (discVec S Pr y) +
    vecMulVec (discVec S Pr z) (discVec S Pr z)).map fun t => (t : ℂ)

/-- `Π` is a real orthogonal projection supported on `S`. -/
def IsProjOn (S : Finset (Site l)) (Pr : Matrix (Site l) (Site l) ℝ) : Prop :=
  Prᵀ = Pr ∧ Pr * Pr = Pr ∧ ∀ x z, (x ∉ S ∨ z ∉ S) → Pr x z = 0

/-- The patch conditions at time `T` with charge `a`: diameter `log(1 + diam S) ≤ ηT` and size
`log|S| + log 𝔪 ≤ ηaT`. -/
def PatchOK (γ T a η : ℝ) (S : Finset (Site l)) : Prop :=
  (∀ x ∈ S, ∀ z ∈ S, Real.log (1 + (torusDist x z : ℝ)) ≤ η * T) ∧
    Real.log (S.card : ℝ) + Real.log (1 / γ) ≤ η * a * T

end Objects

section Runs

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The data fixed before every constant of §30: the guard, the base bound, the low ceilings, the
grid comparability, the schedule and its fixed weight, floor and high ceiling. -/
structure RespPar where
  /-- The guard. -/
  gp : GuardPar
  /-- The base exponent. -/
  aH : ℝ
  /-- The envelope constant. -/
  CX : ℝ
  /-- The bound on `J₀`. -/
  K0 : ℝ
  /-- The bound on `J₆₀`. -/
  K60 : ℝ
  /-- The bound on `J₁₂₀`. -/
  K120 : ℝ
  /-- The lower comparability. -/
  κm : ℝ
  /-- The upper comparability. -/
  κp : ℝ
  /-- The schedule. -/
  sc : Schedule
  /-- The fixed weight. -/
  δ : ℝ
  /-- The amplitude floor. -/
  Amin : ℝ
  /-- The bound on `J_{2k}`. -/
  Ck : ℝ

/-- The fixed data are admissible, with the numeric gap `‖Q‖ ≤ 1/8` of §30.1. -/
def RespPar.OK (p : RespPar) : Prop :=
  (0 < p.gp.q ∧ p.gp.q ≤ 1 / 8 ∧ 1 ≤ p.gp.J ∧ 1 ≤ p.gp.Ac) ∧ 0 < p.CX ∧ 0 < p.κm ∧ p.κm ≤ p.κp ∧
    p.sc.Valid p.δ p.Amin ∧ p.δ ≤ 1 ∧ 264 < p.sc.k

/-- The common stopped bounds of the run from the restart `j'` up to `τ`: the hypotheses of
`restart_sources'`. -/
def StopBounds (p : RespPar) (r : Run l n Ωs) (τ : GridSpace (Site l) n Ωs → ℕ) (j' : ℕ)
    (Gs : ℕ → Spatial.CellGrid l) : Prop :=
  ∀ ω j, j' ≤ j → j < τ ω → (Gs j).Comparable p.κm p.κp (ellOf (r.dat ω j)) ∧
    (r.dat ω j).J 0 ≤ p.K0 ∧ (r.dat ω j).J 60 ≤ p.K60 ∧ (r.dat ω j).J 120 ≤ p.K120 ∧
    (r.dat ω j).J (2 * p.sc.k) ≤ p.Ck ∧ MatrixBounds p.sc (r.dat ω j) (r.t j) (Gs j) ∧
    EnvLe (r.dat ω j) (2 * r.t j' + p.CX * (Real.sqrt (1 + (r.t j - r.t j')) +
      (r.t j - r.t j') * Real.sqrt r.γ)) (p.CX * (1 + Real.log (2 + (r.t j - r.t j'))))

/-- The input of every probability statement of §30 on the grid. -/
def RunInput (p : RespPar) (D cvol Ng N0 AF : ℝ) (r : Run l n Ωs)
    (τ : GridSpace (Site l) n Ωs → ℕ) (j' : ℕ) (Gs : ℕ → Spatial.CellGrid l)
    (A : Set (GridSpace (Site l) n Ωs)) : Prop :=
  RunHyps r p.gp p.aH Ng N0 AF D ∧ pVol l ≤ cvol / r.γ ∧ r.IsStop τ ∧ r.AliveBefore τ ∧
    203 * Real.log (1 / r.γ) ≤ r.t j' ∧ MeasurableSet[gridPast (r.k₀ + j')] A ∧
    (∀ ω ∈ A, j' < τ ω ∧ EnvLe (r.dat ω j') (2 * r.t j') 0) ∧ StopBounds p r τ j' Gs

/-- The scale conditions at the end node `jT`, `T = t_{jT}`: `C_a𝔪^{−1/2} ≤ a ≤ a_max`, `C_a ≤
a²T`, `t_{j'} ≤ ηT`. -/
def ScaleOK (r : Run l n Ωs) (j' jT : ℕ) (a η Ca amax : ℝ) : Prop :=
  j' ≤ jT ∧ Ca * Real.sqrt r.γ ≤ a ∧ a ≤ amax ∧ Ca ≤ a ^ 2 * r.t jT ∧ r.t j' ≤ η * r.t jT

/-- The field and entry logarithms are at most `c` on the nodes of `[θT, T]`. -/
def CapOn (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (jT : ℕ) (θ c : ℝ) : Prop :=
  ∀ j ≤ jT, θ * r.t jT ≤ r.t j → LogCapLe (r.dat ω j) c

/-- A random finite set is measurable at the node `k`. -/
def SetMeas (k : ℕ) (S : GridSpace (Site l) n Ωs → Finset (Site l)) : Prop :=
  ∀ U : Finset (Site l), MeasurableSet[gridPast k] {ω | S ω = U}

/-- `κ₀ = 𝔪⁻¹e^{C_κ(1+s_r)+λs_r}`, so that `κ₀(𝔪β)^λ = 𝔪⁻¹e^{C_κ(1+s_r)−λ(t−s_r)}`. -/
def frameK0 (r : Run l n Ωs) (j' : ℕ) (Cκ lam : ℝ) : ℝ :=
  r.γ * Real.exp (Cκ * (1 + r.t j') + lam * r.t j')

/-- One grid step of a functional `Φ(ω, ·)` along the run from `j'`: drift `𝓛Φ`, linear noise
`√v_i⟨∇Φ, w_i⟩` on the box, a centred bounded remainder, and a deterministic error; the form read
by `ratio_noCrossing` and `freedman_maximal`. -/
def StepDecomp (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
    (j' : ℕ) (Ng : ℝ) (Φ : GridSpace (Site l) n Ωs → RespData l → ℝ) : Prop :=
  ∃ (dd : ℕ → GridSpace (Site l) n Ωs → ℝ) (ddc er : ℕ → ℝ),
    (∀ i, j' ≤ i → Measurable[gridPast (r.k₀ + i + 1)] (dd i)) ∧
    (∀ i, j' ≤ i → (gridMeasure P)[dd i | gridPast (r.k₀ + i)] =ᵐ[gridMeasure P] 0) ∧
    (∀ i ω, |dd i ω| ≤ ddc i) ∧ ∑ i ∈ Finset.range n, ddc i ^ 2 ≤ Ng ^ (-7 : ℝ) ∧
    (∀ i, 0 ≤ er i) ∧ ∑ i ∈ Finset.range n, er i ≤ Ng ^ (-3 : ℝ) ∧
    ∀ ω i, j' ≤ i → i < n → (r.st ω i).1 = true → (r.st ω i).2 ∈ r.guard ω (r.k₀ + i) →
      |Φ ω (r.dat ω (i + 1)) - Φ ω (r.dat ω i) -
          ((r.t (i + 1) - r.t i) * genAt (r.H0 ω) r.E r.γ (Φ ω) (r.st ω i).2 (r.t i) +
            boxInd r.x (drawAt ω (r.k₀ + i)) * Real.sqrt (r.g.stepVarN r.γ (r.k₀ + i)) *
              (∑ y, fderiv ℝ (fOf (r.H0 ω) r.E r.γ (Φ ω) (r.t i)) (r.st ω i).2 (Pi.single y 1) *
                drawAt ω (r.k₀ + i) y) + dd i ω)| ≤ er i

end Runs

section Charge

variable {l : ℕ} [NeZero l]

/-- On a frozen state, `Im (v*Gv) = ‖RGv‖²`: the imaginary part of the resolvent. -/
private theorem defs_im_form {H : Matrix (Site l) (Site l) ℂ} {E β : ℝ} {ν : Site l → ℂ}
    (hH : H.IsHermitian) (hβ : 0 ≤ β) (hu : IsUnit (fieldPencil H E β ν).det)
    (hy : ∀ a, 0 ≤ (ν a).im) (v : Site l → ℂ) :
    (star v ⬝ᵥ ((fieldPencil H E β ν)⁻¹ *ᵥ v)).im =
      β * ∑ a, (ν a).im * ‖((fieldPencil H E β ν)⁻¹ *ᵥ v) a‖ ^ 2 ∧
    l2sq ((diagonal (fun a => ((Real.sqrt (β * (ν a).im) : ℝ) : ℂ)) *
        (fieldPencil H E β ν)⁻¹) *ᵥ v) =
      (star v ⬝ᵥ ((fieldPencil H E β ν)⁻¹ *ᵥ v)).im := by
  set P := fieldPencil H E β ν with hPdef
  set w := P⁻¹ *ᵥ v with hw
  have hv : P *ᵥ w = v := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv P hu, one_mulVec]
  have hA : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hPw : (star w ⬝ᵥ (P *ᵥ w)).im = -(β * ∑ a, (ν a).im * ‖w a‖ ^ 2) := by
    have hsplit : P *ᵥ w = (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ w -
        fun a => (β : ℂ) * ν a * w a := by
      rw [hPdef, fieldPencil, sub_mulVec]
      congr 1
      funext a
      rw [smul_mulVec, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, mul_assoc]
    have hD : (star w ⬝ᵥ fun a => (β : ℂ) * ν a * w a).im =
        β * ∑ a, (ν a).im * ‖w a‖ ^ 2 := by
      rw [dotProduct, Complex.im_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Pi.star_apply, Complex.star_def, Complex.mul_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hAim : (star w ⬝ᵥ ((H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ w)).im = 0 := by
      simpa using hA.im_star_dotProduct_mulVec_self w
    rw [hsplit, dotProduct_sub, Complex.sub_im, hAim, hD, zero_sub]
  have hform : (star v ⬝ᵥ w).im = β * ∑ a, (ν a).im * ‖w a‖ ^ 2 := by
    have h1 : star v ⬝ᵥ w = star (star w ⬝ᵥ (P *ᵥ w)) := by
      rw [hv, star_dotProduct]
    rw [h1, Complex.star_def, Complex.conj_im, hPw, neg_neg]
  refine ⟨hform, ?_⟩
  rw [hform, ← mulVec_mulVec, ← hw, l2sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (mul_nonneg hβ (hy a)), mul_assoc]

/-- `‖Mu‖² = l2sq (Mu)` in the Euclidean space. -/
private theorem defs_norm_sq (M : Matrix (Site l) (Site l) ℂ) (u : EuclideanSpace ℂ (Site l)) :
    ‖toEuclideanLin M u‖ ^ 2 = l2sq (M *ᵥ u.ofLp) := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

private theorem defs_norm_sq' (u : EuclideanSpace ℂ (Site l)) : ‖u‖ ^ 2 = l2sq u.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

private theorem defs_op {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : OpNormLe M t) (ht : 0 ≤ t)
    (u : EuclideanSpace ℂ (Site l)) : ‖toEuclideanLin M u‖ ≤ t * ‖u‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg ht (norm_nonneg _)) ?_
  rw [defs_norm_sq, mul_pow, defs_norm_sq']
  exact h u.ofLp

/-- The trace of a matrix vanishing on the orthogonal complement of `V`, in a basis of `V`. -/
private theorem defs_trace {V : Submodule ℂ (EuclideanSpace ℂ (Site l))} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ V) (N : Matrix (Site l) (Site l) ℂ)
    (hN : ∀ z : EuclideanSpace ℂ (Site l), z ∈ Vᗮ → N *ᵥ z.ofLp = 0) :
    N.trace = ∑ i, star (b i : EuclideanSpace ℂ (Site l)).ofLp ⬝ᵥ
      (N *ᵥ (b i : EuclideanSpace ℂ (Site l)).ofLp) := by
  have hcol : ∀ a, N *ᵥ Pi.single a 1 =
      ∑ i, star ((b i : EuclideanSpace ℂ (Site l)).ofLp a) •
        (N *ᵥ (b i : EuclideanSpace ℂ (Site l)).ofLp) := by
    intro a
    set e : EuclideanSpace ℂ (Site l) := WithLp.toLp 2 (Pi.single a 1) with he
    have hperp := V.sub_starProjection_mem_orthogonal e
    have hproj : V.starProjection e =
        ∑ i, star ((b i : EuclideanSpace ℂ (Site l)).ofLp a) •
          (b i : EuclideanSpace ℂ (Site l)) := by
      rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum,
        AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul, EuclideanSpace.inner_eq_star_dotProduct]
      congr 1
      simp [he, single_dotProduct]
    have h0 := hN _ hperp
    rw [WithLp.ofLp_sub, mulVec_sub, sub_eq_zero, hproj] at h0
    have hsum : (∑ i, star ((b i : EuclideanSpace ℂ (Site l)).ofLp a) •
        (b i : EuclideanSpace ℂ (Site l))).ofLp =
        ∑ i, star ((b i : EuclideanSpace ℂ (Site l)).ofLp a) •
          (b i : EuclideanSpace ℂ (Site l)).ofLp := by
      rw [WithLp.ofLp_sum]
      rfl
    rw [hsum, mulVec_sum] at h0
    simp only [mulVec_smul] at h0
    exact h0
  have hdiag : ∀ a, N a a = ∑ i, star ((b i : EuclideanSpace ℂ (Site l)).ofLp a) *
      (N *ᵥ (b i : EuclideanSpace ℂ (Site l)).ofLp) a := by
    intro a
    have h := congrFun (hcol a) a
    rw [mulVec_single_one, Finset.sum_apply] at h
    simpa using h
  rw [Matrix.trace]
  simp only [diag_apply, hdiag]
  rw [Finset.sum_comm]
  rfl

/-- Min–max count: if `‖Tv‖ ≤ C‖v‖` on the part of `V` in `M` subspaces of codimension at most
`r`, then at most `Mr` singular values of `T` exceed `C`. -/
private theorem defs_count {V : Submodule ℂ (EuclideanSpace ℂ (Site l))}
    (T : V →ₗ[ℂ] EuclideanSpace ℂ (Site l)) {M r : ℕ}
    (W : Fin M → Submodule ℂ (EuclideanSpace ℂ (Site l)))
    (hW : ∀ c, Module.finrank ℂ (EuclideanSpace ℂ (Site l)) ≤ Module.finrank ℂ (W c) + r)
    {C : ℝ} (hT : ∀ v : V, (∀ c, (v : EuclideanSpace ℂ (Site l)) ∈ W c) → ‖T v‖ ≤ C * ‖v‖)
    {i : ℕ} (hi : M * r ≤ i) (hid : i < Module.finrank ℂ V) : T.singularValues i ≤ C := by
  set L : V →ₗ[ℂ] ((c : Fin M) → EuclideanSpace ℂ (Site l) ⧸ W c) :=
    LinearMap.pi fun c => (W c).mkQ ∘ₗ V.subtype with hL
  have hquot : ∀ c, Module.finrank ℂ (EuclideanSpace ℂ (Site l) ⧸ W c) ≤ r := fun c => by
    have h1 := (W c).finrank_quotient_add_finrank
    have h2 := hW c
    omega
  have hrange : Module.finrank ℂ (LinearMap.range L) ≤ M * r := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_pi_fintype]
    refine (Finset.sum_le_sum fun c _ => hquot c).trans ?_
    simp
  have hker := L.finrank_range_add_finrank_ker
  have hMr : M * r < Module.finrank ℂ V := lt_of_le_of_lt hi hid
  obtain ⟨v, hv, hv0, hle⟩ := TwoGauss.singularValues_exists_ge T (k := M * r) hMr
    (LinearMap.ker L) (by omega)
  have hmem : ∀ c, (v : EuclideanSpace ℂ (Site l)) ∈ W c := fun c => by
    have h := congrFun (LinearMap.mem_ker.mp hv) c
    exact (Submodule.Quotient.mk_eq_zero (W c)).mp h
  have hsv : T.singularValues (M * r) ≤ C :=
    le_of_mul_le_mul_right (hle.trans (hT v hmem)) (norm_pos_iff.mpr hv0)
  exact (T.singularValues_antitone hi).trans hsv

end Charge

set_option maxHeartbeats 1000000 in
-- one proof: the eigenbasis of `RG` on `ran Δ` carries the whole context
/-- **S3**, (30.10) [low:E:10] with `M` clusters: `‖B_eS_bB_e‖₁ ≤ 2Mn + 1` with regularizer
`e^{−bT}`, from the inverse test and `s_n(RGP_{S_c}) ≤ e^{−bT}` on each piece. Deterministic. -/
theorem resp_charge {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {Δ : Matrix (Site l) (Site l) ℂ} {S : Finset (Site l)} {Kpol : ℝ}
    (hK : 1 ≤ Kpol) (hP : IsPatch Δ S Kpol) {M n : ℕ} (hn : 1 ≤ n) (Sp : Fin M → Finset (Site l))
    (hS : S = Finset.univ.biUnion Sp) (hdis : ∀ c c', c ≠ c' → Disjoint (Sp c) (Sp c'))
    {b τ α T : ℝ} (hT : 0 ≤ T) (hb : 0 < b) (hb1 : b ≤ 1 / 200) (hτ : 0 < τ) (hτb : τ ≤ b / 200)
    (hα : 0 < α) (hατ : α ≤ τ / 100) (hKT : 4 * Real.log (4 * Kpol) ≤ τ * T)
    (hMT : Real.log M ≤ b / 8 * T)
    (hZ : ∀ x x' z, ‖d.ν x‖ + 1 / d.y x + ‖d.G x' z‖ ≤ Real.exp (α * T)) {x : Site l}
    (hI : InverseTests d Δ S x (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T))))
    (hs : ∀ c, SingLe d (Sp c) n (Real.exp (-(b * T)))) :
    ChargeLe d Δ (Real.exp (-(b * T))) (2 * M * n + 1) := by
  obtain ⟨hH, hm, hβ, hroot, hG⟩ := hd
  obtain ⟨hPsupp, hPrs, t, ht0, htΔ, htK⟩ := hP
  set ε := Real.exp (-(b * T)) with hεdef
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := by
    rw [hεdef, Real.exp_le_one_iff]
    nlinarith
  have hy0 : ∀ a, 0 < (d.ν a).im := hroot.2.2
  have hylow : ∀ a, Real.exp (-(α * T)) ≤ (d.ν a).im := fun a => by
    have h1 : 1 / (d.ν a).im ≤ Real.exp (α * T) := by
      have h := hZ a a a
      have h2 := norm_nonneg (d.ν a)
      have h3 := norm_nonneg (d.G a a)
      change ‖d.ν a‖ + 1 / (d.ν a).im + ‖d.G a a‖ ≤ Real.exp (α * T) at h
      linarith
    rw [Real.exp_neg]
    rw [one_div] at h1
    exact inv_le_of_inv_le₀ (hy0 a) h1
  have hGab : ∀ a c, ‖d.G a c‖ ≤ Real.exp (α * T) := fun a c => by
    have h := hZ a a c
    have h1 := norm_nonneg (d.ν a)
    have h2 : 0 ≤ 1 / d.y a := one_div_nonneg.mpr (hy0 a).le
    linarith
  -- the pencils of `H` and `H + Δ`
  set P := fieldPencil H E d.β d.ν with hPdef
  have hPu : IsUnit P.det := hroot.1
  have hPb : fieldPencil (H + Δ) E d.β d.ν = P + Δ := by
    rw [hPdef, fieldPencil, fieldPencil]
    abel
  have hHΔ : RealSym (H + Δ) :=
    ⟨hH.1.add hPrs.1, fun a c => by simp [hH.2 a c, hPrs.2 a c]⟩
  have hPbu : IsUnit (P + Δ).det := by
    rw [← hPb]
    exact (pencil_inv_le (E := E) hHΔ hβ (Real.exp_pos _) hylow).1
  have hGinv : d.G⁻¹ = P := by rw [hG, nonsing_inv_nonsing_inv P hPu]
  set Gb := gB d Δ with hGbdef
  have hGb : Gb = (P + Δ)⁻¹ := by rw [hGbdef, gB, hGinv]
  have hGbmul : (P + Δ) * Gb = 1 := by rw [hGb, mul_nonsing_inv _ hPbu]
  have hsB : sB d Δ = Δ - Δ * Gb * Δ := by
    have h1 : 1 + d.G * Δ = d.G * (P + Δ) := by
      rw [mul_add, hG, nonsing_inv_mul P hPu]
    have h2 : (1 + d.G * Δ)⁻¹ = Gb * P := by
      rw [h1, Matrix.mul_inv_rev, hGinv, hGb]
    have h3 : Gb * P = 1 - Gb * Δ := by
      have h4 : Gb * (P + Δ) = 1 := by rw [hGb, nonsing_inv_mul _ hPbu]
      rw [mul_add] at h4
      exact eq_sub_of_add_eq h4
    rw [sB, h2, h3, mul_sub, mul_one, mul_assoc]
  -- the subspace `ran Δ`
  set V := LinearMap.range (toEuclideanLin Δ) with hVdef
  have hVmem : ∀ v ∈ V, ∃ u : Site l → ℂ, v.ofLp = Δ *ᵥ u := by
    rintro v ⟨u, rfl⟩
    exact ⟨u.ofLp, rfl⟩
  have hVsupp : ∀ v ∈ V, ∀ a ∉ S, v.ofLp a = 0 := by
    intro v hv a ha
    obtain ⟨u, hu⟩ := hVmem v hv
    rw [hu]
    exact Finset.sum_eq_zero fun c _ => by
      change Δ a c * u c = 0
      rw [hPsupp a c (Or.inl ha), zero_mul]
  have hmemV : ∀ u : Site l → ℂ, WithLp.toLp 2 (Δ *ᵥ u) ∈ V := fun u =>
    ⟨WithLp.toLp 2 u, rfl⟩
  set A := toEuclideanLin (Rmat d * d.G) with hAdef
  have hAim : ∀ u : Site l → ℂ,
      l2sq ((Rmat d * d.G) *ᵥ u) = (star u ⬝ᵥ (d.G *ᵥ u)).im := fun u => by
    have h := (defs_im_form (E := E) hH.1 hβ.le hPu (fun a => (hy0 a).le) u).2
    rw [hG]
    exact h
  have hbN : ∀ u : EuclideanSpace ℂ (Site l),
      bNorm d ε u.ofLp = Real.sqrt (‖A u‖ ^ 2 + ε * ‖u‖ ^ 2) := fun u => by
    rw [bNorm, bNormSq, hAdef, defs_norm_sq, defs_norm_sq', hAim]
  -- the scalar rows
  set σ := Kpol + Kpol ^ 2 * Real.exp (5 * τ * T) with hσdef
  set β2 := Kpol * Real.exp (α * T) + ε with hβ2def
  have hK0 : 0 < Kpol := by linarith
  have hσ0 : 0 ≤ σ := by positivity
  have hβ20 : 0 ≤ β2 := by positivity
  have hK4 : (4 * Kpol) ^ 4 ≤ Real.exp (τ * T) := by
    have h : (4 * Kpol) ^ 4 = Real.exp ((4 : ℕ) * Real.log (4 * Kpol)) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
    rw [h]
    exact Real.exp_le_exp.mpr (by exact_mod_cast hKT)
  have hσle : σ ≤ Real.exp (6 * τ * T) := by
    have h1 : Kpol ≤ Kpol ^ 2 * Real.exp (5 * τ * T) := by
      have h2 : 1 ≤ Real.exp (5 * τ * T) := Real.one_le_exp (by positivity)
      calc Kpol ≤ Kpol ^ 2 := by nlinarith
        _ ≤ Kpol ^ 2 * Real.exp (5 * τ * T) := le_mul_of_one_le_right (by positivity) h2
    have h3 : 2 * Kpol ^ 2 ≤ Real.exp (τ * T) := by
      refine le_trans ?_ hK4
      have h4 : 1 ≤ Kpol ^ 2 := one_le_pow₀ hK
      have h5 : (4 * Kpol) ^ 4 = 256 * (Kpol ^ 2 * Kpol ^ 2) := by ring
      rw [h5]
      nlinarith
    calc σ ≤ 2 * Kpol ^ 2 * Real.exp (5 * τ * T) := by rw [hσdef]; linarith
      _ ≤ Real.exp (τ * T) * Real.exp (5 * τ * T) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (6 * τ * T) := by rw [← Real.exp_add]; congr 1; ring
  have hβ2le : β2 ≤ 2 * Kpol * Real.exp (α * T) := by
    have h1 : 1 ≤ Real.exp (α * T) := Real.one_le_exp (mul_nonneg hα.le hT)
    have h2 : 1 ≤ Kpol * Real.exp (α * T) := one_le_mul_of_one_le_of_one_le hK h1
    rw [hβ2def]
    linarith
  have hmain : 4 * Kpol ^ 3 * (ε * Real.exp (α * T) * Real.exp (6 * τ * T) ^ 2) ≤ 1 := by
    have h1 : 4 * Kpol ^ 3 ≤ Real.exp (τ * T) := by
      refine le_trans ?_ hK4
      have h2 : Kpol ^ 3 ≤ Kpol ^ 4 := pow_le_pow_right₀ hK (by norm_num)
      have h3 : (4 * Kpol) ^ 4 = 256 * Kpol ^ 4 := by ring
      have h4 : (0 : ℝ) ≤ Kpol ^ 3 := by positivity
      rw [h3]
      linarith
    have h5 : ε * Real.exp (α * T) * Real.exp (6 * τ * T) ^ 2 =
        Real.exp (-(b * T) + α * T + 12 * τ * T) := by
      rw [hεdef, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h5]
    refine le_trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) ?_
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have h6 : 13 * τ + α - b ≤ 0 := by linarith
    have h7 := mul_nonpos_of_nonpos_of_nonneg h6 hT
    linarith
  have hεσ : ε * σ ^ 2 * β2 ≤ 2 := by
    have h1 : ε * σ ^ 2 * β2 ≤
        ε * Real.exp (6 * τ * T) ^ 2 * (2 * Kpol * Real.exp (α * T)) := by
      gcongr
    have h2 : Kpol ≤ 4 * Kpol ^ 3 := by
      have : Kpol ≤ Kpol ^ 3 := le_self_pow₀ hK (by norm_num)
      have h3 : (0 : ℝ) ≤ Kpol ^ 3 := by positivity
      linarith
    have h4 := mul_le_mul_of_nonneg_right h2
      (show 0 ≤ ε * Real.exp (α * T) * Real.exp (6 * τ * T) ^ 2 by positivity)
    nlinarith
  have hM2 : ((M : ℝ) * ε) ^ 2 ≤ ε := by
    have hMe : (M : ℝ) ≤ Real.exp (b / 8 * T) := by
      rcases Nat.eq_zero_or_pos M with h | h
      · rw [h, Nat.cast_zero]
        exact (Real.exp_pos _).le
      · exact (Real.log_le_iff_le_exp (by exact_mod_cast h)).mp hMT
    have h1 : (M : ℝ) ^ 2 * ε ≤ 1 := by
      calc (M : ℝ) ^ 2 * ε ≤ Real.exp (b / 8 * T) ^ 2 * ε := by gcongr
        _ = Real.exp (b / 8 * T + b / 8 * T + -(b * T)) := by
            rw [hεdef, sq, ← Real.exp_add, ← Real.exp_add]
        _ ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith
    calc ((M : ℝ) * ε) ^ 2 = ((M : ℝ) ^ 2 * ε) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h1 hε0.le
      _ = ε := one_mul _
  -- the norm of `S_b`
  have hΔ : ∀ u : EuclideanSpace ℂ (Site l), ‖toEuclideanLin Δ u‖ ≤ Kpol * ‖u‖ := fun u => by
    refine (defs_op htΔ ht0 u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    linarith
  set Pi' := projOn (insert x S) with hPi
  have hsand : Δ * Gb * Δ = Δ * (Pi' * Gb * Pi') * Δ := by
    have h1 : Δ * Pi' = Δ := by
      ext a c
      rw [hPi, projOn, mul_diagonal]
      split_ifs with h
      · rw [mul_one]
      · rw [hPsupp a c (Or.inr fun hc => h (Finset.mem_insert_of_mem hc)), zero_mul]
    have h2 : Pi' * Δ = Δ := by
      ext a c
      rw [hPi, projOn, diagonal_mul]
      split_ifs with h
      · rw [one_mul]
      · rw [hPsupp a c (Or.inl fun hc => h (Finset.mem_insert_of_mem hc)), mul_zero]
    calc Δ * Gb * Δ = (Δ * Pi') * Gb * (Pi' * Δ) := by rw [h1, h2]
      _ = Δ * (Pi' * Gb * Pi') * Δ := by simp only [mul_assoc]
  have hSb : ∀ v : EuclideanSpace ℂ (Site l), ‖toEuclideanLin (sB d Δ) v‖ ≤ σ * ‖v‖ := fun v => by
    have hsplit : toEuclideanLin (sB d Δ) v = toEuclideanLin Δ v -
        toEuclideanLin Δ (toEuclideanLin (Pi' * Gb * Pi') (toEuclideanLin Δ v)) := by
      rw [hsB, hsand]
      apply WithLp.ofLp_injective
      change (Δ - Δ * (Pi' * Gb * Pi') * Δ) *ᵥ v.ofLp =
        Δ *ᵥ v.ofLp - Δ *ᵥ ((Pi' * Gb * Pi') *ᵥ (Δ *ᵥ v.ofLp))
      rw [sub_mulVec, mulVec_mulVec, mulVec_mulVec]
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hΔ v
    have h2 := hΔ (toEuclideanLin (Pi' * Gb * Pi') (toEuclideanLin Δ v))
    have h3 := defs_op hI.1 (Real.exp_pos _).le (toEuclideanLin Δ v)
    have h4 : ‖toEuclideanLin Δ (toEuclideanLin (Pi' * Gb * Pi') (toEuclideanLin Δ v))‖ ≤
        Kpol * (Real.exp (5 * τ * T) * (Kpol * ‖v‖)) :=
      h2.trans (mul_le_mul_of_nonneg_left
        (h3.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)) hK0.le)
    calc _ ≤ Kpol * ‖v‖ + Kpol * (Real.exp (5 * τ * T) * (Kpol * ‖v‖)) := add_le_add h1 h4
      _ = σ * ‖v‖ := by rw [hσdef]; ring
  -- the upper bound of the regularized form on `ran Δ`
  have hup : ∀ v ∈ V, ‖A v‖ ^ 2 + ε * ‖v‖ ^ 2 ≤ β2 * ‖v‖ ^ 2 := by
    intro v hv
    have hsupp := hVsupp v hv
    have h1 : ‖A v‖ ^ 2 ≤ Kpol * Real.exp (α * T) * ‖v‖ ^ 2 := by
      rw [hAdef, defs_norm_sq, hAim]
      have h2 : (star v.ofLp ⬝ᵥ (d.G *ᵥ v.ofLp)).im ≤
          Real.exp (α * T) * (∑ a, ‖v.ofLp a‖) ^ 2 := by
        refine (Complex.im_le_norm _).trans ((norm_sum_le _ _).trans ?_)
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul, Pi.star_apply, norm_star, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hGab a c) (norm_nonneg _)
      have h3 : (∑ a, ‖v.ofLp a‖) ^ 2 ≤ Kpol * ‖v‖ ^ 2 := by
        have h4 : ∑ a, ‖v.ofLp a‖ = ∑ a ∈ S, ‖v.ofLp a‖ :=
          (Finset.sum_subset (Finset.subset_univ S) fun a _ ha => by
            rw [hsupp a ha, norm_zero]).symm
        rw [h4, defs_norm_sq']
        refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (by linarith) ?_
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) hK0.le)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun _ _ _ => sq_nonneg _
      calc _ ≤ Real.exp (α * T) * (∑ a, ‖v.ofLp a‖) ^ 2 := h2
        _ ≤ Real.exp (α * T) * (Kpol * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = Kpol * Real.exp (α * T) * ‖v‖ ^ 2 := by ring
    rw [hβ2def]
    linarith
  -- the eigenbasis of `RG` on `ran Δ`
  set T' : V →ₗ[ℂ] EuclideanSpace ℂ (Site l) := A ∘ₗ V.subtype with hT'
  set bs := T'.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl with hbs
  have hexp : ∀ w : V, ‖T' w‖ ^ 2 =
      ∑ j : Fin (Module.finrank ℂ V), T'.singularValues j ^ 2 * ‖bs.repr w j‖ ^ 2 :=
    fun w => TwoGauss.singularValues_norm_sq_apply T' w
  have hpars : ∀ w : V, ‖w‖ ^ 2 = ∑ j, ‖bs.repr w j‖ ^ 2 := fun w => by
    rw [← bs.repr.norm_map, EuclideanSpace.norm_sq_eq]
  have hbs1 : ∀ i, ‖(bs i : EuclideanSpace ℂ (Site l))‖ = 1 := fun i => bs.orthonormal.1 i
  have hsq : ∀ i, ‖A (bs i : EuclideanSpace ℂ (Site l))‖ ^ 2 = T'.singularValues i ^ 2 :=
    fun i => by
      have h := hexp (bs i)
      rw [Finset.sum_eq_single i] at h
      · rw [bs.repr_self, PiLp.single_apply, ite_eq_left rfl, norm_one, one_pow,
          mul_one] at h
        exact h
      · intro j _ hji
        rw [bs.repr_self, PiLp.single_apply, ite_eq_right hji, norm_zero]
        ring
      · exact fun h => absurd (Finset.mem_univ i) h
  -- at most `M(n − 1)` directions lie above the threshold
  have hpiece : ∀ c, ∃ W : Submodule ℂ (EuclideanSpace ℂ (Site l)),
      Module.finrank ℂ (EuclideanSpace ℂ (Site l)) ≤ Module.finrank ℂ W + (n - 1) ∧
        ∀ v ∈ W, ‖toEuclideanLin (Rmat d * d.G * projOn (Sp c)) v‖ ≤ ε * ‖v‖ := fun c => by
    obtain ⟨W, h1, h2⟩ := TwoGauss.singularValues_exists_le
      (toEuclideanLin (Rmat d * d.G * projOn (Sp c))) (n - 1)
    exact ⟨W, h1, fun v hv => (h2 v hv).trans (mul_le_mul_of_nonneg_right (hs c) (norm_nonneg _))⟩
  choose W hWdim hWle using hpiece
  have hsmallv : ∀ v : V, (∀ c, (v : EuclideanSpace ℂ (Site l)) ∈ W c) →
      ‖T' v‖ ≤ (M : ℝ) * ε * ‖v‖ := by
    intro v hv
    have hdec : (v : EuclideanSpace ℂ (Site l)).ofLp =
        ∑ c, projOn (Sp c) *ᵥ (v : EuclideanSpace ℂ (Site l)).ofLp := by
      funext a
      rw [Finset.sum_apply]
      simp only [projOn, mulVec_diagonal, ite_mul, one_mul, zero_mul]
      by_cases ha : a ∈ S
      · rw [hS, Finset.mem_biUnion] at ha
        obtain ⟨c, -, hc⟩ := ha
        rw [Finset.sum_eq_single c, ite_eq_left hc]
        · exact fun c' _ hc' =>
            ite_eq_right fun h => Finset.disjoint_left.mp (hdis c' c hc') h hc
        · exact fun h => absurd (Finset.mem_univ c) h
      · rw [hVsupp _ v.property a ha]
        exact (Finset.sum_eq_zero fun c _ => ite_self _).symm
    have hAv : T' v = ∑ c, toEuclideanLin (Rmat d * d.G * projOn (Sp c)) v := by
      apply WithLp.ofLp_injective
      rw [WithLp.ofLp_sum]
      change (Rmat d * d.G) *ᵥ (v : EuclideanSpace ℂ (Site l)).ofLp =
        ∑ c, (Rmat d * d.G * projOn (Sp c)) *ᵥ (v : EuclideanSpace ℂ (Site l)).ofLp
      conv_lhs => rw [hdec]
      rw [mulVec_sum]
      simp only [mulVec_mulVec]
    rw [hAv]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ => hWle c _ (hv c)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    rfl
  have hsv : ∀ i : Fin (Module.finrank ℂ V), M * (n - 1) ≤ (i : ℕ) →
      T'.singularValues i ^ 2 ≤ ε := fun i hi => by
    have h := defs_count T' W hWdim hsmallv hi i.isLt
    exact (pow_le_pow_left₀ (T'.singularValues_nonneg _) h 2).trans hM2
  have hdim : (Module.finrank ℂ V : ℝ) ≤ Kpol := by
    classical
    have h1 : V ≤ Submodule.span ℂ
        (S.image fun a => EuclideanSpace.single a (1 : ℂ) : Set (EuclideanSpace ℂ (Site l))) := by
      intro v hv
      have h2 : v = ∑ a ∈ S, v.ofLp a • EuclideanSpace.single a (1 : ℂ) := by
        apply WithLp.ofLp_injective
        rw [WithLp.ofLp_sum]
        funext c
        rw [Finset.sum_apply]
        simp only [WithLp.ofLp_smul, PiLp.ofLp_single, Pi.smul_apply, Pi.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
        split_ifs with hc
        · rfl
        · exact hVsupp v hv c hc
      rw [h2]
      refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [Finset.coe_image]
      exact ⟨a, ha, rfl⟩
    have h3 : Module.finrank ℂ V ≤ S.card :=
      (Submodule.finrank_mono h1).trans
        ((finrank_span_finset_le_card _).trans Finset.card_image_le)
    have h4 : (Module.finrank ℂ V : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h3
    linarith
  -- the duality
  intro M' hM'
  have hperp : ∀ z : EuclideanSpace ℂ (Site l), z ∈ Vᗮ → (M' * sB d Δ) *ᵥ z.ofLp = 0 := by
    intro z hz
    have h1 : toEuclideanLin Δ z = 0 := by
      have hsym := isSymmetric_toEuclideanLin_iff.mpr hPrs.1
      have h2 := Submodule.inner_right_of_mem_orthogonal
        (show toEuclideanLin Δ (toEuclideanLin Δ z) ∈ V from ⟨_, rfl⟩) hz
      rw [hsym] at h2
      exact inner_self_eq_zero.mp h2
    have h3 : Δ *ᵥ z.ofLp = 0 := congrArg WithLp.ofLp h1
    rw [← mulVec_mulVec, hsB, sub_mulVec, ← mulVec_mulVec z.ofLp (Δ * Gb) Δ, h3, mulVec_zero,
      sub_zero, mulVec_zero]
  set δ := Real.sqrt (2 * ε * β2) * σ with hδdef
  have hδ0 : 0 ≤ δ := mul_nonneg (Real.sqrt_nonneg _) hσ0
  have hKδ : Kpol * δ ≤ 1 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_one ?_
    rw [hδdef, mul_pow, mul_pow, Real.sq_sqrt (by positivity), one_pow]
    have h1 : Kpol ^ 2 * (2 * ε * β2 * σ ^ 2) ≤
        Kpol ^ 2 * (2 * ε * (2 * Kpol * Real.exp (α * T)) * Real.exp (6 * τ * T) ^ 2) := by
      gcongr
    refine h1.trans (le_trans (le_of_eq ?_) hmain)
    ring
  have hterm : ∀ i : Fin (Module.finrank ℂ V),
      ‖star (bs i : EuclideanSpace ℂ (Site l)).ofLp ⬝ᵥ
        ((M' * sB d Δ) *ᵥ (bs i : EuclideanSpace ℂ (Site l)).ofLp)‖ ≤
        (if (i : ℕ) < M * (n - 1) then 2 else 0) + δ := by
    intro i
    set v : EuclideanSpace ℂ (Site l) := (bs i : EuclideanSpace ℂ (Site l)) with hv
    set η := toEuclideanLin (sB d Δ) v with hη
    have hvV : v ∈ V := (bs i).property
    have hηV : η ∈ V := by
      have h : η = WithLp.toLp 2 (Δ *ᵥ (v.ofLp - (Gb * Δ) *ᵥ v.ofLp)) := by
        apply WithLp.ofLp_injective
        change sB d Δ *ᵥ v.ofLp = Δ *ᵥ (v.ofLp - (Gb * Δ) *ᵥ v.ofLp)
        rw [hsB, sub_mulVec, mulVec_sub, mulVec_mulVec, ← mul_assoc]
      rw [h]
      exact hmemV _
    have hηn : ‖η‖ ≤ σ := by
      have h := hSb v
      rw [← hη, hbs1 i, mul_one] at h
      exact h
    have hbound : ‖star v.ofLp ⬝ᵥ ((M' * sB d Δ) *ᵥ v.ofLp)‖ ≤
        bNorm d ε η.ofLp * bNorm d ε v.ofLp := by
      obtain ⟨u, hu⟩ := hVmem η hηV
      obtain ⟨w, hw⟩ := hVmem v hvV
      have h := hM' u w
      rw [← hu, ← hw] at h
      rw [← mulVec_mulVec]
      exact h
    set s := T'.singularValues i with hsdef
    have hbv : bNorm d ε v.ofLp = Real.sqrt (s ^ 2 + ε) := by
      rw [hbN, hv, hsq i, hbs1 i, one_pow, mul_one]
    rw [hbN η, hbv] at hbound
    set t2 := ‖A η‖ ^ 2 + ε * ‖η‖ ^ 2 with ht2
    have ht20 : 0 ≤ t2 := by positivity
    have hup2 : s ^ 2 + ε ≤ β2 := by
      have h := hup v hvV
      rw [hv, hsq i, hbs1 i, one_pow, mul_one, mul_one] at h
      exact h
    split_ifs with hi
    · -- the directions above the threshold
      set η' : V := ⟨η, hηV⟩ with hη'
      set c := bs.repr η' i with hc
      have hcinner : c = star v.ofLp ⬝ᵥ η.ofLp := by
        rw [hc, bs.repr_apply_apply, Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct_comm]
      have hge : (s ^ 2 + ε) * ‖c‖ ^ 2 ≤ t2 := by
        have h1 : t2 = ∑ j : Fin (Module.finrank ℂ V),
            (T'.singularValues j ^ 2 + ε) * ‖bs.repr η' j‖ ^ 2 := by
          have h2 : ‖A η‖ ^ 2 = ‖T' η'‖ ^ 2 := rfl
          have h3 : ‖η‖ ^ 2 = ‖η'‖ ^ 2 := rfl
          rw [ht2, h2, h3, hexp, hpars, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1]
        exact Finset.single_le_sum
          (f := fun j : Fin (Module.finrank ℂ V) =>
            (T'.singularValues j ^ 2 + ε) * ‖bs.repr η' j‖ ^ 2)
          (fun j _ => by positivity) (Finset.mem_univ i)
      have hAη : ‖A η‖ ^ 2 ≤ ‖c‖ := by
        have h1 : ‖A η‖ ^ 2 = -(star v.ofLp ⬝ᵥ η.ofLp).im := by
          set z := (Gb * Δ) *ᵥ v.ofLp with hz
          have hηz : η.ofLp = Δ *ᵥ v.ofLp - Δ *ᵥ z := by
            change sB d Δ *ᵥ v.ofLp = _
            rw [hsB, sub_mulVec, hz, mulVec_mulVec, mul_assoc]
          have hPz : (P + Δ) *ᵥ z = Δ *ᵥ v.ofLp := by
            rw [hz, mulVec_mulVec, ← mul_assoc, hGbmul, one_mul]
          have hPz' : P *ᵥ z = η.ofLp := by
            rw [hηz, ← hPz, add_mulVec, add_sub_cancel_right]
          have hzG : z = d.G *ᵥ η.ofLp := by
            rw [← hPz', mulVec_mulVec, hG, nonsing_inv_mul P hPu, one_mulVec]
          have hreal : (star v.ofLp ⬝ᵥ (Δ *ᵥ v.ofLp)).im = 0 := by
            simpa using hPrs.1.im_star_dotProduct_mulVec_self v.ofLp
          have hzΔ : (star z ⬝ᵥ (Δ *ᵥ z)).im = 0 := by
            simpa using hPrs.1.im_star_dotProduct_mulVec_self z
          have hvz : (star v.ofLp ⬝ᵥ (Δ *ᵥ z)).im = -(star z ⬝ᵥ η.ofLp).im := by
            have h2 : star v.ofLp ⬝ᵥ (Δ *ᵥ z) = star ((P + Δ) *ᵥ z) ⬝ᵥ z := by
              rw [hPz, star_mulVec, hPrs.1.eq, dotProduct_mulVec]
            have h3 : star ((P + Δ) *ᵥ z) ⬝ᵥ z = star (star z ⬝ᵥ ((P + Δ) *ᵥ z)) :=
              (star_dotProduct _ _)
            rw [h2, h3, Complex.star_def, Complex.conj_im, add_mulVec, dotProduct_add,
              Complex.add_im, hzΔ, add_zero, hPz']
          have hzη : (star z ⬝ᵥ η.ofLp).im = -(star η.ofLp ⬝ᵥ (d.G *ᵥ η.ofLp)).im := by
            have h2 : star z ⬝ᵥ η.ofLp = star (star η.ofLp ⬝ᵥ z) := star_dotProduct _ _
            rw [h2, Complex.star_def, Complex.conj_im, ← hzG]
          rw [hAdef, defs_norm_sq, hAim]
          have h4 : (star v.ofLp ⬝ᵥ η.ofLp).im = (star v.ofLp ⬝ᵥ (Δ *ᵥ v.ofLp)).im -
              (star v.ofLp ⬝ᵥ (Δ *ᵥ z)).im := by
            rw [hηz, dotProduct_sub, Complex.sub_im]
          rw [h4, hreal, hvz, hzη]
          ring
        rw [h1, hcinner]
        exact (neg_le_abs _).trans (Complex.abs_im_le_norm _)
      set r := Real.sqrt (s ^ 2 + ε) * Real.sqrt t2 with hr
      have hlam0 : 0 ≤ s ^ 2 + ε := by positivity
      have hr0 : 0 ≤ r := by positivity
      have hrsq : r ^ 2 = (s ^ 2 + ε) * t2 := by
        rw [hr, mul_pow, Real.sq_sqrt hlam0, Real.sq_sqrt ht20]
      have hlc : (s ^ 2 + ε) * ‖c‖ ≤ r := by
        refine le_of_pow_le_pow_left₀ two_ne_zero hr0 ?_
        rw [hrsq, mul_pow, sq (s ^ 2 + ε), mul_assoc]
        exact mul_le_mul_of_nonneg_left hge hlam0
      have hquad : r ^ 2 ≤ r + 2 := by
        have h1 : (s ^ 2 + ε) * (ε * ‖η‖ ^ 2) ≤ ε * σ ^ 2 * β2 := by
          have h2 : ‖η‖ ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hηn 2
          calc (s ^ 2 + ε) * (ε * ‖η‖ ^ 2) ≤ β2 * (ε * σ ^ 2) :=
                mul_le_mul hup2 (mul_le_mul_of_nonneg_left h2 hε0.le) (by positivity) hβ20
            _ = ε * σ ^ 2 * β2 := by ring
        have h3 := mul_le_mul_of_nonneg_left hAη hlam0
        have h4 : (s ^ 2 + ε) * t2 =
            (s ^ 2 + ε) * ‖A η‖ ^ 2 + (s ^ 2 + ε) * (ε * ‖η‖ ^ 2) := by
          rw [ht2]
          ring
        linarith
      have hr2 : r ≤ 2 := by nlinarith
      have h5 : ‖star v.ofLp ⬝ᵥ ((M' * sB d Δ) *ᵥ v.ofLp)‖ ≤ r := by
        rw [hr, mul_comm]
        exact hbound
      linarith
    · -- the small directions
      rw [zero_add]
      have hsmall : s ^ 2 ≤ ε := hsv i (not_lt.mp hi)
      have h1 : t2 ≤ β2 * σ ^ 2 :=
        (hup η hηV).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hηn 2) hβ20)
      refine hbound.trans ?_
      calc Real.sqrt t2 * Real.sqrt (s ^ 2 + ε)
          ≤ Real.sqrt (β2 * σ ^ 2) * Real.sqrt (2 * ε) :=
            mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt (by linarith))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = δ := by
            rw [hδdef, Real.sqrt_mul hβ20, Real.sqrt_sq hσ0,
              Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * ε)]
            ring
  rw [defs_trace bs _ hperp]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hbig : (∑ i : Fin (Module.finrank ℂ V), if (i : ℕ) < M * (n - 1) then (2 : ℝ) else 0) ≤
      2 * M * n := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have h1 : (Finset.univ.filter fun i : Fin (Module.finrank ℂ V) =>
        (i : ℕ) < M * (n - 1)).card ≤ M * n := by
      refine le_trans ?_ (Nat.mul_le_mul_left M (Nat.sub_le n 1))
      refine (Finset.card_le_card_of_injOn (t := Finset.range (M * (n - 1)))
        (fun i : Fin (Module.finrank ℂ V) => (i : ℕ))
        (fun i hi => ?_) Fin.val_injective.injOn).trans (Finset.card_range _).le
      simpa using hi
    have h2 : ((Finset.univ.filter fun i : Fin (Module.finrank ℂ V) =>
        (i : ℕ) < M * (n - 1)).card : ℝ) ≤ (M : ℝ) * n := by exact_mod_cast h1
    linarith
  have hsm : (Module.finrank ℂ V : ℝ) * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hdim hδ0).trans hKδ
  linarith

/-- The hypotheses of §10.2.1 with the rank charge replaced by the singular values on the support
of the change of each cell (§30.3), one support being a union of `M` disjoint pieces. -/
def TransferHypResp {l : ℕ} [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
    (cg : Spatial.CellGrid l) (Δall : Matrix (Site l) (Site l) ℂ)
    (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
    (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (κm κp clo chi : ℝ) (k : ℕ) (S : ℕ → ℝ)
    (q Hn An b τ α T Kpol : ℝ) (M n : ℕ) : Prop :=
  RealSym H ∧ IsPositiveRoot H E d.β d.ν ∧ d.G = (fieldPencil H E d.β d.ν)⁻¹ ∧ 0 < d.m ∧
    d.β = Real.exp (-T) / d.m ∧ cg.Comparable κm κp (ellOf d) ∧
    (∀ I, clo ≤ cg.cellMass d.mass I ∧ cg.cellMass d.mass I ≤ chi) ∧
    PreReturn d cg q (Real.exp (α * T)) Hn An (4 * k) ∧
    RealSym Δall ∧ HopRange H Kpol ∧ HopRange Δall Kpol ∧
    (∀ I, IsPatch (Δc I) (Sc I) Kpol ∧ HopRange (Δc I) Kpol ∧
      ∃ Sp : Fin M → Finset (Site l), Sc I = Finset.univ.biUnion Sp ∧
        (∀ c c', c ≠ c' → Disjoint (Sp c) (Sp c')) ∧
        ∀ c, SingLe d (Sp c) n (Real.exp (-(b * T)))) ∧
    (∀ I x z, (∃ u ∈ cellSet cg I, (torusDist x u : ℝ) ≤ Real.exp (4 * T)) →
      Δall x z = Δc I x z) ∧
    ∀ x, SourceBoundOn d (srcSpace (Δc (cg.cell x)) x) (Real.exp (-(b * T))) (k + 10) S ∧
      InverseTests d (Δc (cg.cell x)) (Sc (cg.cell x)) x (Real.exp (5 * τ * T))
        (Real.exp (-(2 * τ * T)))

/-- §30.3: the hypothesis `TransferHyp` with `κ = 2Mn + 1`, from (30.10) [low:E:10]. -/
theorem transferHyp_of_resp {l : ℕ} [NeZero l] {H Δall : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} {cg : Spatial.CellGrid l}
    {Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ}
    {Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)} {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ}
    {q Hn An b τ α T Kpol : ℝ} {M n : ℕ} (hclo : 0 < clo)
    (h : TransferHypResp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T Kpol M n)
    (hn : 1 ≤ n) (hK : 1 ≤ Kpol) (hT : 0 ≤ T) (hb : 0 < b) (hb1 : b ≤ 1 / 200) (hτ : 0 < τ)
    (hτb : τ ≤ b / 200) (hα : 0 < α) (hατ : α ≤ τ / 100)
    (hKT : 4 * Real.log (4 * Kpol) ≤ τ * T) (hMT : Real.log M ≤ b / 8 * T) :
    TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T Kpol (2 * M * n + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun I => ?_, h13, h14⟩
  obtain ⟨g1, g2, Sp, g3, g4, g5⟩ := h12 I
  refine ⟨g1, g2, ?_⟩
  -- a cell with positive mass has a site
  obtain ⟨x, rfl⟩ : ∃ x, cg.cell x = I := by
    by_contra hcon
    push Not at hcon
    have h0 : cg.cellMass d.mass I = 0 := by
      unfold Spatial.CellGrid.cellMass
      exact Finset.sum_eq_zero fun a _ => ite_eq_right (hcon a)
    linarith [(h7 I).1]
  have hβ : 0 < d.β := by rw [h5]; positivity
  exact resp_charge ⟨h1, h4, hβ, h2, h3⟩ hK g1 hn Sp g3 g4 hT hb hb1 hτ hτb hα hατ hKT hMT h8.2.1
    (h14 x).2 g5

end Anderson2D.Resp
