module

public import Anderson2D.Return.PathDet
public import Anderson2D.Flow.BaseRoot
public import Anderson2D.Flow.Entrance
public import Anderson2D.Spatial.Action
public import Anderson2D.Host.Form
public import Anderson2D.Warm.Wide
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The data of the deterministic transfer of §10.2

The objects of §10.2.1 and §10.2.2 (the source norm, the chord coordinates, the grid and local
norms, the pre-return conditions (10.7), patches, the scattering matrices, the source bound
(10.8), the inverse tests, the charge, the hypotheses and conclusions of the transfer), the
exponent rows of the transfer, the frozen-inverse bound, the identity of the grid scale and the
reverse triangle inequality in `ℓ⁴` used for the kept space.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Return

section Objects

variable {l : ℕ} [NeZero l]

/-- The diagonal matrix of a real field. -/
def diagR (f : Site l → ℝ) : Matrix (Site l) (Site l) ℂ := diagonal fun a => ((f a : ℝ) : ℂ)

/-- `K_xz = β|G_xz|²` of §10.2.1. -/
def kMat (d : RespData l) : Matrix (Site l) (Site l) ℂ :=
  of fun x z => ((d.β * ‖d.G x z‖ ^ 2 : ℝ) : ℂ)

/-- The regularized source norm `‖ξ‖²_𝓑 = ξ*(Im G)ξ + reg‖ξ‖²`; at a return
`reg = e^{−bT}` (§10.2.1). -/
def bNormSq (d : RespData l) (reg : ℝ) (ξ : Site l → ℂ) : ℝ :=
  (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im + reg * l2sq ξ

/-- `‖ξ‖_𝓑`. -/
def bNorm (d : RespData l) (reg : ℝ) (ξ : Site l → ℂ) : ℝ := Real.sqrt (bNormSq d reg ξ)

/-- The four chord coordinates, the real and imaginary parts of
`(L/(2πℓ)) exp(2πi x_j/L)`, `j = 1, 2` (§10.2.1). -/
def chord (ℓ : ℝ) (i : Fin 4) (x : Site l) : ℝ :=
  (l : ℝ) / (2 * Real.pi * ℓ) *
    ![Real.cos (2 * Real.pi * (x.1.val : ℝ) / l), Real.sin (2 * Real.pi * (x.1.val : ℝ) / l),
      Real.cos (2 * Real.pi * (x.2.val : ℝ) / l), Real.sin (2 * Real.pi * (x.2.val : ℝ) / l)] i

/-- The commutator `∂A = diag(w) A − A diag(w)`. -/
def der (w : Site l → ℝ) (A : Matrix (Site l) (Site l) ℂ) : Matrix (Site l) (Site l) ℂ :=
  diagR w * A - A * diagR w

/-- `∂^j A`. -/
def derIter (w : Site l → ℝ) (j : ℕ) (A : Matrix (Site l) (Site l) ℂ) :
    Matrix (Site l) (Site l) ℂ :=
  (der w)^[j] A

/-- The coordinate projection `P_U`. -/
def projOn (U : Finset (Site l)) : Matrix (Site l) (Site l) ℂ :=
  diagonal fun a => if a ∈ U then 1 else 0

/-- `‖A‖_{s} ≤ t`, the grid norm of (10.7)'s preamble: every cell block `P_I A P_J` has
operator norm at most `t/(1 + dist_grid(I, J))^s`. -/
def GridNormLe (cg : CellGrid l) (s : ℝ) (A : Matrix (Site l) (Site l) ℂ) (t : ℝ) : Prop :=
  ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * A * projOn (Probe.cellSet cg J))
    (t / (1 + (Host.cellDist cg I J : ℝ)) ^ s)

/-- `‖f‖_loc = sup_I ‖1_I f‖₂ ≤ t`. -/
def LocLe (cg : CellGrid l) (f : Site l → ℂ) (t : ℝ) : Prop :=
  ∀ I, ∑ a ∈ Probe.cellSet cg I, ‖f a‖ ^ 2 ≤ t ^ 2

/-- `‖wt · Sx‖_{4,c} ≤ A‖x‖_{4/3,c}` for every `x` supported in `U`. -/
def WeightedOpLe (d : RespData l) (U : Finset (Site l)) (wt : Site l → ℝ)
    (S : Matrix (Site l) (Site l) ℂ) (A : ℝ) : Prop :=
  ∀ v : Site l → ℂ, (∀ a ∉ U, v a = 0) →
    wNorm 4 d.mass (fun a => (wt a : ℂ) * (S *ᵥ v) a) ≤ A * wNorm (4 / 3) d.mass v

/-- The pre-return bounds (10.7) at order `n`: gap `q`, entry cap `Z`
(`= e^{αT}`), `J₀ + J_{2n} ≤ H_n`, and the cell bounds (9.3) for `C` and `C*` with
constant `A_n`. -/
def PreReturn (d : RespData l) (cg : CellGrid l) (q Z Hn An : ℝ) (n : ℕ) : Prop :=
  OpNormLe (analyticQ d.G d.β) q ∧
    (∀ x x' z, ‖d.ν x‖ + 1 / d.y x + ‖d.G x' z‖ ≤ Z) ∧
    d.J 0 + d.J (2 * n) ≤ Hn ∧ CellWeighted d n An cg

/-- A patch of §10.2.1: `Δ = P_SΔP_S` real symmetric, `|S| + ‖Δ‖ ≤ K_pol`
(`K_pol = 𝔪^{C_pol}`). -/
def IsPatch (Δ : Matrix (Site l) (Site l) ℂ) (S : Finset (Site l)) (Kpol : ℝ) : Prop :=
  (∀ x z, (x ∉ S ∨ z ∉ S) → Δ x z = 0) ∧ RealSym Δ ∧
    ∃ t : ℝ, 0 ≤ t ∧ OpNormLe Δ t ∧ (S.card : ℝ) + t ≤ Kpol

/-- Polynomial range and absolute off-diagonal row sums (§10.2.1). -/
def HopRange (M : Matrix (Site l) (Site l) ℂ) (Kpol : ℝ) : Prop :=
  (∀ x z, Kpol < (torusDist x z : ℝ) → M x z = 0) ∧
    ∀ x, ∑ z ∈ Finset.univ.erase x, ‖M x z‖ ≤ Kpol

/-- `G^b = (G⁻¹ + Δ)⁻¹` (§10.2.1). -/
def gB (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) : Matrix (Site l) (Site l) ℂ :=
  (d.G⁻¹ + Δ)⁻¹

/-- `S_b = Δ(I + GΔ)⁻¹` (§10.2.2). -/
def sB (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) : Matrix (Site l) (Site l) ℂ :=
  Δ * (1 + d.G * Δ)⁻¹

/-- `𝒱_x = ran_ℂ Δ + ℂe_x`. -/
def srcSpace (Δ : Matrix (Site l) (Site l) ℂ) (x : Site l) : Set (Site l → ℂ) :=
  {ξ | ∃ (u : Site l → ℂ) (t : ℂ), ξ = Δ *ᵥ u + Pi.single x t}

/-- Source bounds on a space `V` through order `m₀` with regularizer `reg`: the shape of
(10.8); `G` and `G*` in the output line. -/
def SourceBoundOn (d : RespData l) (V : Set (Site l → ℂ)) (reg : ℝ) (m₀ : ℕ) (S : ℕ → ℝ) :
    Prop :=
  ∀ i : Fin 4, ∀ ξ ∈ V,
    (∀ j ≤ m₀, ∀ A ∈ ({d.G, d.Gᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      Real.sqrt (l2sq ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ ξ)) +
          wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ ξ) ≤
        S j * bNorm d reg ξ) ∧
    ∀ j, 1 ≤ j → j ≤ m₀ → ∀ ζ ∈ V,
      ‖star ζ ⬝ᵥ (derIter (chord (ellOf d) i) j d.G *ᵥ ξ)‖ ≤ S j * bNorm d reg ξ * bNorm d reg ζ

/-- The inverse tests of §10.2.1 at the site `x` with caps `t_hi`, `t_lo`
(`e^{5τT}`, `e^{−2τT}`). -/
def InverseTests (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (S : Finset (Site l))
    (x : Site l) (tHi tLo : ℝ) : Prop :=
  OpNormLe (projOn (insert x S) * gB d Δ * projOn (insert x S)) tHi ∧ tLo ≤ (gB d Δ x x).im

/-- The trace-norm charge `‖B_e S_b B_e‖₁ ≤ κ`, by duality with the operator norm on
`(ran Δ, ‖·‖_𝓑)`: `|tr(M S_b)| ≤ κ` for every `M` with `|ζ*Mξ| ≤ ‖ξ‖_𝓑‖ζ‖_𝓑` on `ran Δ`. -/
def ChargeLe (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (reg κ : ℝ) : Prop :=
  ∀ M : Matrix (Site l) (Site l) ℂ,
    (∀ u v : Site l → ℂ, ‖star (Δ *ᵥ v) ⬝ᵥ (M *ᵥ (Δ *ᵥ u))‖ ≤
      bNorm d reg (Δ *ᵥ u) * bNorm d reg (Δ *ᵥ v)) →
    ‖(M * sB d Δ).trace‖ ≤ κ

/-- The hypotheses of §10.2.1 at a return time `T`, order `k`, with patches `Δc I` on supports
`Sc I` per cell and the restored sum `Δall`. -/
def TransferHyp (H : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l) (cg : CellGrid l)
    (Δall : Matrix (Site l) (Site l) ℂ) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
    (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (κm κp clo chi : ℝ) (k : ℕ) (S : ℕ → ℝ)
    (q Hn An b τ α T Kpol κ : ℝ) : Prop :=
  RealSym H ∧ IsPositiveRoot H E d.β d.ν ∧ d.G = (fieldPencil H E d.β d.ν)⁻¹ ∧ 0 < d.m ∧
    d.β = Real.exp (-T) / d.m ∧ cg.Comparable κm κp (ellOf d) ∧
    (∀ I, clo ≤ cg.cellMass d.mass I ∧ cg.cellMass d.mass I ≤ chi) ∧
    PreReturn d cg q (Real.exp (α * T)) Hn An (4 * k) ∧
    RealSym Δall ∧ HopRange H Kpol ∧ HopRange Δall Kpol ∧
    (∀ I, IsPatch (Δc I) (Sc I) Kpol ∧ HopRange (Δc I) Kpol ∧
      ChargeLe d (Δc I) (Real.exp (-(b * T))) κ) ∧
    (∀ I x z, (∃ u ∈ Probe.cellSet cg I, (torusDist x u : ℝ) ≤ Real.exp (4 * T)) →
      Δall x z = Δc I x z) ∧
    ∀ x, SourceBoundOn d (srcSpace (Δc (cg.cell x)) x) (Real.exp (-(b * T))) (k + 10) S ∧
      InverseTests d (Δc (cg.cell x)) (Sc (cg.cell x)) x (Real.exp (5 * τ * T))
        (Real.exp (-(2 * τ * T)))

/-- The data of the restored matrix `H + Δall` at a field `ν'`, same `𝔪, β`. -/
def restored (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
    (ν' : Site l → ℂ) : RespData l :=
  ⟨d.m, d.β, (fieldPencil (H + Δall) E d.β ν')⁻¹, ν'⟩

/-- `G(d) = ((G^b)⁻¹ − √(𝔪β) diag(d))⁻¹` of §10.2.3. -/
def gField (d : RespData l) (Gb : Matrix (Site l) (Site l) ℂ) (dd : Site l → ℂ) :
    Matrix (Site l) (Site l) ℂ :=
  (Gb⁻¹ - ((Real.sqrt (d.m * d.β) : ℝ) : ℂ) • diagonal dd)⁻¹

/-- The correction map `𝓕(d) = √h (diag G(d) − ν)` of §10.2.3. -/
def corrMap (d : RespData l) (Gb : Matrix (Site l) (Site l) ℂ) (dd : Site l → ℂ) :
    Site l → ℂ :=
  fun x => ((Real.sqrt d.h : ℝ) : ℂ) * (gField d Gb dd x x - d.ν x)

/-- The conclusions (10.9)–(10.12) at the restored data `ds`,
with `ρ = κ/𝔪`, `D_j` the column constants, `A′_k`, the high-order tolerance `ε₁`. -/
def TransferConcl (cg : CellGrid l) (d ds : RespData l) (k : ℕ) (C ρ ρ₀ τ T : ℝ)
    (Dc : ℕ → ℝ) (Ak ε₁ : ℝ) : Prop :=
  LocLe cg (fun x => (Real.sqrt d.h : ℂ) * (ds.ν x - d.ν x)) (C * ρ) ∧
    GridNormLe cg (((k : ℝ) + 10) / 2) (analyticQ ds.G ds.β - analyticQ d.G d.β) (C * ρ) ∧
    GridNormLe cg (((k : ℝ) + 10) / 2) (kMat ds - kMat d) (C * ρ) ∧
    OpNormLe (analyticQ ds.G ds.β - analyticQ d.G d.β) (C * ρ) ∧
    (∀ I, ∑ a ∈ Probe.cellSet cg I, (Real.sqrt (ds.mass a) - Real.sqrt (d.mass a)) ^ 2 ≤
      (C * ρ) ^ 2) ∧
    (∀ x, ‖ds.ν x‖ + 1 / ds.y x ≤ Real.exp (7 * τ * T)) ∧
    (∀ (x₀ y₀ : ZMod l) (R : ℕ), ρ₀ * ellOf d ≤ R →
      Real.sqrt (∑ a ∈ sqrW x₀ y₀ R, ‖ds.ν a - d.ν a‖ ^ 2) ≤ C * ρ * R) ∧
    (∀ f : Site l → ℝ, |f ⬝ᵥ (ds.Lap *ᵥ f) -
        cg.jumpMap d.mass ds.mass f ⬝ᵥ (d.Lap *ᵥ cg.jumpMap d.mass ds.mass f)| ≤
      C * ρ * cg.form ds.mass f) ∧
    (∀ j ≤ k, ds.J (2 * j) ≤ 4 * (Dc j + 1) ^ 4) ∧
    (∀ U : Finset (Site l), U.Nonempty →
      WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.C Ak ∧
      WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.Cᴴ Ak) ∧
    Real.exp (-(2 * T)) ^ (16 * k) * ds.J (8 * k) ≤ ε₁ ∧
    ∀ U : Finset (Site l), U.Nonempty → ∀ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      WeightedOpLe ds U (fun a => (Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) S ε₁ ∧
      WeightedOpLe ds U (fun a => (1 + Real.exp (-(2 * T)) * Probe.rhoSet ds U a) ^ (4 * k)) S
        (2 * Ak + 1)

/-- The entry bound of (10.26): `log max(2, max(|ν|+1/y), max|G|) ≤ t`. -/
def LogCapLe (d : RespData l) (t : ℝ) : Prop :=
  ∀ x x' z, max 2 (max (‖d.ν x‖ + 1 / d.y x) ‖d.G x' z‖) ≤ Real.exp t

end Objects

section Helpers

variable {l : ℕ} [NeZero l]

/-- The fourth root of a fourth power of a nonnegative real. -/
private theorem transferData_root4 (x : ℝ) (hx : 0 ≤ x) : (x ^ 4) ^ (1 / 4 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Minkowski's inequality in `ℓ⁴` for nonnegative vectors, `a ≤ b + c` termwise. -/
private theorem transferData_minkowski4 {ι : Type*} [Fintype ι] (a b c : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (hab : ∀ i, a i ≤ b i + c i) :
    (∑ i, a i ^ 4) ^ (1 / 4 : ℝ) ≤ (∑ i, b i ^ 4) ^ (1 / 4 : ℝ) + (∑ i, c i ^ 4) ^ (1 / 4 : ℝ) := by
  have hM := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := b) (g := c) (p := 4)
    (by norm_num) (fun i _ => hb i) (fun i _ => hc i)
  simp only [Real.rpow_ofNat] at hM
  exact le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => pow_nonneg (ha i) 4)
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (ha i) (hab i) 4) (by norm_num)) hM

/-- The reverse triangle inequality in `ℓ⁴`: `|‖u'‖₄ − ‖u‖₄| ≤ ‖u' − u‖₄`. -/
private theorem transferData_revTri4 {ι : Type*} [Fintype ι] (u u' : ι → ℂ) :
    |(∑ i, ‖u' i‖ ^ 4) ^ (1 / 4 : ℝ) - (∑ i, ‖u i‖ ^ 4) ^ (1 / 4 : ℝ)| ≤
      (∑ i, ‖u' i - u i‖ ^ 4) ^ (1 / 4 : ℝ) := by
  rw [abs_sub_le_iff]
  constructor
  · have := transferData_minkowski4 (fun i => ‖u' i‖) (fun i => ‖u i‖) (fun i => ‖u' i - u i‖)
      (fun i => norm_nonneg _) (fun i => norm_nonneg _) (fun i => norm_nonneg _) fun i => by
        calc ‖u' i‖ = ‖u i + (u' i - u i)‖ := by rw [add_sub_cancel]
          _ ≤ ‖u i‖ + ‖u' i - u i‖ := norm_add_le _ _
    linarith
  · have := transferData_minkowski4 (fun i => ‖u i‖) (fun i => ‖u' i‖) (fun i => ‖u' i - u i‖)
      (fun i => norm_nonneg _) (fun i => norm_nonneg _) (fun i => norm_nonneg _) fun i => by
        calc ‖u i‖ = ‖u' i + (u i - u' i)‖ := by rw [add_sub_cancel]
          _ ≤ ‖u' i‖ + ‖u i - u' i‖ := norm_add_le _ _
          _ = ‖u' i‖ + ‖u' i - u i‖ := by rw [norm_sub_rev]
    linarith

/-- The lower bound `‖Py‖₂ ≥ βy₀‖y‖₂` for the pencil `P = H − E − β diag ν`, from the sign of
its imaginary part: `Im(y*Py) = −β ∑ Im ν_a |y_a|²`. -/
private theorem transferData_pencil_lower {H : Matrix (Site l) (Site l) ℂ} {E β y₀ : ℝ}
    {ν : Site l → ℂ} (hH : RealSym H) (hβ : 0 < β) (hy : 0 < y₀) (hν : ∀ x, y₀ ≤ (ν x).im)
    (y : Site l → ℂ) :
    (β * y₀) ^ 2 * ∑ a, ‖y a‖ ^ 2 ≤ ∑ a, ‖(fieldPencil H E β ν *ᵥ y) a‖ ^ 2 := by
  set A := H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hAdef
  have hA : A.IsHermitian :=
    hH.1.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  set D : Matrix (Site l) (Site l) ℂ := diagonal (fun z => (β : ℂ) * ν z) with hD
  have hK : fieldPencil H E β ν = A - D := by
    rw [fieldPencil, ← diagonal_smul]
    rfl
  set x := fieldPencil H E β ν *ᵥ y with hxdef
  set Sy := ∑ a, ‖y a‖ ^ 2 with hSy
  set Sx := ∑ a, ‖x a‖ ^ 2 with hSx
  have hSy0 : 0 ≤ Sy := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hSx0 : 0 ≤ Sx := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hAim : (star y ⬝ᵥ (A *ᵥ y)).im = 0 :=
    Complex.conj_eq_iff_im.mp (hA.star_dotProduct_mulVec_comm y y)
  have hDv : star y ⬝ᵥ (D *ᵥ y) = ∑ a, (β : ℂ) * ν a * ((‖y a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hD, mulVec_diagonal, dotProduct, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have hDim : (star y ⬝ᵥ (D *ᵥ y)).im = ∑ a, β * (ν a).im * ‖y a‖ ^ 2 := by
    rw [hDv, Complex.im_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hw : (star y ⬝ᵥ x).im = -∑ a, β * (ν a).im * ‖y a‖ ^ 2 := by
    rw [hxdef, hK, sub_mulVec, dotProduct_sub, Complex.sub_im, hAim, hDim, zero_sub]
  have hlow : β * y₀ * Sy ≤ ∑ a, β * (ν a).im * ‖y a‖ ^ 2 := by
    rw [hSy, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hν a) hβ.le) (sq_nonneg _)
  have hup : ∑ a, β * (ν a).im * ‖y a‖ ^ 2 ≤ ∑ a, ‖y a‖ * ‖x a‖ := by
    have h1 : -(star y ⬝ᵥ x).im ≤ ‖star y ⬝ᵥ x‖ := by
      have := Complex.abs_im_le_norm (star y ⬝ᵥ x)
      linarith [neg_abs_le (star y ⬝ᵥ x).im]
    have h2 : ‖star y ⬝ᵥ x‖ ≤ ∑ a, ‖y a‖ * ‖x a‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => by
        rw [norm_mul, Pi.star_apply, norm_star])
    linarith
  have hCS : (∑ a, ‖y a‖ * ‖x a‖) ^ 2 ≤ Sy * Sx := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hc : 0 < β * y₀ := mul_pos hβ hy
  have h3 : (β * y₀ * Sy) ^ 2 ≤ Sy * Sx :=
    (pow_le_pow_left₀ (by positivity) (hlow.trans hup) 2).trans hCS
  rcases hSy0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact hSx0
  · have : (β * y₀) ^ 2 * Sy * Sy ≤ Sx * Sy := by nlinarith
    exact le_of_mul_le_mul_right this h0

end Helpers

section Pins

variable {l : ℕ} [NeZero l]

/-- §10.2.2, the scattering cap: `K + K²t ≤ e^{6τT}` for `K = 𝔪^{C_pol}`, `t = e^{5τT}`,
`C_log ≥ max(C_pol/α, 0.71/τ)` and `T ≥ C_log log(e𝔪)`. -/
theorem scatter_capRow (Cpol τ α Clog m T : ℝ) (hτ : 0 < τ) (hα : 0 < α) (hατ : α ≤ τ / 100)
    (hC : 0 ≤ Cpol) (hm : 1 ≤ m) (hCl : Cpol / α ≤ Clog) (hCl' : 71 / (100 * τ) ≤ Clog)
    (hT : Clog * Real.log (Real.exp 1 * m) ≤ T) :
    m ^ Cpol + (m ^ Cpol) ^ 2 * Real.exp (5 * τ * T) ≤ Real.exp (6 * τ * T) := by
  have hm0 : 0 < m := by linarith
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm
  have hL : Real.log (Real.exp 1 * m) = 1 + Real.log m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm0.ne', Real.log_exp]
  have hClpos : 0 < Clog := lt_of_lt_of_le (by positivity) hCl'
  rw [hL] at hT
  have hTC : Clog ≤ T := by nlinarith
  have hT0 : 0 < T := lt_of_lt_of_le hClpos hTC
  have hCα : Cpol ≤ α * Clog := by
    rw [div_le_iff₀ hα] at hCl
    linarith
  have hτC : 71 / 100 ≤ τ * Clog := by
    rw [div_le_iff₀ (by positivity)] at hCl'
    linarith
  have hu : 71 / 100 ≤ τ * T := le_trans hτC (mul_le_mul_of_nonneg_left hTC hτ.le)
  have hK : m ^ Cpol ≤ Real.exp (α * T) := by
    rw [Real.rpow_def_of_pos hm0]
    refine Real.exp_le_exp.2 ?_
    have h1 : Cpol * Real.log m ≤ α * Clog * Real.log m := mul_le_mul_of_nonneg_right hCα hlm
    have h2 : α * Clog * Real.log m ≤ α * Clog * (1 + Real.log m) := by
      nlinarith [mul_pos hα hClpos]
    have h3 : α * (Clog * (1 + Real.log m)) ≤ α * T := mul_le_mul_of_nonneg_left hT hα.le
    linarith
  have hK0 : 0 ≤ m ^ Cpol := Real.rpow_nonneg hm0.le _
  have hαT : α * T ≤ τ * T / 100 := by nlinarith
  have hK2 : (m ^ Cpol) ^ 2 ≤ Real.exp (τ * T / 100 + τ * T / 100) := by
    have h := pow_le_pow_left₀ hK0 (hK.trans (Real.exp_le_exp.2 hαT)) 2
    rwa [sq (Real.exp _), ← Real.exp_add] at h
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2 : (2 : ℝ) ≤ Real.exp (98 / 100 * (τ * T)) := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (98 / 100 * (τ * T)) := Real.exp_le_exp.2 (by norm_num at hlog2 ⊢; linarith)
  have hKe : m ^ Cpol ≤ Real.exp (502 / 100 * (τ * T)) :=
    hK.trans (Real.exp_le_exp.2 (by nlinarith))
  have hK2e : (m ^ Cpol) ^ 2 * Real.exp (5 * τ * T) ≤ Real.exp (502 / 100 * (τ * T)) := by
    calc (m ^ Cpol) ^ 2 * Real.exp (5 * τ * T)
        ≤ Real.exp (τ * T / 100 + τ * T / 100) * Real.exp (5 * τ * T) :=
          mul_le_mul_of_nonneg_right hK2 (Real.exp_pos _).le
      _ = Real.exp (502 / 100 * (τ * T)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  calc m ^ Cpol + (m ^ Cpol) ^ 2 * Real.exp (5 * τ * T)
      ≤ Real.exp (502 / 100 * (τ * T)) + Real.exp (502 / 100 * (τ * T)) := add_le_add hKe hK2e
    _ = 2 * Real.exp (502 / 100 * (τ * T)) := by ring
    _ ≤ Real.exp (98 / 100 * (τ * T)) * Real.exp (502 / 100 * (τ * T)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (6 * τ * T) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- (10.13): `14τ − b ≤ −(0.93)b` for `τ ≤ b/200`. -/
theorem exponent_ward (b τ : ℝ) (hτ : τ ≤ b / 200) : 14 * τ - b ≤ -(93 / 100) * b := by
  linarith

/-- (10.14), the exponent: `−1/2 + 1/4 + 6(m₀+1)τ + 12(m₀+3)α ≤ −1/8` for
`τ ≤ 1/(1000(m₀+5))`, `α ≤ τ/100`. -/
theorem exponent_diffChange (m₀ τ α : ℝ) (hm : 0 ≤ m₀) (hτ : 0 ≤ τ)
    (hτ' : τ ≤ 1 / (1000 * (m₀ + 5))) (hα : α ≤ τ / 100) :
    -1 / 2 + 1 / 4 + 6 * (m₀ + 1) * τ + 12 * (m₀ + 3) * α ≤ -1 / 8 := by
  have hm5 : 0 < 1000 * (m₀ + 5) := by positivity
  rw [le_div_iff₀ hm5] at hτ'
  nlinarith [mul_nonneg (by linarith : 0 ≤ m₀ + 3) (by linarith : 0 ≤ τ / 100 - α)]

/-- §10.2.2, the entries of `G_{m₀}`: from `|g|⁴ ≤ e^T S⁴(y + reg)²` with `y, reg ≤ e^{αT}` and
`log(4S⁴) ≤ 6αT`, `|g| ≤ e^{T/4 + 2αT}`. -/
theorem column_entryRow (g S α T y reg : ℝ) (hg : 0 ≤ g) (hS : 0 < S) (hy : 0 ≤ y)
    (hyα : y ≤ Real.exp (α * T)) (hr : 0 ≤ reg) (hrα : reg ≤ Real.exp (α * T))
    (h4 : g ^ 4 ≤ Real.exp T * S ^ 4 * (y + reg) ^ 2) (hT : Real.log (4 * S ^ 4) ≤ 6 * α * T) :
    g ≤ Real.exp (T / 4 + 2 * α * T) := by
  have hs : 0 < 4 * S ^ 4 := by positivity
  have h4S : 4 * S ^ 4 ≤ Real.exp (6 * α * T) :=
    calc 4 * S ^ 4 = Real.exp (Real.log (4 * S ^ 4)) := (Real.exp_log hs).symm
      _ ≤ Real.exp (6 * α * T) := Real.exp_le_exp.2 hT
  have e2 : Real.exp (2 * α * T) = Real.exp (α * T) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hyr : (y + reg) ^ 2 ≤ 4 * Real.exp (2 * α * T) := by
    have h1 : y + reg ≤ 2 * Real.exp (α * T) := by linarith
    have h2 : (y + reg) ^ 2 ≤ (2 * Real.exp (α * T)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [e2]
    nlinarith
  have hS4 : 0 ≤ S ^ 4 := by positivity
  have key : g ^ 4 ≤ Real.exp (T / 4 + 2 * α * T) ^ 4 :=
    calc g ^ 4 ≤ Real.exp T * S ^ 4 * (y + reg) ^ 2 := h4
      _ ≤ Real.exp T * S ^ 4 * (4 * Real.exp (2 * α * T)) := by gcongr
      _ = Real.exp T * (4 * S ^ 4) * Real.exp (2 * α * T) := by ring
      _ ≤ Real.exp T * Real.exp (6 * α * T) * Real.exp (2 * α * T) := by gcongr
      _ = Real.exp (T / 4 + 2 * α * T) ^ 4 := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
  exact (pow_le_pow_iff_left₀ hg (Real.exp_pos _).le four_ne_zero).1 key

/-- §10.2.3, patch to entire sum: with `σ₀e^{4T} = e^{11T/4}` and an absorbed factor `e^a`,
`a ≤ e^{11T/4} − 2e^{2T}`, the error is at most `exp(−e^{2T})`. -/
theorem wholeSum_row (T a : ℝ) (ha : a ≤ Real.exp (11 * T / 4) - 2 * Real.exp (2 * T)) :
    Real.exp (-(Real.exp (-(5 * T / 4)) * Real.exp (4 * T))) * Real.exp a ≤
      Real.exp (-Real.exp (2 * T)) := by
  rw [← Real.exp_add, Real.exp_le_exp, ← Real.exp_add]
  have e : -(5 * T / 4) + 4 * T = 11 * T / 4 := by ring
  rw [e]
  linarith [Real.exp_pos (2 * T)]

/-- The `ℓ⁴` part of (10.22) in the form of (10.24):
`|F^#(v)^{1/4} − F(v)^{1/4}| ≤ ‖c^{#,−1/4}X^#v − c^{−1/4}Xv‖₄`. -/
theorem fourthC_root_close (d ds : RespData l) (v : Site l → ℂ) (t : ℝ) (ht : 0 ≤ t)
    (hc : ∀ a, 0 < d.mass a) (hcs : ∀ a, 0 < ds.mass a)
    (h : (∑ a, ‖((Rmat ds * ds.G) *ᵥ v) a / ((ds.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
        ((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4) ≤
      t ^ 4 * l2sq v ^ 2) :
    |Fq ds v ^ (1 / 4 : ℝ) - Fq d v ^ (1 / 4 : ℝ)| ≤ t * Real.sqrt (l2sq v) := by
  have hFq : ∀ e : RespData l, (∀ a, 0 < e.mass a) →
      Fq e v = ∑ a, ‖((Rmat e * e.G) *ᵥ v) a / ((e.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4 := by
    intro e he
    unfold Fq fourthC
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (he a).le _), div_pow,
      ← Real.rpow_mul_natCast (he a).le, show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  rw [hFq d hc, hFq ds hcs]
  have h1 := transferData_revTri4
    (fun a => ((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ))
    (fun a => ((Rmat ds * ds.G) *ᵥ v) a / ((ds.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ))
  have hL : 0 ≤ l2sq v := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h2 : (∑ a, ‖((Rmat ds * ds.G) *ᵥ v) a / ((ds.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
      ((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4) ^ (1 / 4 : ℝ) ≤
      t * Real.sqrt (l2sq v) := by
    calc _ ≤ (t ^ 4 * l2sq v ^ 2) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => pow_nonneg (norm_nonneg _) 4) h
            (by norm_num)
      _ = t * Real.sqrt (l2sq v) := by
          have e : t ^ 4 * l2sq v ^ 2 = (t * Real.sqrt (l2sq v)) ^ 4 := by
            rw [mul_pow, show Real.sqrt (l2sq v) ^ 4 = (Real.sqrt (l2sq v) ^ 2) ^ 2 by ring,
              Real.sq_sqrt hL]
          rw [e]
          exact transferData_root4 _ (mul_nonneg ht (Real.sqrt_nonneg _))
  exact h1.trans h2

/-- The frozen inverse of §10.2.3: for real symmetric `H`, `β > 0` and `Im ν ≥ y₀ > 0` the pencil
`H − E − β diag(ν)` is invertible with `‖(H − E − β diag(ν))⁻¹‖ ≤ (βy₀)⁻¹`. -/
theorem pencil_inv_le {H : Matrix (Site l) (Site l) ℂ} {E β y₀ : ℝ} {ν : Site l → ℂ}
    (hH : RealSym H) (hβ : 0 < β) (hy : 0 < y₀) (hν : ∀ x, y₀ ≤ (ν x).im) :
    IsUnit (fieldPencil H E β ν).det ∧ OpNormLe (fieldPencil H E β ν)⁻¹ (1 / (β * y₀)) := by
  have hlow := transferData_pencil_lower (E := E) hH hβ hy hν
  have hbk : 0 < β * y₀ := mul_pos hβ hy
  have hinj : Function.Injective (fieldPencil H E β ν).mulVec := by
    intro y1 y2 h
    have h0 : fieldPencil H E β ν *ᵥ (y1 - y2) = 0 := by rw [mulVec_sub, h, sub_self]
    have h1 := hlow (y1 - y2)
    have hz0 : ∑ a, ‖(0 : Site l → ℂ) a‖ ^ 2 = 0 := by simp
    rw [h0, hz0] at h1
    have hpos : 0 < (β * y₀) ^ 2 := by positivity
    have hS : ∑ a, ‖(y1 - y2) a‖ ^ 2 ≤ 0 := by
      by_contra hc
      have := mul_pos hpos (not_le.1 hc)
      linarith
    have hz : ∀ a, (y1 - y2) a = 0 := fun a => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg ‖(y1 - y2) a‖)).1
        (le_antisymm hS (Finset.sum_nonneg fun a _ => sq_nonneg _)) a (Finset.mem_univ a)
      exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)
    exact sub_eq_zero.1 (funext hz)
  have hunit : IsUnit (fieldPencil H E β ν) := Matrix.mulVec_injective_iff_isUnit.1 hinj
  have hdet : IsUnit (fieldPencil H E β ν).det := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  refine ⟨hdet, fun x => ?_⟩
  set y := (fieldPencil H E β ν)⁻¹ *ᵥ x with hydef
  have hx : fieldPencil H E β ν *ᵥ y = x := by
    rw [hydef, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have h1 := hlow y
  rw [hx] at h1
  rw [div_pow, one_pow, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- The grid scale of §10.2.1 is the scale of §6.1.3: `ℓ = h^{−1/2} = 𝔪e^{T/2}` when
`β = e^{−T}/𝔪`. -/
theorem ellOf_eq_ellAt (d : RespData l) (T : ℝ) (hm : 0 < d.m)
    (hβ : d.β = Real.exp (-T) / d.m) : ellOf d = ellAt d.m T := by
  have e : Real.exp (-(T / 2)) ^ 2 = Real.exp (-T) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hh : d.h = (Real.exp (-(T / 2)) / d.m) ^ 2 := by
    rw [RespData.h, hβ, div_pow, e]
    field_simp
  rw [ellOf, hh, Real.sqrt_sq (by positivity), ellAt, one_div, inv_div, Real.exp_neg]
  field_simp

end Pins

end Anderson2D.Return
