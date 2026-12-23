module

public import Anderson2D.Flow.Root

/-!
# Response data of a frozen state

The data `(𝔪, β, G, ν)` of a frozen state and the coefficients of (5.9) built from
it, the weighted norms, the guard of §5.2.1 [sc-A4-1] and §5.3.1 [sc-A5-1], the
polynomial field cap, and the Markov structure (5.11) of the response matrix.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-- A frozen state: `𝔪`, `β = 𝔪h`, the resolvent `G` and the field `ν`. -/
structure RespData (l : ℕ) [NeZero l] where
  /-- The mass scale `𝔪 = 1/γ`. -/
  m : ℝ
  /-- The width `β`. -/
  β : ℝ
  /-- The resolvent `G`. -/
  G : Matrix (Site l) (Site l) ℂ
  /-- The diagonal field `ν`. -/
  ν : Site l → ℂ

namespace RespData

variable (d : RespData l)

/-- `y = Im ν`. -/
def y (a : Site l) : ℝ := (d.ν a).im

/-- `h = β/𝔪`. -/
def h : ℝ := d.β / d.m

/-- The mass `c_a = h y_a²` of (5.9). -/
def mass (a : Site l) : ℝ := d.h * d.y a ^ 2

/-- `C = β[√y]G[√y]` of (5.9). -/
def C : Matrix (Site l) (Site l) ℂ :=
  of fun a b => (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ)

/-- `D_ab = |Φ_ab|² = |C_ab|²/(𝔪 c_a c_b)` of (5.9). -/
def D (a b : Site l) : ℝ := ‖d.C a b‖ ^ 2 / (d.m * d.mass a * d.mass b)

/-- `Φ_ab = C_ab/√(𝔪 c_a c_b)` of (5.9). -/
def Phi (a b : Site l) : ℂ := d.C a b / ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)

/-- `P_ab = c_b D_ab` of (5.9). -/
def P (a b : Site l) : ℝ := d.mass b * d.D a b

/-- `𝒬` on densities in counting indices, `𝒬_ab = c_b Φ_ab² = Q_ab y_b/y_a`. -/
def Qd : Matrix (Site l) (Site l) ℂ :=
  of fun a b => (d.β : ℂ) * d.G a b ^ 2 * ((d.y b / d.y a : ℝ) : ℂ)

/-- `𝒮 = (I − 𝒬)⁻¹`. -/
def S : Matrix (Site l) (Site l) ℂ := (1 - d.Qd)⁻¹

/-- The noise direction `Z(j)_a = δ_aj/√(𝔪 c_a)` of `dW_j`. -/
def Zdir (j : Site l) : Site l → ℂ :=
  fun a => if a = j then ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) else 0

/-- `u(j) = −𝒮𝒬Z(j)` of (5.12). -/
def u (j : Site l) : Site l → ℂ := -((d.S * d.Qd) *ᵥ d.Zdir j)

/-- `ξ(j) = 𝒮Z(j)` of (5.12). -/
def ξ (j : Site l) : Site l → ℂ := d.S *ᵥ d.Zdir j

/-- The drift matrix `B = 𝐄₀(diag(u)Cdiag(u) − diag(Z)Cdiag(u) − diag(u)Cdiag(Z))` of (5.12). -/
def B : Matrix (Site l) (Site l) ℂ :=
  ∑ j, (diagonal (d.u j) * d.C * diagonal (d.u j) - diagonal (d.Zdir j) * d.C * diagonal (d.u j) -
    diagonal (d.u j) * d.C * diagonal (d.Zdir j))

/-- `g_a = (CBC)_aa/(𝔪 c_a)` of (5.12). -/
def gd (a : Site l) : ℂ := (d.C * d.B * d.C) a a / ((d.m * d.mass a : ℝ) : ℂ)

/-- `v = 𝒮g` of (5.12). -/
def v : Site l → ℂ := d.S *ᵥ d.gd

/-- `𝒱 = diag(v) + B` of (5.12). -/
def Vc : Matrix (Site l) (Site l) ℂ := diagonal d.v + d.B

/-- `N(j) = −C[ξ(j)]C`. -/
def Nxi (j : Site l) : Matrix (Site l) (Site l) ℂ := -(d.C * diagonal (d.ξ j) * d.C)

/-- `N⁰(j) = −C[Z(j)]C`. -/
def N0 (j : Site l) : Matrix (Site l) (Site l) ℂ := -(d.C * diagonal (d.Zdir j) * d.C)

/-- `N¹(j) = C[u(j)]C`. -/
def N1 (j : Site l) : Matrix (Site l) (Site l) ℂ := d.C * diagonal (d.u j) * d.C

/-- Scaled distance `ρ_ab = dist(a, b)/ℓ`, `ℓ = h^{−1/2}`. -/
def rho (a b : Site l) : ℝ := (torusDist a b : ℝ) * Real.sqrt d.h

/-- `J_k = sup_a ∫_b ρ_ab^{2k} D_ab²` of (5.10). -/
def J (k : ℕ) : ℝ := ⨆ a, ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2

/-- `I_k = sup_a ∫_b R_ab^k D_ab` of (5.10) and the paper. -/
def I (k : ℕ) : ℝ := ⨆ a, ∑ b, d.mass b * (1 + d.rho a b) ^ k * d.D a b

/-- The kernel `ℋ` of `𝒮² − I` with measure `c`. -/
def Hk (a b : Site l) : ℂ := (d.S * d.S - 1) a b / (d.mass b : ℂ)

/-- `T⁰_ab = |C_ab|²/𝔪`. -/
def T0 (a b : Site l) : ℝ := ‖d.C a b‖ ^ 2 / d.m

/-- `ℒ = Γ − T⁰ = 𝒟(T⁰)`. -/
def Lap : Matrix (Site l) (Site l) ℝ := diagonal d.mass - of d.T0

/-- `V_x(f) = ∑_a P_xa |f_a − f_x|²`. -/
def varAt (f : Site l → ℂ) (x : Site l) : ℝ := ∑ a, d.P x a * ‖f a - f x‖ ^ 2

/-- `h_{a,k}(X)² = (𝔪c_a)⁻¹ ∑_b R_ab^{2k}|X_ab|²`. -/
def rowW (k : ℕ) (X : Matrix (Site l) (Site l) ℂ) (a : Site l) : ℝ :=
  (∑ b, (1 + d.rho a b) ^ (2 * k) * ‖X a b‖ ^ 2) / (d.m * d.mass a)

/-- `D⁽²⁾_ab = ∫_x D_ax D_xb`. -/
def D2 (a b : Site l) : ℝ := ∑ x, d.mass x * d.D a x * d.D x b

end RespData

/-- The weighted norm `‖x‖_{p,c} = (∑ c_a^{1−p/2}|x_a|^p)^{1/p}` on counting vectors. -/
def wNorm (p : ℝ) (c : Site l → ℝ) (x : Site l → ℂ) : ℝ :=
  (∑ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p) ^ (1 / p)

/-- The operator bound `‖M‖_{2→2} ≤ t` in counting coordinates. -/
def OpNormLe (M : Matrix (Site l) (Site l) ℂ) (t : ℝ) : Prop :=
  ∀ x : Site l → ℂ, ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2

/-- The §5 guard at moment order `k` (§5.2.1 [sc-A4-1], §5.3.1 [sc-A5-1]): gap `q`, `J₀ ≤ J`,
`‖C‖_{4/3,c→4,c} ≤ 𝒜²`, `I_k ≤ K_I`, `c(B_{Rℓ}) ≤ K_V R²` for `R ≥ 1`, and `ℓ ≤ L`. -/
def RespGuard (d : RespData l) (q J Ac KV KI : ℝ) (k : ℕ) : Prop :=
  OpNormLe (analyticQ d.G d.β) q ∧ d.J 0 ≤ J ∧
    (∀ x, wNorm 4 d.mass (d.C *ᵥ x) ≤ Ac ^ 2 * wNorm (4 / 3) d.mass x) ∧ d.I k ≤ KI ∧
    (∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2) ∧
    1 / d.h ≤ (l : ℝ) ^ 2

/-- The field cap `max_a (|ν_a| + y_a⁻¹) ≤ V` (the paper, made polynomial). -/
def FieldCap (d : RespData l) (V : ℝ) : Prop := ∀ a, ‖d.ν a‖ + 1 / d.y a ≤ V

/-- The squared `ℓ²` norm of `v` is the pairing of `v̄` with `v`. -/
private theorem resp_star_dot {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

/-- A matrix with `M − Mᴴ = 2i Mᴴ M` is a contraction of `ℓ²`. -/
private theorem resp_opNormLe_one {M : Matrix (Site l) (Site l) ℂ}
    (h : M - Mᴴ = (2 * Complex.I) • (Mᴴ * M)) : OpNormLe M 1 := by
  intro x
  set S := ∑ a, ‖(M *ᵥ x) a‖ ^ 2 with hS
  set T := ∑ a, ‖x a‖ ^ 2 with hT
  set z := star x ⬝ᵥ (M *ᵥ x) with hz
  have hSz : (S : ℂ) = star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
    rw [hS, ← resp_star_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have hadj : star x ⬝ᵥ (Mᴴ *ᵥ x) = star z := by
    rw [hz, ← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec]
  have him : S = z.im := by
    have e : (2 * Complex.I) * (S : ℂ) = z - star z := by
      rw [hSz, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← h, sub_mulVec,
        dotProduct_sub, hadj]
    have e' := congrArg Complex.im e
    simp [Complex.mul_im] at e'
    linarith
  have hzle : z.im ≤ ∑ a, ‖x a‖ * ‖(M *ᵥ x) a‖ := by
    refine (Complex.im_le_norm z).trans ((norm_sum_le _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, Pi.star_apply, norm_star]
  have hCS : (∑ a, ‖x a‖ * ‖(M *ᵥ x) a‖) ^ 2 ≤ T * S :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hSS : S * S ≤ T * S := by
    rw [← sq]
    exact (pow_le_pow_left₀ hS0 (him.le.trans hzle) 2).trans hCS
  rw [one_pow, one_mul]
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact hT0
  · exact le_of_mul_le_mul_right hSS h0

/-- (5.11) with `0 < c_a ≤ 1/𝔪`, and `𝒬 = diag(y)⁻¹Qdiag(y)` with `‖𝒬‖_{L²(c)} ≤ q`. -/
theorem resp_markov {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E q : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hq : 0 ≤ q ∧ q < 1) (hgap : AnalyticGap (analyticQ d.G d.β) q) :
    d.Cᵀ = d.C ∧ d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ) ∧ d.C * d.Cᴴ = d.Cᴴ * d.C ∧
      OpNormLe d.C 1 ∧ (∀ a, (d.C a a).im = d.m * d.mass a) ∧
      (∀ a, ∑ b, d.mass b * d.D a b = 1) ∧ (∀ a, 0 < d.mass a ∧ d.mass a ≤ 1 / d.m) ∧
      d.Qd = diagonal (fun a => ((1 / d.y a : ℝ) : ℂ)) * analyticQ d.G d.β *
        diagonal (fun a => ((d.y a : ℝ) : ℂ)) ∧
      IsUnit (1 - d.Qd).det ∧
      ∀ f : Site l → ℂ, ∑ a, d.mass a * ‖(d.Qd *ᵥ f) a‖ ^ 2 ≤ q ^ 2 * ∑ a, d.mass a * ‖f a‖ ^ 2 :=
  by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
  -- the resolvent is symmetric
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH hHr hν.1 x z
  have hsym : d.Cᵀ = d.C := by
    ext a b
    simp only [transpose_apply, RespData.C, of_apply, hGsym a b]
    ring
  -- `C = RGR` with `R = diag(√(β y))`, so the Ward identities apply
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
  have hW := Ward.normalized_resolvent hHs hGK fun z => by
    rw [him]
    exact (mul_pos hβ (hy z)).le
  have hCR : (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) * d.G *
      (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) = d.C := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [mul_diagonal, diagonal_mul, him, him, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    simp only [RespData.C, of_apply]
    push_cast
    linear_combination (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  simp only [hCR] at hW
  obtain ⟨hcol, hnormal⟩ := hW
  have hcomm : d.Cᴴ * d.C = d.C * d.Cᴴ := hnormal.star_comm_self.eq
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose] at hcol
    ext a b
    rw [Matrix.smul_apply, ← hcol, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hskew' : d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ) := by rw [← hcomm]; exact hskew
  -- the diagonal and the rows
  have hdiag : ∀ a, (d.C a a).im = d.m * d.mass a := fun a => by
    have hGa : d.G a a = d.ν a := by
      rw [hG]
      exact (hν.2.1 a).symm
    have hsq : (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y a) : ℂ) = (d.y a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a).le]
    have hCa : d.C a a = ((d.β * d.y a : ℝ) : ℂ) * d.ν a := by
      simp only [RespData.C, of_apply, hGa]
      push_cast
      linear_combination (d.β : ℂ) * d.ν a * hsq
    rw [hCa, Complex.im_ofReal_mul]
    change d.β * d.y a * d.y a = d.m * (d.h * d.y a ^ 2)
    rw [← mul_assoc, hmh]
    ring
  have hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := fun a => by
    have e : (d.C * d.Cᴴ) a a = ((∑ b, ‖d.C a b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      push_cast
      exact Finset.sum_congr rfl fun b _ => by
        rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    have e2 := congrArg Complex.im (congrFun (congrFun hskew' a) a)
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, e, smul_eq_mul] at e2
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat] at e2
    rw [← hdiag a]
    linarith
  have hsum : ∀ a, ∑ b, d.mass b * d.D a b = 1 := fun a => by
    have e : ∀ b, d.mass b * d.D a b = ‖d.C a b‖ ^ 2 / (d.m * d.mass a) := fun b => by
      have := (hmass b).ne'
      rw [RespData.D]
      field_simp
    rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.sum_div, hrow a,
      div_self (mul_pos hm (hmass a)).ne']
  have hle : ∀ a, d.mass a ≤ 1 / d.m := fun a => by
    have h1 : ‖d.C a a‖ ^ 2 ≤ d.m * d.mass a := by
      rw [← hrow a]
      exact Finset.single_le_sum (f := fun b => ‖d.C a b‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ a)
    have h2 : (d.m * d.mass a) ^ 2 ≤ ‖d.C a a‖ ^ 2 := by
      rw [← hdiag a, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have hpos := mul_pos hm (hmass a)
    have h3 : d.m * d.mass a ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hpos
      rw [← sq, one_mul]
      exact h2.trans h1
    rw [le_div_iff₀ hm, mul_comm]
    exact h3
  -- the conjugation `𝒬 = diag(y)⁻¹ Q diag(y)`
  have hQ : d.Qd = diagonal (fun a => ((1 / d.y a : ℝ) : ℂ)) * analyticQ d.G d.β *
      diagonal (fun a => ((d.y a : ℝ) : ℂ)) := by
    ext a b
    rw [mul_diagonal, diagonal_mul]
    simp only [RespData.Qd, analyticQ, of_apply]
    push_cast
    ring
  have hbd : ∀ f : Site l → ℂ, ∑ a, d.mass a * ‖(d.Qd *ᵥ f) a‖ ^ 2 ≤
      q ^ 2 * ∑ a, d.mass a * ‖f a‖ ^ 2 := fun f => by
    set g : Site l → ℂ := fun a => ((d.y a : ℝ) : ℂ) * f a with hg
    have hgf : (diagonal fun a => ((d.y a : ℝ) : ℂ)) *ᵥ f = g :=
      funext fun x => mulVec_diagonal _ _ _
    have e1 : ∀ a, d.mass a * ‖(d.Qd *ᵥ f) a‖ ^ 2 =
        d.h * ‖(analyticQ d.G d.β *ᵥ g) a‖ ^ 2 := fun a => by
      have := (hy a).ne'
      rw [hQ, ← mulVec_mulVec, ← mulVec_mulVec, hgf, mulVec_diagonal, norm_mul,
        Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, RespData.mass]
      field_simp
    have e2 : ∀ a, d.mass a * ‖f a‖ ^ 2 = d.h * ‖g a‖ ^ 2 := fun a => by
      rw [hg]
      simp only [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, RespData.mass]
      ring
    rw [Finset.sum_congr rfl fun a _ => e1 a, Finset.sum_congr rfl fun a _ => e2 a,
      ← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hgap g) hh.le
  have hdet : IsUnit (1 - d.Qd).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
    have h1 := hbd v
    rw [← hv] at h1
    have hnn : ∀ b ∈ Finset.univ, 0 ≤ d.mass b * ‖v b‖ ^ 2 := fun b _ =>
      mul_nonneg (hmass b).le (sq_nonneg _)
    have hS : ∑ a, d.mass a * ‖v a‖ ^ 2 ≤ 0 := by
      have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq.1 hq.2 two_ne_zero
      by_contra hc
      push Not at hc
      have := mul_lt_of_lt_one_left hc hq2
      linarith
    apply hv0
    funext a
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
      (le_antisymm hS (Finset.sum_nonneg hnn)) a (Finset.mem_univ a)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hmass a).ne'
    · exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  exact ⟨hsym, hskew', hcomm.symm, resp_opNormLe_one hskew, hdiag, hsum,
    fun a => ⟨hmass a, hle a⟩, hQ, hdet, hbd⟩

end Anderson2D.Flow
