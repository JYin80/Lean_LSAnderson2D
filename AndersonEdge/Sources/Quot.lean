module

public import AndersonEdge.Sources.Metric
public import AndersonEdge.Sources.RateF
public import Anderson2D.Flow.SourceDiv

/-!
# The powers in the current metric

§16.3 [sub:sources-3]: the variables `N_j/B_s` and `F_j/B_s²` on a coefficient space, with the
damping and the ceilings chosen in increasing order.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The regularizer `κ_s = K₀e^{−(s−r)/100}` of Proposition 18 [pr:sources]. -/
def srcKap (K₀ r s : ℝ) : ℝ := K₀ * Real.exp (-(s - r) / 100)

/-- The tested variables of §16.2 [sub:sources-2] at one state for the coefficients `g, f` of a map
`D`: `N_j/B`, `F_j/B²`, and both signs of both parts of `A_j/√(B(g)B(f))`. -/
def mapVar (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ)
    (j : ℕ) (rev : Bool) (g f : Fin n → ℂ) (k : Fin 6) : ℝ :=
  let A := srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)
  let b := Real.sqrt (mapForm d κ D g) * Real.sqrt (mapForm d κ D f)
  ![outN d φ j rev (D *ᵥ f) / mapForm d κ D f, outF d φ j rev (D *ᵥ f) / mapForm d κ D f ^ 2,
    A.re / b, -A.re / b, A.im / b, -A.im / b] k

/-- The damped drift inequality of §16.3 [sub:sources-3] for the variable `X = mapVar … k` at the
state `(Z, s)`, with the ceiling `H`: drift at most `−aX + aH/8` with `1/5 ≤ a ≤ a_max`, and bracket
rate at most `C_H/u`. -/
def QuotRate (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (K₀ r : ℝ)
    (φ : Site l → ℝ) {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ) (j : ℕ) (rev : Bool)
    (g f : Fin n → ℂ) (k : Fin 6) (H amax CH : ℝ) : Prop :=
  ∃ a : ℝ, 1 / 5 ≤ a ∧ a ≤ amax ∧
    (gen γ (fun p => ((mapVar (stateData' H0 E γ p) (srcKap K₀ r p.2) φ D j rev g f k : ℝ) : ℂ))
        (Z, s)).re ≤
      -a * mapVar (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) φ D j rev g f k + a * H / 8 ∧
    ∑ x, ‖noiseCoef γ (fun p =>
        ((mapVar (stateData' H0 E γ p) (srcKap K₀ r p.2) φ D j rev g f k : ℝ) : ℂ)) (Z, s) x‖ ^ 2 ≤
      CH * γ

/-! ### The metric in the units of the generator -/

/-- `𝔪 = 1/γ` at every state. -/
private theorem quot_state_m (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) : (stateData' H0 E γ p).m = 1 / γ := by
  simp only [stateData']

/-- The outputs and the form of `ξ` at every state are those of the generator at `√γ ξ`, (15.4)
[eq:dictionary]. -/
private theorem quot_units (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (φ : Site l → ℝ) (ξ : Site l → ℂ) (p : (Site l → ℝ) × ℝ) :
    (∀ j rev, zj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) φ) j rev
        (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) = srcOut (stateData' H0 E γ p) φ j rev ξ) ∧
      srcR (stateData' H0 E γ p) (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) =
        (star ξ ⬝ᵥ ((stateData' H0 E γ p).G *ᵥ ξ)).im := by
  have hm : 0 < (stateData' H0 E γ p).m := by
    rw [quot_state_m]
    exact one_div_pos.2 hγ
  have h := fun j rev => srcOut_dictionary (stateData' H0 E γ p) hm φ j rev ξ ξ
  simp only [quot_state_m] at h
  exact ⟨fun j rev => (h j rev).1, (h 0 false).2.2⟩

/-- `∑|v|² > 0` for `v ≠ 0`. -/
private theorem quot_sum_pos {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    0 < ∑ i, ‖v i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

/-- For `Df ≠ 0` the form `B_s` of the coefficients is at all states the form of the site vector
`√γ Df` with a regularizer of the same rate: the ratio `|f|²/‖√γ Df‖₂²` does not depend on the
state. -/
private theorem quot_form (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ) {n : ℕ}
    (D : Matrix (Site l) (Fin n) ℂ) {K₀ : ℝ} (r : ℝ) (hK : 0 < K₀) {f : Fin n → ℂ} (hf : f ≠ 0)
    (hD : D *ᵥ f ≠ 0) : ∃ Cκ : ℝ, ∀ p : (Site l → ℝ) × ℝ,
      srcB (stateData' H0 E γ p) (kappaReg Cκ 0 p.2)
        (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f)) =
          mapForm (stateData' H0 E γ p) (srcKap K₀ r p.2) D f := by
  have hc : (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (one_div_pos.2 hγ)).ne')
  have hS := quot_sum_pos (smul_ne_zero hc hD)
  have hq := quot_sum_pos hf
  obtain ⟨S, hSe⟩ : ∃ S, S = ∑ a, ‖(((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f)) a‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hqe⟩ : ∃ q, q = ∑ i, ‖f i‖ ^ 2 := ⟨_, rfl⟩
  rw [← hSe] at hS
  rw [← hqe] at hq
  refine ⟨Real.log (K₀ * Real.exp (r / 100) * q / S), fun p => ?_⟩
  unfold srcB mapForm kappaReg srcKap
  rw [(quot_units H0 E hγ 0 (D *ᵥ f) p).2, ← hSe, ← hqe, add_zero, mul_one,
    Real.exp_log (by positivity), show -(p.2 - r) / 100 = r / 100 + -(p.2 - 0) / 100 by ring,
    Real.exp_add]
  field_simp

/-- The generator and the bracket rate of a functional depend only on its values at the states near
`(Z, s)`. -/
private theorem quot_congr {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    {Φ Ψ : RespData l → ℝ}
    (h : ∀ᶠ p in nhds (Z, s), Φ (stateData' H0 E γ p) = Ψ (stateData' H0 E γ p)) :
    genAt H0 E γ Φ Z s = genAt H0 E γ Ψ Z s ∧
      bracketAt H0 E γ Φ Z s = bracketAt H0 E γ Ψ Z s := by
  have hZ : fOf H0 E γ Φ s =ᶠ[nhds Z] fOf H0 E γ Ψ s :=
    ((continuous_id.prodMk continuous_const).tendsto' Z (Z, s) rfl).eventually h
  have hs : (fun t => fOf H0 E γ Φ t Z) =ᶠ[nhds s] fun t => fOf H0 E γ Ψ t Z :=
    ((continuous_const.prodMk continuous_id).tendsto' s (Z, s) rfl).eventually h
  constructor
  · simp only [genAt, laplacianAt, hs.deriv_eq, (hZ.iteratedFDeriv ℝ 2).eq_of_nhds]
  · simp only [bracketAt, hZ.fderiv_eq]

/-- The variable of a source with `Df = 0` vanishes at all states and satisfies the damped
inequality. -/
private theorem quot_zero {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    {K₀ r : ℝ} {φ : Site l → ℝ} {n : ℕ} {D : Matrix (Site l) (Fin n) ℂ} {j : ℕ} {rev : Bool}
    {g f : Fin n → ℂ} {k : Fin 6} {H amax CH : ℝ}
    (h : ∀ (d : RespData l) (κ : ℝ), mapVar d κ φ D j rev g f k = 0) (hH : 0 ≤ H)
    (ha : 1 / 2 ≤ amax) (hC : 0 ≤ CH * γ) : QuotRate H0 E γ s Z K₀ r φ D j rev g f k H amax CH := by
  refine ⟨1 / 2, by norm_num, ha, ?_, ?_⟩
  · simp only [h]
    simp only [gen, Complex.ofReal_zero, deriv_const, iteratedFDeriv_const_of_ne two_ne_zero,
      Pi.zero_apply, _root_.zero_apply, Finset.sum_const_zero, mul_zero,
      add_zero, Complex.zero_re, zero_add]
    positivity
  · simp only [h]
    simpa [noiseCoef] using hC

/-! ### The opposite orientation at order zero -/

/-- The `4,c` norm is the `ℓ⁴` norm of `c^{-1/4}v`. -/
private theorem quot_wNorm_four {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v = (∑ a, (c a ^ (-1 / 4 : ℝ) * ‖v a‖) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
  unfold wNorm
  refine congrArg (· ^ (1 / (4 : ℝ))) (Finset.sum_congr rfl fun a _ => ?_)
  rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le,
    show (-1 / 4 : ℝ) * 4 = 1 - 4 / 2 by norm_num]

/-- The triangle inequality for the `4,c` norm. -/
private theorem quot_wNorm_add {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (u v : Site l → ℂ) :
    wNorm 4 c (u + v) ≤ wNorm 4 c u + wNorm 4 c v := by
  have h0 : ∀ a, 0 ≤ c a ^ (-1 / 4 : ℝ) := fun a => Real.rpow_nonneg (hc a).le _
  rw [quot_wNorm_four hc, quot_wNorm_four hc, quot_wNorm_four hc]
  refine le_trans ?_ (Real.Lp_add_le_of_nonneg Finset.univ (by norm_num : (1 : ℝ) ≤ 4)
    (fun a _ => mul_nonneg (h0 a) (norm_nonneg (u a)))
    (fun a _ => mul_nonneg (h0 a) (norm_nonneg (v a))))
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
    Real.rpow_nonneg (mul_nonneg (h0 a) (norm_nonneg _)) _)
    (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  refine Real.rpow_le_rpow (mul_nonneg (h0 a) (norm_nonneg _)) ?_ (by norm_num)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (h0 a)

/-- The `4,c` norm is homogeneous. -/
private theorem quot_wNorm_smul {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (z : ℂ)
    (v : Site l → ℂ) : wNorm 4 c (z • v) = ‖z‖ * wNorm 4 c v := by
  have h0 : ∀ a, 0 ≤ c a ^ (-1 / 4 : ℝ) * ‖v a‖ := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)
  have e : ∑ a, (c a ^ (-1 / 4 : ℝ) * ‖(z • v) a‖) ^ (4 : ℝ) =
      ‖z‖ ^ (4 : ℝ) * ∑ a, (c a ^ (-1 / 4 : ℝ) * ‖v a‖) ^ (4 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Real.mul_rpow (norm_nonneg _) (h0 a), Pi.smul_apply, smul_eq_mul, norm_mul,
      mul_left_comm]
  rw [quot_wNorm_four hc, quot_wNorm_four hc, e,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (h0 a) _),
    ← Real.rpow_mul (norm_nonneg _), show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]

/-- `√F_a = ‖Z_a‖²_{4,c}`. -/
private theorem quot_sqrt_outF (d : RespData l) (φ : Site l → ℝ) (a : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) :
    Real.sqrt (outF d φ a rev ξ) = wNorm 4 d.mass (srcOut d φ a rev ξ) ^ 2 := by
  unfold outF
  rw [show ∀ t : ℝ, t ^ 4 = (t ^ 2) ^ 2 from fun t => by ring, Real.sqrt_sq (sq_nonneg _)]

/-- For the matrix `C = R₀GR₀` with `C − C* = 2iCC* = 2iC*C` (Ward's identity), the outputs of order
`0` are related by `R₀G* = (1 − 2iC*)R₀G` and `R₀G = (1 + 2iC)R₀G*`. -/
private theorem quot_ward (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (h1 : d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ)) (h2 : d.C * d.Cᴴ = d.Cᴴ * d.C)
    (φ : Site l → ℝ) (rev : Bool) (ξ : Site l → ℂ) :
    srcOut d φ 0 (!rev) ξ = srcOut d φ 0 rev ξ +
      (if rev then 2 * Complex.I else -(2 * Complex.I)) •
        (cOp d φ 0 (!rev) *ᵥ srcOut d φ 0 rev ξ) := by
  have hr : ∀ x, ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
  -- `ξ = R₀η`
  obtain ⟨η, hη⟩ : ∃ η : Site l → ℂ, ξ = Rmat d *ᵥ η := by
    refine ⟨fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)⁻¹ * ξ x, funext fun x => ?_⟩
    unfold Rmat
    rw [mulVec_diagonal, mul_inv_cancel_left₀ (hr x)]
  have hC : d.C = Rmat d * d.G * Rmat d := by
    ext a b
    simp only [Rmat, RespData.C, of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    have h : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [← h]
    push_cast
    ring
  have hRh : (Rmat d)ᴴ = Rmat d := by
    unfold Rmat
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun a => Complex.conj_ofReal _)
  have hCh : d.Cᴴ = Rmat d * d.Gᴴ * Rmat d := by
    rw [hC, conjTranspose_mul, conjTranspose_mul, hRh, Matrix.mul_assoc]
  have e0 : srcOut d φ 0 false ξ = d.C *ᵥ η := by
    rw [hC, hη, ← mulVec_mulVec _ _ (Rmat d)]
    simp [srcOut, srcDer, derIter]
  have e1 : srcOut d φ 0 true ξ = d.Cᴴ *ᵥ η := by
    rw [hCh, hη, ← mulVec_mulVec _ _ (Rmat d)]
    simp [srcOut, srcDer, derIter]
  have c0 : cOp d φ 0 false = d.C := by simp [cOp]
  have c1 : cOp d φ 0 true = d.Cᴴ := by simp [cOp]
  cases rev
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [e0, e1, c1, mulVec_mulVec, ← h2, ← smul_mulVec, ← add_mulVec, neg_smul, ← h1]
    refine congrArg (· *ᵥ η) ?_
    abel
  · simp only [Bool.not_true, ↓reduceIte]
    rw [e0, e1, c0, mulVec_mulVec, ← smul_mulVec, ← add_mulVec, ← h1]
    refine congrArg (· *ᵥ η) ?_
    abel

/-- `√F₀* ≤ 2√F₀ + 8C²N₀` at a state with the hypotheses of §16, `F₀*` in the opposite orientation:
the bracket of `N₀` contains both orientations, the ceilings are assumed in one. -/
private theorem quot_opposite (gp : GuardPar) (sc : Schedule) (δ Amin KV KJ : ℝ)
    (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (ν : ℕ) (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (rev : Bool) (ξ : Site l → ℂ),
      Real.sqrt (outF d φ 0 (!rev) ξ) ≤
        2 * Real.sqrt (outF d φ 0 rev ξ) + 8 * C ^ 2 * outN d φ 0 rev ξ := by
  obtain ⟨C, hC, h⟩ := srcOp_bound gp sc δ Amin KV KJ hsc hq
  refine ⟨C, hC, fun l _ ν H0 E γ s Z G hN d hd φ hφ rev ξ => ?_⟩
  have hk : 0 + 3 ≤ sc.k := by
    have := hsc.1
    omega
  have hop := ((h l ν H0 E γ s Z G hN φ hφ (!rev) 0 hk).2.2 (srcOut d φ 0 rev ξ)).2
  obtain ⟨hHerm, hreal, hm, hβ, hroot, hG⟩ := commOps_root hN.sym hN.width.1 hN.dom
  have hg := hN.guard
  rw [← hd] at hop hm hβ hroot hG hg
  obtain ⟨-, h1, h2, -, -, -, hmass, -, -, -⟩ :=
    resp_markov hHerm hreal d hm hβ hroot hG hq hg.1
  have hc : ∀ a, 0 < d.mass a := fun a => (hmass a).1
  have hw := quot_ward d hβ (fun x => hroot.2.2 x) h1 h2 φ rev ξ
  have hz : ‖(if rev then 2 * Complex.I else -(2 * Complex.I) : ℂ)‖ = 2 := by
    cases rev <;> simp
  have hN0 : 0 ≤ l2sq (srcOut d φ 0 rev ξ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : wNorm 4 d.mass (srcOut d φ 0 (!rev) ξ) ≤
      wNorm 4 d.mass (srcOut d φ 0 rev ξ) + 2 * (C * Real.sqrt (l2sq (srcOut d φ 0 rev ξ))) := by
    rw [hw]
    refine (quot_wNorm_add hc _ _).trans (add_le_add le_rfl ?_)
    rw [quot_wNorm_smul hc, hz]
    exact mul_le_mul_of_nonneg_left hop zero_le_two
  have h0 : 0 ≤ wNorm 4 d.mass (srcOut d φ 0 (!rev) ξ) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _
  rw [quot_sqrt_outF, quot_sqrt_outF]
  refine (pow_le_pow_left₀ h0 hle 2).trans ?_
  have e : (C * Real.sqrt (l2sq (srcOut d φ 0 rev ξ))) ^ 2 = C ^ 2 * outN d φ 0 rev ξ := by
    rw [mul_pow, Real.sq_sqrt hN0, outN]
  nlinarith [sq_nonneg (wNorm 4 d.mass (srcOut d φ 0 rev ξ) -
    2 * (C * Real.sqrt (l2sq (srcOut d φ 0 rev ξ))))]

/-! ### The drift and the bracket of the metric -/

/-- `N₀ ≤ B`, and the drift and the bracket rate of `(Df)*(Im G)Df` relative to `B` under the
ceiling of `F₀` in one orientation, §16.3 [sub:sources-3]. -/
private theorem quot_base (KV KJ : ℝ) (ν : ℕ) (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ)
    (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) (h0 : ℝ) (hh : 0 ≤ h0) :
    ∃ CR : ℝ, 0 < CR ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ φ : Site l → ℝ, IsLip φ →
    ∀ (rev : Bool) (ξ : Site l → ℂ) (B : ℝ),
      (star ξ ⬝ᵥ ((stateData' H0 E γ (Z, s)).G *ᵥ ξ)).im ≤ B →
      outF (stateData' H0 E γ (Z, s)) φ 0 rev ξ ≤ h0 * B ^ 2 →
      0 ≤ (star ξ ⬝ᵥ ((stateData' H0 E γ (Z, s)).G *ᵥ ξ)).im ∧
      |genAt H0 E γ (fun d => srcR d (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ)) Z s| ≤
          CR * B * Real.sqrt γ ∧
        bracketAt H0 E γ (fun d => srcR d (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ)) Z s ≤
          CR * B ^ 2 * γ := by
  obtain ⟨C, hC, h⟩ := srcN0_rate KV KJ ν gp sc δ Amin hsc hq
  obtain ⟨Co, hCo, ho⟩ := quot_opposite gp sc δ Amin KV KJ hsc hq
  have hs0 := Real.sqrt_nonneg h0
  refine ⟨C * (1 + Real.sqrt h0 * (2 * Real.sqrt h0 + 8 * Co ^ 2)), by positivity, ?_⟩
  intro l _ H0 E γ s Z G hN φ hφ rev ξ B hB hF
  have hγ := hN.width.1
  -- `N₀` is the form at every state of the domain
  have hW : ∀ p ∈ rootDomain' H0 E γ, outN (stateData' H0 E γ p) φ 0 rev ξ =
      srcR (stateData' H0 E γ p) (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) ∧
      0 ≤ srcR (stateData' H0 E γ p) (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) := by
    rintro ⟨Z', s'⟩ hp
    have hw := srcR_ward hN.sym hγ hp (lipW (stateData' H0 E γ (Z', s')) φ) φ rev
      (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) 0 le_rfl
    rw [(quot_units H0 E hγ φ ξ (Z', s')).1] at hw
    exact ⟨hw.1, hw.2.1⟩
  have hev : ∀ᶠ p in nhds (Z, s), srcR (stateData' H0 E γ p)
      (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) = outN (stateData' H0 E γ p) φ 0 rev ξ :=
    Filter.mem_of_superset (((rootField_smooth' (l := l) E γ hγ).1 H0 hN.sym).1.mem_nhds hN.dom)
      fun p hp => (hW p hp).1.symm
  obtain ⟨eg, eb⟩ := quot_congr (Φ := fun d => srcR d (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ))
    (Ψ := fun d => outN d φ 0 rev ξ) hev
  obtain ⟨w1, w2⟩ := hW (Z, s) hN.dom
  rw [(quot_units H0 E hγ φ ξ (Z, s)).2] at w1 w2
  have hB0 := w2.trans hB
  obtain ⟨h1, h2⟩ := h l H0 E γ s Z G hN _ rfl φ hφ rev ξ
  have h3 := ho l ν H0 E γ s Z G hN _ rfl φ hφ rev ξ
  rw [w1] at h1 h3
  have hsF : Real.sqrt (outF (stateData' H0 E γ (Z, s)) φ 0 rev ξ) ≤ Real.sqrt h0 * B := by
    refine (Real.sqrt_le_sqrt hF).trans_eq ?_
    rw [Real.sqrt_mul hh, Real.sqrt_sq hB0]
  have hsF' : Real.sqrt (outF (stateData' H0 E γ (Z, s)) φ 0 (!rev) ξ) ≤
      (2 * Real.sqrt h0 + 8 * Co ^ 2) * B := by
    have := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 8 * Co ^ 2)
    linarith
  have hK : 0 ≤ Real.sqrt h0 * (2 * Real.sqrt h0 + 8 * Co ^ 2) := by positivity
  refine ⟨w2, ?_, ?_⟩
  · rw [eg]
    refine h1.trans ((mul_le_mul_of_nonneg_left hB (by positivity)).trans ?_)
    have : 0 ≤ C * (Real.sqrt h0 * (2 * Real.sqrt h0 + 8 * Co ^ 2)) * B * Real.sqrt γ := by
      positivity
    linarith
  · rw [eb]
    refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul hsF hsF' (Real.sqrt_nonneg _)
      (by positivity)) (by positivity)).trans ?_)
    have : 0 ≤ C * B ^ 2 * γ := by positivity
    linarith

/-- The share `ρ = κ|f|²/B` of the regularizer is in `[0, 1]`. -/
private theorem quot_share {d : RespData l} {κ : ℝ} {ξ : Site l → ℂ} (hκ : 0 ≤ κ)
    (hR : 0 ≤ srcR d ξ) : 0 ≤ srcRho d κ ξ ∧ srcRho d κ ξ ≤ 1 := by
  have hS : 0 ≤ κ * ∑ a, ‖ξ a‖ ^ 2 := mul_nonneg hκ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold srcRho srcB
  exact ⟨div_nonneg hS (add_nonneg hR hS), div_le_one_of_le₀ (by linarith) (add_nonneg hR hS)⟩

/-- `B_s(f) > 0` for `f ≠ 0`. -/
private theorem quot_pos {d : RespData l} {κ : ℝ} {n : ℕ} {D : Matrix (Site l) (Fin n) ℂ}
    {f : Fin n → ℂ} (hR : 0 ≤ (star (D *ᵥ f) ⬝ᵥ (d.G *ᵥ (D *ᵥ f))).im) (hκ : 0 < κ) (hf : f ≠ 0) :
    0 < mapForm d κ D f :=
  add_pos_of_nonneg_of_pos hR (mul_pos hκ (quot_sum_pos hf))

/-- `Im⟨ξ, Gξ⟩ ≥ 0` at a state of the root domain. -/
private theorem quot_form_nonneg {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) :
    0 ≤ (star ξ ⬝ᵥ ((stateData' H0 E γ (Z, s)).G *ᵥ ξ)).im := by
  have h := (srcR_ward hH hγ hp 0 0 false (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) 1 zero_le_one).2.1
  rwa [(quot_units H0 E hγ 0 ξ (Z, s)).2] at h

/-- The outputs of `ξ = 0` vanish. -/
private theorem quot_out_zero (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) :
    outN d φ j rev 0 = 0 ∧ outF d φ j rev 0 = 0 := by
  unfold outN outF srcOut
  rw [mulVec_zero]
  constructor
  · simp [l2sq]
  · unfold wNorm
    simp

/-! ### The variables `N_j/B` and `F_j/B²` -/

/-- `N_j/B_s` for `j ≥ 1`, §16.3 [sub:sources-3]: with a ceiling `H_j` above the lower ones, the
rate is `j/2` less the share of the regularizer, and the variable satisfies the damped inequality.
`C_j⁰` depends on `K_V`, `K_J`, `j` only. -/
theorem quotN_rate (KV KJ : ℝ) (j ν : ℕ) (hj : 1 ≤ j) (hν : 2 * j + 2 ≤ ν) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    0 ≤ gp.q → gp.q < 1 → j + 3 ≤ sc.k → ∀ HN HF : ℕ → ℝ,
    800 / 49 * (C1 * (∑ a ∈ Finset.range j, HN a) + 1) ≤ HN j →
    ∃ γ0 CH : ℝ, 0 < γ0 ∧ 0 < CH ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → γ ≤ γ0 → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (n : ℕ) (D : Matrix (Site l) (Fin n) ℂ) (K₀ r : ℝ), 0 < K₀ →
    ∀ (rev : Bool) (g f : Fin n → ℂ), f ≠ 0 →
      (∀ a ≤ j, outN d φ a rev (D *ᵥ f) ≤ HN a * mapForm d (srcKap K₀ r s) D f ∧
        outF d φ a rev (D *ᵥ f) ≤ HF a * mapForm d (srcKap K₀ r s) D f ^ 2) →
      QuotRate H0 E γ s Z K₀ r φ D j rev g f 0 (HN j) (j / 2) CH := by
  obtain ⟨C1, hC1, h1⟩ := srcN_rate_ceil KV KJ j ν hj hν
  refine ⟨C1, hC1, fun gp sc δ Amin hsc hq0 hq1 hjk HN HF hH => ?_⟩
  obtain ⟨C, hC, h2⟩ := h1 gp sc δ Amin hsc hq0 hq1 hjk fun a => |HN a| + |HF a|
  obtain ⟨CR, hCR, h3⟩ := quot_base KV KJ ν gp sc δ Amin hsc ⟨hq0, hq1⟩ |HF 0| (abs_nonneg _)
  obtain ⟨γ0, CH, hγ0, hCH, h4⟩ := srcDiv_Ndrift j hj C1 C CR hC1.le HN hH
  refine ⟨γ0, CH, hγ0, hCH, ?_⟩
  intro l _ H0 E γ s Z G hN hγγ d hd φ hφ n D K₀ r hK rev g f hf hceil
  subst hd
  have hγ := hN.width.1
  have hκ : 0 < srcKap K₀ r s := mul_pos hK (Real.exp_pos _)
  have hR := quot_form_nonneg hN.sym hγ hN.dom (D *ᵥ f)
  have hB : 0 < mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D f := quot_pos hR hκ hf
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hvar : ∀ (d : RespData l) (κ : ℝ), mapVar d κ φ D j rev g f 0 =
      outN d φ j rev (D *ᵥ f) / mapForm d κ D f := fun d κ => by simp [mapVar]
  by_cases hD : D *ᵥ f = 0
  · refine quot_zero (fun d κ => by rw [hvar, hD, (quot_out_zero d φ j rev).1, zero_div]) ?_
      (by linarith) (mul_nonneg hCH.le hγ.le)
    have h := (hceil j le_rfl).1
    rw [hD, (quot_out_zero _ φ j rev).1] at h
    exact nonneg_of_mul_nonneg_left h hB
  obtain ⟨Cκ, hCκ⟩ := quot_form H0 E hγ D r hK hf hD
  have hu := quot_units H0 E hγ φ (D *ᵥ f)
  have hBs := hCκ (Z, s)
  dsimp only at hBs
  -- the rates of `N_j` and of the form
  obtain ⟨a1, a2⟩ := h2 l H0 E γ s Z G hN _ rfl φ hφ rev (D *ᵥ f) _ hB.le fun a ha =>
    ⟨(hceil a ha).1.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) hB.le),
     (hceil a ha).2.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (sq_nonneg _))⟩
  have hle : (star (D *ᵥ f) ⬝ᵥ ((stateData' H0 E γ (Z, s)).G *ᵥ (D *ᵥ f))).im ≤
      mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D f :=
    le_add_of_nonneg_right (mul_pos hκ (quot_sum_pos hf)).le
  obtain ⟨-, b1, b2⟩ := h3 l H0 E γ s Z G hN φ hφ rev (D *ᵥ f) _ hle
    ((hceil 0 (Nat.zero_le _)).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))
  -- the outputs in the units of the generator
  have hz : ∀ (p : (Site l → ℝ) × ℝ) (a : ℕ), sqSum (zj (stateData' H0 E γ p)
      (lipW (stateData' H0 E γ p) φ) a rev (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f))) =
        outN (stateData' H0 E γ p) φ a rev (D *ᵥ f) := fun p a => by
    rw [(hu p).1]
    simp only [sqSum, outN, l2sq]
  obtain ⟨eg, eb⟩ := quot_congr (H0 := H0) (E := E) (γ := γ) (s := s) (Z := Z)
    (Φ := fun d => sqSum (zj d (lipW d φ) j rev (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f))))
    (Ψ := fun d => outN d φ j rev (D *ᵥ f)) (Filter.Eventually.of_forall fun p => hz p j)
  have hv : ∀ p : (Site l → ℝ) × ℝ, normN (stateData' H0 E γ p) (kappaReg Cκ 0 p.2) φ j rev
      (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f)) =
        mapVar (stateData' H0 E γ p) (srcKap K₀ r p.2) φ D j rev g f 0 := fun p => by
    rw [hvar, normN, hz, hCκ]
  have hξ : (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f)) ≠ 0 :=
    smul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.2
      (Real.sqrt_pos.2 (one_div_pos.2 hγ)).ne')) hD
  have hρ := quot_share (d := stateData' H0 E γ (Z, s)) (κ := kappaReg Cκ 0 s)
    (ξ := ((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f))
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (by rw [(hu (Z, s)).2]; exact hR)
  have key := h4 l H0 E γ s Cκ 0 Z φ rev _ hN.sym hγ hγγ hξ hN.dom
    (by rw [eg, hBs]; simp only [hz]; linarith)
    (by rw [eb, hBs]; linarith) (by rw [hBs]; exact b1) (by rw [hBs]; exact b2)
    (fun a ha => by rw [normN, hz, hBs, div_le_iff₀ hB]; exact (hceil a ha).1)
  simp only [hv] at key
  exact ⟨_, by linarith [hρ.2], by linarith [hρ.1], key.1, key.2⟩

/-- `F_j/B_s²` for `j ≥ 0`, §16.3 [sub:sources-3]: the ceiling is chosen after the ceilings of
`N_d`, `d ≤ j`, and the rate is `1/2 + 2j` less the share of the regularizer. `C_j¹` depends on
`K_V`, `K_J`, `j` only. -/
theorem quotF_rate (KV KJ : ℝ) (j ν : ℕ) (hν : 2 * j + 2 ≤ ν) :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    0 ≤ gp.q → gp.q < 1 → j + 3 ≤ sc.k → ∀ HN HF : ℕ → ℝ,
    50 / 3 * (C2 ^ 2 * (∑ a ∈ Finset.range (j + 1), HN a) ^ 2 / 2 + 1) ≤ HF j →
    ∃ γ0 CH : ℝ, 0 < γ0 ∧ 0 < CH ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → γ ≤ γ0 → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (n : ℕ) (D : Matrix (Site l) (Fin n) ℂ) (K₀ r : ℝ), 0 < K₀ →
    ∀ (rev : Bool) (g f : Fin n → ℂ), f ≠ 0 →
      (∀ a ≤ j, outN d φ a rev (D *ᵥ f) ≤ HN a * mapForm d (srcKap K₀ r s) D f ∧
        outF d φ a rev (D *ᵥ f) ≤ HF a * mapForm d (srcKap K₀ r s) D f ^ 2) →
      QuotRate H0 E γ s Z K₀ r φ D j rev g f 1 (HF j) (1 + 2 * j) CH := by
  obtain ⟨C2, hC2, h1⟩ := srcF_rate_ceil KV KJ j ν hν
  refine ⟨C2, hC2, fun gp sc δ Amin hsc hq0 hq1 hjk HN HF hH => ?_⟩
  obtain ⟨C, hC, h2⟩ := h1 gp sc δ Amin hsc hq0 hq1 hjk fun a => |HN a| + |HF a|
  obtain ⟨CR, hCR, h3⟩ := quot_base KV KJ ν gp sc δ Amin hsc ⟨hq0, hq1⟩ |HF 0| (abs_nonneg _)
  obtain ⟨γ0, CH, hγ0, hCH, h4⟩ := srcDiv_Fdrift j C2 C CR HN HF hH
  refine ⟨γ0, CH, hγ0, hCH, ?_⟩
  intro l _ H0 E γ s Z G hN hγγ d hd φ hφ n D K₀ r hK rev g f hf hceil
  subst hd
  have hγ := hN.width.1
  have hκ : 0 < srcKap K₀ r s := mul_pos hK (Real.exp_pos _)
  have hR := quot_form_nonneg hN.sym hγ hN.dom (D *ᵥ f)
  have hB : 0 < mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D f := quot_pos hR hκ hf
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hvar : ∀ (d : RespData l) (κ : ℝ), mapVar d κ φ D j rev g f 1 =
      outF d φ j rev (D *ᵥ f) / mapForm d κ D f ^ 2 := fun d κ => by simp [mapVar]
  by_cases hD : D *ᵥ f = 0
  · refine quot_zero (fun d κ => by rw [hvar, hD, (quot_out_zero d φ j rev).2, zero_div]) ?_
      (by linarith) (mul_nonneg hCH.le hγ.le)
    have h := (hceil j le_rfl).2
    rw [hD, (quot_out_zero _ φ j rev).2] at h
    exact nonneg_of_mul_nonneg_left h (pow_pos hB 2)
  obtain ⟨Cκ, hCκ⟩ := quot_form H0 E hγ D r hK hf hD
  have hu := quot_units H0 E hγ φ (D *ᵥ f)
  have hBs := hCκ (Z, s)
  dsimp only at hBs
  -- the rates of `F_j` and of the form
  obtain ⟨a1, a2⟩ := h2 l H0 E γ s Z G hN _ rfl φ hφ rev (D *ᵥ f) _ hB.le fun a ha =>
    ⟨(hceil a ha).1.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) hB.le),
     (hceil a ha).2.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (sq_nonneg _))⟩
  have hle : (star (D *ᵥ f) ⬝ᵥ ((stateData' H0 E γ (Z, s)).G *ᵥ (D *ᵥ f))).im ≤
      mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D f :=
    le_add_of_nonneg_right (mul_pos hκ (quot_sum_pos hf)).le
  obtain ⟨-, b1, b2⟩ := h3 l H0 E γ s Z G hN φ hφ rev (D *ᵥ f) _ hle
    ((hceil 0 (Nat.zero_le _)).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))
  -- the outputs in the units of the generator
  have hz : ∀ (p : (Site l → ℝ) × ℝ) (a : ℕ), sqSum (zj (stateData' H0 E γ p)
      (lipW (stateData' H0 E γ p) φ) a rev (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f))) =
        outN (stateData' H0 E γ p) φ a rev (D *ᵥ f) := fun p a => by
    rw [(hu p).1]
    simp only [sqSum, outN, l2sq]
  have hz4 : ∀ (p : (Site l → ℝ) × ℝ) (a : ℕ), wNorm 4 (stateData' H0 E γ p).mass
      (zj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) φ) a rev
        (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f))) ^ 4 =
        outF (stateData' H0 E γ p) φ a rev (D *ᵥ f) := fun p a => by
    rw [(hu p).1, outF]
  have hz2 : wNorm 4 (stateData' H0 E γ (Z, s)).mass
      (zj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ) j rev
        (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f))) ^ 2 =
        Real.sqrt (outF (stateData' H0 E γ (Z, s)) φ j rev (D *ᵥ f)) := by
    rw [(hu (Z, s)).1, quot_sqrt_outF]
  obtain ⟨eg, eb⟩ := quot_congr (H0 := H0) (E := E) (γ := γ) (s := s) (Z := Z)
    (Φ := fun d => wNorm 4 d.mass
      (zj d (lipW d φ) j rev (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f))) ^ 4)
    (Ψ := fun d => outF d φ j rev (D *ᵥ f)) (Filter.Eventually.of_forall fun p => hz4 p j)
  have hv : ∀ p : (Site l → ℝ) × ℝ, normF (stateData' H0 E γ p) (kappaReg Cκ 0 p.2) φ j rev
      (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f)) =
        mapVar (stateData' H0 E γ p) (srcKap K₀ r p.2) φ D j rev g f 1 := fun p => by
    rw [hvar, normF, hz4, hCκ]
  have hξ : (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f)) ≠ 0 :=
    smul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.2
      (Real.sqrt_pos.2 (one_div_pos.2 hγ)).ne')) hD
  have hρ := quot_share (d := stateData' H0 E γ (Z, s)) (κ := kappaReg Cκ 0 s)
    (ξ := ((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f))
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (by rw [(hu (Z, s)).2]; exact hR)
  have key := h4 l H0 E γ s Cκ 0 Z φ rev _ hN.sym hγ hγγ hξ hN.dom
    (by rw [eg, hBs, hz4, hz2]; simp only [hz]; linarith)
    (by rw [eb, hBs]; linarith) (by rw [hBs]; exact b1) (by rw [hBs]; exact b2)
    (fun a ha => by rw [normN, hz, hBs, div_le_iff₀ hB]; exact (hceil a ha).1)
    (by rw [normF, hz4, hBs, div_le_iff₀ (pow_pos hB 2)]; exact (hceil j le_rfl).2)
  simp only [hv] at key
  exact ⟨_, by linarith [hρ.2], by linarith [hρ.1], key.1, key.2⟩

end AndersonEdge
