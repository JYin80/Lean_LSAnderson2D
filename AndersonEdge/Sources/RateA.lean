module

public import AndersonEdge.Sources.Commute

/-!
# The drift and the bracket of the pairings

§16.2 [sub:sources-2] after (16.3) [eq:F60]: `A_j = η*∂^jGξ` with errors relative to the outputs of
`η` and `ξ`, in opposite orientations, and the form with the provisional ceilings.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### The adjoint -/

/-- `(∂^jM)_xz = (w_x − w_z)^j M_xz`, §16.1 [sub:sources-1]. -/
private theorem rateA_iter_apply (w : Site l → ℝ) (j : ℕ) (M : Matrix (Site l) (Site l) ℂ)
    (x z : Site l) : derIter w j M x z = ((w x - w z : ℝ) : ℂ) ^ j * M x z := by
  induction j with
  | zero => simp [derIter]
  | succ j ih =>
    have e : derIter w (j + 1) M = der w (derIter w j M) :=
      Function.iterate_succ_apply' (der w) j M
    rw [e]
    simp only [der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- `(∂^jG)* = (−1)^j ∂^j(G*)`, in either orientation, §16.2 [sub:sources-2]. -/
private theorem rateA_adj (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) :
    (srcDer d φ j rev)ᴴ = (-1 : ℂ) ^ j • srcDer d φ j (!rev) := by
  ext x z
  have h : star ((if rev then d.Gᴴ else d.G) z x) = (if !rev then d.Gᴴ else d.G) x z := by
    cases rev <;> simp [conjTranspose_apply]
  have e : ((lipW d φ z - lipW d φ x : ℝ) : ℂ) =
      -1 * ((lipW d φ x - lipW d φ z : ℝ) : ℂ) := by
    push_cast
    ring
  rw [conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
  unfold srcDer
  rw [rateA_iter_apply, rateA_iter_apply, star_mul', h, star_pow, Complex.star_def,
    Complex.conj_ofReal, e, mul_pow]
  ring

/-- `u*Mv = (M*u)*v`. -/
private theorem rateA_move (M : Matrix (Site l) (Site l) ℂ) (u v : Site l → ℂ) :
    star u ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ u) ⬝ᵥ v := by
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

/-- `η*(∂^aG)u = (−1)^a (∂^a(G*)η)*u`: the commutator passes to the other vector. -/
private theorem rateA_pair_move (d : RespData l) (φ : Site l → ℝ) (a : ℕ) (rev : Bool)
    (η u : Site l → ℂ) :
    star η ⬝ᵥ (srcDer d φ a rev *ᵥ u) =
      (-1 : ℂ) ^ a * (star (srcDer d φ a (!rev) *ᵥ η) ⬝ᵥ u) := by
  rw [rateA_move, rateA_adj, smul_mulVec, star_smul, smul_dotProduct, smul_eq_mul, star_pow,
    star_neg, star_one]

/-- `R₀ = diag √(βy)` is Hermitian. -/
private theorem rateA_Rmat_herm (d : RespData l) : (Rmat d)ᴴ = Rmat d := by
  unfold Rmat
  rw [diagonal_conjTranspose]
  exact congrArg diagonal (funext fun a => Complex.conj_ofReal _)

/-- `η*(∂^aG)R₀u = (−1)^a Z_a(η)*u`, with `Z_a(η)` in the opposite orientation. -/
private theorem rateA_pair_out (d : RespData l) (φ : Site l → ℝ) (a : ℕ) (rev : Bool)
    (η u : Site l → ℂ) :
    star η ⬝ᵥ (srcDer d φ a rev *ᵥ (Rmat d *ᵥ u)) =
      (-1 : ℂ) ^ a * (star (srcOut d φ a (!rev) η) ⬝ᵥ u) := by
  rw [rateA_pair_move, rateA_move (Rmat d), rateA_Rmat_herm]
  unfold srcOut
  rw [← mulVec_mulVec]

/-! ### The matrices and the outputs -/

/-- `C_a = R₀(∂^aG)R₀`, either orientation, §16.1 [sub:sources-1]. -/
private theorem rateA_cOp (d : RespData l) (hβ : 0 ≤ d.β) (φ : Site l → ℝ) (a : ℕ) (rev : Bool) :
    cOp d φ a rev = Rmat d * srcDer d φ a rev * Rmat d := by
  have hC : ∀ x z, (if rev then d.Cᴴ else d.C) x z =
      (Real.sqrt (d.β * d.y x) : ℂ) * (if rev then d.Gᴴ else d.G) x z *
        (Real.sqrt (d.β * d.y z) : ℂ) := by
    intro x z
    have h : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, RespData.C, of_apply]
      rw [Real.sqrt_mul hβ, Real.sqrt_mul hβ, ← h]
      push_cast
      ring
    · simp only [↓reduceIte, RespData.C, of_apply, conjTranspose_apply, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      rw [Real.sqrt_mul hβ, Real.sqrt_mul hβ, ← h]
      push_cast
      ring
  have hi : ∀ (n : ℕ) (x z : Site l),
      cOp d φ n rev x z = ((lipW d φ x - lipW d φ z : ℝ) : ℂ) ^ n *
        (if rev then d.Cᴴ else d.C) x z := by
    intro n x z
    unfold cOp
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp only [commW, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
      push_cast
      ring
  ext x z
  rw [hi, hC]
  unfold Rmat srcDer
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, rateA_iter_apply]
  ring

/-- `𝔪 = 1/γ` at every state. -/
private theorem rateA_state_m (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) : (stateData' H0 E γ p).m = 1 / γ := by
  simp only [stateData']

/-- `∂^jG′ = 𝔪∂^jG` for `G′ = 𝔪G`, either orientation. -/
private theorem rateA_gj (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) :
    gj d (lipW d φ) j rev = (d.m : ℂ) • srcDer d φ j rev := by
  have h : (if rev then (gPr d)ᴴ else gPr d) = (d.m : ℂ) • (if rev then d.Gᴴ else d.G) := by
    cases rev
    · simp [gPr]
    · simp [gPr, conjTranspose_smul]
  unfold gj srcDer derIter
  rw [h]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    unfold commW der diagR
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- The pairing of `G/γ` with the fixed vector `γη` is the pairing of `G` with `η`. -/
private theorem rateA_pair_gj (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (η ξ : Site l → ℂ) {γ : ℝ} (hγ : 0 < γ) (hm : d.m = 1 / γ) :
    star ((γ : ℂ) • η) ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ) = srcPair d φ j rev η ξ := by
  have h0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ.ne'
  unfold srcPair
  rw [rateA_gj, hm, smul_mulVec, star_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast
  field_simp

/-- The noise coefficients and the generator of a constant multiple. -/
private theorem rateA_const_mul {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ i, noiseCoef γ (fun p' => c * F p') p i = c * noiseCoef γ F p i) ∧
      gen γ (fun p' => c * F p') p = c * gen γ F p := by
  have h := gen_prod_rule hγ (contDiffAt_const (c := c)) hF
  have h0 : ∀ i, noiseCoef γ (fun _ : (Site l → ℝ) × ℝ => c) p i = 0 := fun i => by
    simp [noiseCoef]
  have h1 : gen γ (fun _ : (Site l → ℝ) × ℝ => c) p = 0 := by
    simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]
  refine ⟨fun i => by rw [h.1 i, h0 i, zero_mul, zero_add], ?_⟩
  rw [h.2, h1]
  simp [h0]

/-! ### The generator and the bracket of the pairing -/

/-- The generator of both parts of `A_j` and the sum of their bracket rates in terms of the drift
and the noise of the entries of `∂^jGξ`, §16.2 [sub:sources-2]. -/
private theorem rateA_formula {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (φ : Site l → ℝ) (j : ℕ)
    (rev : Bool) (η ξ : Site l → ℂ) :
    (∀ im, genAt H0 E γ (fun d' => partC im (srcPair d' φ j rev η ξ)) Z s =
      partC im (∑ x, star (η x) *
        gen γ (fun p => (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x) (Z, s))) ∧
    bracketAt H0 E γ (fun d' => partC false (srcPair d' φ j rev η ξ)) Z s +
        bracketAt H0 E γ (fun d' => partC true (srcPair d' φ j rev η ξ)) Z s =
      ∑ i, ‖∑ x, star (η x) *
        noiseCoef γ (fun p => (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x) (Z, s) i‖ ^ 2 := by
  have h0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ.ne'
  set F : Site l → (Site l → ℝ) × ℝ → ℂ :=
    fun x p => (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x with hFdef
  set η' : Site l → ℂ := (γ : ℂ) • η with hη'
  have hent : ∀ x, gEnt H0 E γ φ j rev ξ x = fun p => (γ : ℂ)⁻¹ * F x p := by
    intro x
    funext p
    unfold gEnt
    rw [rateA_gj, rateA_state_m, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    simp only [hFdef]
    push_cast
    rw [one_div]
  have hF : ∀ x, ContDiffAt ℝ 2 (F x) (Z, s) := by
    intro x
    have h := (contDiffAt_const (c := (γ : ℂ))).mul (sgen_gEnt_smooth hH hγ hp φ j rev ξ x)
    rw [hent x] at h
    simpa only [mul_inv_cancel_left₀ h0] using h
  have hterm : ∀ (x : Site l) (g : ℂ), star (η' x) * ((γ : ℂ)⁻¹ * g) = star (η x) * g := by
    intro x g
    simp only [hη', Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    field_simp
  have hgen : ∀ x, star (η' x) * gen γ (gEnt H0 E γ φ j rev ξ x) (Z, s) =
      star (η x) * gen γ (F x) (Z, s) := by
    intro x
    rw [hent x, (rateA_const_mul hγ _ (hF x)).2, hterm]
  have hnoise : ∀ x i, star (η' x) * noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i =
      star (η x) * noiseCoef γ (F x) (Z, s) i := by
    intro x i
    rw [hent x, (rateA_const_mul hγ _ (hF x)).1 i, hterm]
  have hre : fOf H0 E γ (fun d' => partC false (srcPair d' φ j rev η ξ)) =
      fOf H0 E γ (fun d' => (star η' ⬝ᵥ (gj d' (lipW d' φ) j rev *ᵥ ξ)).re) := by
    funext t Y
    simp only [fOf, partC, Bool.false_eq_true, ↓reduceIte, hη',
      rateA_pair_gj _ φ j rev η ξ hγ (rateA_state_m H0 E γ (Y, t))]
  have him : fOf H0 E γ (fun d' => partC true (srcPair d' φ j rev η ξ)) =
      fOf H0 E γ (fun d' => (star η' ⬝ᵥ (gj d' (lipW d' φ) j rev *ᵥ ξ)).im) := by
    funext t Y
    simp only [fOf, partC, ↓reduceIte, hη',
      rateA_pair_gj _ φ j rev η ξ hγ (rateA_state_m H0 E γ (Y, t))]
  obtain ⟨g1, g2, g3⟩ := srcA_genAt H0 E γ Z s hH hγ hp φ j rev η' ξ
  refine ⟨fun im => ?_, ?_⟩
  · cases im
    · have e : genAt H0 E γ (fun d' => partC false (srcPair d' φ j rev η ξ)) Z s =
          genAt H0 E γ (fun d' => (star η' ⬝ᵥ (gj d' (lipW d' φ) j rev *ᵥ ξ)).re) Z s := by
        unfold genAt
        rw [hre]
      rw [e, g1, Finset.sum_congr rfl fun x _ => hgen x]
      simp only [partC, Bool.false_eq_true, ↓reduceIte, hFdef]
    · have e : genAt H0 E γ (fun d' => partC true (srcPair d' φ j rev η ξ)) Z s =
          genAt H0 E γ (fun d' => (star η' ⬝ᵥ (gj d' (lipW d' φ) j rev *ᵥ ξ)).im) Z s := by
        unfold genAt
        rw [him]
      rw [e, g2, Finset.sum_congr rfl fun x _ => hgen x]
      simp only [partC, ↓reduceIte, hFdef]
  · have e1 : bracketAt H0 E γ (fun d' => partC false (srcPair d' φ j rev η ξ)) Z s =
        bracketAt H0 E γ (fun d' => (star η' ⬝ᵥ (gj d' (lipW d' φ) j rev *ᵥ ξ)).re) Z s := by
      unfold bracketAt
      rw [hre]
    have e2 : bracketAt H0 E γ (fun d' => partC true (srcPair d' φ j rev η ξ)) Z s =
        bracketAt H0 E γ (fun d' => (star η' ⬝ᵥ (gj d' (lipW d' φ) j rev *ᵥ ξ)).im) Z s := by
      unfold bracketAt
      rw [him]
    rw [e1, e2, g3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun x _ => hnoise x i]

/-- The drift of `A_j` plus `jA_j/2` is `∑ j!/(a!b!c!) (−1)^a Z_a(η)*(∂^bV₁)Z_c(ξ)`, with
`Z_a(η)` in the opposite orientation, (16.2) [eq:F59]. -/
private theorem rateA_drift {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {d : RespData l}
    (hd : d = stateData' H0 E γ (Z, s)) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (η ξ : Site l → ℂ) :
    (∑ x, star (η x) *
        gen γ (fun p => (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x) (Z, s)) +
        (j : ℂ) / 2 * srcPair d φ j rev η ξ =
      ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1 - a),
        ((j.factorial / (a.factorial * b.factorial * (j - a - b).factorial) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ a * (star (srcOut d φ a (!rev) η) ⬝ᵥ
            (vOp d φ b rev *ᵥ srcOut d φ (j - a - b) rev ξ))) := by
  obtain ⟨-, -, -, hβ, hν, -⟩ := commOps_root hH hγ hp
  rw [← hd] at hβ hν
  set F : Site l → (Site l → ℝ) × ℝ → ℂ :=
    fun x p => (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x with hFdef
  set Ev : Site l → ℂ := ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1 - a),
    ((j.factorial / (a.factorial * b.factorial * (j - a - b).factorial) : ℝ) : ℂ) •
      (srcDer d φ a rev *ᵥ (Rmat d *ᵥ (vOp d φ b rev *ᵥ srcOut d φ (j - a - b) rev ξ)))
    with hEv
  have hD : srcDrift d φ j rev ξ = Rmat d *ᵥ Ev := by
    unfold srcDrift
    rw [hEv, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mulVec_smul, rateA_cOp d hβ.le]
    simp only [← mulVec_mulVec]
  have hpt : ∀ x, gen γ (F x) (Z, s) + (j : ℂ) / 2 * (srcDer d φ j rev *ᵥ ξ) x = Ev x := by
    intro x
    have hr : (Real.sqrt (d.β * d.y x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hν.2.2 x))).ne'
    have hout : srcOut d φ j rev ξ x =
        (Real.sqrt (d.β * d.y x) : ℂ) * (srcDer d φ j rev *ᵥ ξ) x := by
      unfold srcOut Rmat
      rw [← mulVec_mulVec, mulVec_diagonal]
    have hDx : srcDrift d φ j rev ξ x = (Real.sqrt (d.β * d.y x) : ℂ) * Ev x := by
      rw [hD]
      unfold Rmat
      rw [mulVec_diagonal]
    have h := srcOut_drift hH hγ hp φ j rev ξ x
    rw [← hd, hDx, hout] at h
    refine mul_left_cancel₀ hr ?_
    simp only [hFdef]
    linear_combination h
  have hsum : (∑ x, star (η x) * gen γ (F x) (Z, s)) + (j : ℂ) / 2 * srcPair d φ j rev η ξ =
      star η ⬝ᵥ Ev := by
    unfold srcPair dotProduct
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hpt x, Pi.star_apply]
    ring
  simp only [hFdef] at hsum
  rw [hsum, hEv, dotProduct_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dotProduct_smul, smul_eq_mul, rateA_pair_out]

/-- The noise of `A_j` in the direction `i` is `−∑_a C(j,a)(−1)^a Z_a(η)* Ξ_i Z_{j−a}(ξ)`, with
`Z_a(η)` in the opposite orientation, (16.2) [eq:F59]. -/
private theorem rateA_noise {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {d : RespData l}
    (hd : d = stateData' H0 E γ (Z, s)) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (η ξ : Site l → ℂ) (i : Site l) :
    ∑ x, star (η x) *
        noiseCoef γ (fun p => (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x) (Z, s) i =
      -∑ a ∈ Finset.range (j + 1), ((j.choose a : ℂ) * (-1 : ℂ) ^ a) *
        (star (srcOut d φ a (!rev) η) ⬝ᵥ
          (diagonal (srcXi d rev i) *ᵥ srcOut d φ (j - a) rev ξ)) := by
  obtain ⟨-, -, -, hβ, hν, -⟩ := commOps_root hH hγ hp
  rw [← hd] at hβ hν
  set Ev : Site l → ℂ := ∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
    (srcDer d φ a rev *ᵥ
      (Rmat d *ᵥ (diagonal (srcXi d rev i) *ᵥ srcOut d φ (j - a) rev ξ))) with hEv
  have hD : (∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
      ((cOp d φ a rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ (j - a) rev ξ)) =
      Rmat d *ᵥ Ev := by
    rw [hEv, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mulVec_smul, rateA_cOp d hβ.le]
    simp only [← mulVec_mulVec]
  have hpt : ∀ x,
      noiseCoef γ (fun p => (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x) (Z, s) i =
        -Ev x := by
    intro x
    have hr : (Real.sqrt (d.β * d.y x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hν.2.2 x))).ne'
    have h := srcOut_noise hH hγ hp φ j rev ξ x i
    rw [← hd, hD] at h
    have hR : (Rmat d *ᵥ Ev) x = (Real.sqrt (d.β * d.y x) : ℂ) * Ev x := by
      unfold Rmat
      rw [mulVec_diagonal]
    rw [hR] at h
    refine mul_left_cancel₀ hr ?_
    rw [h, mul_neg]
  have hsum : ∑ x, star (η x) *
      noiseCoef γ (fun p => (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x) (Z, s) i =
      -(star η ⬝ᵥ Ev) := by
    unfold dotProduct
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hpt x, Pi.star_apply, mul_neg]
  rw [hsum, hEv, dotProduct_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
  rw [dotProduct_smul, smul_eq_mul, rateA_pair_out, mul_assoc]

/-! ### The covariance and the sums -/

/-- `|u*v| ≤ ‖u‖₂‖v‖₂`. -/
private theorem rateA_dot_le (u v : Site l → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ Real.sqrt (l2sq u) * Real.sqrt (l2sq v) := by
  unfold dotProduct l2sq
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  rw [norm_mul, Pi.star_apply, norm_star]

/-- `‖v‖⁴_{4,c} = ∑|v|⁴/c`. -/
private theorem rateA_wNorm_pow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v ^ 4 = ∑ a, ‖v a‖ ^ 4 / c a := by
  have h0 : 0 ≤ ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖v a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have h1 : wNorm 4 c v ^ 4 = ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖v a‖ ^ (4 : ℝ) := by
    unfold wNorm
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_inv_mul]

/-- `∑|U|²|V|²/c ≤ ‖U‖²_{4,c}‖V‖²_{4,c}`. -/
private theorem rateA_holder {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (U V : Site l → ℂ) :
    ∑ a, ‖U a‖ ^ 2 * ‖V a‖ ^ 2 / c a ≤ wNorm 4 c U ^ 2 * wNorm 4 c V ^ 2 := by
  have hsq : ∀ W : Site l → ℂ,
      Real.sqrt (∑ a, (‖W a‖ ^ 2 / Real.sqrt (c a)) ^ 2) = wNorm 4 c W ^ 2 := by
    intro W
    have e : ∑ a, (‖W a‖ ^ 2 / Real.sqrt (c a)) ^ 2 = (wNorm 4 c W ^ 2) ^ 2 := by
      rw [← pow_mul, rateA_wNorm_pow hc]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [div_pow, Real.sq_sqrt (hc a).le, ← pow_mul]
    rw [e, Real.sqrt_sq (sq_nonneg _)]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun a => ‖U a‖ ^ 2 / Real.sqrt (c a)) (fun a => ‖V a‖ ^ 2 / Real.sqrt (c a))
  rw [hsq U, hsq V] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
  rw [div_mul_div_comm, Real.mul_self_sqrt (hc a).le]

/-- The covariance (14.3) [eq:F22] of `Ξ` tested with `conj(U)V/c`:
`∑_i |U*Ξ_iV|² ≤ γ(1−q)^{-2} ‖U‖²_{4,c}‖V‖²_{4,c}`. -/
private theorem rateA_cov {H0 : Matrix (Site l) (Site l) ℂ} {E γ s q : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {d : RespData l}
    (hd : d = stateData' H0 E γ (Z, s)) (hq : 0 ≤ q ∧ q < 1)
    (hQ : OpNormLe (analyticQ d.G d.β) q) (rev : Bool) (U V : Site l → ℂ) :
    ∑ i, ‖star U ⬝ᵥ (diagonal (srcXi d rev i) *ᵥ V)‖ ^ 2 ≤
      γ / (1 - q) ^ 2 * (wNorm 4 d.mass U ^ 2 * wNorm 4 d.mass V ^ 2) := by
  obtain ⟨hHerm, hreal, hm, hβ, hν, hG⟩ := commOps_root hH hγ hp
  rw [← hd] at hm hβ hν hG
  have hmγ : d.m = 1 / γ := by rw [hd]; exact rateA_state_m H0 E γ (Z, s)
  have hmass : ∀ x, 0 < d.mass x := fun x => mul_pos (div_pos hβ hm) (pow_pos (hν.2.2 x) 2)
  set f : Site l → ℂ := fun a =>
    (if rev then U a * star (V a) else star (U a) * V a) / (d.mass a : ℂ) with hf
  have hmf : ∀ a, (d.mass a : ℂ) * f a = if rev then U a * star (V a) else star (U a) * V a := by
    intro a
    rw [hf]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hmass a).ne')
  have hT : ∀ i, ‖star U ⬝ᵥ (diagonal (srcXi d rev i) *ᵥ V)‖ =
      ‖∑ a, (d.mass a : ℂ) * f a * d.ξ i a‖ := by
    intro i
    unfold dotProduct
    cases rev
    · refine congrArg (‖·‖) (Finset.sum_congr rfl fun a _ => ?_)
      rw [hmf, mulVec_diagonal, Pi.star_apply]
      simp only [srcXi, Bool.false_eq_true, ↓reduceIte]
      ring
    · rw [← norm_star, star_sum]
      refine congrArg (‖·‖) (Finset.sum_congr rfl fun a _ => ?_)
      rw [hmf, mulVec_diagonal, Pi.star_apply]
      simp only [srcXi, ↓reduceIte, Pi.star_apply, star_mul', star_star]
      ring
  have hfn : ∀ a, d.mass a * ‖f a‖ ^ 2 = ‖U a‖ ^ 2 * ‖V a‖ ^ 2 / d.mass a := by
    intro a
    have hn : ‖f a‖ = ‖U a‖ * ‖V a‖ / d.mass a := by
      rw [hf]
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hmass a)]
      cases rev
      · simp only [Bool.false_eq_true, ↓reduceIte, norm_mul, norm_star]
      · simp only [↓reduceIte, norm_mul, norm_star]
    have := (hmass a).ne'
    rw [hn]
    field_simp
  have h := (resp_white hHerm hreal d hm hβ hν hG hq hQ).1 f
  rw [Finset.sum_congr rfl fun i _ => by rw [hT i]]
  refine h.trans ?_
  rw [Finset.sum_congr rfl fun a _ => hfn a, hmγ]
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have e : (∑ a, ‖U a‖ ^ 2 * ‖V a‖ ^ 2 / d.mass a) / (1 / γ * (1 - q) ^ 2) =
      γ / (1 - q) ^ 2 * ∑ a, ‖U a‖ ^ 2 * ‖V a‖ ^ 2 / d.mass a := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (rateA_holder hmass U V) (div_nonneg hγ.le (sq_nonneg _))

/-- Minkowski's inequality in the direction of the noise. -/
private theorem rateA_minkowski (n : ℕ) (c : ℕ → ℂ) (T : ℕ → Site l → ℂ) (B : ℕ → ℝ)
    (hB : ∀ a ∈ Finset.range n, 0 ≤ B a) (h : ∀ a ∈ Finset.range n, ∑ i, ‖T a i‖ ^ 2 ≤ B a ^ 2) :
    ∑ i, ‖∑ a ∈ Finset.range n, c a * T a i‖ ^ 2 ≤
      (∑ a ∈ Finset.range n, ‖c a‖ * B a) ^ 2 := by
  set v : ℕ → EuclideanSpace ℂ (Site l) := fun a => WithLp.toLp 2 (T a) with hv
  have e : ∑ i, ‖∑ a ∈ Finset.range n, c a * T a i‖ ^ 2 =
      ‖∑ a ∈ Finset.range n, c a • v a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (∑ a ∈ Finset.range n, c a • v a) i = ∑ a ∈ Finset.range n, c a * T a i := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun a _ => by
        simp only [hv, PiLp.smul_apply, smul_eq_mul]
    rw [h1]
  have hva : ∀ a ∈ Finset.range n, ‖v a‖ ≤ B a := by
    intro a ha
    refine le_of_pow_le_pow_left₀ two_ne_zero (hB a ha) ?_
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [hv, PiLp.toLp_apply] using h a ha
  rw [e]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun a ha => ?_)) 2
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hva a ha) (norm_nonneg _)

/-- `∑_a C(j,a) P_a Q_{j−a} ≤ 2^j (∑P²)^{1/2}(∑Q²)^{1/2}`. -/
private theorem rateA_binom (j : ℕ) (P Q : ℕ → ℝ) (hP : ∀ a, 0 ≤ P a) (hQ : ∀ a, 0 ≤ Q a) :
    ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) * (P a * Q (j - a)) ≤
      2 ^ j * (Real.sqrt (∑ a ∈ Finset.range (j + 1), P a ^ 2) *
        Real.sqrt (∑ a ∈ Finset.range (j + 1), Q a ^ 2)) := by
  have h1 : ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) * (P a * Q (j - a)) ≤
      2 ^ j * ∑ a ∈ Finset.range (j + 1), P a * Q (j - a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hP _) (hQ _))
    exact_mod_cast Nat.choose_le_two_pow j a
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (j + 1)) P (fun a => Q (j - a))
  have h3 : ∑ a ∈ Finset.range (j + 1), Q (j - a) ^ 2 =
      ∑ a ∈ Finset.range (j + 1), Q a ^ 2 := by
    have h := Finset.sum_range_reflect (fun a => Q a ^ 2) (j + 1)
    simpa only [Nat.add_sub_cancel] using h
  rw [h3] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- The multinomial coefficients of (16.2) [eq:F59] add to `3^j`. -/
private theorem rateA_coeff_sum (j : ℕ) :
    ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1 - a),
      (j.factorial / (a.factorial * b.factorial * (j - a - b).factorial) : ℝ) = 3 ^ j := by
  have h1 : ∀ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1 - a),
      (j.factorial / (a.factorial * b.factorial * (j - a - b).factorial) : ℝ) =
        (j.choose a : ℝ) * 2 ^ (j - a) := by
    intro a ha
    have ha' : a ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have h2 : ∑ b ∈ Finset.range (j - a + 1), ((j - a).choose b : ℝ) = 2 ^ (j - a) := by
      exact_mod_cast Nat.sum_range_choose (j - a)
    rw [← h2, Finset.mul_sum, show j + 1 - a = j - a + 1 by omega]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : b ≤ j - a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
    have h3 := Nat.choose_mul_factorial_mul_factorial ha'
    have h4 := Nat.choose_mul_factorial_mul_factorial hb'
    rw [div_eq_iff (by positivity), ← h3, ← h4]
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, show (3 : ℝ) = 1 + 2 by norm_num, add_pow]
  exact Finset.sum_congr rfl fun a _ => by rw [one_pow, one_mul, mul_comm]

/-- `jA_j/2` moves inside the real or imaginary part. -/
private theorem rateA_partC (im : Bool) (z w : ℂ) (j : ℕ) :
    partC im z + (j : ℝ) / 2 * partC im w = partC im (z + (j : ℂ) / 2 * w) := by
  have e : (j : ℂ) / 2 = (((j : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e]
  cases im
  · simp only [partC, Bool.false_eq_true, ↓reduceIte, Complex.add_re, Complex.re_ofReal_mul]
  · simp only [partC, ↓reduceIte, Complex.add_im, Complex.im_ofReal_mul]

/-- The real and the imaginary part are at most the modulus. -/
private theorem rateA_partC_le (im : Bool) (z : ℂ) : |partC im z| ≤ ‖z‖ := by
  cases im
  · simpa only [partC, Bool.false_eq_true, ↓reduceIte] using Complex.abs_re_le_norm z
  · simpa only [partC, ↓reduceIte] using Complex.abs_im_le_norm z

/-! ### The rates -/

/-- §16.2 [sub:sources-2] after (16.3) [eq:F60]: `|drift A_j + jA_j/2|` is at most
`C(N_{≤j}(η)N_{≤j}(ξ))^{1/2}/√u` and the bracket rate at most `C∑√F_a(η)∑√F_a(ξ)/u`, for both parts
of `A_j`, `j ≥ 0`. -/
theorem srcA_rate (KV KJ : ℝ) (j ν : ℕ)
    (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ) (hsc : sc.Valid δ Amin)
    (hq : 0 ≤ gp.q ∧ gp.q < 1) (hk : j + 3 ≤ sc.k) : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ →
    ∀ (rev im : Bool) (η ξ : Site l → ℂ),
      |genAt H0 E γ (fun d' => partC im (srcPair d' φ j rev η ξ)) Z s +
          (j : ℝ) / 2 * partC im (srcPair d φ j rev η ξ)| ≤
          C * Real.sqrt γ *
            Real.sqrt (∑ a ∈ Finset.range (j + 1),
              outN d φ a (!rev) η) *
            Real.sqrt (∑ a ∈ Finset.range (j + 1),
              outN d φ a rev ξ) ∧
        bracketAt H0 E γ (fun d' => partC im (srcPair d' φ j rev η ξ)) Z s ≤
          C * γ *
            (∑ a ∈ Finset.range (j + 1),
              Real.sqrt (outF d φ a (!rev) η)) *
            ∑ a ∈ Finset.range (j + 1),
              Real.sqrt (outF d φ a rev ξ) := by
  obtain ⟨C0, hC0, hop⟩ := srcOp_bound gp sc δ Amin KV KJ hsc hq
  have h1q : 0 < 1 - gp.q := by linarith [hq.2]
  set Kc : ℝ := ((1 - gp.q) ^ 2)⁻¹ with hKc
  have hKc0 : 0 ≤ Kc := inv_nonneg.2 (sq_nonneg _)
  have h3C : 0 ≤ (3 : ℝ) ^ j * C0 := mul_nonneg (by positivity) hC0.le
  have h4K : 0 ≤ (4 : ℝ) ^ j * Kc := mul_nonneg (by positivity) hKc0
  refine ⟨1 + 3 ^ j * C0 + 4 ^ j * Kc, by linarith, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ rev im η ξ
  have hγ := hN.width.1
  obtain ⟨-, -, hm, hβ, hν, -⟩ := commOps_root hN.sym hγ hN.dom
  rw [← hd] at hm hβ hν
  have hmass : ∀ x, 0 < d.mass x := fun x => mul_pos (div_pos hβ hm) (pow_pos (hν.2.2 x) 2)
  have hQ : OpNormLe (analyticQ d.G d.β) gp.q := by
    rw [hd]
    exact hN.guard.1
  have hV : ∀ b ≤ j, OpNormLe (vOp d φ b rev) (C0 * Real.sqrt γ) := by
    intro b hb
    rw [hd]
    exact (hop l ν H0 E γ s Z G hN φ hφ rev b (by omega)).2.1
  obtain ⟨hgen, hbr⟩ := rateA_formula hN.sym hγ hN.dom φ j rev η ξ
  constructor
  · rw [hgen im, rateA_partC, rateA_drift hN.sym hγ hN.dom hd]
    refine (rateA_partC_le im _).trans ?_
    set SN := ∑ a ∈ Finset.range (j + 1), outN d φ a (!rev) η with hSN
    set SX := ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ with hSX
    have hterm : ∀ a ∈ Finset.range (j + 1), ∀ b ∈ Finset.range (j + 1 - a),
        ‖star (srcOut d φ a (!rev) η) ⬝ᵥ
            (vOp d φ b rev *ᵥ srcOut d φ (j - a - b) rev ξ)‖ ≤
          C0 * Real.sqrt γ * Real.sqrt SN * Real.sqrt SX := by
      intro a ha b hb
      have ha' := Finset.mem_range.1 ha
      have hb' := Finset.mem_range.1 hb
      have h1 : Real.sqrt (l2sq (srcOut d φ a (!rev) η)) ≤ Real.sqrt SN :=
        Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun c => outN d φ c (!rev) η)
          (fun c _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ha)
      have h2 : Real.sqrt (l2sq (srcOut d φ (j - a - b) rev ξ)) ≤ Real.sqrt SX :=
        Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun c => outN d φ c rev ξ)
          (fun c _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_range.2 (show j - a - b < j + 1 by omega)))
      have h3 : Real.sqrt (l2sq (vOp d φ b rev *ᵥ srcOut d φ (j - a - b) rev ξ)) ≤
          C0 * Real.sqrt γ * Real.sqrt SX := by
        have h4 : l2sq (vOp d φ b rev *ᵥ srcOut d φ (j - a - b) rev ξ) ≤
            (C0 * Real.sqrt γ) ^ 2 * l2sq (srcOut d φ (j - a - b) rev ξ) :=
          hV b (by omega) _
        refine (Real.sqrt_le_sqrt h4).trans ?_
        rw [Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (mul_nonneg hC0.le (Real.sqrt_nonneg _))]
        exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0.le (Real.sqrt_nonneg _))
      refine (rateA_dot_le _ _).trans ((mul_le_mul h1 h3 (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq ?_)
      ring
    have hsum : ‖∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1 - a),
        ((j.factorial / (a.factorial * b.factorial * (j - a - b).factorial) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ a * (star (srcOut d φ a (!rev) η) ⬝ᵥ
            (vOp d φ b rev *ᵥ srcOut d φ (j - a - b) rev ξ)))‖ ≤
        3 ^ j * (C0 * Real.sqrt γ * Real.sqrt SN * Real.sqrt SX) := by
      rw [← rateA_coeff_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      have hc : (0 : ℝ) ≤
          j.factorial / (a.factorial * b.factorial * (j - a - b).factorial) := by positivity
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (hterm a ha b hb) hc
    refine hsum.trans ?_
    have e : 3 ^ j * (C0 * Real.sqrt γ * Real.sqrt SN * Real.sqrt SX) =
        (3 ^ j * C0) * Real.sqrt γ * Real.sqrt SN * Real.sqrt SX := by ring
    rw [e]
    gcongr
    linarith
  · set P : ℕ → ℝ := fun a => wNorm 4 d.mass (srcOut d φ a (!rev) η) with hP
    set Q : ℕ → ℝ := fun a => wNorm 4 d.mass (srcOut d φ a rev ξ) with hQQ
    have hw0 : ∀ v : Site l → ℂ, 0 ≤ wNorm 4 d.mass v := fun v =>
      Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
        (Real.rpow_nonneg (hmass a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
    have hP0 : ∀ a, 0 ≤ P a := fun a => hw0 _
    have hQ0 : ∀ a, 0 ≤ Q a := fun a => hw0 _
    have hFN : ∀ (r : Bool) (ζ : Site l → ℂ) (a : ℕ),
        Real.sqrt (outF d φ a r ζ) = wNorm 4 d.mass (srcOut d φ a r ζ) ^ 2 := by
      intro r ζ a
      unfold outF
      rw [show wNorm 4 d.mass (srcOut d φ a r ζ) ^ 4 =
        (wNorm 4 d.mass (srcOut d φ a r ζ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    have hnn : ∀ b : Bool, 0 ≤
        bracketAt H0 E γ (fun d' => partC b (srcPair d' φ j rev η ξ)) Z s := by
      intro b
      unfold bracketAt
      refine mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      unfold remVar
      exact mul_nonneg hγ.le (Real.exp_pos _).le
    have hone : bracketAt H0 E γ (fun d' => partC im (srcPair d' φ j rev η ξ)) Z s ≤
        bracketAt H0 E γ (fun d' => partC false (srcPair d' φ j rev η ξ)) Z s +
          bracketAt H0 E γ (fun d' => partC true (srcPair d' φ j rev η ξ)) Z s := by
      cases im
      · exact le_add_of_nonneg_right (hnn true)
      · exact le_add_of_nonneg_left (hnn false)
    refine hone.trans ?_
    rw [hbr]
    set B : ℕ → ℝ := fun a => Real.sqrt (Kc * γ) * (P a * Q (j - a)) with hB
    set T : ℕ → Site l → ℂ := fun a i => star (srcOut d φ a (!rev) η) ⬝ᵥ
      (diagonal (srcXi d rev i) *ᵥ srcOut d φ (j - a) rev ξ) with hT
    set c : ℕ → ℂ := fun a => (j.choose a : ℂ) * (-1 : ℂ) ^ a with hc
    have hsq : Real.sqrt (Kc * γ) ^ 2 = Kc * γ := Real.sq_sqrt (mul_nonneg hKc0 hγ.le)
    have hTB : ∀ a ∈ Finset.range (j + 1), ∑ i, ‖T a i‖ ^ 2 ≤ B a ^ 2 := by
      intro a _
      refine (rateA_cov hN.sym hγ hN.dom hd hq hQ rev _ _).trans_eq ?_
      have e : γ / (1 - gp.q) ^ 2 = Kc * γ := by rw [hKc, div_eq_inv_mul]
      rw [e, hB]
      dsimp only
      rw [mul_pow, mul_pow, hsq]
    have hmink := rateA_minkowski (j + 1) c T B
      (fun a _ => mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hP0 _) (hQ0 _))) hTB
    have hnoise : ∀ i, ‖∑ x, star (η x) *
        noiseCoef γ (fun p => (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x) (Z, s) i‖ =
        ‖∑ a ∈ Finset.range (j + 1), c a * T a i‖ := by
      intro i
      rw [rateA_noise hN.sym hγ hN.dom hd, norm_neg]
    rw [Finset.sum_congr rfl fun i _ => by rw [hnoise i]]
    refine hmink.trans ?_
    set SP := ∑ a ∈ Finset.range (j + 1), P a ^ 2 with hSP
    set SQ := ∑ a ∈ Finset.range (j + 1), Q a ^ 2 with hSQ
    have hSP0 : 0 ≤ SP := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSQ0 : 0 ≤ SQ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsumB : ∑ a ∈ Finset.range (j + 1), ‖c a‖ * B a ≤
        Real.sqrt (Kc * γ) * (2 ^ j * (Real.sqrt SP * Real.sqrt SQ)) := by
      have e : ∑ a ∈ Finset.range (j + 1), ‖c a‖ * B a = Real.sqrt (Kc * γ) *
          ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) * (P a * Q (j - a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hca : ‖c a‖ = (j.choose a : ℝ) := by
          rw [hc]
          dsimp only
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast]
        rw [hca, hB]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (rateA_binom j P Q hP0 hQ0) (Real.sqrt_nonneg _)
    have hsumB0 : 0 ≤ ∑ a ∈ Finset.range (j + 1), ‖c a‖ * B a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hP0 _) (hQ0 _)))
    refine (pow_le_pow_left₀ hsumB0 hsumB 2).trans ?_
    have e : (Real.sqrt (Kc * γ) * (2 ^ j * (Real.sqrt SP * Real.sqrt SQ))) ^ 2 =
        (4 ^ j * Kc) * γ * SP * SQ := by
      have h4 : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [mul_pow, mul_pow, mul_pow, hsq, Real.sq_sqrt hSP0, Real.sq_sqrt hSQ0, h4]
      ring
    have eP : ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a (!rev) η) = SP :=
      Finset.sum_congr rfl fun a _ => hFN (!rev) η a
    have eQ : ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a rev ξ) = SQ :=
      Finset.sum_congr rfl fun a _ => hFN rev ξ a
    rw [e, eP, eQ]
    gcongr
    linarith

/-- §16.2 [sub:sources-2] after (16.3) [eq:F60], under provisional ceilings for `η` with the form
value `B'` and for `ξ` with `B`: `|drift A_j + jA_j/2| ≤ C√(B'B)/√u` and a bracket rate at most
`CB'B/u`. -/
theorem srcA_rate_ceil (KV KJ : ℝ) (j ν : ℕ)
    (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ) (hsc : sc.Valid δ Amin)
    (hq : 0 ≤ gp.q ∧ gp.q < 1) (hk : j + 3 ≤ sc.k) (H : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ →
    ∀ (rev im : Bool) (η ξ : Site l → ℂ) (B' B : ℝ), 0 ≤ B' → 0 ≤ B →
      (∀ a ≤ j, outN d φ a (!rev) η ≤ H a * B' ∧
        outF d φ a (!rev) η ≤ H a * B' ^ 2) →
      (∀ a ≤ j, outN d φ a rev ξ ≤ H a * B ∧
        outF d φ a rev ξ ≤ H a * B ^ 2) →
      |genAt H0 E γ (fun d' => partC im (srcPair d' φ j rev η ξ)) Z s +
          (j : ℝ) / 2 * partC im (srcPair d φ j rev η ξ)| ≤
          C * Real.sqrt γ * Real.sqrt (B' * B) ∧
        bracketAt H0 E γ (fun d' => partC im (srcPair d' φ j rev η ξ)) Z s ≤
          C * γ * (B' * B) := by
  obtain ⟨C, hC, h⟩ := srcA_rate KV KJ j ν gp sc δ Amin hsc hq hk
  set h1 : ℝ := ∑ a ∈ Finset.range (j + 1), |H a| with hh1
  set h2 : ℝ := ∑ a ∈ Finset.range (j + 1), Real.sqrt |H a| with hh2
  have h10 : 0 ≤ h1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h20 : 0 ≤ h2 := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  refine ⟨C * (1 + h1 + h2 ^ 2), mul_pos hC (by positivity), ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ rev im η ξ B' B hB' hB hη hξ
  have hγ := hN.width.1.le
  obtain ⟨a1, a2⟩ := h l H0 E γ s Z G hN d hd φ hφ rev im η ξ
  have hceil : ∀ (r : Bool) (ζ : Site l → ℂ) (B0 : ℝ), 0 ≤ B0 →
      (∀ a ≤ j, outN d φ a r ζ ≤ H a * B0 ∧ outF d φ a r ζ ≤ H a * B0 ^ 2) →
      (∑ a ∈ Finset.range (j + 1), outN d φ a r ζ) ≤ h1 * B0 ∧
        (∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a r ζ)) ≤ h2 * B0 := by
    intro r ζ B0 hB0 hz
    constructor
    · rw [hh1, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' : a ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      exact (hz a ha').1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hB0)
    · rw [hh2, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' : a ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have h3 : outF d φ a r ζ ≤ |H a| * B0 ^ 2 :=
        (hz a ha').2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
      refine (Real.sqrt_le_sqrt h3).trans_eq ?_
      rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq hB0]
  obtain ⟨n1, f1⟩ := hceil (!rev) η B' hB' hη
  obtain ⟨n2, f2⟩ := hceil rev ξ B hB hξ
  have hC1 : C * h1 ≤ C * (1 + h1 + h2 ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg h2]) hC.le
  have hC2 : C * h2 ^ 2 ≤ C * (1 + h1 + h2 ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hC.le
  constructor
  · refine a1.trans ?_
    have e : Real.sqrt (h1 * B') * Real.sqrt (h1 * B) = h1 * Real.sqrt (B' * B) := by
      rw [← Real.sqrt_mul (mul_nonneg h10 hB'),
        show h1 * B' * (h1 * B) = h1 ^ 2 * (B' * B) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq h10]
    have hC0 : 0 ≤ C * Real.sqrt γ := mul_nonneg hC.le (Real.sqrt_nonneg _)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt n1) hC0)
      (Real.sqrt_le_sqrt n2) (Real.sqrt_nonneg _)
      (mul_nonneg hC0 (Real.sqrt_nonneg _))).trans ?_
    calc C * Real.sqrt γ * Real.sqrt (h1 * B') * Real.sqrt (h1 * B)
        = (C * h1) * (Real.sqrt γ * Real.sqrt (B' * B)) := by
          rw [mul_assoc (C * Real.sqrt γ), e]
          ring
      _ ≤ (C * (1 + h1 + h2 ^ 2)) * (Real.sqrt γ * Real.sqrt (B' * B)) :=
          mul_le_mul_of_nonneg_right hC1 (by positivity)
      _ = _ := by ring
  · refine a2.trans ?_
    have hC0 : 0 ≤ C * γ := mul_nonneg hC.le hγ
    have hS1 : 0 ≤ ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a rev ξ) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    refine (mul_le_mul (mul_le_mul_of_nonneg_left f1 hC0) f2 hS1
      (mul_nonneg hC0 (mul_nonneg h20 hB'))).trans ?_
    calc C * γ * (h2 * B') * (h2 * B) = (C * h2 ^ 2) * (γ * (B' * B)) := by ring
      _ ≤ (C * (1 + h1 + h2 ^ 2)) * (γ * (B' * B)) :=
          mul_le_mul_of_nonneg_right hC2 (mul_nonneg hγ (mul_nonneg hB' hB))
      _ = _ := by ring

end AndersonEdge
