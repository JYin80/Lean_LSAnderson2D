module

public import Anderson2D.Resp.Defs

/-!
# The regularized frame at one state

The Gram identity (30.2) [low:E:2], the determinant and the smallest singular value, the contact
argument and the real noise of §30.1.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Unif

noncomputable section

namespace Anderson2D.Resp

/-! ## The Gram matrix at a frozen state -/

section Basics

variable {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}

private theorem frame_yPos (hd : StatePt H E d) (a : Site l) : 0 < d.y a := hd.2.2.2.1.2.2 a

private theorem frame_hPos (hd : StatePt H E d) : 0 < d.h := div_pos hd.2.2.1 hd.2.1

private theorem frame_massPos (hd : StatePt H E d) (a : Site l) : 0 < d.mass a :=
  mul_pos (frame_hPos hd) (pow_pos (frame_yPos hd a) 2)

private theorem frame_regPos (hd : StatePt H E d) {κ₀ lam : ℝ} (hκ : 0 < κ₀) :
    0 < regOf κ₀ lam d :=
  mul_pos hκ (Real.rpow_pos_of_pos (mul_pos hd.2.1 hd.2.2.1) _)

private theorem frame_symm (hd : StatePt H E d) (a b : Site l) : d.G b a = d.G a b := by
  obtain ⟨hH, -, -, hroot, hG⟩ := hd
  rw [hG]
  exact root_resolvent_symm hH.1 hH.2 hroot.1 a b

/-- `Im G = (RG)ᴴ(RG)`. -/
private theorem frame_imGram (hd : StatePt H E d) :
    (Rmat d * d.G)ᴴ * (Rmat d * d.G) = (d.G.map Complex.im).map (fun t => (t : ℂ)) := by
  have hsym := frame_symm hd
  obtain ⟨hH, hm, hβ, hroot, hG⟩ := hd
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hPG : fieldPencil H E d.β d.ν * d.G = 1 := by rw [hG]; exact mul_nonsing_inv _ hroot.1
  have hGP : d.Gᴴ * (fieldPencil H E d.β d.ν)ᴴ = 1 := by
    rw [← conjTranspose_mul, hPG, conjTranspose_one]
  have hdiff : (fieldPencil H E d.β d.ν)ᴴ - fieldPencil H E d.β d.ν =
      (2 * Complex.I) • diagonal (fun a => ((d.β * d.y a : ℝ) : ℂ)) := by
    ext a b
    have hHab : (starRingEnd ℂ) (H b a) = H a b := hH.1.apply a b
    by_cases h : a = b
    · subst h
      have hz := Complex.sub_conj (d.ν a)
      simp only [fieldPencil, Matrix.sub_apply, conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, diagonal_apply_eq, smul_eq_mul, star_sub, star_mul', mul_one,
        Complex.star_def, Complex.conj_ofReal, hHab, RespData.y]
      push_cast at hz ⊢
      linear_combination (d.β : ℂ) * hz
    · simp [fieldPencil, h, hHab]
  have hkey : d.Gᴴ * ((fieldPencil H E d.β d.ν)ᴴ - fieldPencil H E d.β d.ν) * d.G =
      d.G - d.Gᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hGP, Matrix.one_mul, Matrix.mul_assoc, hPG, Matrix.mul_one]
  have hR : (Rmat d)ᴴ * Rmat d = diagonal (fun a => ((d.β * d.y a : ℝ) : ℂ)) := by
    rw [Rmat, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext a
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (mul_pos hβ (hy a)).le]
  have hXX : (2 * Complex.I) • ((Rmat d * d.G)ᴴ * (Rmat d * d.G)) = d.G - d.Gᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Rmat d)ᴴ, hR, ← hkey, hdiff]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  ext a b
  have h := congrFun (congrFun hXX a) b
  rw [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, hsym a b, Complex.star_def,
    Complex.sub_conj, smul_eq_mul] at h
  have h2 : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  apply mul_left_cancel₀ h2
  rw [h, Matrix.map_apply, Matrix.map_apply]
  push_cast
  ring

private theorem frame_starDot (v : Site l → ℂ) : star v ⬝ᵥ v = (l2sq v : ℂ) := by
  rw [l2sq]
  push_cast
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

private theorem frame_l2sqMulVec {ι : Type*} [Fintype ι] (M : Matrix (Site l) ι ℂ) (v : ι → ℂ) :
    (l2sq (M *ᵥ v) : ℂ) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
  rw [← frame_starDot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

private theorem frame_l2sqNonneg (v : Site l → ℂ) : 0 ≤ l2sq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frame_realForm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    star (fun i => (v i : ℂ)) ⬝ᵥ ((A.map (fun t => (t : ℂ))) *ᵥ fun i => (v i : ℂ)) =
      ((v ⬝ᵥ (A *ᵥ v) : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    Matrix.map_apply]
  push_cast
  rfl

private theorem frame_imForm (G : Matrix (Site l) (Site l) ℂ) (v : Site l → ℝ) :
    (star (fun a => (v a : ℂ)) ⬝ᵥ (G *ᵥ fun a => (v a : ℂ))).im =
      v ⬝ᵥ (G.map Complex.im *ᵥ v) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    Matrix.map_apply, Complex.im_sum, Complex.im_ofReal_mul, Complex.im_mul_ofReal]

/-- `X*X = Uᵀ(Im G)U`. -/
private theorem frame_gramX {n : ℕ} (hd : StatePt H E d) (U : Matrix (Site l) (Fin n) ℝ) :
    (frameX U d)ᴴ * frameX U d = (Uᵀ * d.G.map Complex.im * U).map (fun t => (t : ℂ)) := by
  have hUH : (U.map (fun t => (t : ℂ)))ᴴ = (Uᵀ).map (fun t => (t : ℂ)) := by
    ext i j
    simp [conjTranspose_apply]
  rw [frameX, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Rmat d * d.G)ᴴ,
    frame_imGram hd, hUH, ← Matrix.mul_assoc]
  change (Uᵀ.map Complex.ofRealHom * (d.G.map Complex.im).map Complex.ofRealHom) *
    U.map Complex.ofRealHom = (Uᵀ * d.G.map Complex.im * U).map Complex.ofRealHom
  rw [Matrix.map_mul, Matrix.map_mul]

private theorem frame_quad {n : ℕ} (hd : StatePt H E d) (U : Matrix (Site l) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    l2sq (frameX U d *ᵥ fun i => (v i : ℂ)) =
      v ⬝ᵥ ((Uᵀ * d.G.map Complex.im * U) *ᵥ v) := by
  have h := frame_l2sqMulVec (frameX U d) (fun i => (v i : ℂ))
  rw [frame_gramX hd, frame_realForm] at h
  exact_mod_cast h

private theorem frame_posDef {n : ℕ} (hd : StatePt H E d) {κ₀ lam : ℝ} (hκ : 0 < κ₀)
    (U : Matrix (Site l) (Fin n) ℝ) : (frameB κ₀ lam U d).PosDef := by
  have hreg := frame_regPos (lam := lam) hd hκ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · have hsym : (d.G.map Complex.im)ᵀ = d.G.map Complex.im := by
      ext a b
      simp only [transpose_apply, Matrix.map_apply, frame_symm hd a b]
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, frameB]
    rw [transpose_add, transpose_smul, transpose_one, transpose_mul, transpose_mul,
      transpose_transpose, hsym, Matrix.mul_assoc]
  · have h1 : 0 ≤ v ⬝ᵥ ((Uᵀ * d.G.map Complex.im * U) *ᵥ v) := by
      rw [← frame_quad hd U v]
      exact frame_l2sqNonneg _
    have h2 : 0 < v ⬝ᵥ v := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
        ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
    rw [star_trivial, frameB, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have := mul_pos hreg h2
    linarith

/-- A real factorization `B⁻¹ = TTᵀ` with `TᵀBT = 1`. -/
private theorem frame_factor {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, B⁻¹ = T * Tᵀ ∧ Tᵀ * B * T = 1 := by
  have hBi := hB.inv
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = hBi.1.eigenvalues := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin n) (Fin n) ℝ,
      V = (hBi.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := ⟨_, rfl⟩
  have hsp : B⁻¹ = V * diagonal μ * Vᵀ := by
    have h := hBi.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [hμ, hV]
    simpa [star_eq_conjTranspose] using h
  have hμ0 : ∀ i, 0 < μ i := fun i => hμ ▸ hBi.eigenvalues_pos i
  have hs : (diagonal fun i => Real.sqrt (μ i)) * (diagonal fun i => Real.sqrt (μ i)) =
      diagonal μ := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hμ0 i).le
  have h1 : B⁻¹ = (V * diagonal fun i => Real.sqrt (μ i)) *
      (V * diagonal fun i => Real.sqrt (μ i))ᵀ := by
    rw [transpose_mul, diagonal_transpose, hsp, ← hs]
    simp only [Matrix.mul_assoc]
  refine ⟨_, h1, ?_⟩
  rw [Matrix.mul_assoc]
  refine mul_eq_one_comm.mp ?_
  rw [Matrix.mul_assoc, ← h1, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne')]

/-- `l_x` and `u_x` through the rows of `W = XT`. -/
private theorem frame_rows {n : ℕ} {κ₀ lam : ℝ} {U : Matrix (Site l) (Fin n) ℝ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : (frameB κ₀ lam U d)⁻¹ = T * Tᵀ) (x : Site l) :
    framel κ₀ lam U d x = ∑ k, ‖(frameX U d * T.map (fun t => (t : ℂ))) x k‖ ^ 2 ∧
      frameu κ₀ lam U d x = ∑ k, (frameX U d * T.map (fun t => (t : ℂ))) x k ^ 2 := by
  obtain ⟨Tc, hTc⟩ : ∃ Tc, Tc = T.map (fun t => (t : ℂ)) := ⟨_, rfl⟩
  have hBi : frameBi κ₀ lam U d = Tc * Tcᵀ := by
    rw [frameBi, hT, hTc]
    change (T * Tᵀ).map Complex.ofRealHom =
      T.map Complex.ofRealHom * (T.map Complex.ofRealHom)ᵀ
    rw [Matrix.map_mul, transpose_map]
  have hTH : Tcᴴ = Tcᵀ := by
    ext i j
    simp [hTc, conjTranspose_apply]
  have hu : frameX U d * frameBi κ₀ lam U d * (frameX U d)ᵀ =
      (frameX U d * Tc) * (frameX U d * Tc)ᵀ := by
    rw [hBi, transpose_mul]
    simp only [Matrix.mul_assoc]
  have hl : frameX U d * frameBi κ₀ lam U d * (frameX U d)ᴴ =
      (frameX U d * Tc) * (frameX U d * Tc)ᴴ := by
    rw [hBi, conjTranspose_mul, hTH]
    simp only [Matrix.mul_assoc]
  rw [← hTc]
  constructor
  · rw [framel, hl, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    norm_cast
  · rw [frameu, hu, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [transpose_apply, sq]

private theorem frame_colGram {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    (fun i => T i k) ⬝ᵥ (A *ᵥ fun i => T i k) = (Tᵀ * A * T) k k := by
  rw [Matrix.mul_assoc]
  rfl

end Basics

/-- (30.2) [low:E:2] and `W*W = I − κB⁻¹`: the Gram matrix of `X` is real and equals `Uᵀ(Im G)U`;
`B` is positive; `∑ l_x = n − κ Tr B⁻¹`; `F ≤ D₂`. -/
theorem frame_gram {l : ℕ} [NeZero l] {n : ℕ} {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} (hd : StatePt H E d) {κ₀ lam : ℝ} (hκ : 0 < κ₀)
    (U : Matrix (Site l) (Fin n) ℝ) :
    (frameX U d)ᴴ * frameX U d = (Uᵀ * d.G.map Complex.im * U).map (fun t => (t : ℂ)) ∧
      (frameB κ₀ lam U d).PosDef ∧
      ∑ x, framel κ₀ lam U d x = n - regOf κ₀ lam d * (frameB κ₀ lam U d)⁻¹.trace ∧
      frameF κ₀ lam U d ≤ frameD κ₀ lam U d := by
  have hB := frame_posDef (lam := lam) hd hκ U
  obtain ⟨T, hT, hTB⟩ := frame_factor hB
  refine ⟨frame_gramX hd U, hB, ?_, ?_⟩
  · have hTA : Tᵀ * (Uᵀ * d.G.map Complex.im * U) * T = 1 - regOf κ₀ lam d • (Tᵀ * T) := by
      rw [eq_sub_iff_add_eq, ← hTB, frameB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one]
    have hsum : ∑ x, framel κ₀ lam U d x =
        (Tᵀ * (Uᵀ * d.G.map Complex.im * U) * T).trace := by
      rw [Finset.sum_congr rfl fun x _ => (frame_rows hT x).1, Finset.sum_comm, Matrix.trace]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [diag_apply, ← frame_colGram, ← frame_quad hd U (fun i => T i k)]
      rfl
    rw [hsum, hTA, trace_sub, trace_one, trace_smul, smul_eq_mul, Fintype.card_fin, hT,
      trace_mul_comm]
  · refine Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (frame_massPos hd x).le
    rw [(frame_rows hT x).1, (frame_rows hT x).2]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_pow _ _)

/-- A determinant bound gives a small singular value: `s_n(RGU) ≤ e^{−b}` if `log det B ≤ −2bn`.
-/
theorem frame_small_of_log {l : ℕ} [NeZero l] {n : ℕ} {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} (hd : StatePt H E d) {κ₀ lam b : ℝ} (hκ : 0 < κ₀) (hn : 1 ≤ n)
    (U : Matrix (Site l) (Fin n) ℝ) (h : frameLog κ₀ lam U d ≤ -(2 * b * n)) :
    FrameSmall d U (Real.exp (-b)) := by
  have hB := frame_posDef (lam := lam) hd hκ U
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hμ : ∀ i, 0 < hB.1.eigenvalues i := hB.eigenvalues_pos
  have hlog : frameLog κ₀ lam U d = ∑ i, Real.log (hB.1.eigenvalues i) := by
    have hdet : (frameB κ₀ lam U d).det = ∏ i, hB.1.eigenvalues i := by
      simpa using hB.1.det_eq_prod_eigenvalues
    rw [frameLog, hdet]
    exact Real.log_prod fun i _ => (hμ i).ne'
  obtain ⟨i, hi⟩ : ∃ i, Real.log (hB.1.eigenvalues i) ≤ -(2 * b) := by
    by_contra hc
    push Not at hc
    have h1 : ∑ _i : Fin n, -(2 * b) < ∑ i, Real.log (hB.1.eigenvalues i) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hc i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  have hμi : hB.1.eigenvalues i ≤ Real.exp (-(2 * b)) := (Real.log_le_iff_le_exp (hμ i)).mp hi
  obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, v = ⇑(hB.1.eigenvectorBasis i) := ⟨_, rfl⟩
  have hBv : frameB κ₀ lam U d *ᵥ v = hB.1.eigenvalues i • v := by
    rw [hv]
    exact hB.1.mulVec_eigenvectorBasis i
  have hv1 : ∑ j, v j ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq (hB.1.eigenvectorBasis i)
    rw [hB.1.eigenvectorBasis.orthonormal.1 i, one_pow] at h1
    rw [hv]
    simpa only [Real.norm_eq_abs, sq_abs] using h1.symm
  have hvv : v ⬝ᵥ v = 1 := by
    rw [← hv1]
    exact Finset.sum_congr rfl fun j _ => (sq _).symm
  refine ⟨v, hv1, ?_⟩
  have h1 : (Rmat d * d.G) *ᵥ realVec (U *ᵥ v) = frameX U d *ᵥ fun j => (v j : ℂ) := by
    rw [frameX, ← mulVec_mulVec (M := Rmat d * d.G)]
    congr 1
    funext a
    simp [realVec, mulVec, dotProduct]
  have h2 : (Uᵀ * d.G.map Complex.im * U) *ᵥ v =
      hB.1.eigenvalues i • v - regOf κ₀ lam d • v := by
    rw [← hBv, frameB, add_mulVec, smul_mulVec, one_mulVec, add_sub_cancel_right]
  rw [h1, frame_quad hd U v, h2, dotProduct_sub, dotProduct_smul, dotProduct_smul, hvv,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have h3 : Real.exp (-b) ^ 2 = Real.exp (-(2 * b)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have := frame_regPos (lam := lam) hd hκ
  linarith

/-! ## The chord coordinates -/

section Chord

variable {l : ℕ} [NeZero l]

private theorem frame_cosVal (a b : ZMod l) :
    Real.cos (2 * Real.pi * (a.val : ℝ) / l - 2 * Real.pi * (b.val : ℝ) / l) =
      Real.cos (2 * Real.pi * (cyclicDist a b : ℝ) / l) := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have key : ∀ a b : ZMod l,
      Real.cos (2 * Real.pi * (a.val : ℝ) / l - 2 * Real.pi * (b.val : ℝ) / l) =
        Real.cos (2 * Real.pi * ((a - b).val : ℝ) / l) := fun a b => by
    have h : ((((a - b).val : ℤ) - ((a.val : ℤ) - (b.val : ℤ)) : ℤ) : ZMod l) = 0 := by
      push_cast
      simp only [ZMod.natCast_zmod_val, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have hk' : ((a - b).val : ℝ) = (a.val : ℝ) - b.val + l * k := by
      have h' := congrArg (fun z : ℤ => (z : ℝ)) hk
      push_cast at h'
      linarith
    rw [hk', show 2 * Real.pi * ((a.val : ℝ) - b.val + l * k) / l =
      (2 * Real.pi * a.val / l - 2 * Real.pi * b.val / l) + k * (2 * Real.pi) by
        field_simp, Real.cos_add_int_mul_two_pi]
  unfold cyclicDist
  rcases min_choice (a - b).val (b - a).val with h | h
  · rw [h]
    exact key a b
  · rw [h, ← key b a, ← Real.cos_neg]
    congr 1
    ring

private theorem frame_circle (a b : ZMod l) :
    (Real.cos (2 * Real.pi * (a.val : ℝ) / l) - Real.cos (2 * Real.pi * (b.val : ℝ) / l)) ^ 2 +
      (Real.sin (2 * Real.pi * (a.val : ℝ) / l) - Real.sin (2 * Real.pi * (b.val : ℝ) / l)) ^ 2 =
      4 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ^ 2 := by
  have h1 : ∀ θ φ : ℝ, (Real.cos θ - Real.cos φ) ^ 2 + (Real.sin θ - Real.sin φ) ^ 2 =
      2 - 2 * Real.cos (θ - φ) := fun θ φ => by
    rw [Real.cos_sub]
    linear_combination Real.sin_sq_add_cos_sq θ + Real.sin_sq_add_cos_sq φ
  rw [h1, frame_cosVal, show 2 * Real.pi * (cyclicDist a b : ℝ) / l =
    2 * (Real.pi * (cyclicDist a b : ℝ) / l) by ring, Real.cos_two_mul]
  linear_combination (-4 : ℝ) *
    Real.sin_sq_add_cos_sq (Real.pi * (cyclicDist a b : ℝ) / l)

private theorem frame_sinBounds (a b : ZMod l) :
    2 * (cyclicDist a b : ℝ) / l ≤ Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ≤
        Real.pi * (cyclicDist a b : ℝ) / l := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hhalf : 2 * cyclicDist a b ≤ l := by
    unfold cyclicDist
    rw [show b - a = -(a - b) by ring, ZMod.neg_val]
    have := ZMod.val_lt (a - b)
    split_ifs with h
    · simp [h]
    · omega
  have hhalf' : (2 : ℝ) * cyclicDist a b ≤ l := by exact_mod_cast hhalf
  have h0 : 0 ≤ Real.pi * (cyclicDist a b : ℝ) / l := by positivity
  have h1 : Real.pi * (cyclicDist a b : ℝ) / l ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hl]
    nlinarith [Real.pi_pos]
  refine ⟨?_, Real.sin_le h0⟩
  refine le_trans (le_of_eq ?_) (Real.mul_le_sin h0 h1)
  have := Real.pi_ne_zero
  field_simp

private theorem frame_chordPair (ℓ : ℝ) (a b : Site l) :
    (chord ℓ 0 a - chord ℓ 0 b) ^ 2 + (chord ℓ 1 a - chord ℓ 1 b) ^ 2 =
        ((l : ℝ) / (2 * Real.pi * ℓ)) ^ 2 *
          (4 * Real.sin (Real.pi * (cyclicDist a.1 b.1 : ℝ) / l) ^ 2) ∧
      (chord ℓ 2 a - chord ℓ 2 b) ^ 2 + (chord ℓ 3 a - chord ℓ 3 b) ^ 2 =
        ((l : ℝ) / (2 * Real.pi * ℓ)) ^ 2 *
          (4 * Real.sin (Real.pi * (cyclicDist a.2 b.2 : ℝ) / l) ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [← frame_circle a.1 b.1]
    simp only [chord, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [← frame_circle a.2 b.2]
    simp only [chord, Matrix.cons_val]
    ring

private theorem frame_chordLower {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : Site l) :
    4 / Real.pi ^ 2 * ((torusDist a b : ℝ) / ℓ) ^ 2 ≤
      ∑ i : Fin 4, (chord ℓ i a - chord ℓ i b) ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hπ := Real.pi_pos
  have key : ∀ x y : ZMod l, 4 / Real.pi ^ 2 * ((cyclicDist x y : ℝ) / ℓ) ^ 2 ≤
      ((l : ℝ) / (2 * Real.pi * ℓ)) ^ 2 *
        (4 * Real.sin (Real.pi * (cyclicDist x y : ℝ) / l) ^ 2) := fun x y => by
    have h := pow_le_pow_left₀ (by positivity) (frame_sinBounds x y).1 2
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg _))
    field_simp
  have h1 := key a.1 b.1
  have h2 := key a.2 b.2
  rw [← (frame_chordPair ℓ a b).1] at h1
  rw [← (frame_chordPair ℓ a b).2] at h2
  rw [Fin.sum_univ_four]
  have hmax : 4 / Real.pi ^ 2 * ((torusDist a b : ℝ) / ℓ) ^ 2 ≤
      4 / Real.pi ^ 2 * ((cyclicDist a.1 b.1 : ℝ) / ℓ) ^ 2 +
        4 / Real.pi ^ 2 * ((cyclicDist a.2 b.2 : ℝ) / ℓ) ^ 2 := by
    have h0 : ∀ x : ℝ, 0 ≤ 4 / Real.pi ^ 2 * (x / ℓ) ^ 2 := fun x => by positivity
    rcases max_choice (cyclicDist a.1 b.1) (cyclicDist a.2 b.2) with h | h <;>
      rw [torusDist, h]
    · exact le_add_of_nonneg_right (h0 _)
    · exact le_add_of_nonneg_left (h0 _)
  linarith

private theorem frame_chordUpper {ℓ : ℝ} (hℓ : 0 < ℓ) (i : Fin 4) (a b : Site l) :
    (chord ℓ i a - chord ℓ i b) ^ 2 ≤ ((torusDist a b : ℝ) / ℓ) ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hπ := Real.pi_pos
  have key : ∀ x y : ZMod l, cyclicDist x y ≤ torusDist a b →
      ((l : ℝ) / (2 * Real.pi * ℓ)) ^ 2 *
        (4 * Real.sin (Real.pi * (cyclicDist x y : ℝ) / l) ^ 2) ≤
      ((torusDist a b : ℝ) / ℓ) ^ 2 := fun x y hxy => by
    have h0 : 0 ≤ Real.sin (Real.pi * (cyclicDist x y : ℝ) / l) :=
      le_trans (by positivity) (frame_sinBounds x y).1
    have h := pow_le_pow_left₀ h0 (frame_sinBounds x y).2 2
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg _)) ?_
    have e : ((l : ℝ) / (2 * Real.pi * ℓ)) ^ 2 *
        (4 * (Real.pi * (cyclicDist x y : ℝ) / l) ^ 2) = ((cyclicDist x y : ℝ) / ℓ) ^ 2 := by
      field_simp
      ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hxy) hℓ.le) 2
  have h1 := key a.1 b.1 (le_max_left _ _)
  have h2 := key a.2 b.2 (le_max_right _ _)
  rw [← (frame_chordPair ℓ a b).1] at h1
  rw [← (frame_chordPair ℓ a b).2] at h2
  fin_cases i
  · exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h1
  · exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) h1
  · exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h2
  · exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) h2

end Chord

/-! ## The contact argument -/

/-- `‖RGη‖² ≤ (∑_{x∈S} y_x)‖η‖²` for `η` supported in `S`. -/
private theorem frame_suppBound {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} (hd : StatePt H E d) (S : Finset (Site l)) (η : Site l → ℂ)
    (hη : ∀ b ∉ S, η b = 0) :
    l2sq ((Rmat d * d.G) *ᵥ η) ≤ (∑ x ∈ S, d.y x) * l2sq η := by
  have hcol : ∀ b, ∑ a, ‖(Rmat d * d.G) a b‖ ^ 2 = d.y b := by
    intro b
    have h := congrFun (congrFun (frame_imGram hd) b) b
    have e : ((Rmat d * d.G)ᴴ * (Rmat d * d.G)) b b =
        ((∑ a, ‖(Rmat d * d.G) a b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      push_cast
      exact Finset.sum_congr rfl fun a _ => by
        rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']
    rw [e, Matrix.map_apply, Matrix.map_apply] at h
    have hGb : d.G b b = d.ν b := by
      rw [hd.2.2.2.2]
      exact (hd.2.2.2.1.2.1 b).symm
    rw [Complex.ofReal_inj.mp h, hGb]
    rfl
  generalize hM : Rmat d * d.G = M at hcol ⊢
  have hrow : ∀ a, ‖(M *ᵥ η) a‖ ^ 2 ≤ (∑ b ∈ S, ‖M a b‖ ^ 2) * l2sq η := by
    intro a
    have h1 : (M *ᵥ η) a = ∑ b ∈ S, M a b * η b := by
      change ∑ b, M a b * η b = _
      exact (Finset.sum_subset (Finset.subset_univ S) fun b _ hb => by
        rw [hη b hb, mul_zero]).symm
    have h2 : ‖(M *ᵥ η) a‖ ≤ ∑ b ∈ S, ‖M a b‖ * ‖η b‖ := by
      rw [h1]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _)
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq S (fun b => ‖M a b‖) (fun b => ‖η b‖)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (h3.trans
      (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  calc l2sq (M *ᵥ η) ≤ ∑ a, (∑ b ∈ S, ‖M a b‖ ^ 2) * l2sq η :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = (∑ b ∈ S, d.y b) * l2sq η := by
        rw [← Finset.sum_mul, Finset.sum_comm]
        simp only [hcol]

private theorem frame_young {t : ℝ} (ht : 0 < t) (p q : ℂ) :
    ‖p + q‖ ^ 2 ≤ (1 + 1 / t) * ‖p‖ ^ 2 + (1 + t) * ‖q‖ ^ 2 := by
  have h0 : 0 ≤ (‖p‖ - t * ‖q‖) ^ 2 / t := by positivity
  have e : (1 + 1 / t) * ‖p‖ ^ 2 + (1 + t) * ‖q‖ ^ 2 - (‖p‖ + ‖q‖) ^ 2 =
      (‖p‖ - t * ‖q‖) ^ 2 / t := by
    field_simp
    ring
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p q) 2
  linarith

/-- The contact argument of §30.1: if `Tr W*W ≥ n/2` then `D₂ ≥ c₀n²`, with `c₀` fixed by the
source constant and the mass constant alone. -/
def FrameContactStmt : Prop :=
  ∀ S1 KV : ℝ, 1 ≤ S1 → 1 ≤ KV → ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (H : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (κ₀ lam diam : ℝ) (U : Matrix (Site l) (Fin n) ℝ) (S : Finset (Site l)) (Sf : ℕ → ℝ)
      (x₁ : Site l), StatePt H E d → 0 < κ₀ → 1 ≤ n → IsFrame U S →
      (∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2) →
      Sf 1 ≤ S1 → SourceBoundOn d (srcSpace (frameP U) x₁) (regOf κ₀ lam d) 1 Sf →
      (∀ x ∈ S, ∀ z ∈ S, (torusDist x z : ℝ) ≤ diam) →
      (∑ x ∈ S, d.y x) * (diam ^ 2 * d.h) ≤ regOf κ₀ lam d →
      (n : ℝ) / 2 ≤ ∑ x, framel κ₀ lam U d x → c₀ * (n : ℝ) ^ 2 ≤ frameD κ₀ lam U d

/-- The contact argument of §30.1. -/
theorem frame_contact : FrameContactStmt := by
  intro S1 KV hS1 hKV
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 * Real.pi * (S1 + 1) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [hr]
    nlinarith [Real.pi_gt_three]
  have hr0 : 0 < r := by linarith
  have hKV0 : 0 < KV := by linarith
  have hS10 : 0 < S1 := by linarith
  refine ⟨1 / (16 * KV * r ^ 2), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    have h := one_le_mul_of_one_le_of_one_le hKV (one_le_pow₀ (n := 2) hr1)
    linarith
  intro l _ n H E d κ₀ lam diam U S Sf x₁ hd hκ hn hF hball hSf hsrc hdiam hscale htr
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    have hU : U = 0 := by
      ext x i
      exact hF.2 x (by simp [h0]) i
    have h1 := congrFun (congrFun hF.1 ⟨0, hn⟩) ⟨0, hn⟩
    rw [hU] at h1
    simp at h1
  have hB := frame_posDef (lam := lam) hd hκ U
  obtain ⟨T, hT, hTB⟩ := frame_factor hB
  have hy := frame_yPos hd
  have hh := frame_hPos hd
  have hℓ : 0 < ellOf d := div_pos one_pos (Real.sqrt_pos.mpr hh)
  have hℓi : ∀ x y : Site l, (torusDist x y : ℝ) / ellOf d = d.rho x y := fun x y => by
    rw [ellOf, RespData.rho, div_div_eq_mul_div, div_one]
  obtain ⟨W, hW⟩ : ∃ W, W = frameX U d * T.map (fun t => (t : ℂ)) := ⟨_, rfl⟩
  have hWV : W = Rmat d * d.G * (U * T).map (fun t => (t : ℂ)) := by
    rw [hW, frameX, Matrix.mul_assoc]
    congr 1
    change U.map Complex.ofRealHom * T.map Complex.ofRealHom = (U * T).map Complex.ofRealHom
    rw [Matrix.map_mul]
  have hrows : ∀ a, framel κ₀ lam U d a = ∑ k, ‖W a k‖ ^ 2 := fun a => by
    rw [hW]
    exact (frame_rows hT a).1
  have hl0 : ∀ a, 0 ≤ framel κ₀ lam U d a := fun a => by
    rw [hrows]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcol : ∀ (i : Fin 4) (k : Fin n), ∑ a, (chord (ellOf d) i a -
      chord (ellOf d) i x₀) ^ 2 * ‖W a k‖ ^ 2 ≤ (S1 + 1) ^ 2 := by
    intro i k
    obtain ⟨w, hw⟩ : ∃ w : Site l → ℝ, w = chord (ellOf d) i := ⟨_, rfl⟩
    obtain ⟨ξ, hξ⟩ : ∃ ξ : Site l → ℂ, ξ = fun a => (((U * T) a k : ℝ) : ℂ) := ⟨_, rfl⟩
    rw [← hw]
    have hWξ : ∀ a, W a k = ((Rmat d * d.G) *ᵥ ξ) a := fun a => by
      rw [hWV, hξ]
      rfl
    have hPξ : frameP U *ᵥ ξ = ξ := by
      have h : frameP U * (U * T).map (fun t => (t : ℂ)) = (U * T).map (fun t => (t : ℂ)) := by
        change (U * Uᵀ).map Complex.ofRealHom * (U * T).map Complex.ofRealHom =
          (U * T).map Complex.ofRealHom
        rw [← Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hF.1, Matrix.one_mul]
      rw [hξ]
      funext a
      exact congrFun (congrFun h a) k
    have hmem : ξ ∈ srcSpace (frameP U) x₁ := ⟨ξ, 0, by rw [hPξ, Pi.single_zero, add_zero]⟩
    have hGξ : l2sq ((Rmat d * d.G) *ᵥ ξ) =
        (Tᵀ * (Uᵀ * d.G.map Complex.im * U) * T) k k := by
      rw [← frame_colGram, ← frame_quad hd U (fun i => T i k), frameX,
        ← mulVec_mulVec (M := Rmat d * d.G)]
      congr 2
      rw [hξ]
      funext a
      simp [mulVec, dotProduct, Matrix.mul_apply]
    have hIm : (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im = l2sq ((Rmat d * d.G) *ᵥ ξ) := by
      have h1 := frame_imForm d.G (fun a => (U * T) a k)
      have h2 := frame_l2sqMulVec (Rmat d * d.G) (fun a => (((U * T) a k : ℝ) : ℂ))
      rw [frame_imGram hd, frame_realForm] at h2
      rw [hξ, h1]
      exact_mod_cast h2.symm
    have hnorm : l2sq ξ = (Tᵀ * T) k k := by
      have e : l2sq ξ = ((U * T)ᵀ * (U * T)) k k := by
        rw [l2sq, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [transpose_apply, hξ]
        simp only [Complex.norm_real, Real.norm_eq_abs, sq, abs_mul_abs_self]
      rw [e, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hF.1, Matrix.one_mul]
    have hN : bNormSq d (regOf κ₀ lam d) ξ = 1 := by
      rw [bNormSq, hIm, hGξ, hnorm]
      have h := congrFun (congrFun hTB k) k
      rw [frameB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq] at h
      exact h
    have hbN : bNorm d (regOf κ₀ lam d) ξ = 1 := by rw [bNorm, hN, Real.sqrt_one]
    have hκξ : regOf κ₀ lam d * l2sq ξ ≤ 1 := by
      have h0 := frame_l2sqNonneg ((Rmat d * d.G) *ᵥ ξ)
      rw [bNormSq, hIm] at hN
      linarith
    obtain ⟨p, hp⟩ : ∃ p, p = (Rmat d * derIter w 1 d.G) *ᵥ ξ := ⟨_, rfl⟩
    have hpb : l2sq p ≤ S1 ^ 2 := by
      have h := (hsrc i ξ hmem).1 1 le_rfl d.G (Set.mem_insert _ _)
      rw [hbN, mul_one, ← hw, ← hp] at h
      have h0 : 0 ≤ wNorm 4 d.mass p := Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
        mul_nonneg (Real.rpow_nonneg (frame_massPos hd a).le _)
          (Real.rpow_nonneg (norm_nonneg _) _)) _
      exact (Real.sqrt_le_left hS10.le).mp (by linarith)
    obtain ⟨η, hη⟩ : ∃ η : Site l → ℂ, η = fun b => ((w b - w x₀ : ℝ) : ℂ) * ξ b := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = (Rmat d * d.G) *ᵥ η := ⟨_, rfl⟩
    have hsupp : ∀ b ∉ S, ξ b = 0 := fun b hb => by
      have h0 : (U * T) b k = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun i _ => by rw [hF.2 b hb i, zero_mul]
      rw [hξ]
      simp only [h0, Complex.ofReal_zero]
    have hqb : l2sq q ≤ 1 := by
      have h1 := frame_suppBound hd S η (fun b hb => by simp only [hη, hsupp b hb, mul_zero])
      have h2 : l2sq η ≤ (diam ^ 2 * d.h) * l2sq ξ := by
        rw [l2sq, l2sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hb : b ∈ S
        · simp only [hη]
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [hw]
          refine (frame_chordUpper hℓ i b x₀).trans ?_
          rw [hℓi, RespData.rho, mul_pow, Real.sq_sqrt hh.le]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiam b hb x₀ hx₀) 2) hh.le
        · simp only [hη, hsupp b hb, mul_zero, norm_zero]
          norm_num
      have h3 : 0 ≤ ∑ x ∈ S, d.y x := Finset.sum_nonneg fun x _ => (hy x).le
      calc l2sq q ≤ (∑ x ∈ S, d.y x) * l2sq η := hq ▸ h1
        _ ≤ (∑ x ∈ S, d.y x) * ((diam ^ 2 * d.h) * l2sq ξ) := mul_le_mul_of_nonneg_left h2 h3
        _ = ((∑ x ∈ S, d.y x) * (diam ^ 2 * d.h)) * l2sq ξ := by ring
        _ ≤ regOf κ₀ lam d * l2sq ξ :=
            mul_le_mul_of_nonneg_right hscale (frame_l2sqNonneg _)
        _ ≤ 1 := hκξ
    have hid : ∀ a, ((w a - w x₀ : ℝ) : ℂ) * W a k = p a + q a := by
      intro a
      have hder : ∀ b, derIter w 1 d.G a b = ((w a - w b : ℝ) : ℂ) * d.G a b := fun b => by
        simp only [derIter, Function.iterate_one, der, diagR, Matrix.sub_apply, diagonal_mul,
          mul_diagonal]
        push_cast
        ring
      rw [hWξ, hp, hq]
      simp only [← mulVec_mulVec]
      simp only [Rmat, mulVec_diagonal]
      rw [mul_left_comm, ← mul_add]
      congr 1
      simp only [mulVec, dotProduct, hder, hη]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      ring
    calc ∑ a, (w a - w x₀) ^ 2 * ‖W a k‖ ^ 2 = ∑ a, ‖p a + q a‖ ^ 2 :=
          Finset.sum_congr rfl fun a _ => by
            rw [← hid, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ a, ((1 + 1 / S1) * ‖p a‖ ^ 2 + (1 + S1) * ‖q a‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => frame_young hS10 _ _
      _ = (1 + 1 / S1) * l2sq p + (1 + S1) * l2sq q := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rfl
      _ ≤ (1 + 1 / S1) * S1 ^ 2 + (1 + S1) * 1 := by gcongr
      _ = (S1 + 1) ^ 2 := by
          field_simp
          ring
  have hsum : ∑ a, (∑ i : Fin 4, (chord (ellOf d) i a - chord (ellOf d) i x₀) ^ 2) *
      framel κ₀ lam U d a ≤ 4 * n * (S1 + 1) ^ 2 := by
    have e : ∑ a, (∑ i : Fin 4, (chord (ellOf d) i a - chord (ellOf d) i x₀) ^ 2) *
        framel κ₀ lam U d a =
        ∑ i : Fin 4, ∑ k : Fin n, ∑ a,
          (chord (ellOf d) i a - chord (ellOf d) i x₀) ^ 2 * ‖W a k‖ ^ 2 := by
      simp only [hrows, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [e]
    calc _ ≤ ∑ _i : Fin 4, ∑ _k : Fin n, (S1 + 1) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hcol i k
      _ = 4 * n * (S1 + 1) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hmom : ∑ a, d.rho x₀ a ^ 2 * framel κ₀ lam U d a ≤
      Real.pi ^ 2 * n * (S1 + 1) ^ 2 := by
    have h1 : ∑ a, 4 / Real.pi ^ 2 * (d.rho x₀ a ^ 2 * framel κ₀ lam U d a) ≤
        4 * n * (S1 + 1) ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun a _ => ?_) hsum
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hl0 a)
      have h := frame_chordLower hℓ a x₀
      have e : torusDist a x₀ = torusDist x₀ a := by
        simp only [torusDist, cyclicDist, min_comm]
      rwa [hℓi, show d.rho a x₀ = d.rho x₀ a by rw [RespData.rho, RespData.rho, e]] at h
    rw [← Finset.mul_sum] at h1
    have hπ := Real.pi_ne_zero
    calc ∑ a, d.rho x₀ a ^ 2 * framel κ₀ lam U d a = Real.pi ^ 2 / 4 *
          (4 / Real.pi ^ 2 * ∑ a, d.rho x₀ a ^ 2 * framel κ₀ lam U d a) := by field_simp
      _ ≤ Real.pi ^ 2 / 4 * (4 * n * (S1 + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.pi ^ 2 * n * (S1 + 1) ^ 2 := by ring
  have hfar : ∑ a ∈ Finset.univ.filter (fun a => ¬ d.rho x₀ a ≤ r), framel κ₀ lam U d a ≤
      n / 4 := by
    have h1 : r ^ 2 * ∑ a ∈ Finset.univ.filter (fun a => ¬ d.rho x₀ a ≤ r),
        framel κ₀ lam U d a ≤ Real.pi ^ 2 * n * (S1 + 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun a ha => ?_) (le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun a _ _ => mul_nonneg (sq_nonneg _) (hl0 a)) hmom)
      rw [Finset.mem_filter] at ha
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le (le_of_not_ge ha.2) 2) (hl0 a)
    have e : Real.pi ^ 2 * n * (S1 + 1) ^ 2 = r ^ 2 * (n / 4) := by
      rw [hr]
      ring
    rw [e] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  obtain ⟨s, hs⟩ : ∃ s, s = Finset.univ.filter (fun a => d.rho x₀ a ≤ r) := ⟨_, rfl⟩
  have hnear : (n : ℝ) / 4 ≤ ∑ a ∈ s, framel κ₀ lam U d a := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => d.rho x₀ a ≤ r)
      (framel κ₀ lam U d)
    rw [← hs] at h
    linarith
  have hx₀s : x₀ ∈ s := by
    have h0 : d.rho x₀ x₀ = 0 := by simp [RespData.rho, torusDist, cyclicDist]
    rw [hs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [h0]; exact hr0.le⟩
  have hCS := Finset.sq_sum_div_le_sum_sq_div s (framel κ₀ lam U d) (g := d.mass)
    (fun a _ => frame_massPos hd a)
  have hg : ∑ a ∈ s, d.mass a ≤ KV * r ^ 2 := by
    rw [hs, Finset.sum_filter]
    exact hball x₀ r hr1
  have hg0 : 0 < ∑ a ∈ s, d.mass a := Finset.sum_pos (fun a _ => frame_massPos hd a) ⟨x₀, hx₀s⟩
  have hD : ∑ a ∈ s, framel κ₀ lam U d a ^ 2 / d.mass a ≤ frameD κ₀ lam U d :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun a _ _ => div_nonneg (sq_nonneg _) (frame_massPos hd a).le
  have hD0 : 0 ≤ frameD κ₀ lam U d :=
    Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (frame_massPos hd a).le
  have h1 := (div_le_iff₀ hg0).mp (hCS.trans hD)
  have h2 : ((n : ℝ) / 4) ^ 2 ≤ frameD κ₀ lam U d * (KV * r ^ 2) :=
    le_trans (pow_le_pow_left₀ (by positivity) hnear 2)
      (h1.trans (mul_le_mul_of_nonneg_left hg hD0))
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

/-! ## The real noise -/

private theorem frame_mapIm {ι κ : Type*} [Fintype ι] (T : Matrix ι κ ℝ) (Y : Matrix ι ι ℂ) :
    Tᵀ * Y.map Complex.im * T =
      ((T.map (fun t => (t : ℂ)))ᵀ * Y * T.map (fun t => (t : ℂ))).map Complex.im := by
  ext k k'
  simp only [Matrix.map_apply, Matrix.mul_apply, transpose_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.im_mul_ofReal, Complex.im_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.im_ofReal_mul]

/-- `Tr (B⁻¹NB⁻¹N)` through the rows of `W = XT`. -/
private theorem frame_traceSq {l : ℕ} [NeZero l] {n : ℕ} {d : RespData l} {κ₀ lam : ℝ}
    {U : Matrix (Site l) (Fin n) ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : (frameB κ₀ lam U d)⁻¹ = T * Tᵀ) {W : Matrix (Site l) (Fin n) ℂ}
    (hW : W = frameX U d * T.map (fun t => (t : ℂ))) (z : Site l → ℂ) :
    ((frameB κ₀ lam U d)⁻¹ * frameN U d z * ((frameB κ₀ lam U d)⁻¹ * frameN U d z)).trace =
      ∑ k, ∑ k', (∑ a, W a k * z a * W a k').im ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M, M = Tᵀ * frameN U d z * T := ⟨_, rfl⟩
  have h1 : ((frameB κ₀ lam U d)⁻¹ * frameN U d z *
      ((frameB κ₀ lam U d)⁻¹ * frameN U d z)).trace = (M * M).trace := by
    rw [hT]
    have e1 : T * Tᵀ * frameN U d z * (T * Tᵀ * frameN U d z) =
        T * (Tᵀ * frameN U d z * T * Tᵀ * frameN U d z) := by
      simp only [Matrix.mul_assoc]
    rw [e1, trace_mul_comm, hM]
    simp only [Matrix.mul_assoc]
  have hMe : ∀ k k', M k k' = -(∑ a, W a k * z a * W a k').im := by
    intro k k'
    have e : M = -((Wᵀ * diagonal z * W).map Complex.im) := by
      rw [hM, frameN, Matrix.mul_neg, Matrix.neg_mul, frame_mapIm, hW, transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.neg_apply, Matrix.map_apply, Matrix.mul_apply]
    congr 2
    exact Finset.sum_congr rfl fun a _ => by rw [mul_diagonal, transpose_apply]
  rw [h1, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [hMe, hMe, show (∑ a, W a k' * z a * W a k) = ∑ a, W a k * z a * W a k' from
    Finset.sum_congr rfl fun a _ => by ring]
  ring

private theorem frame_imSum {n : ℕ} (w : Fin n → ℂ) :
    ∑ k, ∑ k', (w k * w k').im ^ 2 =
      ((∑ k, ‖w k‖ ^ 2) ^ 2 - ((∑ k, w k ^ 2) ^ 2).re) / 2 := by
  have h : ∀ z : ℂ, z.im ^ 2 = (‖z‖ ^ 2 - (z ^ 2).re) / 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply, sq z, Complex.mul_re]
    ring
  simp_rw [h, ← Finset.sum_div, Finset.sum_sub_distrib]
  congr 2
  · rw [sq (∑ k, ‖w k‖ ^ 2), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by
      rw [norm_mul, mul_pow]
  · rw [sq (∑ k, w k ^ 2), Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k' _ => by rw [mul_pow]

/-- At `‖Q‖ ≤ 1/8` the resolvent `(I − Q)⁻¹` exists and is within `1/7` of the identity. -/
private theorem frame_resolventBound {l : ℕ} [NeZero l] {Q : Matrix (Site l) (Site l) ℂ}
    (hQ : OpNormLe Q (1 / 8)) :
    IsUnit (1 - Q).det ∧ ∀ v : Site l → ℂ,
      ∑ a, ‖(((1 - Q)⁻¹ - 1) *ᵥ v) a‖ ^ 2 ≤ (1 / 7) ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
  have hnorm : ∀ u : Site l → ℂ, ‖WithLp.toLp 2 (Q *ᵥ u)‖ ≤ 1 / 8 * ‖WithLp.toLp 2 u‖ := by
    intro u
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact hQ u
  have hsolve : ∀ u v : Site l → ℂ, u - Q *ᵥ u = v →
      ‖WithLp.toLp 2 u‖ ≤ 8 / 7 * ‖WithLp.toLp 2 v‖ := by
    intro u v h
    have h1 : WithLp.toLp 2 u = WithLp.toLp 2 v + WithLp.toLp 2 (Q *ᵥ u) := by
      rw [← WithLp.toLp_add, ← h, sub_add_cancel]
    have h2 := norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 (Q *ᵥ u))
    rw [← h1] at h2
    have h3 := hnorm u
    linarith
  have hdet : IsUnit (1 - Q).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    rw [sub_mulVec, one_mulVec] at hu
    have h := hsolve u 0 hu
    rw [WithLp.toLp_zero, norm_zero, mul_zero] at h
    exact hu0 ((WithLp.toLp_eq_zero 2).mp (norm_le_zero_iff.mp h))
  refine ⟨hdet, fun v => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (1 - Q)⁻¹ *ᵥ v := ⟨_, rfl⟩
  have h1 : u - Q *ᵥ u = v := by
    have h : (1 - Q) *ᵥ u = v := by
      rw [hu, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rwa [sub_mulVec, one_mulVec] at h
  have h2 : ((1 - Q)⁻¹ - 1) *ᵥ v = Q *ᵥ u := by
    rw [sub_mulVec, one_mulVec, ← hu]
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact sub_eq_iff_eq_add.mp h1)
  have h3 : ‖WithLp.toLp 2 (Q *ᵥ u)‖ ≤ 1 / 7 * ‖WithLp.toLp 2 v‖ := by
    have h4 := hnorm u
    have h5 := hsolve u v h1
    linarith
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h6
  rw [h2]
  exact h6

/-- `ξ(j)_a = T_aj/(√β y_a)` with `T = (I − Q)⁻¹`. -/
private theorem frame_xi {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} (hd : StatePt H E d) (hdet : IsUnit (1 - analyticQ d.G d.β).det) :
    (∀ j a, d.Zdir j a =
      (1 : Matrix (Site l) (Site l) ℂ) a j / ((Real.sqrt d.β * d.y a : ℝ) : ℂ)) ∧
    ∀ j a, d.ξ j a =
      (1 - analyticQ d.G d.β)⁻¹ a j / ((Real.sqrt d.β * d.y a : ℝ) : ℂ) := by
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hy := frame_yPos hd
  have hsb : (Real.sqrt d.β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
  have hy0 : ∀ a, (d.y a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  have hsq : ∀ a, Real.sqrt (d.m * d.mass a) = Real.sqrt d.β * d.y a := fun a => by
    have e : d.m * d.mass a = d.β * d.y a ^ 2 := by
      rw [RespData.mass, RespData.h]
      field_simp
    rw [e, Real.sqrt_mul hβ.le, Real.sqrt_sq (hy a).le]
  have hZ : ∀ j a, d.Zdir j a =
      (1 : Matrix (Site l) (Site l) ℂ) a j / ((Real.sqrt d.β * d.y a : ℝ) : ℂ) := fun j a => by
    rw [RespData.Zdir, Matrix.one_apply]
    split_ifs with h
    · subst h
      rw [hsq]
      push_cast
      ring
    · simp
  refine ⟨hZ, fun j a => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (1 - analyticQ d.G d.β)⁻¹ := ⟨_, rfl⟩
  have hQM : (1 - analyticQ d.G d.β) * M = 1 := by rw [hM]; exact mul_nonsing_inv _ hdet
  have hD : diagonal (fun a => (d.y a : ℂ)) * diagonal (fun a => (d.y a : ℂ)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hy0 a)
  have hD' : diagonal (fun a => (d.y a : ℂ)⁻¹) * diagonal (fun a => (d.y a : ℂ)) = 1 :=
    mul_eq_one_comm.mp hD
  have hQd : d.Qd = diagonal (fun a => (d.y a : ℂ)⁻¹) * analyticQ d.G d.β *
      diagonal (fun a => (d.y a : ℂ)) := by
    ext x z
    rw [mul_diagonal, diagonal_mul]
    simp only [RespData.Qd, analyticQ, of_apply]
    push_cast
    ring
  have hinv : (1 - d.Qd) * (diagonal (fun a => (d.y a : ℂ)⁻¹) * M *
      diagonal (fun a => (d.y a : ℂ))) = 1 := by
    have e : 1 - d.Qd = diagonal (fun a => (d.y a : ℂ)⁻¹) * (1 - analyticQ d.G d.β) *
        diagonal (fun a => (d.y a : ℂ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hD', hQd]
    rw [e]
    calc _ = diagonal (fun a => (d.y a : ℂ)⁻¹) * ((1 - analyticQ d.G d.β) *
          (diagonal (fun a => (d.y a : ℂ)) * diagonal (fun a => (d.y a : ℂ)⁻¹)) * M) *
          diagonal (fun a => (d.y a : ℂ)) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD, Matrix.mul_one, hQM, Matrix.mul_one, hD']
  have hS : d.S = diagonal (fun a => (d.y a : ℂ)⁻¹) * M * diagonal (fun a => (d.y a : ℂ)) := by
    rw [RespData.S]
    exact Matrix.inv_eq_right_inv hinv
  have e : d.ξ j a = ∑ b, d.S a b * d.Zdir j b := rfl
  rw [e, Finset.sum_eq_single j, ← hM]
  · rw [hZ, Matrix.one_apply_eq, hS, mul_diagonal, diagonal_mul]
    have := hy0 a
    have := hy0 j
    push_cast
    field_simp
  · intro b _ hb
    rw [hZ, Matrix.one_apply_ne hb, zero_div, mul_zero]
  · simp

/-- The exact real noise, and its lower bound for the full noise `ξ` when `F ≤ D₂/4` and `‖Q‖ ≤
1/8` (§30.1). -/
theorem frame_real_noise {l : ℕ} [NeZero l] {n : ℕ} {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {d : RespData l} (hd : StatePt H E d) {κ₀ lam : ℝ} (hκ : 0 < κ₀)
    (hQ : OpNormLe (analyticQ d.G d.β) (1 / 8)) (U : Matrix (Site l) (Fin n) ℝ) :
    ∑ j, ((frameB κ₀ lam U d)⁻¹ * frameN U d (d.Zdir j) *
        ((frameB κ₀ lam U d)⁻¹ * frameN U d (d.Zdir j))).trace =
      (∑ x, (framel κ₀ lam U d x ^ 2 - (frameu κ₀ lam U d x ^ 2).re) / d.mass x) / (2 * d.m) ∧
    (frameF κ₀ lam U d ≤ frameD κ₀ lam U d / 4 →
      frameD κ₀ lam U d / (5 * d.m) ≤ frameQV κ₀ lam U d) := by
  have hB := frame_posDef (lam := lam) hd hκ U
  obtain ⟨T, hT, -⟩ := frame_factor hB
  obtain ⟨W, hW⟩ : ∃ W, W = frameX U d * T.map (fun t => (t : ℂ)) := ⟨_, rfl⟩
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.2.2.1
  have hy := frame_yPos hd
  have hc := frame_massPos hd
  obtain ⟨hdet, hbd⟩ := frame_resolventBound hQ
  obtain ⟨hZ, hξ⟩ := frame_xi hd hdet
  have htr := frame_traceSq hT hW
  have hrows : ∀ x, framel κ₀ lam U d x = ∑ k, ‖W x k‖ ^ 2 ∧
      frameu κ₀ lam U d x = ∑ k, W x k ^ 2 := fun x => by
    rw [hW]
    exact frame_rows hT x
  have hbare : ∀ j, ∑ k, ∑ k', (∑ a, W a k * d.Zdir j a * W a k').im ^ 2 =
      (framel κ₀ lam U d j ^ 2 - (frameu κ₀ lam U d j ^ 2).re) / d.mass j / (2 * d.m) := by
    intro j
    have e : ∀ k k', ∑ a, W a k * d.Zdir j a * W a k' =
        ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) * (W j k * W j k') := by
      intro k k'
      rw [Finset.sum_eq_single j]
      · rw [RespData.Zdir, ite_eq_left rfl]
        ring
      · intro a _ ha
        rw [RespData.Zdir, ite_eq_right ha, mul_zero, zero_mul]
      · simp
    simp_rw [e, Complex.im_ofReal_mul, mul_pow, ← Finset.mul_sum]
    rw [frame_imSum (fun k => W j k), (hrows j).1, (hrows j).2, div_pow, one_pow,
      Real.sq_sqrt (mul_pos hm (hc j)).le]
    have := (hc j).ne'
    have := hm.ne'
    field_simp
  have hbareSum : ∑ j, ∑ k, ∑ k', (∑ a, W a k * d.Zdir j a * W a k').im ^ 2 =
      (∑ x, (framel κ₀ lam U d x ^ 2 - (frameu κ₀ lam U d x ^ 2).re) / d.mass x) /
        (2 * d.m) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => hbare j
  refine ⟨?_, fun hF => ?_⟩
  · rw [← hbareSum]
    exact Finset.sum_congr rfl fun j _ => htr _
  obtain ⟨M, hM⟩ : ∃ M, M = (1 - analyticQ d.G d.β)⁻¹ := ⟨_, rfl⟩
  have hMsym : (M - 1)ᵀ = M - 1 := by
    have hQsym : (analyticQ d.G d.β)ᵀ = analyticQ d.G d.β := by
      ext a b
      simp only [transpose_apply, analyticQ, of_apply, frame_symm hd a b]
    rw [hM, transpose_sub, transpose_nonsing_inv, transpose_sub, transpose_one, hQsym]
  obtain ⟨P, hP⟩ : ∃ P : Site l → Fin n → Fin n → ℂ,
      P = fun j k k' => ∑ a, W a k * d.Zdir j a * W a k' := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : Site l → Fin n → Fin n → ℂ,
      Q = fun j k k' => ∑ a, W a k * d.ξ j a * W a k' := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin n → Fin n → Site l → ℂ,
      f = fun k k' a => W a k * W a k' / ((Real.sqrt d.β * d.y a : ℝ) : ℂ) := ⟨_, rfl⟩
  have hQV : frameQV κ₀ lam U d = ∑ j, ∑ k, ∑ k', (Q j k k').im ^ 2 := by
    rw [hQd]
    exact Finset.sum_congr rfl fun j _ => htr _
  have hE : ∀ j k k', Q j k k' - P j k k' = ((M - 1) *ᵥ f k k') j := by
    intro j k k'
    have hMt : ∀ a, (M - 1) j a = (M - 1) a j := fun a => by
      have h := congrFun (congrFun hMsym a) j
      rwa [transpose_apply] at h
    have e : ((M - 1) *ᵥ f k k') j = ∑ a, (M - 1) j a * f k k' a := rfl
    simp only [hQd, hP]
    rw [e, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hMt, hξ, hZ, ← hM, Matrix.sub_apply, hf]
    ring
  have herr : ∑ j, ∑ k, ∑ k', ‖Q j k k' - P j k k'‖ ^ 2 ≤
      frameD κ₀ lam U d / (49 * d.m) := by
    have h1 : ∀ k k', ∑ j, ‖Q j k k' - P j k k'‖ ^ 2 ≤ (1 / 7) ^ 2 * ∑ a, ‖f k k' a‖ ^ 2 := by
      intro k k'
      simp_rw [hE, hM]
      exact hbd (f k k')
    have h2 : ∑ k, ∑ k', ∑ a, ‖f k k' a‖ ^ 2 = frameD κ₀ lam U d / d.m := by
      have e : ∀ a, ∑ k, ∑ k', ‖f k k' a‖ ^ 2 =
          framel κ₀ lam U d a ^ 2 / d.mass a / d.m := by
        intro a
        have hmc : d.β * d.y a ^ 2 = d.m * d.mass a := by
          rw [RespData.mass, RespData.h]
          field_simp
        have h3 : ∀ k k', ‖f k k' a‖ ^ 2 =
            ‖W a k‖ ^ 2 * ‖W a k'‖ ^ 2 / (d.m * d.mass a) := by
          intro k k'
          simp only [hf]
          rw [norm_div, norm_mul, div_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
            sq_abs, mul_pow (Real.sqrt _), Real.sq_sqrt hβ.le, hmc]
        simp_rw [h3, ← Finset.sum_div]
        rw [← Finset.sum_mul_sum, ← (hrows a).1, ← sq, div_div, mul_comm d.m]
      calc ∑ k, ∑ k', ∑ a, ‖f k k' a‖ ^ 2 = ∑ k, ∑ a, ∑ k', ‖f k k' a‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ a, ∑ k, ∑ k', ‖f k k' a‖ ^ 2 := Finset.sum_comm
        _ = _ := by
            rw [frameD, Finset.sum_div]
            exact Finset.sum_congr rfl fun a _ => e a
    calc ∑ j, ∑ k, ∑ k', ‖Q j k k' - P j k k'‖ ^ 2
        = ∑ k, ∑ j, ∑ k', ‖Q j k k' - P j k k'‖ ^ 2 := Finset.sum_comm
      _ = ∑ k, ∑ k', ∑ j, ‖Q j k k' - P j k k'‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ ≤ ∑ k, ∑ k', (1 / 7) ^ 2 * ∑ a, ‖f k k' a‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => h1 k k'
      _ = (1 / 7) ^ 2 * (frameD κ₀ lam U d / d.m) := by
          simp_rw [← Finset.mul_sum]
          rw [h2]
      _ = frameD κ₀ lam U d / (49 * d.m) := by ring
  have hlow : (frameD κ₀ lam U d - frameF κ₀ lam U d) / (2 * d.m) ≤
      ∑ j, ∑ k, ∑ k', (P j k k').im ^ 2 := by
    simp only [hP]
    rw [hbareSum]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [frameD, frameF, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (hc x).le
    have h1 : (frameu κ₀ lam U d x ^ 2).re ≤ ‖frameu κ₀ lam U d x‖ ^ 2 :=
      (Complex.re_le_norm _).trans_eq (norm_pow _ _)
    linarith
  have hyoung : ∑ j, ∑ k, ∑ k', (P j k k').im ^ 2 ≤
      13 / 10 * frameQV κ₀ lam U d + 13 / 3 * ∑ j, ∑ k, ∑ k', ‖Q j k k' - P j k k'‖ ^ 2 := by
    rw [hQV]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
      Finset.sum_le_sum fun k' _ => ?_
    have h1 : (Q j k k' - P j k k').im ^ 2 ≤ ‖Q j k k' - P j k k'‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq]
      exact le_add_of_nonneg_left (mul_self_nonneg _)
    rw [Complex.sub_im] at h1
    nlinarith [sq_nonneg (3 * (Q j k k').im + 10 * ((Q j k k').im - (P j k k').im))]
  have hD0 : 0 ≤ frameD κ₀ lam U d / d.m :=
    div_nonneg (Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hc a).le) hm.le
  have e5 : frameD κ₀ lam U d / (5 * d.m) = frameD κ₀ lam U d / d.m / 5 := by ring
  have e49 : frameD κ₀ lam U d / (49 * d.m) = frameD κ₀ lam U d / d.m / 49 := by ring
  have hlow' : 3 / 8 * (frameD κ₀ lam U d / d.m) ≤
      (frameD κ₀ lam U d - frameF κ₀ lam U d) / (2 * d.m) := by
    have e : 3 / 8 * (frameD κ₀ lam U d / d.m) =
        (frameD κ₀ lam U d - frameD κ₀ lam U d / 4) / (2 * d.m) := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [e5]
  rw [e49] at herr
  linarith

end Anderson2D.Resp
