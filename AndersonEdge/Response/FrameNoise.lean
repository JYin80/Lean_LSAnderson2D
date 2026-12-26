module

public import AndersonEdge.Response.Objects
public import Anderson2D.Resp.FrameRate

/-!
# The noise of the logarithmic determinant of a frame

(34.8) [eq:L21]: the lower bound of the normalized noise with the loss `F`, and the drift and the
bracket of `log det B` along the evolution, for any real frame with (34.2) [eq:restr].
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The constant `c₂` of (34.8) [eq:L21] at the gap `‖Q‖ ≤ q`: half of `1/4 − (q/(1−q))²`. -/
def noiseRate (q : ℝ) : ℝ := (1 / 4 - (q / (1 - q)) ^ 2) / 2

/-! ### The frozen state -/

/-- The resolvent of a frozen state is symmetric. -/
private theorem frameNoise_symm {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) (a b : Site l) : d.G b a = d.G a b := by
  obtain ⟨hH, -, -, hroot, hG⟩ := hd
  rw [hG]
  exact root_resolvent_symm hH.1 hH.2 hroot.1 a b

/-- A state of the root domain is a frozen state, with `𝔪 = 1/γ`. -/
private theorem frameNoise_state {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) :
    StatePt (respHam' H0 Z) E (stateData' H0 E γ (Z, s)) ∧
      (stateData' H0 E γ (Z, s)).m = 1 / γ := by
  obtain ⟨hm, hβ, hroot, hG, -⟩ := Anderson2D.Unif.dynGenR_state H0 E γ Z s hH hγ hp
  refine ⟨⟨Anderson2D.Unif.dynGenR_ham H0 hH Z, hm, hβ, hroot, hG⟩, ?_⟩
  simp only [stateData']

/-- `(√β y_a)² = 𝔪 c_a`. -/
private theorem frameNoise_scaleSq {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) (a : Site l) : (√d.β * d.y a) ^ 2 = d.m * d.mass a := by
  have hm : d.m ≠ 0 := (show 0 < d.m from hd.2.1).ne'
  rw [mul_pow, Real.sq_sqrt (show 0 < d.β from hd.2.2.1).le, RespData.mass, RespData.h]
  field_simp

/-- `√β y_a > 0`. -/
private theorem frameNoise_scalePos {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) (a : Site l) : 0 < √d.β * d.y a :=
  mul_pos (Real.sqrt_pos.2 hd.2.2.1) (hd.2.2.2.1.2.2 a)

/-- `∑_a |g_a/(√β y_a)|² = 𝔪⁻¹ ∑_a |g_a|²/c_a`. -/
private theorem frameNoise_normSq {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) (g : Site l → ℂ) :
    ∑ a, ‖g a / ((√d.β * d.y a : ℝ) : ℂ)‖ ^ 2 = (∑ a, ‖g a‖ ^ 2 / d.mass a) / d.m := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, frameNoise_scaleSq hd,
    div_div, mul_comm d.m]

/-! ### The resolvent of `Q` and the noise directions -/

/-- At `‖Q‖ ≤ q < 1` the resolvent `(I − Q)⁻¹` exists, has norm at most `1/(1−q)` and is within
`q/(1−q)` of the identity. -/
private theorem frameNoise_resolvent {Q : Matrix (Site l) (Site l) ℂ} {q : ℝ}
    (hq : 0 ≤ q ∧ q < 1) (hQ : OpNormLe Q q) :
    IsUnit (1 - Q).det ∧
      (∀ v : Site l → ℂ, ∑ a, ‖((1 - Q)⁻¹ *ᵥ v) a‖ ^ 2 ≤
        (1 / (1 - q)) ^ 2 * ∑ a, ‖v a‖ ^ 2) ∧
      ∀ v : Site l → ℂ, ∑ a, ‖(((1 - Q)⁻¹ - 1) *ᵥ v) a‖ ^ 2 ≤
        (q / (1 - q)) ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hnorm : ∀ u : Site l → ℂ, ‖WithLp.toLp 2 (Q *ᵥ u)‖ ≤ q * ‖WithLp.toLp 2 u‖ := by
    intro u
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hq.1 (norm_nonneg _)) ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact hQ u
  have hsolve : ∀ u v : Site l → ℂ, u - Q *ᵥ u = v →
      ‖WithLp.toLp 2 u‖ ≤ 1 / (1 - q) * ‖WithLp.toLp 2 v‖ := by
    intro u v h
    have h1 : WithLp.toLp 2 u = WithLp.toLp 2 v + WithLp.toLp 2 (Q *ᵥ u) := by
      rw [← WithLp.toLp_add, ← h, sub_add_cancel]
    have h2 := norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 (Q *ᵥ u))
    rw [← h1] at h2
    have h3 := hnorm u
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h1q]
    linarith
  have hsq : ∀ (x y : Site l → ℂ) (c : ℝ), ‖WithLp.toLp 2 x‖ ≤ c * ‖WithLp.toLp 2 y‖ →
      ∑ a, ‖x a‖ ^ 2 ≤ c ^ 2 * ∑ a, ‖y a‖ ^ 2 := by
    intro x y c h
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h6
  have hdet : IsUnit (1 - Q).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    rw [sub_mulVec, one_mulVec] at hu
    have h := hsolve u 0 hu
    rw [WithLp.toLp_zero, norm_zero, mul_zero] at h
    exact hu0 ((WithLp.toLp_eq_zero 2).mp (norm_le_zero_iff.mp h))
  have hsys : ∀ v : Site l → ℂ, (1 - Q)⁻¹ *ᵥ v - Q *ᵥ ((1 - Q)⁻¹ *ᵥ v) = v := by
    intro v
    have h : (1 - Q) *ᵥ ((1 - Q)⁻¹ *ᵥ v) = v := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rwa [sub_mulVec, one_mulVec] at h
  refine ⟨hdet, fun v => hsq _ _ _ (hsolve _ v (hsys v)), fun v => ?_⟩
  have h2 : ((1 - Q)⁻¹ - 1) *ᵥ v = Q *ᵥ ((1 - Q)⁻¹ *ᵥ v) := by
    rw [sub_mulVec, one_mulVec]
    exact sub_eq_iff_eq_add.mpr (by
      rw [add_comm]; exact sub_eq_iff_eq_add.mp (hsys v))
  rw [h2]
  refine hsq _ _ _ ((hnorm _).trans ?_)
  refine (mul_le_mul_of_nonneg_left (hsolve _ v (hsys v)) hq.1).trans_eq ?_
  ring

/-- `∑_a Z_j(a) g_a = g_j/(√β y_j)` and `∑_a ξ_j(a) g_a = ((I − Q)⁻¹ (g/(√β y)))_j`. -/
private theorem frameNoise_dirs {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) (hdet : IsUnit (1 - analyticQ d.G d.β).det) (g : Site l → ℂ)
    (j : Site l) :
    ∑ a, d.Zdir j a * g a = g j / ((√d.β * d.y j : ℝ) : ℂ) ∧
      ∑ a, d.ξ j a * g a =
        ((1 - analyticQ d.G d.β)⁻¹ *ᵥ fun a => g a / ((√d.β * d.y a : ℝ) : ℂ)) j := by
  have hy : ∀ a, 0 < d.y a := fun a => hd.2.2.2.1.2.2 a
  have hy0 : ∀ a, (d.y a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  have hsb : (√d.β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (show 0 < d.β from hd.2.2.1)).ne'
  have hs : ∀ a, √(d.m * d.mass a) = √d.β * d.y a := fun a => by
    rw [← frameNoise_scaleSq hd a, Real.sqrt_sq (frameNoise_scalePos hd a).le]
  have hZ : ∀ j a, d.Zdir j a =
      (1 : Matrix (Site l) (Site l) ℂ) a j / ((√d.β * d.y a : ℝ) : ℂ) := fun j a => by
    rw [RespData.Zdir, Matrix.one_apply]
    split_ifs with h
    · subst h
      rw [hs]
      push_cast
      ring
    · simp
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_eq_single j]
    · rw [hZ, Matrix.one_apply_eq]
      ring
    · intro a _ ha
      rw [hZ, Matrix.one_apply_ne ha, zero_div, zero_mul]
    · simp
  obtain ⟨M, hM⟩ : ∃ M, M = (1 - analyticQ d.G d.β)⁻¹ := ⟨_, rfl⟩
  have hQsym : (analyticQ d.G d.β)ᵀ = analyticQ d.G d.β := by
    ext a b
    simp only [transpose_apply, analyticQ, of_apply, frameNoise_symm hd a b]
  have hMsym : Mᵀ = M := by
    rw [hM, transpose_nonsing_inv, transpose_sub, transpose_one, hQsym]
  have hQM : (1 - analyticQ d.G d.β) * M = 1 := by rw [hM]; exact mul_nonsing_inv _ hdet
  have hD : diagonal (fun a => (d.y a : ℂ)) * diagonal (fun a => (d.y a : ℂ)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun a => mul_inv_cancel₀ (hy0 a))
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
  have hξ : ∀ a, d.ξ j a = M j a / ((√d.β * d.y a : ℝ) : ℂ) := by
    intro a
    have e : d.ξ j a = ∑ b, d.S a b * d.Zdir j b := by
      simp only [RespData.ξ, mulVec, dotProduct]
    have hMs : M a j = M j a := by
      have h := congrFun (congrFun hMsym j) a
      rwa [transpose_apply] at h
    rw [e, Finset.sum_eq_single j, ← hMs]
    · rw [hZ, Matrix.one_apply_eq, hS, mul_diagonal, diagonal_mul]
      have := hy0 a
      have := hy0 j
      push_cast
      field_simp
    · intro b _ hb
      rw [hZ, Matrix.one_apply_ne hb, zero_div, mul_zero]
    · simp
  rw [← hM]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hξ]
  ring

/-! ### The normalized columns `W = XT` -/

/-- `Tᵀ (Im Y) T = Im (Tᵀ Y T)` for a real `T`. -/
private theorem frameNoise_mapIm {ι κ : Type*} [Fintype ι] (T : Matrix ι κ ℝ)
    (Y : Matrix ι ι ℂ) :
    Tᵀ * Y.map Complex.im * T =
      ((T.map (fun t => (t : ℂ)))ᵀ * Y * T.map (fun t => (t : ℂ))).map Complex.im := by
  ext k k'
  simp only [Matrix.map_apply, Matrix.mul_apply, transpose_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.im_mul_ofReal, Complex.im_sum]
  exact congrArg (· * T j k') (Finset.sum_congr rfl fun i _ => by rw [Complex.im_ofReal_mul])

/-- `(TᵀN_zT)_{kk'} = −Im ∑_a W_{ak} z_a W_{ak'}` for `W = XT`. -/
private theorem frameNoise_entry {n : ℕ} (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l)
    (T : Matrix (Fin n) (Fin n) ℝ) (z : Site l → ℂ) {W : Matrix (Site l) (Fin n) ℂ}
    (hW : W = frameX U d * T.map (fun t => (t : ℂ))) (k k' : Fin n) :
    (Tᵀ * frameN U d z * T) k k' = -(∑ a, W a k * z a * W a k').im := by
  have e : Tᵀ * frameN U d z * T = -((Wᵀ * diagonal z * W).map Complex.im) := by
    rw [frameN, Matrix.mul_neg, Matrix.neg_mul, frameNoise_mapIm, hW, transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.neg_apply, Matrix.map_apply, Matrix.mul_apply]
  exact congrArg (fun w : ℂ => -w.im)
    (Finset.sum_congr rfl fun a _ => by rw [mul_diagonal, transpose_apply])

/-- `Tr B⁻¹N_zB⁻¹N_z = ∑_{kk'} (Im ∑_a W_{ak} z_a W_{ak'})²`. -/
private theorem frameNoise_traceSq {n : ℕ} {d : RespData l} {κ₀ lam : ℝ}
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
  have hMe : ∀ k k', M k k' = -(∑ a, W a k * z a * W a k').im := fun k k' => by
    rw [hM]
    exact frameNoise_entry U d T z hW k k'
  rw [h1, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [hMe, hMe, show (∑ a, W a k' * z a * W a k) = ∑ a, W a k * z a * W a k' from
    Finset.sum_congr rfl fun a _ => by ring]
  ring

/-- `Tr B⁻¹N_z = −Im ∑_a z_a u_a` with `u_a = ∑_k W_{ak}²`. -/
private theorem frameNoise_trace {n : ℕ} {d : RespData l} {κ₀ lam : ℝ}
    {U : Matrix (Site l) (Fin n) ℝ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : (frameB κ₀ lam U d)⁻¹ = T * Tᵀ) {W : Matrix (Site l) (Fin n) ℂ}
    (hW : W = frameX U d * T.map (fun t => (t : ℂ))) (z : Site l → ℂ) :
    ((frameB κ₀ lam U d)⁻¹ * frameN U d z).trace = -(∑ a, z a * ∑ k, W a k ^ 2).im := by
  have h1 : ((frameB κ₀ lam U d)⁻¹ * frameN U d z).trace = (Tᵀ * frameN U d z * T).trace := by
    rw [hT, Matrix.mul_assoc, trace_mul_comm]
  have e : ∑ a, z a * ∑ k, W a k ^ 2 = ∑ k, ∑ a, W a k * z a * W a k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
  rw [h1, Matrix.trace, e, Complex.im_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [diag_apply, frameNoise_entry U d T z hW]

/-- `∑_{kk'} (Im w_kw_{k'})² = ((∑|w_k|²)² − Re (∑w_k²)²)/2`. -/
private theorem frameNoise_imSum {n : ℕ} (w : Fin n → ℂ) :
    ∑ k, ∑ k', (w k * w k').im ^ 2 =
      ((∑ k, ‖w k‖ ^ 2) ^ 2 - ((∑ k, w k ^ 2) ^ 2).re) / 2 := by
  have h : ∀ z : ℂ, z.im ^ 2 = (‖z‖ ^ 2 - (z ^ 2).re) / 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply, sq z, Complex.mul_re]
    ring
  have h1 : (∑ k, ‖w k‖ ^ 2) ^ 2 = ∑ k, ∑ k', ‖w k * w k'‖ ^ 2 := by
    rw [sq (∑ k, ‖w k‖ ^ 2), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by
      rw [norm_mul, mul_pow]
  have h2 : ((∑ k, w k ^ 2) ^ 2).re = ∑ k, ∑ k', ((w k * w k') ^ 2).re := by
    rw [sq (∑ k, w k ^ 2), Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k' _ => by rw [mul_pow]
  simp only [h1, h2, h, ← Finset.sum_div, Finset.sum_sub_distrib]

/-- The columns of `W = XT`, `TᵀBT = 1`, have norm at most `1`. -/
private theorem frameNoise_col {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {κ₀ lam : ℝ} (hκ : 0 < κ₀) {n : ℕ} (U : Matrix (Site l) (Fin n) ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hTB : Tᵀ * frameB κ₀ lam U d * T = 1)
    {W : Matrix (Site l) (Fin n) ℂ} (hW : W = frameX U d * T.map (fun t => (t : ℂ))) (k : Fin n) :
    ∑ y, ‖W y k‖ ^ 2 ≤ 1 := by
  have h := frameRate_quad (frameRate_gramW (lam := lam) hd hκ U hTB) (Pi.single k 1)
  have e1 : ∑ i, ‖(Pi.single k 1 : Fin n → ℂ) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [← hW, e1] at h
  simp only [mulVec_single_one, col_apply] at h
  have h0 : 0 ≤ regOf κ₀ lam d * ∑ i, ‖T.map (fun t => (t : ℂ)) i k‖ ^ 2 :=
    mul_nonneg (mul_pos hκ (Real.rpow_pos_of_pos (mul_pos hd.2.1 hd.2.2.1) _)).le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- `Tr B⁻¹(Im(Xᵀ𝒱X) − λκI) ≤ d₁‖𝒱‖ − λ(d₁ − Tr W*W)`. -/
private theorem frameNoise_trDrift {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {κ₀ lam : ℝ} (hκ : 0 < κ₀) {n : ℕ} (U : Matrix (Site l) (Fin n) ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hV : OpNormLe d.Vc t) :
    ((frameB κ₀ lam U d)⁻¹ * frameDr κ₀ lam U d).trace ≤
      n * t - lam * (n - ∑ x, framel κ₀ lam U d x) := by
  have hg := frame_gram (lam := lam) hd hκ U
  obtain ⟨T, hT, hTB⟩ := frameRate_factor hg.2.1
  obtain ⟨W, hW⟩ : ∃ W, W = frameX U d * T.map (fun t => (t : ℂ)) := ⟨_, rfl⟩
  have hcol := frameNoise_col hd hκ U hTB hW
  have e1 : ((frameB κ₀ lam U d)⁻¹ * frameDr κ₀ lam U d).trace =
      (Tᵀ * frameDr κ₀ lam U d * T).trace := by
    rw [hT, Matrix.mul_assoc, trace_mul_comm]
  have e2 : Tᵀ * frameDr κ₀ lam U d * T = (Wᵀ * d.Vc * W).map Complex.im -
      (lam * regOf κ₀ lam d) • (Tᵀ * T) := by
    have e0 : Tᵀ * ((frameX U d)ᵀ * d.Vc * frameX U d).map Complex.im * T =
        (Wᵀ * d.Vc * W).map Complex.im := by
      rw [frameNoise_mapIm, hW, transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [frameDr, Matrix.mul_sub, Matrix.sub_mul, e0, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
  have e3 : (Tᵀ * T).trace = (frameB κ₀ lam U d)⁻¹.trace := by rw [hT, trace_mul_comm]
  have hk : ∀ k, (Wᵀ * d.Vc * W).map Complex.im k k ≤ t := by
    intro k
    have e : (Wᵀ * d.Vc * W) k k = ∑ a, W a k * (d.Vc *ᵥ fun b => W b k) a := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [transpose_apply, Matrix.mul_apply, mulVec, dotProduct]
    have h2 : ‖(Wᵀ * d.Vc * W) k k‖ ≤ t := by
      have h3 : ‖(Wᵀ * d.Vc * W) k k‖ ≤ ∑ a, ‖W a k‖ * ‖(d.Vc *ᵥ fun b => W b k) a‖ := by
        rw [e]
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => norm_mul _ _)
      refine h3.trans (le_of_pow_le_pow_left₀ two_ne_zero ht
        ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_))
      have h4 : ∑ a, ‖(d.Vc *ᵥ fun b => W b k) a‖ ^ 2 ≤ t ^ 2 :=
        (hV _).trans (mul_le_of_le_one_right (sq_nonneg _) (hcol k))
      exact (mul_le_mul (hcol k) h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    rw [Matrix.map_apply]
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans h2)
  have h1 : ((Wᵀ * d.Vc * W).map Complex.im).trace ≤ n * t := by
    refine (Finset.sum_le_sum fun k _ => hk k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum := hg.2.2.1
  rw [e1, e2, trace_sub, trace_smul, e3, smul_eq_mul, hsum]
  linarith

/-- (34.2) [eq:restr] at the order `0` on the columns of `T`: `D₂ ≤ d₁²S⁴`. -/
private theorem frameNoise_dTwo {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {κ₀ lam : ℝ} (hκ : 0 < κ₀) {n : ℕ} (U : Matrix (Site l) (Fin n) ℝ)
    {C : ℕ → ℝ} (hR : RestrAt d (regOf κ₀ lam d) 0 C U) {S : ℝ} (hC : C 0 ≤ S) :
    frameD κ₀ lam U d ≤ (n : ℝ) ^ 2 * S ^ 4 := by
  have hc := frameRate_massPos hd
  obtain ⟨T, hT, hTB⟩ := frameRate_factor (frame_gram (lam := lam) hd hκ U).2.1
  obtain ⟨W, hW⟩ : ∃ W, W = frameX U d * T.map (fun t => (t : ℂ)) := ⟨_, rfl⟩
  have hrows := (frameRate_rows (U := U) (d := d) hT).2
  rw [← hW] at hrows
  have hcol : ∀ k, ∑ a, ‖W a k‖ ^ 4 / d.mass a ≤ S ^ 4 := by
    intro k
    have e1 : ∑ i, ‖(Pi.single k 1 : Fin n → ℂ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    have hX : frameX U d = Rmat d * d.G * toC U := by
      rw [frameX]
      exact congrArg _ (by ext x i; simp [toC])
    have hv : (Rmat d * d.G) *ᵥ (toC U *ᵥ (T.map (fun t => (t : ℂ)) *ᵥ Pi.single k 1)) =
        fun a => W a k := by
      rw [mulVec_mulVec, mulVec_mulVec, ← hX, ← hW, mulVec_single_one]
      rfl
    have hB : mapForm d (regOf κ₀ lam d) (toC U)
        (T.map (fun t => (t : ℂ)) *ᵥ Pi.single k 1) = 1 := by
      have hq := frameRate_quad (frameRate_gramW (lam := lam) hd hκ U hTB) (Pi.single k 1)
      rw [← hW, e1] at hq
      have hw : ∑ y, ‖(W *ᵥ Pi.single k 1) y‖ ^ 2 = l2sq (fun a => W a k) := by
        rw [mulVec_single_one]
        rfl
      rw [mapForm, ← Anderson2D.Unif.dynGenR_ward_data hd.1.1 d hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2,
        Rq, hv, ← hw]
      exact hq
    have h := (hR 0 false (T.map (fun t => (t : ℂ)) *ᵥ Pi.single k 1)).1 0 le_rfl
    have hout : srcOut d (chord 1 0) 0 false (toC U *ᵥ (T.map (fun t => (t : ℂ)) *ᵥ
        Pi.single k 1)) = fun a => W a k := by
      have hder : srcDer d (chord 1 0) 0 false = d.G := by
        simp [srcDer, derIter]
      rw [srcOut, hder, hv]
    rw [hB, hout, Real.sqrt_one, mul_one] at h
    have hw4 : wNorm 4 d.mass (fun a => W a k) ≤ S :=
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (h.trans hC)
    rw [← frameRate_four hc]
    exact pow_le_pow_left₀ (frameRate_wNorm0 hc _ _) hw4 4
  have hpt : ∀ a, framel κ₀ lam U d a ^ 2 / d.mass a ≤
      n * ∑ k, ‖W a k‖ ^ 4 / d.mass a := by
    intro a
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun k => ‖W a k‖ ^ 2)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have e : ∑ k, (‖W a k‖ ^ 2) ^ 2 = ∑ k, ‖W a k‖ ^ 4 :=
      Finset.sum_congr rfl fun k _ => by rw [← pow_mul]
    rw [e, ← (hrows a).1] at h
    rw [← Finset.sum_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (hc a).le
  calc frameD κ₀ lam U d ≤ ∑ a, n * ∑ k, ‖W a k‖ ^ 4 / d.mass a :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = n * ∑ k, ∑ a, ‖W a k‖ ^ 4 / d.mass a := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ n * ∑ _k : Fin n, S ^ 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hcol k) (Nat.cast_nonneg _)
    _ = (n : ℝ) ^ 2 * S ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### (34.8) -/

/-- The normalized noise before (34.8) [eq:L21]: its bare squared Hilbert–Schmidt rate is
`(D₂ − Re ∑ z_x²/c_x)/(2u) ≥ (D₂ − F)/(2u)`, the full noise costs `(q/(1−q))√(D₂/u)` in root mean
square, and `(x − y)₊² ≥ x²/2 − y²` keeps the loss `F`. -/
theorem frameQV_loss {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {κ₀ lam q : ℝ} (hκ : 0 < κ₀) (hq : 0 ≤ q ∧ q < 1)
    (hQ : OpNormLe (analyticQ d.G d.β) q) {d₁ : ℕ} (U : Matrix (Site l) (Fin d₁) ℝ) :
    2 * noiseRate q * (frameD κ₀ lam U d / d.m) - frameF κ₀ lam U d / (4 * d.m) ≤
      frameQV κ₀ lam U d := by
  have hm : 0 < d.m := hd.2.1
  have hc := frameRate_massPos hd
  obtain ⟨T, hT, -⟩ := frameRate_factor (frame_gram (lam := lam) hd hκ U).2.1
  obtain ⟨W, hW⟩ : ∃ W, W = frameX U d * T.map (fun t => (t : ℂ)) := ⟨_, rfl⟩
  have hrows := (frameRate_rows (U := U) (d := d) hT).2
  rw [← hW] at hrows
  obtain ⟨hdet, -, herr⟩ := frameNoise_resolvent hq hQ
  obtain ⟨f, hf⟩ : ∃ f : Fin d₁ → Fin d₁ → Site l → ℂ,
      f = fun k k' a => W a k * W a k' / ((√d.β * d.y a : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (1 - analyticQ d.G d.β)⁻¹ := ⟨_, rfl⟩
  have hξ : ∀ j k k', ∑ a, W a k * d.ξ j a * W a k' = (M *ᵥ f k k') j := by
    intro j k k'
    rw [hM, hf]
    refine Eq.trans ?_ (frameNoise_dirs hd hdet (fun a => W a k * W a k') j).2
    exact Finset.sum_congr rfl fun a _ => by ring
  have hQV : frameQV κ₀ lam U d = ∑ j, ∑ k, ∑ k', ((M *ᵥ f k k') j).im ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frameNoise_traceSq hT hW]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by rw [hξ]
  have hbare : (frameD κ₀ lam U d - frameF κ₀ lam U d) / (2 * d.m) ≤
      ∑ j, ∑ k, ∑ k', (f k k' j).im ^ 2 := by
    rw [frameD, frameF, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    have e : ∑ k, ∑ k', (f k k' j).im ^ 2 =
        (∑ k, ∑ k', (W j k * W j k').im ^ 2) / (d.m * d.mass j) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [hf, Complex.div_ofReal_im, div_pow, frameNoise_scaleSq hd]
    rw [e, frameNoise_imSum (fun k => W j k), ← (hrows j).1, ← (hrows j).2]
    have h1 : (frameu κ₀ lam U d j ^ 2).re ≤ ‖frameu κ₀ lam U d j‖ ^ 2 :=
      (Complex.re_le_norm _).trans_eq (norm_pow _ _)
    have e2 : (framel κ₀ lam U d j ^ 2 / d.mass j - ‖frameu κ₀ lam U d j‖ ^ 2 / d.mass j) /
        (2 * d.m) = (framel κ₀ lam U d j ^ 2 - ‖frameu κ₀ lam U d j‖ ^ 2) / 2 /
          (d.m * d.mass j) := by
      have := (hc j).ne'
      have := hm.ne'
      field_simp
    rw [e2]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hm (hc j)).le
  have hfsq : ∑ k, ∑ k', ∑ a, ‖f k k' a‖ ^ 2 = frameD κ₀ lam U d / d.m := by
    have e : ∀ k k', ∑ a, ‖f k k' a‖ ^ 2 =
        (∑ a, ‖W a k‖ ^ 2 * ‖W a k'‖ ^ 2 / d.mass a) / d.m := by
      intro k k'
      rw [hf]
      refine (frameNoise_normSq hd (fun a => W a k * W a k')).trans ?_
      exact congrArg (· / d.m) (Finset.sum_congr rfl fun a _ => by rw [norm_mul, mul_pow])
    simp only [e, ← Finset.sum_div]
    refine congrArg (· / d.m) ?_
    calc ∑ k, ∑ k', ∑ a, ‖W a k‖ ^ 2 * ‖W a k'‖ ^ 2 / d.mass a
        = ∑ k, ∑ a, ∑ k', ‖W a k‖ ^ 2 * ‖W a k'‖ ^ 2 / d.mass a :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ a, ∑ k, ∑ k', ‖W a k‖ ^ 2 * ‖W a k'‖ ^ 2 / d.mass a := Finset.sum_comm
      _ = frameD κ₀ lam U d := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [← Finset.sum_div]
          rw [← Finset.sum_mul_sum, ← (hrows a).1, ← sq]
  have hdiff : ∑ j, ∑ k, ∑ k', ‖(M *ᵥ f k k') j - f k k' j‖ ^ 2 ≤
      (q / (1 - q)) ^ 2 * (frameD κ₀ lam U d / d.m) := by
    have h1 : ∀ k k', ∑ j, ‖(M *ᵥ f k k') j - f k k' j‖ ^ 2 ≤
        (q / (1 - q)) ^ 2 * ∑ a, ‖f k k' a‖ ^ 2 := by
      intro k k'
      have e : ∀ j, (M *ᵥ f k k') j - f k k' j = ((M - 1) *ᵥ f k k') j := fun j => by
        rw [sub_mulVec, one_mulVec, Pi.sub_apply]
      rw [Finset.sum_congr rfl fun j _ => by rw [e j], hM]
      exact herr (f k k')
    calc ∑ j, ∑ k, ∑ k', ‖(M *ᵥ f k k') j - f k k' j‖ ^ 2
        = ∑ k, ∑ j, ∑ k', ‖(M *ᵥ f k k') j - f k k' j‖ ^ 2 := Finset.sum_comm
      _ = ∑ k, ∑ k', ∑ j, ‖(M *ᵥ f k k') j - f k k' j‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ ≤ ∑ k, ∑ k', (q / (1 - q)) ^ 2 * ∑ a, ‖f k k' a‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => h1 k k'
      _ = (q / (1 - q)) ^ 2 * (frameD κ₀ lam U d / d.m) := by
          simp only [← Finset.mul_sum]
          rw [hfsq]
  have hpt : (∑ j, ∑ k, ∑ k', (f k k' j).im ^ 2) / 2 -
      ∑ j, ∑ k, ∑ k', ‖(M *ᵥ f k k') j - f k k' j‖ ^ 2 ≤ frameQV κ₀ lam U d := by
    rw [hQV]
    simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
      Finset.sum_le_sum fun k' _ => ?_
    have h1 : ((M *ᵥ f k k') j - f k k' j).im ^ 2 ≤ ‖(M *ᵥ f k k') j - f k k' j‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq]
      exact le_add_of_nonneg_left (mul_self_nonneg _)
    rw [Complex.sub_im] at h1
    nlinarith [sq_nonneg (2 * ((M *ᵥ f k k') j).im - (f k k' j).im)]
  have e : 2 * noiseRate q * (frameD κ₀ lam U d / d.m) - frameF κ₀ lam U d / (4 * d.m) =
      (frameD κ₀ lam U d - frameF κ₀ lam U d) / (2 * d.m) / 2 -
        (q / (1 - q)) ^ 2 * (frameD κ₀ lam U d / d.m) := by
    unfold noiseRate
    have := hm.ne'
    ring
  rw [e]
  linarith

/-- The drift of (34.8) [eq:L21], multiplied by `d₁`: `𝔇 log det B ≤ C d₁/√u − λ(d₁ − Tr W*W)
− c₂D₂/u + F/(8u)`; the regularizer enters only by `𝔇κ = −λκ` and `0 ≤ κB^{−1} ≤ I`. The state has
the gap `q`, and the guard may have a larger one. -/
theorem frameLog_drift (q₁ J Ac KV K40 : ℝ) (hq₁ : 0 ≤ q₁ ∧ q₁ < 1) (hJ : 1 ≤ J) (hAc : 1 ≤ Ac) :
    ∃ Ce m₁ : ℝ, 1 ≤ Ce ∧ ∀ (l : ℕ) [NeZero l] (d₁ : ℕ) (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ s κ₀ lam q : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Fin d₁) ℝ),
      RealSym H0 → 0 < γ → m₁ ≤ 1 / γ → (Z, s) ∈ rootDomain' H0 E γ → 0 < κ₀ → 0 < lam →
      RespGuard (stateData' H0 E γ (Z, s)) q₁ J Ac KV K40 40 → 0 ≤ q → q < 1 →
      OpNormLe (analyticQ (stateData' H0 E γ (Z, s)).G (stateData' H0 E γ (Z, s)).β) q →
      genAt H0 E γ (frameLog κ₀ lam U) Z s ≤ Ce * d₁ * √γ -
        lam * (d₁ - ∑ x, framel κ₀ lam U (stateData' H0 E γ (Z, s)) x) -
        noiseRate q * (frameD κ₀ lam U (stateData' H0 E γ (Z, s)) * γ) +
        frameF κ₀ lam U (stateData' H0 E γ (Z, s)) * γ / 8 := by
  obtain ⟨Cs, hCs, m₀, hLD⟩ := resp_localDrift q₁ J Ac KV K40 hq₁ hJ hAc
  refine ⟨max 1 (Cs * √J), m₀, le_max_left _ _, ?_⟩
  intro l _ d₁ H0 E γ s κ₀ lam q Z U hH hγ hm hp hκ _ hguard hq0 hq1 hQ
  obtain ⟨hd, hdm⟩ := frameNoise_state hH hγ hp
  have hgen := (frame_gen l d₁ H0 E γ s κ₀ lam Z U hH hγ hp hκ).1
  obtain ⟨d, hde⟩ : ∃ d, d = stateData' H0 E γ (Z, s) := ⟨_, rfl⟩
  rw [← hde] at hd hdm hguard hQ hgen ⊢
  obtain ⟨-, t₁, t₂, ht₂, htt, hv, hVc⟩ := hLD l (respHam' H0 Z) E d hd.1.1 hd.1.2 hd.2.2.1
    (by rw [hdm]; exact hm) hd.2.2.2.1 hd.2.2.2.2 hguard
  have ht : t₂ ≤ Cs * √J * √γ := by
    have h1 : 0 ≤ t₁ := (norm_nonneg _).trans (hv 0)
    have e : J / d.m = J * γ := by rw [hdm, div_div_eq_mul_div, div_one]
    rw [e, Real.sqrt_mul (by linarith : 0 ≤ J), ← mul_assoc] at htt
    linarith
  have htr := frameNoise_trDrift (lam := lam) hd hκ U ht₂ hVc
  have hQV := frameQV_loss (lam := lam) hd hκ ⟨hq0, hq1⟩ hQ U
  have e1 : frameD κ₀ lam U d / d.m = frameD κ₀ lam U d * γ := by
    rw [hdm, div_div_eq_mul_div, div_one]
  have e2 : frameF κ₀ lam U d / (4 * d.m) = frameF κ₀ lam U d * γ / 4 := by
    rw [hdm]
    field_simp
  rw [e1, e2] at hQV
  have h1 : (d₁ : ℝ) * t₂ ≤ max 1 (Cs * √J) * d₁ * √γ := by
    refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d₁)).trans ?_
    have h2 : Cs * √J * √γ ≤ max 1 (Cs * √J) * √γ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d₁)).trans_eq ?_
    ring
  rw [hgen]
  linarith

/-- The bracket of (34.8) [eq:L21], multiplied by `d₁²`: `𝔮 log det B ≤ C d₁²/u`, for a frame with
(34.2) [eq:restr] at the order `0`. -/
theorem frameLog_bracket (q J Ac KV K40 S₀ : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hAc : 1 ≤ Ac)
    (hS : 1 ≤ S₀) : ∃ Ce : ℝ, 1 ≤ Ce ∧ ∀ (l : ℕ) [NeZero l] (d₁ : ℕ)
      (H0 : Matrix (Site l) (Site l) ℂ) (E γ s κ₀ lam : ℝ) (Z : Site l → ℝ)
      (U : Matrix (Site l) (Fin d₁) ℝ) (C : ℕ → ℝ),
      RealSym H0 → 0 < γ → (Z, s) ∈ rootDomain' H0 E γ → 0 < κ₀ → 0 < lam → C 0 ≤ S₀ →
      RespGuard (stateData' H0 E γ (Z, s)) q J Ac KV K40 40 →
      RestrAt (stateData' H0 E γ (Z, s)) (regOf κ₀ lam (stateData' H0 E γ (Z, s))) 0 C U →
      bracketAt H0 E γ (frameLog κ₀ lam U) Z s ≤ Ce * (d₁ : ℝ) ^ 2 * γ := by
  refine ⟨max 1 (S₀ ^ 4 / (1 - q) ^ 2), le_max_left _ _, ?_⟩
  intro l _ d₁ H0 E γ s κ₀ lam Z U C hH hγ hp hκ _ hC hguard hR
  obtain ⟨hd, hdm⟩ := frameNoise_state hH hγ hp
  have hgen := (frame_gen l d₁ H0 E γ s κ₀ lam Z U hH hγ hp hκ).2.1
  obtain ⟨d, hde⟩ : ∃ d, d = stateData' H0 E γ (Z, s) := ⟨_, rfl⟩
  rw [← hde] at hd hdm hguard hR hgen
  have hg := frame_gram (lam := lam) hd hκ U
  obtain ⟨T, hT, -⟩ := frameRate_factor hg.2.1
  obtain ⟨W, hW⟩ : ∃ W, W = frameX U d * T.map (fun t => (t : ℂ)) := ⟨_, rfl⟩
  have hrows := (frameRate_rows (U := U) (d := d) hT).2
  rw [← hW] at hrows
  obtain ⟨hdet, hM, -⟩ := frameNoise_resolvent hq hguard.1
  obtain ⟨g, hg'⟩ : ∃ g : Site l → ℂ,
      g = fun a => frameu κ₀ lam U d a / ((√d.β * d.y a : ℝ) : ℂ) := ⟨_, rfl⟩
  have htr : ∀ j, ((frameB κ₀ lam U d)⁻¹ * frameN U d (d.ξ j)).trace =
      -(((1 - analyticQ d.G d.β)⁻¹ *ᵥ g) j).im := by
    intro j
    rw [frameNoise_trace hT hW, hg',
      ← (frameNoise_dirs hd hdet (fun a => frameu κ₀ lam U d a) j).2]
    exact congrArg (fun w : ℂ => -w.im)
      (Finset.sum_congr rfl fun a _ => by rw [(hrows a).2])
  have hsum : ∑ j, ((frameB κ₀ lam U d)⁻¹ * frameN U d (d.ξ j)).trace ^ 2 ≤
      (1 / (1 - q)) ^ 2 * (frameF κ₀ lam U d * γ) := by
    have h1 : ∑ j, ((frameB κ₀ lam U d)⁻¹ * frameN U d (d.ξ j)).trace ^ 2 ≤
        ∑ j, ‖((1 - analyticQ d.G d.β)⁻¹ *ᵥ g) j‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [htr, neg_sq, Complex.sq_norm, Complex.normSq_apply, sq]
      exact le_add_of_nonneg_left (mul_self_nonneg _)
    have h2 : ∑ a, ‖g a‖ ^ 2 = frameF κ₀ lam U d * γ := by
      rw [hg']
      refine (frameNoise_normSq hd _).trans ?_
      rw [hdm, div_div_eq_mul_div, div_one, frameF]
    exact h1.trans ((hM g).trans_eq (by rw [h2]))
  have hF : frameF κ₀ lam U d ≤ (d₁ : ℝ) ^ 2 * S₀ ^ 4 :=
    hg.2.2.2.trans (frameNoise_dTwo hd hκ U hR hC)
  rw [hgen]
  refine hsum.trans ?_
  have h3 : (1 / (1 - q)) ^ 2 * (frameF κ₀ lam U d * γ) ≤
      (1 / (1 - q)) ^ 2 * ((d₁ : ℝ) ^ 2 * S₀ ^ 4 * γ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF hγ.le) (sq_nonneg _)
  refine h3.trans ?_
  have e : (1 / (1 - q)) ^ 2 * ((d₁ : ℝ) ^ 2 * S₀ ^ 4 * γ) =
      S₀ ^ 4 / (1 - q) ^ 2 * ((d₁ : ℝ) ^ 2 * γ) := by
    rw [div_pow, one_pow]
    ring
  rw [e, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (sq_nonneg _) hγ.le)

end AndersonEdge
