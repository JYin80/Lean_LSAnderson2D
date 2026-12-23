module

public import Anderson2D.Unif.Uniform
public import Anderson2D.Unif.LegRecovery
public import Anderson2D.Unif.LegTrack
public import Anderson2D.Unif.LegTrackStop
public import Anderson2D.Flow.Sources
public import Anderson2D.Flow.SitePairsPaper
public import Anderson2D.Unif.RestartSources
public import Anderson2D.Unif.RestartSitePairs
public import Anderson2D.Unif.RestartEntry
public import Anderson2D.Unif.OutgoingComp

/-!
# The uniform estimates of the returns

§18.2 [re:uniform]: the uniform estimates at the incoming trace of every return reached before
the joint stop of the legs.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

/-! ### The charge of an accepted patch

§10.2.1 Conclusions and §10.2.2 [sc-B20-2]: a patch of rank `≤ r` that passes the inverse test at
one site has charge `κ = 2r` with regularizer `e^{−bT}`, once `e^{−bT}(K + K²t)²(∑_S y + e^{−bT})`
is at most one. -/

section Charge

variable {l : ℕ} [NeZero l]

private theorem ue_l2sq_nonneg (v : Site l → ℂ) : 0 ≤ l2sq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem ue_dot_self (v : Site l → ℂ) : star v ⬝ᵥ v = ((l2sq v : ℝ) : ℂ) := by
  simp only [dotProduct, l2sq, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private theorem ue_cs (u w : Site l → ℂ) :
    ‖star u ⬝ᵥ w‖ ≤ Real.sqrt (l2sq u) * Real.sqrt (l2sq w) := by
  calc ‖star u ⬝ᵥ w‖ = ‖∑ a, star (u a) * w a‖ := rfl
    _ ≤ ∑ a, ‖star (u a) * w a‖ := norm_sum_le _ _
    _ = ∑ a, ‖u a‖ * ‖w a‖ := by simp only [norm_mul, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem ue_op_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : OpNormLe M t)
    (ht : 0 ≤ t) (v : Site l → ℂ) : Real.sqrt (l2sq (M *ᵥ v)) ≤ t * Real.sqrt (l2sq v) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (h v)

private theorem ue_op_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (h : OpNormLe M t)
    (ht : 0 ≤ t) (htt : t ≤ t') : OpNormLe M t' := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem ue_imPart_form (M : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    star v ⬝ᵥ (Warm.imPart M *ᵥ v) = (((star v ⬝ᵥ (M *ᵥ v)).im : ℝ) : ℂ) := by
  have hH : star v ⬝ᵥ (Mᴴ *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ v)) := by
    rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  rw [Warm.imPart, smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub, hH,
    Complex.star_def, Complex.sub_conj, smul_eq_mul]
  push_cast
  field_simp

private theorem ue_dot_mul (M : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    ((l2sq (M *ᵥ v) : ℝ) : ℂ) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
  rw [← ue_dot_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- A Hermitian matrix has a Hermitian inverse on its range (spectral theorem). -/
private theorem ue_pinv {B : Matrix (Site l) (Site l) ℂ} (hB : B.IsHermitian) :
    ∃ C : Matrix (Site l) (Site l) ℂ, Cᴴ = C ∧ B * C = C * B ∧ B * C * B = B := by
  set U : Matrix (Site l) (Site l) ℂ := (hB.eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  set f : Site l → ℂ := RCLike.ofReal ∘ hB.eigenvalues with hf
  have hspec : B = U * diagonal f * star U := by
    conv_lhs => rw [hB.spectral_theorem]
    rfl
  have hconj : ∀ X Y : Matrix (Site l) (Site l) ℂ,
      U * X * star U * (U * Y * star U) = U * (X * Y) * star U := by
    intro X Y
    calc U * X * star U * (U * Y * star U) = U * X * (star U * U) * Y * star U := by
          simp only [mul_assoc]
      _ = _ := by rw [hUU, mul_one]; simp only [mul_assoc]
  refine ⟨U * diagonal (fun i => (f i)⁻¹) * star U, ?_, ?_, ?_⟩
  · simp only [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
      diagonal_conjTranspose, mul_assoc]
    congr 3
    funext i
    simp [hf]
  · rw [hspec, hconj, hconj, diagonal_mul_diagonal, diagonal_mul_diagonal]
    rw [show (fun i => f i * (f i)⁻¹) = fun i => (f i)⁻¹ * f i from
      funext fun i => mul_comm _ _]
  · rw [hspec, hconj, hconj, diagonal_mul_diagonal, diagonal_mul_diagonal]
    have e : (fun i => f i * (f i)⁻¹ * f i) = f := funext fun i => by
      by_cases h : f i = 0
      · rw [h, zero_mul, zero_mul]
      · rw [mul_inv_cancel₀ h, one_mul]
    rw [e]

/-- A Hermitian matrix with nonnegative form has a Hermitian square root (spectral theorem). -/
private theorem ue_sqrt {M : Matrix (Site l) (Site l) ℂ} (hM : M.IsHermitian)
    (hpos : ∀ v : Site l → ℂ, 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re) :
    ∃ B : Matrix (Site l) (Site l) ℂ, Bᴴ = B ∧ B * B = M := by
  set U : Matrix (Site l) (Site l) ℂ := (hM.eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U := by
    conv_lhs => rw [hM.spectral_theorem]
    rfl
  have hev : ∀ i, 0 ≤ hM.eigenvalues i := fun i => by
    rw [hM.eigenvalues_eq]
    exact hpos _
  refine ⟨U * diagonal (fun i => ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ)) * star U, ?_, ?_⟩
  · simp only [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
      diagonal_conjTranspose, mul_assoc]
    congr 3
    funext i
    simp
  · refine Eq.trans ?_ hspec.symm
    calc U * diagonal (fun i => ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ)) * star U *
          (U * diagonal (fun i => ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ)) * star U) =
          U * diagonal (fun i => ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ)) * (star U * U) *
            diagonal (fun i => ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ)) * star U := by
          simp only [mul_assoc]
      _ = _ := by
          rw [hUU, mul_one, mul_assoc U, diagonal_mul_diagonal]
          congr 3
          funext i
          simp only [Function.comp_apply]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev i)]
          rfl

/-- `XX* = 0` forces `X = 0`. -/
private theorem ue_eq_zero_of_mul_conj {X : Matrix (Site l) (Site l) ℂ} (h : X * Xᴴ = 0) :
    X = 0 := by
  ext i j
  have h1 := congrFun (congrFun h i) i
  rw [Matrix.mul_apply, Matrix.zero_apply] at h1
  have h2 : ∑ k, ‖X i k‖ ^ 2 = 0 := by
    have e : ∑ k, X i k * Xᴴ k i = ((∑ k, ‖X i k‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    rw [e] at h1
    exact_mod_cast h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖X i k‖)).1 h2 j
    (Finset.mem_univ j)
  simpa using h3

/-- §10.2.2: at a positive root, `1 + GΔ` is invertible for a real symmetric `Δ`, since the
imaginary part of `G⁻¹ + Δ` is `−β diag(y) < 0`. -/
theorem uniform_det_unit {H Δ : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (hH : RealSym H) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (hΔ : RealSym Δ) :
    IsUnit (1 + d.G * Δ).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set P := fieldPencil H E d.β d.ν with hP
  have hPG : P * d.G = 1 := by rw [hG]; exact mul_nonsing_inv _ hν.1
  -- `(P + Δ)v = P(1 + GΔ)v = 0`
  have hPD : (P + Δ) *ᵥ v = 0 := by
    have e : P + Δ = P * (1 + d.G * Δ) := by
      rw [mul_add, mul_one, ← mul_assoc, hPG, one_mul]
    rw [e, ← mulVec_mulVec, hv, mulVec_zero]
  -- the imaginary part of the form of `P + Δ` is `−β ∑ y |v|²`
  have hform : (star v ⬝ᵥ ((P + Δ) *ᵥ v)).im = -(d.β * ∑ a, d.y a * ‖v a‖ ^ 2) := by
    have hHr : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := by
      have h0 : Warm.imPart H = 0 := by rw [Warm.imPart, hH.1.eq, sub_self, smul_zero]
      have h := ue_imPart_form H v
      rw [h0, zero_mulVec, dotProduct_zero] at h
      exact_mod_cast h.symm
    have hΔr : (star v ⬝ᵥ (Δ *ᵥ v)).im = 0 := by
      have h0 : Warm.imPart Δ = 0 := by rw [Warm.imPart, hΔ.1.eq, sub_self, smul_zero]
      have h := ue_imPart_form Δ v
      rw [h0, zero_mulVec, dotProduct_zero] at h
      exact_mod_cast h.symm
    have hE : star v ⬝ᵥ (((E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ v) =
        (E : ℂ) * ((l2sq v : ℝ) : ℂ) := by
      rw [smul_mulVec, one_mulVec, dotProduct_smul, ue_dot_self, smul_eq_mul]
    have hD : star v ⬝ᵥ (((d.β : ℂ) • diagonal d.ν) *ᵥ v) =
        (d.β : ℂ) * ∑ a, d.ν a * ((‖v a‖ ^ 2 : ℝ) : ℂ) := by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [dotProduct, Pi.star_apply, mulVec_diagonal]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show star (v a) * (d.ν a * v a) = d.ν a * (star (v a) * v a) by ring,
        Complex.star_def, Complex.conj_mul']
      push_cast
      ring
    rw [hP, fieldPencil, add_mulVec, sub_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub,
      dotProduct_sub, hE, hD, Complex.add_im, Complex.sub_im, Complex.sub_im, hHr, hΔr]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add,
      mul_zero, sub_zero, zero_sub, Complex.im_sum, Complex.re_sum, RespData.y]
  rw [hPD, dotProduct_zero, Complex.zero_im] at hform
  have hsum : ∑ a, d.y a * ‖v a‖ ^ 2 = 0 := by
    have : d.β * ∑ a, d.y a * ‖v a‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hβ.ne'
    · exact h
  apply hv0
  funext a
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
    mul_nonneg (hν.2.2 b).le (sq_nonneg ‖v b‖))).1 hsum a (Finset.mem_univ a)
  rcases mul_eq_zero.1 h with h' | h'
  · exact absurd h' (hν.2.2 a).ne'
  · simpa using h'

/-- `Im S_G` is Hermitian. -/
private theorem ue_imPart_herm (M : Matrix (Site l) (Site l) ℂ) :
    (Warm.imPart M)ᴴ = Warm.imPart M := by
  have hs : star ((2 * Complex.I)⁻¹) = -(2 * Complex.I)⁻¹ := by
    rw [star_inv₀, star_mul', Complex.star_def, Complex.conj_I, map_ofNat, mul_neg, inv_neg]
  rw [Warm.imPart, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, hs,
    neg_smul, ← smul_neg, neg_sub]

/-- `Im(u*Pu) = −β ∑ y_a|u_a|²` for the pencil `P` of a real symmetric `H`. -/
private theorem ue_pencil_im {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (hH : RealSym H) (u : Site l → ℂ) :
    (star u ⬝ᵥ (fieldPencil H E d.β d.ν *ᵥ u)).im = -(d.β * ∑ a, d.y a * ‖u a‖ ^ 2) := by
  have hHr : (star u ⬝ᵥ (H *ᵥ u)).im = 0 := by
    have h0 : Warm.imPart H = 0 := by rw [Warm.imPart, hH.1.eq, sub_self, smul_zero]
    have h := ue_imPart_form H u
    rw [h0, zero_mulVec, dotProduct_zero] at h
    exact_mod_cast h.symm
  have hE : star u ⬝ᵥ (((E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ u) =
      (E : ℂ) * ((l2sq u : ℝ) : ℂ) := by
    rw [smul_mulVec, one_mulVec, dotProduct_smul, ue_dot_self, smul_eq_mul]
  have hD : star u ⬝ᵥ (((d.β : ℂ) • diagonal d.ν) *ᵥ u) =
      (d.β : ℂ) * ∑ a, d.ν a * ((‖u a‖ ^ 2 : ℝ) : ℂ) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Pi.star_apply, mulVec_diagonal]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show star (u a) * (d.ν a * u a) = d.ν a * (star (u a) * u a) by ring,
      Complex.star_def, Complex.conj_mul']
    push_cast
    ring
  rw [fieldPencil, sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, hE, hD,
    Complex.sub_im, Complex.sub_im, hHr]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add,
    mul_zero, sub_zero, zero_sub, Complex.im_sum, RespData.y]

/-- At a positive root the form of `Im G` is nonnegative (Ward identity). -/
private theorem ue_imG_nonneg {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (hH : RealSym H) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (w : Site l → ℂ) :
    0 ≤ (star w ⬝ᵥ (d.G *ᵥ w)).im := by
  set P := fieldPencil H E d.β d.ν with hP
  have hPG : P * d.G = 1 := by rw [hG]; exact mul_nonsing_inv _ hν.1
  set u := d.G *ᵥ w with hu
  have hw : w = P *ᵥ u := by rw [hu, mulVec_mulVec, hPG, one_mulVec]
  have e : star w ⬝ᵥ (d.G *ᵥ w) = star (star u ⬝ᵥ (P *ᵥ u)) := by
    rw [← hu, hw, star_dotProduct]
  rw [e, Complex.star_def, Complex.conj_im, ue_pencil_im d hH u, neg_neg]
  exact mul_nonneg hβ.le (Finset.sum_nonneg fun a _ =>
    mul_nonneg (hν.2.2 a).le (sq_nonneg _))

/-- (10.13) with the regularizer: the charge of a patch (§10.2.1 Conclusions, §10.2.2
[sc-B20-2]). A real symmetric patch `Δ = P_SΔP_S` with `|S| + ‖Δ‖ ≤ K`, `rank Δ ≤ r`, passing the
inverse test `‖P_{x∪S}G^bP_{x∪S}‖ ≤ t` at a positive root, has charge `2r` with regularizer
`e^{−bT}` once `e^{−bT}(K + K²t)²(∑_{z∈S} y_z + e^{−bT}) ≤ 1`. -/
theorem uniform_charge {H Δ : Matrix (Site l) (Site l) ℂ} {E b T K t : ℝ} {S : Finset (Site l)}
    {r : ℕ} (d : RespData l) (x : Site l) (hH : RealSym H) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hΔ : IsPatch Δ S K) (hr : Δ.rank ≤ r) (ht : 0 ≤ t)
    (htest : OpNormLe (projOn (insert x S) * gB d Δ * projOn (insert x S)) t)
    (hc : Real.exp (-(b * T)) * (K + K ^ 2 * t) ^ 2 * ((∑ z ∈ S, d.y z) + Real.exp (-(b * T))) ≤
      1) :
    ChargeLe d Δ (Real.exp (-(b * T))) (2 * r) := by
  set reg := Real.exp (-(b * T)) with hreg
  have hreg0 : 0 < reg := Real.exp_pos _
  obtain ⟨-, hRS, t₀, ht₀, hop₀, hK⟩ := id hΔ
  have hK0 : 0 ≤ K := by
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    linarith
  have hopK : OpNormLe Δ K := ue_op_mono hop₀ ht₀ (by
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    linarith)
  have hinv := uniform_det_unit d hH hβ hν hG hRS
  obtain ⟨hSop, -, hward⟩ := scatter_bounds d x hH hβ hν hG hΔ hopK hK0 ht hinv htest
  -- the orthogonal projection onto `ran Δ`
  obtain ⟨C, hCH, hΔC, hΔCΔ⟩ := ue_pinv hRS.1
  obtain ⟨Pv, hPvdef⟩ : ∃ Pv, Pv = Δ * C := ⟨_, rfl⟩
  have hPvH : Pvᴴ = Pv := by rw [hPvdef, conjTranspose_mul, hCH, hRS.1.eq, hΔC]
  have hPv2 : Pv * Pv = Pv := by
    calc Pv * Pv = Δ * C * Δ * C := by rw [hPvdef]; simp only [mul_assoc]
      _ = Pv := by rw [hΔCΔ, hPvdef]
  have hPvΔ : Pv * Δ = Δ := by rw [hPvdef, hΔCΔ]
  have hPvr : Pv.rank = Δ.rank := le_antisymm (hPvdef ▸ rank_mul_le_left Δ C) (by
    calc Δ.rank = (Pv * Δ).rank := by rw [hPvΔ]
      _ ≤ Pv.rank := rank_mul_le_left _ _)
  have hPvv : ∀ v, l2sq (Pv *ᵥ v) ≤ l2sq v := fun v => by
    have e := ue_dot_mul Pv v
    rw [hPvH, hPv2] at e
    have h1 : l2sq (Pv *ᵥ v) ≤ Real.sqrt (l2sq v) * Real.sqrt (l2sq (Pv *ᵥ v)) := by
      have e' : l2sq (Pv *ᵥ v) = ‖star v ⬝ᵥ (Pv *ᵥ v)‖ := by
        rw [← e, Complex.norm_real, Real.norm_of_nonneg (ue_l2sq_nonneg _)]
      calc l2sq (Pv *ᵥ v) = ‖star v ⬝ᵥ (Pv *ᵥ v)‖ := e'
        _ ≤ _ := ue_cs v (Pv *ᵥ v)
    have h2 := Real.sq_sqrt (ue_l2sq_nonneg (Pv *ᵥ v))
    have h3 := Real.sq_sqrt (ue_l2sq_nonneg v)
    have h4 : Real.sqrt (l2sq (Pv *ᵥ v)) ≤ Real.sqrt (l2sq v) := by
      nlinarith [Real.sqrt_nonneg (l2sq (Pv *ᵥ v)), Real.sqrt_nonneg (l2sq v)]
    nlinarith [Real.sqrt_nonneg (l2sq (Pv *ᵥ v)), Real.sqrt_nonneg (l2sq v)]
  -- the square root of `P(Im G + e^{−bT})P`
  set A := Warm.imPart d.G with hA
  have hAH : Aᴴ = A := ue_imPart_herm d.G
  have hAform : ∀ w, star w ⬝ᵥ ((A + (reg : ℂ) • 1) *ᵥ w) =
      (((star w ⬝ᵥ (d.G *ᵥ w)).im + reg * l2sq w : ℝ) : ℂ) := fun w => by
    rw [add_mulVec, dotProduct_add, ue_imPart_form, smul_mulVec, one_mulVec, dotProduct_smul,
      ue_dot_self, smul_eq_mul]
    push_cast
    ring
  set M := Pv * (A + (reg : ℂ) • 1) * Pv with hMdef
  have hMform : ∀ v, star v ⬝ᵥ (M *ᵥ v) =
      (((star (Pv *ᵥ v) ⬝ᵥ (d.G *ᵥ (Pv *ᵥ v))).im + reg * l2sq (Pv *ᵥ v) : ℝ) : ℂ) := fun v => by
    rw [← hAform, hMdef, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      show star v ᵥ* Pv = star (Pv *ᵥ v) by rw [star_mulVec, hPvH]]
  have hMH : M.IsHermitian := by
    change Mᴴ = M
    rw [hMdef, conjTranspose_mul, conjTranspose_mul, hPvH, conjTranspose_add, hAH,
      conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal, mul_assoc]
  have hMpos : ∀ v : Site l → ℂ, 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re := fun v => by
    rw [hMform, Complex.ofReal_re]
    exact add_nonneg (ue_imG_nonneg d hH hβ hν hG _)
      (mul_nonneg hreg0.le (ue_l2sq_nonneg _))
  obtain ⟨B, hBH, hBB⟩ := ue_sqrt hMH hMpos
  have hPB : Pv * B = B := by
    have hX : (1 - Pv) * B * ((1 - Pv) * B)ᴴ = 0 := by
      have h1P : (1 - Pv)ᴴ = 1 - Pv := by rw [conjTranspose_sub, conjTranspose_one, hPvH]
      have hz : (1 - Pv) * Pv = 0 := by rw [sub_mul, one_mul, hPv2, sub_self]
      calc (1 - Pv) * B * ((1 - Pv) * B)ᴴ = (1 - Pv) * (B * B) * (1 - Pv) := by
            rw [conjTranspose_mul, hBH, h1P]; simp only [mul_assoc]
        _ = (1 - Pv) * Pv * (A + (reg : ℂ) • 1) * (Pv * (1 - Pv)) := by
            rw [hBB, hMdef]; simp only [mul_assoc]
        _ = 0 := by rw [hz, zero_mul, zero_mul]
    have h0 := ue_eq_zero_of_mul_conj hX
    rw [sub_mul, one_mul, sub_eq_zero] at h0
    exact h0.symm
  -- `‖B_e S_b B_e‖ ≤ 2`
  have h2 : OpNormLe (B * sB d Δ * B) 2 := by
    set Sb := sB d Δ with hSb
    have hApos : ∀ v : Site l → ℂ, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re := fun v => by
      rw [hA, ue_imPart_form, Complex.ofReal_re]
      exact ue_imG_nonneg d hH hβ hν hG v
    obtain ⟨Bm, hBmH, hBm2⟩ := ue_sqrt (show A.IsHermitian from hAH) hApos
    obtain ⟨-, hImS, -, -⟩ := scatter_identities (Pv := 1) (Bm := Bm) (reg := 0) d hH hβ hν hG
      hRS hinv le_rfl ⟨conjTranspose_one, one_mul 1, one_mul Δ⟩
      ⟨hBmH, by rw [hBm2, one_mul, mul_one], one_mul Bm⟩
    have hPS : Pv * Sb = Sb := by rw [hSb, sB, ← mul_assoc, hPvΔ]
    have hSP : Sbᴴ * Pv = Sbᴴ := by
      have h := congrArg conjTranspose hPS
      rwa [conjTranspose_mul, hPvH] at h
    have e1 : (B * Sb * B)ᴴ = B * Sbᴴ * B := by
      rw [conjTranspose_mul, conjTranspose_mul, hBH, mul_assoc]
    have hIm : Warm.imPart (B * Sb * B) = B * Warm.imPart Sb * B := by
      rw [Warm.imPart, Warm.imPart, e1, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      noncomm_ring
    have hNN : (B * Sb * B)ᴴ * (B * Sb * B) =
        -Warm.imPart (B * Sb * B) + (reg : ℂ) • ((Sb * B)ᴴ * (Sb * B)) := by
      rw [hIm, hImS, e1, conjTranspose_mul, hBH]
      calc B * Sbᴴ * B * (B * Sb * B) = B * Sbᴴ * (B * B) * Sb * B := by simp only [mul_assoc]
        _ = B * (Sbᴴ * Pv) * (A + (reg : ℂ) • 1) * (Pv * Sb) * B := by
            rw [hBB, hMdef]
            simp only [mul_assoc]
        _ = B * Sbᴴ * (A + (reg : ℂ) • 1) * Sb * B := by rw [hSP, hPS]
        _ = _ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg, mul_assoc, hA, ← hSb]
    intro v
    change l2sq ((B * Sb * B) *ᵥ v) ≤ 2 ^ 2 * l2sq v
    have hNv : l2sq ((B * Sb * B) *ᵥ v) =
        -(star v ⬝ᵥ ((B * Sb * B) *ᵥ v)).im + reg * l2sq ((Sb * B) *ᵥ v) := by
      have e := ue_dot_mul (B * Sb * B) v
      rw [hNN, add_mulVec, dotProduct_add, neg_mulVec, dotProduct_neg, ue_imPart_form, smul_mulVec,
        dotProduct_smul, ← ue_dot_mul, smul_eq_mul] at e
      exact_mod_cast e
    have hSBv : l2sq ((Sb * B) *ᵥ v) ≤ (K + K ^ 2 * t) ^ 2 * l2sq (B *ᵥ v) := by
      rw [← mulVec_mulVec]
      exact hSop (B *ᵥ v)
    have hY0 : 0 ≤ ∑ z ∈ S, d.y z := Finset.sum_nonneg fun z _ => (hν.2.2 z).le
    have hBv : l2sq (B *ᵥ v) ≤ ((∑ z ∈ S, d.y z) + reg) * l2sq v := by
      have e := ue_dot_mul B v
      rw [hBH, hBB, hMform] at e
      have e' : l2sq (B *ᵥ v) = (star (Pv *ᵥ v) ⬝ᵥ (d.G *ᵥ (Pv *ᵥ v))).im +
          reg * l2sq (Pv *ᵥ v) := by exact_mod_cast e
      have hw := hward (C *ᵥ v)
      rw [mulVec_mulVec, ← hPvdef] at hw
      have hP := hPvv v
      rw [e']
      nlinarith [ue_l2sq_nonneg (Pv *ᵥ v)]
    have hcs := ue_cs v ((B * Sb * B) *ᵥ v)
    have him : -(star v ⬝ᵥ ((B * Sb * B) *ᵥ v)).im ≤ ‖star v ⬝ᵥ ((B * Sb * B) *ᵥ v)‖ :=
      (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    have hcv : reg * l2sq ((Sb * B) *ᵥ v) ≤ l2sq v := by
      calc reg * l2sq ((Sb * B) *ᵥ v) ≤ reg * ((K + K ^ 2 * t) ^ 2 *
            (((∑ z ∈ S, d.y z) + reg) * l2sq v)) :=
            mul_le_mul_of_nonneg_left (hSBv.trans (mul_le_mul_of_nonneg_left hBv (sq_nonneg _)))
              hreg0.le
        _ = (reg * (K + K ^ 2 * t) ^ 2 * ((∑ z ∈ S, d.y z) + reg)) * l2sq v := by ring
        _ ≤ 1 * l2sq v := mul_le_mul_of_nonneg_right hc (ue_l2sq_nonneg v)
        _ = l2sq v := one_mul _
    set X := Real.sqrt (l2sq ((B * Sb * B) *ᵥ v)) with hX
    set Y := Real.sqrt (l2sq v) with hY
    have hX2 : X ^ 2 = l2sq ((B * Sb * B) *ᵥ v) := Real.sq_sqrt (ue_l2sq_nonneg _)
    have hY2 : Y ^ 2 = l2sq v := Real.sq_sqrt (ue_l2sq_nonneg _)
    have hX0 : 0 ≤ X := Real.sqrt_nonneg _
    have hY0' : 0 ≤ Y := Real.sqrt_nonneg _
    have hq : X ^ 2 ≤ Y * X + Y ^ 2 := by rw [hX2, hY2, hNv]; linarith
    have hXY : X ≤ 2 * Y := by nlinarith
    rw [← hX2, ← hY2]
    nlinarith
  exact charge_of_rank d hH hν hG hRS hr hinv ⟨hPvH, hPv2, hPvΔ, hPvr⟩ ⟨hBH, hBB, hPB⟩ h2

end Charge

/-! ### The patches of the cells

§18.1, §10.2.1: the accepted components of a return, pairwise at distance `> e^{10T}`, give one
patch per cell of a grid of diameter `≤ e^T`, equal to the restored sum near the cell. -/

section Patches

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- Real symmetric matrices are closed under addition. -/
private theorem ue_realSym_add {M N : Matrix (Site l) (Site l) ℂ} (hM : RealSym M)
    (hN : RealSym N) : RealSym (M + N) :=
  ⟨hM.1.add hN.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hM.2, hN.2, add_zero]⟩

omit [NeZero l] in
private theorem ue_realSym_zero : RealSym (0 : Matrix (Site l) (Site l) ℂ) :=
  ⟨Matrix.isHermitian_zero, fun _ _ => by simp⟩

omit [NeZero l] in
private theorem ue_realSym_sum {s : Finset ℕ} {M : ℕ → Matrix (Site l) (Site l) ℂ}
    (h : ∀ c ∈ s, RealSym (M c)) : RealSym (∑ c ∈ s, M c) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ue_realSym_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ue_realSym_add (h a (Finset.mem_insert_self a s))
      (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

/-- The zero matrix has range and row sums `≤ K` for `K ≥ 0`. -/
private theorem ue_hopRange_zero {K : ℝ} (hK : 0 ≤ K) :
    HopRange (0 : Matrix (Site l) (Site l) ℂ) K :=
  ⟨fun _ _ _ => rfl, fun x => by simpa using hK⟩

/-- Range and row sums are monotone in the bound. -/
theorem uniform_hopRange_mono {M : Matrix (Site l) (Site l) ℂ} {K K' : ℝ} (h : HopRange M K)
    (hK : K ≤ K') : HopRange M K' :=
  ⟨fun x z hz => h.1 x z (lt_of_le_of_lt hK hz), fun x => (h.2 x).trans hK⟩

/-- A real diagonal shift keeps range and off-diagonal row sums, for `K ≥ 0`. -/
theorem uniform_hopRange_diag {H0 : Matrix (Site l) (Site l) ℂ} {K : ℝ} (h : HopRange H0 K)
    (hK : 0 ≤ K) (Z : Site l → ℝ) : HopRange (respHam' H0 Z) K := by
  refine ⟨fun x z hz => ?_, fun x => ?_⟩
  · have hxz : x ≠ z := by
      rintro rfl
      simp [torusDist, cyclicDist] at hz
      linarith
    rw [respHam', Matrix.add_apply, h.1 x z hz, diagonal_apply_ne _ hxz, add_zero]
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun z hz => ?_) (h.2 x)
    have hxz : x ≠ z := fun e => (Finset.mem_erase.1 hz).1 e.symm
    rw [respHam', Matrix.add_apply, diagonal_apply_ne _ hxz, add_zero]

/-- Two sites of one arc of length `len` are at cyclic distance `< len`. -/
private theorem ue_cyc_lt (a s t : ZMod l) (len : ℕ) (hs : (s - a).val < len)
    (ht : (t - a).val < len) : cyclicDist s t < len := by
  unfold cyclicDist
  rcases le_total (t - a).val (s - a).val with h | h
  · have e : s - t = (s - a) - (t - a) := by ring
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    rw [e, ZMod.val_sub h]
    omega
  · have e : t - s = (t - a) - (s - a) := by ring
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    rw [e, ZMod.val_sub h]
    omega

/-- The cells of a grid comparable at `ℓ` have diameter `< κ₊ℓ`. -/
theorem uniform_cell_diam (cg : Spatial.CellGrid l) {κm κp ℓ : ℝ}
    (hc : cg.Comparable κm κp ℓ) (I : Fin cg.k₁ × Fin cg.k₂) :
    ∀ u ∈ cellSet cg I, ∀ v ∈ cellSet cg I, (torusDist u v : ℝ) ≤ κp * ℓ := by
  intro u hu v hv
  simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and, Spatial.CellGrid.cell,
    Prod.ext_iff] at hu hv
  obtain ⟨a₁, len₁, -, -, h₁, -, hl₁⟩ := hc.1 I.1
  obtain ⟨a₂, len₂, -, -, h₂, -, hl₂⟩ := hc.2 I.2
  have d₁ := ue_cyc_lt a₁ u.1 v.1 len₁ ((h₁ u.1).1 hu.1) ((h₁ v.1).1 hv.1)
  have d₂ := ue_cyc_lt a₂ u.2 v.2 len₂ ((h₂ u.2).1 hu.2) ((h₂ v.2).1 hv.2)
  unfold torusDist
  rcases le_total (cyclicDist u.1 v.1) (cyclicDist u.2 v.2) with h | h
  · rw [max_eq_right h]
    exact le_trans (by exact_mod_cast d₂.le) hl₂
  · rw [max_eq_left h]
    exact le_trans (by exact_mod_cast d₁.le) hl₁

open scoped Classical in
/-- §18.1 and §10.2.1: the accepted components `Δ_c`, `c < N`, each a patch of rank `≤ r` with
range and row sums `≤ K`, with supports pairwise at distance `> e^{10T}`, have a real symmetric
sum `Δ_all` with range and row sums `≤ K`; on a grid whose cells have diameter `≤ e^T`, each cell
`I` carries a patch, zero or one accepted component, equal to `Δ_all` on the rows within `e^{4T}`
of the cell. -/
theorem uniform_patches (cg : Spatial.CellGrid l) (N : ℕ) (Δ : ℕ → Matrix (Site l) (Site l) ℂ)
    (F : ℕ → Finset (Site l)) (acc : ℕ → Prop) (r : ℕ) (K T : ℝ) (hT : 1 ≤ T) (hK : 0 ≤ K)
    (hcomp : ∀ c < N, OrdComp (Δ c) (F c) r K)
    (hsep : ∀ c c', c < N → c' < N → c ≠ c' → Separated (F c) (F c') T)
    (hdiam : ∀ I, ∀ u ∈ cellSet cg I, ∀ v ∈ cellSet cg I, (torusDist u v : ℝ) ≤ Real.exp T) :
    RealSym (∑ c ∈ (Finset.range N).filter acc, Δ c) ∧
    HopRange (∑ c ∈ (Finset.range N).filter acc, Δ c) K ∧
    ∃ (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)),
      ∀ I, ((Δc I = 0 ∧ Sc I = ∅) ∨ ∃ c < N, acc c ∧ Δc I = Δ c ∧ Sc I = F c) ∧
        ∀ x z, (∃ u ∈ cellSet cg I, (torusDist x u : ℝ) ≤ Real.exp (4 * T)) →
          (∑ c ∈ (Finset.range N).filter acc, Δ c) x z = Δc I x z := by
  set Δall := ∑ c ∈ (Finset.range N).filter acc, Δ c with hΔall
  have hsupp : ∀ c < N, ∀ x z, (x ∉ F c ∨ z ∉ F c) → Δ c x z = 0 :=
    fun c hc => (hcomp c hc).1.1
  -- the rows of `Δ_all`
  have hrow : ∀ x, (∃ c ∈ (Finset.range N).filter acc, x ∈ F c ∧
      ∀ z, Δall x z = Δ c x z) ∨ ∀ z, Δall x z = 0 := by
    intro x
    by_cases hex : ∃ c ∈ (Finset.range N).filter acc, x ∈ F c
    · obtain ⟨c, hc, hxc⟩ := hex
      refine Or.inl ⟨c, hc, hxc, fun z => ?_⟩
      rw [hΔall, Matrix.sum_apply]
      refine Finset.sum_eq_single c (fun c' hc' hne => ?_) (fun h => absurd hc h)
      have hcN : c < N := Finset.mem_range.1 (Finset.mem_filter.1 hc).1
      have hc'N : c' < N := Finset.mem_range.1 (Finset.mem_filter.1 hc').1
      refine hsupp c' hc'N x z (Or.inl fun hxc' => ?_)
      have := hsep c c' hcN hc'N (Ne.symm hne) x hxc x hxc'
      simp [torusDist, cyclicDist] at this
      linarith [Real.exp_pos (10 * T)]
    · push Not at hex
      refine Or.inr fun z => ?_
      rw [hΔall, Matrix.sum_apply]
      exact Finset.sum_eq_zero fun c hc =>
        hsupp c (Finset.mem_range.1 (Finset.mem_filter.1 hc).1) x z (Or.inl (hex c hc))
  refine ⟨ue_realSym_sum fun c hc => (hcomp c (Finset.mem_range.1
      (Finset.mem_filter.1 hc).1)).1.2.1, ⟨fun x z hxz => ?_, fun x => ?_⟩, ?_⟩
  · rw [hΔall, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun c hc =>
      (hcomp c (Finset.mem_range.1 (Finset.mem_filter.1 hc).1)).2.1.1 x z hxz
  · rcases hrow x with ⟨c, hc, -, hz⟩ | hz
    · simp only [hz]
      exact (hcomp c (Finset.mem_range.1 (Finset.mem_filter.1 hc).1)).2.1.2 x
    · simp only [hz, norm_zero, Finset.sum_const_zero]
      exact hK
  -- the patch of each cell
  rcases Nat.eq_zero_or_pos N with hN | hN
  · refine ⟨fun _ => 0, fun _ => ∅, fun I => ⟨Or.inl ⟨rfl, rfl⟩, fun x z _ => ?_⟩⟩
    rw [hΔall, hN]
    simp
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set Δ' : Fin N → Matrix (Site l) (Site l) ℂ := fun c => if acc c then Δ c else 0 with hΔ'
  have hsum : ∑ c : Fin N, Δ' c = Δall := by
    rw [hΔall, Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun c => if acc c then Δ c else 0)]
  have hsupp' : ∀ (c : Fin N) x z, (x ∉ F c ∨ z ∉ F c) → Δ' c x z = 0 := by
    intro c x z h
    simp only [hΔ']
    split_ifs
    · exact hsupp c c.isLt x z h
    · rfl
  have hsep' : Pairwise fun c c' : Fin N => Separated (F c) (F c') T :=
    fun c c' hne => hsep c c' c.isLt c'.isLt (fun e => hne (Fin.ext e))
  have hloc : ∀ I, ∃ c₀ : Fin N, ∀ x z,
      (∃ u ∈ cellSet cg I, (torusDist x u : ℝ) ≤ Real.exp (4 * T)) →
        (∑ c, Δ' c) x z = Δ' c₀ x z :=
    fun I => local_change Δ' (fun c => F c) T hT hsupp' hsep' (cellSet cg I) (hdiam I)
  choose c₀ hc₀ using hloc
  refine ⟨fun I => Δ' (c₀ I), fun I => if acc (c₀ I) then F (c₀ I) else ∅, fun I => ⟨?_, ?_⟩⟩
  · by_cases ha : acc (c₀ I)
    · exact Or.inr ⟨c₀ I, (c₀ I).isLt, ha, by simp [hΔ', ha], by simp [ha]⟩
    · exact Or.inl ⟨by simp [hΔ', ha], by simp [ha]⟩
  · intro x z hx
    rw [← hsum]
    exact hc₀ I x z hx

end Patches

/-! ### Transfer at the incoming trace of a return

§10.2.1, §18.2 [re:uniform]: at the incoming trace of a return, the common event and the empirical
bound (9.2) at `ρ₁ = min(ρ₀, κ₋)` give the hypotheses of §10.2.1 on the grid of the return, with
the patches of the accepted components; the conclusions (10.9)–(10.12) at the outgoing state give
(6.2) with error `λ = C·2r·γ` and the jump bound of the field. -/

section Transfer

variable {l : ℕ} [NeZero l]

open scoped Classical in
/-- The grid with its arcs relabelled in cyclic order (`uniform_cyclic_relabel`) when it is
comparable at `ℓ`; the grid itself otherwise. -/
def uniform_cycGrid (cg : Spatial.CellGrid l) (κm κp ℓ : ℝ) : Spatial.CellGrid l :=
  if h : cg.Comparable κm κp ℓ then
    uniform_relabel cg (uniform_cyclic_relabel cg κm κp ℓ h).choose
      (uniform_cyclic_relabel cg κm κp ℓ h).choose_spec.choose
  else cg

/-- The cyclic relabelling of a comparable grid is comparable, its labels stay or increase by one
from `t` to `t + 1`, and the hypotheses of §10.2.1 carry over to it with the relabelled patches. -/
theorem uniform_cycGrid_spec (cg : Spatial.CellGrid l) (κm κp ℓ : ℝ)
    (h : cg.Comparable κm κp ℓ) :
    ∃ (e₁ : Fin cg.k₁ ≃ Fin cg.k₁) (e₂ : Fin cg.k₂ ≃ Fin cg.k₂),
      uniform_cycGrid cg κm κp ℓ = uniform_relabel cg e₁ e₂ ∧
      (uniform_relabel cg e₁ e₂).Comparable κm κp ℓ ∧
      (∀ t : ZMod l, (e₁ (cg.cx (t + 1))).val = (e₁ (cg.cx t)).val ∨
        (e₁ (cg.cx (t + 1))).val = ((e₁ (cg.cx t)).val + 1) % cg.k₁) ∧
      ∀ t : ZMod l, (e₂ (cg.cy (t + 1))).val = (e₂ (cg.cy t)).val ∨
        (e₂ (cg.cy (t + 1))).val = ((e₂ (cg.cy t)).val + 1) % cg.k₂ := by
  obtain ⟨hc, hx, hy⟩ := (uniform_cyclic_relabel cg κm κp ℓ h).choose_spec.choose_spec
  exact ⟨_, _, by rw [uniform_cycGrid]; exact dite_eq_left_of_eq_true (eq_true h), hc, hx, hy⟩

private theorem ue_isPatch_mono {Δ : Matrix (Site l) (Site l) ℂ} {S : Finset (Site l)} {K K' : ℝ}
    (h : IsPatch Δ S K) (hK : K ≤ K') : IsPatch Δ S K' := by
  obtain ⟨h1, h2, t, ht, h3, h4⟩ := h
  exact ⟨h1, h2, t, ht, h3, h4.trans hK⟩

private theorem ue_isPatch_zero {K : ℝ} (hK : 0 ≤ K) :
    IsPatch (0 : Matrix (Site l) (Site l) ℂ) ∅ K := by
  refine ⟨fun _ _ _ => rfl, ⟨Matrix.isHermitian_zero, fun _ _ => by simp⟩, 0, le_rfl,
    fun v => ?_, by simpa using hK⟩
  simp

private theorem ue_charge_zero (d : RespData l) (reg : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ChargeLe d 0 reg κ := by
  intro M _
  simp [sB, hκ]

omit [NeZero l] in
private theorem ue_realSym_diag (Z : Site l → ℝ) :
    RealSym (diagonal fun x => ((Z x : ℝ) : ℂ)) := by
  refine ⟨?_, fun x z => ?_⟩
  · rw [IsHermitian, diagonal_conjTranspose]
    congr 1
    funext x
    simp
  · by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]

/-- Rank zero forces the zero matrix. -/
private theorem ue_eq_zero_of_rank {Δ : Matrix (Site l) (Site l) ℂ} (h : Δ.rank ≤ 0) : Δ = 0 := by
  have h0 : Module.finrank ℂ (LinearMap.range Δ.mulVecLin) = 0 := by
    rw [finrank_range_mulVecLin]
    omega
  have h1 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h0)
  ext i j
  have h2 := congrFun (LinearMap.congr_fun h1 (Pi.single j 1)) i
  simpa [mulVecLin_apply, mulVec_single_one] using h2

/-- The inverse test of the zero patch at `x`: `‖G_xx‖ ≤ t_hi` and `t_lo ≤ y_x`. -/
private theorem ue_tests_zero {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (x : Site l)
    {tHi tLo : ℝ} (hHi : ‖d.G x x‖ ≤ tHi) (hLo : tLo ≤ d.y x) :
    InverseTests d 0 ∅ x tHi tLo := by
  have hgB : gB d 0 = d.G := by
    rw [gB, add_zero, hG, nonsing_inv_nonsing_inv _ hν.1]
  have hGx : d.G x x = d.ν x := by rw [hν.2.1 x, ← hG]
  refine ⟨fun v => ?_, ?_⟩
  · rw [hgB, insert_empty_eq]
    have hv : ∀ a, ((projOn {x} * d.G * projOn {x}) *ᵥ v) a =
        if a = x then d.G x x * v x else 0 := by
      intro a
      simp only [projOn, Finset.mem_singleton, mulVec, dotProduct, Matrix.mul_apply,
        diagonal_apply]
      by_cases ha : a = x
      · subst ha
        simp [Finset.sum_ite_eq']
      · simp [ha]
    simp only [hv]
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte, norm_mul, mul_pow]
    have hx : ‖v x‖ ^ 2 ≤ ∑ a, ‖v a‖ ^ 2 :=
      Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ x)
    have h1 : ‖d.G x x‖ ^ 2 ≤ tHi ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hHi 2
    exact mul_le_mul h1 hx (sq_nonneg _) (sq_nonneg _ |>.trans h1)
  · rw [hgB, hGx]
    exact hLo

/-- `‖(A + B)v‖ ≤ (a + b)‖v‖`. -/
private theorem ue_op_add {A B : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (hA : OpNormLe A a)
    (hB : OpNormLe B b) (ha : 0 ≤ a) (hb : 0 ≤ b) : OpNormLe (A + B) (a + b) := by
  intro v
  have h1 := ue_op_sqrt hA ha v
  have h2 := ue_op_sqrt hB hb v
  have h3 : Real.sqrt (l2sq ((A + B) *ᵥ v)) ≤
      Real.sqrt (l2sq (A *ᵥ v)) + Real.sqrt (l2sq (B *ᵥ v)) := by
    rw [add_mulVec]
    have e : ∀ w : Site l → ℂ,
        Real.sqrt (l2sq w) = ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Site l))‖ :=
      fun w => by rw [EuclideanSpace.norm_eq]; rfl
    rw [e, e, e, WithLp.toLp_add]
    exact norm_add_le _ _
  have h4 : Real.sqrt (l2sq ((A + B) *ᵥ v)) ≤ (a + b) * Real.sqrt (l2sq v) := by linarith
  have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  rw [Real.sq_sqrt (ue_l2sq_nonneg _), mul_pow, Real.sq_sqrt (ue_l2sq_nonneg _)] at h5
  exact h5

/-- The source bounds pass to a smaller space. -/
private theorem ue_srcBound_anti {d : RespData l} {V V' : Set (Site l → ℂ)} {reg : ℝ} {m₀ : ℕ}
    {S : ℕ → ℝ} (h : SourceBoundOn d V reg m₀ S) (hV : V' ⊆ V) : SourceBoundOn d V' reg m₀ S :=
  fun i ξ hξ => ⟨(h i ξ (hV hξ)).1, fun j hj hj' ζ hζ => (h i ξ (hV hξ)).2 j hj hj' ζ (hV hζ)⟩

/-- (6.2) for the identity jump with any error `λ ≥ 0`, for positive masses. -/
private theorem ue_returnHyp_self (G : Spatial.CellGrid l) (d : Spatial.SpatialData l)
    (hd : ∀ a, 0 < d.c a) {lam : ℝ} (hlam : 0 ≤ lam) : G.ReturnHyp d d lam := by
  obtain ⟨h1, h2⟩ := (leg_returnHyp_self G d hd).1
  refine ⟨fun I => (h1 I).trans hlam, fun f => (h2 f).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hlam (i9_form_nonneg G (fun a => (hd a).le) f)

open scoped Classical in
/-- §10.2.1 and §18.2 [re:uniform] at the incoming trace of a return of time `T`, for the state
`(Z, T)` of `H₀ + diag Z` with `𝔪 = 1/γ`. With the order of choices of `transfer_root'` (cell
masses from (9.2) at `ρ₁ ≤ κ₋`, `1 ≤ y_m ≤ Im m`, `|m| ≤ C_m`; `k`, `S`; `q`, `H_n`, `τ`, `α_ret`;
`C_log`; `A_n`; then `C`, `s`, `m₀`): if the components `Δ_c`, `c < N`, of rank `≤ r` with range,
row sums, support and norm `≤ 𝔪^{c_K}` are pairwise at distance `> e^{10T}`, are accepted exactly
when they pass the inverse tests at every site, the base `H₀` has range and row sums `≤ 𝔪^{c_K}`,
and the common event and (9.2) at `ρ₁` hold at the incoming trace, then the outgoing state, of
`H₀ + Δ_all` with the sum `Δ_all` of the accepted components, satisfies (6.2) against the incoming
trace on the cyclically relabelled grid with error `C·2r·γ`, and the field jumps by at most
`C·2r·γ·R` on every square of side `R ≥ ρ₁ℓ`. -/
theorem uniform_return_step (κm κp ρ₁ ym Cm cK : ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hρ₁ : 0 < ρ₁ ∧ ρ₁ ≤ κm) (hym : 1 ≤ ym) (hCm : 0 ≤ Cm) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ q Hn τ αret : ℝ, 0 ≤ q → q < 1 → 0 < Hn → 0 < τ →
      τ ≤ min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15))) → 0 < αret → αret ≤ τ / 100 →
    ∃ Clog : ℝ, 1 ≤ Clog ∧ ∀ An : ℝ, 0 < An → ∃ C s m₀ : ℝ, 0 < C ∧ 0 < s ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ T : ℝ) (Z : Site l → ℝ)
      (cg : Spatial.CellGrid l) (N r : ℕ) (Δ : ℕ → Matrix (Site l) (Site l) ℂ)
      (F : ℕ → Finset (Site l)) (acc : ℕ → Prop) (m : ℂ) (ρ₀ : ℝ),
      RealSym H0 → 0 < γ → γ ≤ 1 → m₀ ≤ 1 / γ →
      Clog * Real.log (Real.exp 1 * (1 / γ)) ≤ T → T ≤ pVol l / 100 → pVol l ≤ 1 / γ →
      2 * (r : ℝ) * γ ≤ s → 2 * (C * (2 * (r : ℝ) * γ)) ≤ 1 - q →
      κp * Spatial.ellAt (1 / γ) T ≤ Real.exp T →
      Real.exp (-(1 / 200 * T)) * ((1 / γ) ^ max cK 1 + ((1 / γ) ^ max cK 1) ^ 2 *
          Real.exp (5 * τ * T)) ^ 2 *
        ((1 / γ) ^ max cK 1 * Real.exp (αret * T) + Real.exp (-(1 / 200 * T))) ≤ 1 →
      1 ≤ ρ₁ * Spatial.ellAt (1 / γ) T → Spatial.ellAt (1 / γ) T ≤ l →
      HopRange H0 ((1 / γ) ^ cK) →
      (∀ c < N, OrdComp (Δ c) (F c) r ((1 / γ) ^ cK)) →
      (∀ c c', c < N → c' < N → c ≠ c' → Separated (F c) (F c') T) →
      (∀ c < N, (acc c ↔ ∀ x, InverseTests (stateData' H0 E γ (Z, T)) (Δ c) (F c) x
        (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T))))) →
      cg.Comparable κm κp (Spatial.ellAt (1 / γ) T) → ym ≤ m.im → ‖m‖ ≤ Cm →
      UnifGood (stateData' H0 E γ (Z, T)) cg N Δ αret T q Hn An (4 * k) (k + 10) S m ρ₀
        (1 / 4) →
      EmpErr (stateData' H0 E γ (Z, T)) m ρ₁ (1 / 4) →
      (uniform_cycGrid cg κm κp (Spatial.ellAt (1 / γ) T)).ReturnHyp
          (Spatial.SpatialData.ofResp (stateData' H0 E γ (Z, T)))
          (Spatial.SpatialData.ofResp
            (stateData' (H0 + ∑ c ∈ (Finset.range N).filter acc, Δ c) E γ (Z, T)))
          (C * (2 * (r : ℝ) * γ)) ∧
        ∀ (x₀ y₀ : ZMod l) (Rr : ℕ), ρ₁ * ellOf (stateData' H0 E γ (Z, T)) ≤ Rr →
          Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr,
            ‖(stateData' (H0 + ∑ c ∈ (Finset.range N).filter acc, Δ c) E γ (Z, T)).ν a -
              (stateData' H0 E γ (Z, T)).ν a‖ ^ 2) ≤ C * (2 * (r : ℝ) * γ) * Rr := by
  obtain ⟨hκ0, hκ14, hκp⟩ := hκ
  set chi := (Cm + 1 / 4) ^ 2 * (κp + 1) ^ 2 with hchi
  set clo := min ((ym - 1 / 4) ^ 2 * ρ₁ ^ 2) chi with hclo
  have hchi0 : 0 < chi := by
    have : 0 < Cm + 1 / 4 := by linarith
    have : 0 < κp + 1 := by linarith
    positivity
  have hclo0 : 0 < clo := lt_min (by
    have : 0 < ym - 1 / 4 := by linarith
    have := hρ₁.1
    positivity) hchi0
  obtain ⟨Cj, hCj, hTR⟩ := transfer_root' κm κp clo chi ⟨hκ0, by linarith⟩
    ⟨hclo0, min_le_right _ _⟩
  refine ⟨Cj, hCj, fun k S hk hSm hS1 q Hn τ αret hq hq1 hHn hτ hτb hα hατ => ?_⟩
  have hCpol : 0 < max cK 1 := lt_max_of_lt_right one_pos
  obtain ⟨Clog, hClog, hA⟩ := hTR k S hk hSm hS1 ρ₁ q Hn (1 / 200) τ αret (max cK 1) 1 1 hρ₁.1
    hq hq1 hHn (by norm_num) le_rfl hτ (by
      rw [show (1 : ℝ) / 200 / 200 = 1 / 40000 by norm_num]
      exact hτb) hα hατ hCpol one_pos le_rfl one_pos
  refine ⟨Clog, hClog, fun An hAn => ?_⟩
  obtain ⟨Ak, C, s, m₀, -, hC, hs, hT⟩ := hA An hAn
  refine ⟨C, s, m₀, hC, hs, ?_⟩
  intro l _ H0 E γ T Z cg N r Δ F acc m ρ₀ hH0 hγ hγ1 hm₀ hlog hTp hvol hrs hgap hdiam hch hρℓ
    hℓl hHR hcomp hsep hacc hcg hymm hmC hUG hEmp
  set d := stateData' H0 E γ (Z, T) with hd
  set Δall := ∑ c ∈ (Finset.range N).filter acc, Δ c with hΔall
  set Kp := (1 / γ) ^ max cK 1 with hKp
  have hm1 : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
  have hdm : d.m = 1 / γ := rfl
  have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hh : 0 < d.h := div_pos hβ (by rw [hdm]; positivity)
  have hell : ellOf d = Spatial.ellAt (1 / γ) T := Spatial.empiricalLineRun_ellOf H0 E hγ (Z, T)
  have hT1 : 1 ≤ T := by
    have hl : 1 ≤ Real.log (Real.exp 1 * (1 / γ)) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      linarith [Real.log_nonneg hm1]
    nlinarith
  have hT0 : 0 ≤ T := by linarith
  -- the cell masses from (9.2) at `ρ₁`
  have hmass : ∀ I, clo ≤ cg.cellMass d.mass I ∧ cg.cellMass d.mass I ≤ chi := fun I => by
    have h := uniform_cellMass_bounds d m ρ₁ (1 / 4) ym Cm κm κp cg hh hρ₁.1 hρ₁.2
      (by linarith) (by linarith) (by rw [hell]; exact hρℓ) (by rw [hell]; exact hℓl)
      (by rw [hell]; exact hcg) hEmp (by norm_num) hymm (by linarith) hmC I
    exact ⟨(min_le_left _ _).trans h.1, h.2⟩
  -- the incoming trace is a gapped positive root
  have hdom : (Z, T) ∈ rootDomain' H0 E γ := by
    by_contra hn
    have h0 : ∀ a, d.mass a = 0 := fun a => by
      simp [hd, RespData.mass, RespData.y, stateData', rootField', hn]
    have h1 := (hmass (cg.cell (0, 0))).1
    have h2 : cg.cellMass d.mass (cg.cell (0, 0)) = 0 := by
      unfold Spatial.CellGrid.cellMass
      simp [h0]
    linarith
  have hroot : IsPositiveRoot (respHam' H0 Z) E d.β d.ν := by
    have e : rootField' H0 E γ (Z, T) = hdom.choose := by
      unfold rootField'
      exact dite_eq_left_of_eq_true (eq_true hdom)
    change IsPositiveRoot (respHam' H0 Z) E (remVar γ T) (rootField' H0 E γ (Z, T))
    rw [e]
    exact hdom.choose_spec.choose_spec.1
  have hGd : d.G = (fieldPencil (respHam' H0 Z) E d.β d.ν)⁻¹ := rfl
  have hRSH : RealSym (respHam' H0 Z) := ue_realSym_add hH0 (ue_realSym_diag Z)
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  obtain ⟨-, hPre, -, hSrc⟩ := hUG
  have hcap := hPre.2.1
  have hreg : Real.exp (-(T / 200)) = Real.exp (-(1 / 200 * T)) := by ring_nf
  have hαT : Real.exp (αret * T) ≤ Real.exp (5 * τ * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hT0)
  have hyν : ∀ z, d.y z ≤ Real.exp (αret * T) := fun z => by
    have h1 := hcap z z z
    have h2 : 0 ≤ 1 / d.y z := (one_div_pos.2 (hy z)).le
    have h3 := Complex.abs_im_le_norm (d.ν z)
    have h4 := le_abs_self (d.ν z).im
    have h5 := norm_nonneg (d.G z z)
    change (d.ν z).im ≤ _
    linarith
  -- the bounds `𝔪^{c_K} ≤ K = 𝔪^{max(c_K, 1)}`
  have hKp1 : 1 ≤ Kp := Real.one_le_rpow hm1 hCpol.le
  have hKcK : (1 / γ) ^ cK ≤ Kp := Real.rpow_le_rpow_of_exponent_le hm1 (le_max_left _ _)
  have hK0' : 0 ≤ (1 / γ) ^ cK := Real.rpow_nonneg (by positivity) _
  -- the patches of the cells
  have hdiamC : ∀ I, ∀ u ∈ cellSet cg I, ∀ v ∈ cellSet cg I, (torusDist u v : ℝ) ≤
      Real.exp T := fun I u hu v hv => (uniform_cell_diam cg hcg I u hu v hv).trans hdiam
  obtain ⟨hRSall, hHRall, Δc, Sc, hcell⟩ := uniform_patches cg N Δ F acc r ((1 / γ) ^ cK) T hT1
    hK0' hcomp hsep hdiamC
  have hmpos : ∀ a, 0 < (Spatial.SpatialData.ofResp d).c a := fun a =>
    mul_pos hh (pow_pos (hy a) 2)
  have hρ0 : 0 ≤ C * (2 * (r : ℝ) * γ) := by positivity
  -- no component: the identity jump
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hz : Δall = 0 := by rw [hΔall, hN]; simp
    rw [hz, add_zero, ← hd]
    refine ⟨ue_returnHyp_self _ _ hmpos hρ0, fun x₀ y₀ Rr _ => ?_⟩
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.sqrt_zero]
    positivity
  -- the hypotheses of §10.2.1 on the grid of the return
  have hsrc0 : ∀ x, SourceBoundOn d (srcSpace 0 x) (Real.exp (-(1 / 200 * T))) (k + 10) S := by
    intro x
    refine ue_srcBound_anti (V := srcSpace (Δ 0) x) ?_ ?_
    · rw [← hreg]
      exact hSrc 0 hN x
    · rintro ξ ⟨u, t, rfl⟩
      exact ⟨0, t, by simp⟩
  have hTH : TransferHyp (respHam' H0 Z) E d cg Δall Δc Sc κm κp clo chi k S q Hn An (1 / 200) τ
      αret T (d.m ^ max cK 1) (2 * r) := by
    refine ⟨hRSH, hroot, hGd, by rw [hdm]; positivity, ?_, by rw [hell]; exact hcg, hmass, hPre,
      hRSall, uniform_hopRange_mono (uniform_hopRange_diag hHR hK0' Z) hKcK,
      uniform_hopRange_mono hHRall hKcK, fun I => ?_, fun I => (hcell I).2, fun x => ?_⟩
    · change remVar γ T = Real.exp (-T) / (1 / γ)
      rw [remVar]
      field_simp
    · rcases (hcell I).1 with ⟨h0, hS0⟩ | ⟨c, hc, hac, hΔc, hSc⟩
      · rw [h0, hS0]
        have hK0 : 0 ≤ d.m ^ max cK 1 := by rw [hdm]; linarith
        exact ⟨ue_isPatch_zero hK0, ue_hopRange_zero hK0,
          ue_charge_zero d _ (by positivity)⟩
      · rw [hΔc, hSc]
        have hP := ue_isPatch_mono (hcomp c hc).1 hKcK
        refine ⟨hP, uniform_hopRange_mono (hcomp c hc).2.1 hKcK, ?_⟩
        have hcard : ((F c).card : ℝ) ≤ Kp := by
          obtain ⟨-, -, t, ht, -, h⟩ := hP
          linarith
        have hYs : ∑ z ∈ F c, d.y z ≤ Kp * Real.exp (αret * T) := by
          calc ∑ z ∈ F c, d.y z ≤ ∑ _z ∈ F c, Real.exp (αret * T) :=
                Finset.sum_le_sum fun z _ => hyν z
            _ = (F c).card * Real.exp (αret * T) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
        refine uniform_charge d (0, 0) hRSH hβ hroot hGd hP (hcomp c hc).2.2 (Real.exp_pos _).le
          ((hacc c hc).1 hac (0, 0)).1 ?_
        refine le_trans ?_ hch
        refine mul_le_mul_of_nonneg_left (by linarith) ?_
        positivity
    · rcases (hcell (cg.cell x)).1 with ⟨h0, hS0⟩ | ⟨c, hc, hac, hΔc, hSc⟩
      · rw [h0, hS0]
        refine ⟨hsrc0 x, ue_tests_zero d hroot hGd x ?_ ?_⟩
        · have h1 := hcap x x x
          have h2 : 0 ≤ ‖d.ν x‖ + 1 / d.y x :=
            add_nonneg (norm_nonneg _) (one_div_pos.2 (hy x)).le
          linarith
        · have h1 := hcap x x x
          have h2 : 1 / d.y x ≤ Real.exp (αret * T) := by
            have := norm_nonneg (d.ν x)
            have := norm_nonneg (d.G x x)
            linarith
          have h3 : Real.exp (-(αret * T)) ≤ d.y x := by
            rw [Real.exp_neg, ← one_div]
            rwa [one_div_le (hy x) (Real.exp_pos _)] at h2
          refine le_trans (Real.exp_le_exp.2 ?_) h3
          nlinarith
      · rw [hΔc, hSc]
        refine ⟨?_, (hacc c hc).1 hac x⟩
        rw [← hreg]
        exact hSrc c hc x
  -- §10.2.1 on the cyclically relabelled grid
  obtain ⟨e₁, e₂, hcyc, hcomp', hox, hoy⟩ := uniform_cycGrid_spec cg κm κp
    (Spatial.ellAt (1 / γ) T) hcg
  have hTH' := uniform_transferHyp_relabel e₁ e₂ (by rw [hell]; exact hcomp') hTH
  have hκ01 : 1 ≤ (2 * r : ℝ) ∨ ((2 * r : ℝ) = 0 ∧ Δall = 0) := by
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · refine Or.inr ⟨by rw [hr0]; simp, ?_⟩
      rw [hΔall]
      refine Finset.sum_eq_zero fun c hc => ?_
      exact ue_eq_zero_of_rank ((hcomp c (Finset.mem_range.1 (Finset.mem_filter.1 hc).1)).2.2.trans
        hr0.le)
    · left
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr0
      linarith
  have hρe : (2 * r : ℝ) / d.m = 2 * (r : ℝ) * γ := by rw [hdm]; field_simp
  have hκs : (2 * r : ℝ) / d.m ≤ s := by rw [hρe]; exact hrs
  obtain ⟨⟨ν', hν', -⟩, hconc⟩ := hT l (respHam' H0 Z) Δall E d (uniform_relabel cg e₁ e₂) _ _ T
    (2 * r) hm₀ hlog hTp (by rw [one_mul]; exact hvol) hTH' hox hoy hκ01 hκs
  -- the outgoing state is the restored state, at a gapped root
  have hHam : respHam' (H0 + Δall) Z = respHam' H0 Z + Δall := by
    unfold respHam'
    abel
  have hdom' : (Z, T) ∈ rootDomain' (H0 + Δall) E γ := by
    refine ⟨ν', C * (2 * (r : ℝ) * γ) + q, ?_⟩
    have hc4 := (hconc ν' hν').2.2.2.1
    rw [hρe] at hc4
    have hQ := ue_op_add hc4 hPre.1 hρ0 hq
    rw [sub_add_cancel] at hQ
    change IsGappedRoot (respHam' (H0 + Δall) Z) E d.β (C * (2 * (r : ℝ) * γ) + q) ν'
    rw [hHam]
    exact ⟨hν', by linarith, by linarith, hQ⟩
  set ν'' := rootField' (H0 + Δall) E γ (Z, T) with hν''def
  have hν'' : IsPositiveRoot (respHam' H0 Z + Δall) E d.β ν'' := by
    have e : ν'' = hdom'.choose := by
      rw [hν''def]
      unfold rootField'
      exact dite_eq_left_of_eq_true (eq_true hdom')
    rw [e, ← hHam]
    exact hdom'.choose_spec.choose_spec.1
  have hds : stateData' (H0 + Δall) E γ (Z, T) = restored (respHam' H0 Z) Δall E d ν'' := by
    simp only [stateData', restored, stateG', hHam]
    rfl
  have hcon := hconc ν'' hν''
  rw [hρe] at hcon
  have hys : ∀ a, 0 < (restored (respHam' H0 Z) Δall E d ν'').y a := hν''.2.2
  have hRH := (transfer_returnHyp (uniform_relabel cg e₁ e₂) d _ k C (2 * (r : ℝ) * γ) ρ₁ τ T Ak 1
    _ hcon (by rw [hdm]; positivity) hβ hy hys rfl rfl hρ0).1
  rw [hds, hcyc]
  exact ⟨hRH, hcon.2.2.2.2.2.2.1⟩

open scoped Classical in
/-- §10.2.1 and §18.2 [re:uniform] at the incoming trace of a return of time `T ≥ 1`, for the
state `(Z, T)` of `H₀ + diag Z` with `𝔪 = 1/γ`: if the components `Δ_c`, `c < N`, of rank `≤ r`
with range, row sums, support and norm `≤ 𝔪^{c_K}` are pairwise at distance `> e^{10T}` and are
accepted exactly when they pass the inverse tests at every site, the base `H₀` has range and row
sums `≤ 𝔪^{c_K}`, the regularizer row of the charge holds, the cells have diameter `≤ e^T`, and
the common event, (9.2) at `ρ₁ ≤ κ₋` and (10.8) on the singleton spaces `ℂe_x` hold at the
incoming trace, then the trace is a positive root of (4.2) for `H₀ + diag Z`, the hypotheses of
§10.2.1 hold on the grid with the patches of the accepted components, cell masses in
`[min((y_m − 1/4)²ρ₁², χ), χ]`, `χ = (C_m + 1/4)²(κ₊ + 1)²`, polynomial bound `𝔪^{max(c_K, 1)}`
and charge `2r`, and `2r ≥ 1` or `r = 0` with no accepted change. -/
theorem uniform_transferHyp (κm κp ρ₁ ym Cm cK : ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hρ₁ : 0 < ρ₁ ∧ ρ₁ ≤ κm) (hym : 1 ≤ ym) (hCm : 0 ≤ Cm) (k : ℕ) (S : ℕ → ℝ)
    (q Hn An τ αret : ℝ) (hτ : 0 < τ) (hα : 0 < αret) (hατ : αret ≤ τ / 100)
    (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ T : ℝ) (Z : Site l → ℝ)
    (cg : Spatial.CellGrid l) (N r : ℕ) (Δ : ℕ → Matrix (Site l) (Site l) ℂ)
    (F : ℕ → Finset (Site l)) (acc : ℕ → Prop) (m : ℂ) (ρ₀ : ℝ)
    (hH0 : RealSym H0) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hT1 : 1 ≤ T)
    (hdiam : κp * Spatial.ellAt (1 / γ) T ≤ Real.exp T)
    (hch : Real.exp (-(1 / 200 * T)) * ((1 / γ) ^ max cK 1 + ((1 / γ) ^ max cK 1) ^ 2 *
        Real.exp (5 * τ * T)) ^ 2 *
      ((1 / γ) ^ max cK 1 * Real.exp (αret * T) + Real.exp (-(1 / 200 * T))) ≤ 1)
    (hρℓ : 1 ≤ ρ₁ * Spatial.ellAt (1 / γ) T) (hℓl : Spatial.ellAt (1 / γ) T ≤ l)
    (hHR : HopRange H0 ((1 / γ) ^ cK))
    (hcomp : ∀ c < N, OrdComp (Δ c) (F c) r ((1 / γ) ^ cK))
    (hsep : ∀ c c', c < N → c' < N → c ≠ c' → Separated (F c) (F c') T)
    (hacc : ∀ c < N, (acc c ↔ ∀ x, InverseTests (stateData' H0 E γ (Z, T)) (Δ c) (F c) x
      (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T)))))
    (hcg : cg.Comparable κm κp (Spatial.ellAt (1 / γ) T)) (hymm : ym ≤ m.im) (hmC : ‖m‖ ≤ Cm)
    (hUG : UnifGood (stateData' H0 E γ (Z, T)) cg N Δ αret T q Hn An (4 * k) (k + 10) S m ρ₀
      (1 / 4))
    (hEmp : EmpErr (stateData' H0 E γ (Z, T)) m ρ₁ (1 / 4))
    (hsrc : ∀ x, SourceBoundOn (stateData' H0 E γ (Z, T)) (srcSpace 0 x)
      (Real.exp (-(T / 200))) (k + 10) S) :
    IsPositiveRoot (respHam' H0 Z) E (stateData' H0 E γ (Z, T)).β
        (stateData' H0 E γ (Z, T)).ν ∧
      (∃ (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
        (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)),
        TransferHyp (respHam' H0 Z) E (stateData' H0 E γ (Z, T)) cg
          (∑ c ∈ (Finset.range N).filter acc, Δ c) Δc Sc κm κp
          (min ((ym - 1 / 4) ^ 2 * ρ₁ ^ 2) ((Cm + 1 / 4) ^ 2 * (κp + 1) ^ 2))
          ((Cm + 1 / 4) ^ 2 * (κp + 1) ^ 2) k S q Hn An (1 / 200) τ αret T
          ((stateData' H0 E γ (Z, T)).m ^ max cK 1) (2 * r)) ∧
      (1 ≤ (2 * r : ℝ) ∨ ((2 * r : ℝ) = 0 ∧ ∑ c ∈ (Finset.range N).filter acc, Δ c = 0)) := by
  obtain ⟨hκ0, hκ14, hκp⟩ := hκ
  set chi := (Cm + 1 / 4) ^ 2 * (κp + 1) ^ 2 with hchi
  set clo := min ((ym - 1 / 4) ^ 2 * ρ₁ ^ 2) chi with hclo
  have hCpol : 0 < max cK 1 := lt_max_of_lt_right one_pos
  set d := stateData' H0 E γ (Z, T) with hd
  set Δall := ∑ c ∈ (Finset.range N).filter acc, Δ c with hΔall
  set Kp := (1 / γ) ^ max cK 1 with hKp
  have hm1 : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
  have hdm : d.m = 1 / γ := rfl
  have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hh : 0 < d.h := div_pos hβ (by rw [hdm]; positivity)
  have hell : ellOf d = Spatial.ellAt (1 / γ) T := Spatial.empiricalLineRun_ellOf H0 E hγ (Z, T)
  have hT0 : 0 ≤ T := by linarith
  -- the cell masses from (9.2) at `ρ₁`
  have hmass : ∀ I, clo ≤ cg.cellMass d.mass I ∧ cg.cellMass d.mass I ≤ chi := fun I => by
    have h := uniform_cellMass_bounds d m ρ₁ (1 / 4) ym Cm κm κp cg hh hρ₁.1 hρ₁.2
      (by linarith) (by linarith) (by rw [hell]; exact hρℓ) (by rw [hell]; exact hℓl)
      (by rw [hell]; exact hcg) hEmp (by norm_num) hymm (by linarith) hmC I
    exact ⟨(min_le_left _ _).trans h.1, h.2⟩
  -- the incoming trace is a positive root
  have hdom : (Z, T) ∈ rootDomain' H0 E γ := by
    by_contra hn
    have h0 : ∀ a, d.mass a = 0 := fun a => by
      simp [hd, RespData.mass, RespData.y, stateData', rootField', hn]
    have h1 := (hmass (cg.cell (0, 0))).1
    have h2 : cg.cellMass d.mass (cg.cell (0, 0)) = 0 := by
      unfold Spatial.CellGrid.cellMass
      simp [h0]
    have hchi0 : 0 < chi := by
      have : 0 < Cm + 1 / 4 := by linarith
      have : 0 < κp + 1 := by linarith
      positivity
    have hclo0 : 0 < clo := lt_min (by
      have : 0 < ym - 1 / 4 := by linarith
      have := hρ₁.1
      positivity) hchi0
    linarith
  have hroot : IsPositiveRoot (respHam' H0 Z) E d.β d.ν := by
    have e : rootField' H0 E γ (Z, T) = hdom.choose := by
      unfold rootField'
      exact dite_eq_left_of_eq_true (eq_true hdom)
    change IsPositiveRoot (respHam' H0 Z) E (remVar γ T) (rootField' H0 E γ (Z, T))
    rw [e]
    exact hdom.choose_spec.choose_spec.1
  have hGd : d.G = (fieldPencil (respHam' H0 Z) E d.β d.ν)⁻¹ := rfl
  have hRSH : RealSym (respHam' H0 Z) := ue_realSym_add hH0 (ue_realSym_diag Z)
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  obtain ⟨-, hPre, -, hSrc⟩ := hUG
  have hcap := hPre.2.1
  have hreg : Real.exp (-(T / 200)) = Real.exp (-(1 / 200 * T)) := by ring_nf
  have hyν : ∀ z, d.y z ≤ Real.exp (αret * T) := fun z => by
    have h1 := hcap z z z
    have h2 : 0 ≤ 1 / d.y z := (one_div_pos.2 (hy z)).le
    have h3 := Complex.abs_im_le_norm (d.ν z)
    have h4 := le_abs_self (d.ν z).im
    have h5 := norm_nonneg (d.G z z)
    change (d.ν z).im ≤ _
    linarith
  -- the bounds `𝔪^{c_K} ≤ K = 𝔪^{max(c_K, 1)}`
  have hKcK : (1 / γ) ^ cK ≤ Kp := Real.rpow_le_rpow_of_exponent_le hm1 (le_max_left _ _)
  have hK0' : 0 ≤ (1 / γ) ^ cK := Real.rpow_nonneg (by positivity) _
  -- the patches of the cells
  have hdiamC : ∀ I, ∀ u ∈ cellSet cg I, ∀ v ∈ cellSet cg I, (torusDist u v : ℝ) ≤
      Real.exp T := fun I u hu v hv => (uniform_cell_diam cg hcg I u hu v hv).trans hdiam
  obtain ⟨hRSall, hHRall, Δc, Sc, hcell⟩ := uniform_patches cg N Δ F acc r ((1 / γ) ^ cK) T hT1
    hK0' hcomp hsep hdiamC
  refine ⟨hroot, ⟨Δc, Sc, ?_⟩, ?_⟩
  · refine ⟨hRSH, hroot, hGd, by rw [hdm]; positivity, ?_, by rw [hell]; exact hcg, hmass, hPre,
      hRSall, uniform_hopRange_mono (uniform_hopRange_diag hHR hK0' Z) hKcK,
      uniform_hopRange_mono hHRall hKcK, fun I => ?_, fun I => (hcell I).2, fun x => ?_⟩
    · change remVar γ T = Real.exp (-T) / (1 / γ)
      rw [remVar]
      field_simp
    · rcases (hcell I).1 with ⟨h0, hS0⟩ | ⟨c, hc, hac, hΔc, hSc⟩
      · rw [h0, hS0]
        have hK0 : 0 ≤ d.m ^ max cK 1 := by rw [hdm]; linarith
        exact ⟨ue_isPatch_zero hK0, ue_hopRange_zero hK0,
          ue_charge_zero d _ (by positivity)⟩
      · rw [hΔc, hSc]
        have hP := ue_isPatch_mono (hcomp c hc).1 hKcK
        refine ⟨hP, uniform_hopRange_mono (hcomp c hc).2.1 hKcK, ?_⟩
        have hcard : ((F c).card : ℝ) ≤ Kp := by
          obtain ⟨-, -, t, ht, -, h⟩ := hP
          linarith
        have hYs : ∑ z ∈ F c, d.y z ≤ Kp * Real.exp (αret * T) := by
          calc ∑ z ∈ F c, d.y z ≤ ∑ _z ∈ F c, Real.exp (αret * T) :=
                Finset.sum_le_sum fun z _ => hyν z
            _ = (F c).card * Real.exp (αret * T) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
        refine uniform_charge d (0, 0) hRSH hβ hroot hGd hP (hcomp c hc).2.2 (Real.exp_pos _).le
          ((hacc c hc).1 hac (0, 0)).1 ?_
        refine le_trans ?_ hch
        refine mul_le_mul_of_nonneg_left (by linarith) ?_
        positivity
    · rcases (hcell (cg.cell x)).1 with ⟨h0, hS0⟩ | ⟨c, hc, hac, hΔc, hSc⟩
      · rw [h0, hS0]
        refine ⟨by rw [← hreg]; exact hsrc x, ue_tests_zero d hroot hGd x ?_ ?_⟩
        · have h1 := hcap x x x
          have h2 : 0 ≤ ‖d.ν x‖ + 1 / d.y x :=
            add_nonneg (norm_nonneg _) (one_div_pos.2 (hy x)).le
          have hαT : Real.exp (αret * T) ≤ Real.exp (5 * τ * T) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hT0)
          linarith
        · have h1 := hcap x x x
          have h2 : 1 / d.y x ≤ Real.exp (αret * T) := by
            have := norm_nonneg (d.ν x)
            have := norm_nonneg (d.G x x)
            linarith
          have h3 : Real.exp (-(αret * T)) ≤ d.y x := by
            rw [Real.exp_neg, ← one_div]
            rwa [one_div_le (hy x) (Real.exp_pos _)] at h2
          refine le_trans (Real.exp_le_exp.2 ?_) h3
          nlinarith
      · rw [hΔc, hSc]
        refine ⟨?_, (hacc c hc).1 hac x⟩
        rw [← hreg]
        exact hSrc c hc x
  · rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · refine Or.inr ⟨by rw [hr0]; simp, ?_⟩
      rw [hΔall]
      refine Finset.sum_eq_zero fun c hc => ?_
      exact ue_eq_zero_of_rank ((hcomp c (Finset.mem_range.1 (Finset.mem_filter.1 hc).1)).2.2.trans
        hr0.le)
    · left
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr0
      linarith

end Transfer

/-! ### The step at a return of the legs

§18.2 [re:uniform]: at the return `ret (i + 1)` the incoming trace is the state of leg `i` and the
step datum is the start of leg `i + 1`, the restored state of `H₀ + Δ_acc` at the same potential
and time. -/

section LegStep

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The leg in force at `k` is `i` when `ret i ≤ k < ret (i + 1)`. -/
theorem uniform_returnsIdx_eq {ret : ℕ → ℕ} (hret : StrictMono ret) {i k : ℕ} (h1 : ret i ≤ k)
    (h2 : k < ret (i + 1)) : returns_idx ret k = i := by
  have hle : returns_idx ret k ≤ i := Nat.sInf_le h2
  refine le_antisymm hle ?_
  by_contra hlt
  have hmem : k < ret (returns_idx ret k + 1) := Nat.sInf_mem (s := {j | k < ret (j + 1)}) ⟨i, h2⟩
  have : ret (returns_idx ret k + 1) ≤ ret i := hret.monotone (by omega)
  omega

/-- At the return `ret (i + 1)`, `i < J`, the leg in force is `i + 1`, and at the node before it
is `i`. -/
theorem uniform_legIdx_ret (R : LegRun l n Ωs) (hret : StrictMono R.ret) {i : ℕ} (hi : i < R.J) :
    R.legIdx (R.ret 0 + (R.ret (i + 1) - R.ret 0)) = i + 1 ∧
      R.legIdx (R.ret 0 + (R.ret (i + 1) - R.ret 0) - 1) = i := by
  have h0 : R.ret 0 ≤ R.ret (i + 1) := hret.monotone (Nat.zero_le _)
  have hk : R.ret 0 + (R.ret (i + 1) - R.ret 0) = R.ret (i + 1) := by omega
  have hi1 : R.ret i < R.ret (i + 1) := hret (Nat.lt_succ_self i)
  rw [hk]
  unfold LegRun.legIdx
  rw [uniform_returnsIdx_eq hret le_rfl (hret (Nat.lt_succ_self (i + 1))),
    uniform_returnsIdx_eq (i := i) hret (by omega) (by omega)]
  omega

/-- The incoming trace and the step datum at the return `ret (i + 1)` (§18.2 [re:uniform]): with
`Z` the potential of leg `i` at `ret (i + 1)` and `T` its time, they are the states of `H₀` and of
`H₀ + Δ_acc` at `(Z, T)`. -/
theorem uniform_datAt_ret [∀ k, MeasurableSpace (Ωs k)] (R : LegRun l n Ωs) (hR : R.OK) (i : ℕ)
    (ω : GridSpace (Site l) n Ωs) :
    R.datAt ω i (R.ret (i + 1)) = stateData' ((R.leg i).H0 ω) (R.leg 0).E (R.leg 0).γ
        (((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2, gridTime (R.leg 0).g (R.ret (i + 1))) ∧
      R.datAt ω (i + 1) (R.ret (i + 1)) = stateData' ((R.leg i).H0 ω + R.Δacc i ω) (R.leg 0).E
        (R.leg 0).γ (((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2,
          gridTime (R.leg 0).g (R.ret (i + 1))) := by
  obtain ⟨hret, hk, hc, -, hH, hz⟩ := hR
  obtain ⟨hE, hγ, -, hg, -⟩ := hc i
  obtain ⟨hE', hγ', -, hg', -⟩ := hc (i + 1)
  have hle : R.ret i ≤ R.ret (i + 1) := hret.monotone (Nat.le_succ i)
  constructor
  · unfold LegRun.datAt Run.dat Run.t
    rw [hE, hγ, hg, hk i, Nat.add_sub_cancel' hle]
  · unfold LegRun.datAt Run.dat Run.t
    have e0 : ((R.leg (i + 1)).st ω 0).2 = (R.leg (i + 1)).z₀ ω := rfl
    rw [hE', hγ', hg', hk (i + 1), Nat.sub_self, add_zero, hH i ω, e0, hz i ω]

/-- The grids of the jump maps of the legs: at the track node `j`, the cyclic relabelling at the
node scale of the grid of the leg in force. -/
def uniform_legGrid (R : LegRun l n Ωs) (cg : ℕ → Spatial.CellGrid l) (κm κp : ℝ) (j : ℕ) :
    Spatial.CellGrid l :=
  uniform_cycGrid (cg (R.legIdx (R.ret 0 + j))) κm κp
    (Spatial.ellAt (1 / (R.leg 0).γ) (gridTime (R.leg 0).g (R.ret 0 + j)))

/-- (6.2) at the return `ret (i + 1)`, `i < J`, of the track of the legs on the grids
`uniform_legGrid`, from (6.2) for the states of `H₀` and `H₀ + Δ_acc` of leg `i` at its potential
and time at `ret (i + 1)` on the cyclic relabelling of `cg (i + 1)`. -/
theorem uniform_legTrack_ret [∀ k, MeasurableSpace (Ωs k)] (R : LegRun l n Ωs) (hR : R.OK)
    (cg : ℕ → Spatial.CellGrid l) (κm κp lam : ℝ) {i : ℕ} (hi : i < R.J)
    (ω : GridSpace (Site l) n Ωs)
    (h : (uniform_cycGrid (cg (i + 1)) κm κp
        (Spatial.ellAt (1 / (R.leg 0).γ) (gridTime (R.leg 0).g (R.ret (i + 1))))).ReturnHyp
      (Spatial.SpatialData.ofResp (stateData' ((R.leg i).H0 ω) (R.leg 0).E (R.leg 0).γ
        (((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2, gridTime (R.leg 0).g (R.ret (i + 1)))))
      (Spatial.SpatialData.ofResp (stateData' ((R.leg i).H0 ω + R.Δacc i ω) (R.leg 0).E
        (R.leg 0).γ (((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2,
          gridTime (R.leg 0).g (R.ret (i + 1))))) lam) :
    (uniform_legGrid R cg κm κp (R.ret (i + 1) - R.ret 0)).ReturnHyp
      ((R.legTrack (uniform_legGrid R cg κm κp) ω).pre (R.ret (i + 1) - R.ret 0))
      ((R.legTrack (uniform_legGrid R cg κm κp) ω).dat (R.ret (i + 1) - R.ret 0)) lam := by
  have hret : StrictMono R.ret := hR.1
  obtain ⟨h1, h2⟩ := uniform_legIdx_ret R hret hi
  have hk : R.ret 0 + (R.ret (i + 1) - R.ret 0) = R.ret (i + 1) :=
    Nat.add_sub_cancel' (hret.monotone (Nat.zero_le _))
  obtain ⟨e1, e2⟩ := uniform_datAt_ret R hR i ω
  have hG : uniform_legGrid R cg κm κp (R.ret (i + 1) - R.ret 0) = uniform_cycGrid (cg (i + 1))
      κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (gridTime (R.leg 0).g (R.ret (i + 1)))) := by
    unfold uniform_legGrid
    rw [h1, hk]
  simp only [LegRun.legTrack]
  rw [hG, h1, h2, hk, e1, e2]
  exact h

end LegStep

end Anderson2D.Unif
