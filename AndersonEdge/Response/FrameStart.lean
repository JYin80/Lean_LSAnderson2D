module

public import AndersonEdge.Response.GaussMoment
public import AndersonEdge.Response.Kernel

/-!
# The start of the Gaussian frame

§34.2 [sub:response-2]: for a real map `X` with `∑_j‖x_j‖₁² ≤ u^e` and `d₁ ≤ u` real standard
Gaussian columns `Z`, the frame `XZ` satisfies the start condition of (34.2) [eq:restr] with
probability at least `.999`, at a state with (34.4) [eq:L17]. The number of columns of `X` does not
enter.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

/-- The hypotheses of the start at one state: `β = e^{−(r+X)}/u`, `X ≥ 0`, `r ≥ 60 log u`,
`Im G ≥ 0`, (34.4) [eq:L17], and `∑_j‖x_j‖₁² ≤ u^e`. -/
structure FrameInit {l : ℕ} [NeZero l] (CG : ℝ) (e : ℕ) (d : RespData l) (r X : ℝ) {N : ℕ}
    (W : Matrix (Site l) (Fin N) ℝ) : Prop where
  /-- `X ≥ 0`. -/
  shift : 0 ≤ X
  /-- `r ≥ 60 log u`. -/
  late : 60 * Real.log d.m ≤ r
  /-- `β = e^{−(r+X)}/u`. -/
  width : d.β = Real.exp (-(r + X)) / d.m
  /-- The imaginary part of the resolvent is nonnegative. -/
  form : ∀ ξ : Site l → ℂ, 0 ≤ (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im
  /-- (34.4) [eq:L17]. -/
  kernel : KernelStart d CG r X
  /-- `∑_j‖x_j‖₁² ≤ u^e`. -/
  cols : ∑ i, (∑ y, |W y i|) ^ 2 ≤ d.m ^ e

/-! ### Matrices -/

/-- A pairing with a matrix of entries at most `M` is at most `M‖η‖₁‖ξ‖₁`, for the pairings
`X^t∂^jGX` of §34.2 [sub:response-2]. -/
private lemma frameStart_pairing {l : ℕ} [NeZero l] {A : Matrix (Site l) (Site l) ℂ} {M : ℝ}
    (hA : ∀ x z, ‖A x z‖ ≤ M) (η ξ : Site l → ℂ) :
    ‖star η ⬝ᵥ (A *ᵥ ξ)‖ ≤ M * (∑ x, ‖η x‖) * ∑ z, ‖ξ z‖ := by
  have h1 : ∀ x, ‖(A *ᵥ ξ) x‖ ≤ M * ∑ z, ‖ξ z‖ := fun x => by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA x z) (norm_nonneg _)
  have h2 : M * (∑ x, ‖η x‖) * ∑ z, ‖ξ z‖ = ∑ x, ‖η x‖ * (M * ∑ z, ‖ξ z‖) := by
    rw [← Finset.sum_mul]; ring
  rw [h2]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star]
  exact mul_le_mul_of_nonneg_left (h1 x) (norm_nonneg _)

/-- The entries of `∂^jG` and `∂^j(G*)`, `j ≤ 1`, under an exponential bound of the kernel, for
§34.2 [sub:response-2]. -/
private lemma frameStart_entry {l : ℕ} [NeZero l] (d : RespData l) {φ : Site l → ℝ}
    (hφ : IsLip φ) {a Φ : ℝ} (ha : 0 < a) (hΦ : 0 ≤ Φ)
    (hG : ∀ x z, ‖d.G x z‖ ≤ Φ * Real.exp (-(a * Anderson2D.torusDist x z)))
    (rev : Bool) {j : ℕ} (hj : j ≤ 1) (x z : Site l) :
    ‖srcDer d φ j rev x z‖ ≤ Φ * (1 + Real.sqrt d.h / a) := by
  have hs : 0 ≤ Real.sqrt d.h / a := div_nonneg (Real.sqrt_nonneg _) ha.le
  obtain ⟨t, ht0, hH, hw⟩ : ∃ t : ℝ, 0 ≤ t ∧
      ‖(if rev then d.Gᴴ else d.G) x z‖ ≤ Φ * Real.exp (-(a * t)) ∧ |φ x - φ z| ≤ t := by
    cases rev
    · exact ⟨Anderson2D.torusDist x z, Nat.cast_nonneg _, hG x z, hφ x z⟩
    · refine ⟨Anderson2D.torusDist z x, Nat.cast_nonneg _, ?_, ?_⟩
      · simp only [↓reduceIte, conjTranspose_apply, norm_star]
        exact hG z x
      · rw [abs_sub_comm]
        exact hφ z x
  have hH1 : ‖(if rev then d.Gᴴ else d.G) x z‖ ≤ Φ :=
    hH.trans (mul_le_of_le_one_right hΦ
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha.le ht0))))
  unfold srcDer
  interval_cases j
  · simp only [derIter, Function.iterate_zero, id_eq]
    exact hH1.trans (le_mul_of_one_le_right hΦ (by linarith))
  · have e : derIter (lipW d φ) 1 (if rev then d.Gᴴ else d.G) x z =
        ((lipW d φ x - lipW d φ z : ℝ) : ℂ) * (if rev then d.Gᴴ else d.G) x z := by
      simp only [derIter, Function.iterate_one, der, diagR, Matrix.sub_apply,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hw' : |lipW d φ x - lipW d φ z| ≤ Real.sqrt d.h * t := by
      unfold lipW
      rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)
    have h1 : a * t * Real.exp (-(a * t)) ≤ 1 := by
      have h2 := Real.add_one_le_exp (a * t)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith
    refine (mul_le_mul hw' hH (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ht0)).trans ?_
    have e2 : Real.sqrt d.h * t * (Φ * Real.exp (-(a * t))) =
        Φ * (Real.sqrt d.h / a) * (a * t * Real.exp (-(a * t))) := by
      field_simp
    rw [e2]
    refine (mul_le_of_le_one_right (mul_nonneg hΦ hs) h1).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hΦ

/-- The entries of `B^*AB` are the pairings of the columns of `B`, for §34.2
[sub:response-2]. -/
private lemma frameStart_gram {m n : Type*} [Fintype m] (A : Matrix m m ℂ)
    (B : Matrix m n ℂ) (i k : n) :
    (Bᴴ * A * B) i k = star (fun y => B y i) ⬝ᵥ (A *ᵥ fun y => B y k) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, Pi.star_apply]

/-- The Cauchy–Schwarz inequality for one row, for the combinations of the columns of §34.2
[sub:response-2]. -/
private lemma frameStart_row {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ) (f : κ → ℂ) (x : ι) :
    ‖(A *ᵥ f) x‖ ^ 2 ≤ (∑ k, ‖A x k‖ ^ 2) * ∑ k, ‖f k‖ ^ 2 := by
  have h : ‖(A *ᵥ f) x‖ ≤ ∑ k, ‖A x k‖ * ‖f k‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- `‖Af‖₂² ≤ ‖A‖²|f|²` in the Hilbert–Schmidt norm, for the frame of §34.2
[sub:response-2]. -/
private lemma frameStart_apply {l : ℕ} [NeZero l] {κ : Type*} [Fintype κ]
    (A : Matrix (Site l) κ ℂ) (f : κ → ℂ) :
    l2sq (A *ᵥ f) ≤ hsSq A * ∑ k, ‖f k‖ ^ 2 := by
  unfold l2sq hsSq
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ => frameStart_row A f x

/-! ### The single columns -/

/-- The outputs of the single columns at the start: the sums over the columns of the squared second
and fourth norms of `R∂^jGx_i`, `j ≤ 1`, and the Hilbert–Schmidt norm and the trace of `X^t∂^jGX`,
are at most `e^{C(1+r)}`; the number of columns does not enter. -/
theorem start_columns (CG : ℝ) (hCG : 0 ≤ CG) (e : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (d : RespData l) (φ : Site l → ℝ), IsLip φ → 1 ≤ d.m →
    ∀ (N : ℕ) (W : Matrix (Site l) (Fin N) ℝ) (r X : ℝ), FrameInit CG e d r X W →
    ∀ (rev : Bool), ∀ j ≤ (1 : ℕ),
      ∑ i, outN d φ j rev (fun y => toC W y i) ≤ Real.exp (C * (1 + r)) ∧
      ∑ i, √(outF d φ j rev (fun y => toC W y i)) ≤ Real.exp (C * (1 + r)) ∧
      hsSq ((toC W)ᴴ * srcDer d φ j rev * toC W) ≤ Real.exp (C * (1 + r)) ∧
      ‖((toC W)ᴴ * srcDer d φ j rev * toC W).trace‖ ≤ Real.exp (C * (1 + r)) := by
  obtain ⟨C₀, hC₀, H⟩ := start_of_kernel 1
  have hC15 : 1 ≤ 15 * C₀ := by linarith
  have hlogC : 0 ≤ Real.log (15 * C₀) := Real.log_nonneg hC15
  refine ⟨Real.log (15 * C₀) + 7 * CG + e / 30 + 1, by positivity, ?_⟩
  intro l _ d φ hφ hm N W r X hI rev j hj
  have hm0 : 0 < d.m := by linarith
  have hlu : 0 ≤ Real.log d.m := Real.log_nonneg hm
  have hr0 : 0 ≤ r := by linarith [hI.late]
  have hX := hI.shift
  -- the scales `Φ = e^{C_G(1+r)}`, `E = e^{X/2}` and `R = e^{−r/2}`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = Real.exp (CG * (1 + r)) := ⟨_, rfl⟩
  have hΦ1 : 1 ≤ Φ := by rw [hΦ]; exact Real.one_le_exp (mul_nonneg hCG (by linarith))
  have hΦ0 : 0 < Φ := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (X / 2) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by linarith)
  have hE0 : 0 < E := by linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.exp (-r / 2) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; exact (Real.exp_pos _).le
  have hR1 : R ≤ 1 := by rw [hR]; exact Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Φ⁻¹ * E⁻¹ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := by
    rw [ha]
    exact (mul_le_mul (inv_le_one_of_one_le₀ hΦ1) (inv_le_one_of_one_le₀ hE1)
      (inv_nonneg.2 hE0.le) zero_le_one).trans (one_mul 1).le
  have hβ0 : 0 < d.β := by rw [hI.width]; exact div_pos (Real.exp_pos _) hm0
  have hG : ∀ x z, ‖d.G x z‖ ≤ Φ * Real.exp (-(a * Anderson2D.torusDist x z)) := fun x z => by
    have h := hI.kernel.1 x z
    have e1 : Real.exp (-(CG * (1 + r))) = Φ⁻¹ := by rw [hΦ, Real.exp_neg]
    have e2 : Real.exp (-X / 2) = E⁻¹ := by rw [hE, ← Real.exp_neg, neg_div]
    rwa [e1, e2, ← hΦ, ← ha] at h
  have hy : ∀ x, 0 < d.y x ∧ d.y x ≤ Φ := fun x => hΦ ▸ hI.kernel.2 x
  have h1a : 1 / a = Φ * E := by rw [ha, one_div, mul_inv, inv_inv, inv_inv]
  have hsqrtβ : Real.sqrt (d.m * d.β) = R * E⁻¹ := by
    have h1 : d.m * d.β = (R * E⁻¹) ^ 2 := by
      have e1 : Real.exp (-(r + X)) = (R * E⁻¹) ^ 2 := by
        have e2 : Real.exp (-X / 2) = E⁻¹ := by rw [hE, ← Real.exp_neg, neg_div]
        rw [hR, ← e2, ← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
      rw [hI.width, ← e1]; field_simp
    rw [h1, Real.sqrt_sq (mul_nonneg hR0 (inv_nonneg.2 hE0.le))]
  have hsqrth : Real.sqrt d.h = R * E⁻¹ / d.m := by
    have h1 : d.h = d.m * d.β / d.m ^ 2 := by
      unfold RespData.h; field_simp
    rw [h1, Real.sqrt_div (mul_pos hm0 hβ0).le, Real.sqrt_sq hm0.le, hsqrtβ]
  have hsa : Real.sqrt d.h / a ≤ Φ := by
    have h1 : Real.sqrt d.h / a = Φ * (R / d.m) := by
      rw [div_eq_mul_one_div, h1a, hsqrth]; field_simp
    have h2 : R / d.m ≤ 1 := (div_le_one hm0).2 (hR1.trans hm)
    rw [h1]
    exact (mul_le_mul_of_nonneg_left h2 hΦ0.le).trans (mul_one Φ).le
  have hsa0 : 0 ≤ Real.sqrt d.h / a := div_nonneg (Real.sqrt_nonneg _) ha0.le
  have hpow : (1 + Real.sqrt d.h / a) ^ (2 * 1) ≤ 4 * Φ ^ 2 := by
    refine (pow_le_pow_left₀ (by linarith) (by linarith : 1 + Real.sqrt d.h / a ≤ 2 * Φ)
      (2 * 1)).trans (le_of_eq ?_)
    ring
  have hβE : d.β ≤ (E⁻¹) ^ 2 := by
    have h1 : Real.exp (-(r + X)) ≤ (E⁻¹) ^ 2 := by
      have e2 : Real.exp (-X / 2) = E⁻¹ := by rw [hE, ← Real.exp_neg, neg_div]
      rw [← e2, sq, ← Real.exp_add, Real.exp_le_exp]; linarith
    rw [hI.width]
    exact (div_le_self (Real.exp_pos _).le hm).trans h1
  have hΦE : 1 ≤ Φ * E := one_le_mul_of_one_le_of_one_le hΦ1 hE1
  have h1a' : 1 + 1 / a ≤ 2 * (Φ * E) := by rw [h1a]; linarith
  have h1a0 : 0 ≤ 1 + 1 / a := by positivity
  have hT1 : d.β * Φ ^ 3 * (1 + 1 / a) ^ 2 ≤ 4 * Φ ^ 5 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hβE (by positivity))
      (pow_le_pow_left₀ h1a0 h1a' 2) (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have hT2 : Real.sqrt (d.m * d.β) * Φ ^ 2 * (1 + 1 / a) ≤ 2 * Φ ^ 5 := by
    have h1 : R * E⁻¹ * Φ ^ 2 * (2 * (Φ * E)) = R * (2 * Φ ^ 3) := by field_simp
    have h2 : Φ ^ 3 ≤ Φ ^ 5 := pow_le_pow_right₀ hΦ1 (by norm_num)
    rw [hsqrtβ]
    calc R * E⁻¹ * Φ ^ 2 * (1 + 1 / a) ≤ R * E⁻¹ * Φ ^ 2 * (2 * (Φ * E)) :=
          mul_le_mul_of_nonneg_left h1a' (by positivity)
      _ = R * (2 * Φ ^ 3) := h1
      _ ≤ 1 * (2 * Φ ^ 3) := mul_le_mul_of_nonneg_right hR1 (by positivity)
      _ ≤ 2 * Φ ^ 5 := by linarith
  have hT3 : Φ ≤ Φ ^ 5 := le_self_pow₀ hΦ1 (by norm_num)
  have hsum : d.β * Φ ^ 3 * (1 + 1 / a) ^ 2 + Real.sqrt (d.m * d.β) * Φ ^ 2 * (1 + 1 / a) + Φ ≤
      7 * Φ ^ 5 := by linarith
  have hsum0 : 0 ≤ d.β * Φ ^ 3 * (1 + 1 / a) ^ 2 +
      Real.sqrt (d.m * d.β) * Φ ^ 2 * (1 + 1 / a) + Φ := by positivity
  -- the columns and their first norms
  obtain ⟨s, hs⟩ : ∃ s : Fin N → ℝ, s = fun i => ∑ y, |W y i| := ⟨_, rfl⟩
  have hs0 : ∀ i, 0 ≤ s i := fun i => by
    rw [hs]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsn : ∀ i, ∑ y, ‖toC W y i‖ = s i := fun i => by
    rw [hs]
    exact Finset.sum_congr rfl fun y _ => by simp [toC]
  have hcols : ∑ i, s i ^ 2 ≤ d.m ^ e := by rw [hs]; exact hI.cols
  have hcol : ∀ i, outN d φ j rev (fun y => toC W y i) ≤ 15 * C₀ * Φ ^ 7 * s i ^ 2 ∧
      √(outF d φ j rev (fun y => toC W y i)) ≤ 15 * C₀ * Φ ^ 7 * s i ^ 2 := by
    intro i
    have hD1 : toC (W.submatrix id fun _ : Fin 1 => i) *ᵥ (fun _ => 1) = fun y => toC W y i := by
      funext y
      simp [mulVec, dotProduct, toC]
    have hKX : ∀ f : Fin 1 → ℂ, ∑ y, ‖(toC (W.submatrix id fun _ : Fin 1 => i) *ᵥ f) y‖ ≤
        s i * √(∑ k, ‖f k‖ ^ 2) := fun f => by
      refine (map_first _ f).trans (le_of_eq ?_)
      have h1 : ∑ _k : Fin 1, (∑ y, |(W.submatrix id fun _ : Fin 1 => i) y _k|) ^ 2 =
          s i ^ 2 := by
        rw [Fin.sum_univ_one, hs]
        simp only [submatrix_apply, id_eq]
      rw [h1, Real.sqrt_sq (hs0 i)]
    obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = C₀ * s i ^ 2 * (1 + Real.sqrt d.h / a) ^ (2 * 1) *
        (d.β * Φ ^ 3 * (1 + 1 / a) ^ 2 + Real.sqrt (d.m * d.β) * Φ ^ 2 * (1 + 1 / a) + Φ) :=
      ⟨_, rfl⟩
    have hSB := H l d φ hφ 1 (toC (W.submatrix id fun _ : Fin 1 => i)) a Φ (s i) K₀ hm0 hβ0 hy
      hI.form ha0 ha1 hG hKX hK₀.ge
    obtain ⟨h1, h2, -⟩ := hSB rev (fun _ => 1) j hj
    have hK7 : K₀ ≤ 28 * C₀ * Φ ^ 7 * s i ^ 2 := by
      have hc : 0 ≤ C₀ * s i ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      rw [hK₀]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hpow hc) hsum hsum0
        (mul_nonneg hc (by positivity))).trans (le_of_eq (by ring))
    have hK0 : 0 ≤ K₀ := by
      rw [hK₀]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
        (pow_nonneg (by linarith) _)) hsum0
    have hGle : ∀ x z, ‖d.G x z‖ ≤ Φ := fun x z => (hG x z).trans
      (mul_le_of_le_one_right hΦ0.le (Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg ha0.le (Nat.cast_nonneg _)))))
    have hform : mapForm d K₀ (toC (W.submatrix id fun _ : Fin 1 => i)) (fun _ => 1) ≤
        29 * C₀ * Φ ^ 7 * s i ^ 2 := by
      have h3 : (star (fun y => toC W y i) ⬝ᵥ (d.G *ᵥ fun y => toC W y i)).im ≤
          Φ * s i * s i := by
        refine (Complex.im_le_norm _).trans ((frameStart_pairing hGle _ _).trans (le_of_eq ?_))
        rw [hsn]
      have h4 : Φ * s i * s i ≤ C₀ * Φ ^ 7 * s i ^ 2 := by
        have h5 : Φ ≤ C₀ * Φ ^ 7 :=
          (le_self_pow₀ hΦ1 (by norm_num : (7 : ℕ) ≠ 0)).trans
            (le_mul_of_one_le_left (by positivity) hC₀)
        exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h5 (sq_nonneg (s i)))
      unfold mapForm
      rw [hD1]
      simp only [Fin.sum_univ_one, norm_one, one_pow, mul_one]
      linarith
    rw [hD1] at h1 h2
    have hA0 : 0 ≤ C₀ * Φ ^ 7 * s i ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (sq_nonneg _)
    have hmf0 : 0 ≤ mapForm d K₀ (toC (W.submatrix id fun _ : Fin 1 => i)) (fun _ => 1) := by
      unfold mapForm
      exact add_nonneg (hI.form _) (mul_nonneg hK0 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    constructor
    · linarith
    · have h6 : √(outF d φ j rev (fun y => toC W y i)) ≤
          mapForm d K₀ (toC (W.submatrix id fun _ : Fin 1 => i)) (fun _ => 1) / 2 := by
        rw [Real.sqrt_le_left (by linarith)]
        refine h2.trans (le_of_eq (by ring))
      linarith
  -- the entries of `∂^jG`
  have hent : ∀ x z, ‖srcDer d φ j rev x z‖ ≤ 2 * Φ ^ 2 := fun x z => by
    refine (frameStart_entry d hφ ha0 hΦ0.le hG rev hj x z).trans ?_
    have h1 : Φ * (1 + Real.sqrt d.h / a) ≤ Φ * (2 * Φ) :=
      mul_le_mul_of_nonneg_left (by linarith) hΦ0.le
    exact h1.trans (le_of_eq (by ring))
  have hM : ∀ i k, ‖((toC W)ᴴ * srcDer d φ j rev * toC W) i k‖ ≤ 2 * Φ ^ 2 * s i * s k :=
    fun i k => by
      rw [frameStart_gram]
      refine (frameStart_pairing hent _ _).trans (le_of_eq ?_)
      rw [hsn, hsn]
  -- the exponents
  have hmexp : d.m ≤ Real.exp (r / 60) :=
    (Real.log_le_iff_le_exp hm0).1 (by linarith [hI.late])
  have hue : d.m ^ e ≤ Real.exp (e * r / 60) := by
    refine (pow_le_pow_left₀ hm0.le hmexp e).trans_eq ?_
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have hue1 : 1 ≤ Real.exp (e * r / 60) := Real.one_le_exp (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = Real.exp ((Real.log (15 * C₀) + 7 * CG + e / 30 + 1) * (1 + r)) := ⟨_, rfl⟩
  have hmaster : 15 * C₀ * Φ ^ 7 * Real.exp (e * r / 30) ≤ B := by
    have h1 : 15 * C₀ * Φ ^ 7 * Real.exp (e * r / 30) =
        Real.exp (Real.log (15 * C₀) + 7 * CG * (1 + r) + e * r / 30) := by
      have h2 : Φ ^ 7 = Real.exp (7 * CG * (1 + r)) := by
        rw [hΦ, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < 15 * C₀), h2]
    rw [h1, hB, Real.exp_le_exp]
    nlinarith [mul_nonneg hlogC hr0, Nat.cast_nonneg (α := ℝ) e]
  have hue2 : Real.exp (e * r / 60) ≤ Real.exp (e * r / 30) := by
    refine Real.exp_le_exp.2 ?_
    have : (0 : ℝ) ≤ e * r := mul_nonneg (Nat.cast_nonneg e) hr0
    linarith
  have huu : (d.m ^ e) ^ 2 ≤ Real.exp (e * r / 30) := by
    refine (pow_le_pow_left₀ (pow_nonneg hm0.le e) hue 2).trans_eq ?_
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hΦ7 : ∀ n : ℕ, n ≤ 7 → Φ ^ n ≤ Φ ^ 7 := fun n hn => pow_le_pow_right₀ hΦ1 hn
  have hs2 : 0 ≤ ∑ i, s i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmain : 15 * C₀ * Φ ^ 7 * d.m ^ e ≤ B :=
    (mul_le_mul_of_nonneg_left (hue.trans hue2) (by positivity)).trans hmaster
  have hcolsum : ∑ i, 15 * C₀ * Φ ^ 7 * s i ^ 2 ≤ B := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hcols (by positivity)).trans hmain
  rw [← hB]
  refine ⟨(Finset.sum_le_sum fun i _ => (hcol i).1).trans hcolsum,
    (Finset.sum_le_sum fun i _ => (hcol i).2).trans hcolsum, ?_, ?_⟩
  · have h1 : hsSq ((toC W)ᴴ * srcDer d φ j rev * toC W) ≤
        4 * Φ ^ 4 * (∑ i, s i ^ 2) ^ 2 := by
      have h2 : ∀ i k, ‖((toC W)ᴴ * srcDer d φ j rev * toC W) i k‖ ^ 2 ≤
          4 * Φ ^ 4 * (s i ^ 2 * s k ^ 2) := fun i k =>
        (pow_le_pow_left₀ (norm_nonneg _) (hM i k) 2).trans (le_of_eq (by ring))
      unfold hsSq
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h2 i k).trans
        (le_of_eq ?_)
      rw [sq (∑ i, s i ^ 2), Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have h3 : 4 * Φ ^ 4 ≤ 15 * C₀ * Φ ^ 7 :=
      mul_le_mul (by linarith) (hΦ7 4 (by norm_num)) (by positivity) (by positivity)
    refine h1.trans (le_trans ?_ hmaster)
    exact mul_le_mul h3 ((pow_le_pow_left₀ hs2 hcols 2).trans huu) (sq_nonneg _) (by positivity)
  · have h1 : ‖((toC W)ᴴ * srcDer d φ j rev * toC W).trace‖ ≤ 2 * Φ ^ 2 * ∑ i, s i ^ 2 := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Matrix.diag_apply]
      exact (hM i i).trans (le_of_eq (by ring))
    have h3 : 2 * Φ ^ 2 ≤ 15 * C₀ * Φ ^ 7 :=
      mul_le_mul (by linarith) (hΦ7 2 (by norm_num)) (by positivity) (by positivity)
    refine h1.trans (le_trans ?_ hmain)
    exact mul_le_mul h3 hcols hs2 (by positivity)

/-! ### Moments of the frame -/

/-- The standard Gaussian law on `ℝ^ι` is a probability measure, §34.2 [sub:response-2]. -/
private lemma frameStart_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- A choice of distinct coordinates of a standard Gaussian vector is a standard Gaussian vector,
for the columns of the matrix `Z` of §34.2 [sub:response-2]. -/
private lemma frameStart_marginal {ι κ : Type*} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) :
    MeasurePreserving (fun z : ι → ℝ => z ∘ f) (stdGauss ι) (stdGauss κ) := by
  classical
  have hm : Measurable (fun z : ι → ℝ => z ∘ f) := measurable_pi_iff.2 fun j => by
    exact measurable_pi_apply (f j)
  refine ⟨hm, ?_⟩
  unfold stdGauss
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  obtain ⟨t, ht⟩ : ∃ t : ι → Set ℝ, t = fun i => if h : ∃ j, f j = i then s h.choose
      else Set.univ := ⟨_, rfl⟩
  have htf : ∀ j, t (f j) = s j := fun j => by
    have h : ∃ j', f j' = f j := ⟨j, rfl⟩
    rw [ht]
    simp only [dite_eq_left h]
    rw [hf h.choose_spec]
  have htu : ∀ i, i ∉ Set.range f → t i = Set.univ := fun i hi => by
    rw [ht]
    exact dite_eq_right fun ⟨j, hj⟩ => hi ⟨j, hj⟩
  have h : (fun z : ι → ℝ => z ∘ f) ⁻¹' Set.pi Set.univ s = Set.pi Set.univ t := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp]
    constructor
    · intro hz i
      by_cases hi : i ∈ Set.range f
      · obtain ⟨j, rfl⟩ := hi
        rw [htf]
        exact hz j
      · rw [htu i hi]
        trivial
    · intro hz j
      rw [← htf]
      exact hz (f j)
  rw [h, Measure.pi_pi]
  refine (Fintype.prod_of_injective f hf (fun j => ProbabilityTheory.gaussianReal 0 1 (s j))
    (fun i => ProbabilityTheory.gaussianReal 0 1 (t i)) (fun i hi => ?_) fun j => ?_).symm
  · rw [htu i hi, measure_univ]
  · rw [htf]

/-- The column `k` of the matrix `Z` of §34.2 [sub:response-2] is a standard Gaussian vector. -/
private lemma frameStart_col {N d₁ : ℕ} (k : Fin d₁) :
    MeasurePreserving (fun Z : Fin N × Fin d₁ → ℝ => fun p => Z (p, k))
      (stdGauss (Fin N × Fin d₁)) (stdGauss (Fin N)) :=
  frameStart_marginal (f := fun p : Fin N => (p, k)) fun _ _ h => (Prod.mk.inj h).1

/-- Two columns of the matrix `Z` of §34.2 [sub:response-2] are independent. -/
private lemma frameStart_two {N d₁ : ℕ} {k k' : Fin d₁} (h : k ≠ k') :
    MeasurePreserving (fun Z : Fin N × Fin d₁ → ℝ => ((fun p => Z (p, k)), fun p => Z (p, k')))
      (stdGauss (Fin N × Fin d₁)) ((stdGauss (Fin N)).prod (stdGauss (Fin N))) := by
  have hf : Function.Injective
      (Sum.elim (fun p : Fin N => (p, k)) fun p : Fin N => (p, k')) := by
    refine Function.Injective.sumElim (fun _ _ h => (Prod.mk.inj h).1)
      (fun _ _ h => (Prod.mk.inj h).1) fun _ _ he => h (Prod.mk.inj he).2
  have h1 := frameStart_marginal hf
  have h2 := measurePreserving_sumPiEquivProdPi
    fun _ : Fin N ⊕ Fin N => ProbabilityTheory.gaussianReal 0 1
  exact h2.comp h1

/-- The integral of a function of a measure preserving map, for the columns of §34.2
[sub:response-2]. -/
private lemma frameStart_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (h : MeasurePreserving f μ ν) {g : β → ℝ}
    (hg : AEStronglyMeasurable g ν) : ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  have h2 := integral_map (μ := μ) h.measurable.aemeasurable (f := g) (by rwa [h.map_eq])
  rw [h.map_eq] at h2
  exact h2.symm

/-- Markov's inequality in the form used for the frame of §34.2 [sub:response-2]. -/
private lemma frameStart_markov {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (hf : Integrable f μ) {θ b : ℝ}
    (hθ : 0 < θ) (hb : ∫ a, f a ∂μ ≤ θ * b) : μ {a | θ < f a} ≤ ENNReal.ofReal b := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) hf θ
  have h1 : μ.real {a | θ ≤ f a} ≤ b := le_of_mul_le_mul_left (h.trans hb) hθ
  have hsub : {a | θ < f a} ⊆ {a | θ ≤ f a} := fun a ha => le_of_lt (show θ < f a from ha)
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h1

/-- The fourth power of a coordinate of a standard Gaussian vector is integrable, §34.2
[sub:response-2]. -/
private lemma frameStart_pow {ι : Type*} [Fintype ι] (p : ι) :
    Integrable (fun z : ι → ℝ => z p ^ 4) (stdGauss ι) := by
  have h1 : Integrable (fun x : ℝ => x ^ 4) (ProbabilityTheory.gaussianReal 0 1) := by
    have h := (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow'
    refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    simp
  exact (measurePreserving_eval (fun _ : ι => ProbabilityTheory.gaussianReal 0 1)
    p).integrable_comp_of_integrable h1

/-- The second moment of `‖Z^tMZ‖` in the Hilbert–Schmidt norm: the pairings `X^t∂^jGX` in the
frame of §34.2 [sub:response-2]. -/
private lemma frameStart_quad {N d₁ : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun Z => hsSq ((toC (gaussMat Z))ᴴ * M * toC (gaussMat Z)))
        (stdGauss (Fin N × Fin d₁)) ∧
      ∫ Z, hsSq ((toC (gaussMat Z))ᴴ * M * toC (gaussMat Z)) ∂stdGauss (Fin N × Fin d₁) ≤
        (d₁ : ℝ) ^ 2 * (‖M.trace‖ ^ 2 + 2 * hsSq M) := by
  have := frameStart_prob (Fin N × Fin d₁)
  have hM0 : 0 ≤ hsSq M :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨g, hg⟩ : ∃ g : (Fin N → ℝ) → (Fin N → ℝ) → ℝ,
      g = fun z w => ‖reVec z ⬝ᵥ (M *ᵥ reVec w)‖ ^ 2 := ⟨_, rfl⟩
  have hent : ∀ (Z : Fin N × Fin d₁ → ℝ) (k k' : Fin d₁),
      ‖((toC (gaussMat Z))ᴴ * M * toC (gaussMat Z)) k k'‖ ^ 2 =
        g (fun p => Z (p, k)) (fun p => Z (p, k')) := fun Z k k' => by
    have h1 : ∀ k : Fin d₁, (fun y => toC (gaussMat Z) y k) = reVec fun p => Z (p, k) := fun k =>
      funext fun y => by simp [toC, gaussMat, reVec]
    have h2 : star (reVec fun p => Z (p, k)) = reVec fun p => Z (p, k) :=
      funext fun y => by simp [reVec]
    rw [hg, frameStart_gram, h1, h1, h2]
  -- the bound of one pairing by the coordinates
  have hbound : ∀ z w : Fin N → ℝ, g z w ≤
      hsSq M * N * ((∑ p, z p ^ 4) + ∑ p, w p ^ 4) / 2 := by
    intro z w
    have h1 : ∀ v : Fin N → ℝ, ∑ p, ‖reVec v p‖ ^ 2 = ∑ p, v p ^ 2 := fun v =>
      Finset.sum_congr rfl fun p _ => by simp [reVec, Complex.norm_real]
    have h2 : g z w ≤ (∑ p, z p ^ 2) * (hsSq M * ∑ p, w p ^ 2) := by
      have h3 : ‖reVec z ⬝ᵥ (M *ᵥ reVec w)‖ ≤
          ∑ p, ‖reVec z p‖ * ‖(M *ᵥ reVec w) p‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => norm_mul _ _))
      have h4 : ∑ p, ‖(M *ᵥ reVec w) p‖ ^ 2 ≤ hsSq M * ∑ p, w p ^ 2 := by
        rw [← h1 w, hsSq, Finset.sum_mul]
        exact Finset.sum_le_sum fun p _ => frameStart_row M _ p
      rw [hg]
      refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans
        ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
      rw [h1]
      exact mul_le_mul_of_nonneg_left h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h5 : ∀ v : Fin N → ℝ, (∑ p, v p ^ 2) ^ 2 ≤ N * ∑ p, v p ^ 4 := fun v => by
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun p => v p ^ 2)).trans
        (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin]
      exact congrArg _ (Finset.sum_congr rfl fun p _ => by ring)
    have h6 := h5 z
    have h7 := h5 w
    have h8 : (∑ p, z p ^ 2) * (∑ p, w p ^ 2) ≤
        ((∑ p, z p ^ 2) ^ 2 + (∑ p, w p ^ 2) ^ 2) / 2 := by
      nlinarith [sq_nonneg ((∑ p, z p ^ 2) - ∑ p, w p ^ 2)]
    refine h2.trans ?_
    have h9 := mul_le_mul_of_nonneg_left (h8.trans
      (by linarith : _ ≤ (((N : ℝ) * ∑ p, z p ^ 4) + N * ∑ p, w p ^ 4) / 2)) hM0
    calc (∑ p, z p ^ 2) * (hsSq M * ∑ p, w p ^ 2)
        = hsSq M * ((∑ p, z p ^ 2) * ∑ p, w p ^ 2) := by ring
      _ ≤ _ := h9
      _ = _ := by ring
  have hcont : ∀ k k' : Fin d₁, AEStronglyMeasurable
      (fun Z : Fin N × Fin d₁ → ℝ => g (fun p => Z (p, k)) (fun p => Z (p, k')))
      (stdGauss (Fin N × Fin d₁)) := fun k k' => by
    refine Continuous.aestronglyMeasurable ?_
    rw [hg]
    unfold reVec dotProduct mulVec dotProduct
    fun_prop
  have hint : ∀ k k' : Fin d₁, Integrable
      (fun Z : Fin N × Fin d₁ → ℝ => g (fun p => Z (p, k)) (fun p => Z (p, k')))
      (stdGauss (Fin N × Fin d₁)) := fun k k' => by
    have h4 : ∀ j : Fin d₁, Integrable (fun Z : Fin N × Fin d₁ → ℝ => ∑ p, Z (p, j) ^ 4)
        (stdGauss (Fin N × Fin d₁)) := fun j =>
      integrable_finsetSum _ fun p _ => frameStart_pow (p, j)
    refine ((((h4 k).add (h4 k')).const_mul (hsSq M * N)).div_const 2).mono' (hcont k k')
      (ae_of_all _ fun Z => ?_)
    have h0 : 0 ≤ g (fun p => Z (p, k)) (fun p => Z (p, k')) := by rw [hg]; exact sq_nonneg _
    rw [Real.norm_of_nonneg h0]
    exact hbound _ _
  have hval : ∀ k k' : Fin d₁,
      ∫ Z, g (fun p => Z (p, k)) (fun p => Z (p, k')) ∂stdGauss (Fin N × Fin d₁) ≤
        ‖M.trace‖ ^ 2 + 2 * hsSq M := by
    intro k k'
    have hgm : Continuous fun q : (Fin N → ℝ) × (Fin N → ℝ) => g q.1 q.2 := by
      rw [hg]; unfold reVec dotProduct mulVec dotProduct; fun_prop
    by_cases h : k = k'
    · subst h
      have hd : Continuous fun z : Fin N → ℝ => g z z :=
        hgm.comp (continuous_id.prodMk continuous_id)
      have h1 := frameStart_integral (frameStart_col (N := N) k) (g := fun z => g z z)
        hd.aestronglyMeasurable
      rw [h1, hg]
      exact (gauss_pair M).2
    · have h1 := frameStart_integral (frameStart_two (N := N) h) (g := fun q => g q.1 q.2)
        hgm.aestronglyMeasurable
      rw [h1, hg, (gauss_pair M).1]
      linarith [sq_nonneg ‖M.trace‖]
  have he : (fun Z : Fin N × Fin d₁ → ℝ =>
      hsSq ((toC (gaussMat Z))ᴴ * M * toC (gaussMat Z))) =
        fun Z => ∑ k, ∑ k', g (fun p => Z (p, k)) (fun p => Z (p, k')) := by
    funext Z
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => hent Z k k'
  have hrow : ∀ k : Fin d₁, Integrable
      (fun Z : Fin N × Fin d₁ → ℝ => ∑ k', g (fun p => Z (p, k)) (fun p => Z (p, k')))
      (stdGauss (Fin N × Fin d₁)) := fun k => integrable_finsetSum _ fun k' _ => hint k k'
  rw [he]
  refine ⟨integrable_finsetSum _ fun k _ => hrow k, ?_⟩
  rw [integral_finsetSum _ fun k _ => hrow k]
  have h1 : ∀ k : Fin d₁,
      ∫ Z, ∑ k', g (fun p => Z (p, k)) (fun p => Z (p, k')) ∂stdGauss (Fin N × Fin d₁) ≤
        d₁ * (‖M.trace‖ ^ 2 + 2 * hsSq M) := fun k => by
    rw [integral_finsetSum _ fun k' _ => hint k k']
    refine (Finset.sum_le_sum fun k' _ => hval k k').trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### The start condition of the frame -/

/-- `‖g‖⁴_{4,c} = ∑_x |g_x|⁴/c_x`, for the fourth norms of (34.2) [eq:restr]. -/
private lemma frameStart_four {l : ℕ} [NeZero l] (c : Site l → ℝ) (hc : ∀ x, 0 < c x)
    (g : Site l → ℂ) : wNorm 4 c g ^ 4 = ∑ x, (c x)⁻¹ * ‖g x‖ ^ 4 := by
  have h0 : 0 ≤ ∑ x, (c x)⁻¹ * ‖g x‖ ^ 4 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (inv_nonneg.2 (hc x).le) (by positivity)
  have hs : ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖g a‖ ^ (4 : ℝ) = ∑ x, (c x)⁻¹ * ‖g x‖ ^ 4 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show 1 - (4 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  unfold wNorm
  rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- The start condition through the order `1` for `D = XZ`, from the sum of the squared second
norms of the columns of `R∂^jGD`, `d₁` times the sum of their fourth powers, and the
Hilbert–Schmidt norm of `D^t∂GD`, §34.2 [sub:response-2]. -/
private lemma frameStart_det {l : ℕ} [NeZero l] {N d₁ : ℕ} (d : RespData l) (φ : Site l → ℝ)
    (hform : ∀ ξ : Site l → ℂ, 0 ≤ (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im) (hmass : ∀ x, 0 < d.mass x)
    (W : Matrix (Site l) (Fin N) ℝ) (Z : Fin N × Fin d₁ → ℝ) {K₀ : ℝ} (hK : 0 ≤ K₀)
    (rev : Bool) {j : ℕ}
    (h1 : hsSq (Rmat d * srcDer d φ j rev * toC W * toC (gaussMat Z)) ≤ K₀ / 4)
    (h2 : (d₁ : ℝ) * ∑ k, wNorm 4 d.mass
      ((Rmat d * srcDer d φ j rev * toC W) *ᵥ reVec fun p => Z (p, k)) ^ 4 ≤ K₀ ^ 2 / 4)
    (h3 : 1 ≤ j → hsSq ((toC (gaussMat Z))ᴴ * ((toC W)ᴴ * srcDer d φ j rev * toC W) *
      toC (gaussMat Z)) ≤ (K₀ / 4) ^ 2)
    (f : Fin d₁ → ℂ) :
    outN d φ j rev (toC (W * gaussMat Z) *ᵥ f) ≤ mapForm d K₀ (toC (W * gaussMat Z)) f / 4 ∧
    outF d φ j rev (toC (W * gaussMat Z) *ᵥ f) ≤
      mapForm d K₀ (toC (W * gaussMat Z)) f ^ 2 / 4 ∧
    (1 ≤ j → ∀ g : Fin d₁ → ℂ,
      ‖srcPair d φ j rev (toC (W * gaussMat Z) *ᵥ g) (toC (W * gaussMat Z) *ᵥ f)‖ ≤
        √(mapForm d K₀ (toC (W * gaussMat Z)) g) *
          √(mapForm d K₀ (toC (W * gaussMat Z)) f) / 4) := by
  have hD : toC (W * gaussMat Z) = toC W * toC (gaussMat Z) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have hF : ∀ g : Fin d₁ → ℂ, 0 ≤ ∑ i, ‖g i‖ ^ 2 := fun g =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : ∀ g : Fin d₁ → ℂ,
      K₀ * ∑ i, ‖g i‖ ^ 2 ≤ mapForm d K₀ (toC (W * gaussMat Z)) g := fun g => by
    unfold mapForm
    linarith [hform (toC (W * gaussMat Z) *ᵥ g)]
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Site l) (Fin d₁) ℂ,
      P = Rmat d * srcDer d φ j rev * toC W * toC (gaussMat Z) := ⟨_, rfl⟩
  have hout : srcOut d φ j rev (toC (W * gaussMat Z) *ᵥ f) = P *ᵥ f := by
    unfold srcOut
    rw [hD, mulVec_mulVec, ← Matrix.mul_assoc, hP]
  refine ⟨?_, ?_, fun hj g => ?_⟩
  · unfold outN
    rw [hout]
    refine (frameStart_apply P f).trans ?_
    have h4 := mul_le_mul_of_nonneg_right (hP ▸ h1) (hF f)
    have h5 := hB f
    linarith
  · unfold outF
    rw [hout, frameStart_four _ hmass]
    have hcol : ∀ k : Fin d₁, (fun x => P x k) =
        (Rmat d * srcDer d φ j rev * toC W) *ᵥ reVec fun p => Z (p, k) := fun k => by
      funext x
      rw [hP, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun p _ => by simp [toC, gaussMat, reVec]
    have h4 : ∀ x, ‖(P *ᵥ f) x‖ ^ 4 ≤
        (d₁ * ∑ k, ‖P x k‖ ^ 4) * (∑ i, ‖f i‖ ^ 2) ^ 2 := fun x => by
      have h5 := pow_le_pow_left₀ (sq_nonneg _) (frameStart_row P f x) 2
      have h6 : (∑ k, ‖P x k‖ ^ 2) ^ 2 ≤ d₁ * ∑ k, ‖P x k‖ ^ 4 := by
        refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => ‖P x k‖ ^ 2)).trans
          (le_of_eq ?_)
        rw [Finset.card_univ, Fintype.card_fin]
        exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
      have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg (∑ i, ‖f i‖ ^ 2))
      rw [mul_pow] at h5
      calc ‖(P *ᵥ f) x‖ ^ 4 = (‖(P *ᵥ f) x‖ ^ 2) ^ 2 := by ring
        _ ≤ (∑ k, ‖P x k‖ ^ 2) ^ 2 * (∑ i, ‖f i‖ ^ 2) ^ 2 := h5
        _ ≤ _ := h7
    have h8 : ∑ x, (d.mass x)⁻¹ * ‖(P *ᵥ f) x‖ ^ 4 ≤
        (d₁ * ∑ k, wNorm 4 d.mass (fun x => P x k) ^ 4) * (∑ i, ‖f i‖ ^ 2) ^ 2 := by
      refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h4 x)
        (inv_nonneg.2 (hmass x).le)).trans (le_of_eq ?_)
      simp only [frameStart_four _ hmass]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d₁))), Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      ring
    have h9 : (d₁ : ℝ) * ∑ k, wNorm 4 d.mass (fun x => P x k) ^ 4 ≤ K₀ ^ 2 / 4 := by
      simpa only [hcol] using h2
    have h10 := mul_le_mul_of_nonneg_right h9 (sq_nonneg (∑ i, ‖f i‖ ^ 2))
    have h11 : (K₀ * ∑ i, ‖f i‖ ^ 2) ^ 2 ≤ mapForm d K₀ (toC (W * gaussMat Z)) f ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hK (hF f)) (hB f) 2
    have e : K₀ ^ 2 / 4 * (∑ i, ‖f i‖ ^ 2) ^ 2 = (K₀ * ∑ i, ‖f i‖ ^ 2) ^ 2 / 4 := by ring
    linarith
  · obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin d₁) (Fin d₁) ℂ, E = (toC (gaussMat Z))ᴴ *
        ((toC W)ᴴ * srcDer d φ j rev * toC W) * toC (gaussMat Z) := ⟨_, rfl⟩
    have hpair : srcPair d φ j rev (toC (W * gaussMat Z) *ᵥ g) (toC (W * gaussMat Z) *ᵥ f) =
        star g ⬝ᵥ (E *ᵥ f) := by
      unfold srcPair
      rw [hD, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hE,
        conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have h4 : √(hsSq E) ≤ K₀ / 4 := by
      rw [Real.sqrt_le_left (by linarith), hE]
      exact h3 hj
    have h5 : ∑ k, ‖(E *ᵥ f) k‖ ^ 2 ≤ hsSq E * ∑ i, ‖f i‖ ^ 2 := by
      rw [hsSq, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => frameStart_row E f k
    have h6 : ‖star g ⬝ᵥ (E *ᵥ f)‖ ≤ K₀ / 4 * (√(∑ i, ‖g i‖ ^ 2) * √(∑ i, ‖f i‖ ^ 2)) := by
      have h7 : ‖star g ⬝ᵥ (E *ᵥ f)‖ ≤ ∑ k, ‖g k‖ * ‖(E *ᵥ f) k‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => by
          rw [norm_mul, Pi.star_apply, norm_star]))
      refine h7.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
      have h8 : √(∑ k, ‖(E *ᵥ f) k‖ ^ 2) ≤ √(hsSq E) * √(∑ i, ‖f i‖ ^ 2) := by
        have h0 : 0 ≤ hsSq E :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [← Real.sqrt_mul h0]
        exact Real.sqrt_le_sqrt h5
      refine (mul_le_mul_of_nonneg_left (h8.trans
        (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)).trans
        (le_of_eq (by ring))
    have h9 : ∀ g : Fin d₁ → ℂ,
        √K₀ * √(∑ i, ‖g i‖ ^ 2) ≤ √(mapForm d K₀ (toC (W * gaussMat Z)) g) := fun g => by
      rw [← Real.sqrt_mul hK]; exact Real.sqrt_le_sqrt (hB g)
    have h10 := mul_le_mul (h9 g) (h9 f) (by positivity) (Real.sqrt_nonneg _)
    have h11 : √K₀ * √(∑ i, ‖g i‖ ^ 2) * (√K₀ * √(∑ i, ‖f i‖ ^ 2)) =
        K₀ * (√(∑ i, ‖g i‖ ^ 2) * √(∑ i, ‖f i‖ ^ 2)) := by
      have h12 := Real.mul_self_sqrt hK
      linear_combination (√(∑ i, ‖g i‖ ^ 2) * √(∑ i, ‖f i‖ ^ 2)) * h12
    rw [h11] at h10
    rw [hpair]
    linarith

/-- The frame starts with probability at least `.999`: `StartBounds` with the amplitude
`e^{C_κ(1+r)}` for the four chords and the orders `0, 1`. -/
theorem frame_start (CG : ℝ) (hCG : 0 ≤ CG) (e : ℕ) : ∃ Cκ u₀ : ℝ, 0 < Cκ ∧ 1 ≤ u₀ ∧
    ∀ (l : ℕ) [NeZero l] (d : RespData l), u₀ ≤ d.m →
    ∀ (N d₁ : ℕ) (W : Matrix (Site l) (Fin N) ℝ) (r X : ℝ), FrameInit CG e d r X W →
      (d₁ : ℝ) ≤ d.m → ∀ Cκ' : ℝ, Cκ ≤ Cκ' →
      stdGauss (Fin N × Fin d₁) {Z | ¬ ∀ i : Fin 4, StartBounds d (Real.exp (Cκ' * (1 + r)))
        (Return.chord 1 i) 1 (toC (W * gaussMat Z))} ≤ ENNReal.ofReal (1 / 1000) := by
  obtain ⟨C, hC, H⟩ := start_columns CG hCG e
  refine ⟨C + 1 / 60 + 14, 1, by positivity, le_rfl, ?_⟩
  intro l _ d hm N d₁ W r X hI hd₁ Cκ' hCκ
  have := frameStart_prob (Fin N × Fin d₁)
  have hm0 : 0 < d.m := by linarith
  have hlu : 0 ≤ Real.log d.m := Real.log_nonneg hm
  have hr0 : 0 ≤ r := by linarith [hI.late]
  have hβ0 : 0 < d.β := by rw [hI.width]; exact div_pos (Real.exp_pos _) hm0
  have hmass : ∀ x, 0 < d.mass x := fun x =>
    mul_pos (div_pos hβ0 hm0) (pow_pos (hI.kernel.2 x).1 2)
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp (Cκ' * (1 + r)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.exp (C * (1 + r)) := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ Real.exp_pos _
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact Real.one_le_exp (mul_nonneg hC.le (by linarith))
  have hQ0 : 0 ≤ Q := by linarith
  have hd0 : (0 : ℝ) ≤ d₁ := Nat.cast_nonneg d₁
  -- `d₁ e^{C(1+r)}` is at most `10^{−6}` times the amplitude
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = d₁ * Q / K := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (mul_nonneg hd0 hQ0) hK0.le
  have hsK : s * K = d₁ * Q := by rw [hs, div_mul_cancel₀ _ hK0.ne']
  have hs6 : s ≤ 1 / 1000000 := by
    have h1 : (d₁ : ℝ) ≤ Real.exp (r / 60) :=
      hd₁.trans ((Real.log_le_iff_le_exp hm0).1 (by linarith [hI.late]))
    have h2 : (1000000 : ℝ) ≤ Real.exp 14 := by
      have h3 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h4]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h3 14)
    have h5 : Real.exp 14 * (Real.exp (r / 60) * Q) ≤ K := by
      rw [hK, hQ, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h6 := mul_le_mul_of_nonneg_right hCκ (show (0 : ℝ) ≤ 1 + r by linarith)
      linarith
    have h7 : 1000000 * ((d₁ : ℝ) * Q) ≤ K :=
      (mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 hQ0) (mul_nonneg hd0 hQ0)
        (Real.exp_pos _).le).trans h5
    rw [hs, div_le_iff₀ hK0]
    linarith
  have hs2 : s ^ 2 ≤ s * (1 / 1000000) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hs6 hs0
  -- the exceptional set for one chord and one orientation
  have key : ∀ (φ : Site l → ℝ), IsLip φ → ∀ rev : Bool, ∃ S : Set (Fin N × Fin d₁ → ℝ),
      stdGauss (Fin N × Fin d₁) S ≤ ENNReal.ofReal (1 / 10000) ∧
      ∀ Z, Z ∉ S → ∀ j ≤ (1 : ℕ), ∀ f : Fin d₁ → ℂ,
        outN d φ j rev (toC (W * gaussMat Z) *ᵥ f) ≤
          mapForm d K (toC (W * gaussMat Z)) f / 4 ∧
        outF d φ j rev (toC (W * gaussMat Z) *ᵥ f) ≤
          mapForm d K (toC (W * gaussMat Z)) f ^ 2 / 4 ∧
        (1 ≤ j → ∀ g : Fin d₁ → ℂ,
          ‖srcPair d φ j rev (toC (W * gaussMat Z) *ᵥ g) (toC (W * gaussMat Z) *ᵥ f)‖ ≤
            √(mapForm d K (toC (W * gaussMat Z)) g) *
              √(mapForm d K (toC (W * gaussMat Z)) f) / 4) := by
    intro φ hφ rev
    have hsc := fun j (hj : j ≤ 1) => H l d φ hφ hm N W r X hI rev j hj
    simp only [← hQ] at hsc
    obtain ⟨A, hA⟩ : ∃ A : ℕ → Matrix (Site l) (Fin N) ℂ,
        A = fun j => Rmat d * srcDer d φ j rev * toC W := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin N) (Fin N) ℂ,
        M = (toC W)ᴴ * srcDer d φ 1 rev * toC W := ⟨_, rfl⟩
    have hcolA : ∀ (j : ℕ) (p : Fin N), (fun x => A j x p) =
        (Rmat d * srcDer d φ j rev) *ᵥ fun y => toC W y p := fun j p => by
      funext x
      simp only [hA, Matrix.mul_apply, mulVec, dotProduct]
    -- the second norms
    have hE1 : ∀ j ≤ (1 : ℕ), stdGauss (Fin N × Fin d₁)
        {Z | K / 4 < hsSq (A j * toC (gaussMat Z))} ≤ ENNReal.ofReal (4 * s) := by
      intro j hj
      obtain ⟨hint, hval⟩ := (gauss_second (A j)).2 d₁
      have h1 : hsSq (A j) = ∑ p, outN d φ j rev (fun y => toC W y p) := by
        unfold hsSq outN l2sq srcOut
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
        rw [← hcolA]
      refine frameStart_markov (f := fun Z => hsSq (A j * toC (gaussMat Z)))
        (fun Z => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        hint (show 0 < K / 4 by linarith) ?_
      rw [hval, h1]
      have h2 : K / 4 * (4 * s) = d₁ * Q := by rw [← hsK]; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left (hsc j hj).1 hd0
    -- the fourth norms
    have hE2 : ∀ j ≤ (1 : ℕ), stdGauss (Fin N × Fin d₁)
        {Z | K ^ 2 / 4 < (d₁ : ℝ) * ∑ k, wNorm 4 d.mass (A j *ᵥ reVec fun p => Z (p, k)) ^ 4} ≤
          ENNReal.ofReal (12 * s ^ 2) := by
      intro j hj
      obtain ⟨hint, hval⟩ := gauss_quart (A j) d.mass hmass
      obtain ⟨g, hg⟩ : ∃ g : (Fin N → ℝ) → ℝ,
          g = fun z => wNorm 4 d.mass (A j *ᵥ reVec z) ^ 4 := ⟨_, rfl⟩
      have hg0 : ∀ z, 0 ≤ g z := fun z => by
        rw [hg]; exact Even.pow_nonneg (by decide) _
      have hgi : Integrable g (stdGauss (Fin N)) := hg ▸ hint
      have hgv : ∫ z, g z ∂stdGauss (Fin N) ≤ 3 * Q ^ 2 := by
        have h3 : ∑ p, wNorm 4 d.mass (fun x => A j x p) ^ 2 =
            ∑ p, √(outF d φ j rev (fun y => toC W y p)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have h4 : outF d φ j rev (fun y => toC W y p) =
              (wNorm 4 d.mass (fun x => A j x p) ^ 2) ^ 2 := by
            rw [← pow_mul, hcolA]
            unfold outF srcOut
            norm_num
          rw [h4, Real.sqrt_sq (sq_nonneg _)]
        rw [hg]
        refine hval.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        rw [h3]
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (hsc j hj).2.1 2
      have hcomp : ∀ k : Fin d₁, Integrable
          (fun Z : Fin N × Fin d₁ → ℝ => g fun p => Z (p, k)) (stdGauss (Fin N × Fin d₁)) :=
        fun k => (frameStart_col (N := N) k).integrable_comp_of_integrable hgi
      have h1 : ∀ k : Fin d₁,
          ∫ Z, g (fun p => Z (p, k)) ∂stdGauss (Fin N × Fin d₁) ≤ 3 * Q ^ 2 := fun k =>
        (frameStart_integral (frameStart_col (N := N) k) hgi.aestronglyMeasurable).trans_le hgv
      have hmain : stdGauss (Fin N × Fin d₁)
          {Z : Fin N × Fin d₁ → ℝ | K ^ 2 / 4 < (d₁ : ℝ) * ∑ k, g fun p => Z (p, k)} ≤
            ENNReal.ofReal (12 * s ^ 2) := by
        refine frameStart_markov
          (f := fun Z : Fin N × Fin d₁ → ℝ => (d₁ : ℝ) * ∑ k, g fun p => Z (p, k))
          (fun Z => mul_nonneg hd0 (Finset.sum_nonneg fun k _ => hg0 _))
          ((integrable_finsetSum _ fun k _ => hcomp k).const_mul _)
          (show 0 < K ^ 2 / 4 from div_pos (pow_pos hK0 2) (by norm_num)) ?_
        rw [integral_const_mul, integral_finsetSum _ fun k _ => hcomp k]
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h1 k) hd0).trans
          (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h4 : K ^ 2 / 4 * (12 * s ^ 2) = 3 * (s * K) ^ 2 := by ring
        rw [h4, hsK]
        ring
      simpa only [hg] using hmain
    -- the pairings
    have hE3 : stdGauss (Fin N × Fin d₁)
        {Z | (K / 4) ^ 2 < hsSq ((toC (gaussMat Z))ᴴ * M * toC (gaussMat Z))} ≤
          ENNReal.ofReal (48 * s ^ 2) := by
      obtain ⟨hint, hval⟩ := frameStart_quad (d₁ := d₁) M
      refine frameStart_markov
        (f := fun Z => hsSq ((toC (gaussMat Z))ᴴ * M * toC (gaussMat Z)))
        (fun Z => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        hint (pow_pos (show 0 < K / 4 by linarith) 2) (hval.trans ?_)
      have h1 : hsSq M ≤ Q := hM ▸ (hsc 1 le_rfl).2.2.1
      have h2 : ‖M.trace‖ ≤ Q := hM ▸ (hsc 1 le_rfl).2.2.2
      have h3 : ‖M.trace‖ ^ 2 + 2 * hsSq M ≤ 3 * Q ^ 2 := by
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        have h5 : Q ≤ Q ^ 2 := le_self_pow₀ hQ1 two_ne_zero
        linarith
      refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans (le_of_eq ?_)
      have h6 : (K / 4) ^ 2 * (48 * s ^ 2) = 3 * (s * K) ^ 2 := by ring
      rw [h6, hsK]
      ring
    refine ⟨(⋃ j : Fin 2, ({Z | K / 4 < hsSq (A j * toC (gaussMat Z))} ∪
        {Z | K ^ 2 / 4 < (d₁ : ℝ) * ∑ k, wNorm 4 d.mass (A j *ᵥ reVec fun p => Z (p, k)) ^ 4})) ∪
        {Z | (K / 4) ^ 2 < hsSq ((toC (gaussMat Z))ᴴ * M * toC (gaussMat Z))}, ?_, ?_⟩
    · have hj2 : ∀ j : Fin 2, (j : ℕ) ≤ 1 := fun j => Nat.le_of_lt_succ j.isLt
      have h1 : ∀ j : Fin 2, stdGauss (Fin N × Fin d₁)
          ({Z | K / 4 < hsSq (A j * toC (gaussMat Z))} ∪
            {Z | K ^ 2 / 4 < (d₁ : ℝ) * ∑ k,
              wNorm 4 d.mass (A j *ᵥ reVec fun p => Z (p, k)) ^ 4}) ≤
            ENNReal.ofReal (1 / 50000) := fun j => by
        refine (measure_union_le _ _).trans ((add_le_add (hE1 j (hj2 j)) (hE2 j (hj2 j))).trans ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have h2 : stdGauss (Fin N × Fin d₁)
          {Z | (K / 4) ^ 2 < hsSq ((toC (gaussMat Z))ᴴ * M * toC (gaussMat Z))} ≤
            ENNReal.ofReal (1 / 50000) :=
        hE3.trans (ENNReal.ofReal_le_ofReal (by linarith))
      refine (measure_union_le _ _).trans
        ((add_le_add ((measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun j _ => h1 j)) h2).trans ?_)
      rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · intro Z hZ j hj f
      rw [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hZ
      obtain ⟨hZ1, hZ3⟩ := hZ
      have h := hZ1 ⟨j, Nat.lt_succ_of_le hj⟩
      rw [Set.mem_union, not_or] at h
      simp only [hA, Set.mem_ofPred_eq, not_lt] at h hZ3
      refine frameStart_det d φ hI.form hmass W Z hK0.le rev h.1 h.2 (fun h1 => ?_) f
      obtain rfl : j = 1 := le_antisymm hj h1
      exact hM ▸ hZ3
  -- the union over the chords and the orientations
  choose S hS hS' using fun p : Fin 4 × Bool =>
    key (Return.chord 1 p.1) (srcChord d p.1).2 p.2
  have hsub : {Z : Fin N × Fin d₁ → ℝ | ¬ ∀ i : Fin 4, StartBounds d
      (Real.exp (Cκ' * (1 + r))) (Return.chord 1 i) 1 (toC (W * gaussMat Z))} ⊆ ⋃ p, S p := by
    intro Z hZ
    by_contra h
    rw [Set.mem_iUnion, not_exists] at h
    refine hZ fun i rev f j hj => ?_
    rw [← hK]
    exact hS' (i, rev) Z (h (i, rev)) j hj f
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun p _ => hS p).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by norm_num]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  norm_num

/-! ### The size of the frame -/

/-- The size of the frame: `‖XZ‖² ≤ 1000d₁‖X‖²` in the Hilbert–Schmidt norm with probability at
least `.999`. -/
theorem frame_size {l : ℕ} [NeZero l] {N d₁ : ℕ} (W : Matrix (Site l) (Fin N) ℝ) :
    stdGauss (Fin N × Fin d₁)
      {Z | 1000 * d₁ * hsSq (toC W) < hsSq (toC (W * gaussMat Z))} ≤ ENNReal.ofReal (1 / 1000) := by
  have := frameStart_prob (Fin N × Fin d₁)
  have hmul : ∀ Z : Fin N × Fin d₁ → ℝ, toC (W * gaussMat Z) = toC W * toC (gaussMat Z) :=
    fun Z => Matrix.map_mul (f := Complex.ofRealHom)
  obtain ⟨hint, hval⟩ := (gauss_second (toC W)).2 d₁
  have h0 : ∀ Z : Fin N × Fin d₁ → ℝ, 0 ≤ hsSq (toC W * toC (gaussMat Z)) := fun Z =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW : 0 ≤ hsSq (toC W) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdW : 0 ≤ (d₁ : ℝ) * hsSq (toC W) := mul_nonneg (Nat.cast_nonneg d₁) hW
  simp only [hmul]
  rcases lt_or_eq_of_le hdW with h | h
  · refine frameStart_markov (f := fun Z => hsSq (toC W * toC (gaussMat Z))) h0 hint
      (by linarith) ?_
    rw [hval]
    exact le_of_eq (by ring)
  · have hz : ∫ Z, hsSq (toC W * toC (gaussMat Z)) ∂stdGauss (Fin N × Fin d₁) = 0 := by
      rw [hval, ← h]
    have hae := (integral_eq_zero_iff_of_nonneg h0 hint).1 hz
    refine le_of_eq_of_le (measure_mono_null (fun Z hZ => ?_) (ae_iff.1 hae)) zero_le
    have h1 : 1000 * d₁ * hsSq (toC W) < hsSq (toC W * toC (gaussMat Z)) := hZ
    have h2 : 1000 * d₁ * hsSq (toC W) = 0 := by rw [mul_assoc, ← h, mul_zero]
    exact (h2 ▸ h1).ne'

/-! ### The size condition -/

/-- A frame of that size satisfies the size condition of Proposition 18 [pr:sources] for the
amplitude `e^{C_κ(1+r)}`: the powers of `u` are paid by `r ≥ 60 log u`. -/
theorem frame_admissible (e : ℕ) : ∃ Cκ u₀ : ℝ, 0 < Cκ ∧ ∀ (l : ℕ) [NeZero l] (u p r : ℝ),
    u₀ ≤ u → p ≤ pVol l → 60 * Real.log u ≤ r → ∀ (d₁ : ℕ) (D : Matrix (Site l) (Fin d₁) ℝ),
    hsSq (toC D) ≤ 1000 * u ^ (e + 1) → ∀ f : Fin d₁ → ℂ,
      Real.exp (p / 100) * l2sq (toC D *ᵥ f) ≤
        Real.exp (Cκ * (1 + r)) * (l : ℝ) ^ 2 * ∑ i, ‖f i‖ ^ 2 := by
  refine ⟨8 + (e + 1) / 60, 1, by positivity, ?_⟩
  intro l _ u p r hu hp hr d₁ D hD f
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  have hr0 : 0 ≤ r := by linarith
  have hu0 : 0 < u := by linarith
  have hF : 0 ≤ ∑ i, ‖f i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
  have hl0 : 0 ≤ Real.log ((l : ℝ) ^ 2) := Real.log_nonneg hl1
  have h1 : l2sq (toC D *ᵥ f) ≤ 1000 * u ^ (e + 1) * ∑ i, ‖f i‖ ^ 2 :=
    (frameStart_apply (toC D) f).trans (mul_le_mul_of_nonneg_right hD hF)
  have h2 : u ^ (e + 1) ≤ Real.exp ((e + 1) * r / 60) := by
    have h3 : u ≤ Real.exp (r / 60) := (Real.log_le_iff_le_exp hu0).1 (by linarith)
    refine (pow_le_pow_left₀ hu0.le h3 (e + 1)).trans_eq ?_
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h4 : (1000 : ℝ) ≤ Real.exp 7 := by
    have h5 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h6 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h6]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h5 7)
  have h7 : Real.exp (p / 100) ≤ Real.exp 1 * (l : ℝ) ^ 2 := by
    have h8 : p / 100 ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
      unfold pVol at hp
      linarith
    refine (Real.exp_le_exp.2 h8).trans_eq ?_
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have h9 : Real.exp 1 * Real.exp 7 * Real.exp ((e + 1) * r / 60) ≤
      Real.exp ((8 + (e + 1) / 60) * (1 + r)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    linarith
  have h10 : l2sq (toC D *ᵥ f) ≤
      Real.exp 7 * Real.exp ((e + 1) * r / 60) * ∑ i, ‖f i‖ ^ 2 :=
    h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h4 h2 (pow_nonneg hu0.le _) (Real.exp_pos _).le) hF)
  have h11 : 0 ≤ l2sq (toC D *ᵥ f) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (mul_le_mul h7 h10 h11 (by positivity)).trans ?_
  calc Real.exp 1 * (l : ℝ) ^ 2 *
        (Real.exp 7 * Real.exp ((e + 1) * r / 60) * ∑ i, ‖f i‖ ^ 2)
      = Real.exp 1 * Real.exp 7 * Real.exp ((e + 1) * r / 60) * (l : ℝ) ^ 2 *
          ∑ i, ‖f i‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 (sq_nonneg _)) hF

end AndersonEdge
