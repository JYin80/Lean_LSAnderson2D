module

public import AndersonEdge.Removal.TileInputs

/-!
# The terminal mass of a tile law

The bound (44.5) [eq:A6] for every tile law with one site per unit and no second alternative, from
the Gaussian coordinate at the centre.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation
open Anderson2D Anderson2D.Sampling ProbabilityTheory Matrix
open scoped ENNReal NNReal ComplexConjugate

/-- For one Gaussian coordinate and a constant in the closed upper half plane, the mean of the
imaginary part of the inverse is at most `√(π/2) √M`, end of §51.4 [sub:screen-4]. -/
theorem gauss_im_inv_le {M : ℝ} (hM : 0 < M) (c : ℂ) (hc : 0 ≤ c.im) :
    ∫⁻ x, ENNReal.ofReal (-((((x / Real.sqrt M : ℝ) : ℂ) + c)⁻¹).im)
      ∂ProbabilityTheory.gaussianReal 0 1 ≤
        ENNReal.ofReal (Real.sqrt (Real.pi / 2) * Real.sqrt M) := by
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have hMs : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
  have him : ∀ x : ℝ, -((((x / Real.sqrt M : ℝ) : ℂ) + c)⁻¹).im =
      c.im / ((x / Real.sqrt M + c.re) ^ 2 + c.im ^ 2) := fun x => by
    rw [Complex.inv_im, Complex.normSq_apply, Complex.add_im, Complex.add_re, Complex.ofReal_im,
      Complex.ofReal_re, zero_add, neg_div, neg_neg, ← sq, ← sq]
  simp only [him]
  rcases hc.eq_or_lt with h0 | h0
  · simp [← h0]
  set γ' : ℝ≥0 := ⟨Real.sqrt M * c.im, (mul_pos hsM h0).le⟩ with hγ'
  set x₀ : ℝ := -(Real.sqrt M * c.re) with hx₀
  have hγ0 : γ' ≠ 0 := by
    intro h
    exact (mul_pos hsM h0).ne' (congrArg NNReal.toReal h)
  have hcauchy : ∀ x : ℝ, c.im / ((x / Real.sqrt M + c.re) ^ 2 + c.im ^ 2) =
      Real.sqrt M * Real.pi * cauchyPDFReal x₀ γ' x := fun x => by
    have hD : (x - x₀) ^ 2 + (Real.sqrt M * c.im) ^ 2 =
        Real.sqrt M ^ 2 * ((x / Real.sqrt M + c.re) ^ 2 + c.im ^ 2) := by
      rw [hx₀]
      field_simp
      ring
    have hD0 : 0 < (x / Real.sqrt M + c.re) ^ 2 + c.im ^ 2 := by positivity
    rw [cauchyPDFReal_def]
    change _ = Real.sqrt M * Real.pi * (Real.pi⁻¹ * (Real.sqrt M * c.im) *
      ((x - x₀) ^ 2 + (Real.sqrt M * c.im) ^ 2)⁻¹)
    rw [hD]
    have := Real.pi_pos
    field_simp
  have hconst : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt M * Real.pi) =
      Real.sqrt (Real.pi / 2) * Real.sqrt M := by
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hππ : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_div Real.pi_pos.le]
    field_simp
    rw [hππ]
  have hpdf : ∀ x, gaussianPDF 0 1 x ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := fun x => by
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x]))
  have hm : Measurable fun x : ℝ =>
      ENNReal.ofReal (c.im / ((x / Real.sqrt M + c.re) ^ 2 + c.im ^ 2)) := by fun_prop
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm]
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (Real.sqrt (Real.pi / 2) * Real.sqrt M) *
        cauchyPDF x₀ γ' x := by
        refine lintegral_mono fun x => ?_
        rw [Pi.mul_apply]
        refine (mul_le_mul_left (hpdf x) _).trans (le_of_eq ?_)
        rw [cauchyPDF, hcauchy, ← hconst, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_cauchyPDF_eq_one _ hγ0,
          mul_one]

/-- At a site of an invertible dissipative pencil the diagonal entry of the inverse has nonnegative
imaginary part. -/
private theorem terminal_im_nonneg {N : ℕ} [NeZero N] {H : Matrix (Site N) (Site N) ℝ}
    (hH : Hᵀ = H) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) (z : Site N)
    (hu : IsUnit (scatArg H a E 0).det) : 0 ≤ ((scatArg H a E 0)⁻¹ z z).im := by
  set v : Site N → ℂ := (scatArg H a E 0)⁻¹ *ᵥ Pi.single z 1 with hv
  have hvz : v z = (scatArg H a E 0)⁻¹ z z := by simp [hv]
  have hMv : scatArg H a E 0 *ᵥ v = Pi.single z 1 := by
    rw [hv, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hHerm : (H.map (fun t => (t : ℂ))).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    have := congrFun (congrFun hH i) j
    rw [transpose_apply] at this
    simp [this]
  have him : (star v ⬝ᵥ (H.map (fun t => (t : ℂ)) *ᵥ v)).im = 0 :=
    hHerm.im_star_dotProduct_mulVec_self v
  have hs : (star v ⬝ᵥ v).im = 0 := by
    have : star v ⬝ᵥ v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by simp [dotProduct, Complex.conj_mul']
    rw [this, Complex.ofReal_im]
  have ht : star v ⬝ᵥ (diagonal (fun x => (a x : ℂ)) *ᵥ v) =
      ((∑ x, a x * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  have h0 := congrArg (fun w => (star v ⬝ᵥ w).im) hMv
  simp only [scatArg, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero, sub_mulVec,
    smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, him, hs, ht,
    dotProduct_single, mul_one, Pi.star_apply, zero_mul, add_zero, one_mul,
    zero_add, zero_sub, Complex.star_def, Complex.conj_im, neg_inj] at h0
  rw [← hvz, ← h0]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (ha x) (sq_nonneg _)

/-- `α_z = 4 a_z Im G_zz`, also where the pencil is singular and `G = 0`. -/
private theorem terminal_alpha {N : ℕ} [NeZero N] {H : Matrix (Site N) (Site N) ℝ}
    (hH : Hᵀ = H) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) (z : Site N) :
    scatAlpha (scatMatrix H a E 0) z = 4 * a z * ((scatArg H a E 0)⁻¹ z z).im := by
  by_cases hu : IsUnit (scatArg H a E 0).det
  · have h1 : (scatMatrix H a E 0 - 1) z z = 2 * Complex.I *
        ((Real.sqrt (a z) : ℂ) * (scatArg H a E 0)⁻¹ z z * (Real.sqrt (a z) : ℂ)) := by
      simp [scatMatrix, scatResolvent_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [scatAlpha_eq (scatMatrix_mem_unitaryGroup hH ha E hu), h1]
    have h2 := Real.mul_self_sqrt (ha z)
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    linear_combination (4 * ((scatArg H a E 0)⁻¹ z z).im) * h2
  · have h0 : (scatArg H a E 0)⁻¹ = 0 := nonsing_inv_apply_not_isUnit _ hu
    have h1 : scatMatrix H a E 0 = 1 := by simp [scatMatrix, scatResolvent_eq, h0]
    simp [h1, h0, scatAlpha, scatW]

/-- The mean of `Im G_zz` over one Gaussian coordinate `ξ` that enters the Hamiltonian as
`ξ/√M` at the site `z`. -/
private theorem terminal_site {N : ℕ} [NeZero N] {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) {M : ℝ} (hM : 0 < M) (z : Site N) :
    ∫⁻ ξ, ENNReal.ofReal
      ((scatArg (H + diagonal (Pi.single z (ξ / Real.sqrt M))) a E 0)⁻¹ z z).im
      ∂gaussianReal 0 1 ≤ ENNReal.ofReal (Real.sqrt (Real.pi / 2) * Real.sqrt M) := by
  set M0 := scatArg H a E 0 with hM0
  set D1 := (M0.updateRow z (Pi.single z 1)).det with hD1
  have hshift : ∀ u : ℝ, scatArg (H + diagonal (Pi.single z u)) a E 0 =
      M0 + diagonal (Pi.single z (u : ℂ)) := fun u => by
    ext x y
    by_cases h : x = y
    · subst h
      by_cases hz : x = z
      · subst hz
        simp [hM0, scatArg]
        ring
      · simp [hM0, scatArg, hz]
    · simp [hM0, scatArg, h]
  have hrow : ∀ u : ℂ, M0 + diagonal (Pi.single z u) =
      M0.updateRow z (M0 z + u • Pi.single z 1) := fun u => by
    ext x y
    by_cases h : x = z
    · subst h
      rw [updateRow_self]
      by_cases hy : y = x
      · subst hy
        simp
      · simp [hy, diagonal_apply_ne _ (Ne.symm hy)]
    · rw [updateRow_ne h]
      by_cases hy : x = y
      · subst hy
        simp [h]
      · simp [diagonal_apply_ne _ hy]
  have hdet : ∀ u : ℂ, (M0 + diagonal (Pi.single z u)).det = M0.det + u * D1 := fun u => by
    rw [hrow, det_updateRow_add, updateRow_eq_self, det_updateRow_smul]
  have hadj : ∀ u : ℂ, (M0 + diagonal (Pi.single z u)).adjugate z z = D1 := fun u => by
    rw [adjugate_apply, hrow, updateRow_idem]
  have hG : ∀ u : ℂ, (M0 + diagonal (Pi.single z u))⁻¹ z z = D1 / (M0.det + u * D1) :=
    fun u => by
      rw [inv_def, Matrix.smul_apply, hadj, hdet, Ring.inverse_eq_inv', smul_eq_mul,
        inv_mul_eq_div]
  by_cases h : D1 = 0
  · have : ∀ ξ : ℝ,
        (scatArg (H + diagonal (Pi.single z (ξ / Real.sqrt M))) a E 0)⁻¹ z z = 0 := fun ξ => by
      rw [hshift, hG, h, zero_div]
    simp [this]
  set c' := M0.det / D1 with hc'
  have hlin : ∀ u : ℂ, M0.det + u * D1 = (u + c') * D1 := fun u => by
    rw [hc']
    field_simp
    ring
  have hG' : ∀ u : ℂ, (M0 + diagonal (Pi.single z u))⁻¹ z z = (u + c')⁻¹ := fun u => by
    rw [hG, hlin, div_mul_cancel_right₀ h]
  have hc0 : c'.im ≤ 0 := by
    set u0 : ℝ := 1 - c'.re with hu0
    have hne : (u0 : ℂ) + c' ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp [hu0] at this
    have hunit : IsUnit (scatArg (H + diagonal (Pi.single z u0)) a E 0).det := by
      rw [hshift, hdet, isUnit_iff_ne_zero, hlin]
      exact mul_ne_zero hne h
    have hsym : (H + diagonal (Pi.single z u0))ᵀ = H + diagonal (Pi.single z u0) := by
      rw [transpose_add, diagonal_transpose, hH]
    have := terminal_im_nonneg hsym ha E z hunit
    rw [hshift, hG', Complex.inv_im] at this
    have hns : 0 < Complex.normSq ((u0 : ℂ) + c') := Complex.normSq_pos.2 hne
    rw [le_div_iff₀ hns, zero_mul, Complex.add_im, Complex.ofReal_im, zero_add] at this
    linarith
  have hfin : ∀ ξ : ℝ,
      ((scatArg (H + diagonal (Pi.single z (ξ / Real.sqrt M))) a E 0)⁻¹ z z).im =
        -((((ξ / Real.sqrt M : ℝ) : ℂ) + conj c')⁻¹).im := fun ξ => by
    rw [hshift, hG']
    have : ((ξ / Real.sqrt M : ℝ) : ℂ) + conj c' =
        conj (((ξ / Real.sqrt M : ℝ) : ℂ) + c') := by
      rw [map_add, Complex.conj_ofReal]
    rw [this, ← map_inv₀, Complex.conj_im, neg_neg]
  simp only [hfin]
  exact gauss_im_inv_le hM _ (by rw [Complex.conj_im]; linarith)

/-- A function of one tile that vanishes on absence, with a mean at most `K` over the field at the
centre on presence, has a mean at most `p Λ K` under a tile law with no second alternative. -/
private theorem terminal_law {b : ℕ} [NeZero b] {t : Tile b 1} {s : TileScale} {ν : Measure ℝ}
    (h : t.IsTileLaw s) (hp : s.p' = 0) {f : t.Sample → ℝ≥0∞} (hf : Measurable f)
    (h0 : ∀ z, f (0, z) = 0) {K : ℝ≥0∞}
    (hK : ∀ (ℓ : t.Lab) (x : TileField (b * 1)),
      ∫⁻ ξ, f (1, ℓ, Function.update x (tileCtr b 1) ξ) ∂gaussianReal 0 1 ≤ K) :
    ∫⁻ u, f u ∂t.law s ν ≤ ENNReal.ofReal s.p * (ENNReal.ofReal s.Λ * K) := by
  have := h.prior
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have : IsProbabilityMeasure (tileGauss (b * 1)) := by unfold tileGauss; infer_instance
  have hlaw : ∫⁻ u, f u ∂t.law s ν = ENNReal.ofReal s.p * ∫⁻ z, f (1, z) ∂t.present := by
    unfold Tile.law
    rw [hp, ENNReal.ofReal_zero, zero_smul, Measure.prod_zero, add_zero, lintegral_add_measure,
      lintegral_prod _ hf.aemeasurable, lintegral_prod _ hf.aemeasurable, lintegral_dirac,
      lintegral_dirac]
    simp [h0, lintegral_smul_measure]
  have hf1 : Measurable fun z : t.Lab × TileField (b * 1) => f (1, z) :=
    hf.comp measurable_prodMk_left
  have hfield : ∀ ℓ, ∫⁻ x, f (1, ℓ, x) ∂tileGauss (b * 1) ≤ K := fun ℓ => by
    have hfl : Measurable fun x : TileField (b * 1) => f (1, ℓ, x) :=
      hf1.comp measurable_prodMk_left
    unfold tileGauss
    refine (lintegral_le_of_lmarginal_le (μ := fun _ => gaussianReal 0 1) {tileCtr b 1} hfl
      (measurable_const (a := K)) fun x => ?_).trans (le_of_eq ?_)
    · rw [lmarginal_singleton, lmarginal_singleton]
      simpa using hK ℓ x
    · simp
  rw [hlaw]
  refine mul_le_mul_right ?_ _
  calc ∫⁻ z, f (1, z) ∂t.present
      ≤ ∫⁻ z, ENNReal.ofReal s.Λ * f (1, z) ∂(t.prior.prod (tileGauss (b * 1))) := by
        rw [Tile.present, lintegral_withDensity_eq_lintegral_mul _ h.meas_dens hf1]
        exact lintegral_mono fun z => mul_le_mul_left (h.sup_dens z) _
    _ = ENNReal.ofReal s.Λ * ∫⁻ ℓ, ∫⁻ x, f (1, ℓ, x) ∂tileGauss (b * 1) ∂t.prior := by
        rw [lintegral_const_mul _ hf1, lintegral_prod _ hf1.aemeasurable]
    _ ≤ ENNReal.ofReal s.Λ * K := by
        refine mul_le_mul_right ((lintegral_mono hfield).trans (le_of_eq ?_)) _
        simp

/-- The mean of `τ + β n_i` over the clocks at time `T` is `τ + (1 - τ) e^{-T}`. -/
private theorem terminal_clock (e : Removal) (hncp : 0 < e.ncp) (i : Site e.N) (T : ℝ) :
    ∑ A, clockWeight e.m T A * copyT e.τ (e.closed A) i =
      e.τ + (1 - e.τ) * Real.exp (-T) := by
  have htot : ∑ A : Finset (Fin e.m), clockWeight e.m T A = 1 := by
    have h := Fintype.sum_pow_mul_eq_add_pow (Fin e.m) (1 - Real.exp (-T)) (Real.exp (-T))
    rw [Fintype.card_fin, sub_add_cancel, one_pow] at h
    exact h
  have hopen : ∀ a : Fin e.m, ∑ A : Finset (Fin e.m),
      clockWeight e.m T A * (if a ∈ A then 0 else 1) = Real.exp (-T) := fun a => by
    have h1 : ∑ A : Finset (Fin e.m), clockWeight e.m T A * (if a ∈ A then 0 else 1) =
        ∑ A ∈ (Finset.univ.erase a).powerset, clockWeight e.m T A := by
      have : Finset.univ.filter (fun A : Finset (Fin e.m) => a ∉ A) =
          (Finset.univ.erase a).powerset := by
        ext A
        simp [Finset.subset_erase]
      rw [← this, Finset.sum_filter]
      exact Finset.sum_congr rfl fun A _ => by split_ifs <;> simp_all
    have hm : 0 < e.m := a.pos
    have h2 : ∀ A ∈ (Finset.univ.erase a).powerset, clockWeight e.m T A =
        Real.exp (-T) * ((1 - Real.exp (-T)) ^ A.card *
          Real.exp (-T) ^ ((Finset.univ.erase a).card - A.card)) := fun A hA => by
      have hle := Finset.card_le_card (Finset.mem_powerset.1 hA)
      have hc : (Finset.univ.erase a).card = e.m - 1 := by simp
      rw [hc] at hle ⊢
      unfold clockWeight
      rw [show e.m - A.card = (e.m - 1 - A.card) + 1 by omega, pow_succ]
      ring
    rw [h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow,
      sub_add_cancel, one_pow, mul_one]
  have hT : ∀ A, copyT e.τ (e.closed A) i = e.τ + copyBeta e.τ e.ncp *
      ∑ k : Fin e.ncp, (if e.lab (i, k) ∈ A then (0 : ℝ) else 1) := fun A => by
    unfold copyT openCount
    rw [Finset.card_filter]
    push_cast
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (i, k) ∈ e.closed A ↔ e.lab (i, k) ∈ A := Finset.mem_map_equiv
    by_cases h : e.lab (i, k) ∈ A <;> simp [this, h]
  have hsum : ∑ A, clockWeight e.m T A * copyT e.τ (e.closed A) i =
      e.τ * (∑ A : Finset (Fin e.m), clockWeight e.m T A) + copyBeta e.τ e.ncp *
        ∑ k : Fin e.ncp, ∑ A : Finset (Fin e.m),
          clockWeight e.m T A * (if e.lab (i, k) ∈ A then 0 else 1) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [hT, ← Finset.mul_sum]
    ring
  have hn : (e.ncp : ℝ) ≠ 0 := by exact_mod_cast hncp.ne'
  rw [hsum, htot]
  simp only [hopen, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold copyBeta
  field_simp

/-- With one site per unit the lattice of the units is the whole lattice of sites. -/
private theorem terminal_contact (N : ℕ) [NeZero N] : Function.Bijective (contactSite N 1) := by
  have hval : ∀ u : ZMod N, (((u.val * 1 : ℕ)) : ZMod (N * 1)).val = u.val := fun u => by
    rw [ZMod.val_natCast_of_lt (by simpa using ZMod.val_lt u), mul_one]
  have key : ∀ u v : ZMod N, ((u.val * 1 : ℕ) : ZMod (N * 1)) = ((v.val * 1 : ℕ) : ZMod (N * 1)) →
      u = v := fun u v h => by
    have := congrArg ZMod.val h
    rw [hval, hval] at this
    exact ZMod.val_injective N this
  have hinj : Function.Injective (contactSite N 1) := fun x y h =>
    Prod.ext (key _ _ (congrArg Prod.fst h)) (key _ _ (congrArg Prod.snd h))
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩

/-- A coordinate of a site is fixed by its tile and its position in the tile. -/
private theorem terminal_coord {b m : ℕ} [NeZero b] [NeZero m] (u v : ZMod (b * m * 1))
    (h1 : ((u.val / (b * 1) : ℕ) : ZMod m) = (v.val / (b * 1) : ℕ))
    (h2 : Fin.ofNat (b * 1) u.val = Fin.ofNat (b * 1) v.val) : u = v := by
  have hlt : ∀ u : ZMod (b * m * 1), u.val / (b * 1) < m := fun u =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt u) (by ring))
  have e1 := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt (hlt u), ZMod.val_natCast_of_lt (hlt v)] at e1
  have e2 := congrArg Fin.val h2
  simp only [Fin.val_ofNat] at e2
  apply ZMod.val_injective
  rw [← Nat.div_add_mod u.val (b * 1), ← Nat.div_add_mod v.val (b * 1), e1, e2]

/-- A site is fixed by its tile and its position in the tile. -/
private theorem terminal_ext {b m : ℕ} [NeZero b] [NeZero m] {x y : Site (b * m * 1)}
    (h1 : tileOf b 1 m x = tileOf b 1 m y) (h2 : tilePos b 1 m x = tilePos b 1 m y) : x = y := by
  simp only [tileOf, tilePos, Prod.ext_iff] at h1 h2
  exact Prod.ext (terminal_coord _ _ h1.1 h2.1) (terminal_coord _ _ h1.2 h2.2)

/-- At most one contact per tile sits at the centre of its tile. -/
private theorem terminal_card (b m : ℕ) [NeZero b] [NeZero m] :
    (Finset.univ.filter fun i : Site (b * m) =>
      tilePos b 1 m (contactSite (b * m) 1 i) = tileCtr b 1).card ≤ m ^ 2 := by
  refine (Finset.card_le_card_of_injOn (fun i => tileOf b 1 m (contactSite (b * m) 1 i))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) fun i hi j hj h => ?_).trans (le_of_eq ?_)
  · rw [Finset.coe_filter] at hi hj
    exact (terminal_contact (b * m)).1 (terminal_ext h (hi.2.trans hj.2.symm))
  · rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]

/-- (44.5) [eq:A6] with an explicit constant, for every tile law with `q = 1`, `p' = 0`, every
central shift law and every number `n ≥ 1` of ordinary pieces. -/
theorem tile_terminal {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {b m n : ℕ} [NeZero b] [NeZero m]
    {s : TileScale} {A τ T : ℝ} {t : Tile b 1} {ν : Measure ℝ} (h : t.IsTileLaw s)
    (hp : s.p' = 0) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : 0 < A)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (hT : 0 ≤ T) :
    let e := tileRemoval χ s A τ t ν m n
    ((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => ∑ i, scatAlpha (e.state w A y) i) T ≤
      4 * Real.sqrt (Real.pi / 2) * ((b : ℝ) ^ 2)⁻¹ * s.p ^ 2 * s.Λ * Real.sqrt s.M *
        (Real.exp (-T) + τ) := by
  intro e
  classical
  have hreg : e.IsRegular := tileRemoval_isRegular h hν hR hA
  have hshift : IsProbabilityMeasure e.shift := e.shift_isProb hχ
  have hlam : IsProbabilityMeasure (t.law s ν) := Tile.law_isProbability h hν hR
  have hlaw : IsProbabilityMeasure e.law := by
    change IsProbabilityMeasure (Measure.pi fun _ : Site m => t.law s ν)
    infer_instance
  set κ := contactSite (b * m) 1 with hκ
  have hκb : Function.Bijective κ := terminal_contact (b * m)
  set o := tileCtr b 1 with ho
  set W : ℝ := Real.sqrt (Real.pi / 2) * Real.sqrt s.M with hW
  set K : ℝ := s.p * s.Λ * (4 * s.p * W) with hKdef
  have hW0 : 0 ≤ W := by positivity
  have hp0 : 0 ≤ s.p := h.p_pos.le
  have hΛ0 : 0 ≤ s.Λ := h.dens_nonneg.1
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hp0 hΛ0) (by positivity)
  set F : Finset (Site e.N) := Finset.univ.filter fun i : Site (b * m) =>
    tilePos b 1 m (κ i) = o with hF
  have hstr : ∀ (w : Site m → t.Sample) (i : Site e.N), e.str w i =
      if tilePos b 1 m (κ i) = o then (if (w (tileOf b 1 m (κ i))).1 = 1 then s.p else 0)
      else 0 := fun _ _ => rfl
  have hstr0 : ∀ (w : Site m → t.Sample) i, 0 ≤ e.str w i := fun w i => by
    rw [hstr]
    split_ifs
    exacts [hp0, le_rfl, le_rfl]
  have hT0 : ∀ (B : Finset (Fin e.m)) i, 0 ≤ copyT τ (e.closed B) i := fun B i => by
    have hβ : 0 ≤ copyBeta τ e.ncp := by
      unfold copyBeta
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    exact add_nonneg hτ.le (mul_nonneg hβ (Nat.cast_nonneg _))
  have habs : ∀ (w : Site m → t.Sample) (B : Finset (Fin e.m)) i,
      0 ≤ physAbsorb (e.str w) e.τ (e.closed B) i :=
    fun w B i => mul_nonneg (hstr0 w i) (hT0 B i)
  have hsym : ∀ (w : Site m → t.Sample) (B : Finset (Fin e.m)) (y : Fin e.m → ℝ),
      (physHam (e.ham w) (e.str w) (e.closed B) (y ∘ e.lab))ᵀ =
        physHam (e.ham w) (e.str w) (e.closed B) (y ∘ e.lab) :=
    fun w B y => e.physHam_symm w _ _ _
  have halpha : ∀ (w : Site m → t.Sample) B y i, scatAlpha (e.state w B y) i =
      4 * (e.str w i * copyT τ (e.closed B) i) *
        ((scatArg (physHam (e.ham w) (e.str w) (e.closed B) (y ∘ e.lab))
          (physAbsorb (e.str w) e.τ (e.closed B)) e.E 0)⁻¹ i i).im :=
    fun w B y i => terminal_alpha (hsym w B y) (habs w B) e.E i
  have hmeas : ∀ (B : Finset (Fin e.m)) (i : Site e.N),
      Measurable fun p : e.Ω × (Fin e.m → ℝ) => scatAlpha (e.state p.1 B p.2) i := fun B i => by
    unfold scatAlpha scatW
    refine Finset.measurable_sum _ fun j _ => ?_
    simp only [Matrix.sub_apply]
    exact ((e.state_measurable B i j).sub measurable_const).norm.pow_const 2
  have halpha0 : ∀ (S : Matrix (Site e.N) (Site e.N) ℂ) i, 0 ≤ scatAlpha S i := fun S i =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  -- the bound at fixed closed set and shifts
  have key : ∀ (B : Finset (Fin e.m)) (y : Fin e.m → ℝ) (i : Site e.N),
      ∫⁻ w, ENNReal.ofReal (scatAlpha (e.state w B y) i) ∂e.law ≤
        if i ∈ F then ENNReal.ofReal (K * copyT τ (e.closed B) i) else 0 := by
    intro B y i
    have hG : Measurable fun w : Site m → t.Sample =>
        ENNReal.ofReal (scatAlpha (e.state w B y) i) :=
      ((hmeas B i).comp (measurable_prodMk_right (y := y))).ennreal_ofReal
    change ∫⁻ w : Site m → t.Sample, ENNReal.ofReal (scatAlpha (e.state w B y) i)
      ∂Measure.pi (fun _ : Site m => t.law s ν) ≤ _
    by_cases hi : i ∈ F
    swap
    · have hpos : ¬ tilePos b 1 m (κ i) = o := fun hc =>
        hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      have : ∀ w : Site m → t.Sample, scatAlpha (e.state w B y) i = 0 := fun w => by
        rw [halpha, hstr, ite_eq_right hpos, zero_mul, mul_zero, zero_mul]
      simp [this]
    rw [ite_eq_left hi]
    have hpos : tilePos b 1 m (κ i) = o := (Finset.mem_filter.1 hi).2
    set c : Site m := tileOf b 1 m (κ i) with hc
    set Tt : ℝ := copyT τ (e.closed B) i with hTt
    have hTt0 : 0 ≤ Tt := hT0 B i
    refine (lintegral_le_of_lmarginal_le (μ := fun _ : Site m => t.law s ν) {c} hG
      (measurable_const (a := ENNReal.ofReal (K * Tt))) fun w => ?_).trans (le_of_eq (by simp))
    rw [lmarginal_singleton, lmarginal_singleton]
    change ∫⁻ u, ENNReal.ofReal (scatAlpha (e.state (Function.update w c u) B y) i) ∂t.law s ν ≤
      ∫⁻ _, ENNReal.ofReal (K * Tt) ∂t.law s ν
    have hcst : ∫⁻ _, ENNReal.ofReal (K * Tt) ∂t.law s ν = ENNReal.ofReal (K * Tt) := by
      rw [lintegral_const, measure_univ, mul_one]
    refine le_trans ?_ hcst.ge
    have hval : ENNReal.ofReal s.p * (ENNReal.ofReal s.Λ *
        (ENNReal.ofReal (4 * (s.p * Tt)) * ENNReal.ofReal W)) = ENNReal.ofReal (K * Tt) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hΛ0,
        ← ENNReal.ofReal_mul hp0, hKdef]
      congr 1
      ring
    rw [← hval]
    refine terminal_law h hp
      (f := fun u => ENNReal.ofReal (scatAlpha (e.state (Function.update w c u) B y) i))
      (hG.comp (measurable_update w)) (fun z => ?_) fun ℓ x => ?_
    · have : e.str (Function.update w c (0, z)) i = 0 := by
        rw [hstr, ite_eq_left hpos, ← hc, Function.update_self]
        exact ite_eq_right (show (0 : Fin 3) ≠ 1 by decide)
      rw [halpha, this, zero_mul, mul_zero, zero_mul, ENNReal.ofReal_zero]
    -- the Gaussian coordinate at the centre
    set w1 : ℝ → Site m → t.Sample :=
      fun ξ => Function.update w c (1, ℓ, Function.update x o ξ) with hw1
    have hstr1 : ∀ ξ, e.str (w1 ξ) = e.str (w1 0) := fun ξ => by
      have hst : ∀ d, (w1 ξ d).1 = (w1 0 d).1 := fun d => by
        by_cases hd : d = c
        · subst hd; simp [hw1]
        · simp [hw1, hd]
      funext j
      rw [hstr, hstr, hst]
    have hsi : ∀ ξ, e.str (w1 ξ) i = s.p := fun ξ => by
      rw [hstr, ite_eq_left hpos, ← hc]
      simp [hw1]
    have hglue : ∀ (ξ : ℝ) (z : Site (b * m)),
        gluePot b 1 m s.M (fun d => (w1 ξ d).2.2) (κ z) =
          gluePot b 1 m s.M (fun d => (w1 0 d).2.2) (κ z) +
            (Pi.single i (ξ / Real.sqrt s.M) : Site (b * m) → ℝ) z := fun ξ z => by
      simp only [gluePot]
      by_cases hz : z = i
      · subst hz
        have hf : ∀ u, (w1 u (tileOf b 1 m (κ z))).2.2 (tilePos b 1 m (κ z)) = u := fun u => by
          rw [← hc, hpos]
          simp [hw1]
        rw [hf, hf, zero_div, zero_add]
        exact (Pi.single_eq_same (M := fun _ : Site (b * m) => ℝ) z _).symm
      · have hf : (w1 ξ (tileOf b 1 m (κ z))).2.2 (tilePos b 1 m (κ z)) =
            (w1 0 (tileOf b 1 m (κ z))).2.2 (tilePos b 1 m (κ z)) := by
          by_cases hd : tileOf b 1 m (κ z) = c
          · have hq : tilePos b 1 m (κ z) ≠ o := fun hq =>
              hz (hκb.1 (terminal_ext (hd.trans hc) (hq.trans hpos.symm)))
            rw [hd]
            simp [hw1, hq]
          · simp [hw1, hd]
        have h0 : (Pi.single i (ξ / Real.sqrt s.M) : Site (b * m) → ℝ) z = 0 :=
          Pi.single_eq_of_ne (M := fun _ : Site (b * m) => ℝ) hz _
        rw [hf, h0, add_zero]
    have hham : ∀ ξ, e.ham (w1 ξ) = e.ham (w1 0) +
        diagonal (Pi.single i (ξ / Real.sqrt s.M)) := fun ξ => by
      have hsub : ∀ u, e.ham (w1 u) =
          ((hopping (b * m * 1)).map Complex.re).submatrix κ κ +
            diagonal (fun z => gluePot b 1 m s.M (fun d => (w1 u d).2.2) (κ z)) := fun u => by
        change contactHam κ s.E (torusHam (b * m * 1)
          (gluePot b 1 m s.M fun d => (w1 u d).2.2)) = _
        rw [contactHam_of_surjective κ hκb.2]
        unfold torusHam
        rw [submatrix_add, Pi.add_apply, Pi.add_apply, submatrix_diagonal _ _ hκb.1]
        rfl
      rw [hsub ξ, hsub 0]
      refine Eq.trans ?_ (add_assoc _ _ _).symm
      refine congrArg _ ?_
      exact (congrArg diagonal (funext fun z => hglue ξ z)).trans (diagonal_add _ _).symm
    set H0 := physHam (e.ham (w1 0)) (e.str (w1 0)) (e.closed B) (y ∘ e.lab) with hH0
    set a0 := physAbsorb (e.str (w1 0)) e.τ (e.closed B) with ha0
    have hH : ∀ ξ, physHam (e.ham (w1 ξ)) (e.str (w1 ξ)) (e.closed B) (y ∘ e.lab) =
        H0 + diagonal (Pi.single i (ξ / Real.sqrt s.M)) := fun ξ => by
      rw [hH0, hstr1 ξ]
      unfold physHam
      rw [hham ξ]
      exact add_right_comm _ _ _
    have hval1 : ∀ ξ, scatAlpha (e.state (w1 ξ) B y) i = 4 * (s.p * Tt) *
        ((scatArg (H0 + diagonal (Pi.single i (ξ / Real.sqrt s.M))) a0 e.E 0)⁻¹ i i).im :=
      fun ξ => by
        rw [halpha, hsi, hH, hstr1 ξ]
    change ∫⁻ ξ, ENNReal.ofReal (scatAlpha (e.state (w1 ξ) B y) i) ∂gaussianReal 0 1 ≤ _
    simp only [hval1, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 * (s.p * Tt) by positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (terminal_site (hsym _ _ _) (habs _ _) e.E h.M_pos i) _
  -- the mean over clocks, shifts and tiles
  set G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ :=
    fun w B y => ∑ i, scatAlpha (e.state w B y) i with hGdef
  have hG0 : ∀ w B y, 0 ≤ G w B y := fun w B y => Finset.sum_nonneg fun i _ => halpha0 _ i
  have hGm : ∀ B, Measurable fun p : e.Ω × (Fin e.m → ℝ) => ENNReal.ofReal (G p.1 B p.2) :=
    fun B => (Finset.measurable_sum _ fun i _ => hmeas B i).ennreal_ofReal
  have hw0 : ∀ B : Finset (Fin e.m), 0 ≤ clockWeight e.m T B := fun B =>
    mul_nonneg (pow_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))) _)
      (pow_nonneg (Real.exp_pos _).le _)
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hshift
  have hR0 : ∀ B, 0 ≤ ∑ i ∈ F, K * copyT τ (e.closed B) i := fun B =>
    Finset.sum_nonneg fun i _ => mul_nonneg hK0 (hT0 B i)
  have hmean : e.mean G T ≤ ∑ B, clockWeight e.m T B * ∑ i ∈ F, K * copyT τ (e.closed B) i := by
    refine (ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun B _ => mul_nonneg (hw0 B) (hR0 B))).1 ?_
    calc ENNReal.ofReal (e.mean G T) ≤ ‖e.mean G T‖ₑ := Real.ofReal_le_eNorm _
      _ ≤ ∫⁻ w, ‖clockMix (fun _ => e.shift) (G w) T‖ₑ ∂e.law :=
        eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ w, ∑ B, ENNReal.ofReal (clockWeight e.m T B) *
            ∫⁻ y, ENNReal.ofReal (G w B y) ∂stateLaw (fun _ : Fin e.m => e.shift) B ∂e.law := by
        refine lintegral_mono fun w => ?_
        refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)
        rw [eNorm_mul, Real.eNorm_of_nonneg (hw0 B)]
        refine mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)) _
        exact lintegral_congr fun y => Real.eNorm_of_nonneg (hG0 w B y)
      _ = ∑ B, ENNReal.ofReal (clockWeight e.m T B) *
            ∫⁻ y, ∫⁻ w, ENNReal.ofReal (G w B y) ∂e.law
              ∂stateLaw (fun _ : Fin e.m => e.shift) B := by
        rw [lintegral_finsetSum]
        swap
        · exact fun B _ => ((hGm B).lintegral_prod_right'
            (ν := stateLaw (fun _ : Fin e.m => e.shift) B)).const_mul _
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap (hGm B).aemeasurable]
      _ ≤ ∑ B, ENNReal.ofReal (clockWeight e.m T B) *
            ENNReal.ofReal (∑ i ∈ F, K * copyT τ (e.closed B) i) := by
        refine Finset.sum_le_sum fun B _ => mul_le_mul_right ?_ _
        refine (lintegral_mono (g := fun _ =>
          ENNReal.ofReal (∑ i ∈ F, K * copyT τ (e.closed B) i)) fun y => ?_).trans
          (le_of_eq (by simp))
        have h1 : ∀ w, ENNReal.ofReal (G w B y) =
            ∑ i, ENNReal.ofReal (scatAlpha (e.state w B y) i) := fun w =>
          ENNReal.ofReal_sum_of_nonneg fun i _ => halpha0 _ i
        simp only [h1]
        rw [lintegral_finsetSum]
        swap
        · exact fun i _ => ((hmeas B i).comp (measurable_prodMk_right (y := y))).ennreal_ofReal
        refine (Finset.sum_le_sum fun i _ => key B y i).trans (le_of_eq ?_)
        rw [Finset.sum_ite_mem, Finset.univ_inter,
          ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hK0 (hT0 B i)]
      _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun B _ => mul_nonneg (hw0 B) (hR0 B)]
        exact Finset.sum_congr rfl fun B _ => (ENNReal.ofReal_mul (hw0 B)).symm
  have hsum : ∑ B, clockWeight e.m T B * ∑ i ∈ F, K * copyT τ (e.closed B) i =
      (F.card : ℝ) * (K * (τ + (1 - τ) * Real.exp (-T))) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : ∑ B : Finset (Fin e.m), clockWeight e.m T B * copyT τ (e.closed B) i =
        τ + (1 - τ) * Real.exp (-T) := terminal_clock e hn i T
    rw [← hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ => by ring
  have hcard : (F.card : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast terminal_card b m
  have htime : τ + (1 - τ) * Real.exp (-T) ≤ Real.exp (-T) + τ := by
    have := mul_nonneg hτ.le (Real.exp_pos (-T)).le
    nlinarith
  have htime0 : 0 ≤ τ + (1 - τ) * Real.exp (-T) :=
    add_nonneg hτ.le (mul_nonneg (by linarith) (Real.exp_pos _).le)
  have hfinal : e.mean G T ≤ (m : ℝ) ^ 2 * (K * (Real.exp (-T) + τ)) :=
    hmean.trans (hsum ▸ mul_le_mul hcard (mul_le_mul_of_nonneg_left htime hK0)
      (mul_nonneg hK0 htime0) (sq_nonneg _))
  change (((b * m : ℕ) : ℝ) ^ 2)⁻¹ * e.mean G T ≤ _
  refine (mul_le_mul_of_nonneg_left hfinal (inv_nonneg.2 (sq_nonneg _))).trans (le_of_eq ?_)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  rw [hKdef, hW]
  push_cast
  field_simp

/-- (44.5) [eq:A6] for the tile law of §44, with `C_st = 1`. -/
theorem edge_terminal {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {M E η a₀ Bch CΘ C₀ A τ T : ℝ}
    {P m n : ℕ} [NeZero P] [NeZero m] (hM : 1 < M) (hE : 0 ≤ E) (hE4 : E ≤ 4) (hη : η ≤ 1 / 2)
    (hP : IsPitch M P) {t : Tile P 1} {ν : Measure ℝ}
    (h : t.IsTileLaw (edgeTile M E η a₀ Bch CΘ C₀)) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ (edgeTile M E η a₀ Bch CΘ C₀).R) (hA : 0 < A) (hτ : 0 < τ)
    (hτT : τ ≤ Real.exp (-T)) (hn : 1 ≤ n) (hT : 0 ≤ T) :
    let e := tileRemoval χ (edgeTile M E η a₀ Bch CΘ C₀) A τ t ν m n
    ((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => ∑ i, scatAlpha (e.state w A y) i) T ≤
      Real.exp (-T + 2 * edgeScale M E) := by
  intro e
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM.le
  have hd : 0 ≤ M * (4 - |E|) := by
    rw [abs_of_nonneg hE]
    exact mul_nonneg (by linarith) (by linarith)
  have hu : 0 ≤ edgeU M E := add_nonneg hd (div_nonneg hlog (by positivity))
  have hPu : 0 ≤ edgeP M E := Real.rpow_nonneg hu _
  have hK : 0 ≤ edgeScale M E := add_nonneg hd hlog
  have h1 := tile_terminal (m := m) hχ h rfl hν hR hA hτ
    (hτT.trans (Real.exp_le_one_iff.2 (by linarith))) hn hT
  refine h1.trans ?_
  change 4 * Real.sqrt (Real.pi / 2) * ((P : ℝ) ^ 2)⁻¹ * Real.exp (-edgeP M E) ^ 2 *
    Real.exp (η * edgeP M E) * Real.sqrt M * (Real.exp (-T) + τ) ≤ _
  have hpΛ : Real.exp (-edgeP M E) ^ 2 * Real.exp (η * edgeP M E) ≤ 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    push_cast
    nlinarith
  have hs1 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM.le
  have hsM : Real.sqrt M ^ 2 = M := Real.sq_sqrt (by linarith)
  have hP98 : 98 * Real.sqrt M ≤ P := by
    have := (abs_le.1 hP.2).1
    linarith
  have hP0 : (0 : ℝ) < P := by linarith
  have hpitch : ((P : ℝ) ^ 2)⁻¹ * Real.sqrt M ≤ 1 / 9604 := by
    have h2 := pow_le_pow_left₀ (by positivity) hP98 2
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have hπ : Real.sqrt (Real.pi / 2) ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]
    linarith [Real.pi_le_four]
  have hfront : 4 * Real.sqrt (Real.pi / 2) * (((P : ℝ) ^ 2)⁻¹ * Real.sqrt M) ≤
      4 * 2 * (1 / 9604) :=
    mul_le_mul (by linarith) hpitch (by positivity) (by norm_num)
  calc _ = (4 * Real.sqrt (Real.pi / 2) * (((P : ℝ) ^ 2)⁻¹ * Real.sqrt M)) *
        (Real.exp (-edgeP M E) ^ 2 * Real.exp (η * edgeP M E)) * (Real.exp (-T) + τ) := by ring
    _ ≤ (4 * 2 * (1 / 9604)) * 1 * (2 * Real.exp (-T)) := by
        refine mul_le_mul (mul_le_mul hfront hpΛ (by positivity) (by norm_num)) (by linarith)
          (add_nonneg (Real.exp_pos _).le hτ.le) (by norm_num)
    _ ≤ Real.exp (-T) := by
        have := Real.exp_pos (-T)
        linarith
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

end AndersonEdge
