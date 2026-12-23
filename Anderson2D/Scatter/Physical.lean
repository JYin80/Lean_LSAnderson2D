module

public import Anderson2D.Scatter.Copies
public import Anderson2D.Model.Finite

/-!
# The physical closure step, §37.2.1

The Hamiltonian and the remaining absorption after a set of closed copies with real shifts, the
aggregate scattering matrix of the copy model, the physical form of the closure identity (37.4),
and almost sure invertibility for potentials with a joint density.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Transmission

section PhysicalStep

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- `Ĥ` after the closures `A` with shifts `σ_x y_{(x,k)}` (Section 37.2.1). -/
def physHam (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ) (A : Finset (Site N × Fin ncp))
    (y : Site N × Fin ncp → ℝ) : Matrix (Site N) (Site N) ℝ :=
  H + Matrix.diagonal fun x => ∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0

/-- The remaining strength `a_x = σ_x t_x`. -/
def physAbsorb (σ : Site N → ℝ) (τ : ℝ) (A : Finset (Site N × Fin ncp)) (x : Site N) : ℝ :=
  σ x * copyT τ A x

/-- The aggregate scattering matrix of the copy model after the closures `A` with shifts `y`. -/
def physCopyState (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ) (τ : ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (E : ℝ) :
    Matrix (Site N) (Site N) ℂ :=
  scatMatrix (physHam H σ A y) (physAbsorb σ τ A) E 0

omit [NeZero N] in
/-- Closing the copy `(i, k₀)` leaves `n_x` unchanged at every `x ≠ i`. -/
private theorem phys_openCount_of_ne {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : openCount (insert (i, k₀) A) x = openCount A x := by
  unfold openCount
  congr 1
  ext k
  simp [h]

omit [NeZero N] in
/-- Closing the open copy `(i, k₀)` lowers `n_i` by one. -/
private theorem phys_openCount_self {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (ha : (i, k₀) ∉ A) : openCount (insert (i, k₀) A) i + 1 = openCount A i := by
  unfold openCount
  have h : (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ insert (i, k₀) A) =
      (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ A).erase k₀ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
      Prod.mk.injEq, true_and]
    tauto
  rw [h]
  exact Finset.card_erase_add_one (by simpa using ha)

omit [NeZero N] in
/-- `t_x` is unchanged at `x ≠ i` by the closure of `(i, k₀)`. -/
private theorem phys_copyT_of_ne {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : copyT τ (insert (i, k₀) A) x = copyT τ A x := by
  unfold copyT
  rw [phys_openCount_of_ne k₀ h]

omit [NeZero N] in
/-- `t_i` drops by `β` at the closure of the open copy `(i, k₀)`. -/
private theorem phys_copyT_self {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N}
    {k₀ : Fin ncp} (ha : (i, k₀) ∉ A) :
    copyT τ (insert (i, k₀) A) i = copyT τ A i - copyBeta τ ncp := by
  unfold copyT
  have h : (openCount A i : ℝ) = (openCount (insert (i, k₀) A) i : ℝ) + 1 := by
    exact_mod_cast (phys_openCount_self ha).symm
  rw [h]
  ring

omit [NeZero N] in
/-- The shift sum at `x` gains the term `σ_i y_{(i,k₀)}` exactly at `x = i`. -/
private theorem phys_shift_insert {σ : Site N → ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N}
    {k₀ : Fin ncp} (ha : (i, k₀) ∉ A) (y : Site N × Fin ncp → ℝ) (x : Site N) :
    (∑ k, if (x, k) ∈ insert (i, k₀) A then σ x * y (x, k) else 0) =
      (∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0) +
        if x = i then σ i * y (i, k₀) else 0 := by
  have hk : ∀ k : Fin ncp, (if (x, k) ∈ insert (i, k₀) A then σ x * y (x, k) else 0) =
      (if (x, k) ∈ A then σ x * y (x, k) else 0) +
        if k = k₀ then (if x = i then σ x * y (x, k) else 0) else 0 := by
    intro k
    by_cases hx : x = i
    · subst hx
      by_cases hkk : k = k₀
      · subst hkk
        simp [ha]
      · simp [hkk]
    · simp [hx]
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  by_cases hx : x = i
  · subst hx; simp
  · simp [hx]

omit [NeZero N] in
/-- The argument after the closure of `(i, k₀)` is the argument before it plus `w e_i e_iᵀ`,
`w = σ_i y + iσ_iβ`: the removal of the strength `σ_iβ` and the shift at `i`
(Section 37.2.1, below (37.4)). -/
private theorem phys_scatArg_insert {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (y : Site N × Fin ncp → ℝ) (E : ℝ) :
    scatArg (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A)) E 0 =
      scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 +
        ((σ i : ℂ) * (y (i, k₀) : ℂ) + (σ i : ℂ) * (copyBeta τ ncp : ℂ) * Complex.I) •
          Matrix.diagonal (fun x => if x = i then (1 : ℂ) else 0) := by
  ext x x'
  by_cases hxx : x = x'
  · subst hxx
    simp only [scatArg, physHam, physAbsorb, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      phys_shift_insert (σ := σ) ha y x]
    by_cases hx : x = i
    · subst hx
      rw [phys_copyT_self ha]
      simp only [ite_true]
      push_cast
      ring
    · rw [phys_copyT_of_ne k₀ hx]
      simp only [hx, ite_false]
      push_cast
      ring
  · simp [scatArg, physHam, hxx]

/-- The entries of `S − I = 2i U G U`. -/
private theorem phys_scatMatrix_sub_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (k l : Site N) :
    (scatMatrix H a E 0 - 1) k l = 2 * Complex.I * ((Real.sqrt (a k) : ℝ) : ℂ) *
      scatResolvent H a E 0 k l * ((Real.sqrt (a l) : ℝ) : ℂ) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- The entries of `S = I + 2i U G U`. -/
private theorem phys_scatMatrix_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (k l : Site N) :
    scatMatrix H a E 0 k l = (1 : Matrix (Site N) (Site N) ℂ) k l +
      2 * Complex.I * ((Real.sqrt (a k) : ℝ) : ℂ) * scatResolvent H a E 0 k l *
        ((Real.sqrt (a l) : ℝ) : ℂ) := by
  rw [← phys_scatMatrix_sub_one, Matrix.sub_apply]
  ring

/-- The phase identity below (37.4), `1 − (1 + 2ib_0G_ii)z = −2ib_0(1 + wG_ii)/(y_0 − ib_0)`
in units of `σ_i`, and the resulting form `γ = iw/(2b_0(1 + wG_ii))` of `γ = z/(1 − bz)`. -/
private theorem phys_gamma (s β y g : ℂ) (hy : y - β * Complex.I ≠ 0)
    (hd : 1 - (y + β * Complex.I) / (y - β * Complex.I) * (1 + 2 * Complex.I * (s * β) * g) ≠ 0) :
    1 + (s * y + s * β * Complex.I) * g ≠ 0 ∧
      4 * (s * β) * closeGamma (1 + 2 * Complex.I * (s * β) * g)
          ((y + β * Complex.I) / (y - β * Complex.I)) * (1 + (s * y + s * β * Complex.I) * g) =
        2 * Complex.I * (s * y + s * β * Complex.I) := by
  have hz : (y + β * Complex.I) / (y - β * Complex.I) * (y - β * Complex.I) =
      y + β * Complex.I := div_mul_cancel₀ _ hy
  have hkey : (1 - (y + β * Complex.I) / (y - β * Complex.I) *
      (1 + 2 * Complex.I * (s * β) * g)) * (y - β * Complex.I) =
      -2 * Complex.I * β * (1 + (s * y + s * β * Complex.I) * g) := by
    linear_combination (-(1 + 2 * Complex.I * (s * β) * g)) * hz
  have hw : 1 + (s * y + s * β * Complex.I) * g ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hkey
    exact mul_ne_zero hd hy hkey
  refine ⟨hw, ?_⟩
  have hd' : 1 - (1 + 2 * Complex.I * (s * β) * g) * ((y + β * Complex.I) / (y - β * Complex.I))
      ≠ 0 := by rwa [mul_comm]
  unfold closeGamma
  set z := (y + β * Complex.I) / (y - β * Complex.I) with hzdef
  set D := 1 - (1 + 2 * Complex.I * (s * β) * g) * z with hDdef
  set W := 1 + (s * y + s * β * Complex.I) * g with hWdef
  have hDK : D * (y - β * Complex.I) = -2 * Complex.I * β * W := by
    rw [← hkey, hDdef]; ring
  have hγK : z / D * (-2 * Complex.I * β * W) = y + β * Complex.I := by
    rw [← hDK, ← mul_assoc, div_mul_cancel₀ _ hd', hz]
  linear_combination (2 * Complex.I * s) * hγK + (4 * s * β * (z / D) * W) * Complex.I_mul_I

/-- The physical identity of (37.4): removing strength `σ_iβ` and adding the shift
`σ_i y` is the aggregate update with `p = p_i` and `γ = z/(1 − bz)`. -/
theorem physCopyState_insert {H : Matrix (Site N) (Site N) ℝ}
    {σ : Site N → ℝ} {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (hσi : 0 < σ i)
    (ha : (i, k₀) ∉ A) (y : Site N × Fin ncp → ℝ) (E : ℝ)
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det)
    (hd : 1 - closePhase (copyBeta τ ncp) (y (i, k₀)) *
      (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i) ≠ 0) :
    IsUnit (scatArg (physHam H σ (insert (i, k₀) A) y)
        (physAbsorb σ τ (insert (i, k₀) A)) E 0).det ∧
      physCopyState H σ τ (insert (i, k₀) A) y E =
        1 + closeAggregate (physCopyState H σ τ A y E) (copyP τ A i) i
          (closeGamma (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i)
            (closePhase (copyBeta τ ncp) (y (i, k₀)))) := by
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have ht : 0 < copyT τ A i := by
    have := mul_nonneg hβ.le (Nat.cast_nonneg (α := ℝ) (openCount A i))
    unfold copyT; linarith
  -- the strengths before and after the closure
  have hai : 0 < physAbsorb σ τ A i := mul_pos hσi ht
  have hpa : copyP τ A i * physAbsorb σ τ A i = σ i * copyBeta τ ncp := by
    unfold copyP physAbsorb; field_simp
  have ha'i : physAbsorb σ τ (insert (i, k₀) A) i = physAbsorb σ τ A i * (1 - copyP τ A i) := by
    unfold physAbsorb copyP; rw [phys_copyT_self ha]; field_simp
  have hsq : ∀ k, Real.sqrt (physAbsorb σ τ (insert (i, k₀) A) k) =
      (if k = i then Real.sqrt (1 - copyP τ A i) else 1) * Real.sqrt (physAbsorb σ τ A k) := by
    intro k
    by_cases hk : k = i
    · subst hk
      rw [ha'i, Real.sqrt_mul hai.le, mul_comm]
      simp
    · simp only [hk, ite_false, one_mul]
      unfold physAbsorb
      rw [phys_copyT_of_ne k₀ hk]
  have hu : ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) * ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ)
      = (physAbsorb σ τ A i : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hai.le]
  have hpa' : (copyP τ A i : ℂ) * (physAbsorb σ τ A i : ℂ) = (σ i : ℂ) * (copyBeta τ ncp : ℂ) := by
    exact_mod_cast hpa
  -- the resolvent before the closure
  set M := scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 with hMdef
  set G := M⁻¹ with hGdef
  have hMG : M * G = 1 := Matrix.mul_nonsing_inv M hinv
  set g := G i i with hgdef
  have hB : ∀ k l, (physCopyState H σ τ A y E - 1) k l = 2 * Complex.I *
      ((Real.sqrt (physAbsorb σ τ A k) : ℝ) : ℂ) * G k l *
        ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ) := by
    intro k l
    rw [physCopyState, phys_scatMatrix_sub_one, scatResolvent_eq]
  have hb : 1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i =
      1 + 2 * Complex.I * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * g := by
    rw [hB]
    linear_combination (2 * Complex.I * g * (copyP τ A i : ℂ)) * hu + (2 * Complex.I * g) * hpa'
  have hy : ((y (i, k₀) : ℝ) : ℂ) - (copyBeta τ ncp : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  rw [hb] at hd ⊢
  obtain ⟨hw, hγ⟩ := phys_gamma (σ i : ℂ) (copyBeta τ ncp : ℂ) (y (i, k₀) : ℂ) g hy hd
  -- the resolvent after the closure, by the rank-one formula
  set w : ℂ := (σ i : ℂ) * (y (i, k₀) : ℂ) + (σ i : ℂ) * (copyBeta τ ncp : ℂ) * Complex.I
    with hwdef
  set c : ℂ := w / (1 + w * g) with hcdef
  set P : Matrix (Site N) (Site N) ℂ := Matrix.diagonal (fun x => if x = i then (1 : ℂ) else 0)
    with hPdef
  have hPG : ∀ X : Matrix (Site N) (Site N) ℂ, ∀ k l, (P * X) k l = if k = i then X k l else 0 := by
    intro X k l
    rw [hPdef, Matrix.diagonal_mul]
    split_ifs <;> simp
  have hGPG : ∀ k l, (G * (P * G)) k l = G k i * G i l := by
    intro k l
    rw [Matrix.mul_apply]
    simp only [hPG, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  have hPGPG : P * (G * (P * G)) = g • (P * G) := by
    ext k l
    rw [hPG, hGPG, Matrix.smul_apply, hPG, smul_eq_mul]
    split_ifs with hk
    · subst hk; rfl
    · simp
  have hc : w - c - w * c * g = 0 := by
    rw [hcdef]; field_simp; ring
  set G' := G - c • (G * (P * G)) with hG'def
  have hM'G' : scatArg (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A)) E 0 *
      G' = 1 := by
    rw [phys_scatArg_insert ha y E, ← hMdef, ← hwdef, ← hPdef, hG'def]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.mul_assoc M G (P * G), hMG, Matrix.one_mul, hPGPG]
    calc _ = 1 + (w - c - w * c * g) • (P * G) := by module
      _ = 1 := by rw [hc, zero_smul, add_zero]
  have hres : scatResolvent (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A))
      E 0 = G' := by
    rw [scatResolvent_eq]; exact Matrix.inv_eq_right_inv hM'G'
  have hG' : ∀ k l, G' k l = G k l - c * G k i * G i l := by
    intro k l
    rw [hG'def, Matrix.sub_apply, Matrix.smul_apply, hGPG, smul_eq_mul]
    ring
  refine ⟨Matrix.isUnit_det_of_right_inverse hM'G', ?_⟩
  -- the entries of the state after the closure
  set γ := closeGamma (1 + 2 * Complex.I * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * g)
    (closePhase (copyBeta τ ncp) (y (i, k₀))) with hγdef
  have hcγ : 2 * Complex.I * c = 4 * (copyP τ A i : ℂ) * γ *
      (((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) *
        ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ)) := by
    refine mul_right_cancel₀ hw ?_
    rw [hu, hcdef, mul_div_assoc', div_mul_cancel₀ _ hw]
    have h1 : 4 * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * γ * (1 + w * g) = 2 * Complex.I * w := hγ
    linear_combination (-1 : ℂ) * h1 + (-(4 * γ * (1 + w * g))) * hpa'
  ext k l
  rw [physCopyState, phys_scatMatrix_apply, hres, hG', Matrix.add_apply]
  simp only [closeAggregate]
  rw [hB, hB, hB, hsq k, hsq l, Complex.ofReal_mul, Complex.ofReal_mul]
  generalize ((if k = i then Real.sqrt (1 - copyP τ A i) else 1 : ℝ) : ℂ) = Ek
  generalize ((if l = i then Real.sqrt (1 - copyP τ A i) else 1 : ℝ) : ℂ) = El
  generalize ((Real.sqrt (physAbsorb σ τ A k) : ℝ) : ℂ) = uk at hcγ ⊢
  linear_combination (-(Ek * El * uk * G k i * G i l * ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ)))
      * hcγ + (-(4 * (copyP τ A i : ℂ) * γ * Ek * El * uk * G k i * G i l *
        ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ) *
        (((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) * ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ))))
      * Complex.I_mul_I

/-- Almost sure invertibility for potentials with a joint density, after any fixed closures
(Section 37.2.1). -/
theorem scatArg_ae_isUnit (H₀ : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    {μ : Measure (Site N → ℝ)} (hμ : μ ≪ volume) :
    ∀ᵐ v ∂μ, IsUnit (scatArg (H₀ + Matrix.diagonal v) a E 0).det := by
  refine hμ.ae_le (ae_iff.2 ?_)
  have h := finite_volume_det_eq_zero (H₀.map (fun t => (t : ℂ)) - (E : ℂ) • 1 -
    Complex.I • Matrix.diagonal (fun x => ((a x : ℝ) : ℂ))) (c := 1) one_ne_zero
  refine measure_mono_null ?_ h
  intro v hv
  simp only [Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not] at hv ⊢
  rw [← hv]
  congr 1
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [scatArg]; ring
  · simp [scatArg, hxy]

end PhysicalStep

end Anderson2D.Transmission
