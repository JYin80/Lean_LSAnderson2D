module

public import AndersonEdge.Cuts.Sign
public import AndersonEdge.Removal.Masked
public import Anderson2D.Comparison.ProbedEntry

/-!
# Removal of the two probes

§59.3 [sub:gaussian-3]: the half moment of the scattering entry between two probes as a lower
integral, the bound (59.7) [eq:C39] of the inverse on the reference side, and the sign of the energy
on an even side.
-/

@[expose] public section

open MeasureTheory Matrix
open Anderson2D.Transmission Anderson2D.Sampling

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The entries of the inverse of a measurable family of matrices are measurable. -/
private theorem probeGreen_meas_inv {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    {F : α → Matrix ι ι ℂ} (hF : ∀ x y, Measurable fun r => F r x y) (i j : ι) :
    Measurable fun r => (F r)⁻¹ i j := by
  have hdet : ∀ G : α → Matrix ι ι ℂ, (∀ x y, Measurable fun r => G r x y) →
      Measurable fun r => (G r).det := fun G hG => by
    simp only [det_apply']
    exact Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun k _ => hG _ _)
  have e : (fun r => (F r)⁻¹ i j) =
      fun r => ((F r).det)⁻¹ * ((F r).updateRow j (Pi.single i 1)).det := by
    funext r
    rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  rw [e]
  refine (hdet F hF).inv.mul (hdet _ fun x y => ?_)
  rcases eq_or_ne x j with rfl | h
  · simp only [updateRow_self]
    exact measurable_const
  · simp only [updateRow_ne h]
    exact hF x y

omit [NeZero l] in
/-- The strengths of the probes are nonnegative. -/
private theorem probeGreen_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (F : Finset (Site l)) (x : Site l) :
    0 ≤ probeStr γ F x := by
  unfold probeStr
  split_ifs
  exacts [hγ, le_rfl]

omit [NeZero l] in
/-- The strengths of two probes in the notation of the library. -/
private theorem probeGreen_vec (γ : ℝ) (i j : Site l) :
    Anderson2D.Comparison.probeVec i j γ = probeStr γ {i, j} := by
  funext x
  simp only [Anderson2D.Comparison.probeVec, probeStr, Finset.mem_insert, Finset.mem_singleton]

/-- The matrix with real potential on the torus is symmetric. -/
private theorem probeGreen_symm (v : Site l → ℝ) : (torusHam l v)ᵀ = torusHam l v := by
  ext x y
  have h : ∀ e : Site l, (x = y + e) = (y = x - e) := fun e =>
    propext (eq_comm.trans eq_sub_iff_add_eq.symm)
  have h' : ∀ e : Site l, (x = y - e) = (y = x + e) := fun e =>
    propext (eq_sub_iff_add_eq.trans eq_comm)
  simp only [torusHam, transpose_apply, Matrix.add_apply, Matrix.map_apply, Anderson2D.hopping,
    of_apply, h, h', diagonal_apply]
  congr 1
  · refine congrArg Complex.re ?_
    ring
  · by_cases hxy : x = y
    · subst hxy; rfl
    · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]

/-- The measured entry of two probes, §59.3 [sub:gaussian-3]: its half moment is finite, and the
lower integral of the ratio `2iγF_{ij}/det(1 − iγF)` is the integral of the scattering entry. -/
theorem probe_half {M E γ : ℝ} (hM : 0 < M) (hγ : 0 ≤ γ) {i j : Site l} (hij : i ≠ j) :
    Integrable (fun g : Site l → ℝ => ‖scatMatrix (torusHam l fun x => g x / √M)
        (probeStr γ {i, j}) E 0 i j‖ ^ (1 / 2 : ℝ)) (noiseLaw l) ∧
      ∫⁻ g, ENNReal.ofReal (‖probedEntry M E γ i j g‖ ^ (1 / 2 : ℝ)) ∂noiseLaw l =
        ENNReal.ofReal (∫ g, ‖scatMatrix (torusHam l fun x => g x / √M) (probeStr γ {i, j}) E 0
          i j‖ ^ (1 / 2 : ℝ) ∂noiseLaw l) := by
  have hprob : IsProbabilityMeasure (noiseLaw l) := by unfold noiseLaw; infer_instance
  set a := probeStr γ ({i, j} : Finset (Site l)) with ha
  set f : (Site l → ℝ) → ℝ := fun g =>
    ‖scatMatrix (torusHam l fun x => g x / √M) a E 0 i j‖ ^ (1 / 2 : ℝ) with hf
  have hres : ∀ x y, Measurable fun g : Site l → ℝ =>
      scatResolvent (torusHam l fun x => g x / √M) a E 0 x y := fun x y => by
    refine probeGreen_meas_inv (F := fun g : Site l → ℝ =>
      scatArg (torusHam l fun x => g x / √M) a E 0) (fun x y => ?_) x y
    simp only [scatArg, Matrix.sub_apply, Matrix.map_apply, torusHam, Matrix.add_apply]
    refine ((Complex.measurable_ofReal.comp (measurable_const.add ?_)).sub measurable_const).sub
      measurable_const |>.sub measurable_const
    by_cases h : x = y
    · subst h
      simp only [diagonal_apply_eq]
      exact (measurable_pi_apply x).div_const _
    · simp only [diagonal_apply_ne _ h]
      exact measurable_const
  have hm : Measurable f := by
    refine Measurable.pow_const (Measurable.norm ?_) _
    simp only [scatMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, smul_eq_mul]
    exact measurable_const.add (measurable_const.mul ((measurable_const.mul (hres i j)).mul
      measurable_const))
  have h0 : ∀ g, 0 ≤ f g := fun g => Real.rpow_nonneg (norm_nonneg _) _
  -- the entry is at most one: the matrix is unitary, or its off-diagonal part vanishes
  have h1 : ∀ g, f g ≤ 1 := fun g => by
    refine Real.rpow_le_one (norm_nonneg _) ?_ (by norm_num)
    by_cases hu : IsUnit (scatArg (torusHam l fun x => g x / √M) a E 0).det
    · exact entry_norm_bound_of_unitary (scatMatrix_mem_unitaryGroup (probeGreen_symm _)
        (probeGreen_nonneg hγ _) E hu) i j
    · have h2 : scatResolvent (torusHam l fun x => g x / √M) a E 0 = 0 := by
        rw [scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hu]
      simp [scatMatrix, h2, Matrix.one_apply_ne hij]
  have hi : Integrable f (noiseLaw l) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_of_nonneg (h0 g)]; exact h1 g)
  refine ⟨hi, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall h0)]
  have hae := Anderson2D.Comparison.probedEntry_eq M E γ hM hγ l i j hij
  rw [probeGreen_vec, ← ha] at hae
  exact lintegral_congr_ae (hae.mono fun g hg =>
    congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ (1 / 2 : ℝ))) hg)

/-- **(59.7) [eq:C39]** at `B₀ = 100`, for one pair of sites: the removal of the probes of strength
`N^{−2}`. The constant does not depend on the energy. -/
theorem green_of_probe : ∃ C : ℝ, 0 < C ∧ ∀ M E C₂ : ℝ, 0 < M → 0 ≤ C₂ →
    ∀ (N : ℕ) [NeZero N], M ≤ N → ∀ i j : Site N, i ≠ j →
      ∫ g, ‖scatMatrix (torusHam N fun x => g x / √M) (probeStr ((N : ℝ) ^ (-2 : ℝ)) {i, j})
        E 0 i j‖ ^ (1 / 2 : ℝ) ∂noiseLaw N ≤ C₂ * (N : ℝ) ^ (-(100 + 1) : ℝ) →
      greenMoment M E (1 / 8) j i ≤
        ENNReal.ofReal (C * C₂ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-25 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := probe_removal
  refine ⟨C * 2 ^ (3 / 4 : ℝ), by positivity, fun M E C₂ hM hC₂ N _ hMN i j hij hS => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hN : (0 : ℝ) < N := by linarith
  have hγ : (0 : ℝ) ≤ (N : ℝ) ^ (-2 : ℝ) := by positivity
  refine (h M E hM N i j (C₂ * (N : ℝ) ^ (-(100 + 1) : ℝ)) (by positivity)
    ((probe_half hM hγ hij).2.trans_le (ENNReal.ofReal_le_ofReal hS))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 : (N : ℝ) ^ (-(2 / 3 : ℝ)) * M ^ (1 / 6 : ℝ) ≤ 1 := by
    calc (N : ℝ) ^ (-(2 / 3 : ℝ)) * M ^ (1 / 6 : ℝ) ≤
          (N : ℝ) ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ (1 / 6 : ℝ) := by gcongr
      _ = (N : ℝ) ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_add hN]; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have h2 : (C₂ * (N : ℝ) ^ (-(100 + 1) : ℝ)) ^ (1 / 4 : ℝ) =
      C₂ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(101 / 4) : ℝ) := by
    rw [Real.mul_rpow hC₂ (by positivity), ← Real.rpow_mul hN.le]
    norm_num
  have h3 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(101 / 4) : ℝ) = (N : ℝ) ^ (-25 : ℝ) := by
    rw [← Real.rpow_add hN]; norm_num
  rw [h2]
  calc C * (N : ℝ) ^ (1 / 4 : ℝ) * (C₂ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(101 / 4) : ℝ)) *
        (1 + (N : ℝ) ^ (-(2 / 3 : ℝ)) * M ^ (1 / 6 : ℝ)) ^ (3 / 4 : ℝ)
      ≤ C * (N : ℝ) ^ (1 / 4 : ℝ) * (C₂ ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(101 / 4) : ℝ)) *
        2 ^ (3 / 4 : ℝ) := by
        gcongr
        linarith
    _ = C * 2 ^ (3 / 4 : ℝ) * C₂ ^ (1 / 4 : ℝ) *
        ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(101 / 4) : ℝ)) := by ring
    _ = _ := by rw [h3]

/-- On an even side the moments of the inverse at the energies `E` and `−E` are equal, by the
alternating sign and the symmetry of the Gaussian law, §59.3 [sub:gaussian-3]. -/
theorem greenMoment_neg (hl : Even l) {M : ℝ} (hM : 0 < M) (E s : ℝ) (x y : Site l) :
    greenMoment M (-E) s x y = greenMoment M E s x y := by
  obtain ⟨sn, hsn, hK⟩ := torusK_even hl
  set lam : ℝ := (√M)⁻¹ with hlam
  have hlam0 : 0 < lam := inv_pos.2 (Real.sqrt_pos.2 hM)
  have hinv : invDisorder lam = M := by
    rw [invDisorder, hlam, inv_pow, Real.sq_sqrt hM.le, inv_inv]
  set D : Matrix (Site l) (Site l) ℂ := diagonal fun z => (sn z : ℂ) with hD
  have hsq : ∀ z, (sn z : ℂ) * sn z = 1 := fun z => by
    rcases hsn z with h | h <;> rw [h] <;> norm_num
  have hDD : D * D = 1 := by
    rw [hD, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext hsq)
  have hDinv : D⁻¹ = D := inv_eq_right_inv hDD
  have hP : ∀ V : Site l → ℝ, pencil M (-E) (fun z => -1 * V z) =
      -(D * pencil M E V * D) := fun V => by
    ext z w
    have h1 := hK lam 1 E V z w
    have h2 := torusK_eq_pencil (l := l) (sg := -1) (Or.inr rfl) hlam0 1 (-E) V
    have h3 := torusK_eq_pencil (l := l) (sg := 1) (Or.inl rfl) hlam0 1 E V
    rw [show (-1 : ℝ) * -E = E by ring] at h2
    rw [one_mul] at h3
    rw [h2, h3, hinv] at h1
    simp only [one_mul, Matrix.smul_apply, smul_eq_mul] at h1
    rw [Matrix.neg_apply, hD, mul_diagonal, diagonal_mul]
    push_cast at h1
    linear_combination h1
  have hn : ∀ V : Site l → ℝ, ‖(pencil M (-E) fun z => -1 * V z)⁻¹ y x‖ =
      ‖(pencil M E V)⁻¹ y x‖ := fun V => by
    have h1 : ∀ z, ‖(sn z : ℂ)‖ = 1 := fun z => by
      rcases hsn z with h | h <;> rw [h] <;> norm_num
    have h2 : (-(D * pencil M E V * D))⁻¹ = -(D * (pencil M E V)⁻¹ * D) := by
      have h3 : (-D)⁻¹ = -D := inv_eq_right_inv (by rw [neg_mul_neg, hDD])
      rw [← Matrix.mul_neg, Matrix.mul_inv_rev, Matrix.mul_inv_rev, h3, hDinv, Matrix.neg_mul,
        Matrix.mul_assoc]
    rw [hP, h2, Matrix.neg_apply, norm_neg, hD, mul_diagonal, diagonal_mul, norm_mul, norm_mul, h1,
      h1, one_mul, mul_one]
  have hmp := noiseLaw_sign (l := l) (sg := -1) (Or.inr rfl)
  have hemb : MeasurableEmbedding fun (V : Site l → ℝ) z => -1 * V z := by
    have h1 : (fun (V : Site l → ℝ) z => -1 * V z) = ⇑(MeasurableEquiv.neg (Site l → ℝ)) := by
      funext V z
      simp
    rw [h1]
    exact MeasurableEquiv.measurableEmbedding _
  have h1 := hmp.lintegral_comp_emb hemb fun g : Site l → ℝ =>
    ENNReal.ofReal (‖(pencil M (-E) g)⁻¹ y x‖ ^ s)
  simp only [hn] at h1
  exact h1.symm

end AndersonEdge
