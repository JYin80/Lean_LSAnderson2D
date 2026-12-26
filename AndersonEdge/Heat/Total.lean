module

public import AndersonEdge.Cuts.Operator
public import AndersonEdge.Cuts.Sign
public import AndersonEdge.Plane.Total

/-!
# The scaled mean spectral measure

The measure `μ_h` of §9 [density] in the linear coordinate `h⁻²(B_h - sg E)`, for the plane and for
a torus and for both signs of the energy, written as a functional of the test, and the heat trace.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The linear coordinate `h⁻²(B_h - sg E)` of §9 [density]. -/
def edgeCoord (sg h E : ℝ) : ℝ := invDisorder h * (shiftedEdge h - sg * E)

/-- `∫ f dμ_h` of §9 [density]: `h⁻²` times the mean spectral measure per site, in the linear
coordinate; on a torus the mean count per unit scaled area. -/
def edgeTotal (X : Space) (sg h : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (invDisorder h) * X.total (invDisorder h) Set.univ fun E => f (edgeCoord sg h E)

/-- The heat trace `Z_h(t) = ∫ e^{-tv} μ_h(dv)` per unit scaled area, §9.1 [ss:density:1]. -/
def heatTrace (X : Space) (sg h t : ℝ) : ℝ≥0∞ :=
  edgeTotal X sg h fun v => ENNReal.ofReal (Real.exp (-(t * v)))

/-- The disorder parameter `h⁻²` is positive, (2.1) [eq:shift]. -/
private theorem total_disorder {h : ℝ} (hh : 0 < h) : 0 < invDisorder h := by
  unfold invDisorder; positivity

/-- The linear coordinate of §9 [density] is continuous. -/
private theorem total_coord_continuous (sg h : ℝ) : Continuous (edgeCoord sg h) := by
  unfold edgeCoord; fun_prop

/-- The sum of `f` over the eigenvalues, with multiplicity, in any orthonormal frame of
eigenvectors, §9 [density]. -/
private theorem total_eigen_sum {n : Type*} [Fintype n] [DecidableEq n] {K W : Matrix n n ℂ}
    (hK : K.IsHermitian) (hW : W.conjTranspose * W = 1) {d : n → ℝ}
    (hKW : K * W = W * Matrix.diagonal fun j => (d j : ℂ)) (f : ℝ → ℝ≥0∞) :
    ∑ i, f (hK.eigenvalues i) = ∑ i, f (d i) := by
  have hW' : W * W.conjTranspose = 1 := mul_eq_one_comm.1 hW
  have hK' : K = W * (Matrix.diagonal (fun j => (d j : ℂ)) * W.conjTranspose) := by
    rw [← Matrix.mul_assoc, ← hKW, Matrix.mul_assoc, hW', Matrix.mul_one]
  have hc : K.charpoly = (Matrix.diagonal fun j => (d j : ℂ)).charpoly := by
    rw [hK', Matrix.charpoly_mul_comm, Matrix.mul_assoc, hW, Matrix.mul_one]
  have hr := hK.roots_charpoly_eq_eigenvalues
  have h0 : ∏ j, (Polynomial.X - Polynomial.C (d j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => Polynomial.X_sub_C_ne_zero _
  rw [hc, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _ h0] at hr
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
  have hm := congrArg (fun s : Multiset ℂ => (s.map fun z => f z.re).sum) hr
  simpa [Multiset.map_map] using hm.symm

/-- An eigenframe of `H(ω)` is an eigenframe of the matrix `K` at the reflected sample `sg ω`, with
the eigenvalues in the linear coordinate of §9 [density]. -/
private theorem total_frame_torusK {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {ω v : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    (hU : hamiltonian (invDisorder h) ω * U = U * Matrix.diagonal fun j => (v j : ℂ)) :
    (torusK sg h (h ^ 2)⁻¹ (shiftedEdge h) fun x => sg * ω x) * U =
      U * Matrix.diagonal fun j => (edgeCoord sg h (v j) : ℂ) := by
  have hs : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hs' : (sg : ℂ) * sg = 1 := by exact_mod_cast hs
  have hB : shiftedEdge h = sg * (sg * shiftedEdge h) := by rw [← mul_assoc, hs, one_mul]
  have hω : (fun x => sg * (sg * ω x)) = ω := by
    funext x
    rw [← mul_assoc, hs, one_mul]
  rw [hB, torusK_eq_pencil hsg hh, hω, pencil, Matrix.smul_mul, Matrix.sub_mul, hU,
    Matrix.smul_mul, Matrix.one_mul]
  ext x j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, smul_eq_mul, edgeCoord,
    invDisorder]
  push_cast
  linear_combination ((h : ℂ) ^ 2)⁻¹ * U x j * shiftedEdge h * hs'

/-- The functional is the integral against a measure `μ_h` of mass at most `h⁻²` without atoms,
§9 [density]. -/
theorem edgeTotal_measure (X : Space) {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) :
    ∃ μ : Measure ℝ, (∀ f : ℝ → ℝ≥0∞, Measurable f → edgeTotal X sg h f = ∫⁻ v, f v ∂μ) ∧
      μ Set.univ ≤ ENNReal.ofReal (invDisorder h) ∧ μ ≪ volume := by
  have hM : 0 < invDisorder h := total_disorder hh
  obtain ⟨ρ, hρ, -, hX⟩ := X.exists_density hM
  have hc := (total_coord_continuous sg h).measurable
  refine ⟨ENNReal.ofReal (invDisorder h) • (volume.withDensity ρ).map (edgeCoord sg h),
    fun f hf => ?_, ?_, ?_⟩
  · have h0 := hX _ _ MeasurableSet.univ (hf.comp hc)
    have h1 := lintegral_withDensity_eq_lintegral_mul volume hρ (hf.comp hc)
    simp only [Function.comp_def] at h0 h1
    have h2 : ∫⁻ e, f (edgeCoord sg h e) * ρ e = ∫⁻ e, (ρ * fun x => f (edgeCoord sg h x)) e :=
      lintegral_congr fun e => by rw [Pi.mul_apply, mul_comm]
    rw [edgeTotal, h0, lintegral_smul_measure, lintegral_map hf hc, h1, Measure.restrict_univ,
      smul_eq_mul, h2]
  · have h1 := X.total_le_one (invDisorder h) Set.univ
    rw [hX _ _ MeasurableSet.univ measurable_const, Measure.restrict_univ] at h1
    simp only [one_mul] at h1
    rw [smul_apply, Measure.map_apply hc MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
    exact mul_le_of_le_one_right' h1
  · refine Measure.AbsolutelyContinuous.smul_left
      (Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_) _
    rw [Measure.map_apply hc hs]
    refine withDensity_absolutelyContinuous _ _ ?_
    have hsq : sg ≠ 0 := by rcases hsg with rfl | rfl <;> norm_num
    have e1 : edgeCoord sg h ⁻¹' s = (fun x => x * (-(invDisorder h * sg))) ⁻¹'
        ((fun x => x + invDisorder h * shiftedEdge h) ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, edgeCoord]
      rw [show invDisorder h * (shiftedEdge h - sg * x) =
        x * -(invDisorder h * sg) + invDisorder h * shiftedEdge h by ring]
    rw [e1, Real.volume_preimage_mul_right (neg_ne_zero.2 (mul_ne_zero hM.ne' hsq)),
      measure_preimage_add_right, h0, mul_zero]

/-- On a torus the functional is the mean of the sum of `f` over the eigenvalues of
`h⁻²(B_h - H)`, with multiplicity, per unit scaled area. For `sg = -1` the potential is reflected,
§9 [density]. -/
theorem edgeTotal_torus {l : ℕ} (hl : 0 < l) {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    haveI : NeZero l := ⟨hl.ne'⟩
    edgeTotal (Space.torus l hl) sg h f = ENNReal.ofReal (((l * h) ^ 2)⁻¹) *
      ∫⁻ V, ∑ i, f ((torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V).eigenvalues i)
        ∂noiseLaw l := by
  have : NeZero l := ⟨hl.ne'⟩
  have hM : 0 < invDisorder h := total_disorder hh
  have hs : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  -- The reflected sample `sg ω` turns the levels of `H(ω)` into the eigenvalues of `K`.
  have hsum : ∀ᵐ ω ∂noiseLaw l, torusSum (invDisorder h) Set.univ
      (fun e _ => f (edgeCoord sg h e)) ω = ∑ i, f ((torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹
        (shiftedEdge h) fun x => sg * ω x).eigenvalues i) := by
    filter_upwards [Anderson2D.ae_exists_simpleFrame (l := l) hM] with ω ⟨v, U, hvU⟩
    have hF : simpleFrame (invDisorder h) ω v U := hvU
    rw [torusSum_eq_frame hF Set.univ fun _ _ _ _ => rfl,
      total_eigen_sum _ hF.2.1 (total_frame_torusK hsg hh hF.2.2) f]
    exact Finset.sum_congr rfl fun j _ => ite_eq_left (Set.mem_univ _)
  have hemb : MeasurableEmbedding fun (V : Site l → ℝ) x => sg * V x := by
    have hm : Measurable fun (V : Site l → ℝ) x => sg * V x := by fun_prop
    have hi : Function.LeftInverse (fun (V : Site l → ℝ) x => sg * V x)
        fun (V : Site l → ℝ) x => sg * V x := fun V => by
      funext x
      simp only [← mul_assoc, hs, one_mul]
    exact (MeasurableEquiv.mk ⟨_, _, hi, hi⟩ hm hm).measurableEmbedding
  have hmean : ∫⁻ ω, torusSum (invDisorder h) Set.univ (fun e _ => f (edgeCoord sg h e)) ω
      ∂noiseLaw l = ∫⁻ V, ∑ i, f ((torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹
        (shiftedEdge h) V).eigenvalues i) ∂noiseLaw l := by
    rw [lintegral_congr_ae hsum]
    exact (noiseLaw_sign (l := l) hsg).lintegral_comp_emb hemb fun V => ∑ i,
      f ((torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V).eigenvalues i)
  have htot : (Space.torus l hl).total (invDisorder h) Set.univ (fun e => f (edgeCoord sg h e)) =
      (∫⁻ ω, torusSum (invDisorder h) Set.univ (fun e _ => f (edgeCoord sg h e)) ω
        ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2 := by
    rw [Space.total, Space.intensity]
  have harea : ENNReal.ofReal (((l * h) ^ 2)⁻¹) =
      ENNReal.ofReal (invDisorder h) * ((l : ℝ≥0∞) ^ 2)⁻¹ := by
    have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
    rw [mul_pow, mul_inv, mul_comm, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hl2, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      invDisorder]
  rw [edgeTotal, htot, hmean, harea, ENNReal.div_eq_inv_mul, mul_assoc]

/-- At a fixed mesh the measures of tori of growing side converge weakly to that of the plane,
§9.1 [ss:density:1]. -/
theorem edgeTotal_tendsto {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    (f : BoundedContinuousFunction ℝ ℝ≥0) :
    Tendsto (fun n : ℕ => edgeTotal (Space.torus (n + 1) n.succ_pos) sg h fun v => f v) atTop
      (𝓝 (edgeTotal Space.plane sg h fun v => f v)) := by
  exact ENNReal.Tendsto.const_mul
    (total_tendsto (total_disorder hh) (f.compContinuous ⟨_, total_coord_continuous sg h⟩))
    (Or.inr ENNReal.ofReal_ne_top)

/-- On a torus of even side the matrices `K` of the two signs have the same characteristic
polynomial at every sample, §9 [density]. -/
private theorem total_even_charpoly {l : ℕ} [NeZero l] (hl : Even l) (lam κ E : ℝ)
    (V : Site l → ℝ) : (torusK (-1) lam κ E V).charpoly = (torusK 1 lam κ E V).charpoly := by
  obtain ⟨sn, hsn, hK⟩ := torusK_even hl
  set S : Matrix (Site l) (Site l) ℂ := Matrix.diagonal fun x => (sn x : ℂ) with hS
  have hSS : S * S = 1 := by
    rw [hS, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun x => ?_)
    rcases hsn x with h | h <;> simp [h]
  have h1 : torusK (-1) lam κ E V = S * (torusK 1 lam κ E V * S) := by
    ext x y
    rw [hK, hS, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  rw [h1, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hSS, Matrix.mul_one]

/-- On a torus of even side the two edges have the same functional, §9 [density]. -/
private theorem total_even_lower {l : ℕ} (hl : 0 < l) (he : Even l) {h : ℝ} (hh : 0 < h)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    edgeTotal (Space.torus l hl) (-1) h f = edgeTotal (Space.torus l hl) 1 h f := by
  have : NeZero l := ⟨hl.ne'⟩
  rw [edgeTotal_torus hl (Or.inr rfl) hh hf, edgeTotal_torus hl (Or.inl rfl) hh hf]
  refine congrArg _ (lintegral_congr fun V => Finset.sum_congr rfl fun i _ => ?_)
  rw [((torusK_isHermitian (-1) h (h ^ 2)⁻¹ (shiftedEdge h) V).eigenvalues_eq_eigenvalues_iff
    (torusK_isHermitian 1 h (h ^ 2)⁻¹ (shiftedEdge h) V)).2 (total_even_charpoly he _ _ _ V)]

/-- On the plane the two edges have the same measure `μ_h`: the reflected answer is identical,
§9 [density]. -/
theorem edgeTotal_lower {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    edgeTotal Space.plane (-1) h f = edgeTotal Space.plane 1 h f := by
  obtain ⟨μ, hμ, hμ1, -⟩ := edgeTotal_measure Space.plane (Or.inr rfl : IsEdgeSign (-1)) hh
  obtain ⟨ν, hν, hν1, -⟩ := edgeTotal_measure Space.plane (Or.inl rfl : IsEdgeSign 1) hh
  have : IsFiniteMeasure μ := ⟨hμ1.trans_lt ENNReal.ofReal_lt_top⟩
  have hodd : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => (by omega : k ≤ 2 * k + 1)) tendsto_id
  have heq : μ = ν := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun φ => ?_
    have hφ : Measurable fun v => (φ v : ℝ≥0∞) := by fun_prop
    rw [← hμ _ hφ, ← hν _ hφ]
    -- Both limits run along the tori of even side `2k + 2`.
    have h1 := (edgeTotal_tendsto (Or.inr rfl : IsEdgeSign (-1)) hh φ).comp hodd
    have h2 := (edgeTotal_tendsto (Or.inl rfl : IsEdgeSign 1) hh φ).comp hodd
    refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
    have he : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    exact (total_even_lower (Nat.succ_pos _) he hh hφ).symm
  rw [hμ f hf, hν f hf, heq]

end AndersonEdge
