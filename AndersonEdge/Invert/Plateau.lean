module

public import AndersonEdge.Curve.Kernel
public import AndersonEdge.Curve.Smooth
public import AndersonEdge.Invert.Flat
public import AndersonEdge.Invert.Step
public import AndersonEdge.Volume.Couple
public import AndersonEdge.Volume.Distance
public import AndersonEdge.Volume.Test
public import AndersonEdge.Volume.Transplant

/-!
# The plateau estimate

(69.7) [disp:limit:7] on one torus: the form and gap event of the centred matrix, the Gaussian tail
of the scalar mean, and the choice of the tolerance after the powers of the gap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### The centred field and the sign of the edge -/

/-- Removing the mean commutes with a scalar, §69.6 [ss:limit:6]. -/
private theorem plateau_centreOn_smul (c : ℝ) (V : Site l → ℝ) :
    centreOn Finset.univ (c • V) = c • centreOn Finset.univ V := by
  funext x
  simp only [centreOn, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The sign of an edge has square one. -/
private theorem plateau_sign_sq {sg : ℝ} (hsg : IsEdgeSign sg) : sg * sg = 1 := by
  rcases hsg with rfl | rfl <;> norm_num

omit [NeZero l] in
/-- Two factors of the sign of the edge cancel. -/
private theorem plateau_sign_smul {sg : ℝ} (hsg : IsEdgeSign sg) (V : Site l → ℝ) :
    sg • sg • V = V := by
  rw [smul_smul, plateau_sign_sq hsg, one_smul]

/-- The law of the field is symmetric, (2.2) [eq:model]. -/
private theorem plateau_noise_neg (l : ℕ) [NeZero l] :
    MeasurePreserving (fun U : Site l → ℝ => -U) (noiseLaw l) (noiseLaw l) := by
  have h1 : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  exact measurePreserving_pi (fun _ : Site l => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
    fun _ => h1

/-- The field with the sign of the edge has the law of the field. -/
private theorem plateau_noise_map {sg : ℝ} (hsg : IsEdgeSign sg) :
    MeasurePreserving (fun V : Site l → ℝ => sg • V) (noiseLaw l) (noiseLaw l) := by
  rcases hsg with rfl | rfl
  · simp only [one_smul]
    exact MeasurePreserving.id (noiseLaw l)
  · simpa only [neg_one_smul] using plateau_noise_neg l

/-- An integral over the field does not see the sign of the edge. -/
private theorem plateau_noise_sign {sg : ℝ} (hsg : IsEdgeSign sg) (f : (Site l → ℝ) → ℝ≥0∞) :
    ∫⁻ V, f (sg • V) ∂noiseLaw l = ∫⁻ V, f V ∂noiseLaw l := by
  have hs : sg ≠ 0 := by rcases hsg with rfl | rfl <;> norm_num
  exact (plateau_noise_map hsg).lintegral_comp_emb (measurableEmbedding_const_smul₀ hs) f

/-- The outer measure of an event of the field does not grow under the sign of the edge. -/
private theorem plateau_noise_sign_le {sg : ℝ} (hsg : IsEdgeSign sg) (S : Set (Site l → ℝ)) :
    noiseLaw l {V | sg • V ∈ S} ≤ noiseLaw l S := by
  have h := (plateau_noise_map (l := l) hsg).measure_preimage
    (measurableSet_toMeasurable (noiseLaw l) S).nullMeasurableSet
  rw [measure_toMeasurable] at h
  rw [← h]
  exact measure_mono fun V hV => subset_toMeasurable _ _ hV

/-- The gap condition of §69.2 [ss:limit:2] depends on the matrix only. -/
private theorem plateau_lowGap_congr {n : Type*} [Fintype n] [DecidableEq n] {K K' : Matrix n n ℂ}
    (h : K = K') (hK : K.IsHermitian) (hK' : K'.IsHermitian) (R ε : ℝ) :
    LowGap hK R ε ↔ LowGap hK' R ε := by
  subst h
  exact Iff.rfl

/-- With a vanishing real diagonal the matrix of the gap estimate of §69.2 [ss:limit:2] is the
matrix of the scaled operator. -/
private theorem plateau_gapK_zero (sg h : ℝ) (U : Site l → ℝ) :
    gapK sg h 0 U = scaledK sg h 0 U := by
  simp [gapK, addDiag]

/-! ### The good event and the tail -/

/-- "The polynomial form, count and gap event of the centered matrix", §69.6 [ss:limit:6]: the good
event of §69.4 for the field with its mean removed, for the field with the sign of the edge. -/
theorem centredGood_prob (D : ℝ) : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (h R P : ℝ) (l : ℕ) [NeZero l],
    GapRange h R P l → ∀ sg, IsEdgeSign sg →
      noiseLaw l {V | ¬TorusGood sg h R P a (sg • centreOn Finset.univ V)} ≤
        ENNReal.ofReal (C * P ^ (-D)) := by
  obtain ⟨a, C₁, ha, h1, hg⟩ := gap_fact D
  obtain ⟨C₂, h2, hp⟩ := patchBound_prob D
  refine ⟨a, C₁ + C₂, ha, by positivity, fun h R P l _ hR sg hsg => ?_⟩
  have hP0 : 0 < P := by linarith [hR.R_ge, hR.R_le]
  have hsub : {V : Site l → ℝ | ¬TorusGood sg h R P a (sg • centreOn Finset.univ V)} ⊆
      {V | sg • V ∈ {V | LowGap (gapK_isHermitian sg h 0 (residual true V)) R (P ^ (-a))} ∪
        {V | ¬PatchBound h P (residual true V)}} := by
    intro U hU
    by_contra hc
    have e : residual true (sg • U) = sg • centreOn Finset.univ U := plateau_centreOn_smul sg U
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, e] at hc
    refine hU ⟨fun x => patch_formGE hR hsg hc.2 x, fun hgap => hc.1 ?_⟩
    exact (plateau_lowGap_congr (plateau_gapK_zero sg h _) _ _ R _).2 hgap
  refine (measure_mono hsub).trans
    ((plateau_noise_sign_le hsg _).trans ((measure_union_le _ _).trans ?_))
  refine (add_le_add (hg h R P l hR sg hsg true 0 fun x => by
    simpa using (by linarith [hR.R_ge] : (0 : ℝ) ≤ R)) (hp h R P l hR true)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- "Discarding residual eigenvalues outside `[v - 1, v + 1]` with a Gaussian tail", §69.6
[ss:limit:6]: the Gaussian weights of (69.4) [disp:limit:4] over the eigenvalues at distance more
than one from `v`. -/
theorem gauss_far : ∃ C : ℝ, 0 < C ∧ ∀ {n : Type} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (s v : ℝ), 2 ≤ s →
      ∑ j with 1 < |v - hK.eigenvalues j|, s * gaussianPDFReal 0 1 (s * (v - hK.eigenvalues j)) ≤
        C * s * Real.exp (-(s ^ 2 / 4)) * opWeight hK * (1 + |v|) := by
  obtain ⟨C, hC, H⟩ := gauss_shells 0
  refine ⟨C, hC, fun {n} _ _ {K} hK s v hs => ?_⟩
  have h1 := H hK 1 v le_rfl
  simp only [iteratedDeriv_zero, one_mul, one_pow, mul_one, zero_add] at h1
  have hpt : ∀ x : ℝ, 1 < |x| → s * gaussianPDFReal 0 1 (s * x) ≤
      s * Real.exp (-(s ^ 2 / 4)) * gaussianPDFReal 0 1 x := fun x hx => by
    have hx1 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    have : Real.exp (-(s * x) ^ 2 / 2) ≤ Real.exp (-(s ^ 2 / 4)) * Real.exp (-x ^ 2 / 2) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left hx1 (sq_nonneg s), mul_nonneg (sq_nonneg x)
        (show 0 ≤ s ^ 2 - 4 by nlinarith)]
    calc s * ((√(2 * Real.pi))⁻¹ * Real.exp (-(s * x) ^ 2 / 2)) ≤
          s * ((√(2 * Real.pi))⁻¹ * (Real.exp (-(s ^ 2 / 4)) * Real.exp (-x ^ 2 / 2))) := by gcongr
      _ = _ := by ring
  have hp : ∀ x : ℝ, 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1
  calc _ ≤ ∑ j with 1 < |v - hK.eigenvalues j|,
        s * Real.exp (-(s ^ 2 / 4)) * gaussianPDFReal 0 1 (v - hK.eigenvalues j) :=
        Finset.sum_le_sum fun j hj => hpt _ (Finset.mem_filter.1 hj).2
    _ ≤ ∑ j, s * Real.exp (-(s ^ 2 / 4)) * gaussianPDFReal 0 1 (v - hK.eigenvalues j) :=
        Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (by positivity) (hp _)
    _ = s * Real.exp (-(s ^ 2 / 4)) * ∑ j, |gaussianPDFReal 0 1 (v - hK.eigenvalues j)| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (hp _)]
    _ ≤ s * Real.exp (-(s ^ 2 / 4)) * (C * opWeight hK * (1 + |v|)) := by gcongr
    _ = _ := by ring

/-! ### The cost of the failure of the good event -/

/-- The coordinate of the energy at the coordinate `v` is `v`, §69.1 [ss:limit:1]. -/
private theorem plateau_coord_energy {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (v : ℝ) :
    branchCoord sg h (branchEnergy sg h v) = v := by
  unfold branchCoord branchEnergy invDisorder
  rw [← mul_assoc sg sg, plateau_sign_sq hsg, one_mul, sub_sub_cancel,
    inv_mul_cancel_left₀ (by positivity)]

/-- Every energy is the energy at its coordinate, §69.1 [ss:limit:1]. -/
private theorem plateau_energy_coord {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (e : ℝ) :
    branchEnergy sg h (branchCoord sg h e) = e := by
  unfold branchCoord branchEnergy invDisorder
  rw [mul_inv_cancel_left₀ (by positivity), sub_sub_cancel, ← mul_assoc, plateau_sign_sq hsg,
    one_mul]

/-- A real number with a nonzero eigenvector is one of the eigenvalues. -/
private theorem plateau_eigen {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) {v : ℝ} {f : n → ℂ} (hf : f ≠ 0) (h : K *ᵥ f = (v : ℂ) • f) :
    ∃ i, hK.eigenvalues i = v := by
  have h1 : v ∈ spectrum ℝ K := by
    rw [spectrum.mem_iff]
    intro hu
    apply hf
    have h2 : (algebraMap ℝ (Matrix n n ℂ) v - K) *ᵥ f = 0 := by
      rw [Matrix.sub_mulVec, h, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      funext x
      simp
    exact Matrix.mulVec_injective_of_isUnit hu (h2.trans (Matrix.mulVec_zero _).symm)
  rw [hK.spectrum_real_eq_range_eigenvalues] at h1
  exact h1

/-- The sum over the states of (69.4) [disp:limit:4] is at most the sum over the eigenvalues of the
scaled matrix. -/
private theorem plateau_sum_levels {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    (U : Site l → ℝ) {g : ℝ → (Site l → ℂ) → ℝ≥0∞} {G : ℝ → ℝ≥0∞}
    (hg : ∀ (u : ℝ) (f : Site l → ℂ), TorusState (invDisorder h) U (branchEnergy sg h u) f →
      g (branchEnergy sg h u) f ≤ G u) :
    torusSum (invDisorder h) Set.univ g U ≤
      ∑ j, G ((scaledK_herm sg h (sg • U)).eigenvalues j) := by
  classical
  set hK := scaledK_herm sg h (sg • U) with hKd
  have h1 : ∀ e : ℝ, ⨆ (ψ : Site l → ℂ) (_ : e ∈ Set.univ ∧ TorusState (invDisorder h) U e ψ),
      g e ψ ≤ ∑ j, if e = branchEnergy sg h (hK.eigenvalues j) then G (hK.eigenvalues j)
        else 0 := by
    intro e
    refine iSup₂_le fun ψ hψ => ?_
    have he := plateau_energy_coord hsg hh e
    set u := branchCoord sg h e with hu
    have hst := hψ.2
    rw [← he] at hst ⊢
    have h2 := (torusState_iff hsg hh (sg • U) u ψ).1 (by rw [plateau_sign_smul hsg]; exact hst)
    have hne : ψ ≠ 0 := fun h0 => by
      have := h2.2
      simp [h0] at this
    obtain ⟨i, hi⟩ := plateau_eigen hK hne h2.1
    refine (hg u ψ hst).trans ?_
    refine le_trans (le_of_eq ?_)
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
    rw [hi, ite_eq_left rfl]
  refine (tsum_le_tsum h1).trans ?_
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [tsum_ite_eq]

/-- The Gaussian factor at `R / 4` is smaller than every power of `R`, §69.6 [ss:limit:6]. -/
private theorem plateau_exp_sq_bound (q : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    Real.exp (-(R ^ 2 / 16)) ≤ C * R ^ (-q) := by
  obtain ⟨n, hn⟩ := exists_nat_ge q
  refine ⟨16 ^ n * n.factorial, by positivity, fun R hR => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (R ^ 2 / 16) (by positivity) n
  rw [Real.exp_neg, Real.rpow_neg (by linarith), ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  have h2 : R ^ q ≤ (R ^ 2) ^ n := by
    rw [← pow_mul, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hR (hn.trans ?_)
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine h2.trans ?_
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
  linarith

/-- The matrix with the centred field of §69.2 [ss:limit:2] is the scaled matrix at that field, so
the two weights of the counts agree. -/
private theorem plateau_opWeight (sg h : ℝ) (V : Site l → ℝ) :
    opWeight (torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
      (residual true V)) = opWeight (scaledK_herm sg h (centreOn Finset.univ V)) := by
  simp only [residual, Bool.cond_true, scaledK]

/-- "Its failure costs any prescribed inverse power against (69.4) [disp:limit:4], by the second
moment count bound and Cauchy-Schwarz", §69.6 [ss:limit:6]: a set `S` of curves that contains no
curve of a state in `[v - 1, v + 1]` when the centred field lies in `𝒢` has kernel mass
`C R^{-B₁}`. The order `D` of the failure of `𝒢` comes after `B₁` and `C` after its constant. -/
theorem kernel_off_event (B₁ : ℝ) : ∃ D : ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ (h R v : ℝ) (l : ℕ) [NeZero l], GapRange h R R l → |v| + 1 ≤ R / 2 → ∀ sg, IsEdgeSign sg →
    ∀ 𝒢 : Set (Site l → ℝ),
      noiseLaw l {V | centreOn Finset.univ V ∉ 𝒢} ≤ ENNReal.ofReal (A * R ^ (-D)) →
    ∀ S : Set Curve, MeasurableSet S →
      (∀ U ∈ 𝒢, ∀ (u : ℝ) (f : Site l → ℂ), |u - v| ≤ 1 →
        TorusState (invDisorder h) U (branchEnergy sg h u) f → torusCurve h f ∉ S) →
      (curveKernel sg h l v).real S ≤ C * R ^ (-B₁) := by
  obtain ⟨M, HM⟩ := opWeight_moment
  obtain ⟨C₁, hC₁, HS⟩ := gauss_shells 0
  obtain ⟨C₂, hC₂, HF⟩ := gauss_far
  obtain ⟨E, hE, HE⟩ := plateau_exp_sq_bound (B₁ + 4)
  set m := max (M 2) 1 with hm
  have hm0 : 0 < m := by positivity
  refine ⟨2 * B₁ + 4, fun A hA => ⟨16 * (C₂ * E * m + C₁ * m + C₁ * A), by positivity, ?_⟩⟩
  intro h R v l _ hR hv sg hsg 𝒢 hbad S hS hSt
  have hh := hR.h_pos
  have hR20 := hR.R_ge
  have hRp : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  set s : ℝ := l * h with hs
  have hs1 : 2 ≤ s := by linarith [hR.side_ge]
  have hs0 : 0 < s := by linarith
  set T := toMeasurable (noiseLaw l) {V | centreOn Finset.univ V ∉ 𝒢} with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hTl : noiseLaw l T ≤ ENNReal.ofReal (A * R ^ (-(2 * B₁ + 4))) := by
    rw [hT, measure_toMeasurable]; exact hbad
  set K : (Site l → ℝ) → ℝ := fun V => opWeight (scaledK_herm sg h (sg • centreOn Finset.univ V))
    with hKd
  have hK1 : ∀ V, 1 ≤ K V := fun V => (opWeight_spec _).1
  set y := R ^ (B₁ + 4) with hy
  have hy0 : 0 < y := by positivity
  set c₁ := C₁ * s * (1 + |v|) with hc₁
  set c₂ := C₂ * s * Real.exp (-(s ^ 2 / 4)) * (1 + |v|) with hc₂
  have hc₁0 : 0 < c₁ := by positivity
  have hc₂0 : 0 < c₂ := by positivity
  set w : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (s * gaussianPDFReal 0 1 (s * (v - u))) with hw
  have hgp : ∀ x : ℝ, 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1
  have hpt : ∀ V : Site l → ℝ, torusSum (invDisorder h) Set.univ (fun e ψ =>
      ENNReal.ofReal (l * h * gaussianPDFReal 0 1 (l * h * (v - branchCoord sg h e))) *
        S.indicator 1 (torusCurve h ψ)) (centreOn Finset.univ V) ≤
      ENNReal.ofReal (c₂ + c₁ / y) * ENNReal.ofReal (K V ^ 2) +
        T.indicator (fun _ => ENNReal.ofReal (c₁ * y)) V := by
    intro V
    have k1 := hK1 V
    have all : torusSum (invDisorder h) Set.univ (fun e ψ =>
        ENNReal.ofReal (l * h * gaussianPDFReal 0 1 (l * h * (v - branchCoord sg h e))) *
          S.indicator 1 (torusCurve h ψ)) (centreOn Finset.univ V) ≤ ENNReal.ofReal (c₁ * K V) := by
      refine (plateau_sum_levels hsg hh _ (G := w) fun u f hf => ?_).trans ?_
      · rw [plateau_coord_energy hsg hh]
        refine mul_le_of_le_one_right zero_le ?_
        exact Set.indicator_le (fun _ _ => le_rfl) _
      · rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hs0.le (hgp _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := HS (scaledK_herm sg h (sg • centreOn Finset.univ V)) s v (by linarith)
        simp only [iteratedDeriv_zero, zero_add, pow_one] at this
        refine (Finset.sum_le_sum fun j _ => le_abs_self _).trans (this.trans (le_of_eq ?_))
        rw [hc₁, hKd]; ring
    by_cases hV : centreOn Finset.univ V ∈ 𝒢
    · refine le_trans ?_ le_self_add
      refine (plateau_sum_levels hsg hh _ (G := fun u => if 1 < |v - u| then w u else 0)
        fun u f hf => ?_).trans ?_
      · rw [plateau_coord_energy hsg hh]
        split_ifs with hu
        · refine mul_le_of_le_one_right zero_le ?_
          exact Set.indicator_le (fun _ _ => le_rfl) _
        · have := hSt _ hV u f (by rw [abs_sub_comm]; exact not_lt.1 hu) hf
          rw [Set.indicator_of_notMem this, mul_zero]
      · rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg fun j _ =>
          mul_nonneg hs0.le (hgp _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (HF (scaledK_herm sg h (sg • centreOn Finset.univ V)) s v hs1).trans ?_
        have e1 : C₂ * s * Real.exp (-(s ^ 2 / 4)) *
            opWeight (scaledK_herm sg h (sg • centreOn Finset.univ V)) * (1 + |v|) = c₂ * K V := by
          rw [hc₂, hKd]; ring
        rw [e1]
        have : 0 ≤ c₁ / y := by positivity
        nlinarith [mul_le_mul_of_nonneg_left k1 (by linarith : (0 : ℝ) ≤ K V)]
    · have hVT : V ∈ T := subset_toMeasurable _ _ hV
      rw [Set.indicator_of_mem hVT, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine all.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : K V ≤ K V ^ 2 / y + y := by
        rcases le_total (K V) y with h2 | h2
        · have : 0 ≤ K V ^ 2 / y := by positivity
          linarith
        · have : K V ≤ K V ^ 2 / y := by rw [le_div_iff₀ hy0]; nlinarith
          linarith
      have h2 : c₁ * K V ≤ c₁ * (K V ^ 2 / y + y) := by gcongr
      have h3 : 0 ≤ c₂ * K V ^ 2 := by positivity
      calc c₁ * K V ≤ c₁ * (K V ^ 2 / y + y) := h2
        _ ≤ (c₂ + c₁ / y) * K V ^ 2 + c₁ * y := by
            have : c₁ * (K V ^ 2 / y + y) = c₁ / y * K V ^ 2 + c₁ * y := by ring
            rw [this]; nlinarith
  have hmom : ∫⁻ V, ENNReal.ofReal (K V ^ 2) ∂noiseLaw l ≤ ENNReal.ofReal (m * R ^ 4) := by
    have h1 := plateau_noise_sign hsg fun V : Site l → ℝ =>
      ENNReal.ofReal (opWeight (scaledK_herm sg h (centreOn Finset.univ V)) ^ 2)
    simp only [plateau_centreOn_smul] at h1
    refine h1.trans_le ?_
    have h3 := HM h R l hR sg hsg true 2
    simp only [plateau_opWeight] at h3
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    norm_num
    gcongr
    exact le_max_left _ _
  have hker : curveKernel sg h l v S ≤ ENNReal.ofReal ((s ^ 2)⁻¹ *
      ((c₂ + c₁ / y) * (m * R ^ 4) + c₁ * y * (A * R ^ (-(2 * B₁ + 4))))) := by
    rw [← lintegral_indicator_one hS,
      (curveKernel_spec (l := l) sg hh v).2 _ (measurable_one.indicator hS),
      kernelNu, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ?_ _
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right _ (measurable_const.indicator hTm),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_const hTm,
      ENNReal.ofReal_add (p := (c₂ + c₁ / y) * (m * R ^ 4)) (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := c₂ + c₁ / y) (by positivity),
      ENNReal.ofReal_mul (p := c₁ * y) (by positivity)]
    gcongr
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hker.trans (ENNReal.ofReal_le_ofReal ?_))
  -- the powers of `R`
  have hsR : R / 2 ≤ s := hR.side_ge
  have hvR : 1 + |v| ≤ R := by linarith
  have hsi : (s ^ 2)⁻¹ * s ≤ 2 / R := by
    have : (s ^ 2)⁻¹ * s = s⁻¹ := by field_simp
    rw [this, ← inv_div]; exact inv_anti₀ (by positivity) hsR
  have p1 : R ^ (-(2 * B₁ + 4)) * y = R ^ (-B₁) := by
    rw [hy, ← Real.rpow_add hRp]; congr 1; ring
  have p2 : R ^ 4 / y = R ^ (-B₁) := by
    rw [hy, div_eq_mul_inv, ← Real.rpow_neg hRp.le, ← Real.rpow_natCast, ← Real.rpow_add hRp]
    congr 1; push_cast; ring
  have p3 : Real.exp (-(s ^ 2 / 4)) * R ^ 4 ≤ E * R ^ (-B₁) := by
    have h1 : Real.exp (-(s ^ 2 / 4)) ≤ Real.exp (-(R ^ 2 / 16)) := by
      refine Real.exp_le_exp.2 ?_; nlinarith
    calc _ ≤ E * R ^ (-(B₁ + 4)) * R ^ 4 := by
          gcongr; exact h1.trans (HE R hR1)
      _ = E * R ^ (-B₁) := by
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hRp]
          congr 2; push_cast; ring
  have t : ∀ X : ℝ, 0 ≤ X → (s ^ 2)⁻¹ * (s * (1 + |v|) * X) ≤ 2 * X := fun X hX => by
    calc (s ^ 2)⁻¹ * (s * (1 + |v|) * X) = (s ^ 2)⁻¹ * s * (1 + |v|) * X := by ring
      _ ≤ 2 / R * R * X := by gcongr
      _ = 2 * X := by field_simp
  have z0 : 0 ≤ R ^ (-B₁) := by positivity
  have e : (s ^ 2)⁻¹ * ((c₂ + c₁ / y) * (m * R ^ 4) + c₁ * y * (A * R ^ (-(2 * B₁ + 4)))) =
      (s ^ 2)⁻¹ * (s * (1 + |v|) * (C₂ * m * (Real.exp (-(s ^ 2 / 4)) * R ^ 4) +
        C₁ * m * (R ^ 4 / y) + C₁ * A * (R ^ (-(2 * B₁ + 4)) * y))) := by
    rw [hc₁, hc₂]; ring
  rw [e]
  refine (t _ (by positivity)).trans ?_
  rw [p1, p2]
  have : C₂ * m * (Real.exp (-(s ^ 2 / 4)) * R ^ 4) ≤ C₂ * m * (E * R ^ (-B₁)) := by gcongr
  have n1 : 0 ≤ C₂ * E * m * R ^ (-B₁) := by positivity
  have n2 : 0 ≤ C₁ * m * R ^ (-B₁) := by positivity
  have n3 : 0 ≤ C₁ * A * R ^ (-B₁) := by positivity
  linarith

/-! ### The choice of the tolerance -/

/-- Moving the energy to `a` costs `|a|` in the lower bound of the form, §69.6 [ss:limit:6]. -/
private theorem plateau_formGE_shift {sg h a : ℝ} {V : Site l → ℝ} (hh : 0 < h) {W : ℝ}
    {S : Finset (Site l)} (hF : FormGE (scaledK sg h 0 V) W S) {W' : ℝ} (hW : W + |a| ≤ W') :
    FormGE (scaledK sg h a V) W' S := by
  intro w hw
  have h1 := hF w hw
  have hM : (invDisorder h : ℂ) * (h : ℂ) ^ 2 = 1 := by
    have h0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [invDisorder]
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero 2 h0)
  have eS : scaledK sg h a V = scaledK sg h 0 V - (a : ℂ) • 1 := by
    unfold scaledK torusK
    ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast
    linear_combination (-(a : ℂ) * (1 : Matrix (Site l) (Site l) ℂ) x y) * hM
  have hsq : ∀ x, star (w x) * ((a : ℂ) * w x) = ((a * ‖w x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [mul_left_comm, Complex.star_def, Complex.conj_mul']
    push_cast
    ring
  have e : (∑ x, star (w x) * (scaledK sg h a V *ᵥ w) x).re =
      (∑ x, star (w x) * (scaledK sg h 0 V *ᵥ w) x).re - a * ∑ x, ‖w x‖ ^ 2 := by
    rw [eS, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.sub_re, Pi.smul_apply,
      smul_eq_mul, hsq]
    rw [← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]
  rw [e]
  have h0 : 0 ≤ ∑ x, ‖w x‖ ^ 2 := by positivity
  nlinarith [le_abs_self a]

/-- The number of sites of a ball of scaled radius `ρ` fits in the period, §69.6 [ss:limit:6]. -/
private theorem plateau_side_gen {h ρ : ℝ} {l : ℕ} (hh : 0 < h) (hρ : 0 ≤ ρ)
    (hl : 4 * ρ + 6 * h ≤ l * h) : 4 * ⌈ρ / h⌉₊ + 2 ≤ l := by
  have a2 := Nat.ceil_lt_add_one (show 0 ≤ ρ / h by positivity)
  have h1 : 4 * (ρ / h) + 6 ≤ l := by
    refine le_of_mul_le_mul_right ?_ hh
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hh.ne']
    exact hl
  have h2 : ((4 * ⌈ρ / h⌉₊ + 2 : ℕ) : ℝ) ≤ l := by
    push_cast
    linarith
  exact_mod_cast h2

/-- "Choosing `H` large gives a contradiction", §69.6 [ss:limit:6]: on the good event no state at a
scaled energy of size at most `R / 2` has a plateau of length `R^{-B}` with tolerance `2 R^{-H}`,
for `H` chosen after `B` and the exponent `a` of the gap, and then `R` large. -/
theorem good_not_flat (B a : ℝ) (hB : 1 ≤ B) (ha : 0 ≤ a) : ∃ H R₀ : ℝ, 0 < H ∧ 20 ≤ R₀ ∧
    ∀ (h R : ℝ) (l : ℕ) [NeZero l], GapRange h R R l → R₀ ≤ R → h ≤ R ^ (-(B + 3)) →
    ∀ sg, IsEdgeSign sg → ∀ U : Site l → ℝ, TorusGood sg h R R a U →
    ∀ (u : ℝ) (f : Site l → ℂ), |u| ≤ R / 2 →
      TorusState (invDisorder h) (sg • U) (branchEnergy sg h u) f →
        torusCurve h f ∉ flatSet (R ^ (-B)) (2 * R ^ (-H)) := by
  obtain ⟨C, hC, HC⟩ := flat_step
  refine ⟨4 * B + 2 * a + 6, max 20 (648 * C + 1), by linarith, le_max_left _ _, ?_⟩
  intro h R l _ hR hR0 hhR sg hsg U hU u f hu hst hflat
  set H := 4 * B + 2 * a + 6 with hH
  have hR20 := hR.R_ge
  have hRp : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hh := hR.h_pos
  have mono : ∀ {x y : ℝ}, x ≤ y → R ^ x ≤ R ^ y := fun h => Real.rpow_le_rpow_of_exponent_le hR1 h
  obtain ⟨hKf, hf⟩ := (torusState_iff hsg hh U u f).1 hst
  obtain ⟨t, ht, hlo, hhi⟩ := hflat
  set η := R ^ (-B) with hη
  set ε := R ^ (-H) with hε
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
  have hinv : R ^ (-(1 : ℝ)) ≤ 1 / 20 := by
    rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hR20
  have hε1 : ε ≤ 1 / 12 := (mono (by linarith)).trans (hinv.trans (by norm_num))
  have hh3 : h ≤ η / 8000 := by
    refine hhR.trans ?_
    have e : R ^ (-(B + 3)) = η * (R ^ 3)⁻¹ := by
      rw [hη, neg_add, Real.rpow_add hRp, Real.rpow_neg hRp.le 3]; norm_num
    rw [e, div_eq_mul_inv]
    have : (8000 : ℝ) ≤ R ^ 3 := by
      calc (8000 : ℝ) = 20 ^ 3 := by norm_num
        _ ≤ R ^ 3 := by gcongr
    gcongr
  set s := η / 6 with hs
  have hball : ⌈s / h⌉₊ ≤ ⌈1 / h⌉₊ := by
    refine Nat.ceil_mono ?_; gcongr; linarith
  set γ := R ^ (-a) / 2 with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 / 2 := by
    have : R ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
    rw [hγ]; linarith
  have hside := plateau_side_gen (l := l) hh (show 0 ≤ s by positivity) (by linarith [hR.side_ge])
  have key := HC sg h s (2 * R ^ 2) u γ ε t η hsg hh (by linarith) (by linarith) (by linarith)
    (by nlinarith) hγ0 (by positivity) hε1 ht l hside U f hf hKf hlo hhi
    (fun x => (plateau_formGE_shift (W' := 2 * R ^ 2) hh (hU.form x) (by nlinarith)).mono le_rfl
      fun y hy => by
        have h1 : torusDist y x ≤ ⌈s / h⌉₊ := by simpa [tball] using hy
        have h2 : torusDist y x ≤ ⌈1 / h⌉₊ := h1.trans hball
        simpa [tball] using h2)
    (scaledK_herm sg h U) (fun i j hi hj => window_unique (δ := γ) (u := u) hU.gap
      (by rw [hγ]; linarith)
      (by linarith [le_abs_self u]) i j hi.le hj.le)
  have hW : 2 * R ^ 2 / (η * s) = 12 * R ^ (2 + 2 * B) := by
    have e1 : R ^ (2 + 2 * B) * (η * η) = R ^ 2 := by
      rw [hη, ← Real.rpow_add hRp, ← Real.rpow_add hRp, ← Real.rpow_two]; congr 1; ring
    rw [hs, ← e1]; field_simp; ring
  have hg : 1 + 1 / γ ≤ 3 * R ^ a := by
    have e1 : 1 / γ = 2 * R ^ a := by rw [hγ, Real.rpow_neg hRp.le]; field_simp
    have e2 : 1 ≤ R ^ a := Real.one_le_rpow hR1 ha
    rw [e1]; linarith
  have hsq : Real.sqrt ε = R ^ (-H / 2) := by
    rw [hε, Real.sqrt_eq_rpow, ← Real.rpow_mul hRp.le]; congr 1; ring
  have hup : C * (2 * R ^ 2 / (η * s)) * (1 + 1 / γ) * Real.sqrt ε ≤ 36 * C * R⁻¹ := by
    rw [hW, hsq]
    calc C * (12 * R ^ (2 + 2 * B)) * (1 + 1 / γ) * R ^ (-H / 2)
        ≤ C * (12 * R ^ (2 + 2 * B)) * (3 * R ^ a) * R ^ (-H / 2) := by gcongr
      _ = 36 * C * (R ^ (2 + 2 * B) * R ^ a * R ^ (-H / 2)) := by ring
      _ = 36 * C * R⁻¹ := by
          rw [← Real.rpow_add hRp, ← Real.rpow_add hRp, ← Real.rpow_neg_one]
          congr 2; rw [hH]; ring
  have hlow : (1 : ℝ) / 9 ≤ (1 / 2 - 2 * ε) ^ 2 := by nlinarith
  have hbig : 648 * C < R := by linarith [le_max_right (20 : ℝ) (648 * C + 1)]
  have h9 : 1 / 9 ≤ 36 * C * R⁻¹ := hlow.trans (key.trans hup)
  rw [← div_eq_mul_inv, le_div_iff₀ hRp] at h9
  linarith

/-! ### The plateau estimate -/

/-- The constant one is a test of the distance (69.6) [disp:limit:6]. -/
private theorem plateau_isBL_one {X : Type*} [MetricSpace X] : IsBLTest fun _ : X => (1 : ℝ) :=
  ⟨fun _ => by simp, (LipschitzWith.const (1 : ℝ)).weaken zero_le_one⟩

/-- **The plateau estimate (69.7) [disp:limit:7].** For every `B ≥ 1` and every power `B₁` there is
`H` such that, on tori of scaled side in `[R/2, 4R]` at a mesh `h₀ ≤ R^{-B-3}`, the kernel mass of
the curves with `F(t) ≥ 1/2 - 2ε` and `F(t + η) ≤ 1/2 + 2ε` for some `t`, `η = R^{-B}`,
`ε = R^{-H}`, is at most `C R^{-B₁}`; for both signs of the bonds and all periods. -/
theorem flat_mass (B B₁ : ℝ) (hB : 1 ≤ B) : ∃ H C : ℝ, 0 < H ∧ 0 < C ∧
    ∀ (h R v : ℝ) (l : ℕ) [NeZero l], GapRange h R R l → h ≤ R ^ (-(B + 3)) → |v| + 1 ≤ R / 2 →
      ∀ sg, IsEdgeSign sg →
        (curveKernel sg h l v).real (flatSet (R ^ (-B)) (2 * R ^ (-H))) ≤ C * R ^ (-B₁) := by
  obtain ⟨D, HD⟩ := kernel_off_event B₁
  obtain ⟨a, A, ha, hA, HG⟩ := centredGood_prob D
  obtain ⟨H, R₀, hH, hR₀, HN⟩ := good_not_flat B a hB ha.le
  obtain ⟨C, hC, HK⟩ := HD A hA
  obtain ⟨C₀, hC₀, HM⟩ := curveMean_deriv 0
  refine ⟨max H 1, max C (C₀ * R₀ ^ 2 * R₀ ^ |B₁|), by positivity, by positivity, ?_⟩
  intro h R v l _ hR hh hv sg hsg
  have hR20 := hR.R_ge
  have hRp : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hε : 2 * R ^ (-(max H 1)) ≤ 2 * R ^ (-H) := by
    gcongr 2 * ?_
    exact Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg (le_max_left _ _))
  have hε1 : 2 * R ^ (-(max H 1)) < 1 / 2 := by
    have h1 : R ^ (-(max H 1)) ≤ R ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg (le_max_right _ _))
    have h2 : R ^ (-(1 : ℝ)) ≤ 1 / 20 := by
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hR20
    linarith
  rcases le_total R₀ R with h1 | h1
  · refine (HK h R v l hR hv sg hsg {U | TorusGood sg h R R a (sg • U)}
      (HG h R R l hR sg hsg) _ (flatSet_isClosed (by positivity) hε1).measurableSet
        fun U hU u f hu hst hflat => ?_).trans (by gcongr; exact le_max_left _ _)
    refine HN h R l hR h1 hh sg hsg (sg • U) hU u f ?_ (by rw [plateau_sign_smul hsg]; exact hst)
      (flatSet_mono le_rfl hε hflat)
    have := abs_sub_abs_le_abs_sub u v
    linarith
  · have h2 := (HM h R l hR sg hsg (fun _ => 1) plateau_isBL_one).2 v (by linarith)
    simp only [iteratedDeriv_zero, integral_const, smul_eq_mul, mul_one, zero_add] at h2
    have : IsFiniteMeasure (curveKernel sg h l v) := (curveKernel_spec sg hR.h_pos v).1
    refine (measureReal_mono (Set.subset_univ _)).trans ((le_abs_self _).trans (h2.trans ?_))
    have h3 : 1 ≤ R₀ ^ |B₁| * R ^ (-B₁) := by
      have a1 : R ^ |B₁| ≤ R₀ ^ |B₁| := Real.rpow_le_rpow hRp.le h1 (abs_nonneg _)
      calc (1 : ℝ) = R ^ B₁ * R ^ (-B₁) := by rw [← Real.rpow_add hRp]; simp
        _ ≤ R₀ ^ |B₁| * R ^ (-B₁) := by
            gcongr
            exact (Real.rpow_le_rpow_of_exponent_le hR1 (le_abs_self _)).trans a1
    calc C₀ * R ^ 2 ≤ C₀ * R₀ ^ 2 * 1 := by rw [mul_one]; gcongr
      _ ≤ C₀ * R₀ ^ 2 * (R₀ ^ |B₁| * R ^ (-B₁)) := by gcongr
      _ = C₀ * R₀ ^ 2 * R₀ ^ |B₁| * R ^ (-B₁) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end AndersonEdge
