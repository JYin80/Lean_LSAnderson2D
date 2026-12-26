module

public import AndersonEdge.Gap.Field
public import AndersonEdge.Support.Trial
public import AndersonEdge.Well.Slice

/-!
# The mixture of translated Gaussian fields

The comparison of a mixture of translates of a Gaussian vector with the vector itself, the size of
the translation by `-h W_z`, and the law of the scalar that the centring removes,
§71.4 [ss:support:4].
-/

@[expose] public section

open Anderson2D.Grid MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The estimate on the mixture, §71.4 [ss:support:4]: by the likelihood identity, Jensen's and
Cauchy–Schwarz's inequalities, the average over `z` of the probability of an event for the
translated Gaussian vectors is bounded by the probability of the event for the vector itself. -/
theorem mixture_le {ι : Type} [Fintype ι] {Z : Type*} [MeasurableSpace Z] (π : Measure Z)
    [IsProbabilityMeasure π] (v : Z → ι → ℝ) {B : ℝ}
    (hv : ∀ᵐ z ∂π, ∑ i, v z i ^ 2 ≤ B) (E : Set (ι → ℝ)) :
    (∫⁻ z, stdGauss ι {x | x + v z ∈ E} ∂π) ^ 2 ≤ ENNReal.ofReal (Real.exp B) * stdGauss ι E := by
  classical
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  set E' := toMeasurable (stdGauss ι) E with hE'
  have hE'm : MeasurableSet E' := measurableSet_toMeasurable _ _
  set C : ℝ := Real.sqrt ((stdGauss ι).real E) * Real.exp (B / 2) with hC
  -- One translate, by the Cauchy–Schwarz estimate on the measurable hull of the event.
  have one : ∀ z, ∑ i, v z i ^ 2 ≤ B → stdGauss ι {x | x + v z ∈ E} ≤ ENNReal.ofReal C := by
    intro z hz
    have h := Well.shift_test (ι := ι) (Measure.dirac ()) Finset.univ (v z)
      (B := E' ×ˢ Set.univ) (hE'm.prod MeasurableSet.univ) (fun X X' Y hX => by
        have : X = X' := funext fun i => hX i (Finset.mem_univ i)
        rw [this])
    have e1 : {w : (ι → ℝ) × Unit | (w.1 + v z, w.2) ∈ E' ×ˢ (Set.univ : Set Unit)} =
        {x | x + v z ∈ E'} ×ˢ Set.univ := by ext w; simp
    rw [e1, measureReal_def, measureReal_def, Measure.prod_prod, Measure.prod_prod, measure_univ,
      mul_one, mul_one, hE', measure_toMeasurable, ← hE'] at h
    have hsub : {x | x + v z ∈ E} ⊆ {x | x + v z ∈ E'} := fun x hx => subset_toMeasurable _ _ hx
    refine (measure_mono hsub).trans
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (h.trans ?_))
    rw [hC, measureReal_def]
    gcongr
  have hB : ENNReal.ofReal C ^ 2 = ENNReal.ofReal (Real.exp B) * stdGauss ι E := by
    have e2 : C ^ 2 = Real.exp B * (stdGauss ι).real E := by
      rw [hC, mul_pow, Real.sq_sqrt measureReal_nonneg, ← Real.exp_natCast_mul, mul_comm]
      have : ((2 : ℕ) : ℝ) * (B / 2) = B := by push_cast; ring
      rw [this]
    rw [← ENNReal.ofReal_pow (by positivity), e2, ENNReal.ofReal_mul (Real.exp_pos _).le,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← hB]
  gcongr
  calc _ ≤ ∫⁻ _, ENNReal.ofReal C ∂π := lintegral_mono_ae (hv.mono one)
    _ = _ := by simp

/-- A ball of radius `r` of the torus has at most `(2r + 1)²` sites. -/
private lemma shift_card (x : Site l) (r : ℕ) : (tball x r).card ≤ (2 * r + 1) ^ 2 := by
  have h1 : ∀ a b : ZMod l, cyclicDist b a ≤ r →
      b ∈ (Finset.range (2 * r + 1)).image fun k : ℕ => a - (r : ZMod l) + (k : ZMod l) := by
    intro a b h
    refine Finset.mem_image.2 ?_
    rcases min_le_iff.1 h with h | h
    · refine ⟨r + (b - a).val, Finset.mem_range.2 (by omega), ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · refine ⟨r - (a - b).val, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
      ring
  have h2 : tball x r ⊆
      ((Finset.range (2 * r + 1)).image fun k : ℕ => x.1 - (r : ZMod l) + (k : ZMod l)) ×ˢ
        ((Finset.range (2 * r + 1)).image fun k : ℕ => x.2 - (r : ZMod l) + (k : ZMod l)) := by
    intro z hz
    have h : torusDist z x ≤ r := by simpa [tball] using hz
    exact Finset.mem_product.2 ⟨h1 _ _ ((le_max_left _ _).trans h),
      h1 _ _ ((le_max_right _ _).trans h)⟩
  refine (Finset.card_le_card h2).trans ?_
  rw [Finset.card_product, sq]
  gcongr <;> exact Finset.card_image_le.trans (Finset.card_range _).le

/-- The size, the mean and the squared norm of `W_z`, §71.4 [ss:support:4]; its support has fixed
area. -/
theorem trialDiag_bounds {h b d m z B₀ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hd : 0 < d)
    (hB : |z| + |b| + m ^ 2 ≤ B₀) (p : Site l) : (∀ x, |trialDiag h b d m z p x| ≤ B₀) ∧
      (∑ x, |trialDiag h b d m z p x|) / (l : ℝ) ^ 2 ≤ (2 * d + 9) ^ 2 * B₀ / (l * h) ^ 2 ∧
      ∑ x, (h * trialDiag h b d m z p x) ^ 2 ≤ (2 * d + 9) ^ 2 * B₀ ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  set k := ⌊(d + 4) / h⌋₊ with hk
  have hB0 : 0 ≤ B₀ := le_trans (by positivity) hB
  have pt : ∀ x, |trialDiag h b d m z p x| ≤ if x ∈ tball p k then B₀ else 0 := fun x => by
    unfold trialDiag
    by_cases hx : torusDist x p ≤ k
    · have hx' : x ∈ tball p k := by simpa [tball] using hx
      rw [ite_eq_left hx, ite_eq_left hx']
      have a1 := abs_sub z b
      have hm := sq_nonneg m
      by_cases hn : torusDist x p ≤ ⌊d / h⌋₊
      · rw [ite_eq_left hn, add_zero]; linarith
      · rw [ite_eq_right hn]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg hm]; linarith
    · have hx' : x ∉ tball p k := by simpa [tball] using hx
      rw [ite_eq_right hx, ite_eq_right hx', abs_zero]
  have card : h ^ 2 * (tball p k).card ≤ (2 * d + 9) ^ 2 := by
    have c' : ((tball p k).card : ℝ) ≤ (2 * k + 1) ^ 2 := by exact_mod_cast shift_card p k
    have f : (k : ℝ) * h ≤ d + 4 := (le_div_iff₀ hh).1 (Nat.floor_le (by positivity))
    calc h ^ 2 * ((tball p k).card : ℝ) ≤ h ^ 2 * (2 * k + 1) ^ 2 := by gcongr
      _ = (2 * (k * h) + h) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine ⟨fun x => (pt x).trans (by split_ifs <;> linarith), ?_, ?_⟩
  · have s : ∑ x, |trialDiag h b d m z p x| ≤ (tball p k).card * B₀ :=
      (Finset.sum_le_sum fun x _ => pt x).trans_eq (by simp)
    rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ (tball p k).card * B₀ * ((l : ℝ) ^ 2 * h ^ 2) := by gcongr
      _ = h ^ 2 * (tball p k).card * (B₀ * (l : ℝ) ^ 2) := by ring
      _ ≤ (2 * d + 9) ^ 2 * (B₀ * (l : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  · have s : ∑ x, (h * trialDiag h b d m z p x) ^ 2 ≤ h ^ 2 * (tball p k).card * B₀ ^ 2 := by
      calc _ ≤ ∑ x, h ^ 2 * (if x ∈ tball p k then B₀ ^ 2 else 0) := Finset.sum_le_sum fun x _ => by
            rw [mul_pow, ← sq_abs (trialDiag h b d m z p x)]
            have := pow_le_pow_left₀ (abs_nonneg _) (pt x) 2
            refine mul_le_mul_of_nonneg_left (this.trans_eq ?_) (sq_nonneg h)
            split_ifs <;> simp
        _ = _ := by rw [← Finset.mul_sum]; simp; ring
    exact s.trans (by gcongr)

/-- The scalar `t = -V̄ / h + W̄` of §71.4 [ss:support:4]. -/
def centreScalar (h : ℝ) (W U : Site l → ℝ) : ℝ :=
  (∑ x, W x) / (l : ℝ) ^ 2 - (∑ x, U x) / ((l : ℝ) ^ 2 * h)

/-- Subtracting the scalar leaves the same eigenfunction, §71.4 [ss:support:4]: the matrix with the
diagonal `W` is the matrix of the centered translated field plus the scalar. -/
theorem centre_shift (sg : ℝ) {h : ℝ} (hh : 0 < h) (W U : Site l → ℝ) (w : ℝ) (g : Site l → ℂ) :
    gapK sg h W U *ᵥ g = (w : ℂ) • g ↔
      scaledK sg h 0 (centreOn Finset.univ fun x => U x - h * W x) *ᵥ g =
        ((w - centreScalar h W U : ℝ) : ℂ) • g := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  have hcard : ((Finset.univ : Finset (Site l)).card : ℝ) = (l : ℝ) ^ 2 := by
    simp [Site, ZMod.card, sq]
  have e0 : scaledK sg h 0 (centreOn Finset.univ fun x => U x - h * W x) =
      gapK sg h 0 (centreOn Finset.univ fun x => U x - h * W x) := by
    unfold gapK addDiag; simp
  have e1 : ∀ x, W x - U x / h = ((0 : Site l → ℝ) x -
      centreOn Finset.univ (fun x => U x - h * W x) x / h) + centreScalar h W U := fun x => by
    unfold centreOn centreScalar
    rw [hcard, Finset.sum_sub_distrib, ← Finset.mul_sum, Pi.zero_apply]
    field_simp; ring
  have e2 : gapK sg h W U *ᵥ g = gapK sg h 0 (centreOn Finset.univ fun x => U x - h * W x) *ᵥ g +
      ((centreScalar h W U : ℝ) : ℂ) • g := by
    rw [gapK_eq sg hh W U, gapK_eq sg hh 0]
    unfold addDiag
    rw [add_mulVec, add_mulVec, add_assoc]
    refine congrArg _ (funext fun x => ?_)
    rw [Pi.add_apply, mulVec_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    beta_reduce
    rw [e1 x]
    push_cast; ring
  rw [e2, e0, Complex.ofReal_sub, sub_smul]
  exact eq_sub_iff_add_eq.symm

/-- The scalar has variance `1 / s²`, `s = l h`, and a small mean, §71.4 [ss:support:4]. -/
theorem centreScalar_tail {h T : ℝ} (hh : 0 < h) (hT : 0 < T) (W : Site l → ℝ)
    (hW : |(∑ x, W x) / (l : ℝ) ^ 2| ≤ T / 2) :
    noiseLaw l {U | T < |centreScalar h W U|} ≤
      ENNReal.ofReal (2 * Real.exp (-(((l * h) * T) ^ 2 / 8))) := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have : IsProbabilityMeasure (noiseLaw l) := by unfold noiseLaw; infer_instance
  -- `G = (∑ U) / l` is sub-Gaussian with variance proxy one.
  set G : (Site l → ℝ) → ℝ := fun U => (l : ℝ)⁻¹ * ∑ x, U x with hG
  have hGsub : ProbabilityTheory.HasSubgaussianMGF G 1 (noiseLaw l) := by
    have hstd : ProbabilityTheory.HasSubgaussianMGF (id : ℝ → ℝ) 1
        (ProbabilityTheory.gaussianReal 0 1) :=
      ⟨fun t => ProbabilityTheory.integrable_exp_mul_gaussianReal t, fun t => by
        rw [ProbabilityTheory.mgf_id_gaussianReal]; simp⟩
    have hc : ∀ x : Site l,
        ProbabilityTheory.HasSubgaussianMGF (fun U : Site l → ℝ => U x) 1 (noiseLaw l) :=
        fun x => by
      have hp : MeasurePreserving (Function.eval x) (noiseLaw l)
          (ProbabilityTheory.gaussianReal 0 1) := by
        unfold noiseLaw
        exact measurePreserving_eval (fun _ : Site l => ProbabilityTheory.gaussianReal 0 1) x
      exact ProbabilityTheory.HasSubgaussianMGF.of_map (Y := Function.eval x) (X := id)
        hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hstd)
    have hind : ProbabilityTheory.iIndepFun (fun (x : Site l) (U : Site l → ℝ) => U x)
        (noiseLaw l) := by
      unfold noiseLaw
      exact ProbabilityTheory.iIndepFun_pi (X := fun _ : Site l => (id : ℝ → ℝ))
        fun _ => aemeasurable_id
    have hS := (ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hind (c := fun _ => 1)
      (s := Finset.univ) fun x _ => hc x).const_mul (l : ℝ)⁻¹
    refine ⟨hS.integrable_exp_mul, fun t => (hS.mgf_le t).trans_eq ?_⟩
    refine congrArg (fun c : ℝ => Real.exp (c * t ^ 2 / 2)) ?_
    change ((l : ℝ)⁻¹) ^ 2 * ((∑ _x : Site l, (1 : NNReal) : NNReal) : ℝ) = 1
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by simp [Site, ZMod.card, sq]
    rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, NNReal.coe_one, nsmul_eq_mul, mul_one,
      hcard]
    field_simp
  set ε : ℝ := l * h * T / 2 with hε
  have hε0 : 0 ≤ ε := by positivity
  have hsub : {U : Site l → ℝ | T < |centreScalar h W U|} ⊆ {U | ε ≤ G U} ∪ {U | ε ≤ (-G) U} := by
    intro U hU
    have e : centreScalar h W U = (∑ x, W x) / (l : ℝ) ^ 2 - G U / (l * h) := by
      simp only [centreScalar, hG]
      field_simp
    have h1 : T / 2 < |G U / (l * h)| := by
      have h2 := abs_sub ((∑ x, W x) / (l : ℝ) ^ 2) (G U / (l * h))
      have h3 : T < |centreScalar h W U| := hU
      rw [e] at h3
      linarith
    rw [abs_div, abs_of_pos (mul_pos hl hh), lt_div_iff₀ (mul_pos hl hh)] at h1
    have h4 : ε ≤ |G U| := by
      have : ε = T / 2 * (l * h) := by rw [hε]; ring
      linarith
    exact le_abs.1 h4
  have tail : ∀ X : (Site l → ℝ) → ℝ, ProbabilityTheory.HasSubgaussianMGF X 1 (noiseLaw l) →
      noiseLaw l {U | ε ≤ X U} ≤ ENNReal.ofReal (Real.exp (-(((l * h) * T) ^ 2 / 8))) := by
    intro X hX
    have h1 := hX.measure_ge_le hε0
    have e : -ε ^ 2 / (2 * ((1 : NNReal) : ℝ)) = -(((l * h) * T) ^ 2 / 8) := by
      rw [NNReal.coe_one, hε]; ring
    rw [e, measureReal_def] at h1
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2 h1
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact add_le_add (tail G hGsub) (tail (-G) hGsub.neg)

end AndersonEdge
