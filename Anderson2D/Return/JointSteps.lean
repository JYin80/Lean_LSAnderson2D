module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Measure steps of the joint return estimate

Two steps of the proof of Lemma 14 [re:joint]: a set in a product whose sections are covered by
products of small sets has small product measure, with no measurable choice of the cover; and a
Gaussian vector pushed through a linear map with `d` protected directions of size at least `s`
lies in an `ε`-ball with probability at most `(ε / (s σ)) ^ d`, as in (18.13) [re:smallball].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Anderson2D.Return

/-- The failure bound `P(E ∩ Bad) ≤ r P(E)` of (18.11) [re:failure] for every incoming event. -/
def JointFailureBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Finc : MeasurableSpace Ω)
    (Bad : Set Ω) (r : ℝ) : Prop :=
  ∀ E : Set Ω, MeasurableSet[Finc] E → P (E ∩ Bad) ≤ ENNReal.ofReal r * P E

/-- Sections covered by products of sets of measures `≤ ρ i` give product measure
`≤ ν univ · ∏ ρ i`. -/
theorem section_product_bound {Ω₀ ι : Type*} [MeasurableSpace Ω₀] [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (ν : Measure Ω₀) [SFinite ν]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (S : Set (Ω₀ × ∀ i, α i))
    (hS : MeasurableSet S) (ρ : ι → ℝ≥0∞)
    (hcov : ∀ ω₀, ∃ C : ∀ i, Set (α i), (∀ i, μ i (C i) ≤ ρ i) ∧
      {x | (ω₀, x) ∈ S} ⊆ Set.pi Set.univ C) :
    ν.prod (Measure.pi μ) S ≤ ν Set.univ * ∏ i, ρ i := by
  rw [Measure.prod_apply hS]
  calc ∫⁻ ω₀, Measure.pi μ (Prod.mk ω₀ ⁻¹' S) ∂ν ≤ ∫⁻ _, ∏ i, ρ i ∂ν := by
        refine lintegral_mono fun ω₀ => ?_
        obtain ⟨C, hC, hsub⟩ := hcov ω₀
        calc Measure.pi μ (Prod.mk ω₀ ⁻¹' S) ≤ Measure.pi μ (Set.pi Set.univ C) :=
              measure_mono hsub
          _ = ∏ i, μ i (C i) := Measure.pi_pi μ C
          _ ≤ ∏ i, ρ i := Finset.prod_le_prod fun i _ => hC i
    _ = ν Set.univ * ∏ i, ρ i := by rw [lintegral_const, mul_comm]

/-- A standard real Gaussian gives mass at most `t` to an interval of length `2 t`: the
interval estimate in the proof of Lemma 14 [re:joint]. -/
theorem joint_gaussianReal_Icc_le (c t : ℝ) :
    gaussianReal 0 1 (Set.Icc (c - t) (c + t)) ≤ ENNReal.ofReal t := by
  have hpdf : ∀ x, gaussianPDF 0 1 x ≤ ENNReal.ofReal (1 / 2) := by
    intro x
    rw [gaussianPDF, gaussianPDFReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (2 : ℝ) ≤ √(2 * Real.pi * ((1 : NNReal) : ℝ)) := by
      rw [NNReal.coe_one, mul_one]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [Real.two_le_pi]
    have hinv : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) := by positivity
      rw [neg_div]
      linarith
    calc (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
          Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)))
        ≤ (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ 1 / 2 := by rw [mul_one]; exact hinv
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Set.Icc (c - t) (c + t), gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Set.Icc (c - t) (c + t), ENNReal.ofReal (1 / 2) := lintegral_mono hpdf
    _ = ENNReal.ofReal t := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

/-- (18.13) [re:smallball]: a linear map with `d = dim W` protected directions of size `≥ s`
puts Gaussian mass `≤ (ε / (s σ)) ^ d` on an `ε`-ball. -/
theorem smallBall_of_protected {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (U : E →ₗ[ℝ] F) (w : F) (W : Submodule ℝ E) (s σ ε : ℝ)
    (hs : 0 < s) (hσ : 0 < σ) (hε : 0 ≤ ε) (hW : ∀ v ∈ W, s * ‖v‖ ≤ ‖U v‖) :
    ((stdGaussian E).map (fun x => σ • x)) {x | ‖w + U x‖ ≤ ε} ≤
      ENNReal.ofReal ((ε / (s * σ)) ^ Module.finrank ℝ W) := by
  classical
  have ht : 0 ≤ ε / (s * σ) := div_nonneg hε (mul_pos hs hσ).le
  have hUc : Continuous U := LinearMap.continuous_of_finiteDimensional U
  have hA : MeasurableSet {x : E | ‖w + U x‖ ≤ ε} :=
    (isClosed_le (continuous_const.add hUc).norm continuous_const).measurableSet
  let bP := stdOrthonormalBasis ℝ Wᗮ
  let bQ := stdOrthonormalBasis ℝ Wᗮᗮ
  let b : OrthonormalBasis (Fin (Module.finrank ℝ Wᗮ) ⊕ Fin (Module.finrank ℝ Wᗮᗮ)) ℝ E :=
    (bP.prod bQ).map Wᗮ.orthogonalDecomposition.symm
  have hb_inr : ∀ j, b (Sum.inr j) = (bQ j : E) := by
    intro j
    simp [b]
  have hb_mem : ∀ j, b (Sum.inr j) ∈ W := by
    intro j
    rw [hb_inr]
    exact W.orthogonal_orthogonal.le (bQ j).property
  have hT : MeasurableSet ((fun x : Fin (Module.finrank ℝ Wᗮ) ⊕ Fin (Module.finrank ℝ Wᗮᗮ) → ℝ =>
      ∑ i, x i • b i) ⁻¹' ((fun x : E => σ • x) ⁻¹' {x : E | ‖w + U x‖ ≤ ε})) :=
    (hA.preimage (by fun_prop)).preimage (by fun_prop)
  rw [Measure.map_apply (by fun_prop) hA, stdGaussian_eq_map_pi_orthonormalBasis b,
    Measure.map_apply (by fun_prop) (hA.preimage (by fun_prop)),
    ← (measurePreserving_sumPiEquivProdPi_symm (fun _ => gaussianReal 0 1)).measure_preimage
      hT.nullMeasurableSet]
  refine (section_product_bound _ (fun _ : Fin (Module.finrank ℝ Wᗮᗮ) => gaussianReal 0 1) _
    (hT.preimage (MeasurableEquiv.measurable _)) (fun _ => ENNReal.ofReal (ε / (s * σ)))
    ?_).trans ?_
  · intro y₀
    let a : F := w + U (σ • ∑ i, y₀ i • b (Sum.inl i))
    let V : Submodule ℝ F := W.map U
    obtain ⟨v₀, hv₀W, hv₀⟩ : ∃ v₀ ∈ W, U v₀ = V.starProjection a :=
      Submodule.mem_map.mp (V.starProjection_apply_mem a)
    refine ⟨fun j => Set.Icc (-(inner ℝ (b (Sum.inr j)) v₀) / σ - ε / (s * σ))
      (-(inner ℝ (b (Sum.inr j)) v₀) / σ + ε / (s * σ)),
      fun j => joint_gaussianReal_Icc_le _ _, ?_⟩
    intro y₁ hy
    let z : E := ∑ j, y₁ j • b (Sum.inr j)
    have hz : z ∈ W := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hb_mem j)
    have hy' : ‖a + U (σ • z)‖ ≤ ε := by
      have h := hy
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
        Equiv.sumPiEquivProdPi_symm_apply, Fintype.sum_sum_type] at h
      convert h using 2
      simp only [a, z, smul_add, map_add, add_assoc]
    have key : s * ‖v₀ + σ • z‖ ≤ ε := by
      have hvW : v₀ + σ • z ∈ W := W.add_mem hv₀W (W.smul_mem σ hz)
      have hperp : a - V.starProjection a ∈ Vᗮ := V.sub_starProjection_mem_orthogonal a
      have hmem : U (v₀ + σ • z) ∈ V := Submodule.mem_map_of_mem hvW
      have heq : a + U (σ • z) = (a - V.starProjection a) + U (v₀ + σ • z) := by
        rw [map_add U v₀ (σ • z), hv₀]
        abel
      have h0 : inner ℝ (a - V.starProjection a) (U (v₀ + σ • z)) = 0 :=
        Submodule.inner_left_of_mem_orthogonal hmem hperp
      have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
      have hle : ‖U (v₀ + σ • z)‖ ≤ ‖a + U (σ • z)‖ := by
        rw [heq]
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        nlinarith [mul_self_nonneg ‖a - V.starProjection a‖]
      calc s * ‖v₀ + σ • z‖ ≤ ‖U (v₀ + σ • z)‖ := hW _ hvW
        _ ≤ ‖a + U (σ • z)‖ := hle
        _ ≤ ε := hy'
    intro j _
    have hcoord : inner ℝ (b (Sum.inr j)) z = y₁ j :=
      (b.orthonormal.comp _ Sum.inr_injective).inner_right_fintype y₁ j
    have habs : |inner ℝ (b (Sum.inr j)) (v₀ + σ • z)| ≤ ‖v₀ + σ • z‖ := by
      have h := abs_real_inner_le_norm (b (Sum.inr j)) (v₀ + σ • z)
      rwa [b.orthonormal.1, one_mul] at h
    rw [inner_add_right, real_inner_smul_right, hcoord] at habs
    set p := inner ℝ (b (Sum.inr j)) v₀
    have h1 : |p + σ * y₁ j| * s ≤ ε := by nlinarith [abs_nonneg (p + σ * y₁ j)]
    have h2 : |y₁ j - -p / σ| ≤ ε / (s * σ) := by
      have he : y₁ j - -p / σ = (p + σ * y₁ j) / σ := by field_simp; ring
      rw [he, abs_div, abs_of_pos hσ, div_le_div_iff₀ hσ (mul_pos hs hσ)]
      nlinarith
    rw [abs_sub_le_iff] at h2
    exact ⟨by linarith, by linarith⟩
  · have hprod : ∏ _ : Fin (Module.finrank ℝ Wᗮᗮ), ENNReal.ofReal (ε / (s * σ)) =
        ENNReal.ofReal ((ε / (s * σ)) ^ Module.finrank ℝ W) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow ht,
        W.orthogonal_orthogonal]
    rw [hprod, measure_univ, one_mul]

end Anderson2D.Return
