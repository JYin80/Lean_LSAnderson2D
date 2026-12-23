module

public import Anderson2D.Spectral.VariationPlane
public import Anderson2D.Spectral.Decay
public import Anderson2D.Count.DensityMass
public import Anderson2D.Count.WindowMass
public import Anderson2D.Count.SmallPlane
public import Anderson2D.Count.LargePlane
public import Anderson2D.Statement.Bulk
public import Anderson2D.Statement.PlaneMono

/-!
# The plane part of Theorem 1

The plane part of Theorem 1 [thm:bulk] from the torus clauses and the row estimate (48.5)
[win:physical].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-- The plane part of Theorem 1 [thm:bulk] from the torus variation and count clauses and the
row estimate (48.5) [win:physical]. -/
theorem planeTarget_of_torus (h₂ : TorusVariationTarget) (h₃ : TorusCountTarget)
    (hR : RowTarget) : PlaneTarget := by
  intro κ a hκ hκ4 ha
  have hPV := planeVariation_of_torus h₂
  obtain ⟨cv, Cv, C₀v, Mv, hcv, hCv, hC₀v, hMv, hv⟩ := hPV κ hκ hκ4
  -- the same clause on `I_{κ/2}`, which contains every window at large `M`
  obtain ⟨cw, Cw, C₀w, Mw, hcw, -, -, -, hvw⟩ := hPV (κ / 2) (by linarith) (by linarith)
  obtain ⟨ct, Ct, Mt, hct, -, -, ht⟩ := windowMass_of_torus h₃ κ a hκ hκ4 ha
  obtain ⟨cL, cs, Cs, Ms, hcL, hcL1, hcs, hCs, -, hs⟩ :=
    smallMassPlane_of_row hR κ a hκ hκ4 ha
  obtain ⟨cH, cl, Cl, Ml, hcH, hcl, hCl, -, hl⟩ :=
    largeMassPlane_of_variation hPV κ a hκ hκ4 ha
  obtain ⟨Mb, -, hb⟩ := energyWindow_subset_bulk hκ ha
  -- the smallest rate, the largest constants and the largest threshold
  obtain ⟨c, hc, hcvc, hctc, hcsc, hclc⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ cv ∧ c ≤ ct ∧ c ≤ cs ∧ c ≤ cl :=
    ⟨min (min cv ct) (min cs cl), lt_min (lt_min hcv hct) (lt_min hcs hcl),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨C, hCvC, hCtC, hCsC, hClC⟩ :
      ∃ C : ℝ, Cv ≤ C ∧ Ct ≤ C ∧ Cs / ct ≤ C ∧ Cl / ct ≤ C :=
    ⟨max (max Cv Ct) (max (Cs / ct) (Cl / ct)),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨M₀, hMvM, hMwM, hMtM, hMsM, hMlM, hMbM⟩ :
      ∃ M₀ : ℝ, Mv ≤ M₀ ∧ Mw ≤ M₀ ∧ Mt ≤ M₀ ∧ Ms ≤ M₀ ∧ Ml ≤ M₀ ∧ Mb ≤ M₀ :=
    ⟨max (max (max Mv Mw) (max Mt Ms)) (max Ml Mb),
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨cL, cH, c, C, C₀v, M₀, hcL, hcL1.trans_lt hcH, hc, hCv.trans_le hCvC, hC₀v,
    hMv.trans_le hMvM, fun M hM => ?_⟩
  have hM0 : 0 < M := zero_lt_one.trans (hMv.trans_le (hMvM.trans hM))
  have hK : ∀ E, 0 ≤ scale M E := fun E =>
    div_nonneg hM0.le (add_nonneg zero_le_one (le_max_right _ _))
  -- the almost sure spectral assertions, on `I_κ` and on `I_{κ/2}`
  have hPP := purePointAE hcv hM0
    (fun x y => hv M (hMvM.trans hM) x y (bulk κ) measurableSet_Icc subset_rfl)
  have hPPw := purePointAE hcw hM0
    (fun x y => hvw M (hMwM.trans hM) x y (bulk (κ / 2)) measurableSet_Icc subset_rfl)
  refine ⟨spectralKernel M, ae_of_all _ (isSpectralKernel_spectralKernel M),
    fun x y J hJ hJκ => planeVariationBound_mono (hv M (hMvM.trans hM) x y J hJ hJκ) hM0.le
      hc.le hcvc hCvC le_rfl, hPP, fun E hE => ?_⟩
  have hW := hb M (hMbM.trans hM) E hE
  have hSW : ∀ᵐ ω ∂planeLaw, SimpleOn M ω (energyWindow M a E) :=
    hPPw.mono fun ω hω e he => hω.2.1 e (hW he)
  -- the mean anchored count is the mean window mass at the origin
  have hn := lintegral_anchoredCount_true hM0 (W := energyWindow M a E) isClosed_Icc hW
    (hPPw.mono fun ω hω => ⟨hω.1, hω.2.1⟩)
  obtain ⟨hm1, hm2, hm3⟩ := aemeasurable_planeCounts hM0 a E cL cH
  obtain ⟨hlo, hhi⟩ := ht M (hMtM.trans hM) E hE
  have hsm := hs M (hMsM.trans hM) E hE hSW
  have hlg := hl M (hMlM.trans hM) E hE hSW
  have hq : 0 ≤ height M E ^ 2 / M := div_nonneg (sq_nonneg _) hM0.le
  -- an absolute bound `A h²/M` with `A ≤ C' c_t` is a ratio bound `C'` against the count
  have key : ∀ A C' : ℝ, 0 ≤ A → A ≤ C' * ct →
      ENNReal.ofReal A * ENNReal.ofReal (height M E ^ 2 / M) ≤
        ENNReal.ofReal C' * ∫⁻ ω, anchoredCount M (energyWindow M a E)
          (fun _ _ => True) ω ∂planeLaw := by
    intro A C' hA hAC
    have hC' : 0 ≤ C' := (mul_nonneg_iff_of_pos_right hct).1 (hA.trans hAC)
    calc ENNReal.ofReal A * ENNReal.ofReal (height M E ^ 2 / M)
        ≤ ENNReal.ofReal (C' * ct) * ENNReal.ofReal (height M E ^ 2 / M) := by
          gcongr
      _ = ENNReal.ofReal C' * ENNReal.ofReal (ct * height M E ^ 2 / M) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hC' hct.le), ← ENNReal.ofReal_mul hC']
          congr 1
          ring
      _ ≤ _ := by
          rw [hn]
          gcongr
  refine ⟨hm1, hm2, hm3, ?_, ?_, ?_, ?_⟩
  · rw [hn]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlo
    gcongr
  · rw [hn]
    refine hhi.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  · refine hsm.trans (key _ _ (mul_nonneg hCs.le (Real.exp_pos _).le) ?_)
    have he : Real.exp (-cs * scale M E) ≤ Real.exp (-c * scale M E) :=
      Real.exp_le_exp.2 (by nlinarith [hK E])
    have h1 : Cs ≤ C * ct := (div_le_iff₀ hct).1 hCsC
    calc Cs * Real.exp (-cs * scale M E) ≤ (C * ct) * Real.exp (-c * scale M E) :=
          mul_le_mul h1 he (Real.exp_pos _).le (hCs.le.trans h1)
      _ = C * Real.exp (-c * scale M E) * ct := by ring
  · refine hlg.trans (key _ _ (mul_nonneg hCl.le (Real.exp_pos _).le) ?_)
    have he : Real.exp (-Real.exp (cl * scale M E)) ≤ Real.exp (-Real.exp (c * scale M E)) :=
      Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2 (by nlinarith [hK E])))
    have h1 : Cl ≤ C * ct := (div_le_iff₀ hct).1 hClC
    calc Cl * Real.exp (-Real.exp (cl * scale M E))
        ≤ (C * ct) * Real.exp (-Real.exp (c * scale M E)) :=
          mul_le_mul h1 he (Real.exp_pos _).le (hCl.le.trans h1)
      _ = C * Real.exp (-Real.exp (c * scale M E)) * ct := by ring

/-! ### Checks -/

/- Consumer form: the plane target enters Theorem 1 [thm:bulk] as the fourth target. -/
example (h₁ : FractionalTarget) (h₂ : TorusVariationTarget) (h₃ : TorusCountTarget)
    (hR : RowTarget) : BulkTheorem :=
  bulkTheorem_of_targets h₁ h₂ h₃ (planeTarget_of_torus h₂ h₃ hR)

/- One point: `κ = a = 1`, disorder `max M₀ 40`, energy `0`, the sites `(0, 0)` and `(1, 0)`,
and `J = [-1, 1]`. -/
example (h₂ : TorusVariationTarget) (h₃ : TorusCountTarget) (hR : RowTarget) :
    ∃ cLow cHigh c C C₀ M₀ : ℝ, 0 < cLow ∧ cLow < cHigh ∧ 0 < c ∧ 0 < C ∧ 0 < C₀ ∧ 1 < M₀ ∧
      ∃ μ : (Plane → ℝ) → Plane → Plane → ComplexMeasure ℝ,
        planeVariationBound (max M₀ 40) c C C₀ μ (Set.Icc (-1) 1) (0, 0) (1, 0) ∧
        planeCountBound (max M₀ 40) 1 0 cLow cHigh c C := by
  obtain ⟨cLow, cHigh, c, C, C₀, M₀, hl, hlh, hc, hC, hC₀, hM₀, hM⟩ :=
    planeTarget_of_torus h₂ h₃ hR 1 1 one_pos (by norm_num) one_pos
  obtain ⟨μ, -, hvar, -, hcount⟩ := hM (max M₀ 40) (le_max_left _ _)
  have h0 : (0 : ℝ) ∈ bulk 1 := by constructor <;> norm_num
  have hJ : Set.Icc (-1 : ℝ) 1 ⊆ bulk 1 := Set.Icc_subset_Icc (by norm_num) (by norm_num)
  exact ⟨cLow, cHigh, c, C, C₀, M₀, hl, hlh, hc, hC, hC₀, hM₀, μ,
    hvar _ _ _ measurableSet_Icc hJ, hcount 0 h0⟩

end Anderson2D

#print axioms Anderson2D.planeTarget_of_torus
