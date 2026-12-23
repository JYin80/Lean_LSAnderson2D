module

public import Anderson2D.HostWarm.Assembly
public import Anderson2D.ShortPath.AuxPath
public import Anderson2D.ShortPath.Run
public import Anderson2D.ShortPath.Count

/-!
# Proposition 20: the warm host in the transition range

Proposition 20 [low:M:warm]: the assignment, the residuals, the host root and the sources of short
paths.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder
open Anderson2D.Assign

noncomputable section

namespace Anderson2D.ShortPath

/-- The exponents of §28 in base `D`: the ordinary and the terminal loss, the second cutoff, the
argument of `ρ_D`, the power of (28.6) [low:M:6], and exact installation in `M`. -/
theorem rp_exponents :
    (0.00012 - 0.00018 : ℝ) = -0.00006 ∧ (-1.2 + 0.05 - 0.00018 : ℝ) = -1.15018 ∧
    (0.00012 - 0.04 : ℝ) < -0.0105 ∧ (0.0035 - 0.0105 + 2 * bcExp + bjExp : ℝ) < -0.003 ∧
    (-0.003 * (63 / 950) + 2 * bcExp + bjExp : ℝ) < -0.00018 ∧
    (0.00014 + 1e-4 * (2 * bcExp + bjExp) - 0.003 * (63 / 950) : ℝ) < 0 := by
  norm_num [bcExp, bjExp]

/-- The transition lines read the past only. -/
theorem mtT_past (CP CI Cb CZ Cc : ℝ) (θ : ℝ × ℝ) (n : ℕ) (F : Fr n) (l : ℕ) [NeZero l]
    (hk : StrictMono F.k) : PastProp F (MtT CP CI Cb CZ Cc θ F l) := by
  intro κ a b H hW j hj
  have h := hW j hj
  rwa [(hist_past hk H).1 j hj, H.cell j hj] at h

/-- Proposition 20 [low:M:warm] in the transition range. -/
theorem prop20 (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (hS : SourceRunStmt) (hT : TermRunStmt) (Mo : ℕ)
    (hMo : 60 ≤ Mo) :
    ∃ (CP d₁ am ap : ℝ) (Cb Cv : ℕ → ℝ), 0 < CP ∧ 0 < d₁ ∧ 0 < am ∧ am ≤ ap ∧
      WarmStmt (TsWindow κ) AdmPath HaT (fun _ 𝔟 => 𝔟 ^ (-(0.00018 : ℝ)))
        (fun _ 𝔟 => 𝔟 ^ (0.000016 : ℝ)) (fun M 𝔟 => M / 2 * 𝔟 ^
          (-(0.0105 : ℝ))) Mo CP d₁ am ap Cb Cv := by
  obtain ⟨Cc, hCc, hcells⟩ := cells_exist
  have hG := rg_path_export κ hκ Cc hCc prop_units
  obtain ⟨CP, CI, Cb', CZ, Cb, Cv, am, ap, hCP, hCZ, h3, h4, hP⟩ :=
    primAt_transition κ hκ Cc hCc (sets_two κ hκ Cc hG) Mo
  obtain ⟨Cw, d₁, hCw, hd, hA⟩ := path_aux κ hκ Cc hCc hG hS hT CP CI Cb' CZ Mo Cb Cv am ap hP
  obtain ⟨cY, Cν, h5, h6, hF⟩ := winOK_transition κ hκ
  exact ⟨CP, d₁, am, ap, Cb, Cv, hCP, hd, h3, h4,
    warm_out (TsWindow κ) _ AdmPath _ _ _ _ _ Cc hCc hcells Mo cY Cν CP Cw d₁ am ap Cb Cv hMo h5
      h6 hCP hCw ⟨h3, h4⟩ hF (mtT_past CP CI Cb' CZ) (price_transition κ hκ CP CI Cb' CZ hCP hCZ)
      (price_free (TsWindow κ) _ cY Cν h5 hF (mtT_met CP CI Cb' CZ hCZ)) hP hA⟩

/-- Proposition 20 [low:M:warm] in the transition range, without hypotheses. -/
theorem prop_short_paths (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (Mo : ℕ)
    (hMo : 60 ≤ Mo) :
    ∃ (CP d₁ am ap : ℝ) (Cb Cv : ℕ → ℝ), 0 < CP ∧ 0 < d₁ ∧ 0 < am ∧ am ≤ ap ∧
      WarmStmt (TsWindow κ) AdmPath HaT (fun _ 𝔟 => 𝔟 ^ (-(0.00018 : ℝ)))
        (fun _ 𝔟 => 𝔟 ^ (0.000016 : ℝ)) (fun M 𝔟 => M / 2 * 𝔟 ^
          (-(0.0105 : ℝ))) Mo CP d₁ am ap Cb Cv :=
  prop20 κ hκ (source_run source_pair stage_estimate) (term_run stage_dir) Mo hMo

end Anderson2D.ShortPath
