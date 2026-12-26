module

public import AndersonEdge.Cond.Base
public import AndersonEdge.Scaling.Main

/-!
# The inputs of the conditional sample mean on the logarithmic strip

The inputs of §70 [conditional] from the periodic tests alone, by (2.11) [eq:E], (69.1)
[disp:limit:1] and (69.3) [disp:limit:3].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Elementary inequalities for the constants -/

/-- The relative error `C L^{-η}` is at most one half once `L ≥ (2 C)^{1/η}`. -/
private theorem condNarrow_relError {C η L : ℝ} (hC : 0 < C) (hη : 0 < η) (hL : 0 < L)
    (h : (2 * C) ^ (1 / η) ≤ L) : C * L ^ (-η) ≤ 1 / 2 := by
  have h2C : 0 ≤ 2 * C := by positivity
  have e : 2 * C ≤ L ^ η := by
    have e1 : ((2 * C) ^ (1 / η)) ^ η = 2 * C := by
      rw [← Real.rpow_mul h2C, one_div, inv_mul_cancel₀ hη.ne', Real.rpow_one]
    rw [← e1]
    exact Real.rpow_le_rpow (by positivity) h hη.le
  rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

/-- The lower bound `c e^{-C |v|}` of the limiting density, halved, is at least `e^{-A (1 + |u|)}`
for `|v| ≤ |u| + 2`. -/
private theorem condNarrow_lower_row {c C A u v : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hA : 2 * C + |Real.log (c / 2)| ≤ A) (hv : |v| ≤ |u| + 2) :
    Real.exp (-(A * (1 + |u|))) ≤ c * Real.exp (-(C * |v|)) / 2 := by
  have w1 : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  rw [mul_div_right_comm, ← Real.exp_log (show 0 < c / 2 by positivity), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := neg_abs_le (Real.log (c / 2))
  have h2 : C * |v| ≤ C * (2 * (1 + |u|)) := by gcongr; linarith [abs_nonneg u]
  have h3 : |Real.log (c / 2)| ≤ |Real.log (c / 2)| * (1 + |u|) :=
    le_mul_of_one_le_right (abs_nonneg _) w1
  have h4 : (2 * C + |Real.log (c / 2)|) * (1 + |u|) ≤ A * (1 + |u|) := by gcongr
  linarith

/-- The length `L = min (h⁻¹) (l h)` is at least `e^x` when both sides of the minimum are. -/
private theorem condNarrow_log_le_sizeL {h x : ℝ} {l : ℕ} [NeZero l] (hh : 0 < h)
    (h1 : x ≤ Real.log (1 / h)) (h2 : Real.exp x ≤ l * h) :
    x ≤ Real.log ((Space.torus l (NeZero.pos l)).sizeL h) := by
  have hlh : 0 < (l : ℝ) * h := (Real.exp_pos x).trans_le h2
  have hpos : 0 < (Space.torus l (NeZero.pos l)).sizeL h := by
    simp only [Space.sizeL]
    exact lt_min (inv_pos.2 hh) hlh
  rw [Real.le_log_iff_exp_le hpos]
  simp only [Space.sizeL]
  refine le_min ?_ h2
  rw [← one_div, ← Real.le_log_iff_exp_le (by positivity)]
  exact h1

/-- The local upper density at every center `u`, §10 [two-cuts]. -/
private theorem condNarrow_upper : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ h u : ℝ, 0 < h → h ≤ 1 / 4 →
    ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l], r₀ ≤ l * h → ∀ J ⊆ Set.Icc (u - 2) (u + 2),
      MeasurableSet J →
      (Space.torus l (NeZero.pos l)).total (invDisorder h) (branchSet sg h J) (fun _ => 1) ≤
        ENNReal.ofReal (h ^ 2 * (C * (1 + |u|))) * volume J := by
  obtain ⟨r₀, c, C, hr, -, hC, H⟩ := period_density
  refine ⟨r₀, 2 * C, hr, by positivity, fun h u hh h4 sg hsg l _ hl J hJ hJm => ?_⟩
  have hside : (Space.torus l (NeZero.pos l)).SideGE (r₀ / h) := by
    simp only [Space.SideGE]
    exact (div_le_iff₀ hh).2 hl
  refine (H sg h (|u| + 2) hsg hh h4 (by linarith [abs_nonneg u]) J hJm (fun x hx => ?_)
    (.torus l (NeZero.pos l)) hside).2.trans ?_
  · have a := hJ hx
    have b := abs_le.1 (le_refl |u|)
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · gcongr ENNReal.ofReal ?_ * _
    have : C * (|u| + 2) ≤ 2 * C * (1 + |u|) := by nlinarith [abs_nonneg u]
    calc C * (|u| + 2) * h ^ 2 ≤ 2 * C * (1 + |u|) * h ^ 2 := by gcongr
      _ = _ := by ring

/-! ### The strip -/

/-- **The inputs of §70 [conditional] on the logarithmic strip**, without Propositions 15 [pr:lower]
and 16 [pr:upper]: "One can just use (69.1)-(69.2) for the narrower strip there", with
(69.3) [disp:limit:3] for the correlator and (2.11) [eq:E] for the density. -/
theorem base_narrow (hL : LastTest) (hG : GrowTest) : ∃ b : ℝ, 0 < b ∧
    BaseStmt fun h u => 0 < h ∧ h ≤ 1 / 20 ∧ |u| + 3 ≤ b * Real.log (1 / h) := by
  obtain ⟨C₀, C₁, h₀, c, C₂, hC₀, hC₁, hh₀, -, hc, hC₂, H⟩ := strip_correlator hL hG
  obtain ⟨ρ, hρ, -⟩ := edgeDensity_unique
  obtain ⟨b₀, η, Cd, L₀, hb₀, hη, hCd, hL₀, HD⟩ := density_physical hL hG hρ
  obtain ⟨cl, Cl, hcl, hCl, Hl⟩ := edgeDensity_ge hρ
  obtain ⟨r₀, Cu, hr₀, hCu, hup⟩ := condNarrow_upper
  have hC₀' : 0 < C₀ := lt_of_lt_of_le (by positivity) hC₀
  -- the threshold of the relative error
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, L₁ = max L₀ ((2 * Cd) ^ (1 / η)) := ⟨_, rfl⟩
  have hL₁0 : 0 < L₁ := by
    rw [hL₁]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨g, hg⟩ : ∃ g, g = 1 + |Real.log L₁| + |Real.log h₀| := ⟨_, rfl⟩
  have q1 := abs_nonneg (Real.log (cl / 2))
  have q2 := abs_nonneg (Real.log L₁)
  have q2' := abs_nonneg (Real.log h₀)
  have q3 : 0 < 3 / b₀ := by positivity
  have hg0 : 0 < g := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = min (min C₀⁻¹ b₀) (1 / g) := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    exact lt_min (lt_min (inv_pos.2 hC₀') hb₀) (one_div_pos.2 hg0)
  have hbC : b ≤ C₀⁻¹ := hb ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hbb : b ≤ b₀ := hb ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hbg : b ≤ 1 / g := hb ▸ min_le_right _ _
  obtain ⟨C, hC⟩ : ∃ C, C = 10 + C₁ + C₂ + r₀ + Cu + 2 * Cl + |Real.log (cl / 2)| +
    |Real.log L₁| + 3 / b₀ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by linarith
  refine ⟨b, hb0, C, c, by linarith, hc, ?_⟩
  rintro h u ⟨hh, hh20, hub⟩ sg hsg l _ hl
  have w1 : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have hCu1 : C ≤ C * (1 + |u|) := le_mul_of_one_le_right hC0 w1
  have hlog : 0 < Real.log (1 / h) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hh]
    linarith
  have hlogb : 3 * g ≤ Real.log (1 / h) := by
    have : 3 ≤ 1 / g * Real.log (1 / h) := by
      calc (3 : ℝ) ≤ b * Real.log (1 / h) := by linarith [abs_nonneg u]
        _ ≤ _ := by gcongr
    rwa [one_div_mul_eq_div, le_div_iff₀ hg0] at this
  have hh0' : h ≤ h₀ := by
    have e : Real.log (1 / h) = -Real.log h := by rw [one_div, Real.log_inv]
    rw [← Real.log_le_log_iff hh hh₀]
    linarith [neg_abs_le (Real.log h₀)]
  have hstrip : |u| + 3 ≤ C₀⁻¹ * Real.log (1 / h) := hub.trans (by gcongr)
  have hside : ∀ x ≤ C, x ≤ l * h := fun x hx => by
    have h1 := Real.add_one_le_exp (C * (1 + |u|))
    linarith
  refine ⟨fun J hJ hJm => ?_, fun J hJ hJm => ?_, fun J hJ hJm => ?_⟩
  · have hX : (Space.torus l (NeZero.pos l)).SideGE (Real.exp (C₁ * (1 + |u|)) / h) := by
      simp only [Space.SideGE]
      rw [div_le_iff₀ hh]
      exact (Real.exp_le_exp.2 (by gcongr; linarith)).trans hl
    have p := (H h u hh hh0' hstrip sg hsg J hJm hJ).2 _ hX
    refine pairLe_mono _ (fun d => ENNReal.ofReal_le_ofReal ?_) p
    have hCC : C₂ ≤ C := by linarith
    have e : (1 + |u|) ^ C₂ ≤ (1 + |u|) ^ C := Real.rpow_le_rpow_of_exponent_le w1 hCC
    gcongr
  · refine (hup h u hh (by linarith) sg hsg l (hside _ (by linarith)) J hJ hJm).trans ?_
    gcongr
    linarith
  · -- the density at the mesh `h` is at least half of the limiting density
    have hL1 : L₁ ≤ (Space.torus l (NeZero.pos l)).sizeL h := by
      have hx : Real.log L₁ ≤ C * (1 + |u|) := by linarith [le_abs_self (Real.log L₁)]
      have k := condNarrow_log_le_sizeL (l := l) (x := Real.log L₁) hh
        (by linarith [le_abs_self (Real.log L₁)]) ((Real.exp_le_exp.2 hx).trans hl)
      have hlh : 0 < (l : ℝ) * h := (Real.exp_pos _).trans_le hl
      have hpos : 0 < (Space.torus l (NeZero.pos l)).sizeL h := by
        simp only [Space.sizeL]
        exact lt_min (inv_pos.2 hh) hlh
      exact (Real.log_le_log_iff hL₁0 hpos).1 k
    have hbL : |u| + 3 ≤ b₀ * Real.log ((Space.torus l (NeZero.pos l)).sizeL h) := by
      rw [← div_le_iff₀' hb₀]
      have hx : (|u| + 3) / b₀ ≤ C * (1 + |u|) := by
        calc (|u| + 3) / b₀ ≤ 3 * (1 + |u|) / b₀ := by gcongr; linarith [abs_nonneg u]
          _ = 3 / b₀ * (1 + |u|) := by ring
          _ ≤ _ := by gcongr; linarith
      refine condNarrow_log_le_sizeL hh ?_ ((Real.exp_le_exp.2 hx).trans hl)
      rw [div_le_iff₀' hb₀]
      exact hub.trans (by gcongr)
    obtain ⟨ρl, -, h2, h3⟩ := HD h hh sg hsg (.torus l (NeZero.pos l))
      ((hL₁ ▸ le_max_left _ _ : L₀ ≤ L₁).trans hL1)
    have hJS : J ⊆ Set.Icc (-(b₀ * Real.log ((Space.torus l (NeZero.pos l)).sizeL h)))
        (b₀ * Real.log ((Space.torus l (NeZero.pos l)).sizeL h)) := fun x hx => by
      have a1 := hJ hx
      have a2 := abs_le.1 (le_refl |u|)
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have hrel : Cd * (Space.torus l (NeZero.pos l)).sizeL h ^ (-η) ≤ 1 / 2 :=
      condNarrow_relError hCd hη (hL₁0.trans_le hL1)
        ((hL₁ ▸ le_max_right _ _ : (2 * Cd) ^ (1 / η) ≤ L₁).trans hL1)
    rw [h2 J hJS hJm, ENNReal.ofReal_mul (sq_nonneg h), mul_assoc]
    gcongr
    rw [← setLIntegral_const]
    refine setLIntegral_mono_ae' hJm (ae_of_all _ fun v hv => ENNReal.ofReal_le_ofReal ?_)
    have h5 := Hl v
    have h6 : 0 < ρ v := lt_of_lt_of_le (by positivity) h5
    have h7 : ρ v / 2 ≤ ρl v := by
      have h8 := (abs_le.1 (h3 v (hJS hv))).1
      have h9 := mul_le_mul_of_nonneg_right hrel h6.le
      linarith
    have h10 : |v| ≤ |u| + 2 := by
      have a1 := hJ hv
      have a2 := abs_le.1 (le_refl |u|)
      rw [abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have hA : 2 * Cl + |Real.log (cl / 2)| ≤ C := by linarith
    have h11 := condNarrow_lower_row hcl hCl hA h10
    linarith

end AndersonEdge
