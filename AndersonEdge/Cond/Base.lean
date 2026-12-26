module

public import AndersonEdge.Join.Bounded
public import AndersonEdge.Plane.Rare
public import AndersonEdge.Strip.Outer

/-!
# The inputs of the conditional sample mean at one torus

The correlator, the local upper density and the lower density of §70 [conditional] for windows
within two units of the center `u`, with a prefactor polynomial in `1 + |u|` and lengths and side
at most `e^{C (1 + |u|)}`, in the outer and the compact range of `u`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The first two inputs of §70 [conditional] on one torus, for every Borel set `J` within two units
of `u`; so they hold for the windows of length two centered within one unit of `u`. -/
structure BaseBounds (C c sg h u : ℝ) (l : ℕ) [NeZero l] : Prop where
  /-- The correlator with a prefactor polynomial in `1 + |u|` and length at most
  `e^{C (1 + |u|)}`. -/
  corr : ∀ J ⊆ Set.Icc (u - 2) (u + 2), MeasurableSet J →
    (Space.torus l (NeZero.pos l)).PairLe sg h J fun d => ENNReal.ofReal (C * (1 + |u|) ^ C *
      Real.exp (-(c * (h * d) * Real.exp (-(C * (1 + |u|))))))
  /-- The local upper density `C (1 + |u|)` for scaled counts per scaled area. -/
  upper : ∀ J ⊆ Set.Icc (u - 2) (u + 2), MeasurableSet J →
    (Space.torus l (NeZero.pos l)).total (invDisorder h) (branchSet sg h J) (fun _ => 1) ≤
      ENNReal.ofReal (h ^ 2 * (C * (1 + |u|))) * volume J
  /-- The lower density `e^{-C (1 + |u|)}`. -/
  lower : ∀ J ⊆ Set.Icc (u - 2) (u + 2), MeasurableSet J →
    ENNReal.ofReal (h ^ 2 * Real.exp (-(C * (1 + |u|)))) * volume J ≤
      (Space.torus l (NeZero.pos l)).total (invDisorder h) (branchSet sg h J) fun _ => 1

/-- The inputs of §70 [conditional] in a range `R` of the mesh `h` and the center `u`, with one pair
of constants for both edges and every torus of scaled side at least `e^{C (1 + |u|)}`. -/
def BaseStmt (R : ℝ → ℝ → Prop) : Prop :=
  ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ h u : ℝ, R h u → ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l],
    Real.exp (C * (1 + |u|)) ≤ l * h → BaseBounds C c sg h u l

/-! ### Elementary inequalities for the constants -/

private theorem condBase_one_le (u : ℝ) : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]

/-- `x ≤ C` and `C ≥ 0` give `x ≤ e^{C (1 + |u|)}`. -/
private theorem condBase_le_exp {x C u : ℝ} (hC : 0 ≤ C) (hx : x ≤ C) :
    x ≤ Real.exp (C * (1 + |u|)) := by
  have h1 := Real.add_one_le_exp (C * (1 + |u|))
  have h2 : C ≤ C * (1 + |u|) := le_mul_of_one_le_right hC (condBase_one_le u)
  linarith

/-- The side condition of a torus with `l h ≥ x`. -/
private theorem condBase_side {l : ℕ} [NeZero l] {h x : ℝ} (hh : 0 < h) (hx : x ≤ l * h) :
    (Space.torus l (NeZero.pos l)).SideGE (x / h) := by
  simp only [Space.SideGE]
  exact (div_le_iff₀ hh).2 hx

/-- A correlator with rate `a` per unit of scaled length and prefactor `A` has the form of the
correlator bound of `BaseBounds`. -/
private theorem condBase_corr_row {A a c C u h : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hA : A ≤ C * (1 + |u|) ^ C) (ha : c * Real.exp (-(C * (1 + |u|))) ≤ a) (d : ℕ) :
    ENNReal.ofReal (A * Real.exp (-(a * (h * d)))) ≤ ENNReal.ofReal (C * (1 + |u|) ^ C *
      Real.exp (-(c * (h * d) * Real.exp (-(C * (1 + |u|)))))) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : c * (h * d) * Real.exp (-(C * (1 + |u|))) ≤ a * (h * d) := by
    calc _ = c * Real.exp (-(C * (1 + |u|))) * (h * d) := by ring
      _ ≤ _ := by gcongr
  have h0 : 0 ≤ C * (1 + |u|) ^ C := by positivity
  exact (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans (by gcongr)

/-- The bounds survive a larger constant `C` and a smaller rate `c`. -/
private theorem condBase_mono {C c C' c' sg h u : ℝ} {l : ℕ} [NeZero l] (hh : 0 < h) (hC : 0 ≤ C)
    (hCC : C ≤ C') (hc : 0 ≤ c') (hcc : c' ≤ c) (H : BaseBounds C c sg h u l) :
    BaseBounds C' c' sg h u l := by
  have h1 := condBase_one_le u
  refine ⟨fun J hJ hJm => pairLe_mono _ (fun d => ?_) (H.corr J hJ hJm),
    fun J hJ hJm => (H.upper J hJ hJm).trans ?_, fun J hJ hJm => le_trans ?_ (H.lower J hJ hJm)⟩
  · refine ENNReal.ofReal_le_ofReal ?_
    have e : (1 + |u|) ^ C ≤ (1 + |u|) ^ C' := Real.rpow_le_rpow_of_exponent_le h1 hCC
    have hC' : 0 ≤ C' := hC.trans hCC
    have e0 : 0 ≤ c * (h * d) := mul_nonneg (hc.trans hcc) (by positivity)
    gcongr
  · gcongr
  · gcongr

/-- One pair of constants serves two ranges, and a smaller range keeps the constants: no window is
divided between two ranges, §70 [conditional]. -/
theorem baseStmt_union {R₁ R₂ R : ℝ → ℝ → Prop} (h₁ : BaseStmt R₁) (h₂ : BaseStmt R₂)
    (h₀ : ∀ h u, R h u → 0 < h) (hR : ∀ h u, R h u → R₁ h u ∨ R₂ h u) : BaseStmt R := by
  obtain ⟨C₁, c₁, h1, h2, H⟩ := h₁
  obtain ⟨C₂, c₂, h3, h4, H'⟩ := h₂
  refine ⟨max C₁ C₂, min c₁ c₂, h1.trans (le_max_left _ _), lt_min h2 h4, ?_⟩
  intro h u hhu sg hsg l _ hl
  have hc : 0 ≤ min c₁ c₂ := (lt_min h2 h4).le
  have h5 := condBase_one_le u
  rcases hR h u hhu with k | k
  · exact condBase_mono (h₀ h u hhu) (by linarith) (le_max_left _ _) hc (min_le_left _ _)
      (H h u k sg hsg l ((Real.exp_le_exp.2 (by gcongr; exact le_max_left _ _)).trans hl))
  · exact condBase_mono (h₀ h u hhu) (by linarith) (le_max_right _ _) hc (min_le_right _ _)
      (H' h u k sg hsg l ((Real.exp_le_exp.2 (by gcongr; exact le_max_right _ _)).trans hl))

/-- The local upper density at every center `u`: no test and no condition on `u`,
§10 [two-cuts]. -/
private theorem condBase_upper : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ h u : ℝ, 0 < h → h ≤ 1 / 4 →
    ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l], r₀ ≤ l * h → ∀ J ⊆ Set.Icc (u - 2) (u + 2),
      MeasurableSet J →
      (Space.torus l (NeZero.pos l)).total (invDisorder h) (branchSet sg h J) (fun _ => 1) ≤
        ENNReal.ofReal (h ^ 2 * (C * (1 + |u|))) * volume J := by
  obtain ⟨r₀, c, C, hr, -, hC, H⟩ := period_density
  refine ⟨r₀, 2 * C, hr, by positivity, fun h u hh h4 sg hsg l _ hl J hJ hJm => ?_⟩
  refine (H sg h (|u| + 2) hsg hh h4 (by linarith [abs_nonneg u]) J hJm (fun x hx => ?_)
    (.torus l (NeZero.pos l)) (condBase_side hh hl)).2.trans ?_
  · have := hJ hx
    have h2 := abs_le.1 (le_refl |u|)
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  · gcongr ENNReal.ofReal ?_ * _
    have : C * (|u| + 2) ≤ 2 * C * (1 + |u|) := by nlinarith [abs_nonneg u]
    calc C * (|u| + 2) * h ^ 2 ≤ 2 * C * (1 + |u|) * h ^ 2 := by gcongr
      _ = _ := by ring

/-! ### The two ranges -/

/-- The growing outer range: (4.2) [fmm:corr] at the fixed exterior parameter, the local upper
density, and Theorem 6 [main:rare] for the lower density when `h √|u|` is small,
§70 [conditional]. -/
theorem base_outer : ∃ s₁ d₁ : ℝ, 1 ≤ s₁ ∧ 0 < d₁ ∧
    BaseStmt fun h u => 0 < h ∧ u ≤ -s₁ ∧ h ^ 2 * |u| ≤ d₁ := by
  obtain ⟨sX, co, Co, hsX, hco, hCo, hout⟩ := outer_pairs
  obtain ⟨r₀, Cu, hr₀, hCu, hup⟩ := condBase_upper
  obtain ⟨⟨Q, hQ⟩, hr⟩ := rare_holds
  obtain ⟨cε, -, hR, hhR, δ, hδ, sR, S, hsR, hrare⟩ := hr Q hQ 1 one_pos
  set s₁ := max (sX + 2) (max sR (2 / δ)) with hs₁
  have k1 : sX + 2 ≤ s₁ := le_max_left _ _
  have k2 : sR ≤ s₁ := (le_max_left _ _).trans (le_max_right _ _)
  have k3 : 2 / δ ≤ s₁ := (le_max_right _ _).trans (le_max_right _ _)
  set q := |2 / gnConst + 1| with hq
  have hq0 : 0 ≤ q := abs_nonneg _
  set C := 1000 + r₀ + |S| + Co + Cu + q with hC
  have hS0 := abs_nonneg S
  have hC0 : 0 ≤ C := by positivity
  refine ⟨s₁, min (1 / 16) (hR ^ 2), by linarith, lt_min (by norm_num) (by positivity), C, co,
    by linarith, hco, ?_⟩
  rintro h u ⟨hh, hu, hd⟩ sg hsg l _ hl
  have hu0 : u ≤ 0 := by linarith
  have habs : |u| = -u := abs_of_nonpos hu0
  have hup1 : 1 ≤ |u| := by rw [habs]; linarith
  have hsu : 1 ≤ √|u| := Real.one_le_sqrt.2 hup1
  have hsq : (h * √|u|) ^ 2 = h ^ 2 * |u| := by rw [mul_pow, Real.sq_sqrt (abs_nonneg u)]
  have hsm : h * √|u| ≤ 1 / 4 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hsq]
    exact hd.trans ((min_le_left _ _).trans (by norm_num))
  have hsR' : h * √|u| ≤ hR := by
    refine le_of_sq_le_sq ?_ hhR.le
    rw [hsq]
    exact hd.trans (min_le_right _ _)
  have h4 : h ≤ 1 / 4 := by nlinarith
  have hX : h * √sX ≤ 1 := by
    have : √sX ≤ √|u| := Real.sqrt_le_sqrt (by rw [habs]; linarith)
    nlinarith
  have hside : ∀ x ≤ C, x ≤ l * h := fun x hx => (condBase_le_exp hC0 hx).trans hl
  have w1 := condBase_one_le u
  refine ⟨fun J hJ hJm => ?_, fun J hJ hJm => ?_, fun J hJ hJm => ?_⟩
  · have p := (hout h hh hX sg hsg J hJm fun x hx => by linarith [(hJ hx).2]).2
      (.torus l (NeZero.pos l)) (condBase_side hh (hside _ (by linarith)))
    refine pairLe_mono _ (fun d => condBase_corr_row hh hC0 ?_ ?_ d) p
    · have : (1 : ℝ) ≤ (1 + |u|) ^ C := Real.one_le_rpow w1 hC0
      nlinarith
    · exact mul_le_of_le_one_right hco.le
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  · refine (hup h u hh h4 sg hsg l (hside _ (by linarith)) J hJ hJm).trans ?_
    gcongr
    linarith
  · rcases eq_or_ne (volume J) 0 with h0 | h0
    · rw [h0, mul_zero]
      exact zero_le
    have hv := volume_branchSet hsg hh J
    have h2pos : ENNReal.ofReal (h ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    have hs2 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
    have hwin : ∀ E ∈ branchSet sg h J,
        |sg * E - (shiftedEdge h + h ^ 2 * |u|)| ≤ δ * (h ^ 2 * |u|) := by
      rintro _ ⟨v, hv', rfl⟩
      have e : sg * branchEnergy sg h v - (shiftedEdge h + h ^ 2 * |u|) = h ^ 2 * (u - v) := by
        rw [branchEnergy, ← mul_assoc, hs2, habs]
        ring
      rw [e, abs_mul, abs_of_nonneg (sq_nonneg h)]
      have h5 : |u - v| ≤ 2 := by
        have := hJ hv'
        rw [abs_le]
        constructor <;> linarith [this.1, this.2]
      have h6 : 2 ≤ δ * |u| := by
        have : 2 / δ ≤ |u| := by rw [habs]; linarith
        rwa [div_le_iff₀' hδ] at this
      calc h ^ 2 * |u - v| ≤ h ^ 2 * (δ * |u|) := by gcongr; exact h5.trans h6
        _ = _ := by ring
    have hsideS : S ≤ l * (h * √|u|) := by
      have h7 := hside |S| (by linarith)
      calc S ≤ |S| := le_abs_self S
        _ ≤ l * h * 1 := by rw [mul_one]; exact h7
        _ ≤ l * h * √|u| := by gcongr
        _ = _ := by ring
    have r := (hrare h |u| hh (by rw [habs]; linarith) hsR' sg hsg (branchSet sg h J)
      ((measurableSet_branchSet_iff hsg hh J).2 hJm)
      (by rw [hv]; exact pos_iff_ne_zero.2 (mul_ne_zero h2pos h0)) hwin
      (.torus l (NeZero.pos l)) (condBase_side (by positivity) hsideS)).1
    refine le_trans ?_ r
    rw [hv, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (h ^ 2)]
    gcongr
    have h8 : (2 / gnConst + 1) * |u| ≤ C * (1 + |u|) := by
      have h9 : 2 / gnConst + 1 ≤ C := (le_abs_self _).trans (by linarith)
      calc (2 / gnConst + 1) * |u| ≤ C * |u| := by gcongr
        _ ≤ _ := by gcongr; linarith
    linarith

/-- The compact range: the bounded version of the last periodic test of
§65.5 [ss:last-scale:5] and the density bounds of §10 [two-cuts], §70 [conditional]. -/
theorem base_compact (hL : LastTest) (U : ℝ) : ∃ h₀ : ℝ, 0 < h₀ ∧
    BaseStmt fun h u => 0 < h ∧ h ≤ h₀ ∧ |u| ≤ U := by
  obtain ⟨C₀, c₀, hC₀, hc₀, H⟩ := boundedUpper_of hL
  set U' := |U| + 2 with hU'
  have hU0 : 0 ≤ U' := by positivity
  obtain ⟨N, lam₀, hN, hl₀, hl₀', H2, -⟩ := H U' hU0
  set T := 2 + U' with hT
  have hT1 : 1 ≤ T := by linarith
  set C := 2 + C₀ * T ^ 2 + 10 * N + |Real.log c₀| with hC
  have hlog := abs_nonneg (Real.log c₀)
  have hT2 : 0 ≤ C₀ * T ^ 2 := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hTT : C₀ * T ≤ C₀ * T ^ 2 := by gcongr; nlinarith
  have hC1 : 1 ≤ C := by linarith
  refine ⟨lam₀, hl₀, C, c₀, by linarith, hc₀, ?_⟩
  rintro h u ⟨hh, hh', hu⟩ sg hsg l _ hl
  have hside : ∀ x ≤ C, x ≤ l * h := fun x hx => (condBase_le_exp hC0 hx).trans hl
  have w1 := condBase_one_le u
  have hsub : ∀ J ⊆ Set.Icc (u - 2) (u + 2), J ⊆ Set.Icc (-U') U' := fun J hJ x hx => by
    have a := hJ hx
    have b := abs_le.1 (hu.trans (le_abs_self U))
    constructor <;> linarith [a.1, a.2]
  have key : ∀ J ⊆ Set.Icc (u - 2) (u + 2), MeasurableSet J →
      CommonBounds C₀ c₀ h T N sg J (.torus l (NeZero.pos l)) := fun J hJ hJm =>
    (H2 h sg hh hh' hsg J hJm (hsub J hJ)).2 _ (condBase_side hh (hside _ (by linarith)))
  refine ⟨fun J hJ hJm => ?_, fun J hJ hJm => ?_, fun J hJ hJm => ?_⟩
  · have e : ∀ d : ℕ, c₀ * (h * d / N) = c₀ / N * (h * d) := fun d => by ring
    have p := (key J hJ hJm).pairs
    simp only [e] at p
    refine pairLe_mono _ (fun d => condBase_corr_row hh hC0 ?_ ?_ d) p
    · have : (1 : ℝ) ≤ (1 + |u|) ^ C := Real.one_le_rpow w1 hC0
      nlinarith
    · rw [div_eq_mul_inv, Real.exp_neg]
      gcongr
      exact condBase_le_exp hC0 (by linarith)
  · refine (key J hJ hJm).upper.trans ?_
    gcongr ENNReal.ofReal ?_ * _
    have : C₀ * T ≤ C * (1 + |u|) := by nlinarith
    nlinarith [sq_nonneg h]
  · refine le_trans ?_ (key J hJ hJm).lower
    gcongr ENNReal.ofReal ?_ * _
    have h1 : Real.exp (-(C * (1 + |u|))) ≤ c₀ * Real.exp (-(C₀ * T ^ 2)) := by
      rw [← Real.exp_log hc₀, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h2 : C ≤ C * (1 + |u|) := le_mul_of_one_le_right hC0 w1
      have h3 := neg_abs_le (Real.log c₀)
      linarith
    nlinarith [sq_nonneg h]

end AndersonEdge
