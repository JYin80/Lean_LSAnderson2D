module

public import AndersonEdge.Strip.Main
public import AndersonEdge.Volume.Integrated

/-!
# Changing the volume

The comparison of the kernels of two tori at a fixed energy, §69.4 [ss:limit:4], and
(69.5) [disp:limit:5] on tori: comparable periods, then all periods of scaled side at least `R`, for
both signs of the bonds and every order of the derivative in the energy.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- **The comparison at a fixed energy with a free error parameter,** §69.4 [ss:limit:4]: for every
order `m` of the derivative and every power `D` there is an order `D'` of the bound at large
distance such that the derivatives of the means differ by at most `C P^{-D}`. With `P = R` it gives
(69.5) [disp:limit:5], with `P = e^{√R}` the comparison of §71.1 [ss:support:1]. -/
theorem volume_deriv : ∃ R₀ : ℝ, 220 ≤ R₀ ∧ ∀ (m : ℕ) (D : ℝ), ∃ D' : ℝ, ∀ A : ℝ, 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ (h R P v : ℝ) (l₁ l₂ : ℕ) [NeZero l₁] [NeZero l₂], GapRange h R P l₁ →
    GapRange h R P l₂ → h ≤ 1 / 20 → R₀ ≤ R → |v| + 1 ≤ R / 2 → ∀ sg₁ sg₂, IsEdgeSign sg₁ →
    IsEdgeSign sg₂ → StripTail sg₁ h R P v A D' l₁ → StripTail sg₂ h R P v A D' l₂ →
    ∀ G : Curve → ℝ, IsBLTest G →
      |iteratedDeriv m (fun u => ∫ F, G F ∂curveKernel sg₁ h l₁ u) v -
        iteratedDeriv m (fun u => ∫ F, G F ∂curveKernel sg₂ h l₂ u) v| ≤ C * P ^ (-D) := by
  obtain ⟨R₀, hR₀, H⟩ := volume_integrated
  refine ⟨R₀, hR₀, fun m D => ?_⟩
  set d := max D 0 + m + 3 with hd
  have hd0 : 0 < d := by have := le_max_right D 0; positivity
  obtain ⟨D', H⟩ := H ((m + 2) * d + D)
  refine ⟨D', fun A hA => ?_⟩
  obtain ⟨C₁, hC₁, H⟩ := H A hA
  obtain ⟨Cs, hCs, Hs⟩ := smooth_compare m
  obtain ⟨C₃, hC₃, H3⟩ := curveMean_deriv (m + 1)
  refine ⟨Cs * (C₁ + C₃), by positivity, ?_⟩
  intro h R P v l₁ l₂ _ _ hR₁ hR₂ hh20 hR hv sg₁ sg₂ hsg₁ hsg₂ hf₁ hf₂ G hG
  have hP1 : 1 ≤ P := by linarith [hR₁.R_ge, hR₁.R_le]
  have hP0 : 0 < P := by linarith
  have hR00 : 0 ≤ R := by linarith [hR₁.R_ge]
  have g1 : GapRange h R R l₁ :=
    ⟨hR₁.h_pos, hR₁.h_le, hR₁.R_ge, le_rfl, hR₁.side_ge, hR₁.side_le⟩
  have g2 : GapRange h R R l₂ :=
    ⟨hR₂.h_pos, hR₂.h_le, hR₂.R_ge, le_rfl, hR₂.side_ge, hR₂.side_le⟩
  obtain ⟨s1, b1⟩ := H3 h R l₁ g1 sg₁ hsg₁ G hG
  obtain ⟨s2, b2⟩ := H3 h R l₂ g2 sg₂ hsg₂ G hG
  have key := Hs _ _ v (P ^ (-d)) (C₁ * P ^ (-((m + 2) * d + D))) (C₃ * R ^ (m + 1 + 2))
    (s1.of_le (by exact_mod_cast le_top)) (s2.of_le (by exact_mod_cast le_top))
    (Real.rpow_pos_of_pos hP0 _) (Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith))
    (fun z hz => H h R P v l₁ l₂ hR₁ hR₂ hh20 hR (by linarith [abs_nonneg v]) sg₁ sg₂ hsg₁ hsg₂
      hf₁ hf₂ z G hz hG)
    (fun u hu => ?_)
  · refine key.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCs.le
    rw [add_mul C₁ C₃]
    apply add_le_add
    · rw [← Real.rpow_mul hP0.le, mul_left_comm, ← Real.rpow_add hP0]
      refine le_of_eq ?_
      congr 2
      ring
    · rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hC₃.le
      calc P ^ (-d) * R ^ (m + 1 + 2) ≤ P ^ (-d) * P ^ (m + 1 + 2) := by
            gcongr
            exact hR₁.R_le
        _ = P ^ (-d + (m + 1 + 2 : ℕ)) := by rw [Real.rpow_add hP0, Real.rpow_natCast]
        _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le hP1 ?_
          push_cast
          linarith [le_max_left D 0]
  · have hu' : |u| ≤ R / 2 := by
      have : |u| - |v| ≤ |u - v| := abs_sub_abs_le_abs_sub u v
      linarith
    exact ⟨b1 u hu', b2 u hu'⟩

/-- The range of the energy in §69.2 [ss:limit:2] for the constants `C₀`, `C₂`:
`|v| + 3 ≤ C₀⁻¹ log(1/h)` and `R ≥ e^{C₂(1+|v|)}`. -/
structure StripRange (C₀ C₂ h R v : ℝ) : Prop where
  /-- The logarithmic strip. -/
  strip : |v| + 3 ≤ C₀⁻¹ * Real.log (1 / h)
  /-- The comparison size. -/
  size : Real.exp (C₂ * (1 + |v|)) ≤ R

/-- With `C₂ ≥ 3` the comparison size of §69.2 [ss:limit:2] is at least `20`, and the unit
neighbourhood of `v` lies in `|u| ≤ R / 2`. -/
private theorem change_range {C₀ C₂ h R v : ℝ} (hC : 3 ≤ C₂) (hS : StripRange C₀ C₂ h R v) :
    20 ≤ R ∧ |v| + 1 ≤ R / 2 := by
  have h0 := abs_nonneg v
  have h1 : Real.exp (3 * (1 + |v|)) ≤ R := le_trans (Real.exp_le_exp.2 (by gcongr)) hS.size
  have h2 : Real.exp 3 * (1 + 3 * |v|) ≤ R := by
    refine le_trans ?_ h1
    rw [show 3 * (1 + |v|) = 3 + 3 * |v| by ring, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp (3 * |v|)]
  have h3 : (20 : ℝ) ≤ Real.exp 3 := by
    have : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (20 : ℝ) ≤ 2.718 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
      _ = _ := by
        rw [← Real.exp_natCast_mul]
        norm_num
  constructor <;> nlinarith

/-- **(69.5) [disp:limit:5] for comparable periods.** The constants of the strip come first, then
the order `m` of the derivative and the power `D`, then `C`. For two periods with
`R / 2 ≤ s₁, s₂ ≤ 4R` at the same mesh and any two signs of the bonds, the derivatives of order `m`
in the energy of the means of a test differ by at most `C R^{-D}`; `m = 0` is the bound of the
bounded-Lipschitz distance. The premises are the periodic tests of §65.5 [ss:last-scale:5] and
§66.3 [ss:growing:3]. -/
theorem volume_change (hL : LastTest) (hG : GrowTest) : ∃ C₀ h₀ C₂ : ℝ, 2 * Real.pi ≤ C₀ ∧
    0 < h₀ ∧ h₀ ≤ 1 / 20 ∧ 3 ≤ C₂ ∧ ∀ (m : ℕ) (D : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ h R v : ℝ, 0 < h →
    h ≤ h₀ → StripRange C₀ C₂ h R v → ∀ (l₁ l₂ : ℕ) [NeZero l₁] [NeZero l₂], R / 2 ≤ l₁ * h →
    l₁ * h ≤ 4 * R → R / 2 ≤ l₂ * h → l₂ * h ≤ 4 * R → ∀ sg₁ sg₂, IsEdgeSign sg₁ →
    IsEdgeSign sg₂ → ∀ G : Curve → ℝ, IsBLTest G →
      |iteratedDeriv m (fun u => ∫ F, G F ∂curveKernel sg₁ h l₁ u) v -
        iteratedDeriv m (fun u => ∫ F, G F ∂curveKernel sg₂ h l₂ u) v| ≤ C * R ^ (-D) := by
  obtain ⟨C₀, h₀, C₂, hC₀, hh₀, hh₀', hC₂, HF⟩ := strip_far hL hG
  obtain ⟨R₀, hR₀, HV⟩ := volume_deriv
  refine ⟨C₀, min h₀ (1 / 20), max C₂ 3, hC₀, by positivity, min_le_right _ _, le_max_right _ _,
    fun m D => ?_⟩
  obtain ⟨D', HV⟩ := HV m D
  obtain ⟨A, hA, HF⟩ := HF (1 / 200) D' (by norm_num)
  obtain ⟨C, hC, HV⟩ := HV A hA
  obtain ⟨C₃, hC₃, H3⟩ := curveMean_deriv m
  refine ⟨C + 2 * C₃ * R₀ ^ (m + 2) * R₀ ^ max D 0, by positivity, ?_⟩
  intro h R v hh hhh hS l₁ l₂ _ _ g1 g2 g3 g4 sg₁ sg₂ hsg₁ hsg₂ G hGt
  obtain ⟨hR20, hv⟩ := change_range (le_max_right _ _) hS
  have hR1 : 1 ≤ R := by linarith
  have hh20 : h ≤ 1 / 20 := hhh.trans (min_le_right _ _)
  have r1 : GapRange h R R l₁ := ⟨hh, by linarith, hR20, le_rfl, g1, g2⟩
  have r2 : GapRange h R R l₂ := ⟨hh, by linarith, hR20, le_rfl, g3, g4⟩
  have e0 : 0 < R ^ (-D) := Real.rpow_pos_of_pos (by linarith) _
  rcases le_or_gt R₀ R with hR | hR
  · have far : ∀ {l : ℕ} [NeZero l] {sg : ℝ}, R / 2 ≤ l * h → IsEdgeSign sg →
        StripTail sg h R R v A D' l := by
      intro l _ sg hl hsg
      have side : (Space.torus l (NeZero.pos l)).SideGE (R / (2 * h)) := by
        change R / (2 * h) ≤ (l : ℝ)
        rw [div_le_iff₀ (by positivity)]
        linarith
      refine pairLe_mono _ (fun d => ?_) (HF h v R hh (hhh.trans (min_le_left _ _)) hS.strip
        (le_trans (Real.exp_le_exp.2 (by gcongr; exact le_max_left _ _)) hS.size) sg hsg
        (Set.Icc (v - 1) (v + 1)) measurableSet_Icc
        (Set.Icc_subset_Icc (by linarith) (by linarith)) _ side)
      by_cases hd : R / 200 ≤ h * d
      · rw [ite_eq_left hd, ite_eq_left (show 1 / 200 * R ≤ h * d by linarith)]
      · rw [ite_eq_right hd]
        exact le_top
    refine (HV h R R v l₁ l₂ r1 r2 hh20 hR hv sg₁ sg₂ hsg₁ hsg₂ (far g1 hsg₁) (far g3 hsg₂)
      G hGt).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have b1 := (H3 h R l₁ r1 sg₁ hsg₁ G hGt).2 v (by linarith)
    have b2 := (H3 h R l₂ r2 sg₂ hsg₂ G hGt).2 v (by linarith)
    have b3 : |iteratedDeriv m (fun u => ∫ F, G F ∂curveKernel sg₁ h l₁ u) v -
        iteratedDeriv m (fun u => ∫ F, G F ∂curveKernel sg₂ h l₂ u) v| ≤
          2 * C₃ * R ^ (m + 2) := by
      refine (abs_sub _ _).trans ?_
      linarith
    refine b3.trans ?_
    have c1 : R ^ D ≤ R₀ ^ max D 0 :=
      (Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left D 0)).trans
        (Real.rpow_le_rpow (by linarith) hR.le (le_max_right _ _))
    have c2 : 1 ≤ R₀ ^ max D 0 * R ^ (-D) := by
      calc (1 : ℝ) = R ^ D * R ^ (-D) := by
            rw [← Real.rpow_add (by linarith)]
            simp
        _ ≤ _ := by gcongr
    have c3 : R ^ (m + 2) ≤ R₀ ^ (m + 2) := by gcongr
    calc 2 * C₃ * R ^ (m + 2) ≤ 2 * C₃ * R₀ ^ (m + 2) * 1 := by
          rw [mul_one]
          gcongr
      _ ≤ 2 * C₃ * R₀ ^ (m + 2) * (R₀ ^ max D 0 * R ^ (-D)) := by gcongr
      _ ≤ _ := by nlinarith

/-- "Summing (69.5) [disp:limit:5] over doubled periods, with a last comparable period if
necessary", §69.4 [ss:limit:4]: the same bound for any two periods of scaled side at least `R`. -/
theorem volume_chain (hL : LastTest) (hG : GrowTest) : ∃ C₀ h₀ C₂ : ℝ, 2 * Real.pi ≤ C₀ ∧
    0 < h₀ ∧ h₀ ≤ 1 / 20 ∧ 3 ≤ C₂ ∧ ∀ (m : ℕ) (D : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ h R v : ℝ, 0 < h →
    h ≤ h₀ → StripRange C₀ C₂ h R v → ∀ (l₁ l₂ : ℕ) [NeZero l₁] [NeZero l₂], R ≤ l₁ * h →
    R ≤ l₂ * h → ∀ sg₁ sg₂, IsEdgeSign sg₁ → IsEdgeSign sg₂ → ∀ G : Curve → ℝ, IsBLTest G →
      |iteratedDeriv m (fun u => ∫ F, G F ∂curveKernel sg₁ h l₁ u) v -
        iteratedDeriv m (fun u => ∫ F, G F ∂curveKernel sg₂ h l₂ u) v| ≤ C * R ^ (-D) := by
  obtain ⟨C₀, h₀, C₂, a1, a2, a3, a4, H⟩ := volume_change hL hG
  refine ⟨C₀, h₀, C₂, a1, a2, a3, a4, fun m D => ?_⟩
  set d := max D 1 with hd
  have hd1 : 1 ≤ d := le_max_right _ _
  obtain ⟨C, hC, H⟩ := H m d
  refine ⟨2 * C, by positivity, fun h R v hh hhh hS l₁ l₂ _ _ g1 g2 sg₁ sg₂ hsg₁ hsg₂ G hGt => ?_⟩
  have hR1 : 1 ≤ R := by linarith [(change_range a4 hS).1]
  have mono : ∀ R' : ℝ, R ≤ R' → StripRange C₀ C₂ h R' v := fun R' hR =>
    ⟨hS.strip, hS.size.trans hR⟩
  have fin : ∀ l : ℕ, R ≤ l * h → 2 * C * (l * h) ^ (-d) ≤ 2 * C * R ^ (-D) := fun l hl => by
    gcongr
    exact (Real.rpow_le_rpow_of_nonpos (by linarith) hl (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith [le_max_left D 1]))
  have step : ∀ k l l' : ℕ, ∀ [NeZero l] [NeZero l'], l' - l ≤ k → R ≤ l * h → l ≤ l' → ∀ sg sg',
      IsEdgeSign sg → IsEdgeSign sg' →
      |iteratedDeriv m (fun u => ∫ F, G F ∂curveKernel sg h l u) v -
        iteratedDeriv m (fun u => ∫ F, G F ∂curveKernel sg' h l' u) v| ≤
          2 * C * (l * h) ^ (-d) := by
    intro k
    induction k with
    | zero =>
      intro l l' _ _ hk hl hll sg sg' hsg hsg'
      obtain rfl : l = l' := by omega
      have hx : 0 < (l * h : ℝ) := by linarith
      refine (H h (l * h) v hh hhh (mono _ hl) l l (by linarith) (by linarith)
        (by linarith) (by linarith) sg sg' hsg hsg' G hGt).trans ?_
      have := Real.rpow_pos_of_pos hx (-d)
      nlinarith
    | succ k ih =>
      intro l l' _ _ hk hl hll sg sg' hsg hsg'
      have hx : 0 < (l * h : ℝ) := by linarith
      have hp := Real.rpow_pos_of_pos hx (-d)
      have hll' : (l : ℝ) * h ≤ l' * h := by gcongr
      by_cases hc : l' ≤ 4 * l
      · have : (l' : ℝ) * h ≤ 4 * (l * h) := by
          have : (l' : ℝ) ≤ 4 * l := by exact_mod_cast hc
          nlinarith
        refine (H h (l * h) v hh hhh (mono _ hl) l l' (by linarith) (by linarith)
          (by linarith) this sg sg' hsg hsg' G hGt).trans ?_
        nlinarith
      · have hl0 : 0 < l := NeZero.pos l
        have : NeZero (2 * l) := ⟨by omega⟩
        have e : ((2 * l : ℕ) : ℝ) * h = 2 * (l * h) := by
          push_cast
          ring
        have s1 := H h (l * h) v hh hhh (mono _ hl) l (2 * l) (by linarith) (by linarith)
          (by rw [e]; linarith) (by rw [e]; linarith) sg sg' hsg hsg' G hGt
        have s2 := ih (2 * l) l' (by omega) (by rw [e]; linarith) (by omega) sg' sg' hsg' hsg'
        have s3 : (((2 * l : ℕ) : ℝ) * h) ^ (-d) ≤ 2⁻¹ * (l * h) ^ (-d) := by
          rw [e, Real.mul_rpow (by norm_num) hx.le]
          gcongr
          calc (2 : ℝ) ^ (-d) ≤ 2 ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2⁻¹ := by rw [Real.rpow_neg_one]
        refine (abs_sub_le _ _ _).trans ((add_le_add s1 s2).trans ?_)
        nlinarith
  rcases le_total l₁ l₂ with h1 | h1
  · exact (step _ l₁ l₂ le_rfl g1 h1 sg₁ sg₂ hsg₁ hsg₂).trans (fin l₁ g1)
  · rw [abs_sub_comm]
    exact (step _ l₂ l₁ le_rfl g2 h1 sg₂ sg₁ hsg₂ hsg₁).trans (fin l₂ g2)

end AndersonEdge
