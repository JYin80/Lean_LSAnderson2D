module

public import AndersonEdge.Across.Main
public import AndersonEdge.Cond.Base
public import AndersonEdge.Join.Strip

/-!
# The inputs of the conditional sample mean for all centers

The inward range of the center `u`, and one pair of constants for all centers of §70 [conditional],
from Propositions 15 [pr:lower] and 16 [pr:upper] and the two last periodic tests.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-! ### Elementary inequalities for the constants -/

private theorem condInward_one_le (u : ℝ) : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]

/-- `x ≤ C` and `C ≥ 0` give `x ≤ e^{C (1 + |u|)}`. -/
private theorem condInward_le_exp {x C u : ℝ} (hC : 0 ≤ C) (hx : x ≤ C) :
    x ≤ Real.exp (C * (1 + |u|)) := by
  have h1 := Real.add_one_le_exp (C * (1 + |u|))
  have h2 : C ≤ C * (1 + |u|) := le_mul_of_one_le_right hC (condInward_one_le u)
  linarith

/-- The side condition of a torus with `l h ≥ x`. -/
private theorem condInward_side {l : ℕ} [NeZero l] {h x : ℝ} (hh : 0 < h) (hx : x ≤ l * h) :
    (Space.torus l (NeZero.pos l)).SideGE (x / h) := by
  simp only [Space.SideGE]
  exact (div_le_iff₀ hh).2 hx

/-- A correlator with rate `a` per unit of scaled length and prefactor `A` has the form of the
correlator bound of `BaseBounds`. -/
private theorem condInward_corr_row {A a c C u h : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hA : A ≤ C * (1 + |u|) ^ C) (ha : c * Real.exp (-(C * (1 + |u|))) ≤ a) (d : ℕ) :
    ENNReal.ofReal (A * Real.exp (-(a * (h * d)))) ≤ ENNReal.ofReal (C * (1 + |u|) ^ C *
      Real.exp (-(c * (h * d) * Real.exp (-(C * (1 + |u|)))))) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : c * (h * d) * Real.exp (-(C * (1 + |u|))) ≤ a * (h * d) := by
    calc _ = c * Real.exp (-(C * (1 + |u|))) * (h * d) := by ring
      _ ≤ _ := by gcongr
  have h0 : 0 ≤ C * (1 + |u|) ^ C := by positivity
  exact (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans (by gcongr)

/-- The local upper density at every center `u`: no test and no condition on `u`,
§10 [two-cuts]. -/
private theorem condInward_upper : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ h u : ℝ, 0 < h → h ≤ 1 / 4 →
    ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l], r₀ ≤ l * h → ∀ J ⊆ Set.Icc (u - 2) (u + 2),
      MeasurableSet J →
      (Space.torus l (NeZero.pos l)).total (invDisorder h) (branchSet sg h J) (fun _ => 1) ≤
        ENNReal.ofReal (h ^ 2 * (C * (1 + |u|))) * volume J := by
  obtain ⟨r₀, c, C, hr, -, hC, H⟩ := period_density
  refine ⟨r₀, 2 * C, hr, by positivity, fun h u hh h4 sg hsg l _ hl J hJ hJm => ?_⟩
  refine (H sg h (|u| + 2) hsg hh h4 (by linarith [abs_nonneg u]) J hJm (fun x hx => ?_)
    (.torus l (NeZero.pos l)) (condInward_side hh hl)).2.trans ?_
  · have := hJ hx
    have h2 := abs_le.1 (le_refl |u|)
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  · gcongr ENNReal.ofReal ?_ * _
    have : C * (|u| + 2) ≤ 2 * C * (1 + |u|) := by nlinarith [abs_nonneg u]
    calc C * (|u| + 2) * h ^ 2 ≤ 2 * C * (1 + |u|) * h ^ 2 := by gcongr
      _ = _ := by ring

/-! ### The two halves of a window -/

/-- The mean density is additive over two disjoint sets of scaled energies. -/
private theorem condInward_total_union (X : Space) {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {J₁ J₂ : Set ℝ} (h₁ : MeasurableSet J₁) (h₂ : MeasurableSet J₂) (hd : Disjoint J₁ J₂) :
    X.total (invDisorder h) (branchSet sg h (J₁ ∪ J₂)) (fun _ => 1) =
      X.total (invDisorder h) (branchSet sg h J₁) (fun _ => 1) +
        X.total (invDisorder h) (branchSet sg h J₂) (fun _ => 1) := by
  have hM : 0 < invDisorder h := by
    unfold invDisorder
    positivity
  obtain ⟨ρ, -, -, H⟩ := X.exists_density hM
  have m1 := (measurableSet_branchSet_iff hsg hh J₁).2 h₁
  have m2 := (measurableSet_branchSet_iff hsg hh J₂).2 h₂
  have hinj : Function.Injective (branchEnergy sg h) := by
    intro x y hxy
    have hs : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
    have e : ∀ v, invDisorder h * (shiftedEdge h - sg * branchEnergy sg h v) = v := by
      intro v
      unfold branchEnergy invDisorder
      rw [← mul_assoc, hs]
      field_simp
      ring
    have := congrArg (fun E => invDisorder h * (shiftedEdge h - sg * E)) hxy
    simpa only [e] using this
  have hu : branchSet sg h (J₁ ∪ J₂) = branchSet sg h J₁ ∪ branchSet sg h J₂ :=
    Set.image_union _ _ _
  rw [H _ _ ((measurableSet_branchSet_iff hsg hh _).2 (h₁.union h₂)) measurable_const,
    H _ _ m1 measurable_const, H _ _ m2 measurable_const, hu,
    lintegral_union (μ := volume) (A := branchSet sg h J₁) m2
      ((Set.disjoint_image_iff hinj).2 hd)]

/-- A window within two units of `u` is cut at `u` into two windows within one unit of `u - 1` and
of `u + 1`. -/
private theorem condInward_halves {u : ℝ} {J : Set ℝ} (hJ : J ⊆ Set.Icc (u - 2) (u + 2))
    (hJm : MeasurableSet J) : ∃ J₁ J₂ : Set ℝ, J = J₁ ∪ J₂ ∧ Disjoint J₁ J₂ ∧ MeasurableSet J₁ ∧
      MeasurableSet J₂ ∧ J₁ ⊆ Set.Icc (u - 1 - 1) (u - 1 + 1) ∧
        J₂ ⊆ Set.Icc (u + 1 - 1) (u + 1 + 1) := by
  refine ⟨J ∩ Set.Iio u, J ∩ Set.Ici u, ?_, ?_, hJm.inter measurableSet_Iio,
    hJm.inter measurableSet_Ici, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← Set.inter_union_distrib_left, Set.Iio_union_Ici, Set.inter_univ]
  · rw [Set.disjoint_left]
    rintro x ⟨-, a⟩ ⟨-, b⟩
    exact absurd a (not_lt.2 b)
  · have a := (hJ hx.1).1
    have b : x < u := hx.2
    constructor <;> linarith
  · have a := (hJ hx.1).2
    have b : u ≤ x := hx.2
    constructor <;> linarith

/-! ### The ranges -/

/-- The inward range, also for `u > c_λ`: (67.1) [eq:commonblock] for the correlator, the local
upper density, and (68.6) [disp:lower:5] for the lower density, §70 [conditional]. -/
theorem base_inward (hLo : LowerStmt) (hUp : UpperStmt) (hG : GrowTest) :
    ∃ u₁ h₀ d₁ : ℝ, 0 < h₀ ∧ 0 < d₁ ∧
      BaseStmt fun h u => 0 < h ∧ h ≤ h₀ ∧ u₁ ≤ u ∧ h ^ 2 * (u - edgeShift h) ≤ d₁ := by
  obtain ⟨C₀, c₀, C₃, d₀, hC₀, hc₀, hC₃, hd₀, -, H⟩ := commonUpper_of hUp hG
  obtain ⟨u₀, hu₀, H'⟩ := H (C₃ + 2) (by linarith)
  obtain ⟨c, lam₀, ul, dl, hc, hc', hl₀, hdl, hlow, -⟩ := acrossBounds_of_lower hLo
  obtain ⟨r₀, Cu, hr₀, hCu, hup⟩ := condInward_upper
  set u₁ := max u₀ (max ul 0) + 1 with hu₁
  have k1 : u₀ + 1 ≤ u₁ := by
    rw [hu₁]
    gcongr
    exact le_max_left _ _
  have k2 : ul + 1 ≤ u₁ := by
    rw [hu₁]
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  set d₁ := min d₀ dl / 2 with hd₁
  have hd1 : 0 < d₁ := by
    have := lt_min hd₀ hdl
    positivity
  set h₀ := min (min lam₀ (1 / 4)) (√d₁) with hh₀
  have hh0 : 0 < h₀ := lt_min (lt_min hl₀ (by norm_num)) (Real.sqrt_pos.2 hd1)
  set C := 20 + 9 * C₀ + r₀ + Cu + 2 * C₃ with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨u₁, h₀, d₁, hh0, hd1, C, c₀, by linarith, hc₀, ?_⟩
  rintro h u ⟨hh, hh', huu, hd⟩ sg hsg l _ hl
  have a1 : h ≤ lam₀ := hh'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have a2 : h ≤ 1 / 4 := hh'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have a3 : h ^ 2 ≤ d₁ := by
    calc h ^ 2 ≤ √d₁ ^ 2 := by gcongr; exact hh'.trans (min_le_right _ _)
      _ = d₁ := Real.sq_sqrt hd1.le
  have hu0 : 0 ≤ u := by linarith
  have habs : |u| = u := abs_of_nonneg hu0
  have w1 := condInward_one_le u
  have hside : ∀ x : ℝ, x ≤ C * (1 + |u|) → Real.exp x ≤ l * h := fun x hx =>
    (Real.exp_le_exp.2 hx).trans hl
  have hside' : ∀ x ≤ C, x ≤ l * h := fun x hx => (condInward_le_exp hC0 hx).trans hl
  -- the margin at both shifted centers
  have hcen : ∀ v : ℝ, v ≤ u + 1 → h ^ 2 * (v - edgeShift h) ≤ min d₀ dl := fun v hv => by
    have : h ^ 2 * (v - edgeShift h) ≤ h ^ 2 * (u - edgeShift h) + h ^ 2 := by
      nlinarith [sq_nonneg h]
    linarith
  -- one half of a window, centered at `v`
  have hhalf : ∀ (v : ℝ) (J : Set ℝ), u - 1 ≤ v → v ≤ u + 1 → MeasurableSet J →
      J ⊆ Set.Icc (v - 1) (v + 1) →
      ((Space.torus l (NeZero.pos l)).PairLe sg h J fun d => ENNReal.ofReal (C * (1 + |u|) ^ C *
        Real.exp (-(c₀ * (h * d) * Real.exp (-(C * (1 + |u|))))))) ∧
      ENNReal.ofReal (h ^ 2 * Real.exp (-(C * (1 + |u|)))) * volume J ≤
        (Space.torus l (NeZero.pos l)).total (invDisorder h) (branchSet sg h J) fun _ => 1 := by
    intro v J hv1 hv2 hJm hJ
    have hv0 : 0 ≤ v := by linarith
    have hv3 : v ≤ 1 + |u| := by
      rw [habs]
      linarith
    refine ⟨?_, ?_⟩
    · have hten : 10 * Real.exp (C₃ * v) ≤ l * h := by
        have e10 : (10 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
        calc 10 * Real.exp (C₃ * v) ≤ Real.exp 10 * Real.exp (C₃ * v) := by gcongr
          _ = Real.exp (10 + C₃ * v) := (Real.exp_add _ _).symm
          _ ≤ _ := hside _ (by
            have := mul_le_mul_of_nonneg_left hv3 hC₃.le
            nlinarith)
      have p := ((H' v h sg (by linarith) hh ((hcen v hv2).trans (min_le_left _ _)) hsg J hJm
        hJ).2.1 (.torus l (NeZero.pos l)) (condInward_side hh hten)).pairs
      have e : ∀ d : ℕ, c₀ * (h * d / Real.exp (C₃ * v)) = c₀ / Real.exp (C₃ * v) * (h * d) :=
        fun d => by ring
      simp only [e] at p
      refine pairLe_mono _ (fun d => condInward_corr_row hh hC0 ?_ ?_ d) p
      · have e1 : (1 + |u|) ^ 2 ≤ (1 + |u|) ^ C := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le w1 (by
            push_cast
            linarith)
        have e2 : (2 + v) ^ 2 ≤ 9 * (1 + |u|) ^ 2 := by nlinarith
        calc C₀ * (2 + v) ^ 2 ≤ C₀ * (9 * (1 + |u|) ^ 2) := by gcongr
          _ = 9 * C₀ * (1 + |u|) ^ 2 := by ring
          _ ≤ C * (1 + |u|) ^ C := by gcongr; linarith
      · rw [div_eq_mul_inv, ← Real.exp_neg]
        have hCC : C₃ * v ≤ C * (1 + |u|) := mul_le_mul (by linarith) hv3 hv0 hC0
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hCC)) hc₀.le
    · have hthree : 3 * Real.exp (6 * (c * (v + 1))) ≤ l * h := by
        have e3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
        calc 3 * Real.exp (6 * (c * (v + 1))) ≤ Real.exp 3 * Real.exp (6 * (c * (v + 1))) := by
              gcongr
          _ = Real.exp (3 + 6 * (c * (v + 1))) := (Real.exp_add _ _).symm
          _ ≤ _ := hside _ (by nlinarith)
      refine le_trans ?_ (hlow h hh a1 sg hsg v (by linarith)
        ((hcen v hv2).trans (min_le_right _ _)) J hJ hJm (.torus l (NeZero.pos l))
        (condInward_side hh hthree))
      gcongr
      have : 1.5 * (c * v) ≤ C * (1 + |u|) := by nlinarith
      linarith
  refine ⟨fun J hJ hJm => ?_, fun J hJ hJm => ?_, fun J hJ hJm => ?_⟩
  · obtain ⟨J₁, J₂, rfl, hdis, m1, m2, s1, s2⟩ := condInward_halves hJ hJm
    exact pairLe_union _ hsg hh m1 m2 hdis (hhalf (u - 1) J₁ le_rfl (by linarith) m1 s1).1
      (hhalf (u + 1) J₂ (by linarith) le_rfl m2 s2).1
  · refine (hup h u hh a2 sg hsg l (hside' _ (by linarith)) J hJ hJm).trans ?_
    gcongr
    linarith
  · obtain ⟨J₁, J₂, rfl, hdis, m1, m2, s1, s2⟩ := condInward_halves hJ hJm
    rw [condInward_total_union _ hsg hh m1 m2 hdis, measure_union hdis m2, mul_add]
    exact add_le_add (hhalf (u - 1) J₁ le_rfl (by linarith) m1 s1).2
      (hhalf (u + 1) J₂ (by linarith) le_rfl m2 s2).2

/-- The centers of §70 [conditional]: the mesh is small, the center is at most the fixed margin
`d₀ / h²` inside the free band and at most `d₀ / h²` outside the shifted edge. This contains every
family with `h² |u| → 0`. -/
structure SampleRange (h₀ d₀ h u : ℝ) : Prop where
  /-- The mesh is positive. -/
  pos : 0 < h
  /-- The mesh is at most `h₀`. -/
  le : h ≤ h₀
  /-- The inward side: the energy of `u` is at least `4 - d₀` in modulus. -/
  inner : h ^ 2 * (u - edgeShift h) ≤ d₀
  /-- The outer side: `h² |u|` is small. -/
  outer : h ^ 2 * -u ≤ d₀

/-- **The inputs of §70 [conditional] for all centers**, with one pair of constants. -/
theorem base_full (hLo : LowerStmt) (hUp : UpperStmt) (hL : LastTest) (hG : GrowTest) :
    ∃ h₀ d₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 / 20 ∧ 0 < d₀ ∧ BaseStmt (SampleRange h₀ d₀) := by
  obtain ⟨s₁, d₁, hs₁, hd₁, P1⟩ := base_outer
  obtain ⟨u₁, h₀, d₂, hh₀, hd₂, P2⟩ := base_inward hLo hUp hG
  obtain ⟨h₁, hh₁, P3⟩ := base_compact hL (max s₁ u₁)
  refine ⟨min (min h₀ h₁) (1 / 20), min d₁ d₂, by positivity, min_le_right _ _, by positivity, ?_⟩
  -- the outer and the compact range together, then the inward range
  have P13 := baseStmt_union
    (R := fun h u => (0 < h ∧ u ≤ -s₁ ∧ h ^ 2 * |u| ≤ d₁) ∨
      (0 < h ∧ h ≤ h₁ ∧ |u| ≤ max s₁ u₁))
    P1 P3 (fun h u hr => hr.elim (·.1) (·.1)) (fun h u hr => hr)
  refine baseStmt_union P13 P2 (fun h u hr => hr.pos) fun h u hr => ?_
  have b1 : h ≤ h₀ := hr.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have b2 : h ≤ h₁ := hr.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  rcases le_or_gt u (-s₁) with h1 | h1
  · refine Or.inl (Or.inl ⟨hr.pos, h1, ?_⟩)
    rw [abs_of_nonpos (by linarith)]
    exact hr.outer.trans (min_le_left _ _)
  rcases le_or_gt u₁ u with h2 | h2
  · exact Or.inr ⟨hr.pos, b1, h2, hr.inner.trans (min_le_right _ _)⟩
  · refine Or.inl (Or.inr ⟨hr.pos, b2, abs_le.2 ⟨?_, h2.le.trans (le_max_right _ _)⟩⟩)
    linarith [le_max_left s₁ u₁]

end AndersonEdge
