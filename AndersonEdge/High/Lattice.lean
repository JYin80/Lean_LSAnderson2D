module

public import AndersonEdge.High.Space
public import AndersonEdge.Plane.Packet

/-!
# Theorem 7

The rate, the profile and the bounded radius at a fixed exterior energy, and Theorem 7
[main:lattice]. The classification of the ground state is not used.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### The window at unit mesh -/

/-- At `s = λ⁻²` the mesh `λ√s` is one. -/
private theorem highLattice_mesh {lam : ℝ} (hl : 0 < lam) : lam * Real.sqrt (lam ^ 2)⁻¹ = 1 := by
  rw [Real.sqrt_inv, Real.sqrt_sq hl.le, mul_inv_cancel₀ hl.ne']

/-- The shift `λ² c_λ` of (2.1) [eq:shift] lies between zero and `λ` for `λ ≤ 1`. -/
private theorem highLattice_shift {lam : ℝ} (hl : 0 < lam) (hl1 : lam ≤ 1) :
    0 ≤ lam ^ 2 * edgeShift lam ∧ lam ^ 2 * edgeShift lam ≤ lam := by
  have h0 : 0 ≤ Real.log lam⁻¹ := Real.log_nonneg ((one_le_inv₀ hl).2 hl1)
  have h1 : Real.log lam⁻¹ ≤ lam⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hl)
  have e : edgeShift lam = Real.log lam⁻¹ / (2 * Real.pi) := by
    rw [edgeShift, invDisorder, ← inv_pow, Real.log_pow]
    push_cast
    ring
  have h2 : 0 ≤ edgeShift lam := by rw [e]; positivity
  have h3 : edgeShift lam ≤ lam⁻¹ - 1 := by
    rw [e]
    exact (div_le_self h0 (by linarith [Real.pi_gt_three])).trans h1
  refine ⟨mul_nonneg (sq_nonneg _) h2, (mul_le_mul_of_nonneg_left h3 (sq_nonneg lam)).trans ?_⟩
  have h4 : lam ^ 2 * (lam⁻¹ - 1) = lam - lam ^ 2 := by
    field_simp
  rw [h4]
  linarith [sq_nonneg lam]

/-- The parameters of Theorem 7 [main:lattice] satisfy `SpaceWindow` at `h₀ = 1`, `s = λ⁻²`, for
a small window of energies and small disorder. -/
private theorem highLattice_window {δ δ₁ : ℝ} (hδ₁ : 0 < δ₁) (s₀ S : ℝ) : ∃ δ' > (0 : ℝ),
    ∃ lam₀ > (0 : ℝ), ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ,
    MeasurableSet J → (∀ E ∈ J, |sg * E - (4 + δ)| ≤ δ') → ∀ X : Space, X.SideGE S →
      SpaceWindow 1 δ δ₁ s₀ S sg lam (lam ^ 2)⁻¹ J X := by
  have h0 : 0 < |s₀| + 1 := by positivity
  have hu : (|s₀| + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg s₀])
  refine ⟨δ₁ / 2, half_pos hδ₁, min (δ₁ / 2) (|s₀| + 1)⁻¹, lt_min (half_pos hδ₁) (inv_pos.2 h0),
    fun lam hl hl' sg hsg J hJ hE X hX => ?_⟩
  have hl1 : lam ≤ 1 := hl'.trans ((min_le_right _ _).trans hu)
  have hlδ : lam ≤ δ₁ / 2 := hl'.trans (min_le_left _ _)
  have hh := highLattice_mesh hl
  have hs : lam ^ 2 * (lam ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hl.ne')
  have hs1 : 1 ≤ (lam ^ 2)⁻¹ := (one_le_inv₀ (pow_pos hl 2)).2 (pow_le_one₀ hl.le hl1)
  have hs0 : s₀ ≤ (lam ^ 2)⁻¹ := by
    have h4 : |s₀| + 1 ≤ lam⁻¹ := (le_inv_comm₀ h0 hl).2 (hl'.trans (min_le_right _ _))
    have h5 : lam⁻¹ ≤ (lam ^ 2)⁻¹ := inv_anti₀ (pow_pos hl 2) (by nlinarith)
    linarith [le_abs_self s₀]
  refine
    { sign := hsg
      lam_pos := hl
      one_le := hs1
      s_ge := hs0
      h_le := hh.le
      h_near := by rw [hh, sub_self, abs_zero]; exact hδ₁.le
      meas := hJ
      energy := fun E hEJ => ?_
      side := by rw [hh, div_one]; exact hX }
  rw [hs, mul_one, mul_one, shiftedEdge]
  obtain ⟨h1, h2⟩ := highLattice_shift hl hl1
  have h3 := abs_le.1 (hE E hEJ)
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2]

/-- A space of side at least `S` has side at least every smaller number. -/
private theorem highLattice_side {X : Space} {S S' : ℝ} (h : X.SideGE S) (hS : S' ≤ S) :
    X.SideGE S' := by
  cases X with
  | plane => trivial
  | torus l hl => exact hS.trans h

/-! ### Theorem 7 -/

/-- The first clause of Theorem 7 [main:lattice]: the rate `I₁(δ)` and the profile. -/
theorem lattice_rate {δ : ℝ} (hδ : 0 < δ) : ∀ ε > (0 : ℝ), ∃ cε > (0 : ℝ), ∃ δ' > (0 : ℝ),
    ∃ lam₀ > (0 : ℝ), ∃ S : ℝ, ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J → 0 < volume J →
    (∀ E ∈ J, |sg * E - (4 + δ)| ≤ δ') → ∀ X : Space, X.SideGE S →
      ENNReal.ofReal (Real.exp (-(latticeRate δ + ε) / lam ^ 2)) * volume J ≤
        X.total (invDisorder lam) J (fun _ => 1) ∧
      X.total (invDisorder lam) J (fun _ => 1) ≤
        ENNReal.ofReal (Real.exp (-(latticeRate δ - ε) / lam ^ 2)) * volume J ∧
      X.FarBound (invDisorder lam) J sg (NearMinimizer δ ε) (Real.exp (-cε / lam ^ 2)) := by
  intro ε hε
  obtain ⟨a, s, S, ha, h1⟩ := space_density zero_le_one le_rfl hδ hε
  obtain ⟨c, a', s', S', hc, ha', h2⟩ := space_shape zero_le_one le_rfl hδ hε
  obtain ⟨d, hd, m, hm, w⟩ := highLattice_window (δ := δ) ha s S
  obtain ⟨d', hd', m', hm', w'⟩ := highLattice_window (δ := δ) ha' s' S'
  refine ⟨c, hc, min d d', lt_min hd hd', min m m', lt_min hm hm', max S S',
    fun lam hl hl' sg hsg J hJ _ hE X hX => ?_⟩
  obtain ⟨p1, p2⟩ := h1 _ _ _ _ X (w lam hl (hl'.trans (min_le_left _ _)) sg hsg J hJ
    (fun E h => (hE E h).trans (min_le_left _ _)) X (highLattice_side hX (le_max_left _ _)))
  have p3 := h2 _ _ _ _ X (w' lam hl (hl'.trans (min_le_right _ _)) sg hsg J hJ
    (fun E h => (hE E h).trans (min_le_right _ _)) X (highLattice_side hX (le_max_right _ _)))
  have hrate : meshRate 1 δ = latticeRate δ := by
    simpa using (meshRate_scale one_pos δ).1
  have hnear : NearSet 1 δ (lam * Real.sqrt (lam ^ 2)⁻¹) ε = NearMinimizer δ ε :=
    funext fun g => propext (nearSet_one δ _ ε g)
  rw [hrate, ← neg_mul, ← div_eq_mul_inv] at p1 p2
  rw [hnear, ← neg_mul, ← div_eq_mul_inv] at p3
  exact ⟨p1, p2, p3⟩

/-- The bounded radius at a fixed exterior energy, Theorem 7 [main:lattice]. The bound does not
depend on the tolerance of the profile. -/
theorem lattice_radius {δ : ℝ} (hδ : 0 < δ) : ∃ R c δ' lam₀ S : ℝ, 0 < c ∧ 0 < δ' ∧ 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J →
    0 < volume J → (∀ E ∈ J, |sg * E - (4 + δ)| ≤ δ') → ∀ X : Space, X.SideGE S →
      X.IntensityTail (invDisorder lam) J (fun _ r => R < r) (Real.exp (-c / lam ^ 2)) := by
  obtain ⟨R, c, a, s, S, hc, ha, h1⟩ := space_radius zero_le_one le_rfl hδ
  obtain ⟨d, hd, m, hm, w⟩ := highLattice_window (δ := δ) ha s S
  refine ⟨R, c, d, m, S, hc, hd, hm, fun lam hl hl' sg hsg J hJ hv hE X hX => ?_⟩
  have h := h1 _ _ _ _ X (w lam hl hl' sg hsg J hJ hE X hX) hv
  simp only [highLattice_mesh hl, one_mul] at h
  rwa [← neg_mul, ← div_eq_mul_inv] at h

/-- Theorem 7 [main:lattice]. -/
theorem lattice_holds : LatticeTarget :=
  ⟨fun _ hδ => ⟨lattice_rate hδ, lattice_radius hδ⟩, high_zero_radius, high_density⟩

end AndersonEdge
