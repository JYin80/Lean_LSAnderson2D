module

public import Anderson2D.Spatial.Action
public import Anderson2D.Grid.Azuma

/-!
# The step decomposition and the test family

The decomposition of the generator increment at each grid step, the drift and step bounds,
and the test family of §6.2.4 (primitives, hats, offsets, the piece schedule, the test bounds
and the constant `K`) on a node track.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Spatial

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The step decomposition at step `j` (node `k₀ + j`):
`𝓛⁻_{j+1} − 𝓛_j + Δ_j 𝓛_jΓ_j⁻¹𝓛_j = Δ_j ℛ_j + 1_box√v_j ∑_y g_y B_y + d_j + e_j`. -/
def StepDecomp (g : GridNodes n) (γ x : ℝ) (k₀ : ℕ) (T : Track l)
    (Rm : Matrix (Site l) (Site l) ℝ) (B : Site l → Matrix (Site l) (Site l) ℝ)
    (dd ee : Matrix (Site l) (Site l) ℝ) (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop :=
  (T.pre (j + 1)).Lap - (T.dat j).Lap +
      (T.s (j + 1) - T.s j) • ((T.dat j).Lap * (T.dat j).Ginv * (T.dat j).Lap) =
    (T.s (j + 1) - T.s j) • Rm +
      (boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j))) •
        (∑ y, drawAt ω (k₀ + j) y • B y) + dd + ee

/-- The drift bounds of §6.2.4 at step `j`, per unit time: `ℛ_j` symmetric with zero
row sums, the six-power row bound `r_row`, the smooth bound `r_sm` for nonnegative cell numbers
`α, β` on every comparable grid, and the displacement moment `∑_b P_ab R_ab⁴⁰ ≤ C_disp`. -/
def DriftBounds (T : Track l) (m κm κp rrow rsm Cdisp : ℝ) (Rm : Matrix (Site l) (Site l) ℝ)
    (j : ℕ) : Prop :=
  Rmᵀ = Rm ∧ (∀ a, ∑ b, Rm a b = 0) ∧
  (∀ a, ∑ b, (1 + SpatialData.rho (ellAt m (T.s j)) a b) ^ 6 * |Rm a b| ≤
    rrow * (T.dat j).c a) ∧
  (∀ G : CellGrid l, G.Comparable κm κp (ellAt m (T.s j)) →
    ∀ (f h : Site l → ℝ) (α β : Fin G.k₁ × Fin G.k₂ → ℝ), (∀ I, 0 ≤ α I) → (∀ I, 0 ≤ β I) →
    (∀ a b, |f a - f b| ≤ α (G.cell b) * (1 + SpatialData.rho (ellAt m (T.s j)) a b) ^ 3) →
    (∀ a b, |h a - h b| ≤ β (G.cell b) * (1 + SpatialData.rho (ellAt m (T.s j)) a b) ^ 3) →
    |f ⬝ᵥ (Rm *ᵥ h)| ≤ rsm * Real.sqrt (∑ I, α I ^ 2) * Real.sqrt (∑ I, β I ^ 2)) ∧
  ∀ a, ∑ b, (T.dat j).P a b * (1 + SpatialData.rho (ellAt m (T.s j)) a b) ^ 40 ≤ Cdisp

/-- The positive bounds of §6.2.4 at step `j`, per unit time: the drift bounds of
`ℛ_j`; `B_y` symmetric with zero row sums; the bracket rate `v` for the row test
`(Γ⁻¹d𝒩f)_a` and for the bilinear test `fᵀd𝒩h`. -/
def StepBounds (g : GridNodes n) (γ : ℝ) (k₀ : ℕ) (T : Track l) (m κm κp v rrow rsm Cdisp : ℝ)
    (Rm : Matrix (Site l) (Site l) ℝ) (B : Site l → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Prop :=
  DriftBounds T m κm κp rrow rsm Cdisp Rm j ∧ (∀ y, (B y)ᵀ = B y ∧ ∀ a, ∑ b, B y a b = 0) ∧
  (∀ (f : Site l → ℝ) a, g.stepVarN γ (k₀ + j) * ∑ y, ((B y *ᵥ f) a / (T.dat j).c a) ^ 2 ≤
    v * (T.dat j).varAt f a * (T.s (j + 1) - T.s j)) ∧
  ∀ f h : Site l → ℝ, g.stepVarN γ (k₀ + j) * ∑ y, (f ⬝ᵥ (B y *ᵥ h)) ^ 2 ≤
    v * (∑ a, (T.dat j).c a * (T.dat j).varAt f a * (T.dat j).varAt h a) *
      (T.s (j + 1) - T.s j)

/-- The primitive `𝒩(k) = ∑_{u ≤ j < k} M_j` of the step increments from node `u`. -/
def testPrim (M : ℕ → Matrix (Site l) (Site l) ℝ) (u k : ℕ) : Matrix (Site l) (Site l) ℝ :=
  ∑ j ∈ Finset.Ico u k, M j

/-- The hat `φ_Q` of the level-`j` square `Q` of `(ℤ/2^{nd})²`, lifted to the sites. -/
def testHat (l nd j : ℕ) (Q : Site (2 ^ (nd - j))) (a : Site l) : ℝ :=
  interpHat nd j Q (interpSite l nd a)

/-- The minimal periodic offsets at level `j` (§6.2.2): `b ∈ ℤ²` with
`max(|b₁|, |b₂|) ≤ ⌊2^{nd−j}/2⌋`, so that `1 + |b|_∞` is the torus distance from `Q` to `Q + b`
in level-`j` units. -/
def testOffs (nd j : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-((2 ^ (nd - j) : ℤ) / 2)) ((2 ^ (nd - j) : ℤ) / 2) ×ˢ
    Finset.Icc (-((2 ^ (nd - j) : ℤ) / 2)) ((2 ^ (nd - j) : ℤ) / 2)

/-- Pieces of §6.2.4 up to node `k`: node blocks `[u_J, u_{J+1}]`, `J < N_e`, from
node `0`, covering `k`, of time length at most `2 log 2`, every reached return at a piece start;
the dyadic torus `(ℤ/2^{nd})²` with `2^{nd} ≤ L`, and piece `J` in epoch `ep J ≤ nd`: on the piece
`ℓ_s` is within a factor `2` of `r₀2^{ep J}`, `r₀ = L/2^{nd}`. -/
def PieceSched (T : Track l) (m : ℝ) (nd : ℕ) (u ep : ℕ → ℕ) (Ne k : ℕ) : Prop :=
  2 ^ nd ≤ l ∧ u 0 = 0 ∧ Monotone u ∧ k ≤ u Ne ∧
  (∀ J < Ne, T.s (u (J + 1)) - T.s (u J) ≤ 2 * Real.log 2) ∧
  (∀ J < Ne, ep J ≤ nd ∧ ∀ j, u J ≤ j → j ≤ u (J + 1) →
    (l : ℝ) / 2 ^ nd * 2 ^ ep J ≤ 2 * ellAt m (T.s j) ∧
      ellAt m (T.s j) ≤ 2 * ((l : ℝ) / 2 ^ nd * 2 ^ ep J)) ∧
  ∀ j ∈ T.ret, j ≤ k → ∃ J ≤ Ne, u J = j

/-- The normalized primitive tests of §6.2.4 on every piece `J` and at every node
`k` of it, with `μ_J` the masses at the piece start and `D_J = (diag μ_J)^{−1/2}`: the matrix test
`D_J𝒩D_J` is at most `Z_op√v` in operator norm; the scalar tests `φ_Qᵀ𝒩φ_{Q+b}`, `Q` of level
`j`, `ep J ≤ j < nd`, are at most `Z_ι(v2^{−2(j−m)}⟨b⟩^{−24})^{1/2}`, `m = ep J`; the vector
tests `1_QD_J𝒩φ_{Q+b}`, `Q` of level `m`, are at most `Z_ι(v⟨b⟩^{−24})^{1/2}`. -/
def TestBounds (T : Track l) (M : ℕ → Matrix (Site l) (Site l) ℝ) (nd : ℕ) (u ep : ℕ → ℕ)
    (Ne : ℕ) (v Zop : ℝ) (Zsc : ℕ → (j : ℕ) → Site (2 ^ (nd - j)) → ℤ × ℤ → ℝ)
    (Zve : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℝ) : Prop :=
  (∀ J < Ne, ∀ k, u J ≤ k → k ≤ u (J + 1) → ∀ f h : Site l → ℝ,
    |∑ a, ∑ b, f a / Real.sqrt ((T.dat (u J)).c a) * testPrim M (u J) k a b *
        (h b / Real.sqrt ((T.dat (u J)).c b))| ≤
      Zop * Real.sqrt v * Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2)) ∧
  (∀ J < Ne, ∀ j, ep J ≤ j → j < nd → ∀ (Q : Site (2 ^ (nd - j))), ∀ b ∈ testOffs nd j,
    ∀ k, u J ≤ k → k ≤ u (J + 1) →
    |∑ a, ∑ a', testHat l nd j Q a * testPrim M (u J) k a a' *
        testHat l nd j (interpShift nd j Q b) a'| ≤
      Zsc J j Q b * Real.sqrt (v * (1 / 4) ^ (j - ep J) / interpJap b ^ 24)) ∧
  ∀ J < Ne, ∀ (Q : Site (2 ^ (nd - ep J))), ∀ b ∈ testOffs nd (ep J),
    ∀ k, u J ≤ k → k ≤ u (J + 1) →
    Real.sqrt (∑ a, if interpSq nd (ep J) (interpSite l nd a) = Q then
        (∑ a', testPrim M (u J) k a a' * testHat l nd (ep J) (interpShift nd (ep J) Q b) a') ^ 2 /
          (T.dat (u J)).c a else 0) ≤
      Zve J Q b * Real.sqrt (v / interpJap b ^ 24)

/-- `K = max_x ∑_{ι : x ∈ Q} a_ιZ_ι²` with `a_ι = 2^{m−j}⟨b⟩^{−9}` (§6.2.4): at every
`x` of the dyadic torus the sum over pieces, levels and offsets is at most `K`. -/
def TestK (nd : ℕ) (ep : ℕ → ℕ) (Ne : ℕ) (Zsc : ℕ → (j : ℕ) → Site (2 ^ (nd - j)) → ℤ × ℤ → ℝ)
    (Zve : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℝ) (K : ℝ) : Prop :=
  ∀ x : Site (2 ^ nd), ∑ J ∈ Finset.range Ne,
    ((∑ j ∈ Finset.Ico (ep J) nd, ∑ b ∈ testOffs nd j,
        (1 / 2) ^ (j - ep J) / interpJap b ^ 9 * Zsc J j (interpSq nd j x) b ^ 2) +
      ∑ b ∈ testOffs nd (ep J), Zve J (interpSq nd (ep J) x) b ^ 2 / interpJap b ^ 9) ≤ K

end Anderson2D.Spatial
