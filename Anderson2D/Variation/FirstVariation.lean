module

public import Anderson2D.Variation.CopyData
public import Anderson2D.Transmission.Redheffer

/-!
# Score variations and the first variation of the copy entries, (41.24) and (41.26)

The scored variations `V₀`, `V_*`, `V₁^∨`, `V₁^∧`, `V₊`, `L_*` on the active copies, the frozen
score generator, and the exact first variation of an entry of `Ŷ` at one closure.
-/

@[expose] public section

open MeasureTheory Matrix Complex ComplexConjugate
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission

section CopyLevel

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `V₀(θ) = Σ_a θ_a |D̂_a|²/ϖ_a` over the active copies (41.24). -/
def scoreV0 (𝒜 : Finset κ) (S : Matrix κ κ ℂ) (X : κ → F) (θ : κ → ℝ) : ℝ :=
  ∑ a ∈ 𝒜, θ a * ‖vecD S X a‖ ^ 2 / cAp S a

/-- `V_*(θ) = V₀(θ) + Σ_{a,b} θ_a P̂_ba |D̂_b|²/ϖ_b`. -/
def scoreVstar (𝒜 : Finset κ) (S : Matrix κ κ ℂ) (X : κ → F) (θ : κ → ℝ) : ℝ :=
  scoreV0 𝒜 S X θ + ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, θ a * cP S b a * ‖vecD S X b‖ ^ 2 / cAp S b

/-- `V₁^∨(θ) = Σ_{a,c} θ_a ĥ_ac |Ŷ_ac|²`. -/
def scoreV1or (𝒜 : Finset κ) (S : Matrix κ κ ℂ) (X : κ → F) (θ : κ → ℝ) : ℝ :=
  ∑ a ∈ 𝒜, ∑ c ∈ 𝒜.erase a, θ a * cH S a c * vecYsq S X a c

/-- `V₁^∧(θ) = Σ_{a,c} θ_a θ_c ĥ_ac |Ŷ_ac|²`. -/
def scoreV1and (𝒜 : Finset κ) (S : Matrix κ κ ℂ) (X : κ → F) (θ : κ → ℝ) : ℝ :=
  ∑ a ∈ 𝒜, ∑ c ∈ 𝒜.erase a, θ a * θ c * cH S a c * vecYsq S X a c

/-- `V₊(θ) = Σ_{a,b,c} θ_a θ_c ϖ_b uv/(1 + w) |Ŷ_ac|²`, `u = û_ab`, `v = û_bc`. -/
def scoreVplus (𝒜 : Finset κ) (S : Matrix κ κ ℂ) (X : κ → F) (θ : κ → ℝ) : ℝ :=
  ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, θ a * θ c * cAp S b *
    (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) * vecYsq S X a c

/-- `L_*(θ, θ⁺) = Σ_{a,b : θ⁺_b < 1} θ_a P̂_ba d̂_b`. -/
def scoreLstar (𝒜 : Finset κ) (S : Matrix κ κ ℂ) (X : κ → F) (θ θp : κ → ℝ) : ℝ :=
  ∑ a ∈ 𝒜, ∑ b ∈ (𝒜.erase a).filter (fun b => θp b < 1), θ a * cP S b a * cRowE S X b

/-- The frozen-score generator `𝓛_fr`: closing an active copy `b` with a fresh phase, the closing
label omitted from the new value (§41.2.4). -/
def frGen (𝒜 : Finset κ) (ν : Measure ℝ) (β : ℝ) (V : Finset κ → Matrix κ κ ℂ → ℝ)
    (S : Matrix κ κ ℂ) : ℝ :=
  ∑ b ∈ 𝒜, ∫ y, (V (𝒜.erase b) (redheffer S b (closePhase β y)) - V 𝒜 S) ∂ν

/-- A complex number times an entry (real part, imaginary part). -/
def cmul (w : ℂ) (p : F × F) : F × F := (w.re • p.1 - w.im • p.2, w.re • p.2 + w.im • p.1)

omit [DecidableEq κ] in
private theorem cmul_pairSum (w : ℂ) (q : κ → ℂ) (X : κ → F) :
    cmul w (∑ l, (q l).re • X l, ∑ l, (q l).im • X l) =
      (∑ l, (w * q l).re • X l, ∑ l, (w * q l).im • X l) := by
  simp only [cmul, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← sub_smul, ← add_smul, Complex.mul_re, Complex.mul_im]

/-- (41.26): the first variation of `Ŷ_ac` at the closure of `b` with phase `z`, the
datum at `b` subtracted:
`ΔT₀ = (U/ϖ) Ŝ_ab Ŷ_bc + (Ū/ϖ) conj Ŝ_cb Ŷ_ab + (|U|²/ϖ²) Ŝ_ab conj Ŝ_cb D̂_b`. -/
theorem first_variation (S : Matrix κ κ ℂ) (X : κ → F) (b : κ) (hX : X b = 0)
    (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) {a c : κ} (ha : a ≠ b) (hc : c ≠ b) :
    vecY (redheffer S b z) X a c =
      vecY S X a c +
        cmul (closeU (S b b) z / (closeAperture (S b b) : ℂ) * S a b) (vecY S X b c) +
        cmul (conj (closeU (S b b) z) / (closeAperture (S b b) : ℂ) * conj (S c b))
          (vecY S X a b) +
        cmul ((‖closeU (S b b) z‖ ^ 2 / closeAperture (S b b) ^ 2 : ℝ) * S a b * conj (S c b))
          (vecY S X b b) := by
  set γ := closeGamma (S b b) z with hγ
  have hϖ : closeAperture (S b b) ≠ 0 := by
    have h0 : 0 ≤ ‖S b b‖ := norm_nonneg _
    have : ‖S b b‖ ^ 2 < 1 := by nlinarith
    rw [closeAperture]
    linarith
  have hϖc : (closeAperture (S b b) : ℂ) ≠ 0 := by exact_mod_cast hϖ
  have h1 : closeU (S b b) z / (closeAperture (S b b) : ℂ) = γ := by
    rw [closeU, mul_div_cancel_left₀ _ hϖc]
  have h2 : conj (closeU (S b b) z) / (closeAperture (S b b) : ℂ) = conj γ := by
    rw [closeU, map_mul, Complex.conj_ofReal, mul_div_cancel_left₀ _ hϖc]
  have h3 : (((‖closeU (S b b) z‖ ^ 2 / closeAperture (S b b) ^ 2 : ℝ)) : ℂ) = γ * conj γ := by
    rw [closeU, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hϖ), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, h2, h3]
  simp only [vecY, ha, hc.symm, hX, ite_self, ite_false, sub_zero, cmul_pairSum]
  have key : ∀ l, X l ≠ 0 → redheffer S b z a l * conj (redheffer S b z c l) =
      S a l * conj (S c l) + γ * S a b * (S b l * conj (S c l)) +
        conj γ * conj (S c b) * (S a l * conj (S b l)) +
        γ * conj γ * S a b * conj (S c b) * (S b l * conj (S b l)) := fun l hl => by
    have hlb : l ≠ b := fun h => hl (h ▸ hX)
    rw [redheffer_offLabel S b z ha hlb, redheffer_offLabel S b z hc hlb]
    simp only [map_add, map_mul]
    ring
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add]
  · rw [Finset.sum_congr rfl fun l _ => show
        (redheffer S b z a l * conj (redheffer S b z c l)).re • X l =
          (S a l * conj (S c l)).re • X l + (γ * S a b * (S b l * conj (S c l))).re • X l +
            (conj γ * conj (S c b) * (S a l * conj (S b l))).re • X l +
            (γ * conj γ * S a b * conj (S c b) * (S b l * conj (S b l))).re • X l by
          by_cases hl : X l = 0
          · simp [hl]
          · rw [key l hl]
            simp only [Complex.add_re, add_smul]]
    simp only [Finset.sum_add_distrib]
    abel
  · rw [Finset.sum_congr rfl fun l _ => show
        (redheffer S b z a l * conj (redheffer S b z c l)).im • X l =
          (S a l * conj (S c l)).im • X l + (γ * S a b * (S b l * conj (S c l))).im • X l +
            (conj γ * conj (S c b) * (S a l * conj (S b l))).im • X l +
            (γ * conj γ * S a b * conj (S c b) * (S b l * conj (S b l))).im • X l by
          by_cases hl : X l = 0
          · simp [hl]
          · rw [key l hl]
            simp only [Complex.add_im, add_smul]]
    simp only [Finset.sum_add_distrib]

end CopyLevel

end Anderson2D.Variation
