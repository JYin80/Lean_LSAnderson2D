module

public import Anderson2D.Flow.Generator

/-!
# Chain rules for the noise coefficient and the generator

The first-order chain rule for `n_j` and the second-order (Itô) chain rule for `𝓛` for a
function `Φ` of finitely many real coordinates of the state, under slice regularity: `C²` in `Z`
and differentiable in `s`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

open Filter Topology

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-linear map on `ℝⁿ` is determined by its values on the coordinate vectors. -/
private theorem chain_clm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (L : (Fin n → ℝ) →L[ℝ] F) (w : Fin n → ℝ) :
    L w = ∑ i, w i • L (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (w i) : Fin n → ℝ) = w i • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul]

/-- A real-linear map from `ℝⁿ` to `ℂ` in coordinates. -/
private theorem chain_clm_apply' {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℂ) (w : Fin n → ℝ) :
    L w = ∑ i, L (Pi.single i 1) * (w i : ℂ) := by
  rw [chain_clm_apply L w]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.real_smul, mul_comm]

/-- A real-bilinear map on `ℝⁿ` is determined by its values on pairs of coordinate vectors. -/
private theorem chain_bilin_apply {n : ℕ} (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℂ)
    (w : Fin n → ℝ) :
    B w w = ∑ i, ∑ i', B (Pi.single i 1) (Pi.single i' 1) * ((w i : ℂ) * (w i' : ℂ)) := by
  rw [chain_clm_apply B w, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, chain_clm_apply' (B (Pi.single i 1)) w, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Complex.real_smul]
  ring

/-- The derivative of the complex lift of a real function is the lift of its derivative. -/
private theorem chain_ofReal_fderiv {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun Z => (f Z : ℂ)) x v = (fderiv ℝ f x v : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := f x)).comp x hf.hasFDerivAt
  rw [show (fun Z => (f Z : ℂ)) = Complex.ofRealCLM ∘ f from rfl, h.fderiv]
  simp

/-- The second derivative of the complex lift of a real function is the lift of its second
derivative. -/
private theorem chain_ofReal_iter {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (m : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun Z => (f Z : ℂ)) x m = (iteratedFDeriv ℝ 2 f x m : ℂ) := by
  have h := Complex.ofRealCLM.iteratedFDeriv_comp_left hf (i := 2) le_rfl
  rw [show (fun Z => (f Z : ℂ)) = Complex.ofRealCLM ∘ f from rfl, h]
  simp

/-- The derivative of a map into `ℝⁿ`, coordinatewise. -/
private theorem chain_fderiv_coord {n : ℕ} {g : E → Fin n → ℝ} {x : E}
    (hg : DifferentiableAt ℝ g x) (v : E) (i : Fin n) :
    fderiv ℝ g x v i = fderiv ℝ (fun Z => g Z i) x v := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp x
    hg.hasFDerivAt
  rw [show (fun Z => g Z i) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) ∘ g
    from rfl, h.fderiv]
  simp

/-- The second derivative of a map into `ℝⁿ`, coordinatewise. -/
private theorem chain_iter_coord {n : ℕ} {g : E → Fin n → ℝ} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (m : Fin 2 → E) (i : Fin n) :
    iteratedFDeriv ℝ 2 g x m i = iteratedFDeriv ℝ 2 (fun Z => g Z i) x m := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).iteratedFDeriv_comp_left
    hg (i := 2) le_rfl
  rw [show (fun Z => g Z i) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) ∘ g
    from rfl, h]
  simp

/-- The second derivative of a composition along a direction `v`:
`D²(Φ∘g)(v, v) = DΦ(D²g(v, v)) + D²Φ(Dg v, Dg v)`. -/
private theorem chain_second {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {Φ : F → ℂ} {x : E} (hg : ContDiffAt ℝ 2 g x) (hΦ : ContDiffAt ℝ 2 Φ (g x))
    (v : E) :
    iteratedFDeriv ℝ 2 (fun Z => Φ (g Z)) x (fun _ => v) =
      fderiv ℝ Φ (g x) (iteratedFDeriv ℝ 2 g x (fun _ => v)) +
        iteratedFDeriv ℝ 2 Φ (g x) ![fderiv ℝ g x v, fderiv ℝ g x v] := by
  have hgd : ∀ᶠ Z in 𝓝 x, DifferentiableAt ℝ g Z :=
    (hg.eventually (by simp)).mono fun Z hZ => hZ.differentiableAt (by norm_num)
  have hΦd : ∀ᶠ Z in 𝓝 x, DifferentiableAt ℝ Φ (g Z) :=
    hg.continuousAt.eventually
      ((hΦ.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num))
  have he : fderiv ℝ (fun Z => Φ (g Z)) =ᶠ[𝓝 x]
      fun Z => (fderiv ℝ Φ (g Z)).comp (fderiv ℝ g Z) := by
    filter_upwards [hgd, hΦd] with Z h1 h2
    exact fderiv_comp Z h2 h1
  have hd1 : DifferentiableAt ℝ (fderiv ℝ Φ) (g x) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc : HasFDerivAt (fun Z => fderiv ℝ Φ (g Z))
      ((fderiv ℝ (fderiv ℝ Φ) (g x)).comp (fderiv ℝ g x)) x :=
    hd1.hasFDerivAt.comp x (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hD := hc.clm_comp hd2.hasFDerivAt
  rw [iteratedFDeriv_two_apply, he.fderiv_eq, hD.fderiv, iteratedFDeriv_two_apply,
    iteratedFDeriv_two_apply]
  simp

/-- A second derivative on `ℝⁿ` in coordinates. -/
private theorem chain_iter_bilin {n : ℕ} {Φ : (Fin n → ℝ) → ℂ} (x w : Fin n → ℝ) :
    iteratedFDeriv ℝ 2 Φ x ![w, w] = ∑ i, ∑ i', iteratedFDeriv ℝ 2 Φ x
      ![Pi.single i 1, Pi.single i' 1] * ((w i : ℂ) * (w i' : ℂ)) := by
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact chain_bilin_apply _ w

end Calculus

/-- Noise chain rule: `n_j(Φ∘X) = ∑_i ∂_iΦ(X(p))·n_jX_i`. -/
theorem noiseCoef_comp (γ : ℝ) {n : ℕ} (X : Fin n → (Site l → ℝ) × ℝ → ℝ)
    (Φ : (Fin n → ℝ) → ℂ) (p : (Site l → ℝ) × ℝ)
    (hXZ : ∀ i, DifferentiableAt ℝ (fun Z => X i (Z, p.2)) p.1)
    (hΦ : DifferentiableAt ℝ Φ (fun i => X i p)) (j : Site l) :
    noiseCoef γ (fun p' => Φ (fun i => X i p')) p j =
      ∑ i, fderiv ℝ Φ (fun i => X i p) (Pi.single i 1) *
        noiseCoef γ (fun p' => ((X i p' : ℝ) : ℂ)) p j := by
  have hg : DifferentiableAt ℝ (fun Z i => X i (Z, p.2)) p.1 := differentiableAt_pi.2 hXZ
  have h1 : fderiv ℝ (fun Z => Φ (fun i => X i (Z, p.2))) p.1 =
      (fderiv ℝ Φ (fun i => X i p)).comp (fderiv ℝ (fun Z i => X i (Z, p.2)) p.1) :=
    fderiv_comp (g := Φ) (f := fun Z i => X i (Z, p.2)) p.1 hΦ hg
  simp only [noiseCoef]
  rw [h1, ContinuousLinearMap.comp_apply, chain_clm_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chain_ofReal_fderiv (hXZ i), chain_fderiv_coord hg]
  ring

/-- Drift chain rule:
`𝓛(Φ∘X) = ∑_i ∂_iΦ·𝓛X_i + ½∑_{i,i'}∂²_{ii'}Φ·∑_j n_jX_i n_jX_{i'}`. -/
theorem gen_comp {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (X : Fin n → (Site l → ℝ) × ℝ → ℝ)
    (Φ : (Fin n → ℝ) → ℂ) (p : (Site l → ℝ) × ℝ)
    (hXZ : ∀ i, ContDiffAt ℝ 2 (fun Z => X i (Z, p.2)) p.1)
    (hXs : ∀ i, DifferentiableAt ℝ (fun s => X i (p.1, s)) p.2)
    (hΦ : ContDiffAt ℝ 2 Φ (fun i => X i p)) :
    gen γ (fun p' => Φ (fun i => X i p')) p =
      (∑ i, fderiv ℝ Φ (fun i => X i p) (Pi.single i 1) *
          gen γ (fun p' => ((X i p' : ℝ) : ℂ)) p) +
      (1 / 2 : ℂ) * ∑ i, ∑ i', iteratedFDeriv ℝ 2 Φ (fun i => X i p)
          ![Pi.single i 1, Pi.single i' 1] *
        ∑ j, noiseCoef γ (fun p' => ((X i p' : ℝ) : ℂ)) p j *
          noiseCoef γ (fun p' => ((X i' p' : ℝ) : ℂ)) p j := by
  have hg : ContDiffAt ℝ 2 (fun Z i => X i (Z, p.2)) p.1 := contDiffAt_pi.2 hXZ
  have hgd : DifferentiableAt ℝ (fun Z i => X i (Z, p.2)) p.1 := hg.differentiableAt (by norm_num)
  have hh : DifferentiableAt ℝ (fun s i => X i (p.1, s)) p.2 := differentiableAt_pi.2 hXs
  have hΦ1 : DifferentiableAt ℝ Φ (fun i => X i p) := hΦ.differentiableAt (by norm_num)
  have hA : ∀ i, deriv (fun s => ((X i (p.1, s) : ℝ) : ℂ)) p.2 =
      ((deriv (fun s => X i (p.1, s)) p.2 : ℝ) : ℂ) := fun i => (hXs i).hasDerivAt.ofReal_comp.deriv
  have hB : ∀ i (j : Site l), iteratedFDeriv ℝ 2 (fun Z => ((X i (Z, p.2) : ℝ) : ℂ)) p.1
      (fun _ => Pi.single j 1) =
      ((iteratedFDeriv ℝ 2 (fun Z => X i (Z, p.2)) p.1 (fun _ => Pi.single j 1) : ℝ) : ℂ) :=
    fun i _ => chain_ofReal_iter (hXZ i) _
  have hC : ∀ i (j : Site l), fderiv ℝ (fun Z => ((X i (Z, p.2) : ℝ) : ℂ)) p.1 (Pi.single j 1) =
      ((fderiv ℝ (fun Z => X i (Z, p.2)) p.1 (Pi.single j 1) : ℝ) : ℂ) :=
    fun i _ => chain_ofReal_fderiv ((hXZ i).differentiableAt (by norm_num)) _
  have hE : deriv (fun s => Φ (fun i => X i (p.1, s))) p.2 =
      ∑ i, fderiv ℝ Φ (fun i => X i p) (Pi.single i 1) *
        ((deriv (fun s => X i (p.1, s)) p.2 : ℝ) : ℂ) := by
    have h := (hΦ1.hasFDerivAt.comp_hasDerivAt p.2 hh.hasDerivAt).deriv
    rw [show (fun s => Φ (fun i => X i (p.1, s))) = Φ ∘ fun s i => X i (p.1, s) from rfl, h,
      deriv_pi hXs, chain_clm_apply']
  have hD : ∀ j : Site l, iteratedFDeriv ℝ 2 (fun Z => Φ (fun i => X i (Z, p.2))) p.1
      (fun _ => Pi.single j 1) =
      (∑ i, fderiv ℝ Φ (fun i => X i p) (Pi.single i 1) *
        ((iteratedFDeriv ℝ 2 (fun Z => X i (Z, p.2)) p.1 (fun _ => Pi.single j 1) : ℝ) : ℂ)) +
      ∑ i, ∑ i', iteratedFDeriv ℝ 2 Φ (fun i => X i p) ![Pi.single i 1, Pi.single i' 1] *
        (((fderiv ℝ (fun Z => X i (Z, p.2)) p.1 (Pi.single j 1) : ℝ) : ℂ) *
          ((fderiv ℝ (fun Z => X i' (Z, p.2)) p.1 (Pi.single j 1) : ℝ) : ℂ)) := by
    intro j
    rw [chain_second (g := fun Z i => X i (Z, p.2)) hg hΦ, chain_clm_apply', chain_iter_bilin]
    simp only [chain_iter_coord hg, chain_fderiv_coord hgd]
  have hβ : 0 ≤ Anderson2D.Grid.remVar γ p.2 := (mul_pos hγ (Real.exp_pos _)).le
  set β := Anderson2D.Grid.remVar γ p.2
  have hsq : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  simp only [gen, noiseCoef, hA, hB, hC, hD, hE]
  rw [show ((β / 2 : ℝ) : ℂ) = (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) / 2 by
    rw [hsq]; push_cast; ring]
  generalize (Real.sqrt β : ℂ) = c
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, add_assoc]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Anderson2D.Flow
