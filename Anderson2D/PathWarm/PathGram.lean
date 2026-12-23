module

public import Anderson2D.PathWarm.Defs
public import Anderson2D.Fourier.Torus
public import Anderson2D.Free.Kernel
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.PSeries
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The free Gram lemma on short-step paths

Short-step paths of §22, the subspace form of (16.2) [pa:goal], and the free Gram argument of
Proposition 18 [tp:path] for paths of at most `𝔪` sites.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Fourier Anderson2D.Free Anderson2D.Evol

noncomputable section

namespace Anderson2D.PathWarm

/-- A path of `k` sites whose consecutive increments lie in `{(1,0), (2,0), (1,1), (1,−1)}`
after a possible horizontal reflection `σ = ±1` (§22). -/
def IsShortPath {L : ℕ} [NeZero L] {k : ℕ} (p : Fin k → Site L) : Prop :=
  ∃ σ : ZMod L, (σ = 1 ∨ σ = -1) ∧ ∀ (i : ℕ) (h : i + 1 < k),
    p ⟨i + 1, h⟩ - p ⟨i, Nat.lt_of_succ_lt h⟩ ∈
      ({(σ, 0), (2 * σ, 0), (σ, 1), (σ, -1)} : Set (Site L))

/-- A real subspace `𝓔 ⊆ ℝ^k` of dimension at least `dim` with
`⟨ι_Dv, (Im G)ι_Dv⟩ ≥ c‖v‖²` on it, for the sites `p` of `D` (the form of (16.2) [pa:goal]). -/
def PathSubspace {L : ℕ} [NeZero L] {k : ℕ} (G : Matrix (Site L) (Site L) ℂ)
    (p : Fin k → Site L) (dim c : ℝ) : Prop :=
  ∃ W : Submodule ℝ (Fin k → ℝ), dim ≤ (Module.finrank ℝ W : ℝ) ∧
    ∀ v ∈ W, c * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, v i * (G (p i) (p j)).im * v j

open scoped Real ContDiff

/-- The tangent field `(−2 sin p₂, 2 sin p₁)` of the level curves of `e(p)`. -/
def PathGram_T (p : ℝ × ℝ) : ℝ × ℝ := (-2 * Real.sin p.2, 2 * Real.sin p.1)

/-- The derivative of `F` along `PathGram_T`. -/
def PathGram_D (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ F p (PathGram_T p)

/-- Periodicity of period `2π` in both coordinates. -/
def PathGram_Per {α : Type*} (F : ℝ × ℝ → α) : Prop :=
  ∀ p : ℝ × ℝ, F (p + (2 * π, 0)) = F p ∧ F (p + (0, 2 * π)) = F p

private theorem PathGram_hasDerivAt_fst {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ 1 F) (a b : ℝ) :
    HasDerivAt (fun t => F (t, b)) (fderiv ℝ F (a, b) (1, 0)) a := by
  have h1 : HasDerivAt (fun t : ℝ => (t, b)) ((1 : ℝ), (0 : ℝ)) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
  exact ((hF.differentiable one_ne_zero (a, b)).hasFDerivAt).comp_hasDerivAt a h1

private theorem PathGram_hasDerivAt_snd {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ 1 F) (a b : ℝ) :
    HasDerivAt (fun t => F (a, t)) (fderiv ℝ F (a, b) (0, 1)) b := by
  have h1 : HasDerivAt (fun t : ℝ => (a, t)) ((0 : ℝ), (1 : ℝ)) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
  exact ((hF.differentiable one_ne_zero (a, b)).hasFDerivAt).comp_hasDerivAt b h1

private theorem PathGram_integrableOn_sq {G : ℝ × ℝ → ℂ} (hG : Continuous G) :
    MeasureTheory.IntegrableOn (Function.uncurry fun x y => G (x, y))
      (Set.uIoc 0 (2 * π) ×ˢ Set.uIoc 0 (2 * π)) MeasureTheory.volume := by
  have hc : Continuous (Function.uncurry fun x y => G (x, y)) := by
    simpa [Function.uncurry_def] using hG
  refine (hc.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := (0:ℝ)) (b := 2 * π)).prod
      (isCompact_Icc (a := (0:ℝ)) (b := 2 * π)))).mono_set ?_
  intro x hx
  simp only [Set.mem_prod, Set.uIoc_of_le (by positivity : (0:ℝ) ≤ 2 * π)] at hx
  exact ⟨Set.Ioc_subset_Icc_self hx.1, Set.Ioc_subset_Icc_self hx.2⟩

/-- Integration by parts along the tangent field on the period square. -/
private theorem PathGram_ibp (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ 1 F) (hP : PathGram_Per F) :
    ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, PathGram_D F (p₁, p₂) = 0 := by
  have hc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  set G₁ : ℝ × ℝ → ℂ := fun p => fderiv ℝ F p (1, 0) with hG₁
  set G₂ : ℝ × ℝ → ℂ := fun p => fderiv ℝ F p (0, 1) with hG₂
  have hG₁c : Continuous G₁ := hc.clm_apply continuous_const
  have hG₂c : Continuous G₂ := hc.clm_apply continuous_const
  have hD : ∀ p₁ p₂ : ℝ, PathGram_D F (p₁, p₂) =
      ((-2 * Real.sin p₂ : ℝ) : ℂ) * G₁ (p₁, p₂) + ((2 * Real.sin p₁ : ℝ) : ℂ) * G₂ (p₁, p₂) := by
    intro p₁ p₂
    have : PathGram_T (p₁, p₂) = (-2 * Real.sin p₂) • ((1 : ℝ), (0 : ℝ)) +
        (2 * Real.sin p₁) • ((0 : ℝ), (1 : ℝ)) := by
      simp [PathGram_T]
    simp only [PathGram_D, this, map_add, map_smul, hG₁, hG₂, Complex.real_smul]
  have h1 : ∀ p₂ : ℝ, ∫ p₁ in (0 : ℝ)..2 * π, G₁ (p₁, p₂) = 0 := by
    intro p₂
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => PathGram_hasDerivAt_fst hF x p₂)
      ((hG₁c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    have := (hP (0, p₂)).1
    simp only [Prod.mk_add_mk, zero_add, add_zero] at this
    rw [this, sub_self]
  have h2 : ∀ p₁ : ℝ, ∫ p₂ in (0 : ℝ)..2 * π, G₂ (p₁, p₂) = 0 := by
    intro p₁
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => PathGram_hasDerivAt_snd hF p₁ x)
      ((hG₂c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    have := (hP (p₁, 0)).2
    simp only [Prod.mk_add_mk, zero_add, add_zero] at this
    rw [this, sub_self]
  have hA : Continuous fun p : ℝ × ℝ => ((-2 * Real.sin p.2 : ℝ) : ℂ) * G₁ p := by fun_prop
  have hB : Continuous fun p : ℝ × ℝ => ((2 * Real.sin p.1 : ℝ) : ℂ) * G₂ p := by fun_prop
  have hint : ∀ p₁ : ℝ, ∫ p₂ in (0 : ℝ)..2 * π, PathGram_D F (p₁, p₂) =
      (∫ p₂ in (0 : ℝ)..2 * π, ((-2 * Real.sin p₂ : ℝ) : ℂ) * G₁ (p₁, p₂)) +
        ((2 * Real.sin p₁ : ℝ) : ℂ) * ∫ p₂ in (0 : ℝ)..2 * π, G₂ (p₁, p₂) := by
    intro p₁
    simp only [hD]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
    · exact (hA.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact (hB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  simp only [hint, h2, mul_zero, add_zero]
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap (PathGram_integrableOn_sq hA)]
  simp only [intervalIntegral.integral_const_mul, h1, mul_zero, intervalIntegral.integral_zero]


/-- A continuous function of period `2π` in both coordinates is bounded. -/
private theorem PathGram_bdd {E : Type*} [NormedAddCommGroup E] {F : ℝ × ℝ → E}
    (hF : Continuous F) (hP : PathGram_Per F) : ∃ M : ℝ, ∀ p, ‖F p‖ ≤ M := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 2 * π)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 2 * π))).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨C, fun p => ?_⟩
  have h1 : ∀ b : ℝ, Function.Periodic (fun t => F (t, b)) (2 * π) := fun b t => by
    have := (hP (t, b)).1
    simpa only [Prod.mk_add_mk, add_zero] using this
  have h2 : ∀ a : ℝ, Function.Periodic (fun t => F (a, t)) (2 * π) := fun a t => by
    have := (hP (a, t)).2
    simpa only [Prod.mk_add_mk, add_zero] using this
  obtain ⟨y₁, hy₁, e₁⟩ := (h1 p.2).exists_mem_Ico₀ (by positivity) p.1
  obtain ⟨y₂, hy₂, e₂⟩ := (h2 y₁).exists_mem_Ico₀ (by positivity) p.2
  have : F p = F (y₁, y₂) := e₁.trans e₂
  rw [this]
  exact hC _ ⟨Set.Ico_subset_Icc_self hy₁, Set.Ico_subset_Icc_self hy₂⟩

private theorem PathGram_D_congr {F G : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (h : F =ᶠ[nhds p] G) :
    PathGram_D F p = PathGram_D G p := by
  simp only [PathGram_D, h.fderiv_eq]

private theorem PathGram_D_mul {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    PathGram_D (fun x => f x * g x) p = PathGram_D f p * g p + f p * PathGram_D g p := by
  simp only [PathGram_D, fderiv_fun_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]
  ring

private theorem PathGram_D_sub {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    PathGram_D (fun x => f x - g x) p = PathGram_D f p - PathGram_D g p := by
  simp only [PathGram_D, fderiv_fun_sub hf hg, sub_apply]

private theorem PathGram_D_inv {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (h0 : f p ≠ 0) : PathGram_D (fun x => (f x)⁻¹) p = -PathGram_D f p / f p ^ 2 := by
  have hi : DifferentiableAt ℝ (fun x => (f x)⁻¹) p := hf.fun_inv h0
  have hone : (fun x => f x * (f x)⁻¹) =ᶠ[nhds p] fun _ => (1 : ℂ) := by
    filter_upwards [hf.continuousAt.eventually_ne h0] with x hx
    exact mul_inv_cancel₀ hx
  have h1 := PathGram_D_congr hone
  rw [PathGram_D_mul hf hi] at h1
  have hc : PathGram_D (fun _ => (1 : ℂ)) p = 0 := by simp [PathGram_D]
  rw [hc] at h1
  have key : f p * PathGram_D (fun x => (f x)⁻¹) p = -(PathGram_D f p * (f p)⁻¹) := by
    linear_combination h1
  calc PathGram_D (fun x => (f x)⁻¹) p
      = (f p)⁻¹ * (f p * PathGram_D (fun x => (f x)⁻¹) p) := by
        rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    _ = -PathGram_D f p / f p ^ 2 := by
        rw [key]
        field_simp

private theorem PathGram_D_ofReal {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ p) :
    PathGram_D (fun x => (φ x : ℂ)) p = ((fderiv ℝ φ p (PathGram_T p) : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun x => (φ x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p hφ.hasFDerivAt
  simp only [PathGram_D, h.fderiv]
  rfl

private theorem PathGram_D_cexp {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    PathGram_D (fun x => Complex.exp (f x)) p = Complex.exp (f p) * PathGram_D f p := by
  have h := (Complex.hasDerivAt_exp (f p)).comp_hasFDerivAt p hf.hasFDerivAt
  simp only [PathGram_D]
  rw [show (fun x => Complex.exp (f x)) = Complex.exp ∘ f from rfl, h.fderiv]
  simp

/-! ### The functions of the free Gram argument -/

/-- The Poisson weight `w(p) = η/((e(p) − α)² + η²) = Im (e(p) − z)⁻¹`, `z = α + iη`. -/
def PathGram_w (z : ℂ) (p : ℝ × ℝ) : ℝ := z.im / ((symbol p - z.re) ^ 2 + z.im ^ 2)

/-- The plane wave `p ↦ exp(i p·d)` at an integer displacement `d`. -/
def PathGram_E (d : ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * ((p.1 * d.1 + p.2 * d.2 : ℝ) : ℂ))

/-- The derivative `−2 d₁ sin p₂ + 2 d₂ sin p₁` of the phase `p·d` along `PathGram_T`. -/
def PathGram_q (d : ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  d.1 * (-2 * Real.sin p.2) + d.2 * (2 * Real.sin p.1)

/-- The cutoff `ψ(cos(p₁ + p₂)) ρ(e(p))` of the free Gram argument: it lives where
`cos(p₁ + p₂) > 1 − κ/512` and `e(p)² < (4 − κ/4)²`. -/
def PathGram_cut (κ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((Real.cos (p.1 + p.2) - (1 - κ / 512)) / (κ / 1024)) *
    Real.smoothTransition (((4 - κ / 4) ^ 2 - symbol p ^ 2) /
      ((4 - κ / 4) ^ 2 - (4 - 7 * κ / 24) ^ 2))

private theorem PathGram_symbol_contDiff : ContDiff ℝ ∞ symbol := by
  unfold symbol
  fun_prop

private theorem PathGram_w_contDiff {z : ℂ} (hz : 0 < z.im) :
    ContDiff ℝ ∞ (PathGram_w z) := by
  unfold PathGram_w
  refine contDiff_const.div ?_ fun p => by positivity
  have := PathGram_symbol_contDiff
  fun_prop

private theorem PathGram_ofReal_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p => (f p : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hf

private theorem PathGram_E_contDiff (d : ℤ × ℤ) : ContDiff ℝ ∞ (PathGram_E d) := by
  unfold PathGram_E
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 * d.1 + p.2 * d.2 : ℝ) := by fun_prop
  exact (contDiff_const.mul (PathGram_ofReal_contDiff h)).cexp

private theorem PathGram_q_contDiff (d : ℤ × ℤ) : ContDiff ℝ ∞ (PathGram_q d) := by
  unfold PathGram_q
  fun_prop

private theorem PathGram_cut_contDiff (κ : ℝ) : ContDiff ℝ ∞ (PathGram_cut κ) := by
  unfold PathGram_cut
  have := PathGram_symbol_contDiff
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  fun_prop


/-! ### Periodicity and the derivative along the tangent field -/

private theorem PathGram_Per.mul {f g : ℝ × ℝ → ℂ} (hf : PathGram_Per f) (hg : PathGram_Per g) :
    PathGram_Per fun p => f p * g p := fun p => by
  constructor <;> simp only [(hf p).1, (hf p).2, (hg p).1, (hg p).2]

private theorem PathGram_Per.div {f g : ℝ × ℝ → ℂ} (hf : PathGram_Per f) (hg : PathGram_Per g) :
    PathGram_Per fun p => f p / g p := fun p => by
  constructor <;> simp only [(hf p).1, (hf p).2, (hg p).1, (hg p).2]

private theorem PathGram_Per.ofReal {f : ℝ × ℝ → ℝ} (hf : PathGram_Per f) :
    PathGram_Per fun p => (f p : ℂ) := fun p => by
  constructor <;> simp only [(hf p).1, (hf p).2]

private theorem PathGram_Per.fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : PathGram_Per f) : PathGram_Per (fderiv ℝ f) := fun p => by
  constructor
  · rw [← fderiv_comp_add_right]
    congr 1
    funext x
    exact (hf x).1
  · rw [← fderiv_comp_add_right]
    congr 1
    funext x
    exact (hf x).2

private theorem PathGram_T_per : PathGram_Per PathGram_T := fun p => by
  simp [PathGram_T, Real.sin_add_two_pi]

private theorem PathGram_Per.D {f : ℝ × ℝ → ℂ} (hf : PathGram_Per f) :
    PathGram_Per (PathGram_D f) := fun p => by
  constructor <;> simp only [PathGram_D, (hf.fderiv p).1, (hf.fderiv p).2,
    (PathGram_T_per p).1, (PathGram_T_per p).2]

private theorem PathGram_symbol_per : PathGram_Per symbol := fun p => by
  simp [symbol, Real.cos_add_two_pi]

private theorem PathGram_w_per (z : ℂ) : PathGram_Per (PathGram_w z) := fun p => by
  constructor <;> simp only [PathGram_w, (PathGram_symbol_per p).1, (PathGram_symbol_per p).2]

private theorem PathGram_q_per (d : ℤ × ℤ) : PathGram_Per (PathGram_q d) := fun p => by
  simp [PathGram_q, Real.sin_add_two_pi]

private theorem PathGram_cut_per (κ : ℝ) : PathGram_Per (PathGram_cut κ) := fun p => by
  have h1 : p.1 + 2 * π + p.2 = p.1 + p.2 + 2 * π := by ring
  have h2 : p.1 + (p.2 + 2 * π) = p.1 + p.2 + 2 * π := by ring
  constructor <;> simp only [PathGram_cut, (PathGram_symbol_per p).1,
    (PathGram_symbol_per p).2, Prod.fst_add, Prod.snd_add, add_zero, h1, h2, Real.cos_add_two_pi]

private theorem PathGram_E_per (d : ℤ × ℤ) : PathGram_Per (PathGram_E d) := fun p => by
  have key : ∀ (x : ℂ) (n : ℤ), Complex.exp (x + n * (2 * π * Complex.I)) = Complex.exp x := by
    intro x n
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  constructor
  · simp only [PathGram_E, Prod.fst_add, Prod.snd_add, add_zero]
    rw [← key (Complex.I * ((p.1 * d.1 + p.2 * d.2 : ℝ) : ℂ)) d.1]
    congr 1
    push_cast
    ring
  · simp only [PathGram_E, Prod.fst_add, Prod.snd_add, add_zero]
    rw [← key (Complex.I * ((p.1 * d.1 + p.2 * d.2 : ℝ) : ℂ)) d.2]
    congr 1
    push_cast
    ring

private theorem PathGram_D_symbol (p : ℝ × ℝ) : fderiv ℝ symbol p (PathGram_T p) = 0 := by
  have h : HasFDerivAt symbol
      ((2 * -Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * -Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 := ((Real.hasDerivAt_cos p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p)))
    have h2 := ((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
    have := (h1.const_mul 2).add (h2.const_mul 2)
    convert this using 1
    · funext v
      simp only [symbol, Pi.add_apply, Function.comp]
    · ext <;> simp
  rw [h.fderiv]
  simp [PathGram_T]
  ring

private theorem PathGram_D_w {z : ℂ} (hz : 0 < z.im) (p : ℝ × ℝ) :
    PathGram_D (fun x => (PathGram_w z x : ℂ)) p = 0 := by
  rw [PathGram_D_ofReal ((PathGram_w_contDiff hz).differentiable (by simp) p)]
  set W : ℝ → ℝ := fun s => z.im / ((s - z.re) ^ 2 + z.im ^ 2) with hW
  have hWd : DifferentiableAt ℝ W (symbol p) := by
    have : ContDiff ℝ ∞ W := by
      refine contDiff_const.div (by fun_prop) fun s => by positivity
    exact this.differentiable (by simp) _
  have hc : PathGram_w z = W ∘ symbol := rfl
  have h := hWd.hasDerivAt.comp_hasFDerivAt p
    ((PathGram_symbol_contDiff.differentiable (by simp) p).hasFDerivAt)
  rw [hc, h.fderiv]
  simp [PathGram_D_symbol]

private theorem PathGram_D_E (d : ℤ × ℤ) (p : ℝ × ℝ) :
    PathGram_D (PathGram_E d) p =
      Complex.I * (PathGram_q d p : ℂ) * PathGram_E d p := by
  set φ : ℝ × ℝ → ℝ := fun x => x.1 * d.1 + x.2 * d.2 with hφ
  have hφd : HasFDerivAt φ ((d.1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (d.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul_const (d.1 : ℝ)).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).mul_const (d.2 : ℝ))
    convert this using 1
  have hin : DifferentiableAt ℝ (fun x => Complex.I * ((φ x : ℝ) : ℂ)) p := by
    have : ContDiff ℝ ∞ φ := by rw [hφ]; fun_prop
    have h2 := this.differentiable (by simp) p
    fun_prop
  have hE : PathGram_E d = fun x => Complex.exp (Complex.I * ((φ x : ℝ) : ℂ)) := rfl
  rw [hE, PathGram_D_cexp hin]
  have h₁ : HasFDerivAt (fun x => ((φ x : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p hφd.differentiableAt.hasFDerivAt
  have hmul : PathGram_D (fun x => Complex.I * ((φ x : ℝ) : ℂ)) p =
      Complex.I * PathGram_D (fun x => ((φ x : ℝ) : ℂ)) p := by
    simp only [PathGram_D, (h₁.const_mul Complex.I).fderiv, h₁.fderiv]
    simp
  rw [hmul, PathGram_D_ofReal hφd.differentiableAt, hφd.fderiv]
  simp [PathGram_q, PathGram_T]
  ring

/-! ### Integration by parts against the Poisson weight -/

private theorem PathGram_cont_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Continuous f) :
    Continuous fun p₁ => ∫ p₂ in (0 : ℝ)..2 * π, f (p₁, p₂) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  simpa [Function.uncurry_def] using hf

private theorem PathGram_dint_add {f g : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, (f (p₁, p₂) + g (p₁, p₂)) =
      (∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, f (p₁, p₂)) +
        ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, g (p₁, p₂) := by
  have hi : ∀ p₁ : ℝ, ∫ p₂ in (0 : ℝ)..2 * π, (f (p₁, p₂) + g (p₁, p₂)) =
      (∫ p₂ in (0 : ℝ)..2 * π, f (p₁, p₂)) + ∫ p₂ in (0 : ℝ)..2 * π, g (p₁, p₂) := fun p₁ =>
    intervalIntegral.integral_add
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp only [hi]
  exact intervalIntegral.integral_add ((PathGram_cont_inner hf).intervalIntegrable _ _)
    ((PathGram_cont_inner hg).intervalIntegrable _ _)

/-- A smooth function divided by `q` is smooth when `q` does not vanish on its support. -/
private theorem PathGram_div_contDiff {h Q : ℝ × ℝ → ℂ} (hh : ContDiff ℝ ∞ h)
    (hQ : ContDiff ℝ ∞ Q) (hs : ∀ p ∈ tsupport h, Q p ≠ 0) :
    ContDiff ℝ ∞ fun p => h p / Q p := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ tsupport h
  · simp only [div_eq_mul_inv]
    exact hh.contDiffAt.mul (hQ.contDiffAt.fun_inv (hs p hp))
  · have h0 : h =ᶠ[nhds p] 0 := notMem_tsupport_iff_eventuallyEq.mp hp
    refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [h0] with x hx
    simp [hx]

private theorem PathGram_tsupport_div {h Q : ℝ × ℝ → ℂ} :
    tsupport (fun p => h p / Q p) ⊆ tsupport h := by
  apply closure_mono
  intro p hp
  simp only [Function.mem_support] at hp ⊢
  intro h0
  exact hp (by simp [h0])

private theorem PathGram_tsupport_D {h : ℝ × ℝ → ℂ} :
    tsupport (PathGram_D h) ⊆ tsupport h := by
  refine subset_trans (closure_mono ?_) (tsupport_fderiv_subset (𝕜 := ℝ) (f := h))
  intro p hp
  simp only [Function.mem_support, PathGram_D] at hp ⊢
  intro h0
  exact hp (by simp [h0])

/-- One integration by parts: `∫ h w E = i ∫ D(h/q) w E` when `q ≠ 0` on the support of `h`. -/
private theorem PathGram_step {z : ℂ} (hz : 0 < z.im) (d : ℤ × ℤ) (h : ℝ × ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hP : PathGram_Per h)
    (hs : ∀ p ∈ tsupport h, (PathGram_q d p : ℂ) ≠ 0) :
    ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π,
        h (p₁, p₂) * (PathGram_w z (p₁, p₂) : ℂ) * PathGram_E d (p₁, p₂) =
      Complex.I * ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π,
        PathGram_D (fun p => h p / (PathGram_q d p : ℂ)) (p₁, p₂) *
          (PathGram_w z (p₁, p₂) : ℂ) * PathGram_E d (p₁, p₂) := by
  set Q : ℝ × ℝ → ℂ := fun p => (PathGram_q d p : ℂ) with hQ
  set H : ℝ × ℝ → ℂ := fun p => h p / Q p with hH
  set W : ℝ × ℝ → ℂ := fun p => (PathGram_w z p : ℂ) with hW
  have hQc : ContDiff ℝ ∞ Q := by
    rw [hQ]; exact PathGram_ofReal_contDiff (PathGram_q_contDiff d)
  have hWc : ContDiff ℝ ∞ W := by
    rw [hW]; exact PathGram_ofReal_contDiff (PathGram_w_contDiff hz)
  have hEc := PathGram_E_contDiff d
  have hHc : ContDiff ℝ ∞ H := PathGram_div_contDiff hh hQc hs
  set F : ℝ × ℝ → ℂ := fun p => H p * (W p * PathGram_E d p) with hF
  have hFc : ContDiff ℝ ∞ F := hHc.mul (hWc.mul hEc)
  have hFP : PathGram_Per F :=
    (hP.div (PathGram_q_per d).ofReal).mul ((PathGram_w_per z).ofReal.mul (PathGram_E_per d))
  have hzero := PathGram_ibp F (hFc.of_le (by simp)) hFP
  have hDF : ∀ p, PathGram_D F p = PathGram_D H p * W p * PathGram_E d p +
      Complex.I * (h p * W p * PathGram_E d p) := by
    intro p
    have d1 : ∀ {G : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ G → DifferentiableAt ℝ G p :=
      fun hG => hG.differentiable (by simp) p
    rw [hF, PathGram_D_mul (d1 hHc) (d1 (hWc.mul hEc)), PathGram_D_mul (d1 hWc) (d1 hEc),
      PathGram_D_w hz, PathGram_D_E]
    have hHQ : H p * Q p = h p := by
      by_cases hq : Q p = 0
      · have hp : p ∉ tsupport h := fun hp => hs p hp hq
        have h0 : h p = 0 := image_eq_zero_of_notMem_tsupport hp
        simp [hH, hq, h0]
      · simp [hH, hq]
    have : H p * (W p * (Complex.I * Q p * PathGram_E d p)) =
        Complex.I * ((H p * Q p) * W p * PathGram_E d p) := by ring
    rw [zero_mul, zero_add, this, hHQ]
    ring
  have hc1 : Continuous fun p => PathGram_D H p * W p * PathGram_E d p := by
    have : Continuous (PathGram_D H) :=
      (hHc.continuous_fderiv (by simp)).clm_apply (by unfold PathGram_T; fun_prop)
    exact (this.mul hWc.continuous).mul hEc.continuous
  have hc2 : Continuous fun p => Complex.I * (h p * W p * PathGram_E d p) :=
    continuous_const.mul ((hh.continuous.mul hWc.continuous).mul hEc.continuous)
  simp only [hDF] at hzero
  rw [PathGram_dint_add hc1 hc2] at hzero
  simp only [intervalIntegral.integral_const_mul] at hzero
  have : ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π,
      h (p₁, p₂) * W (p₁, p₂) * PathGram_E d (p₁, p₂) =
      Complex.I * ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π,
        PathGram_D H (p₁, p₂) * W (p₁, p₂) * PathGram_E d (p₁, p₂) := by
    have h2 := eq_neg_of_add_eq_zero_left hzero
    rw [h2, mul_neg, ← mul_assoc, Complex.I_mul_I]
    ring
  exact this


/-! ### Decay of the minorant Gram entries -/

private theorem PathGram_D_contDiff {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (PathGram_D f) :=
  (hf.fderiv_right (by simp)).clm_apply (by unfold PathGram_T; fun_prop)

private theorem PathGram_D_lin {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (a b : ℂ)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    PathGram_D (fun x => a * f x + b * g x) p = a * PathGram_D f p + b * PathGram_D g p := by
  have h : HasFDerivAt (fun x => a * f x + b * g x) (a • fderiv ℝ f p + b • fderiv ℝ g p) p :=
    (hf.hasFDerivAt.const_mul a).add (hg.hasFDerivAt.const_mul b)
  simp only [PathGram_D, h.fderiv]
  simp

private theorem PathGram_cut_nonneg (κ : ℝ) (p : ℝ × ℝ) : 0 ≤ PathGram_cut κ p :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem PathGram_cut_le_one (κ : ℝ) (p : ℝ × ℝ) : PathGram_cut κ p ≤ 1 := by
  unfold PathGram_cut
  have h1 := Real.smoothTransition.le_one ((Real.cos (p.1 + p.2) - (1 - κ / 512)) / (κ / 1024))
  have h2 := Real.smoothTransition.nonneg (((4 - κ / 4) ^ 2 - symbol p ^ 2) /
    ((4 - κ / 4) ^ 2 - (4 - 7 * κ / 24) ^ 2))
  have h3 := Real.smoothTransition.le_one (((4 - κ / 4) ^ 2 - symbol p ^ 2) /
    ((4 - κ / 4) ^ 2 - (4 - 7 * κ / 24) ^ 2))
  have h4 := Real.smoothTransition.nonneg ((Real.cos (p.1 + p.2) - (1 - κ / 512)) / (κ / 1024))
  nlinarith

private theorem PathGram_tsupport_cut {κ : ℝ} (hκ : 0 < κ ∧ κ < 4) :
    tsupport (fun p => (PathGram_cut κ p : ℂ)) ⊆
      {p | 1 - κ / 512 ≤ Real.cos (p.1 + p.2) ∧ symbol p ^ 2 ≤ (4 - κ / 4) ^ 2} := by
  apply closure_minimal
  · intro p hp
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero, PathGram_cut,
      mul_eq_zero, not_or] at hp
    obtain ⟨h1, h2⟩ := hp
    rw [Real.smoothTransition.zero_iff_nonpos, not_le] at h1 h2
    have hd1 : 0 < κ / 1024 := by linarith
    have hd2 : 0 < (4 - κ / 4) ^ 2 - (4 - 7 * κ / 24) ^ 2 := by nlinarith
    constructor
    · have := (div_pos_iff_of_pos_right hd1).mp h1
      linarith
    · have := (div_pos_iff_of_pos_right hd2).mp h2
      linarith
  · have hs : Continuous symbol := PathGram_symbol_contDiff.continuous
    exact (isClosed_le continuous_const
      (by fun_prop : Continuous fun p : ℝ × ℝ => Real.cos (p.1 + p.2))).inter
      (isClosed_le (hs.pow 2) continuous_const)

/-- The algebra on the support of the cutoff: the phase derivative is at least of order
`|d₁ + d₂|` and `sin p₂` stays away from zero. -/
private theorem PathGram_alg {κ : ℝ} (hκ : 0 < κ ∧ κ < 4) {p : ℝ × ℝ}
    (h1 : 1 - κ / 512 ≤ Real.cos (p.1 + p.2)) (h2 : symbol p ^ 2 ≤ (4 - κ / 4) ^ 2)
    (d : ℤ × ℤ) (hd : |((d.1 - d.2 : ℤ) : ℝ)| ≤ 5 * |((d.1 + d.2 : ℤ) : ℝ)|) :
    κ / 9 * ((d.1 + d.2 : ℤ) : ℝ) ^ 2 ≤ PathGram_q d p ^ 2 ∧ κ / 20 ≤ Real.sin p.2 ^ 2 := by
  obtain ⟨hκ0, hκ4⟩ := hκ
  set s₁ := Real.sin p.1
  set s₂ := Real.sin p.2
  set c₁ := Real.cos p.1
  set c₂ := Real.cos p.2
  set A : ℝ := ((d.1 + d.2 : ℤ) : ℝ)
  set B : ℝ := ((d.1 - d.2 : ℤ) : ℝ)
  have e1 : s₁ ^ 2 + c₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have e2 : s₂ ^ 2 + c₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hC : Real.cos (p.1 + p.2) = c₁ * c₂ - s₁ * s₂ := Real.cos_add _ _
  have hS : symbol p = 2 * c₁ + 2 * c₂ := rfl
  rw [hC] at h1
  rw [hS] at h2
  have hq : PathGram_q d p = A * (s₁ - s₂) - B * (s₁ + s₂) := by
    simp only [PathGram_q, A, B]
    push_cast
    ring
  have hSm : 111 * κ / 256 ≤ (s₁ - s₂) ^ 2 := by nlinarith
  have hSp : (s₁ + s₂) ^ 2 ≤ κ / 256 := by nlinarith [sq_nonneg (c₁ - c₂)]
  have hB : B ^ 2 ≤ 25 * A ^ 2 := by
    have := sq_le_sq' (by linarith [abs_nonneg B, neg_abs_le B, le_abs_self B])
      (le_abs_self B |>.trans hd)
    nlinarith [sq_abs A, abs_nonneg A]
  constructor
  · rw [hq]
    nlinarith [sq_nonneg (A * (s₁ - s₂) - 2 * B * (s₁ + s₂)), sq_nonneg A, mul_nonneg
      (sq_nonneg A) (sub_nonneg.mpr hSm), mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hSp)]
  · nlinarith [sq_nonneg ((s₁ - s₂) - 2 * (s₁ + s₂))]

/-- The derivative of `θ(t) = arctan((e(a, t) − Re z)/Im z)` is `−2 sin t · w(a, t)`. -/
private theorem PathGram_hasDerivAt_theta {z : ℂ} (hz : 0 < z.im) (a t : ℝ) :
    HasDerivAt (fun t => Real.arctan ((2 * Real.cos a + 2 * Real.cos t - z.re) / z.im))
      (-2 * Real.sin t * PathGram_w z (a, t)) t := by
  have h1 : HasDerivAt (fun t => (2 * Real.cos a + 2 * Real.cos t - z.re) / z.im)
      (2 * -Real.sin t / z.im) t := by
    have := (((Real.hasDerivAt_cos t).const_mul 2).const_add (2 * Real.cos a)).sub_const z.re
    exact this.div_const z.im
  convert h1.arctan using 1
  have hw : PathGram_w z (a, t) =
      z.im / ((2 * Real.cos a + 2 * Real.cos t - z.re) ^ 2 + z.im ^ 2) := rfl
  rw [hw]
  field_simp
  ring

/-- The one-dimensional bound `∫₀^{2π} sin² t · w(a, t) dt ≤ π²/2`. -/
private theorem PathGram_sin_sq_w {z : ℂ} (hz : 0 < z.im) (a : ℝ) :
    ∫ t in (0 : ℝ)..2 * π, Real.sin t ^ 2 * PathGram_w z (a, t) ≤ π ^ 2 / 2 := by
  set η := z.im
  set Θ : ℝ → ℝ := fun t => Real.arctan ((2 * Real.cos a + 2 * Real.cos t - z.re) / η) with hΘ
  have hder : ∀ t, HasDerivAt Θ (-2 * Real.sin t * PathGram_w z (a, t)) t :=
    fun t => PathGram_hasDerivAt_theta hz a t
  have hwc : Continuous fun t => PathGram_w z (a, t) := by
    have := (PathGram_w_contDiff hz).continuous
    fun_prop
  have hΘc : Continuous Θ := by rw [hΘ]; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
    (u := Real.sin) (u' := Real.cos) (v := Θ) (v' := fun t => -2 * Real.sin t * PathGram_w z (a, t))
    (fun t _ => Real.hasDerivAt_sin t) (fun t _ => hder t)
    (Real.continuous_cos.intervalIntegrable _ _) ((by fun_prop : Continuous
      fun t => -2 * Real.sin t * PathGram_w z (a, t)).intervalIntegrable _ _)
  simp only [Real.sin_two_pi, Real.sin_zero, zero_mul, sub_zero, zero_sub] at hibp
  have hrw : ∫ t in (0 : ℝ)..2 * π, Real.sin t ^ 2 * PathGram_w z (a, t) =
      -(1 / 2) * ∫ t in (0 : ℝ)..2 * π, Real.sin t * (-2 * Real.sin t * PathGram_w z (a, t)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  rw [hrw, hibp]
  have hb : ∫ t in (0 : ℝ)..2 * π, Real.cos t * Θ t ≤ ∫ t in (0 : ℝ)..2 * π, π / 2 := by
    apply intervalIntegral.integral_mono_on (by positivity)
      ((Real.continuous_cos.mul hΘc).intervalIntegrable _ _) intervalIntegrable_const
    intro t _
    have h1 := Real.arctan_lt_pi_div_two ((2 * Real.cos a + 2 * Real.cos t - z.re) / η)
    have h2 := Real.neg_pi_div_two_lt_arctan ((2 * Real.cos a + 2 * Real.cos t - z.re) / η)
    have h3 := Real.cos_le_one t
    have h4 := Real.neg_one_le_cos t
    have : |Real.cos t * Θ t| ≤ π / 2 := by
      rw [abs_mul]
      have : |Θ t| ≤ π / 2 := abs_le.mpr ⟨h2.le, h1.le⟩
      calc |Real.cos t| * |Θ t| ≤ 1 * (π / 2) := by
            gcongr
            exact Real.abs_cos_le_one t
        _ = π / 2 := one_mul _
    exact (le_abs_self _).trans this
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  nlinarith [Real.pi_pos]


private theorem PathGram_norm_dint_le {f : ℝ × ℝ → ℂ} {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) (h : ∀ p, ‖f p‖ ≤ g p) :
    ‖∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, f (p₁, p₂)‖ ≤
      ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, g (p₁, p₂) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  apply intervalIntegral.norm_integral_le_of_norm_le h2π
  · refine Filter.Eventually.of_forall fun p₁ _ => ?_
    apply intervalIntegral.norm_integral_le_of_norm_le h2π
    · exact Filter.Eventually.of_forall fun p₂ _ => h _
    · exact (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (PathGram_cont_inner hg).intervalIntegrable _ _

/-- The second amplitude of the double integration by parts, by two quotient rules. -/
private theorem PathGram_a2_eq {χ Q : ℝ × ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hQ : ContDiff ℝ ∞ Q)
    {p : ℝ × ℝ} (hp : Q p ≠ 0) :
    PathGram_D (fun x => PathGram_D (fun y => χ y / Q y) x / Q x) p =
      ((PathGram_D (PathGram_D χ) p * Q p - χ p * PathGram_D (PathGram_D Q) p) * Q p -
        3 * (PathGram_D χ p * Q p - χ p * PathGram_D Q p) * PathGram_D Q p) / Q p ^ 4 := by
  have dd : ∀ {f : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ f → ∀ x, DifferentiableAt ℝ f x :=
    fun hf x => hf.differentiable (by simp) x
  have hev : ∀ᶠ x in nhds p, Q x ≠ 0 := hQ.continuous.continuousAt.eventually_ne hp
  have ha₁ : ∀ x, Q x ≠ 0 → PathGram_D (fun y => χ y / Q y) x =
      (PathGram_D χ x * Q x - χ x * PathGram_D Q x) / Q x ^ 2 := by
    intro x hx
    rw [show (fun y => χ y / Q y) = fun y => χ y * (Q y)⁻¹ from
      funext fun y => div_eq_mul_inv _ _]
    rw [PathGram_D_mul (dd hχ x) ((dd hQ x).fun_inv hx), PathGram_D_inv (dd hQ x) hx]
    field_simp
    ring
  set N₁ : ℝ × ℝ → ℂ := fun x => PathGram_D χ x * Q x - χ x * PathGram_D Q x with hN₁
  have hN₁c : ContDiff ℝ ∞ N₁ :=
    ((PathGram_D_contDiff hχ).mul hQ).sub (hχ.mul (PathGram_D_contDiff hQ))
  have hev2 : (fun x => PathGram_D (fun y => χ y / Q y) x / Q x) =ᶠ[nhds p]
      fun x => N₁ x * (Q x ^ 3)⁻¹ := by
    filter_upwards [hev] with x hx
    rw [ha₁ x hx]
    simp only [hN₁]
    field_simp
  have hQ3 : (fun x => Q x ^ 3) = fun x => Q x * (Q x * Q x) := funext fun x => by ring
  have hQ3c : ContDiff ℝ ∞ fun x => Q x ^ 3 := hQ.pow 3
  have hDQ3 : PathGram_D (fun x => Q x ^ 3) p = 3 * Q p ^ 2 * PathGram_D Q p := by
    have hQd := dd hQ p
    rw [hQ3, PathGram_D_mul (f := Q) (g := fun x => Q x * Q x) hQd (by fun_prop),
      PathGram_D_mul hQd hQd]
    ring
  have hDN₁ : PathGram_D N₁ p = PathGram_D (PathGram_D χ) p * Q p -
      χ p * PathGram_D (PathGram_D Q) p := by
    have h1 := dd (PathGram_D_contDiff hχ) p
    have h2 := dd hQ p
    have h3 := dd hχ p
    have h4 := dd (PathGram_D_contDiff hQ) p
    rw [hN₁, PathGram_D_sub (f := fun x => PathGram_D χ x * Q x)
      (g := fun x => χ x * PathGram_D Q x) (by fun_prop) (by fun_prop),
      PathGram_D_mul (dd (PathGram_D_contDiff hχ) p) (dd hQ p),
      PathGram_D_mul (dd hχ p) (dd (PathGram_D_contDiff hQ) p)]
    ring
  rw [PathGram_D_congr hev2, PathGram_D_mul (dd hN₁c p) ((dd hQ3c p).fun_inv (pow_ne_zero 3 hp)),
    PathGram_D_inv (dd hQ3c p) (pow_ne_zero 3 hp), hDQ3, hDN₁]
  simp only [hN₁]
  field_simp
  ring

private theorem PathGram_quot_bound {X₁ X₂ χ₀ Y₀ Y₁ Y₂ : ℂ} {M a c : ℝ} (hM : 0 ≤ M)
    (ha : 0 < a) (hc : 0 < c) (h1 : ‖X₁‖ ≤ M) (h2 : ‖X₂‖ ≤ M) (h0 : ‖χ₀‖ ≤ 1)
    (hY0 : ‖Y₀‖ ≤ 12 * a) (hY1 : ‖Y₁‖ ≤ 6 * M * a) (hY2 : ‖Y₂‖ ≤ 6 * M * a)
    (hlow : c * a ^ 2 ≤ ‖Y₀‖ ^ 2) :
    ‖((X₂ * Y₀ - χ₀ * Y₂) * Y₀ - 3 * (X₁ * Y₀ - χ₀ * Y₁) * Y₁) / Y₀ ^ 4‖ ≤
      (216 * M + 324 * M ^ 2) / (c ^ 2 * a ^ 2) := by
  have hn : ‖(X₂ * Y₀ - χ₀ * Y₂) * Y₀ - 3 * (X₁ * Y₀ - χ₀ * Y₁) * Y₁‖ ≤
      (216 * M + 324 * M ^ 2) * a ^ 2 := by
    have e1 : ‖X₂ * Y₀ - χ₀ * Y₂‖ ≤ M * (12 * a) + 1 * (6 * M * a) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      gcongr
    have e2 : ‖X₁ * Y₀ - χ₀ * Y₁‖ ≤ M * (12 * a) + 1 * (6 * M * a) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    calc ‖X₂ * Y₀ - χ₀ * Y₂‖ * ‖Y₀‖ + 3 * ‖X₁ * Y₀ - χ₀ * Y₁‖ * ‖Y₁‖
        ≤ (M * (12 * a) + 1 * (6 * M * a)) * (12 * a) +
          3 * (M * (12 * a) + 1 * (6 * M * a)) * (6 * M * a) := by gcongr
      _ = (216 * M + 324 * M ^ 2) * a ^ 2 := by ring
  have hpos : 0 < ‖Y₀‖ := by
    have : 0 < c * a ^ 2 := by positivity
    nlinarith [norm_nonneg Y₀]
  have hd : c ^ 2 * a ^ 4 ≤ ‖Y₀‖ ^ 4 := by
    have : (c * a ^ 2) ^ 2 ≤ (‖Y₀‖ ^ 2) ^ 2 := by gcongr
    nlinarith
  rw [norm_div, norm_pow]
  calc ‖(X₂ * Y₀ - χ₀ * Y₂) * Y₀ - 3 * (X₁ * Y₀ - χ₀ * Y₁) * Y₁‖ / ‖Y₀‖ ^ 4
      ≤ (216 * M + 324 * M ^ 2) * a ^ 2 / (c ^ 2 * a ^ 4) := by
        gcongr
    _ = (216 * M + 324 * M ^ 2) / (c ^ 2 * a ^ 2) := by
        field_simp

private theorem PathGram_a2_bound {χ Q : ℝ × ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hQ : ContDiff ℝ ∞ Q) {p : ℝ × ℝ} (hp : Q p ≠ 0) {M a c : ℝ} (hM : 0 ≤ M) (ha : 0 < a)
    (hc : 0 < c) (h1 : ‖PathGram_D χ p‖ ≤ M) (h2 : ‖PathGram_D (PathGram_D χ) p‖ ≤ M)
    (h0 : ‖χ p‖ ≤ 1) (hY0 : ‖Q p‖ ≤ 12 * a) (hY1 : ‖PathGram_D Q p‖ ≤ 6 * M * a)
    (hY2 : ‖PathGram_D (PathGram_D Q) p‖ ≤ 6 * M * a) (hlow : c * a ^ 2 ≤ ‖Q p‖ ^ 2) :
    ‖PathGram_D (fun x => PathGram_D (fun y => χ y / Q y) x / Q x) p‖ ≤
      (216 * M + 324 * M ^ 2) / (c ^ 2 * a ^ 2) := by
  rw [PathGram_a2_eq hχ hQ hp]
  exact PathGram_quot_bound hM ha hc h1 h2 h0 hY0 hY1 hY2 hlow

/-- The last integral bound: an amplitude bounded by `c sin² p₂` integrates against the Poisson
weight to at most `c π³`. -/
private theorem PathGram_final {z : ℂ} (hz : 0 < z.im) (d : ℤ × ℤ) {a : ℝ × ℝ → ℂ}
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ p, ‖a p‖ ≤ c * Real.sin p.2 ^ 2) :
    ‖∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π,
        a (p₁, p₂) * (PathGram_w z (p₁, p₂) : ℂ) * PathGram_E d (p₁, p₂)‖ ≤ c * π ^ 3 := by
  have hwc : Continuous fun p => PathGram_w z p := (PathGram_w_contDiff hz).continuous
  have hw0 : ∀ p, 0 ≤ PathGram_w z p := fun p => by
    unfold PathGram_w
    positivity
  have hgc : Continuous fun p : ℝ × ℝ => c * (Real.sin p.2 ^ 2 * PathGram_w z p) := by
    fun_prop
  have hpt : ∀ p, ‖a p * (PathGram_w z p : ℂ) * PathGram_E d p‖ ≤
      c * (Real.sin p.2 ^ 2 * PathGram_w z p) := by
    intro p
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 p)]
    have hE : ‖PathGram_E d p‖ = 1 := by
      simp only [PathGram_E]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hE, mul_one]
    calc ‖a p‖ * PathGram_w z p ≤ c * Real.sin p.2 ^ 2 * PathGram_w z p := by
          gcongr
          · exact hw0 p
          · exact hb p
      _ = c * (Real.sin p.2 ^ 2 * PathGram_w z p) := by ring
  have key := PathGram_norm_dint_le
    (f := fun p => a p * (PathGram_w z p : ℂ) * PathGram_E d p) hgc hpt
  refine key.trans ?_
  calc ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π,
          c * (Real.sin p₂ ^ 2 * PathGram_w z (p₁, p₂))
    _ ≤ ∫ p₁ in (0 : ℝ)..2 * π, c * (π ^ 2 / 2) := by
        apply intervalIntegral.integral_mono_on (by positivity)
          ((PathGram_cont_inner hgc).intervalIntegrable _ _) intervalIntegrable_const
        intro p₁ _
        rw [intervalIntegral.integral_const_mul]
        gcongr
        exact PathGram_sin_sq_w hz p₁
    _ = c * π ^ 3 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- Decay of the minorant Gram entries: `|∫ χ w e^{ip·d}| ≤ C/(d₁ + d₂)²` when
`|d₁ − d₂| ≤ 5|d₁ + d₂|`, uniformly in `z` with `Im z > 0`. -/
private theorem PathGram_decay {κ : ℝ} (hκ : 0 < κ ∧ κ < 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, 0 < z.im → ∀ d : ℤ × ℤ, (d.1 + d.2 : ℤ) ≠ 0 →
      |((d.1 - d.2 : ℤ) : ℝ)| ≤ 5 * |((d.1 + d.2 : ℤ) : ℝ)| →
      ‖∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π,
        (PathGram_cut κ (p₁, p₂) : ℂ) * (PathGram_w z (p₁, p₂) : ℂ) * PathGram_E d (p₁, p₂)‖ ≤
        C / ((d.1 + d.2 : ℤ) : ℝ) ^ 2 := by
  set χ : ℝ × ℝ → ℂ := fun p => (PathGram_cut κ p : ℂ) with hχ
  have hχc : ContDiff ℝ ∞ χ := by
    rw [hχ]; exact PathGram_ofReal_contDiff (PathGram_cut_contDiff κ)
  have hχP : PathGram_Per χ := (PathGram_cut_per κ).ofReal
  set σ₁ : ℝ × ℝ → ℂ := fun p => ((-2 * Real.sin p.2 : ℝ) : ℂ) with hσ₁
  set σ₂ : ℝ × ℝ → ℂ := fun p => ((2 * Real.sin p.1 : ℝ) : ℂ) with hσ₂
  have hσ₁c : ContDiff ℝ ∞ σ₁ := by
    rw [hσ₁]; exact PathGram_ofReal_contDiff (by fun_prop)
  have hσ₂c : ContDiff ℝ ∞ σ₂ := by
    rw [hσ₂]; exact PathGram_ofReal_contDiff (by fun_prop)
  have hσ₁P : PathGram_Per σ₁ := fun p => by
    constructor <;> simp only [hσ₁, Prod.snd_add, add_zero, Real.sin_add_two_pi]
  have hσ₂P : PathGram_Per σ₂ := fun p => by
    constructor <;> simp only [hσ₂, Prod.fst_add, add_zero, Real.sin_add_two_pi]
  have bd : ∀ {f : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ f → PathGram_Per f → ∃ M : ℝ, ∀ p, ‖f p‖ ≤ M :=
    fun hf hP => PathGram_bdd hf.continuous hP
  obtain ⟨M₁, hM₁⟩ := bd (PathGram_D_contDiff hχc) hχP.D
  obtain ⟨M₂, hM₂⟩ := bd (PathGram_D_contDiff (PathGram_D_contDiff hχc)) hχP.D.D
  obtain ⟨M₃, hM₃⟩ := bd (PathGram_D_contDiff hσ₁c) hσ₁P.D
  obtain ⟨M₄, hM₄⟩ := bd (PathGram_D_contDiff (PathGram_D_contDiff hσ₁c)) hσ₁P.D.D
  obtain ⟨M₅, hM₅⟩ := bd (PathGram_D_contDiff hσ₂c) hσ₂P.D
  obtain ⟨M₆, hM₆⟩ := bd (PathGram_D_contDiff (PathGram_D_contDiff hσ₂c)) hσ₂P.D.D
  set M : ℝ := max (max (max M₁ M₂) (max M₃ M₄)) (max (max M₅ M₆) 1) with hM
  have hM0 : 0 ≤ M := le_trans zero_le_one (by simp [hM])
  have hb1 : ∀ p, ‖PathGram_D χ p‖ ≤ M := fun p => (hM₁ p).trans (by simp [hM])
  have hb2 : ∀ p, ‖PathGram_D (PathGram_D χ) p‖ ≤ M := fun p => (hM₂ p).trans (by simp [hM])
  have hb3 : ∀ p, ‖PathGram_D σ₁ p‖ ≤ M := fun p => (hM₃ p).trans (by simp [hM])
  have hb4 : ∀ p, ‖PathGram_D (PathGram_D σ₁) p‖ ≤ M := fun p => (hM₄ p).trans (by simp [hM])
  have hb5 : ∀ p, ‖PathGram_D σ₂ p‖ ≤ M := fun p => (hM₅ p).trans (by simp [hM])
  have hb6 : ∀ p, ‖PathGram_D (PathGram_D σ₂) p‖ ≤ M := fun p => (hM₆ p).trans (by simp [hM])
  set K : ℝ := (216 * M + 324 * M ^ 2) / (κ / 9) ^ 2 * (20 / κ) with hK
  have hK0 : 0 ≤ K := by
    have := hκ.1
    positivity
  refine ⟨K * π ^ 3, by positivity, ?_⟩
  intro z hz d hA hd
  set A : ℝ := ((d.1 + d.2 : ℤ) : ℝ) with hAdef
  have hA0 : A ≠ 0 := Int.cast_ne_zero.mpr hA
  have hApos : 0 < |A| := abs_pos.mpr hA0
  set Q : ℝ × ℝ → ℂ := fun p => (PathGram_q d p : ℂ) with hQ
  have hQσ : Q = fun p => (d.1 : ℂ) * σ₁ p + (d.2 : ℂ) * σ₂ p := by
    funext p
    simp only [hQ, PathGram_q, hσ₁, hσ₂]
    push_cast
    ring
  have hQc : ContDiff ℝ ∞ Q := by rw [hQσ]; fun_prop
  have dd : ∀ {f : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ f → ∀ x, DifferentiableAt ℝ f x :=
    fun hf x => hf.differentiable (by simp) x
  have hDQ : PathGram_D Q = fun p => (d.1 : ℂ) * PathGram_D σ₁ p + (d.2 : ℂ) * PathGram_D σ₂ p := by
    funext p
    rw [hQσ, PathGram_D_lin _ _ (dd hσ₁c p) (dd hσ₂c p)]
  have hDDQ : ∀ p, PathGram_D (PathGram_D Q) p = (d.1 : ℂ) * PathGram_D (PathGram_D σ₁) p +
      (d.2 : ℂ) * PathGram_D (PathGram_D σ₂) p := by
    intro p
    rw [hDQ, PathGram_D_lin _ _ (dd (PathGram_D_contDiff hσ₁c) p)
      (dd (PathGram_D_contDiff hσ₂c) p)]
  -- the size of `d` against `A`
  have hd12 : |(d.1 : ℝ)| + |(d.2 : ℝ)| ≤ 6 * |A| := by
    have e1 : (d.1 : ℝ) = (A + ((d.1 - d.2 : ℤ) : ℝ)) / 2 := by rw [hAdef]; push_cast; ring
    have e2 : (d.2 : ℝ) = (A - ((d.1 - d.2 : ℤ) : ℝ)) / 2 := by rw [hAdef]; push_cast; ring
    rw [e1, e2, abs_div, abs_div, abs_two]
    have := abs_add_le A ((d.1 - d.2 : ℤ) : ℝ)
    have := abs_sub A ((d.1 - d.2 : ℤ) : ℝ)
    linarith
  have hQb : ∀ p, ‖Q p‖ ≤ 12 * |A| := by
    intro p
    simp only [hQ, Complex.norm_real, Real.norm_eq_abs, PathGram_q]
    have h1 := Real.abs_sin_le_one p.1
    have h2 := Real.abs_sin_le_one p.2
    calc |(d.1 : ℝ) * (-2 * Real.sin p.2) + (d.2 : ℝ) * (2 * Real.sin p.1)|
        ≤ |(d.1 : ℝ)| * (2 * |Real.sin p.2|) + |(d.2 : ℝ)| * (2 * |Real.sin p.1|) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          simp
      _ ≤ |(d.1 : ℝ)| * 2 + |(d.2 : ℝ)| * 2 := by gcongr <;> linarith
      _ ≤ 12 * |A| := by linarith
  have hlin : ∀ (u v : ℂ), ‖u‖ ≤ M → ‖v‖ ≤ M →
      ‖(d.1 : ℂ) * u + (d.2 : ℂ) * v‖ ≤ 6 * M * |A| := by
    intro u v hu hv
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    simp only [Complex.norm_intCast]
    calc |(d.1 : ℝ)| * ‖u‖ + |(d.2 : ℝ)| * ‖v‖ ≤ |(d.1 : ℝ)| * M + |(d.2 : ℝ)| * M := by
          gcongr
      _ = (|(d.1 : ℝ)| + |(d.2 : ℝ)|) * M := by ring
      _ ≤ (6 * |A|) * M := by gcongr
      _ = 6 * M * |A| := by ring
  have hsupp : ∀ p ∈ tsupport χ, κ / 9 * A ^ 2 ≤ PathGram_q d p ^ 2 ∧
      κ / 20 ≤ Real.sin p.2 ^ 2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := PathGram_tsupport_cut hκ hp
    exact PathGram_alg hκ h1 h2 d hd
  have hs : ∀ p ∈ tsupport χ, Q p ≠ 0 := by
    intro p hp h0
    have := (hsupp p hp).1
    have hq : PathGram_q d p = 0 := by simpa [hQ] using h0
    rw [hq] at this
    have : 0 < κ / 9 * A ^ 2 := by have := hκ.1; positivity
    linarith
  set a₁ : ℝ × ℝ → ℂ := PathGram_D (fun p => χ p / Q p) with ha₁
  have ha₁c : ContDiff ℝ ∞ a₁ := PathGram_D_contDiff (PathGram_div_contDiff hχc hQc hs)
  have ha₁P : PathGram_Per a₁ := (hχP.div (PathGram_q_per d).ofReal).D
  have ha₁s : tsupport a₁ ⊆ tsupport χ := PathGram_tsupport_D.trans PathGram_tsupport_div
  have step1 := PathGram_step hz d χ hχc hχP hs
  have step2 := PathGram_step hz d a₁ ha₁c ha₁P fun p hp => hs p (ha₁s hp)
  set a₂ : ℝ × ℝ → ℂ := PathGram_D (fun p => a₁ p / Q p) with ha₂
  have hpt : ∀ p, ‖a₂ p‖ ≤ K / A ^ 2 * Real.sin p.2 ^ 2 := by
    intro p
    by_cases hp : p ∈ tsupport χ
    · have hQp := hs p hp
      have hlow : κ / 9 * |A| ^ 2 ≤ ‖Q p‖ ^ 2 := by
        simp only [hQ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact (hsupp p hp).1
      have hDQp : ‖PathGram_D Q p‖ ≤ 6 * M * |A| := by
        rw [hDQ]
        exact hlin _ _ (hb3 p) (hb5 p)
      have hDDQp : ‖PathGram_D (PathGram_D Q) p‖ ≤ 6 * M * |A| := by
        rw [hDDQ]
        exact hlin _ _ (hb4 p) (hb6 p)
      have hχp : ‖χ p‖ ≤ 1 := by
        simp only [hχ, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (PathGram_cut_nonneg κ p)]
        exact PathGram_cut_le_one κ p
      have hκ9 : 0 < κ / 9 := by have := hκ.1; positivity
      refine (PathGram_a2_bound hχc hQc hQp hM0 hApos hκ9 (hb1 p) (hb2 p) hχp (hQb p) hDQp
        hDDQp hlow).trans ?_
      have hs2 := (hsupp p hp).2
      rw [sq_abs, hK]
      have hκ0 := hκ.1
      have hA2 : 0 < A ^ 2 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hA2]
      field_simp
      nlinarith [Real.sin_sq_le_one p.2, sq_nonneg M]
    · have h0 : (fun x => a₁ x / Q x) =ᶠ[nhds p] fun _ => (0 : ℂ) := by
        have : p ∉ tsupport a₁ := fun h => hp (ha₁s h)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp this] with x hx
        simp [hx]
      have : a₂ p = 0 := by
        rw [ha₂, PathGram_D_congr h0]
        simp [PathGram_D]
      rw [this, norm_zero]
      positivity
  rw [step1, step2]
  simp only [norm_mul, Complex.norm_I, one_mul]
  refine (PathGram_final hz d (by positivity) hpt).trans_eq ?_
  ring


/-! ### The diagonal of the minorant -/

private theorem PathGram_cut_eq_one {κ : ℝ} (hκ : 0 < κ ∧ κ < 4) {p : ℝ × ℝ}
    (h1 : 1 - κ / 1024 ≤ Real.cos (p.1 + p.2)) (h2 : |symbol p| ≤ 4 - 7 * κ / 24) :
    PathGram_cut κ p = 1 := by
  obtain ⟨hκ0, hκ4⟩ := hκ
  unfold PathGram_cut
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · have hd : 0 < (4 - κ / 4) ^ 2 - (4 - 7 * κ / 24) ^ 2 := by nlinarith
    rw [le_div_iff₀ hd, one_mul]
    have : symbol p ^ 2 ≤ (4 - 7 * κ / 24) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith
  · rw [le_div_iff₀ (by linarith), one_mul]
    linarith

/-- The diagonal of the minorant is bounded below uniformly in `z`: the cutoff equals one on a
rectangle around the point `(v₀, 2π − v₀)` of the level curve `e = Re z` on the antidiagonal. -/
private theorem PathGram_lower {κ : ℝ} (hκ : 0 < κ ∧ κ < 4) : ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ z : ℂ, |z.re| ≤ 4 - κ / 3 → 0 < z.im → z.im ≤ κ ^ 2 / 4800 →
      d₀ ≤ ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π,
        PathGram_cut κ (p₁, p₂) * PathGram_w z (p₁, p₂) := by
  obtain ⟨hκ0, hκ4⟩ := hκ
  set h₂ : ℝ := κ / 100 with hh₂
  set h : ℝ := κ ^ 2 / 9600 with hh
  refine ⟨2 * h * (π / 4), by positivity, ?_⟩
  intro z hre hz hzs
  set α := z.re
  set η := z.im
  have hα4 : |α / 4| ≤ 1 - κ / 12 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hα1 : -1 ≤ α / 4 ∧ α / 4 ≤ 1 := by
    constructor <;> linarith [abs_le.mp hα4]
  set v₀ := Real.arccos (α / 4) with hv₀
  have hcv : Real.cos v₀ = α / 4 := Real.cos_arccos hα1.1 hα1.2
  have hv0 : 0 ≤ v₀ := Real.arccos_nonneg _
  have hvπ : v₀ ≤ π := Real.arccos_le_pi _
  have hsv0 : 0 ≤ Real.sin v₀ := Real.sin_nonneg_of_nonneg_of_le_pi hv0 hvπ
  have hsv : κ / 12 ≤ Real.sin v₀ := by
    have h1 : Real.sin v₀ ^ 2 = 1 - (α / 4) ^ 2 := by
      rw [← hcv]
      linarith [Real.sin_sq_add_cos_sq v₀]
    have h2 : (α / 4) ^ 2 ≤ (1 - κ / 12) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hα4 2
    nlinarith
  have hv1 : κ / 12 ≤ v₀ := hsv.trans (Real.sin_le hv0)
  have hv2 : κ / 12 ≤ π - v₀ := by
    have := Real.sin_le (sub_nonneg.mpr hvπ)
    rw [Real.sin_pi_sub] at this
    linarith
  have hh₂v : h₂ ≤ κ / 12 := by rw [hh₂]; linarith
  have hκsq : κ ^ 2 ≤ 4 * κ := by nlinarith
  have hhh : h ≤ κ / 2400 := by rw [hh]; linarith
  -- the endpoints of the inner interval
  set jm := 2 * π - v₀ - h₂
  set jp := 2 * π - v₀ + h₂
  have hcos : ∀ t : ℝ, |Real.cos (2 * π - v₀ + t) - Real.cos v₀| ≤ |t| := by
    intro t
    have : Real.cos (2 * π - v₀ + t) = Real.cos (v₀ - t) := by
      rw [show 2 * π - v₀ + t = -(v₀ - t) + 2 * π by ring, Real.cos_add_two_pi, Real.cos_neg]
    rw [this]
    have := Real.abs_cos_sub_cos_le (v₀ - t) v₀
    rwa [show v₀ - t - v₀ = -t by ring, abs_neg] at this
  have hsin_low : ∀ s : ℝ, |s| ≤ h₂ / 2 → κ / 12 - h₂ / 2 ≤ Real.sin (v₀ + s) := by
    intro s hs
    have := Real.abs_sin_sub_sin_le (v₀ + s) v₀
    rw [show v₀ + s - v₀ = s by ring] at this
    have := (abs_le.mp this).1
    linarith
  have hgap : κ ^ 2 / 2600 ≤ Real.cos (v₀ - h₂) - Real.cos v₀ ∧
      κ ^ 2 / 2600 ≤ Real.cos v₀ - Real.cos (v₀ + h₂) := by
    have hs2 : h₂ / π ≤ Real.sin (h₂ / 2) := by
      have := Real.mul_le_sin (x := h₂ / 2) (by positivity) (by
        have := Real.pi_gt_three; rw [hh₂]; linarith)
      calc h₂ / π = 2 / π * (h₂ / 2) := by ring
        _ ≤ _ := this
    have hπ4 : h₂ / 4 ≤ h₂ / π := by
      apply div_le_div_of_nonneg_left (by positivity) Real.pi_pos Real.pi_le_four
    have hpos : 0 ≤ κ / 12 - h₂ / 2 := by rw [hh₂]; linarith
    have e1 : Real.cos (v₀ - h₂) - Real.cos v₀ = 2 * Real.sin (v₀ + -(h₂ / 2)) *
        Real.sin (h₂ / 2) := by
      rw [Real.cos_sub_cos]
      rw [show (v₀ - h₂ + v₀) / 2 = v₀ + -(h₂ / 2) by ring,
        show (v₀ - h₂ - v₀) / 2 = -(h₂ / 2) by ring, Real.sin_neg]
      ring
    have e2 : Real.cos v₀ - Real.cos (v₀ + h₂) = 2 * Real.sin (v₀ + h₂ / 2) *
        Real.sin (h₂ / 2) := by
      rw [Real.cos_sub_cos]
      rw [show (v₀ + (v₀ + h₂)) / 2 = v₀ + h₂ / 2 by ring,
        show (v₀ - (v₀ + h₂)) / 2 = -(h₂ / 2) by ring, Real.sin_neg]
      ring
    have l1 := hsin_low (-(h₂ / 2)) (by rw [abs_neg, abs_of_pos (by positivity)])
    have l2 := hsin_low (h₂ / 2) (by rw [abs_of_pos (by positivity)])
    have hsh : 0 ≤ Real.sin (h₂ / 2) := le_trans (by positivity) hs2
    constructor
    · rw [e1]
      have : (κ / 12 - h₂ / 2) * (h₂ / 4) ≤ Real.sin (v₀ + -(h₂ / 2)) * Real.sin (h₂ / 2) :=
        mul_le_mul l1 (hπ4.trans hs2) (by positivity) (hpos.trans l1)
      rw [hh₂] at this ⊢
      nlinarith
    · rw [e2]
      have : (κ / 12 - h₂ / 2) * (h₂ / 4) ≤ Real.sin (v₀ + h₂ / 2) * Real.sin (h₂ / 2) :=
        mul_le_mul l2 (hπ4.trans hs2) (by positivity) (hpos.trans l2)
      rw [hh₂] at this ⊢
      nlinarith
  -- the inner bound
  have hw0 : ∀ p, 0 ≤ PathGram_w z p := fun p => by
    unfold PathGram_w
    positivity
  have hwc : Continuous fun p => PathGram_w z p := (PathGram_w_contDiff hz).continuous
  have hcc : Continuous fun p => PathGram_cut κ p := (PathGram_cut_contDiff κ).continuous
  have hinner : ∀ p₁ ∈ Set.Icc (v₀ - h) (v₀ + h),
      π / 4 ≤ ∫ p₂ in (0 : ℝ)..2 * π, PathGram_cut κ (p₁, p₂) * PathGram_w z (p₁, p₂) := by
    intro p₁ hp₁
    have hp₁' : |p₁ - v₀| ≤ h := abs_le.mpr ⟨by linarith [hp₁.1], by linarith [hp₁.2]⟩
    have hc1 : |Real.cos p₁ - Real.cos v₀| ≤ h := (Real.abs_cos_sub_cos_le _ _).trans hp₁'
    have hjj : jm ≤ jp := by simp only [jm, jp]; linarith
    have hJ : ∀ t ∈ Set.Icc jm jp, PathGram_cut κ (p₁, t) = 1 := by
      intro t ht
      have ht' : |t - (2 * π - v₀)| ≤ h₂ :=
        abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      apply PathGram_cut_eq_one ⟨hκ0, hκ4⟩
      · have : Real.cos (p₁ + t) = Real.cos (p₁ + t - 2 * π) := by
          rw [Real.cos_sub_two_pi]
        simp only
        rw [this]
        have hb : |p₁ + t - 2 * π| ≤ h + h₂ := by
          calc |p₁ + t - 2 * π| = |(p₁ - v₀) + (t - (2 * π - v₀))| := by ring_nf
            _ ≤ |p₁ - v₀| + |t - (2 * π - v₀)| := abs_add_le _ _
            _ ≤ h + h₂ := add_le_add hp₁' ht'
        have := Real.one_sub_sq_div_two_le_cos (x := p₁ + t - 2 * π)
        have hsq : (p₁ + t - 2 * π) ^ 2 ≤ (h + h₂) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        have : (h + h₂) ^ 2 ≤ κ / 512 := by
          rw [hh, hh₂]
          nlinarith
        linarith
      · have hct := hcos (t - (2 * π - v₀))
        rw [show 2 * π - v₀ + (t - (2 * π - v₀)) = t by ring] at hct
        have : symbol (p₁, t) = 2 * Real.cos p₁ + 2 * Real.cos t := rfl
        rw [this]
        have hαe : α = 2 * Real.cos v₀ + 2 * Real.cos v₀ := by rw [hcv]; ring
        have h1 := abs_le.mp hc1
        have h2 := abs_le.mp (hct.trans ht')
        have h3 := abs_le.mp hre
        rw [abs_le]
        constructor <;> nlinarith
    -- the arctangent bound on the inner interval
    set Θ : ℝ → ℝ := fun t => Real.arctan ((2 * Real.cos p₁ + 2 * Real.cos t - α) / η)
    have hΘ : ∀ t, HasDerivAt Θ (-2 * Real.sin t * PathGram_w z (p₁, t)) t :=
      fun t => PathGram_hasDerivAt_theta hz p₁ t
    have hend : (Θ jp - Θ jm) / 2 ≥ π / 4 := by
      have hcjp : Real.cos jp = Real.cos (v₀ - h₂) := by
        simp only [jp]
        rw [show 2 * π - v₀ + h₂ = -(v₀ - h₂) + 2 * π by ring, Real.cos_add_two_pi,
          Real.cos_neg]
      have hcjm : Real.cos jm = Real.cos (v₀ + h₂) := by
        simp only [jm]
        rw [show 2 * π - v₀ - h₂ = -(v₀ + h₂) + 2 * π by ring, Real.cos_add_two_pi,
          Real.cos_neg]
      have hαe : α = 4 * Real.cos v₀ := by rw [hcv]; ring
      have h1 := abs_le.mp hc1
      have hp : 1 ≤ (2 * Real.cos p₁ + 2 * Real.cos jp - α) / η := by
        rw [le_div_iff₀ hz, one_mul, hcjp, hαe]
        nlinarith [hgap.1]
      have hm : (2 * Real.cos p₁ + 2 * Real.cos jm - α) / η ≤ -1 := by
        rw [div_le_iff₀ hz, hcjm, hαe]
        nlinarith [hgap.2]
      have a1 : π / 4 ≤ Θ jp := by
        rw [← Real.arctan_one]
        exact Real.arctan_strictMono.monotone hp
      have a2 : Θ jm ≤ -(π / 4) := by
        rw [← Real.arctan_one, ← Real.arctan_neg]
        exact Real.arctan_strictMono.monotone hm
      linarith
    have hcontJ : Continuous fun t => -2 * Real.sin t * PathGram_w z (p₁, t) := by fun_prop
    have hFTC : ∫ t in jm..jp, -2 * Real.sin t * PathGram_w z (p₁, t) = Θ jp - Θ jm :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hΘ t)
        (hcontJ.intervalIntegrable _ _)
    have hj0 : 0 ≤ jm := by simp only [jm]; linarith [Real.pi_gt_three]
    have hj2 : jp ≤ 2 * π := by simp only [jp]; linarith
    calc π / 4 ≤ (Θ jp - Θ jm) / 2 := hend
      _ = ∫ t in jm..jp, -Real.sin t * PathGram_w z (p₁, t) := by
        rw [← hFTC, ← intervalIntegral.integral_div]
        congr 1
        funext t
        ring
      _ ≤ ∫ t in jm..jp, PathGram_cut κ (p₁, t) * PathGram_w z (p₁, t) := by
        apply intervalIntegral.integral_mono_on hjj ((by fun_prop : Continuous
          fun t => -Real.sin t * PathGram_w z (p₁, t)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun t => PathGram_cut κ (p₁, t) *
            PathGram_w z (p₁, t)).intervalIntegrable _ _)
        intro t ht
        rw [hJ t ht, one_mul]
        have := Real.neg_one_le_sin t
        nlinarith [hw0 (p₁, t)]
      _ ≤ ∫ t in (0 : ℝ)..2 * π, PathGram_cut κ (p₁, t) * PathGram_w z (p₁, t) := by
        apply intervalIntegral.integral_mono_interval hj0 hjj hj2
        · exact Filter.Eventually.of_forall fun t =>
            mul_nonneg (PathGram_cut_nonneg κ _) (hw0 _)
        · exact (by fun_prop : Continuous fun t => PathGram_cut κ (p₁, t) *
            PathGram_w z (p₁, t)).intervalIntegrable _ _
  -- the outer bound
  have hGc : Continuous fun p₁ => ∫ p₂ in (0 : ℝ)..2 * π,
      PathGram_cut κ (p₁, p₂) * PathGram_w z (p₁, p₂) :=
    PathGram_cont_inner (f := fun p => PathGram_cut κ p * PathGram_w z p) (by fun_prop)
  have hG0 : ∀ p₁, 0 ≤ ∫ p₂ in (0 : ℝ)..2 * π,
      PathGram_cut κ (p₁, p₂) * PathGram_w z (p₁, p₂) := fun p₁ =>
    intervalIntegral.integral_nonneg (by positivity) fun t _ =>
      mul_nonneg (PathGram_cut_nonneg κ _) (hw0 _)
  have hI0 : 0 ≤ v₀ - h := by linarith
  have hI2 : v₀ + h ≤ 2 * π := by linarith [Real.pi_gt_three]
  have hIh : v₀ - h ≤ v₀ + h := by linarith [show 0 ≤ h by positivity]
  calc 2 * h * (π / 4) = ∫ _ in (v₀ - h)..(v₀ + h), π / 4 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ ∫ p₁ in (v₀ - h)..(v₀ + h), ∫ p₂ in (0 : ℝ)..2 * π,
        PathGram_cut κ (p₁, p₂) * PathGram_w z (p₁, p₂) :=
        intervalIntegral.integral_mono_on hIh intervalIntegrable_const
          (hGc.intervalIntegrable _ _) hinner
    _ ≤ _ := intervalIntegral.integral_mono_interval hI0 hIh hI2
        (Filter.Eventually.of_forall hG0) (hGc.intervalIntegrable _ _)


/-! ### Reflections and the integer lift of a short-step path -/

private theorem PathGram_cos_freq_neg {L : ℕ} [NeZero L] (j : ZMod L) :
    Real.cos (freq L (-j)) = Real.cos (freq L j) := by
  have h : ∀ j : ZMod L, (ZMod.stdAddChar j : ℂ) = Complex.exp ((freq L j : ℂ) * Complex.I) := by
    intro j
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    simp only [freq]
    push_cast
    ring
  have hre : ∀ j : ZMod L, Real.cos (freq L j) = (ZMod.stdAddChar j : ℂ).re := by
    intro j
    rw [h, Complex.exp_ofReal_mul_I_re]
  rw [hre, hre, AddChar.map_neg_eq_conj, Complex.conj_re]

private theorem PathGram_cos_freq_sign {L : ℕ} [NeZero L] {σ : ZMod L} (hσ : σ = 1 ∨ σ = -1)
    (j : ZMod L) : Real.cos (freq L (σ * j)) = Real.cos (freq L j) := by
  rcases hσ with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, PathGram_cos_freq_neg]

private theorem PathGram_sign_sq {L : ℕ} {σ : ZMod L} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> ring

/-- The kernel sum is invariant under the reflections `(a, b) ↦ (σa, τb)`, `σ, τ = ±1`. -/
private theorem PathGram_sum_refl {L : ℕ} [NeZero L] (z : ℂ) {σ τ : ZMod L}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (a b : ZMod L) :
    ∑ k : Site L, phase L k (σ * a, τ * b) * ((dispersion L k : ℂ) - z)⁻¹ =
      ∑ k : Site L, phase L k (a, b) * ((dispersion L k : ℂ) - z)⁻¹ := by
  have hinv : Function.Involutive fun k : Site L => (σ * k.1, τ * k.2) := by
    intro k
    change (σ * (σ * k.1), τ * (τ * k.2)) = k
    rw [← mul_assoc, ← mul_assoc, PathGram_sign_sq hσ, PathGram_sign_sq hτ, one_mul, one_mul]
  refine Fintype.sum_bijective _ hinv.bijective _ _ fun k => ?_
  have hd : dispersion L (σ * k.1, τ * k.2) = dispersion L k := by
    simp only [dispersion, symbol]
    rw [PathGram_cos_freq_sign hσ, PathGram_cos_freq_sign hτ]
  change phase L k (σ * a, τ * b) * ((dispersion L k : ℂ) - z)⁻¹ =
    phase L (σ * k.1, τ * k.2) (a, b) * ((dispersion L (σ * k.1, τ * k.2) : ℂ) - z)⁻¹
  rw [hd]
  have e1 : k.1 * (σ * a) = σ * k.1 * a := by ring
  have e2 : k.2 * (τ * b) = τ * k.2 * b := by ring
  simp only [phase]
  rw [e1, e2]

/-- Integer lift of a short-step path, normalized so that the increments lie in
`{(1,0), (2,0), (1,1), (1,−1)}` and the second coordinate does not decrease overall. -/
private theorem PathGram_lift {L : ℕ} [NeZero L] {k : ℕ} (hk : 0 < k) (p : Fin k → Site L)
    (hp : IsShortPath p) :
    ∃ σ τ : ZMod L, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧ ∃ y : ℕ → ℤ × ℤ,
      (∀ n, n + 1 < k →
        y (n + 1) - y n ∈ ({(1, 0), (2, 0), (1, 1), (1, -1)} : Set (ℤ × ℤ))) ∧
      (∀ _ : 0 < k, (y 0).2 ≤ (y (k - 1)).2) ∧
      ∀ i j : Fin k, p i - p j =
        (σ * (((y i - y j).1 : ℤ) : ZMod L), τ * (((y i - y j).2 : ℤ) : ZMod L)) := by
  classical
  obtain ⟨σ, hσ, hP⟩ := hp
  set S : Set (ℤ × ℤ) := {(1, 0), (2, 0), (1, 1), (1, -1)} with hS
  have hex : ∀ i (h : i + 1 < k), ∃ e : ℤ × ℤ, e ∈ S ∧
      p ⟨i + 1, h⟩ - p ⟨i, Nat.lt_of_succ_lt h⟩ = (σ * (e.1 : ZMod L), (e.2 : ZMod L)) := by
    intro i h
    have hm := hP i h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with hm | hm | hm | hm
    · exact ⟨(1, 0), by simp [hS], by rw [hm]; simp⟩
    · exact ⟨(2, 0), by simp [hS], by rw [hm]; ext <;> simp; ring⟩
    · exact ⟨(1, 1), by simp [hS], by rw [hm]; simp⟩
    · exact ⟨(1, -1), by simp [hS], by rw [hm]; simp⟩
  choose δ hδS hδ using hex
  set δ' : ℕ → ℤ × ℤ := fun i => if h : i + 1 < k then δ i h else 0 with hδ'
  set x : ℕ → ℤ × ℤ := fun n => ∑ l ∈ Finset.range n, δ' l with hx
  have hxs : ∀ n, x (n + 1) - x n = δ' n := by
    intro n
    simp only [hx, Finset.sum_range_succ]
    abel
  have hpx : ∀ n (hn : n < k), p ⟨n, hn⟩ =
      p ⟨0, hk⟩ + (σ * (((x n).1 : ℤ) : ZMod L), (((x n).2 : ℤ) : ZMod L)) := by
    intro n
    induction n with
    | zero => intro _; simp [hx]
    | succ n ih =>
      intro hn
      have h1 := hδ n hn
      have h2 : x (n + 1) = x n + δ n hn := by
        rw [← sub_eq_iff_eq_add', hxs]
        simp only [hδ', dite_eq_left hn]
      rw [← sub_add_cancel (p ⟨n + 1, hn⟩) (p ⟨n, Nat.lt_of_succ_lt hn⟩), h1,
        ih (Nat.lt_of_succ_lt hn), h2]
      ext <;> simp <;> ring
  set t : ℤ := if 0 ≤ (x (k - 1)).2 then 1 else -1 with ht
  have ht2 : t * t = 1 := by simp only [ht]; split_ifs <;> norm_num
  refine ⟨σ, (t : ZMod L), hσ, ?_, fun n => ((x n).1, t * (x n).2), ?_, ?_, ?_⟩
  · simp only [ht]
    split_ifs <;> simp
  · intro n hn
    have h1 := hxs n
    simp only [hδ', dite_eq_left hn] at h1
    have h2 := hδS n hn
    have e1 : (x (n + 1)).1 - (x n).1 = (δ n hn).1 := by rw [← h1]; rfl
    have e2 : (x (n + 1)).2 - (x n).2 = (δ n hn).2 := by rw [← h1]; rfl
    simp only [hS, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff] at h2 ⊢
    simp only [Prod.fst_sub, Prod.snd_sub]
    rcases (show t = 1 ∨ t = -1 by simp only [ht]; split_ifs <;> simp) with h | h <;>
      rw [h] <;> omega
  · intro _
    simp only [hx, Finset.range_zero, Finset.sum_empty, Prod.snd_zero, mul_zero, ht]
    split_ifs with h
    · simpa using h
    · push Not at h
      nlinarith
  · intro i j
    rw [hpx i i.isLt, hpx j j.isLt]
    have hc : ((t : ℤ) : ZMod L) * ((t : ℤ) : ZMod L) = 1 := by
      rw [← Int.cast_mul, ht2, Int.cast_one]
    ext
    · simp only [Prod.fst_add, Prod.fst_sub, Prod.mk_sub_mk, Int.cast_sub]
      ring
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.mk_sub_mk, Int.cast_sub, Int.cast_mul]
      linear_combination (((x j).2 : ZMod L) - ((x i).2 : ZMod L)) * hc


/-! ### The torus Gram matrix and its minorant -/

private theorem PathGram_phase_eq {L : ℕ} [NeZero L] (k : Site L) (d : ℤ × ℤ) :
    phase L k ((d.1 : ZMod L), (d.2 : ZMod L)) = PathGram_E d (freq L k.1, freq L k.2) := by
  have h1 : ∀ (j : ZMod L) (n : ℤ), j * (n : ZMod L) = ((j.val * n : ℤ) : ZMod L) := by
    intro j n
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  simp only [phase, PathGram_E, freq, h1, ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private theorem PathGram_E_sub (a b : ℤ × ℤ) (q : ℝ × ℝ) :
    PathGram_E (a - b) q = PathGram_E a q * (starRingEnd ℂ) (PathGram_E b q) := by
  simp only [PathGram_E, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Prod.fst_sub, Prod.snd_sub]
  congr 1
  push_cast
  ring

private theorem PathGram_re_sum2 {k : ℕ} (a : Fin k → Fin k → ℝ) (b : Fin k → Fin k → ℂ) :
    ∑ i, ∑ j, a i j * (b i j).re = (∑ i, ∑ j, (a i j : ℂ) * b i j).re := by
  simp [Complex.re_sum]

private theorem PathGram_im_sum2 {k : ℕ} (a : Fin k → Fin k → ℝ) (b : Fin k → Fin k → ℂ) :
    ∑ i, ∑ j, a i j * (b i j).im = (∑ i, ∑ j, (a i j : ℂ) * b i j).im := by
  simp [Complex.im_sum]

/-- The torus quadratic form of `Im G` dominates the one of the cut-off Poisson weight. -/
private theorem PathGram_form_ge {L : ℕ} [NeZero L] {k : ℕ} (κ : ℝ) {z : ℂ} (hz : 0 < z.im)
    (p : Fin k → Site L) (x : Fin k → ℤ × ℤ) {σ τ : ZMod L} (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1)
    (hx : ∀ i j, p i - p j = (σ * ((x i - x j).1 : ZMod L), τ * ((x i - x j).2 : ZMod L)))
    (v : Fin k → ℝ) :
    ∑ i, ∑ j, v i * v j * (gridAvg L fun q => (PathGram_cut κ q : ℂ) *
        (PathGram_w z q : ℂ) * PathGram_E (x i - x j) q).re ≤
      ∑ i, ∑ j, v i * (freeKernel L z (p i) (p j)).im * v j := by
  set q : Site L → ℝ × ℝ := fun k => (freq L k.1, freq L k.2) with hq
  set F : Site L → ℂ := fun k => ∑ i, (v i : ℂ) * PathGram_E (x i) (q k) with hF
  have key : ∀ c : Site L → ℂ, ∑ i, ∑ j, (v i : ℂ) * (v j : ℂ) *
      ∑ k, c k * PathGram_E (x i - x j) (q k) = ∑ k, c k * ((‖F k‖ ^ 2 : ℝ) : ℂ) := by
    intro c
    have h1 : ∀ k, ((‖F k‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) (F k) * F k := by
      intro k
      rw [mul_comm, Complex.mul_conj']
      push_cast
      ring
    simp only [h1]
    simp only [hF, map_sum, map_mul, Complex.conj_ofReal, PathGram_E_sub, Finset.mul_sum,
      Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hcL : ((L : ℂ) ^ 2)⁻¹ = (((L : ℝ) ^ 2)⁻¹ : ℝ) := by push_cast; ring
  -- the right side
  have hR : ∑ i, ∑ j, v i * (freeKernel L z (p i) (p j)).im * v j =
      ((L : ℝ) ^ 2)⁻¹ * ∑ k, PathGram_w z (q k) * ‖F k‖ ^ 2 := by
    have hG : ∀ i j, freeKernel L z (p i) (p j) = ((L : ℂ) ^ 2)⁻¹ *
        ∑ k, ((dispersion L k : ℂ) - z)⁻¹ * PathGram_E (x i - x j) (q k) := by
      intro i j
      change ((L : ℂ) ^ 2)⁻¹ * ∑ k, phase L k (p i - p j) * ((dispersion L k : ℂ) - z)⁻¹ = _
      rw [hx, PathGram_sum_refl z hσ hτ]
      simp only [PathGram_phase_eq, hq]
      congr 1
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hsum : ∑ i, ∑ j, ((v i * v j : ℝ) : ℂ) * freeKernel L z (p i) (p j) =
        ((L : ℂ) ^ 2)⁻¹ * ∑ k, ((dispersion L k : ℂ) - z)⁻¹ * ((‖F k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← key]
      simp only [hG, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    have him : ∀ k, (((dispersion L k : ℂ) - z)⁻¹ * ((‖F k‖ ^ 2 : ℝ) : ℂ)).im =
        PathGram_w z (q k) * ‖F k‖ ^ 2 := by
      intro k
      rw [Complex.im_mul_ofReal, Complex.inv_im, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        PathGram_w, hq, dispersion]
      ring
    calc ∑ i, ∑ j, v i * (freeKernel L z (p i) (p j)).im * v j
        = ∑ i, ∑ j, (v i * v j) * (freeKernel L z (p i) (p j)).im := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = _ := by
          rw [PathGram_im_sum2, hsum, hcL, Complex.im_ofReal_mul, Complex.im_sum]
          simp only [him]
  -- the left side
  have hLft : ∑ i, ∑ j, v i * v j * (gridAvg L fun q => (PathGram_cut κ q : ℂ) *
        (PathGram_w z q : ℂ) * PathGram_E (x i - x j) q).re =
      ((L : ℝ) ^ 2)⁻¹ * ∑ k, PathGram_cut κ (q k) * PathGram_w z (q k) * ‖F k‖ ^ 2 := by
    have hsum : ∑ i, ∑ j, ((v i * v j : ℝ) : ℂ) * (gridAvg L fun q => (PathGram_cut κ q : ℂ) *
        (PathGram_w z q : ℂ) * PathGram_E (x i - x j) q) = ((L : ℂ) ^ 2)⁻¹ *
          ∑ k, ((PathGram_cut κ (q k) * PathGram_w z (q k) : ℝ) : ℂ) *
            ((‖F k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← key]
      simp only [gridAvg, Finset.mul_sum, hq]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [PathGram_re_sum2, hsum, hcL, Complex.re_ofReal_mul, Complex.re_sum]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hR, hLft]
  gcongr with k
  have hw : 0 ≤ PathGram_w z (q k) := by unfold PathGram_w; positivity
  have h1 := PathGram_cut_le_one κ (q k)
  have h0 := PathGram_cut_nonneg κ (q k)
  have hF0 : 0 ≤ ‖F k‖ ^ 2 := by positivity
  nlinarith [mul_nonneg hw hF0]


/-! ### Quadrature, diagonal dominance and the separation sum -/

private theorem PathGram_cut_lip (κ : ℝ) : ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ p p' : ℝ × ℝ,
    |PathGram_cut κ p - PathGram_cut κ p'| ≤ Lc * dist p p' := by
  have hc := PathGram_cut_contDiff κ
  obtain ⟨M, hM⟩ := PathGram_bdd (hc.continuous_fderiv (by simp)) (PathGram_cut_per κ).fderiv
  refine ⟨max M 0, le_max_right _ _, fun p p' => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := PathGram_cut κ)
    (C := max M 0) (fun x _ => hc.differentiable (by simp) x)
    (fun x _ => (hM x).trans (le_max_left M 0))
    (Set.mem_univ p') (Set.mem_univ p)
  rw [Real.norm_eq_abs] at this
  rwa [dist_eq_norm]

private theorem PathGram_w_lip {z : ℂ} (hz : 0 < z.im) (s s' : ℝ) :
    |z.im / ((s - z.re) ^ 2 + z.im ^ 2) - z.im / ((s' - z.re) ^ 2 + z.im ^ 2)| ≤
      |s - s'| / z.im ^ 2 := by
  set η := z.im
  set t := s - z.re
  set t' := s' - z.re
  have hD : 0 < t ^ 2 + η ^ 2 := by positivity
  have hD' : 0 < t' ^ 2 + η ^ 2 := by positivity
  have htt : s - s' = t - t' := by simp only [t, t']; ring
  rw [htt, div_sub_div _ _ hD.ne' hD'.ne', abs_div, abs_of_pos (mul_pos hD hD'),
    div_le_div_iff₀ (mul_pos hD hD') (by positivity)]
  have e : η * (t' ^ 2 + η ^ 2) - (t ^ 2 + η ^ 2) * η = η * (t' - t) * (t' + t) := by ring
  rw [e, abs_mul, abs_mul, abs_of_pos hz, abs_sub_comm t' t]
  have h1 : 2 * |t| * η ≤ t ^ 2 + η ^ 2 := by
    nlinarith [sq_nonneg (|t| - η), sq_abs t]
  have h2 : 2 * |t'| * η ≤ t' ^ 2 + η ^ 2 := by
    nlinarith [sq_nonneg (|t'| - η), sq_abs t']
  have h3 : |t' + t| ≤ |t'| + |t| := abs_add_le _ _
  have hη2 : η ^ 2 ≤ t ^ 2 + η ^ 2 := by nlinarith [sq_nonneg t]
  have hη2' : η ^ 2 ≤ t' ^ 2 + η ^ 2 := by nlinarith [sq_nonneg t']
  have k1 : η ^ 3 * (2 * |t'|) ≤ (t ^ 2 + η ^ 2) * (t' ^ 2 + η ^ 2) := by
    have := mul_le_mul hη2 h2 (by positivity) (by positivity)
    nlinarith
  have k2 : η ^ 3 * (2 * |t|) ≤ (t ^ 2 + η ^ 2) * (t' ^ 2 + η ^ 2) := by
    have := mul_le_mul h1 hη2' (by positivity) (by positivity)
    nlinarith
  have hab : 0 ≤ |t - t'| := abs_nonneg _
  calc η * |t - t'| * |t' + t| * η ^ 2 ≤ η * |t - t'| * (|t'| + |t|) * η ^ 2 := by gcongr
    _ = |t - t'| * (η ^ 3 * (2 * |t'|) + η ^ 3 * (2 * |t|)) / 2 := by ring
    _ ≤ |t - t'| * ((t ^ 2 + η ^ 2) * (t' ^ 2 + η ^ 2) +
        (t ^ 2 + η ^ 2) * (t' ^ 2 + η ^ 2)) / 2 := by
        gcongr
    _ = |t - t'| * ((t ^ 2 + η ^ 2) * (t' ^ 2 + η ^ 2)) := by ring

/-- Quadrature for the cut-off Gram entries: the grid average differs from the torus average by
at most `(2π/L)(L_χ/η + 4/η² + (|d₁| + |d₂|)/η)`. -/
private theorem PathGram_quad (κ : ℝ) : ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (L : ℕ) [NeZero L] (z : ℂ),
    0 < z.im → ∀ d : ℤ × ℤ,
    ‖gridAvg L (fun q => (PathGram_cut κ q : ℂ) * (PathGram_w z q : ℂ) * PathGram_E d q) -
      torusAvg (fun q => (PathGram_cut κ q : ℂ) * (PathGram_w z q : ℂ) * PathGram_E d q)‖ ≤
      2 * π / L * (Lc / z.im + 4 / z.im ^ 2 + (|(d.1 : ℝ)| + |(d.2 : ℝ)|) / z.im) := by
  obtain ⟨Lc, hLc0, hLc⟩ := PathGram_cut_lip κ
  refine ⟨Lc, hLc0, fun L _ z hz d => ?_⟩
  set η := z.im
  set K : ℝ := Lc / η + 4 / η ^ 2 + (|(d.1 : ℝ)| + |(d.2 : ℝ)|) / η with hK
  have hK0 : 0 ≤ K := by positivity
  have hlip : LipschitzWith K.toNNReal
      (fun q => (PathGram_cut κ q : ℂ) * (PathGram_w z q : ℂ) * PathGram_E d q) := by
    apply LipschitzWith.of_dist_le_mul
    intro p p'
    rw [Real.coe_toNNReal _ hK0, dist_eq_norm]
    have hd1 : |p.1 - p'.1| ≤ dist p p' := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hd2 : |p.2 - p'.2| ≤ dist p p' := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have hdist0 : 0 ≤ dist p p' := dist_nonneg
    have hw : ∀ q, 0 ≤ PathGram_w z q ∧ PathGram_w z q ≤ 1 / η := by
      intro q
      unfold PathGram_w
      constructor
      · positivity
      · rw [div_le_div_iff₀ (by positivity) hz]
        nlinarith [sq_nonneg (symbol q - z.re)]
    have hc : ∀ q, 0 ≤ PathGram_cut κ q ∧ PathGram_cut κ q ≤ 1 :=
      fun q => ⟨PathGram_cut_nonneg κ q, PathGram_cut_le_one κ q⟩
    have hE : ∀ q, ‖PathGram_E d q‖ = 1 := by
      intro q
      simp only [PathGram_E]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hEd : ‖PathGram_E d p - PathGram_E d p'‖ ≤
        (|(d.1 : ℝ)| + |(d.2 : ℝ)|) * dist p p' := by
      have hsplit : PathGram_E d p - PathGram_E d p' = PathGram_E d p' *
          (Complex.exp (Complex.I * (((p.1 - p'.1) * d.1 + (p.2 - p'.2) * d.2 : ℝ) : ℂ)) - 1) := by
        simp only [PathGram_E]
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hsplit, norm_mul, hE, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg (d.1 : ℝ), abs_nonneg (d.2 : ℝ)]
    have hwd : |PathGram_w z p - PathGram_w z p'| ≤ 4 * dist p p' / η ^ 2 := by
      refine (PathGram_w_lip hz _ _).trans ?_
      gcongr
      have : symbol p - symbol p' = 2 * (Real.cos p.1 - Real.cos p'.1) +
          2 * (Real.cos p.2 - Real.cos p'.2) := by simp only [symbol]; ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_two]
      have := Real.abs_cos_sub_cos_le p.1 p'.1
      have := Real.abs_cos_sub_cos_le p.2 p'.2
      linarith
    have hsplit : (PathGram_cut κ p : ℂ) * (PathGram_w z p : ℂ) * PathGram_E d p -
        (PathGram_cut κ p' : ℂ) * (PathGram_w z p' : ℂ) * PathGram_E d p' =
        ((PathGram_cut κ p - PathGram_cut κ p' : ℝ) : ℂ) * (PathGram_w z p : ℂ) * PathGram_E d p +
        (PathGram_cut κ p' : ℂ) * ((PathGram_w z p - PathGram_w z p' : ℝ) : ℂ) *
          PathGram_E d p +
        (PathGram_cut κ p' : ℂ) * (PathGram_w z p' : ℂ) * (PathGram_E d p - PathGram_E d p') := by
      push_cast
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE, mul_one]
    rw [abs_of_nonneg (hw p).1, abs_of_nonneg (hc p').1, abs_of_nonneg (hw p').1]
    have t1 : |PathGram_cut κ p - PathGram_cut κ p'| * PathGram_w z p ≤
        Lc * dist p p' * (1 / η) :=
      mul_le_mul (hLc p p') (hw p).2 (hw p).1 (by positivity)
    have t2 : PathGram_cut κ p' * |PathGram_w z p - PathGram_w z p'| ≤
        1 * (4 * dist p p' / η ^ 2) :=
      mul_le_mul (hc p').2 hwd (abs_nonneg _) zero_le_one
    have t3 : PathGram_cut κ p' * PathGram_w z p' * ‖PathGram_E d p - PathGram_E d p'‖ ≤
        1 * (1 / η) * ((|(d.1 : ℝ)| + |(d.2 : ℝ)|) * dist p p') :=
      mul_le_mul (mul_le_mul (hc p').2 (hw p').2 (hw p').1 zero_le_one) hEd (norm_nonneg _)
        (by positivity)
    calc _ ≤ Lc * dist p p' * (1 / η) + 1 * (4 * dist p p' / η ^ 2) +
          1 * (1 / η) * ((|(d.1 : ℝ)| + |(d.2 : ℝ)|) * dist p p') := by linarith
      _ = K * dist p p' := by rw [hK]; field_simp
  have := gridAvg_sub_torusAvg_le (L := L) _ _ hlip
  rwa [Real.coe_toNNReal _ hK0] at this

/-- Diagonal dominance: a form whose diagonal is at least `d` and whose off-diagonal entries
are bounded by a symmetric array with row sums at most `B` is at least `(d − B)‖v‖²`. -/
private theorem PathGram_dd {ι : Type*} [DecidableEq ι] (S : Finset ι) (M m : ι → ι → ℝ)
    (d B : ℝ) (hdiag : ∀ i ∈ S, d ≤ M i i)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |M i j| ≤ m i j) (hsym : ∀ i j, m i j = m j i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S.erase i, m i j ≤ B) (v : ι → ℝ) :
    (d - B) * ∑ i ∈ S, v i ^ 2 ≤ ∑ i ∈ S, ∑ j ∈ S, v i * v j * M i j := by
  have hsplit : ∀ i ∈ S, ∑ j ∈ S, v i * v j * M i j =
      v i ^ 2 * M i i + ∑ j ∈ S.erase i, v i * v j * M i j := by
    intro i hi
    rw [← Finset.add_sum_erase S _ hi]
    ring
  have hlow : ∀ i ∈ S, ∀ j ∈ S.erase i,
      -((v i ^ 2 + v j ^ 2) / 2 * m i j) ≤ v i * v j * M i j := by
    intro i hi j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    have hb := hoff i hi j hjS (Ne.symm hji)
    have hm : 0 ≤ m i j := (abs_nonneg _).trans hb
    have h1 : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    have h2 : |v i * v j * M i j| ≤ (v i ^ 2 + v j ^ 2) / 2 * m i j := by
      rw [abs_mul]
      exact mul_le_mul h1 hb (abs_nonneg _) (by positivity)
    exact (abs_le.mp h2).1
  have hsum_off : ∑ i ∈ S, ∑ j ∈ S.erase i, (v i ^ 2 + v j ^ 2) / 2 * m i j =
      ∑ i ∈ S, v i ^ 2 * ∑ j ∈ S.erase i, m i j := by
    have e1 : ∀ i, ∑ j ∈ S.erase i, (v i ^ 2 + v j ^ 2) / 2 * m i j =
        ∑ j ∈ S, (if j = i then 0 else (v i ^ 2 + v j ^ 2) / 2 * m i j) := by
      intro i
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      congr 1
      ext j
      simp [Finset.mem_erase, and_comm]
    have e2 : ∀ i, v i ^ 2 * ∑ j ∈ S.erase i, m i j =
        ∑ j ∈ S, (if j = i then 0 else v i ^ 2 * m i j) := by
      intro i
      rw [Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, zero_add]
      congr 1
      ext j
      simp [Finset.mem_erase, and_comm]
    simp only [e1, e2]
    have e3 : ∑ i ∈ S, ∑ j ∈ S, (if j = i then (0 : ℝ) else (v i ^ 2 + v j ^ 2) / 2 * m i j) =
        (∑ i ∈ S, ∑ j ∈ S, (if j = i then (0 : ℝ) else v i ^ 2 * m i j)) / 2 +
        (∑ i ∈ S, ∑ j ∈ S, (if j = i then (0 : ℝ) else v j ^ 2 * m i j)) / 2 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have e4 : ∑ i ∈ S, ∑ j ∈ S, (if j = i then (0 : ℝ) else v j ^ 2 * m i j) =
        ∑ i ∈ S, ∑ j ∈ S, (if j = i then (0 : ℝ) else v i ^ 2 * m i j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    rw [e3, e4]
    ring
  calc (d - B) * ∑ i ∈ S, v i ^ 2
      = (∑ i ∈ S, v i ^ 2 * d) - ∑ i ∈ S, v i ^ 2 * B := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ (∑ i ∈ S, v i ^ 2 * M i i) - ∑ i ∈ S, v i ^ 2 * ∑ j ∈ S.erase i, m i j := by
        gcongr with i hi i hi
        · exact hdiag i hi
        · exact hrow i hi
    _ = (∑ i ∈ S, v i ^ 2 * M i i) -
        ∑ i ∈ S, ∑ j ∈ S.erase i, (v i ^ 2 + v j ^ 2) / 2 * m i j := by rw [hsum_off]
    _ ≤ ∑ i ∈ S, (v i ^ 2 * M i i + ∑ j ∈ S.erase i, v i * v j * M i j) := by
        rw [Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        gcongr with i hi
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun j hj => hlow i hi j hj
    _ = ∑ i ∈ S, ∑ j ∈ S, v i * v j * M i j :=
        Finset.sum_congr rfl fun i hi => (hsplit i hi).symm

/-- The constant `Z = Σ_{m ∈ ℤ} m⁻²` (the term `m = 0` is `0`). -/
def PathGram_Z : ℝ := ∑' m : ℤ, 1 / (m : ℝ) ^ 2

private theorem PathGram_Z_summable : Summable fun m : ℤ => 1 / (m : ℝ) ^ 2 :=
  Real.summable_one_div_int_pow.mpr (by norm_num)

/-- The separation sum over a residue class: `Σ_{j ∈ S, j ≠ i} (j − i)⁻² ≤ Z/s²`. -/
private theorem PathGram_sep_sum {k : ℕ} (S : Finset (Fin k)) (s r : ℕ) (hs : 0 < s)
    (hS : ∀ j ∈ S, (j : ℕ) % s = r) (i : Fin k) (hi : i ∈ S) :
    ∑ j ∈ S.erase i, 1 / (((j : ℕ) : ℝ) - (i : ℕ)) ^ 2 ≤ PathGram_Z / (s : ℝ) ^ 2 := by
  set g : Fin k → ℤ := fun j => (((j : ℕ) / s : ℕ) : ℤ) - (((i : ℕ) / s : ℕ) : ℤ) with hg
  have hdiff : ∀ j ∈ S, ((j : ℕ) : ℝ) - (i : ℕ) = s * (g j : ℝ) := by
    intro j hj
    have h1 := Nat.div_add_mod (j : ℕ) s
    have h2 := Nat.div_add_mod (i : ℕ) s
    rw [hS j hj] at h1
    rw [hS i hi] at h2
    simp only [hg, Int.cast_sub, Int.cast_natCast]
    have e1 : ((j : ℕ) : ℝ) = s * (((j : ℕ) / s : ℕ) : ℝ) + r := by exact_mod_cast h1.symm
    have e2 : ((i : ℕ) : ℝ) = s * (((i : ℕ) / s : ℕ) : ℝ) + r := by exact_mod_cast h2.symm
    rw [e1, e2]
    ring
  have hinj : Set.InjOn g ↑(S.erase i) := by
    intro j₁ h₁ j₂ h₂ he
    have a1 := hdiff j₁ (Finset.mem_of_mem_erase h₁)
    have a2 := hdiff j₂ (Finset.mem_of_mem_erase h₂)
    have : ((j₁ : ℕ) : ℝ) = (j₂ : ℕ) := by
      have : (g j₁ : ℝ) = g j₂ := by exact_mod_cast he
      linarith [congrArg (fun t => (s : ℝ) * t) this]
    exact Fin.ext (by exact_mod_cast this)
  calc ∑ j ∈ S.erase i, 1 / (((j : ℕ) : ℝ) - (i : ℕ)) ^ 2
      = ∑ j ∈ S.erase i, 1 / (s : ℝ) ^ 2 * (1 / (g j : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hdiff j (Finset.mem_of_mem_erase hj), mul_pow]
        field_simp
    _ = 1 / (s : ℝ) ^ 2 * ∑ m ∈ (S.erase i).image g, 1 / (m : ℝ) ^ 2 := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ 1 / (s : ℝ) ^ 2 * PathGram_Z := by
        gcongr
        exact PathGram_Z_summable.sum_le_tsum _ fun m _ => by positivity
    _ = PathGram_Z / (s : ℝ) ^ 2 := by ring


/-! ### Selection of well-separated sites on a short-step path -/

private theorem PathGram_step_facts {y : ℕ → ℤ × ℤ} {n : ℕ}
    (h : y (n + 1) - y n ∈ ({(1, 0), (2, 0), (1, 1), (1, -1)} : Set (ℤ × ℤ))) :
    1 ≤ (y (n + 1)).1 - (y n).1 ∧ (y (n + 1)).2 - (y n).2 ≤ 1 ∧
      1 ≤ 4 * ((y (n + 1)).1 - (y n).1) + 3 * ((y (n + 1)).2 - (y n).2) ∧
      0 ≤ ((y (n + 1)).1 - (y n).1) + ((y (n + 1)).2 - (y n).2) ∧
      0 ≤ ((y (n + 1)).1 - (y n).1) - ((y (n + 1)).2 - (y n).2) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff, Prod.fst_sub,
    Prod.snd_sub] at h
  omega

private theorem PathGram_accum {k : ℕ} {y : ℕ → ℤ × ℤ}
    (hstep : ∀ n, n + 1 < k →
      y (n + 1) - y n ∈ ({(1, 0), (2, 0), (1, 1), (1, -1)} : Set (ℤ × ℤ)))
    {i j : ℕ} (hij : i ≤ j) (hj : j < k) :
    ((j : ℤ) - i) ≤ (y j).1 - (y i).1 ∧ 0 ≤ ((y j).1 - (y i).1) + ((y j).2 - (y i).2) ∧
      0 ≤ ((y j).1 - (y i).1) - ((y j).2 - (y i).2) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have := PathGram_step_facts (hstep n hj)
    have := ih (by omega)
    push_cast
    omega

/-- The records of `f = b − 5a` along a short-step path whose second coordinate does not
decrease from the first to the last site make up at least a quarter of the sites. -/
private theorem PathGram_records {k : ℕ} {y : ℕ → ℤ × ℤ}
    (hstep : ∀ n, n + 1 < k →
      y (n + 1) - y n ∈ ({(1, 0), (2, 0), (1, 1), (1, -1)} : Set (ℤ × ℤ)))
    (hdom : ∀ _ : 0 < k, (y 0).2 ≤ (y (k - 1)).2) :
    k ≤ 4 * ((Finset.range k).filter fun n =>
      ∀ l ≤ n, -4 * (y n).1 - 6 * (y n).2 ≤ -4 * (y l).1 - 6 * (y l).2).card := by
  classical
  set f : ℕ → ℤ := fun n => -4 * (y n).1 - 6 * (y n).2 with hf
  set rec : ℕ → Prop := fun n => ∀ l ≤ n, f n ≤ f l with hrec
  set cnt : ℕ → ℕ := fun n => ((Finset.range (n + 1)).filter fun l => ¬ rec l).card with hcnt
  have inv : ∀ n, n < k → ∀ l ≤ n,
      4 * (cnt n : ℤ) + (f n - f l) ≤ 3 * ((n : ℤ) - (y n).2 + (y 0).2) := by
    intro n
    induction n with
    | zero =>
      intro _ l hl
      have hl0 : l = 0 := by omega
      subst hl0
      have : cnt 0 = 0 := by
        simp only [hcnt, zero_add, Finset.range_one, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff, Finset.mem_singleton]
        intro x hx
        subst hx
        simp only [hrec, not_not]
        intro l hl
        have : l = 0 := by omega
        subst this
        exact le_rfl
      simp [this]
    | succ n ih =>
      intro hn l hl
      have hs := PathGram_step_facts (hstep n hn)
      have ih' := ih (by omega)
      have hfs : f (n + 1) = f n - 4 * ((y (n + 1)).1 - (y n).1) -
          6 * ((y (n + 1)).2 - (y n).2) := by simp only [hf]; ring
      have hc : cnt (n + 1) = cnt n + if rec (n + 1) then 0 else 1 := by
        simp only [hcnt]
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases h1 : rec (n + 1)
        · rw [ite_eq_right (not_not.mpr h1), ite_eq_left h1, add_zero]
        · rw [ite_eq_left h1, ite_eq_right h1, Finset.card_insert_of_notMem (by simp)]
      by_cases hr : rec (n + 1)
      · rw [hc, ite_eq_left hr]
        have h0 := ih' n le_rfl
        have h1 : f (n + 1) - f l ≤ 0 := by have := hr l hl; omega
        push_cast
        omega
      · rw [hc, ite_eq_right hr]
        obtain ⟨l₀, hl₀, hlt⟩ : ∃ l₀ ≤ n + 1, f l₀ < f (n + 1) := by
          by_contra hne
          push Not at hne
          exact hr hne
        have hl₀' : l₀ ≤ n := by
          rcases Nat.lt_or_ge l₀ (n + 1) with h | h
          · omega
          · have : l₀ = n + 1 := by omega
            subst this
            exact absurd hlt (lt_irrefl _)
        have hgen : ∀ l' ≤ n, 4 * ((cnt n : ℤ) + 1) + (f (n + 1) - f l') ≤
            3 * (((n : ℤ) + 1) - (y (n + 1)).2 + (y 0).2) := by
          intro l' hl'
          have := ih' l' hl'
          rw [hfs]
          linarith [hs.2.2.1]
        push_cast
        rcases Nat.lt_or_ge l (n + 1) with h | h
        · exact hgen l (by omega)
        · have hl1 : l = n + 1 := by omega
          subst hl1
          have := hgen l₀ hl₀'
          linarith
  rcases Nat.eq_zero_or_pos k with hk | hk
  · simp [hk]
  · have h1 := inv (k - 1) (by omega) (k - 1) le_rfl
    have h2 := hdom hk
    have h3 := Finset.card_filter_add_card_filter_not (s := Finset.range k) rec
    have hk1 : k - 1 + 1 = k := by omega
    have h4 : cnt (k - 1) = ((Finset.range k).filter fun l => ¬ rec l).card := by
      simp only [hcnt, hk1]
    rw [Finset.card_range] at h3
    have h5 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [h5] at h1
    have : 4 * ((cnt (k - 1)) : ℤ) ≤ 3 * ((k : ℤ) - 1) := by linarith
    have h6 : (k : ℤ) ≤ 4 * (((Finset.range k).filter rec).card : ℤ) := by
      rw [h4] at this
      have h3' : (((Finset.range k).filter rec).card : ℤ) +
          (((Finset.range k).filter fun l => ¬ rec l).card : ℤ) = k := by exact_mod_cast h3
      linarith
    exact_mod_cast h6

/-- Selection: a set of at least `k/(4s)` sites of a short-step path, all in one residue class
modulo `s`, any two of which are separated along the antidiagonal direction. -/
private theorem PathGram_select {k s : ℕ} (hs : 0 < s) {y : ℕ → ℤ × ℤ}
    (hstep : ∀ n, n + 1 < k →
      y (n + 1) - y n ∈ ({(1, 0), (2, 0), (1, 1), (1, -1)} : Set (ℤ × ℤ)))
    (hdom : ∀ _ : 0 < k, (y 0).2 ≤ (y (k - 1)).2) :
    ∃ T : Finset (Fin k), ∃ r : ℕ, (k : ℝ) ≤ 4 * s * T.card ∧
      (∀ j ∈ T, (j : ℕ) % s = r) ∧
      ∀ i ∈ T, ∀ j ∈ T, i < j →
        ((j : ℕ) : ℤ) - (i : ℕ) ≤ 3 * (((y j).1 - (y i).1) + ((y j).2 - (y i).2)) ∧
        0 ≤ ((y j).1 - (y i).1) - ((y j).2 - (y i).2) ∧
        ((y j).1 - (y i).1) - ((y j).2 - (y i).2) ≤
          5 * (((y j).1 - (y i).1) + ((y j).2 - (y i).2)) := by
  classical
  set rec : ℕ → Prop := fun n =>
    ∀ l ≤ n, -4 * (y n).1 - 6 * (y n).2 ≤ -4 * (y l).1 - 6 * (y l).2 with hrec
  have hR := PathGram_records hstep hdom
  set R : Finset (Fin k) := Finset.univ.filter fun i => rec i with hRdef
  have hRc : R.card = ((Finset.range k).filter rec).card := by
    rw [hRdef, Finset.card_filter, Finset.card_filter]
    exact Fin.sum_univ_eq_sum_range (fun n => if rec n then 1 else 0) k
  have hmaps : ∀ i ∈ R, (i : ℕ) % s ∈ Finset.range s :=
    fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ hs)
  have hb : (Finset.range s).card • ((R.card : ℝ) / s) ≤ (R.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul]
    have : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    rw [mul_div_cancel₀ _ this.ne']
  obtain ⟨r, -, hr⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps
    ⟨0, Finset.mem_range.mpr hs⟩ hb
  refine ⟨R.filter fun i => (i : ℕ) % s = r, r, ?_, ?_, ?_⟩
  · have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hkR : (k : ℝ) ≤ 4 * R.card := by rw [hRc]; exact_mod_cast hR
    rw [div_le_iff₀ hs'] at hr
    nlinarith
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro i hi j hj hij
    have hi' : rec i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hj' : rec j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hij' : (i : ℕ) ≤ j := le_of_lt hij
    have hacc := PathGram_accum hstep hij' j.isLt
    have hf := hj' i hij'
    omega


/-! ### Assembly -/

private theorem PathGram_step_upper {y : ℕ → ℤ × ℤ} {n : ℕ}
    (h : y (n + 1) - y n ∈ ({(1, 0), (2, 0), (1, 1), (1, -1)} : Set (ℤ × ℤ))) :
    (y (n + 1)).1 - (y n).1 ≤ 2 ∧ -1 ≤ (y (n + 1)).2 - (y n).2 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff, Prod.fst_sub,
    Prod.snd_sub] at h
  omega

private theorem PathGram_accum_le {k : ℕ} {y : ℕ → ℤ × ℤ}
    (hstep : ∀ n, n + 1 < k →
      y (n + 1) - y n ∈ ({(1, 0), (2, 0), (1, 1), (1, -1)} : Set (ℤ × ℤ)))
    {i j : ℕ} (hij : i ≤ j) (hj : j < k) :
    (y j).1 - (y i).1 ≤ 2 * ((j : ℤ) - i) ∧ -((j : ℤ) - i) ≤ (y j).2 - (y i).2 ∧
      (y j).2 - (y i).2 ≤ (j : ℤ) - i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have := PathGram_step_upper (hstep n hj)
    have := PathGram_step_facts (hstep n hj)
    have := ih (by omega)
    push_cast
    omega

/-- The displacement between two sites of a lifted path has `|d₁| + |d₂| ≤ 3k`. -/
private theorem PathGram_disp_le {k : ℕ} {y : ℕ → ℤ × ℤ}
    (hstep : ∀ n, n + 1 < k →
      y (n + 1) - y n ∈ ({(1, 0), (2, 0), (1, 1), (1, -1)} : Set (ℤ × ℤ)))
    (i j : Fin k) :
    |(((y i - y j).1 : ℤ) : ℝ)| + |(((y i - y j).2 : ℤ) : ℝ)| ≤ 3 * k := by
  have key : ∀ a b : Fin k, (a : ℕ) ≤ b →
      -(2 * (k : ℤ)) ≤ (y a - y b).1 ∧ (y a - y b).1 ≤ 2 * k ∧
        -(k : ℤ) ≤ (y a - y b).2 ∧ (y a - y b).2 ≤ k := by
    intro a b hab
    have h1 := PathGram_accum hstep hab b.isLt
    have h2 := PathGram_accum_le hstep hab b.isLt
    have hb := b.isLt
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega
  have key' : -(2 * (k : ℤ)) ≤ (y i - y j).1 ∧ (y i - y j).1 ≤ 2 * k ∧
      -(k : ℤ) ≤ (y i - y j).2 ∧ (y i - y j).2 ≤ k := by
    rcases le_total (i : ℕ) j with h | h
    · have := key i j h
      exact this
    · have := key j i h
      simp only [Prod.fst_sub, Prod.snd_sub] at this ⊢
      omega
  obtain ⟨a1, a2, a3, a4⟩ := key'
  have b1 : |(((y i - y j).1 : ℤ) : ℝ)| ≤ 2 * k := by
    rw [abs_le]
    constructor
    · exact_mod_cast a1
    · exact_mod_cast a2
  have b2 : |(((y i - y j).2 : ℤ) : ℝ)| ≤ k := by
    rw [abs_le]
    constructor
    · exact_mod_cast a3
    · exact_mod_cast a4
  linarith

private theorem PathGram_torusAvg_norm (f : ℝ × ℝ → ℂ) :
    ‖torusAvg f‖ = (4 * π ^ 2)⁻¹ *
      ‖∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, f (p₁, p₂)‖ := by
  rw [torusAvg, norm_mul, norm_inv, norm_pow]
  congr 2
  rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
  ring

private theorem PathGram_diag_re (κ : ℝ) (z : ℂ) :
    (torusAvg fun q => (PathGram_cut κ q : ℂ) * (PathGram_w z q : ℂ) * PathGram_E 0 q).re =
      (4 * π ^ 2)⁻¹ * ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π,
        PathGram_cut κ (p₁, p₂) * PathGram_w z (p₁, p₂) := by
  have hE : ∀ q, PathGram_E 0 q = 1 := fun q => by simp [PathGram_E]
  simp only [torusAvg, hE, mul_one]
  simp only [← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
  rw [show ((2 * π : ℂ) ^ 2)⁻¹ = (((4 * π ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.ofReal_re]

/-- An off-diagonal torus entry at a displacement in the cone `|d₁ − d₂| ≤ 5|d₁ + d₂|` with
`|d₁ + d₂| ≥ t/3` is at most `9C/t²`. -/
private theorem PathGram_entry {κ C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ z : ℂ, 0 < z.im → ∀ d : ℤ × ℤ, (d.1 + d.2 : ℤ) ≠ 0 →
      |((d.1 - d.2 : ℤ) : ℝ)| ≤ 5 * |((d.1 + d.2 : ℤ) : ℝ)| →
      ‖∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π,
        (PathGram_cut κ (p₁, p₂) : ℂ) * (PathGram_w z (p₁, p₂) : ℂ) * PathGram_E d (p₁, p₂)‖ ≤
        C / ((d.1 + d.2 : ℤ) : ℝ) ^ 2)
    {z : ℂ} (hz : 0 < z.im) (d : ℤ × ℤ) {t : ℝ} (ht : 0 < t)
    (h1 : t ≤ 3 * |((d.1 + d.2 : ℤ) : ℝ)|)
    (h2 : |((d.1 - d.2 : ℤ) : ℝ)| ≤ 5 * |((d.1 + d.2 : ℤ) : ℝ)|) :
    ‖torusAvg fun q => (PathGram_cut κ q : ℂ) * (PathGram_w z q : ℂ) * PathGram_E d q‖ ≤
      (4 * π ^ 2)⁻¹ * (9 * C / t ^ 2) := by
  have ha : 0 < |((d.1 + d.2 : ℤ) : ℝ)| := by linarith
  have hne : (d.1 + d.2 : ℤ) ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, abs_zero] at ha
    exact lt_irrefl _ ha
  rw [PathGram_torusAvg_norm]
  gcongr
  refine (hC z hz d hne h2).trans ?_
  rw [← sq_abs, div_le_div_iff₀ (by positivity) (by positivity)]
  have : t ^ 2 ≤ 9 * |((d.1 + d.2 : ℤ) : ℝ)| ^ 2 := by nlinarith
  nlinarith



private theorem PathGram_pair {y : ℕ → ℤ × ℤ} {i j : ℕ}
    (h1 : (j : ℤ) - i ≤ 3 * (((y j).1 - (y i).1) + ((y j).2 - (y i).2)))
    (h2 : 0 ≤ ((y j).1 - (y i).1) - ((y j).2 - (y i).2))
    (h3 : ((y j).1 - (y i).1) - ((y j).2 - (y i).2) ≤
      5 * (((y j).1 - (y i).1) + ((y j).2 - (y i).2)))
    (d : ℤ × ℤ) (hd : d = y i - y j ∨ d = y j - y i) :
    (j : ℝ) - i ≤ 3 * |((d.1 + d.2 : ℤ) : ℝ)| ∧
      |((d.1 - d.2 : ℤ) : ℝ)| ≤ 5 * |((d.1 + d.2 : ℤ) : ℝ)| := by
  have r1 : (j : ℝ) - i ≤ 3 * (((y j).1 - (y i).1 : ℝ) + ((y j).2 - (y i).2 : ℝ)) := by
    exact_mod_cast h1
  have r2 : (0 : ℝ) ≤ ((y j).1 - (y i).1 : ℝ) - ((y j).2 - (y i).2 : ℝ) := by exact_mod_cast h2
  have r3 : ((y j).1 - (y i).1 : ℝ) - ((y j).2 - (y i).2 : ℝ) ≤
      5 * (((y j).1 - (y i).1 : ℝ) + ((y j).2 - (y i).2 : ℝ)) := by exact_mod_cast h3
  rcases hd with rfl | rfl
  · simp only [Prod.fst_sub, Prod.snd_sub]
    push_cast
    set S : ℝ := ((y i).1 : ℝ) - (y j).1 + (((y i).2 : ℝ) - (y j).2) with hS
    have a1 := neg_le_abs S
    have a2 := abs_nonneg S
    refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · simp only [Prod.fst_sub, Prod.snd_sub]
    push_cast
    set S : ℝ := ((y j).1 : ℝ) - (y i).1 + (((y j).2 : ℝ) - (y i).2) with hS
    have a1 := le_abs_self S
    have a2 := abs_nonneg S
    refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem PathGram_err_le {Lc CK 𝔪 η D L kk : ℝ} (hLc0 : 0 ≤ Lc) (hCK : 1 ≤ CK)
    (h𝔪1 : 1 ≤ 𝔪) (hη : 0 < η) (hA : 1 / η ≤ CK * 𝔪) (hk0 : 0 ≤ kk) (hk : kk ≤ 𝔪)
    (hD0 : 0 < D) (h𝔪3 : 8 * π * CK ^ 2 * (Lc + 7) / D ≤ 𝔪) (hL : 𝔪 ^ 7 ≤ L) :
    (kk + 1) * (2 * π / L * (Lc / η + 4 / η ^ 2 + 3 * kk / η)) ≤ D / 2 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hA0 : 0 < 1 / η := by positivity
  have hQ : Lc / η + 4 / η ^ 2 + 3 * kk / η ≤ CK ^ 2 * 𝔪 ^ 2 * (Lc + 7) := by
    have e : Lc / η + 4 / η ^ 2 + 3 * kk / η =
        Lc * (1 / η) + 4 * (1 / η) ^ 2 + 3 * kk * (1 / η) := by ring
    rw [e]
    have hCK2 : CK ≤ CK ^ 2 := by nlinarith
    have h𝔪2' : 𝔪 ≤ 𝔪 ^ 2 := by nlinarith
    have hc : CK * 𝔪 ≤ CK ^ 2 * 𝔪 ^ 2 := mul_le_mul hCK2 h𝔪2' h𝔪0.le (by positivity)
    have h1 : Lc * (1 / η) ≤ Lc * (CK ^ 2 * 𝔪 ^ 2) :=
      mul_le_mul_of_nonneg_left (hA.trans hc) hLc0
    have h2 : (1 / η) ^ 2 ≤ (CK * 𝔪) ^ 2 := pow_le_pow_left₀ hA0.le hA 2
    have h3 : 3 * kk * (1 / η) ≤ 3 * 𝔪 * (CK * 𝔪) :=
      mul_le_mul (by linarith) hA hA0.le (by positivity)
    have h5 : 3 * 𝔪 * (CK * 𝔪) ≤ 3 * (CK ^ 2 * 𝔪 ^ 2) := by
      have : 𝔪 * (CK * 𝔪) = CK * 𝔪 ^ 2 := by ring
      have h6 : CK * 𝔪 ^ 2 ≤ CK ^ 2 * 𝔪 ^ 2 :=
        mul_le_mul_of_nonneg_right hCK2 (by positivity)
      linarith
    have h7 : (CK * 𝔪) ^ 2 = CK ^ 2 * 𝔪 ^ 2 := by ring
    rw [h7] at h2
    linarith
  have hk1 : kk + 1 ≤ 2 * 𝔪 := by linarith
  have hm7 : 𝔪 ^ 3 * (8 * π * CK ^ 2 * (Lc + 7)) ≤ L * D := by
    have h1 : 8 * π * CK ^ 2 * (Lc + 7) ≤ 𝔪 * D := by
      rwa [div_le_iff₀ hD0] at h𝔪3
    have h3 : 1 ≤ 𝔪 ^ 3 := one_le_pow₀ h𝔪1
    calc 𝔪 ^ 3 * (8 * π * CK ^ 2 * (Lc + 7)) ≤ 𝔪 ^ 3 * (𝔪 * D) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 𝔪 ^ 4 * D := by ring
      _ ≤ 𝔪 ^ 7 * D := by
          refine mul_le_mul_of_nonneg_right ?_ hD0.le
          exact pow_le_pow_right₀ h𝔪1 (by norm_num)
      _ ≤ L * D := mul_le_mul_of_nonneg_right hL hD0.le
  have hQ0 : 0 ≤ Lc / η + 4 / η ^ 2 + 3 * kk / η := by positivity
  calc (kk + 1) * (2 * π / L * (Lc / η + 4 / η ^ 2 + 3 * kk / η))
      ≤ (2 * 𝔪) * (2 * π / L * (CK ^ 2 * 𝔪 ^ 2 * (Lc + 7))) := by
        apply mul_le_mul hk1 _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = (𝔪 ^ 3 * (8 * π * CK ^ 2 * (Lc + 7))) / (2 * L) := by
        field_simp
        ring
    _ ≤ (L * D) / (2 * L) := by gcongr
    _ = D / 2 := by field_simp

private theorem PathGram_s0 {C' Z D : ℝ} (hD0 : 0 < D) {s : ℝ}
    (hs1 : 1 ≤ s) (hs : 36 * C' * Z / D ≤ s) : 9 * C' * Z / s ^ 2 ≤ D / 4 := by
  rw [div_le_iff₀ hD0] at hs
  rw [div_le_iff₀ (by positivity)]
  have h1 : s ≤ s ^ 2 := by nlinarith
  have h2 : 9 * C' * Z ≤ D / 4 * s := by linarith
  calc 9 * C' * Z ≤ D / 4 * s := h2
    _ ≤ D / 4 * s ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The free Gram argument of Proposition 18 [tp:path] for `k ≤ 𝔪` (§22): the imaginary part of
the free kernel on a short-step path has a real subspace of dimension at least `c₁k` on which it
is at least `d_κ/4`, for `|α| ≤ 4 − κ/3`, `1/(C_K𝔪) ≤ η ≤ 𝔪^{−1/2}` and even `L ≥ 𝔪⁷`. -/
theorem path_gram (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) : ∃ c₁ dκ : ℝ, 0 < c₁ ∧ 0 < dκ ∧
    ∀ CK : ℝ, 1 ≤ CK → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) →
    ∀ z : ℂ, |z.re| ≤ 4 - κ / 3 → 1 / (CK * 𝔪) ≤ z.im → z.im ≤ 𝔪 ^ (-(1 / 2 : ℝ)) →
    ∀ (k : ℕ) (p : Fin k → Site L), IsShortPath p → (k : ℝ) ≤ 𝔪 →
      PathSubspace (freeKernel L z) p (c₁ * k) (dκ / 4) := by
  classical
  obtain ⟨C, hC0, hC⟩ := PathGram_decay hκ
  obtain ⟨d₀, hd₀, hlow⟩ := PathGram_lower hκ
  obtain ⟨Lc, hLc0, hquad⟩ := PathGram_quad κ
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (4 * π ^ 2)⁻¹ * d₀ := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = (4 * π ^ 2)⁻¹ * C := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  have hC'0 : 0 ≤ C' := by rw [hC']; positivity
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, s₀ = ⌈36 * C' * PathGram_Z / D⌉₊ + 1 := ⟨_, rfl⟩
  have hs₀0 : 0 < s₀ := by rw [hs₀]; exact Nat.succ_pos _
  have hs₀D : 9 * C' * PathGram_Z / (s₀ : ℝ) ^ 2 ≤ D / 4 := by
    refine PathGram_s0 hD0 (by exact_mod_cast hs₀0) ?_
    rw [hs₀]
    push_cast
    linarith [Nat.le_ceil (36 * C' * PathGram_Z / D)]
  refine ⟨1 / (4 * s₀), D, by positivity, hD0, ?_⟩
  intro CK hCK
  refine ⟨max (max 1 ((4800 / κ ^ 2) ^ 2)) (8 * π * CK ^ 2 * (Lc + 7) / D), ?_⟩
  intro 𝔪 h𝔪 L _ _ hL z hre hzlo hzhi k p hp hk𝔪
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h𝔪)
  have h𝔪2 : (4800 / κ ^ 2) ^ 2 ≤ 𝔪 :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h𝔪)
  have h𝔪3 : 8 * π * CK ^ 2 * (Lc + 7) / D ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hη : 0 < z.im := lt_of_lt_of_le (by positivity) hzlo
  have hηs : z.im ≤ κ ^ 2 / 4800 := by
    refine hzhi.trans ?_
    have hκ2 : 0 < κ ^ 2 := by have := hκ.1; positivity
    have hs : 4800 / κ ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le h𝔪2
    rw [Real.rpow_neg h𝔪0.le]
    calc (𝔪 ^ (1 / 2 : ℝ))⁻¹ ≤ (4800 / κ ^ 2)⁻¹ := inv_anti₀ (by positivity) hs
      _ = κ ^ 2 / 4800 := by rw [inv_div]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    exact ⟨⊥, by simp, fun v _ => by simp⟩
  obtain ⟨σ, τ, hσ, hτ, y, hstep, hdom, hx⟩ := PathGram_lift hk0 p hp
  obtain ⟨T, r, hTcard, hTres, hTsep⟩ := PathGram_select hs₀0 hstep hdom
  -- the quadrature error
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 2 * π / L * (Lc / z.im + 4 / z.im ^ 2 + 3 * k / z.im) :=
    ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hεk : ((k : ℝ) + 1) * ε ≤ D / 2 := by
    have hA : 1 / z.im ≤ CK * 𝔪 := by
      rw [div_le_iff₀ hη]
      rw [div_le_iff₀ (by positivity)] at hzlo
      linarith
    rw [hε]
    exact PathGram_err_le hLc0 hCK h𝔪1 hη hA (Nat.cast_nonneg k) hk𝔪 hD0 h𝔪3 hL
  obtain ⟨F, hF⟩ : ∃ F : ℤ × ℤ → ℂ, F = fun d =>
      gridAvg L fun q => (PathGram_cut κ q : ℂ) * (PathGram_w z q : ℂ) * PathGram_E d q :=
    ⟨_, rfl⟩
  obtain ⟨Ft, hFt⟩ : ∃ Ft : ℤ × ℤ → ℂ, Ft = fun d =>
      torusAvg fun q => (PathGram_cut κ q : ℂ) * (PathGram_w z q : ℂ) * PathGram_E d q :=
    ⟨_, rfl⟩
  have hq : ∀ i j : Fin k, ‖F (y i - y j) - Ft (y i - y j)‖ ≤ ε := by
    intro i j
    rw [hF, hFt]
    refine (hquad L z hη (y i - y j)).trans ?_
    rw [hε]
    gcongr
    exact PathGram_disp_le hstep i j
  -- the matrix of the minorant and its majorant
  obtain ⟨M, hM⟩ : ∃ M : Fin k → Fin k → ℝ, M = fun (i j : Fin k) => (F (y i - y j)).re := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Fin k → Fin k → ℝ,
      m = fun (i j : Fin k) => 9 * C' / (((j : ℕ) : ℝ) - (i : ℕ)) ^ 2 + ε := ⟨_, rfl⟩
  have hdiag : ∀ i ∈ T, D - ε ≤ M i i := by
    intro i _
    have h1 := hq i i
    have h2 : D ≤ (Ft (y i - y i)).re := by
      rw [hFt, sub_self]
      change D ≤ (torusAvg fun q => (PathGram_cut κ q : ℂ) * (PathGram_w z q : ℂ) *
        PathGram_E 0 q).re
      rw [PathGram_diag_re, hD]
      exact mul_le_mul_of_nonneg_left (hlow z hre hη hηs) (by positivity)
    have h3 := Complex.abs_re_le_norm (F (y i - y i) - Ft (y i - y i))
    rw [Complex.sub_re] at h3
    have := (abs_le.mp (h3.trans h1)).1
    rw [hM]
    linarith
  have hoff : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → |M i j| ≤ m i j := by
    intro i hi j hj hij
    have h1 := hq i j
    have hFt' : ‖Ft (y i - y j)‖ ≤
        (4 * π ^ 2)⁻¹ * (9 * C / (((j : ℕ) : ℝ) - (i : ℕ)) ^ 2) := by
      rw [hFt]
      rcases lt_or_gt_of_ne hij with h | h
      · obtain ⟨s1, s2, s3⟩ := hTsep i hi j hj h
        have ht : (0 : ℝ) < ((j : ℕ) : ℝ) - (i : ℕ) := by
          have : (i : ℕ) < j := h
          rw [sub_pos]
          exact_mod_cast this
        obtain ⟨c1, c2⟩ := PathGram_pair s1 s2 s3 (y i - y j) (Or.inl rfl)
        exact PathGram_entry hC0 hC hη (y i - y j) ht c1 c2
      · obtain ⟨s1, s2, s3⟩ := hTsep j hj i hi h
        have ht : (0 : ℝ) < ((i : ℕ) : ℝ) - (j : ℕ) := by
          have : (j : ℕ) < i := h
          rw [sub_pos]
          exact_mod_cast this
        have e : (((j : ℕ) : ℝ) - (i : ℕ)) ^ 2 = (((i : ℕ) : ℝ) - (j : ℕ)) ^ 2 := by ring
        rw [e]
        obtain ⟨c1, c2⟩ := PathGram_pair s1 s2 s3 (y i - y j) (Or.inr rfl)
        exact PathGram_entry hC0 hC hη (y i - y j) ht c1 c2
    have h2 : ‖F (y i - y j)‖ ≤ ‖Ft (y i - y j)‖ + ε := by
      have := norm_le_norm_add_norm_sub' (F (y i - y j)) (Ft (y i - y j))
      linarith
    have e : (4 * π ^ 2)⁻¹ * (9 * C / (((j : ℕ) : ℝ) - (i : ℕ)) ^ 2) =
        9 * C' / (((j : ℕ) : ℝ) - (i : ℕ)) ^ 2 := by rw [hC']; ring
    rw [hM, hm]
    exact (Complex.abs_re_le_norm _).trans (by linarith)
  have hsym : ∀ i j, m i j = m j i := by
    intro i j
    rw [hm]
    ring
  have hrow : ∀ i ∈ T, ∑ j ∈ T.erase i, m i j ≤ D / 4 + k * ε := by
    intro i hi
    rw [hm]
    simp only
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ j ∈ T.erase i, 9 * C' / (((j : ℕ) : ℝ) - (i : ℕ)) ^ 2 ≤
        9 * C' * PathGram_Z / (s₀ : ℝ) ^ 2 := by
      have := PathGram_sep_sum T s₀ r hs₀0 hTres i hi
      calc ∑ j ∈ T.erase i, 9 * C' / (((j : ℕ) : ℝ) - (i : ℕ)) ^ 2
          = 9 * C' * ∑ j ∈ T.erase i, 1 / (((j : ℕ) : ℝ) - (i : ℕ)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
        _ ≤ 9 * C' * (PathGram_Z / (s₀ : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have h2 : ((T.erase i).card : ℝ) ≤ k := by
      have : (T.erase i).card ≤ k :=
        (Finset.card_le_card (Finset.erase_subset i T)).trans
          ((Finset.card_le_univ T).trans (by simp))
      exact_mod_cast this
    have h3 : ((T.erase i).card : ℝ) * ε ≤ k * ε := mul_le_mul_of_nonneg_right h2 hε0
    linarith
  -- the subspace of vectors supported on `T`
  let ext : (T → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun g i => if h : i ∈ T then g ⟨i, h⟩ else 0
      map_add' := by
        intro g g'
        funext i
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := by
        intro c g
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  have hext_inj : Function.Injective ext := by
    intro g g' h
    funext t
    have := congrFun h t
    simpa [ext, t.property] using this
  refine ⟨LinearMap.range ext, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hext_inj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe]
    have : (0 : ℝ) < 4 * s₀ := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ this]
    linarith
  · rintro v ⟨g, hg⟩
    have hsupp : ∀ i, i ∉ T → v i = 0 := by
      intro i hi
      rw [← hg]
      simp [ext, hi]
    have hdd := PathGram_dd T M m (D - ε) (D / 4 + k * ε) hdiag hoff hsym hrow v
    have hform := PathGram_form_ge κ hη p (fun i => y i) hσ hτ hx v
    have hsum1 : ∑ i ∈ T, v i ^ 2 = ∑ i, v i ^ 2 :=
      Finset.sum_subset (Finset.subset_univ T) fun i _ hi => by rw [hsupp i hi]; ring
    have hsum2 : ∑ i ∈ T, ∑ j ∈ T, v i * v j * M i j =
        ∑ i, ∑ j, v i * v j * (F (y i - y j)).re := by
      rw [hM]
      refine (Finset.sum_subset (Finset.subset_univ T) fun i _ hi =>
        Finset.sum_eq_zero fun j _ => by rw [hsupp i hi]; ring).trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_subset (Finset.subset_univ T) fun j _ hj => by rw [hsupp j hj]; ring
    have hS0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hcoef : D / 4 ≤ D - ε - (D / 4 + k * ε) := by linarith
    rw [hF] at hsum2
    calc D / 4 * ∑ i, v i ^ 2 ≤ (D - ε - (D / 4 + k * ε)) * ∑ i, v i ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef hS0
      _ ≤ ∑ i, ∑ j, v i * (freeKernel L z (p i) (p j)).im * v j := by
          rw [← hsum1]
          refine hdd.trans ?_
          rw [hsum2]
          exact hform


end Anderson2D.PathWarm
