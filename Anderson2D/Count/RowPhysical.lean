module

public import Anderson2D.Statement.Plane
public import Anderson2D.Statement.Fractional
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Count.LargeState
public import Anderson2D.Count.Fraction
public import Anderson2D.Count.SmallState
public import Anderson2D.Native.Interval1
public import Anderson2D.PathWarm.Defs
public import Anderson2D.Sharp.SpectralObs

/-!
# The periodic row at the physical variance

(48.5) [win:physical] from the spectral row of Proposition 19 [prop:sharp], §48.2 [win:row].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
open Anderson2D.Native Anderson2D.Sharp Anderson2D.Flow Anderson2D.Spatial Anderson2D.Boundary

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-! ### The native matrix and the moments at the center row -/

/-- The native matrix is `Y(H - u)` with the physical potential `ω'/√M`. -/
private theorem rowPhysical_ctNative {L : ℕ} [NeZero L] (Y u M : ℝ) (ω' : Site L → ℝ) :
    ctNative Y u (fun x => ω' x / Real.sqrt M) =
      (Y : ℂ) • (hamiltonian M ω' - (u : ℂ) • (1 : Matrix (Site L) (Site L) ℂ)) := by
  unfold ctNative
  congr 2
  ext x z
  by_cases h : x = z
  · subst h
    simp [Sampling.torusHam, hamiltonian, hopping, apply_ite Complex.re,
      apply_ite Complex.ofReal]
  · simp [Sampling.torusHam, hamiltonian, hopping, apply_ite Complex.re,
      apply_ite Complex.ofReal, h]

/-- The summand of `J_k` at the row `a`: `c_b ρ^{2k} D_ab² = (β𝔪/y_a²) ρ^{2k} |G_ab|⁴`. -/
private theorem rowPhysical_term {L : ℕ} [NeZero L] (d : RespData L) (hm : 0 < d.m)
    (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (a b : Site L) (k : ℕ) :
    d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2 =
      d.β * d.m / d.y a ^ 2 * (d.rho a b ^ (2 * k) * ‖d.G a b‖ ^ 4) := by
  have hya := hy a
  have hyb := hy b
  have hC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hya.le, Real.sq_sqrt hyb.le]
    ring
  simp only [RespData.D, RespData.mass, RespData.h, hC]
  field_simp

/-- The row `a` of `J_k`: `(β𝔪/y_a²) ∑_b ρ^{2k}|G_ab|⁴ ≤ J_k`. -/
private theorem rowPhysical_le_J {L : ℕ} [NeZero L] (d : RespData L) (hm : 0 < d.m)
    (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (a : Site L) (k : ℕ) :
    d.β * d.m / d.y a ^ 2 * ∑ b, d.rho a b ^ (2 * k) * ‖d.G a b‖ ^ 4 ≤ d.J k := by
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun b _ => rowPhysical_term d hm hβ hy a b k]
  exact le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2)
    (Set.finite_range _).bddAbove a

/-- The center row of (48.5) [win:physical] from `J_0` and `J_60`, with `β = Y²ζ`, `ℓ² = 𝔪/β` and
`ρ^{40} ≤ 1 + ρ^{120}`. -/
private theorem rowPhysical_row {L : ℕ} [NeZero L] (d : RespData L) {Y ζ ℓ K₀ : ℝ}
    (hm : 0 < d.m) (hY : 0 < Y) (hζ : 0 < ζ) (hβ : d.β = Y ^ 2 * ζ) (hℓ : 0 < ℓ)
    (hℓ2 : d.h = (ℓ ^ 2)⁻¹) (hy : ∀ a, 0 < d.y a) (h0 : d.J 0 ≤ K₀) (h60 : d.J 60 ≤ K₀) :
    ∑ a, ((torusDist (0 : Site L) a : ℝ) / ℓ) ^ 40 * (Y * ‖d.G 0 a‖) ^ 4 ≤
      2 * K₀ * (Y * d.y 0) ^ 2 / (d.m * ζ) := by
  have hβ0 : 0 < d.β := by rw [hβ]; positivity
  have hy0 := hy 0
  have hρ : ∀ b, (torusDist (0 : Site L) b : ℝ) / ℓ = d.rho 0 b := fun b => by
    rw [RespData.rho, hℓ2, Real.sqrt_inv, Real.sqrt_sq hℓ.le, div_eq_mul_inv]
  have hpow : ∀ x : ℝ, 0 ≤ x → x ^ 40 ≤ 1 + x ^ 120 := fun x hx => by
    rcases le_total x 1 with h | h
    · have := pow_le_one₀ (n := 40) hx h
      have := pow_nonneg hx 120
      linarith
    · have := pow_le_pow_right₀ h (by norm_num : 40 ≤ 120)
      linarith
  have hr0 := (rowPhysical_le_J d hm hβ0 hy 0 0).trans h0
  have hr60 := (rowPhysical_le_J d hm hβ0 hy 0 60).trans h60
  have hsum : ∑ a, ((torusDist (0 : Site L) a : ℝ) / ℓ) ^ 40 * (Y * ‖d.G 0 a‖) ^ 4 ≤
      Y ^ 4 * ((∑ b, d.rho 0 b ^ (2 * 0) * ‖d.G 0 b‖ ^ 4) +
        (∑ b, d.rho 0 b ^ (2 * 60) * ‖d.G 0 b‖ ^ 4)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h1 := hpow (d.rho 0 b) (by rw [← hρ]; positivity)
    have h2 : 0 ≤ Y ^ 4 * ‖d.G 0 b‖ ^ 4 := by positivity
    rw [hρ]
    calc d.rho 0 b ^ 40 * (Y * ‖d.G 0 b‖) ^ 4 = d.rho 0 b ^ 40 * (Y ^ 4 * ‖d.G 0 b‖ ^ 4) := by ring
      _ ≤ (1 + d.rho 0 b ^ 120) * (Y ^ 4 * ‖d.G 0 b‖ ^ 4) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by ring
  refine hsum.trans ?_
  have h3 := add_le_add hr0 hr60
  rw [← mul_add, hβ, ← two_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
  rw [le_div_iff₀ (by positivity)]
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg Y)
  refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_)) <;> ring

/-- Multiplication by `Y`: the estimates at the observation time give the center row of (48.5)
[win:physical] with `F = YG`, `f = Yν`, `K = 𝔪/Y` and `ℓ = Ke^{S/2}`. -/
theorem rowPhysical_rowGood {L : ℕ} [NeZero L] {b E M u Y K₀ : ℝ} (hM : 0 < M) (hY : 0 < Y)
    (hK₀ : 0 < K₀) (hL : L = hostSide (.spectral b E) M) {ω' : Site L → ℝ}
    (h : spectralObs_good L M u Y (Y / trialMassOf (.spectral b E) M)
      (obsTime (.spectral b E) M Y) K₀ ω') :
    restriction_rowGood L M u (((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ))
      (ellAt (trialMassOf (.spectral b E) M / Y) (obsTime (.spectral b E) M Y))
      (trialMassOf (.spectral b E) M / Y) (2 * K₀) ω' := by
  obtain ⟨hdom, hJ0, hJ60, hfield⟩ := h
  have hL1 : 1 ≤ hostSide (.spectral b E) M := (hostSide_props (.spectral b E) hM).1
  have hL0 : (0 : ℝ) < L := by rw [hL]; exact_mod_cast hL1
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = ((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζ]; positivity
  have hex : excessVar (.spectral b E) M = ζ := by
    rw [hζ, hL]
    simp only [excessVar, hostVol]
    push_cast
    rfl
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = trialMassOf (.spectral b E) M := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm, trialMassOf, hex]
    positivity
  have hS : Real.exp (obsTime (.spectral b E) M Y) = 1 / (m * Y * ζ) := by
    rw [obsTime, ← hm, hex, Real.exp_log (by positivity)]
  rw [← hm] at hdom hJ0 hJ60 hfield
  rw [← hm, ← hζ]
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = obsTime (.spectral b E) M Y := ⟨_, rfl⟩
  rw [← hSdef] at hdom hJ0 hJ60 hfield hS
  rw [← hSdef]
  have hγ : 0 < Y / m := by positivity
  have hβ : Grid.remVar (Y / m) S = Y ^ 2 * ζ := by
    rw [Grid.remVar, Real.exp_neg, hS]
    field_simp
  obtain ⟨d, hd⟩ : ∃ d : RespData L,
      d = stateData' (ctNative Y u fun x => ω' x / Real.sqrt M) 0 (Y / m) (0, S) := ⟨_, rfl⟩
  have hdm : d.m = m / Y := by rw [hd]; exact one_div_div Y m
  have hdβ : d.β = Y ^ 2 * ζ := by rw [hd]; exact hβ
  -- the root of the native equation
  have hroot : IsPositiveRoot (respHam' (ctNative Y u fun x => ω' x / Real.sqrt M) 0) 0
      (Grid.remVar (Y / m) S) d.ν := by
    rw [hd]
    change IsPositiveRoot _ _ _ (rootField' _ _ _ _)
    unfold rootField'
    rw [dite_eq_left_of_eq_true (eq_true hdom)]
    obtain ⟨q, hq⟩ := hdom.choose_spec
    exact hq.1
  have hG : d.G = (fieldPencil (respHam' (ctNative Y u fun x => ω' x / Real.sqrt M) 0) 0
      (Grid.remVar (Y / m) S) d.ν)⁻¹ := by rw [hd]; rfl
  obtain ⟨hdet, hdiag, -⟩ := hroot
  rw [← hG] at hdiag
  rw [← hd] at hJ0 hJ60 hfield
  -- the unscaled equation
  have hpen : fieldPencil (respHam' (ctNative Y u fun x => ω' x / Real.sqrt M) 0) 0
      (Grid.remVar (Y / m) S) d.ν =
      (Y : ℂ) • (hamiltonian M ω' - (u : ℂ) • (1 : Matrix (Site L) (Site L) ℂ) -
        (ζ : ℂ) • Matrix.diagonal fun x => (Y : ℂ) * d.ν x) := by
    rw [hβ, fieldPencil, respHam', rowPhysical_ctNative]
    ext x z
    by_cases hxz : x = z
    · subst hxz
      simp
      ring
    · simp [hxz]
  have him : ∀ a, ((Y : ℂ) * d.ν a).im = Y * d.y a := fun a => by
    simp [RespData.y]
  have hnorm : ∀ z : ℂ, ‖(Y : ℂ) * z‖ = Y * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
  refine ⟨fun x => (Y : ℂ) * d.ν x, (Y : ℂ) • d.G, ?_, fun a => ?_, fun a => ?_, fun a => ?_, ?_⟩
  · rw [Matrix.mul_smul, ← Matrix.smul_mul, ← hpen, hG]
    exact Matrix.mul_nonsing_inv _ hdet
  · change (Y : ℂ) * d.ν a = (Y : ℂ) * d.G a a
    rw [hdiag a]
  · rw [him]
    exact mul_pos hY (hfield a).1
  · obtain ⟨hya, hfa⟩ := hfield a
    rw [him, hnorm]
    refine le_trans ?_ hfa
    rw [mul_add, mul_inv, one_div]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.2 hya.le))
  · have hℓ : 0 < ellAt (m / Y) S := by unfold ellAt; positivity
    have hℓ2 : d.h = (ellAt (m / Y) S ^ 2)⁻¹ := by
      have hexp : Real.exp (S / 2) ^ 2 = Real.exp S := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [RespData.h, hdm, hdβ, ellAt, mul_pow, hexp, hS]
      field_simp
    have hrow := rowPhysical_row d (by rw [hdm]; positivity) hY hζ0 hdβ hℓ hℓ2
      (fun a => (hfield a).1) hJ0 hJ60
    rw [hdm] at hrow
    simpa only [Matrix.smul_apply, smul_eq_mul, hnorm, him] using hrow

/-- (48.5) [win:physical] from the spectral row of Proposition 19 [prop:sharp]. -/
theorem rowTarget_of_spectral
    (hS : ∀ κ a : ℝ, 0 < κ → κ < 4 → 0 < a → SharpSpectralHyp κ a) : RowTarget := by
  classical
  intro κ a hκ hκ4 ha
  obtain ⟨cκ, Cκ, K₀, b₀, hc, hcC, hK₀, hb₀, hobs⟩ :=
    spectralObs_of_sharp hκ hκ4 ha (hS κ a hκ hκ4 ha)
  obtain ⟨b₂, hb₂, hrow⟩ := spectralEntry_rows (ηin := 1) (cvol := 1) (C := 0) (εi := 0)
    (Cs := 0) hκ ha ⟨hc, hcC⟩ one_pos one_pos le_rfl le_rfl le_rfl
  refine ⟨min b₀ b₂, 2 * K₀, 5, lt_min hb₀ hb₂, by linarith, by norm_num, fun b hb hbb => ?_⟩
  obtain ⟨M₁, hM₁, h1⟩ := hobs b hb (hbb.trans (min_le_left _ _))
  obtain ⟨M₂, -, h2⟩ := hrow b hb (hbb.trans (min_le_right _ _))
  refine ⟨max M₁ M₂, hM₁.trans_le (le_max_left _ _), fun M hM E hE => ?_⟩
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans hM
  have hM2 : M₂ ≤ M := (le_max_right _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hL1 : 1 ≤ hostSide (.spectral b E) M := (hostSide_props (.spectral b E) hM0).1
  have hne : NeZero (hostSide (.spectral b E) M) := ⟨by omega⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = hostSide (.spectral b E) M := ⟨_, rfl⟩
  rw [← hL] at hL1 hne
  have hEW : E ∈ energyWindow M a E := by
    have : 0 ≤ a / scale M E := div_nonneg ha.le
      (div_nonneg hM0.le (add_nonneg zero_le_one (le_max_right _ _)))
    constructor <;> linarith
  have hV1 : (1 : ℝ) ≤ ((L : ℝ) ^ 2) ^ (3 / 8 + 1 / 100 : ℝ) :=
    Real.one_le_rpow (one_le_pow₀ (by exact_mod_cast hL1)) (by norm_num)
  have key : ∀ u : ℝ, ∃ p : ℝ × ℝ, 1 ≤ p.2 ∧
      (0 < p.1 ∧ p.1 ≤ ((L : ℝ) ^ 2) ^ (3 / 8 + 1 / 100 : ℝ)) ∧
      (u ∈ energyWindow M a E → noiseLaw L {ω' | ¬ restriction_rowGood L M u
        (((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ)) p.1 p.2 (2 * K₀) ω'} ≤
          ENNReal.ofReal (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ))) := by
    intro u
    by_cases hu : u ∈ energyWindow M a E
    · obtain ⟨Y, hY1, hY2, hY3, hP⟩ := h1 M hM1 E hE u hu
      have hY : 0 < Y := hc.trans_le hY1
      obtain ⟨hγ, hγ1, -, -, hℓ, -⟩ := (h2 M hM2 E hE u hu).2.2.2.2 Y hY1 hY2 hY3 L hL _ _ rfl rfl
      rw [one_div_div] at hℓ
      have hm : 0 < trialMassOf (.spectral b E) M / Y := by
        have := one_div_pos.2 hγ
        rwa [one_div_div] at this
      refine ⟨(ellAt (trialMassOf (.spectral b E) M / Y) (obsTime (.spectral b E) M Y),
        trialMassOf (.spectral b E) M / Y), ?_, ⟨mul_pos hm (Real.exp_pos _), hℓ⟩, fun _ => ?_⟩
      · have := (one_le_div hγ).2 hγ1
        rwa [one_div_div] at this
      · refine (measure_mono ?_).trans (hP L hL)
        rw [Set.ofPred_subset_ofPred]
        exact fun ω' h' hg => h' (rowPhysical_rowGood hM0 hY hK₀ hL hg)
    · exact ⟨(1, 1), le_rfl, ⟨one_pos, hV1⟩, fun h => absurd h hu⟩
  choose p hp using key
  refine ⟨L, hne, fun u => (p u).1, fun u => (p u).2, ?_, ?_, fun u => (hp u).1,
    fun u => (hp u).2.1, fun u hu => (hp u).2.2 hu⟩
  · rw [hL]; exact (h2 M hM2 E hE E hEW).2.2.1
  · rw [hL]; exact (h2 M hM2 E hE E hEW).2.2.2.1

end Anderson2D
