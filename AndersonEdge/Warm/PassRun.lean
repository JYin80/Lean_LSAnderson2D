module

public import AndersonEdge.Warm.PassStep
public import AndersonEdge.Warm.CleanRow
public import AndersonEdge.Warm.FreePassive
public import AndersonEdge.Warm.CleanCompare

/-!
# The passive diagonals on `[0, s₀]` (§18.1)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### One grid step -/

section Step

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- One grid step of an entry of a matrix function of the state that is `C³` on the step ball with
derivatives at most `K`: drift, first-order term and second-order chaos term, up to
`3VK(‖ΔZ‖³ + Δs^{3/2})`, `V = l²`. -/
private theorem passRun_taylor (g : GridNodes n) {γ r K : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hr1 : r ≤ 1) (hK : 0 ≤ K) {ω : GridSpace (Site l) n Ωs} {k : ℕ} (hk : k < n)
    {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ} {a b : Site l}
    (hF : ContDiffOn ℝ 3 (fun q => F q a b)
      {q | ‖q.1 - gridX g γ k ω‖ + |q.2 - gridTime g k| < r})
    (hFb : ∀ q ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - gridX g γ k ω‖ + |q.2 - gridTime g k| < r},
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun q => F q a b) q‖ ≤ K)
    (hball : ‖gridX g γ (k + 1) ω - gridX g γ k ω‖ + (gridTime g (k + 1) - gridTime g k) < r) :
    ‖F (gridX g γ (k + 1) ω, gridTime g (k + 1)) a b - F (gridX g γ k ω, gridTime g k) a b -
        ((gridTime g (k + 1) - gridTime g k : ℝ) : ℂ) *
          genM γ F (gridX g γ k ω, gridTime g k) a b -
        (∑ y, ((gridX g γ (k + 1) ω - gridX g γ k ω) y : ℂ) *
          comparisonStep_lin F (gridX g γ k ω, gridTime g k) y a b) -
        ((g.stepVarN γ k / 2 : ℝ) : ℂ) * ((fun y => (drawAt ω k y : ℂ)) ⬝ᵥ
          (comparisonStep_quad F (gridX g γ k ω, gridTime g k) a b *ᵥ
            fun y => (drawAt ω k y : ℂ)) -
          (comparisonStep_quad F (gridX g γ k ω, gridTime g k) a b).trace)‖ ≤
      3 * (l : ℝ) ^ 2 * K * (‖gridX g γ (k + 1) ω - gridX g γ k ω‖ ^ 3 +
        (gridTime g (k + 1) - gridTime g k) ^ (3 / 2 : ℝ)) := by
  set p : (Site l → ℝ) × ℝ := (gridX g γ k ω, gridTime g k) with hp
  set q : (Site l → ℝ) × ℝ := (gridX g γ (k + 1) ω, gridTime g (k + 1)) with hq
  set ΔZ := gridX g γ (k + 1) ω - gridX g γ k ω with hΔZ
  set Δs := gridTime g (k + 1) - gridTime g k with hΔs
  set w : Site l → ℂ := fun y => (drawAt ω k y : ℂ) with hw
  set H := comparisonStep_quad F p a b with hH
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} with hW
  obtain ⟨hWo, hWc⟩ := tsEvent_W p r
  obtain ⟨hv0, hvle, hvsub⟩ := tsEvent_stepVar g hγ0 k
  have hs0 : 0 ≤ p.2 := tsEvent_time_nonneg g k
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := tsEvent_V1
  have hΔs0 : 0 ≤ Δs := sub_nonneg.mpr (tsEvent_time_mono g (Nat.le_succ k))
  have hr0 : 0 < r := lt_of_le_of_lt (add_nonneg (norm_nonneg _) hΔs0) hball
  have hpW : p ∈ W := by
    simp only [hW, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    exact hr0
  have hqW : q ∈ W := by
    simp only [hW, Set.mem_ofPred_eq]
    have e : |q.2 - p.2| = Δs := abs_of_nonneg hΔs0
    rw [e]
    exact hball
  have hΔs1 : q.2 - p.2 ≤ 1 := by
    have := norm_nonneg ΔZ
    change Δs ≤ 1
    linarith
  have hv : |g.stepVarN γ k - remVar γ p.2 * (q.2 - p.2)| ≤ remVar γ p.2 * (q.2 - p.2) ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hvsub
  have ht := branch_step_taylor (X := fun q => F q a b) (W := W) (p := p) (q := q) (γ := γ)
    (K := K) (v := g.stepVarN γ k) hWo hWc hF hpW hqW
    (fun r hr => ⟨hFb r hr 2 (by simp), hFb r hr 3 (by simp)⟩) hγ0 hΔs0 hΔs1 hv
  have e3 : genM γ F p a b = gen γ (fun q => F q a b) p := rfl
  have e4 : fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (q.1 - p.1) =
      ∑ y, (ΔZ y : ℂ) * comparisonStep_lin F p y a b := by
    change fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 ΔZ = _
    conv_lhs => rw [← Finset.univ_sum_single ΔZ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y (ΔZ y) = ΔZ y • (Pi.single y 1 : Site l → ℝ) by
      ext x; simp [Pi.single_apply], map_smul, Complex.real_smul]
    rfl
  have hZ : ΔZ = fun y => Real.sqrt (g.stepVarN γ k) * drawAt ω k y := gridX_succ_sub g γ k hk ω
  have e5 : iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => q.1 - p.1) =
      (g.stepVarN γ k : ℂ) * (w ⬝ᵥ (H *ᵥ w)) := by
    change iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => ΔZ) = _
    rw [iteratedFDeriv_two_apply, tsEvent_bilin, hZ]
    simp only [dotProduct, mulVec, Finset.mul_sum, H, comparisonStep_quad, of_apply,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, w]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    have hs : ((Real.sqrt (g.stepVarN γ k) : ℝ) : ℂ) * (Real.sqrt (g.stepVarN γ k) : ℝ) =
        (g.stepVarN γ k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
    push_cast
    linear_combination (↑(drawAt ω k y) * ↑(drawAt ω k y') *
      (fderiv ℝ (fderiv ℝ fun Z => F (Z, p.2) a b) p.1 (Pi.single y 1)) (Pi.single y' 1)) * hs
  have e6 : H.trace = ∑ y, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1
      (fun _ => Pi.single y 1) := by
    simp only [Matrix.trace, Matrix.diag, H, comparisonStep_quad, of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [e3, ← e4, e6]
  rw [e5] at ht
  have hcard := tsEvent_card (l := l)
  have hβ1 : remVar γ p.2 ≤ 1 := by
    simp only [remVar]
    have h2 : Real.exp (-p.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-p.2)]
  have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ0 (Real.exp_pos _).le
  have hR : 0 ≤ ‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ) := by positivity
  have hKK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * K ≤ 3 * (l : ℝ) ^ 2 * K := by
    rw [hcard]
    refine mul_le_mul_of_nonneg_right ?_ hK
    nlinarith
  have eΔ : ((q.2 - p.2 : ℝ) : ℂ) = (Δs : ℂ) := rfl
  rw [eΔ] at ht
  calc _ = ‖F q a b - F p a b - (Δs : ℂ) * gen γ (fun q => F q a b) p -
        fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (q.1 - p.1) -
        (1 / 2 : ℂ) * ((g.stepVarN γ k : ℂ) * (w ⬝ᵥ (H *ᵥ w)) -
          (g.stepVarN γ k : ℂ) * ∑ y, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1
            (fun _ => Pi.single y 1))‖ := by
        congr 1
        push_cast
        ring
    _ ≤ _ := ht
    _ ≤ _ := mul_le_mul_of_nonneg_right hKK hR

/-- A real part of the noise terms of one grid step, in the form of the second-order Taylor
expansion, is a real Gaussian sum plus a real chaos. -/
private theorem passRun_incr_part {v : ℝ} (w : Site l → ℝ) (lin : Site l → ℂ)
    (H : Matrix (Site l) (Site l) ℂ) :
    ((∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) * lin y) +
        ((v / 2 : ℝ) : ℂ) * ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) - H.trace)).re =
      Real.sqrt v * (∑ y, (lin y).re * w y) +
        v * (w ⬝ᵥ ((of fun y y' => ((1 / 2 : ℂ) * H y y').re) *ᵥ w) -
          Matrix.trace (of fun y y' => ((1 / 2 : ℂ) * H y y').re)) := by
  set L : ℂ →ₗ[ℝ] ℝ := Complex.reLm with hL
  have hLre : ∀ z : ℂ, L z = z.re := fun z => rfl
  simp only [← hLre]
  have e : (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) * lin y) +
      ((v / 2 : ℝ) : ℂ) * ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) - H.trace) =
      Real.sqrt v • (∑ y, w y • lin y) +
        v • ((∑ y, ∑ y', (w y * w y') • ((1 / 2 : ℂ) * H y y')) -
          (∑ y, (1 / 2 : ℂ) * H y y)) := by
    have e1 : Real.sqrt v • (∑ y, w y • lin y) =
        ∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) * lin y := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [smul_smul, Complex.real_smul]
    have e2 : ∑ y, ∑ y', (w y * w y') • ((1 / 2 : ℂ) * H y y') =
        (1 / 2 : ℂ) * ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ))) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, Complex.real_smul]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      push_cast
      ring
    have e3 : ∑ y, (1 / 2 : ℂ) * H y y = (1 / 2 : ℂ) * H.trace := by
      rw [← Finset.mul_sum]
      rfl
    rw [e1, e2, e3, Complex.real_smul]
    push_cast
    ring
  have f1 : L (∑ y, w y • lin y) = ∑ y, L (lin y) * w y := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have f2 : L (∑ y, ∑ y', (w y * w y') • ((1 / 2 : ℂ) * H y y')) =
      w ⬝ᵥ ((of fun y y' => L ((1 / 2 : ℂ) * H y y')) *ᵥ w) := by
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  have f3 : L (∑ y, (1 / 2 : ℂ) * H y y) =
      Matrix.trace (of fun y y' => L ((1 / 2 : ℂ) * H y y')) := by
    rw [map_sum]
    rfl
  rw [e, map_add, map_smul, map_smul, map_sub, f1, f2, f3, smul_eq_mul, smul_eq_mul]

/-- One grid step of the real part of a diagonal entry: with the generator at most `D`, the
increment is at most `Δs D`, the Gaussian sum, the chaos, and the Taylor remainder. -/
private theorem passRun_step (g : GridNodes n) {γ r K D : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hr1 : r ≤ 1) (hK : 0 ≤ K) {ω : GridSpace (Site l) n Ωs} {k : ℕ} (hk : k < n)
    {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ} {x : Site l}
    (hF : ContDiffOn ℝ 3 (fun q => F q x x)
      {q | ‖q.1 - gridX g γ k ω‖ + |q.2 - gridTime g k| < r})
    (hFb : ∀ q ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - gridX g γ k ω‖ + |q.2 - gridTime g k| < r},
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun q => F q x x) q‖ ≤ K)
    (hball : ‖gridX g γ (k + 1) ω - gridX g γ k ω‖ + (gridTime g (k + 1) - gridTime g k) < r)
    (hgen : (genM γ F (gridX g γ k ω, gridTime g k) x x).re ≤ D) :
    (F (gridX g γ (k + 1) ω, gridTime g (k + 1)) x x).re -
        (F (gridX g γ k ω, gridTime g k) x x).re ≤
      (gridTime g (k + 1) - gridTime g k) * D +
      (Real.sqrt (g.stepVarN γ k) *
          (∑ y, (comparisonStep_lin F (gridX g γ k ω, gridTime g k) y x x).re * drawAt ω k y) +
        g.stepVarN γ k * (drawAt ω k ⬝ᵥ ((of fun y y' => ((1 / 2 : ℂ) *
            comparisonStep_quad F (gridX g γ k ω, gridTime g k) x x y y').re) *ᵥ drawAt ω k) -
          Matrix.trace (of fun y y' => ((1 / 2 : ℂ) *
            comparisonStep_quad F (gridX g γ k ω, gridTime g k) x x y y').re))) +
      3 * (l : ℝ) ^ 2 * K * (‖fun y => Real.sqrt (g.stepVarN γ k) * drawAt ω k y‖ ^ 3 +
        (gridTime g (k + 1) - gridTime g k) ^ (3 / 2 : ℝ)) := by
  have ht := passRun_taylor g (F := F) (a := x) (b := x) hγ0 hγ1 hr1 hK hk hF hFb hball
  have hZ : gridX g γ (k + 1) ω - gridX g γ k ω =
      fun y => Real.sqrt (g.stepVarN γ k) * drawAt ω k y := gridX_succ_sub g γ k hk ω
  rw [hZ] at ht
  have hi := passRun_incr_part (v := g.stepVarN γ k) (drawAt ω k)
    (fun y => comparisonStep_lin F (gridX g γ k ω, gridTime g k) y x x)
    (comparisonStep_quad F (gridX g γ k ω, gridTime g k) x x)
  have hR := (Complex.re_le_norm _).trans ht
  rw [sub_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, hi] at hR
  have hΔ0 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
    sub_nonneg.mpr (tsEvent_time_mono g (Nat.le_succ k))
  have := mul_le_mul_of_nonneg_left hgen hΔ0
  linarith

end Step

/-! ### The steps of the field -/

section Sizes

variable {l : ℕ} [NeZero l]

/-- While the chaoses `∑v_j(g_{j,y}² − 1)` stay below `r²/16`, every step of the field is at most
`r/2`, and the sum of the third powers of the steps and of `Δs^{3/2}` is at most
`r(V + ∑Δs)`. -/
private theorem passRun_sizes {n : ℕ} (v Δ : ℕ → ℝ) (w : ℕ → Site l → ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hv : ∀ j < n, 0 ≤ v j ∧ v j ≤ Δ j)
    (hΔ : ∀ j < n, Δ j ≤ r ^ 2 / 8) (hvsum : ∑ j ∈ Finset.range n, v j ≤ 1)
    (hS : ∀ y, ∀ k ≤ n, |∑ j ∈ Finset.range k, v j * (w j y ^ 2 - 1)| < r ^ 2 / 16) :
    (∀ j < n, ‖fun y => Real.sqrt (v j) * w j y‖ ≤ r / 2) ∧
      ∑ j ∈ Finset.range n, (‖fun y => Real.sqrt (v j) * w j y‖ ^ 3 + Δ j ^ (3 / 2 : ℝ)) ≤
        r * ((Fintype.card (Site l) : ℝ) + ∑ j ∈ Finset.range n, Δ j) := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hsq : ∀ j < n, ∀ y, (Real.sqrt (v j) * w j y) ^ 2 = v j * w j y ^ 2 := fun j hj y => by
    rw [mul_pow, Real.sq_sqrt (hv j hj).1]
  have hstep : ∀ j < n, ∀ y, v j * w j y ^ 2 ≤ r ^ 2 / 4 := fun j hj y => by
    have h1 := abs_lt.1 (hS y (j + 1) hj)
    have h2 := abs_lt.1 (hS y j hj.le)
    rw [Finset.sum_range_succ] at h1
    have h3 := (hv j hj).2
    have h4 := hΔ j hj
    nlinarith [h1.2, h2.1]
  have hsmall : ∀ j < n, ‖fun y => Real.sqrt (v j) * w j y‖ ≤ r / 2 := fun j hj => by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun y => ?_
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    rw [hsq j hj]
    calc v j * w j y ^ 2 ≤ r ^ 2 / 4 := hstep j hj y
      _ = (r / 2) ^ 2 := by ring
  refine ⟨hsmall, ?_⟩
  have htot : ∀ y, ∑ j ∈ Finset.range n, v j * w j y ^ 2 ≤ 2 := fun y => by
    have h1 := abs_lt.1 (hS y n le_rfl)
    have e : ∑ j ∈ Finset.range n, v j * w j y ^ 2 =
        (∑ j ∈ Finset.range n, v j * (w j y ^ 2 - 1)) + ∑ j ∈ Finset.range n, v j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    linarith [h1.2]
  have h3 : ∀ j < n, ‖fun y => Real.sqrt (v j) * w j y‖ ^ 3 ≤
      r / 2 * ∑ y, v j * w j y ^ 2 := fun j hj => by
    set a : ℝ := ‖fun y => Real.sqrt (v j) * w j y‖ with ha
    have ha0 : 0 ≤ a := norm_nonneg _
    have ha2 : a ^ 2 ≤ ∑ y, v j * w j y ^ 2 := by
      have h5 : a ≤ Real.sqrt (∑ y, v j * w j y ^ 2) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun y => ?_
        rw [Real.norm_eq_abs]
        refine Real.abs_le_sqrt ?_
        rw [hsq j hj]
        exact Finset.single_le_sum (f := fun y => v j * w j y ^ 2)
          (fun y _ => mul_nonneg (hv j hj).1 (sq_nonneg _)) (Finset.mem_univ y)
      have h6 : 0 ≤ ∑ y, v j * w j y ^ 2 :=
        Finset.sum_nonneg fun y _ => mul_nonneg (hv j hj).1 (sq_nonneg _)
      have h7 := pow_le_pow_left₀ ha0 h5 2
      rwa [Real.sq_sqrt h6] at h7
    calc a ^ 3 = a * a ^ 2 := by ring
      _ ≤ r / 2 * ∑ y, v j * w j y ^ 2 :=
          mul_le_mul (hsmall j hj) ha2 (sq_nonneg _) (by linarith)
  have h4 : ∀ j < n, Δ j ^ (3 / 2 : ℝ) ≤ r * Δ j := fun j hj => by
    have hΔ0 : 0 ≤ Δ j := (hv j hj).1.trans (hv j hj).2
    have e : Δ j ^ (3 / 2 : ℝ) = Δ j * Real.sqrt (Δ j) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add_of_nonneg hΔ0 zero_le_one (by norm_num), Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [e, mul_comm r]
    refine mul_le_mul_of_nonneg_left ?_ hΔ0
    have h5 : Δ j ≤ r ^ 2 := (hΔ j hj).trans (by nlinarith)
    exact (Real.sqrt_le_sqrt h5).trans_eq (Real.sqrt_sq hr.le)
  calc ∑ j ∈ Finset.range n, (‖fun y => Real.sqrt (v j) * w j y‖ ^ 3 + Δ j ^ (3 / 2 : ℝ))
      ≤ ∑ j ∈ Finset.range n, (r / 2 * (∑ y, v j * w j y ^ 2) + r * Δ j) :=
        Finset.sum_le_sum fun j hj => add_le_add (h3 j (Finset.mem_range.1 hj))
          (h4 j (Finset.mem_range.1 hj))
    _ = r / 2 * (∑ y, ∑ j ∈ Finset.range n, v j * w j y ^ 2) +
          r * ∑ j ∈ Finset.range n, Δ j := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ r / 2 * (∑ _y : Site l, (2 : ℝ)) + r * ∑ j ∈ Finset.range n, Δ j := by
        have := Finset.sum_le_sum (s := Finset.univ) fun y _ => htot y
        have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ r / 2)
        linarith
    _ = r * ((Fintype.card (Site l) : ℝ) + ∑ j ∈ Finset.range n, Δ j) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Sizes

/-! ### Measurability of the coefficients at a node -/

/-- The pencil of a measurable potential and root is measurable. -/
private theorem passRun_pencil {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} [NeZero L] (E β : ℝ)
    {Z : Ω → Site L → ℝ} {ν : Ω → Site L → ℂ} (hZ : Measurable Z) (hν : Measurable ν) :
    Measurable fun ω => fieldPencil (respHam (Z ω)) E β (ν ω) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [fieldPencil, respHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    diagonal_apply, smul_eq_mul]
  refine ((measurable_const.add ?_).sub measurable_const).sub (measurable_const.mul ?_)
  · by_cases h : a = b
    · simp only [h, ite_true]
      exact Complex.measurable_ofReal.comp ((measurable_pi_apply b).comp hZ)
    · simp only [h, ite_false]
      exact measurable_const
  · by_cases h : a = b
    · simp only [h, ite_true]
      exact (measurable_pi_apply b).comp hν
    · simp only [h, ite_false]
      exact measurable_const

/-- The observable of the data of a measurable potential, continued from a measurable root, is
measurable (§18.1). -/
private theorem passRun_fn_meas {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} [NeZero L]
    (E u γ Y ρ s v : ℝ) {Z : Ω → Site L → ℝ} {ν : Ω → Site L → ℂ} (hZ : Measurable Z)
    (hν : Measurable ν) (a b : Site L) :
    Measurable fun ω =>
      comparisonNode_fn E u γ Y ρ (passDiagCaps_obs v) (ν ω) (Z ω, s) a b := by
  have hroot : Measurable fun ω => (contStep E γ ρ (Z ω, s) (ν ω)).getD 0 := by
    have h : Measurable fun ω => (((Z ω, s), ν ω) : ((Site L → ℝ) × ℝ) × (Site L → ℂ)) :=
      (hZ.prodMk measurable_const).prodMk hν
    have h' := (contStep_measurable (l := L) E γ ρ).2.comp h
    simp only [Function.comp_def] at h'
    exact h'
  have hdat : TsEvent_DatOK (fun ω => clData E u γ Y (Z ω, s)
      ((contStep E γ ρ (Z ω, s) (ν ω)).getD 0)) (u / Y) (Y ^ 2 * remVar γ s) := by
    have hP := passRun_pencil E (remVar γ s) hZ hroot
    refine ⟨fun ω => by simp only [clData], fun ω => by simp only [clData], ?_, ?_⟩
    · refine Measurable.of_eval_matrix _ fun a b => ?_
      simp only [clData, Matrix.smul_apply, smul_eq_mul]
      exact measurable_const.mul (tsEvent_inv_meas hP).eval_matrix
    · simp only [clData]
      exact measurable_pi_iff.mpr fun x => ((measurable_pi_apply x).comp hroot).div_const _
  have hG : ∀ w : ℝ, Measurable fun ω => wideG (clData E u γ Y (Z ω, s)
      ((contStep E γ ρ (Z ω, s) (ν ω)).getD 0)) w := by
    intro w
    unfold wideG
    refine tsEvent_inv_meas (Measurable.of_eval_matrix _ fun a b => ?_)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (tsEvent_inv_meas hdat.G).eval_matrix.sub (measurable_const.mul
      (tsEvent_diag_meas (measurable_pi_iff.mpr fun x =>
        Complex.measurable_ofReal.comp (tsEvent_y hdat x))).eval_matrix)
  have him : ∀ w : ℝ, ∀ x : Site L, Measurable fun ω => (wideG (clData E u γ Y (Z ω, s)
      ((contStep E γ ρ (Z ω, s) (ν ω)).getD 0)) w x x).im := fun w x =>
    Complex.measurable_im.comp (hG w).eval_matrix
  have hobs : Measurable fun ω => passDiagCaps_obs v (clData E u γ Y (Z ω, s)
      ((contStep E γ ρ (Z ω, s) (ν ω)).getD 0)) := by
    unfold passDiagCaps_obs
    exact tsEvent_diag_meas (measurable_pi_iff.mpr fun x => Complex.measurable_ofReal.comp
      ((Real.measurable_log.comp ((him v x).add (measurable_const.mul (him 0 x)))).sub
        (Real.measurable_log.comp (him 0 x))))
  exact hobs.eval_matrix

/-- The first- and second-order coefficients of the observable at a node with the conditions of
§17.3, and `0` elsewhere, are measurable for the past at the node. -/
private theorem passRun_coeff_meas {L n : ℕ} [NeZero L] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E u γ 𝔟 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (j : ℕ) (v : ℝ)
    {r : ℝ} (hr : 0 < r)
    (hcd : ∀ ω : GridSpace (Site L) n Ωs, EdgeNode E u γ 𝔟 cg ρ m g ω j → ∀ a b,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E u γ m.im ρ (passDiagCaps_obs v)
        ((rootPath E γ ρ m g ω j).getD 0) q a b)
        {q | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < r})
    (x : Site L) :
    (∀ y, Measurable[gridPast j] ({ω : GridSpace (Site L) n Ωs |
        EdgeNode E u γ 𝔟 cg ρ m g ω j}.indicator fun ω =>
      comparisonStep_lin (comparisonNode_fn E u γ m.im ρ (passDiagCaps_obs v)
        ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y x x)) ∧
    ∀ y y', Measurable[gridPast j] ({ω : GridSpace (Site L) n Ωs |
        EdgeNode E u γ 𝔟 cg ρ m g ω j}.indicator fun ω =>
      comparisonStep_quad (comparisonNode_fn E u γ m.im ρ (passDiagCaps_obs v)
        ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x y y') := by
  have hS := edgeNode_measurable (L := L) (n := n) (Ωs := Ωs) E u γ 𝔟 cg ρ m g j
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast j
  obtain ⟨hZ, hν, -⟩ := tsEvent_node_data (l := L) (Ωs := Ωs) E γ ρ m g j
  have hfm : ∀ z : GridSpace (Site L) n Ωs → Site L → ℝ, Measurable z →
      Measurable fun ω => comparisonNode_fn E u γ m.im ρ (passDiagCaps_obs v)
        ((rootPath E γ ρ m g ω j).getD 0) (z ω, gridTime g j) x x := fun z hz =>
    passRun_fn_meas E u γ m.im ρ (gridTime g j) v hz hν x x
  refine ⟨fun y => ?_, fun y y' => ?_⟩
  · exact tsEvent_meas_fderiv hS (Pi.single y (1 : ℝ))
      (f := fun ω Z => comparisonNode_fn E u γ m.im ρ (passDiagCaps_obs v)
        ((rootPath E γ ρ m g ω j).getD 0) (Z, gridTime g j) x x)
      (x := fun ω => gridX g γ j ω)
      (fun t => hfm _ (hZ.add measurable_const))
      (fun ω hω => (tsEvent_slice (p := (gridX g γ j ω, gridTime g j)) (hcd ω hω x x)
        (by simpa using hr)).differentiableAt (by norm_num))
  · exact tsEvent_meas_fderiv2 hS (Pi.single y (1 : ℝ)) (Pi.single y' (1 : ℝ)) hr
      (f := fun ω Z => comparisonNode_fn E u γ m.im ρ (passDiagCaps_obs v)
        ((rootPath E γ ρ m g ω j).getD 0) (Z, gridTime g j) x x)
      (x := fun ω => gridX g γ j ω)
      (fun t t' => hfm _ ((hZ.add measurable_const).add measurable_const))
      (fun ω hω z hz => (tsEvent_slice (p := (gridX g γ j ω, gridTime g j)) (hcd ω hω x x)
        hz).differentiableAt (by norm_num))
      (fun ω hω => ((tsEvent_slice (p := (gridX g γ j ω, gridTime g j)) (hcd ω hω x x)
        (by simpa using hr)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num))

/-! ### The powers of `u` -/

/-- `log u` is below `εu^r` for large `u`. -/
private theorem passRun_log (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    ∀ᶠ u : ℝ in atTop, Real.log u ≤ ε * u ^ r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound hε, eventually_ge_atTop (1 : ℝ)]
    with u hu h1
  rwa [Real.norm_of_nonneg (Real.log_nonneg h1),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hu

/-- The inequalities between powers of `u` for the martingale parts of §18.1, for all large `u`. -/
private theorem passRun_numerics (C K Ce B₀ DS : ℝ) (hB₀ : 40 < B₀) (hDS : 0 < DS)
    (hCe : 0 < Ce) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
      1 ≤ u ∧ K ≤ u ∧ 1 ≤ Real.log u ∧ 4 * C ≤ u ^ (0.0067 : ℝ) ∧
      (⌈Ce * Real.log u⌉ : ℝ) + 1 ≤ u ∧
      6 * u ^ (2 * B₀ + 3 + DS) ≤ Real.exp (u ^ (0.04 : ℝ)) ∧
      128 * Real.log u ≤ u ^ (0.008 : ℝ) ∧
      Real.log u * u ^ (-(0.05 : ℝ)) + u ^ (-(0.001 : ℝ)) / 2 + 2 / u ≤
        u ^ (-(0.001 : ℝ)) := by
  have hpow : ∀ (s K : ℝ), 0 < s → ∀ᶠ u : ℝ in atTop, K ≤ u ^ s := fun s K hs =>
    (tendsto_rpow_atTop hs).eventually_ge_atTop K
  set p : ℝ := 2 * B₀ + 3 + DS with hp
  have hp0 : 0 ≤ p := by rw [hp]; linarith
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop (max (max K (Real.exp 1)) 4),
    passRun_log (1 / (2 * Ce)) 1 (by positivity) one_pos,
    hpow 0.0067 (4 * C) (by norm_num),
    passRun_log (1 / (2 * (p + 1))) 0.04 (by positivity) (by norm_num),
    hpow 0.04 (2 * Real.log 6) (by norm_num),
    passRun_log (1 / 128) 0.008 (by norm_num) (by norm_num),
    passRun_log (1 / 4) 0.049 (by norm_num) (by norm_num),
    hpow 0.999 8 (by norm_num)] with u hu hl1 h67 hl4 h6 hl8 hl49 h999
  have hK : K ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have he : Real.exp 1 ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have h4 : 4 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have h1 : 1 ≤ u := by linarith
  have hΛ : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 he
  refine ⟨h1, hK, hΛ, h67, ?_, ?_, by linarith, ?_⟩
  · have h2 := Int.ceil_lt_add_one (Ce * Real.log u)
    have h3 : Ce * Real.log u ≤ u / 2 := by
      have := mul_le_mul_of_nonneg_left hl1 hCe.le
      rw [Real.rpow_one] at this
      refine this.trans_eq ?_
      field_simp
    linarith
  · have e : 6 * u ^ p = Real.exp (Real.log 6 + Real.log u * p) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hu0]
    rw [e, Real.exp_le_exp]
    have h5 : Real.log u * p ≤ u ^ (0.04 : ℝ) / 2 := by
      have h7 := mul_le_mul_of_nonneg_right hl4 hp0
      refine h7.trans ?_
      have h8 : p / (2 * (p + 1)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h9 := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hu0.le (0.04 : ℝ))
      have e2 : 1 / (2 * (p + 1)) * u ^ (0.04 : ℝ) * p =
          p / (2 * (p + 1)) * u ^ (0.04 : ℝ) := by ring
      rw [e2]
      linarith
    linarith
  · have h5 : Real.log u * u ^ (-(0.05 : ℝ)) ≤ u ^ (-(0.001 : ℝ)) / 4 := by
      have h7 := mul_le_mul_of_nonneg_right hl49 (Real.rpow_nonneg hu0.le (-(0.05 : ℝ)))
      refine h7.trans_eq ?_
      rw [mul_assoc, ← Real.rpow_add hu0]
      norm_num
      ring
    have h8 : 2 / u ≤ u ^ (-(0.001 : ℝ)) / 4 := by
      have e : u ^ (-(0.001 : ℝ)) = u ^ (0.999 : ℝ) / u := by
        rw [← Real.rpow_sub_one hu0.ne']
        norm_num
      rw [e, div_div, div_le_div_iff₀ hu0 (by positivity)]
      have := mul_le_mul_of_nonneg_left h999 hu0.le
      linarith
    linarith

/-- The inequalities between powers of `u` for the induction of §18.1, for all large `u`. -/
private theorem passRun_numerics_close (c d : ℝ) (hd : 0 < d) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
      1 ≤ u ∧ 1 / c ^ 2 ≤ u ∧ u ^ (-(0.3 : ℝ)) ≤ 1 / 2 ∧ u ^ (-(0.001 : ℝ)) ≤ d ∧
      1 / d ≤ u := by
  have hpow : ∀ (s K : ℝ), 0 < s → ∀ᶠ u : ℝ in atTop, K ≤ u ^ s := fun s K hs =>
    (tendsto_rpow_atTop hs).eventually_ge_atTop K
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop (max (max (1 / c ^ 2) (1 / d)) 1),
    hpow 0.3 2 (by norm_num), hpow 0.001 (1 / d) (by norm_num)] with u hu h3 h1
  have hc2 : 1 / c ^ 2 ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hd2 : 1 / d ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  refine ⟨hu1, hc2, ?_, ?_, hd2⟩
  · rw [Real.rpow_neg hu0.le, one_div]
    exact inv_anti₀ two_pos h3
  · rw [Real.rpow_neg hu0.le]
    have := inv_anti₀ (one_div_pos.2 hd) h1
    rwa [one_div, inv_inv] at this

/-- The dyadic grid of §18.1 starts below the width `β_s = Y²γe^{−s}`, `0 ≤ s ≤ log u`:
`2^{−⌈4B₀ log u⌉} ≤ β_s`. -/
private theorem passRun_low {u c Y γ V B₀ s : ℝ} (hc : 0 < c) (hcY : c ≤ Y) (hB₀ : 40 < B₀)
    (hu1 : 1 ≤ u) (hcu : 1 / c ^ 2 ≤ u) (hγ : 0 < γ) (hV : u ^ 63 ≤ γ * V)
    (hVu : V ≤ u ^ (2 * B₀ + 2)) (hs : s ≤ Real.log u) :
    (2 : ℝ) ^ (-⌈4 * B₀ * Real.log u⌉) ≤ Y ^ 2 * remVar γ s := by
  have hu0 : 0 < u := by linarith
  have hΛ0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hB0 : 0 ≤ B₀ := by linarith
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h1 : (2 : ℝ) ^ (-⌈4 * B₀ * Real.log u⌉) ≤ u ^ (-(2.76 * B₀)) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hu0,
      Real.exp_le_exp, Int.cast_neg]
    have h2 : 4 * B₀ * Real.log u ≤ (⌈4 * B₀ * Real.log u⌉ : ℝ) := Int.le_ceil _
    have h3 : 0 ≤ 4 * B₀ * Real.log u := by positivity
    have h4 : 0.69 * (4 * B₀ * Real.log u) ≤
        Real.log 2 * (⌈4 * B₀ * Real.log u⌉ : ℝ) :=
      mul_le_mul hlog2 h2 h3 (by linarith)
    linarith
  have h2 : u ^ (61 - 2 * B₀) ≤ γ := by
    have h3 : u ^ (61 - 2 * B₀) * u ^ (2 * B₀ + 2) = u ^ (63 : ℕ) := by
      rw [← Real.rpow_add hu0, ← Real.rpow_natCast u 63]
      congr 1
      push_cast
      ring
    have h4 : u ^ (61 - 2 * B₀) * u ^ (2 * B₀ + 2) ≤ γ * u ^ (2 * B₀ + 2) := by
      rw [h3]
      exact hV.trans (mul_le_mul_of_nonneg_left hVu hγ.le)
    exact le_of_mul_le_mul_right h4 (Real.rpow_pos_of_pos hu0 _)
  have h3 : u⁻¹ ≤ Real.exp (-s) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.2 hs).trans_eq (Real.exp_log hu0))
  have h4 : u⁻¹ ≤ c ^ 2 := by
    have := inv_anti₀ (one_div_pos.2 (pow_pos hc 2)) hcu
    rwa [one_div, inv_inv] at this
  have h5 : u ^ (-(2.76 * B₀)) ≤ u⁻¹ * (u ^ (61 - 2 * B₀) * u⁻¹) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have h6 : u⁻¹ * (u ^ (61 - 2 * B₀) * u⁻¹) ≤ Y ^ 2 * (γ * Real.exp (-s)) :=
    mul_le_mul (h4.trans (pow_le_pow_left₀ hc.le hcY 2))
      (mul_le_mul h2 h3 (inv_nonneg.2 hu0.le) hγ.le)
      (mul_nonneg (Real.rpow_nonneg hu0.le _) (inv_nonneg.2 hu0.le)) (sq_nonneg _)
  exact h1.trans (h5.trans h6)

/-! ### The state at time zero -/

/-- The data at node `0` are the free data, when the continuation from `m` at time zero returns
`m`. -/
private theorem passRun_zero {L n : ℕ} [NeZero L] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E u γ ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site L) n Ωs)
    (h : (contStep E γ ρ ((0 : Site L → ℝ), 0) (fun _ => m)).getD 0 = fun _ => m) :
    edgeDk E u γ ρ m g ω 0 = clData E u γ m.im (0, 0) (fun _ => m) := by
  have e : (⟨min 0 n, Nat.lt_succ_of_le (min_le_right 0 n)⟩ : Fin (n + 1)) = 0 := by
    ext
    simp
  have ht0 : gridTime g 0 = 0 := by simp only [gridTime, e, g.time_zero]
  have hp0 : (gridX g γ 0 ω, gridTime g 0) = ((0 : Site L → ℝ), (0 : ℝ)) := by
    refine Prod.ext (funext fun y => ?_) ht0
    simp [gridX]
  change clData E u γ m.im (gridX g γ 0 ω, gridTime g 0)
    ((contStep E γ ρ (gridX g γ 0 ω, gridTime g 0) (fun _ => m)).getD 0) = _
  rw [hp0, h]

/-- The martingale parts of §18.1: outside probability `u^{−D_*}`, before the stop, at every shift
`v = 2^e`, `−⌈C_e log u⌉ ≤ e ≤ 0`, and as long as the passive diagonals stay at most `2C_p`, the
logarithm moves between two nodes by at most its integrated drift plus `u^{−.001}`. -/
theorem edgePass_tests (c C Ce Cp : ℝ) (hc : 0 < c) (hC : 0 < C) (hCe : 0 < Ce) (hCp : 1 ≤ Cp) :
    ∀ Ab B₀ DS aρ : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS → 19 ≤ aρ →
    ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | n < edgeStop E u γ 𝔟 c ρ m g ω ∧
      ¬ ∀ e : ℤ, -⌈Ce * Real.log u⌉ ≤ e → e ≤ 0 → ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n →
        (∀ i < k₂, PassiveDiagLine (edgeDk E u γ ρ m g ω i) (2 * Cp)) →
        ∀ Pv : ℕ → ℝ, (∀ i < k₂, Pv i ≤ 2 * Cp ∧ ∀ z,
          (passiveN (edgeDk E u γ ρ m g ω i).C
            (wideLam (edgeDk E u γ ρ m g ω i) ((2 : ℝ) ^ e)) z z).re /
            ((edgeDk E u γ ρ m g ω i).m * (edgeDk E u γ ρ m g ω i).mass z) ≤ Pv i) →
        ∀ x : Site L,
          (passDiagCaps_obs ((2 : ℝ) ^ e) (edgeDk E u γ ρ m g ω k₂) x x).re ≤
            (passDiagCaps_obs ((2 : ℝ) ^ e) (edgeDk E u γ ρ m g ω k₁) x x).re +
            (∑ i ∈ Finset.Ico k₁ k₂, (gridTime g (i + 1) - gridTime g i) *
              ((wideLam (edgeDk E u γ ρ m g ω i) ((2 : ℝ) ^ e) - 1) /
                wideLam (edgeDk E u γ ρ m g ω i) ((2 : ℝ) ^ e) *
                Real.sqrt (Pv i / wideLam (edgeDk E u γ ρ m g ω i) ((2 : ℝ) ^ e)))) +
            u ^ (-(0.001 : ℝ))} ≤ u ^ (-DS) := by
  intro Ab B₀ DS aρ hAb hB₀ hDS haρ
  obtain ⟨C₁, A₁, u₁, hC₁, -, hcaps⟩ := edgePass_caps c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨u₂, hdrift⟩ :=
    edgePass_drift c C Ab B₀ aρ (2 * Cp) hc hC hAb hB₀ haρ (by linarith)
  obtain ⟨C₃, u₃, -, hstep⟩ := edgeStep_node c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨u₄, hbr⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨u₅, hlarge⟩ := edgeStep_large C Ab 1 hC hAb one_pos
  set a₁ : ℕ := ⌈A₁⌉₊ with ha₁
  obtain ⟨u₆, hnum⟩ := passRun_numerics C (C₁ + 9216) Ce B₀ DS hB₀ hDS hCe
  refine ⟨20 * (a₁ : ℝ) + 40 + DS, max u₁ (max u₂ (max u₃ (max u₄ (max u₅ u₆)))), ?_⟩
  intro u γ 𝔟 hu L _ E m h n Ωs _ P _ g hlast hmesh ρ
  classical
  simp only [max_le_iff] at hu
  obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩ := hu
  obtain ⟨h1u, hKu, hΛ1, h4C, hNu, hexp, h128, herr⟩ := hnum u hu6
  obtain ⟨hγ, hγu, h𝔟0, h𝔟u, huAb, -, hu63, hLu, -⟩ := h.base
  obtain ⟨-, -, -, -, hs0Λ, -⟩ := hlarge u 𝔟 hu5 h𝔟0 h𝔟u huAb
  have hu0 : 0 < u := by linarith
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  have hYC : m.im ≤ C := h.free.im_le
  have hγ1 : γ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1u hγ.le
    linarith
  set V : ℝ := (L : ℝ) ^ 2 with hV
  have huV : u ≤ V := by
    have h1 : u ≤ u ^ 63 := le_self_pow₀ h1u (by norm_num)
    have h2 : γ * V ≤ V := mul_le_of_le_one_left (sq_nonneg _) hγ1
    linarith
  have hVu : V ≤ u ^ (2 * B₀ + 2) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg L) hLu 2
    rw [← Real.rpow_natCast (u ^ (B₀ + 1)) 2, ← Real.rpow_mul hu0.le] at h1
    refine h1.trans_eq ?_
    congr 1
    push_cast
    ring
  have hV9 : 9216 ≤ V := by linarith
  have hVC1 : C₁ ≤ V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hΛ0 : 0 ≤ Real.log u := by linarith
  have htime : ∀ k, gridTime g k ≤ dExp * Real.log 𝔟 := fun k =>
    (tsEvent_time_le g k).trans_eq hlast
  have htimeΛ : ∀ k, gridTime g k ≤ Real.log u := fun k => (htime k).trans hs0Λ
  have hlastΛ : g.time (Fin.last n) ≤ Real.log u := hlast.trans_le hs0Λ
  have ht0 : gridTime g 0 = 0 := by
    have e : (⟨min 0 n, Nat.lt_succ_of_le (min_le_right 0 n)⟩ : Fin (n + 1)) = 0 := by
      ext
      simp
    simp only [gridTime, e, g.time_zero]
  -- the size of `J₀/𝔪` on the stage
  set b₀ := 2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (m.im / u) with hb₀
  have hb0u : b₀ ≤ u ^ (-(0.99 : ℝ)) := by
    have e1 : 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) =
        𝔟 ^ (0.0032 + 7 * dExp : ℝ) := by
      rw [Real.rpow_add h𝔟0, Real.rpow_def_of_pos h𝔟0 (7 * dExp)]
      congr 2
      ring
    have h2 : 𝔟 ^ (0.0032 + 7 * dExp : ℝ) ≤ 2 * u ^ (0.0033 : ℝ) := by
      have hd : (0.0032 + 7 * dExp : ℝ) ≤ 0.0033 := by simp only [dExp]; norm_num
      have hd0 : (0 : ℝ) ≤ 0.0032 + 7 * dExp := by simp only [dExp]; norm_num
      have h3 := Real.rpow_le_rpow h𝔟0.le h𝔟u hd0
      have h4 := Real.rpow_le_rpow_of_exponent_le (x := 2 * u) (by linarith) hd
      have h5 : (2 * u) ^ (0.0033 : ℝ) = 2 ^ (0.0033 : ℝ) * u ^ (0.0033 : ℝ) :=
        Real.mul_rpow (by norm_num) hu0.le
      have h6 : (2 : ℝ) ^ (0.0033 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
          (by norm_num : (0.0033 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      exact (h3.trans h4).trans (h5.trans_le
        (mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hu0.le _)))
    have h7 : b₀ ≤ 2 * (2 * u ^ (0.0033 : ℝ)) * (C / u) := by
      rw [hb₀, e1]
      have : 0 ≤ u ^ (0.0033 : ℝ) := Real.rpow_nonneg hu0.le _
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 zero_le_two)
        (div_le_div_of_nonneg_right hYC hu0.le) (div_pos hY hu0).le (by positivity)
    have h8 : 2 * (2 * u ^ (0.0033 : ℝ)) * (C / u) =
        (4 * C) * (u ^ (0.0033 : ℝ) * u ^ (-1 : ℝ)) := by
      rw [Real.rpow_neg_one]
      ring
    have h9 : u ^ (-(0.99 : ℝ)) =
        u ^ (0.0067 : ℝ) * (u ^ (0.0033 : ℝ) * u ^ (-1 : ℝ)) := by
      rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
      norm_num
    rw [h9]
    refine h7.trans (h8.trans_le ?_)
    exact mul_le_mul_of_nonneg_right h4C
      (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg hu0.le _))
  -- a good node
  have hgood : ∀ (ω : GridSpace (Site L) n Ωs) (k : ℕ), EdgeNode E u γ 𝔟 c ρ m g ω k →
      rootPath E γ ρ m g ω k = some ((rootPath E γ ρ m g ω k).getD 0) ∧
        comparisonNode_margin E u γ c m (gridX g γ k ω, gridTime g k)
          ((rootPath E γ ρ m g ω k).getD 0) ∧
        contStep E γ ρ (gridX g γ k ω, gridTime g k) ((rootPath E γ ρ m g ω k).getD 0) =
          some ((rootPath E γ ρ m g ω k).getD 0) := by
    intro ω k hE
    obtain ⟨⟨hsome, hmar⟩, -⟩ := hE
    obtain ⟨ν₀, hν₀⟩ := Option.isSome_iff_exists.1 hsome
    have e : (rootPath E γ ρ m g ω k).getD 0 = ν₀ := by rw [hν₀]; rfl
    rw [e] at hmar ⊢
    refine ⟨hν₀, hmar, ?_⟩
    obtain ⟨hst, hνp, hsomeU, -⟩ := hbr u γ 𝔟 hu4 L E m h (gridX g γ k ω, gridTime g k) ν₀
      (tsEvent_time_nonneg g k) (htimeΛ k) hmar
    have hpU := hst.2.2.2.2.1
    obtain ⟨ν', hν'⟩ := Option.isSome_iff_exists.1 (hsomeU _ hpU)
    change (contStep E γ ρ (gridX g γ k ω, gridTime g k) ν₀).getD 0 = ν₀ at hνp
    rw [hν'] at hνp ⊢
    exact congrArg some hνp
  -- the shifts
  set Ne : ℤ := ⌈Ce * Real.log u⌉ with hNe
  have hNe0 : 0 ≤ Ne := Int.ceil_nonneg (mul_nonneg hCe.le hΛ0)
  set vs : {e : ℤ // e ∈ Finset.Icc (-Ne) 0} × Site L → ℝ := fun κ => (2 : ℝ) ^ (κ.1.val)
    with hvs
  have hvs01 : ∀ κ, 0 < vs κ ∧ vs κ ≤ 1 := fun κ =>
    ⟨zpow_pos two_pos _, zpow_le_one_of_nonpos₀ one_le_two (Finset.mem_Icc.1 κ.1.property).2⟩
  set F : {e : ℤ // e ∈ Finset.Icc (-Ne) 0} × Site L → ℕ → GridSpace (Site L) n Ωs →
      (Site L → ℝ) × ℝ → Matrix (Site L) (Site L) ℂ := fun κ j ω =>
    comparisonNode_fn E u γ m.im ρ (passDiagCaps_obs (vs κ))
      ((rootPath E γ ρ m g ω j).getD 0) with hF
  set KF : ℝ := C₁ * V ^ a₁ with hKF
  have hKF0 : 0 ≤ KF := mul_nonneg hC₁0.le (pow_nonneg hV0.le _)
  have hK1 : C₁ * V ^ A₁ ≤ KF := by
    refine mul_le_mul_of_nonneg_left ?_ hC₁0.le
    rw [← Real.rpow_natCast V a₁]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (Nat.le_ceil A₁)
  set r₀ : ℝ := 1 / C₁ * V ^ (-A₁) with hr₀
  have hr₀0 : 0 < r₀ := mul_pos (one_div_pos.2 hC₁0) (Real.rpow_pos_of_pos hV0 _)
  have hcd : ∀ κ (ω : GridSpace (Site L) n Ωs) (j : ℕ), EdgeNode E u γ 𝔟 c ρ m g ω j →
      ∀ a b, ContDiffOn ℝ 3 (fun q => F κ j ω q a b)
          {q | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < r₀} ∧
        ∀ q ∈ {q : (Site L → ℝ) × ℝ | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < r₀},
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun q' => F κ j ω q' a b) q‖ ≤ KF := by
    intro κ ω j hE a b
    have hmar := (hgood ω j hE).2.1
    have h1 := hcaps u γ 𝔟 hu1 L E m h (gridX g γ j ω, gridTime g j)
      ((rootPath E γ ρ m g ω j).getD 0) (tsEvent_time_nonneg g j) (htimeΛ j) hmar (vs κ)
      (hvs01 κ).1.le (hvs01 κ).2 a b
    exact ⟨h1.1, fun q hq i hi => (h1.2 q hq i hi).trans hK1⟩
  -- the coefficients, `0` off the good nodes
  set lin : {e : ℤ // e ∈ Finset.Icc (-Ne) 0} × Site L → ℕ → GridSpace (Site L) n Ωs →
      Site L → ℂ := fun κ j ω y =>
    {ω : GridSpace (Site L) n Ωs | EdgeNode E u γ 𝔟 c ρ m g ω j}.indicator (fun ω =>
      comparisonStep_lin (F κ j ω) (gridX g γ j ω, gridTime g j) y κ.2 κ.2) ω with hlin
  set quad : {e : ℤ // e ∈ Finset.Icc (-Ne) 0} × Site L → ℕ → GridSpace (Site L) n Ωs →
      Site L → Site L → ℂ := fun κ j ω y y' =>
    {ω : GridSpace (Site L) n Ωs | EdgeNode E u γ 𝔟 c ρ m g ω j}.indicator (fun ω =>
      comparisonStep_quad (F κ j ω) (gridX g γ j ω, gridTime g j) κ.2 κ.2 y y') ω with hquad
  have hmeas : ∀ κ j, (∀ y, Measurable[gridPast j] fun ω => lin κ j ω y) ∧
      ∀ y y', Measurable[gridPast j] fun ω => quad κ j ω y y' := fun κ j =>
    passRun_coeff_meas E u γ 𝔟 c ρ m g j (vs κ) hr₀0
      (fun ω hE a b => (hcd κ ω j hE a b).1) κ.2
  set a1 : {e : ℤ // e ∈ Finset.Icc (-Ne) 0} × Site L → ℕ → GridSpace (Site L) n Ωs →
      Site L → ℝ := fun κ j ω y =>
    if remVar γ (gridTime g j) * (∑ y', ‖lin κ j ω y'‖ ^ 2) ≤ u ^ (-(0.05 : ℝ)) then
      (lin κ j ω y).re else 0 with ha1
  set H2 : {e : ℤ // e ∈ Finset.Icc (-Ne) 0} × Site L → ℕ → GridSpace (Site L) n Ωs →
      Matrix (Site L) (Site L) ℝ := fun κ j ω =>
    of fun y y' => ((1 / 2 : ℂ) * quad κ j ω y y').re with hH2
  set H3 : Site L → ℕ → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℝ :=
    fun y _ _ => diagonal (Pi.single y 1) with hH3
  have hma1 : ∀ κ j, Measurable[gridPast j] (a1 κ j) := by
    intro κ j
    have hl := (hmeas κ j).1
    let : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast j
    refine Measurable.of_eval fun y => ?_
    exact Measurable.ite (measurableSet_le (measurable_const.mul
      (Finset.measurable_sum _ fun y' _ => (hl y').norm.pow_const 2)) measurable_const)
      (Complex.measurable_re.comp (hl y)) measurable_const
  have hmH2 : ∀ κ j, Measurable[gridPast j] (H2 κ j) := by
    intro κ j
    have hq := (hmeas κ j).2
    let : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast j
    refine Measurable.of_eval fun y => Measurable.of_eval fun y' => ?_
    exact Complex.measurable_re.comp (measurable_const.mul (hq y y'))
  -- the sizes of the grid
  have hv : ∀ j, 0 ≤ g.stepVarN γ j ∧ g.stepVarN γ j ≤ γ * (gridTime g (j + 1) - gridTime g j) ∧
      g.stepVarN γ j ≤ remVar γ (gridTime g j) * (gridTime g (j + 1) - gridTime g j) ∧
      0 ≤ gridTime g (j + 1) - gridTime g j := by
    intro j
    obtain ⟨hv0, hvle, -⟩ := tsEvent_stepVar g hγ.le j
    have hΔ0 : 0 ≤ gridTime g (j + 1) - gridTime g j :=
      sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j))
    refine ⟨hv0, hvle.trans (mul_le_mul_of_nonneg_right ?_ hΔ0), hvle, hΔ0⟩
    have h1 : Real.exp (-gridTime g j) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [tsEvent_time_nonneg g j])
    exact mul_le_of_le_one_right hγ.le h1
  have htel : ∀ k, ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) = gridTime g k :=
    fun k => by rw [Finset.sum_range_sub (fun j => gridTime g j) k, ht0, sub_zero]
  have hvsum : ∑ j ∈ Finset.range n, g.stepVarN γ j ≤ 1 := by
    calc ∑ j ∈ Finset.range n, g.stepVarN γ j
        ≤ ∑ j ∈ Finset.range n, γ * (gridTime g (j + 1) - gridTime g j) :=
          Finset.sum_le_sum fun j _ => (hv j).2.1
      _ = γ * gridTime g n := by rw [← Finset.mul_sum, htel]
      _ ≤ γ * u := mul_le_mul_of_nonneg_left
          ((htimeΛ n).trans (Real.log_le_self hu0.le)) hγ.le
      _ ≤ 1 := hγu
  have hvsq : ∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2 ≤ g.mesh := by
    refine (stepVar_sum_pow_le g hγ).1.trans (mul_le_of_le_one_left ?_ (pow_le_one₀ hγ.le hγ1))
    exact Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono.monotone k.castSucc_lt_succ.le)
  have hmeshV : g.mesh ≤ V ^ (-(20 * (a₁ : ℝ) + 40 + DS)) := hmesh
  have hmeshN : ∀ N : ℕ, (N : ℝ) ≤ 20 * (a₁ : ℝ) + 40 + DS → g.mesh ≤ (V ^ N)⁻¹ := by
    intro N hN
    refine hmeshV.trans ?_
    rw [← Real.rpow_natCast V N, ← Real.rpow_neg hV0.le]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg hN)
  have hΔmesh : ∀ j < n, gridTime g (j + 1) - gridTime g j ≤ g.mesh := by
    intro j hj
    have e : gridTime g (j + 1) - gridTime g j =
        g.time (Fin.succ ⟨j, hj⟩) - g.time (Fin.castSucc ⟨j, hj⟩) := gridTime_succ_sub g ⟨j, hj⟩
    rw [e]
    exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Finite.bddAbove_range _) ⟨j, hj⟩
  set rs : ℝ := (V ^ (5 * a₁ + 8))⁻¹ with hrs
  have hrs0 : 0 < rs := by positivity
  have hrs1 : rs ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hV1)
  have hrsr : rs ≤ r₀ := by
    have h1 : C₁ * V ^ A₁ ≤ V ^ (5 * a₁ + 8) := by
      refine hK1.trans ?_
      calc KF ≤ V * V ^ a₁ := mul_le_mul_of_nonneg_right hVC1 (by positivity)
        _ = V ^ (a₁ + 1) := by rw [← pow_succ']
        _ ≤ V ^ (5 * a₁ + 8) := pow_le_pow_right₀ hV1 (by omega)
    rw [hr₀, Real.rpow_neg hV0.le, one_div, ← mul_inv]
    exact inv_anti₀ (mul_pos hC₁0 (Real.rpow_pos_of_pos hV0 _)) h1
  have hΔrs : ∀ j < n, gridTime g (j + 1) - gridTime g j ≤ rs ^ 2 / 8 := by
    intro j hj
    refine (hΔmesh j hj).trans ((hmeshN (10 * a₁ + 19) (by push_cast; linarith)).trans ?_)
    have e : rs ^ 2 / 8 = (V ^ (10 * a₁ + 16) * 8)⁻¹ := by
      rw [hrs, inv_pow, ← pow_mul, mul_inv, div_eq_mul_inv]
      congr 3
      ring
    rw [e]
    refine inv_anti₀ (by positivity) ?_
    rw [show 10 * a₁ + 19 = (10 * a₁ + 16) + 3 by ring, pow_add V (10 * a₁ + 16) 3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ V ^ (10 * a₁ + 16))
    have : (9216 : ℝ) ^ 3 ≤ V ^ 3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9216) hV9 3
    linarith
  have hfinal : ∀ (A : ℝ) (N : ℕ), 0 ≤ A → N ≤ 20 * a₁ + 40 →
      3 * A ≤ V ^ (20 * a₁ + 40 - N) → A * V ^ N * g.mesh ≤ u ^ (-DS) / 3 := by
    intro A N hA hN hAV
    have h1 : g.mesh ≤ (V ^ (20 * a₁ + 40))⁻¹ * V ^ (-DS) := by
      refine hmeshV.trans_eq ?_
      rw [← Real.rpow_natCast V (20 * a₁ + 40), ← Real.rpow_neg hV0.le, ← Real.rpow_add hV0]
      congr 1
      push_cast
      ring
    have h2 : V ^ (-DS) ≤ u ^ (-DS) := Real.rpow_le_rpow_of_nonpos hu0 huV (by linarith)
    have h3 : A * V ^ N * (V ^ (20 * a₁ + 40))⁻¹ ≤ 1 / 3 := by
      have e : (V ^ (20 * a₁ + 40) : ℝ) = V ^ N * V ^ (20 * a₁ + 40 - N) := by
        rw [← pow_add, Nat.add_sub_cancel' hN]
      have hVN : (V : ℝ) ^ N ≠ 0 := pow_ne_zero _ hV0.ne'
      have e2 : A * V ^ N * (V ^ (20 * a₁ + 40))⁻¹ = A / V ^ (20 * a₁ + 40 - N) := by
        rw [e]
        field_simp
      rw [e2, div_le_iff₀ (pow_pos hV0 _)]
      linarith
    have h4 : 0 ≤ V ^ (-DS) := Real.rpow_nonneg hV0.le _
    calc A * V ^ N * g.mesh ≤ A * V ^ N * ((V ^ (20 * a₁ + 40))⁻¹ * V ^ (-DS)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hA (pow_nonneg hV0.le _))
      _ = (A * V ^ N * (V ^ (20 * a₁ + 40))⁻¹) * V ^ (-DS) := by ring
      _ ≤ 1 / 3 * u ^ (-DS) := mul_le_mul h3 h2 h4 (by norm_num)
      _ = u ^ (-DS) / 3 := by ring
  -- the bracket of the Gaussian sums
  set σ : ℝ := Real.sqrt (Real.log u * u ^ (-(0.05 : ℝ))) with hσdef
  have hΛpos : 0 < Real.log u := by linarith
  have hu05 : 0 < u ^ (-(0.05 : ℝ)) := Real.rpow_pos_of_pos hu0 _
  have hσ : 0 < σ := Real.sqrt_pos.2 (mul_pos hΛpos hu05)
  have hσ2 : σ ^ 2 = Real.log u * u ^ (-(0.05 : ℝ)) := Real.sq_sqrt (mul_pos hΛpos hu05).le
  have hcap1 : ∀ κ ω, ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, a1 κ j ω y ^ 2 ≤ σ ^ 2 := by
    intro κ ω
    have hj : ∀ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, a1 κ j ω y ^ 2 ≤
        (gridTime g (j + 1) - gridTime g j) * u ^ (-(0.05 : ℝ)) := by
      intro j _
      have hΔ0 := (hv j).2.2.2
      by_cases hb : remVar γ (gridTime g j) * (∑ y', ‖lin κ j ω y'‖ ^ 2) ≤ u ^ (-(0.05 : ℝ))
      · have h1 : ∑ y, a1 κ j ω y ^ 2 ≤ ∑ y, ‖lin κ j ω y‖ ^ 2 := by
          refine Finset.sum_le_sum fun y _ => ?_
          have e : a1 κ j ω y = (lin κ j ω y).re := by
            simp only [ha1]
            exact ite_eq_left hb
          rw [e, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
        have hβ : 0 ≤ remVar γ (gridTime g j) := mul_nonneg hγ.le (Real.exp_pos _).le
        calc g.stepVarN γ j * ∑ y, a1 κ j ω y ^ 2
            ≤ (remVar γ (gridTime g j) * (gridTime g (j + 1) - gridTime g j)) *
                ∑ y, ‖lin κ j ω y‖ ^ 2 :=
              mul_le_mul (hv j).2.2.1 h1 (Finset.sum_nonneg fun y _ => sq_nonneg _)
                (mul_nonneg hβ hΔ0)
          _ = (gridTime g (j + 1) - gridTime g j) *
                (remVar γ (gridTime g j) * ∑ y, ‖lin κ j ω y‖ ^ 2) := by ring
          _ ≤ (gridTime g (j + 1) - gridTime g j) * u ^ (-(0.05 : ℝ)) :=
              mul_le_mul_of_nonneg_left hb hΔ0
      · have h0 : ∀ y, a1 κ j ω y = 0 := fun y => by
          simp only [ha1]
          exact ite_eq_right hb
        simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, mul_zero]
        exact mul_nonneg hΔ0 hu05.le
    refine (Finset.sum_le_sum hj).trans ?_
    rw [← Finset.sum_mul, htel, hσ2]
    exact mul_le_mul_of_nonneg_right (htimeΛ n) hu05.le
  have hcap2 : ∀ κ j ω a b, |H2 κ j ω a b| ≤ KF := by
    intro κ j ω y y'
    have e2 : H2 κ j ω y y' = ((1 / 2 : ℂ) * quad κ j ω y y').re := by simp only [hH2, of_apply]
    rw [e2]
    have hq : ‖quad κ j ω y y'‖ ≤ KF := by
      by_cases hE : EdgeNode E u γ 𝔟 c ρ m g ω j
      swap
      · have e0 : quad κ j ω y y' = 0 := by
          simp only [hquad]
          exact Set.indicator_of_notMem hE _
        rw [e0, norm_zero]
        exact hKF0
      have e1 : quad κ j ω y y' =
          comparisonStep_quad (F κ j ω) (gridX g γ j ω, gridTime g j) κ.2 κ.2 y y' := by
        simp only [hquad]
        exact Set.indicator_of_mem
          (s := {ω : GridSpace (Site L) n Ωs | EdgeNode E u γ 𝔟 c ρ m g ω j}) hE _
      have hW := hcd κ ω j hE κ.2 κ.2
      have hWo := (tsEvent_W (gridX g γ j ω, gridTime g j) r₀).1
      have hpW : (gridX g γ j ω, gridTime g j) ∈ {q : (Site L → ℝ) × ℝ |
          ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < r₀} := by
        simp only [Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
        exact hr₀0
      rw [e1]
      exact (typicalImproveSteps_quad_le hWo hW.1 hpW y y').trans
        (hW.2 _ hpW 2 (Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩))
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have h3 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    exact (mul_le_mul h3 hq (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hcap3 : ∀ (y : Site L) (j : ℕ) (ω : GridSpace (Site L) n Ωs) (a b : Site L),
      |H3 y j ω a b| ≤ 1 := by
    intro y j ω a b
    simp only [hH3, diagonal_apply, Pi.single_apply]
    split_ifs <;> norm_num
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  set r₁ : ℝ := u ^ (-(0.001 : ℝ)) / 8 with hr₁def
  have hr₁ : 0 < r₁ := div_pos (Real.rpow_pos_of_pos hu0 _) (by norm_num)
  have hrs16 : 0 < rs ^ 2 / 16 := by positivity
  have hP1 := typicalImproveSteps_mart P g hγ a1 hma1 hσ hr₁.le hcap1
  have hP2 := typicalImproveSteps_chaos P g (γ := γ) hr₁ H2 hmH2 hcap2
  have hP3 := typicalImproveSteps_chaos P g (γ := γ) hrs16 H3 (fun _ _ => measurable_const) hcap3
  -- the three failure probabilities
  have hcard : (Fintype.card (Site L) : ℝ) = V := tsEvent_card
  have hcardI : (Fintype.card {e : ℤ // e ∈ Finset.Icc (-Ne) 0} : ℝ) = (Ne : ℝ) + 1 := by
    rw [Fintype.card_coe, Int.card_Icc, show (0 : ℤ) + 1 - -Ne = Ne + 1 by ring]
    have h1 : (((Ne + 1).toNat : ℕ) : ℤ) = Ne + 1 := Int.toNat_of_nonneg (by omega)
    have h2 := congrArg (fun z : ℤ => (z : ℝ)) h1
    push_cast at h2 ⊢
    exact h2
  have hcardIu : (Fintype.card {e : ℤ // e ∈ Finset.Icc (-Ne) 0} : ℝ) ≤ u := by
    rw [hcardI]
    exact hNu
  have hcardκ : (Fintype.card ({e : ℤ // e ∈ Finset.Icc (-Ne) 0} × Site L) : ℝ) =
      (Fintype.card {e : ℤ // e ∈ Finset.Icc (-Ne) 0} : ℝ) * V := by
    rw [Fintype.card_prod, Nat.cast_mul, hcard]
  have hB1 : 2 * (Fintype.card ({e : ℤ // e ∈ Finset.Icc (-Ne) 0} × Site L) : ℝ) *
      Real.exp (-r₁ ^ 2 / (2 * σ ^ 2)) ≤ u ^ (-DS) / 3 := by
    have hexp1 : u ^ (0.04 : ℝ) ≤ r₁ ^ 2 / (2 * σ ^ 2) := by
      rw [le_div_iff₀ (by positivity), hσ2]
      have h2 : r₁ ^ 2 = u ^ (-(0.002 : ℝ)) / 64 := by
        rw [hr₁def, div_pow, ← Real.rpow_natCast (u ^ (-(0.001 : ℝ))) 2, ← Real.rpow_mul hu0.le]
        norm_num
      have h3 : u ^ (0.04 : ℝ) * u ^ (-(0.05 : ℝ)) * u ^ (0.008 : ℝ) = u ^ (-(0.002 : ℝ)) := by
        rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
        norm_num
      have h4 := mul_le_mul_of_nonneg_left h128
        (mul_nonneg (Real.rpow_nonneg hu0.le (0.04 : ℝ)) hu05.le)
      rw [h3] at h4
      rw [h2]
      linarith
    have hbig : 6 * u ^ (2 * B₀ + 3) * Real.exp (-(u ^ (0.04 : ℝ))) ≤ u ^ (-DS) := by
      have h1 := hexp
      rw [Real.rpow_add hu0] at h1
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), Real.rpow_neg hu0.le,
        inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _)]
      linarith
    have h4 : Real.exp (-r₁ ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-(u ^ (0.04 : ℝ))) := by
      rw [neg_div]
      exact Real.exp_le_exp.2 (neg_le_neg hexp1)
    have h5 : (Fintype.card ({e : ℤ // e ∈ Finset.Icc (-Ne) 0} × Site L) : ℝ) ≤
        u ^ (2 * B₀ + 3) := by
      rw [hcardκ]
      refine (mul_le_mul hcardIu hVu hV0.le hu0.le).trans_eq ?_
      rw [show (2 * B₀ + 3 : ℝ) = 1 + (2 * B₀ + 2) by ring, Real.rpow_add hu0 1, Real.rpow_one]
    have h6 := mul_le_mul h5 h4 (Real.exp_pos _).le (Real.rpow_nonneg hu0.le _)
    linarith
  have hB2 : (Fintype.card ({e : ℤ // e ∈ Finset.Icc (-Ne) 0} × Site L) : ℝ) *
      (12 * (Fintype.card (Site L) : ℝ) ^ 4 * KF ^ 2 *
      (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) / r₁ ^ 2) ≤ u ^ (-DS) / 3 := by
    have h0 : (Fintype.card ({e : ℤ // e ∈ Finset.Icc (-Ne) 0} × Site L) : ℝ) ≤ V * V := by
      rw [hcardκ]
      exact mul_le_mul_of_nonneg_right (hcardIu.trans huV) hV0.le
    have h1 : (r₁ ^ 2)⁻¹ ≤ V ^ 2 := by
      have e : (r₁ ^ 2)⁻¹ = 64 * u ^ (0.002 : ℝ) := by
        rw [hr₁def, div_pow, ← Real.rpow_natCast (u ^ (-(0.001 : ℝ))) 2, ← Real.rpow_mul hu0.le,
          inv_div, div_eq_mul_inv, ← Real.rpow_neg hu0.le]
        norm_num
      rw [e, sq]
      refine mul_le_mul (by linarith) ?_ (Real.rpow_nonneg hu0.le _) hV0.le
      have := Real.rpow_le_rpow_of_exponent_le h1u (by norm_num : (0.002 : ℝ) ≤ 1)
      rw [Real.rpow_one] at this
      exact this.trans huV
    have h2 : KF ^ 2 ≤ V ^ (2 * a₁ + 2) := by
      have h3 : KF ≤ V ^ (a₁ + 1) := by
        calc KF ≤ V * V ^ a₁ := mul_le_mul_of_nonneg_right hVC1 (by positivity)
          _ = V ^ (a₁ + 1) := by rw [← pow_succ']
      refine (pow_le_pow_left₀ hKF0 h3 2).trans_eq ?_
      rw [← pow_mul]
      congr 1
      ring
    have hmesh0 : 0 ≤ g.mesh :=
      (Finset.sum_nonneg fun j _ => sq_nonneg _).trans hvsq
    have h3 : KF ^ 2 * (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) * (r₁ ^ 2)⁻¹ ≤
        V ^ (2 * a₁ + 2) * g.mesh * V ^ 2 :=
      mul_le_mul (mul_le_mul h2 hvsq (Finset.sum_nonneg fun j _ => sq_nonneg _)
        (pow_nonneg hV0.le _)) h1 (inv_nonneg.2 (sq_nonneg _))
        (mul_nonneg (pow_nonneg hV0.le _) hmesh0)
    have h4 := hfinal 12 (2 * a₁ + 10) (by norm_num) (by omega) (by
      have : V ^ 1 ≤ V ^ (20 * a₁ + 40 - (2 * a₁ + 10)) := pow_le_pow_right₀ hV1 (by omega)
      rw [pow_one] at this
      linarith)
    have h6 : 0 ≤ 12 * (Fintype.card (Site L) : ℝ) ^ 4 * KF ^ 2 *
        (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) / r₁ ^ 2 := by
      have : 0 ≤ ∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      positivity
    refine (mul_le_mul_of_nonneg_right h0 h6).trans ?_
    rw [hcard]
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 12 * V ^ 6)
    calc V * V * (12 * V ^ 4 * KF ^ 2 * (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) / r₁ ^ 2)
        = 12 * V ^ 6 * (KF ^ 2 * (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) * (r₁ ^ 2)⁻¹) := by
          rw [div_eq_mul_inv]
          ring
      _ ≤ 12 * V ^ 6 * (V ^ (2 * a₁ + 2) * g.mesh * V ^ 2) := h5
      _ = 12 * V ^ (2 * a₁ + 10) * g.mesh := by
          rw [show 2 * a₁ + 10 = (2 * a₁ + 2) + 8 by ring, pow_add V (2 * a₁ + 2) 8]
          ring
      _ ≤ u ^ (-DS) / 3 := h4
  have hB3 : (Fintype.card (Site L) : ℝ) * (12 * (Fintype.card (Site L) : ℝ) ^ 4 * 1 ^ 2 *
      (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) / (rs ^ 2 / 16) ^ 2) ≤ u ^ (-DS) / 3 := by
    have e : ((rs ^ 2 / 16) ^ 2)⁻¹ = 256 * V ^ (20 * a₁ + 32) := by
      rw [hrs, show 20 * a₁ + 32 = (5 * a₁ + 8) * 4 by ring, pow_mul V (5 * a₁ + 8) 4]
      have : (V ^ (5 * a₁ + 8) : ℝ) ≠ 0 := pow_ne_zero _ hV0.ne'
      field_simp
      ring
    have h4 := hfinal 3072 (20 * a₁ + 37) (by norm_num) (by omega) (by
      rw [show 20 * a₁ + 40 - (20 * a₁ + 37) = 3 by omega]
      have : (9216 : ℝ) ^ 3 ≤ V ^ 3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9216) hV9 3
      linarith)
    have h5 := mul_le_mul_of_nonneg_left hvsq
      (by positivity : (0 : ℝ) ≤ 3072 * V ^ (20 * a₁ + 37))
    rw [hcard, div_eq_mul_inv, e]
    calc V * (12 * V ^ 4 * 1 ^ 2 * (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) *
          (256 * V ^ (20 * a₁ + 32)))
        = 3072 * V ^ (20 * a₁ + 37) * ∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2 := by
          rw [show 20 * a₁ + 37 = (20 * a₁ + 32) + 5 by ring, pow_add V (20 * a₁ + 32) 5]
          ring
      _ ≤ _ := h5
      _ ≤ u ^ (-DS) / 3 := h4
  -- the good event
  refine le_trans (measureReal_mono (μ := gridMeasure P) (s₂ :=
    ({ω | ∃ κ, ∃ k ≤ n, r₁ ≤ |∑ j ∈ Finset.range k,
        Real.sqrt (g.stepVarN γ j) * ∑ y, a1 κ j ω y * drawAt ω j y|} ∪
      {ω | ∃ κ, ∃ k ≤ n, r₁ ≤ |∑ j ∈ Finset.range k, g.stepVarN γ j *
        (drawAt ω j ⬝ᵥ (H2 κ j ω *ᵥ drawAt ω j) - Matrix.trace (H2 κ j ω))|}) ∪
      {ω | ∃ y, ∃ k ≤ n, rs ^ 2 / 16 ≤ |∑ j ∈ Finset.range k, g.stepVarN γ j *
        (drawAt ω j ⬝ᵥ (H3 y j ω *ᵥ drawAt ω j) - Matrix.trace (H3 y j ω))|}) ?_)
    ((measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (hP1.trans hB1) (hP2.trans hB2))) (hP3.trans hB3)).trans (by linarith)))
  rintro ω ⟨hstop, hbad⟩
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hnot
  obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
  apply hbad
  intro e he1 he2 k₁ k₂ h12 h2n hpas Pv hPv x
  set κ : {e : ℤ // e ∈ Finset.Icc (-Ne) 0} × Site L :=
    (⟨e, Finset.mem_Icc.2 ⟨he1, he2⟩⟩, x) with hκ
  have hvκ : vs κ = (2 : ℝ) ^ e := by simp only [hvs, hκ]
  have hall : ∀ k ≤ n, EdgeNode E u γ 𝔟 c ρ m g ω k := fun k hk =>
    (edgeStop_lt_iff E u γ 𝔟 c ρ m g ω n le_rfl).1 hstop k hk
  set w : ℕ → Site L → ℝ := fun j => drawAt ω j with hw
  set Δ : ℕ → ℝ := fun j => gridTime g (j + 1) - gridTime g j with hΔdef
  have hsizes := passRun_sizes (l := L) (n := n) (fun j => g.stepVarN γ j) Δ w hrs0 hrs1
    (fun j _ => ⟨(hv j).1, (hv j).2.1.trans (mul_le_of_le_one_left (hv j).2.2.2 hγ1)⟩)
    hΔrs hvsum (fun y k hk => by
      have h := h3 y k hk
      have e : ∀ j, drawAt ω j ⬝ᵥ (H3 y j ω *ᵥ drawAt ω j) - Matrix.trace (H3 y j ω) =
          w j y ^ 2 - 1 := fun j => by
        have e1 : drawAt ω j ⬝ᵥ (H3 y j ω *ᵥ drawAt ω j) = w j y ^ 2 := by
          simp only [hH3, dotProduct, mulVec_diagonal, Pi.single_apply, ite_mul, one_mul,
            zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hw, sq]
        have e2 : Matrix.trace (H3 y j ω) = 1 := by
          simp only [hH3, trace_diagonal, Finset.sum_pi_single', Finset.mem_univ, ite_true]
        rw [e1, e2]
      simpa only [e] using h)
  set lam : ℕ → ℝ := fun i => wideLam (edgeDk E u γ ρ m g ω i) ((2 : ℝ) ^ e) with hlam
  set obs : ℕ → ℝ := fun k =>
    (passDiagCaps_obs ((2 : ℝ) ^ e) (edgeDk E u γ ρ m g ω k) x x).re with hobs
  set ξ : ℕ → ℝ := fun j => Real.sqrt (g.stepVarN γ j) * (∑ y, a1 κ j ω y * drawAt ω j y) +
    g.stepVarN γ j * (drawAt ω j ⬝ᵥ (H2 κ j ω *ᵥ drawAt ω j) - Matrix.trace (H2 κ j ω))
    with hξ
  set ρk : ℕ → ℝ := fun j => 3 * V * KF *
    (‖fun y => Real.sqrt (g.stepVarN γ j) * w j y‖ ^ 3 + Δ j ^ (3 / 2 : ℝ)) with hρk
  -- one step
  have hinc : ∀ j < k₂, obs (j + 1) - obs j ≤
      Δ j * ((lam j - 1) / lam j * Real.sqrt (Pv j / lam j) + u ^ (-(0.05 : ℝ))) + ξ j +
        ρk j := by
    intro j hj
    have hjn : j < n := lt_of_lt_of_le hj h2n
    have hE := hall j hjn.le
    obtain ⟨hrk, hmar, hcont⟩ := hgood ω j hE
    set ν := (rootPath E γ ρ m g ω j).getD 0 with hν
    have hFp : F κ j ω (gridX g γ j ω, gridTime g j) =
        passDiagCaps_obs ((2 : ℝ) ^ e) (edgeDk E u γ ρ m g ω j) := by
      have e1 : (contStep E γ ρ (gridX g γ j ω, gridTime g j) ν).getD 0 = ν := by
        rw [hcont]
        rfl
      simp only [hF, comparisonNode_fn, ← hν, e1, hvκ]
      rfl
    have hFq : F κ j ω (gridX g γ (j + 1) ω, gridTime g (j + 1)) =
        passDiagCaps_obs ((2 : ℝ) ^ e) (edgeDk E u γ ρ m g ω (j + 1)) := by
      have e1 : rootPath E γ ρ m g ω (j + 1) =
          contStep E γ ρ (gridX g γ (j + 1) ω, gridTime g (j + 1)) ν := by
        change (rootPath E γ ρ m g ω j).bind _ = _
        rw [hrk]
        rfl
      simp only [hF, comparisonNode_fn, ← hν, edgeDk, e1, hvκ]
    have hgen : (genM γ (F κ j ω) (gridX g γ j ω, gridTime g j) x x).re ≤
          (lam j - 1) / lam j * Real.sqrt (Pv j / lam j) + u ^ (-(0.05 : ℝ)) ∧
        ∑ y, ‖noiseM γ (F κ j ω) (gridX g γ j ω, gridTime g j) y x x‖ ^ 2 ≤
          u ^ (-(0.05 : ℝ)) := by
      have hJ := (hstep u γ 𝔟 hu3 L E m h n Ωs g hlastΛ ω j (htime j) hE).1
      rw [← hb₀] at hJ
      have hd := hdrift u γ 𝔟 hu2 L E m h (gridX g γ j ω, gridTime g j) ν
        (tsEvent_time_nonneg g j) (htimeΛ j) hmar
      have h5 := hd (hJ.trans hb0u) (hpas j hj) ((2 : ℝ) ^ e) (Pv j)
        (zpow_pos two_pos e).le (hPv j hj).1 (hPv j hj).2 x
      simp only [hF, hvκ, ← hν]
      exact h5
    have hlinj : ∀ y, lin κ j ω y =
        comparisonStep_lin (F κ j ω) (gridX g γ j ω, gridTime g j) y x x := fun y => by
      simp only [hlin]
      exact Set.indicator_of_mem
        (s := {ω : GridSpace (Site L) n Ωs | EdgeNode E u γ 𝔟 c ρ m g ω j}) hE _
    have hquadj : ∀ y y', quad κ j ω y y' =
        comparisonStep_quad (F κ j ω) (gridX g γ j ω, gridTime g j) x x y y' := fun y y' => by
      simp only [hquad]
      exact Set.indicator_of_mem
        (s := {ω : GridSpace (Site L) n Ωs | EdgeNode E u γ 𝔟 c ρ m g ω j}) hE _
    have hnz : remVar γ (gridTime g j) * (∑ y', ‖lin κ j ω y'‖ ^ 2) ≤ u ^ (-(0.05 : ℝ)) := by
      refine le_trans (le_of_eq ?_) hgen.2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hβ : 0 ≤ remVar γ (gridTime g j) := mul_nonneg hγ.le (Real.exp_pos _).le
      have e1 : noiseM γ (F κ j ω) (gridX g γ j ω, gridTime g j) y x x =
          (Real.sqrt (remVar γ (gridTime g j)) : ℂ) * lin κ j ω y := by
        rw [hlinj]
        rfl
      rw [e1, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hβ]
    have ea : ∀ y, a1 κ j ω y =
        (comparisonStep_lin (F κ j ω) (gridX g γ j ω, gridTime g j) y x x).re := fun y => by
      rw [← hlinj]
      simp only [ha1]
      exact ite_eq_left hnz
    have eH : H2 κ j ω = of fun y y' => ((1 / 2 : ℂ) *
        comparisonStep_quad (F κ j ω) (gridX g γ j ω, gridTime g j) x x y y').re := by
      simp only [hH2, hquadj]
    have hW := hcd κ ω j hE x x
    have hsub : {q : (Site L → ℝ) × ℝ |
          ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < rs} ⊆
        {q | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < r₀} := fun q hq =>
      lt_of_lt_of_le hq hrsr
    have hZ : gridX g γ (j + 1) ω - gridX g γ j ω =
        fun y => Real.sqrt (g.stepVarN γ j) * w j y := gridX_succ_sub g γ j hjn ω
    have hball : ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ +
        (gridTime g (j + 1) - gridTime g j) < rs := by
      rw [hZ]
      have h4 := hsizes.1 j hjn
      have h5 := hΔrs j hjn
      have h6 : rs ^ 2 ≤ rs := by
        rw [sq]
        exact mul_le_of_le_one_left hrs0.le hrs1
      linarith
    have hs := passRun_step g (F := F κ j ω) (x := x) (K := KF) (r := rs) (ω := ω)
      hγ.le hγ1 hrs1 hKF0 hjn (hW.1.mono hsub) (fun q hq i hi => hW.2 q (hsub hq) i hi) hball
      hgen.1
    rw [hFq, hFp] at hs
    have eξ : ξ j = Real.sqrt (g.stepVarN γ j) * (∑ y,
          (comparisonStep_lin (F κ j ω) (gridX g γ j ω, gridTime g j) y x x).re *
            drawAt ω j y) +
        g.stepVarN γ j * (drawAt ω j ⬝ᵥ ((of fun y y' => ((1 / 2 : ℂ) *
            comparisonStep_quad (F κ j ω) (gridX g γ j ω, gridTime g j) x x y y').re) *ᵥ
              drawAt ω j) -
          Matrix.trace (of fun y y' => ((1 / 2 : ℂ) *
            comparisonStep_quad (F κ j ω) (gridX g γ j ω, gridTime g j) x x y y').re)) := by
      simp only [hξ, ea, eH]
    rw [← eξ] at hs
    exact hs
  -- the sum of the steps
  have hbound : obs k₂ - obs k₁ ≤
      (∑ i ∈ Finset.Ico k₁ k₂, Δ i * ((lam i - 1) / lam i * Real.sqrt (Pv i / lam i))) +
        u ^ (-(0.001 : ℝ)) := by
    have hsum : obs k₂ - obs k₁ ≤
        (∑ i ∈ Finset.Ico k₁ k₂, Δ i * ((lam i - 1) / lam i * Real.sqrt (Pv i / lam i))) +
          (∑ i ∈ Finset.Ico k₁ k₂, Δ i) * u ^ (-(0.05 : ℝ)) + (∑ i ∈ Finset.Ico k₁ k₂, ξ i) +
          ∑ i ∈ Finset.Ico k₁ k₂, ρk i := by
      rw [← Finset.sum_Ico_sub obs h12, Finset.sum_mul]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      have := hinc j (Finset.mem_Ico.1 hj).2
      rw [mul_add] at this
      exact this
    have hΔsum : ∑ i ∈ Finset.Ico k₁ k₂, Δ i ≤ Real.log u := by
      have e : ∑ i ∈ Finset.Ico k₁ k₂, Δ i = gridTime g k₂ - gridTime g k₁ :=
        Finset.sum_Ico_sub (fun j => gridTime g j) h12
      rw [e]
      linarith [htimeΛ k₂, tsEvent_time_nonneg g k₁]
    have hS : ∀ k ≤ n, |∑ j ∈ Finset.range k, ξ j| ≤ 2 * r₁ := by
      intro k hk
      simp only [hξ, Finset.sum_add_distrib]
      exact (abs_add_le _ _).trans (by
        have a1' := (h1 κ k hk).le
        have a2' := (h2 κ k hk).le
        linarith)
    have hξsum : ∑ i ∈ Finset.Ico k₁ k₂, ξ i ≤ 4 * r₁ := by
      rw [Finset.sum_Ico_eq_sub _ h12]
      have a := abs_le.1 (hS k₂ h2n)
      have b := abs_le.1 (hS k₁ (h12.trans h2n))
      linarith [a.2, b.1]
    have hρ0 : ∀ j, 0 ≤ ρk j := fun j =>
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hV0.le) hKF0)
        (add_nonneg (pow_nonneg (norm_nonneg _) 3) (Real.rpow_nonneg (hv j).2.2.2 _))
    have hρsum : ∑ j ∈ Finset.Ico k₁ k₂, ρk j ≤ 2 / u := by
      have h4 : ∑ j ∈ Finset.Ico k₁ k₂, ρk j ≤ ∑ j ∈ Finset.range n, ρk j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hρ0 j
        exact Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_Ico.1 hj).2 h2n)
      have h5 : ∑ j ∈ Finset.range n, ρk j ≤
          3 * V * KF * (rs * ((Fintype.card (Site L) : ℝ) + ∑ j ∈ Finset.range n, Δ j)) := by
        simp only [hρk, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsizes.2 (mul_nonneg (by positivity) hKF0)
      have h6 : (Fintype.card (Site L) : ℝ) + ∑ j ∈ Finset.range n, Δ j ≤ 2 * V := by
        have e6 : ∑ j ∈ Finset.range n, Δ j = gridTime g n := htel n
        rw [hcard, e6]
        have := (htimeΛ n).trans ((Real.log_le_self hu0.le).trans huV)
        linarith
      have h7 : 0 ≤ (Fintype.card (Site L) : ℝ) + ∑ j ∈ Finset.range n, Δ j :=
        add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => (hv j).2.2.2)
      have hM : 3 * V * KF ≤ V ^ (a₁ + 3) := by
        have h9 : KF ≤ V * V ^ a₁ := mul_le_mul_of_nonneg_right hVC1 (by positivity)
        have h10 : 3 ≤ V := by linarith
        calc 3 * V * KF ≤ V * V * (V * V ^ a₁) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h10 hV0.le) h9 hKF0
                (mul_nonneg hV0.le hV0.le)
          _ = V ^ (a₁ + 3) := by
              rw [pow_add]
              ring
      have h8 : 3 * V * KF * (rs * ((Fintype.card (Site L) : ℝ) + ∑ j ∈ Finset.range n, Δ j)) ≤
          V ^ (a₁ + 3) * (rs * (2 * V)) :=
        mul_le_mul hM (mul_le_mul_of_nonneg_left h6 hrs0.le) (mul_nonneg hrs0.le h7)
          (pow_nonneg hV0.le _)
      have e7 : V ^ (a₁ + 3) * (rs * (2 * V)) = 2 / V ^ (4 * a₁ + 4) := by
        rw [hrs, show 5 * a₁ + 8 = (a₁ + 3) + ((4 * a₁ + 4) + 1) by ring,
          pow_add V (a₁ + 3), pow_add V (4 * a₁ + 4) 1, pow_one]
        have : (V ^ (a₁ + 3) : ℝ) ≠ 0 := pow_ne_zero _ hV0.ne'
        have : (V ^ (4 * a₁ + 4) : ℝ) ≠ 0 := pow_ne_zero _ hV0.ne'
        have := hV0.ne'
        field_simp
      have h9 : 2 / V ^ (4 * a₁ + 4) ≤ 2 / u :=
        div_le_div_of_nonneg_left (by norm_num) hu0
          (huV.trans (le_self_pow₀ hV1 (by omega)))
      exact h4.trans (h5.trans (h8.trans (e7.trans_le h9)))
    have h4r : 4 * r₁ = u ^ (-(0.001 : ℝ)) / 2 := by
      rw [hr₁def]
      ring
    have hmain := mul_le_mul_of_nonneg_right hΔsum hu05.le
    linarith
  change obs k₂ ≤ obs k₁ +
    (∑ i ∈ Finset.Ico k₁ k₂, Δ i * ((lam i - 1) / lam i * Real.sqrt (Pv i / lam i))) +
      u ^ (-(0.001 : ℝ))
  linarith

/-- The integrated inequality of §18.1 along a grid: if `f_k + .01 ≤ .86ω_k` at the first node with
`ω ≥ 2`, `ω − 1` grows like `e^s`, and `log(f + .01)` moves by its drift `√(f/ω)` up to `δ`, then
`f + .01` grows at most by a universal factor. -/
theorem edgePass_close : ∃ Cp δ₀ : ℝ, 1 ≤ Cp ∧ 0 < δ₀ ∧ ∀ (n k₀ : ℕ) (s w f : ℕ → ℝ) (δ : ℝ),
    0 ≤ δ → δ ≤ δ₀ → k₀ ≤ n → Monotone s → (∀ k, s (k + 1) - s k ≤ δ₀) → (∀ k, 0 ≤ f k) →
    (∀ k, 2 ≤ w k ↔ k₀ ≤ k) → (∀ k, 1 ≤ w k) →
    (∀ k, w (k + 1) - 1 = (w k - 1) * Real.exp (s (k + 1) - s k)) →
    (f k₀ + 0.01) / w k₀ ≤ 0.86 →
    (∀ k, k₀ ≤ k → k ≤ n → Real.log (f k + 0.01) ≤ Real.log (f k₀ + 0.01) +
      (∑ i ∈ Finset.Ico k₀ k, (s (i + 1) - s i) * ((w i - 1) / w i * Real.sqrt (f i / w i))) + δ) →
      ∀ k, k₀ ≤ k → k ≤ n → f k + 0.01 ≤ Cp * (f k₀ + 0.01) := by
  refine ⟨220, 1 / 1000000, by norm_num, by norm_num, ?_⟩
  intro n k₀ s w f δ hδ0 hδ hk₀ hs hstep hf _ hw1 hrec hbase hineq k hk hkn
  set ω : ℕ → ℝ := fun j => w (k₀ + j) with hω
  set h : ℕ → ℝ := fun j => s (k₀ + j + 1) - s (k₀ + j) with hh
  set F : ℕ → ℝ := fun j => f (k₀ + j) + 0.01 with hF
  have hh0 : ∀ j, 0 ≤ h j := fun j => sub_nonneg.2 (hs (Nat.le_succ _))
  have hF0 : ∀ j, 0 < F j := fun j => by
    have := hf (k₀ + j)
    simp only [hF]
    linarith
  have hω1 : ∀ j, 1 ≤ ω j := fun j => hw1 _
  have hnext : ∀ j, ω (j + 1) - 1 = (ω j - 1) * Real.exp (h j) := fun j => hrec (k₀ + j)
  have hstep' : ∀ j, ω j + h j * (ω j - 1) ≤ ω (j + 1) := by
    intro j
    have h1 := Real.add_one_le_exp (h j)
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hω1 j))
    have h3 := hnext j
    linarith
  have hup : ∀ j, ω (j + 1) ≤ Real.exp (1 / 1000000) * ω j := by
    intro j
    have h1 : 1 ≤ Real.exp (h j) := Real.one_le_exp (hh0 j)
    have h2 : Real.exp (h j) ≤ Real.exp (1 / 1000000) := Real.exp_le_exp.2 (hstep _)
    have h3 := hnext j
    have h4 : ω (j + 1) ≤ Real.exp (h j) * ω j := by nlinarith
    exact h4.trans (mul_le_mul_of_nonneg_right h2 (by linarith [hω1 j]))
  have hF2 : ∀ i ≤ n - k₀, F i ≤ F 0 * Real.exp δ * Real.exp (∑ j ∈ Finset.range i,
      h j * (ω j - 1) / (ω j * Real.sqrt (ω j)) * Real.sqrt (F j)) := by
    intro i hi
    have h1 := hineq (k₀ + i) (Nat.le_add_right _ _) (by omega)
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h1
    have h2 : ∑ j ∈ Finset.range i, (s (k₀ + j + 1) - s (k₀ + j)) *
          ((w (k₀ + j) - 1) / w (k₀ + j) * Real.sqrt (f (k₀ + j) / w (k₀ + j))) ≤
        ∑ j ∈ Finset.range i, h j * (ω j - 1) / (ω j * Real.sqrt (ω j)) * Real.sqrt (F j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hw0 : 0 < ω j := by linarith [hω1 j]
      have hsq : Real.sqrt (f (k₀ + j) / ω j) ≤ Real.sqrt (F j) / Real.sqrt (ω j) := by
        rw [← Real.sqrt_div (hF0 j).le]
        refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hw0.le)
        simp only [hF]
        linarith
      have h3 : 0 ≤ h j * ((ω j - 1) / ω j) :=
        mul_nonneg (hh0 j) (div_nonneg (sub_nonneg.2 (hω1 j)) hw0.le)
      have h4 := mul_le_mul_of_nonneg_left hsq h3
      have hsw : Real.sqrt (ω j) ≠ 0 := (Real.sqrt_pos.2 hw0).ne'
      have e : h j * ((ω j - 1) / ω j) * (Real.sqrt (F j) / Real.sqrt (ω j)) =
          h j * (ω j - 1) / (ω j * Real.sqrt (ω j)) * Real.sqrt (F j) := by
        field_simp
      rw [e] at h4
      change h j * ((ω j - 1) / ω j * Real.sqrt (f (k₀ + j) / ω j)) ≤ _
      rw [← mul_assoc]
      exact h4
    have h5 : Real.log (F i) ≤ Real.log (F 0) + (∑ j ∈ Finset.range i,
        h j * (ω j - 1) / (ω j * Real.sqrt (ω j)) * Real.sqrt (F j)) + δ := by
      have e0 : F 0 = f k₀ + 0.01 := by simp only [hF, Nat.add_zero]
      rw [e0]
      exact h1.trans (add_le_add (add_le_add le_rfl h2) le_rfl)
    have h6 := Real.exp_le_exp.2 h5
    rw [Real.exp_add, Real.exp_add, Real.exp_log (hF0 i), Real.exp_log (hF0 0)] at h6
    refine h6.trans_eq ?_
    ring
  have hres := passDiagBase_close_numeric ω h F (1 / 1000000) δ (n - k₀) (hF0 0).le hω1 hh0
    hstep' hup (by norm_num) le_rfl hδ0 (hδ.trans (by norm_num)) (by
      simpa only [hF, hω, Nat.add_zero] using hbase) hF2 (k - k₀) (by omega)
  have e1 : k₀ + (k - k₀) = k := by omega
  simpa only [hF, e1, Nat.add_zero] using hres

/-- The passive diagonals of §18.1: outside probability `u^{−D_*}`, on the event of the rows
`‖𝒬1‖_∞ ≤ u^{−.3}` before the stop, `p_{ω,x} ≤ C_a` for every `ω ≥ 1` at every node of `[0, s₀]`. -/
theorem edge_passive (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ Cp : ℝ, 0 < Cp ∧
    ∀ Ab B₀ DS aρ : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS → 19 ≤ aρ →
    ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    ∀ Ca : ℝ, Cp ≤ Ca →
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | n < edgeStop E u γ 𝔟 c ρ m g ω ∧
      (∀ k : ℕ, k ≤ n → ∀ x,
        ‖((edgeDk E u γ ρ m g ω k).Qd *ᵥ fun _ => 1) x‖ ≤ u ^ (-(0.3 : ℝ))) ∧
      ¬ ∀ k : ℕ, k ≤ n → PassiveDiagLine (edgeDk E u γ ρ m g ω k) Ca} ≤ u ^ (-DS) := by
  obtain ⟨Kc, δ₀, hKc, hδ₀, hclose⟩ := edgePass_close
  set B : ℝ := Kc * (C + 4) with hB
  have hB4 : 4 ≤ B := by
    have : (1 : ℝ) * 4 ≤ Kc * (C + 4) :=
      mul_le_mul hKc (by linarith) (by norm_num) (by linarith)
    linarith
  refine ⟨2 * B, by linarith, fun Ab B₀ DS aρ hAb hB₀ hDS haρ => ?_⟩
  obtain ⟨Ag, u₁, htests⟩ := edgePass_tests c C (4 * B₀) (2 * B) hc hC (by linarith)
    (by linarith) Ab B₀ DS aρ hAb hB₀ hDS haρ
  obtain ⟨u₂, hbr⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨u₃, hlarge⟩ := edgeStep_large C Ab 1 hC hAb one_pos
  obtain ⟨u₄, hnum⟩ := passRun_numerics_close c (min δ₀ 1) (lt_min hδ₀ one_pos)
  refine ⟨max Ag 1, max u₁ (max u₂ (max u₃ u₄)), fun u γ 𝔟 hu L _ E m h n Ωs _ P _ g
    hlast hmesh => ?_⟩
  intro ρ Ca hCa
  classical
  simp only [max_le_iff] at hu
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hu
  obtain ⟨h1u, hcu, h03, h001, hdu⟩ := hnum u hu4
  obtain ⟨hγ, hγu, h𝔟0, h𝔟u, huAb, -, hu63, hLu, hFR⟩ := h.base
  obtain ⟨-, -, -, -, hs0Λ, -⟩ := hlarge u 𝔟 hu3 h𝔟0 h𝔟u huAb
  have hu0 : 0 < u := by linarith
  have hΛ0 : 0 ≤ Real.log u := Real.log_nonneg h1u
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  have hγ1 : γ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1u hγ.le
    linarith
  set V : ℝ := (L : ℝ) ^ 2 with hV
  have hV1 : 1 ≤ V := tsEvent_V1
  have hV0 : 0 < V := by linarith
  have huV : u ≤ V := by
    have h1 : u ≤ u ^ 63 := le_self_pow₀ h1u (by norm_num)
    have h2 : γ * V ≤ V := mul_le_of_le_one_left (sq_nonneg _) hγ1
    linarith
  have hVu : V ≤ u ^ (2 * B₀ + 2) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg L) hLu 2
    rw [← Real.rpow_natCast (u ^ (B₀ + 1)) 2, ← Real.rpow_mul hu0.le] at h1
    refine h1.trans_eq ?_
    congr 1
    push_cast
    ring
  have htimeΛ : ∀ k, gridTime g k ≤ Real.log u := fun k =>
    ((tsEvent_time_le g k).trans_eq hlast).trans hs0Λ
  have hmeshAg : g.MeshCond ((L : ℝ) ^ 2) Ag :=
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
  have hmeshd : g.mesh ≤ min δ₀ 1 := by
    have h1 : g.mesh ≤ V ^ (-(1 : ℝ)) :=
      le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_right _ _)))
    rw [Real.rpow_neg_one] at h1
    have h2 : V⁻¹ ≤ u⁻¹ := inv_anti₀ hu0 huV
    have h3 : u⁻¹ ≤ min δ₀ 1 := by
      have := inv_anti₀ (one_div_pos.2 (lt_min hδ₀ one_pos)) hdu
      rwa [one_div, inv_inv] at this
    exact h1.trans (h2.trans h3)
  have hΔd : ∀ j, gridTime g (j + 1) - gridTime g j ≤ min δ₀ 1 := by
    intro j
    by_cases hj : j < n
    · have e : gridTime g (j + 1) - gridTime g j =
          g.time (Fin.succ ⟨j, hj⟩) - g.time (Fin.castSucc ⟨j, hj⟩) := gridTime_succ_sub g ⟨j, hj⟩
      rw [e]
      exact (le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
        (Finite.bddAbove_range _) ⟨j, hj⟩).trans hmeshd
    · have e : gridTime g (j + 1) = gridTime g j := by
        simp only [gridTime]
        congr 2
        omega
      rw [e, sub_self]
      exact (lt_min hδ₀ one_pos).le
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  refine le_trans (measureReal_mono (μ := gridMeasure P) ?_)
    (htests u γ 𝔟 hu1 L E m h n Ωs P g hlast hmeshAg)
  rintro ω ⟨hstop, hrows, hbad⟩
  refine ⟨hstop, fun htest => hbad ?_⟩
  suffices H : ∀ k, k ≤ n → PassiveDiagLine (edgeDk E u γ ρ m g ω k) (2 * B) from
    fun k hk w hw x => (H k hk w hw x).trans hCa
  have hall : ∀ k ≤ n, EdgeNode E u γ 𝔟 c ρ m g ω k := fun k hk =>
    (edgeStop_lt_iff E u γ 𝔟 c ρ m g ω n le_rfl).1 hstop k hk
  have hmar : ∀ i ≤ n, comparisonNode_margin E u γ c m (gridX g γ i ω, gridTime g i)
      ((rootPath E γ ρ m g ω i).getD 0) := fun i hi => (hall i hi).1.2
  have hRS : ∀ i ≤ n, RootState (edgeDk E u γ ρ m g ω i) := fun i hi =>
    edgeNode_rootState hu0 hγ hY (gridX g γ i ω, gridTime g i) _ (hmar i hi)
  have hy : ∀ i ≤ n, ∀ z, 1 / 2 ≤ (edgeDk E u γ ρ m g ω i).y z := fun i hi z => by
    obtain ⟨-, -, -, hy, -⟩ := hbr u γ 𝔟 hu2 L E m h (gridX g γ i ω, gridTime g i)
      ((rootPath E γ ρ m g ω i).getD 0) (tsEvent_time_nonneg g i) (htimeΛ i) (hmar i hi)
    exact (hy z).1
  have hd0 : edgeDk E u γ ρ m g ω 0 = clData E u γ m.im (0, 0) (fun _ => m) := by
    obtain ⟨-, hνp, -⟩ := hbr u γ 𝔟 hu2 L E m h ((0 : Site L → ℝ), 0) (fun _ => m) le_rfl
      hΛ0 (edgeDefs_margin_zero hu0 hγ hγ1 hFR)
    exact passRun_zero E u γ ρ m g ω hνp
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk w hw x
    have hRSk := hRS k hk
    set d := edgeDk E u γ ρ m g ω k with hd
    obtain ⟨R, hR, hCeq, ha, hp1⟩ := passDiagNode_rootState d hRSk
    have hβ : 0 < d.β := hRSk.1
    have hlow : (2 : ℝ) ^ (-⌈4 * B₀ * Real.log u⌉) ≤ d.β :=
      passRun_low hc h.free.im_ge hB₀ h1u hcu hγ hu63 hVu (htimeΛ k)
    have hmass : d.m * d.mass x = d.β * d.y x ^ 2 := by
      have hm0 : d.m ≠ 0 := hRSk.2.1.ne'
      simp only [RespData.mass, RespData.h]
      field_simp
    have hQ : 1 / ((1 + (2 : ℝ) ^ ((0 : ℤ) + 1) / d.β) * (d.m * d.mass x)) ≤ 2 := by
      have hyx : 1 / 2 ≤ d.y x := hy k hk x
      have e : (1 + (2 : ℝ) ^ ((0 : ℤ) + 1) / d.β) * (d.m * d.mass x) =
          (d.β + 2) * d.y x ^ 2 := by
        rw [hmass, zero_add, zpow_one]
        field_simp
      have h1 : 1 / 2 ≤ (d.β + 2) * d.y x ^ 2 := by
        have h2 : (1 / 2 : ℝ) ^ 2 ≤ d.y x ^ 2 := pow_le_pow_left₀ (by norm_num) hyx 2
        have h3 := mul_le_mul (show (2 : ℝ) ≤ d.β + 2 by linarith) h2 (by norm_num)
          (by linarith)
        linarith
      rw [e, div_le_iff₀ (by linarith)]
      linarith
    have hgrid : ∀ e : ℤ, -⌈4 * B₀ * Real.log u⌉ ≤ e → e ≤ 0 →
        (passiveN d.C (1 + (2 : ℝ) ^ e / d.β) x x).re / (d.m * d.mass x) ≤ B := by
      intro e he0 he1
      set v : ℝ := (2 : ℝ) ^ e with hv
      have hv0 : 0 < v := zpow_pos two_pos e
      have hv1 : v ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two he1
      set wsq : ℕ → ℝ := fun i => 1 + v / (m.im ^ 2 * remVar γ (gridTime g i)) with hwsq
      have hden : ∀ i, 0 < m.im ^ 2 * remVar γ (gridTime g i) := fun i =>
        mul_pos (pow_pos hY 2) (mul_pos hγ (Real.exp_pos _))
      have hw1 : ∀ i, 1 ≤ wsq i := fun i => by
        have := div_nonneg hv0.le (hden i).le
        simp only [hwsq]
        linarith
      change (passiveN d.C (wsq k) x x).re / (d.m * d.mass x) ≤ B
      by_cases hlt : wsq k < 2
      · exact (edgePass_small d hRSk (wsq k) (hw1 k) hlt.le x).trans (by linarith)
      have hex : ∃ i, 2 ≤ wsq i := ⟨k, not_lt.1 hlt⟩
      set k₀ : ℕ := Nat.find hex with hk₀def
      have hk₀ : k₀ ≤ k := Nat.find_le (not_lt.1 hlt)
      have hmono : Monotone wsq := by
        intro i j hij
        have h1 : remVar γ (gridTime g j) ≤ remVar γ (gridTime g i) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (neg_le_neg (tsEvent_time_mono g hij))) hγ.le
        have h2 := div_le_div_of_nonneg_left hv0.le (hden j)
          (mul_le_mul_of_nonneg_left h1 (sq_nonneg m.im))
        simp only [hwsq]
        linarith
      have hiff : ∀ i, 2 ≤ wsq i ↔ k₀ ≤ i := fun i =>
        ⟨fun hi => Nat.find_le hi, fun hi => (Nat.find_spec hex).trans (hmono hi)⟩
      have hrec : ∀ i, wsq (i + 1) - 1 =
          (wsq i - 1) * Real.exp (gridTime g (i + 1) - gridTime g i) := by
        intro i
        have hY' := hY.ne'
        have hγ' := hγ.ne'
        simp only [hwsq, remVar, add_sub_cancel_left]
        rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]
        have h1 := (Real.exp_pos (gridTime g i)).ne'
        have h2 := (Real.exp_pos (gridTime g (i + 1))).ne'
        field_simp
      set p : ℕ → Site L → ℝ := fun i z =>
        (passiveN (edgeDk E u γ ρ m g ω i).C (wsq i) z z).re /
          ((edgeDk E u γ ρ m g ω i).m * (edgeDk E u γ ρ m g ω i).mass z) with hp
      set f : ℕ → ℝ := fun i =>
        if i ≤ k then Finset.univ.sup' Finset.univ_nonempty (p i) else 0 with hf
      have hobs : ∀ i ≤ k, ∀ z,
          (passDiagCaps_obs v (edgeDk E u γ ρ m g ω i) z z).re = Real.log (p i z + 0.01) ∧
            0 ≤ p i z := by
        intro i hi z
        have h1 := passDiagPath_obs_root (edgeDk E u γ ρ m g ω i) (hRS i (hi.trans hk)) hv0.le z
        refine ⟨?_, h1.2⟩
        rw [h1.1, Complex.ofReal_re]
        rfl
      have hfeq : ∀ i ≤ k, f i = Finset.univ.sup' Finset.univ_nonempty (p i) := fun i hi => by
        simp only [hf]
        exact ite_eq_left hi
      have hpf : ∀ i ≤ k, ∀ z, p i z ≤ f i := fun i hi z => by
        rw [hfeq i hi]
        exact Finset.le_sup' (p i) (Finset.mem_univ z)
      have hfmax : ∀ i ≤ k, ∃ z, f i = p i z := fun i hi => by
        obtain ⟨z, -, hz⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (p i)
        exact ⟨z, (hfeq i hi).trans hz⟩
      have hf0 : ∀ i, 0 ≤ f i := fun i => by
        by_cases hi : i ≤ k
        · exact (hobs i hi 0).2.trans (hpf i hi 0)
        · simp only [hf, ite_eq_right hi, le_refl]
      have hpas : ∀ i < k, PassiveDiagLine (edgeDk E u γ ρ m g ω i) (2 * B) := fun i hi =>
        ih i hi (hi.le.trans hk)
      have hbase : (f k₀ + 0.01) / wsq k₀ ≤ 0.86 := by
        obtain ⟨z, hz⟩ := hfmax k₀ hk₀
        have h1 := edgePass_base (edgeDk E u γ ρ m g ω k₀) (hRS k₀ (hk₀.trans hk))
          (hrows k₀ (hk₀.trans hk)) (wsq k₀) ((hiff k₀).2 le_rfl) z
        rw [hz]
        refine h1.trans ?_
        linarith
      have hineq : ∀ j, k₀ ≤ j → j ≤ k → Real.log (f j + 0.01) ≤ Real.log (f k₀ + 0.01) +
          (∑ i ∈ Finset.Ico k₀ j, (gridTime g (i + 1) - gridTime g i) *
            ((wsq i - 1) / wsq i * Real.sqrt (f i / wsq i))) + u ^ (-(0.001 : ℝ)) := by
        intro j h0j hjk
        obtain ⟨z, hz⟩ := hfmax j hjk
        have ht := htest e he0 he1 k₀ j h0j (hjk.trans hk)
          (fun i hi w' hw' x' => (hpas i (lt_of_lt_of_le hi hjk) w' hw' x').trans (by linarith))
          f (fun i hi => by
            have hik : i < k := lt_of_lt_of_le hi hjk
            refine ⟨?_, fun z => hpf i hik.le z⟩
            rw [hfeq i hik.le]
            exact Finset.sup'_le _ _ fun z _ =>
              (hpas i hik (wsq i) (hw1 i) z).trans (by linarith)) z
        have e1 := (hobs j hjk z).1
        have e2 := (hobs k₀ hk₀ z).1
        rw [e1, e2, ← hz] at ht
        have h3 : Real.log (p k₀ z + 0.01) ≤ Real.log (f k₀ + 0.01) := by
          have h4 := (hobs k₀ hk₀ z).2
          have h5 := hpf k₀ hk₀ z
          exact Real.log_le_log (by linarith) (by linarith)
        exact ht.trans (add_le_add (add_le_add h3 le_rfl) le_rfl)
      have hcl := hclose k k₀ (fun i => gridTime g i) wsq f (u ^ (-(0.001 : ℝ)))
        (Real.rpow_nonneg hu0.le _) (h001.trans (min_le_left _ _)) hk₀
        (fun i j hij => tsEvent_time_mono g hij)
        (fun i => (hΔd i).trans (min_le_left _ _)) hf0 hiff hw1 hrec hbase hineq k hk₀ le_rfl
      have hstart : f k₀ + 0.01 ≤ C + 4 := by
        rcases Nat.eq_zero_or_pos k₀ with h0 | h0
        · have h1 : f k₀ ≤ C := by
            rw [h0, hfeq 0 (Nat.zero_le _)]
            refine Finset.sup'_le _ _ fun z _ => ?_
            have h2 := edgeStart_passive hc hu0 h (wsq 0) (hw1 0) z
            rw [← hd0] at h2
            exact h2
          linarith
        · obtain ⟨j, hj⟩ : ∃ j, k₀ = j + 1 := ⟨k₀ - 1, by omega⟩
          have h1 : wsq j < 2 := by
            refine not_le.1 fun hcon => ?_
            have := (hiff j).1 hcon
            omega
          have h2 : Real.exp (gridTime g (j + 1) - gridTime g j) ≤ Real.exp 1 :=
            Real.exp_le_exp.2 ((hΔd j).trans (min_le_right _ _))
          have h3 : wsq (j + 1) - 1 ≤ 1 * Real.exp 1 := by
            rw [hrec j]
            exact mul_le_mul (by linarith) h2 (Real.exp_pos _).le zero_le_one
          have h4 := Real.exp_one_lt_d9
          have h5 : wsq k₀ ≤ 4 := by
            rw [hj]
            linarith
          have h6 := (div_le_iff₀ (by linarith [hw1 k₀])).1 hbase
          linarith
      have h7 : p k x ≤ f k := hpf k le_rfl x
      have h8 : Kc * (f k₀ + 0.01) ≤ B :=
        mul_le_mul_of_nonneg_left hstart (by linarith)
      change p k x ≤ B
      linarith
    refine (passDiagBase_all_widths R hR d.C hCeq (fun z => d.m * d.mass z) x (ha x) (hp1 x)
      d.β B 2 (-⌈4 * B₀ * Real.log u⌉) 0 hβ hlow hgrid hQ hw).trans ?_
    exact max_le (max_le (by linarith) le_rfl) (by linarith)

end AndersonEdge
