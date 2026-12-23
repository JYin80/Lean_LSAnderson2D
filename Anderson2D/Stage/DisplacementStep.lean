module

public import Anderson2D.Stage.BaseExpand

/-!
# The grid step of the displacement moments

The displacement moments of (14.10) [wa:displacement] in §14.4 of Proposition 8 [wa:prop], for a
frozen length factor `R`, and the second-order expansion of their diagonal observable over one
grid step of a real symmetric base `H₀ + diag Z`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The displacement moment `V_j(x) = ∑_z (𝒫^j)_xz r_xz^{400}` of §14.4, `r = ρ/R`. -/
def displacementDrift_V (R : ℝ) (j : ℕ) (d : RespData l) (x : Site l) : ℝ :=
  ∑ z, (pKer d ^ j) x z * rDist d R x z ^ (400 : ℕ)

/-- `V_j` as a diagonal matrix observable of the state. -/
def displacementDrift_obs (R : ℝ) (j : ℕ) : RespData l → Matrix (Site l) (Site l) ℂ :=
  fun d => diagonal fun x => ((displacementDrift_V R j d x : ℝ) : ℂ)

/-! ### Caps of the derivatives of order `0` to `3` -/

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Functions equal on the open set have the same caps. -/
private theorem dsp_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A continuous linear map of norm at most `1` keeps the cap. -/
private theorem dsp_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hL : ∀ v, ‖L v‖ ≤ ‖v‖) :
    branchStep_cap U (fun q => L (f q)) T := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  have hL1 : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact hL v
  refine ⟨hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  have h := mul_le_mul hL1 (hfb q hq j hj) (norm_nonneg _) zero_le_one
  rwa [one_mul] at h

/-- The cap of a sum. -/
private theorem dsp_cap_add {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q + g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  rw [show (fun q => f q + g q) = f + g from rfl, iteratedFDeriv_add_apply h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

/-- The cap of a finite sum. -/
private theorem dsp_cap_sum {ι : Type*} {U : Set E'} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E' → F'} {T : ℝ} (hf : ∀ i ∈ s, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i ∈ s, f i q) (s.card * T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using be_cap_const (U := U) (c := (0 : F')) (T := 0) (by simp)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := dsp_cap_add hU h1 h2
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine be_cap_mono h3 (le_of_eq ?_)
    push_cast
    ring

/-- The derivatives of order `≤ 3` of `t ↦ t⁻¹` on `[δ, ∞)` are at most `6δ⁻⁴`. -/
private theorem dsp_inv_derivs {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : δ ≤ t) {i : ℕ}
    (hi : i ≤ 3) :
    ‖iteratedFDerivWithin ℝ i (fun t : ℝ => t⁻¹) (Set.Ici δ) t‖ ≤ 6 * δ⁻¹ ^ 4 := by
  have ht0 : 0 < t := lt_of_lt_of_le hδ ht
  have hca : ContDiffAt ℝ i (fun t : ℝ => t⁻¹) t := contDiffAt_inv ℝ ht0.ne'
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici δ) hca ht,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  have h := iter_deriv_inv (𝕜 := ℝ) i t
  rw [show (fun t : ℝ => t⁻¹) = Inv.inv from rfl, h]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast,
    Real.norm_eq_abs, abs_of_pos (zpow_pos ht0 _)]
  have hf : (i.factorial : ℝ) ≤ 6 := by
    have : i.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hi
    exact_mod_cast this.trans (by decide)
  have hz : t ^ (-1 - i : ℤ) ≤ δ⁻¹ ^ 4 := by
    have e : t ^ (-1 - i : ℤ) = (t ^ (i + 1))⁻¹ := by
      rw [show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast]
    rw [e]
    have h1 : δ ^ (i + 1) ≤ t ^ (i + 1) := pow_le_pow_left₀ hδ.le ht _
    have h2 : (t ^ (i + 1))⁻¹ ≤ (δ ^ (i + 1))⁻¹ := inv_anti₀ (by positivity) h1
    have h3 : (δ ^ (i + 1))⁻¹ = δ⁻¹ ^ (i + 1) := by rw [inv_pow]
    have h4 : δ⁻¹ ^ (i + 1) ≤ δ⁻¹ ^ 4 :=
      pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩) (by omega)
    linarith
  have hz0 : 0 ≤ t ^ (-1 - i : ℤ) := (zpow_pos ht0 _).le
  calc (i.factorial : ℝ) * t ^ (-1 - i : ℤ) ≤ 6 * δ⁻¹ ^ 4 :=
        mul_le_mul hf hz hz0 (by norm_num)

/-- The cap of the inverse of a real function bounded below by `δ ∈ (0, 1]`. -/
private theorem dsp_cap_inv {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T δ : ℝ}
    (hf : branchStep_cap U f T) (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlow : ∀ q ∈ U, δ ≤ f q) :
    branchStep_cap U (fun q => (f q)⁻¹) (36 * T ^ 3 * δ⁻¹ ^ 4) := by
  have hne : ∀ q ∈ U, f q ≠ 0 := fun q hq => (lt_of_lt_of_le hδ (hlow q hq)).ne'
  have hc : ContDiffOn ℝ 3 (fun q => (f q)⁻¹) U := hf.2.1.inv hne
  have hK0 : 0 ≤ 36 * T ^ 3 * δ⁻¹ ^ 4 := by positivity
  refine ⟨hK0, hc, fun q hq j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hU hq]
  have hg : ContDiffOn ℝ 3 (fun t : ℝ => t⁻¹) (Set.Ici δ) := fun t ht =>
    (contDiffAt_inv ℝ (lt_of_lt_of_le hδ ht).ne').contDiffWithinAt
  have hst : Set.MapsTo f U (Set.Ici δ) := fun q hq => hlow q hq
  have h := norm_iteratedFDerivWithin_comp_le (g := fun t : ℝ => t⁻¹) (f := f) (n := j) (s := U)
    (t := Set.Ici δ) (x := q) (N := 3) hg hf.2.1 (by exact_mod_cast hj) (uniqueDiffOn_Ici δ)
    hU.uniqueDiffOn hst hq (C := 6 * δ⁻¹ ^ 4) (D := T)
    (fun i hi => dsp_inv_derivs hδ hδ1 (hlow q hq) (hi.trans hj))
    (fun i hi1 hij => by
      rw [iteratedFDerivWithin_of_isOpen i hU hq]
      refine (hf.2.2 q hq i (hij.trans hj)).trans ?_
      exact le_self_pow₀ hT (by omega))
  refine h.trans ?_
  have hfac : (j.factorial : ℝ) ≤ 6 := by
    have : j.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hj
    exact_mod_cast this.trans (by decide)
  have hTj : T ^ j ≤ T ^ 3 := pow_le_pow_right₀ hT hj
  have hC0 : 0 ≤ 6 * δ⁻¹ ^ 4 := by positivity
  calc (j.factorial : ℝ) * (6 * δ⁻¹ ^ 4) * T ^ j ≤ 6 * (6 * δ⁻¹ ^ 4) * T ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac hC0) hTj (by positivity) (by positivity)
    _ = 36 * T ^ 3 * δ⁻¹ ^ 4 := by ring

/-- The cap of a power of a real function. -/
private theorem dsp_cap_pow {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T : ℝ}
    (hf : branchStep_cap U f T) (n : ℕ) : branchStep_cap U (fun q => f q ^ n) ((8 * T) ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact be_cap_const (by rw [norm_one])
  | succ n ih =>
    have h := be_cap_mul hU ih hf
    refine dsp_cap_congr hU (be_cap_mono h (le_of_eq (by ring))) fun q _ => ?_
    rw [pow_succ]

end Caps

/-! ### Caps of the powers of a transition matrix -/

section Powers

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The entries of `P^k` have caps `(8NK)^k` when those of `P` have caps `K`. -/
private theorem dsp_cap_mpow {U : Set E'} (hU : IsOpen U) {Pr : E' → Site l → Site l → ℝ}
    {K : ℝ} (hK : ∀ a b, branchStep_cap U (fun q => ((Pr q a b : ℝ) : ℂ)) K) (k : ℕ)
    (a b : Site l) :
    branchStep_cap U (fun q => ((((of (Pr q)) ^ k) a b : ℝ) : ℂ))
      ((8 * (Fintype.card (Site l) : ℝ) * K) ^ k) := by
  induction k generalizing b with
  | zero =>
    have h : branchStep_cap U (fun _ : E' => (((if a = b then 1 else 0 : ℝ)) : ℂ)) 1 :=
      be_cap_const (by split_ifs <;> simp)
    rw [pow_zero]
    refine dsp_cap_congr hU h fun q _ => ?_
    rw [pow_zero, Matrix.one_apply]
  | succ k ih =>
    have h1 : ∀ y ∈ (Finset.univ : Finset (Site l)), branchStep_cap U
        (fun q => ((((of (Pr q)) ^ k) a y : ℝ) : ℂ) * ((Pr q y b : ℝ) : ℂ))
        (8 * (8 * (Fintype.card (Site l) : ℝ) * K) ^ k * K) :=
      fun y _ => be_cap_mul hU (ih y) (hK y b)
    have h2 := dsp_cap_sum hU Finset.univ h1
    refine dsp_cap_congr hU (be_cap_mono h2 (le_of_eq ?_)) fun q _ => ?_
    · rw [Finset.card_univ, pow_succ]
      ring
    · rw [pow_succ, Matrix.mul_apply]
      push_cast
      rfl

end Powers

/-! ### The expansion of one entry over a grid step -/

section Expand

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
private theorem dsp_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-x)
  have h4 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, sq_nonneg (x ^ 2)]

/-- The step variance `β_s − β_{s'}` against `β_sΔs`, `β_s = γe^{−s}`. -/
private theorem dsp_var (γ : ℝ) {s s' : ℝ} (hs : s ≤ s') (hγ : 0 ≤ γ) :
    |(remVar γ s - remVar γ s') - remVar γ s * (s' - s)| ≤ remVar γ s * (s' - s) ^ 2 / 2 := by
  have hΔ0 : 0 ≤ s' - s := sub_nonneg.mpr hs
  have hβ : 0 ≤ remVar γ s := mul_nonneg hγ (Real.exp_pos _).le
  have hv : remVar γ s - remVar γ s' = remVar γ s * (1 - Real.exp (-(s' - s))) := by
    simp only [remVar]
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have h1 : -(s' - s) + 1 ≤ Real.exp (-(s' - s)) := Real.add_one_le_exp _
  have h2 := dsp_exp_neg_le hΔ0
  rw [hv, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 hβ]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_nonneg hβ (sq_nonneg (s' - s))]

/-- A bilinear form at `c` in coordinates: `D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
private theorem dsp_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℂ) (c : Site l → ℝ) :
    D c c = ∑ y, ∑ y', (c y : ℂ) * (c y' : ℂ) * D (Pi.single y 1) (Pi.single y' 1) := by
  have hc : c = ∑ y, c y • (Pi.single y 1 : Site l → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    refine Finset.sum_congr rfl fun y _ => ?_
    ext x
    simp [Pi.single_apply]
  conv_lhs => rw [hc]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- Second-order expansion of one entry of `F` over a step `p → p'` inside a convex open set on
which the entry is `C³` with second and third derivatives at most `K`. -/
private theorem dsp_expand {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {W : Set ((Site l → ℝ) × ℝ)} {p p' : (Site l → ℝ) × ℝ} {γ K K' : ℝ} (hγ : 0 ≤ γ)
    (hWo : IsOpen W) (hWc : Convex ℝ W) (hpW : p ∈ W) (hp'W : p' ∈ W) (hs : p.2 ≤ p'.2)
    (hs1 : p'.2 - p.2 ≤ 1) (a b : Site l) (hFd : ContDiffOn ℝ 3 (fun q => F q a b) W)
    (hFb : ∀ r ∈ W, ‖iteratedFDeriv ℝ 2 (fun q => F q a b) r‖ ≤ K ∧
      ‖iteratedFDeriv ℝ 3 (fun q => F q a b) r‖ ≤ K)
    (hK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * K ≤ K') :
    ‖F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * genM γ F p a b -
        (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin F p y a b) -
        ((1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p a b *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
          (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * (comparisonStep_quad F p a b).trace)‖ ≤
      K' * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) := by
  have hv := dsp_var γ hs hγ
  have ht := branch_step_taylor (X := fun q => F q a b) (W := W) (p := p) (q := p') (γ := γ)
    (K := K) (v := remVar γ p.2 - remVar γ p'.2) hWo hWc hFd hpW hp'W hFb hγ
    (sub_nonneg.mpr hs) hs1 hv
  set dZ : Site l → ℂ := fun y => ((p'.1 y - p.1 y : ℝ) : ℂ) with hdZ
  have e4 : fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) =
      ∑ y, dZ y * comparisonStep_lin F p y a b := by
    conv_lhs => rw [← Finset.univ_sum_single (p'.1 - p.1)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y ((p'.1 - p.1) y) = (p'.1 y - p.1 y) • (Pi.single y 1 : Site l → ℝ) by
      ext x; simp [Pi.single_apply], map_smul, Complex.real_smul]
    rfl
  have e5 : iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => p'.1 - p.1) =
      dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ) := by
    rw [iteratedFDeriv_two_apply, dsp_bilin]
    simp only [dotProduct, mulVec, Finset.mul_sum, comparisonStep_quad, of_apply,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dZ]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    simp only [Pi.sub_apply]
    push_cast
    ring
  have e6 : (comparisonStep_quad F p a b).trace = ∑ y, iteratedFDeriv ℝ 2
      (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1) := by
    simp only [Matrix.trace, Matrix.diag, comparisonStep_quad, of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  have e3 : genM γ F p a b = gen γ (fun q => F q a b) p := rfl
  have hR : 0 ≤ ‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ) := by
    have := Real.rpow_nonneg (sub_nonneg.mpr hs) (3 / 2 : ℝ)
    positivity
  rw [e3, ← e4, e6]
  rw [e5] at ht
  have key : F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * gen γ (fun q => F q a b) p -
      fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) -
      ((1 / 2 : ℂ) * (dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ)) -
        (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * ∑ y, iteratedFDeriv ℝ 2
          (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1)) =
      F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * gen γ (fun q => F q a b) p -
        fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) -
        (1 / 2 : ℂ) * (dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ) -
          ((remVar γ p.2 - remVar γ p'.2 : ℝ) : ℂ) * ∑ y, iteratedFDeriv ℝ 2
            (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1)) := by
    push_cast
    ring
  rw [key]
  exact ht.trans (mul_le_mul_of_nonneg_right hK hR)

end Expand

/-! ### The data along the step -/

/-- `𝒫_ab = β|G_ab|² y_b/y_a` when `𝔪`, `β`, `y_a` and `y_b` are positive. -/
private theorem dsp_P_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (a b : Site l)
    (ha : 0 < d.y a) (hb : 0 < d.y b) :
    d.P a b = d.β * ‖d.G a b‖ ^ 2 * d.y b * (d.y a)⁻¹ := by
  have hC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * ‖d.G a b‖ ^ 2 * d.y b := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  rw [RespData.P, RespData.D, hC, RespData.mass, RespData.mass, RespData.h]
  have := hm.ne'
  have := hβ.ne'
  have := ha.ne'
  have := hb.ne'
  field_simp

/-- The caps of `𝒫` of the base data along a branch. -/
private theorem dsp_cap_P {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (h : BaseExpand_Prim H0 E γ ν U V T) {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (a b : Site l) :
    branchStep_cap U (fun q => (((baseData H0 E γ Y q (ν q)).P a b : ℝ) : ℂ))
      (4718592 * T ^ 9) := by
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hδ : 0 < (2 * V)⁻¹ := by positivity
  have hδ1 : (2 * V)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have him : ∀ x, branchStep_cap U (fun q => (ν q x).im) T := fun x =>
    dsp_cap_clm h.isOpen (h.cap_nu x) Complex.imCLM fun z => by
      rw [Complex.imCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm z
  have hrec : branchStep_cap U (fun q => ((ν q a).im)⁻¹) (576 * T ^ 5) := by
    have := dsp_cap_inv h.isOpen (him a) hT1 hδ hδ1 (fun q hq => (h.field q hq a).2)
    refine be_cap_mono this ?_
    rw [inv_inv]
    have h4 : (2 * V) ^ 4 ≤ 16 * T ^ 2 := by
      have e : (2 * V) ^ 4 = 16 * (V ^ 2) ^ 2 := by ring
      have : (V ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) h.sq_le 2
      rw [e]
      linarith
    calc 36 * T ^ 3 * (2 * V) ^ 4 ≤ 36 * T ^ 3 * (16 * T ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 576 * T ^ 5 := by ring
  have hreal : ∀ {f : (Site l → ℝ) × ℝ → ℝ} {K : ℝ}, branchStep_cap U f K →
      branchStep_cap U (fun q => ((f q : ℝ) : ℂ)) K := fun {f K} hf =>
    dsp_cap_clm h.isOpen hf Complex.ofRealCLM fun z => by
      rw [Complex.ofRealCLM_apply, Complex.norm_real]
  have hc := be_cap_mul h.isOpen (be_cap_mul h.isOpen (be_obs_pNat h hY a b) (hreal (him b)))
    (hreal hrec)
  refine dsp_cap_congr h.isOpen (be_cap_mono hc (le_of_eq (by ring))) fun q hq => ?_
  have hy : ∀ x, (baseData H0 E γ Y q (ν q)).y x = (ν q x).im / Y := fun x => by
    change (ν q x / (Y : ℂ)).im = _
    rw [Complex.div_ofReal_im]
  have hy0 : ∀ x, 0 < (ν q x).im := fun x => lt_of_lt_of_le hδ (h.field q hq x).2
  have hm : 0 < (baseData H0 E γ Y q (ν q)).m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < (baseData H0 E γ Y q (ν q)).β := by
    change 0 < Y ^ 2 * remVar γ q.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  have hP := dsp_P_eq (baseData H0 E γ Y q (ν q)) hm hβ a b
    (by rw [hy]; exact div_pos (hy0 a) hY) (by rw [hy]; exact div_pos (hy0 b) hY)
  rw [hP, hy, hy]
  simp only [pNat, of_apply]
  have h1 := (hy0 a).ne'
  have h2 : (ν q b).im / Y * ((ν q a).im / Y)⁻¹ = (ν q b).im * ((ν q a).im)⁻¹ := by
    field_simp
  have h3 : (baseData H0 E γ Y q (ν q)).β * ‖(baseData H0 E γ Y q (ν q)).G a b‖ ^ 2 *
      ((ν q b).im / Y) * ((ν q a).im / Y)⁻¹ =
      (baseData H0 E γ Y q (ν q)).β * ‖(baseData H0 E γ Y q (ν q)).G a b‖ ^ 2 *
        (ν q b).im * ((ν q a).im)⁻¹ := by
    rw [mul_assoc, h2, ← mul_assoc]
  rw [h3]
  push_cast
  ring

/-! ### The grid step -/

/-- The grid step of `V_j`, `j ≤ J`, at frozen `R ≥ 1` (§14.4, the form of the grid expansion of
the tracked observables of the base step): it moves by `Δs·gen + ΔZ·∂ + ½ΔZᵀHΔZ − (v/2)tr H` up to
`C₁V^{A₁}(‖ΔZ‖³ + Δs^{3/2})`. -/
theorem displacementDrift_step (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (J : ℕ) : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y V ρ R : ℝ)
      (p p' : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ),
    RealSym H0 → 0 < γ → 0 < Y → V⁻¹ ≤ γ → γ ≤ V → V⁻¹ ≤ Y → Y ≤ V → 1 ≤ R →
    (l : ℝ) ^ 2 ≤ V → (remVar γ p.2)⁻¹ ≤ V →
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ →
    InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) C₀ →
    FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V →
    0 < ρ → ρ ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) → p.2 ≤ p'.2 →
    ‖p'.1 - p.1‖ + (p'.2 - p.2) < 1 / C₁ * V ^ (-A₁) * ρ →
    ∀ j ≤ J, ∀ x : Site l,
      let F := baseObsFn H0 E γ Y ρ (displacementDrift_obs R j) ν₀
      let H := comparisonStep_quad F p x x
      let dZ : Site l → ℂ := fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)
      ‖F p' x x - F p x x - ((p'.2 - p.2 : ℝ) : ℂ) * genM γ F p x x -
          (∑ y, dZ y * comparisonStep_lin F p y x x) -
          ((1 / 2 : ℂ) * (dZ ⬝ᵥ (H *ᵥ dZ)) -
            (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * H.trace)‖ ≤
        C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := baseStep_branch C₀ hC₀
  obtain ⟨K0, hK0def⟩ : ∃ K0 : ℝ, K0 = 64 * (8 * 4718592) ^ J * 8 ^ 200 := ⟨_, rfl⟩
  have hK00 : 0 ≤ K0 := by rw [hK0def]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 10 * J + 1401 := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 3 * K0 * (Cd + 16) ^ M + 1000 * C₀ + 1 := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 3 + (A + 2) * M + 18 := ⟨_, rfl⟩
  have hKM : 0 ≤ 3 * K0 * (Cd + 16) ^ M :=
    mul_nonneg (mul_nonneg (by norm_num) hK00) (pow_nonneg (by linarith) M)
  have hC₁a : 1000 * C₀ ≤ C₁ := by linarith
  have hC₁c : 3 * K0 * (Cd + 16) ^ M ≤ C₁ := by linarith
  have hC₁1 : 1 ≤ C₁ := by linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hAM : 0 ≤ (A + 2) * M := mul_nonneg (by linarith) hM0
  have hA₁a : 18 ≤ A₁ := by linarith
  have hA₁c : 3 + (A + 2) * M ≤ A₁ := by linarith
  refine ⟨C₁, A₁, hC₁1, by linarith, ?_⟩
  intro l _ H0 E γ Y V ρ R p p' ν₀ hH hγ hY hVγ hγV hVY hYV hR hlV hβV hroot hinv hcap hρ hρle
    hs hball j hj x F H dZ
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hlV' : (l : ℝ) ≤ V := le_trans (le_self_pow₀ hl1 two_ne_zero) hlV
  have hV1 : 1 ≤ V := hl1.trans hlV'
  have hV0 : 0 < V := by linarith
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  have hN : (Fintype.card (Site l) : ℝ) ≤ V := hcard ▸ hlV
  have hN0 : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  -- radii
  have hr1 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) ≤ 1 / 1000 := by
    have h1 : 1 / (1000 * C₀) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
    calc _ ≤ 1 / 1000 * 1 := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 / 1000 := mul_one _
  have hρ1 : ρ ≤ 1 / 1000 := hρle.trans hr1
  have hρV : ρ ≤ V⁻¹ := by
    refine hρle.trans ?_
    have h1 : 1 / (1000 * C₀) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2 : V ^ (-18 : ℝ) ≤ V⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    calc _ ≤ 1 * V⁻¹ := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = V⁻¹ := one_mul _
  -- the continuation branch
  obtain ⟨hbranch, hpU, -, hstepU, -, hderU⟩ :=
    hbr l H0 E γ V ρ p ν₀ hH hγ hlV hβV hroot hinv hcap hρ hρle
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
    1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ} with hU
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (baseStep H0 E γ ρ q ν₀).getD 0 with hν
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := fun q hq => by
    have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := hq
    have h2 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ ≤ 1 / 1000 * (1 / 1000) :=
      mul_le_mul hr1 hρ1 hρ.le (by norm_num)
    linarith [norm_nonneg (q.1 - p.1)]
  obtain ⟨hP, hβ2⟩ := be_prim hH hγ hlV hβV hroot hcap hρV hCd hA hbranch hds
    (fun q hq => (hstepU q hq).2) (fun q hq j hj => hderU q hq j hj)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (Cd + 16) * V ^ (A + 2) := ⟨_, rfl⟩
  rw [← hT] at hP
  -- the step ball
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / C₁ * V ^ (-A₁) * ρ := ⟨_, rfl⟩
  have hC₁pos : 0 < C₁ := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrU : r ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := by
    rw [hr]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) hρ.le
    · exact one_div_le_one_div_of_le (by positivity) hC₁a
    · exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  obtain ⟨hWo, hWc, -⟩ := be_W p r
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} with hW
  have hWU : W ⊆ U := fun q hq => lt_of_lt_of_le hq hrU
  have hpW : p ∈ W := by
    simp only [hW, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    exact hr0
  have hp'W : p' ∈ W := by
    simp only [hW, Set.mem_ofPred_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr hs), hr]
    exact hball
  have hs1 : p'.2 - p.2 ≤ 1 := by
    have h1 : ‖p'.1 - p.1‖ + (p'.2 - p.2) < r := by rw [hr]; exact hball
    have h2 : r ≤ 1 / 1000 * (1 / 1000) := hrU.trans (mul_le_mul hr1 hρ1 hρ.le (by norm_num))
    linarith [norm_nonneg (p'.1 - p.1)]
  -- the caps of the observable
  have hT1 : 1 ≤ T := hP.one_le_T
  have hVT : V ≤ T := le_trans (le_self_pow₀ hV1 two_ne_zero) hP.sq_le
  have hPcap := fun a b => dsp_cap_P hP hγ hY a b
  have hpow := fun k a b => dsp_cap_mpow hP.isOpen
    (Pr := fun q a b => (baseData H0 E γ Y q (ν q)).P a b) hPcap k a b
  have hweight : ∀ z, branchStep_cap U (fun q => ((((torusDist x z : ℝ) / R) ^ 400 *
      (Y ^ 3 * γ) ^ 200 * remVar γ q.2 ^ 200 : ℝ) : ℂ)) (8 * V ^ 1200 * (8 * T) ^ 200) := by
    intro z
    have hdist : (torusDist x z : ℝ) ≤ V := by
      refine le_trans ?_ hlV'
      have h1 : ∀ a b : ZMod l, cyclicDist a b ≤ l := fun a b =>
        le_trans (min_le_left _ _) (ZMod.val_lt _).le
      exact_mod_cast max_le (h1 x.1 z.1) (h1 x.2 z.2)
    have hratio : (torusDist x z : ℝ) / R ≤ V :=
      (div_le_self (Nat.cast_nonneg _) hR).trans hdist
    have hratio0 : 0 ≤ (torusDist x z : ℝ) / R := div_nonneg (Nat.cast_nonneg _) (by linarith)
    have hYγ : Y ^ 3 * γ ≤ V ^ 4 := by
      calc Y ^ 3 * γ ≤ V ^ 3 * V :=
            mul_le_mul (pow_le_pow_left₀ hY.le hYV 3) hγV hγ.le (by positivity)
        _ = V ^ 4 := by ring
    have hc0 : 0 ≤ ((torusDist x z : ℝ) / R) ^ 400 * (Y ^ 3 * γ) ^ 200 :=
      mul_nonneg (pow_nonneg hratio0 _) (pow_nonneg (mul_nonneg (pow_nonneg hY.le 3) hγ.le) _)
    have hc : ((torusDist x z : ℝ) / R) ^ 400 * (Y ^ 3 * γ) ^ 200 ≤ V ^ 1200 := by
      have h1 := pow_le_pow_left₀ hratio0 hratio 400
      have h2 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hY.le 3) hγ.le) hYγ 200
      rw [← pow_mul] at h2
      refine (mul_le_mul h1 h2 (pow_nonneg (mul_nonneg (pow_nonneg hY.le 3) hγ.le) _)
        (pow_nonneg hV0.le _)).trans_eq ?_
      rw [← pow_add]
    have h1 := dsp_cap_pow hP.isOpen hP.cap_beta 200
    have h2 := be_cap_mul hP.isOpen (be_cap_const (U := U)
      (c := ((torusDist x z : ℝ) / R) ^ 400 * (Y ^ 3 * γ) ^ 200) (T := V ^ 1200)
      (by rw [Real.norm_of_nonneg hc0]; exact hc)) h1
    exact dsp_cap_clm hP.isOpen h2 Complex.ofRealCLM fun z => by
      rw [Complex.ofRealCLM_apply, Complex.norm_real]
  have hFq : ∀ q, F q x x = ∑ z, ((((of (fun a b => (baseData H0 E γ Y q (ν q)).P a b)) ^ j) x z :
      ℝ) : ℂ) * ((((torusDist x z : ℝ) / R) ^ 400 * (Y ^ 3 * γ) ^ 200 *
        remVar γ q.2 ^ 200 : ℝ) : ℂ) := by
    intro q
    change (diagonal fun x => ((displacementDrift_V R j (baseData H0 E γ Y q (ν q)) x : ℝ) : ℂ))
      x x = _
    rw [diagonal_apply_eq, displacementDrift_V, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hw : rDist (baseData H0 E γ Y q (ν q)) R x z ^ 400 =
        ((torusDist x z : ℝ) / R) ^ 400 * (Y ^ 3 * γ) ^ 200 * remVar γ q.2 ^ 200 := by
      have hh : (baseData H0 E γ Y q (ν q)).h = Y ^ 3 * γ * remVar γ q.2 := by
        change Y ^ 2 * remVar γ q.2 / (1 / (γ * Y)) = _
        field_simp
      have h0 : 0 ≤ Y ^ 3 * γ * remVar γ q.2 :=
        mul_nonneg (mul_nonneg (pow_nonneg hY.le 3) hγ.le)
          (mul_nonneg hγ.le (Real.exp_pos _).le)
      have e3 : Real.sqrt (Y ^ 3 * γ * remVar γ q.2) ^ 400 =
          (Y ^ 3 * γ * remVar γ q.2) ^ 200 := by
        rw [show (400 : ℕ) = 2 * 200 from rfl, pow_mul, Real.sq_sqrt h0]
      rw [rDist, RespData.rho, hh, mul_div_right_comm, mul_pow, e3, mul_pow, mul_assoc]
    rw [Complex.ofReal_mul, hw]
    rfl
  have hFcap : branchStep_cap U (fun q => F q x x) (K0 * T ^ M) := by
    have hterm : ∀ z ∈ (Finset.univ : Finset (Site l)), branchStep_cap U (fun q =>
        ((((of (fun a b => (baseData H0 E γ Y q (ν q)).P a b)) ^ j) x z : ℝ) : ℂ) *
          ((((torusDist x z : ℝ) / R) ^ 400 * (Y ^ 3 * γ) ^ 200 * remVar γ q.2 ^ 200 : ℝ) : ℂ))
        (8 * (8 * (Fintype.card (Site l) : ℝ) * (4718592 * T ^ 9)) ^ j *
          (8 * V ^ 1200 * (8 * T) ^ 200)) :=
      fun z _ => be_cap_mul hP.isOpen (hpow j x z) (hweight z)
    have hsum := dsp_cap_sum hP.isOpen Finset.univ hterm
    refine dsp_cap_congr hP.isOpen (be_cap_mono hsum ?_) fun q _ => (hFq q).symm
    rw [Finset.card_univ]
    have hNT : (Fintype.card (Site l) : ℝ) ≤ T := hN.trans hVT
    have hbase : 8 * (Fintype.card (Site l) : ℝ) * (4718592 * T ^ 9) ≤
        8 * 4718592 * T ^ 10 := by
      have h1 : (Fintype.card (Site l) : ℝ) * T ^ 9 ≤ T * T ^ 9 :=
        mul_le_mul_of_nonneg_right hNT (pow_nonneg (by linarith) 9)
      have e : T * T ^ 9 = T ^ 10 := by ring
      nlinarith
    have hbase0 : 0 ≤ 8 * (Fintype.card (Site l) : ℝ) * (4718592 * T ^ 9) :=
      mul_nonneg (mul_nonneg (by norm_num) hN0)
        (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 9))
    have hbase1 : 1 ≤ 8 * 4718592 * T ^ 10 := by
      have := one_le_pow₀ (n := 10) hT1
      linarith
    have hpj : (8 * (Fintype.card (Site l) : ℝ) * (4718592 * T ^ 9)) ^ j ≤
        (8 * 4718592) ^ J * T ^ (10 * J) := by
      refine (pow_le_pow_left₀ hbase0 hbase j).trans ((pow_le_pow_right₀ hbase1 hj).trans_eq ?_)
      rw [mul_pow, ← pow_mul]
    have hV12 : V ^ 1200 ≤ T ^ 1200 := pow_le_pow_left₀ hV0.le hVT _
    have hT0 : 0 ≤ T := by linarith
    have hJ0 : 0 ≤ (8 * 4718592 : ℝ) ^ J * T ^ (10 * J) :=
      mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hT0 _)
    have hw0 : 0 ≤ 8 * V ^ 1200 * (8 * T) ^ 200 :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hV0.le _))
        (pow_nonneg (mul_nonneg (by norm_num) hT0) _)
    have hstep1 : 8 * (8 * (Fintype.card (Site l) : ℝ) * (4718592 * T ^ 9)) ^ j *
        (8 * V ^ 1200 * (8 * T) ^ 200) ≤
        8 * ((8 * 4718592) ^ J * T ^ (10 * J)) * (8 * T ^ 1200 * (8 * T) ^ 200) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpj (by norm_num))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV12 (by norm_num))
          (pow_nonneg (mul_nonneg (by norm_num) hT0) _)) hw0
        (mul_nonneg (by norm_num) hJ0)
    refine (mul_le_mul hNT hstep1 (mul_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg hbase0 _)) hw0) hT0).trans_eq ?_
    have eM : T ^ M = T * T ^ (10 * J) * T ^ 1200 * T ^ 200 := by
      rw [hM, show 10 * J + 1401 = 1 + 10 * J + 1200 + 200 by ring, pow_add, pow_add, pow_add,
        pow_one]
    rw [hK0def, eM, mul_pow 8 T 200]
    ring
  have hFd : ContDiffOn ℝ 3 (fun q => F q x x) W := hFcap.2.1.mono hWU
  have hFb : ∀ r' ∈ W, ‖iteratedFDeriv ℝ 2 (fun q => F q x x) r'‖ ≤ K0 * T ^ M ∧
      ‖iteratedFDeriv ℝ 3 (fun q => F q x x) r'‖ ≤ K0 * T ^ M := fun r' hr' =>
    ⟨hFcap.2.2 r' (hWU hr') 2 (by norm_num), hFcap.2.2 r' (hWU hr') 3 le_rfl⟩
  have hK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * (K0 * T ^ M) ≤ C₁ * V ^ A₁ := by
    have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ.le (Real.exp_pos _).le
    have h1 : 2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2 ≤ 3 * V ^ 3 := by
      have : (Fintype.card (Site l) : ℝ) * remVar γ p.2 ≤ V * V ^ 2 :=
        mul_le_mul hN hβ2 hβ0 hV0.le
      have h3 : 1 ≤ V ^ 3 := one_le_pow₀ hV1
      have h4 : V * V ^ 2 = V ^ 3 := by ring
      linarith
    have hTM : T ^ M = (Cd + 16) ^ M * V ^ ((A + 2) * M) := by
      rw [hT, mul_pow, ← Real.rpow_mul_natCast hV0.le]
    have hVe : V ^ 3 * V ^ ((A + 2) * M) = V ^ (3 + (A + 2) * M) := by
      rw [show V ^ 3 = V ^ (3 : ℝ) from (Real.rpow_natCast V 3).symm, ← Real.rpow_add hV0]
    have hVA : V ^ (3 + (A + 2) * M) ≤ V ^ A₁ := Real.rpow_le_rpow_of_exponent_le hV1 hA₁c
    have hKT : 0 ≤ K0 * T ^ M := mul_nonneg hK00 (pow_nonneg (by linarith) M)
    calc (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * (K0 * T ^ M) ≤
        (3 * V ^ 3) * (K0 * T ^ M) := mul_le_mul_of_nonneg_right h1 hKT
      _ = (3 * K0 * (Cd + 16) ^ M) * (V ^ 3 * V ^ ((A + 2) * M)) := by
          rw [hTM]
          ring
      _ = (3 * K0 * (Cd + 16) ^ M) * V ^ (3 + (A + 2) * M) := by rw [hVe]
      _ ≤ C₁ * V ^ A₁ := mul_le_mul hC₁c hVA (Real.rpow_nonneg hV0.le _) (by linarith)
  exact dsp_expand (F := F) hγ.le hWo hWc hpW hp'W hs hs1 x x hFd hFb hK

end Anderson2D.Stage
