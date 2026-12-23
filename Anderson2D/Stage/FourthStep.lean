module

public import Anderson2D.Stage.FourthWeight
public import Anderson2D.Stage.BaseExpand
public import Anderson2D.Stage.BaseColumn
public import Anderson2D.Stage.BaseLocal

/-!
# The weighted column moment: derivative caps, one grid step, drift and noise

For §14.8 of Proposition 8 [wa:prop]. The observable is the diagonal matrix of
`X_a = (1 + κβ)⁻¹ ∑_z c_z (δρ_az)^{4n} D_az²` of the base data; with a suitable `κ` the divisor
is the reference level `B₄(s)`. This module gives its derivative caps along a base branch, its
second-order expansion over one grid step, and its drift and noise at a state of the branch.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The observable -/

/-- The weighted column moment `∑_z c_z (δρ_az)^{4n} D_az²` of §14.8 of Proposition 8
[wa:prop]. -/
def fourthStep_V (δ : ℝ) (n : ℕ) (d : RespData l) (a : Site l) : ℝ :=
  ∑ z, d.mass z * (δ * d.rho a z) ^ (4 * n) * d.D a z ^ 2

/-- The weighted column moment over `1 + κβ`, as a diagonal matrix observable of the state. -/
def fourthStep_obs (δ : ℝ) (n : ℕ) (κ : ℝ) (d : RespData l) : Matrix (Site l) (Site l) ℂ :=
  diagonal fun a => ((fourthStep_V δ n d a / (1 + κ * d.β) : ℝ) : ℂ)

/-- The weighted column moment is nonnegative when the masses are. -/
theorem fourthStep_V_nonneg (δ : ℝ) (n : ℕ) (d : RespData l) (hmass : ∀ z, 0 ≤ d.mass z)
    (a : Site l) : 0 ≤ fourthStep_V δ n d a := by
  refine Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hmass z) ?_) (sq_nonneg _)
  rw [show 4 * n = 2 * (2 * n) by ring, pow_mul]
  exact pow_nonneg (sq_nonneg _) _

/-- With `κ = 𝔪^{.01}e^{j₀}/(Y²γ)` the divisor `1 + κβ` of the base data is the reference level
`B₄(s)` of §14.8 of Proposition 8 [wa:prop]. -/
theorem fourthStep_rowB4 (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ Y : ℝ} (hγ : 0 < γ)
    (hY : 0 < Y) (𝔪 j₀ : ℝ) (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ) :
    1 + 𝔪 ^ (0.01 : ℝ) * Real.exp j₀ / (Y ^ 2 * γ) * (baseData H0 E γ Y q w).β =
      rowB4 𝔪 j₀ q.2 := by
  have hβ : (baseData H0 E γ Y q w).β = Y ^ 2 * (γ * Real.exp (-q.2)) := rfl
  have he : Real.exp (-(q.2 - j₀)) = Real.exp j₀ * Real.exp (-q.2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hβ, rowB4, he]
  have := hγ.ne'
  have := hY.ne'
  field_simp

/-! ### Caps of the derivatives of order `0` to `3` -/

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Functions equal on the open set have the same caps. -/
private theorem fourthStep_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A continuous linear map of norm at most `1` keeps the cap. -/
private theorem fourthStep_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T : ℝ}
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
private theorem fourthStep_cap_add {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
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
private theorem fourthStep_cap_sum {ι : Type*} {U : Set E'} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E' → F'} {T : ℝ} (hf : ∀ i ∈ s, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i ∈ s, f i q) (s.card * T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using be_cap_const (U := U) (c := (0 : F')) (T := 0) (by simp)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := fourthStep_cap_add hU h1 h2
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine be_cap_mono h3 (le_of_eq ?_)
    push_cast
    ring

/-- The derivatives of order `≤ 3` of `t ↦ t⁻¹` on `[δ, ∞)` are at most `6δ⁻⁴`. -/
private theorem fourthStep_inv_derivs {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : δ ≤ t) {i : ℕ}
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
private theorem fourthStep_cap_inv {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T δ : ℝ}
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
    (fun i hi => fourthStep_inv_derivs hδ hδ1 (hlow q hq) (hi.trans hj))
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
private theorem fourthStep_cap_pow {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T : ℝ}
    (hf : branchStep_cap U f T) (n : ℕ) : branchStep_cap U (fun q => f q ^ n) ((8 * T) ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact be_cap_const (by rw [norm_one])
  | succ n ih =>
    have h := be_cap_mul hU ih hf
    refine fourthStep_cap_congr hU (be_cap_mono h (le_of_eq (by ring))) fun q _ => ?_
    rw [pow_succ]

end Caps

/-- The derivatives of order `0` to `3` of `s ↦ (1 + ce^{−s})⁻¹`, `c ≥ 0`, are at most `1`. -/
private theorem fourthStep_cap_level {U : Set ((Site l → ℝ) × ℝ)} {c : ℝ} (hc : 0 ≤ c) :
    branchStep_cap U (fun q : (Site l → ℝ) × ℝ => (1 + c * Real.exp (-q.2))⁻¹) 1 := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => (1 + c * Real.exp (-s))⁻¹ := ⟨_, rfl⟩
  have hpos : ∀ s, 0 < 1 + c * Real.exp (-s) := fun s => by
    have := mul_nonneg hc (Real.exp_pos (-s)).le
    linarith
  have hg01 : ∀ s, 0 ≤ g s ∧ g s ≤ 1 := fun s => by
    rw [hg]
    refine ⟨(inv_pos.2 (hpos s)).le, inv_le_one_of_one_le₀ ?_⟩
    have := mul_nonneg hc (Real.exp_pos (-s)).le
    linarith
  have hsm : ContDiff ℝ 3 g := by
    rw [hg]
    exact (contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))).inv
      fun s => (hpos s).ne'
  have hd : ∀ s, HasDerivAt g (g s * (1 - g s)) s := fun s => by
    rw [hg]
    have h1 : HasDerivAt (fun s => 1 + c * Real.exp (-s)) (c * (Real.exp (-s) * -1)) s :=
      ((hasDerivAt_neg s).exp.const_mul c).const_add 1
    refine (h1.fun_inv (hpos s).ne').congr_deriv ?_
    have := (hpos s).ne'
    field_simp
    ring
  have hd2 : ∀ s, HasDerivAt (fun s => g s * (1 - g s))
      (g s * (1 - g s) * (1 - 2 * g s)) s := fun s => by
    refine ((hd s).mul ((hd s).const_sub 1)).congr_deriv ?_
    ring
  have hd3 : ∀ s, HasDerivAt (fun s => g s * (1 - g s) * (1 - 2 * g s))
      (g s * (1 - g s) * ((1 - 2 * g s) ^ 2 - 2 * (g s * (1 - g s)))) s := fun s => by
    refine ((hd2 s).mul (((hd s).const_mul 2).const_sub 1)).congr_deriv ?_
    ring
  have e1 : iteratedDeriv 1 g = fun s => g s * (1 - g s) := by
    rw [iteratedDeriv_one]
    exact funext fun s => (hd s).deriv
  have e2 : iteratedDeriv 2 g = fun s => g s * (1 - g s) * (1 - 2 * g s) := by
    rw [iteratedDeriv_succ, e1]
    exact funext fun s => (hd2 s).deriv
  have e3 : iteratedDeriv 3 g = fun s =>
      g s * (1 - g s) * ((1 - 2 * g s) ^ 2 - 2 * (g s * (1 - g s))) := by
    rw [iteratedDeriv_succ, e2]
    exact funext fun s => (hd3 s).deriv
  have hb : ∀ j : ℕ, j ≤ 3 → ∀ s, ‖iteratedDeriv j g s‖ ≤ 1 := by
    intro j hj s
    obtain ⟨h0, h1⟩ := hg01 s
    have hu0 : 0 ≤ g s * (1 - g s) := mul_nonneg h0 (by linarith)
    have hu1 : g s * (1 - g s) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * g s - 1)]
    have hv : |1 - 2 * g s| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hw : |(1 - 2 * g s) ^ 2 - 2 * (g s * (1 - g s))| ≤ 1 := by
      have : (1 - 2 * g s) ^ 2 ≤ 1 := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (1 - 2 * g s)]
    have hprod : ∀ v : ℝ, |v| ≤ 1 → ‖g s * (1 - g s) * v‖ ≤ 1 := fun v hv => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu0]
      exact (mul_le_mul hu1 hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
    interval_cases j
    · rw [iteratedDeriv_zero, Real.norm_of_nonneg h0]
      exact h1
    · rw [e1]
      simpa using hprod 1 (by simp)
    · rw [e2]
      exact hprod _ hv
    · rw [e3]
      exact hprod _ hw
  have hfun : (fun q : (Site l → ℝ) × ℝ => (1 + c * Real.exp (-q.2))⁻¹) =
      g ∘ (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) := by
    rw [hg]
    rfl
  rw [hfun]
  refine ⟨zero_le_one, (hsm.comp (ContinuousLinearMap.contDiff _)).contDiffOn, fun q _ j hj => ?_⟩
  rw [(ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ).iteratedFDeriv_comp_right hsm q
    (by exact_mod_cast hj)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin j, ‖ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_snd_le ..
  refine (mul_le_of_le_one_right (norm_nonneg _) hp).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hb j hj _

/-! ### The data along a branch -/

/-- `D_ab = 𝔪|G_ab|²/(y_a y_b)` when `𝔪`, `β`, `y_a` and `y_b` are positive. -/
private theorem fourthStep_D (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (a b : Site l)
    (ha : 0 < d.y a) (hb : 0 < d.y b) :
    d.D a b = d.m * ‖d.G a b‖ ^ 2 / (d.y a * d.y b) := by
  have hC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * ‖d.G a b‖ ^ 2 * d.y b := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  rw [RespData.D, hC, RespData.mass, RespData.mass, RespData.h]
  have := hm.ne'
  have := hβ.ne'
  have := ha.ne'
  have := hb.ne'
  field_simp

/-- One term of the weighted column moment of the base data: a constant times `β_s^{2n+1}`,
`(Im ν_a)^{−2}` and `|G_az|⁴`, `G` the resolvent before the rescaling by `Y`. -/
private theorem fourthStep_term (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ Y : ℝ} (hγ : 0 < γ)
    (hY : 0 < Y) (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ) (hw : ∀ x, 0 < (w x).im) (δ : ℝ)
    (n : ℕ) (a z : Site l) :
    (baseData H0 E γ Y q w).mass z * (δ * (baseData H0 E γ Y q w).rho a z) ^ (4 * n) *
        (baseData H0 E γ Y q w).D a z ^ 2 =
      (δ * torusDist a z) ^ (4 * n) * (Y ^ 3 * γ) ^ (2 * n) * (γ * Y)⁻¹ *
        remVar γ q.2 ^ (2 * n + 1) * (((w a).im)⁻¹ * ((w a).im)⁻¹) *
        ((((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a z).re ^ 2 +
          ((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a z).im ^ 2) ^ 2) := by
  set d := baseData H0 E γ Y q w with hd
  set G := (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a z with hGdef
  have hr : 0 < remVar γ q.2 := mul_pos hγ (Real.exp_pos _)
  have hm : d.m = 1 / (γ * Y) := rfl
  have hβ : d.β = Y ^ 2 * remVar γ q.2 := rfl
  have hy : ∀ x, d.y x = (w x).im / Y := fun x => by
    change (w x / (Y : ℂ)).im = _
    rw [Complex.div_ofReal_im]
  have hG : ‖d.G a z‖ ^ 2 = Y⁻¹ ^ 2 * (G.re ^ 2 + G.im ^ 2) := by
    change ‖((Y⁻¹ : ℝ) : ℂ) * G‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have hh : d.h = Y ^ 3 * γ * remVar γ q.2 := by
    rw [RespData.h, hm, hβ]
    field_simp
  have hh0 : 0 ≤ Y ^ 3 * γ * remVar γ q.2 := by positivity
  have hrho : (δ * d.rho a z) ^ (4 * n) = (δ * torusDist a z) ^ (4 * n) *
      ((Y ^ 3 * γ) ^ (2 * n) * remVar γ q.2 ^ (2 * n)) := by
    have e : Real.sqrt (Y ^ 3 * γ * remVar γ q.2) ^ (4 * n) =
        (Y ^ 3 * γ * remVar γ q.2) ^ (2 * n) := by
      rw [show 4 * n = 2 * (2 * n) by ring, pow_mul, Real.sq_sqrt hh0]
    rw [RespData.rho, hh, ← mul_assoc, mul_pow, e, mul_pow (Y ^ 3 * γ)]
  have hD : d.D a z = d.m * ‖d.G a z‖ ^ 2 / (d.y a * d.y z) :=
    fourthStep_D d (by rw [hm]; positivity) (by rw [hβ]; positivity) a z
      (by rw [hy]; exact div_pos (hw a) hY) (by rw [hy]; exact div_pos (hw z) hY)
  rw [RespData.mass, hh, hD, hrho, hG, hy a, hy z, hm, pow_succ (remVar γ q.2)]
  have := hγ.ne'
  have := hY.ne'
  have := (hw a).ne'
  have := (hw z).ne'
  field_simp

/-- The response matrix of the base data of a real symmetric base is symmetric. -/
private theorem fourthStep_C_symm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (E γ Y : ℝ)
    (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ) (a b : Site l) :
    (baseData H0 E γ Y q w).C a b = (baseData H0 E γ Y q w).C b a := by
  have hH0 : H0ᵀ = H0 := by
    ext x z
    have h := hH.1.apply x z
    have e : star (H0 z x) = H0 z x := Complex.conj_eq_iff_im.2 (hH.2 z x)
    rw [e] at h
    rw [transpose_apply, h]
  have hP : (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)ᵀ =
      fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w := by
    simp only [fieldPencil, respHam', transpose_sub, transpose_add, transpose_smul, transpose_one,
      diagonal_transpose, hH0]
  have hG : ∀ x z, (baseData H0 E γ Y q w).G x z = (baseData H0 E γ Y q w).G z x := fun x z => by
    change ((Y⁻¹ : ℝ) : ℂ) * (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ x z =
      ((Y⁻¹ : ℝ) : ℂ) * (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ z x
    have h := congrFun (congrFun (transpose_nonsing_inv
      (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)) z) x
    rw [hP, transpose_apply] at h
    rw [h]
  simp only [RespData.C, of_apply, hG a b]
  ring

/-- The base data along a branch and its data at the mass scale `(γY)⁻¹` have the same `𝔪`,
masses, response matrix and `𝒬`. -/
private theorem fourthStep_data (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ Y : ℝ} (hγ : 0 < γ)
    (hY : 0 < Y) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    (baseData H0 E γ Y q (ν q)).m = (branchData' H0 (1 / (γ * Y)) E γ ν q).m ∧
    (baseData H0 E γ Y q (ν q)).mass = (branchData' H0 (1 / (γ * Y)) E γ ν q).mass ∧
    (baseData H0 E γ Y q (ν q)).C = (branchData' H0 (1 / (γ * Y)) E γ ν q).C ∧
    (baseData H0 E γ Y q (ν q)).Qd = (branchData' H0 (1 / (γ * Y)) E γ ν q).Qd := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  refine ⟨rfl, funext fun a => ?_, ?_, ?_⟩
  · simp only [RespData.mass, RespData.h, RespData.y, baseData, branchData',
      Complex.div_ofReal_im]
    field_simp
  · ext a b
    have hs : (Real.sqrt Y : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hY).ne'
    have hss : (Real.sqrt Y : ℂ) * (Real.sqrt Y : ℂ) = (Y : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hY.le
    simp only [RespData.C, RespData.y, baseData, branchData', Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.div_ofReal_im, Real.sqrt_div' _ hY.le]
    push_cast
    field_simp
    rw [sq (Real.sqrt Y : ℂ), hss]
    ring
  · ext a b
    simp only [RespData.Qd, RespData.y, baseData, branchData', Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.div_ofReal_im]
    rw [div_div_div_cancel_right₀ hY.ne']
    push_cast
    field_simp

/-- The column quantities at `q = 2`, `J₀` and `𝒮` depend on `𝔪`, the masses, `C` and `𝒬`
only. -/
private theorem fourthStep_col_congr {d d' : RespData l} (hm : d.m = d'.m)
    (hmass : d.mass = d'.mass) (hC : d.C = d'.C) (hQ : d.Qd = d'.Qd) (b : Site l → ℝ)
    (a : Site l) (T : ℝ) :
    Warm.colY d 2 b a = Warm.colY d' 2 b a ∧ Warm.colI d 2 b a = Warm.colI d' 2 b a ∧
      Warm.colE d 2 b a T = Warm.colE d' 2 b a T ∧ Warm.colD d 2 b a T = Warm.colD d' 2 b a T ∧
      d.J 0 = d'.J 0 ∧ d.S = d'.S := by
  have hD : d.D = d'.D := by
    funext x z
    simp only [RespData.D, hm, hmass, hC]
  have hP : d.P = d'.P := by
    funext x z
    simp only [RespData.P, hmass, hD]
  have hZ : d.Zdir = d'.Zdir := by
    funext j x
    simp only [RespData.Zdir, hm, hmass]
  have hS : d.S = d'.S := by simp only [RespData.S, hQ]
  have hu : d.u = d'.u := by
    funext j
    simp only [RespData.u, hS, hQ, hZ]
  have hξ : d.ξ = d'.ξ := by
    funext j
    simp only [RespData.ξ, hS, hZ]
  have hB : d.B = d'.B := by simp only [RespData.B, hu, hZ, hC]
  have hg : d.gd = d'.gd := by
    funext x
    simp only [RespData.gd, hB, hC, hm, hmass]
  have hVc : d.Vc = d'.Vc := by simp only [RespData.Vc, RespData.v, hS, hg, hB]
  have hz : Warm.colZ d a = Warm.colZ d' a := by
    funext x
    simp only [Warm.colZ, hm, hmass, hC]
  refine ⟨?_, ?_, ?_, ?_, ?_, hS⟩
  · simp only [Warm.colY, Warm.colZ, hm, hmass, hC]
  · simp only [Warm.colI, hD, hP, hmass]
  · simp only [Warm.colE, hz, hmass, hC, hVc, hu]
  · simp only [Warm.colD, hz, hmass, hC, hξ]
  · simp only [RespData.J, Nat.mul_zero, pow_zero, mul_one, hD, hmass]

/-- The unit rows of `𝒫` and the symmetry of `D` at a state of a branch. -/
private theorem fourthStep_facts (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a)
    {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (h : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) :
    0 < (baseBranch H0 E γ Y ν p).m ∧ (∀ x, 0 < (baseBranch H0 E γ Y ν p).mass x) ∧
      (∀ x z, (baseBranch H0 E γ Y ν p).D x z = (baseBranch H0 E γ Y ν p).D z x) ∧
      ∀ x, ∑ z, (baseBranch H0 E γ Y ν p).P x z = 1 := by
  obtain ⟨CW, -, hf⟩ := loc_facts C₀ a hC₀ ha
  obtain ⟨hm, hmass, hsym, -, -, hrow, -⟩ := hf l H0 E γ Y 𝔟 ν U p h
  set d := baseBranch H0 E γ Y ν p
  refine ⟨hm, hmass, fun x z => ?_, fun x => ?_⟩
  · simp only [RespData.D, hsym z x]
    ring
  · have hx := hmass x
    have e : ∀ z, d.P x z = ‖d.C x z‖ ^ 2 / (d.m * d.mass x) := fun z => by
      have := (hmass z).ne'
      have := hm.ne'
      have := hx.ne'
      simp only [RespData.P, RespData.D]
      field_simp
    simp only [e]
    rw [← Finset.sum_div, hrow x, div_self (mul_pos hm hx).ne']

/-! ### Caps of the observable -/

/-- §14.8 of Proposition 8 [wa:prop]: along a base branch with the primitive caps `T`, the
normalized weighted column moment is `C³` with all derivatives of order `0` to `3` polynomial in
`T`, uniformly in `n ≤ n_max`, `δ ∈ [0, 1]` and `κ ≥ 0`. -/
theorem fourthStep_cap {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y V T δ κ : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (h : BaseExpand_Prim H0 E γ ν U V T) (hγ : 0 < γ) (hY : 0 < Y) (hVγ : V⁻¹ ≤ γ)
    (hγV : γ ≤ V) (hVY : V⁻¹ ≤ Y) (hYV : Y ≤ V) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hκ : 0 ≤ κ)
    (hlV : (l : ℝ) ^ 2 ≤ V) {n nmax : ℕ} (hn : n ≤ nmax) (a : Site l) :
    branchStep_cap U (fun q => fourthStep_obs δ n κ (baseData H0 E γ Y q (ν q)) a a)
      (8 ^ (2 * nmax + 6) * 576 ^ 2 * 2048 * T ^ (14 * nmax + 18)) := by
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hV0 : 0 < V := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hVT : V ≤ T := le_trans (le_self_pow₀ hV1 two_ne_zero) h.sq_le
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hlV' : (l : ℝ) ≤ V := le_trans (le_self_pow₀ hl1 two_ne_zero) hlV
  have hN : (Fintype.card (Site l) : ℝ) ≤ V := by
    refine le_trans (le_of_eq ?_) hlV
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  have hgi : γ⁻¹ ≤ V := (inv_le_comm₀ hV0 hγ).1 hVγ
  have hYi : Y⁻¹ ≤ V := (inv_le_comm₀ hV0 hY).1 hVY
  have hd0 : 0 < (2 * V)⁻¹ := by positivity
  have hd1 : (2 * V)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have him : branchStep_cap U (fun q => (ν q a).im) T :=
    fourthStep_cap_clm h.isOpen (h.cap_nu a) Complex.imCLM fun z => by
      rw [Complex.imCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm z
  have hrec : branchStep_cap U (fun q => ((ν q a).im)⁻¹) (576 * T ^ 5) := by
    have := fourthStep_cap_inv h.isOpen him hT1 hd0 hd1 (fun q hq => (h.field q hq a).2)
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
  have hG : ∀ z, branchStep_cap U (fun q => ((baseBranch_G H0 E γ ν q a z).re ^ 2 +
      (baseBranch_G H0 E γ ν q a z).im ^ 2) ^ 2) (2048 * T ^ 4) := by
    intro z
    have hre : branchStep_cap U (fun q => (baseBranch_G H0 E γ ν q a z).re) T :=
      fourthStep_cap_clm h.isOpen (h.cap_G a z) Complex.reCLM fun z => by
        rw [Complex.reCLM_apply, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm z
    have himG : branchStep_cap U (fun q => (baseBranch_G H0 E γ ν q a z).im) T :=
      fourthStep_cap_clm h.isOpen (h.cap_G a z) Complex.imCLM fun z => by
        rw [Complex.imCLM_apply, Real.norm_eq_abs]
        exact Complex.abs_im_le_norm z
    have hs := fourthStep_cap_add h.isOpen (be_cap_mul h.isOpen hre hre)
      (be_cap_mul h.isOpen himG himG)
    refine fourthStep_cap_congr h.isOpen
      (be_cap_mono (be_cap_mul h.isOpen hs hs) (le_of_eq (by ring))) fun q _ => ?_
    ring
  set c : Site l → ℝ := fun z =>
    (δ * torusDist a z) ^ (4 * n) * (Y ^ 3 * γ) ^ (2 * n) * (γ * Y)⁻¹ with hcdef
  have hc : ∀ z, ‖c z‖ ≤ V ^ (12 * n + 2) := by
    intro z
    have hdist : (torusDist a z : ℝ) ≤ V := by
      refine le_trans ?_ hlV'
      have h1 : ∀ a b : ZMod l, cyclicDist a b ≤ l := fun a b =>
        le_trans (min_le_left _ _) (ZMod.val_lt _).le
      exact_mod_cast max_le (h1 a.1 z.1) (h1 a.2 z.2)
    have hδd0 : 0 ≤ δ * torusDist a z := mul_nonneg hδ (Nat.cast_nonneg _)
    have hδd : δ * torusDist a z ≤ V :=
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ1).trans hdist
    have hw0 : 0 ≤ Y ^ 3 * γ := mul_nonneg (pow_nonneg hY.le 3) hγ.le
    have hw : Y ^ 3 * γ ≤ V ^ 4 := by
      calc Y ^ 3 * γ ≤ V ^ 3 * V :=
            mul_le_mul (pow_le_pow_left₀ hY.le hYV 3) hγV hγ.le (by positivity)
        _ = V ^ 4 := by ring
    have hi0 : 0 ≤ (γ * Y)⁻¹ := inv_nonneg.2 (mul_pos hγ hY).le
    have hi : (γ * Y)⁻¹ ≤ V ^ 2 := by
      rw [mul_inv, sq]
      exact mul_le_mul hgi hYi (inv_nonneg.2 hY.le) hV0.le
    have h1 := pow_le_pow_left₀ hδd0 hδd (4 * n)
    have h2 := pow_le_pow_left₀ hw0 hw (2 * n)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hδd0 _) (pow_nonneg hw0 _)) hi0)]
    refine (mul_le_mul (mul_le_mul h1 h2 (pow_nonneg hw0 _) (pow_nonneg hV0.le _)) hi hi0
      (mul_nonneg (pow_nonneg hV0.le _) (pow_nonneg (pow_nonneg hV0.le _) _))).trans_eq ?_
    ring
  have hterm : ∀ z ∈ (Finset.univ : Finset (Site l)), branchStep_cap U (fun q =>
      c z * remVar γ q.2 ^ (2 * n + 1) * (((ν q a).im)⁻¹ * ((ν q a).im)⁻¹) *
        ((baseBranch_G H0 E γ ν q a z).re ^ 2 + (baseBranch_G H0 E γ ν q a z).im ^ 2) ^ 2)
      (8 * (8 * (8 * V ^ (12 * n + 2) * (8 * T) ^ (2 * n + 1)) *
        (8 * (576 * T ^ 5) * (576 * T ^ 5))) * (2048 * T ^ 4)) := fun z _ =>
    be_cap_mul h.isOpen
      (be_cap_mul h.isOpen
        (be_cap_mul h.isOpen (be_cap_const (hc z))
          (fourthStep_cap_pow h.isOpen h.cap_beta (2 * n + 1)))
        (be_cap_mul h.isOpen hrec hrec))
      (hG z)
  have hsum := fourthStep_cap_sum h.isOpen Finset.univ hterm
  have hk : 0 ≤ κ * Y ^ 2 * γ := mul_nonneg (mul_nonneg hκ (sq_nonneg _)) hγ.le
  have htot := be_cap_mul h.isOpen hsum (fourthStep_cap_level (l := l) (U := U) hk)
  have hreal := fourthStep_cap_clm h.isOpen htot Complex.ofRealCLM fun z => by
    rw [Complex.ofRealCLM_apply, Complex.norm_real]
  refine fourthStep_cap_congr h.isOpen (be_cap_mono hreal ?_) fun q hq => ?_
  · rw [Finset.card_univ]
    have hcard : (Fintype.card (Site l) : ℝ) ≤ T := hN.trans hVT
    have hVp : V ^ (12 * n + 2) ≤ T ^ (12 * n + 2) := pow_le_pow_left₀ hV0.le hVT _
    calc _ ≤ 8 * (T * (8 * (8 * (8 * T ^ (12 * n + 2) * (8 * T) ^ (2 * n + 1)) *
            (8 * (576 * T ^ 5) * (576 * T ^ 5))) * (2048 * T ^ 4))) * 1 := by
          gcongr
      _ = 8 ^ (2 * n + 6) * 576 ^ 2 * 2048 * T ^ (14 * n + 18) := by
          rw [mul_pow 8 T]
          ring
      _ ≤ 8 ^ (2 * nmax + 6) * 576 ^ 2 * 2048 * T ^ (14 * nmax + 18) := by
          have h1 : (8 : ℝ) ^ (2 * n + 6) ≤ 8 ^ (2 * nmax + 6) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h2 : T ^ (14 * n + 18) ≤ T ^ (14 * nmax + 18) := pow_le_pow_right₀ hT1 (by omega)
          gcongr
  · have hw : ∀ x, 0 < (ν q x).im := (h.root q hq).2.2
    have hβ : (baseData H0 E γ Y q (ν q)).β = Y ^ 2 * remVar γ q.2 := rfl
    have hlev : 1 + κ * (baseData H0 E γ Y q (ν q)).β = 1 + κ * Y ^ 2 * γ * Real.exp (-q.2) := by
      rw [hβ, remVar]
      ring
    have hV : fourthStep_V δ n (baseData H0 E γ Y q (ν q)) a =
        ∑ z, c z * remVar γ q.2 ^ (2 * n + 1) * (((ν q a).im)⁻¹ * ((ν q a).im)⁻¹) *
          ((baseBranch_G H0 E γ ν q a z).re ^ 2 + (baseBranch_G H0 E γ ν q a z).im ^ 2) ^ 2 :=
      Finset.sum_congr rfl fun z _ => fourthStep_term H0 E hγ hY q (ν q) hw δ n a z
    rw [fourthStep_obs, diagonal_apply_eq, hV, hlev, div_eq_mul_inv]
    rfl

/-! ### The expansion of one entry over a grid step -/

section Expand

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
private theorem fourthStep_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-x)
  have h4 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, sq_nonneg (x ^ 2)]

/-- The step variance `β_s − β_{s'}` against `β_sΔs`, `β_s = γe^{−s}`. -/
private theorem fourthStep_var (γ : ℝ) {s s' : ℝ} (hs : s ≤ s') (hγ : 0 ≤ γ) :
    |(remVar γ s - remVar γ s') - remVar γ s * (s' - s)| ≤ remVar γ s * (s' - s) ^ 2 / 2 := by
  have hΔ0 : 0 ≤ s' - s := sub_nonneg.mpr hs
  have hβ : 0 ≤ remVar γ s := mul_nonneg hγ (Real.exp_pos _).le
  have hv : remVar γ s - remVar γ s' = remVar γ s * (1 - Real.exp (-(s' - s))) := by
    simp only [remVar]
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have h1 : -(s' - s) + 1 ≤ Real.exp (-(s' - s)) := Real.add_one_le_exp _
  have h2 := fourthStep_exp_neg_le hΔ0
  rw [hv, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 hβ]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_nonneg hβ (sq_nonneg (s' - s))]

/-- A bilinear form at `c` in coordinates: `D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
private theorem fourthStep_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℂ)
    (c : Site l → ℝ) :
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
private theorem fourthStep_taylor {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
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
  have hv := fourthStep_var γ hs hγ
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
    rw [iteratedFDeriv_two_apply, fourthStep_bilin]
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

/-! ### The grid step -/

/-- The grid step of the normalized weighted column moment of §14.8 of Proposition 8
[wa:prop], `n ≤ n_max`,
`δ ∈ [0, 1]`, `κ ≥ 0`: along the continuation branch of a base state it moves by
`Δs·gen + ΔZ·∂ + ½ΔZᵀHΔZ − (v/2)tr H` up to `C₁V^{A₁}(‖ΔZ‖³ + Δs^{3/2})`. -/
theorem fourthStep_expand (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (nmax : ℕ) : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y V ρ δ κ : ℝ)
      (p p' : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ),
    RealSym H0 → 0 < γ → 0 < Y → V⁻¹ ≤ γ → γ ≤ V → V⁻¹ ≤ Y → Y ≤ V → 0 ≤ δ → δ ≤ 1 → 0 ≤ κ →
    (l : ℝ) ^ 2 ≤ V → (remVar γ p.2)⁻¹ ≤ V →
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ →
    InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) C₀ →
    FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V →
    0 < ρ → ρ ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) → p.2 ≤ p'.2 →
    ‖p'.1 - p.1‖ + (p'.2 - p.2) < 1 / C₁ * V ^ (-A₁) * ρ →
    ∀ n ≤ nmax, ∀ x : Site l,
      let F := baseObsFn H0 E γ Y ρ (fourthStep_obs δ n κ) ν₀
      let H := comparisonStep_quad F p x x
      let dZ : Site l → ℂ := fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)
      ‖F p' x x - F p x x - ((p'.2 - p.2 : ℝ) : ℂ) * genM γ F p x x -
          (∑ y, dZ y * comparisonStep_lin F p y x x) -
          ((1 / 2 : ℂ) * (dZ ⬝ᵥ (H *ᵥ dZ)) -
            (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * H.trace)‖ ≤
        C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := baseStep_branch C₀ hC₀
  obtain ⟨K0, hK0def⟩ : ∃ K0 : ℝ, K0 = 8 ^ (2 * nmax + 6) * 576 ^ 2 * 2048 := ⟨_, rfl⟩
  have hK00 : 0 ≤ K0 := by rw [hK0def]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 14 * nmax + 18 := ⟨_, rfl⟩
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
  intro l _ H0 E γ Y V ρ δ κ p p' ν₀ hH hγ hY hVγ hγV hVY hYV hδ hδ1 hκ hlV hβV hroot hinv
    hcap hρ hρle hs hball n hn x F H dZ
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hlV' : (l : ℝ) ≤ V := le_trans (le_self_pow₀ hl1 two_ne_zero) hlV
  have hV1 : 1 ≤ V := hl1.trans hlV'
  have hV0 : 0 < V := by linarith
  have hN : (Fintype.card (Site l) : ℝ) ≤ V := by
    refine le_trans (le_of_eq ?_) hlV
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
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
  have hFcap : branchStep_cap U (fun q => F q x x) (K0 * T ^ M) := by
    rw [hK0def, hM]
    exact fourthStep_cap hP hγ hY hVγ hγV hVY hYV hδ hδ1 hκ hlV hn x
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
  exact fourthStep_taylor (F := F) hγ.le hWo hWc hpW hp'W hs hs1 x x hFd hFb hK

/-! ### Drift and noise at a state of a branch -/

/-- The generator and the noise coefficients depend only on the germ at `p`. -/
private theorem fourthStep_germ (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[nhds p] G) : gen γ F p = gen γ G p ∧ ∀ j, noiseCoef γ F p j = noiseCoef γ G p j := by
  have ht : Filter.Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (nhds p.1) (nhds p) := by
    have : Continuous (fun Z : Site l → ℝ => (Z, p.2)) := by fun_prop
    simpa using this.tendsto p.1
  have hs : Filter.Tendsto (fun s : ℝ => (p.1, s)) (nhds p.2) (nhds p) := by
    have : Continuous (fun s : ℝ => (p.1, s)) := by fun_prop
    simpa using this.tendsto p.2
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[nhds p.1] fun Z => G (Z, p.2) := h.comp_tendsto ht
  have hS : (fun s => F (p.1, s)) =ᶠ[nhds p.2] fun s => G (p.1, s) := h.comp_tendsto hs
  refine ⟨?_, fun j => ?_⟩
  · simp only [gen, hS.deriv_eq, (hZ.iteratedFDeriv ℝ 2).eq_of_nhds]
  · simp only [noiseCoef, hZ.fderiv_eq]

/-- Drift and noise of the normalized weighted column moment `X = V/(1 + κβ)` of §14.8 of
Proposition 8 [wa:prop] at a state of a base branch with `J₀ ≤ 𝔪`, from (8.4)
[eq-A11-11-429]: under `V + 𝓘 ≤ K_T(1 + κβ)` the drift is at most `−2nX + 6𝓘/(1 + κβ)` and
the noise at most `4X^{3/4}D_b`, up to the errors of the column estimate. Here
`b = (δρ_x)^n`. -/
theorem fourthStep_drift (C₀ a KT : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ Cst : ℝ, 0 < Cst ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y 𝔟 δ κ : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
      (p : (Site l → ℝ) × ℝ) (n : ℕ) (x : Site l),
    BranchState' H0 E γ Y a C₀ 𝔟 ν U p → 0 ≤ δ → 0 ≤ κ →
    (baseBranch H0 E γ Y ν p).J 0 ≤ (baseBranch H0 E γ Y ν p).m →
    fourthStep_V δ n (baseBranch H0 E γ Y ν p) x +
      Warm.colI (baseBranch H0 E γ Y ν p) 2
        (fun z => (δ * (baseBranch H0 E γ Y ν p).rho x z) ^ n) x ≤
      KT * (1 + κ * (baseBranch H0 E γ Y ν p).β) →
    let d := baseBranch H0 E γ Y ν p
    let b : Site l → ℝ := fun z => (δ * d.rho x z) ^ n
    let T : ℝ := 1 + κ * d.β
    let X : (Site l → ℝ) × ℝ → ℂ := fun q => fourthStep_obs δ n κ (baseBranch H0 E γ Y ν q) x x
    (gen γ X p).re ≤ -(2 * n) * (fourthStep_V δ n d x / T) + 6 * (Warm.colI d 2 b x / T) +
        Cst * (Warm.colE d 2 b x T + Warm.colE d 2 b x T ^ 2 +
          (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m)) ∧
      Real.sqrt (∑ j, ‖noiseCoef γ X p j‖ ^ 2) ≤
        4 * (fourthStep_V δ n d x / T) ^ (3 / 4 : ℝ) * Warm.colD d 2 b x T +
          Cst * Real.sqrt (d.J 0 / d.m) := by
  obtain ⟨Cst, hCst, hbc⟩ := base_column C₀ a KT 2 (Or.inr rfl) hC₀ ha
  refine ⟨Cst, hCst, ?_⟩
  intro l _ H0 E γ Y 𝔟 δ κ ν U p n x hst hδ hκ hJ hKT d b T X
  obtain ⟨hRS, hγ, hY, h𝔟, hbr, hpU, hIB, hPS⟩ := hst
  have hN : 0 < 1 / (γ * Y) := one_div_pos.2 (mul_pos hγ hY)
  have hβp : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  obtain ⟨hm, hmass, hC, hQ⟩ := fourthStep_data H0 E hγ hY ν p
  set d' := branchData' H0 (1 / (γ * Y)) E γ ν p with hd'
  -- positivity and symmetry at every state of the branch
  have hpos : ∀ q ∈ U, 0 < (baseBranch H0 E γ Y ν q).m ∧
      (∀ z, 0 < (baseBranch H0 E γ Y ν q).mass z) ∧
      ∀ z w, (baseBranch H0 E γ Y ν q).C z w = (baseBranch H0 E γ Y ν q).C w z := by
    intro q hq
    have hβq : 0 < remVar γ q.2 := mul_pos hγ (Real.exp_pos _)
    have hmq : 0 < (baseBranch H0 E γ Y ν q).m := by
      change 0 < 1 / (γ * Y)
      exact hN
    refine ⟨hmq, fun z => ?_, fun z w => fourthStep_C_symm hRS E γ Y q (ν q) z w⟩
    have hy : (baseBranch H0 E γ Y ν q).y z = (ν q z).im / Y := by
      change (ν q z / (Y : ℂ)).im = _
      rw [Complex.div_ofReal_im]
    have hh : 0 < (baseBranch H0 E γ Y ν q).h := by
      refine div_pos ?_ hmq
      change 0 < Y ^ 2 * remVar γ q.2
      positivity
    rw [RespData.mass, hy]
    exact mul_pos hh (pow_pos (div_pos ((hbr.2.2 q hq).2.2 z) hY) 2)
  -- the hypotheses of the column estimate at the mass scale `(γY)⁻¹`
  have hcongr := fun (b₀ : Site l → ℝ) (T₀ : ℝ) =>
    fourthStep_col_congr (d := d) (d' := d') hm hmass hC hQ b₀ x T₀
  obtain ⟨-, -, -, -, hJd, hSd⟩ := hcongr b T
  have hIB' : InvBound d' C₀ := by
    refine ⟨?_, ?_⟩
    · rw [← hQ]
      exact hIB.1
    · rw [← hmass, ← hSd]
      exact hIB.2
  have hPS' : PolySize d' 𝔟 a := by
    refine ⟨hPS.1, fun z => ?_, ?_⟩
    · rw [← hmass]
      exact hPS.2.1 z
    · rw [← hm]
      exact hPS.2.2
  have hJ' : d'.J 0 ≤ 1 / (γ * Y) := by
    rw [← hJd]
    exact hJ
  set bs : ℝ → Site l → ℝ := fun s z =>
    (δ * torusDist x z * Real.sqrt (Y ^ 3 * γ * remVar γ s)) ^ n with hbs
  set Ts : ℝ → ℝ := fun s => 1 + κ * (Y ^ 2 * remVar γ s) with hTs
  have hbsq : ∀ q : (Site l → ℝ) × ℝ,
      (fun z => (δ * (baseBranch H0 E γ Y ν q).rho x z) ^ n) = bs q.2 := by
    intro q
    funext z
    have hh : (baseBranch H0 E γ Y ν q).h = Y ^ 3 * γ * remVar γ q.2 := by
      change Y ^ 2 * remVar γ q.2 / (1 / (γ * Y)) = _
      field_simp
    simp only [hbs, RespData.rho, hh, mul_assoc]
  have hbp : bs p.2 = b := (hbsq p).symm
  have hTp : Ts p.2 = T := rfl
  have hT1 : 1 ≤ T := by
    have h1 : 0 ≤ κ * d.β := by
      refine mul_nonneg hκ ?_
      change 0 ≤ Y ^ 2 * remVar γ p.2
      positivity
    linarith
  have hT0 : 0 < T := by linarith
  have hb4 : ∀ (s : ℝ) (z : Site l), bs s z ^ (2 * 2) =
      (δ * torusDist x z) ^ (4 * n) * (Y ^ 3 * γ * γ) ^ (2 * n) *
        Real.exp (-(2 * n) * s) := by
    intro s z
    have h0 : 0 ≤ Y ^ 3 * γ * remVar γ s := by
      have : 0 ≤ remVar γ s := mul_nonneg hγ.le (Real.exp_pos _).le
      positivity
    have e1 : Real.sqrt (Y ^ 3 * γ * remVar γ s) ^ (4 * n) =
        (Y ^ 3 * γ * remVar γ s) ^ (2 * n) := by
      rw [show 4 * n = 2 * (2 * n) by ring, pow_mul, Real.sq_sqrt h0]
    have e2 : Real.exp (-(2 * n) * s) = Real.exp (-s) ^ (2 * n) := by
      rw [← Real.exp_natCast_mul]
      push_cast
      ring_nf
    have e3 : Y ^ 3 * γ * remVar γ s = Y ^ 3 * γ * γ * Real.exp (-s) := by
      rw [remVar]
      ring
    simp only [hbs]
    rw [← pow_mul, show n * (2 * 2) = 4 * n by ring, mul_pow, e1, e2, e3,
      mul_pow (Y ^ 3 * γ * γ)]
    ring
  have hbd : ∀ z, HasDerivAt (fun s => bs s z ^ (2 * 2)) (-(2 * n) * bs p.2 z ^ (2 * 2))
      p.2 := by
    intro z
    have e : (fun s => bs s z ^ (2 * 2)) = fun s =>
        (δ * torusDist x z) ^ (4 * n) * (Y ^ 3 * γ * γ) ^ (2 * n) *
          Real.exp (-(2 * n) * s) := funext fun s => hb4 s z
    rw [e, hb4 p.2 z]
    refine (((hasDerivAt_id p.2).const_mul (-(2 * n : ℝ))).exp.const_mul
      ((δ * torusDist x z) ^ (4 * n) * (Y ^ 3 * γ * γ) ^ (2 * n))).congr_deriv ?_
    simp only [id_eq]
    ring
  have hTd : HasDerivAt Ts (-(κ * d.β)) p.2 := by
    have hβd : d.β = Y ^ 2 * (γ * Real.exp (-p.2)) := rfl
    have e : Ts = fun s => 1 + κ * (Y ^ 2 * (γ * Real.exp (-s))) := rfl
    rw [e, hβd]
    refine (((((hasDerivAt_neg p.2).exp.const_mul γ).const_mul (Y ^ 2)).const_mul κ).const_add
      1).congr_deriv ?_
    ring
  -- the column moment is `colY`
  have hVc : ∀ q ∈ U, fourthStep_V δ n (baseBranch H0 E γ Y ν q) x =
      Warm.colY (branchData' H0 (1 / (γ * Y)) E γ ν q) 2 (bs q.2) x := by
    intro q hq
    obtain ⟨hmq, hmassq, hCq⟩ := hpos q hq
    obtain ⟨hm1, hmass1, hC1, hQ1⟩ := fourthStep_data H0 E hγ hY ν q
    rw [← (fourthStep_col_congr (d := baseBranch H0 E γ Y ν q) hm1 hmass1 hC1 hQ1 (bs q.2) x
      1).1, fourth_colY_eq _ hmq hmassq hCq, ← hbsq q]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← pow_mul, mul_comm n 4]
  have hVd : fourthStep_V δ n d x = Warm.colY d' 2 b x := by
    rw [← hbp]
    exact hVc p hpU
  have hKT' : Warm.colY d' 2 (bs p.2) x + Warm.colI d' 2 (bs p.2) x ≤ KT * Ts p.2 := by
    rw [hbp, ← hVd, ← (hcongr b T).2.1]
    exact hKT
  have h := hbc l H0 (1 / (γ * Y)) E γ 𝔟 (2 * n) (-(κ * d.β)) ν U p bs
    (fun z => -(2 * n) * bs p.2 z ^ (2 * 2)) Ts x hRS hγ hN h𝔟 hbr hpU hIB' hPS' hJ'
    (fun z => by
      simp only [hbs]
      exact pow_nonneg (mul_nonneg (mul_nonneg hδ (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) _)
    hbd (fun z => le_rfl) (by rw [hTp]; exact hT0) hTd hKT'
  have hev : X =ᶠ[nhds p] fun q => ((Warm.colY (branchData' H0 (1 / (γ * Y)) E γ ν q) 2
      (bs q.2) x / Ts q.2 : ℝ) : ℂ) := by
    filter_upwards [hbr.1.mem_nhds hpU] with q hq
    simp only [X, fourthStep_obs, diagonal_apply_eq]
    rw [hVc q hq]
    rfl
  obtain ⟨hgen, hnz⟩ := fourthStep_germ γ hev
  have hnz' : (∑ j, ‖noiseCoef γ X p j‖ ^ 2) = ∑ j, ‖noiseCoef γ
      (fun q => ((Warm.colY (branchData' H0 (1 / (γ * Y)) E γ ν q) 2 (bs q.2) x /
        Ts q.2 : ℝ) : ℂ)) p j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [hnz j]
  rw [hgen, hnz']
  rw [hbp, hTp, ← hd', ← hVd, ← (hcongr b T).2.1, ← (hcongr b T).2.2.1,
    ← (hcongr b T).2.2.2.1, ← hJd] at h
  have hmd : d.m = 1 / (γ * Y) := rfl
  rw [← hmd] at h
  obtain ⟨h1, h2⟩ := h
  have hV0 : 0 ≤ fourthStep_V δ n d x := by
    refine fourthStep_V_nonneg δ n d (fun z => ?_) x
    exact ((hpos p hpU).2.1 z).le
  have hX0 : 0 ≤ fourthStep_V δ n d x / T := div_nonneg hV0 hT0.le
  refine ⟨h1.trans ?_, ?_⟩
  · have hq : 0 ≤ 1 + -(κ * d.β) / T := by
      have e : 1 + -(κ * d.β) / T = 1 / T := by
        have hTd' : T = 1 + κ * d.β := rfl
        rw [eq_div_iff hT0.ne', add_mul, div_mul_cancel₀ _ hT0.ne', hTd']
        ring
      rw [e]
      positivity
    have h3 : -(1 + 2 * n + -(κ * d.β) / T) * (fourthStep_V δ n d x / T) ≤
        -(2 * n) * (fourthStep_V δ n d x / T) :=
      mul_le_mul_of_nonneg_right (by linarith) hX0
    have h4 : ((2 : ℕ) : ℝ) * (2 * ((2 : ℕ) : ℝ) - 1) * Warm.colI d 2 b x / T =
        6 * (Warm.colI d 2 b x / T) := by
      push_cast
      ring
    rw [h4]
    linarith
  · have h5 : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
    have h6 : (1 : ℝ) - 1 / (2 * ((2 : ℕ) : ℝ)) = 3 / 4 := by norm_num
    rw [h6, h5] at h2
    exact h2

/-- `fourthStep_drift` under the tests of §14.8 of Proposition 8 [wa:prop] at ratio one: with
`δ = δ_n`, `J₀ ≤ B_* + 2`, the first displacement `∑_z 𝒫_xz ρ_xz ≤ max 1 K₀` and
`V_x ≤ 1 + κβ` at every `x`, the injection gives `𝓘 ≤ (5/2)(1 + κβ)` and the drift of `X` is
at most `−2nX + 15`, up to the errors of the column estimate. -/
theorem fourthStep_drift_one (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ Cst : ℝ, 0 < Cst ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y 𝔟 Bs K₀ κ : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
      (p : (Site l → ℝ) × ℝ) (n : ℕ) (x : Site l),
    BranchState' H0 E γ Y a C₀ 𝔟 ν U p → 0 ≤ Bs → 1 ≤ n → 0 ≤ κ →
    let d := baseBranch H0 E γ Y ν p
    let δ := fourth_delta Bs K₀ n
    let T : ℝ := 1 + κ * d.β
    d.J 0 ≤ d.m → (∀ z, ∑ y, d.P z y * d.rho z y ≤ max 1 K₀) →
    (∀ z, ∑ y, d.mass y * d.D z y ^ 2 ≤ Bs + 2) → (∀ z, fourthStep_V δ n d z ≤ T) →
    let b : Site l → ℝ := fun z => (δ * d.rho x z) ^ n
    let X : (Site l → ℝ) × ℝ → ℂ := fun q => fourthStep_obs δ n κ (baseBranch H0 E γ Y ν q) x x
    (gen γ X p).re ≤ -(2 * n) * (fourthStep_V δ n d x / T) + 15 +
        Cst * (Warm.colE d 2 b x T + Warm.colE d 2 b x T ^ 2 +
          (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m)) ∧
      Real.sqrt (∑ j, ‖noiseCoef γ X p j‖ ^ 2) ≤
        4 * (fourthStep_V δ n d x / T) ^ (3 / 4 : ℝ) * Warm.colD d 2 b x T +
          Cst * Real.sqrt (d.J 0 / d.m) := by
  obtain ⟨Cst, hCst, hdr⟩ := fourthStep_drift C₀ a 4 hC₀ ha
  refine ⟨Cst, hCst, ?_⟩
  intro l _ H0 E γ Y 𝔟 Bs K₀ κ ν U p n x hst hBs hn hκ d δ T hJ hM hJB hV b X
  obtain ⟨hm, hmass, hDs, hrow⟩ := fourthStep_facts C₀ a hC₀ ha hst
  have hδ : 0 ≤ δ := (fourth_delta_pos hBs K₀ n).le
  have hT1 : 1 ≤ T := by
    have hγ : 0 < γ := hst.2.1
    have h1 : 0 ≤ κ * d.β := by
      refine mul_nonneg hκ ?_
      change 0 ≤ Y ^ 2 * remVar γ p.2
      have : 0 ≤ remVar γ p.2 := mul_nonneg hγ.le (Real.exp_pos _).le
      positivity
    linarith
  have hT0 : 0 < T := by linarith
  have hI : Warm.colI d 2 b x ≤ 5 / 2 * T :=
    fourth_colI_le d hn hBs hm.le (fun z => (hmass z).le) hDs hrow hM hT1 hV hJB x
  have hKT : fourthStep_V δ n d x + Warm.colI d 2 b x ≤ 4 * T := by
    have := hV x
    linarith
  obtain ⟨h1, h2⟩ := hdr l H0 E γ Y 𝔟 δ κ ν U p n x hst hδ hκ hJ hKT
  refine ⟨h1.trans ?_, h2⟩
  have h3 : Warm.colI d 2 b x / T ≤ 5 / 2 := by
    rw [div_le_iff₀ hT0]
    exact hI
  change -(2 * (n : ℝ)) * (fourthStep_V δ n d x / T) + 6 * (Warm.colI d 2 b x / T) +
      Cst * (Warm.colE d 2 b x T + Warm.colE d 2 b x T ^ 2 +
        (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m)) ≤
    -(2 * (n : ℝ)) * (fourthStep_V δ n d x / T) + 15 +
      Cst * (Warm.colE d 2 b x T + Warm.colE d 2 b x T ^ 2 +
        (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m))
  linarith

end Anderson2D.Stage
