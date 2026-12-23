module

public import Anderson2D.Evol.ComparisonClaim
public import Anderson2D.Evol.ComparisonNode
public import Anderson2D.Evol.Inverse
public import Anderson2D.Grid.Scalar
public import Anderson2D.Free.Central
public import Anderson2D.Free.Plane
public import Anderson2D.Free.Moments
public import Anderson2D.Evol.Fourth

/-!
# The step tools of the high ratio

The ratio `X` of §13.3 through `Q`, the derivative caps of its normalized form, the stop `τ_hi`
with its stopping property and prefix bounds, and the stopped coefficient processes of `X_x`
with their predictability.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-- The ratio `X` of §13.3 through `Q = βG∘G`: `X = e^s(γ²Y³)⁻¹∑_j|Q_jx|²/(B(s)y_x²)`. -/
theorem fourthX_eq (E γ Y : ℝ) (hγ : 0 < γ) (hY : 0 < Y) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (B : ℝ → ℝ) (x : Site l) (p : (Site l → ℝ) × ℝ) :
    fourthX E γ Y ν B x p = Real.exp p.2 / (γ ^ 2 * Y ^ 3) *
      ((∑ j, ‖analyticQ (branchCl E γ Y ν p).G (branchCl E γ Y ν p).β j x‖ ^ 2) /
        (B p.2 * (branchCl E γ Y ν p).y x ^ 2)) := by
  set d := branchCl E γ Y ν p with hd
  have hβ : d.β = Y ^ 2 * (γ * (Real.exp p.2)⁻¹) := by
    simp only [hd, branchCl, clData, remVar, Real.exp_neg]
  have hm : d.m = 1 / (γ * Y) := rfl
  have hsum : ∑ j, ‖analyticQ d.G d.β j x‖ ^ 2 = d.β ^ 2 * ∑ j, ‖d.G j x‖ ^ 4 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [analyticQ, of_apply, norm_mul, Complex.norm_real, norm_pow, Real.norm_eq_abs]
    rw [mul_pow, sq_abs]
    ring
  have he : 0 < Real.exp p.2 := Real.exp_pos _
  have key : d.β * d.m = Real.exp p.2 / (γ ^ 2 * Y ^ 3) * d.β ^ 2 := by
    rw [hβ, hm]
    field_simp
  simp only [fourthX]
  rw [← hd, hsum]
  calc d.β * d.m / (B p.2 * d.y x ^ 2) * ∑ j, ‖d.G j x‖ ^ 4 =
        (d.β * d.m) * ((∑ j, ‖d.G j x‖ ^ 4) / (B p.2 * d.y x ^ 2)) := by ring
    _ = (Real.exp p.2 / (γ ^ 2 * Y ^ 3) * d.β ^ 2) *
        ((∑ j, ‖d.G j x‖ ^ 4) / (B p.2 * d.y x ^ 2)) := by rw [key]
    _ = _ := by ring

/-! ### Derivative caps of the normalized ratio -/

section Caps

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Leibniz caps: if the derivatives of order `0` to `3` of `f` and `g` within an open set are
at most `a` and `b` at a point, those of `fg` are at most `8ab`. -/
private theorem hs_mul {W : Set P} (hW : IsOpen W) {f g : P → ℝ} (hf : ContDiffOn ℝ 3 f W)
    (hg : ContDiffOn ℝ 3 g W) {q : P} (hq : q ∈ W) {a b : ℝ}
    (ha : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i f W q‖ ≤ a)
    (hb : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i g W q‖ ≤ b) :
    ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i (fun z => f z * g z) W q‖ ≤ 8 * a * b := by
  intro i hi
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (by norm_num))
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (by norm_num))
  refine (norm_iteratedFDerivWithin_mul_le hf hg hW.uniqueDiffOn hq
    (by exact_mod_cast hi)).trans ?_
  calc ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k f W q‖ *
        ‖iteratedFDerivWithin ℝ (i - k) g W q‖ ≤
        ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * a * b := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 := ha k (hk'.trans hi)
        have h2 := hb (i - k) (by omega)
        have h3 : (0 : ℝ) ≤ i.choose k := Nat.cast_nonneg _
        gcongr
    _ = 2 ^ i * a * b := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring
    _ ≤ 8 * a * b := by
        have h2 : (2 : ℝ) ^ i ≤ 8 := by
          calc (2 : ℝ) ^ i ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hi
            _ = 8 := by norm_num
        have := mul_nonneg ha0 hb0
        nlinarith

/-- Caps of a sum of two functions. -/
private theorem hs_add {W : Set P} (hW : IsOpen W) {f g : P → ℝ} (hf : ContDiffOn ℝ 3 f W)
    (hg : ContDiffOn ℝ 3 g W) {q : P} (hq : q ∈ W) {a b : ℝ}
    (ha : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i f W q‖ ≤ a)
    (hb : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i g W q‖ ≤ b) :
    ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i (fun z => f z + g z) W q‖ ≤ a + b := by
  intro i hi
  have hi' : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
  have e : (fun z => f z + g z) = f + g := rfl
  rw [e, iteratedFDerivWithin_add_apply (hf.contDiffWithinAt hq |>.of_le hi')
    (hg.contDiffWithinAt hq |>.of_le hi') hW.uniqueDiffOn hq]
  exact (norm_add_le _ _).trans (add_le_add (ha i hi) (hb i hi))

/-- A function of the time coordinate alone has the iterated derivatives of the function, cut
down by the projection of norm at most `1`. -/
private theorem hs_snd {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (q : P × ℝ) {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun q : P × ℝ => v q.2) q‖ ≤ ‖iteratedFDeriv ℝ i v q.2‖ := by
  have e : (fun q : P × ℝ => v q.2) = v ∘ (ContinuousLinearMap.snd ℝ P ℝ) := rfl
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hv q (by exact_mod_cast hi)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc _ ≤ ‖iteratedFDeriv ℝ i v q.2‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          fun _ _ => ContinuousLinearMap.norm_snd_le ..
    _ = _ := mul_one _

/-- The derivatives of order `0` to `3` of `t ↦ t^{-2}` at `t ≥ 1/2` are at most `768`. -/
private theorem hs_zpow_two {t : ℝ} (ht : 1 / 2 ≤ t) {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun x : ℝ => x ^ (-2 : ℤ)) t‖ ≤ 768 := by
  have ht0 : 0 < t := by linarith
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_zpow,
    norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hpow : ∀ k : ℕ, k ≤ 5 → |t ^ (-(k : ℤ))| ≤ 32 := by
    intro k hk
    rw [_root_.zpow_neg, zpow_natCast, abs_of_pos (by positivity)]
    have h1 : (1 / 2 : ℝ) ^ k ≤ t ^ k := pow_le_pow_left₀ (by norm_num) ht k
    have h2 : (1 / 2 : ℝ) ^ 5 ≤ (1 / 2) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (32 : ℝ)⁻¹ = (1 / 2) ^ 5 := by norm_num
      _ ≤ _ := h2.trans h1
  interval_cases i
  · have := hpow 2 (by norm_num)
    simp only [Finset.range_zero, Finset.prod_empty, abs_one, one_mul, Nat.cast_zero, sub_zero]
    norm_num at this ⊢
    linarith
  · have := hpow 3 (by norm_num)
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]
    norm_num at this ⊢
    nlinarith [abs_nonneg (t ^ (-3 : ℤ))]
  · have := hpow 4 (by norm_num)
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]
    norm_num at this ⊢
    nlinarith [abs_nonneg (t ^ (-4 : ℤ))]
  · have := hpow 5 (by norm_num)
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]
    norm_num at this ⊢
    nlinarith [abs_nonneg (t ^ (-5 : ℤ))]

/-- The derivatives of order `0` to `3` of `x ↦ b⁻¹x^{-1}` at `x = 1` are at most `6/b`. -/
private theorem hs_zpow_one {b : ℝ} (hb : 0 < b) {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun x : ℝ => b⁻¹ * x ^ (-1 : ℤ)) 1‖ ≤ 6 / b := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field,
    iteratedDeriv_eq_iterate, iter_deriv_zpow, _root_.one_zpow, mul_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_inv, abs_of_pos hb, div_eq_mul_inv, mul_comm 6]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hb.le)
  interval_cases i <;> simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty] <;>
    norm_num

/-- Caps of `1/B` from logarithmic caps of `B`: if `B ≥ b₋ > 0` is `C³` with
`|B^{(j)}| ≤ C_B B` for `j = 1, 2, 3`, the derivatives of order `0` to `3` of `1/B` are at most
`36(1 + C_B)³/b₋`. -/
private theorem hs_inv {B : ℝ → ℝ} {bm CB : ℝ} (hB : ContDiff ℝ 3 B) (hbm : 0 < bm)
    (hCB : 0 ≤ CB) (hlow : ∀ s, bm ≤ B s)
    (hder : ∀ s, ∀ j ∈ Finset.Icc 1 3, |iteratedDeriv j B s| ≤ CB * B s) (s : ℝ) {i : ℕ}
    (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun t => (B t)⁻¹) s‖ ≤ 36 * (1 + CB) ^ 3 / bm := by
  set b := B s with hbdef
  have hb : 0 < b := lt_of_lt_of_le hbm (hlow s)
  let h : ℝ → ℝ := fun t => b⁻¹ * B t
  let g : ℝ → ℝ := fun x => b⁻¹ * x ^ (-1 : ℤ)
  have hgh : (fun t => (B t)⁻¹) = g ∘ h := by
    funext t
    have hBt : 0 < B t := lt_of_lt_of_le hbm (hlow t)
    simp only [Function.comp, g, h, _root_.zpow_neg_one]
    field_simp
  have hhs : h s = 1 := by
    simp only [h, ← hbdef]
    field_simp
  have hgC : ContDiffOn ℝ 3 g (Set.Ioi 0) := by
    have e : g = fun x => b⁻¹ * x⁻¹ := by
      funext x
      simp only [g, _root_.zpow_neg_one]
    rw [e]
    exact contDiffOn_const.mul (contDiffOn_id.inv fun x hx => ne_of_gt hx)
  have hhC : ContDiffOn ℝ 3 h Set.univ := (contDiff_const.mul hB).contDiffOn
  have hcomp := norm_iteratedFDerivWithin_comp_le (n := i) (x := s) (C := 6 / b) (D := 1 + CB)
    hgC hhC (by exact_mod_cast hi) (isOpen_Ioi.uniqueDiffOn) uniqueDiffOn_univ
    (fun t _ => by
      have hBt : 0 < B t := lt_of_lt_of_le hbm (hlow t)
      change 0 < b⁻¹ * B t
      positivity)
    (Set.mem_univ s)
    (fun k hk => by
      rw [hhs, iteratedFDerivWithin_of_isOpen k isOpen_Ioi (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)]
      exact hs_zpow_one hb (hk.trans hi))
    (fun k hk1 hk => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      simp only [h, iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hb]
      have h1 := hder s k (Finset.mem_Icc.mpr ⟨hk1, hk.trans hi⟩)
      have h2 : b⁻¹ * |iteratedDeriv k B s| ≤ CB := by
        rw [inv_mul_le_iff₀ hb]
        linarith
      calc _ ≤ CB := h2
        _ ≤ 1 + CB := by linarith
        _ ≤ (1 + CB) ^ k := le_self_pow₀ (by linarith) (by omega))
  rw [hgh, ← iteratedFDerivWithin_univ]
  refine hcomp.trans ?_
  have hfac : (i.factorial : ℝ) ≤ 6 := by
    interval_cases i <;> norm_num [Nat.factorial]
  have hpow : (1 + CB) ^ i ≤ (1 + CB) ^ 3 := pow_le_pow_right₀ (by linarith) hi
  have h6 : 6 / b ≤ 6 / bm := div_le_div_of_nonneg_left (by norm_num) hbm (hlow s)
  have hp0 : 0 ≤ (1 + CB) ^ i := by positivity
  calc (i.factorial : ℝ) * (6 / b) * (1 + CB) ^ i ≤ 6 * (6 / bm) * (1 + CB) ^ 3 := by
        gcongr
    _ = 36 * (1 + CB) ^ 3 / bm := by ring

/-- The real part as a continuous linear map has norm at most `1`. -/
private theorem hs_reCLM : ‖Complex.reCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simpa using Complex.abs_re_le_norm z

/-- The imaginary part as a continuous linear map has norm at most `1`. -/
private theorem hs_imCLM : ‖Complex.imCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simpa using Complex.abs_im_le_norm z

/-- The embedding of `ℝ` in `ℂ` as a continuous linear map has norm at most `1`. -/
private theorem hs_ofRealCLM : ‖Complex.ofRealCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    simp

end Caps

/-- Derivative caps of `e^s∑_k|w_k|²/(B(s)(Im y)²)` on an open set where `Im y ≥ 1/2`,
`s ≤ S`, and the values and derivatives of order `1` to `3` of `y` and `w_k` are at most `T`,
for a barrier with `B ≥ b₋ > 0` and `|B^{(j)}| ≤ C_B B`. -/
theorem fourthX_caps : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (W : Set ((Site l → ℝ) × ℝ))
    (w : (Site l → ℝ) × ℝ → Site l → ℂ) (y : (Site l → ℝ) × ℝ → ℂ) (B : ℝ → ℝ)
    (T S bm CB : ℝ),
    IsOpen W → 1 ≤ T → 0 < bm → 0 ≤ CB → ContDiff ℝ 3 B → (∀ s, bm ≤ B s) →
    (∀ s, ∀ j ∈ Finset.Icc 1 3, |iteratedDeriv j B s| ≤ CB * B s) →
    ContDiffOn ℝ 3 y W → (∀ k, ContDiffOn ℝ 3 (fun q => w q k) W) →
    (∀ q ∈ W, 1 / 2 ≤ (y q).im ∧ ‖y q‖ ≤ T ∧ q.2 ≤ S ∧ (∀ k, ‖w q k‖ ≤ T) ∧
      ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j y q‖ ≤ T ∧
        ∀ k, ‖iteratedFDeriv ℝ j (fun q' => w q' k) q‖ ≤ T) →
    let X : (Site l → ℝ) × ℝ → ℂ := fun q =>
      ((Real.exp q.2 * (∑ k, ‖w q k‖ ^ 2) / (B q.2 * (y q).im ^ 2) : ℝ) : ℂ)
    ContDiffOn ℝ 3 X W ∧ ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ j X q‖ ≤
        C * (1 + CB) ^ 3 * Real.exp S / bm * (Fintype.card (Site l) : ℝ) * T ^ 6 := by
  refine ⟨8 * (8 * (8 * 16) * 36) * 4608, by norm_num, ?_⟩
  intro l _ W w y B T S bm CB hW hT hbm hCB hB hlow hder hy hw hq X
  have hU : UniqueDiffOn ℝ W := hW.uniqueDiffOn
  have hBpos : ∀ s, 0 < B s := fun s => lt_of_lt_of_le hbm (hlow s)
  have hT0 : 0 ≤ T := by linarith
  -- the four factors
  let fE : (Site l → ℝ) × ℝ → ℝ := fun q => Real.exp q.2
  let fA : (Site l → ℝ) × ℝ → ℝ := fun q => ∑ k, ‖w q k‖ ^ 2
  let fU : (Site l → ℝ) × ℝ → ℝ := fun q => (B q.2)⁻¹
  let fR : (Site l → ℝ) × ℝ → ℝ := fun q => (y q).im ^ (-2 : ℤ)
  have hf : (fun q => (Real.exp q.2 * (∑ k, ‖w q k‖ ^ 2) / (B q.2 * (y q).im ^ 2) : ℝ)) =
      fun q => fE q * fA q * fU q * fR q := by
    funext q
    simp only [fE, fA, fU, fR, _root_.zpow_neg, zpow_ofNat]
    rw [div_eq_mul_inv, mul_inv]
    ring
  -- smoothness
  have hre : ∀ k, ContDiffOn ℝ 3 (fun q => (w q k).re) W := fun k =>
    Complex.reCLM.contDiff.comp_contDiffOn (hw k)
  have him : ∀ k, ContDiffOn ℝ 3 (fun q => (w q k).im) W := fun k =>
    Complex.imCLM.contDiff.comp_contDiffOn (hw k)
  have hyim : ContDiffOn ℝ 3 (fun q => (y q).im) W := Complex.imCLM.contDiff.comp_contDiffOn hy
  have hcE : ContDiffOn ℝ 3 fE W :=
    (Real.contDiff_exp.comp
      (contDiff_snd : ContDiff ℝ 3 (Prod.snd : (Site l → ℝ) × ℝ → ℝ))).contDiffOn
  have hsq : ∀ k, (fun q => ‖w q k‖ ^ 2) = fun q => (w q k).re * (w q k).re +
      (w q k).im * (w q k).im := fun k => by
    funext q
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hcA1 : ∀ k, ContDiffOn ℝ 3 (fun q => ‖w q k‖ ^ 2) W := fun k => by
    rw [hsq k]
    exact ((hre k).mul (hre k)).add ((him k).mul (him k))
  have hcA : ContDiffOn ℝ 3 fA W := ContDiffOn.sum fun k _ => hcA1 k
  have hcU : ContDiffOn ℝ 3 fU W :=
    ((hB.comp (contDiff_snd : ContDiff ℝ 3 (Prod.snd : (Site l → ℝ) × ℝ → ℝ))).inv
      fun q => (hBpos q.2).ne').contDiffOn
  have hR2 : fR = fun q => ((y q).im ^ 2)⁻¹ := by
    funext q
    simp only [fR, _root_.zpow_neg, zpow_ofNat]
  have hcR : ContDiffOn ℝ 3 fR W := by
    rw [hR2]
    exact (hyim.pow 2).inv fun q hq' => pow_ne_zero 2 (by linarith [(hq q hq').1])
  have hcf : ContDiffOn ℝ 3 (fun q => fE q * fA q * fU q * fR q) W :=
    ((hcE.mul hcA).mul hcU).mul hcR
  have hX : X = fun q => Complex.ofRealCLM (fE q * fA q * fU q * fR q) := by
    funext q
    simp only [X, Complex.ofRealCLM_apply]
    rw [show (Real.exp q.2 * (∑ k, ‖w q k‖ ^ 2) / (B q.2 * (y q).im ^ 2) : ℝ) =
      fE q * fA q * fU q * fR q from congrFun hf q]
  have hcX : ContDiffOn ℝ 3 X W := by
    rw [hX]
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hcf
  refine ⟨hcX, fun q hqW j hj => ?_⟩
  obtain ⟨hyq, hyT, hsS, hwT, hdT⟩ := hq q hqW
  -- caps of the four factors at `q`
  have hiW : ∀ {f : (Site l → ℝ) × ℝ → ℝ} (i : ℕ),
      iteratedFDerivWithin ℝ i f W q = iteratedFDeriv ℝ i f q :=
    fun i => iteratedFDerivWithin_of_isOpen i hW hqW
  have hbE : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i fE W q‖ ≤ Real.exp S := by
    intro i hi
    rw [hiW]
    refine (hs_snd Real.contDiff_exp q hi).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr hsS
  have hbw : ∀ k, ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i (fun q => w q k) W q‖ ≤ T := by
    intro k i hi
    rw [iteratedFDerivWithin_of_isOpen i hW hqW]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDeriv_zero]
      exact hwT k
    · exact ((hdT i (Finset.mem_Icc.mpr ⟨hi0, hi⟩)).2 k)
  have hbre : ∀ k, ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i (fun q => (w q k).re) W q‖ ≤ T := by
    intro k i hi
    have e : (fun q => (w q k).re) = Complex.reCLM ∘ (fun q => w q k) := rfl
    rw [e]
    refine (Complex.reCLM.norm_iteratedFDerivWithin_comp_left ((hw k).contDiffWithinAt hqW) hU
      hqW (by exact_mod_cast hi)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hs_reCLM).trans (hbw k i hi)
  have hbim : ∀ k, ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i (fun q => (w q k).im) W q‖ ≤ T := by
    intro k i hi
    have e : (fun q => (w q k).im) = Complex.imCLM ∘ (fun q => w q k) := rfl
    rw [e]
    refine (Complex.imCLM.norm_iteratedFDerivWithin_comp_left ((hw k).contDiffWithinAt hqW) hU
      hqW (by exact_mod_cast hi)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hs_imCLM).trans (hbw k i hi)
  have hbA1 : ∀ k, ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i (fun q => ‖w q k‖ ^ 2) W q‖ ≤
      8 * T * T + 8 * T * T := by
    intro k
    rw [hsq k]
    exact hs_add hW ((hre k).mul (hre k)) ((him k).mul (him k)) hqW
      (hs_mul hW (hre k) (hre k) hqW (hbre k) (hbre k))
      (hs_mul hW (him k) (him k) hqW (hbim k) (hbim k))
  have hbA : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i fA W q‖ ≤
      (Fintype.card (Site l) : ℝ) * (16 * T ^ 2) := by
    intro i hi
    have hi' : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
    have e : fA = ∑ k, fun q => ‖w q k‖ ^ 2 := by
      funext q
      simp only [fA, Finset.sum_apply]
    rw [e, iteratedFDerivWithin_sum_apply hU hqW fun k _ =>
      ((hcA1 k).contDiffWithinAt hqW).of_le hi']
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k, ‖iteratedFDerivWithin ℝ i (fun q => ‖w q k‖ ^ 2) W q‖ ≤
          ∑ _k : Site l, (16 * T ^ 2) :=
          Finset.sum_le_sum fun k _ => (hbA1 k i hi).trans (le_of_eq (by ring))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hbU : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i fU W q‖ ≤ 36 * (1 + CB) ^ 3 / bm := by
    intro i hi
    rw [hiW]
    have hv : ContDiff ℝ 3 (fun t => (B t)⁻¹) := hB.inv fun t => (hBpos t).ne'
    exact (hs_snd hv q hi).trans (hs_inv hB hbm hCB hlow hder q.2 hi)
  have hbR : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i fR W q‖ ≤ 4608 * T ^ 3 := by
    intro i hi
    have e : fR = (fun x : ℝ => x ^ (-2 : ℤ)) ∘ (fun q => (y q).im) := rfl
    have hg : ContDiffOn ℝ 3 (fun x : ℝ => x ^ (-2 : ℤ)) (Set.Ioi 0) := by
      have e2 : (fun x : ℝ => x ^ (-2 : ℤ)) = fun x => (x ^ 2)⁻¹ := by
        funext x
        simp only [_root_.zpow_neg, zpow_ofNat]
      rw [e2]
      exact (contDiffOn_id.pow 2).inv fun x hx => pow_ne_zero 2 (ne_of_gt hx)
    have hcomp := norm_iteratedFDerivWithin_comp_le (n := i) (x := q) (C := 768) (D := T)
      hg hyim (by exact_mod_cast hi) (isOpen_Ioi.uniqueDiffOn) hU
      (fun q' hq' => by
        have := (hq q' hq').1
        change (0 : ℝ) < (y q').im
        linarith) hqW
      (fun k hk => by
        have hpos : (0 : ℝ) < (y q).im := by linarith
        rw [iteratedFDerivWithin_of_isOpen k isOpen_Ioi hpos]
        exact hs_zpow_two hyq (hk.trans hi))
      (fun k hk1 hk => by
        have e3 : (fun q => (y q).im) = Complex.imCLM ∘ y := rfl
        rw [e3]
        refine (Complex.imCLM.norm_iteratedFDerivWithin_comp_left (hy.contDiffWithinAt hqW) hU
          hqW (by exact_mod_cast hk.trans hi)).trans ?_
        refine (mul_le_of_le_one_left (norm_nonneg _) hs_imCLM).trans ?_
        rw [iteratedFDerivWithin_of_isOpen k hW hqW]
        exact ((hdT k (Finset.mem_Icc.mpr ⟨hk1, hk.trans hi⟩)).1).trans
          (le_self_pow₀ hT (by omega)))
    rw [e]
    refine hcomp.trans ?_
    have hfac : (i.factorial : ℝ) ≤ 6 := by
      interval_cases i <;> norm_num [Nat.factorial]
    have hpow : T ^ i ≤ T ^ 3 := pow_le_pow_right₀ hT hi
    calc (i.factorial : ℝ) * 768 * T ^ i ≤ 6 * 768 * T ^ 3 := by gcongr
      _ = 4608 * T ^ 3 := by ring
  -- the product
  have hb1 := hs_mul hW hcE hcA hqW hbE hbA
  have hb2 := hs_mul hW (hcE.mul hcA) hcU hqW hb1 hbU
  have hb3 := hs_mul hW ((hcE.mul hcA).mul hcU) hcR hqW hb2 hbR
  have hj3 : j ≤ 3 := (Finset.mem_Icc.mp hj).2
  have hjW : iteratedFDeriv ℝ j X q = iteratedFDerivWithin ℝ j X W q :=
    (iteratedFDerivWithin_of_isOpen j hW hqW).symm
  rw [hjW, hX]
  have e : (fun q => Complex.ofRealCLM (fE q * fA q * fU q * fR q)) =
      Complex.ofRealCLM ∘ (fun q => fE q * fA q * fU q * fR q) := rfl
  rw [e]
  refine (Complex.ofRealCLM.norm_iteratedFDerivWithin_comp_left (hcf.contDiffWithinAt hqW) hU
    hqW (by exact_mod_cast hj3)).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hs_ofRealCLM).trans ?_
  refine (hb3 j hj3).trans ?_
  have hN : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  have hT5 : T ^ 5 ≤ T ^ 6 := pow_le_pow_right₀ hT (by norm_num)
  have hc0 : 0 ≤ (1 + CB) ^ 3 * Real.exp S / bm * (Fintype.card (Site l) : ℝ) := by positivity
  calc 8 * (8 * (8 * Real.exp S * ((Fintype.card (Site l) : ℝ) * (16 * T ^ 2))) *
        (36 * (1 + CB) ^ 3 / bm)) * (4608 * T ^ 3) =
        8 * (8 * (8 * 16) * 36) * 4608 * ((1 + CB) ^ 3 * Real.exp S / bm *
          (Fintype.card (Site l) : ℝ)) * T ^ 5 := by ring
    _ ≤ 8 * (8 * (8 * 16) * 36) * 4608 * ((1 + CB) ^ 3 * Real.exp S / bm *
          (Fintype.card (Site l) : ℝ)) * T ^ 6 := by gcongr
    _ = _ := by ring

/-! ### Borel measurability of the ratio along the continuation step -/

/-- Complex matrix inversion is Borel. -/
private theorem hs_meas_inv {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) : Measurable fun a => (M a)⁻¹ := by
  have e : (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) =
      fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  have hi : Measurable (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) := by
    rw [e]
    simp only [Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det).measurable.inv).smul
      (continuous_id.matrix_adjugate).measurable
  exact hi.comp h

/-- The resolvent, the width, the field `y` and `J₀` of the data of §13 are Borel functions of
the state and the field. -/
private theorem hs_clData_meas (E γ Y : ℝ) :
    Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).G) ∧
      Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).β) ∧
      (∀ a, Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        (clData E γ Y q.1 q.2).y a)) ∧
      Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).J 0) := by
  set d := fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => clData E γ Y q.1 q.2 with hd
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  have hG : Measurable fun q => (d q).G := by
    simp only [hd, clData]
    exact (continuous_const_smul ((Y⁻¹ : ℝ) : ℂ)).measurable.comp (hs_meas_inv hP.measurable)
  have hβ : Measurable fun q => (d q).β := by
    simp only [hd, clData, remVar]
    fun_prop
  have hm : ∀ q, (d q).m = 1 / (γ * Y) := fun q => rfl
  have hν : ∀ a, Measurable fun q => (d q).ν a := fun a => by
    simp only [hd, clData]
    fun_prop
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a => by
    simp only [RespData.y]
    exact Complex.measurable_im.comp (hν a)
  have hmass : ∀ a, Measurable fun q => (d q).mass a := fun a => by
    simp only [RespData.mass, RespData.h, hm]
    exact ((hβ.div_const _)).mul ((hy a).pow_const 2)
  have hC : ∀ a b, Measurable fun q => (d q).C a b := fun a b => by
    simp only [RespData.C, of_apply]
    have := hG.eval_matrix (i := a) (j := b)
    have h1 := (Real.continuous_sqrt.measurable.comp (hy a))
    have h2 := (Real.continuous_sqrt.measurable.comp (hy b))
    fun_prop
  have hD : ∀ a b, Measurable fun q => (d q).D a b := fun a b => by
    simp only [RespData.D, hm]
    have := hC a b
    have := hmass a
    have := hmass b
    fun_prop
  have hrho : ∀ a b, Measurable fun q => (d q).rho a b := fun a b => by
    simp only [RespData.rho, RespData.h, hm]
    exact measurable_const.mul (Real.continuous_sqrt.measurable.comp (hβ.div_const _))
  have hJ : Measurable fun q => (d q).J 0 := by
    simp only [RespData.J]
    refine Measurable.iSup fun a => Finset.measurable_sum _ fun b _ => ?_
    exact ((hmass b).mul ((hrho a b).pow_const _)).mul ((hD a b).pow_const 2)
  exact ⟨hG, hβ, hy, hJ⟩

/-- The ratio `X_x` of §13.3 at time `s`, along the continuation step from `ν₀`, is a Borel
function of `(Z, ν₀)`. -/
private theorem hs_fourthX_meas (E γ Y ρ : ℝ) (B : ℝ → ℝ) (x : Site l) (s : ℝ) :
    Measurable fun q : (Site l → ℝ) × (Site l → ℂ) =>
      fourthX E γ Y (fun q' => (contStep E γ ρ q' q.2).getD 0) B x (q.1, s) := by
  have h1 : Measurable fun q : (Site l → ℝ) × (Site l → ℂ) => ((q.1, s) : (Site l → ℝ) × ℝ) :=
    measurable_fst.prodMk measurable_const
  have h2 : Measurable fun q : (Site l → ℝ) × (Site l → ℂ) =>
      (((q.1, s), q.2) : ((Site l → ℝ) × ℝ) × (Site l → ℂ)) := h1.prodMk measurable_snd
  have h3 := (contStep_measurable (l := l) E γ ρ).2.comp h2
  have hφ : Measurable fun q : (Site l → ℝ) × (Site l → ℂ) =>
      (((q.1, s), (contStep E γ ρ (q.1, s) q.2).getD 0) : ((Site l → ℝ) × ℝ) × (Site l → ℂ)) :=
    h1.prodMk h3
  obtain ⟨hG, hβ, hy, -⟩ := hs_clData_meas (l := l) E γ Y
  have hΨ : Measurable fun r : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      (clData E γ Y r.1 r.2).β * (1 / (γ * Y)) / (B s * (clData E γ Y r.1 r.2).y x ^ 2) *
        ∑ k, ‖(clData E γ Y r.1 r.2).G k x‖ ^ 4 :=
    ((hβ.mul measurable_const).div (measurable_const.mul ((hy x).pow_const 2))).mul
      (Finset.measurable_sum _ fun k _ => ((hG.eval_matrix (i := k) (j := x)).norm.pow_const 4))
  exact hΨ.comp hφ

/-- Along the continuation step from `ν₀`, the slice `Z ↦ X_x(Z, s₀)` of the ratio of §13.3 is
`C³` at `Z` when the entries of `Q` in column `x` and the field at `x` are `C³` at `(Z, s₀)` and
the step succeeds there. -/
private theorem hs_slice {E γ Y ρ : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (ν₀ : Site l → ℂ) (B : ℝ → ℝ)
    (x : Site l) (s₀ : ℝ) {Z : Site l → ℝ}
    (hQ : ∀ k, ContDiffAt ℝ 3 (fun q => comparisonNode_fn E γ Y ρ (fun d => analyticQ d.G d.β)
      ν₀ q k x) (Z, s₀))
    (hν : ContDiffAt ℝ 3 (fun q => comparisonNode_fn E γ Y ρ (fun d => diagonal d.ν) ν₀ q x x)
      (Z, s₀))
    (hsome : (contStep E γ ρ (Z, s₀) ν₀).isSome) :
    ContDiffAt ℝ 3 (fun Z' => fourthX E γ Y (fun q => (contStep E γ ρ q ν₀).getD 0) B x
      (Z', s₀)) Z := by
  have hfun : (fun Z' => fourthX E γ Y (fun q => (contStep E γ ρ q ν₀).getD 0) B x (Z', s₀)) =
      fun Z' => Real.exp s₀ / (γ ^ 2 * Y ^ 3) *
        ((∑ k, ‖comparisonNode_fn E γ Y ρ (fun d => analyticQ d.G d.β) ν₀ (Z', s₀) k x‖ ^ 2) /
          (B s₀ * (comparisonNode_fn E γ Y ρ (fun d => diagonal d.ν) ν₀ (Z', s₀) x x).im ^ 2)) := by
    funext Z'
    rw [fourthX_eq E γ Y hγ hY _ B x (Z', s₀)]
    simp only [comparisonNode_fn, diagonal_apply_eq, RespData.y, branchCl]
  rw [hfun]
  have hsl : ∀ {F : (Site l → ℝ) × ℝ → ℂ}, ContDiffAt ℝ 3 F (Z, s₀) →
      ContDiffAt ℝ 3 (fun Z' => F (Z', s₀)) Z :=
    fun hF => hF.comp Z (contDiffAt_id.prodMk contDiffAt_const)
  by_cases hb : B s₀ = 0
  · simp only [hb, zero_mul, div_zero, mul_zero]
    exact contDiffAt_const
  · refine contDiffAt_const.mul (ContDiffAt.div ?_ ?_ ?_)
    · exact ContDiffAt.sum fun k _ =>
        (contDiff_norm_sq ℝ (E := ℂ)).contDiffAt.comp Z (hsl (hQ k))
    · exact contDiffAt_const.mul
        ((Complex.imCLM.contDiff.contDiffAt.comp Z (hsl hν)).pow 2)
    · obtain ⟨ν, hν1⟩ := Option.isSome_iff_exists.mp hsome
      have hpos := (contStep_spec hν1).1.2.2 x
      have e : (comparisonNode_fn E γ Y ρ (fun d => diagonal d.ν) ν₀ (Z, s₀) x x).im =
          (ν x).im / Y := by
        simp only [comparisonNode_fn, clData, diagonal_apply_eq, hν1, Option.getD_some,
          Complex.div_ofReal_im]
      refine mul_ne_zero hb (pow_ne_zero 2 ?_)
      rw [e]
      exact (div_pos hpos hY).ne'

/-! ### Derivatives as limits of measurable difference quotients -/

section Limits

variable {α : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

open Filter Topology

/-- A directional derivative, taken where the function is differentiable and `0` elsewhere,
is measurable when every translate along the direction is. -/
private theorem hs_meas_fderiv {mα : MeasurableSpace α} {f : α → E' → ℝ} {x : α → E'}
    {S : Set α} (hS : MeasurableSet S) (u : E')
    (hf : ∀ t : ℝ, Measurable fun ω => f ω (x ω + t • u))
    (hd : ∀ ω ∈ S, DifferentiableAt ℝ (f ω) (x ω)) :
    Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω) u) := by
  have h0 : Measurable fun ω => f ω (x ω) := by simpa using hf 0
  refine measurable_of_tendsto_metrizable (f := fun N : ℕ => S.indicator fun ω =>
    ((N : ℝ) + 1) • (f ω (x ω + ((N : ℝ) + 1)⁻¹ • u) - f ω (x ω))) (fun N => ?_) ?_
  · exact (((hf _).sub h0).const_smul ((N : ℝ) + 1)).indicator hS
  · rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω]
      exact ((hd ω hω).hasFDerivAt.lim_real u).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    · simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds

/-- A second directional derivative, taken where the function is differentiable near the
point and its derivative is differentiable at the point, and `0` elsewhere, is measurable
when every translate along the two directions is. -/
private theorem hs_meas_fderiv2 {mα : MeasurableSpace α} {f : α → E' → ℝ} {x : α → E'}
    {S : Set α} (hS : MeasurableSet S) (u v : E') {r : ℝ} (hr : 0 < r)
    (hf : ∀ t t' : ℝ, Measurable fun ω => f ω (x ω + t • u + t' • v))
    (hd : ∀ ω ∈ S, ∀ z, ‖z - x ω‖ < r → DifferentiableAt ℝ (f ω) z)
    (hd2 : ∀ ω ∈ S, DifferentiableAt ℝ (fderiv ℝ (f ω)) (x ω)) :
    Measurable (S.indicator fun ω => iteratedFDeriv ℝ 2 (f ω) (x ω) ![u, v]) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖u‖ / r)
  have hc : ∀ N : ℕ, ‖((N : ℝ) + N₀ + 1)⁻¹ • u‖ < r := by
    intro N
    have hpos : (0 : ℝ) < (N : ℝ) + N₀ + 1 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_lt_iff₀ hpos]
    rw [div_lt_iff₀ hr] at hN₀
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hmeas : ∀ c : ℝ, ‖c • u‖ < r →
      Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω + c • u) v) := fun c hcu =>
    hs_meas_fderiv hS v (fun t => hf c t) fun ω hω => hd ω hω _ (by simpa using hcu)
  have h0 : Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω) v) := by
    simpa using hmeas 0 (by simpa using hr)
  refine measurable_of_tendsto_metrizable (f := fun N : ℕ => fun ω =>
    ((N : ℝ) + N₀ + 1) • (S.indicator (fun ω => fderiv ℝ (f ω)
      (x ω + ((N : ℝ) + N₀ + 1)⁻¹ • u) v) ω - S.indicator (fun ω => fderiv ℝ (f ω) (x ω) v) ω))
    (fun N => ((hmeas _ (hc N)).sub h0).const_smul ((N : ℝ) + N₀ + 1)) ?_
  rw [tendsto_pi_nhds]
  intro ω
  by_cases hω : ω ∈ S
  · simp only [Set.indicator_of_mem hω]
    rw [iteratedFDeriv_two_apply]
    have hlim := ((hd2 ω hω).hasFDerivAt.lim_real u).comp
      (tendsto_atTop_add_const_right _ (1 : ℝ)
        (tendsto_atTop_add_const_right _ (N₀ : ℝ) tendsto_natCast_atTop_atTop))
    have happ := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hlim
    refine happ.congr fun N => ?_
    simp [Function.comp_def]
  · simp only [Set.indicator_of_notMem hω, sub_zero, smul_zero]
    exact tendsto_const_nhds

end Limits

section Stop

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The stop `τ_hi` of §13.3: the last node `k ≤ n` such that `J₀ ≤ B(s_i)` at every node
`i < k` and both sums of (13.7) stay within `d_M`, `b_M` at every node `i ≤ k`. -/
def hiStop (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (B : ℝ → ℝ) (dM bM : ℝ)
    (ω : GridSpace (Site l) n Ωs) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun k =>
    (∀ i < k, (clData E γ m.im (gridX g γ i ω, gridTime g i)
        ((rootPath E γ ρ m g ω i).getD 0)).J 0 ≤ B (gridTime g i)) ∧
      ∀ i ≤ k, (comparisonInts E γ ρ m g ω i).1 ≤ dM ∧
        (comparisonInts E γ ρ m g ω i).2 ≤ bM).sup id

/-- The last element of an initial segment of `{0, …, n}` is at most `j` exactly when `j ≥ n`
or the segment misses `j + 1`. -/
private theorem hs_sup_le_iff (P : ℕ → Prop) {_ : DecidablePred P}
    (hP : ∀ k k', k' ≤ k → P k → P k') (j : ℕ) :
    ((Finset.range (n + 1)).filter P).sup id ≤ j ↔ (n ≤ j ∨ ¬ P (j + 1)) := by
  rw [Finset.sup_le_iff]
  constructor
  · intro h
    by_cases hn : n ≤ j
    · exact Or.inl hn
    · refine Or.inr fun hP1 => ?_
      have hmem := h (j + 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hP1⟩)
      simp only [id] at hmem
      omega
  · intro h k hk
    obtain ⟨hkr, hkP⟩ := Finset.mem_filter.1 hk
    have hkn := Finset.mem_range.1 hkr
    simp only [id]
    rcases h with hn | hbad
    · omega
    · by_contra hkj
      exact hbad (hP k (j + 1) (by omega) hkP)

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem hs_gridX_measurable (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[gridPast k]
      (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

/-- `J₀` of the data of §13 at node `i` along the continued positive solution is measurable for
the past at `i`. -/
private theorem hs_J_measurable (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (i : ℕ) :
    Measurable[gridPast i] (fun ω : GridSpace (Site l) n Ωs =>
      (clData E γ m.im (gridX g γ i ω, gridTime g i) ((rootPath E γ ρ m g ω i).getD 0)).J 0) := by
  have hJ := (hs_clData_meas (l := l) E γ m.im).2.2.2
  have hq : Measurable[gridPast i] (fun ω : GridSpace (Site l) n Ωs =>
      (((gridX g γ i ω, gridTime g i), (rootPath E γ ρ m g ω i).getD 0) :
        ((Site l → ℝ) × ℝ) × (Site l → ℂ))) :=
    ((hs_gridX_measurable (l := l) (Ωs := Ωs) g γ le_rfl).prodMk measurable_const).prodMk
      (rootPath_measurable (l := l) (Ωs := Ωs) E γ ρ m g i).2
  have h := hJ.comp hq
  exact h

/-- The stop `τ_hi` of §13.3 is a stopping index from node `0`. -/
theorem hiStop_isStopIdx (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (B : ℝ → ℝ) (dM bM : ℝ) :
    IsStopIdx (ι := Site l) 0 (hiStop (Ωs := Ωs) E γ ρ m g B dM bM) := by
  classical
  intro j
  rw [Nat.zero_add]
  have hc := comparisonStop_isStopIdx (Ωs := Ωs) (l := l) E γ ρ m g dM bM j
  rw [Nat.zero_add] at hc
  have hhi : ∀ ω : GridSpace (Site l) n Ωs, hiStop E γ ρ m g B dM bM ω ≤ j ↔
      (n ≤ j ∨ ¬ ((∀ i < j + 1, (clData E γ m.im (gridX g γ i ω, gridTime g i)
        ((rootPath E γ ρ m g ω i).getD 0)).J 0 ≤ B (gridTime g i)) ∧
        ∀ i ≤ j + 1, (comparisonInts E γ ρ m g ω i).1 ≤ dM ∧
          (comparisonInts E γ ρ m g ω i).2 ≤ bM)) := fun ω => by
    unfold hiStop
    exact hs_sup_le_iff _ (fun k k' hk hP => ⟨fun i hi => hP.1 i (by omega),
      fun i hi => hP.2 i (by omega)⟩) j
  have hcs : ∀ ω : GridSpace (Site l) n Ωs, comparisonStop E γ ρ m g dM bM ω ≤ j ↔
      (n ≤ j ∨ ¬ ∀ i ≤ j + 1, (comparisonInts E γ ρ m g ω i).1 ≤ dM ∧
          (comparisonInts E γ ρ m g ω i).2 ≤ bM) := fun ω => by
    unfold comparisonStop
    exact hs_sup_le_iff _ (fun k k' hk hP i hi => hP i (by omega)) j
  have e : {ω : GridSpace (Site l) n Ωs | hiStop E γ ρ m g B dM bM ω ≤ j} =
      {ω | n ≤ j} ∪ ({ω | comparisonStop E γ ρ m g dM bM ω ≤ j} ∪
        ⋃ i ∈ Finset.range (j + 1), {ω : GridSpace (Site l) n Ωs | B (gridTime g i) <
          (clData E γ m.im (gridX g γ i ω, gridTime g i)
            ((rootPath E γ ρ m g ω i).getD 0)).J 0}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_range, exists_prop,
      hhi, hcs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right
        by_cases hA : ∀ i < j + 1, (clData E γ m.im (gridX g γ i ω, gridTime g i)
            ((rootPath E γ ρ m g ω i).getD 0)).J 0 ≤ B (gridTime g i)
        · exact Or.inl (Or.inr fun hQ => h ⟨hA, hQ⟩)
        · push Not at hA
          exact Or.inr hA
    · rintro (h | (h | h) | ⟨i, hi, hJ⟩)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr fun hAQ => h hAQ.2
      · exact Or.inr fun hAQ => absurd (hAQ.1 i hi) (not_le.mpr hJ)
  rw [e]
  refine (MeasurableSet.const _).union (hc.union ?_)
  refine Finset.measurableSet_biUnion _ fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact measurableSet_lt measurable_const
    ((hs_J_measurable (Ωs := Ωs) E γ ρ m g i).mono (gridPast_mono hij) le_rfl)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Up to the stop `τ_hi` of §13.3 both sums of (13.7) stay within `d_M`, `b_M`,
and `J₀ ≤ B(s_i)` at every node `i < τ_hi`. -/
theorem hiStop_prefix (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (B : ℝ → ℝ) {dM bM : ℝ}
    (hdM : 0 ≤ dM) (hbM : 0 ≤ bM) (ω : GridSpace (Site l) n Ωs) :
    (∀ k ≤ min (hiStop E γ ρ m g B dM bM ω) n,
      (comparisonInts E γ ρ m g ω k).1 ≤ dM ∧ (comparisonInts E γ ρ m g ω k).2 ≤ bM) ∧
      ∀ i < hiStop E γ ρ m g B dM bM ω, (clData E γ m.im (gridX g γ i ω, gridTime g i)
        ((rootPath E γ ρ m g ω i).getD 0)).J 0 ≤ B (gridTime g i) := by
  classical
  set S := (Finset.range (n + 1)).filter fun k =>
    (∀ i < k, (clData E γ m.im (gridX g γ i ω, gridTime g i)
        ((rootPath E γ ρ m g ω i).getD 0)).J 0 ≤ B (gridTime g i)) ∧
      ∀ i ≤ k, (comparisonInts E γ ρ m g ω i).1 ≤ dM ∧
        (comparisonInts E γ ρ m g ω i).2 ≤ bM with hS
  have h0 : 0 ∈ S := by
    rw [hS, Finset.mem_filter]
    refine ⟨by simp, fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simp [comparisonInts, hdM, hbM]
  obtain ⟨k₁, hk₁, he⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
  have hstop : hiStop E γ ρ m g B dM bM ω = k₁ := by
    unfold hiStop
    exact he
  rw [hS, Finset.mem_filter] at hk₁
  refine ⟨fun k hk => hk₁.2.2 k ((le_trans hk (min_le_left _ _)).trans hstop.le),
    fun i hi => hk₁.2.1 i (hstop ▸ hi)⟩

/-- The stopped first-order coefficient of `X_x` of §13.3 at node `j`: `∂_{Z_y}` of the ratio
along the continuation step from the root at node `j`, at `(X_j, s_j)`, on a good node, and `0`
otherwise. -/
def hiStep_linProc (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (B : ℝ → ℝ) (x : Site l) (j : ℕ)
    (ω : GridSpace (Site l) n Ωs) (y : Site l) : ℝ := by
  classical
  exact if comparisonStep_good E 𝔪 cg ρ m g ω j then
    fderiv ℝ (fun Z => fourthX E (1 / 𝔪) m.im
      (fun q => (contStep E (1 / 𝔪) ρ q ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0) B x
      (Z, gridTime g j)) (gridX g (1 / 𝔪) j ω) (Pi.single y 1)
  else 0

/-- The stopped second-order coefficient of `X_x` of §13.3 at node `j`: the matrix
`(∂²_{Z_yZ_y'}X_x)` along the continuation step from the root at node `j`, on a good node, and
`0` otherwise. -/
def hiStep_quadProc (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (B : ℝ → ℝ) (x : Site l) (j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℝ := by
  classical
  exact if comparisonStep_good E 𝔪 cg ρ m g ω j then
    of fun y y' => iteratedFDeriv ℝ 2 (fun Z => fourthX E (1 / 𝔪) m.im
      (fun q => (contStep E (1 / 𝔪) ρ q ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0) B x
      (Z, gridTime g j)) (gridX g (1 / 𝔪) j ω) ![Pi.single y 1, Pi.single y' 1]
  else 0

/-- Node times are nonnegative. -/
private theorem hs_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  have h : gridTime g 0 ≤ gridTime g k := by
    simp only [gridTime]
    refine g.strictMono.monotone ?_
    rw [Fin.mk_le_mk]
    exact min_le_min_right n (Nat.zero_le k)
  simp only [gridTime, Nat.zero_min] at h
  rw [← g.time_zero]
  exact h

/-- Node times are at most the last node time. -/
private theorem hs_time_le (g : GridNodes n) (k : ℕ) : gridTime g k ≤ g.time (Fin.last n) := by
  simp only [gridTime]
  exact g.strictMono.monotone (Fin.le_last _)

end Stop

/-- The coefficient processes of `X_x` of §13.3 are predictable: in the window, both stopped
coefficients at node `j` are measurable for the past at `j`. -/
theorem hiStep_measurable (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → ∀ (B : ℝ → ℝ) (x : Site l),
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ j : ℕ, Measurable[gridPast j] (hiStep_linProc (Ωs := Ωs) E 𝔪 cg ρ m g B x j) ∧
      Measurable[gridPast j] (hiStep_quadProc (Ωs := Ωs) E 𝔪 cg ρ m g B x j) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪c, hC1, hA1, hcaps⟩ :=
    comparisonNode_caps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hsm⟩ := comparisonStep_measurable aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨max (max 𝔪c 𝔪s) 1, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT B x ρ j
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have hγ : (0 : ℝ) < 1 / 𝔪 := by
    have : (0 : ℝ) < 𝔪 := by linarith
    positivity
  have hY : 0 < m.im := by
    have h := hm.1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_add,
      zero_mul, add_zero] at h
    exact pos_of_mul_pos_right h hγ.le
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  have hZ : Measurable[gridPast j] (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) j ω) :=
    hs_gridX_measurable (l := l) (Ωs := Ωs) g _ le_rfl
  have hν := (rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g j).2
  set S := {ω : GridSpace (Site l) n Ωs | comparisonStep_good E 𝔪 cg ρ m g ω j} with hSdef
  have hS : MeasurableSet[gridPast j] S :=
    (hsm 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT j).1
  have hr0 : 0 < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) := by
    have : 0 < C₁ := by linarith
    have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  set r₀ := 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) with hr₀
  have hsmooth : ∀ ω ∈ S, ∀ Z : Site l → ℝ, ‖Z - gridX g (1 / 𝔪) j ω‖ < r₀ →
      ContDiffAt ℝ 3 (fun Z' => fourthX E (1 / 𝔪) m.im (fun q => (contStep E (1 / 𝔪) ρ q
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0) B x (Z', gridTime g j)) Z := by
    intro ω hω Z hZr
    obtain ⟨hsome, hc⟩ := hcaps 𝔪 h𝔪c l hl hlC E hE m hm hgap
      (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)
      (hs_time_nonneg g j) ((hs_time_le g j).trans hT) hω.2
    have hopen : IsOpen {q : (Site l → ℝ) × ℝ | ‖q.1 - gridX g (1 / 𝔪) j ω‖ +
        |q.2 - gridTime g j| < r₀} := isOpen_lt (by fun_prop) continuous_const
    have hmem : ((Z, gridTime g j) : (Site l → ℝ) × ℝ) ∈ {q : (Site l → ℝ) × ℝ |
        ‖q.1 - gridX g (1 / 𝔪) j ω‖ + |q.2 - gridTime g j| < r₀} := by
      simpa using hZr
    refine hs_slice hγ hY _ B x _ (fun k => ?_) ?_ (hsome _ hmem)
    · exact ((hc _ (by simp [comparisonNode_obs]) k x).1).contDiffAt (hopen.mem_nhds hmem)
    · exact ((hc _ (by simp [comparisonNode_obs]) x x).1).contDiffAt (hopen.mem_nhds hmem)
  have hfm : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => fourthX E (1 / 𝔪) m.im (fun q => (contStep E (1 / 𝔪) ρ q
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0) B x (z ω, gridTime g j)) :=
    fun z hz => by
      have h := (hs_fourthX_meas (l := l) E (1 / 𝔪) m.im ρ B x (gridTime g j)).comp
        (hz.prodMk hν)
      exact h
  refine ⟨measurable_pi_iff.mpr fun y => ?_, Measurable.of_eval_matrix _ fun y y' => ?_⟩
  · have e : (fun ω => hiStep_linProc E 𝔪 cg ρ m g B x j ω y) =
        S.indicator (fun ω => fderiv ℝ (fun Z => fourthX E (1 / 𝔪) m.im (fun q =>
          (contStep E (1 / 𝔪) ρ q ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0) B x
          (Z, gridTime g j)) (gridX g (1 / 𝔪) j ω) (Pi.single y 1)) := by
      funext ω
      by_cases h : comparisonStep_good E 𝔪 cg ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [hiStep_linProc, h, ↓reduceIte]
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [hiStep_linProc, h, ↓reduceIte]
    rw [e]
    refine hs_meas_fderiv hS _ (fun t => hfm _ (hZ.add measurable_const)) fun ω hω => ?_
    exact (hsmooth ω hω _ (by simpa using hr0)).differentiableAt (by norm_num)
  · have e : (fun ω => hiStep_quadProc E 𝔪 cg ρ m g B x j ω y y') =
        S.indicator (fun ω => iteratedFDeriv ℝ 2 (fun Z => fourthX E (1 / 𝔪) m.im (fun q =>
          (contStep E (1 / 𝔪) ρ q ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0) B x
          (Z, gridTime g j)) (gridX g (1 / 𝔪) j ω) ![Pi.single y 1, Pi.single y' 1]) := by
      funext ω
      by_cases h : comparisonStep_good E 𝔪 cg ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [hiStep_quadProc, h, ↓reduceIte, of_apply]
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [hiStep_quadProc, h, ↓reduceIte, Matrix.zero_apply]
    rw [e]
    refine hs_meas_fderiv2 hS _ _ hr0
      (fun t t' => hfm _ ((hZ.add measurable_const).add measurable_const))
      (fun ω hω z hz => (hsmooth ω hω z hz).differentiableAt (by norm_num)) fun ω hω => ?_
    exact ((hsmooth ω hω _ (by simpa using hr0)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)


end Anderson2D.Evol
