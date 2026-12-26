module

public import AndersonEdge.Current.EdgeDrift
public import AndersonEdge.Current.EdgeJoint

/-!
# The drift of `E₂` up to the second variations (§52.3)

The generator of `½E₂` for a function that is `1`-Lipschitz for the torus distance: the bare part
is not positive and the first variation along `v` is bounded.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial Anderson2D.Native

noncomputable section

namespace AndersonEdge.Current

variable {L : ℕ} [NeZero L]

/-! ### The drift bound up to the second variations -/

/-- Weighted Cauchy–Schwarz: `(∑ab)² ≤ (∑wa²)(∑b²/w)` for `w > 0`. -/
private lemma var_wcs {ι : Type*} [Fintype ι] (w a b : ι → ℝ) (hw : ∀ x, 0 < w x) :
    (∑ x, a x * b x) ^ 2 ≤ (∑ x, w x * a x ^ 2) * ∑ x, b x ^ 2 / w x := by
  have e : ∑ x, a x * b x = ∑ x, (Real.sqrt (w x) * a x) * (b x / Real.sqrt (w x)) :=
    Finset.sum_congr rfl fun x _ => by
      have := (Real.sqrt_pos.2 (hw x)).ne'
      field_simp
  have e1 : ∀ x, (Real.sqrt (w x) * a x) ^ 2 = w x * a x ^ 2 := fun x => by
    rw [mul_pow, Real.sq_sqrt (hw x).le]
  have e2 : ∀ x, (b x / Real.sqrt (w x)) ^ 2 = b x ^ 2 / w x := fun x => by
    rw [div_pow, Real.sq_sqrt (hw x).le]
  rw [e]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
  simp only [e1, e2]

/-- `ρ⁴ ≤ 1 + ρ^k` for `ρ ≥ 0`, `k ≥ 4`. -/
private lemma var_rho4 (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ) (hk : 4 ≤ k) : ρ ^ 4 ≤ 1 + ρ ^ k := by
  rcases le_total ρ 1 with h | h
  · have : ρ ^ 4 ≤ 1 := pow_le_one₀ hρ h
    have : 0 ≤ ρ ^ k := pow_nonneg hρ k
    linarith
  · have : ρ ^ 4 ≤ ρ ^ k := pow_le_pow_right₀ h hk
    linarith

/-- (40.14) of the bulk paper after the bare part and the first variation: the drift of `½E₂` is
at most `C V (1 + J)`, `V = L²`, plus the second variations
`∑_k (½D²_{z_k} − ½D²_{−Z_k})`, `z_k = −ξ_k`. -/
theorem edge_reduce (q : ℝ) (k n : ℕ) (C₀ Cn κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1)
    (hk : Even k ∧ 12 ≤ k) (hn : k + 20 ≤ n) (hC : 0 < C₀ ∧ 0 < Cn) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (L : ℕ) [NeZero L] (Y E δ γ env : ℝ) (v₀ a : Site L → ℝ)
      (G : CellGrid L) (Z : Site L → ℝ) (s : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s →
      (∀ x, 0 ≤ a x) →
      EdgeTests (ctSt Y E δ γ v₀ a s Z) q env C₀ Cn n G →
      G.Comparable κm κp (ellOf (ctSt Y E δ γ v₀ a s Z)) →
      1 / (ctSt Y E δ γ v₀ a s Z).h ≤ (L : ℝ) ^ 2 →
      ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ torusDist x y) →
        ctGen Y E δ γ v₀ a (fun d => ctEnergy (ctTwo Y δ a d) f) Z s ≤
          Cst * (L : ℝ) ^ 2 *
            (1 + ctJ k (ctSt Y E δ γ v₀ a s Z) (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))) +
          ∑ j, (variation_halfD2 (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))
              (-(ctSt Y E δ γ v₀ a s Z).ξ j) f -
            variation_halfD2 (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))
              (-(ctSt Y E δ γ v₀ a s Z).Zdir j) f) := by
  obtain ⟨C1, hC1, hD⟩ := edge_drift q k n C₀ Cn κm κp hq hk hn hC hκ
  obtain ⟨C2, hC2, hJ⟩ := edge_joint q k n C₀ Cn κm κp hq hk hn hC hκ
  refine ⟨5 * (C1 * Real.sqrt C2), by positivity, ?_⟩
  intro L _ Y E δ γ env v₀ a G Z s hY hδ hγ hγ1 hs ha hT hG hL f hf
  rw [variation_decomp Y E δ γ v₀ a hY hδ hγ ha f Z s]
  obtain ⟨-, -, hv3, -, -, -⟩ := hD L Y E δ γ s env (v₀ + Y⁻¹ • Z) a G hY hδ hγ hγ1 hs ha hT
    hG hL
  have hJ' := hJ L Y E δ γ s env (v₀ + Y⁻¹ • Z) a G hY hδ hγ hγ1 hs ha hT hG hL
  obtain ⟨hTs, hIm, -, hcon, hcol⟩ := ct_full Y E δ γ s (v₀ + Y⁻¹ • Z) a hY hδ hγ ha
  set d := ctSt Y E δ γ v₀ a s Z with hd
  set T := ctTwo Y δ a d with hTdef
  obtain ⟨-, -, hy, -, -, -⟩ := regResponse_facts Y E δ γ v₀ a hY hδ hγ ha (Z, s)
  have hy' : ∀ x, 0 < d.y x := hy
  have hm : d.m = 1 / γ := by rw [hd]; simp only [ctSt, ctRegState]
  have hm0 : 0 < d.m := by rw [hm]; positivity
  have hβ0 : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hh0 : 0 < d.h := by simp only [RespData.h]; positivity
  have hmh : d.m * d.h = d.β := by
    simp only [RespData.h]
    field_simp
  have hsym : ∀ i j, T i j = T j i := fun i j => by
    have h := congrFun (congrFun hTs j) i
    rw [Matrix.transpose_apply] at h
    exact h
  have hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ) := by
    intro i j
    have := congrFun (congrFun hIm i) j
    simp only [of_apply, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def] at this
    exact this.symm
  have hcon' : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2 := hcon
  have hcol' : ∀ x, ∑ i, ‖T i (Sum.inl x)‖ ^ 2 = d.β * d.y x ^ 2 := hcol
  have hc : ∀ x, 0 < d.β * d.y x ^ 2 := fun x => by have := hy' x; positivity
  -- the negative square
  have hNS : variation_negSq T (fun j => -d.Zdir j) f ≤ 0 := by
    refine variation_negSq_nonpos T hsym _ hc hcol' _
      (fun j => -(((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ))) ?_ ?_ f
    · intro j x
      change -(d.Zdir j x) = _
      unfold RespData.Zdir
      split_ifs <;> simp
    · intro j
      have hmass : 0 < d.m * d.mass j := by
        simp only [RespData.mass]; have := hy' j; positivity
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
        Real.sq_sqrt hmass.le]
      simp only [RespData.mass]
      rw [← hmh]
      have := (hy' j).ne'
      field_simp
  -- the first variation along `v`
  set N : Site L → ℝ := fun x => ∑ i, (f (twoSite i) - f x) ^ 2 * ‖T i (Sum.inl x)‖ ^ 2
    with hN
  have hDv := variation_var1_drift_le T hsym hopt hcon' d.v f
  set Hs : Site L → ℝ := fun x => ctHsq k d T x with hHs
  have hN2 : ∀ x, N x ^ 2 ≤ (d.β * d.y x ^ 2) ^ 2 * Hs x / d.h ^ 2 := by
    intro x
    set ρ : Site L ⊕ Site L → ℝ := fun i => d.rho (twoSite i) x with hρ
    have hρ0 : ∀ i, 0 ≤ ρ i := fun i => by
      simp only [hρ, RespData.rho]; positivity
    have hle : N x ≤ (∑ i, ρ i ^ 2 * ‖T i (Sum.inl x)‖ ^ 2) / d.h := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : (f (twoSite i) - f x) ^ 2 ≤ ρ i ^ 2 / d.h := by
        have := hf (twoSite i) x
        have h2 : (f (twoSite i) - f x) ^ 2 ≤ (torusDist (twoSite i) x : ℝ) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        have h3 : ρ i ^ 2 / d.h = (torusDist (twoSite i) x : ℝ) ^ 2 := by
          simp only [hρ, RespData.rho]
          rw [mul_pow, Real.sq_sqrt hh0.le]
          field_simp
        rw [h3]
        exact h2
      calc (f (twoSite i) - f x) ^ 2 * ‖T i (Sum.inl x)‖ ^ 2 ≤
          ρ i ^ 2 / d.h * ‖T i (Sum.inl x)‖ ^ 2 := by gcongr
        _ = ρ i ^ 2 * ‖T i (Sum.inl x)‖ ^ 2 / d.h := by ring
    have hN0 : 0 ≤ N x := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hM : (∑ i, ρ i ^ 2 * ‖T i (Sum.inl x)‖ ^ 2) ^ 2 ≤ (d.β * d.y x ^ 2) ^ 2 * Hs x := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖T i (Sum.inl x)‖)
        (fun i => ρ i ^ 2 * ‖T i (Sum.inl x)‖)
      have e1 : ∑ i, ‖T i (Sum.inl x)‖ * (ρ i ^ 2 * ‖T i (Sum.inl x)‖) =
          ∑ i, ρ i ^ 2 * ‖T i (Sum.inl x)‖ ^ 2 := Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∑ i, (ρ i ^ 2 * ‖T i (Sum.inl x)‖) ^ 2 ≤
          ∑ i, (1 + d.rho (twoSite i) x ^ k) * ‖T i (Sum.inl x)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          rw [mul_pow, ← pow_mul]
          gcongr
          exact var_rho4 _ (hρ0 i) k (by omega)
      have e3 : ∑ i, (1 + d.rho (twoSite i) x ^ k) * ‖T i (Sum.inl x)‖ ^ 2 =
          (d.β * d.y x ^ 2) * Hs x := by
        simp only [hHs, ctHsq, add_mul, one_mul, Finset.sum_add_distrib, hcol' x]
        have := (hy' x).ne'
        field_simp
      rw [e1, hcol' x] at hcs
      calc _ ≤ _ := hcs
        _ ≤ (d.β * d.y x ^ 2) * ∑ i, (1 + d.rho (twoSite i) x ^ k) * ‖T i (Sum.inl x)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left e2 (hc x).le
        _ = _ := by rw [e3]; ring
    calc N x ^ 2 ≤ ((∑ i, ρ i ^ 2 * ‖T i (Sum.inl x)‖ ^ 2) / d.h) ^ 2 :=
          pow_le_pow_left₀ hN0 hle 2
      _ = (∑ i, ρ i ^ 2 * ‖T i (Sum.inl x)‖ ^ 2) ^ 2 / d.h ^ 2 := by rw [div_pow]
      _ ≤ (d.β * d.y x ^ 2) ^ 2 * Hs x / d.h ^ 2 := by gcongr
  -- the weighted sums
  set P := ∑ x, d.mass x * ‖d.v x‖ ^ 2 with hP
  set Q := ∑ x, d.β * d.y x ^ 2 * Hs x with hQ
  set J := ctJ k d T with hJdef
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    simp only [RespData.mass]; have := hy' x; positivity
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun x _ => mul_nonneg (hmass x).le (sq_nonneg _)
  have hJ0 : 0 ≤ J := by
    simp only [hJdef, ctJ]
    refine div_nonneg (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (pow_nonneg ?_ _) (sq_nonneg _)) (by positivity)
    simp only [RespData.rho]; positivity
  have hv3' : Real.sqrt P ≤ C1 * Real.sqrt (d.h * (L : ℝ) ^ 2) / d.m := hv3
  have hPle : P ≤ C1 ^ 2 * (d.h * (L : ℝ) ^ 2) / d.m ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv3' 2
    rw [Real.sq_sqrt hP0, div_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
    exact h1
  have hR0 : 0 ≤ ∑ b, ∑ x, (1 + d.rho b x) ^ k * ‖T (Sum.inr b) (Sum.inl x)‖ ^ 2 :=
    Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ => mul_nonneg (pow_nonneg (by
      simp only [RespData.rho]; positivity) _) (sq_nonneg _)
  have hJ'' : Q + ∑ b, ∑ x, (1 + d.rho b x) ^ k * ‖T (Sum.inr b) (Sum.inl x)‖ ^ 2 ≤
      C2 * d.β * (L : ℝ) ^ 2 * (1 + J) := hJ'
  have hQle : Q ≤ C2 * d.β * (L : ℝ) ^ 2 * (1 + J) := by linarith
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (by
    simp only [hHs, ctHsq]
    have : 0 ≤ (d.β * d.y x ^ 2)⁻¹ * ∑ i, d.rho (twoSite i) x ^ k * ‖T i (Sum.inl x)‖ ^ 2 :=
      mul_nonneg (inv_nonneg.2 (hc x).le) (Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg
        (by simp only [RespData.rho]; positivity) _) (sq_nonneg _))
    linarith)
  have hNm : ∑ x, N x ^ 2 / d.mass x ≤ d.β / d.h ^ 3 * Q := by
    rw [hQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := hmass x
    calc N x ^ 2 / d.mass x ≤ (d.β * d.y x ^ 2) ^ 2 * Hs x / d.h ^ 2 / d.mass x := by
          gcongr
          exact hN2 x
      _ = d.β / d.h ^ 3 * (d.β * d.y x ^ 2 * Hs x) := by
          simp only [RespData.mass]
          have := (hy' x).ne'
          field_simp
  set X := ∑ x, ‖d.v x‖ * N x with hX
  have hN0 : ∀ x, 0 ≤ N x := fun x =>
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (hN0 x)
  have hX2 : X ^ 2 ≤ (C1 * Real.sqrt C2 * (L : ℝ) ^ 2 * (1 + J)) ^ 2 := by
    have h1 := var_wcs d.mass (fun x => ‖d.v x‖) N hmass
    have h2 : P * ∑ x, N x ^ 2 / d.mass x ≤
        (C1 ^ 2 * (d.h * (L : ℝ) ^ 2) / d.m ^ 2) * (d.β / d.h ^ 3 * (C2 * d.β * (L : ℝ) ^ 2 *
          (1 + J))) := by
      refine mul_le_mul hPle (hNm.trans ?_) (Finset.sum_nonneg fun x _ =>
        div_nonneg (sq_nonneg _) (hmass x).le) (by positivity)
      exact mul_le_mul_of_nonneg_left hQle (by positivity)
    have h3 : (C1 ^ 2 * (d.h * (L : ℝ) ^ 2) / d.m ^ 2) * (d.β / d.h ^ 3 * (C2 * d.β *
        (L : ℝ) ^ 2 * (1 + J))) = C1 ^ 2 * C2 * (L : ℝ) ^ 4 * (1 + J) := by
      rw [← hmh]
      field_simp
    have h4 : C1 ^ 2 * C2 * (L : ℝ) ^ 4 * (1 + J) ≤
        (C1 * Real.sqrt C2 * (L : ℝ) ^ 2 * (1 + J)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC2.le]
      have : (1 + J) ≤ (1 + J) ^ 2 := by nlinarith
      have : 0 ≤ C1 ^ 2 * C2 * (L : ℝ) ^ 4 := by positivity
      calc C1 ^ 2 * C2 * (L : ℝ) ^ 4 * (1 + J) ≤ C1 ^ 2 * C2 * (L : ℝ) ^ 4 * (1 + J) ^ 2 := by
            gcongr
        _ = _ := by ring
    calc X ^ 2 ≤ P * ∑ x, N x ^ 2 / d.mass x := h1
      _ ≤ _ := h2
      _ = _ := h3
      _ ≤ _ := h4
  have hXle : X ≤ C1 * Real.sqrt C2 * (L : ℝ) ^ 2 * (1 + J) :=
    (pow_le_pow_iff_left₀ hX0 (by positivity) two_ne_zero).1 hX2
  have hDv' := le_abs_self (variation_var1 T (T * diagonal (variation_act d.v) * T)
    (variation_imAct d.v) f)
  nlinarith

end AndersonEdge.Current
