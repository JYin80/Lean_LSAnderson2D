module

public import Anderson2D.Flow.DerivCaps

/-!
# Caps of `𝓛` and of `Q` along the run

Caps of iterated derivatives on open sets under sums, products and constants, their passage to
joint caps on product balls, the entries of `𝓛 = Γ − T⁰` as a polynomial in `e^{−s}`, `Im ν` and
the entries of `G' = 𝔪G`, the values at a capped gapped point, and the caps of a complex function
from those of its real and imaginary parts (§9.1.3).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Flow

section Bnd

open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {K : ℝ}

/-- Caps `K^m` on `U` give caps `K^{m'}` for `m ≤ m'` and `K ≥ 1`. -/
theorem runHypCaps_bnd_mono {g : X → ℝ} {m m' : ℕ} (hK : 1 ≤ K)
    (h : derivCaps_bnd U K g m) (hm : m ≤ m') : derivCaps_bnd U K g m' :=
  ⟨h.1, fun p hp i hi => (h.2 p hp i hi).trans (pow_le_pow_right₀ hK hm)⟩

/-- Caps on `U` pass to a function equal to it on `U`. -/
theorem runHypCaps_bnd_congr {f g : X → ℝ} {m : ℕ} (h : derivCaps_bnd U K f m)
    (he : ∀ p ∈ U, g p = f p) : derivCaps_bnd U K g m := by
  refine ⟨h.1.congr he, fun p hp i hi => ?_⟩
  rw [iteratedFDerivWithin_congr (fun y hy => he y hy) hp]
  exact h.2 p hp i hi

/-- A constant of norm at most `K^m` has caps `K^m`. -/
theorem runHypCaps_bnd_const (c : ℝ) {m : ℕ} (hc : ‖c‖ ≤ K ^ m) (hKm : 0 ≤ K ^ m) :
    derivCaps_bnd U K (fun _ : X => c) m := by
  refine ⟨contDiffOn_const, fun p _ i _ => ?_⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [norm_iteratedFDerivWithin_zero]
    exact hc
  · rw [iteratedFDerivWithin_const_of_ne h.ne' c U]
    simpa using hKm

/-- Caps `K^m` of `a` and `b` give caps `K^{m+1}` of `a + b` on the open set `U`, `K ≥ 2`. -/
theorem runHypCaps_bnd_add (hU : IsOpen U) (hK : 2 ≤ K) {a b : X → ℝ} {m : ℕ}
    (ha : derivCaps_bnd U K a m) (hb : derivCaps_bnd U K b m) :
    derivCaps_bnd U K (fun p => a p + b p) (m + 1) := by
  refine ⟨ha.1.add hb.1, fun p hp i hi => ?_⟩
  have e := iteratedFDerivWithin_add_apply ((ha.1 p hp).of_le (by exact_mod_cast hi))
    ((hb.1 p hp).of_le (by exact_mod_cast hi)) hU.uniqueDiffOn hp
  have e' : iteratedFDerivWithin ℝ i (fun p => a p + b p) U p =
      iteratedFDerivWithin ℝ i a U p + iteratedFDerivWithin ℝ i b U p := e
  rw [e']
  refine (norm_add_le _ _).trans ?_
  have hKm : 0 ≤ K ^ m := pow_nonneg (by linarith) m
  calc _ ≤ K ^ m + K ^ m := add_le_add (ha.2 p hp i hi) (hb.2 p hp i hi)
    _ ≤ K * K ^ m := by nlinarith
    _ = K ^ (m + 1) := by ring

/-- Caps `K^m` of `a` and `b` give caps `K^{m+1}` of `a − b` on the open set `U`, `K ≥ 2`. -/
theorem runHypCaps_bnd_sub (hU : IsOpen U) (hK : 2 ≤ K) {a b : X → ℝ} {m : ℕ}
    (ha : derivCaps_bnd U K a m) (hb : derivCaps_bnd U K b m) :
    derivCaps_bnd U K (fun p => a p - b p) (m + 1) := by
  refine ⟨ha.1.sub hb.1, fun p hp i hi => ?_⟩
  have e := iteratedFDerivWithin_sub_apply ((ha.1 p hp).of_le (by exact_mod_cast hi))
    ((hb.1 p hp).of_le (by exact_mod_cast hi)) hU.uniqueDiffOn hp
  have e' : iteratedFDerivWithin ℝ i (fun p => a p - b p) U p =
      iteratedFDerivWithin ℝ i a U p - iteratedFDerivWithin ℝ i b U p := e
  rw [e']
  refine (norm_sub_le _ _).trans ?_
  have hKm : 0 ≤ K ^ m := pow_nonneg (by linarith) m
  calc _ ≤ K ^ m + K ^ m := add_le_add (ha.2 p hp i hi) (hb.2 p hp i hi)
    _ ≤ K * K ^ m := by nlinarith
    _ = K ^ (m + 1) := by ring

/-- Caps `K^{m₁}` of `a` and `K^{m₂}` of `b` give caps `K^{m₁+m₂+1}` of `ab` on the open set
`U`, `K ≥ 8` (Leibniz up to order 3). -/
theorem runHypCaps_bnd_mul (hU : IsOpen U) (hK : 8 ≤ K) {a b : X → ℝ} {m₁ m₂ : ℕ}
    (ha : derivCaps_bnd U K a m₁) (hb : derivCaps_bnd U K b m₂) :
    derivCaps_bnd U K (fun p => a p * b p) (m₁ + m₂ + 1) := by
  refine ⟨ha.1.mul hb.1, fun p hp i hi => ?_⟩
  refine (norm_iteratedFDerivWithin_mul_le ha.1 hb.1 hU.uniqueDiffOn hp
    (by exact_mod_cast hi)).trans ?_
  have hK0 : 0 ≤ K := by linarith
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j a U p‖ *
        ‖iteratedFDerivWithin ℝ (i - j) b U p‖ ≤
        ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * K ^ m₁ * K ^ m₂ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        gcongr
        · exact ha.2 p hp j (hj'.trans hi)
        · exact hb.2 p hp (i - j) ((Nat.sub_le i j).trans hi)
    _ = 2 ^ i * (K ^ m₁ * K ^ m₂) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
        congr 1
        exact_mod_cast Nat.sum_range_choose i
    _ ≤ 8 * (K ^ m₁ * K ^ m₂) := by
        gcongr
        calc (2 : ℝ) ^ i ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hi
          _ = 8 := by norm_num
    _ ≤ K * (K ^ m₁ * K ^ m₂) := by gcongr
    _ = K ^ (m₁ + m₂ + 1) := by ring

/-- From pointwise `C³`, derivative and value bounds on the open set `U`. -/
theorem runHypCaps_bnd_ofPt (hU : IsOpen U) {g : X → ℝ} {m : ℕ}
    (hd : ∀ p ∈ U, ContDiffAt ℝ 3 g p ∧ ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i g p‖ ≤ K ^ m)
    (h0 : ∀ p ∈ U, ‖g p‖ ≤ K ^ m) : derivCaps_bnd U K g m := by
  refine ⟨fun p hp => (hd p hp).1.contDiffWithinAt, fun p hp i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [norm_iteratedFDerivWithin_zero]
    exact h0 p hp
  · rw [iteratedFDerivWithin_of_isOpen i hU hp]
    exact (hd p hp).2 i (Finset.mem_Icc.mpr ⟨h, hi⟩)

end Bnd

section Lap

variable {l : ℕ} [NeZero l]

/-- Caps `K^m ≤ B` on an open set containing the product ball of radius `r` around `(Z, s)`
give the joint cap `(r, B)` there. -/
theorem runHypCaps_bnd_joint {U : Set ((Site l → ℝ) × ℝ)} {K : ℝ} (hU : IsOpen U)
    {F : (Site l → ℝ) × ℝ → ℝ} {m : ℕ} (h : derivCaps_bnd U K F m) {Z : Site l → ℝ} {s r B : ℝ}
    (hsub : ∀ (Z' : Site l → ℝ) (s' : ℝ), ‖Z' - Z‖ ≤ r → |s' - s| ≤ r → (Z', s') ∈ U)
    (hB : K ^ m ≤ B) : JointCap F Z s r B := by
  intro Z' s' hZ hs
  have hp := hsub Z' s' hZ hs
  refine ⟨h.1.contDiffAt (hU.mem_nhds hp), fun i hi => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i hU hp]
  exact (h.2 _ hp i (Finset.mem_Icc.mp hi).2).trans hB

/-- A point of the open ball of radius `r` around `(Z, s)` is within `r` in both coordinates. -/
theorem runHypCaps_ball {Z : Site l → ℝ} {s r : ℝ} {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ Metric.ball (Z, s) r) : ‖p.1 - Z‖ < r ∧ |p.2 - s| < r := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
  exact ⟨by simpa [dist_eq_norm] using hp.1, by simpa [Real.dist_eq] using hp.2⟩

/-- On the open ball of radius `r ≤ ρ`, a functional with joint caps `(ρ, B)` at `(Z, s)` and
values at most `B` has caps `B` there. -/
theorem runHypCaps_bnd_of_cap {F : (Site l → ℝ) × ℝ → ℝ} {Z : Site l → ℝ} {s r ρ B K : ℝ}
    (hF : JointCap F Z s ρ B) (hr : r ≤ ρ) (hBK : B ≤ K)
    (hval : ∀ p ∈ Metric.ball (Z, s) r, ‖F p‖ ≤ K) :
    derivCaps_bnd (Metric.ball (Z, s) r) K F 1 := by
  refine runHypCaps_bnd_ofPt Metric.isOpen_ball (fun p hp => ?_) (fun p hp => by
    simpa using hval p hp)
  obtain ⟨h1, h2⟩ := runHypCaps_ball hp
  obtain ⟨hc, hb⟩ := hF p.1 p.2 (h1.le.trans hr) (h2.le.trans hr)
  exact ⟨hc, fun i hi => by simpa using (hb i hi).trans hBK⟩

/-- On the open ball of radius `r ≤ ρ`, a functional with joint caps `(ρ, B)` at `(Z, s)`
moves by at most `Br` from its value at the centre. -/
theorem runHypCaps_mvt {F : (Site l → ℝ) × ℝ → ℝ} {Z : Site l → ℝ} {s r ρ B : ℝ}
    (hF : JointCap F Z s ρ B) (hr : r ≤ ρ) :
    ∀ p ∈ Metric.ball (Z, s) r, |F p - F (Z, s)| ≤ B * r := by
  intro p hp
  have hdiff : ∀ x ∈ Metric.ball (Z, s) r, DifferentiableAt ℝ F x ∧ ‖fderiv ℝ F x‖ ≤ B := by
    intro x hx
    obtain ⟨h1, h2⟩ := runHypCaps_ball hx
    obtain ⟨hc, hb⟩ := hF x.1 x.2 (h1.le.trans hr) (h2.le.trans hr)
    refine ⟨hc.differentiableAt (by norm_num), ?_⟩
    rw [← norm_iteratedFDeriv_one]
    exact hb 1 (by simp)
  have hc : (Z, s) ∈ Metric.ball (Z, s) r :=
    Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hp))
  have h := (convex_ball (Z, s) r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hdiff x hx).1) (fun x hx => (hdiff x hx).2) hc hp
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  have hB : 0 ≤ B := (norm_nonneg _).trans (hdiff p hp).2
  exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hp).le) hB

/-- `p ↦ e^{−p₂}` on the open ball of radius `r ≤ 1` around `(Z, s)`, `s ≥ 0`: all derivatives
at most `3`. -/
theorem runHypCaps_bnd_exp {Z : Site l → ℝ} {s r K : ℝ} (hs : 0 ≤ s) (hr : r ≤ 1)
    (hK : 3 ≤ K) :
    derivCaps_bnd (Metric.ball (Z, s) r) K (fun p : (Site l → ℝ) × ℝ => Real.exp (-p.2)) 1 := by
  set L : (Site l → ℝ) × ℝ →L[ℝ] ℝ := -ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ with hL
  have hLn : ‖L‖ ≤ 1 := by
    rw [hL, norm_neg]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa using norm_snd_le x
  have e : (fun p : (Site l → ℝ) × ℝ => Real.exp (-p.2)) = Real.exp ∘ L := by
    funext p
    simp [hL]
  have hval : ∀ p ∈ Metric.ball (Z, s) r, Real.exp (-p.2) ≤ 3 := by
    intro p hp
    have h2 := (runHypCaps_ball hp).2
    have h3 : -p.2 ≤ 1 := by linarith [neg_abs_le (p.2 - s)]
    calc Real.exp (-p.2) ≤ Real.exp 1 := Real.exp_le_exp.2 h3
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  refine runHypCaps_bnd_ofPt Metric.isOpen_ball (fun p hp => ⟨?_, fun i hi => ?_⟩) (fun p hp => ?_)
  · rw [e]
    exact (Real.contDiff_exp.comp L.contDiff).contDiffAt
  · rw [e, L.iteratedFDeriv_comp_right Real.contDiff_exp p (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hprod : ∏ _ : Fin i, ‖L‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hLn
    have hLp : L p = -p.2 := by simp [hL]
    rw [hLp, pow_one]
    calc Real.exp (-p.2) * ∏ _ : Fin i, ‖L‖ ≤ 3 * 1 :=
          mul_le_mul (hval p hp) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (by norm_num)
      _ ≤ K := by linarith
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), pow_one]
    exact (hval p hp).trans hK


/-- The entries of `𝓛 = Γ − T⁰` at a state with `Im ν_a, Im ν_b ≥ 0`, as a polynomial in
`e^{−s}`, `Im ν_a`, `Im ν_b` and the entry of `G' = 𝔪G`. -/
theorem runHypCaps_lap_eq (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (a b : Site l) (ha : 0 ≤ (rootField' H0 E γ p a).im)
    (hb : 0 ≤ (rootField' H0 E γ p b).im) :
    (stateData' H0 E γ p).Lap a b =
      (if a = b then γ ^ 2 * (Real.exp (-p.2) *
        ((rootField' H0 E γ p a).im * (rootField' H0 E γ p a).im)) else 0) -
      γ ^ 5 * ((Real.exp (-p.2) * Real.exp (-p.2)) *
        (((rootField' H0 E γ p a).im * (rootField' H0 E γ p b).im) *
          ((gPr (stateData' H0 E γ p) a b).re * (gPr (stateData' H0 E γ p) a b).re +
            (gPr (stateData' H0 E γ p) a b).im * (gPr (stateData' H0 E γ p) a b).im))) := by
  set ya := (rootField' H0 E γ p a).im with hya
  set yb := (rootField' H0 E γ p b).im with hyb
  set z := gPr (stateData' H0 E γ p) a b with hz
  set Gab := stateG' H0 E γ p a b with hGab
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hzG : z = ((1 / γ : ℝ) : ℂ) * Gab := by
    rw [hz, gPr, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hnG : ‖Gab‖ ^ 2 = γ ^ 2 * (z.re * z.re + z.im * z.im) := by
    have h1 : ‖z‖ = (1 / γ) * ‖Gab‖ := by
      rw [hzG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [← h2, h1]
    field_simp
  have hC : ‖(stateData' H0 E γ p).C a b‖ ^ 2 =
      remVar γ p.2 ^ 2 * ya * yb * ‖Gab‖ ^ 2 := by
    have e : (stateData' H0 E γ p).C a b = ((remVar γ p.2 : ℝ) : ℂ) * (Real.sqrt ya : ℂ) * Gab *
        (Real.sqrt yb : ℂ) := rfl
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs1 := Real.sq_sqrt ha
    have hs2 := Real.sq_sqrt hb
    calc (|remVar γ p.2| * Real.sqrt ya * ‖Gab‖ * Real.sqrt yb) ^ 2
        = |remVar γ p.2| ^ 2 * Real.sqrt ya ^ 2 * ‖Gab‖ ^ 2 * Real.sqrt yb ^ 2 := by ring
      _ = _ := by rw [sq_abs, hs1, hs2]; ring
  have hβ : remVar γ p.2 = γ * Real.exp (-p.2) := rfl
  simp only [RespData.Lap, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
    RespData.T0]
  rw [hC, hnG, hβ]
  have hm : (stateData' H0 E γ p).m = 1 / γ := rfl
  rw [hm]
  congr 1
  · split_ifs with hab
    · subst hab
      simp only [RespData.mass, RespData.h, RespData.y]
      change remVar γ p.2 / (1 / γ) * ya ^ 2 = _
      rw [hβ]
      field_simp
    · rfl
  · field_simp


/-- `‖M‖_{2→2} ≤ t` bounds every entry by `t`. -/
theorem runHypCaps_entry_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (a b : Site l) : ‖M a b‖ ≤ t := by
  have h1 := h (Pi.single b 1)
  have e1 : ∑ x, ‖(Pi.single b (1 : ℂ) : Site l → ℂ) x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have e2 : (M *ᵥ Pi.single b 1) a = M a b := by
    simp
  have h2 : ‖M a b‖ ^ 2 ≤ ∑ x, ‖(M *ᵥ Pi.single b 1) x‖ ^ 2 := by
    rw [← e2]
    exact Finset.single_le_sum (f := fun x => ‖(M *ᵥ Pi.single b 1) x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  rw [e1, mul_one] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht two_ne_zero).mp (h2.trans h1)

/-- At a capped gapped point: `1/V ≤ Im ν_a ≤ V` and `|Re G'_ab|, |Im G'_ab| ≤ 2V²`. -/
theorem runHypCaps_center {H0 : Matrix (Site l) (Site l) ℂ} {E γ q V s : ℝ}
    {Z : Site l → ℝ} (hq : 0 ≤ q ∧ q < 1) (hγ : 0 < γ) (hV : 1 ≤ V) (hγV : 1 / γ ≤ V)
    (hsV : s ≤ 1 + Real.log V) (hcap : CappedPt H0 E γ q V Z s) :
    (∀ a, 1 / V ≤ (rootField' H0 E γ (Z, s) a).im ∧ |(rootField' H0 E γ (Z, s) a).im| ≤ V) ∧
    ∀ a b, |(gPr (stateData' H0 E γ (Z, s)) a b).re| ≤ 2 * V ^ 2 ∧
      |(gPr (stateData' H0 E γ (Z, s)) a b).im| ≤ 2 * V ^ 2 := by
  obtain ⟨hd, hgap, hfc⟩ := hcap
  have hV0 : 0 < V := by linarith
  have e : rootField' H0 E γ (Z, s) = hd.choose := by
    unfold rootField'
    exact dite_eq_left_of_eq_true (eq_true hd)
  have hpos : ∀ a, 0 < (rootField' H0 E γ (Z, s) a).im := fun a => by
    rw [e]
    exact hd.choose_spec.choose_spec.1.2.2 a
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · have h1 := hfc a
    have h2 : 0 < (rootField' H0 E γ (Z, s) a).im := hpos a
    have h3 : |(rootField' H0 E γ (Z, s) a).im| ≤ ‖rootField' H0 E γ (Z, s) a‖ :=
      Complex.abs_im_le_norm _
    have h4 : 0 ≤ 1 / (rootField' H0 E γ (Z, s) a).im := by positivity
    change ‖rootField' H0 E γ (Z, s) a‖ + 1 / (rootField' H0 E γ (Z, s) a).im ≤ V at h1
    refine ⟨?_, by linarith [norm_nonneg (rootField' H0 E γ (Z, s) a)]⟩
    have h5 : 1 / (rootField' H0 E γ (Z, s) a).im ≤ V := by
      linarith [norm_nonneg (rootField' H0 E γ (Z, s) a)]
    rw [div_le_iff₀ h2] at h5
    rw [div_le_iff₀ hV0]
    linarith
  · set G := stateG' H0 E γ (Z, s) with hG
    have hQ := runHypCaps_entry_le hq.1 hgap a b
    have hQe : ‖analyticQ G (remVar γ s) a b‖ = γ * Real.exp (-s) * ‖G a b‖ ^ 2 := by
      simp only [analyticQ, Matrix.of_apply, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, remVar]
      rw [abs_of_pos (by positivity)]
      rw [abs_of_pos (Real.exp_pos _)]
    rw [hQe] at hQ
    have hz : ‖gPr (stateData' H0 E γ (Z, s)) a b‖ = (1 / γ) * ‖G a b‖ := by
      rw [gPr, Matrix.smul_apply, smul_eq_mul, norm_mul]
      change ‖((1 / γ : ℝ) : ℂ)‖ * ‖G a b‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hes : Real.exp s ≤ Real.exp 1 * V := by
      calc Real.exp s ≤ Real.exp (1 + Real.log V) := Real.exp_le_exp.2 hsV
        _ = Real.exp 1 * V := by rw [Real.exp_add, Real.exp_log hV0]
    have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hinv : 0 < 1 / γ := by positivity
    have hsq : ‖gPr (stateData' H0 E γ (Z, s)) a b‖ ^ 2 ≤ (2 * V ^ 2) ^ 2 := by
      rw [hz]
      have k1 : (1 / γ * ‖G a b‖) ^ 2 =
          (γ * Real.exp (-s) * ‖G a b‖ ^ 2) * (Real.exp s * (1 / γ) ^ 3) := by
        have : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
        field_simp
        linear_combination (-‖G a b‖ ^ 2) * this
      have k2 : (1 / γ) ^ 3 ≤ V ^ 3 := pow_le_pow_left₀ hinv.le hγV 3
      have k3 : Real.exp s * (1 / γ) ^ 3 ≤ 3 * V * V ^ 3 :=
        mul_le_mul (hes.trans (by nlinarith)) k2 (by positivity) (by positivity)
      have k4 : 0 ≤ γ * Real.exp (-s) * ‖G a b‖ ^ 2 := by positivity
      rw [k1]
      calc (γ * Real.exp (-s) * ‖G a b‖ ^ 2) * (Real.exp s * (1 / γ) ^ 3)
          ≤ 1 * (3 * V * V ^ 3) := mul_le_mul (hQ.trans hq.2.le) k3 (by positivity) zero_le_one
        _ ≤ (2 * V ^ 2) ^ 2 := by nlinarith [pow_pos hV0 4]
    have hn : ‖gPr (stateData' H0 E γ (Z, s)) a b‖ ≤ 2 * V ^ 2 :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
    exact ⟨(Complex.abs_re_le_norm _).trans hn, (Complex.abs_im_le_norm _).trans hn⟩


/-- Caps of the polynomial form of `𝓛_ab` from caps of its five factors. -/
theorem runHypCaps_lap_bnd {U : Set ((Site l → ℝ) × ℝ)} {K γ : ℝ} (hU : IsOpen U)
    (hK : 8 ≤ K) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (a b : Site l)
    {fE fa fb fR fI : (Site l → ℝ) × ℝ → ℝ} (hE : derivCaps_bnd U K fE 1)
    (ha : derivCaps_bnd U K fa 1) (hb : derivCaps_bnd U K fb 1) (hR : derivCaps_bnd U K fR 1)
    (hI : derivCaps_bnd U K fI 1) :
    derivCaps_bnd U K (fun p => (if a = b then γ ^ 2 * (fE p * (fa p * fa p)) else 0) -
      γ ^ 5 * ((fE p * fE p) * ((fa p * fb p) * (fR p * fR p + fI p * fI p)))) 14 := by
  have hK1 : 1 ≤ K := by linarith
  have hK2 : 2 ≤ K := by linarith
  have hc : ∀ (c : ℝ), 0 ≤ c → c ≤ 1 → derivCaps_bnd U K (fun _ => c) 0 := fun c h0 h1 =>
    runHypCaps_bnd_const c (by rw [Real.norm_eq_abs, abs_of_nonneg h0, pow_zero]; exact h1)
      (by positivity)
  have hRI := runHypCaps_bnd_add hU hK2 (runHypCaps_bnd_mul hU hK hR hR) (runHypCaps_bnd_mul hU hK hI hI)
  have hT := runHypCaps_bnd_mul hU hK (hc (γ ^ 5) (by positivity) (pow_le_one₀ hγ.le hγ1))
    (runHypCaps_bnd_mul hU hK (runHypCaps_bnd_mul hU hK hE hE)
      (runHypCaps_bnd_mul hU hK (runHypCaps_bnd_mul hU hK ha hb) hRI))
  have hD : derivCaps_bnd U K (fun p => if a = b then γ ^ 2 * (fE p * (fa p * fa p)) else 0)
      13 := by
    by_cases hab : a = b
    · have h := runHypCaps_bnd_mul hU hK (hc (γ ^ 2) (by positivity) (pow_le_one₀ hγ.le hγ1))
        (runHypCaps_bnd_mul hU hK hE (runHypCaps_bnd_mul hU hK ha ha))
      simp only [hab, ↓reduceIte]
      exact runHypCaps_bnd_mono hK1 (by simpa [hab] using h) (by norm_num)
    · simp only [hab, ↓reduceIte]
      exact runHypCaps_bnd_const 0 (by rw [norm_zero]; positivity) (by positivity)
  exact runHypCaps_bnd_sub hU hK2 hD hT

end Lap

/-- The real-linear map `t ↦ t·i`. -/
def runHypCaps_mulI : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I

/-- `runHypCaps_mulI t = t·i`. -/
theorem runHypCaps_mulI_apply (t : ℝ) : runHypCaps_mulI t = (t : ℂ) * Complex.I := by
  simp [runHypCaps_mulI, Complex.real_smul]

/-- `‖t ↦ t·i‖ ≤ 1`. -/
theorem runHypCaps_mulI_norm : ‖runHypCaps_mulI‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
    rw [runHypCaps_mulI_apply, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, one_mul]

/-- `‖t ↦ (t : ℂ)‖ ≤ 1`. -/
theorem runHypCaps_ofReal_norm : ‖Complex.ofRealCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp

/-- Caps of orders 1–3 of `u + iv` from caps `B` of `u` and of `v`. -/
theorem runHypCaps_cplx_cap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u v : X → ℝ} {x : X} {B : ℝ} (hu : ContDiffAt ℝ 3 u x) (hv : ContDiffAt ℝ 3 v x)
    (hbu : ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i u x‖ ≤ B)
    (hbv : ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i v x‖ ≤ B) :
    ContDiffAt ℝ 3 (fun y => (u y : ℂ) + (v y : ℂ) * Complex.I) x ∧
      ∀ i ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ i (fun y => (u y : ℂ) + (v y : ℂ) * Complex.I) x‖ ≤ 2 * B := by
  have h1 : ContDiffAt ℝ 3 (Complex.ofRealCLM ∘ u) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hu
  have h2 : ContDiffAt ℝ 3 (runHypCaps_mulI ∘ v) x := runHypCaps_mulI.contDiff.contDiffAt.comp x hv
  have e : (fun y => (u y : ℂ) + (v y : ℂ) * Complex.I) =
      (Complex.ofRealCLM ∘ u) + (runHypCaps_mulI ∘ v) := by
    funext y
    simp [runHypCaps_mulI_apply]
  rw [e]
  refine ⟨h1.add h2, fun i hi => ?_⟩
  have hi3 : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (Finset.mem_Icc.mp hi).2
  rw [iteratedFDeriv_add_apply (h1.of_le hi3) (h2.of_le hi3)]
  refine (norm_add_le _ _).trans ?_
  have k1 := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hu hi3
  have k2 := runHypCaps_mulI.norm_iteratedFDeriv_comp_left hv hi3
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbu i hi)
  have k3 : ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ i u x‖ ≤ B :=
    (mul_le_mul runHypCaps_ofReal_norm (hbu i hi) (norm_nonneg _) zero_le_one).trans (by linarith)
  have k4 : ‖runHypCaps_mulI‖ * ‖iteratedFDeriv ℝ i v x‖ ≤ B :=
    (mul_le_mul runHypCaps_mulI_norm (hbv i hi) (norm_nonneg _) zero_le_one).trans (by linarith)
  linarith

/-- The time Taylor bound of a complex function from those of its real and imaginary parts. -/
theorem runHypCaps_cplx_taylor {f : ℝ → ℂ} {t₀ t₁ Δ B : ℝ}
    (hRe : DifferentiableAt ℝ (fun s => (f s).re) t₀)
    (hIm : DifferentiableAt ℝ (fun s => (f s).im) t₀)
    (h1 : |(f t₁).re - (f t₀).re - Δ * deriv (fun s => (f s).re) t₀| ≤ B)
    (h2 : |(f t₁).im - (f t₀).im - Δ * deriv (fun s => (f s).im) t₀| ≤ B) :
    ‖f t₁ - f t₀ - (Δ : ℂ) * deriv f t₀‖ ≤ 2 * B := by
  set dr := deriv (fun s => (f s).re) t₀ with hdr
  set di := deriv (fun s => (f s).im) t₀ with hdi
  have hd : HasDerivAt f ((dr : ℂ) + (di : ℂ) * Complex.I) t₀ := by
    have h := (hRe.hasDerivAt.ofReal_comp).add ((hIm.hasDerivAt.ofReal_comp).mul_const Complex.I)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp [Complex.re_add_im]
  rw [hd.deriv]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have er : (f t₁ - f t₀ - (Δ : ℂ) * ((dr : ℂ) + (di : ℂ) * Complex.I)).re =
      (f t₁).re - (f t₀).re - Δ * dr := by simp
  have ei : (f t₁ - f t₀ - (Δ : ℂ) * ((dr : ℂ) + (di : ℂ) * Complex.I)).im =
      (f t₁).im - (f t₀).im - Δ * di := by simp
  rw [er, ei]
  linarith

end Anderson2D.Flow
