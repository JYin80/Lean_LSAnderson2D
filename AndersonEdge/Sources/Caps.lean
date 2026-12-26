module

public import AndersonEdge.Sources.Quot
public import Anderson2D.Flow.StopRun
public import Anderson2D.Flow.RootJoint

/-!
# Regularity of the tested variables

§16.3 [sub:sources-3]: polynomial caps of the derivatives of the tested variables on the step balls
of the grid, and their measurability in the state, the map and the coefficients.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

/-! ### Bounds of a function and of its derivatives at one point -/

section Point

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Composition with a continuous linear map. -/
private theorem scaps_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : X → F} {p : X} {M N : ℝ}
    (h : ContDiffAt ℝ 3 f p ∧ ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i f p‖ ≤ M) (hN : ‖L‖ ≤ N) :
    ContDiffAt ℝ 3 (fun x => L (f x)) p ∧
      ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i (fun x => L (f x)) p‖ ≤ N * M := by
  refine ⟨L.contDiff.contDiffAt.comp p h.1, fun i hi => ?_⟩
  have h1 := L.norm_iteratedFDeriv_comp_left (n := i) h.1 (by exact_mod_cast hi)
  exact h1.trans (mul_le_mul hN (h.2 i hi) (norm_nonneg _) ((norm_nonneg _).trans hN))

/-- Sums. -/
private theorem scaps_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (t : Finset ι)
    {f : ι → X → F} {p : X} {M : ι → ℝ}
    (h : ∀ a ∈ t, ContDiffAt ℝ 3 (f a) p ∧ ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i (f a) p‖ ≤ M a) :
    ContDiffAt ℝ 3 (fun x => ∑ a ∈ t, f a x) p ∧
      ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i (fun x => ∑ a ∈ t, f a x) p‖ ≤ ∑ a ∈ t, M a := by
  refine ⟨ContDiffAt.sum fun a ha => (h a ha).1, fun i hi => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun a ha => (h a ha).1.of_le (by exact_mod_cast hi)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => (h a ha).2 i hi)

/-- Products, with the factor `8` of the Leibniz rule at orders `≤ 3`. -/
private theorem scaps_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : X → A} {p : X}
    {M N : ℝ} (hf : ContDiffAt ℝ 3 f p ∧ ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i f p‖ ≤ M)
    (hg : ContDiffAt ℝ 3 g p ∧ ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i g p‖ ≤ N) :
    ContDiffAt ℝ 3 (fun x => f x * g x) p ∧
      ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i (fun x => f x * g x) p‖ ≤ 8 * M * N := by
  refine ⟨hf.1.mul hg.1, fun i hi => ?_⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf.2 0 (Nat.zero_le _))
  have hN : 0 ≤ N := (norm_nonneg _).trans (hg.2 0 (Nat.zero_le _))
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1
    ((hf.1.eventually (by simp)).and (hg.1.eventually (by simp)))
  have h := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := 3) (n := i) (s := U) (f := f)
    (g := g) (fun x hx => (hU x hx).1.contDiffWithinAt)
    (fun x hx => (hU x hx).2.contDiffWithinAt) hUo.uniqueDiffOn hpU (by exact_mod_cast hi)
  rw [iteratedFDerivWithin_of_isOpen i hUo hpU] at h
  refine h.trans ?_
  have hterm : ∀ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k f U p‖ *
      ‖iteratedFDerivWithin ℝ (i - k) g U p‖ ≤ (i.choose k : ℝ) * (M * N) := by
    intro k hk
    have hki : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [iteratedFDerivWithin_of_isOpen k hUo hpU,
      iteratedFDerivWithin_of_isOpen (i - k) hUo hpU, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.2 k (hki.trans hi))
      (hg.2 (i - k) ((Nat.sub_le i k).trans hi)) (norm_nonneg _) hM) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  have h2 : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) = 2 ^ i := by
    exact_mod_cast Nat.sum_range_choose i
  rw [← Finset.sum_mul, h2, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM hN)
  calc (2 : ℝ) ^ i ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hi
    _ = 8 := by norm_num

/-- The exponential of the time coordinate. -/
private theorem scaps_exp (A k : ℝ) (p : X × ℝ) :
    ContDiffAt ℝ 3 (fun x : X × ℝ => A * Real.exp (k * x.2)) p ∧
      ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i (fun x : X × ℝ => A * Real.exp (k * x.2)) p‖ ≤
        |A| * |k| ^ i * Real.exp (k * p.2) := by
  have hg : ContDiff ℝ 3 fun t : ℝ => A * Real.exp (k * t) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have e : (fun x : X × ℝ => A * Real.exp (k * x.2)) =
      (fun t : ℝ => A * Real.exp (k * t)) ∘ (ContinuousLinearMap.snd ℝ X ℝ) := by
    funext x
    simp
  rw [e]
  refine ⟨(hg.comp (ContinuousLinearMap.snd ℝ X ℝ).contDiff).contDiffAt, fun i hi => ?_⟩
  rw [(ContinuousLinearMap.snd ℝ X ℝ).iteratedFDeriv_comp_right hg p (by exact_mod_cast hi)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ∏ _j : Fin i, ‖ContinuousLinearMap.snd ℝ X ℝ‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_snd_le _ _ _
  refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans ?_
  rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field,
    iteratedDeriv_exp_const_mul]
  simp only [ContinuousLinearMap.coe_snd', Real.norm_eq_abs, abs_mul, abs_pow, Real.abs_exp,
    mul_assoc, le_refl]

/-- `b^{−1/2}` for a positive `b` whose derivatives are bounded relative to its value. -/
private theorem scaps_invSqrt {b : X → ℝ} {p : X} {D : ℝ} (hb : ContDiffAt ℝ 3 b p) (h0 : 0 < b p)
    (hD : 1 ≤ D) (h : ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i b p‖ ≤ D ^ i * b p) :
    ContDiffAt ℝ 3 (fun x => b x ^ (-(1 / 2) : ℝ)) p ∧
      ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i (fun x => b x ^ (-(1 / 2) : ℝ)) p‖ ≤
        12 * D ^ 3 * b p ^ (-(1 / 2) : ℝ) := by
  refine ⟨hb.rpow_const_of_ne h0.ne', fun i hi => ?_⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = b p := ⟨_, rfl⟩
  have hβ0 : 0 < β := hβ ▸ h0
  obtain ⟨e, he⟩ : ∃ e : X → ℝ, e = fun x => β⁻¹ • b x := ⟨_, rfl⟩
  have hecd : ContDiffAt ℝ 3 e p := by
    rw [he]
    exact hb.const_smul β⁻¹
  have hep : e p = 1 := by
    rw [he]
    simp only [smul_eq_mul, ← hβ]
    exact inv_mul_cancel₀ hβ0.ne'
  have hhalf : ∀ᶠ x in nhds p, (1 / 2 : ℝ) < e x :=
    hecd.continuousAt.eventually (lt_mem_nhds (by rw [hep]; norm_num))
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 ((hecd.eventually (by simp)).and hhalf)
  have heU : ContDiffOn ℝ 3 e U := fun x hx => (hU x hx).1.contDiffWithinAt
  have hg : ContDiffOn ℝ 3 (fun y : ℝ => y ^ (-(1 / 2) : ℝ)) (Set.Ioi (1 / 2)) := by
    intro y hy
    have hy' : (1 / 2 : ℝ) < y := hy
    exact (Real.contDiffAt_rpow_const_of_ne
      (by linarith : (0 : ℝ) < y).ne').contDiffWithinAt
  have hC : ∀ k, k ≤ i → ‖iteratedFDerivWithin ℝ k (fun y : ℝ => y ^ (-(1 / 2) : ℝ))
      (Set.Ioi (1 / 2)) (e p)‖ ≤ 2 := by
    intro k hk
    have h1 : (1 : ℝ) ∈ Set.Ioi (1 / 2 : ℝ) := by norm_num
    rw [hep, iteratedFDerivWithin_of_isOpen k isOpen_Ioi h1,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      Real.iter_deriv_rpow_const, Real.one_rpow, mul_one, Real.norm_eq_abs]
    have hk3 : k ≤ 3 := hk.trans hi
    interval_cases k <;>
      norm_num [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub]
  have hDe : ∀ k, 1 ≤ k → k ≤ i → ‖iteratedFDerivWithin ℝ k e U p‖ ≤ D ^ k := by
    intro k hk1 hk
    have hk3 : k ≤ 3 := hk.trans hi
    rw [iteratedFDerivWithin_of_isOpen k hUo hpU, he,
      iteratedFDeriv_const_smul_apply' (a := β⁻¹) (hb.of_le (by exact_mod_cast hk3)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hβ0)]
    refine (mul_le_mul_of_nonneg_left (h k hk1 hk3) (inv_nonneg.2 hβ0.le)).trans ?_
    rw [← hβ, mul_left_comm, inv_mul_cancel₀ hβ0.ne', mul_one]
  have hcomp := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := 3) (n := i) (s := U)
    (t := Set.Ioi (1 / 2 : ℝ)) (g := fun y : ℝ => y ^ (-(1 / 2) : ℝ)) (f := e) (x := p) hg heU
    (by exact_mod_cast hi) isOpen_Ioi.uniqueDiffOn hUo.uniqueDiffOn (fun x hx => (hU x hx).2) hpU
    hC hDe
  rw [iteratedFDerivWithin_of_isOpen i hUo hpU] at hcomp
  have hgcd : ContDiffAt ℝ 3 ((fun y : ℝ => y ^ (-(1 / 2) : ℝ)) ∘ e) p :=
    (Real.contDiffAt_rpow_const_of_ne (by rw [hep]; exact one_ne_zero)).comp p hecd
  have heq : (fun x => b x ^ (-(1 / 2) : ℝ)) =ᶠ[nhds p]
      fun x => β ^ (-(1 / 2) : ℝ) • ((fun y : ℝ => y ^ (-(1 / 2) : ℝ)) ∘ e) x := by
    refine eventually_nhds_iff.2 ⟨U, fun x hx => ?_, hUo, hpU⟩
    have hex : 0 ≤ e x := le_of_lt (lt_trans (by norm_num) (hU x hx).2)
    have hbx : b x = β * e x := by
      rw [he]
      simp only [smul_eq_mul]
      rw [mul_inv_cancel_left₀ hβ0.ne']
    simp only [Function.comp_apply, smul_eq_mul]
    rw [hbx, Real.mul_rpow hβ0.le hex]
  rw [(heq.iteratedFDeriv ℝ i).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' (a := β ^ (-(1 / 2) : ℝ))
      (hgcd.of_le (by exact_mod_cast hi)),
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hβ0 _), ← hβ,
    mul_comm (12 * D ^ 3)]
  refine mul_le_mul_of_nonneg_left (hcomp.trans ?_) (Real.rpow_nonneg hβ0.le _)
  have h1 : (i.factorial : ℝ) ≤ 6 := by exact_mod_cast Nat.factorial_le hi
  have h2 : D ^ i ≤ D ^ 3 := pow_le_pow_right₀ hD hi
  have h3 : 0 ≤ D ^ i := pow_nonneg (zero_le_one.trans hD) _
  calc (i.factorial : ℝ) * 2 * D ^ i ≤ 6 * 2 * D ^ 3 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 zero_le_two) h2 h3 (by norm_num)
    _ = 12 * D ^ 3 := by ring

end Point

/-! ### The linear maps of `ℂ` -/

private theorem scaps_reN : ‖Complex.reCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simpa using Complex.abs_re_le_norm z

private theorem scaps_imN : ‖Complex.imCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simpa using Complex.abs_im_le_norm z

private theorem scaps_ofRealN : ‖Complex.ofRealCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp

private theorem scaps_conjN : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp

/-! ### Joint caps on a smaller ball -/

variable {l : ℕ} [NeZero l]

/-- A joint cap holds on every smaller ball and with every larger bound. -/
private theorem scaps_mono {F : (Site l → ℝ) × ℝ → ℝ} {Z : Site l → ℝ} {s r r' K K' : ℝ}
    (h : JointCap F Z s r K) (hr : r' ≤ r) (hK : K ≤ K') : JointCap F Z s r' K' :=
  fun Z' s' hZ hs => ⟨(h Z' s' (hZ.trans hr) (hs.trans hr)).1,
    fun i hi => ((h Z' s' (hZ.trans hr) (hs.trans hr)).2 i hi).trans hK⟩

/-- The two coordinates of a point of the product ball. -/
private theorem scaps_coords {Z : Site l → ℝ} {s ρ : ℝ} {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ Metric.closedBall (Z, s) ρ) : ‖p.1 - Z‖ ≤ ρ ∧ |p.2 - s| ≤ ρ := by
  rw [mem_closedBall_iff_norm] at hp
  exact ⟨(norm_fst_le (p - (Z, s))).trans hp, (norm_snd_le (p - (Z, s))).trans hp⟩

/-- The variation of a jointly capped function over the ball. -/
private theorem scaps_move {F : (Site l → ℝ) × ℝ → ℝ} {Z : Site l → ℝ} {s R K ρ : ℝ}
    (h : JointCap F Z s R K) (hρ : ρ ≤ R) (hρ0 : 0 ≤ ρ) (hK : 0 ≤ K) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ Metric.closedBall (Z, s) ρ) : |F p - F (Z, s)| ≤ K * ρ := by
  have hb : ∀ x ∈ Metric.closedBall (Z, s) ρ, ContDiffAt ℝ 3 F x ∧ ‖fderiv ℝ F x‖ ≤ K := by
    intro x hx
    have h1 := h x.1 x.2 ((scaps_coords hx).1.trans hρ) ((scaps_coords hx).2.trans hρ)
    refine ⟨h1.1, ?_⟩
    rw [← norm_iteratedFDeriv_one]
    exact h1.2 1 (by simp)
  have h2 := (convex_closedBall (Z, s) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (C := K) (fun x hx => (hb x hx).1.differentiableAt (by norm_num)) (fun x hx => (hb x hx).2)
    (Metric.mem_closedBall_self hρ0) hp
  rw [Real.norm_eq_abs] at h2
  rw [mem_closedBall_iff_norm] at hp
  exact h2.trans (mul_le_mul_of_nonneg_left hp hK)

/-- Value and derivatives of a jointly capped function at a point of the ball. -/
private theorem scaps_joint {F : (Site l → ℝ) × ℝ → ℝ} {Z : Site l → ℝ} {s R K ρ B : ℝ}
    (h : JointCap F Z s R K) (hρ : ρ ≤ R) (hρ0 : 0 ≤ ρ) (hK : 0 ≤ K) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ Metric.closedBall (Z, s) ρ) (h0 : |F (Z, s)| ≤ B) :
    ContDiffAt ℝ 3 F p ∧ ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i F p‖ ≤ K + (B + K * ρ) := by
  have h1 := h p.1 p.2 ((scaps_coords hp).1.trans hρ) ((scaps_coords hp).2.trans hρ)
  have h2 := scaps_move h hρ hρ0 hK hp
  have hB : 0 ≤ B := (abs_nonneg _).trans h0
  have hKρ : 0 ≤ K * ρ := mul_nonneg hK hρ0
  refine ⟨h1.1, fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h3 := abs_sub_abs_le_abs_sub (F p) (F (Z, s))
    linarith
  · have h3 := h1.2 i (Finset.mem_Icc.2 ⟨hi0, hi⟩)
    exact h3.trans (by linarith)

/-! ### The objects at the states -/

/-- `𝔪 = 1/γ`, `β = γe^{−s}` and `G` at every state. -/
private theorem scaps_state (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    (stateData' H0 E γ p).m = 1 / γ ∧ (stateData' H0 E γ p).β = remVar γ p.2 ∧
      (stateData' H0 E γ p).G = stateG' H0 E γ p := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [stateData']

/-- `G = γG'` at every state. -/
private theorem scaps_G (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    (stateData' H0 E γ p).G a b = (γ : ℂ) * gPr (stateData' H0 E γ p) a b := by
  have hγ' : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ.ne'
  unfold gPr
  rw [(scaps_state H0 E γ p).1, Matrix.smul_apply, smul_eq_mul]
  push_cast
  rw [← mul_assoc, mul_one_div_cancel hγ', one_mul]

/-- The entries of `∂^jM`. -/
private theorem scaps_derIter (w : Site l → ℝ) (j : ℕ) (M : Matrix (Site l) (Site l) ℂ)
    (a b : Site l) : derIter w j M a b = (((w a - w b) ^ j : ℝ) : ℂ) * M a b := by
  induction j generalizing a b with
  | zero => simp [derIter]
  | succ j ih =>
    have e : derIter w (j + 1) M = der w (derIter w j M) := by
      unfold derIter
      rw [Function.iterate_succ_apply']
    rw [e]
    unfold der diagR
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, ih]
    push_cast
    ring

/-- The entries of `∂^jG` and `∂^j(G*)`. -/
private theorem scaps_srcDer (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (a b : Site l) :
    srcDer d φ j rev a b = (((lipW d φ a - lipW d φ b) ^ j : ℝ) : ℂ) *
      (if rev then star (d.G b a) else d.G a b) := by
  unfold srcDer
  rw [scaps_derIter]
  cases rev <;> simp

/-- The entries of `∂^jG_s` at a state, as the power `γ^{j+1}e^{−js/2}` times constants and the
entries of `G'`. -/
private theorem scaps_entry (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    srcDer (stateData' H0 E γ p) φ j rev a b =
      ((γ ^ (j + 1) * Real.exp (-(j : ℝ) / 2 * p.2) : ℝ) : ℂ) *
        ((((φ a - φ b) ^ j : ℝ) : ℂ) *
          (if rev then star (gPr (stateData' H0 E γ p) b a)
            else gPr (stateData' H0 E γ p) a b)) := by
  have hh : (stateData' H0 E γ p).h = (γ * Real.exp (-p.2 / 2)) ^ 2 := by
    unfold RespData.h
    rw [(scaps_state H0 E γ p).1, (scaps_state H0 E γ p).2.1, remVar, mul_pow,
      ← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (-p.2 / 2) = -p.2 by ring]
    field_simp
  have hw : lipW (stateData' H0 E γ p) φ a - lipW (stateData' H0 E γ p) φ b =
      γ * Real.exp (-p.2 / 2) * (φ a - φ b) := by
    unfold lipW
    rw [hh, Real.sqrt_sq (mul_nonneg hγ.le (Real.exp_pos _).le)]
    ring
  have he : Real.exp (-p.2 / 2) ^ j = Real.exp (-(j : ℝ) / 2 * p.2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [scaps_srcDer, hw]
  cases rev
  · simp only [Bool.false_eq_true, ite_false]
    rw [scaps_G H0 E hγ, ← he, mul_pow, mul_pow]
    push_cast
    ring
  · simp only [ite_true]
    rw [scaps_G H0 E hγ, star_mul', Complex.star_def, Complex.conj_ofReal, ← he, mul_pow, mul_pow]
    push_cast
    ring

/-- The pairing at a state as a combination of the entries of `G'`. -/
private theorem scaps_pairSum (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (p : (Site l → ℝ) × ℝ) (v w : Site l → ℂ) :
    srcPair (stateData' H0 E γ p) φ j rev v w =
      ((γ ^ (j + 1) * Real.exp (-(j : ℝ) / 2 * p.2) : ℝ) : ℂ) *
        ∑ ab : Site l × Site l, (star (v ab.1) * (((φ ab.1 - φ ab.2) ^ j : ℝ) : ℂ) * w ab.2) *
          (if rev then star (gPr (stateData' H0 E γ p) ab.2 ab.1)
            else gPr (stateData' H0 E γ p) ab.1 ab.2) := by
  unfold srcPair
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [scaps_entry H0 E hγ]
  ring

/-- `|φ_a − φ_b| ≤ L` for a Lipschitz `φ`. -/
private theorem scaps_lip_le {φ : Site l → ℝ} (hφ : IsLip φ) (a b : Site l) :
    |φ a - φ b| ≤ l := by
  refine (hφ a b).trans ?_
  have h : ∀ x y : ZMod l, cyclicDist x y ≤ l := fun x y =>
    (min_le_left _ _).trans (ZMod.val_lt _).le
  exact_mod_cast max_le (h a.1 b.1) (h a.2 b.2)

/-- `‖v‖₁ ≤ L‖v‖₂`. -/
private theorem scaps_l1 {v : Site l → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) : ∑ a, ‖v a‖ ≤ l := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ‖v a‖)
  rw [hv, mul_one, Finset.card_univ] at h
  have hc : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  rw [hc] at h
  exact le_of_sq_le_sq h (Nat.cast_nonneg _)

/-- The size of the coefficients of the entries in the pairing of two unit vectors. -/
private theorem scaps_coef {φ : Site l → ℝ} (hφ : IsLip φ) (j : ℕ) {v w : Site l → ℂ}
    (hv : ∑ a, ‖v a‖ ^ 2 = 1) (hw : ∑ a, ‖w a‖ ^ 2 = 1) :
    ∑ ab : Site l × Site l, ‖star (v ab.1) * (((φ ab.1 - φ ab.2) ^ j : ℝ) : ℂ) * w ab.2‖ ≤
      (l : ℝ) ^ (j + 2) := by
  have h : ∀ ab : Site l × Site l,
      ‖star (v ab.1) * (((φ ab.1 - φ ab.2) ^ j : ℝ) : ℂ) * w ab.2‖ ≤
        (l : ℝ) ^ j * (‖v ab.1‖ * ‖w ab.2‖) := by
    intro ab
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_pow,
      mul_comm ‖v ab.1‖, mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (scaps_lip_le hφ _ _) _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine (Finset.sum_le_sum fun ab _ => h ab).trans ?_
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, pow_add, pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (scaps_l1 hv) (scaps_l1 hw)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg (Nat.cast_nonneg _) _)

/-- `‖G'_{ab}‖ ≤ 3V⁴` at a capped gapped point. -/
private theorem scaps_centre {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ q V s : ℝ}
    {Z : Site l → ℝ} (hγ : 0 < γ) (hV : 1 ≤ V) (hγV : 1 / γ ≤ V) (hsV : s ≤ 1 + Real.log V)
    (hq : 0 ≤ q ∧ q < 1) (hcap : CappedPt H0 E γ q V Z s) (a b : Site l) :
    ‖gPr (stateData' H0 E γ (Z, s)) a b‖ ≤ 3 * V ^ 4 := by
  obtain ⟨hHerm, hreal, hm, hβ, hroot, hG⟩ := commOps_root hH hγ hcap.1
  have hgap : AnalyticGap (analyticQ (stateData' H0 E γ (Z, s)).G
      (stateData' H0 E γ (Z, s)).β) q := by
    rw [(scaps_state H0 E γ (Z, s)).2.1, (scaps_state H0 E γ (Z, s)).2.2]
    exact hcap.2.1
  obtain ⟨-, -, -, -, -, hrow, hmass, -⟩ :=
    resp_markov hHerm hreal (stateData' H0 E γ (Z, s)) hm hβ hroot hG hq hgap
  obtain ⟨d, hd⟩ : ∃ d, d = stateData' H0 E γ (Z, s) := ⟨_, rfl⟩
  have hdm : d.m = 1 / γ := hd ▸ (scaps_state H0 E γ (Z, s)).1
  have hdβ : d.β = γ * Real.exp (-s) := by
    rw [hd, (scaps_state H0 E γ (Z, s)).2.1, remVar]
  have hcapF : FieldCap d V := hd ▸ hcap.2.2
  rw [← hd] at hm hβ hroot hrow hmass ⊢
  have hV0 : 0 < V := lt_of_lt_of_le one_pos hV
  have hy : ∀ x, 0 < d.y x := fun x => hroot.2.2 x
  have hyV : ∀ x, 1 ≤ V * d.y x := by
    intro x
    have h1 : 1 / d.y x ≤ V := le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hcapF x)
    rwa [div_le_iff₀ (hy x)] at h1
  -- `|C_{ab}| ≤ 1`
  have hC : ‖d.C a b‖ ≤ 1 := by
    have hD : ∀ x, 0 ≤ d.mass x * d.D a x := fun x =>
      mul_nonneg (hmass x).1.le (div_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg hm.le (hmass a).1.le) (hmass x).1.le))
    have h1 : d.mass b * d.D a b ≤ 1 := by
      rw [← hrow a]
      exact Finset.single_le_sum (fun x _ => hD x) (Finset.mem_univ b)
    have h2 : d.mass b * d.D a b = ‖d.C a b‖ ^ 2 / (d.m * d.mass a) := by
      unfold RespData.D
      have := (hmass b).1.ne'
      have := (hmass a).1.ne'
      have := hm.ne'
      field_simp
    rw [h2, div_le_one (mul_pos hm (hmass a).1)] at h1
    have h3 : d.m * d.mass a ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (hmass a).2 hm.le
      rwa [mul_one_div_cancel hm.ne'] at this
    have h4 : ‖d.C a b‖ ^ 2 ≤ 1 ^ 2 := by
      rw [one_pow]
      exact h1.trans h3
    exact le_of_sq_le_sq h4 zero_le_one
  have hCn : ‖d.C a b‖ = d.β * ‖d.G a b‖ * (Real.sqrt (d.y a) * Real.sqrt (d.y b)) := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  have hsq : 1 ≤ V * (Real.sqrt (d.y a) * Real.sqrt (d.y b)) := by
    have h1 : (1 : ℝ) ≤ (V * (Real.sqrt (d.y a) * Real.sqrt (d.y b))) ^ 2 := by
      have e : (V * (Real.sqrt (d.y a) * Real.sqrt (d.y b))) ^ 2 =
          (V * d.y a) * (V * d.y b) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy b).le]
        ring
      rw [e]
      exact one_le_mul_of_one_le_of_one_le (hyV a) (hyV b)
    exact (one_le_sq_iff₀ (mul_nonneg hV0.le (mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)))).1 h1
  have hβG : d.β * ‖d.G a b‖ ≤ V := by
    have h1 : d.β * ‖d.G a b‖ * 1 ≤
        d.β * ‖d.G a b‖ * (V * (Real.sqrt (d.y a) * Real.sqrt (d.y b))) :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg hβ.le (norm_nonneg _))
    have e : d.β * ‖d.G a b‖ * (V * (Real.sqrt (d.y a) * Real.sqrt (d.y b))) =
        V * ‖d.C a b‖ := by
      rw [hCn]
      ring
    rw [mul_one, e] at h1
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_left hC hV0.le)
  have hexp : Real.exp s ≤ 3 * V := by
    have h1 : Real.exp s ≤ Real.exp 1 * V := by
      have h2 := Real.exp_le_exp.2 hsV
      rwa [Real.exp_add, Real.exp_log hV0] at h2
    exact h1.trans (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hV0.le)
  have hGle : ‖d.G a b‖ ≤ 3 * V ^ 3 := by
    have e : ‖d.G a b‖ = d.β * ‖d.G a b‖ * ((1 / γ) * Real.exp s) := by
      rw [hdβ, Real.exp_neg]
      have := (Real.exp_pos s).ne'
      have := hγ.ne'
      field_simp
    rw [e]
    calc d.β * ‖d.G a b‖ * ((1 / γ) * Real.exp s) ≤ V * (V * (3 * V)) :=
          mul_le_mul hβG (mul_le_mul hγV hexp (Real.exp_pos _).le hV0.le)
            (mul_nonneg (one_div_nonneg.2 hγ.le) (Real.exp_pos _).le) hV0.le
      _ = 3 * V ^ 3 := by ring
  unfold gPr
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hdm,
    abs_of_pos (one_div_pos.2 hγ)]
  calc 1 / γ * ‖d.G a b‖ ≤ V * (3 * V ^ 3) :=
        mul_le_mul hγV hGle (norm_nonneg _) hV0.le
    _ = 3 * V ^ 4 := by ring

/-! ### The entries, the numerator and the form on the ball -/

/-- The entries of `G'` at a point of the ball. -/
private theorem scaps_gent {H0 : Matrix (Site l) (Site l) ℂ} {E γ V s R K ρ : ℝ}
    {Z : Site l → ℝ} (hV : 1 ≤ V) (hρ : ρ ≤ R) (hρ0 : 0 ≤ ρ) (hK : 1 ≤ K)
    (hKρ : K * ρ ≤ 1) {p : (Site l → ℝ) × ℝ} (hp : p ∈ Metric.closedBall (Z, s) ρ) {a b : Site l}
    (hre : JointCap (fun x => (gPr (stateData' H0 E γ x) a b).re) Z s R K)
    (him : JointCap (fun x => (gPr (stateData' H0 E γ x) a b).im) Z s R K)
    (h0 : ‖gPr (stateData' H0 E γ (Z, s)) a b‖ ≤ 3 * V ^ 4) :
    ContDiffAt ℝ 3 (fun x => gPr (stateData' H0 E γ x) a b) p ∧
      ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i (fun x => gPr (stateData' H0 E γ x) a b) p‖ ≤
        10 * K * V ^ 4 := by
  have hV4 : (1 : ℝ) ≤ V ^ 4 := one_le_pow₀ hV
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hbd : K + (3 * V ^ 4 + K * ρ) ≤ 5 * K * V ^ 4 := by
    have h1 : K ≤ K * V ^ 4 := le_mul_of_one_le_right hK0 hV4
    have h2 : V ^ 4 ≤ K * V ^ 4 := le_mul_of_one_le_left (zero_le_one.trans hV4) hK
    nlinarith
  have h1 := scaps_joint hre hρ hρ0 hK0 hp ((Complex.abs_re_le_norm _).trans h0)
  have h2 := scaps_joint him hρ hρ0 hK0 hp ((Complex.abs_im_le_norm _).trans h0)
  have h1' := scaps_clm Complex.ofRealCLM (N := 1)
    ⟨h1.1, fun i hi => (h1.2 i hi).trans hbd⟩ scaps_ofRealN
  have h2' := scaps_clm (Complex.I • Complex.ofRealCLM) (N := 1)
    ⟨h2.1, fun i hi => (h2.2 i hi).trans hbd⟩
    (by rw [norm_smul, Complex.norm_I, one_mul]; exact scaps_ofRealN)
  have h3 := scaps_sum (Finset.univ : Finset (Fin 2))
    (f := ![fun x => Complex.ofRealCLM (gPr (stateData' H0 E γ x) a b).re,
      fun x => (Complex.I • Complex.ofRealCLM) (gPr (stateData' H0 E γ x) a b).im])
    (p := p) (M := fun _ => 1 * (5 * K * V ^ 4)) (fun c _ => by
      fin_cases c
      · exact h1'
      · exact h2')
  have e : (fun x => ∑ c : Fin 2, ![fun x => Complex.ofRealCLM (gPr (stateData' H0 E γ x) a b).re,
        fun x => (Complex.I • Complex.ofRealCLM) (gPr (stateData' H0 E γ x) a b).im] c x) =
      fun x => gPr (stateData' H0 E γ x) a b := by
    funext x
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, _root_.smul_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    rw [mul_comm Complex.I]
    exact Complex.re_add_im _
  rw [e] at h3
  refine ⟨h3.1, fun i hi => (h3.2 i hi).trans (le_of_eq ?_)⟩
  rw [Fin.sum_univ_two]
  ring

/-- The numerator `v*(∂^jG)w` of a pairing of unit vectors at a point of the ball. -/
private theorem scaps_num {H0 : Matrix (Site l) (Site l) ℂ} {E γ V B : ℝ} (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hV : 1 ≤ V) (hlV : (l : ℝ) ≤ V) (hB : 0 ≤ B) {φ : Site l → ℝ}
    (hφ : IsLip φ) {j m : ℕ} (hj : j ≤ m) (rev : Bool) {v w : Site l → ℂ}
    (hv : ∑ a, ‖v a‖ ^ 2 = 1) (hw : ∑ a, ‖w a‖ ^ 2 = 1) {p : (Site l → ℝ) × ℝ} (hp : -1 ≤ p.2)
    (hent : ∀ a b : Site l, ContDiffAt ℝ 3 (fun x => gPr (stateData' H0 E γ x) a b) p ∧
      ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i (fun x => gPr (stateData' H0 E γ x) a b) p‖ ≤ B) :
    ContDiffAt ℝ 3 (fun x => srcPair (stateData' H0 E γ x) φ j rev v w) p ∧
      ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i (fun x => srcPair (stateData' H0 E γ x) φ j rev v w) p‖ ≤
        8 * (((m : ℝ) + 1) ^ 3 * Real.exp m) * (B * V ^ (m + 2)) := by
  have hM : ∀ ab : Site l × Site l,
      ContDiffAt ℝ 3 (fun x => if rev then star (gPr (stateData' H0 E γ x) ab.2 ab.1)
          else gPr (stateData' H0 E γ x) ab.1 ab.2) p ∧
        ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i (fun x => if rev then
          star (gPr (stateData' H0 E γ x) ab.2 ab.1)
            else gPr (stateData' H0 E γ x) ab.1 ab.2) p‖ ≤ B := by
    intro ab
    cases rev
    · simpa only [Bool.false_eq_true, ite_false] using hent ab.1 ab.2
    · have h := scaps_clm (Complex.conjCLE : ℂ →L[ℝ] ℂ) (N := 1) (hent ab.2 ab.1) scaps_conjN
      rw [one_mul] at h
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_apply] at h
      simpa only [ite_true] using h
  have hsum := scaps_sum (Finset.univ : Finset (Site l × Site l)) (p := p)
    (f := fun ab x => (star (v ab.1) * (((φ ab.1 - φ ab.2) ^ j : ℝ) : ℂ) * w ab.2) *
      (if rev then star (gPr (stateData' H0 E γ x) ab.2 ab.1)
        else gPr (stateData' H0 E γ x) ab.1 ab.2))
    (M := fun ab => ‖star (v ab.1) * (((φ ab.1 - φ ab.2) ^ j : ℝ) : ℂ) * w ab.2‖ * B)
    (fun ab _ => scaps_clm (ContinuousLinearMap.mul ℝ ℂ
        (star (v ab.1) * (((φ ab.1 - φ ab.2) ^ j : ℝ) : ℂ) * w ab.2)) (hM ab)
      (ContinuousLinearMap.opNorm_mul_apply_le _ _ _))
  have hsumle : ∑ ab : Site l × Site l,
      ‖star (v ab.1) * (((φ ab.1 - φ ab.2) ^ j : ℝ) : ℂ) * w ab.2‖ * B ≤ B * V ^ (m + 2) := by
    rw [← Finset.sum_mul, mul_comm B]
    refine mul_le_mul_of_nonneg_right ((scaps_coef hφ j hv hw).trans ?_) hB
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hlV _).trans
      (pow_le_pow_right₀ hV (Nat.add_le_add_right hj 2))
  have hexp := scaps_exp (X := Site l → ℝ) (γ ^ (j + 1)) (-(j : ℝ) / 2) p
  have hjm : (j : ℝ) ≤ m := Nat.cast_le.2 hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hfac : ∀ i ≤ (3 : ℕ), |γ ^ (j + 1)| * |-(j : ℝ) / 2| ^ i * Real.exp (-(j : ℝ) / 2 * p.2) ≤
      ((m : ℝ) + 1) ^ 3 * Real.exp m := by
    intro i hi
    have h1 : |γ ^ (j + 1)| ≤ 1 := by
      rw [abs_of_pos (pow_pos hγ _)]
      exact pow_le_one₀ hγ.le hγ1
    have h2 : |-(j : ℝ) / 2| ≤ (m : ℝ) + 1 := by
      rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
      linarith
    have h3 : |-(j : ℝ) / 2| ^ i ≤ ((m : ℝ) + 1) ^ 3 :=
      (pow_le_pow_left₀ (abs_nonneg _) h2 i).trans
        (pow_le_pow_right₀ (by linarith) hi)
    have h4 : Real.exp (-(j : ℝ) / 2 * p.2) ≤ Real.exp m := by
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left hp hj0]
    have h5 := mul_le_mul h1 h3 (pow_nonneg (abs_nonneg _) _) zero_le_one
    rw [one_mul] at h5
    exact mul_le_mul h5 h4 (Real.exp_pos _).le (by positivity)
  have hreal := scaps_clm Complex.ofRealCLM (N := 1)
    ⟨hexp.1, fun i hi => (hexp.2 i hi).trans (hfac i hi)⟩ scaps_ofRealN
  rw [one_mul] at hreal
  have hprod := scaps_mul hreal ⟨hsum.1, fun i hi => (hsum.2 i hi).trans hsumle⟩
  have e : (fun x => srcPair (stateData' H0 E γ x) φ j rev v w) = fun x =>
      Complex.ofRealCLM (γ ^ (j + 1) * Real.exp (-(j : ℝ) / 2 * x.2)) *
        ∑ ab : Site l × Site l, (star (v ab.1) * (((φ ab.1 - φ ab.2) ^ j : ℝ) : ℂ) * w ab.2) *
          (if rev then star (gPr (stateData' H0 E γ x) ab.2 ab.1)
            else gPr (stateData' H0 E γ x) ab.1 ab.2) := by
    funext x
    rw [scaps_pairSum H0 E hγ, Complex.ofRealCLM_apply]
  rw [e]
  exact hprod

/-- `b(x)^{−1/2}` for `b = Im w*G_xw + cκ_x` on the ball, under the size condition
`V^{−2} ≤ cκ_s` at the centre. -/
private theorem scaps_form {H0 : Matrix (Site l) (Site l) ℂ} {E γ V s R K ρ K₀ r c : ℝ}
    {Z : Site l → ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hV : 1 ≤ V) (hρ : ρ ≤ R) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hK : 1 ≤ K) (hKρ : K * ρ ≤ (V ^ 2)⁻¹ / 8) (hK₀ : 0 < K₀) (hc : 0 < c)
    {w : Site l → ℂ} (hR : JointCap (fun x => pairVar (stateData' H0 E γ x) true w w) Z s R K)
    (hR0 : 0 ≤ (star w ⬝ᵥ ((stateData' H0 E γ (Z, s)).G *ᵥ w)).im)
    (hsize : (V ^ 2)⁻¹ ≤ c * srcKap K₀ r s) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ Metric.closedBall (Z, s) ρ) :
    0 < (star w ⬝ᵥ ((stateData' H0 E γ p).G *ᵥ w)).im + c * srcKap K₀ r p.2 ∧
      ContDiffAt ℝ 3 (fun x => ((star w ⬝ᵥ ((stateData' H0 E γ x).G *ᵥ w)).im +
        c * srcKap K₀ r x.2) ^ (-(1 / 2) : ℝ)) p ∧
      ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i (fun x => ((star w ⬝ᵥ ((stateData' H0 E γ x).G *ᵥ w)).im +
        c * srcKap K₀ r x.2) ^ (-(1 / 2) : ℝ)) p‖ ≤ 648 * K ^ 3 * V ^ 7 := by
  have hV0 : 0 < V := lt_of_lt_of_le one_pos hV
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  -- `Im w*Gw = γ Im w*G'w`
  have him : ∀ x, (star w ⬝ᵥ ((stateData' H0 E γ x).G *ᵥ w)).im =
      γ * pairVar (stateData' H0 E γ x) true w w := by
    intro x
    have e : (stateData' H0 E γ x).G = (γ : ℂ) • gPr (stateData' H0 E γ x) := by
      ext a b
      rw [Matrix.smul_apply, smul_eq_mul, scaps_G H0 E hγ]
    rw [e, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.im_ofReal_mul]
    simp only [pairVar, Bool.cond_true]
  obtain ⟨A, hA⟩ : ∃ A, A = c * K₀ * Real.exp (r / 100) := ⟨_, rfl⟩
  have hκ : ∀ t : ℝ, c * srcKap K₀ r t = A * Real.exp (-(1 / 100) * t) := by
    intro t
    rw [hA]
    unfold srcKap
    rw [show -(t - r) / 100 = r / 100 + -(1 / 100) * t by ring, Real.exp_add]
    ring
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨b, hb⟩ : ∃ b : (Site l → ℝ) × ℝ → ℝ, b = fun x =>
      (star w ⬝ᵥ ((stateData' H0 E γ x).G *ᵥ w)).im + c * srcKap K₀ r x.2 := ⟨_, rfl⟩
  have hbe : b = fun x => γ * pairVar (stateData' H0 E γ x) true w w +
      A * Real.exp (-(1 / 100) * x.2) := by
    rw [hb]
    funext x
    rw [him, hκ]
  have hbp : b p = γ * pairVar (stateData' H0 E γ p) true w w + c * srcKap K₀ r p.2 := by
    rw [hbe, hκ]
  have hRp := hR p.1 p.2 ((scaps_coords hp).1.trans hρ) ((scaps_coords hp).2.trans hρ)
  have hmove := abs_le.1 (scaps_move hR hρ hρ0 hK0 hp)
  have hV2 : 0 < (V ^ 2)⁻¹ := inv_pos.2 (pow_pos hV0 2)
  -- lower bounds
  have hRlow : -((V ^ 2)⁻¹ / 8) ≤ γ * pairVar (stateData' H0 E γ p) true w w := by
    have h1 : 0 ≤ γ * pairVar (stateData' H0 E γ (Z, s)) true w w := him (Z, s) ▸ hR0
    have h2 : -(K * ρ) ≤ pairVar (stateData' H0 E γ p) true w w -
        pairVar (stateData' H0 E γ (Z, s)) true w w := hmove.1
    have h3 := mul_le_mul_of_nonneg_left h2 hγ.le
    have h4 : γ * (K * ρ) ≤ K * ρ := mul_le_of_le_one_left (mul_nonneg hK0 hρ0) hγ1
    linarith
  have hκlow : 99 / 100 * (V ^ 2)⁻¹ ≤ c * srcKap K₀ r p.2 := by
    have h1 := abs_le.1 (scaps_coords hp).2
    have h2 : c * srcKap K₀ r p.2 = c * srcKap K₀ r s * Real.exp (-(p.2 - s) / 100) := by
      unfold srcKap
      rw [mul_assoc, mul_assoc K₀, ← Real.exp_add]
      congr 3
      ring
    have h3 : 99 / 100 ≤ Real.exp (-(p.2 - s) / 100) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      linarith [h1.2]
    rw [h2, mul_comm (99 / 100)]
    exact mul_le_mul hsize h3 (by norm_num) (hV2.le.trans hsize)
  have hblow : (V ^ 2)⁻¹ / 2 ≤ b p := by
    rw [hbp]
    linarith
  have hb0 : 0 < b p := lt_of_lt_of_le (half_pos hV2) hblow
  have hκ2 : c * srcKap K₀ r p.2 ≤ 2 * b p := by
    rw [hbp] at hblow ⊢
    linarith
  -- derivatives
  have hexp := scaps_exp (X := Site l → ℝ) A (-(1 / 100)) p
  have hbcd : ContDiffAt ℝ 3 b p := by
    rw [hbe]
    exact (contDiffAt_const.mul hRp.1).add hexp.1
  have hV21 : 1 ≤ 2 * V ^ 2 * b p := by
    have h1 := mul_le_mul_of_nonneg_left hblow (show (0 : ℝ) ≤ 2 * V ^ 2 by positivity)
    have e : 2 * V ^ 2 * ((V ^ 2)⁻¹ / 2) = 1 := by
      have := hV0.ne'
      field_simp
    rwa [e] at h1
  have hD1 : (1 : ℝ) ≤ 3 * K * V ^ 2 := by
    have h1 : (1 : ℝ) ≤ V ^ 2 := one_le_pow₀ hV
    have h2 := one_le_mul_of_one_le_of_one_le hK h1
    nlinarith
  have hder : ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i b p‖ ≤ (3 * K * V ^ 2) ^ i * b p := by
    intro i hi1 hi
    have hi' : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
    have h1 : ContDiffAt ℝ i (fun x => pairVar (stateData' H0 E γ x) true w w) p :=
      hRp.1.of_le hi'
    have h1' : ContDiffAt ℝ i (fun x => γ • pairVar (stateData' H0 E γ x) true w w) p :=
      h1.const_smul γ
    have h2 : ContDiffAt ℝ i (fun x : (Site l → ℝ) × ℝ => A * Real.exp (-(1 / 100) * x.2)) p :=
      hexp.1.of_le hi'
    have e : b = (fun x => γ • pairVar (stateData' H0 E γ x) true w w) +
        fun x => A * Real.exp (-(1 / 100) * x.2) := hbe
    rw [e, iteratedFDeriv_add_apply h1' h2, iteratedFDeriv_const_smul_apply' (a := γ) h1, ← e]
    refine (norm_add_le _ _).trans ?_
    have h3 : ‖γ • iteratedFDeriv ℝ i (fun x => pairVar (stateData' H0 E γ x) true w w) p‖ ≤
        K := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
      exact (mul_le_of_le_one_left (norm_nonneg _) hγ1).trans
        (hRp.2 i (Finset.mem_Icc.2 ⟨hi1, hi⟩))
    have h4 : ‖iteratedFDeriv ℝ i
        (fun x : (Site l → ℝ) × ℝ => A * Real.exp (-(1 / 100) * x.2)) p‖ ≤ 2 * b p / 100 := by
      refine (hexp.2 i hi).trans ?_
      have h5 : |-(1 / 100 : ℝ)| ^ i ≤ 1 / 100 := by
        rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
        exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      have h6 : |A| * |-(1 / 100 : ℝ)| ^ i * Real.exp (-(1 / 100) * p.2) ≤
          (A * Real.exp (-(1 / 100) * p.2)) * (1 / 100) := by
        rw [abs_of_pos hA0, mul_right_comm]
        exact mul_le_mul_of_nonneg_left h5 (mul_nonneg hA0.le (Real.exp_pos _).le)
      rw [← hκ] at h6
      linarith
    have h7 : K ≤ K * (2 * V ^ 2 * b p) := le_mul_of_one_le_right hK0 hV21
    have h8 : (1 : ℝ) ≤ K * V ^ 2 := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hV)
    have h9 : 3 * K * V ^ 2 ≤ (3 * K * V ^ 2) ^ i := le_self_pow₀ hD1 (by omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h9 hb0.le)
    have h10 : b p ≤ K * V ^ 2 * b p := le_mul_of_one_le_left hb0.le h8
    have h11 := add_le_add h3 h4
    nlinarith
  have hinv := scaps_invSqrt hbcd hb0 hD1 hder
  have hroot : b p ^ (-(1 / 2) : ℝ) ≤ 2 * V := by
    rw [Real.rpow_neg hb0.le, ← Real.sqrt_eq_rpow]
    have h1 : (2 * V)⁻¹ ≤ Real.sqrt (b p) := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ hblow)
      have e : (2 * V)⁻¹ ^ 2 = (V ^ 2)⁻¹ / 4 := by
        rw [inv_pow, mul_pow, mul_inv]
        ring
      rw [e]
      linarith
    exact inv_le_of_inv_le₀ (by positivity) h1
  have hbp' : (star w ⬝ᵥ ((stateData' H0 E γ p).G *ᵥ w)).im + c * srcKap K₀ r p.2 = b p := by
    rw [hb]
  have hfun : (fun x => ((star w ⬝ᵥ ((stateData' H0 E γ x).G *ᵥ w)).im +
      c * srcKap K₀ r x.2) ^ (-(1 / 2) : ℝ)) = fun x => b x ^ (-(1 / 2) : ℝ) := by
    rw [hb]
  rw [hbp', hfun]
  refine ⟨hb0, hinv.1, fun i hi => (hinv.2 i hi).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hroot (by positivity)).trans (le_of_eq ?_)
  ring

/-! ### The variables -/

/-- A nonzero site vector is a positive multiple of a unit vector. -/
private theorem scaps_unit {ξ : Site l → ℂ} (hξ : ξ ≠ 0) :
    0 < ∑ a, ‖ξ a‖ ^ 2 ∧ ∃ w : Site l → ℂ,
      ξ = ((Real.sqrt (∑ a, ‖ξ a‖ ^ 2) : ℝ) : ℂ) • w ∧ ∑ a, ‖w a‖ ^ 2 = 1 := by
  have hS : 0 < ∑ a, ‖ξ a‖ ^ 2 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hξ
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨x, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hx) 2⟩
  have hr : 0 < Real.sqrt (∑ a, ‖ξ a‖ ^ 2) := Real.sqrt_pos.2 hS
  have hrc : ((Real.sqrt (∑ a, ‖ξ a‖ ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine ⟨hS, ((Real.sqrt (∑ a, ‖ξ a‖ ^ 2) : ℝ) : ℂ)⁻¹ • ξ, ?_, ?_⟩
  · rw [smul_inv_smul₀ hrc]
  · simp only [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt hS.le]
    exact inv_mul_cancel₀ hS.ne'

/-- `B_κ(f) = |Df|²(Im w*Gw + κ|f|²/|Df|²)` for `Df = |Df|w`. -/
private theorem scaps_mapForm (d : RespData l) (κ : ℝ) {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ)
    (f : Fin n → ℂ) {S : ℝ} (hS : 0 < S) {w : Site l → ℂ}
    (h : D *ᵥ f = ((Real.sqrt S : ℝ) : ℂ) • w) :
    mapForm d κ D f = S * ((star w ⬝ᵥ (d.G *ᵥ w)).im + (∑ i, ‖f i‖ ^ 2) / S * κ) := by
  have e : star (D *ᵥ f) ⬝ᵥ (d.G *ᵥ (D *ᵥ f)) = (S : ℂ) * (star w ⬝ᵥ (d.G *ᵥ w)) := by
    rw [h, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hS.le]
  unfold mapForm
  rw [e, Complex.im_ofReal_mul]
  have := hS.ne'
  field_simp

/-- The variables with `Df = 0`, and the pairings with `Dg = 0`, vanish. -/
private theorem scaps_zero (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) {n : ℕ}
    (D : Matrix (Site l) (Fin n) ℂ) (j : ℕ) (rev : Bool) (g f : Fin n → ℂ) (k : Fin 6)
    (h : D *ᵥ f = 0 ∨ D *ᵥ g = 0 ∧ 2 ≤ k.val) : mapVar d κ φ D j rev g f k = 0 := by
  rcases h with h | ⟨h, hk⟩
  · have h1 : srcOut d φ j rev (D *ᵥ f) = 0 := by
      rw [h]
      unfold srcOut
      rw [mulVec_zero]
    have h2 : outN d φ j rev (D *ᵥ f) = 0 := by
      unfold outN l2sq
      simp [h1]
    have h3 : outF d φ j rev (D *ᵥ f) = 0 := by
      unfold outF wNorm
      rw [h1]
      simp [Real.zero_rpow]
    have h4 : srcPair d φ j rev (D *ᵥ g) (D *ᵥ f) = 0 := by
      unfold srcPair
      rw [h, mulVec_zero, dotProduct_zero]
    fin_cases k <;> simp [mapVar, h2, h3, h4]
  · have h4 : srcPair d φ j rev (D *ᵥ g) (D *ᵥ f) = 0 := by
      unfold srcPair
      rw [h, star_zero, zero_dotProduct]
    fin_cases k
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    all_goals simp [mapVar, h4]

/-- A variable that vanishes at all states has every joint cap with a nonnegative bound. -/
private theorem scaps_cap_zero {F : (Site l → ℝ) × ℝ → ℝ} (hF : ∀ p, F p = 0) (Z : Site l → ℝ)
    (s ρ : ℝ) {B : ℝ} (hB : 0 ≤ B) : JointCap F Z s ρ B := by
  intro Z' s' _ _
  have e : F = fun _ => (0 : ℝ) := funext hF
  rw [e]
  refine ⟨contDiffAt_const, fun i hi => ?_⟩
  rw [iteratedFDeriv_const_of_ne (by have := (Finset.mem_Icc.1 hi).1; omega)]
  simpa using hB

/-- The diagonal variables are the ratios `N_j/B` and `F_j/B²` of the library at the site vector
`√γ Df`, with a regularizer of the same rate for all states. -/
private theorem scaps_diag (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (φ : Site l → ℝ) {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ) {K₀ : ℝ} (r : ℝ) (hK : 0 < K₀)
    (j : ℕ) (rev : Bool) (g : Fin n → ℂ) {f : Fin n → ℂ} (hf : f ≠ 0) (hD : D *ᵥ f ≠ 0) :
    ∃ sr : ℝ, ∃ ξ : Site l → ℂ, ∀ p : (Site l → ℝ) × ℝ,
      mapVar (stateData' H0 E γ p) (srcKap K₀ r p.2) φ D j rev g f 0 =
          normN (stateData' H0 E γ p) (kappaReg 0 sr p.2) φ j rev ξ ∧
        mapVar (stateData' H0 E γ p) (srcKap K₀ r p.2) φ D j rev g f 1 =
          normF (stateData' H0 E γ p) (kappaReg 0 sr p.2) φ j rev ξ := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Site l → ℂ, ξ = ((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f) :=
    ⟨_, rfl⟩
  have hc : (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (one_div_pos.2 hγ)).ne')
  have hξ0 : ξ ≠ 0 := hξ ▸ smul_ne_zero hc hD
  have hS : 0 < ∑ a, ‖ξ a‖ ^ 2 := (scaps_unit hξ0).1
  have hq : 0 < ∑ i, ‖f i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩
  obtain ⟨S, hSe⟩ : ∃ S, S = ∑ a, ‖ξ a‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hqe⟩ : ∃ q, q = ∑ i, ‖f i‖ ^ 2 := ⟨_, rfl⟩
  rw [← hSe] at hS
  rw [← hqe] at hq
  refine ⟨100 * Real.log (K₀ * Real.exp (r / 100) * q / S), ξ, fun p => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = stateData' H0 E γ p := ⟨_, rfl⟩
  have hdm : d.m = 1 / γ := hd ▸ (scaps_state H0 E γ p).1
  have hm : 0 < d.m := hdm ▸ one_div_pos.2 hγ
  have hdic := fun rv => srcOut_dictionary d hm φ j rv (D *ᵥ f) (D *ᵥ f)
  simp only [hdm, ← hξ] at hdic
  have hz : zj d (lipW d φ) j rev ξ = srcOut d φ j rev (D *ᵥ f) := (hdic rev).1
  have hB : srcB d (kappaReg 0 (100 * Real.log (K₀ * Real.exp (r / 100) * q / S)) p.2) ξ =
      mapForm d (srcKap K₀ r p.2) D f := by
    unfold srcB mapForm kappaReg srcKap
    rw [(hdic rev).2.2, ← hSe, ← hqe]
    congr 1
    have e : Real.exp (0 * (1 + 100 * Real.log (K₀ * Real.exp (r / 100) * q / S))) *
        Real.exp (-(p.2 - 100 * Real.log (K₀ * Real.exp (r / 100) * q / S)) / 100) =
          K₀ * Real.exp (r / 100) * q / S * Real.exp (-p.2 / 100) := by
      rw [zero_mul, Real.exp_zero, one_mul,
        show -(p.2 - 100 * Real.log (K₀ * Real.exp (r / 100) * q / S)) / 100 =
          Real.log (K₀ * Real.exp (r / 100) * q / S) + -p.2 / 100 by ring,
        Real.exp_add, Real.exp_log (by positivity)]
    rw [e, show -(p.2 - r) / 100 = r / 100 + -p.2 / 100 by ring, Real.exp_add]
    have := hS.ne'
    field_simp
  rw [← hd]
  constructor
  · unfold normN
    rw [hB, hz]
    simp only [mapVar, outN, l2sq, sqSum, Matrix.cons_val_zero]
  · unfold normF
    rw [hB, hz]
    simp only [mapVar, outF, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- A pairing component is a signed real or imaginary part of `A_j/√(B(g)B(f))`. -/
private theorem scaps_part (φ : Site l → ℝ) {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ) (j : ℕ)
    (rev : Bool) (g f : Fin n → ℂ) (k : Fin 6) (hk : 2 ≤ k.val) :
    ∃ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 ∧ ∀ (d : RespData l) (κ : ℝ), mapVar d κ φ D j rev g f k =
      L (srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)) /
        (Real.sqrt (mapForm d κ D g) * Real.sqrt (mapForm d κ D f)) := by
  fin_cases k
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact ⟨Complex.reCLM, scaps_reN, fun d κ => by simp [mapVar]⟩
  · exact ⟨-Complex.reCLM, (norm_neg _).le.trans scaps_reN, fun d κ => by simp [mapVar]⟩
  · exact ⟨Complex.imCLM, scaps_imN, fun d κ => by simp [mapVar]⟩
  · exact ⟨-Complex.imCLM, (norm_neg _).le.trans scaps_imN, fun d κ => by simp [mapVar]⟩

/-- Joint caps of a pairing component with `Df ≠ 0`, `Dg ≠ 0`, from the joint caps of the entries
of `G'` and of `Im w*G'w` at unit vectors `w`. -/
private theorem scaps_pairing {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ q V s R K ρ K₀ r : ℝ} {Z : Site l → ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hV : 1 ≤ V)
    (hγV : 1 / γ ≤ V) (hlV : (l : ℝ) ≤ V) (hs : 0 ≤ s) (hsV : s ≤ 1 + Real.log V)
    (hq : 0 ≤ q ∧ q < 1) (hcap : CappedPt H0 E γ q V Z s) (hρ : ρ ≤ R) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hK : 1 ≤ K) (hKρ : K * ρ ≤ (V ^ 2)⁻¹ / 8)
    (hent : ∀ a b : Site l,
      JointCap (fun x => (gPr (stateData' H0 E γ x) a b).re) Z s R K ∧
        JointCap (fun x => (gPr (stateData' H0 E γ x) a b).im) Z s R K)
    (hR : ∀ w : Site l → ℂ, ∑ a, ‖w a‖ ^ 2 = 1 →
      JointCap (fun x => pairVar (stateData' H0 E γ x) true w w) Z s R K)
    (hK₀ : 0 < K₀) {n : ℕ} {D : Matrix (Site l) (Fin n) ℂ}
    (hsize : ∀ f, l2sq (D *ᵥ f) ≤ V ^ 2 * srcKap K₀ r s * ∑ i, ‖f i‖ ^ 2) {φ : Site l → ℝ}
    (hφ : IsLip φ) {g f : Fin n → ℂ} {j m : ℕ} (hj : j ≤ m) (rev : Bool) (k : Fin 6)
    (hk : 2 ≤ k.val) (hDg : D *ᵥ g ≠ 0) (hDf : D *ᵥ f ≠ 0) :
    JointCap (fun p => mapVar (stateData' H0 E γ p) (srcKap K₀ r p.2) φ D j rev g f k) Z s ρ
      (64 * (8 * (((m : ℝ) + 1) ^ 3 * Real.exp m) * (10 * K * V ^ 4 * V ^ (m + 2))) *
        (648 * K ^ 3 * V ^ 7) ^ 2) := by
  intro Z' s' hZ hs'
  have hp : (Z', s') ∈ Metric.closedBall (Z, s) ρ := by
    rw [mem_closedBall_iff_norm]
    exact max_le hZ hs'
  obtain ⟨p, hpe⟩ : ∃ p : (Site l → ℝ) × ℝ, p = (Z', s') := ⟨_, rfl⟩
  rw [← hpe] at hp ⊢
  have hp2 : -1 ≤ p.2 := by
    have h1 := abs_le.1 (scaps_coords hp).2
    linarith [h1.1]
  have hV0 : 0 < V := lt_of_lt_of_le one_pos hV
  have hV2 : (V ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hV)
  have hKρ1 : K * ρ ≤ 1 := by linarith
  obtain ⟨hSf, w, hw, hw1⟩ := scaps_unit hDf
  obtain ⟨hSg, v, hv, hv1⟩ := scaps_unit hDg
  obtain ⟨Sf, hSfe⟩ : ∃ S, S = ∑ a, ‖(D *ᵥ f) a‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Sg, hSge⟩ : ∃ S, S = ∑ a, ‖(D *ᵥ g) a‖ ^ 2 := ⟨_, rfl⟩
  rw [← hSfe] at hSf hw
  rw [← hSge] at hSg hv
  -- the size condition at the centre
  have hcpos : ∀ (h : Fin n → ℂ) (S : ℝ), 0 < S → S = ∑ a, ‖(D *ᵥ h) a‖ ^ 2 →
      0 < (∑ i, ‖h i‖ ^ 2) / S ∧ (V ^ 2)⁻¹ ≤ (∑ i, ‖h i‖ ^ 2) / S * srcKap K₀ r s := by
    intro h S hS hSe
    have h1 : S ≤ V ^ 2 * srcKap K₀ r s * ∑ i, ‖h i‖ ^ 2 := hSe ▸ hsize h
    have hκ : 0 < srcKap K₀ r s := mul_pos hK₀ (Real.exp_pos _)
    have h0 : 0 < ∑ i, ‖h i‖ ^ 2 := by
      refine (Finset.sum_nonneg fun _ _ => sq_nonneg _).lt_of_ne' fun h0 => ?_
      rw [h0, mul_zero] at h1
      exact absurd h1 (not_le.2 hS)
    refine ⟨div_pos h0 hS, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hS, inv_mul_le_iff₀ (pow_pos hV0 2)]
    calc S ≤ V ^ 2 * srcKap K₀ r s * ∑ i, ‖h i‖ ^ 2 := h1
      _ = V ^ 2 * ((∑ i, ‖h i‖ ^ 2) * srcKap K₀ r s) := by ring
  have hcf := hcpos f Sf hSf hSfe
  have hcg := hcpos g Sg hSg hSge
  have hRpos : ∀ u : Site l → ℂ, 0 ≤ (star u ⬝ᵥ ((stateData' H0 E γ (Z, s)).G *ᵥ u)).im := by
    intro u
    have h1 := (srcR_ward hH hγ hcap.1 0 0 false u 1 zero_le_one).2.1
    have hm := (commOps_root hH hγ hcap.1).2.2.1
    unfold srcR gPr at h1
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.im_ofReal_mul] at h1
    exact nonneg_of_mul_nonneg_right h1 hm
  have hfm := scaps_form (K₀ := K₀) (r := r) (c := (∑ i, ‖f i‖ ^ 2) / Sf) (w := w) hγ hγ1 hV hρ
    hρ0 hρ1 hK hKρ hK₀ hcf.1 (hR w hw1) (hRpos w) hcf.2 hp
  have hgm := scaps_form (K₀ := K₀) (r := r) (c := (∑ i, ‖g i‖ ^ 2) / Sg) (w := v) hγ hγ1 hV hρ
    hρ0 hρ1 hK hKρ hK₀ hcg.1 (hR v hv1) (hRpos v) hcg.2 hp
  have hBge : ∀ a b : Site l, ContDiffAt ℝ 3 (fun x => gPr (stateData' H0 E γ x) a b) p ∧
      ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i (fun x => gPr (stateData' H0 E γ x) a b) p‖ ≤
        10 * K * V ^ 4 := fun a b =>
    scaps_gent hV hρ hρ0 hK hKρ1 hp (hent a b).1 (hent a b).2
      (scaps_centre hH hγ hV hγV hsV hq hcap a b)
  have hnum := scaps_num hγ hγ1 hV hlV
    (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hK)) (pow_nonneg hV0.le 4)) hφ hj
    rev hv1 hw1 hp2 hBge
  obtain ⟨L, hL, hpart⟩ := scaps_part φ D j rev g f k hk
  have hLnum := scaps_clm L (N := 1) hnum hL
  rw [one_mul] at hLnum
  have h1 := scaps_mul hLnum ⟨hgm.2.1, hgm.2.2⟩
  have h2 := scaps_mul h1 ⟨hfm.2.1, hfm.2.2⟩
  -- the component is the product near the point
  have hev : (fun x => mapVar (stateData' H0 E γ x) (srcKap K₀ r x.2) φ D j rev g f k)
      =ᶠ[nhds p] fun x => L (srcPair (stateData' H0 E γ x) φ j rev v w) *
        ((star v ⬝ᵥ ((stateData' H0 E γ x).G *ᵥ v)).im +
          (∑ i, ‖g i‖ ^ 2) / Sg * srcKap K₀ r x.2) ^ (-(1 / 2) : ℝ) *
        ((star w ⬝ᵥ ((stateData' H0 E γ x).G *ᵥ w)).im +
          (∑ i, ‖f i‖ ^ 2) / Sf * srcKap K₀ r x.2) ^ (-(1 / 2) : ℝ) := by
    have hpos : ∀ {u : Site l → ℂ} {c : ℝ},
        0 < (star u ⬝ᵥ ((stateData' H0 E γ p).G *ᵥ u)).im + c * srcKap K₀ r p.2 →
        ContDiffAt ℝ 3 (fun x => ((star u ⬝ᵥ ((stateData' H0 E γ x).G *ᵥ u)).im +
          c * srcKap K₀ r x.2) ^ (-(1 / 2) : ℝ)) p →
        ∀ᶠ x in nhds p,
          0 < (star u ⬝ᵥ ((stateData' H0 E γ x).G *ᵥ u)).im + c * srcKap K₀ r x.2 := by
      intro u c h0 hcd
      have h3 := hcd.continuousAt.eventually
        (lt_mem_nhds (Real.rpow_pos_of_pos h0 (-(1 / 2) : ℝ)))
      have hUr := (hR u)
      refine h3.mono fun x hx => ?_
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with hlt | heq
      · rw [Real.rpow_def_of_neg hlt, show -(1 / 2 : ℝ) * Real.pi = -(Real.pi / 2) by ring,
          Real.cos_neg, Real.cos_pi_div_two, mul_zero] at hx
        exact lt_irrefl _ hx
      · rw [heq, Real.zero_rpow (by norm_num)] at hx
        exact lt_irrefl _ hx
    filter_upwards [hpos hgm.1 hgm.2.1, hpos hfm.1 hfm.2.1] with x hxg hxf
    have hbg := scaps_mapForm (stateData' H0 E γ x) (srcKap K₀ r x.2) D g hSg hv
    have hbf := scaps_mapForm (stateData' H0 E γ x) (srcKap K₀ r x.2) D f hSf hw
    have hpair : srcPair (stateData' H0 E γ x) φ j rev (D *ᵥ g) (D *ᵥ f) =
        ((Real.sqrt Sg * Real.sqrt Sf : ℝ) : ℂ) *
          srcPair (stateData' H0 E γ x) φ j rev v w := by
      unfold srcPair
      rw [hv, hw, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    have hLs : ∀ (a : ℝ) (z : ℂ), L ((a : ℂ) * z) = a * L z := by
      intro a z
      rw [← Complex.real_smul, map_smul, smul_eq_mul]
    have hinv : ∀ b : ℝ, 0 < b → b ^ (-(1 / 2) : ℝ) = (Real.sqrt b)⁻¹ := fun b hb => by
      rw [Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
    rw [hpart, hbg, hbf, hpair, hLs, Real.sqrt_mul hSg.le, Real.sqrt_mul hSf.le, hinv _ hxg,
      hinv _ hxf]
    have h5 : Real.sqrt Sg ≠ 0 := (Real.sqrt_pos.2 hSg).ne'
    have h6 : Real.sqrt Sf ≠ 0 := (Real.sqrt_pos.2 hSf).ne'
    have h7 := (Real.sqrt_pos.2 hxg).ne'
    have h8 := (Real.sqrt_pos.2 hxf).ne'
    field_simp
  refine ⟨h2.1.congr_of_eventuallyEq hev, fun i hi => ?_⟩
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
  refine (h2.2 i (Finset.mem_Icc.1 hi).2).trans (le_of_eq ?_)
  ring

/-- Joint caps of the tested variables of §16.2 [sub:sources-2] at a capped point of `H₀ + diag Z`,
for coefficient maps with `‖Df‖₂² ≤ V²κ_s|f|²`, on a ball of radius `cV^{−a₀}` with the bound
`CV^{a₂}`. -/
theorem mapVar_jointCap (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a₂ C : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V →
      1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s →
      ∀ (n : ℕ) (D : Matrix (Site l) (Fin n) ℂ) (K₀ r : ℝ), 0 < K₀ →
        (∀ f, l2sq (D *ᵥ f) ≤ V ^ 2 * srcKap K₀ r s * ∑ i, ‖f i‖ ^ 2) →
      ∀ (φ : Site l → ℝ) (g f : Fin n → ℂ) (j : ℕ) (rev : Bool) (k : Fin 6), IsLip φ → j ≤ m →
        g ≠ 0 → f ≠ 0 →
        JointCap (fun p => mapVar (stateData' H0 E γ p) (srcKap K₀ r p.2) φ D j rev g f k) Z s
          (c * V ^ (-a₀)) (C * V ^ a₂) := by
  obtain ⟨c1, hc1, a1, b1, C1, H1⟩ := derivCaps_sources' q hq aH m 0
  obtain ⟨c2, hc2, a2, b2, C2, H2⟩ := derivCaps_srcR' q hq aH
  obtain ⟨c3, hc3, a3, b3, C3, H3⟩ := derivCaps_state' q hq aH
  -- one radius and one bound for the three families
  obtain ⟨A0, hA1, hA2, hA3, hA0⟩ : ∃ A : ℝ, a1 ≤ A ∧ a2 ≤ A ∧ a3 ≤ A ∧ 0 ≤ A :=
    ⟨max (max a1 a2) (max a3 0), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨B0, hB1, hB2, hB3, hB0⟩ : ∃ B : ℝ, b1 ≤ B ∧ b2 ≤ B ∧ b3 ≤ B ∧ 0 ≤ B :=
    ⟨max (max b1 b2) (max b3 0), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨C0, hC1, hC2, hC3, hC0⟩ : ∃ C : ℝ, C1 ≤ C ∧ C2 ≤ C ∧ C3 ≤ C ∧ 1 ≤ C :=
    ⟨max (max C1 C2) (max C3 1), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨c0, hd1, hd2, hd3, hc0, hc01⟩ : ∃ c : ℝ, c ≤ c1 ∧ c ≤ c2 ∧ c ≤ c3 ∧ 0 < c ∧ c ≤ 1 :=
    ⟨min (min c1 c2) (min c3 1), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      lt_min (lt_min hc1 hc2) (lt_min hc3 one_pos),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hC00 : 0 < C0 := lt_of_lt_of_le one_pos hC0
  obtain ⟨M, hM, hMe⟩ : ∃ M : ℝ, 1 ≤ M ∧ M = ((m : ℝ) + 1) ^ 3 * Real.exp m := by
    refine ⟨_, ?_, rfl⟩
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
      (Real.one_le_exp (Nat.cast_nonneg _))
  refine ⟨c0 / (8 * C0), by positivity, A0 + B0 + 2, 7 * B0 + m + 20,
    64 * (80 * M) * 648 ^ 2 * C0 ^ 7, ?_⟩
  intro l _ H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap n D K₀ r hK₀ hsize φ g f j rev k hφ
    hj _ hf
  have hV0 : 0 < V := lt_of_lt_of_le one_pos hV
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hlV : (l : ℝ) ≤ V := (le_self_pow₀ hl1 two_ne_zero).trans hl
  obtain ⟨W, hW⟩ : ∃ W, W = V ^ B0 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = V ^ A0 := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := hW ▸ Real.one_le_rpow hV hB0
  have hU1 : 1 ≤ U := hU ▸ Real.one_le_rpow hV hA0
  have hW0 : 0 < W := lt_of_lt_of_le one_pos hW1
  have hU0 : 0 < U := lt_of_lt_of_le one_pos hU1
  have hρe : c0 / (8 * C0) * V ^ (-(A0 + B0 + 2)) = c0 / (8 * C0) * (U⁻¹ * W⁻¹ * (V ^ 2)⁻¹) := by
    rw [Real.rpow_neg hV0.le, Real.rpow_add hV0, Real.rpow_add hV0, Real.rpow_two, mul_inv,
      mul_inv, hU, hW]
  have ha₂ : V ^ (7 * B0 + m + 20) = W ^ 7 * V ^ m * V ^ 20 := by
    rw [Real.rpow_add hV0, Real.rpow_add hV0, show 7 * B0 = B0 * ((7 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul hV0.le, Real.rpow_natCast, Real.rpow_natCast,
      show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hW]
  rw [hρe, ha₂]
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = c0 / (8 * C0) * (U⁻¹ * W⁻¹ * (V ^ 2)⁻¹) := ⟨_, rfl⟩
  rw [← hρd]
  obtain ⟨K, hKd⟩ : ∃ K, K = C0 * W := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hKd ▸ one_le_mul_of_one_le_of_one_le hC0 hW1
  have hρ0 : 0 < ρ := by rw [hρd]; positivity
  have hV2 : (V ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hV)
  have hUi : U⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hU1
  have hWi : W⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hW1
  -- the radius is below the radii of the three families
  have hρR : ρ ≤ c0 * U⁻¹ := by
    have e : ρ = c0 * U⁻¹ * ((8 * C0)⁻¹ * W⁻¹ * (V ^ 2)⁻¹) := by
      rw [hρd, div_eq_mul_inv]
      ring
    have h1 : (8 * C0)⁻¹ * W⁻¹ * (V ^ 2)⁻¹ ≤ 1 := by
      have h8 : (8 * C0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h9 : (8 * C0)⁻¹ * W⁻¹ ≤ 1 :=
        (mul_le_of_le_one_right (inv_nonneg.2 (by linarith)) hWi).trans h8
      exact (mul_le_of_le_one_right (mul_nonneg (inv_nonneg.2 (by linarith))
        (inv_nonneg.2 hW0.le)) hV2).trans h9
    rw [e]
    exact mul_le_of_le_one_right (mul_nonneg hc0.le (inv_nonneg.2 hU0.le)) h1
  have hcU : c0 * U⁻¹ ≤ 1 := (mul_le_of_le_one_right hc0.le hUi).trans hc01
  have hρ1 : ρ ≤ 1 := hρR.trans hcU
  have hKρ : K * ρ ≤ (V ^ 2)⁻¹ / 8 := by
    have e : K * ρ = c0 * U⁻¹ * ((V ^ 2)⁻¹ / 8) := by
      rw [hKd, hρd]
      have := hC00.ne'
      have := hW0.ne'
      field_simp
    rw [e]
    exact mul_le_of_le_one_left (by positivity) hcU
  have hrad : ∀ ci ai : ℝ, c0 ≤ ci → ai ≤ A0 → ρ ≤ ci * V ^ (-ai) := by
    intro ci ai hci hai
    refine hρR.trans (mul_le_mul hci ?_ (inv_nonneg.2 hU0.le) (hc0.le.trans hci))
    rw [hU, ← Real.rpow_neg hV0.le]
    exact Real.rpow_le_rpow_of_exponent_le hV (neg_le_neg hai)
  have hbound : ∀ Ci bi : ℝ, Ci ≤ C0 → bi ≤ B0 → Ci * V ^ bi ≤ K := by
    intro Ci bi hCi hbi
    rw [hKd, hW]
    exact mul_le_mul hCi (Real.rpow_le_rpow_of_exponent_le hV hbi)
      (Real.rpow_nonneg hV0.le _) hC00.le
  have hbig : K ≤ 64 * (80 * M) * 648 ^ 2 * C0 ^ 7 * (W ^ 7 * V ^ m * V ^ 20) := by
    have h1 : C0 ≤ C0 ^ 7 := le_self_pow₀ hC0 (by norm_num)
    have h2 : W ≤ W ^ 7 := le_self_pow₀ hW1 (by norm_num)
    have h3 : (1 : ℝ) ≤ 64 * (80 * M) * 648 ^ 2 := by nlinarith
    have h4 : (1 : ℝ) ≤ V ^ m * V ^ 20 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hV) (one_le_pow₀ hV)
    have h5 : C0 * W ≤ C0 ^ 7 * W ^ 7 := mul_le_mul h1 h2 hW0.le (pow_nonneg hC00.le 7)
    have h6 : (1 : ℝ) ≤ 64 * (80 * M) * 648 ^ 2 * (V ^ m * V ^ 20) :=
      one_le_mul_of_one_le_of_one_le h3 h4
    have e : 64 * (80 * M) * 648 ^ 2 * C0 ^ 7 * (W ^ 7 * V ^ m * V ^ 20) =
        (C0 ^ 7 * W ^ 7) * (64 * (80 * M) * 648 ^ 2 * (V ^ m * V ^ 20)) := by ring
    rw [e, hKd]
    exact h5.trans (le_mul_of_one_le_right (by positivity) h6)
  have hB0' : 0 ≤ 64 * (80 * M) * 648 ^ 2 * C0 ^ 7 * (W ^ 7 * V ^ m * V ^ 20) :=
    le_trans (zero_le_one.trans hK1) hbig
  by_cases hDf : D *ᵥ f = 0
  · exact scaps_cap_zero (fun p => scaps_zero _ _ φ D j rev g f k (Or.inl hDf)) _ _ _ hB0'
  by_cases hk : k.val < 2
  · obtain ⟨sr, ξ, hξ⟩ := scaps_diag H0 E hγ φ D r hK₀ j rev g hf hDf
    have h := H1 l H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap sr φ ξ ξ j rev hφ hj
    have hk' : k = 0 ∨ k = 1 := by
      rcases k with ⟨k, hk6⟩
      have : k < 2 := hk
      interval_cases k
      · exact Or.inl (Fin.ext rfl)
      · exact Or.inr (Fin.ext rfl)
    rcases hk' with rfl | rfl
    · have e : (fun p : (Site l → ℝ) × ℝ =>
            mapVar (stateData' H0 E γ p) (srcKap K₀ r p.2) φ D j rev g f 0) =
          fun p => normN (stateData' H0 E γ p) (kappaReg 0 sr p.2) φ j rev ξ :=
        funext fun p => (hξ p).1
      rw [e]
      exact scaps_mono h.1 (hrad c1 a1 hd1 hA1) ((hbound C1 b1 hC1 hB1).trans hbig)
    · have e : (fun p : (Site l → ℝ) × ℝ =>
            mapVar (stateData' H0 E γ p) (srcKap K₀ r p.2) φ D j rev g f 1) =
          fun p => normF (stateData' H0 E γ p) (kappaReg 0 sr p.2) φ j rev ξ :=
        funext fun p => (hξ p).2
      rw [e]
      exact scaps_mono h.2.1 (hrad c1 a1 hd1 hA1) ((hbound C1 b1 hC1 hB1).trans hbig)
  have hk2 : 2 ≤ k.val := not_lt.1 hk
  by_cases hDg : D *ᵥ g = 0
  · exact scaps_cap_zero (fun p => scaps_zero _ _ φ D j rev g f k (Or.inr ⟨hDg, hk2⟩)) _ _ _ hB0'
  have hent : ∀ a b : Site l,
      JointCap (fun x => (gPr (stateData' H0 E γ x) a b).re) Z s ρ K ∧
        JointCap (fun x => (gPr (stateData' H0 E γ x) a b).im) Z s ρ K := by
    intro a b
    have h := H3 l H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap a b
    exact ⟨scaps_mono h.2.2.2.2.2.1 (hrad c3 a3 hd3 hA3) (hbound C3 b3 hC3 hB3),
      scaps_mono h.2.2.2.2.2.2 (hrad c3 a3 hd3 hA3) (hbound C3 b3 hC3 hB3)⟩
  have hR : ∀ w : Site l → ℂ, ∑ a, ‖w a‖ ^ 2 = 1 →
      JointCap (fun x => pairVar (stateData' H0 E γ x) true w w) Z s ρ K := by
    intro w hw
    have h := H2 l H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap true w w (hw ▸ hV) (hw ▸ hV)
    exact scaps_mono h (hrad c2 a2 hd2 hA2) (hbound C2 b2 hC2 hB2)
  have h := scaps_pairing hB.1 hγ hγ1 hV hγV hlV hs hsV hq hcap le_rfl hρ0.le hρ1 hK1 hKρ hent
    hR hK₀ hsize hφ hj rev k hk2 hDg hDf
  refine scaps_mono h le_rfl ?_
  have e : 64 * (8 * (((m : ℝ) + 1) ^ 3 * Real.exp m) * (10 * K * V ^ 4 * V ^ (m + 2))) *
        (648 * K ^ 3 * V ^ 7) ^ 2 =
      64 * (80 * M) * 648 ^ 2 * C0 ^ 7 * (W ^ 7 * V ^ m * V ^ 20) := by
    rw [← hMe, hKd, pow_add]
    ring
  exact e.le

/-- The caps of the tested variables on the step balls of a fine grid, for a map with
`‖Df‖₂² ≤ L⁴κ_s|f|²` at all times of the grid, §16.3 [sub:sources-3]. -/
theorem mapVar_derivCap (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) (m : ℕ) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng Dt : ℝ),
      GridSizes l r.γ r.g Ng r.x N0 AF Dt → |r.E| ≤ 4 → r.gp.q = q → r.BaseOK →
      (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → gridTime r.g n ≤ pVol l →
      ∀ (dim : ℕ) (D : Matrix (Site l) (Fin dim) ℂ) (K₀ s₀ : ℝ), 0 < K₀ →
        (∀ k ≤ n, ∀ f, l2sq (D *ᵥ f) ≤
          (l : ℝ) ^ 4 * srcKap K₀ s₀ (gridTime r.g k) * ∑ i, ‖f i‖ ^ 2) →
      ∀ (φ : Site l → ℝ) (g f : Fin dim → ℂ) (j : ℕ) (rev : Bool) (k : Fin 6), IsLip φ → j ≤ m →
        g ≠ 0 → f ≠ 0 →
        r.DerivCap Ng AF fun H0 s Z =>
          mapVar (stateData' H0 r.E r.γ (Z, s)) (srcKap K₀ s₀ s) φ D j rev g f k := by
  obtain ⟨c, hc, a₀, a₂, C, h⟩ := mapVar_jointCap q hq aH m
  obtain ⟨AF0, G⟩ := derivCaps_grid c a₀ a₂ C hc
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, G⟩ := G AF hAF
  refine ⟨N0, fun l _ n Ωs _ r Ng Dt hsz hE hgp _ hB hT dim D K₀ s₀ hK₀ hsize φ g f j rev k hφ
    hj hg hf => ?_⟩
  obtain ⟨hγ, hγ1, hγV, hN0, hlN, hmesh, -, -, hxN⟩ := hsz
  intro ω i Z hZ
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hV : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hNg1 : 1 ≤ Ng := hV.trans hlN
  have hmesh' : r.g.MeshCond Ng (2 * AF + 10) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))
  have hcap : ∀ k', ∀ Z ∈ r.guard ω k',
      JointCap (fun p => mapVar (stateData' (r.H0 ω) r.E r.γ (p.1, p.2)) (srcKap K₀ s₀ p.2) φ D j
        rev g f k) Z (gridTime r.g k') (c * ((l : ℝ) ^ 2) ^ (-a₀))
          (C * ((l : ℝ) ^ 2) ^ a₂) := by
    intro k' Z hZ
    have hcp := derivCaps_guard_capped r ω k' Z hZ
    rw [hgp] at hcp
    have h0 : 0 ≤ gridTime r.g k' := by
      unfold gridTime
      exact r.g.time_zero.symm.le.trans (r.g.strictMono.monotone (Fin.zero_le _))
    have hkn : gridTime r.g k' ≤ gridTime r.g n :=
      r.g.strictMono.monotone (Fin.mk_le_mk.2 ((min_le_right k' n).trans (min_self n).ge))
    have hmin : gridTime r.g (min k' n) = gridTime r.g k' := by
      unfold gridTime
      exact congrArg r.g.time (Fin.ext (by simp only [min_assoc, min_self]))
    have hsize' : ∀ f, l2sq (D *ᵥ f) ≤
        ((l : ℝ) ^ 2) ^ 2 * srcKap K₀ s₀ (gridTime r.g k') * ∑ i, ‖f i‖ ^ 2 := by
      intro f
      have h1 := hsize (min k' n) (min_le_right _ _) f
      rwa [hmin, show (l : ℝ) ^ 4 = ((l : ℝ) ^ 2) ^ 2 by ring] at h1
    simpa only [Prod.mk.eta] using h l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (gridTime r.g k') Z (hB ω)
      hE hγ hγ1 hV hγV le_rfl h0 (hkn.trans hT) hcp dim D K₀ s₀ hK₀ hsize' φ g f j rev k hφ hj hg
      hf
  obtain ⟨h1, h2, h3, -, -⟩ := G l n r.g r.γ Ng r.x (r.guard ω)
    (fun s Z => mapVar (stateData' (r.H0 ω) r.E r.γ (Z, s)) (srcKap K₀ s₀ s) φ D j rev g f k)
    hγ hγ1 hN0 hlN hmesh' hxN hcap i Z hZ
  exact ⟨h1, h2, h3⟩

/-- The tested variables are Borel in the state, the regularizer, the map and the coefficients,
§16.3 [sub:sources-3]. -/
theorem mapVar_measurable {l : ℕ} [NeZero l] {α : Type*} [MeasurableSpace α] {d : α → RespData l}
    (hm : Measurable fun a => (d a).m) (hβ : Measurable fun a => (d a).β)
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν) {κ : α → ℝ}
    (hκ : Measurable κ) (φ : Site l → ℝ) {n : ℕ} {D : α → Matrix (Site l) (Fin n) ℂ}
    (hD : Measurable D) {g f : α → Fin n → ℂ} (hg : Measurable g) (hf : Measurable f) (j : ℕ)
    (rev : Bool) (k : Fin 6) :
    Measurable fun a => mapVar (d a) (κ a) φ (D a) j rev (g a) (f a) k := by
  have hh : Measurable fun a => (d a).h := hβ.div hm
  have hy : ∀ x, Measurable fun a => (d a).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hmass : ∀ x, Measurable fun a => (d a).mass x := fun x => hh.mul ((hy x).pow_const 2)
  have hGe : ∀ x z, Measurable fun a => (d a).G x z := fun x z => hG.eval_matrix
  have hder : ∀ x z, Measurable fun a => srcDer (d a) φ j rev x z := by
    intro x z
    simp only [scaps_srcDer]
    have hw : ∀ y, Measurable fun a => lipW (d a) φ y := fun y => hh.sqrt.mul measurable_const
    refine (Complex.measurable_ofReal.comp (((hw x).sub (hw z)).pow_const j)).mul ?_
    cases rev
    · simpa only [Bool.false_eq_true, ite_false] using hGe x z
    · simp only [ite_true]
      exact continuous_star.measurable.comp (hGe z x)
  -- the site vectors `Df`
  have hξ : ∀ u : α → Fin n → ℂ, Measurable u → ∀ x, Measurable fun a => (D a *ᵥ u a) x := by
    intro u hu x
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun i _ => hD.eval_matrix.mul ((measurable_pi_apply i).comp hu)
  have hmv : ∀ (M : α → Matrix (Site l) (Site l) ℂ), (∀ x z, Measurable fun a => M a x z) →
      ∀ (v : α → Site l → ℂ), (∀ x, Measurable fun a => v a x) →
      ∀ x, Measurable fun a => (M a *ᵥ v a) x := by
    intro M hM v hv x
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun z _ => (hM x z).mul (hv z)
  have hdot : ∀ u v : α → Site l → ℂ, (∀ x, Measurable fun a => u a x) →
      (∀ x, Measurable fun a => v a x) → Measurable fun a => star (u a) ⬝ᵥ v a := by
    intro u v hu hv
    simp only [dotProduct, Pi.star_apply]
    exact Finset.measurable_sum _ fun x _ => (continuous_star.measurable.comp (hu x)).mul (hv x)
  have hout : ∀ x, Measurable fun a => srcOut (d a) φ j rev (D a *ᵥ f a) x := by
    have e : ∀ a, srcOut (d a) φ j rev (D a *ᵥ f a) =
        Rmat (d a) *ᵥ (srcDer (d a) φ j rev *ᵥ (D a *ᵥ f a)) := fun a => by
      unfold srcOut
      rw [mulVec_mulVec _ (Rmat (d a))]
    intro x
    simp only [e, Rmat, mulVec_diagonal]
    exact (Complex.measurable_ofReal.comp (hβ.mul (hy x)).sqrt).mul
      (hmv _ hder _ (hξ f hf) x)
  have hform : ∀ u : α → Fin n → ℂ, Measurable u →
      Measurable fun a => mapForm (d a) (κ a) (D a) (u a) := by
    intro u hu
    unfold mapForm
    refine (Complex.measurable_im.comp (hdot _ _ (hξ u hu)
      (hmv _ hGe _ (hξ u hu)))).add (hκ.mul ?_)
    exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hu).norm.pow_const 2
  have hN : Measurable fun a => outN (d a) φ j rev (D a *ᵥ f a) := by
    unfold outN l2sq
    exact Finset.measurable_sum _ fun x _ => (hout x).norm.pow_const 2
  have hF : Measurable fun a => outF (d a) φ j rev (D a *ᵥ f a) := by
    unfold outF wNorm
    refine Measurable.pow_const (Measurable.pow_const (Finset.measurable_sum _ fun x _ => ?_) _) _
    exact ((hmass x).pow_const _).mul ((hout x).norm.pow_const _)
  have hA : Measurable fun a => srcPair (d a) φ j rev (D a *ᵥ g a) (D a *ᵥ f a) := by
    unfold srcPair
    exact hdot _ _ (hξ g hg) (hmv _ hder _ (hξ f hf))
  have hb : Measurable fun a => Real.sqrt (mapForm (d a) (κ a) (D a) (g a)) *
      Real.sqrt (mapForm (d a) (κ a) (D a) (f a)) := (hform g hg).sqrt.mul (hform f hf).sqrt
  have hre := Complex.measurable_re.comp hA
  have him := Complex.measurable_im.comp hA
  unfold mapVar
  fin_cases k
  · exact hN.div (hform f hf)
  · exact hF.div ((hform f hf).pow_const 2)
  · exact hre.div hb
  · exact hre.neg.div hb
  · exact him.div hb
  · exact him.neg.div hb

end AndersonEdge
