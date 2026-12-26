module

public import Anderson2D.Flow.LocalDrift
public import Anderson2D.Flow.BaseGenerator
public import Anderson2D.Flow.RunHyp
public import Anderson2D.Spatial.StoppedRunSteps
public import Anderson2D.Stage.ConjActiveDil

/-!
# The rates of `log y`, of the masses and of the entries

§15.3 [sub:continuation-3], first paragraph: the drift and the bracket rate of `log y_a`, of `c_a`
and of the entries `G_xz`, at one state inside the guard.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

/-- The responses at one state inside the guard (14.1) [eq:F20]: `∑_j |w(j)_a|² ≤ J/(u(1 − q)²)`
by (14.3) [eq:F22], and `‖v‖_∞`, `‖[v] + B‖ ≤ C_s J/√u`, the second bound of (14.5) [eq:F24]. -/
private theorem rates_response (q J A KV KI : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
      (p : (Site l → ℝ) × ℝ), RealSym H0 → 0 < γ → p ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ p) q J A KV KI 40 →
      (∀ a, ∑ j, ‖(stateData' H0 E γ p).u j a‖ ^ 2 ≤ J * γ / (1 - q) ^ 2) ∧
      (∀ a, ‖(stateData' H0 E γ p).v a‖ ≤ Cs * J * Real.sqrt γ) ∧
      OpNormLe (stateData' H0 E γ p).Vc (Cs * J * Real.sqrt γ) := by
  obtain ⟨Cs, hCs, hsup⟩ := resp_supNorm q KV KI hq
  refine ⟨Cs, hCs, fun l _ H0 E γ p hH hγ hp hg => ?_⟩
  obtain ⟨hβ, hm, H, E', hH', hν, hG⟩ := Anderson2D.Stage.conjActiveDil_rootState hH hγ hp
  have hmγ : (stateData' H0 E γ p).m = γ⁻¹ := one_div γ
  generalize stateData' H0 E γ p = d at *
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hJ0 : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J := fun a => by
    refine le_trans ?_ hg.2.1
    unfold RespData.J
    refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove a)
    exact Finset.sum_congr rfl fun b _ => by rw [Nat.mul_zero, pow_zero, mul_one]
  have hu : ∀ a, ∑ j, ‖d.u j a‖ ^ 2 ≤ J * γ / (1 - q) ^ 2 := fun a => by
    refine ((resp_white hH'.1 hH'.2 d hm hβ hν hG hq hg.1).2.2.1 a).trans ?_
    have e : J * γ / (1 - q) ^ 2 = J / (d.m * (1 - q) ^ 2) := by
      rw [hmγ]
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (hJ0 a) (by positivity)
  have h8 : RespGuard d q J A KV KI 8 :=
    ⟨hg.1, hg.2.1, hg.2.2.1, (i9_I_mono d hm hβ.le).trans hg.2.2.2.1, hg.2.2.2.2.1,
      hg.2.2.2.2.2⟩
  obtain ⟨-, t₁, t₂, ht₂, hsum, hv, hV⟩ :=
    hsup l H E' J A d hH'.1 hH'.2 hβ hm hJ hν hG h8
  have hsm : Cs * J / Real.sqrt d.m = Cs * J * Real.sqrt γ := by
    rw [hmγ, Real.sqrt_inv, div_inv_eq_mul]
  rw [hsm] at hsum
  have ht₁ : 0 ≤ t₁ := (norm_nonneg _).trans (hv 0)
  refine ⟨hu, fun a => (hv a).trans (by linarith), fun x => (hV x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₂ (by linarith) 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The entries of `C` behind the rates of `G_xz` (§15.3 [sub:continuation-3]): by (14.2)
[eq:F21] and (14.3) [eq:F22] the noise `−C[ξ]C` has squared size at most `Juc_xc_z/(1 − q)²`, and
`‖M‖ ≤ t` gives `|(CMC)_xz| ≤ t√(uc_x)√(uc_z)`. -/
private theorem rates_entryC {l : ℕ} [NeZero l] (d : RespData l) {H : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H) {E q J : ℝ} (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hq : 0 ≤ q ∧ q < 1) (hgap : AnalyticGap (analyticQ d.G d.β) q) (hJ : d.J 0 ≤ J)
    (x z : Site l) :
    ∑ j, ‖d.Nxi j x z‖ ^ 2 ≤ J * (d.m * d.mass x * d.mass z) / (1 - q) ^ 2 ∧
      ∀ (M : Matrix (Site l) (Site l) ℂ) (t : ℝ), 0 ≤ t → OpNormLe M t →
        ‖(d.C * M * d.C) x z‖ ≤
          t * Real.sqrt (d.m * d.mass x) * Real.sqrt (d.m * d.mass z) := by
  obtain ⟨hsym, -, -, -, -, hrow1, hmass', -⟩ := resp_markov hH.1 hH.2 d hm hβ hν hG hq hgap
  have hmass : ∀ a, 0 < d.mass a := fun a => (hmass' a).1
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hCs : ∀ a b, d.C b a = d.C a b := fun a b => congrFun (congrFun hsym a) b
  have hDs : ∀ a b, d.D b a = d.D a b := fun a b => by
    unfold RespData.D
    rw [hCs a b]
    ring
  have hCab : ∀ a b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * d.mass b * d.D a b := fun a b => by
    have ha := (hmass a).ne'
    have hb := (hmass b).ne'
    have hm0 := hm.ne'
    unfold RespData.D
    field_simp
  have hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := fun a => by
    have e : ∀ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * (d.mass b * d.D a b) := fun b => by
      rw [hCab]
      ring
    rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.mul_sum, hrow1 a, mul_one]
  have hJ0 : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J := fun a => by
    refine le_trans ?_ hJ
    unfold RespData.J
    refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove a)
    exact Finset.sum_congr rfl fun b _ => by rw [Nat.mul_zero, pow_zero, mul_one]
  constructor
  · have hNxi : ∀ j, d.Nxi j x z =
        -∑ a, (d.mass a : ℂ) * (d.C x a * d.C a z / (d.mass a : ℂ)) * d.ξ j a := fun j => by
      unfold RespData.Nxi
      rw [Matrix.neg_apply, Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have : (d.mass a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hmass a).ne'
      rw [mul_diagonal]
      field_simp
    simp only [hNxi, norm_neg]
    refine ((resp_white hH.1 hH.2 d hm hβ hν hG hq hgap).1
      fun a => d.C x a * d.C a z / (d.mass a : ℂ)).trans ?_
    have e : ∀ a, d.mass a * ‖d.C x a * d.C a z / (d.mass a : ℂ)‖ ^ 2 =
        d.m ^ 2 * d.mass x * d.mass z * (d.mass a * d.D x a * d.D z a) := fun a => by
      have := (hmass a).ne'
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hmass a).le, div_pow,
        mul_pow, hCab, hCab, hDs z a]
      field_simp
    have hAM : ∑ a, d.mass a * d.D x a * d.D z a ≤ J := by
      have : ∀ a, d.mass a * d.D x a * d.D z a ≤
          (d.mass a * d.D x a ^ 2 + d.mass a * d.D z a ^ 2) / 2 := fun a => by
        nlinarith [mul_nonneg (hmass a).le (sq_nonneg (d.D x a - d.D z a))]
      refine (Finset.sum_le_sum fun a _ => this a).trans ?_
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith [hJ0 x, hJ0 z]
    rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum]
    have hmx := hmass x
    have hmz := hmass z
    calc d.m ^ 2 * d.mass x * d.mass z * (∑ a, d.mass a * d.D x a * d.D z a) /
            (d.m * (1 - q) ^ 2)
        ≤ d.m ^ 2 * d.mass x * d.mass z * J / (d.m * (1 - q) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAM (by positivity))
            (by positivity)
      _ = J * (d.m * d.mass x * d.mass z) / (1 - q) ^ 2 := by
          have hm0 := hm.ne'
          field_simp
  · intro M t ht hM
    have e : (d.C * M * d.C) x z = ∑ a, d.C x a * (M *ᵥ fun b => d.C b z) a := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      rfl
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have h2 : ∑ a, ‖(M *ᵥ fun b => d.C b z) a‖ ^ 2 ≤ t ^ 2 * (d.m * d.mass z) := by
      refine (hM _).trans_eq ?_
      rw [← hrow z]
      exact congrArg _ (Finset.sum_congr rfl fun b _ => by rw [hCs z b])
    have h3 : Real.sqrt (t ^ 2 * (d.m * d.mass z)) = t * Real.sqrt (d.m * d.mass z) := by
      rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
    rw [hrow x]
    refine (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt h2).trans_eq h3)
      (Real.sqrt_nonneg _)).trans_eq ?_
    ring

/-- §15.3 [sub:continuation-3]: `log y_a` has bracket rate at most `C/u` and drift at most
`C/√u`. -/
theorem rates_logy (q J A KV KI : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
      (p : (Site l → ℝ) × ℝ), RealSym H0 → 0 < γ → γ ≤ 1 → p ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ p) q J A KV KI 40 → ∀ a,
      ∑ j, ‖noiseCoef γ (fun p' => ((Real.log (rootField' H0 E γ p' a).im : ℝ) : ℂ)) p j‖ ^ 2 ≤
          C * γ ∧
        ‖gen γ (fun p' => ((Real.log (rootField' H0 E γ p' a).im : ℝ) : ℂ)) p‖ ≤
          C * Real.sqrt γ := by
  obtain ⟨Cs, hCs, hresp⟩ := rates_response q J A KV KI hq hJ
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hJp : 0 < J := by linarith
  refine ⟨max (J / (1 - q) ^ 2) (Cs * J + J / (2 * (1 - q) ^ 2)),
    lt_max_of_lt_left (by positivity), ?_⟩
  intro l _ H0 E γ p hH hγ hγ1 hp hg a
  obtain ⟨hu, hv, -⟩ := hresp l H0 E γ p hH hγ hp hg
  have hn := fun j => (logY_response' hH hγ hp j a).1
  have hgn := (logY_response' hH hγ hp a a).2.1
  have hsq : ∑ i, ((stateData' H0 E γ p).u i a).im ^ 2 ≤ J * γ / (1 - q) ^ 2 :=
    (Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2).trans (hu a)
  refine ⟨?_, ?_⟩
  · simp only [hn, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc ∑ j, ((stateData' H0 E γ p).u j a).im ^ 2 ≤ J * γ / (1 - q) ^ 2 := hsq
      _ = J / (1 - q) ^ 2 * γ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hγ.le
  · rw [hgn, Complex.norm_real, Real.norm_eq_abs]
    have hγs : γ ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le (by nlinarith)
    have h1 : |((stateData' H0 E γ p).v a).im| ≤ Cs * J * Real.sqrt γ :=
      (Complex.abs_im_le_norm _).trans (hv a)
    have h2 : |(∑ i, ((stateData' H0 E γ p).u i a).im ^ 2) / 2| ≤
        J / (2 * (1 - q) ^ 2) * Real.sqrt γ := by
      rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) two_pos.le)]
      calc (∑ i, ((stateData' H0 E γ p).u i a).im ^ 2) / 2 ≤ J * γ / (1 - q) ^ 2 / 2 :=
            div_le_div_of_nonneg_right hsq two_pos.le
        _ = J / (2 * (1 - q) ^ 2) * γ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hγs (by positivity)
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

/-- §15.3 [sub:continuation-3]: the entry `G_xz` has squared noise at most `Cy_xy_z/u` and drift at
most `C√(y_xy_z/u)`. -/
theorem rates_entry (q J A KV KI : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
      (p : (Site l → ℝ) × ℝ), RealSym H0 → 0 < γ → γ ≤ 1 → p ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ p) q J A KV KI 40 → ∀ x z,
      ∑ j, ‖noiseCoef γ (fun p' => stateG' H0 E γ p' x z) p j‖ ^ 2 ≤
          C * γ * ((stateData' H0 E γ p).y x * (stateData' H0 E γ p).y z) ∧
        ‖gen γ (fun p' => stateG' H0 E γ p' x z) p‖ ≤
          C * Real.sqrt (γ * ((stateData' H0 E γ p).y x * (stateData' H0 E γ p).y z)) := by
  obtain ⟨Cs, hCs, hresp⟩ := rates_response q J A KV KI hq hJ
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hJp : 0 < J := by linarith
  refine ⟨max (J / (1 - q) ^ 2) (Cs * J), lt_max_of_lt_left (by positivity), ?_⟩
  intro l _ H0 E γ p hH hγ _ hp hg x z
  obtain ⟨-, -, hV⟩ := hresp l H0 E γ p hH hγ hp hg
  obtain ⟨hn, hgn⟩ := Anderson2D.Stage.conjActiveDil_G_response hH hγ hp
    (fun a b => Anderson2D.Spatial.stoppedRunSteps_G_smooth hH hγ hp a b) x z
  obtain ⟨hβ, hm, H, E', hH', hν, hG⟩ := Anderson2D.Stage.conjActiveDil_rootState hH hγ hp
  have hmγ : (stateData' H0 E γ p).m = γ⁻¹ := one_div γ
  generalize stateData' H0 E γ p = d at *
  obtain ⟨hN, hD⟩ := rates_entryC d hH' hm hβ hν hG hq hg.1 hg.2.1 x z
  have hy : ∀ w, 0 < d.y w := fun w => hν.2.2 w
  have hβy : ∀ w, 0 < d.β * d.y w := fun w => mul_pos hβ (hy w)
  have hR : ∀ w, ‖(((Real.sqrt (d.β * d.y w))⁻¹ : ℝ) : ℂ)‖ = (Real.sqrt (d.β * d.y w))⁻¹ :=
    fun w => by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  refine ⟨?_, ?_⟩
  · have e : ∑ j, ‖noiseCoef γ (fun p' => stateG' H0 E γ p' x z) p j‖ ^ 2 =
        (d.β * d.y x)⁻¹ * (d.β * d.y z)⁻¹ * ∑ j, ‖d.Nxi j x z‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hn j, norm_mul, norm_mul, hR, hR, mul_pow, mul_pow, inv_pow, inv_pow,
        Real.sq_sqrt (hβy x).le, Real.sq_sqrt (hβy z).le]
      ring
    have hx := hβy x
    have hz := hβy z
    have hyx := hy x
    have hyz := hy z
    rw [e]
    calc (d.β * d.y x)⁻¹ * (d.β * d.y z)⁻¹ * ∑ j, ‖d.Nxi j x z‖ ^ 2
        ≤ (d.β * d.y x)⁻¹ * (d.β * d.y z)⁻¹ *
            (J * (d.m * d.mass x * d.mass z) / (1 - q) ^ 2) :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = J / (1 - q) ^ 2 * γ * (d.y x * d.y z) := by
          have := hβ.ne'
          have := hyx.ne'
          have := hyz.ne'
          have := hγ.ne'
          unfold RespData.mass RespData.h
          rw [hmγ]
          field_simp
      _ ≤ _ := by
          gcongr
          exact le_max_left _ _
  · have ht : 0 ≤ Cs * J * Real.sqrt γ := by positivity
    have hsq : ∀ w, Real.sqrt (d.m * d.mass w) =
        Real.sqrt (d.β * d.y w) * Real.sqrt (d.y w) := fun w => by
      rw [← Real.sqrt_mul (hβy w).le]
      congr 1
      have := hm.ne'
      unfold RespData.mass RespData.h
      field_simp
    have h := hD d.Vc _ ht hV
    rw [hsq, hsq] at h
    have hx := (Real.sqrt_pos.2 (hβy x)).ne'
    have hz := (Real.sqrt_pos.2 (hβy z)).ne'
    have hx0 := inv_nonneg.2 (Real.sqrt_nonneg (d.β * d.y x))
    have hz0 := inv_nonneg.2 (Real.sqrt_nonneg (d.β * d.y z))
    rw [hgn, norm_mul, norm_mul, hR, hR]
    calc (Real.sqrt (d.β * d.y x))⁻¹ * ‖(d.C * d.Vc * d.C) x z‖ *
          (Real.sqrt (d.β * d.y z))⁻¹
        ≤ (Real.sqrt (d.β * d.y x))⁻¹ *
            (Cs * J * Real.sqrt γ * (Real.sqrt (d.β * d.y x) * Real.sqrt (d.y x)) *
              (Real.sqrt (d.β * d.y z) * Real.sqrt (d.y z))) *
            (Real.sqrt (d.β * d.y z))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hx0) hz0
      _ = Cs * J * (Real.sqrt γ * (Real.sqrt (d.y x) * Real.sqrt (d.y z))) := by
          field_simp
      _ = Cs * J * Real.sqrt (γ * (d.y x * d.y z)) := by
          rw [Real.sqrt_mul hγ.le, Real.sqrt_mul (hy x).le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

end AndersonEdge
