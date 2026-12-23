module

public import Anderson2D.Flow.RootJoint
public import Anderson2D.Flow.SourceObjects
public import Anderson2D.SiteTest.Scalar
public import Anderson2D.Grid.Param

/-!
# Derivative caps of the gate I functionals

Joint caps of the state functionals, the row moments, the normalized source variables and the
probe ratios at capped gapped points of `H₀ + diag Z`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

/-! ### Bounds on iterated derivatives within an open set -/

section Calc

open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On `U`, `g` is `C³` and its iterated derivatives of orders `≤ 3` are at most `K^m`. -/
def derivCaps_bnd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set X) (K : ℝ)
    (g : X → F) (m : ℕ) : Prop :=
  ContDiffOn ℝ 3 g U ∧ ∀ p ∈ U, ∀ i : ℕ, i ≤ 3 → ‖iteratedFDerivWithin ℝ i g U p‖ ≤ K ^ m

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {U : Set X} {K : ℝ}

private theorem dc_mono {g : X → F} {m m' : ℕ} (hK : 1 ≤ K) (h : derivCaps_bnd U K g m)
    (hm : m ≤ m') : derivCaps_bnd U K g m' :=
  ⟨h.1, fun p hp i hi => (h.2 p hp i hi).trans (pow_le_pow_right₀ hK hm)⟩

private theorem dc_congr {f g : X → F} {m : ℕ} (h : derivCaps_bnd U K f m)
    (he : ∀ p ∈ U, g p = f p) : derivCaps_bnd U K g m := by
  refine ⟨h.1.congr he, fun p hp i hi => ?_⟩
  rw [iteratedFDerivWithin_congr (fun y hy => he y hy) hp]
  exact h.2 p hp i hi

private theorem dc_const (c : F) {m : ℕ} (hc : ‖c‖ ≤ K ^ m) (hKm : 0 ≤ K ^ m) :
    derivCaps_bnd U K (fun _ : X => c) m := by
  refine ⟨contDiffOn_const, fun p _ i _ => ?_⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [norm_iteratedFDerivWithin_zero]
    exact hc
  · rw [iteratedFDerivWithin_const_of_ne h.ne' c U]
    simpa using hKm

private theorem dc_clm (hU : IsOpen U) (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) {a : X → F} {m : ℕ}
    (ha : derivCaps_bnd U K a m) : derivCaps_bnd U K (fun p => L (a p)) m := by
  refine ⟨L.contDiff.comp_contDiffOn ha.1, fun p hp i hi => ?_⟩
  have h := L.norm_iteratedFDerivWithin_comp_left (ha.1 p hp) hU.uniqueDiffOn hp
    (n := i) (by exact_mod_cast hi)
  refine h.trans ?_
  calc ‖L‖ * ‖iteratedFDerivWithin ℝ i a U p‖ ≤ 1 * K ^ m :=
        mul_le_mul hL (ha.2 p hp i hi) (norm_nonneg _) zero_le_one
    _ = K ^ m := one_mul _

private theorem dc_add (hU : IsOpen U) (hK : 2 ≤ K) {a b : X → F} {m : ℕ}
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

private theorem dc_sum (hU : IsOpen U) (hK : 0 ≤ K) {ι : Type*} (s : Finset ι)
    {f : ι → X → F} {m : ℕ} (hs : (s.card : ℝ) ≤ K) (h : ∀ j ∈ s, derivCaps_bnd U K (f j) m) :
    derivCaps_bnd U K (fun p => ∑ j ∈ s, f j p) (m + 1) := by
  have e : (fun p => ∑ j ∈ s, f j p) = ∑ j ∈ s, f j := by
    funext p
    simp [Finset.sum_apply]
  refine ⟨ContDiffOn.sum fun j hj => (h j hj).1, fun p hp i hi => ?_⟩
  rw [e, iteratedFDerivWithin_sum_apply hU.uniqueDiffOn hp
    fun j hj => ((h j hj).1 p hp).of_le (by exact_mod_cast hi)]
  refine (norm_sum_le _ _).trans ?_
  have hKm : 0 ≤ K ^ m := pow_nonneg hK m
  calc ∑ j ∈ s, ‖iteratedFDerivWithin ℝ i (f j) U p‖ ≤ ∑ j ∈ s, K ^ m :=
        Finset.sum_le_sum fun j hj => (h j hj).2 p hp i hi
    _ = s.card * K ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K * K ^ m := mul_le_mul_of_nonneg_right hs hKm
    _ = K ^ (m + 1) := by ring

private theorem dc_mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (hU : IsOpen U)
    (hK : 8 ≤ K) {a b : X → 𝔸} {m₁ m₂ : ℕ} (ha : derivCaps_bnd U K a m₁)
    (hb : derivCaps_bnd U K b m₂) : derivCaps_bnd U K (fun p => a p * b p) (m₁ + m₂ + 1) := by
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

private theorem dc_pow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸]
    (hU : IsOpen U) (hK : 8 ≤ K) {a : X → 𝔸} {m : ℕ} (ha : derivCaps_bnd U K a m) :
    ∀ n : ℕ, derivCaps_bnd U K (fun p => a p ^ n) (n * (m + 1))
  | 0 => by
      have h := dc_const (U := U) (K := K) (1 : 𝔸) (m := 0) (by simp) (by simp)
      simpa using h
  | n + 1 => by
      have h := dc_mul hU hK (dc_pow hU hK ha n) ha
      have e : n * (m + 1) + m + 1 = (n + 1) * (m + 1) := by ring
      rw [e] at h
      simpa [pow_succ] using h

/-- Composition with a scalar function: Faà di Bruno with `n! ≤ 6 ≤ K`. -/
private theorem dc_comp (hU : IsOpen U) (hK : 8 ≤ K) {f : X → ℝ} {m : ℕ}
    (hf : ContDiffOn ℝ 3 f U)
    (hfd : ∀ p ∈ U, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDerivWithin ℝ i f U p‖ ≤ K ^ m)
    {g : ℝ → ℝ} {t : Set ℝ} (ht : IsOpen t) (hg : ContDiffOn ℝ 3 g t) (hft : ∀ p ∈ U, f p ∈ t)
    {m' : ℕ} (hgb : ∀ p ∈ U, ∀ i : ℕ, i ≤ 3 → |deriv^[i] g (f p)| ≤ K ^ m') :
    derivCaps_bnd U K (fun p => g (f p)) (m' + 3 * m + 1) := by
  have hK1 : 1 ≤ K := by linarith
  have hKm : 1 ≤ K ^ m := one_le_pow₀ hK1
  refine ⟨hg.comp hf (fun p hp => hft p hp), fun p hp i hi => ?_⟩
  have h := norm_iteratedFDerivWithin_comp_le hg hf (by exact_mod_cast hi) ht.uniqueDiffOn
    hU.uniqueDiffOn (fun p hp => hft p hp) hp (C := K ^ m') (D := K ^ m) (fun j hj => by
      rw [iteratedFDerivWithin_of_isOpen j ht (hft p hp),
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.norm_eq_abs]
      exact hgb p hp j (hj.trans hi))
    (fun j hj1 hj => (hfd p hp j hj1 (hj.trans hi)).trans (le_self_pow₀ hKm (by omega)))
  have hfac : (i.factorial : ℝ) ≤ K := by
    have : i.factorial ≤ 6 := by
      interval_cases i <;> decide
    have h6 : (i.factorial : ℝ) ≤ 6 := by exact_mod_cast this
    linarith
  calc ‖iteratedFDerivWithin ℝ i (fun p => g (f p)) U p‖ ≤
        (i.factorial : ℝ) * K ^ m' * (K ^ m) ^ i := h
    _ ≤ K * K ^ m' * (K ^ m) ^ 3 := by gcongr
    _ = K ^ (m' + 3 * m + 1) := by ring

/-- `|desc_k(r)| ≤ (|r| + k)^k`. -/
private theorem dc_desc (r : ℝ) : ∀ k : ℕ, |(descPochhammer ℝ k).eval r| ≤ (|r| + k) ^ k
  | 0 => by simp
  | k + 1 => by
      rw [descPochhammer_succ_eval, abs_mul, pow_succ]
      have h1 := dc_desc r k
      have h2 : |r - k| ≤ |r| + ((k + 1 : ℕ) : ℝ) := by
        have := abs_sub r (k : ℝ)
        rw [Nat.abs_cast] at this
        push_cast
        linarith
      have h3 : (|r| + k) ^ k ≤ (|r| + ((k + 1 : ℕ) : ℝ)) ^ k := by
        gcongr
        linarith
      exact mul_le_mul (h1.trans h3) h2 (abs_nonneg _) (by positivity)

/-- Bound of the iterated derivatives of `y ↦ y^r` at `y ≥ μ`, `−2 ≤ r ≤ 0`, `μ ≤ 1`. -/
private theorem dc_rpow_bd {r μ y : ℝ} (hr0 : r ≤ 0) (hr2 : -2 ≤ r) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hy : μ ≤ y) {i : ℕ} (hi : i ≤ 3) :
    |deriv^[i] (fun x : ℝ => x ^ r) y| ≤ 125 * (1 / μ) ^ 5 := by
  rw [Real.iter_deriv_rpow_const, abs_mul]
  have hy0 : 0 < y := lt_of_lt_of_le hμ0 hy
  have h1 : |(descPochhammer ℝ i).eval r| ≤ 125 := by
    refine (dc_desc r i).trans ?_
    have hr : |r| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast hi
    calc (|r| + i) ^ i ≤ 5 ^ i := by gcongr; linarith
      _ ≤ 5 ^ 3 := pow_le_pow_right₀ (by norm_num) hi
      _ = 125 := by norm_num
  have h2 : |y ^ (r - i)| ≤ (1 / μ) ^ 5 := by
    rw [abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
    have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    calc y ^ (r - i) ≤ μ ^ (r - i) := Real.rpow_le_rpow_of_nonpos hμ0 hy (by linarith)
      _ ≤ μ ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1 (by linarith)
      _ = (1 / μ) ^ 5 := by
          rw [Real.rpow_neg hμ0.le, one_div, inv_pow]
          norm_num
  exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)

private theorem dc_rpow (hU : IsOpen U) (hK : 8 ≤ K) {f : X → ℝ} {m : ℕ}
    (hf : derivCaps_bnd U K f m) {r : ℝ} (hr0 : r ≤ 0) (hr2 : -2 ≤ r) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) {e : ℕ} (hμK : 1 / μ ≤ K ^ e) (hfμ : ∀ p ∈ U, μ ≤ f p) :
    derivCaps_bnd U K (fun p => f p ^ r) (5 * e + 3 + 3 * m + 1) := by
  refine dc_comp hU hK hf.1 (fun p hp i _ hi => hf.2 p hp i hi) (t := Set.Ioi 0) isOpen_Ioi
    (fun y hy => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt)
    (fun p hp => lt_of_lt_of_le hμ0 (hfμ p hp)) fun p hp i hi => ?_
  refine (dc_rpow_bd hr0 hr2 hμ0 hμ1 (hfμ p hp) hi).trans ?_
  have hK1 : 1 ≤ K := by linarith
  have h1 : (1 / μ) ^ 5 ≤ (K ^ e) ^ 5 := by gcongr
  have h2 : (125 : ℝ) ≤ K ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hK 3
    norm_num at this
    linarith
  calc 125 * (1 / μ) ^ 5 ≤ K ^ 3 * (K ^ e) ^ 5 := by gcongr
    _ = K ^ (5 * e + 3) := by ring

private theorem dc_log (hU : IsOpen U) (hK : 8 ≤ K) {f : X → ℝ} {m : ℕ}
    (hf : derivCaps_bnd U K f m) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {e : ℕ}
    (hμK : 1 / μ ≤ K ^ e) (hfμ : ∀ p ∈ U, μ ≤ f p) :
    derivCaps_bnd U K (fun p => Real.log (f p)) (5 * e + 3 + m + 3 * m + 1) := by
  have hK1 : 1 ≤ K := by linarith
  refine dc_comp hU hK hf.1 (fun p hp i _ hi => hf.2 p hp i hi) (t := Set.Ioi 0) isOpen_Ioi
    (Real.contDiffOn_log.mono fun y hy => ne_of_gt hy)
    (fun p hp => lt_of_lt_of_le hμ0 (hfμ p hp)) fun p hp i hi => ?_
  have hy := hfμ p hp
  have hy0 : 0 < f p := lt_of_lt_of_le hμ0 hy
  have hKe : 1 ≤ K ^ e := one_le_pow₀ hK1
  have hKm : 1 ≤ K ^ m := one_le_pow₀ hK1
  have hbig : K ^ (5 * e + 3) ≤ K ^ (5 * e + 3 + m) := pow_le_pow_right₀ hK1 (by omega)
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    simp only [Function.iterate_zero, id]
    have hv : f p ≤ K ^ m := by
      have := hf.2 p hp 0 (by norm_num)
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    have hl1 : Real.log (f p) ≤ f p := (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
    have hl2 : -Real.log (f p) ≤ 1 / μ := by
      rw [← Real.log_inv]
      refine (Real.log_le_sub_one_of_pos (inv_pos.2 hy0)).trans ?_
      have : (f p)⁻¹ ≤ 1 / μ := by rw [one_div]; exact inv_anti₀ hμ0 hy
      linarith
    have h1 : |Real.log (f p)| ≤ K ^ m + K ^ e := by
      rw [abs_le]
      constructor <;> linarith
    calc |Real.log (f p)| ≤ K ^ m + K ^ e := h1
      _ ≤ K ^ (m + e) + K ^ (m + e) :=
          add_le_add (pow_le_pow_right₀ hK1 (by omega)) (pow_le_pow_right₀ hK1 (by omega))
      _ ≤ K * K ^ (m + e) := by nlinarith [one_le_pow₀ (n := m + e) hK1]
      _ = K ^ (m + e + 1) := by ring
      _ ≤ K ^ (5 * e + 3 + m) := pow_le_pow_right₀ hK1 (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have e1 : deriv^[k + 1] Real.log (f p) = deriv^[k] (fun x : ℝ => x ^ (-1 : ℝ)) (f p) := by
      have einv : (Inv.inv : ℝ → ℝ) = fun x : ℝ => x ^ (-1 : ℝ) := by
        funext x
        rw [Real.rpow_neg_one]
      rw [Function.iterate_succ_apply, Real.deriv_log', einv]
    rw [e1]
    refine (dc_rpow_bd (by norm_num) (by norm_num) hμ0 hμ1 hy (by omega)).trans ?_
    refine le_trans ?_ hbig
    have h1 : (1 / μ) ^ 5 ≤ (K ^ e) ^ 5 := by gcongr
    have h2 : (125 : ℝ) ≤ K ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hK 3
      norm_num at this
      linarith
    calc 125 * (1 / μ) ^ 5 ≤ K ^ 3 * (K ^ e) ^ 5 := by gcongr
      _ = K ^ (5 * e + 3) := by ring

/-- From pointwise `C³` and derivative bounds on the open set `U`. -/
private theorem dc_ofPt (hU : IsOpen U) {g : X → F} {m : ℕ}
    (hd : ∀ p ∈ U, ContDiffAt ℝ 3 g p ∧ ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i g p‖ ≤ K ^ m)
    (h0 : ∀ p ∈ U, ‖g p‖ ≤ K ^ m) : derivCaps_bnd U K g m := by
  refine ⟨fun p hp => (hd p hp).1.contDiffWithinAt, fun p hp i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [norm_iteratedFDerivWithin_zero]
    exact h0 p hp
  · rw [iteratedFDerivWithin_of_isOpen i hU hp]
    exact (hd p hp).2 i (Finset.mem_Icc.mpr ⟨h, hi⟩)

end Calc

section Time

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set (Y × ℝ)} {K : ℝ}

private theorem dc_snd (hU : IsOpen U) {p : Y × ℝ} (hp : p ∈ U) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDerivWithin ℝ i (fun p : Y × ℝ => p.2) U p‖ ≤ 1 := by
  rw [iteratedFDerivWithin_of_isOpen i hU hp]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have e : fderiv ℝ (fun p : Y × ℝ => p.2) = fun _ => ContinuousLinearMap.snd ℝ Y ℝ := by
    funext x
    exact fderiv_snd
  rw [e]
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    rw [norm_iteratedFDeriv_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa using norm_snd_le x
  · rw [iteratedFDeriv_const_of_ne h.ne']
    simp

/-- `e^{1/8} ≤ 2`. -/
private theorem dc_exp8 : Real.exp (1 / 8) ≤ 2 := by
  by_contra h'
  have h := not_le.mp h'
  have h1 : (2 : ℝ) ^ 8 < Real.exp (1 / 8) ^ 8 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [← Real.exp_natCast_mul] at h1
  have := Real.exp_one_lt_d9
  norm_num at h1
  linarith

private theorem dc_iter_exp (k s : ℝ) :
    ∀ i : ℕ, deriv^[i] (fun t => Real.exp (k * (t - s))) =
      fun t => k ^ i * Real.exp (k * (t - s))
  | 0 => by simp
  | i + 1 => by
      rw [Function.iterate_succ_apply', dc_iter_exp k s i]
      funext t
      have h1 : HasDerivAt (fun t => k * (t - s)) k t := by
        simpa using ((hasDerivAt_id t).sub_const s).const_mul k
      have h2 := (h1.exp).const_mul (k ^ i)
      rw [h2.deriv]
      ring

/-- `p ↦ exp(k(p₂ − s))` with `|k| ≤ 1` and `|p₂ − s| ≤ 1/8` on `U`. -/
private theorem dc_expS (hU : IsOpen U) (hK : 8 ≤ K) {k s : ℝ} (hk : |k| ≤ 1)
    (hs : ∀ p ∈ U, |p.2 - s| ≤ 1 / 8) :
    derivCaps_bnd U K (fun p => Real.exp (k * (p.2 - s))) 2 := by
  have hK1 : 1 ≤ K := by linarith
  have h := dc_comp (m := 0) (m' := 1) hU hK (f := fun p : Y × ℝ => p.2) contDiff_snd.contDiffOn
    (fun p hp i hi _ => by simpa using dc_snd hU hp hi) (g := fun t => Real.exp (k * (t - s)))
    (t := Set.univ) isOpen_univ (by fun_prop) (fun _ _ => Set.mem_univ _) (fun p hp i _ => by
      rw [dc_iter_exp k s i, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), pow_one]
      have h1 : |k| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg _) hk
      have h2 : Real.exp (k * (p.2 - s)) ≤ 2 := by
        have h3 : k * (p.2 - s) ≤ 1 / 8 := by
          have := abs_mul k (p.2 - s)
          have h4 : |k| * |p.2 - s| ≤ 1 * (1 / 8) :=
            mul_le_mul hk (hs p hp) (abs_nonneg _) zero_le_one
          have := le_abs_self (k * (p.2 - s))
          linarith
        calc Real.exp (k * (p.2 - s)) ≤ Real.exp (1 / 8) := Real.exp_le_exp.2 h3
          _ ≤ 2 := dc_exp8
      calc |k| ^ i * Real.exp (k * (p.2 - s)) ≤ 1 * 2 :=
            mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
        _ ≤ K := by linarith)
  simpa using h

end Time

/-! ### The state on a small ball around a capped gapped point -/

section Setup

variable {l : ℕ} [NeZero l]

/-- At a capped gapped point the root field is a gapped positive root with field cap `V`. -/
private theorem dc_capped_root {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ q V : ℝ}
    (hγ : 0 < γ) (hq0 : 0 ≤ q) (hq : q < 1) {Z : Site l → ℝ} {s : ℝ}
    (h : CappedPt H0 E γ q V Z s) :
    IsGappedRoot (respHam' H0 Z) E (remVar γ s) q (rootField' H0 E γ (Z, s)) ∧
      ∀ a, ‖rootField' H0 E γ (Z, s) a‖ + 1 / (rootField' H0 E γ (Z, s) a).im ≤ V := by
  obtain ⟨hmem, hgap, hcap⟩ := h
  obtain ⟨ν', q', hroot⟩ := hmem
  have hfe := (rootField_eq' (p := (Z, s)) hH hroot hγ).2
  refine ⟨⟨?_, hq0, hq, hgap⟩, hcap⟩
  rw [hfe]
  exact hroot.1

/-- A positive imaginary part of the root field puts the state in the root domain, where the
root field is a positive root. -/
private theorem dc_dom {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} {x : Site l} (hy : 0 < (rootField' H0 E γ p x).im) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) := by
  by_cases hm : p ∈ rootDomain' H0 E γ
  · obtain ⟨ν', q', hr⟩ := hm
    rw [(rootField_eq' hH hr hγ).2]
    exact hr.1
  · exfalso
    have h0 : rootField' H0 E γ p = 0 := by
      unfold rootField'
      simp [hm]
    rw [h0] at hy
    simp at hy

/-- `‖M‖_{2→2} ≤ t` bounds every entry by `t`. -/
private theorem dc_entry_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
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

omit [NeZero l] in
/-- The pencil as `H₀` plus a diagonal. -/
private theorem dc_pencil_eq (H0 : Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ) (E β : ℝ)
    (ν : Site l → ℂ) :
    fieldPencil (respHam' H0 Z) E β ν =
      H0 + diagonal (fun x => ((Z x : ℝ) : ℂ) - E - β * ν x) := by
  ext i j
  simp only [fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    diagonal_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem dc_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

private theorem dc_ball {Z : Site l → ℝ} {s R : ℝ} {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ Metric.ball (Z, s) R) : ‖p.1 - Z‖ < R ∧ |p.2 - s| < R := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq] at hp
  exact hp

/-- `e^{−t} ≥ 1/(6V)` for `t ≤ 1 + log V + 1/8`. -/
private theorem dc_exp_lower {V t : ℝ} (hV : 0 < V) (ht : t ≤ 1 + Real.log V + 1 / 8) :
    1 / (6 * V) ≤ Real.exp (-t) := by
  have h1 : Real.exp (-(1 + Real.log V + 1 / 8)) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
  have e : Real.exp (-(1 + Real.log V + 1 / 8)) = 1 / (Real.exp 1 * Real.exp (1 / 8) * V) := by
    rw [show -(1 + Real.log V + 1 / 8) = -(1 + 1 / 8 + Real.log V) by ring, Real.exp_neg,
      Real.exp_add, Real.exp_add, Real.exp_log hV, one_div, one_div]
  rw [e] at h1
  refine le_trans ?_ h1
  have h2 := Real.exp_one_lt_d9
  have h3 := dc_exp8
  have h4 : Real.exp 1 * Real.exp (1 / 8) ≤ 6 := by
    have := Real.exp_pos 1
    nlinarith
  have h5 : 0 < Real.exp 1 * Real.exp (1 / 8) * V := by positivity
  rw [div_le_div_iff₀ (by positivity) h5]
  nlinarith

/-- The entry `(H₀G)_aa` is at most `3V^{|a_H|}V²` when `‖H₀‖ ≤ V^{a_H}` and `|G_xy| ≤ 3V`. -/
private theorem dc_HG_le {H0 G : Matrix (Site l) (Site l) ℂ} {aH V : ℝ} (hV : 1 ≤ V)
    (hl : (l : ℝ) ^ 2 ≤ V) (hH : OpNormLe H0 (V ^ aH)) (hG : ∀ x y, ‖G x y‖ ≤ 3 * V)
    (a : Site l) : ‖(H0 * G) a a‖ ≤ 3 * V ^ |aH| * V ^ 2 := by
  have hV0 : 0 < V := by linarith
  set g : Site l → ℂ := fun x => G x a with hg
  have e : (H0 * G) a a = (H0 *ᵥ g) a := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hg]
  have hΛ : V ^ aH ≤ V ^ |aH| := Real.rpow_le_rpow_of_exponent_le hV (le_abs_self aH)
  have hΛ0 : 0 ≤ V ^ aH := Real.rpow_nonneg hV0.le _
  have hΛ1 : 1 ≤ V ^ |aH| := Real.one_le_rpow hV (abs_nonneg _)
  have h1 : ‖(H0 *ᵥ g) a‖ ^ 2 ≤ ∑ b, ‖(H0 *ᵥ g) b‖ ^ 2 :=
    Finset.single_le_sum (f := fun b => ‖(H0 *ᵥ g) b‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)
  have h2 : ∑ x, ‖g x‖ ^ 2 ≤ V * (3 * V) ^ 2 := by
    calc ∑ x, ‖g x‖ ^ 2 ≤ ∑ _x : Site l, (3 * V) ^ 2 :=
          Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hG x a) 2
      _ = (Fintype.card (Site l) : ℝ) * (3 * V) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ V * (3 * V) ^ 2 := by rw [dc_card]; gcongr
  have h3 : ‖(H0 *ᵥ g) a‖ ^ 2 ≤ (3 * V ^ |aH| * V ^ 2) ^ 2 := by
    calc ‖(H0 *ᵥ g) a‖ ^ 2 ≤ (V ^ aH) ^ 2 * ∑ x, ‖g x‖ ^ 2 := h1.trans (hH g)
      _ ≤ (V ^ |aH|) ^ 2 * (V * (3 * V) ^ 2) := by gcongr
      _ ≤ (3 * V ^ |aH| * V ^ 2) ^ 2 := by
          have : V ^ 3 ≤ V ^ 4 := pow_le_pow_right₀ hV (by norm_num)
          have h4 : 0 ≤ (V ^ |aH|) ^ 2 := sq_nonneg _
          nlinarith
  rw [e]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3


/-- At a positive root with `|G_xy| ≤ 3V`, `1/V ≤ Im ν ≤ |ν| ≤ V`, `β ≤ 1`, `‖H₀‖ ≤ V^{a_H}`, the
diagonal entry `a` of the pencil gives `|Z_a| ≤ 10 V^{|a_H|} V³`. -/
private theorem dc_Z_le {H0 : Matrix (Site l) (Site l) ℂ} {Z : Site l → ℝ} {E β V aH : ℝ}
    {ν : Site l → ℂ} (hV : 1 ≤ V) (hl : (l : ℝ) ^ 2 ≤ V) (hH : OpNormLe H0 (V ^ aH))
    (hE : |E| ≤ 4) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hroot : IsPositiveRoot (respHam' H0 Z) E β ν)
    (hG : ∀ x y, ‖(fieldPencil (respHam' H0 Z) E β ν)⁻¹ x y‖ ≤ 3 * V)
    (hν : ∀ x, 1 / V ≤ (ν x).im ∧ ‖ν x‖ ≤ V) (a : Site l) : |Z a| ≤ 10 * V ^ |aH| * V ^ 3 := by
  have hV0 : 0 < V := by linarith
  set G₀ := (fieldPencil (respHam' H0 Z) E β ν)⁻¹ with hG₀
  have hPG : fieldPencil (respHam' H0 Z) E β ν * G₀ = 1 := Matrix.mul_nonsing_inv _ hroot.1
  rw [dc_pencil_eq, add_mul] at hPG
  have hent := congrFun (congrFun hPG a) a
  rw [Matrix.add_apply, diagonal_mul, Matrix.one_apply_eq] at hent
  have hdiag : G₀ a a = ν a := (hroot.2.1 a).symm
  rw [hdiag] at hent
  have hZν : ((Z a : ℝ) : ℂ) * ν a = 1 - (H0 * G₀) a a + (E + β * ν a) * ν a := by
    linear_combination hent
  have hHG := dc_HG_le hV hl hH hG a
  have hνa := hν a
  have hνn : 1 / V ≤ ‖ν a‖ := hνa.1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hΛ1 : 1 ≤ V ^ |aH| := Real.one_le_rpow hV (abs_nonneg _)
  have h1E : ‖((E : ℝ) : ℂ) + β * ν a‖ ≤ 4 + V := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ0]
    have : β * ‖ν a‖ ≤ 1 * V := mul_le_mul hβ1 hνa.2 (norm_nonneg _) zero_le_one
    linarith
  have hrhs : ‖1 - (H0 * G₀) a a + (E + β * ν a) * ν a‖ ≤
      1 + 3 * V ^ |aH| * V ^ 2 + (4 + V) * V := by
    have h2 : ‖1 - (H0 * G₀) a a‖ ≤ 1 + 3 * V ^ |aH| * V ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith
    have h3 : ‖(((E : ℝ) : ℂ) + β * ν a) * ν a‖ ≤ (4 + V) * V := by
      rw [norm_mul]
      exact mul_le_mul h1E hνa.2 (norm_nonneg _) (by linarith)
    exact (norm_add_le _ _).trans (add_le_add h2 h3)
  have hn : |Z a| * ‖ν a‖ = ‖1 - (H0 * G₀) a a + (E + β * ν a) * ν a‖ := by
    rw [← hZν, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |Z a| * (1 / V) ≤ 1 + 3 * V ^ |aH| * V ^ 2 + (4 + V) * V :=
    (mul_le_mul_of_nonneg_left hνn (abs_nonneg _)).trans (hn.le.trans hrhs)
  rw [mul_one_div, div_le_iff₀ hV0] at h1
  have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV
  set Λ := V ^ |aH|
  have h3 : 1 ≤ Λ * V ^ 2 := one_le_mul_of_one_le_of_one_le hΛ1 hV2
  have h4 : V ≤ Λ * V ^ 2 := by nlinarith
  have h5 : V ^ 2 ≤ Λ * V ^ 2 := by nlinarith
  have h2 : (1 + 3 * Λ * V ^ 2 + (4 + V) * V) * V ≤ 10 * Λ * V ^ 3 := by
    have e : 10 * Λ * V ^ 3 = 10 * (Λ * V ^ 2) * V := by ring
    rw [e]
    have : 1 + 3 * Λ * V ^ 2 + (4 + V) * V ≤ 10 * (Λ * V ^ 2) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hV0.le
  linarith


/-- `‖(H₀ + diag d)u‖² ≤ 2(t² + D²)‖u‖²` for `‖H₀‖ ≤ t`, `|d| ≤ D`. -/
private theorem dc_pencil_sq {H0 : Matrix (Site l) (Site l) ℂ} {t D : ℝ} (hH : OpNormLe H0 t)
    (d : Site l → ℂ) (hd : ∀ x, ‖d x‖ ≤ D) (u : Site l → ℂ) :
    ∑ x, ‖((H0 + diagonal d) *ᵥ u) x‖ ^ 2 ≤ 2 * (t ^ 2 + D ^ 2) * ∑ x, ‖u x‖ ^ 2 := by
  have e : ∀ x, ((H0 + diagonal d) *ᵥ u) x = (H0 *ᵥ u) x + d x * u x := by
    intro x
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal]
  have h1 : ∀ x, ‖((H0 + diagonal d) *ᵥ u) x‖ ^ 2 ≤
      2 * ‖(H0 *ᵥ u) x‖ ^ 2 + 2 * D ^ 2 * ‖u x‖ ^ 2 := by
    intro x
    rw [e]
    have h3 : ‖d x * u x‖ ≤ D * ‖u x‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _)
    have h5 : ‖(H0 *ᵥ u) x + d x * u x‖ ≤ ‖(H0 *ᵥ u) x‖ + D * ‖u x‖ :=
      (norm_add_le _ _).trans (add_le_add_right h3 _)
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    nlinarith [sq_nonneg (‖(H0 *ᵥ u) x‖ - D * ‖u x‖)]
  calc ∑ x, ‖((H0 + diagonal d) *ᵥ u) x‖ ^ 2 ≤
        ∑ x, (2 * ‖(H0 *ᵥ u) x‖ ^ 2 + 2 * D ^ 2 * ‖u x‖ ^ 2) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = 2 * (∑ x, ‖(H0 *ᵥ u) x‖ ^ 2) + 2 * D ^ 2 * ∑ x, ‖u x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (t ^ 2 * ∑ x, ‖u x‖ ^ 2) + 2 * D ^ 2 * ∑ x, ‖u x‖ ^ 2 := by
        gcongr
        exact hH u
    _ = 2 * (t ^ 2 + D ^ 2) * ∑ x, ‖u x‖ ^ 2 := by ring

/-- The imaginary part of `⟨(H₀ + diag d)u, u⟩` for Hermitian `H₀`. -/
private theorem dc_ward {H0 : Matrix (Site l) (Site l) ℂ} (hH : H0.IsHermitian)
    (d u : Site l → ℂ) :
    (star ((H0 + diagonal d) *ᵥ u) ⬝ᵥ u).im = ∑ x, -(d x).im * ‖u x‖ ^ 2 := by
  rw [add_mulVec, star_add, add_dotProduct, Complex.add_im]
  have h1 : (star (H0 *ᵥ u) ⬝ᵥ u).im = 0 := by
    rw [star_dotProduct, Complex.star_def, Complex.conj_im, neg_eq_zero]
    have := hH.im_star_dotProduct_mulVec_self u
    simpa using this
  rw [h1, zero_add]
  simp only [dotProduct, Pi.star_apply, mulVec_diagonal, Complex.im_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul', mul_assoc]
  simp only [Complex.star_def]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_mul_ofReal, Complex.conj_im]

/-- At a positive root on the ball (`β ≥ 1/(6V²)`, `β ≤ 2`, `Im ν ≥ 1/(2V)`, `|ν| ≤ V + 1`,
`|Z'| ≤ 11V^{|a_H|}V³`): the Ward identity `Im⟨ξ, Gξ⟩ = β∑ Im ν |Gξ|²` and lower bounds of
`∑ Im ν |Gξ|²`, `∑ Im ν |G*ξ|²` for a unit vector `ξ`. -/
private theorem dc_lower {H0 : Matrix (Site l) (Site l) ℂ} {Z' : Site l → ℝ} {E β V aH : ℝ}
    {ν : Site l → ℂ} (hH : BaseMat H0 aH V) (hV : 1 ≤ V) (hE : |E| ≤ 4) (hβ0 : 0 < β)
    (hβ2 : β ≤ 2)
    (hroot : IsPositiveRoot (respHam' H0 Z') E β ν)
    (hν : ∀ x, 1 / (2 * V) ≤ (ν x).im ∧ ‖ν x‖ ≤ V + 1)
    (hZ : ∀ x, |Z' x| ≤ 11 * V ^ |aH| * V ^ 3) (ξ : Site l → ℂ) (hξ : ∑ x, ‖ξ x‖ ^ 2 = 1) :
    (star ξ ⬝ᵥ ((fieldPencil (respHam' H0 Z') E β ν)⁻¹ *ᵥ ξ)).im =
        β * ∑ x, (ν x).im * ‖((fieldPencil (respHam' H0 Z') E β ν)⁻¹ *ᵥ ξ) x‖ ^ 2 ∧
      1 / (1600 * (V ^ |aH|) ^ 2 * V ^ 7) ≤
        ∑ x, (ν x).im * ‖((fieldPencil (respHam' H0 Z') E β ν)⁻¹ *ᵥ ξ) x‖ ^ 2 ∧
      1 / (1600 * (V ^ |aH|) ^ 2 * V ^ 7) ≤
        ∑ x, (ν x).im * ‖(((fieldPencil (respHam' H0 Z') E β ν)⁻¹)ᴴ *ᵥ ξ) x‖ ^ 2 := by
  have hV0 : 0 < V := by linarith
  set Λ := V ^ |aH| with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow hV (abs_nonneg _)
  set P := fieldPencil (respHam' H0 Z') E β ν with hP
  set d : Site l → ℂ := fun x => ((Z' x : ℝ) : ℂ) - E - β * ν x with hd
  have hPe : P = H0 + diagonal d := dc_pencil_eq H0 Z' E β ν
  have hPG : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hroot.1
  have hGP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hroot.1
  have hdD : ∀ x, ‖d x‖ ≤ 19 * Λ * V ^ 3 := by
    intro x
    have h1 : ‖d x‖ ≤ |Z' x| + |E| + |β| * ‖ν x‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hβa : |β| ≤ 2 := by rw [abs_of_pos hβ0]; exact hβ2
    have hΛV : 1 ≤ Λ * V ^ 3 := one_le_mul_of_one_le_of_one_le hΛ1 (one_le_pow₀ hV)
    have hVV : V ≤ Λ * V ^ 3 := by
      have : V ≤ V ^ 3 := by simpa using pow_le_pow_right₀ hV (by norm_num : 1 ≤ 3)
      nlinarith
    have h2 : |β| * ‖ν x‖ ≤ 2 * (V + 1) :=
      mul_le_mul hβa (hν x).2 (norm_nonneg _) (by norm_num)
    linarith [hZ x]
  have hΛaH : V ^ aH ≤ Λ := Real.rpow_le_rpow_of_exponent_le hV (le_abs_self aH)
  have ht0 : 0 ≤ V ^ aH := Real.rpow_nonneg hV0.le _
  have hHop : OpNormLe H0 Λ := fun v => (hH.2 v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 hΛaH 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hPHe : Pᴴ = H0 + diagonal (star d) := by
    rw [hPe, conjTranspose_add, hH.1.1.eq, diagonal_conjTranspose]
  have hdD' : ∀ x, ‖(star d) x‖ ≤ 19 * Λ * V ^ 3 := fun x => by
    rw [Pi.star_apply, norm_star]
    exact hdD x
  have hM : 2 * (Λ ^ 2 + (19 * Λ * V ^ 3) ^ 2) ≤ 800 * Λ ^ 2 * V ^ 6 := by
    have h1 : 1 ≤ V ^ 6 := one_le_pow₀ hV
    have h2 : 0 ≤ Λ ^ 2 := sq_nonneg _
    nlinarith
  have hM0 : 0 < 800 * Λ ^ 2 * V ^ 6 := by positivity
  have hlow : ∀ (M : Matrix (Site l) (Site l) ℂ) (e : Site l → ℂ), M = H0 + diagonal e →
      (∀ x, ‖e x‖ ≤ 19 * Λ * V ^ 3) → ∀ u : Site l → ℂ, M *ᵥ u = ξ →
      1 / (1600 * Λ ^ 2 * V ^ 7) ≤ ∑ x, (ν x).im * ‖u x‖ ^ 2 := by
    intro M e hMe he u hu
    have h1 := dc_pencil_sq hHop e he u
    rw [← hMe, hu, hξ] at h1
    have h2 : 1 ≤ 800 * Λ ^ 2 * V ^ 6 * ∑ x, ‖u x‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right hM (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have h3 : 1 / (800 * Λ ^ 2 * V ^ 6) ≤ ∑ x, ‖u x‖ ^ 2 := by
      rw [div_le_iff₀ hM0]
      linarith
    have h4 : (1 / (2 * V)) * ∑ x, ‖u x‖ ^ 2 ≤ ∑ x, (ν x).im * ‖u x‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (hν x).1 (sq_nonneg _)
    have e1 : 1 / (1600 * Λ ^ 2 * V ^ 7) = (1 / (2 * V)) * (1 / (800 * Λ ^ 2 * V ^ 6)) := by
      field_simp
      ring
    rw [e1]
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4
  have hu1 : P *ᵥ (P⁻¹ *ᵥ ξ) = ξ := by rw [mulVec_mulVec, hPG, one_mulVec]
  have hu2 : Pᴴ *ᵥ ((P⁻¹)ᴴ *ᵥ ξ) = ξ := by
    rw [mulVec_mulVec, ← conjTranspose_mul, hGP, conjTranspose_one, one_mulVec]
  refine ⟨?_, hlow P d hPe hdD _ hu1, hlow Pᴴ (star d) hPHe hdD' _ hu2⟩
  have hw := dc_ward hH.1.1 d (P⁻¹ *ᵥ ξ)
  rw [← hPe, hu1] at hw
  rw [hw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : (d x).im = -(β * (ν x).im) := by
    simp [hd, Complex.mul_im]
  rw [this]
  ring

/-- The state on the open product ball of radius `2c V^{−a₀}` around a capped gapped point:
positive roots, `Im ν ≥ 1/(2V)`, `|ν| ≤ V + 1`, `|G_xy| ≤ 4V`, `|Z'_x| ≤ 11 V^{|a_H|} V³`, and the
joint derivative bounds of `ν` and of the entries of `G`. -/
private theorem dc_setup (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a' C' : ℝ, 0 ≤ a' ∧ 1 ≤ C' ∧ ∀ (l : ℕ) [NeZero l]
      (H0 : Matrix (Site l) (Site l) ℂ) (E γ V s : ℝ) (Z : Site l → ℝ), BaseMat H0 aH V →
      |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V → 1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s →
      s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s →
      0 < c * V ^ (-a₀) ∧ c * V ^ (-a₀) ≤ 1 / 32 ∧
      ∀ p ∈ Metric.ball (Z, s) (2 * (c * V ^ (-a₀))),
        IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) ∧
        (∀ x, 1 / (2 * V) ≤ (rootField' H0 E γ p x).im ∧ ‖rootField' H0 E γ p x‖ ≤ V + 1) ∧
        (∀ x y, ‖stateG' H0 E γ p x y‖ ≤ 4 * V) ∧
        (∀ x, |p.1 x| ≤ 11 * V ^ |aH| * V ^ 3) ∧
        (ContDiffAt ℝ 3 (rootField' H0 E γ) p ∧ ∀ i ∈ Finset.Icc 1 3,
          ‖iteratedFDeriv ℝ i (rootField' H0 E γ) p‖ ≤ C' * V ^ a') ∧
        ∀ x y, ContDiffAt ℝ 3 (fun p => stateG' H0 E γ p x y) p ∧ ∀ i ∈ Finset.Icc 1 3,
          ‖iteratedFDeriv ℝ i (fun p => stateG' H0 E γ p x y) p‖ ≤ C' * V ^ a' := by
  obtain ⟨c₁, hc₁, a₀₁, a₂₁, C₁, H1⟩ := rootField_jointDeriv_le' q hq.2 aH
  obtain ⟨c₂, hc₂, a₀₂, a₂₂, C₂, H2⟩ := stateG_jointDeriv_le' q hq.2 aH
  set C' := max 1 (max C₁ C₂) with hC'
  set a' := max 0 (max a₂₁ a₂₂) with ha'
  set a₀ := max (max a₀₁ a₀₂) (a' + 1) with ha₀
  set c₀ := min (min c₁ c₂) (1 / (16 * C')) with hc₀
  have hC'1 : 1 ≤ C' := le_max_left _ _
  have ha'0 : 0 ≤ a' := le_max_left _ _
  have hc₀0 : 0 < c₀ := lt_min (lt_min hc₁ hc₂) (by positivity)
  refine ⟨c₀ / 2, by positivity, a₀, a', C', ha'0, hC'1, ?_⟩
  intro l _ H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap
  have hV0 : 0 < V := by linarith
  have ha₀0 : 0 ≤ a₀ := le_trans (by linarith) (le_max_right _ _)
  have hVa : V ^ (-a₀) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV (by linarith)
  have hVp : 0 < V ^ (-a₀) := Real.rpow_pos_of_pos hV0 _
  have hc₀16 : c₀ ≤ 1 / 16 := by
    refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2r : 2 * (c₀ / 2 * V ^ (-a₀)) = c₀ * V ^ (-a₀) := by ring
  refine ⟨by positivity, ?_, ?_⟩
  · have : c₀ * V ^ (-a₀) ≤ 1 / 16 * 1 := mul_le_mul hc₀16 hVa hVp.le (by norm_num)
    linarith
  rw [h2r]
  set R := c₀ * V ^ (-a₀) with hR
  have hR0 : 0 < R := mul_pos hc₀0 hVp
  have hR16 : R ≤ 1 / 16 := by
    have : R ≤ 1 / 16 * 1 := mul_le_mul hc₀16 hVa hVp.le (by norm_num)
    linarith
  have hR1 : R ≤ c₁ * V ^ (-a₀₁) :=
    mul_le_mul ((min_le_left _ _).trans (min_le_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hV (neg_le_neg ((le_max_left _ _).trans
        (le_max_left _ _)))) hVp.le hc₁.le
  have hR2 : R ≤ c₂ * V ^ (-a₀₂) :=
    mul_le_mul ((min_le_left _ _).trans (min_le_right _ _))
      (Real.rpow_le_rpow_of_exponent_le hV (neg_le_neg ((le_max_right _ _).trans
        (le_max_left _ _)))) hVp.le hc₂.le
  have hCV0 : 0 ≤ C' * V ^ a' := by positivity
  have hR3 : C' * V ^ a' * R ≤ 1 / (16 * V) := by
    have e1 : V ^ a' * V ^ (-a₀) = V ^ (a' - a₀) := by
      rw [← Real.rpow_add hV0]
      ring_nf
    have e2 : V ^ (a' - a₀) ≤ V ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hV (by linarith [le_max_right (max a₀₁ a₀₂) (a' + 1)])
    have e3 : C' * c₀ ≤ 1 / 16 := by
      have : c₀ ≤ 1 / (16 * C') := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    rw [Real.rpow_neg_one] at e2
    calc C' * V ^ a' * R = (C' * c₀) * (V ^ a' * V ^ (-a₀)) := by rw [hR]; ring
      _ ≤ (1 / 16) * V⁻¹ := by
          rw [e1]
          exact mul_le_mul e3 e2 (by positivity) (by norm_num)
      _ = 1 / (16 * V) := by field_simp
  obtain ⟨hgr, hfc⟩ := dc_capped_root hB.1 hγ hq.1 hq.2 hcap
  have hC1 : C₁ * V ^ a₂₁ ≤ C' * V ^ a' := by
    calc C₁ * V ^ a₂₁ ≤ C' * V ^ a₂₁ :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
            (Real.rpow_nonneg hV0.le _)
      _ ≤ C' * V ^ a' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hV
          ((le_max_left _ _).trans (le_max_right _ _))) (by linarith)
  have hC2 : C₂ * V ^ a₂₂ ≤ C' * V ^ a' := by
    calc C₂ * V ^ a₂₂ ≤ C' * V ^ a₂₂ :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
            (Real.rpow_nonneg hV0.le _)
      _ ≤ C' * V ^ a' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hV
          ((le_max_right _ _).trans (le_max_right _ _))) (by linarith)
  have hD1 : ∀ p ∈ Metric.ball (Z, s) R, ContDiffAt ℝ 3 (rootField' H0 E γ) p ∧
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (rootField' H0 E γ) p‖ ≤ C' * V ^ a' := by
    intro p hp
    obtain ⟨h1, h2⟩ := dc_ball hp
    obtain ⟨hc, hb⟩ := H1 l H0 E γ V s Z _ hB hE hγ hγ1 hV hγV hl hs hsV hgr hfc p.1 p.2
      (by linarith) (by linarith)
    exact ⟨hc, fun i hi => (hb i hi).trans hC1⟩
  have hD2 : ∀ p ∈ Metric.ball (Z, s) R, ∀ x y,
      ContDiffAt ℝ 3 (fun p => stateG' H0 E γ p x y) p ∧ ∀ i ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ i (fun p => stateG' H0 E γ p x y) p‖ ≤ C' * V ^ a' := by
    intro p hp x y
    obtain ⟨h1, h2⟩ := dc_ball hp
    obtain ⟨hc, hb⟩ := H2 l H0 E γ V s Z _ hB hE hγ hγ1 hV hγV hl hs hsV hgr hfc p.1 p.2
      (by linarith) (by linarith) x y
    exact ⟨hc, fun i hi => (hb i hi).trans hC2⟩
  have hc0 : (Z, s) ∈ Metric.ball (Z, s) R := Metric.mem_ball_self hR0
  have hMVT : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : (Site l → ℝ) × ℝ → F), (∀ p ∈ Metric.ball (Z, s) R, ContDiffAt ℝ 3 f p ∧
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i f p‖ ≤ C' * V ^ a') →
      ∀ p ∈ Metric.ball (Z, s) R, ‖f p - f (Z, s)‖ ≤ 1 / (16 * V) := by
    intro F _ _ f hf p hp
    have h := (convex_ball (Z, s) R).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hf x hx).1.differentiableAt (by norm_num))
      (fun x hx => by rw [← norm_iteratedFDeriv_one]; exact (hf x hx).2 1 (by simp)) hc0 hp
    have hd : ‖p - (Z, s)‖ < R := by rw [← dist_eq_norm]; exact hp
    calc ‖f p - f (Z, s)‖ ≤ C' * V ^ a' * ‖p - (Z, s)‖ := h
      _ ≤ C' * V ^ a' * R := mul_le_mul_of_nonneg_left hd.le hCV0
      _ ≤ 1 / (16 * V) := hR3
  set ν₀ := rootField' H0 E γ (Z, s) with hν₀
  set G₀ := stateG' H0 E γ (Z, s) with hG₀
  set β₀ := remVar γ s with hβ₀
  have hy0 : ∀ x, 1 / V ≤ (ν₀ x).im ∧ ‖ν₀ x‖ ≤ V := by
    intro x
    have hpos : 0 < (ν₀ x).im := hgr.1.2.2 x
    have h := hfc x
    have h1 : 0 < 1 / (ν₀ x).im := by positivity
    refine ⟨?_, by linarith⟩
    have h2 : 1 / (ν₀ x).im ≤ V := by linarith [norm_nonneg (ν₀ x)]
    rw [div_le_iff₀ hpos] at h2
    rw [div_le_iff₀ hV0]
    linarith
  have hγV' : 1 / V ≤ γ := by
    rw [div_le_iff₀ hV0]
    rw [div_le_iff₀ hγ] at hγV
    linarith
  have hβ₀l : 1 / (6 * V ^ 2) ≤ β₀ := by
    have h1 := dc_exp_lower hV0 (t := s) (by linarith)
    have e : 1 / (6 * V ^ 2) = (1 / V) * (1 / (6 * V)) := by field_simp
    rw [e]
    exact mul_le_mul hγV' h1 (by positivity) hγ.le
  have hβ₀0 : 0 < β₀ := lt_of_lt_of_le (by positivity) hβ₀l
  have hβ₀1 : β₀ ≤ 1 := by
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc β₀ = γ * Real.exp (-s) := rfl
      _ ≤ 1 * 1 := mul_le_mul hγ1 h1 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hG0 : ∀ x y, ‖G₀ x y‖ ≤ 3 * V := by
    intro x y
    have h1 := dc_entry_le hq.1 hcap.2.1 x y
    have h2 : ‖analyticQ G₀ β₀ x y‖ = β₀ * ‖G₀ x y‖ ^ 2 := by
      simp only [analyticQ, of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ₀0]
    rw [h2] at h1
    have h3 : β₀ * ‖G₀ x y‖ ^ 2 ≤ 1 := h1.trans hq.2.le
    have h4 : ‖G₀ x y‖ ^ 2 ≤ 6 * V ^ 2 := by
      have h5 : (1 / (6 * V ^ 2)) * ‖G₀ x y‖ ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hβ₀l (sq_nonneg _)).trans h3
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)] at h5
      exact h5
    have h6 : ‖G₀ x y‖ ^ 2 ≤ (3 * V) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h6
  have hZ0 : ∀ a, |Z a| ≤ 10 * V ^ |aH| * V ^ 3 := fun a =>
    dc_Z_le hV hl hB.2 hE hβ₀0 hβ₀1 hgr.1 hG0 hy0 a
  intro p hp
  obtain ⟨hp1, hp2⟩ := dc_ball hp
  have hν := hMVT (rootField' H0 E γ) hD1 p hp
  have hνx : ∀ x, ‖rootField' H0 E γ p x - ν₀ x‖ ≤ 1 / (16 * V) := fun x =>
    (norm_le_pi_norm (rootField' H0 E γ p - ν₀) x).trans hν
  have hyp : ∀ x, 1 / (2 * V) ≤ (rootField' H0 E γ p x).im := by
    intro x
    have h1 := (abs_le.mp ((Complex.abs_im_le_norm _).trans (hνx x))).1
    rw [Complex.sub_im] at h1
    have h2 := (hy0 x).1
    have e : 1 / (2 * V) = 1 / V - 1 / (2 * V) := by field_simp; ring
    have h3 : 1 / (16 * V) ≤ 1 / (2 * V) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hpos : 0 < (rootField' H0 E γ p 0).im := lt_of_lt_of_le (by positivity) (hyp 0)
  refine ⟨dc_dom hB.1 hγ hpos, fun x => ⟨hyp x, ?_⟩, fun x y => ?_, fun x => ?_, hD1 p hp,
    hD2 p hp⟩
  · have h1 := norm_sub_norm_le (rootField' H0 E γ p x) (ν₀ x)
    have h2 : 1 / (16 * V) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith [hνx x, (hy0 x).2]
  · have hg := hMVT (fun p => stateG' H0 E γ p x y) (fun p hp => hD2 p hp x y) p hp
    have h1 := norm_sub_norm_le (stateG' H0 E γ p x y) (G₀ x y)
    have h2 : 1 / (16 * V) ≤ V := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith [hG0 x y]
  · have h1 : |p.1 x - Z x| ≤ ‖p.1 - Z‖ := by
      have := norm_le_pi_norm (p.1 - Z) x
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    have h2 := abs_sub_abs_le_abs_sub (p.1 x) (Z x)
    have hΛ1 : 1 ≤ V ^ |aH| := Real.one_le_rpow hV (abs_nonneg _)
    have h3 : 1 ≤ V ^ |aH| * V ^ 3 := one_le_mul_of_one_le_of_one_le hΛ1 (one_le_pow₀ hV)
    linarith [hZ0 x]


/-- The base caps on the open ball `U` of radius `2cV^{−a₀}` around a capped gapped point, with
`K = A V^b`: the entries of `G`, the root field, `Im ν ≥ 1/K`, and the lower bounds `1/K` of
`𝔪 Im⟨ξ, Gξ⟩`, `∑ Im ν |Gξ|²` and `∑ Im ν |G*ξ|²` for unit vectors `ξ`. -/
private theorem dc_base (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH Aext : ℝ) (hA : 1 ≤ Aext) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ b A : ℝ, 0 ≤ b ∧ 0 < A ∧ ∀ (l : ℕ) [NeZero l]
      (H0 : Matrix (Site l) (Site l) ℂ) (E γ V s : ℝ) (Z : Site l → ℝ), BaseMat H0 aH V →
      |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V → 1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s →
      s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s →
      ∀ (K : ℝ) (U : Set ((Site l → ℝ) × ℝ)), K = A * V ^ b →
      U = Metric.ball (Z, s) (2 * (c * V ^ (-a₀))) →
      IsOpen U ∧
      (∀ (Z' : Site l → ℝ) (s' : ℝ), ‖Z' - Z‖ ≤ c * V ^ (-a₀) → |s' - s| ≤ c * V ^ (-a₀) →
        (Z', s') ∈ U) ∧
      8 ≤ K ∧ 6 * V ^ 3 ≤ K ∧ Aext * V ≤ K ∧ (∀ p ∈ U, |p.2 - s| ≤ 1 / 8) ∧
      (∀ x y, derivCaps_bnd U K (fun p => stateG' H0 E γ p x y) 1) ∧
      (∀ x, derivCaps_bnd U K (fun p => rootField' H0 E γ p x) 1) ∧
      (∀ p ∈ U, ∀ x, 1 / K ≤ (rootField' H0 E γ p x).im) ∧
      ∀ ξ : Site l → ℂ, ∑ x, ‖ξ x‖ ^ 2 = 1 → ∀ p ∈ U,
        1 / K ≤ (1 / γ) * (star ξ ⬝ᵥ (stateG' H0 E γ p *ᵥ ξ)).im ∧
        1 / K ≤ ∑ x, (rootField' H0 E γ p x).im * ‖(stateG' H0 E γ p *ᵥ ξ) x‖ ^ 2 ∧
        1 / K ≤ ∑ x, (rootField' H0 E γ p x).im * ‖((stateG' H0 E γ p)ᴴ *ᵥ ξ) x‖ ^ 2 := by
  obtain ⟨c, hc, a₀, a', C', ha', hC', HS⟩ := dc_setup q hq aH
  refine ⟨c, hc, a₀, a' + 2 * |aH| + 9, 9600 * C' * Aext, by positivity, by positivity, ?_⟩
  intro l _ H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap K U hK hU
  obtain ⟨hr0, hr1, HP⟩ := HS l H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap
  rw [← hU] at HP
  have hV0 : 0 < V := by linarith
  set b := a' + 2 * |aH| + 9 with hb
  set A := 9600 * C' * Aext with hAdef
  have hVb1 : 1 ≤ V ^ b := Real.one_le_rpow hV (by positivity)
  have hpow : ∀ e : ℝ, e ≤ b → V ^ e ≤ V ^ b := fun e he =>
    Real.rpow_le_rpow_of_exponent_le hV he
  have hnat : ∀ n : ℕ, (n : ℝ) ≤ b → V ^ n ≤ V ^ b := fun n hn => by
    rw [← Real.rpow_natCast]
    exact hpow _ hn
  have hA9 : 9600 ≤ A := by
    have : 1 ≤ C' * Aext := one_le_mul_of_one_le_of_one_le hC' hA
    rw [hAdef, mul_assoc]
    linarith
  have hKx : ∀ x : ℝ, 0 ≤ x → x ≤ A → ∀ y : ℝ, 0 ≤ y → y ≤ V ^ b → x * y ≤ K := by
    intro x hx hxA y hy hyb
    rw [hK]
    exact mul_le_mul hxA hyb hy (by linarith)
  have hab : 0 ≤ |aH| := abs_nonneg aH
  have hK8 : 8 ≤ K := by
    have := hKx 8 (by norm_num) (by linarith) 1 zero_le_one hVb1
    linarith
  have hK6 : 6 * V ^ 3 ≤ K :=
    hKx 6 (by norm_num) (by linarith) _ (by positivity) (hnat 3 (by push_cast; linarith))
  have hKA : Aext * V ≤ K := by
    refine hKx Aext (by linarith) ?_ V hV0.le ?_
    · have : 1 ≤ 9600 * C' := by nlinarith
      rw [hAdef]
      nlinarith
    · have := hnat 1 (by push_cast; linarith)
      simpa using this
  have hKC : C' * V ^ a' ≤ K := by
    refine hKx C' (by linarith) ?_ _ (by positivity) (hpow a' (by linarith))
    rw [hAdef]
    nlinarith
  have hKL : 9600 * (V ^ |aH|) ^ 2 * V ^ 9 ≤ K := by
    have e1 : V ^ (2 * |aH|) = (V ^ |aH|) ^ 2 := by
      rw [mul_comm, Real.rpow_mul hV0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have e2 : V ^ (9 : ℝ) = V ^ 9 := by exact_mod_cast Real.rpow_natCast V 9
    have e : (V ^ |aH|) ^ 2 * V ^ 9 = V ^ (2 * |aH| + 9) := by
      rw [Real.rpow_add hV0, e1, e2]
    rw [mul_assoc, e]
    exact hKx 9600 (by norm_num) hA9 _ (by positivity) (hpow _ (by linarith))
  have hK0 : 0 < K := by linarith
  have hUo : IsOpen U := by rw [hU]; exact Metric.isOpen_ball
  have htime : ∀ p ∈ U, |p.2 - s| ≤ 1 / 8 := by
    intro p hp
    rw [hU] at hp
    have := (dc_ball hp).2
    linarith
  have hV3 : V ≤ V ^ 3 := by simpa using pow_le_pow_right₀ hV (by norm_num : 1 ≤ 3)
  have hKV1 : V + 1 ≤ K := by linarith
  refine ⟨hUo, ?_, hK8, hK6, hKA, htime, ?_, ?_, ?_, ?_⟩
  · intro Z' s' h1 h2
    rw [hU, Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq]
    exact ⟨by linarith, by linarith⟩
  · intro x y
    refine dc_ofPt hUo (fun p hp => ⟨((HP p hp).2.2.2.2.2 x y).1, fun i hi => ?_⟩)
      (fun p hp => ?_)
    · rw [pow_one]
      exact (((HP p hp).2.2.2.2.2 x y).2 i hi).trans hKC
    · rw [pow_one]
      have := (HP p hp).2.2.1 x y
      linarith
  · intro x
    set L : (Site l → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj x with hL
    have hLn : ‖L‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]
        exact norm_le_pi_norm v x
    have e : (fun p => rootField' H0 E γ p x) = L ∘ rootField' H0 E γ := rfl
    refine dc_ofPt hUo (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨hd, hbd⟩ := (HP p hp).2.2.2.2.1
      rw [e]
      refine ⟨L.contDiff.contDiffAt.comp _ hd, fun i hi => ?_⟩
      refine (L.norm_iteratedFDeriv_comp_left hd
        (by exact_mod_cast (Finset.mem_Icc.mp hi).2)).trans ?_
      rw [pow_one]
      calc ‖L‖ * ‖iteratedFDeriv ℝ i (rootField' H0 E γ) p‖ ≤
            1 * ‖iteratedFDeriv ℝ i (rootField' H0 E γ) p‖ :=
            mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
        _ ≤ K := by rw [one_mul]; exact (hbd i hi).trans hKC
    · rw [pow_one]
      exact ((HP p hp).2.1 x).2.trans hKV1
  · intro p hp x
    refine le_trans ?_ ((HP p hp).2.1 x).1
    rw [div_le_div_iff₀ hK0 (by positivity)]
    linarith
  · intro ξ hξ p hp
    have ht := htime p hp
    have hβ0 : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
    have hγV' : 1 / V ≤ γ := by
      rw [div_le_iff₀ hV0]
      rw [div_le_iff₀ hγ] at hγV
      linarith
    have hβl : 1 / (6 * V ^ 2) ≤ remVar γ p.2 := by
      have h1 := dc_exp_lower hV0 (t := p.2) (by linarith [(abs_le.mp ht).2])
      have e : 1 / (6 * V ^ 2) = (1 / V) * (1 / (6 * V)) := by field_simp
      rw [e]
      exact mul_le_mul hγV' h1 (by positivity) hγ.le
    have hβ2 : remVar γ p.2 ≤ 2 := by
      have h1 : Real.exp (-p.2) ≤ Real.exp (1 / 8) :=
        Real.exp_le_exp.2 (by linarith [(abs_le.mp ht).1])
      calc remVar γ p.2 = γ * Real.exp (-p.2) := rfl
        _ ≤ 1 * 2 := mul_le_mul hγ1 (h1.trans dc_exp8) (Real.exp_pos _).le zero_le_one
        _ = 2 := one_mul 2
    obtain ⟨hw, hl1, hl2⟩ := dc_lower hB hV hE hβ0 hβ2 (HP p hp).1 (HP p hp).2.1
      (HP p hp).2.2.2.1 ξ hξ
    set Λ := V ^ |aH|
    have hL1 : 1 / K ≤ 1 / (1600 * Λ ^ 2 * V ^ 7) := by
      rw [div_le_div_iff₀ hK0 (by positivity)]
      have : 1600 * Λ ^ 2 * V ^ 7 ≤ 9600 * Λ ^ 2 * V ^ 9 := by
        have h1 : V ^ 7 ≤ V ^ 9 := pow_le_pow_right₀ hV (by norm_num)
        have h2 : 0 ≤ Λ ^ 2 := sq_nonneg _
        have h3 := mul_le_mul_of_nonneg_left h1 h2
        have h4 : 0 ≤ Λ ^ 2 * V ^ 7 := by positivity
        nlinarith
      linarith
    refine ⟨?_, hL1.trans hl1, hL1.trans hl2⟩
    change 1 / K ≤ (1 / γ) * (star ξ ⬝ᵥ ((fieldPencil (respHam' H0 p.1) E (remVar γ p.2)
      (rootField' H0 E γ p))⁻¹ *ᵥ ξ)).im
    rw [hw]
    set S := ∑ x, (rootField' H0 E γ p x).im *
      ‖((fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p))⁻¹ *ᵥ ξ) x‖ ^ 2
    have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hl1
    have hγ1' : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
    have h1 : 1 / (6 * V ^ 2) * (1 / (1600 * Λ ^ 2 * V ^ 7)) ≤ remVar γ p.2 * S :=
      mul_le_mul hβl hl1 (by positivity) hβ0.le
    have h2 : 1 / K ≤ 1 / (6 * V ^ 2) * (1 / (1600 * Λ ^ 2 * V ^ 7)) := by
      have e : 1 / (6 * V ^ 2) * (1 / (1600 * Λ ^ 2 * V ^ 7)) = 1 / (9600 * Λ ^ 2 * V ^ 9) := by
        field_simp
        ring
      rw [e, div_le_div_iff₀ hK0 (by positivity)]
      linarith
    calc 1 / K ≤ remVar γ p.2 * S := h2.trans h1
      _ ≤ (1 / γ) * (remVar γ p.2 * S) := le_mul_of_one_le_left (by positivity) hγ1'


end Setup

/-! ### From caps on the open ball to joint caps -/

section Final

variable {l : ℕ} [NeZero l]

private theorem dc_joint {U : Set ((Site l → ℝ) × ℝ)} {K : ℝ} (hU : IsOpen U)
    {F : (Site l → ℝ) × ℝ → ℝ} {m : ℕ} (h : derivCaps_bnd U K F m) {Z : Site l → ℝ} {s r B : ℝ}
    (hsub : ∀ (Z' : Site l → ℝ) (s' : ℝ), ‖Z' - Z‖ ≤ r → |s' - s| ≤ r → (Z', s') ∈ U)
    (hB : K ^ m ≤ B) : JointCap F Z s r B := by
  intro Z' s' hZ hs
  have hp := hsub Z' s' hZ hs
  refine ⟨h.1.contDiffAt (hU.mem_nhds hp), fun i hi => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i hU hp]
  exact (h.2 _ hp i (Finset.mem_Icc.mp hi).2).trans hB

private theorem dc_KM {A V b : ℝ} (hV : 0 < V) (M : ℕ) :
    (A * V ^ b) ^ M = A ^ M * V ^ (b * M) := by
  rw [mul_pow, Real.rpow_mul hV.le, Real.rpow_natCast]

private theorem dc_reN : ‖Complex.reCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simpa using Complex.abs_re_le_norm z

private theorem dc_imN : ‖Complex.imCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simpa using Complex.abs_im_le_norm z

private theorem dc_ofRealN : ‖Complex.ofRealCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp

private theorem dc_conjN : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp

/-- `β = γe^{−p₂}` as `(γe^{−s}) e^{−(p₂ − s)}`. -/
private theorem dc_remVar (γ s t : ℝ) :
    remVar γ t = (γ * Real.exp (-s)) * Real.exp (-1 * (t - s)) := by
  rw [remVar, mul_assoc, ← Real.exp_add]
  congr 2
  ring


/-- `h = β/𝔪 = γ²e^{−p₂}` as `(γ²e^{−s}) e^{−(p₂ − s)}`. -/
private theorem dc_hS {γ : ℝ} (hγ : 0 < γ) (s t : ℝ) :
    remVar γ t / (1 / γ) = (γ ^ 2 * Real.exp (-s)) * Real.exp (-1 * (t - s)) := by
  rw [dc_remVar γ s t]
  field_simp

private theorem dc_dist_le (x y : Site l) : (torusDist x y : ℝ) ≤ l := by
  have h1 : cyclicDist x.1 y.1 ≤ l := (min_le_left _ _).trans (ZMod.val_lt _).le
  have h2 : cyclicDist x.2 y.2 ≤ l := (min_le_left _ _).trans (ZMod.val_lt _).le
  exact_mod_cast max_le h1 h2

private theorem dc_l_le {V : ℝ} (hl : (l : ℝ) ^ 2 ≤ V) : (l : ℝ) ≤ V := by
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  nlinarith

/-- `|z|² = Re(z z̄)`. -/
private theorem dc_normSq (z : ℂ) : ‖z‖ ^ 2 = (z * (starRingEnd ℂ) z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The row moment `F_{j,a}` of (9.8) at a state with `𝔪, β, Im ν > 0`. -/
private theorem dc_rowF_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (j : ℕ) (a : Site l) :
    rowF d j a = ∑ x, ((torusDist x a : ℝ) ^ (2 * j) * d.m ^ 2) *
      (d.h ^ (j + 1) * (‖d.G x a‖ ^ 2) ^ 2 * (d.y a) ^ (-2 : ℝ)) := by
  unfold rowF
  refine Finset.sum_congr rfl fun x _ => ?_
  have hh0 : 0 < d.h := div_pos hβ hm
  have hβ' : d.β = d.m * d.h := by
    change d.β = d.m * (d.β / d.m)
    field_simp
  have hC : ‖d.C x a‖ ^ 2 = d.β ^ 2 * d.y x * d.y a * ‖d.G x a‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hy x).le, Real.sq_sqrt (hy a).le]
    ring
  have hr : d.rho x a ^ (2 * j) = (torusDist x a : ℝ) ^ (2 * j) * d.h ^ j := by
    rw [RespData.rho, mul_pow, pow_mul (Real.sqrt d.h), Real.sq_sqrt hh0.le]
  have hya : (d.y a) ^ (-2 : ℝ) = ((d.y a) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (hy a).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hr, hya]
  simp only [RespData.mass, RespData.D, hC]
  rw [hβ']
  have := hy x
  have := hy a
  field_simp
  ring

end Final


/-! ### Algebra of the source variables -/

section SourceAlg

variable {l : ℕ} [NeZero l]

private theorem dc_comm_apply (w : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (j : ℕ)
    (x y : Site l) : (commW w)^[j] M x y = ((w x - w y : ℝ) : ℂ) ^ j * M x y := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', commW, Matrix.sub_apply, diagonal_mul, mul_diagonal, ih]
    push_cast
    ring

/-- `(G'_j ξ)_x = h^{j/2} ∑_y (φ_x − φ_y)^j ξ_y G'_{xy}` (or `G'*`). -/
private theorem dc_gj_mulVec (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) (x : Site l) :
    (gj d (lipW d φ) j rev *ᵥ ξ) x = ((Real.sqrt d.h ^ j : ℝ) : ℂ) *
      ∑ y, ((((φ x - φ y) ^ j : ℝ) : ℂ) * ξ y) *
        (if rev then (gPr d)ᴴ else gPr d) x y := by
  simp only [Matrix.mulVec, dotProduct, gj, dc_comm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : ((lipW d φ x - lipW d φ y : ℝ) : ℂ) ^ j =
      ((Real.sqrt d.h ^ j : ℝ) : ℂ) * (((φ x - φ y) ^ j : ℝ) : ℂ) := by
    simp only [lipW, ← mul_sub]
    push_cast
    rw [mul_pow]
  rw [e]
  ring

private theorem dc_zj_smul (d : RespData l) (w : Site l → ℝ) (j : ℕ) (rev : Bool) (c : ℝ)
    (ξ : Site l → ℂ) : zj d w j rev ((c : ℂ) • ξ) = (c : ℂ) • zj d w j rev ξ := by
  funext x
  simp only [zj, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem dc_sqSum_smul (c : ℝ) (z : Site l → ℂ) :
    sqSum ((c : ℂ) • z) = c ^ 2 * sqSum z := by
  simp only [sqSum, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

private theorem dc_srcR_eq (d : RespData l) (ξ : Site l → ℂ) :
    srcR d ξ = d.m * (∑ x, ∑ y, (star (ξ x) * ξ y) * d.G x y).im := by
  rw [srcR, ← Complex.im_ofReal_mul, Finset.mul_sum]
  congr 1
  simp only [dotProduct, Matrix.mulVec, gPr, Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private theorem dc_srcB_smul (d : RespData l) (κ c : ℝ) (ξ : Site l → ℂ) :
    srcB d κ ((c : ℂ) • ξ) = c ^ 2 * srcB d κ ξ := by
  have h1 : srcR d ((c : ℂ) • ξ) = c ^ 2 * srcR d ξ := by
    rw [dc_srcR_eq, dc_srcR_eq]
    have e : ∑ x, ∑ y, (star (((c : ℂ) • ξ) x) * ((c : ℂ) • ξ) y) * d.G x y =
        ((c ^ 2 : ℝ) : ℂ) * ∑ x, ∑ y, (star (ξ x) * ξ y) * d.G x y := by
      simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      push_cast
      ring
    rw [e, Complex.im_ofReal_mul]
    ring
  have h2 : ∑ a, ‖((c : ℂ) • ξ) a‖ ^ 2 = c ^ 2 * ∑ a, ‖ξ a‖ ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, Finset.mul_sum]
  rw [srcB, srcB, h1, h2]
  ring

private theorem dc_normN_smul (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    {c : ℝ} (hc : c ≠ 0) (ξ : Site l → ℂ) :
    normN d κ φ j rev ((c : ℂ) • ξ) = normN d κ φ j rev ξ := by
  rw [normN, normN, dc_zj_smul, dc_sqSum_smul, dc_srcB_smul,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- `‖x‖_{4,c}⁴ = ∑ c_a⁻¹ |x_a|⁴` for `c ≥ 0`. -/
private theorem dc_wNorm4 (m : Site l → ℝ) (hm : ∀ a, 0 ≤ m a) (z : Site l → ℂ) :
    wNorm 4 m z ^ 4 = ∑ a, (m a)⁻¹ * ‖z a‖ ^ 4 := by
  have e1 : ∀ a, m a ^ (1 - (4 : ℝ) / 2) * ‖z a‖ ^ (4 : ℝ) = (m a)⁻¹ * ‖z a‖ ^ 4 := by
    intro a
    rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hS : 0 ≤ ∑ a, (m a)⁻¹ * ‖z a‖ ^ 4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.2 (hm a)) (by positivity)
  rw [wNorm, Finset.sum_congr rfl fun a _ => e1 a,
    show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow hS (by norm_num)

private theorem dc_normF_smul (d : RespData l) (hm : ∀ a, 0 ≤ d.mass a) (κ : ℝ)
    (φ : Site l → ℝ) (j : ℕ) (rev : Bool) {c : ℝ} (hc : c ≠ 0) (ξ : Site l → ℂ) :
    normF d κ φ j rev ((c : ℂ) • ξ) = normF d κ φ j rev ξ := by
  rw [normF, normF, dc_wNorm4 _ hm, dc_wNorm4 _ hm, dc_zj_smul, dc_srcB_smul]
  have e : ∑ a, (d.mass a)⁻¹ * ‖((c : ℂ) • zj d (lipW d φ) j rev ξ) a‖ ^ 4 =
      c ^ 4 * ∑ a, (d.mass a)⁻¹ * ‖zj d (lipW d φ) j rev ξ a‖ ^ 4 := by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show |c| ^ 4 = c ^ 4 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]]
    ring
  rw [e, mul_pow, ← pow_mul, mul_div_mul_left _ _ (pow_ne_zero 4 hc)]

private theorem dc_normA_smul (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (η ξ : Site l → ℂ) :
    normA d κ φ j rev ((a : ℂ) • η) ((b : ℂ) • ξ) = normA d κ φ j rev η ξ := by
  rw [normA, normA, dc_srcB_smul, dc_srcB_smul]
  have e1 : star ((a : ℂ) • η) ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ((b : ℂ) • ξ)) =
      ((a * b : ℝ) : ℂ) * (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)) := by
    rw [mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have e2 : Real.sqrt (a ^ 2 * srcB d κ η * (b ^ 2 * srcB d κ ξ)) =
      (a * b) * Real.sqrt (srcB d κ η * srcB d κ ξ) := by
    rw [show a ^ 2 * srcB d κ η * (b ^ 2 * srcB d κ ξ) =
      (a * b) ^ 2 * (srcB d κ η * srcB d κ ξ) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [e1, e2]
  have hab : ((a * b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos ha hb).ne'
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast (mul_pos ha hb).ne')]

end SourceAlg


/-! ### Caps of the shared building blocks on the ball -/

section Shared

variable {l : ℕ} [NeZero l] {U : Set ((Site l → ℝ) × ℝ)} {K : ℝ}

/-- A vector of unit `ℓ²` norm has entries of modulus at most `1`. -/
private theorem dc_unit_le {ξ : Site l → ℂ} (hξ : ∑ x, ‖ξ x‖ ^ 2 = 1) (y : Site l) :
    ‖ξ y‖ ≤ 1 := by
  have h : ‖ξ y‖ ^ 2 ≤ 1 := by
    rw [← hξ]
    exact Finset.single_le_sum (f := fun x => ‖ξ x‖ ^ 2) (fun x _ => by positivity)
      (Finset.mem_univ y)
  nlinarith [norm_nonneg (ξ y)]

/-- A nonzero vector is a positive multiple of a unit vector. -/
private theorem dc_unit {ξ : Site l → ℂ} (hξ : ξ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ ξ₁ : Site l → ℂ, ξ = (c : ℂ) • ξ₁ ∧ ∑ x, ‖ξ₁ x‖ ^ 2 = 1 := by
  set S := ∑ x, ‖ξ x‖ ^ 2 with hS
  have hS0 : 0 < S := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hξ
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hx) 2)
      (Finset.single_le_sum (f := fun x => ‖ξ x‖ ^ 2) (fun x _ => by positivity)
        (Finset.mem_univ x))
  have hc : 0 < Real.sqrt S := Real.sqrt_pos.2 hS0
  refine ⟨Real.sqrt S, hc, ((Real.sqrt S)⁻¹ : ℝ) • ξ, ?_, ?_⟩
  · funext x
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
  · simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), mul_pow,
      ← Finset.mul_sum, inv_pow, Real.sq_sqrt hS0.le]
    exact inv_mul_cancel₀ hS0.ne'

private theorem dc_hpos {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) : 0 < (stateData' H0 E γ p).h :=
  div_pos (mul_pos hγ (Real.exp_pos _)) (one_div_pos.2 hγ)

private theorem dc_h_bnd {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} (hU : IsOpen U)
    (hK : 8 ≤ K) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hs : 0 ≤ s)
    (htime : ∀ p ∈ U, |p.2 - s| ≤ 1 / 8) :
    derivCaps_bnd U K (fun p => (stateData' H0 E γ p).h) 3 := by
  have hγs : ‖γ ^ 2 * Real.exp (-s)‖ ≤ K ^ 0 := by
    rw [pow_zero, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have : γ ^ 2 ≤ 1 := by nlinarith
    nlinarith [Real.exp_pos (-s)]
  have hh := dc_mul hU hK (dc_const (U := U) (γ ^ 2 * Real.exp (-s)) hγs (by positivity))
    (dc_expS hU hK (k := -1) (by norm_num) htime)
  exact dc_congr hh fun p _ => dc_hS hγ s p.2

/-- `√h = (γe^{−s/2}) e^{−(p₂ − s)/2}`. -/
private theorem dc_sqrth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hγ : 0 < γ) (s : ℝ)
    (p : (Site l → ℝ) × ℝ) : Real.sqrt (stateData' H0 E γ p).h =
      (γ * Real.exp (-s / 2)) * Real.exp (-(1 / 2) * (p.2 - s)) := by
  have e : (stateData' H0 E γ p).h =
      ((γ * Real.exp (-s / 2)) * Real.exp (-(1 / 2) * (p.2 - s))) ^ 2 := by
    have e1 : Real.exp (-s / 2) ^ 2 = Real.exp (-s) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have e2 : Real.exp (-(1 / 2) * (p.2 - s)) ^ 2 = Real.exp (-1 * (p.2 - s)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    change remVar γ p.2 / (1 / γ) = _
    rw [dc_hS hγ s p.2, mul_pow, mul_pow, e1, e2]
  rw [e, Real.sqrt_sq (by positivity)]

private theorem dc_sqrth_bnd {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} (hU : IsOpen U)
    (hK : 8 ≤ K) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hs : 0 ≤ s)
    (htime : ∀ p ∈ U, |p.2 - s| ≤ 1 / 8) :
    derivCaps_bnd U K (fun p => Real.sqrt (stateData' H0 E γ p).h) 3 := by
  have hγs : ‖γ * Real.exp (-s / 2)‖ ≤ K ^ 0 := by
    rw [pow_zero, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : Real.exp (-s / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [Real.exp_pos (-s / 2)]
  have hh := dc_mul hU hK (dc_const (U := U) (γ * Real.exp (-s / 2)) hγs (by positivity))
    (dc_expS hU hK (k := -(1 / 2)) (by norm_num [abs_of_pos]) htime)
  exact dc_congr hh fun p _ => dc_sqrth hγ s p

private theorem dc_hinv_bnd {H0 : Matrix (Site l) (Site l) ℂ} {E γ s V : ℝ} (hU : IsOpen U)
    (hK : 8 ≤ K) (hγ : 0 < γ) (hV : 1 ≤ V) (hγV : 1 / γ ≤ V) (hsV : s ≤ 1 + Real.log V)
    (hK6 : 6 * V ^ 3 ≤ K) (htime : ∀ p ∈ U, |p.2 - s| ≤ 1 / 8) :
    derivCaps_bnd U K (fun p => ((stateData' H0 E γ p).h)⁻¹) 4 := by
  have hV0 : 0 < V := by linarith
  have hc : ‖(γ ^ 2 * Real.exp (-s))⁻¹‖ ≤ K ^ 1 := by
    rw [pow_one, Real.norm_eq_abs, abs_of_pos (by positivity), mul_inv, ← Real.exp_neg, neg_neg]
    have h1 : (γ ^ 2)⁻¹ ≤ V ^ 2 := by
      rw [← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (by positivity) hγV 2
    have h2 : Real.exp s ≤ 3 * V := by
      calc Real.exp s ≤ Real.exp (1 + Real.log V) := Real.exp_le_exp.2 hsV
        _ = Real.exp 1 * V := by rw [Real.exp_add, Real.exp_log hV0]
        _ ≤ 3 * V := by
            have := Real.exp_one_lt_d9
            nlinarith
    calc (γ ^ 2)⁻¹ * Real.exp s ≤ V ^ 2 * (3 * V) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ ≤ K := by nlinarith
  have hh := dc_mul hU hK (dc_const (U := U) _ hc (by positivity))
    (dc_expS hU hK (k := 1) (by norm_num) htime)
  refine dc_congr hh fun p _ => ?_
  change (remVar γ p.2 / (1 / γ))⁻¹ = _
  rw [dc_hS hγ s p.2, mul_inv, ← Real.exp_neg]
  congr 2
  ring

/-- The entries of `G' = 𝔪G` (`rev = false`) or of `G'*` (`rev = true`). -/
private theorem dc_gent {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hU : IsOpen U)
    (hK : 8 ≤ K) (hγ : 0 < γ) (hm : 1 / γ ≤ K)
    (hG : ∀ x y, derivCaps_bnd U K (fun p => stateG' H0 E γ p x y) 1) (rev : Bool)
    (x y : Site l) :
    derivCaps_bnd U K (fun p => (if rev then (gPr (stateData' H0 E γ p))ᴴ
      else gPr (stateData' H0 E γ p)) x y) 3 := by
  have hc : ‖((1 / γ : ℝ) : ℂ)‖ ≤ K ^ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), pow_one]
    exact hm
  cases rev
  · refine dc_congr (dc_mul hU hK (dc_const (U := U) _ hc (by positivity)) (hG x y))
      fun p _ => ?_
    simp [gPr, stateData', Matrix.smul_apply]
  · refine dc_congr (dc_mul hU hK (dc_const (U := U) _ hc (by positivity))
      (dc_clm hU _ dc_conjN (hG y x))) fun p _ => ?_
    simp [gPr, stateData', Matrix.smul_apply, Matrix.conjTranspose_apply]

/-- `(G'_jξ)_x` for a 1-Lipschitz `φ` and `|ξ_y| ≤ 1`. -/
private theorem dc_W_bnd {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hU : IsOpen U)
    (hK : 8 ≤ K) {φ : Site l → ℝ} (hφ : IsLip φ) {ξ : Site l → ℂ} (hξ : ∀ y, ‖ξ y‖ ≤ 1)
    (hlK : (l : ℝ) ≤ K) (hcard : (Fintype.card (Site l) : ℝ) ≤ K)
    (hsq : derivCaps_bnd U K (fun p => Real.sqrt (stateData' H0 E γ p).h) 3) {rev : Bool}
    (hent : ∀ x y, derivCaps_bnd U K (fun p => (if rev then (gPr (stateData' H0 E γ p))ᴴ
      else gPr (stateData' H0 E γ p)) x y) 3) (j : ℕ) (x : Site l) :
    derivCaps_bnd U K (fun p => (gj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) φ) j rev
      *ᵥ ξ) x) (j * (3 + 1) + (j + 3 + 1 + 1) + 1) := by
  have hK0 : 0 ≤ K := by linarith
  have h1 := dc_clm hU Complex.ofRealCLM dc_ofRealN (dc_pow hU hK hsq j)
  have hterm : ∀ y ∈ Finset.univ, derivCaps_bnd U K (fun p => ((((φ x - φ y) ^ j : ℝ) : ℂ) *
      ξ y) * (if rev then (gPr (stateData' H0 E γ p))ᴴ else gPr (stateData' H0 E γ p)) x y)
      (j + 3 + 1) := by
    intro y _
    have hc : ‖((((φ x - φ y) ^ j : ℝ) : ℂ) * ξ y)‖ ≤ K ^ j := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
      have hd : |φ x - φ y| ≤ K := ((hφ x y).trans (dc_dist_le x y)).trans hlK
      calc |φ x - φ y| ^ j * ‖ξ y‖ ≤ K ^ j * 1 :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd j) (hξ y) (norm_nonneg _)
              (by positivity)
        _ = K ^ j := mul_one _
    exact dc_mul hU hK (dc_const (U := U) _ hc (by positivity)) (hent x y)
  have h2 := dc_sum hU hK0 Finset.univ (by rw [Finset.card_univ]; exact hcard) hterm
  refine dc_congr (dc_mul hU hK h1 h2) fun p _ => ?_
  rw [dc_gj_mulVec]
  simp only [Complex.ofRealCLM_apply]


private theorem dc_srcR_state (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (ξ : Site l → ℂ) :
    srcR (stateData' H0 E γ p) ξ = (1 / γ) * (star ξ ⬝ᵥ (stateG' H0 E γ p *ᵥ ξ)).im := by
  simp only [srcR, gPr, stateData', smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.im_ofReal_mul]

/-- The regularized normalizer `ρB = ρR + ρκ₀e^{−(p₂−s)/100}` for a unit vector, with
`ρ(1 + κ₀) = 1`. -/
private theorem dc_D_bnd {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} (hU : IsOpen U)
    (hK : 8 ≤ K) (hγ : 0 < γ) (hm : 1 / γ ≤ K) (hcard : (Fintype.card (Site l) : ℝ) ≤ K)
    (hG : ∀ x y, derivCaps_bnd U K (fun p => stateG' H0 E γ p x y) 1)
    (htime : ∀ p ∈ U, |p.2 - s| ≤ 1 / 8) {ρ κ₀ : ℝ} (hρ0 : 0 < ρ) (hκ0 : 0 < κ₀)
    (hρκ : ρ * (1 + κ₀) = 1) {ξ : Site l → ℂ} (hξ : ∑ x, ‖ξ x‖ ^ 2 = 1)
    (hR : ∀ p ∈ U, 1 / K ≤ srcR (stateData' H0 E γ p) ξ) :
    derivCaps_bnd U K (fun p => ρ * srcR (stateData' H0 E γ p) ξ +
      ρ * κ₀ * Real.exp (-(1 / 100) * (p.2 - s))) 8 ∧
    ∀ p ∈ U, 1 / K ≤ ρ * srcR (stateData' H0 E γ p) ξ +
      ρ * κ₀ * Real.exp (-(1 / 100) * (p.2 - s)) := by
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hρκ1 : ρ * κ₀ ≤ 1 := by nlinarith
  have hterm : ∀ x ∈ Finset.univ, ∀ y ∈ Finset.univ, derivCaps_bnd U K
      (fun p => (star (ξ x) * ξ y) * stateG' H0 E γ p x y) (0 + 1 + 1) := by
    intro x _ y _
    have hc : ‖star (ξ x) * ξ y‖ ≤ K ^ 0 := by
      rw [norm_mul, norm_star, pow_zero]
      calc ‖ξ x‖ * ‖ξ y‖ ≤ 1 * 1 :=
            mul_le_mul (dc_unit_le hξ x) (dc_unit_le hξ y) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact dc_mul hU hK (dc_const (U := U) _ hc (by positivity)) (hG x y)
  have hin := fun x hx => dc_sum hU hK0.le Finset.univ
    (by rw [Finset.card_univ]; exact hcard) (hterm x hx)
  have hout := dc_sum hU hK0.le Finset.univ (by rw [Finset.card_univ]; exact hcard) hin
  have hm' : ‖1 / γ‖ ≤ K ^ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), pow_one]
    exact hm
  have hR' := dc_mul hU hK (dc_const (U := U) _ hm' (by positivity))
    (dc_clm hU Complex.imCLM dc_imN hout)
  have hR'' : derivCaps_bnd U K (fun p => srcR (stateData' H0 E γ p) ξ) _ :=
    dc_congr hR' fun p _ => by
      rw [dc_srcR_eq]
      rfl
  have hρ' : ‖ρ‖ ≤ K ^ 0 := by
    rw [Real.norm_eq_abs, abs_of_pos hρ0, pow_zero]
    exact hρ1
  have hρκ' : ‖ρ * κ₀‖ ≤ K ^ 0 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), pow_zero]
    exact hρκ1
  have h1 := dc_mul hU hK (dc_const (U := U) _ hρ' (by positivity)) hR''
  have h2 := dc_mul hU hK (dc_const (U := U) _ hρκ' (by positivity))
    (dc_expS hU hK (k := -(1 / 100)) (by norm_num [abs_of_pos]) htime)
  refine ⟨dc_add hU (by linarith) h1 (dc_mono hK1 h2 (by norm_num)), fun p hp => ?_⟩
  have he : 1 / K ≤ Real.exp (-(1 / 100) * (p.2 - s)) := by
    have h3 := Real.add_one_le_exp (-(1 / 100) * (p.2 - s))
    have h4 := (abs_le.mp (htime p hp)).2
    have h5 : 1 / K ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hK
    nlinarith
  calc 1 / K = ρ * (1 / K) + ρ * κ₀ * (1 / K) := by
        rw [← add_mul, ← mul_one_add ρ, hρκ, one_mul]
    _ ≤ ρ * srcR (stateData' H0 E γ p) ξ + ρ * κ₀ * Real.exp (-(1 / 100) * (p.2 - s)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hR p hp) hρ0.le)
          (mul_le_mul_of_nonneg_left he (by positivity))

private theorem dc_zj_norm (d : RespData l) (hh : 0 < d.h) (w : Site l → ℝ) (j : ℕ)
    (rev : Bool) (ξ : Site l → ℂ) (x : Site l) (hy : 0 < d.y x) :
    ‖zj d w j rev ξ x‖ ^ 2 = d.h * d.y x * ‖(gj d w j rev *ᵥ ξ) x‖ ^ 2 := by
  simp only [zj, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (mul_pos hh hy).le]


private theorem dc_eqN {ρ D S : ℝ} (hρ : ρ ≠ 0) (hD : D ≠ 0) :
    S / (D / ρ) = ρ * S * D ^ (-1 : ℝ) := by
  rw [Real.rpow_neg_one]
  field_simp

private theorem dc_eqF {ρ D S : ℝ} (hρ : ρ ≠ 0) (hD : 0 < D) :
    S / (D / ρ) ^ 2 = ρ ^ 2 * S * D ^ (-2 : ℝ) := by
  rw [Real.rpow_neg hD.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

private theorem dc_eqA {ρ Dη Dξ : ℝ} (hρ : 0 < ρ) (hη : 0 < Dη) (hξ : 0 < Dξ) (z : ℂ) :
    z / ((Real.sqrt (Dη / ρ * (Dξ / ρ)) : ℝ) : ℂ) =
      ((ρ * Dη ^ (-(1 / 2) : ℝ) * Dξ ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * z := by
  have h1 : Real.sqrt (Dη / ρ * (Dξ / ρ)) = Real.sqrt Dη * Real.sqrt Dξ / ρ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt Dη * Real.sqrt Dξ / ρ)]
    congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt hη.le, Real.sq_sqrt hξ.le]
    ring
  have h2 : ∀ D : ℝ, 0 < D → D ^ (-(1 / 2) : ℝ) = (Real.sqrt D)⁻¹ := fun D hD => by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hD.le]
  have hsη : (Real.sqrt Dη : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hη).ne'
  have hsξ : (Real.sqrt Dξ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hξ).ne'
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  rw [h1, h2 Dη hη, h2 Dξ hξ]
  push_cast
  field_simp

end Shared


/-! ### Algebra of the probe ratios -/

section RatioAlg

variable {l : ℕ} [NeZero l]

/-- The graph distance `dist(x, B)` (`0` for empty `B`). -/
private theorem dc_rhoSet (d : RespData l) (B : Finset (Site l)) (x : Site l) :
    rhoSet d B x = Real.sqrt d.h *
      (if hB : B.Nonempty then B.inf' hB (fun b => (torusDist x b : ℝ)) else 0) := by
  unfold rhoSet
  split_ifs with hB
  · rw [mul_comm, Finset.apply_inf'_eq_inf'_comp hB (fun t => t * Real.sqrt d.h)
      (fun a b => min_mul_of_nonneg a b (Real.sqrt_nonneg _))]
    rfl
  · rw [mul_zero]

private theorem dc_dB (B : Finset (Site l)) (x : Site l) :
    0 ≤ (if hB : B.Nonempty then B.inf' hB (fun b => (torusDist x b : ℝ)) else 0) ∧
    (if hB : B.Nonempty then B.inf' hB (fun b => (torusDist x b : ℝ)) else 0) ≤ l := by
  split_ifs with hB
  · obtain ⟨b, hb⟩ := hB
    exact ⟨Finset.le_inf' _ _ fun c _ => Nat.cast_nonneg _,
      (Finset.inf'_le _ hb).trans (dc_dist_le x b)⟩
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩

private theorem dc_probeF_smul (d : RespData l) (v : Site l → ℝ) (c : ℝ) (z : Site l → ℂ) :
    probeF d v ((c : ℂ) • z) = c ^ 4 * probeF d v z := by
  simp only [probeF, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show |c| ^ 4 = c ^ 4 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]]
  ring

private theorem dc_ratioY0_smul (d : RespData l) (H α : ℝ) (B : Finset (Site l)) {c : ℝ}
    (hc : c ≠ 0) (z : Site l → ℂ) :
    ratioY0 d H α B ((c : ℂ) • z) = ratioY0 d H α B z := by
  rw [ratioY0, ratioY0, dc_probeF_smul, dc_probeF_smul, dc_sqSum_smul, ← mul_add,
    show H * (c ^ 2 * sqSum z) ^ 2 = c ^ 4 * (H * sqSum z ^ 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 4 hc)]

private theorem dc_ratioYm_smul (d : RespData l) (α dm : ℝ) (m : ℕ) (B : Finset (Site l))
    {c : ℝ} (hc : c ≠ 0) (z : Site l → ℂ) :
    ratioYm d α dm m B ((c : ℂ) • z) = ratioYm d α dm m B z := by
  rw [ratioYm, ratioYm, dc_probeF_smul, dc_sqSum_smul,
    show (c ^ 2 * sqSum z) ^ 2 = c ^ 4 * sqSum z ^ 2 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 4 hc)]

private theorem dc_probeF_eq (d : RespData l) (hm : 0 < d.m) (hh : 0 < d.h)
    (hy : ∀ x, 0 < d.y x) (v : Site l → ℝ) (u : Site l → ℂ) :
    probeF d v (fun x => ((d.m * Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * u x) =
      d.m ^ 4 * d.h * ∑ x, v x ^ 4 * (‖u x‖ ^ 2) ^ 2 := by
  rw [probeF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hy0 := hy x
  have hs : Real.sqrt (d.h * d.y x) ^ 4 = (d.h * d.y x) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, hs,
    RespData.mass]
  field_simp

private theorem dc_sqSum_eq (d : RespData l) (hm : 0 < d.m) (hh : 0 < d.h)
    (hy : ∀ x, 0 < d.y x) (u : Site l → ℂ) :
    sqSum (fun x => ((d.m * Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * u x) =
      d.m ^ 2 * d.h * ∑ x, d.y x * ‖u x‖ ^ 2 := by
  rw [sqSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hy0 := hy x
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity)]
  ring

private theorem dc_ratioY0_eq (d : RespData l) (hm : 0 < d.m) (hh : 0 < d.h)
    (hy : ∀ x, 0 < d.y x) {H : ℝ} (hH : 0 < H) (α : ℝ) (B : Finset (Site l)) (u : Site l → ℂ)
    (hS : 0 < ∑ x, d.y x * ‖u x‖ ^ 2) :
    ratioY0 d H α B (fun x => ((d.m * Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * u x) =
      1 / H * d.h⁻¹ * (∑ x, (1 + ((α * rhoSet d B x) ^ 30) ^ 4) * (‖u x‖ ^ 2) ^ 2) *
        (∑ x, d.y x * ‖u x‖ ^ 2) ^ (-2 : ℝ) := by
  rw [ratioY0, dc_probeF_eq d hm hh hy, dc_probeF_eq d hm hh hy, dc_sqSum_eq d hm hh hy,
    Real.rpow_neg hS.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e : ∑ x, (1 + ((α * rhoSet d B x) ^ 30) ^ 4) * (‖u x‖ ^ 2) ^ 2 =
      (∑ x, (fun _ => (1 : ℝ)) x ^ 4 * (‖u x‖ ^ 2) ^ 2) +
        ∑ x, (fun x => (α * rhoSet d B x) ^ 30) x ^ 4 * (‖u x‖ ^ 2) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [e]
  field_simp

private theorem dc_ratioYm_eq (d : RespData l) (hm : 0 < d.m) (hh : 0 < d.h)
    (hy : ∀ x, 0 < d.y x) (α dm : ℝ) (k : ℕ) (B : Finset (Site l)) (u : Site l → ℂ)
    (hS : 0 < ∑ x, d.y x * ‖u x‖ ^ 2) :
    ratioYm d α dm k B (fun x => ((d.m * Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * u x) =
      d.h⁻¹ * (∑ x, ((dm * α * rhoSet d B x) ^ k) ^ 4 * (‖u x‖ ^ 2) ^ 2) *
        (∑ x, d.y x * ‖u x‖ ^ 2) ^ (-2 : ℝ) := by
  rw [ratioYm, dc_probeF_eq d hm hh hy, dc_sqSum_eq d hm hh hy,
    Real.rpow_neg hS.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

end RatioAlg

/-- Joint caps of the state functionals (§9.1.3) at a capped gapped point of
`H₀ + diag Z`: `log Im ν_a`, `Re ν_a`, `Im ν_a`, the real and imaginary parts of the entries of
`Q = βG∘G` and of `G' = 𝔪G`, all on the product ball of radius `c V^{−a₀}` with cap `C V^{a₂}`. -/
theorem derivCaps_state' (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a₂ C : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V →
      1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s →
      ∀ a b : Site l,
        JointCap (fun p => Real.log (rootField' H0 E γ p a).im) Z s (c * V ^ (-a₀))
          (C * V ^ a₂) ∧
        JointCap (fun p => (rootField' H0 E γ p a).re) Z s (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => (rootField' H0 E γ p a).im) Z s (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => (analyticQ (stateG' H0 E γ p) (remVar γ p.2) a b).re) Z s
          (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => (analyticQ (stateG' H0 E γ p) (remVar γ p.2) a b).im) Z s
          (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => (gPr (stateData' H0 E γ p) a b).re) Z s (c * V ^ (-a₀))
          (C * V ^ a₂) ∧
        JointCap (fun p => (gPr (stateData' H0 E γ p) a b).im) Z s (c * V ^ (-a₀))
          (C * V ^ a₂) := by
  obtain ⟨c, hc, a₀, bb, A, hbb, hA, HB⟩ := dc_base q hq aH 1 le_rfl
  refine ⟨c, hc, a₀, bb * (20 : ℕ), A ^ 20, ?_⟩
  intro l _ H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap a b
  obtain ⟨hUo, hsub, hK8, hK6, -, htime, hG, hν, hy, -⟩ :=
    HB l H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap _ _ rfl rfl
  have hV0 : 0 < V := by linarith
  set K := A * V ^ bb with hKdef
  set U := Metric.ball (Z, s) (2 * (c * V ^ (-a₀))) with hUdef
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hfin : ∀ {F : (Site l → ℝ) × ℝ → ℝ} {m : ℕ}, m ≤ 20 → derivCaps_bnd U K F m →
      JointCap F Z s (c * V ^ (-a₀)) (A ^ 20 * V ^ (bb * (20 : ℕ))) := fun hm h =>
    dc_joint hUo (dc_mono hK1 h hm) hsub (le_of_eq (dc_KM hV0 20))
  have hre := dc_clm hUo Complex.reCLM dc_reN (hν a)
  have him := dc_clm hUo Complex.imCLM dc_imN (hν a)
  have hlog := dc_log hUo hK8 him (μ := 1 / K) (by positivity)
    (by rw [div_le_one hK0]; exact hK1) (e := 1) (by simp) (fun p hp => hy p hp a)
  have hγs : ‖γ * Real.exp (-s)‖ ≤ K ^ 0 := by
    rw [pow_zero, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [Real.exp_pos (-s)]
  have hβr := dc_mul hUo hK8 (dc_const (U := U) (γ * Real.exp (-s)) hγs (by positivity))
    (dc_expS hUo hK8 (k := -1) (by norm_num) htime)
  have hβr' : derivCaps_bnd U K (fun p : (Site l → ℝ) × ℝ => remVar γ p.2) (0 + 2 + 1) :=
    dc_congr hβr fun p _ => dc_remVar γ s p.2
  have hβc := dc_clm hUo Complex.ofRealCLM dc_ofRealN hβr'
  have hQ := dc_mul hUo hK8 (dc_mul hUo hK8 hβc (hG a b)) (hG a b)
  have hQ' : derivCaps_bnd U K (fun p => analyticQ (stateG' H0 E γ p) (remVar γ p.2) a b) _ :=
    dc_congr hQ fun p _ => by
      simp only [analyticQ, of_apply, Complex.ofRealCLM_apply]
      ring
  have hm : ‖((1 / γ : ℝ) : ℂ)‖ ≤ K ^ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), pow_one]
    nlinarith [pow_le_pow_right₀ hV (by norm_num : 1 ≤ 3)]
  have hGp := dc_mul hUo hK8 (dc_const (U := U) _ hm (by positivity)) (hG a b)
  have hGp' : derivCaps_bnd U K (fun p => gPr (stateData' H0 E γ p) a b) _ :=
    dc_congr hGp fun p _ => by
      simp [gPr, stateData', Matrix.smul_apply]
  refine ⟨hfin (by norm_num) hlog, hfin (by norm_num) hre, hfin (by norm_num) him,
    hfin (by norm_num) (dc_clm hUo Complex.reCLM dc_reN hQ'),
    hfin (by norm_num) (dc_clm hUo Complex.imCLM dc_imN hQ'),
    hfin (by norm_num) (dc_clm hUo Complex.reCLM dc_reN hGp'),
    hfin (by norm_num) (dc_clm hUo Complex.imCLM dc_imN hGp')⟩

/-- Joint caps of the row moments `F_{j,a}` of (9.8) for `j ≤ j_max` at a capped
gapped point of `H₀ + diag Z`, on the product ball of radius `c V^{−a₀}` with cap `C V^{a₂}`;
the constants depend on `j_max`. -/
theorem derivCaps_rowF' (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) (jmax : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a₂ C : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V →
      1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s →
      ∀ (j : ℕ) (a : Site l), j ≤ jmax →
        JointCap (fun p => rowF (stateData' H0 E γ p) j a) Z s (c * V ^ (-a₀)) (C * V ^ a₂) := by
  obtain ⟨c, hc, a₀, bb, A, hbb, hA, HB⟩ := dc_base q hq aH 1 le_rfl
  refine ⟨c, hc, a₀, bb * ((6 * jmax + 30 : ℕ) : ℝ), A ^ (6 * jmax + 30), ?_⟩
  intro l _ H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap j a hj
  obtain ⟨hUo, hsub, hK8, hK6, -, htime, hG, hν, hy, -⟩ :=
    HB l H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap _ _ rfl rfl
  have hV0 : 0 < V := by linarith
  set K := A * V ^ bb with hKdef
  set U := Metric.ball (Z, s) (2 * (c * V ^ (-a₀))) with hUdef
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hV3 : V ≤ V ^ 3 := by simpa using pow_le_pow_right₀ hV (by norm_num : 1 ≤ 3)
  have hVK : V ≤ K := by nlinarith
  have hyb := fun x => dc_rpow hUo hK8 (dc_clm hUo Complex.imCLM dc_imN (hν x)) (r := -2)
    (by norm_num) le_rfl (μ := 1 / K) (by positivity) (by rw [div_le_one hK0]; exact hK1)
    (e := 1) (by simp) (fun p hp => hy p hp x)
  have hγs : ‖γ ^ 2 * Real.exp (-s)‖ ≤ K ^ 0 := by
    rw [pow_zero, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have : γ ^ 2 ≤ 1 := by nlinarith
    nlinarith [Real.exp_pos (-s)]
  have hh := dc_mul hUo hK8 (dc_const (U := U) (γ ^ 2 * Real.exp (-s)) hγs (by positivity))
    (dc_expS hUo hK8 (k := -1) (by norm_num) htime)
  have hh' : derivCaps_bnd U K (fun p => (stateData' H0 E γ p).h) (0 + 2 + 1) :=
    dc_congr hh fun p _ => dc_hS hγ s p.2
  have hGn : ∀ x y, derivCaps_bnd U K (fun p => ‖stateG' H0 E γ p x y‖ ^ 2) (1 + 1 + 1) :=
    fun x y => dc_congr (dc_clm hUo Complex.reCLM dc_reN
      (dc_mul hUo hK8 (hG x y) (dc_clm hUo _ dc_conjN (hG x y)))) fun p _ => dc_normSq _
  have hterm : ∀ x, derivCaps_bnd U K (fun p => ((torusDist x a : ℝ) ^ (2 * j) * (1 / γ) ^ 2) *
      ((stateData' H0 E γ p).h ^ (j + 1) * (‖stateG' H0 E γ p x a‖ ^ 2) ^ 2 *
        ((rootField' H0 E γ p a).im) ^ (-2 : ℝ))) (6 * j + 29) := by
    intro x
    have hcst : ‖(torusDist x a : ℝ) ^ (2 * j) * (1 / γ) ^ 2‖ ≤ K ^ (2 * j + 2) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_add]
      have h1 : (torusDist x a : ℝ) ≤ K := ((dc_dist_le x a).trans (dc_l_le hl)).trans hVK
      have h2 : 1 / γ ≤ K := hγV.trans hVK
      gcongr
    have h := dc_mul hUo hK8 (dc_const (U := U) _ hcst (by positivity))
      (dc_mul hUo hK8 (dc_mul hUo hK8 (dc_pow hUo hK8 hh' (j + 1)) (dc_pow hUo hK8 (hGn x a) 2))
        (hyb a))
    refine dc_mono hK1 h ?_
    ring_nf
    omega
  have hsum := dc_sum hUo hK0.le Finset.univ (by
    rw [Finset.card_univ, dc_card]; exact hl.trans hVK) fun x _ => hterm x
  have hrow : derivCaps_bnd U K (fun p => rowF (stateData' H0 E γ p) j a) (6 * j + 29 + 1) := by
    refine dc_congr hsum fun p hp => ?_
    have hpos : ∀ x, 0 < (stateData' H0 E γ p).y x := fun x =>
      lt_of_lt_of_le (by positivity) (hy p hp x)
    rw [dc_rowF_eq _ (by change 0 < 1 / γ; positivity) (mul_pos hγ (Real.exp_pos _)) hpos]
    rfl
  exact dc_joint hUo (dc_mono hK1 hrow (by omega)) hsub (le_of_eq (dc_KM hV0 _))

/-- Joint caps of the normalized source variables `N_j/B`, `F_j/B²`, `A_j/B_{η,ξ}` of §9.1.9
[sc-A17-9] for `j ≤ m₀` at a capped gapped point of `H₀ + diag Z`, with the regularizer
`κ_s` of restart `s_r`, on the product ball of radius `c V^{−a₀}` with cap `C V^{a₂}`, uniformly
in the restart `s_r`, the 1-Lipschitz `φ`, both orientations and the inputs `ξ`, `η`. -/
theorem derivCaps_sources' (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) (m₀ : ℕ) (Cκ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a₂ C : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V →
      1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s →
      ∀ (sr : ℝ) (φ : Site l → ℝ) (ξ η : Site l → ℂ) (j : ℕ) (rev : Bool), IsLip φ → j ≤ m₀ →
        JointCap (fun p => normN (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev ξ) Z s
          (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => normF (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev ξ) Z s
          (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => (normA (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev η ξ).re)
          Z s (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => (normA (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev η ξ).im)
          Z s (c * V ^ (-a₀)) (C * V ^ a₂) := by
  obtain ⟨c, hc, a₀, bb, A, hbb, hA, HB⟩ := dc_base q hq aH 1 le_rfl
  refine ⟨c, hc, a₀, bb * ((20 * m₀ + 80 : ℕ) : ℝ), A ^ (20 * m₀ + 80), ?_⟩
  intro l _ H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap sr φ ξ η j rev hφ hj
  obtain ⟨hUo, hsub, hK8, hK6, -, htime, hG, hν, hy, hlow⟩ :=
    HB l H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap _ _ rfl rfl
  have hV0 : 0 < V := by linarith
  set K := A * V ^ bb with hKdef
  set U := Metric.ball (Z, s) (2 * (c * V ^ (-a₀))) with hUdef
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hV3 : V ≤ V ^ 3 := by simpa using pow_le_pow_right₀ hV (by norm_num : 1 ≤ 3)
  have hVK : V ≤ K := by nlinarith
  have hlK : (l : ℝ) ≤ K := (dc_l_le hl).trans hVK
  have hcard : (Fintype.card (Site l) : ℝ) ≤ K := by rw [dc_card]; exact hl.trans hVK
  have hm : 1 / γ ≤ K := hγV.trans hVK
  have hfin : ∀ {F : (Site l → ℝ) × ℝ → ℝ} {m : ℕ}, m ≤ 20 * m₀ + 80 →
      derivCaps_bnd U K F m → JointCap F Z s (c * V ^ (-a₀))
        (A ^ (20 * m₀ + 80) * V ^ (bb * ((20 * m₀ + 80 : ℕ) : ℝ))) := fun hm h =>
    dc_joint hUo (dc_mono hK1 h hm) hsub (le_of_eq (dc_KM hV0 _))
  have hzero : ∀ {F : (Site l → ℝ) × ℝ → ℝ}, (∀ p, F p = 0) → JointCap F Z s (c * V ^ (-a₀))
      (A ^ (20 * m₀ + 80) * V ^ (bb * ((20 * m₀ + 80 : ℕ) : ℝ))) := fun h =>
    hfin (Nat.zero_le _) (dc_congr (dc_const (U := U) (0 : ℝ) (by simp) (by simp))
      fun p _ => h p)
  set κ₀ := Real.exp (Cκ * (1 + sr)) * Real.exp (-(s - sr) / 100) with hκdef
  have hκ0 : 0 < κ₀ := by positivity
  set ρ := 1 / (1 + κ₀) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρκ : ρ * (1 + κ₀) = 1 := by
    rw [hρdef]
    field_simp
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hρ' : ‖ρ‖ ≤ K ^ 0 := by
    rw [Real.norm_eq_abs, abs_of_pos hρ0, pow_zero]
    exact hρ1
  have hkap : ∀ t : ℝ, kappaReg Cκ sr t = κ₀ * Real.exp (-(1 / 100) * (t - s)) := by
    intro t
    simp only [kappaReg, hκdef, ← Real.exp_add]
    congr 1
    ring
  have hsq := dc_sqrth_bnd (H0 := H0) (E := E) hUo hK8 hγ hγ1 hs htime
  have hh := dc_h_bnd (H0 := H0) (E := E) hUo hK8 hγ hγ1 hs htime
  have hent := dc_gent hUo hK8 hγ hm hG rev
  have hyb : ∀ x, derivCaps_bnd U K (fun p => (stateData' H0 E γ p).y x) 1 :=
    fun x => dc_clm hUo Complex.imCLM dc_imN (hν x)
  have hypos : ∀ p ∈ U, ∀ x, 0 < (stateData' H0 E γ p).y x := fun p hp x =>
    lt_of_lt_of_le (by positivity) (hy p hp x)
  have hmass : ∀ p, ∀ a, 0 ≤ (stateData' H0 E γ p).mass a := fun p a =>
    mul_nonneg (dc_hpos hγ p).le (sq_nonneg _)
  have hunit : ∀ ξ₁ : Site l → ℂ, ∑ x, ‖ξ₁ x‖ ^ 2 = 1 →
      derivCaps_bnd U K (fun p => ρ * srcR (stateData' H0 E γ p) ξ₁ +
        ρ * κ₀ * Real.exp (-(1 / 100) * (p.2 - s))) 8 ∧
      (∀ p ∈ U, 1 / K ≤ ρ * srcR (stateData' H0 E γ p) ξ₁ +
        ρ * κ₀ * Real.exp (-(1 / 100) * (p.2 - s))) ∧
      (∀ p, srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) ξ₁ =
        (ρ * srcR (stateData' H0 E γ p) ξ₁ + ρ * κ₀ * Real.exp (-(1 / 100) * (p.2 - s))) / ρ) ∧
      ∀ x, derivCaps_bnd U K (fun p => (gj (stateData' H0 E γ p)
        (lipW (stateData' H0 E γ p) φ) j rev *ᵥ ξ₁) x) (j * (3 + 1) + (j + 3 + 1 + 1) + 1) := by
    intro ξ₁ hξ₁
    obtain ⟨hDb, hDl⟩ := dc_D_bnd hUo hK8 hγ hm hcard hG htime hρ0 hκ0 hρκ hξ₁ fun p hp => by
      rw [dc_srcR_state]
      exact (hlow ξ₁ hξ₁ p hp).1
    refine ⟨hDb, hDl, fun p => ?_, fun x =>
      dc_W_bnd hUo hK8 hφ (dc_unit_le hξ₁) hlK hcard hsq hent j x⟩
    rw [srcB, hξ₁, hkap, mul_one, eq_div_iff hρ0.ne']
    ring
  have hnorm : ∀ ξ₁ : Site l → ℂ, ∑ x, ‖ξ₁ x‖ ^ 2 = 1 → ∀ x, derivCaps_bnd U K
      (fun p => ‖(gj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) φ) j rev *ᵥ ξ₁) x‖ ^ 2)
      (j * (3 + 1) + (j + 3 + 1 + 1) + 1 + (j * (3 + 1) + (j + 3 + 1 + 1) + 1) + 1) :=
    fun ξ₁ hξ₁ x => dc_congr (dc_clm hUo Complex.reCLM dc_reN (dc_mul hUo hK8
      ((hunit ξ₁ hξ₁).2.2.2 x) (dc_clm hUo _ dc_conjN ((hunit ξ₁ hξ₁).2.2.2 x))))
      fun p _ => dc_normSq _
  have hinvB : ∀ ξ₁ : Site l → ℂ, ∑ x, ‖ξ₁ x‖ ^ 2 = 1 → ∀ r : ℝ, r ≤ 0 → -2 ≤ r →
      derivCaps_bnd U K (fun p => (ρ * srcR (stateData' H0 E γ p) ξ₁ +
        ρ * κ₀ * Real.exp (-(1 / 100) * (p.2 - s))) ^ r) (5 * 1 + 3 + 3 * 8 + 1) :=
    fun ξ₁ hξ₁ r hr0 hr2 => dc_rpow hUo hK8 (hunit ξ₁ hξ₁).1 hr0 hr2 (μ := 1 / K)
      (by positivity) (by rw [div_le_one hK0]; exact hK1) (e := 1) (by simp)
      (hunit ξ₁ hξ₁).2.1
  have hDpos : ∀ ξ₁ : Site l → ℂ, ∑ x, ‖ξ₁ x‖ ^ 2 = 1 → ∀ p ∈ U,
      0 < ρ * srcR (stateData' H0 E γ p) ξ₁ + ρ * κ₀ * Real.exp (-(1 / 100) * (p.2 - s)) :=
    fun ξ₁ hξ₁ p hp => lt_of_lt_of_le (by positivity) ((hunit ξ₁ hξ₁).2.1 p hp)
  refine ⟨?_, ?_, ?_⟩
  · -- `N_j/B`
    by_cases hξ0 : ξ = 0
    · exact hzero fun p => by subst hξ0; simp [normN, zj, sqSum]
    obtain ⟨cξ, hcξ, ξ₁, rfl, hξ₁⟩ := dc_unit hξ0
    have hterm : ∀ x ∈ (Finset.univ : Finset (Site l)), derivCaps_bnd U K
        (fun p => (stateData' H0 E γ p).h * (stateData' H0 E γ p).y x *
          ‖(gj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) φ) j rev *ᵥ ξ₁) x‖ ^ 2) _ :=
      fun x _ => dc_mul hUo hK8 (dc_mul hUo hK8 hh (hyb x)) (hnorm ξ₁ hξ₁ x)
    have hsum := dc_sum hUo hK0.le Finset.univ (by rw [Finset.card_univ]; exact hcard) hterm
    have hall := dc_mul hUo hK8 (dc_mul hUo hK8 (dc_const (U := U) ρ hρ' (by positivity)) hsum)
      (hinvB ξ₁ hξ₁ (-1) (by norm_num) (by norm_num))
    refine hfin (by ring_nf; omega) (dc_congr hall fun p hp => ?_)
    rw [dc_normN_smul _ _ _ _ _ hcξ.ne', normN, (hunit ξ₁ hξ₁).2.2.1 p, sqSum,
      Finset.sum_congr rfl fun x _ => dc_zj_norm _ (dc_hpos hγ p) _ _ _ _ x (hypos p hp x)]
    exact dc_eqN hρ0.ne' (hDpos ξ₁ hξ₁ p hp).ne'
  · -- `F_j/B²`
    by_cases hξ0 : ξ = 0
    · exact hzero fun p => by subst hξ0; simp [normF, zj, wNorm]
    obtain ⟨cξ, hcξ, ξ₁, rfl, hξ₁⟩ := dc_unit hξ0
    have hterm : ∀ x ∈ (Finset.univ : Finset (Site l)), derivCaps_bnd U K
        (fun p => (stateData' H0 E γ p).h *
          (‖(gj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) φ) j rev *ᵥ ξ₁) x‖ ^ 2) ^ 2)
        _ :=
      fun x _ => dc_mul hUo hK8 hh (dc_pow hUo hK8 (hnorm ξ₁ hξ₁ x) 2)
    have hsum := dc_sum hUo hK0.le Finset.univ (by rw [Finset.card_univ]; exact hcard) hterm
    have hρ2 : ‖ρ ^ 2‖ ≤ K ^ 0 := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), pow_zero]
      nlinarith
    have hall := dc_mul hUo hK8
      (dc_mul hUo hK8 (dc_const (U := U) (ρ ^ 2) hρ2 (by positivity)) hsum)
      (hinvB ξ₁ hξ₁ (-2) (by norm_num) le_rfl)
    refine hfin (by ring_nf; omega) (dc_congr hall fun p hp => ?_)
    rw [dc_normF_smul _ (hmass p) _ _ _ _ hcξ.ne', normF, dc_wNorm4 _ (hmass p),
      (hunit ξ₁ hξ₁).2.2.1 p]
    have e : ∀ x, ((stateData' H0 E γ p).mass x)⁻¹ *
        ‖zj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) φ) j rev ξ₁ x‖ ^ 4 =
        (stateData' H0 E γ p).h *
          (‖(gj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) φ) j rev *ᵥ ξ₁) x‖ ^ 2) ^ 2 := by
      intro x
      have hy0 := hypos p hp x
      have hh0 := dc_hpos (H0 := H0) (E := E) hγ p
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
        dc_zj_norm _ hh0 _ _ _ _ x hy0, RespData.mass]
      field_simp
    rw [Finset.sum_congr rfl fun x _ => e x]
    exact dc_eqF hρ0.ne' (hDpos ξ₁ hξ₁ p hp)
  · -- `A_j/B_{η,ξ}`
    by_cases hξ0 : ξ = 0
    · refine ⟨hzero fun p => ?_, hzero fun p => ?_⟩ <;> subst hξ0 <;> simp [normA]
    by_cases hη0 : η = 0
    · refine ⟨hzero fun p => ?_, hzero fun p => ?_⟩ <;> subst hη0 <;> simp [normA]
    obtain ⟨cξ, hcξ, ξ₁, rfl, hξ₁⟩ := dc_unit hξ0
    obtain ⟨cη, hcη, η₁, rfl, hη₁⟩ := dc_unit hη0
    have hterm : ∀ x ∈ (Finset.univ : Finset (Site l)), derivCaps_bnd U K
        (fun p => star (η₁ x) *
          (gj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) φ) j rev *ᵥ ξ₁) x)
        (0 + (j * (3 + 1) + (j + 3 + 1 + 1) + 1) + 1) := by
      intro x _
      have hc : ‖star (η₁ x)‖ ≤ K ^ 0 := by
        rw [norm_star, pow_zero]
        exact dc_unit_le hη₁ x
      exact dc_mul hUo hK8 (dc_const (U := U) _ hc (by positivity)) ((hunit ξ₁ hξ₁).2.2.2 x)
    have hsum := dc_sum hUo hK0.le Finset.univ (by rw [Finset.card_univ]; exact hcard) hterm
    have hfac := dc_mul hUo hK8
      (dc_mul hUo hK8 (dc_const (U := U) ρ hρ' (by positivity))
        (hinvB η₁ hη₁ (-(1 / 2)) (by norm_num) (by norm_num)))
      (hinvB ξ₁ hξ₁ (-(1 / 2)) (by norm_num) (by norm_num))
    have hall := dc_mul hUo hK8 (dc_clm hUo Complex.ofRealCLM dc_ofRealN hfac) hsum
    have hA : ∀ p ∈ U, normA (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev
        ((cη : ℂ) • η₁) ((cξ : ℂ) • ξ₁) = Complex.ofRealCLM
          ((ρ * (ρ * srcR (stateData' H0 E γ p) η₁ +
            ρ * κ₀ * Real.exp (-(1 / 100) * (p.2 - s))) ^ (-(1 / 2) : ℝ)) *
          (ρ * srcR (stateData' H0 E γ p) ξ₁ +
            ρ * κ₀ * Real.exp (-(1 / 100) * (p.2 - s))) ^ (-(1 / 2) : ℝ)) *
        ∑ x, star (η₁ x) *
          (gj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) φ) j rev *ᵥ ξ₁) x := by
      intro p hp
      rw [dc_normA_smul _ _ _ _ _ hcη hcξ, normA, (hunit ξ₁ hξ₁).2.2.1 p,
        (hunit η₁ hη₁).2.2.1 p, dc_eqA hρ0 (hDpos η₁ hη₁ p hp) (hDpos ξ₁ hξ₁ p hp)]
      rfl
    refine ⟨hfin (by ring_nf; omega) (dc_congr (dc_clm hUo Complex.reCLM dc_reN hall)
      fun p hp => ?_), hfin (by ring_nf; omega) (dc_congr (dc_clm hUo Complex.imCLM dc_imN hall)
      fun p hp => ?_)⟩
    · rw [hA p hp]
      rfl
    · rw [hA p hp]
      rfl

/-- Joint caps of the ratios `Y₀` and `Y_m` of (7.3) (with `α = e^{(s−f)/4}`, `f ≥ 0`) for
both orientations `z = R₀G'ξ`, `ẑ = R₀G'*ξ`, at a capped gapped point of `H₀ + diag Z`, for orders
`m ≤ M` and frozen weights `0 ≤ d ≤ D_w`, on the product ball of radius `c V^{−a₀}` with cap
`C V^{a₂}`, uniformly in `f`, `B` and `ξ`. -/
theorem derivCaps_ratios'' (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) (M : ℕ) (Dw H : ℝ)
    (hH : 0 < H) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a₂ C : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V →
      1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s →
      ∀ (f dm : ℝ) (m : ℕ) (B : Finset (Site l)) (ξ : Site l → ℂ), 0 ≤ f → 0 ≤ dm → dm ≤ Dw →
        m ≤ M →
        JointCap (fun p => ratioY0 (stateData' H0 E γ p) H (Real.exp ((p.2 - f) / 4)) B
          (probeZ (stateData' H0 E γ p) ξ)) Z s (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => ratioY0 (stateData' H0 E γ p) H (Real.exp ((p.2 - f) / 4)) B
          (probeZhat (stateData' H0 E γ p) ξ)) Z s (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => ratioYm (stateData' H0 E γ p) (Real.exp ((p.2 - f) / 4)) dm m B
          (probeZ (stateData' H0 E γ p) ξ)) Z s (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => ratioYm (stateData' H0 E γ p) (Real.exp ((p.2 - f) / 4)) dm m B
          (probeZhat (stateData' H0 E γ p) ξ)) Z s (c * V ^ (-a₀)) (C * V ^ a₂) := by
  obtain ⟨c, hc, a₀, bb, A, hbb, hA, HB⟩ :=
    dc_base q hq aH (max 1 (max Dw (1 / H))) (le_max_left _ _)
  refine ⟨c, hc, a₀, bb * ((20 * M + 700 : ℕ) : ℝ), A ^ (20 * M + 700), ?_⟩
  intro l _ H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap f dm m B ξ hf hdm0 hdmD hmM
  obtain ⟨hUo, hsub, hK8, hK6, hKA, htime, hG, hν, hy, hlow⟩ :=
    HB l H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap _ _ rfl rfl
  have hV0 : 0 < V := by linarith
  set K := A * V ^ bb with hKdef
  set U := Metric.ball (Z, s) (2 * (c * V ^ (-a₀))) with hUdef
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hV3 : V ≤ V ^ 3 := by simpa using pow_le_pow_right₀ hV (by norm_num : 1 ≤ 3)
  have hVK : V ≤ K := by nlinarith
  have hlV : (l : ℝ) ≤ V := dc_l_le hl
  have hcard : (Fintype.card (Site l) : ℝ) ≤ K := by rw [dc_card]; exact hl.trans hVK
  have hDw : Dw ≤ max 1 (max Dw (1 / H)) := (le_max_left _ _).trans (le_max_right _ _)
  have hHA : 1 / H ≤ max 1 (max Dw (1 / H)) := (le_max_right _ _).trans (le_max_right _ _)
  have hA1 : 1 ≤ max 1 (max Dw (1 / H)) := le_max_left _ _
  have hDwK : Dw * l ≤ K := by
    have hDw0 : 0 ≤ Dw := hdm0.trans hdmD
    calc Dw * l ≤ max 1 (max Dw (1 / H)) * V := mul_le_mul hDw hlV (Nat.cast_nonneg _)
          (by linarith)
      _ ≤ K := hKA
  have hHK : 1 / H ≤ K := by
    calc 1 / H ≤ max 1 (max Dw (1 / H)) := hHA
      _ ≤ max 1 (max Dw (1 / H)) * V := le_mul_of_one_le_right (by linarith) hV
      _ ≤ K := hKA
  have hfin : ∀ {F : (Site l → ℝ) × ℝ → ℝ} {k : ℕ}, k ≤ 20 * M + 700 →
      derivCaps_bnd U K F k → JointCap F Z s (c * V ^ (-a₀))
        (A ^ (20 * M + 700) * V ^ (bb * ((20 * M + 700 : ℕ) : ℝ))) := fun hk h =>
    dc_joint hUo (dc_mono hK1 h hk) hsub (le_of_eq (dc_KM hV0 _))
  have hzero : ∀ {F : (Site l → ℝ) × ℝ → ℝ}, (∀ p, F p = 0) → JointCap F Z s (c * V ^ (-a₀))
      (A ^ (20 * M + 700) * V ^ (bb * ((20 * M + 700 : ℕ) : ℝ))) := fun h =>
    hfin (Nat.zero_le _) (dc_congr (dc_const (U := U) (0 : ℝ) (by simp) (by simp))
      fun p _ => h p)
  have hhi := dc_hinv_bnd (H0 := H0) (E := E) hUo hK8 hγ hV hγV hsV hK6 htime
  have hyb : ∀ x, derivCaps_bnd U K (fun p => (stateData' H0 E γ p).y x) 1 :=
    fun x => dc_clm hUo Complex.imCLM dc_imN (hν x)
  have hypos : ∀ p ∈ U, ∀ x, 0 < (stateData' H0 E γ p).y x := fun p hp x =>
    lt_of_lt_of_le (by positivity) (hy p hp x)
  obtain ⟨δ, hδ, hρδ⟩ : ∃ δ : Site l → ℝ, (∀ x, 0 ≤ δ x ∧ δ x ≤ l) ∧
      ∀ (d : RespData l) x, rhoSet d B x = Real.sqrt d.h * δ x :=
    ⟨_, fun x => dc_dB B x, fun d x => dc_rhoSet d B x⟩
  set cψ := γ * Real.exp (-s / 2) * Real.exp ((s - f) / 4) with hcψ
  have hcψ0 : 0 < cψ := by positivity
  have hcψ1 : cψ ≤ 1 := by
    have h2 : Real.exp (-s / 2) * Real.exp ((s - f) / 4) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by linarith)
    calc cψ = γ * (Real.exp (-s / 2) * Real.exp ((s - f) / 4)) := by rw [hcψ]; ring
      _ ≤ 1 * 1 := mul_le_mul hγ1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hv : ∀ p : (Site l → ℝ) × ℝ, ∀ x, Real.exp ((p.2 - f) / 4) *
      rhoSet (stateData' H0 E γ p) B x = (cψ * δ x) * Real.exp (-(1 / 4) * (p.2 - s)) := by
    intro p x
    rw [hρδ, dc_sqrth hγ s p]
    have e : Real.exp ((p.2 - f) / 4) * Real.exp (-(1 / 2) * (p.2 - s)) =
        Real.exp ((s - f) / 4) * Real.exp (-(1 / 4) * (p.2 - s)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc Real.exp ((p.2 - f) / 4) *
          (γ * Real.exp (-s / 2) * Real.exp (-(1 / 2) * (p.2 - s)) * δ x) =
          γ * Real.exp (-s / 2) * δ x *
            (Real.exp ((p.2 - f) / 4) * Real.exp (-(1 / 2) * (p.2 - s))) := by ring
      _ = (cψ * δ x) * Real.exp (-(1 / 4) * (p.2 - s)) := by rw [e, hcψ]; ring
  have hexp := dc_expS hUo hK8 (k := -(1 / 4)) (by norm_num [abs_of_pos]) htime
  have hgv : ∀ x, derivCaps_bnd U K
      (fun p => (cψ * δ x) * Real.exp (-(1 / 4) * (p.2 - s))) (1 + 2 + 1) := by
    intro x
    have hc' : ‖cψ * δ x‖ ≤ K ^ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcψ0.le (hδ x).1), pow_one]
      calc cψ * δ x ≤ 1 * l := mul_le_mul hcψ1 (hδ x).2 (hδ x).1 zero_le_one
        _ ≤ K := by linarith
    exact dc_mul hUo hK8 (dc_const (U := U) _ hc' (by positivity)) hexp
  have hgw : ∀ x, derivCaps_bnd U K
      (fun p => (dm * (cψ * δ x)) * Real.exp (-(1 / 4) * (p.2 - s))) (1 + 2 + 1) := by
    intro x
    have hc' : ‖dm * (cψ * δ x)‖ ≤ K ^ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by have := (hδ x).1; positivity), pow_one]
      have h1 : cψ * δ x ≤ l := by
        calc cψ * δ x ≤ 1 * l := mul_le_mul hcψ1 (hδ x).2 (hδ x).1 zero_le_one
          _ = l := one_mul _
      calc dm * (cψ * δ x) ≤ Dw * l :=
            mul_le_mul hdmD h1 (mul_nonneg hcψ0.le (hδ x).1) (hdm0.trans hdmD)
        _ ≤ K := hDwK
    exact dc_mul hUo hK8 (dc_const (U := U) _ hc' (by positivity)) hexp
  have key : ∀ Mt : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ,
      (∀ x y, derivCaps_bnd U K (fun p => Mt p x y) 1) →
      (∀ ξ₁ : Site l → ℂ, ∑ x, ‖ξ₁ x‖ ^ 2 = 1 → ∀ p ∈ U,
        1 / K ≤ ∑ x, (rootField' H0 E γ p x).im * ‖(Mt p *ᵥ ξ₁) x‖ ^ 2) →
      JointCap (fun p => ratioY0 (stateData' H0 E γ p) H (Real.exp ((p.2 - f) / 4)) B
          (fun x => (((stateData' H0 E γ p).m * Real.sqrt ((stateData' H0 E γ p).h *
            (stateData' H0 E γ p).y x) : ℝ) : ℂ) * (Mt p *ᵥ ξ) x)) Z s (c * V ^ (-a₀))
          (A ^ (20 * M + 700) * V ^ (bb * ((20 * M + 700 : ℕ) : ℝ))) ∧
      JointCap (fun p => ratioYm (stateData' H0 E γ p) (Real.exp ((p.2 - f) / 4)) dm m B
          (fun x => (((stateData' H0 E γ p).m * Real.sqrt ((stateData' H0 E γ p).h *
            (stateData' H0 E γ p).y x) : ℝ) : ℂ) * (Mt p *ᵥ ξ) x)) Z s (c * V ^ (-a₀))
          (A ^ (20 * M + 700) * V ^ (bb * ((20 * M + 700 : ℕ) : ℝ))) := by
    intro Mt hMt hS
    by_cases hξ0 : ξ = 0
    · subst hξ0
      refine ⟨hzero fun p => ?_, hzero fun p => ?_⟩ <;> simp [ratioY0, ratioYm, sqSum]
    obtain ⟨cξ, hcξ, ξ₁, rfl, hξ₁⟩ := dc_unit hξ0
    have hsm : ∀ p : (Site l → ℝ) × ℝ,
        (fun x => (((stateData' H0 E γ p).m * Real.sqrt ((stateData' H0 E γ p).h *
          (stateData' H0 E γ p).y x) : ℝ) : ℂ) * (Mt p *ᵥ ((cξ : ℂ) • ξ₁)) x) =
        (cξ : ℂ) • (fun x => (((stateData' H0 E γ p).m * Real.sqrt ((stateData' H0 E γ p).h *
          (stateData' H0 E γ p).y x) : ℝ) : ℂ) * (Mt p *ᵥ ξ₁) x) := by
      intro p
      funext x
      simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hu : ∀ x, derivCaps_bnd U K (fun p => (Mt p *ᵥ ξ₁) x) 3 := by
      intro x
      refine dc_congr (dc_sum hUo hK0.le Finset.univ (by rw [Finset.card_univ]; exact hcard)
        fun y _ => dc_mul hUo hK8 (hMt x y) (dc_const (U := U) (ξ₁ y)
          (by rw [pow_zero]; exact dc_unit_le hξ₁ y) (by positivity))) fun p _ => rfl
    have hu2 : ∀ x, derivCaps_bnd U K (fun p => ‖(Mt p *ᵥ ξ₁) x‖ ^ 2)
        (3 + 3 + 1) := fun x =>
      dc_congr (dc_clm hUo Complex.reCLM dc_reN (dc_mul hUo hK8 (hu x)
        (dc_clm hUo _ dc_conjN (hu x)))) fun p _ => dc_normSq _
    have hu4 := fun x => dc_pow hUo hK8 (hu2 x) 2
    have hSb := dc_sum hUo hK0.le Finset.univ (by rw [Finset.card_univ]; exact hcard)
      fun x (_ : x ∈ Finset.univ) => dc_mul hUo hK8 (hyb x) (hu2 x)
    have hSinv := dc_rpow hUo hK8 hSb (r := -2) (by norm_num) le_rfl (μ := 1 / K)
      (by positivity) (by rw [div_le_one hK0]; exact hK1) (e := 1) (by simp)
      (hS ξ₁ hξ₁)
    have hSpos : ∀ p ∈ U, 0 < ∑ x, (stateData' H0 E γ p).y x * ‖(Mt p *ᵥ ξ₁) x‖ ^ 2 :=
      fun p hp => lt_of_lt_of_le (by positivity) (hS ξ₁ hξ₁ p hp)
    have hmpos : ∀ p : (Site l → ℝ) × ℝ, 0 < (stateData' H0 E γ p).m := fun p => by
      change 0 < 1 / γ
      positivity
    have hHc : ‖1 / H‖ ≤ K ^ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), pow_one]
      exact hHK
    constructor
    · have hterm : ∀ x ∈ (Finset.univ : Finset (Site l)), derivCaps_bnd U K
          (fun p => (1 + (((cψ * δ x) * Real.exp (-(1 / 4) * (p.2 - s))) ^ 30) ^ 4) *
            (‖(Mt p *ᵥ ξ₁) x‖ ^ 2) ^ 2) _ := fun x _ =>
        dc_mul hUo hK8 (dc_add hUo (by linarith)
          (dc_const (U := U) (1 : ℝ) (by simpa using one_le_pow₀ hK1) (by positivity))
          (dc_pow hUo hK8 (dc_pow hUo hK8 (hgv x) 30) 4)) (hu4 x)
      have hsum := dc_sum hUo hK0.le Finset.univ (by rw [Finset.card_univ]; exact hcard) hterm
      have hall := dc_mul hUo hK8 (dc_mul hUo hK8
        (dc_mul hUo hK8 (dc_const (U := U) (1 / H) hHc (by positivity)) hhi) hsum) hSinv
      refine hfin (by ring_nf; omega) (dc_congr hall fun p hp => ?_)
      rw [hsm p, dc_ratioY0_smul _ _ _ _ hcξ.ne', dc_ratioY0_eq _ (hmpos p) (dc_hpos hγ p)
        (hypos p hp) hH _ _ _ (hSpos p hp)]
      simp only [hv p]
    · have hterm : ∀ x ∈ (Finset.univ : Finset (Site l)), derivCaps_bnd U K
          (fun p => (((dm * (cψ * δ x)) * Real.exp (-(1 / 4) * (p.2 - s))) ^ m) ^ 4 *
            (‖(Mt p *ᵥ ξ₁) x‖ ^ 2) ^ 2) _ := fun x _ =>
        dc_mul hUo hK8 (dc_pow hUo hK8 (dc_pow hUo hK8 (hgw x) m) 4) (hu4 x)
      have hsum := dc_sum hUo hK0.le Finset.univ (by rw [Finset.card_univ]; exact hcard) hterm
      have hall := dc_mul hUo hK8 (dc_mul hUo hK8 hhi hsum) hSinv
      refine hfin (by ring_nf; omega) (dc_congr hall fun p hp => ?_)
      rw [hsm p, dc_ratioYm_smul _ _ _ _ _ hcξ.ne', dc_ratioYm_eq _ (hmpos p) (dc_hpos hγ p)
        (hypos p hp) _ _ _ _ _ (hSpos p hp)]
      have e : ∀ x, dm * Real.exp ((p.2 - f) / 4) * rhoSet (stateData' H0 E γ p) B x =
          (dm * (cψ * δ x)) * Real.exp (-(1 / 4) * (p.2 - s)) := fun x => by
        rw [mul_assoc, hv p x]
        ring
      simp only [e]
  have hGh : ∀ x y, derivCaps_bnd U K (fun p => (stateG' H0 E γ p)ᴴ x y) 1 := fun x y =>
    dc_congr (dc_clm hUo _ dc_conjN (hG y x)) fun p _ => rfl
  obtain ⟨k1, k2⟩ := key (stateG' H0 E γ) hG fun ξ₁ hξ₁ p hp => (hlow ξ₁ hξ₁ p hp).2.1
  obtain ⟨k3, k4⟩ := key (fun p => (stateG' H0 E γ p)ᴴ) hGh
    fun ξ₁ hξ₁ p hp => (hlow ξ₁ hξ₁ p hp).2.2
  exact ⟨k1, k3, k2, k4⟩

end Anderson2D.Flow
