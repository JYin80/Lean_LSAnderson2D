module

public import AndersonEdge.Gs.Compact

/-!
# Lemma 14 at mesh zero and the dilated optimizer

The form in which the lattice statement and the lower bound (5.4) [pt:lower] use the optimizers.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace AndersonEdge

/-! ### Dilations of the class of (5.3) [pt:action] -/

/-- The change of variables `x ↦ a x` in the plane. -/
private lemma lemma14_integral_smul (F : ℝ × ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ x, F (a • x) = (a ^ 2)⁻¹ * ∫ x, F x := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [Measure.integral_comp_smul, Module.finrank_prod, Module.finrank_self, smul_eq_mul,
    abs_of_pos (by positivity)]

/-- The integrals of the powers of the norm of `c f(a ·)`. -/
private lemma lemma14_integral_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (c : ℝ) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∫ x, ‖c • f (a • x)‖ ^ k = |c| ^ k * (a ^ 2)⁻¹ * ∫ x, ‖f x‖ ^ k := by
  simp only [norm_smul, mul_pow, Real.norm_eq_abs]
  rw [integral_const_mul, lemma14_integral_smul (fun y => ‖f y‖ ^ k) ha, mul_assoc]

/-- The kinetic energy of the gradient `(c f₁(a ·), c f₂(a ·))`. -/
private lemma lemma14_cKin_smul {𝕜 : Type*} [RCLike 𝕜] (f₁ f₂ : ℝ × ℝ → 𝕜) (c : ℝ) {a : ℝ}
    (ha : 0 < a) :
    cKin (fun x => c • f₁ (a • x)) (fun x => c • f₂ (a • x)) =
      c ^ 2 * (a ^ 2)⁻¹ * cKin f₁ f₂ := by
  simp only [cKin, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_add]
  rw [integral_const_mul, lemma14_integral_smul (fun y => ‖f₁ y‖ ^ 2 + ‖f₂ y‖ ^ 2) ha, mul_assoc]

/-- The function `c f(a ·)` is in `H¹` with gradient `c a (∇f)(a ·)`. -/
private lemma lemma14_memH_dilate {𝕜 : Type*} [RCLike 𝕜] {f f₁ f₂ : ℝ × ℝ → 𝕜}
    (h : MemH f f₁ f₂) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    MemH (fun x => c • f (a • x)) (fun x => (c * a) • f₁ (a • x))
      (fun x => (c * a) • f₂ (a • x)) := by
  have hd := memH_dilate h ha
  refine memH_congr (memH_add_smul hd hd ((c : 𝕜) - 1)) ?_ ?_ ?_ <;>
  · refine Eventually.of_forall fun x => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_mul]
    ring

/-! ### The limits of the integrals -/

/-- In Lemma 14 [pt:compact] at mesh zero, the mass, the level and the quotient determine the limits
of the kinetic and quartic integrals. -/
private lemma lemma14_limits {τ m G F : ℕ → ℝ} {τ' κ : ℝ} (hτ' : 0 < τ') (hκ : 0 < κ)
    (hτ : Tendsto τ atTop (𝓝 τ')) (hm : Tendsto m atTop (𝓝 1))
    (hA : Tendsto (fun n => (τ n + G n) ^ 2 / (2 * F n)) atTop (𝓝 (2 * τ' / κ)))
    (hG : ∀ n, 0 ≤ G n) (hF : ∀ n, 0 ≤ F n) (hgn : ∀ n, F n ≤ κ * (m n * G n)) :
    Tendsto G atTop (𝓝 τ') ∧ Tendsto F atTop (𝓝 (κ * τ')) := by
  set Q : ℕ → ℝ := fun n => (τ n + G n) ^ 2 / (2 * F n) with hQ
  set ε : ℕ → ℝ := fun n => Q n * κ * m n / (2 * τ n) - 1 with hε
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h1 := (((hA.mul_const κ).mul hm).div (hτ.const_mul 2) (by positivity)).sub_const 1
    have h2 : 2 * τ' / κ * κ * 1 / (2 * τ') - 1 = 0 := by
      field_simp
      ring
    rwa [h2] at h1
  have hev : ∀ᶠ n in atTop, 0 < Q n ∧ 0 < τ n ∧ 0 < m n ∧ ε n ≤ 1 := by
    have h0 : (0 : ℝ) < 2 * τ' / κ := by positivity
    exact (hA.eventually (lt_mem_nhds h0)).and ((hτ.eventually (lt_mem_nhds hτ')).and
      ((hm.eventually (lt_mem_nhds one_pos)).and (hε0.eventually (ge_mem_nhds one_pos))))
  have key : ∀ᶠ n in atTop, 0 < F n ∧ (G n - τ n) ^ 2 ≤ 24 * τ n ^ 2 * ε n := by
    filter_upwards [hev] with n ⟨q0, t0, m0, e1⟩
    have F0 : 0 < F n := by
      refine (hF n).lt_of_ne fun h => ?_
      simp [hQ, ← h] at q0
    have G0 : 0 < G n := by
      refine (hG n).lt_of_ne fun h => ?_
      have := hgn n
      rw [← h, mul_zero, mul_zero] at this
      exact absurd this (not_le.2 F0)
    have h1 : Q n * (2 * F n) = (τ n + G n) ^ 2 := div_mul_cancel₀ _ (by positivity)
    have h2 : 4 * τ n * G n * (1 + ε n) = Q n * (2 * (κ * (m n * G n))) := by
      simp only [hε]
      field_simp
      ring
    have h3 : (G n - τ n) ^ 2 ≤ 4 * τ n * G n * ε n := by
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hgn n) zero_le_two) q0.le
      rw [h1, ← h2] at this
      linear_combination this
    have e0 : 0 ≤ ε n := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h3) (by positivity)
    have h4 : G n ≤ 6 * τ n := by
      by_contra hcon
      have h5 : 4 * τ n * G n * ε n ≤ 4 * τ n * G n :=
        mul_le_of_le_one_right (by positivity) e1
      nlinarith [mul_pos G0 (sub_pos.2 (not_le.1 hcon))]
    refine ⟨F0, h3.trans ?_⟩
    have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4 * τ n * ε n)
    linear_combination this
  have hGτ : Tendsto (fun n => G n - τ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => √(24 * τ n ^ 2 * ε n)) atTop (𝓝 0) := by
      simpa using (((hτ.pow 2).const_mul 24).mul hε0).sqrt
    exact squeeze_zero_norm' (key.mono fun n hn => Real.abs_le_sqrt hn.2) h1
  have hGl : Tendsto G atTop (𝓝 τ') := by
    simpa using hGτ.add hτ
  refine ⟨hGl, ?_⟩
  have h1 := ((hτ.add hGl).pow 2).div (hA.const_mul 2) (by positivity)
  have h2 : (τ' + τ') ^ 2 / (2 * (2 * τ' / κ)) = κ * τ' := by
    field_simp
    ring
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [hev, key] with n hn hk
  have F0 := hk.1
  have h3 : Q n * (2 * F n) = (τ n + G n) ^ 2 := div_mul_cancel₀ _ (by positivity)
  change (τ n + G n) ^ 2 / (2 * Q n) = F n
  rw [div_eq_iff (mul_ne_zero two_ne_zero hn.1.ne'), ← h3]
  ring

/-- The `L²` error after a factor `t` close to one, for the convergence in Lemma 14
[pt:compact]. -/
private lemma lemma14_sq_le {𝕜 : Type*} [RCLike 𝕜] {v g : ℝ × ℝ → 𝕜} (hv : MemLp v 2)
    (hg : MemLp g 2) (t : ℝ) :
    ∫ x, ‖t • v x - g x‖ ^ 2 ≤
      2 * (∫ x, ‖v x - g x‖ ^ 2) + 2 * (t - 1) ^ 2 * ∫ x, ‖v x‖ ^ 2 := by
  have i1 : Integrable fun x => ‖v x - g x‖ ^ 2 :=
    (hv.sub hg).integrable_norm_pow two_ne_zero
  have i2 : Integrable fun x => ‖v x‖ ^ 2 := hv.integrable_norm_pow two_ne_zero
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _)
    (i2.const_mul _)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
    ((i1.const_mul _).add (i2.const_mul _)) (Eventually.of_forall fun x => ?_)
  have e : t • v x - g x = (v x - g x) + (t - 1) • v x := by
    rw [sub_smul, one_smul]
    abel
  have h1 : ‖t • v x - g x‖ ≤ ‖v x - g x‖ + |t - 1| * ‖v x‖ := by
    rw [e, ← Real.norm_eq_abs, ← norm_smul]
    exact norm_add_le _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (add_sq_le.trans_eq ?_)
  rw [mul_pow, sq_abs]
  ring

/-! ### Lemma 14 and the dilated optimizer -/

/-- Lemma 14 [pt:compact] at mesh zero: if the masses tend to one, `τ n → τ' > 0` and the quotients
(5.3) [pt:action] tend to their infimum `2τ'/κ_GN`, then up to translations a subsequence converges
in `H¹` to `√τ' g(√τ' ·)` with an optimizer `g`. -/
theorem lemma14_zero {τ : ℕ → ℝ} {τ' : ℝ} (hτ' : 0 < τ') (hτ : Tendsto τ atTop (𝓝 τ'))
    {f f₁ f₂ : ℕ → ℝ × ℝ → ℂ} (h : ∀ n, MemH (f n) (f₁ n) (f₂ n))
    (hm : Tendsto (fun n => cMass (f n)) atTop (𝓝 1))
    (hA : Tendsto (fun n => cAction (τ n) (f n) (f₁ n) (f₂ n)) atTop (𝓝 (2 * τ' / gnConst))) :
    ∃ (k : ℕ → ℕ) (z : ℕ → ℝ × ℝ) (g g₁ g₂ : ℝ × ℝ → ℂ), StrictMono k ∧ IsOptimizer g g₁ g₂ ∧
      Tendsto (fun n => cMass fun x =>
        f (k n) (x + z n) - Real.sqrt τ' • g (Real.sqrt τ' • x)) atTop (𝓝 0) ∧
      Tendsto (fun n => cKin (fun x => f₁ (k n) (x + z n) - τ' • g₁ (Real.sqrt τ' • x))
        fun x => f₂ (k n) (x + z n) - τ' • g₂ (Real.sqrt τ' • x)) atTop (𝓝 0) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have κ0 := gnConst_pos
  obtain ⟨hG, hF⟩ := lemma14_limits (G := fun n => cKin (f₁ n) (f₂ n))
    (F := fun n => cQuart (f n)) hτ' κ0 hτ hm hA
    (fun n => integral_nonneg fun _ => by positivity)
    (fun n => integral_nonneg fun _ => by positivity) fun n => (gn_memH (h n)).2
  -- the dilated and normalized sequence, from an index where the mass is positive
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hm.eventually (lt_mem_nhds one_pos))
  set s := Real.sqrt τ' with hs
  have s0 : 0 < s := Real.sqrt_pos.2 hτ'
  have s2 : s ^ 2 = τ' := Real.sq_sqrt hτ'.le
  set M : ℕ → ℝ := fun j => cMass (f (j + N)) with hM
  have M0 : ∀ j, 0 < M j := fun j => hN _ (Nat.le_add_left N j)
  have r0 : ∀ j, 0 < √(M j) := fun j => Real.sqrt_pos.2 (M0 j)
  have r2 : ∀ j, √(M j) ^ 2 = M j := fun j => Real.sq_sqrt (M0 j).le
  set c : ℕ → ℝ := fun j => (s * √(M j))⁻¹ with hc
  have c0 : ∀ j, 0 < c j := fun j => inv_pos.2 (mul_pos s0 (r0 j))
  have c2 : ∀ j, c j ^ 2 = (τ' * M j)⁻¹ := fun j => by
    simp only [hc]
    rw [inv_pow, mul_pow, s2, r2]
  set u : ℕ → ℝ × ℝ → ℂ := fun j y => c j • f (j + N) (s⁻¹ • y) with hu
  set u₁ : ℕ → ℝ × ℝ → ℂ := fun j y => (c j * s⁻¹) • f₁ (j + N) (s⁻¹ • y) with hu1
  set u₂ : ℕ → ℝ × ℝ → ℂ := fun j y => (c j * s⁻¹) • f₂ (j + N) (s⁻¹ • y) with hu2
  have huH : ∀ j, MemH (u j) (u₁ j) (u₂ j) := fun j =>
    lemma14_memH_dilate (h (j + N)) (c j) (inv_pos.2 s0)
  have hum : ∀ j, cMass (u j) = 1 := fun j => by
    have e := lemma14_integral_pow (f (j + N)) (c j) (inv_pos.2 s0) 2
    change ∫ x, ‖c j • f (j + N) (s⁻¹ • x)‖ ^ 2 = 1
    rw [e, abs_of_pos (c0 j), c2, inv_pow, inv_inv, s2]
    change (τ' * M j)⁻¹ * τ' * M j = 1
    have := M0 j
    field_simp
  have huk : ∀ j, cKin (u₁ j) (u₂ j) = cKin (f₁ (j + N)) (f₂ (j + N)) / (τ' * M j) := fun j => by
    refine (lemma14_cKin_smul (f₁ (j + N)) (f₂ (j + N)) (c j * s⁻¹) (inv_pos.2 s0)).trans ?_
    have e : (c j * s⁻¹) ^ 2 * (s⁻¹ ^ 2)⁻¹ = c j ^ 2 := by
      field_simp
    rw [e, c2, inv_mul_eq_div]
  have huq : ∀ j, cQuart (u j) = cQuart (f (j + N)) / (τ' * M j ^ 2) := fun j => by
    have e := lemma14_integral_pow (f (j + N)) (c j) (inv_pos.2 s0) 4
    change ∫ x, ‖c j • f (j + N) (s⁻¹ • x)‖ ^ 4 = _
    rw [e, abs_of_pos (c0 j), show c j ^ 4 = (c j ^ 2) ^ 2 by ring, c2, inv_pow s, inv_inv, s2]
    change ((τ' * M j)⁻¹) ^ 2 * τ' * cQuart (f (j + N)) = _
    have := M0 j
    field_simp
  have hMlim : Tendsto M atTop (𝓝 1) := hm.comp (tendsto_add_atTop_nat N)
  have hGlim : Tendsto (fun j => cKin (u₁ j) (u₂ j)) atTop (𝓝 1) := by
    have h1 := (hG.comp (tendsto_add_atTop_nat N)).div (hMlim.const_mul τ') (by positivity)
    rw [mul_one, div_self hτ'.ne'] at h1
    exact h1.congr fun j => (huk j).symm
  have hFlim : Tendsto (fun j => cQuart (u j)) atTop (𝓝 gnConst) := by
    have h1 := (hF.comp (tendsto_add_atTop_nat N)).div ((hMlim.pow 2).const_mul τ')
      (by positivity)
    rw [one_pow, mul_one, mul_div_cancel_right₀ _ hτ'.ne'] at h1
    exact h1.congr fun j => (huq j).symm
  obtain ⟨k, z, g, g₁, g₂, hk, hg, hlm, hlk⟩ := compactness huH hum hGlim hFlim
  refine ⟨fun n => k n + N, fun n => s⁻¹ • z n, g, g₁, g₂,
    fun a b hab => Nat.add_lt_add_right (hk hab) N, hg, ?_⟩
  -- return to the original variables
  have hkt := hk.tendsto_atTop
  have ht : Tendsto (fun n => √(M (k n)) - 1) atTop (𝓝 0) := by
    simpa using ((hMlim.comp hkt).sqrt).sub_const 1
  have ht2 : Tendsto (fun n => 2 * (√(M (k n)) - 1) ^ 2) atTop (𝓝 0) := by
    simpa using (ht.pow 2).const_mul 2
  have hT := fun n => memH_translate (huH (k n)) (z n)
  have hy : ∀ (n : ℕ) (x : ℝ × ℝ), s⁻¹ • (s • x + z n) = x + s⁻¹ • z n := fun n x => by
    rw [smul_add, inv_smul_smul₀ s0.ne']
  have hsc : ∀ j, s * (√(M j) * c j) = 1 := fun j => by
    rw [← mul_assoc]
    exact mul_inv_cancel₀ (mul_pos s0 (r0 j)).ne'
  constructor
  · set d : ℕ → ℝ × ℝ → ℂ := fun n y => √(M (k n)) • u (k n) (y + z n) - g y with hd
    have e : ∀ n, (cMass fun x => f (k n + N) (x + s⁻¹ • z n) - s • g (s • x)) =
        cMass (d n) := fun n => by
      have e1 : (fun x => f (k n + N) (x + s⁻¹ • z n) - s • g (s • x)) =
          fun x => s • d n (s • x) := by
        funext x
        simp only [hd, hu, hy, smul_sub, smul_smul]
        rw [hsc, one_smul]
      rw [e1]
      change ∫ x, ‖s • d n (s • x)‖ ^ 2 = _
      rw [lemma14_integral_pow (d n) s s0 2, sq_abs, mul_inv_cancel₀ (pow_ne_zero 2 s0.ne'),
        one_mul]
      rfl
    have hb : ∀ n, cMass (d n) ≤
        2 * (cMass fun x => u (k n) (x + z n) - g x) + 2 * (√(M (k n)) - 1) ^ 2 := fun n => by
      have h1 := lemma14_sq_le (hT n).1 hg.1.1 (√(M (k n)))
      have h2 : ∫ x, ‖u (k n) (x + z n)‖ ^ 2 = 1 :=
        (integral_add_right_eq_self (fun x => ‖u (k n) x‖ ^ 2) (z n)).trans (hum (k n))
      rw [h2, mul_one] at h1
      exact h1
    have hlim := (hlm.const_mul 2).add ht2
    rw [mul_zero, add_zero] at hlim
    exact squeeze_zero (fun n => integral_nonneg fun _ => by positivity)
      (fun n => (e n).le.trans (hb n)) hlim
  · set d₁ : ℕ → ℝ × ℝ → ℂ := fun n y => √(M (k n)) • u₁ (k n) (y + z n) - g₁ y with hd1
    set d₂ : ℕ → ℝ × ℝ → ℂ := fun n y => √(M (k n)) • u₂ (k n) (y + z n) - g₂ y with hd2
    have hsc1 : ∀ j, τ' * (√(M j) * (c j * s⁻¹)) = 1 := fun j => by
      have e : τ' * (√(M j) * (c j * s⁻¹)) = s * (√(M j) * c j) := by
        rw [← s2]
        field_simp
      rw [e, hsc]
    have e : ∀ n, cKin (fun x => f₁ (k n + N) (x + s⁻¹ • z n) - τ' • g₁ (s • x))
        (fun x => f₂ (k n + N) (x + s⁻¹ • z n) - τ' • g₂ (s • x)) =
        τ' * cKin (d₁ n) (d₂ n) := fun n => by
      have e1 : (fun x => f₁ (k n + N) (x + s⁻¹ • z n) - τ' • g₁ (s • x)) =
          fun x => τ' • d₁ n (s • x) := by
        funext x
        simp only [hd1, hu1, hy, smul_sub, smul_smul]
        rw [hsc1, one_smul]
      have e2 : (fun x => f₂ (k n + N) (x + s⁻¹ • z n) - τ' • g₂ (s • x)) =
          fun x => τ' • d₂ n (s • x) := by
        funext x
        simp only [hd2, hu2, hy, smul_sub, smul_smul]
        rw [hsc1, one_smul]
      rw [e1, e2, lemma14_cKin_smul (d₁ n) (d₂ n) τ' s0, s2, sq,
        mul_inv_cancel_right₀ hτ'.ne']
    have hb : ∀ n, cKin (d₁ n) (d₂ n) ≤
        2 * (cKin (fun x => u₁ (k n) (x + z n) - g₁ x) fun x => u₂ (k n) (x + z n) - g₂ x) +
          2 * (√(M (k n)) - 1) ^ 2 * cKin (u₁ (k n)) (u₂ (k n)) := fun n => by
      have a1 : MemLp (fun x => u₁ (k n) (x + z n)) 2 := (hT n).2.1
      have a2 : MemLp (fun x => u₂ (k n) (x + z n)) 2 := (hT n).2.2.1
      have i : ∀ v : ℝ × ℝ → ℂ, MemLp v 2 → Integrable fun x => ‖v x‖ ^ 2 := fun v hv =>
        hv.integrable_norm_pow two_ne_zero
      have md : ∀ {v w : ℝ × ℝ → ℂ}, MemLp v 2 → MemLp w 2 →
          MemLp (fun x => √(M (k n)) • v x - w x) 2 := fun hv hw =>
        (MemLp.const_smul hv (√(M (k n)))).sub hw
      have h1 := lemma14_sq_le a1 hg.1.2.1 (√(M (k n)))
      have h2 := lemma14_sq_le a2 hg.1.2.2.1 (√(M (k n)))
      have k0 : cKin (u₁ (k n)) (u₂ (k n)) =
          (∫ x, ‖u₁ (k n) (x + z n)‖ ^ 2) + ∫ x, ‖u₂ (k n) (x + z n)‖ ^ 2 := by
        rw [← integral_add (i _ a1) (i _ a2)]
        exact (integral_add_right_eq_self
          (fun x => ‖u₁ (k n) x‖ ^ 2 + ‖u₂ (k n) x‖ ^ 2) (z n)).symm
      have k1 : cKin (d₁ n) (d₂ n) = (∫ x, ‖d₁ n x‖ ^ 2) + ∫ x, ‖d₂ n x‖ ^ 2 :=
        integral_add (i _ (md a1 hg.1.2.1)) (i _ (md a2 hg.1.2.2.1))
      have k2 : (cKin (fun x => u₁ (k n) (x + z n) - g₁ x) fun x => u₂ (k n) (x + z n) - g₂ x) =
          (∫ x, ‖u₁ (k n) (x + z n) - g₁ x‖ ^ 2) + ∫ x, ‖u₂ (k n) (x + z n) - g₂ x‖ ^ 2 :=
        integral_add (i _ (a1.sub hg.1.2.1)) (i _ (a2.sub hg.1.2.2.1))
      rw [k0, k1, k2]
      exact (add_le_add h1 h2).trans_eq (by ring)
    have hlim := ((hlk.const_mul 2).add (ht2.mul (hGlim.comp hkt))).const_mul τ'
    rw [mul_zero, zero_mul, add_zero, mul_zero] at hlim
    exact squeeze_zero (fun n => integral_nonneg fun _ => by positivity)
      (fun n => (e n).le.trans (mul_le_mul_of_nonneg_left (hb n) hτ'.le)) hlim

/-- The dilated optimizer has mass one, kinetic energy `τ` and quartic integral `τ κ_GN`; it is the
minimizer of (5.3) [pt:action] at `h = 0` for every `τ > 0`. -/
theorem optimizer_dilate {τ : ℝ} (hτ : 0 < τ) {w w₁ w₂ : ℝ × ℝ → ℝ} (h : IsOptimizer w w₁ w₂) :
    MemH (fun x => Real.sqrt τ * w (Real.sqrt τ • x)) (fun x => τ * w₁ (Real.sqrt τ • x))
        (fun x => τ * w₂ (Real.sqrt τ • x)) ∧
      cMass (fun x => Real.sqrt τ * w (Real.sqrt τ • x)) = 1 ∧
      cKin (fun x => τ * w₁ (Real.sqrt τ • x)) (fun x => τ * w₂ (Real.sqrt τ • x)) = τ ∧
      cQuart (fun x => Real.sqrt τ * w (Real.sqrt τ • x)) = τ * gnConst := by
  obtain ⟨hw, hm, hk, hq⟩ := h
  have s0 : 0 < √τ := Real.sqrt_pos.2 hτ
  have s2 : √τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hp : ∀ k : ℕ, ∫ x, ‖√τ * w (√τ • x)‖ ^ k = √τ ^ k * τ⁻¹ * ∫ x, ‖w x‖ ^ k := fun k => by
    have e := lemma14_integral_pow w (√τ) s0 k
    rw [abs_of_pos s0, s2] at e
    exact e
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd := lemma14_memH_dilate hw (√τ) s0
    rw [Real.mul_self_sqrt hτ.le] at hd
    exact hd
  · change ∫ x, ‖√τ * w (√τ • x)‖ ^ 2 = 1
    change ∫ x, ‖w x‖ ^ 2 = 1 at hm
    rw [hp, hm, s2, mul_inv_cancel₀ hτ.ne', one_mul]
  · have e := lemma14_cKin_smul w₁ w₂ τ s0
    rw [s2, hk, mul_one, sq, mul_inv_cancel_right₀ hτ.ne'] at e
    exact e
  · change ∫ x, ‖√τ * w (√τ • x)‖ ^ 4 = τ * gnConst
    change ∫ x, ‖w x‖ ^ 4 = gnConst at hq
    rw [hp, hq, show √τ ^ 4 = (√τ ^ 2) ^ 2 by ring, s2, sq τ, mul_inv_cancel_right₀ hτ.ne']

/-- The second derivative of `s v(s ·)` in one direction, for the dilated Euler equation of
Lemma 14 [pt:compact]. -/
private lemma lemma14_dd_dilate {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 2 v) (s : ℝ) (e x : ℝ × ℝ) :
    dd (fun y => s * v (s • y)) e x = s ^ 3 * dd v e (s • x) := by
  have hv0 : Differentiable ℝ v := hv.differentiable two_ne_zero
  have hv1 : Differentiable ℝ (fderiv ℝ v) :=
    (hv.fderiv_right (m := 1) (by rw [one_add_one_eq_two])).differentiable one_ne_zero
  have d1 : fderiv ℝ (fun y => s * v (s • y)) = fun y => (s * s) • fderiv ℝ v (s • y) := by
    funext y
    rw [fderiv_const_mul (a := fun y => v (s • y))
      ((hv0 _).comp y (differentiableAt_id.const_smul s)), fderiv_comp_smul, smul_smul]
  have d2 : fderiv ℝ (fun y => (s * s) • fderiv ℝ v (s • y)) x =
      (s * s) • s • fderiv ℝ (fderiv ℝ v) (s • x) := by
    rw [fderiv_fun_const_smul (f := fun y => fderiv ℝ v (s • y))
      ((hv1 _).comp x (differentiableAt_id.const_smul s)), fderiv_comp_smul]
  simp only [dd, iteratedFDeriv_two_apply, d1, d2, smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The Euler equation of the dilated optimizer. -/
theorem euler_dilate {τ : ℝ} (hτ : 0 < τ) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (he : ∀ x, -(dd v (1, 0) x + dd v (0, 1) x) + v x = 2 / gnConst * v x ^ 3) (x : ℝ × ℝ) :
    -(dd (fun y => Real.sqrt τ * v (Real.sqrt τ • y)) (1, 0) x +
          dd (fun y => Real.sqrt τ * v (Real.sqrt τ • y)) (0, 1) x) +
        τ * (Real.sqrt τ * v (Real.sqrt τ • x)) =
      2 / gnConst * (Real.sqrt τ * v (Real.sqrt τ • x)) ^ 3 := by
  have s2 : √τ ^ 2 = τ := Real.sq_sqrt hτ.le
  rw [lemma14_dd_dilate hv, lemma14_dd_dilate hv]
  linear_combination √τ ^ 3 * he (√τ • x) - √τ * v (√τ • x) * s2

end AndersonEdge
