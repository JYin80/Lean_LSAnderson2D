module

public import Anderson2D.Stage.PairTestsDetect

/-!
# Two independent samples in the pair tests

The sampling step of §14.9, after (14.20) [wa:detect]. A test vector `x` in the unit ball of
`‖·‖_{4/3,c}` is replaced by the average of `m` independent draws from a comparison law with mean
`x` and second moment `diag(g_x)`. The comparison law is absolutely continuous with respect to a
prior that depends only on the designated rectangle, with relative entropy at most a constant times
`m`. The file contains the laws, the bounds of `g_x` in `L¹(c)` and `L²(c)`, the squared error of
the bilinear form on two independent lists, and the lower bound of the prior probability that a
fixed list detects half of the value with a controlled bracket.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-! ### Finite laws -/

section Law

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- The weight of `m` independent draws from the weights `p`. -/
def pair_pi (p : ι → ℝ) (m : ℕ) (w : Fin m → ι) : ℝ := ∏ i, p (w i)

omit [Fintype ι] in
/-- The product weight is nonnegative. -/
theorem pair_pi_nonneg {p : ι → ℝ} (hp : ∀ a, 0 ≤ p a) (w : Fin m → ι) : 0 ≤ pair_pi p m w :=
  Finset.prod_nonneg fun i _ => hp (w i)

private theorem pair_pi_gen {R : Type*} [CommRing R] (p : ι → R) (h : Fin m → ι → R) :
    ∑ w : Fin m → ι, (∏ i, p (w i)) * ∏ i, h i (w i) = ∏ i, ∑ a, p a * h i a := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun w _ => Finset.prod_mul_distrib.symm

private theorem pair_pi_gen_coord {R : Type*} [CommRing R] {p : ι → R} (hp : ∑ a, p a = 1)
    (i : Fin m) (f : ι → R) :
    ∑ w : Fin m → ι, (∏ i, p (w i)) * f (w i) = ∑ a, p a * f a := by
  classical
  have h := pair_pi_gen p (fun k a => if k = i then f a else 1)
  have e1 : ∀ w : Fin m → ι, ∏ k, (if k = i then f (w k) else 1) = f (w i) := fun w => by
    rw [Finset.prod_ite_eq' Finset.univ i (fun k => f (w k))]; simp
  have e2 : ∏ k : Fin m, ∑ a, p a * (if k = i then f a else 1) = ∑ a, p a * f a := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hk; simp [hk, hp]
    · simp
  simp only [e1] at h
  rw [h, e2]

private theorem pair_pi_gen_two {R : Type*} [CommRing R] {p : ι → R} (hp : ∑ a, p a = 1)
    {i j : Fin m} (hij : i ≠ j) (f g : ι → R) :
    ∑ w : Fin m → ι, (∏ i, p (w i)) * (f (w i) * g (w j)) =
      (∑ a, p a * f a) * ∑ a, p a * g a := by
  classical
  have h := pair_pi_gen p (fun k a => (if k = i then f a else 1) * (if k = j then g a else 1))
  have e1 : ∀ w : Fin m → ι, ∏ k, ((if k = i then f (w k) else 1) *
      (if k = j then g (w k) else 1)) = f (w i) * g (w j) := fun w => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun k => f (w k)),
      Finset.prod_ite_eq' Finset.univ j (fun k => g (w k))]; simp
  have e2 : ∏ k : Fin m, ∑ a, p a * ((if k = i then f a else 1) * (if k = j then g a else 1)) =
      (∑ a, p a * f a) * ∑ a, p a * g a := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.prod_eq_one]
    · simp [hij, hij.symm]
    · intro k hk
      have h1 := (Finset.mem_erase.1 hk).1
      have h2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
      simp [h1, h2, hp]
  simp only [e1] at h
  rw [h, e2]

/-- The product law has total mass one. -/
theorem pair_pi_sum {p : ι → ℝ} (hp : ∑ a, p a = 1) : ∑ w, pair_pi p m w = 1 := by
  have h := pair_pi_gen (m := m) p (fun _ _ => 1)
  simpa [pair_pi, hp] using h

/-- The mean of a function of one draw. -/
theorem pair_pi_coord {p : ι → ℝ} (hp : ∑ a, p a = 1) (i : Fin m) (f : ι → ℝ) :
    ∑ w, pair_pi p m w * f (w i) = ∑ a, p a * f a :=
  pair_pi_gen_coord hp i f

/-- The second moment of the average of `m` independent draws of `f` with mean `μ`:
`E|m⁻¹Σf(w_i)|² = m⁻¹E|f|² + (1 − m⁻¹)|μ|²`. -/
theorem pair_second_moment {p : ι → ℝ} (hp : ∑ a, p a = 1) (hm : 0 < m) {f : ι → ℂ} {μ : ℂ}
    (hμ : ∑ a, (p a : ℂ) * f a = μ) :
    ∑ w, pair_pi p m w * ‖(m : ℂ)⁻¹ * ∑ i, f (w i)‖ ^ 2 =
      (m : ℝ)⁻¹ * (∑ a, p a * ‖f a‖ ^ 2) + (1 - (m : ℝ)⁻¹) * ‖μ‖ ^ 2 := by
  classical
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hpC : ∑ a, (p a : ℂ) = 1 := by rw [← Complex.ofReal_sum, hp, Complex.ofReal_one]
  have hμ' : ∑ a, (p a : ℂ) * star (f a) = star μ := by
    rw [← hμ, star_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  have key : ∑ w : Fin m → ι, (∏ i, (p (w i) : ℂ)) *
      ((∑ i, f (w i)) * star (∑ i, f (w i))) =
      m * (∑ a, (p a : ℂ) * (f a * star (f a))) + (m * (m - 1)) * (μ * star μ) := by
    have e1 : ∀ w : Fin m → ι, (∏ i, (p (w i) : ℂ)) * ((∑ i, f (w i)) * star (∑ i, f (w i))) =
        ∑ i, ∑ j, (∏ i, (p (w i) : ℂ)) * (f (w i) * star (f (w j))) := fun w => by
      rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ i : Fin m, ∑ w : Fin m → ι, ∑ j, (∏ i, (p (w i) : ℂ)) * (f (w i) * star (f (w j))) =
        (∑ a, (p a : ℂ) * (f a * star (f a))) + (m - 1) * (μ * star μ) := fun i => by
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · exact pair_pi_gen_coord hpC i (fun a => f a * star (f a))
      · rw [Finset.sum_congr rfl fun j hj => (pair_pi_gen_two hpC (Finset.mem_erase.1 hj).1.symm f
          (fun a => star (f a))), Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, hμ, hμ', nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
    simp only [e2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsq : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
  simp only [hsq] at key
  have key' : ∑ w : Fin m → ι, pair_pi p m w * ‖∑ i, f (w i)‖ ^ 2 =
      m * (∑ a, p a * ‖f a‖ ^ 2) + (m * (m - 1)) * ‖μ‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [pair_pi]
    push_cast at key ⊢
    exact key
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have e3 : ∀ w : Fin m → ι, pair_pi p m w * ‖(m : ℂ)⁻¹ * ∑ i, f (w i)‖ ^ 2 =
      ((m : ℝ)⁻¹) ^ 2 * (pair_pi p m w * ‖∑ i, f (w i)‖ ^ 2) := fun w => by
    rw [norm_mul, norm_inv, Complex.norm_natCast]; ring
  simp only [e3]
  rw [← Finset.mul_sum, key']
  field_simp

/-- `E|m⁻¹Σf(w_i)|² ≤ |μ|² + m⁻¹E|f|²`. -/
theorem pair_second_le {p : ι → ℝ} (hp : ∑ a, p a = 1) (hm : 0 < m)
    {f : ι → ℂ} {μ : ℂ} (hμ : ∑ a, (p a : ℂ) * f a = μ) :
    ∑ w, pair_pi p m w * ‖(m : ℂ)⁻¹ * ∑ i, f (w i)‖ ^ 2 ≤
      ‖μ‖ ^ 2 + (m : ℝ)⁻¹ * ∑ a, p a * ‖f a‖ ^ 2 := by
  rw [pair_second_moment hp hm hμ]
  have : 0 ≤ (m : ℝ)⁻¹ * ‖μ‖ ^ 2 := by positivity
  linarith

/-- The variance of the average: `E|m⁻¹Σf(w_i) − μ|² ≤ m⁻¹E|f|²`. -/
theorem pair_variance {p : ι → ℝ} (hp : ∑ a, p a = 1) (hm : 0 < m)
    {f : ι → ℂ} {μ : ℂ} (hμ : ∑ a, (p a : ℂ) * f a = μ) :
    ∑ w, pair_pi p m w * ‖(m : ℂ)⁻¹ * (∑ i, f (w i)) - μ‖ ^ 2 ≤
      (m : ℝ)⁻¹ * ∑ a, p a * ‖f a‖ ^ 2 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hpC : ∑ a, (p a : ℂ) = 1 := by rw [← Complex.ofReal_sum, hp, Complex.ofReal_one]
  have h0 : ∑ a, (p a : ℂ) * (f a - μ) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hμ, ← Finset.sum_mul, hpC, one_mul, sub_self]
  have h := pair_second_moment (m := m) hp hm h0
  have e : ∀ w : Fin m → ι, (m : ℂ)⁻¹ * ∑ i, (f (w i) - μ) = (m : ℂ)⁻¹ * (∑ i, f (w i)) - μ :=
    fun w => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hm0]
  simp only [e, norm_zero] at h
  rw [h]
  have h1 : ∑ a, p a * ‖f a - μ‖ ^ 2 = (∑ a, p a * ‖f a‖ ^ 2) - ‖μ‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
    have hμ' : ∑ a, (p a : ℂ) * star (f a) = star μ := by
      rw [← hμ, star_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have e4 : ∀ a, (p a : ℂ) * ((f a - μ) * star (f a - μ)) = (p a : ℂ) * (f a * star (f a)) -
        (p a : ℂ) * f a * star μ - μ * ((p a : ℂ) * star (f a)) + (p a : ℂ) * (μ * star μ) :=
      fun a => by rw [star_sub]; ring
    rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, hsq, e4]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, hμ, hμ', hpC]
    ring
  rw [h1]
  have hi : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
  nlinarith [sq_nonneg ‖μ‖, mul_nonneg hi (sq_nonneg ‖μ‖)]

/-- The binary entropy inequality of §14.9 in a form without the relative entropy: if
`P ≤ e^ΛQ` with `Λ ≥ 0`, `E_PΛ ≤ D` and `P(F) ≥ 1/2`, then `Q(F) ≥ e^{−2D−1}`. -/
theorem pair_change {P Q lam : ι → ℝ} {D : ℝ} (hP : ∀ a, 0 ≤ P a) (hlam : ∀ a, 0 ≤ lam a)
    (hPQ : ∀ a, P a ≤ Real.exp (lam a) * Q a) (hD : ∑ a, P a * lam a ≤ D) (F : Finset ι)
    (hF : 1 / 2 ≤ ∑ a ∈ F, P a) : Real.exp (-(2 * D + 1)) ≤ ∑ a ∈ F, Q a := by
  have hD0 : 0 ≤ D := (Finset.sum_nonneg fun a _ => mul_nonneg (hP a) (hlam a)).trans hD
  have h1 : ∀ a, Real.exp (-(2 * D + 1)) * ((2 * D + 2) * P a - P a * lam a) ≤ Q a := fun a => by
    have h2 : P a * Real.exp (-lam a) ≤ Q a := by
      calc P a * Real.exp (-lam a) ≤ Real.exp (lam a) * Q a * Real.exp (-lam a) :=
            mul_le_mul_of_nonneg_right (hPQ a) (Real.exp_pos _).le
        _ = Q a * (Real.exp (lam a) * Real.exp (-lam a)) := by ring
        _ = Q a := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    refine le_trans ?_ h2
    have h3 := Real.add_one_le_exp (2 * D + 1 - lam a)
    calc Real.exp (-(2 * D + 1)) * ((2 * D + 2) * P a - P a * lam a)
        = P a * (Real.exp (-(2 * D + 1)) * (2 * D + 1 - lam a + 1)) := by ring
      _ ≤ P a * (Real.exp (-(2 * D + 1)) * Real.exp (2 * D + 1 - lam a)) := by
          gcongr; exact hP a
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have h4 : ∑ a ∈ F, P a * lam a ≤ D := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ F) fun a _ _ => mul_nonneg (hP a) (hlam a)).trans hD
  calc Real.exp (-(2 * D + 1)) ≤ Real.exp (-(2 * D + 1)) *
        ((2 * D + 2) * (∑ a ∈ F, P a) - ∑ a ∈ F, P a * lam a) :=
        le_mul_of_one_le_right (Real.exp_pos _).le (by nlinarith)
    _ = ∑ a ∈ F, Real.exp (-(2 * D + 1)) * ((2 * D + 2) * P a - P a * lam a) := by
        rw [Finset.mul_sum F P, ← Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun a _ => h1 a

/-- Markov's inequality on a finite law: `E_Pf ≤ T/4` gives `P(f > T) ≤ 1/4`, also for `T = 0`. -/
theorem pair_markov {P f : ι → ℝ} {T : ℝ} (hP : ∀ a, 0 ≤ P a) (hf : ∀ a, 0 ≤ f a) (hT : 0 ≤ T)
    (h : ∑ a, P a * f a ≤ T / 4) (F : Finset ι) (hF : ∀ a ∈ F, T < f a) :
    ∑ a ∈ F, P a ≤ 1 / 4 := by
  have h0 : ∀ a, 0 ≤ P a * f a := fun a => mul_nonneg (hP a) (hf a)
  have h1 : ∑ a ∈ F, P a * f a ≤ T / 4 := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ F) fun a _ _ => h0 a).trans h
  rcases hT.eq_or_lt with h2 | h2
  · refine (Finset.sum_nonpos fun a ha => ?_).trans (by norm_num)
    have h3 : P a * f a ≤ 0 := (Finset.single_le_sum (fun a _ => h0 a) ha).trans
      (by rw [← h2] at h1; linarith)
    have h4 : 0 < f a := by rw [h2]; exact hF a ha
    nlinarith [hP a]
  · have h3 : T * ∑ a ∈ F, P a ≤ ∑ a ∈ F, P a * f a := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a ha => by nlinarith [hP a, hF a ha]
    nlinarith

open Classical in
/-- Two events under a finite probability law, each with a complement of probability at most
`1/4`, hold jointly with probability at least `1/2`. -/
theorem pair_joint {P f g : ι → ℝ} {T B : ℝ} (hP : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) (hT : 0 ≤ T) (h : ∑ a, P a * f a ≤ T / 4)
    (hB : ∑ a, P a * g a ≤ B) :
    1 / 2 ≤ ∑ a ∈ Finset.univ.filter (fun a => f a ≤ T ∧ g a ≤ 4 * B), P a := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun a _ => mul_nonneg (hP a) (hg a)).trans hB
  have h1 := pair_markov hP hf hT h (Finset.univ.filter fun a => T < f a)
    fun a ha => (Finset.mem_filter.1 ha).2
  have h2 := pair_markov hP hg (by linarith : 0 ≤ 4 * B) (by linarith)
    (Finset.univ.filter fun a => 4 * B < g a) fun a ha => (Finset.mem_filter.1 ha).2
  have h3 : ∑ a, P a ≤ (∑ a ∈ Finset.univ.filter (fun a => f a ≤ T ∧ g a ≤ 4 * B), P a) +
      ((∑ a ∈ Finset.univ.filter (fun a => T < f a), P a) +
        ∑ a ∈ Finset.univ.filter (fun a => 4 * B < g a), P a) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have := hP a
    by_cases h4 : f a ≤ T
    · by_cases h5 : g a ≤ 4 * B
      · simp [h4, h5, not_lt.2 h4, not_lt.2 h5]
      · simp [h5, not_le.1 h5, not_lt.2 h4]
    · have h6 := not_le.1 h4
      simp only [h4, h6, false_and, ite_true, ite_false]
      split_ifs <;> linarith
  linarith

/-- Integration over the prior, §14.9: if every path of `V` lies in the events `F w` with prior
weight at least `κ`, and every `F w` has probability at most `η`, then `V` has probability at most
`η/κ`. No measurability is needed. -/
theorem pair_prior_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {q : ι → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a ≤ 1) {V : Set Ω} {F : ι → Set Ω} {κ η : ℝ}
    (hκ : 0 < κ) (hη : 0 ≤ η) (hF : ∀ a, μ.real (F a) ≤ η)
    (hV : ∀ ω ∈ V, κ ≤ ∑ a, q a * (F a).indicator 1 ω) : μ.real V ≤ η / κ := by
  set G : ι → Set Ω := fun a => toMeasurable μ (F a) with hG
  have hGm : ∀ a, MeasurableSet (G a) := fun a => measurableSet_toMeasurable _ _
  set f : Ω → ℝ := fun ω => ∑ a, q a * (G a).indicator 1 ω with hf
  have hfi : Integrable f μ := integrable_finsetSum _ fun a _ =>
    ((integrable_const (1 : ℝ)).indicator (hGm a)).const_mul (q a)
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => Finset.sum_nonneg fun a _ =>
    mul_nonneg (hq a) (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have h1 : V ⊆ {ω | κ ≤ f ω} := fun ω hω => (hV ω hω).trans (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (Set.indicator_le_indicator_of_subset
      (subset_toMeasurable μ (F a)) (fun _ => zero_le_one) ω) (hq a))
  have h2 := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf0) hfi κ
  have h3 : ∫ ω, f ω ∂μ = ∑ a, q a * μ.real (F a) := by
    simp only [hf]
    rw [integral_finsetSum _ fun a _ =>
      show Integrable (fun ω => q a * (G a).indicator (1 : Ω → ℝ) ω) μ from
        ((integrable_const (1 : ℝ)).indicator (hGm a)).const_mul (q a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]
    congr 1
    have : ((G a).indicator 1 : Ω → ℝ) = (G a).indicator fun _ => (1 : ℝ) := rfl
    rw [this, integral_indicator_const _ (hGm a), smul_eq_mul, mul_one, measureReal_def,
      measureReal_def, hG, measure_toMeasurable]
  have h4 : ∑ a, q a * μ.real (F a) ≤ η := by
    calc _ ≤ ∑ a, q a * η := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hF a) (hq a)
      _ = (∑ a, q a) * η := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right hq1 hη
      _ = η := one_mul η
  rw [le_div_iff₀ hκ, mul_comm]
  refine le_trans ?_ (h2.trans (h3.trans_le h4))
  exact mul_le_mul_of_nonneg_left (measureReal_mono h1) hκ.le

end Law

/-! ### The comparison law and the prior -/

section Draws

variable {l : ℕ} [NeZero l]

/-- The density `t_z = |x_z|/√c_z`. -/
def pair_dens (c : Site l → ℝ) (x : Site l → ℂ) (z : Site l) : ℝ := ‖x z‖ / Real.sqrt (c z)

/-- The bin `j` of a density, `2^j ≤ t < 2^{j+1}`. -/
def pair_bin (t : ℝ) : ℤ := Int.log 2 t

/-- The amplitude `q_j = 4(1+|j|)²2^{−j/3}` of the bin `j`. -/
def pair_q (j : ℤ) : ℝ := 4 * (1 + |(j : ℝ)|) ^ 2 * (2 : ℝ) ^ (-(j : ℝ) / 3)

/-- The four values `±2, ±2i` of the random phase. -/
def pair_phase : Fin 4 → ℂ := ![2, -2, 2 * Complex.I, -(2 * Complex.I)]

/-- The probabilities of the four phases with the mean `φ`, `|φ| ≤ 1`. -/
def pair_phw (φ : ℂ) : Fin 4 → ℝ :=
  ![(1 + φ.re) / 4, (1 - φ.re) / 4, (1 + φ.im) / 4, (1 - φ.im) / 4]

/-- The labels of one draw: `none` for the value zero, or a site, a bin `|j| ≤ N` and a phase. -/
abbrev Pair_Label (l N : ℕ) : Type :=
  Option (Site l × {j : ℤ // j ∈ Finset.Icc (-(N : ℤ)) N} × Fin 4)

/-- The value of one draw, `q_jεe_z/√c_z`. -/
def pair_out {N : ℕ} (c : Site l → ℝ) : Pair_Label l N → Site l → ℂ
  | none => 0
  | some (z, j, e) => Pi.single z ((pair_q j : ℂ) * pair_phase e / ((Real.sqrt (c z) : ℝ) : ℂ))

/-- The average of a list of draws. -/
def pair_mean {N m : ℕ} (c : Site l → ℝ) (w : Fin m → Pair_Label l N) : Site l → ℂ :=
  (m : ℂ)⁻¹ • ∑ i, pair_out c (w i)

/-- The probability `c_zt_z/q_j` that the comparison draw selects the site `z`. -/
def pair_wt (c : Site l → ℝ) (x : Site l → ℂ) (z : Site l) : ℝ :=
  c z * pair_dens c x z / pair_q (pair_bin (pair_dens c x z))

/-- The comparison law of one draw for the test vector `x`. -/
def pair_cmp {N : ℕ} (c : Site l → ℝ) (x : Site l → ℂ) : Pair_Label l N → ℝ
  | none => 1 - ∑ z, pair_wt c x z
  | some (z, j, e) => if pair_bin (pair_dens c x z) = j then
      pair_wt c x z * pair_phw (x z / (‖x z‖ : ℂ)) e else 0

/-- The weight of a nonzero label in the prior of the rectangle `I`: the site is uniform in `I`,
the bin has weight proportional to `2^{−|j|}` and the phase is uniform. -/
def pair_prior0 {N : ℕ} (I : Finset (Site l))
    (a : Site l × {j : ℤ // j ∈ Finset.Icc (-(N : ℤ)) N} × Fin 4) : ℝ :=
  if a.1 ∈ I then (24 * (I.card : ℝ))⁻¹ * (2 : ℝ) ^ (-|((a.2.1 : ℤ) : ℝ)|) else 0

/-- The prior of one draw for the designated rectangle `I`. It does not depend on the masses. -/
def pair_prior {N : ℕ} (I : Finset (Site l)) : Pair_Label l N → ℝ
  | none => 1 - ∑ a : Site l × {j : ℤ // j ∈ Finset.Icc (-(N : ℤ)) N} × Fin 4, pair_prior0 I a
  | some a => pair_prior0 I a

/-- The second moment `g_x(z) = 4t_zq_j` of the comparison draw. -/
def pair_g (c : Site l → ℝ) (x : Site l → ℂ) (z : Site l) : ℝ :=
  4 * pair_dens c x z * pair_q (pair_bin (pair_dens c x z))

/-- A test vector in the designated rectangle `I`: supported in `I`, in the unit ball of
`‖·‖_{4/3,c}`, with nonzero densities at least `λ`. -/
structure Pair_Arg (c : Site l → ℝ) (I : Finset (Site l)) (lam : ℝ) (x : Site l → ℂ) : Prop where
  /-- The support. -/
  supp : ∀ z, z ∉ I → x z = 0
  /-- The unit ball. -/
  norm : wNorm (4 / 3) c x ≤ 1
  /-- The nonzero densities. -/
  dens : ∀ z, x z ≠ 0 → lam * Real.sqrt (c z) ≤ ‖x z‖

/-- `q_j > 0`. -/
theorem pair_q_pos (j : ℤ) : 0 < pair_q j := by unfold pair_q; positivity

/-- The bin of `t > 0`: `2^j ≤ t < 2^{j+1}`. -/
theorem pair_bin_spec {t : ℝ} (ht : 0 < t) :
    (2 : ℝ) ^ (pair_bin t : ℝ) ≤ t ∧ t < (2 : ℝ) ^ ((pair_bin t : ℝ) + 1) := by
  have h1 := Int.zpow_log_le_self (b := 2) (by norm_num) ht
  have h2 := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) t
  push_cast at h1 h2
  refine ⟨by rw [Real.rpow_intCast]; exact h1, ?_⟩
  have : ((pair_bin t : ℝ) + 1) = ((pair_bin t + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [this, Real.rpow_intCast]
  exact h2

/-- The bins of the densities between `2^{−N}` and `2^N` are at most `N`. -/
theorem pair_bin_mem {t : ℝ} {N : ℕ} (h1 : (2 : ℝ) ^ (-(N : ℝ)) ≤ t) (h2 : t ≤ (2 : ℝ) ^ (N : ℝ)) :
    pair_bin t ∈ Finset.Icc (-(N : ℤ)) N := by
  have ht : 0 < t := lt_of_lt_of_le (by positivity) h1
  obtain ⟨h3, h4⟩ := pair_bin_spec ht
  have h5 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 (h1.trans_lt h4)
  have h6 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 (h3.trans h2)
  refine Finset.mem_Icc.2 ⟨?_, by exact_mod_cast h6⟩
  have h7 : (-(N : ℤ) : ℤ) < pair_bin t + 1 := by exact_mod_cast h5
  omega

/-- `2^{−j/3} ≤ 2t^{−1/3}` in the form `t2^{−j/3} ≤ 2t^{2/3}`, and `t2^{j/3} ≤ t^{4/3}`. -/
private theorem pair_bin_pow {t : ℝ} (ht : 0 < t) :
    t * (2 : ℝ) ^ (-(pair_bin t : ℝ) / 3) ≤ 2 * t ^ (2 / 3 : ℝ) ∧
      t * (2 : ℝ) ^ ((pair_bin t : ℝ) / 3) ≤ t ^ (4 / 3 : ℝ) := by
  obtain ⟨h1, h2⟩ := pair_bin_spec ht
  have h3 : (2 : ℝ) ^ ((pair_bin t : ℝ) / 3) ≤ t ^ (1 / 3 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_mul (by norm_num), mul_one_div] at this
  have h4 : t ^ (1 / 3 : ℝ) ≤ 2 * (2 : ℝ) ^ ((pair_bin t : ℝ) / 3) := by
    have := Real.rpow_le_rpow ht.le h2.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    refine this.trans ?_
    rw [← Real.rpow_mul (by norm_num), show ((pair_bin t : ℝ) + 1) * (1 / 3) =
      1 / 3 + (pair_bin t : ℝ) / 3 by ring, Real.rpow_add (by norm_num)]
    gcongr
    calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h5 : (2 : ℝ) ^ (-(pair_bin t : ℝ) / 3) * (2 : ℝ) ^ ((pair_bin t : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_div, neg_add_cancel, Real.rpow_zero]
  have e1 : t = t ^ (2 / 3 : ℝ) * t ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  have e2 : t ^ (4 / 3 : ℝ) = t * t ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_one_add' ht.le (by norm_num)]; norm_num
  have h6 : (0 : ℝ) < (2 : ℝ) ^ (-(pair_bin t : ℝ) / 3) := by positivity
  constructor
  · calc t * (2 : ℝ) ^ (-(pair_bin t : ℝ) / 3)
        = t ^ (2 / 3 : ℝ) * (t ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (-(pair_bin t : ℝ) / 3)) := by
          rw [← mul_assoc, ← e1]
      _ ≤ t ^ (2 / 3 : ℝ) * (2 * (2 : ℝ) ^ ((pair_bin t : ℝ) / 3) *
          (2 : ℝ) ^ (-(pair_bin t : ℝ) / 3)) := by gcongr
      _ = 2 * t ^ (2 / 3 : ℝ) *
          ((2 : ℝ) ^ (-(pair_bin t : ℝ) / 3) * (2 : ℝ) ^ ((pair_bin t : ℝ) / 3)) := by ring
      _ = _ := by rw [h5, mul_one]
  · rw [e2]; gcongr

/-- `(1 + a)² ≤ 81·2^{a/3}`. -/
private theorem pair_sq_le_exp {a : ℝ} (ha : 0 ≤ a) : (1 + a) ^ 2 ≤ 81 * (2 : ℝ) ^ (a / 3) := by
  have h1 := Real.add_one_le_exp (Real.log 2 * (a / 6))
  have h2 := Real.log_two_gt_d9
  have h3 : 1 + a ≤ 9 * Real.exp (Real.log 2 * (a / 6)) := by nlinarith
  have h4 : (2 : ℝ) ^ (a / 3) = Real.exp (Real.log 2 * (a / 6)) ^ 2 := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_natCast_mul]
    congr 1; push_cast; ring
  rw [h4]
  calc (1 + a) ^ 2 ≤ (9 * Real.exp (Real.log 2 * (a / 6))) ^ 2 :=
        pow_le_pow_left₀ (by linarith) h3 2
    _ = _ := by ring

/-- The bin sums of §14.9: `(1+|j|)²t^{2/3} ≤ 162(1 + t^{4/3})`, and `≤ 81t` for `t ≥ 1`. -/
private theorem pair_bin_sq {t : ℝ} (ht : 0 < t) :
    (1 + |(pair_bin t : ℝ)|) ^ 2 * t ^ (2 / 3 : ℝ) ≤ 162 * (1 + t ^ (4 / 3 : ℝ)) ∧
      (1 ≤ t → (1 + |(pair_bin t : ℝ)|) ^ 2 * t ^ (2 / 3 : ℝ) ≤ 81 * t) := by
  obtain ⟨h1, h2⟩ := pair_bin_spec ht
  have hpos : ∀ j : ℝ, 0 ≤ j → (2 : ℝ) ^ j ≤ t → (1 + |j|) ^ 2 * t ^ (2 / 3 : ℝ) ≤ 81 * t :=
    fun j hj h => by
      have h3 : (2 : ℝ) ^ (j / 3) ≤ t ^ (1 / 3 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rwa [← Real.rpow_mul (by norm_num), mul_one_div] at this
      have e1 : t ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ) = t := by
        rw [← Real.rpow_add ht]; norm_num
      rw [abs_of_nonneg hj]
      calc (1 + j) ^ 2 * t ^ (2 / 3 : ℝ) ≤ 81 * (2 : ℝ) ^ (j / 3) * t ^ (2 / 3 : ℝ) := by
            gcongr; exact pair_sq_le_exp hj
        _ ≤ 81 * t ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ) := by gcongr
        _ = 81 * t := by rw [mul_assoc, e1]
  have h43 : t ≤ 1 + t ^ (4 / 3 : ℝ) := by
    rcases le_total t 1 with h | h
    · have := Real.rpow_nonneg ht.le (4 / 3 : ℝ); linarith
    · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 : ℝ) ≤ 4 / 3)
      rw [Real.rpow_one] at this; linarith
  constructor
  · rcases le_or_gt 0 (pair_bin t : ℝ) with hj | hj
    · refine (hpos _ hj h1).trans ?_
      have := Real.rpow_nonneg ht.le (4 / 3 : ℝ)
      linarith
    · set a := -(pair_bin t : ℝ) with ha
      have ha0 : 0 < a := by rw [ha]; linarith
      have hj' : (pair_bin t : ℝ) = -a := by rw [ha]; ring
      rw [hj'] at h2 ⊢
      rw [abs_neg, abs_of_pos ha0]
      have h3 : t ^ (2 / 3 : ℝ) ≤ 2 * (2 : ℝ) ^ (-(a / 3)) := by
        calc t ^ (2 / 3 : ℝ) ≤ ((2 : ℝ) ^ (-a + 1)) ^ (2 / 3 : ℝ) :=
              Real.rpow_le_rpow ht.le h2.le (by norm_num)
          _ = (2 : ℝ) ^ ((-a + 1) * (2 / 3)) := by rw [← Real.rpow_mul (by norm_num)]
          _ ≤ (2 : ℝ) ^ (1 + -(a / 3)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
      have h5 : (2 : ℝ) ^ (a / 3) * (2 : ℝ) ^ (-(a / 3)) = 1 := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      have h6 := Real.rpow_nonneg ht.le (4 / 3 : ℝ)
      calc (1 + a) ^ 2 * t ^ (2 / 3 : ℝ)
          ≤ 81 * (2 : ℝ) ^ (a / 3) * (2 * (2 : ℝ) ^ (-(a / 3))) := by
            gcongr; exact pair_sq_le_exp ha0.le
        _ = 162 * ((2 : ℝ) ^ (a / 3) * (2 : ℝ) ^ (-(a / 3))) := by ring
        _ ≤ _ := by rw [h5]; linarith
  · intro ht1
    refine hpos _ ?_ h1
    by_contra h
    have h3 : (pair_bin t : ℝ) + 1 ≤ 0 := by
      have h4 : pair_bin t < 0 := by exact_mod_cast not_le.1 h
      have h5 : pair_bin t + 1 ≤ 0 := h4
      exact_mod_cast h5
    have h4 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h3
    rw [Real.rpow_zero] at h4
    linarith

variable {c : Site l → ℝ} {x : Site l → ℂ} {I : Finset (Site l)} {N : ℕ}

omit [NeZero l] in
/-- Densities are nonnegative. -/
theorem pair_dens_nonneg (z : Site l) : 0 ≤ pair_dens c x z := by unfold pair_dens; positivity

omit [NeZero l] in
private theorem pair_dens_pos (hc : ∀ a, 0 < c a) {z : Site l} (h : x z ≠ 0) :
    0 < pair_dens c x z := div_pos (norm_pos_iff.2 h) (Real.sqrt_pos.2 (hc z))

omit [NeZero l] in
private theorem pair_dens_zero {z : Site l} (h : x z = 0) : pair_dens c x z = 0 := by
  simp [pair_dens, h]

/-- `Σc_zt_z^{4/3} ≤ 1` on the unit ball of `‖·‖_{4/3,c}`. -/
theorem pair_dens_sum (hc : ∀ a, 0 < c a) (hx : wNorm (4 / 3) c x ≤ 1) :
    ∑ z, c z * pair_dens c x z ^ (4 / 3 : ℝ) ≤ 1 := by
  have e : ∀ z, c z * pair_dens c x z ^ (4 / 3 : ℝ) =
      c z ^ (1 - (4 / 3 : ℝ) / 2) * ‖x z‖ ^ (4 / 3 : ℝ) := fun z => by
    have hz := hc z
    rw [pair_dens, Real.div_rpow (norm_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hz.le]
    have h1 : c z = c z ^ (1 / 3 : ℝ) * c z ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hz]; norm_num
    have h2 : 0 < c z ^ (2 / 3 : ℝ) := by positivity
    rw [show (1 / 2 * (4 / 3) : ℝ) = 2 / 3 by norm_num,
      show (1 - (4 / 3 : ℝ) / 2) = 1 / 3 by norm_num]
    nth_rewrite 1 [h1]
    field_simp
  simp only [e]
  by_contra hcon
  exact absurd hx (not_le.2 (Real.one_lt_rpow (not_le.1 hcon)
    (by norm_num : (0 : ℝ) < 1 / (4 / 3))))

omit [NeZero l] in
/-- The selection probability: `0 ≤ c_zt_z/q_j ≤ c_zt_z^{4/3}/(4(1+|j|)²)`. -/
theorem pair_wt_le (hc : ∀ a, 0 < c a) (z : Site l) :
    0 ≤ pair_wt c x z ∧ pair_wt c x z * (1 + |(pair_bin (pair_dens c x z) : ℝ)|) ≤
      c z * pair_dens c x z ^ (4 / 3 : ℝ) / 4 := by
  have hz := hc z
  have h0 := pair_dens_nonneg (c := c) (x := x) z
  refine ⟨div_nonneg (mul_nonneg hz.le h0) (pair_q_pos _).le, ?_⟩
  by_cases h : x z = 0
  · rw [pair_wt, pair_dens_zero h, Real.zero_rpow (by norm_num)]; simp
  have ht := pair_dens_pos hc h
  set t := pair_dens c x z with htd
  set j : ℝ := (pair_bin t : ℝ) with hj
  have h1 := (pair_bin_pow ht).2
  have h2 : (2 : ℝ) ^ (-j / 3) * (2 : ℝ) ^ (j / 3) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_div, neg_add_cancel, Real.rpow_zero]
  have hA : (1 : ℝ) ≤ 1 + |j| := by have := abs_nonneg j; linarith
  rw [pair_wt, ← htd, pair_q, ← hj]
  have h3 : (0 : ℝ) < (2 : ℝ) ^ (-j / 3) := by positivity
  have h4 : c z * t / (4 * (1 + |j|) ^ 2 * (2 : ℝ) ^ (-j / 3)) * (1 + |j|) =
      c z * (t * (2 : ℝ) ^ (j / 3)) / (4 * (1 + |j|)) := by
    have h5 : (2 : ℝ) ^ (j / 3) = ((2 : ℝ) ^ (-j / 3))⁻¹ := eq_inv_of_mul_eq_one_right h2
    rw [h5]
    have : (0 : ℝ) < 1 + |j| := by linarith
    field_simp
  rw [h4]
  have h5 : 0 ≤ t * (2 : ℝ) ^ (j / 3) := by positivity
  calc c z * (t * (2 : ℝ) ^ (j / 3)) / (4 * (1 + |j|)) ≤ c z * (t * (2 : ℝ) ^ (j / 3)) / 4 := by
        gcongr; linarith
    _ ≤ _ := by gcongr

/-- `Σ_z(1+|j_z|)c_zt_z/q_{j_z} ≤ 1/4`: the comparison probabilities times `1 + |j|` sum to at most
one, §14.9. -/
theorem pair_wt_sum (hc : ∀ a, 0 < c a) (hx : wNorm (4 / 3) c x ≤ 1) :
    ∑ z, pair_wt c x z * (1 + |(pair_bin (pair_dens c x z) : ℝ)|) ≤ 1 / 4 := by
  refine (Finset.sum_le_sum fun z _ => (pair_wt_le hc z).2).trans ?_
  rw [← Finset.sum_div]
  linarith [pair_dens_sum hc hx]

private theorem pair_wt_sum_le (hc : ∀ a, 0 < c a) (hx : wNorm (4 / 3) c x ≤ 1) :
    ∑ z, pair_wt c x z ≤ 1 / 4 :=
  (Finset.sum_le_sum fun z _ => le_mul_of_one_le_right (pair_wt_le hc z).1
    (by have := abs_nonneg (pair_bin (pair_dens c x z) : ℝ); linarith)).trans (pair_wt_sum hc hx)

/-- The range of the bins: if every nonzero density is at least `2^{−N}` and every mass is at least
`2^{−4N/3}`, all bins of a vector in the unit ball are at most `N`. -/
theorem Pair_Arg.pair_bins (hc : ∀ a, 0 < c a) (A : Pair_Arg c I ((2 : ℝ) ^ (-(N : ℝ))) x)
    (hN : ∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ c z) {z : Site l} (h : x z ≠ 0) :
    pair_bin (pair_dens c x z) ∈ Finset.Icc (-(N : ℤ)) N := by
  have ht := pair_dens_pos hc h
  refine pair_bin_mem ?_ ?_
  · rw [pair_dens, le_div_iff₀ (Real.sqrt_pos.2 (hc z))]; exact A.dens z h
  · have h1 : c z * pair_dens c x z ^ (4 / 3 : ℝ) ≤ 1 :=
      (Finset.single_le_sum (f := fun z => c z * pair_dens c x z ^ (4 / 3 : ℝ))
        (fun a _ => mul_nonneg (hc a).le (Real.rpow_nonneg (pair_dens_nonneg a) _))
        (Finset.mem_univ z)).trans (pair_dens_sum hc A.norm)
    have h2 : (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) * pair_dens c x z ^ (4 / 3 : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (hN z) (Real.rpow_nonneg ht.le _)).trans h1
    have h3 : pair_dens c x z ^ (4 / 3 : ℝ) ≤ ((2 : ℝ) ^ (N : ℝ)) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num), mul_comm (N : ℝ)]
      have h4 : (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) * (2 : ℝ) ^ (4 / 3 * N : ℝ) = 1 := by
        rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      have h5 : (0 : ℝ) < (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) := by positivity
      exact le_of_mul_le_mul_left (h2.trans h4.ge) h5
    exact (Real.rpow_le_rpow_iff ht.le (by positivity) (by norm_num)).1 h3

/-- The mean of a function of one comparison draw. -/
theorem pair_cmp_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens c x z) ∈ Finset.Icc (-(N : ℤ)) N)
    (F0 : E) (F : Site l → ℤ → Fin 4 → E) (f : Pair_Label l N → E) (h0 : f none = F0)
    (hf : ∀ z j e, f (some (z, j, e)) = F z j e) :
    ∑ a : Pair_Label l N, pair_cmp c x a • f a = (1 - ∑ z, pair_wt c x z) • F0 +
      ∑ z, pair_wt c x z • ∑ e, pair_phw (x z / (‖x z‖ : ℂ)) e •
        F z (pair_bin (pair_dens c x z)) e := by
  rw [Fintype.sum_option, h0]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [hf, pair_cmp]
  by_cases h : x z = 0
  · have hw : pair_wt c x z = 0 := by simp [pair_wt, pair_dens_zero h]
    simp [hw]
  · rw [Finset.sum_eq_single (⟨pair_bin (pair_dens c x z), hb z h⟩ :
        {j : ℤ // j ∈ Finset.Icc (-(N : ℤ)) N})]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [ite_true, smul_smul]
    · intro j _ hj
      have : ¬ pair_bin (pair_dens c x z) = j := fun h => hj (Subtype.ext h.symm)
      simp [this]
    · intro h'; exact absurd (Finset.mem_univ _) h'

/-- The phase weights: nonnegative for `|φ| ≤ 1`, at most `1/2`, of total mass one. -/
theorem pair_phw_facts {φ : ℂ} (hφ : ‖φ‖ ≤ 1) :
    (∀ e, 0 ≤ pair_phw φ e ∧ pair_phw φ e ≤ 1 / 2) ∧ ∑ e, pair_phw φ e = 1 := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm φ).trans hφ)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm φ).trans hφ)
  constructor
  · intro e
    fin_cases e <;> simp only [pair_phw] <;> constructor <;> simp <;> linarith
  · simp [pair_phw, Fin.sum_univ_four]; ring

private theorem pair_unit_le (w : ℂ) : ‖w / (‖w‖ : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_real, norm_norm]
  exact div_self_le_one _

/-- The comparison weights are nonnegative with total mass one. -/
theorem pair_cmp_law (hc : ∀ a, 0 < c a) (hx : wNorm (4 / 3) c x ≤ 1)
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens c x z) ∈ Finset.Icc (-(N : ℤ)) N) :
    (∀ a : Pair_Label l N, 0 ≤ pair_cmp c x a) ∧ ∑ a : Pair_Label l N, pair_cmp c x a = 1 := by
  constructor
  · rintro (_ | ⟨z, j, e⟩)
    · change 0 ≤ 1 - _
      linarith [pair_wt_sum_le hc hx]
    · simp only [pair_cmp]
      split_ifs
      · exact mul_nonneg (pair_wt_le hc z).1 ((pair_phw_facts (pair_unit_le _)).1 e).1
      · exact le_rfl
  · have h := pair_cmp_sum (E := ℝ) hb 1 (fun _ _ _ => 1) (fun _ => 1) rfl fun _ _ _ => rfl
    simp only [smul_eq_mul, mul_one, (pair_phw_facts (pair_unit_le _)).2] at h
    rw [h]; ring

private theorem pair_dot_single (v : Site l → ℂ) (z : Site l) (a : ℂ) :
    v ⬝ᵥ Pi.single z a = v z * a := by simp

/-- The comparison draw has the mean `x`. -/
theorem pair_cmp_mean (hc : ∀ a, 0 < c a)
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens c x z) ∈ Finset.Icc (-(N : ℤ)) N) (v : Site l → ℂ) :
    ∑ a : Pair_Label l N, (pair_cmp c x a : ℂ) * (v ⬝ᵥ pair_out c a) = v ⬝ᵥ x := by
  have h := pair_cmp_sum (E := ℂ) hb 0 (fun z j e => v z * ((pair_q j : ℂ) * pair_phase e /
    ((Real.sqrt (c z) : ℝ) : ℂ))) (fun a => v ⬝ᵥ pair_out c a) (by simp [pair_out])
    fun z j e => by simp only [pair_out, pair_dot_single]
  simp only [Complex.real_smul] at h
  rw [h, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : x z = 0
  · have hw : pair_wt c x z = 0 := by simp [pair_wt, pair_dens_zero hz]
    simp [hw, hz]
  have hs : ((Real.sqrt (c z) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hc z)).ne'
  have hn : ((‖x z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have hq : ((pair_q (pair_bin (pair_dens c x z)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pair_q_pos _).ne'
  have hcs : (c z : ℂ) = ((Real.sqrt (c z) : ℝ) : ℂ) * ((Real.sqrt (c z) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hc z).le]
  set φ := x z / (‖x z‖ : ℂ) with hφ
  have e1 : ∑ e, (pair_phw φ e : ℂ) * pair_phase e = φ := by
    have h1 := Complex.re_add_im φ
    simp only [pair_phw, pair_phase, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    push_cast
    linear_combination h1
  have e2 : ∑ e, (pair_phw φ e : ℂ) * (v z * ((pair_q (pair_bin (pair_dens c x z)) : ℂ) *
      pair_phase e / ((Real.sqrt (c z) : ℝ) : ℂ))) =
      v z * (pair_q (pair_bin (pair_dens c x z)) : ℂ) / ((Real.sqrt (c z) : ℝ) : ℂ) * φ := by
    conv_rhs => rw [← e1]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [e2, pair_wt]
  push_cast
  rw [show ((pair_dens c x z : ℝ) : ℂ) = (‖x z‖ : ℂ) / ((Real.sqrt (c z) : ℝ) : ℂ) by
    rw [pair_dens, Complex.ofReal_div], hφ, hcs]
  field_simp

/-- The second moment of the comparison draw is `diag(g_x)`: `E|v·X|² = Σ|v_z|²g_x(z)`. -/
theorem pair_cmp_second (hc : ∀ a, 0 < c a)
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens c x z) ∈ Finset.Icc (-(N : ℤ)) N) (v : Site l → ℂ) :
    ∑ a : Pair_Label l N, pair_cmp c x a * ‖v ⬝ᵥ pair_out c a‖ ^ 2 =
      ∑ z, ‖v z‖ ^ 2 * pair_g c x z := by
  have hph : ∀ e, ‖pair_phase e‖ = 2 := fun e => by
    fin_cases e <;> simp [pair_phase]
  have h := pair_cmp_sum (E := ℝ) hb 0 (fun z j _ => ‖v z‖ ^ 2 * (pair_q j * 2 /
    Real.sqrt (c z)) ^ 2) (fun a => ‖v ⬝ᵥ pair_out c a‖ ^ 2) (by simp [pair_out])
    fun z j e => by
      simp only [pair_out, pair_dot_single]
      rw [norm_mul, norm_div, norm_mul, hph, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (pair_q_pos _).le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      ring
  simp only [smul_eq_mul] at h
  rw [h, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul, (pair_phw_facts (pair_unit_le _)).2, one_mul, pair_wt, pair_g, div_pow,
    Real.sq_sqrt (hc z).le]
  have h1 := hc z
  have h2 := pair_q_pos (pair_bin (pair_dens c x z))
  field_simp
  ring

omit [NeZero l] in
/-- `g_x ≥ 0`. -/
theorem pair_g_nonneg (z : Site l) : 0 ≤ pair_g c x z :=
  mul_nonneg (mul_nonneg (by norm_num) (pair_dens_nonneg z)) (pair_q_pos _).le

omit [NeZero l] in
/-- `g_x` vanishes where `x` does. -/
theorem pair_g_zero {z : Site l} (h : x z = 0) : pair_g c x z = 0 := by
  simp [pair_g, pair_dens_zero h]

omit [NeZero l] in
private theorem pair_g_le (hc : ∀ a, 0 < c a) {z : Site l} (h : x z ≠ 0) :
    pair_g c x z ≤ 32 * ((1 + |(pair_bin (pair_dens c x z) : ℝ)|) ^ 2 *
      pair_dens c x z ^ (2 / 3 : ℝ)) := by
  have h1 := (pair_bin_pow (pair_dens_pos hc h)).1
  rw [pair_g, pair_q]
  calc _ = 16 * (1 + |(pair_bin (pair_dens c x z) : ℝ)|) ^ 2 * (pair_dens c x z *
        (2 : ℝ) ^ (-(pair_bin (pair_dens c x z) : ℝ) / 3)) := by ring
    _ ≤ 16 * (1 + |(pair_bin (pair_dens c x z) : ℝ)|) ^ 2 *
        (2 * pair_dens c x z ^ (2 / 3 : ℝ)) := by
        gcongr
    _ = _ := by ring

/-- The `L²` bound of §14.9: `∫g_x²dc ≤ (32(1+N)²)²`, with the bins at most `N`. -/
theorem pair_g_two (hc : ∀ a, 0 < c a) (hx : wNorm (4 / 3) c x ≤ 1)
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens c x z) ∈ Finset.Icc (-(N : ℤ)) N) :
    ∑ z, c z * pair_g c x z ^ 2 ≤ (32 * (1 + N : ℝ) ^ 2) ^ 2 := by
  have h1 : ∀ z, c z * pair_g c x z ^ 2 ≤
      (32 * (1 + N : ℝ) ^ 2) ^ 2 * (c z * pair_dens c x z ^ (4 / 3 : ℝ)) := fun z => by
    have h0 := pair_dens_nonneg (c := c) (x := x) z
    by_cases h : x z = 0
    · rw [pair_g_zero h]
      have := hc z
      have := Real.rpow_nonneg h0 (4 / 3 : ℝ)
      rw [zero_pow two_ne_zero, mul_zero]; positivity
    · have h2 := pair_g_le hc h
      have h3 : |(pair_bin (pair_dens c x z) : ℝ)| ≤ N := by
        have h4 := Finset.mem_Icc.1 (hb z h)
        exact abs_le.2 ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
      have e : (pair_dens c x z ^ (2 / 3 : ℝ)) ^ 2 = pair_dens c x z ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
      calc c z * pair_g c x z ^ 2 ≤ c z * (32 * ((1 + N : ℝ) ^ 2 *
            pair_dens c x z ^ (2 / 3 : ℝ))) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pair_g_nonneg z)
              (h2.trans ?_) 2) (hc z).le
            gcongr
        _ = _ := by rw [← e]; ring
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) (pair_dens_sum hc hx)

/-- The `L¹` bound of §14.9 on a set of mass at most `V`: `∫g_xdc ≤ 5184(V + 1)`. -/
theorem pair_g_one (hc : ∀ a, 0 < c a) (hx : wNorm (4 / 3) c x ≤ 1)
    (hI : ∀ z, z ∉ I → x z = 0) {V : ℝ} (hV : ∑ z ∈ I, c z ≤ V) :
    ∑ z, c z * pair_g c x z ≤ 5184 * (V + 1) := by
  classical
  have h1 : ∀ z, c z * pair_g c x z ≤
      5184 * ((if z ∈ I then c z else 0) + c z * pair_dens c x z ^ (4 / 3 : ℝ)) := fun z => by
    have h0 := pair_dens_nonneg (c := c) (x := x) z
    have hz := hc z
    by_cases h : x z = 0
    · rw [pair_g_zero h, mul_zero]
      have := Real.rpow_nonneg h0 (4 / 3 : ℝ)
      split_ifs <;> positivity
    · have hzI : z ∈ I := by by_contra h'; exact h (hI z h')
      rw [ite_eq_left hzI]
      calc c z * pair_g c x z ≤ c z * (32 * (162 * (1 + pair_dens c x z ^ (4 / 3 : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ((pair_g_le hc h).trans ?_) hz.le
            exact mul_le_mul_of_nonneg_left (pair_bin_sq (pair_dens_pos hc h)).1 (by norm_num)
        _ = _ := by ring
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  have := pair_dens_sum hc hx
  linarith

/-- The `L¹` bound of §14.9 for densities at least `λ ≥ 1`: `∫g_xdc ≤ 2592λ^{−1/3}`. -/
theorem pair_g_one_high (hc : ∀ a, 0 < c a) {lam : ℝ} (hl : 1 ≤ lam) (A : Pair_Arg c I lam x) :
    ∑ z, c z * pair_g c x z ≤ 2592 * lam ^ (-(1 / 3) : ℝ) := by
  have hl0 : 0 < lam := by linarith
  have h1 : ∀ z, c z * pair_g c x z ≤
      2592 * lam ^ (-(1 / 3) : ℝ) * (c z * pair_dens c x z ^ (4 / 3 : ℝ)) := fun z => by
    have h0 := pair_dens_nonneg (c := c) (x := x) z
    have hz := hc z
    by_cases h : x z = 0
    · rw [pair_g_zero h, mul_zero]
      have := Real.rpow_nonneg h0 (4 / 3 : ℝ)
      positivity
    · have ht := pair_dens_pos hc h
      have hlt : lam ≤ pair_dens c x z := by
        rw [pair_dens, le_div_iff₀ (Real.sqrt_pos.2 hz)]; exact A.dens z h
      have h2 := (pair_bin_sq ht).2 (hl.trans hlt)
      have h3 : pair_dens c x z ≤ lam ^ (-(1 / 3) : ℝ) * pair_dens c x z ^ (4 / 3 : ℝ) := by
        have e : pair_dens c x z = pair_dens c x z ^ (-(1 / 3) : ℝ) *
            pair_dens c x z ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_add ht]; norm_num
        calc _ = _ := e
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hl0 hlt (by norm_num)) (Real.rpow_nonneg h0 _)
      calc c z * pair_g c x z ≤ c z * (32 * (81 * (lam ^ (-(1 / 3) : ℝ) *
            pair_dens c x z ^ (4 / 3 : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ((pair_g_le hc h).trans ?_) hz.le
            exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
              (by norm_num))) (by norm_num)
        _ = _ := by ring
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) (pair_dens_sum hc A.norm)

/-! ### The average and the squared error -/

variable {m : ℕ}

/-- A linear functional of the average of a list. -/
theorem pair_dot_mean (v : Site l → ℂ) (w : Fin m → Pair_Label l N) :
    v ⬝ᵥ pair_mean c w = (m : ℂ)⁻¹ * ∑ i, v ⬝ᵥ pair_out c (w i) := by
  rw [pair_mean, dotProduct_smul, dotProduct_sum, smul_eq_mul]

/-- `E|v·(X − x)|² ≤ m⁻¹Σ|v_z|²g_x(z)`: the covariance of the average is at most `diag(g_x)/m`. -/
theorem pair_mean_var (hc : ∀ a, 0 < c a) (hx : wNorm (4 / 3) c x ≤ 1)
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens c x z) ∈ Finset.Icc (-(N : ℤ)) N) (hm : 0 < m)
    (v : Site l → ℂ) :
    ∑ w : Fin m → Pair_Label l N, pair_pi (pair_cmp c x) m w *
      ‖v ⬝ᵥ pair_mean c w - v ⬝ᵥ x‖ ^ 2 ≤ (m : ℝ)⁻¹ * ∑ z, ‖v z‖ ^ 2 * pair_g c x z := by
  simp only [pair_dot_mean]
  rw [← pair_cmp_second hc hb v]
  have h := pair_variance (p := pair_cmp (N := N) c x) (f := fun a => v ⬝ᵥ pair_out c a)
    (pair_cmp_law hc hx hb).2 hm (pair_cmp_mean hc hb v)
  exact h

/-- `E|v·X|² ≤ |v·x|² + m⁻¹Σ|v_z|²g_x(z)`. -/
theorem pair_mean_second (hc : ∀ a, 0 < c a) (hx : wNorm (4 / 3) c x ≤ 1)
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens c x z) ∈ Finset.Icc (-(N : ℤ)) N) (hm : 0 < m)
    (v : Site l → ℂ) :
    ∑ w : Fin m → Pair_Label l N, pair_pi (pair_cmp c x) m w * ‖v ⬝ᵥ pair_mean c w‖ ^ 2 ≤
      ‖v ⬝ᵥ x‖ ^ 2 + (m : ℝ)⁻¹ * ∑ z, ‖v z‖ ^ 2 * pair_g c x z := by
  simp only [pair_dot_mean]
  rw [← pair_cmp_second hc hb v]
  have h := pair_second_le (p := pair_cmp (N := N) c x) (f := fun a => v ⬝ᵥ pair_out c a)
    (pair_cmp_law hc hx hb).2 hm (pair_cmp_mean hc hb v)
  exact h

/-- The law of the two independent lists. -/
def pair_two {α β : Type*} (P : α → ℝ) (P' : β → ℝ) (w : α × β) : ℝ := P w.1 * P' w.2

/-- Independence of the two lists. -/
theorem pair_two_mul {α β : Type*} [Fintype α] [Fintype β] (P f : α → ℝ) (P' g : β → ℝ) :
    ∑ w, pair_two P P' w * (f w.1 * g w.2) = (∑ a, P a * f a) * ∑ b, P' b * g b := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    simp only [pair_two]; ring

/-- The two lists have a probability law. -/
theorem pair_two_law {α β : Type*} [Fintype α] [Fintype β] {P : α → ℝ} {P' : β → ℝ}
    (hP : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) (hP' : ∀ a, 0 ≤ P' a) (hP1' : ∑ a, P' a = 1) :
    (∀ w, 0 ≤ pair_two P P' w) ∧ ∑ w, pair_two P P' w = 1 := by
  refine ⟨fun w => mul_nonneg (hP _) (hP' _), ?_⟩
  have h := pair_two_mul P (fun _ => 1) P' (fun _ => 1)
  simpa [hP1, hP1'] using h

/-- The comparison law of the two lists for the test vectors `x` and `y`. -/
def pair_cmp2 (N m : ℕ) (c : Site l → ℝ) (x y : Site l → ℂ) :
    (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N) → ℝ :=
  pair_two (pair_pi (pair_cmp c x) m) (pair_pi (pair_cmp c y) m)

/-- The prior of the two lists for the designated rectangles `I` and `J`. -/
def pair_prior2 (N m : ℕ) (I J : Finset (Site l)) :
    (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N) → ℝ :=
  pair_two (pair_pi (pair_prior I) m) (pair_pi (pair_prior J) m)

/-- The value of the bilinear form of `Y` on the averages of the two lists. -/
def pair_val {N m : ℕ} (c : Site l → ℝ) (Y : Matrix (Site l) (Site l) ℂ)
    (w : (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N)) : ℂ :=
  pair_mean c w.2 ⬝ᵥ (Y *ᵥ pair_mean c w.1)

/-- The squared error of the bilinear form on two independent lists, §14.9: two linear terms and
one product term. -/
theorem pair_error {y : Site l → ℂ} (hc : ∀ a, 0 < c a) (hx : wNorm (4 / 3) c x ≤ 1)
    (hy : wNorm (4 / 3) c y ≤ 1)
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens c x z) ∈ Finset.Icc (-(N : ℤ)) N)
    (hb' : ∀ z, y z ≠ 0 → pair_bin (pair_dens c y z) ∈ Finset.Icc (-(N : ℤ)) N) (hm : 0 < m)
    (Y : Matrix (Site l) (Site l) ℂ) :
    ∑ w, pair_cmp2 N m c x y w * ‖pair_val c Y w - y ⬝ᵥ (Y *ᵥ x)‖ ^ 2 ≤
      2 * ((m : ℝ)⁻¹ * (∑ z, ‖(y ᵥ* Y) z‖ ^ 2 * pair_g c x z) +
        (m : ℝ)⁻¹ * (∑ z, ‖(Y *ᵥ x) z‖ ^ 2 * pair_g c y z) +
        ((m : ℝ)⁻¹) ^ 2 * ∑ z, pair_g c x z * ∑ a, ‖Y a z‖ ^ 2 * pair_g c y a) := by
  have hmi : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
  set P := pair_pi (pair_cmp (N := N) c x) m with hP
  set P' := pair_pi (pair_cmp (N := N) c y) m with hP'
  have hPn : ∀ w, 0 ≤ P w := pair_pi_nonneg (pair_cmp_law hc hx hb).1
  have hPn' : ∀ w, 0 ≤ P' w := pair_pi_nonneg (pair_cmp_law hc hy hb').1
  have hP1 : ∑ w, P w = 1 := pair_pi_sum (pair_cmp_law hc hx hb).2
  have hP1' : ∑ w, P' w = 1 := pair_pi_sum (pair_cmp_law hc hy hb').2
  have hsw : ∑ w, pair_cmp2 N m c x y w * ‖pair_val c Y w - y ⬝ᵥ (Y *ᵥ x)‖ ^ 2 =
      ∑ w', P' w' * ∑ w, P w * ‖pair_val c Y (w, w') - y ⬝ᵥ (Y *ᵥ x)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by simp only [pair_cmp2, pair_two, ← hP, ← hP']; ring
  have h1 : ∀ w', ∑ w, P w * ‖pair_val c Y (w, w') - y ⬝ᵥ (Y *ᵥ x)‖ ^ 2 ≤
      2 * ((m : ℝ)⁻¹ * ∑ z, ‖(pair_mean c w' ᵥ* Y) z‖ ^ 2 * pair_g c x z) +
        2 * ‖(Y *ᵥ x) ⬝ᵥ pair_mean c w' - (Y *ᵥ x) ⬝ᵥ y‖ ^ 2 := fun w' => by
    have h2 := pair_mean_var hc hx hb hm (pair_mean c w' ᵥ* Y)
    calc _ ≤ ∑ w, (2 * (P w * ‖(pair_mean c w' ᵥ* Y) ⬝ᵥ pair_mean c w -
            (pair_mean c w' ᵥ* Y) ⬝ᵥ x‖ ^ 2) +
          P w * (2 * ‖(Y *ᵥ x) ⬝ᵥ pair_mean c w' - (Y *ᵥ x) ⬝ᵥ y‖ ^ 2)) := by
          refine Finset.sum_le_sum fun w _ => ?_
          have e : pair_val c Y (w, w') - y ⬝ᵥ (Y *ᵥ x) =
              ((pair_mean c w' ᵥ* Y) ⬝ᵥ pair_mean c w - (pair_mean c w' ᵥ* Y) ⬝ᵥ x) +
                ((Y *ᵥ x) ⬝ᵥ pair_mean c w' - (Y *ᵥ x) ⬝ᵥ y) := by
            rw [pair_val, ← dotProduct_mulVec, ← dotProduct_mulVec,
              dotProduct_comm (Y *ᵥ x) (pair_mean c w'), dotProduct_comm (Y *ᵥ x) y]
            ring
          rw [e]
          have h3 := norm_add_le ((pair_mean c w' ᵥ* Y) ⬝ᵥ pair_mean c w -
            (pair_mean c w' ᵥ* Y) ⬝ᵥ x) ((Y *ᵥ x) ⬝ᵥ pair_mean c w' - (Y *ᵥ x) ⬝ᵥ y)
          have h4 := (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (add_sq_le (R := ℝ))
          have h5 := mul_le_mul_of_nonneg_left h4 (hPn w)
          linarith
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hP1, one_mul]
          linarith
  have h2 : ∑ w', P' w' * ∑ z, ‖(pair_mean c w' ᵥ* Y) z‖ ^ 2 * pair_g c x z ≤
      (∑ z, ‖(y ᵥ* Y) z‖ ^ 2 * pair_g c x z) +
        (m : ℝ)⁻¹ * ∑ z, pair_g c x z * ∑ a, ‖Y a z‖ ^ 2 * pair_g c y a := by
    have e1 : ∑ w', P' w' * ∑ z, ‖(pair_mean c w' ᵥ* Y) z‖ ^ 2 * pair_g c x z =
        ∑ z, pair_g c x z * ∑ w', P' w' * ‖(fun a => Y a z) ⬝ᵥ pair_mean c w'‖ ^ 2 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w' _ => ?_
      rw [show (pair_mean c w' ᵥ* Y) z = pair_mean c w' ⬝ᵥ fun a => Y a z from rfl,
        dotProduct_comm]
      ring
    rw [e1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have h3 := mul_le_mul_of_nonneg_left (pair_mean_second hc hy hb' hm fun a => Y a z)
      (pair_g_nonneg (c := c) (x := x) z)
    refine h3.trans (le_of_eq ?_)
    rw [show (y ᵥ* Y) z = y ⬝ᵥ fun a => Y a z from rfl, dotProduct_comm y]
    ring
  have h3 := pair_mean_var hc hy hb' hm (Y *ᵥ x)
  rw [hsw]
  calc _ ≤ ∑ w', P' w' * (2 * ((m : ℝ)⁻¹ * ∑ z, ‖(pair_mean c w' ᵥ* Y) z‖ ^ 2 * pair_g c x z) +
        2 * ‖(Y *ᵥ x) ⬝ᵥ pair_mean c w' - (Y *ᵥ x) ⬝ᵥ y‖ ^ 2) :=
        Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (h1 w') (hPn' w')
    _ = 2 * ((m : ℝ)⁻¹ * ∑ w', P' w' * ∑ z, ‖(pair_mean c w' ᵥ* Y) z‖ ^ 2 * pair_g c x z) +
        2 * ∑ w', P' w' * ‖(Y *ᵥ x) ⬝ᵥ pair_mean c w' - (Y *ᵥ x) ⬝ᵥ y‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w' _ => by ring
    _ ≤ _ := by
        have h4 := mul_le_mul_of_nonneg_left h2 hmi
        have e : (m : ℝ)⁻¹ * ((∑ z, ‖(y ᵥ* Y) z‖ ^ 2 * pair_g c x z) +
          (m : ℝ)⁻¹ * ∑ z, pair_g c x z * ∑ a, ‖Y a z‖ ^ 2 * pair_g c y a) =
          (m : ℝ)⁻¹ * (∑ z, ‖(y ᵥ* Y) z‖ ^ 2 * pair_g c x z) + ((m : ℝ)⁻¹) ^ 2 *
            ∑ z, pair_g c x z * ∑ a, ‖Y a z‖ ^ 2 * pair_g c y a := by ring
        rw [e] at h4
        linarith

/-- Hölder: `Σ|v_z|²g_z ≤ ‖v‖²_{4,c}‖g‖_{L²(c)}`. -/
theorem pair_four_two (hc : ∀ a, 0 < c a) (v : Site l → ℂ) {g : Site l → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hg : ∑ z, c z * g z ^ 2 ≤ S ^ 2) : ∑ z, ‖v z‖ ^ 2 * g z ≤ wNorm 4 c v ^ 2 * S := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun z => ‖v z‖ ^ 2 / Real.sqrt (c z))
    (fun z => Real.sqrt (c z) * g z)
  have e1 : ∀ z, ‖v z‖ ^ 2 / Real.sqrt (c z) * (Real.sqrt (c z) * g z) = ‖v z‖ ^ 2 * g z :=
    fun z => by have := Real.sqrt_pos.2 (hc z); field_simp
  have e2 : ∀ z, (‖v z‖ ^ 2 / Real.sqrt (c z)) ^ 2 = ‖v z‖ ^ 4 / c z := fun z => by
    rw [div_pow, Real.sq_sqrt (hc z).le]; ring
  have e3 : ∀ z, (Real.sqrt (c z) * g z) ^ 2 = c z * g z ^ 2 := fun z => by
    rw [mul_pow, Real.sq_sqrt (hc z).le]
  simp only [e1, e2, e3] at h
  refine h.trans (mul_le_mul (le_of_eq ?_) (Real.sqrt_le_iff.2 ⟨hS, hg⟩) (Real.sqrt_nonneg _)
    (sq_nonneg _))
  rw [← pair_w_four_pow hc, show wNorm 4 c v ^ 4 = (wNorm 4 c v ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

/-- The transposed action of a matrix with `‖Y‖_mix ≤ t`: `‖Yᵀy‖_{4,c} ≤ t‖y‖_{4/3,c}`. -/
theorem pair_mix_vecMul (hc : ∀ a, 0 < c a) {Y : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : MixLe c Y t) (y : Site l → ℂ) : wNorm 4 c (y ᵥ* Y) ≤ t * wNorm (4 / 3) c y := by
  have hy := pair_w_nonneg (4 / 3) hc y
  refine pair_dual_four hc _ (mul_nonneg ht hy) fun u => ?_
  have e : ∑ a, u a * (y ᵥ* Y) a = y ⬝ᵥ (Y *ᵥ u) := by
    rw [dotProduct_mulVec, dotProduct_comm]; rfl
  rw [e]
  refine (pair_dot_le hc y _).trans ?_
  calc wNorm (4 / 3) c y * wNorm 4 c (Y *ᵥ u) ≤ wNorm (4 / 3) c y * (t * wNorm (4 / 3) c u) :=
        mul_le_mul_of_nonneg_left (h u) hy
    _ = _ := by ring

/-- The squared error in the bounds of (14.19) [wa:bounds]: if `‖1_JY1_I‖_mix ≤ t`,
`‖1_JYe_z‖_{4,c} ≤ s√(Kc_z)` for `z ∈ I` and `∫g_xdc ≤ G`, the squared error is at most
`64(1+N)²(2t²/m + s²KG/m²)`. -/
theorem pair_error_le {y : Site l → ℂ} {J : Finset (Site l)} {lam lam' : ℝ} (hc : ∀ a, 0 < c a)
    (hx : Pair_Arg c I lam x) (hy : Pair_Arg c J lam' y)
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens c x z) ∈ Finset.Icc (-(N : ℤ)) N)
    (hb' : ∀ z, y z ≠ 0 → pair_bin (pair_dens c y z) ∈ Finset.Icc (-(N : ℤ)) N) (hm : 0 < m)
    {Y : Matrix (Site l) (Site l) ℂ} {t s K G : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hmix : MixLe c (restr J * Y * restr I) t)
    (hcol : ∀ z ∈ I, wNorm 4 c (restr J *ᵥ fun a => Y a z) ≤ s * Real.sqrt (K * c z))
    (hG : ∑ z, c z * pair_g c x z ≤ G) :
    ∑ w, pair_cmp2 N m c x y w * ‖pair_val c Y w - y ⬝ᵥ (Y *ᵥ x)‖ ^ 2 ≤
      64 * (1 + N : ℝ) ^ 2 * (2 * t ^ 2 / m + s ^ 2 * K * G / m ^ 2) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set S : ℝ := 32 * (1 + N : ℝ) ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have hg := pair_g_two hc hx.norm hb
  have hg' := pair_g_two hc hy.norm hb'
  rw [← hS] at hg hg'
  have hn := pair_w_nonneg (4 / 3) hc x
  have hn' := pair_w_nonneg (4 / 3) hc y
  have hrx : restr I *ᵥ x = x := by
    funext z; rw [pair_restr_apply]; split_ifs with h
    · rfl
    · exact (hx.supp z h).symm
  -- the first linear term
  have h1 : ∑ z, ‖(y ᵥ* Y) z‖ ^ 2 * pair_g c x z ≤ t ^ 2 * S := by
    have e : ∑ z, ‖(y ᵥ* Y) z‖ ^ 2 * pair_g c x z =
        ∑ z, ‖(y ᵥ* (restr J * Y * restr I)) z‖ ^ 2 * pair_g c x z := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : z ∈ I
      · congr 3
        change ∑ a, y a * Y a z = ∑ a, y a * (restr J * Y * restr I) a z
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [restr, mul_diagonal, diagonal_mul, ite_eq_left h, mul_one]
        by_cases ha : a ∈ J
        · rw [ite_eq_left ha, one_mul]
        · rw [hy.supp a ha]; simp
      · rw [pair_g_zero (hx.supp z h), mul_zero, mul_zero]
    rw [e]
    refine (pair_four_two hc _ hS0 hg).trans (mul_le_mul_of_nonneg_right ?_ hS0)
    exact pow_le_pow_left₀ (pair_w_nonneg 4 hc _) ((pair_mix_vecMul hc ht hmix y).trans
      (mul_le_of_le_one_right ht hy.norm)) 2
  -- the second linear term
  have h2 : ∑ z, ‖(Y *ᵥ x) z‖ ^ 2 * pair_g c y z ≤ t ^ 2 * S := by
    have e : ∑ z, ‖(Y *ᵥ x) z‖ ^ 2 * pair_g c y z =
        ∑ z, ‖((restr J * Y * restr I) *ᵥ x) z‖ ^ 2 * pair_g c y z := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : z ∈ J
      · rw [← mulVec_mulVec, hrx, ← mulVec_mulVec, pair_restr_apply, ite_eq_left h]
      · rw [pair_g_zero (hy.supp z h), mul_zero, mul_zero]
    rw [e]
    refine (pair_four_two hc _ hS0 hg').trans (mul_le_mul_of_nonneg_right ?_ hS0)
    exact pow_le_pow_left₀ (pair_w_nonneg 4 hc _) ((hmix x).trans
      (mul_le_of_le_one_right ht hx.norm)) 2
  -- the product term
  have h3 : ∑ z, pair_g c x z * ∑ a, ‖Y a z‖ ^ 2 * pair_g c y a ≤ s ^ 2 * K * S * G := by
    have h4 : ∀ z, pair_g c x z * ∑ a, ‖Y a z‖ ^ 2 * pair_g c y a ≤
        s ^ 2 * K * S * (c z * pair_g c x z) := fun z => by
      by_cases h : z ∈ I
      · have e : ∑ a, ‖Y a z‖ ^ 2 * pair_g c y a =
            ∑ a, ‖(restr J *ᵥ fun a => Y a z) a‖ ^ 2 * pair_g c y a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a ∈ J
          · rw [pair_restr_apply, ite_eq_left ha]
          · rw [pair_g_zero (hy.supp a ha), mul_zero, mul_zero]
        have h5 : ∑ a, ‖Y a z‖ ^ 2 * pair_g c y a ≤ (s * Real.sqrt (K * c z)) ^ 2 * S := by
          rw [e]
          exact (pair_four_two hc _ hS0 hg').trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (pair_w_nonneg 4 hc _) (hcol z h) 2) hS0)
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hK (hc z).le)] at h5
        calc _ ≤ pair_g c x z * (s ^ 2 * (K * c z) * S) :=
              mul_le_mul_of_nonneg_left h5 (pair_g_nonneg z)
          _ = _ := by ring
      · rw [pair_g_zero (hx.supp z h), zero_mul, mul_zero, mul_zero]
    refine (Finset.sum_le_sum fun z _ => h4 z).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hG (by positivity)
  refine (pair_error hc hx.norm hy.norm hb hb' hm Y).trans ?_
  calc _ ≤ 2 * ((m : ℝ)⁻¹ * (t ^ 2 * S) + (m : ℝ)⁻¹ * (t ^ 2 * S) +
        ((m : ℝ)⁻¹) ^ 2 * (s ^ 2 * K * S * G)) := by gcongr
    _ = _ := by rw [hS]; field_simp; ring

/-! ### The prior and the relative entropy -/

private theorem pair_bin_sum (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (2 : ℝ) ^ (-|(j : ℝ)|) = 3 - 2 * (2 : ℝ) ^ (-(N : ℝ)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    have e : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [e, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; push_cast; omega), ih]
    have h1 : |(((-((N + 1 : ℕ) : ℤ)) : ℤ) : ℝ)| = (N : ℝ) + 1 := by
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
    have h2 : |((((N + 1 : ℕ) : ℤ)) : ℝ)| = (N : ℝ) + 1 := by
      push_cast; rw [abs_of_nonneg (by positivity)]
    rw [h1, h2]
    have h3 : (2 : ℝ) ^ (-(N : ℝ)) = 2 * (2 : ℝ) ^ (-((N : ℝ) + 1)) := by
      rw [show -(N : ℝ) = 1 + -((N : ℝ) + 1) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    push_cast
    rw [h3]; ring

private theorem pair_prior0_sum (I : Finset (Site l)) :
    (∀ a, 0 ≤ pair_prior0 (N := N) I a) ∧ ∑ a, pair_prior0 (N := N) I a ≤ 1 / 2 := by
  classical
  constructor
  · intro a; unfold pair_prior0; split_ifs
    · positivity
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    have h1 : ∀ z, ∑ b : {j : ℤ // j ∈ Finset.Icc (-(N : ℤ)) N} × Fin 4,
        pair_prior0 (N := N) I (z, b) ≤ if z ∈ I then 12 * (24 * (I.card : ℝ))⁻¹ else 0 :=
        fun z => by
      rw [Fintype.sum_prod_type]
      by_cases h : z ∈ I
      · simp only [pair_prior0, h, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N) (fun j => ((4 : ℕ) : ℝ) *
          ((24 * (I.card : ℝ))⁻¹ * (2 : ℝ) ^ (-|(j : ℝ)|))), ← Finset.mul_sum, ← Finset.mul_sum,
          pair_bin_sum]
        have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(N : ℝ)) := by positivity
        have h3 : (0 : ℝ) ≤ (24 * (I.card : ℝ))⁻¹ := by positivity
        push_cast
        nlinarith [mul_nonneg h3 h2.le]
      · simp [pair_prior0, h]
    refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos I.card with h | h
    · rw [h]; norm_num
    · have : (0 : ℝ) < I.card := Nat.cast_pos.2 h
      field_simp; norm_num

/-- The prior of one draw is a probability law. -/
theorem pair_prior_law (I : Finset (Site l)) :
    (∀ a : Pair_Label l N, 0 ≤ pair_prior I a) ∧ ∑ a : Pair_Label l N, pair_prior I a = 1 := by
  obtain ⟨h1, h2⟩ := pair_prior0_sum (N := N) I
  constructor
  · rintro (_ | a)
    · change 0 ≤ 1 - _; linarith
    · exact h1 a
  · rw [Fintype.sum_option]
    change 1 - _ + ∑ a, pair_prior0 I a = 1
    ring

/-- The logarithm of the likelihood ratio of one draw is at most `1` at the label `none`, and at
most `log(6V) + 2|j|` in the bin `j`. -/
def pair_llr {N : ℕ} (V : ℝ) : Pair_Label l N → ℝ
  | none => 1
  | some (_, j, _) => Real.log (6 * V) + 2 * |((j : ℤ) : ℝ)|

/-- The relative entropy of one draw, §14.9: if `|I|c_z ≤ V` on `I` with `V ≥ 1`, the comparison law
is at most `e^Λ` times the prior, `Λ ≥ 0`, and the mean of `Λ` is at most `2 + log(V)/4`. -/
theorem pair_entropy_one (hc : ∀ a, 0 < c a) {lam : ℝ} (hx : Pair_Arg c I lam x)
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens c x z) ∈ Finset.Icc (-(N : ℤ)) N) {V : ℝ}
    (hV : 1 ≤ V) (hI : ∀ z ∈ I, (I.card : ℝ) * c z ≤ V) :
    (∀ a : Pair_Label l N, 0 ≤ pair_llr V a) ∧
      (∀ a : Pair_Label l N, pair_cmp c x a ≤ Real.exp (pair_llr V a) * pair_prior I a) ∧
      ∑ a : Pair_Label l N, pair_cmp c x a * pair_llr V a ≤ 2 + Real.log V / 4 := by
  have hlV : 0 ≤ Real.log V := Real.log_nonneg hV
  have hl6 : Real.log (6 * V) = Real.log 6 + Real.log V :=
    Real.log_mul (by norm_num) (by linarith)
  have hl60 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hl62 : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    calc (6 : ℝ) ≤ 2.7 ^ 2 := by norm_num
      _ ≤ Real.exp 1 ^ 2 := by gcongr; linarith
      _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | ⟨z, j, e⟩)
    · exact zero_le_one
    · change 0 ≤ Real.log (6 * V) + 2 * |((j : ℤ) : ℝ)|
      have := abs_nonneg ((j : ℤ) : ℝ)
      linarith
  · rintro (_ | ⟨z, j, e⟩)
    · change 1 - ∑ z, pair_wt c x z ≤ Real.exp 1 * (1 - ∑ a, pair_prior0 I a)
      have h1 := (pair_prior0_sum (N := N) I).2
      have h2 := Real.exp_one_gt_d9
      have h3 : 0 ≤ ∑ z, pair_wt c x z := Finset.sum_nonneg fun z _ => (pair_wt_le hc z).1
      nlinarith
    · change (if pair_bin (pair_dens c x z) = j then _ else _) ≤
        Real.exp (Real.log (6 * V) + 2 * |((j : ℤ) : ℝ)|) * pair_prior0 I (z, j, e)
      have hR : 0 ≤ Real.exp (Real.log (6 * V) + 2 * |((j : ℤ) : ℝ)|) *
          pair_prior0 I (z, j, e) :=
        mul_nonneg (Real.exp_pos _).le ((pair_prior0_sum (N := N) I).1 _)
      split_ifs with hj
      swap
      · exact hR
      by_cases h : x z = 0
      · rw [show pair_wt c x z = 0 by simp [pair_wt, pair_dens_zero h], zero_mul]; exact hR
      have hzI : z ∈ I := by by_contra h'; exact h (hx.supp z h')
      have hcard : (0 : ℝ) < I.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨z, hzI⟩)
      have ht := pair_dens_pos hc h
      have hz := hc z
      have hphw := (pair_phw_facts (pair_unit_le (x z))).1 e
      obtain ⟨-, h2⟩ := pair_bin_spec ht
      rw [hj] at h2
      set t := pair_dens c x z with htd
      set a : ℝ := ((j : ℤ) : ℝ) with ha
      have hq : (2 : ℝ) ^ (-(|a| / 3)) ≤ pair_q j / 4 := by
        rw [pair_q, ← ha]
        have h3 : (2 : ℝ) ^ (-(|a| / 3)) ≤ (2 : ℝ) ^ (-a / 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have := le_abs_self a; linarith)
        have h4 : (1 : ℝ) ≤ (1 + |a|) ^ 2 := one_le_pow₀ (by have := abs_nonneg a; linarith)
        have h5 : (0 : ℝ) < (2 : ℝ) ^ (-a / 3) := by positivity
        nlinarith
      have ht2 : t ≤ 2 * (2 : ℝ) ^ |a| := by
        refine h2.le.trans ?_
        rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
        gcongr
        · norm_num
        · exact le_abs_self a
      have hwt : pair_wt c x z ≤ c z * ((2 : ℝ) ^ (4 / 3 * |a|) / 2) := by
        rw [pair_wt, ← htd, hj, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hz.le
        rw [div_le_iff₀ (pair_q_pos _)]
        have h6 : (2 : ℝ) ^ (4 / 3 * |a|) * (2 : ℝ) ^ (-(|a| / 3)) = (2 : ℝ) ^ |a| := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        calc t ≤ 2 * ((2 : ℝ) ^ (4 / 3 * |a|) * (2 : ℝ) ^ (-(|a| / 3))) := by rw [h6]; exact ht2
          _ ≤ 2 * ((2 : ℝ) ^ (4 / 3 * |a|) * (pair_q j / 4)) := by gcongr
          _ = _ := by ring
      have hexp : 6 * V * ((2 : ℝ) ^ (4 / 3 * |a|) * (2 : ℝ) ^ |a|) ≤
          Real.exp (Real.log (6 * V) + 2 * |a|) := by
        rw [Real.exp_add, Real.exp_log (by linarith)]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [← Real.rpow_add (by norm_num), Real.rpow_def_of_pos (by norm_num)]
        refine Real.exp_le_exp.2 ?_
        have := Real.log_two_lt_d9
        nlinarith [abs_nonneg a]
      have hinv : (2 : ℝ) ^ |a| * (2 : ℝ) ^ (-|a|) = 1 := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      have hpr : pair_prior0 I (z, j, e) = (24 * (I.card : ℝ))⁻¹ * (2 : ℝ) ^ (-|a|) := by
        simp only [pair_prior0, hzI, ite_true]; rfl
      rw [hpr]
      calc _ ≤ c z * ((2 : ℝ) ^ (4 / 3 * |a|) / 2) * (1 / 2) :=
            mul_le_mul hwt hphw.2 hphw.1 (by positivity)
        _ = (I.card : ℝ) * c z * (6 * (2 : ℝ) ^ (4 / 3 * |a|) * (24 * (I.card : ℝ))⁻¹) := by
            field_simp; norm_num
        _ ≤ V * (6 * (2 : ℝ) ^ (4 / 3 * |a|) * (24 * (I.card : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_right (hI z hzI) (by positivity)
        _ = 6 * V * ((2 : ℝ) ^ (4 / 3 * |a|) * (2 : ℝ) ^ |a|) *
            ((24 * (I.card : ℝ))⁻¹ * (2 : ℝ) ^ (-|a|)) := by
            linear_combination (-(6 * V * (2 : ℝ) ^ (4 / 3 * |a|) * (24 * (I.card : ℝ))⁻¹)) * hinv
        _ ≤ _ := mul_le_mul_of_nonneg_right hexp (by positivity)
  · have h := pair_cmp_sum (E := ℝ) hb 1 (fun _ j _ => Real.log (6 * V) + 2 * |(j : ℝ)|)
      (pair_llr V) rfl fun _ _ _ => rfl
    simp only [smul_eq_mul, mul_one, ← Finset.sum_mul, (pair_phw_facts (pair_unit_le _)).2,
      one_mul] at h
    rw [h]
    have h1 : ∑ z, pair_wt c x z * (Real.log (6 * V) + 2 * |(pair_bin (pair_dens c x z) : ℝ)|) ≤
        (Real.log (6 * V) + 2) *
          ∑ z, pair_wt c x z * (1 + |(pair_bin (pair_dens c x z) : ℝ)|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have h2 := (pair_wt_le (x := x) hc z).1
      have h3 := abs_nonneg (pair_bin (pair_dens c x z) : ℝ)
      have h4 : Real.log (6 * V) + 2 * |(pair_bin (pair_dens c x z) : ℝ)| ≤
          (Real.log (6 * V) + 2) * (1 + |(pair_bin (pair_dens c x z) : ℝ)|) := by
        have : 0 ≤ Real.log (6 * V) := by linarith
        nlinarith
      calc _ ≤ pair_wt c x z * ((Real.log (6 * V) + 2) *
            (1 + |(pair_bin (pair_dens c x z) : ℝ)|)) := mul_le_mul_of_nonneg_left h4 h2
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left (pair_wt_sum hc hx.norm)
      (by linarith : 0 ≤ Real.log (6 * V) + 2)
    have h3 : 0 ≤ ∑ z, pair_wt c x z := Finset.sum_nonneg fun z _ => (pair_wt_le hc z).1
    linarith

/-- The relative entropy of the two lists, §14.9: the comparison law of the two lists is at most
`e^Λ` times the prior with `Λ ≥ 0` of mean at most `m(4 + log(V)/2)`. -/
theorem pair_entropy {y : Site l → ℂ} {J : Finset (Site l)} {lam lam' : ℝ} (hc : ∀ a, 0 < c a)
    (hx : Pair_Arg c I lam x) (hy : Pair_Arg c J lam' y)
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens c x z) ∈ Finset.Icc (-(N : ℤ)) N)
    (hb' : ∀ z, y z ≠ 0 → pair_bin (pair_dens c y z) ∈ Finset.Icc (-(N : ℤ)) N) {V : ℝ}
    (hV : 1 ≤ V) (hI : ∀ z ∈ I, (I.card : ℝ) * c z ≤ V) (hJ : ∀ z ∈ J, (J.card : ℝ) * c z ≤ V) :
    ∃ L : (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N) → ℝ, (∀ w, 0 ≤ L w) ∧
      (∀ w, pair_cmp2 N m c x y w ≤ Real.exp (L w) * pair_prior2 N m I J w) ∧
      ∑ w, pair_cmp2 N m c x y w * L w ≤ m * (4 + Real.log V / 2) := by
  obtain ⟨h1, h2, h3⟩ := pair_entropy_one hc hx hb hV hI
  obtain ⟨-, h2', h3'⟩ := pair_entropy_one hc hy hb' hV hJ
  have hP := pair_cmp_law hc hx.norm hb
  have hP' := pair_cmp_law hc hy.norm hb'
  have hdom : ∀ (p q : Pair_Label l N → ℝ), (∀ a, 0 ≤ p a) →
      (∀ a, p a ≤ Real.exp (pair_llr V a) * q a) → ∀ w : Fin m → Pair_Label l N,
      pair_pi p m w ≤ Real.exp (∑ i, pair_llr V (w i)) * pair_pi q m w := fun p q h0 h w => by
    rw [Real.exp_sum, pair_pi, pair_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => h0 _) fun i _ => h _
  have hmean : ∀ p : Pair_Label l N → ℝ, ∑ a, p a = 1 →
      ∑ w : Fin m → Pair_Label l N, pair_pi p m w * ∑ i, pair_llr V (w i) =
        m * ∑ a, p a * pair_llr V a := fun p hp => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [pair_pi_coord hp]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  refine ⟨fun w => (∑ i, pair_llr V (w.1 i)) + ∑ i, pair_llr V (w.2 i), fun w =>
    add_nonneg (Finset.sum_nonneg fun i _ => h1 _) (Finset.sum_nonneg fun i _ => h1 _),
    fun w => ?_, ?_⟩
  · rw [Real.exp_add]
    calc _ ≤ (Real.exp (∑ i, pair_llr V (w.1 i)) * pair_pi (pair_prior I) m w.1) *
          (Real.exp (∑ i, pair_llr V (w.2 i)) * pair_pi (pair_prior J) m w.2) :=
          mul_le_mul (hdom _ _ hP.1 h2 w.1) (hdom _ _ hP'.1 h2' w.2)
            (pair_pi_nonneg hP'.1 _) (mul_nonneg (Real.exp_pos _).le
              (pair_pi_nonneg (pair_prior_law I).1 _))
      _ = _ := by simp only [pair_prior2, pair_two]; ring
  · have e1 := pair_two_mul (pair_pi (pair_cmp (N := N) c x) m) (fun w => ∑ i, pair_llr V (w i))
      (pair_pi (pair_cmp (N := N) c y) m) (fun _ => 1)
    have e2 := pair_two_mul (pair_pi (pair_cmp (N := N) c x) m) (fun _ => 1)
      (pair_pi (pair_cmp (N := N) c y) m) (fun w => ∑ i, pair_llr V (w i))
    simp only [mul_one, one_mul, pair_pi_sum hP.2, pair_pi_sum hP'.2, hmean _ hP.2,
      hmean _ hP'.2] at e1 e2
    simp only [mul_add, Finset.sum_add_distrib, pair_cmp2]
    rw [e1, e2]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_le_mul_of_nonneg_left h3 hm0, mul_le_mul_of_nonneg_left h3' hm0]

/-! ### Detection by a fixed list -/

open Classical in
/-- §14.9, the two independent samples: if the bilinear form of `Y` on `x, y` is at least `v` and
the bounds of (14.19) [wa:bounds] make the squared error at most `v²/16`, then for every
nonnegative functional `Br` of the two lists with comparison mean at most `B`, the prior gives
weight at least `e^{−m(8 + log V) − 1}` to the lists with bilinear form at least `v/2` and
`Br ≤ 4B`. -/
theorem pair_sample {y : Site l → ℂ} {J : Finset (Site l)} (hc : ∀ a, 0 < c a)
    (hx : Pair_Arg c I ((2 : ℝ) ^ (-(N : ℝ))) x) (hy : Pair_Arg c J ((2 : ℝ) ^ (-(N : ℝ))) y)
    (hN : ∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ c z) (hm : 0 < m) {V : ℝ} (hV : 1 ≤ V)
    (hI : ∀ z ∈ I, (I.card : ℝ) * c z ≤ V) (hJ : ∀ z ∈ J, (J.card : ℝ) * c z ≤ V)
    {Y : Matrix (Site l) (Site l) ℂ} {t s K G v : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hmix : MixLe c (restr J * Y * restr I) t)
    (hcol : ∀ z ∈ I, wNorm 4 c (restr J *ᵥ fun a => Y a z) ≤ s * Real.sqrt (K * c z))
    (hG : ∑ z, c z * pair_g c x z ≤ G) (hv0 : 0 ≤ v) (hv : v ≤ ‖y ⬝ᵥ (Y *ᵥ x)‖)
    (herr : 1024 * (1 + N : ℝ) ^ 2 * (2 * t ^ 2 / m + s ^ 2 * K * G / m ^ 2) ≤ v ^ 2)
    (Br : (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N) → ℝ) (hBr : ∀ w, 0 ≤ Br w) {B : ℝ}
    (hB : ∑ w, pair_cmp2 N m c x y w * Br w ≤ B) :
    Real.exp (-(m * (8 + Real.log V) + 1)) ≤
      ∑ w ∈ Finset.univ.filter (fun w => v / 2 ≤ ‖pair_val c Y w‖ ∧ Br w ≤ 4 * B),
        pair_prior2 N m I J w := by
  have hb := fun z => hx.pair_bins hc hN (z := z)
  have hb' := fun z => hy.pair_bins hc hN (z := z)
  have hP := pair_cmp_law hc hx.norm hb
  have hP' := pair_cmp_law hc hy.norm hb'
  have hlaw := pair_two_law (pair_pi_nonneg (m := m) hP.1) (pair_pi_sum hP.2)
    (pair_pi_nonneg (m := m) hP'.1) (pair_pi_sum hP'.2)
  obtain ⟨L, hL0, hL1, hL2⟩ := pair_entropy (m := m) hc hx hy hb hb' hV hI hJ
  have he := pair_error_le hc hx hy hb hb' hm ht hK hmix hcol hG
  have hjoint := pair_joint (P := pair_cmp2 N m c x y)
    (f := fun w => ‖pair_val c Y w - y ⬝ᵥ (Y *ᵥ x)‖ ^ 2) (g := Br) (T := v ^ 2 / 4) hlaw.1 hlaw.2
    (fun w => sq_nonneg _) hBr (by positivity) (he.trans (by linarith)) hB
  have hch := pair_change hlaw.1 hL0 hL1 hL2 _ hjoint
  have hprior : ∀ w, 0 ≤ pair_prior2 N m I J w := fun w =>
    mul_nonneg (pair_pi_nonneg (pair_prior_law I).1 _) (pair_pi_nonneg (pair_prior_law J).1 _)
  calc _ = Real.exp (-(2 * (m * (4 + Real.log V / 2)) + 1)) := by congr 2; ring
    _ ≤ _ := hch
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => hprior w
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, h2⟩
      have h3 : ‖pair_val c Y w - y ⬝ᵥ (Y *ᵥ x)‖ ≤ v / 2 :=
        le_of_pow_le_pow_left₀ two_ne_zero (by linarith) (h1.trans_eq (by ring))
      have h4 := norm_sub_norm_le (y ⬝ᵥ (Y *ᵥ x)) (pair_val c Y w)
      rw [norm_sub_rev] at h4
      linarith

/-- A smaller lower bound of the densities. -/
theorem Pair_Arg.pair_lower {lam lam' : ℝ} (A : Pair_Arg c I lam x) (h : lam' ≤ lam) :
    Pair_Arg c I lam' x :=
  ⟨A.supp, A.norm, fun z hz =>
    (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans (A.dens z hz)⟩

private theorem pair_restr_eq (h : ∀ z, z ∉ I → x z = 0) : restr I *ᵥ x = x := by
  funext z; rw [pair_restr_apply]; split_ifs with hz
  · rfl
  · exact (h z hz).symm

/-- The deletion of the low densities on sets of mass at most `V`, §14.9: it costs `2tV^{1/4}g` in
the detected value when `‖1_JY1_I‖_mix ≤ t`, and leaves densities at least `g³`. -/
theorem Pair_Wit.pair_args {J : Finset (Site l)} (hc : ∀ a, 0 < c a)
    {Y : Matrix (Site l) (Site l) ℂ} {lam v t V g : ℝ} (h : Pair_Wit c Y I J lam v)
    (hI : ∑ a ∈ I, c a ≤ V) (hJ : ∑ a ∈ J, c a ≤ V) (ht : 0 ≤ t)
    (hmix : MixLe c (restr J * Y * restr I) t) (hg : 0 ≤ g) :
    ∃ x y, Pair_Arg c I (g ^ 3) x ∧ Pair_Arg c J (g ^ 3) y ∧
      v - 2 * t * V ^ (1 / 4 : ℝ) * g ≤ ‖y ⬝ᵥ (Y *ᵥ x)‖ := by
  obtain ⟨x, y, h1, h2, h3, h4, -, -, h7⟩ := h
  obtain ⟨xh, xl, hx, hx0, hx1, hx2, hx3⟩ := pair_thin hc h3 hg
  obtain ⟨yh, yl, hy, hy0, hy1, hy2, hy3⟩ := pair_thin hc h4 hg
  have sxh : ∀ z, z ∉ I → xh z = 0 := fun z hz => hx0 z (h1 z hz)
  have syh : ∀ z, z ∉ J → yh z = 0 := fun z hz => hy0 z (h2 z hz)
  have sxl : ∀ z, z ∉ I → xl z = 0 := fun z hz => by
    have := congrFun hx z
    rw [h1 z hz, Pi.add_apply, sxh z hz, zero_add] at this
    exact this.symm
  have syl : ∀ z, z ∉ J → yl z = 0 := fun z hz => by
    have := congrFun hy z
    rw [h2 z hz, Pi.add_apply, syh z hz, zero_add] at this
    exact this.symm
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun a _ => (hc a).le).trans hI
  have hVg : 0 ≤ V ^ (1 / 4 : ℝ) * g := by positivity
  have nxl : wNorm (4 / 3) c xl ≤ V ^ (1 / 4 : ℝ) * g := by
    have := pair_cell_fourThirds hc hI xl
    rw [pair_restr_eq sxl] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx3 (by positivity))
  have nyl : wNorm (4 / 3) c yl ≤ V ^ (1 / 4 : ℝ) * g := by
    have := pair_cell_fourThirds hc hJ yl
    rw [pair_restr_eq syl] at this
    exact this.trans (mul_le_mul_of_nonneg_left hy3 (by positivity))
  have key : ∀ u w : Site l → ℂ, (∀ z, z ∉ I → u z = 0) → (∀ z, z ∉ J → w z = 0) →
      ‖w ⬝ᵥ (Y *ᵥ u)‖ ≤ wNorm (4 / 3) c w * (t * wNorm (4 / 3) c u) := fun u w hu hw => by
    have e : w ⬝ᵥ (Y *ᵥ u) = w ⬝ᵥ ((restr J * Y * restr I) *ᵥ u) := by
      rw [← mulVec_mulVec, pair_restr_eq hu, ← mulVec_mulVec]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [pair_restr_apply]
      split_ifs with hz
      · rfl
      · rw [hw z hz]; simp
    rw [e]
    exact (pair_dot_le hc w _).trans
      (mul_le_mul_of_nonneg_left (hmix u) (pair_w_nonneg _ hc w))
  have syy : ∀ z, z ∉ J → y z = 0 := h2
  have k1 := key xl y sxl syy
  have k2 := key xh yl sxh syl
  have b1 : ‖y ⬝ᵥ (Y *ᵥ xl)‖ ≤ t * (V ^ (1 / 4 : ℝ) * g) := k1.trans (by
    calc _ ≤ 1 * (t * (V ^ (1 / 4 : ℝ) * g)) :=
          mul_le_mul h4 (mul_le_mul_of_nonneg_left nxl ht)
            (mul_nonneg ht (pair_w_nonneg _ hc _)) zero_le_one
      _ = _ := one_mul _)
  have b2 : ‖yl ⬝ᵥ (Y *ᵥ xh)‖ ≤ t * (V ^ (1 / 4 : ℝ) * g) := k2.trans (by
    calc _ ≤ V ^ (1 / 4 : ℝ) * g * (t * 1) :=
          mul_le_mul nyl (mul_le_mul_of_nonneg_left hx2 ht)
            (mul_nonneg ht (pair_w_nonneg _ hc _)) hVg
      _ = _ := by ring)
  refine ⟨xh, yh, ⟨sxh, hx2, hx1⟩, ⟨syh, hy2, hy1⟩, ?_⟩
  have e : y ⬝ᵥ (Y *ᵥ x) = yh ⬝ᵥ (Y *ᵥ xh) + yl ⬝ᵥ (Y *ᵥ xh) + y ⬝ᵥ (Y *ᵥ xl) := by
    conv_lhs => rw [hx, mulVec_add, dotProduct_add]
    congr 1
    rw [← add_dotProduct, ← hy]
  rw [e] at h7
  have h8 := norm_add₃_le (a := yh ⬝ᵥ (Y *ᵥ xh)) (b := yl ⬝ᵥ (Y *ᵥ xh)) (c := y ⬝ᵥ (Y *ᵥ xl))
  linarith

/-- The two bounds of (14.19) [wa:bounds] on an admissible pair, for the matrix `ZM` restricted to
the pair. -/
theorem Pair_Bounds.pair_scaled {d₀ : RespData l} (hc : ∀ x, 0 < d₀.mass x)
    {adm : Finset (Site l) → Finset (Site l) → ℝ → Prop} {X : Matrix (Site l) (Site l) ℂ}
    {t₁ t₂ t₃ t₄ : ℝ} (h : Pair_Bounds d₀ adm X t₁ t₂ t₃ t₄) {I J : Finset (Site l)} {Z : ℝ}
    (hZ : 0 ≤ Z) (hA : adm I J Z) :
    MixLe d₀.mass (restr J * ((Z : ℂ) • X) * restr I) t₃ ∧
      ∀ x ∈ I, wNorm 4 d₀.mass (restr J *ᵥ fun z => ((Z : ℂ) • X) z x) ≤
        t₄ * Real.sqrt (d₀.m * d₀.mass x) := by
  obtain ⟨h1, h2⟩ := h.2.2 I J Z hA
  refine ⟨by rwa [Matrix.mul_smul, Matrix.smul_mul], fun x hx => ?_⟩
  have e : (restr J *ᵥ fun z => ((Z : ℂ) • X) z x) = (Z : ℂ) • (restr J *ᵥ fun z => X z x) := by
    rw [← mulVec_smul]; rfl
  rw [e, pair_w_smul (by norm_num) hc, Complex.norm_real, Real.norm_of_nonneg hZ]
  exact h2 x hx

/-- The masses are comparable: `c_x ≤ 9c_z` for `1/2 ≤ y ≤ 3/2`. -/
theorem pair_mass_flat {d : RespData l} (hh : 0 ≤ d.h) (hy : ∀ x, 1 / 2 ≤ d.y x)
    (hy' : ∀ x, d.y x ≤ 3 / 2) (x z : Site l) : d.mass x ≤ 9 * d.mass z := by
  have h1 : d.y x ^ 2 ≤ 9 * d.y z ^ 2 := by nlinarith [hy x, hy' x, hy z]
  calc d.mass x ≤ d.h * (9 * d.y z ^ 2) := mul_le_mul_of_nonneg_left h1 hh
    _ = _ := by rw [RespData.mass]; ring

omit [NeZero l] in
private theorem pair_card_mass (hf : ∀ x z, c x ≤ 9 * c z) {V : ℝ} (hI : ∑ a ∈ I, c a ≤ V)
    (z : Site l) : (I.card : ℝ) * c z ≤ 9 * V := by
  calc (I.card : ℝ) * c z = ∑ _a ∈ I, c z := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ I, 9 * c a := Finset.sum_le_sum fun a _ => hf z a
    _ = 9 * ∑ a ∈ I, c a := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by linarith

private theorem pair_log_const : Real.log (81 / 4) ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have := Real.exp_one_gt_d9
  calc (81 / 4 : ℝ) ≤ 2.7 ^ 4 := by norm_num
    _ ≤ Real.exp 1 ^ 4 := by gcongr; linarith
    _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num

open Classical in
/-- §14.9, the two samples for the global bound, on two rectangles of mass at most `9A²/4` and test
vectors with nonzero densities at least `ε₀A³ ≥ 1`. The relative entropy is at most a numerical
multiple of `m(1 + log A)`. There is `η > 0` that depends only on `C_*` and `ε₀` such that for
`(1+N)²/m ≤ η` and `(1+N)²K/(m²A⁵) ≤ η` the prior weight of the lists with value at least
`A²/800000` and `Br ≤ 4B` is at least `e^{−13m(1 + log A)}`. -/
theorem pair_sample_global (Cs ε₀ : ℝ) (hCs : 1 ≤ Cs) (hε : 0 < ε₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ (l : ℕ) [NeZero l] (c : Site l → ℝ)
      (I J : Finset (Site l)) (Y : Matrix (Site l) (Site l) ℂ) (A K : ℝ) (N m : ℕ),
      (∀ a, 0 < c a) → (∀ x z, c x ≤ 9 * c z) → 1 ≤ A → 1 ≤ ε₀ * A ^ 3 →
      ∑ a ∈ I, c a ≤ 9 / 4 * A ^ 2 → ∑ a ∈ J, c a ≤ 9 / 4 * A ^ 2 →
      (∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ c z) → 0 < m → 0 ≤ K →
      MixLe c Y (Cs * A ^ 2) →
      (∀ z, wNorm 4 c (fun a => Y a z) ≤ Cs * Real.sqrt (K * c z)) →
      Pair_Wit c Y I J (ε₀ * A ^ 3) (A ^ 2 / 400000) → (1 + N : ℝ) ^ 2 / m ≤ η →
      (1 + N : ℝ) ^ 2 * K / (m ^ 2 * A ^ 5) ≤ η →
      ∃ x y, Pair_Arg c I (ε₀ * A ^ 3) x ∧ Pair_Arg c J (ε₀ * A ^ 3) y ∧
        (∀ z, x z ≠ 0 → pair_bin (pair_dens c x z) ∈ Finset.Icc (-(N : ℤ)) N) ∧
        (∀ z, y z ≠ 0 → pair_bin (pair_dens c y z) ∈ Finset.Icc (-(N : ℤ)) N) ∧
        A ^ 2 / 400000 ≤ ‖y ⬝ᵥ (Y *ᵥ x)‖ ∧
        ∀ Br : (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N) → ℝ, (∀ w, 0 ≤ Br w) →
        ∀ B : ℝ, ∑ w, pair_cmp2 N m c x y w * Br w ≤ B →
          Real.exp (-(13 * m * (1 + Real.log A) : ℝ)) ≤
          ∑ w ∈ Finset.univ.filter (fun w => A ^ 2 / 800000 ≤ ‖pair_val c Y w‖ ∧ Br w ≤ 4 * B),
            pair_prior2 N m I J w := by
  have hCs0 : 0 < Cs := by linarith
  set E := ε₀ ^ (-(1 / 3) : ℝ) with hE
  have hE0 : 0 < E := by positivity
  refine ⟨1 / (1024 * 400000 ^ 2 * (2 + 2592 * E) * Cs ^ 2), by positivity, ?_⟩
  intro l _ c I J Y A K N m hc hf hA hεA hI hJ hN hm hK hmix hcol hwit h1 h2
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hA0 : 0 < A := by linarith
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  obtain ⟨x, y, a1, a2, a3, a4, a5, a6, hv⟩ := hwit
  have hx : Pair_Arg c I (ε₀ * A ^ 3) x := ⟨a1, a3, a5⟩
  have hy : Pair_Arg c J (ε₀ * A ^ 3) y := ⟨a2, a4, a6⟩
  have hN1 : (2 : ℝ) ^ (-(N : ℝ)) ≤ ε₀ * A ^ 3 := le_trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)) hεA
  have hx' := hx.pair_lower hN1
  have hy' := hy.pair_lower hN1
  refine ⟨x, y, hx, hy, fun z => hx'.pair_bins hc hN (z := z),
    fun z => hy'.pair_bins hc hN (z := z), hv, fun Br hBr B hB => ?_⟩
  have hG : ∑ z, c z * pair_g c x z ≤ 2592 * (E / A) := by
    refine (pair_g_one_high hc hεA hx).trans (le_of_eq ?_)
    rw [Real.mul_rpow hε.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hA0.le, ← hE,
      show ((3 : ℕ) : ℝ) * -(1 / 3) = -1 by norm_num, Real.rpow_neg_one]
    ring
  have hmix' : MixLe c (restr J * Y * restr I) (Cs * A ^ 2) := fun u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (pair_restr_le (by norm_num) hc J _).trans ((hmix _).trans
      (mul_le_mul_of_nonneg_left (pair_restr_le (by norm_num) hc I u) (by positivity)))
  have hcol' : ∀ z ∈ I, wNorm 4 c (restr J *ᵥ fun a => Y a z) ≤ Cs * Real.sqrt (K * c z) :=
    fun z _ => (pair_restr_le (by norm_num) hc J _).trans (hcol z)
  have herr : 1024 * (1 + N : ℝ) ^ 2 * (2 * (Cs * A ^ 2) ^ 2 / m +
      Cs ^ 2 * K * (2592 * (E / A)) / m ^ 2) ≤ (A ^ 2 / 400000) ^ 2 := by
    calc _ = 1024 * Cs ^ 2 * A ^ 4 * (2 * ((1 + N : ℝ) ^ 2 / m) +
          2592 * E * ((1 + N : ℝ) ^ 2 * K / (m ^ 2 * A ^ 5))) := by field_simp
      _ ≤ 1024 * Cs ^ 2 * A ^ 4 * (2 * (1 / (1024 * 400000 ^ 2 * (2 + 2592 * E) * Cs ^ 2)) +
          2592 * E * (1 / (1024 * 400000 ^ 2 * (2 + 2592 * E) * Cs ^ 2))) := by gcongr
      _ = _ := by field_simp
  have hVge : (1 : ℝ) ≤ 9 * (9 / 4 * A ^ 2) := by nlinarith
  have h := pair_sample hc hx' hy' hN hm hVge
    (fun z _ => pair_card_mass hf hI z) (fun z _ => pair_card_mass hf hJ z) (by positivity) hK hmix'
    hcol' hG (by positivity) hv herr Br hBr hB
  rw [show A ^ 2 / 400000 / 2 = A ^ 2 / 800000 by ring] at h
  refine le_trans (Real.exp_le_exp.2 ?_) h
  have h3 := pair_log_const
  rw [show 9 * (9 / 4 * A ^ 2) = 81 / 4 * A ^ 2 by ring, Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  push_cast
  nlinarith [mul_nonneg hm0.le hlA]

end Draws

/-! ### The sample size -/

section Size

/-- The sample size `m = ⌊K/A^μ⌋` of §14.9 with `4 ≤ μ ≤ 4.4`: for `A ≤ CK^{.17}` and
`1 + N ≤ C(1 + log K)` with `K` large, `m ≥ K^{.25}`, `m` is comparable to `K/A^μ`, and the three
error terms of the two samples are at most `η`. -/
theorem pair_sample_size (C η : ℝ) (hC : 1 ≤ C) (hη : 0 < η) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ (K A μ : ℝ) (N : ℕ), K₀ ≤ K → 1 ≤ A → A ≤ C * K ^ (0.17 : ℝ) →
      4 ≤ μ → μ ≤ 4.4 → (1 + N : ℝ) ≤ C * (1 + Real.log K) →
      0 < ⌊K / A ^ μ⌋₊ ∧ K ^ (0.25 : ℝ) ≤ ⌊K / A ^ μ⌋₊ ∧ K / (2 * A ^ μ) ≤ ⌊K / A ^ μ⌋₊ ∧
      (⌊K / A ^ μ⌋₊ : ℝ) ≤ K / A ^ μ ∧ (1 + N : ℝ) ^ 2 / ⌊K / A ^ μ⌋₊ ≤ η ∧
      (1 + N : ℝ) ^ 2 * K / ((⌊K / A ^ μ⌋₊ : ℝ) ^ 2 * (A ^ (2.2 : ℝ)) ^ 2) ≤ η ∧
      (1 + N : ℝ) ^ 2 * K / ((⌊K / A ^ μ⌋₊ : ℝ) ^ 2 * A ^ 5) ≤ η := by
  have hC0 : 0 < C := by linarith
  have hD : 1 ≤ C ^ (4.4 : ℝ) := Real.one_le_rpow hC (by norm_num)
  set D := C ^ (4.4 : ℝ) with hDd
  set F := 4 * D * (101 * C) ^ 2 with hF
  have hF0 : 0 < F := by positivity
  refine ⟨max ((2 * D) ^ (500 : ℝ)) (1 + (F / η) ^ (5 : ℝ)),
    le_max_of_le_right (by have : 0 ≤ (F / η) ^ (5 : ℝ) := by positivity
                           linarith), ?_⟩
  intro K A μ N hK hA hAK hμ hμ' hN
  have hK1 : (2 * D) ^ (500 : ℝ) ≤ K := (le_max_left _ _).trans hK
  have hK2 : (F / η) ^ (5 : ℝ) ≤ K := by linarith [(le_max_right _ _).trans hK]
  have hKone : 1 ≤ K := by
    have : 0 ≤ (F / η) ^ (5 : ℝ) := by positivity
    linarith [(le_max_right _ _).trans hK]
  have hK0 : 0 < K := by linarith
  have hA0 : 0 < A := by linarith
  have q1 : 2 * D ≤ K ^ (0.002 : ℝ) := by
    calc 2 * D = ((2 * D) ^ (500 : ℝ)) ^ (0.002 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hK1 (by norm_num)
  have q2 : F / η ≤ K ^ (0.2 : ℝ) := by
    calc F / η = ((F / η) ^ (5 : ℝ)) ^ (0.2 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hK2 (by norm_num)
  have hA44 : A ^ (4.4 : ℝ) ≤ D * K ^ (0.748 : ℝ) := by
    calc A ^ (4.4 : ℝ) ≤ (C * K ^ (0.17 : ℝ)) ^ (4.4 : ℝ) :=
          Real.rpow_le_rpow hA0.le hAK (by norm_num)
      _ = _ := by
          rw [Real.mul_rpow hC0.le (by positivity), ← Real.rpow_mul hK0.le, hDd]; norm_num
  have hAμ : A ^ μ ≤ A ^ (4.4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA hμ'
  have hAμ0 : 0 < A ^ μ := by positivity
  have hbig : 2 * K ^ (0.25 : ℝ) ≤ K / A ^ μ := by
    rw [le_div_iff₀ hAμ0]
    calc 2 * K ^ (0.25 : ℝ) * A ^ μ ≤ 2 * K ^ (0.25 : ℝ) * (D * K ^ (0.748 : ℝ)) := by
          gcongr; exact hAμ.trans hA44
      _ = 2 * D * (K ^ (0.25 : ℝ) * K ^ (0.748 : ℝ)) := by ring
      _ ≤ K ^ (0.002 : ℝ) * (K ^ (0.25 : ℝ) * K ^ (0.748 : ℝ)) := by gcongr
      _ = K := by
          rw [← Real.rpow_add hK0, ← Real.rpow_add hK0]; norm_num
  have hk25 : 1 ≤ K ^ (0.25 : ℝ) := Real.one_le_rpow hKone (by norm_num)
  have hfl := Nat.lt_floor_add_one (K / A ^ μ)
  have hfu := Nat.floor_le (by positivity : 0 ≤ K / A ^ μ)
  set m : ℝ := (⌊K / A ^ μ⌋₊ : ℝ) with hm
  have hhalf : K / (2 * A ^ μ) ≤ m := by
    have e : K / (2 * A ^ μ) = K / A ^ μ / 2 := by field_simp
    rw [e]; linarith
  have hm25 : K ^ (0.25 : ℝ) ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hlog : (1 + N : ℝ) ^ 2 ≤ (101 * C) ^ 2 * K ^ (0.02 : ℝ) := by
    have h1 := Real.log_le_rpow_div hK0.le (by norm_num : (0 : ℝ) < 0.01)
    have h2 : 1 ≤ K ^ (0.01 : ℝ) := Real.one_le_rpow hKone (by norm_num)
    have h3 : (1 + N : ℝ) ≤ 101 * C * K ^ (0.01 : ℝ) := by
      refine hN.trans ?_
      have h4 : 1 + Real.log K ≤ 101 * K ^ (0.01 : ℝ) := by
        rw [div_eq_mul_inv] at h1; norm_num at h1 h2 ⊢; linarith
      calc _ ≤ C * (101 * K ^ (0.01 : ℝ)) := mul_le_mul_of_nonneg_left h4 hC0.le
        _ = _ := by ring
    calc (1 + N : ℝ) ^ 2 ≤ (101 * C * K ^ (0.01 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h3 2
      _ = _ := by
          rw [mul_pow, ← Real.rpow_natCast (K ^ (0.01 : ℝ)), ← Real.rpow_mul hK0.le]; norm_num
  have hF1 : F ≤ η * K ^ (0.2 : ℝ) := by rwa [div_le_iff₀' hη] at q2
  have e1 : (1 + N : ℝ) ^ 2 / m ≤ η := by
    rw [div_le_iff₀ hm0]
    calc (1 + N : ℝ) ^ 2 ≤ (101 * C) ^ 2 * K ^ (0.02 : ℝ) := hlog
      _ ≤ F * K ^ (0.02 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hF]
          exact le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ η * K ^ (0.2 : ℝ) * K ^ (0.02 : ℝ) := by gcongr
      _ = η * K ^ (0.22 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hK0]; norm_num
      _ ≤ η * K ^ (0.25 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hKone (by norm_num)) hη.le
      _ ≤ _ := by gcongr
  have e2 : (1 + N : ℝ) ^ 2 * K / (m ^ 2 * (A ^ (2.2 : ℝ)) ^ 2) ≤ η := by
    have h22 : (A ^ (2.2 : ℝ)) ^ 2 = A ^ (4.4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; norm_num
    rw [h22, div_le_iff₀ (by positivity)]
    have h3 : K ^ 2 ≤ 4 * m ^ 2 * (A ^ (4.4 : ℝ) * A ^ (4.4 : ℝ)) := by
      have h4 : K ≤ m * (2 * A ^ μ) := by rwa [div_le_iff₀ (by positivity)] at hhalf
      calc K ^ 2 ≤ (m * (2 * A ^ (4.4 : ℝ))) ^ 2 := by
            refine pow_le_pow_left₀ hK0.le (h4.trans ?_) 2
            gcongr
        _ = _ := by ring
    have h5 : (1 + N : ℝ) ^ 2 * (4 * A ^ (4.4 : ℝ)) ≤ η * K := by
      calc _ ≤ (101 * C) ^ 2 * K ^ (0.02 : ℝ) * (4 * (D * K ^ (0.748 : ℝ))) := by gcongr
        _ = F * (K ^ (0.02 : ℝ) * K ^ (0.748 : ℝ)) := by rw [hF]; ring
        _ ≤ η * K ^ (0.2 : ℝ) * (K ^ (0.02 : ℝ) * K ^ (0.748 : ℝ)) := by gcongr
        _ = η * K ^ (0.968 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hK0, ← Real.rpow_add hK0]; norm_num
        _ ≤ η * K := by
            refine mul_le_mul_of_nonneg_left ?_ hη.le
            calc K ^ (0.968 : ℝ) ≤ K ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hKone (by norm_num)
              _ = K := Real.rpow_one K
    have h6 : (1 + N : ℝ) ^ 2 * K * K ≤ η * (m ^ 2 * A ^ (4.4 : ℝ)) * K := by
      calc (1 + N : ℝ) ^ 2 * K * K = (1 + N : ℝ) ^ 2 * K ^ 2 := by ring
        _ ≤ (1 + N : ℝ) ^ 2 * (4 * m ^ 2 * (A ^ (4.4 : ℝ) * A ^ (4.4 : ℝ))) := by gcongr
        _ = (1 + N : ℝ) ^ 2 * (4 * A ^ (4.4 : ℝ)) * (m ^ 2 * A ^ (4.4 : ℝ)) := by ring
        _ ≤ η * K * (m ^ 2 * A ^ (4.4 : ℝ)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h6 hK0
  refine ⟨Nat.cast_pos.1 (hm ▸ hm0), hm25, hhalf, hfu, e1, e2, le_trans ?_ e2⟩
  gcongr
  rw [← Real.rpow_natCast (A ^ (2.2 : ℝ)), ← Real.rpow_mul hA0.le, ← Real.rpow_natCast A]
  exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)

end Size

end Anderson2D.Stage
