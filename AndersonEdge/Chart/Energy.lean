module

public import AndersonEdge.Chart.Localize

/-!
# Energy bounds for a localized pair, §§26.2–26.3

The weighted lower bounds of the kinetic pairings, the bounds (26.7) [eq:P7], their block form
(26.9) [eq:P9], the bound (27.8) [eq:P17] of one block at an upper frequency, and the size of all
upper blocks after (27.8) [eq:P17].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Chart

open Anderson2D.Fourier

/-! ### Finite supports and lengths -/

private lemma energy_summable {α E : Type*} [NormedAddCommGroup E] {F : α → E}
    (hF : F.support.Finite) : Summable F :=
  summable_of_hasFiniteSupport hF

private lemma energy_sum_tsum {α β E : Type*} [Fintype α] [NormedAddCommGroup E] [CompleteSpace E]
    {h : α × β → E} (hs : Summable h) : ∑ a, ∑' b, h (a, b) = ∑' p, h p := by
  rw [hs.tsum_prod' fun a => hs.prod_factor a, tsum_fintype]

private lemma energy_prod_finite {α β E : Type*} [Finite α] [Zero E] {w : α → β → E}
    (hw : ∀ a, (w a).support.Finite) : (fun p : α × β => w p.1 p.2).support.Finite := by
  refine (Set.finite_iUnion fun a => (hw a).image (Prod.mk a)).subset ?_
  rintro ⟨a, b⟩ h
  exact Set.mem_iUnion.2 ⟨a, b, h, rfl⟩

private lemma energy_diff_summable {S : Type*} (τ : S ≃ S) {g : S → ℂ} (hg : g.support.Finite) :
    Summable fun p => ‖g (τ p) - g p‖ ^ 2 := by
  have h : (fun p => g (τ p)).support.Finite := hg.preimage τ.injective.injOn
  refine energy_summable ((h.union hg).subset fun p hp => ?_)
  by_contra h0
  rw [Set.mem_union, not_or] at h0
  have h1 : g (τ p) = 0 := Function.notMem_support.1 h0.1
  have h2 : g p = 0 := Function.notMem_support.1 h0.2
  exact hp (by simp [h1, h2])

private lemma energy_lenZ_eq (n : Plane) : lenZ n = ‖(⟨n.1, n.2⟩ : ℂ)‖ := by
  rw [lenZ, Complex.norm_def, Complex.normSq_mk]
  congr 1
  ring

private lemma energy_lenZ_add (a b : Plane) : lenZ (a + b) ≤ lenZ a + lenZ b := by
  have h : (⟨(a + b).1, (a + b).2⟩ : ℂ) = ⟨a.1, a.2⟩ + ⟨b.1, b.2⟩ := by
    apply Complex.ext <;> simp
  rw [energy_lenZ_eq, energy_lenZ_eq, energy_lenZ_eq, h]
  exact norm_add_le _ _

private lemma energy_abs_le (n : Plane) : |(n.1 : ℝ)| ≤ lenZ n ∧ |(n.2 : ℝ)| ≤ lenZ n :=
  ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg (n.2 : ℝ)]),
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (n.1 : ℝ)])⟩

private lemma energy_ball {δ : ℝ} (hδ : 0 < δ) (R : ℝ) : {n : Plane | δ * lenZ n ≤ R}.Finite := by
  set k : ℤ := ⌊R / δ⌋
  refine ((Finset.Icc (-k) k ×ˢ Finset.Icc (-k) k).finite_toSet).subset fun n hn => ?_
  have h1 : lenZ n ≤ R / δ := by
    rw [le_div_iff₀ hδ, mul_comm]
    exact hn
  have h2 : ∀ j : ℤ, |(j : ℝ)| ≤ lenZ n → j ∈ Finset.Icc (-k) k := by
    intro j hj
    have h3 : |j| ≤ k := Int.le_floor.2 (by push_cast; exact hj.trans h1)
    exact Finset.mem_Icc.2 (abs_le.1 h3)
  exact Finset.mem_product.2 ⟨h2 _ (energy_abs_le n).1, h2 _ (energy_abs_le n).2⟩

/-- A function which vanishes wherever a function of a pair vanishes at all nearby differences has
finite support. -/
private lemma energy_near_finite {N : ℕ} [NeZero N] {w : Site N → Plane → ℂ}
    (hw : ∀ x, (w x).support.Finite) (g : Plane → ℂ) (E : Finset Plane)
    (h : ∀ n, (∀ e ∈ E, ∀ y, w y (n + e) = 0) → g n = 0) : g.support.Finite := by
  have hT : (⋃ y, (w y).support).Finite := Set.finite_iUnion hw
  refine (E.finite_toSet.biUnion fun e _ => hT.image fun m => m - e).subset fun n hn => ?_
  by_contra h0
  refine hn (h n fun e he y => ?_)
  by_contra h1
  exact h0 (Set.mem_biUnion he ⟨n + e, Set.mem_iUnion.2 ⟨y, h1⟩, add_sub_cancel_right n e⟩)

/-- A finite set holding the differences reached by one operator. -/
private lemma energy_nbr : ∃ E : Finset Plane,
    (0 : Plane) ∈ E ∧ ∀ i, unitStep i ∈ E ∧ -unitStep i ∈ E := by
  refine ⟨insert 0 (Finset.univ.image unitStep ∪ Finset.univ.image fun i => -unitStep i),
    Finset.mem_insert_self _ _, fun i => ⟨?_, ?_⟩⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => -unitStep i) (Finset.mem_univ i)))

section Pair

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private lemma energy_near_zero {w : Site N → Plane → ℂ} {n : Plane} {E : Finset Plane}
    (hE0 : (0 : Plane) ∈ E) (hE : ∀ i, unitStep i ∈ E ∧ -unitStep i ∈ E)
    (h : ∀ e ∈ E, ∀ y, w y (n + e) = 0) (x : Site N) (i : Fin 4) :
    w x n = 0 ∧ w (x + toSite (unitStep i)) (n + unitStep i) = 0 ∧ w x (n - unitStep i) = 0 := by
  have h0 := h 0 hE0 x
  have h1 := h _ (hE i).1 (x + toSite (unitStep i))
  have h2 := h _ (hE i).2 x
  rw [add_zero] at h0
  rw [← sub_eq_add_neg] at h2
  exact ⟨h0, h1, h2⟩

omit [NeZero N] in
private lemma energy_step_zero {δ : ℝ} {w : Site N → Plane → ℂ} {n : Plane} {E : Finset Plane}
    (hE0 : (0 : Plane) ∈ E) (hE : ∀ i, unitStep i ∈ E ∧ -unitStep i ∈ E)
    (h : ∀ e ∈ E, ∀ y, w y (n + e) = 0) (x : Site N) (t : Option (Fin 4 × Bool)) :
    pairStep δ t w x n = 0 := by
  rcases t with - | ⟨i, b⟩
  · exact (energy_near_zero hE0 hE h x 0).1
  · obtain ⟨h0, h1, h2⟩ := energy_near_zero hE0 hE h x i
    cases b
    · simp only [pairStep, h0, h1, sub_zero, mul_zero]
    · simp only [pairStep, h0, h2, sub_zero, mul_zero]

private lemma energy_op_finite (δ : ℝ) {w : Site N → Plane → ℂ}
    (hw : ∀ x, (w x).support.Finite) (x : Site N) :
    (opB δ w x).support.Finite ∧ (opC δ w x).support.Finite := by
  obtain ⟨E, hE0, hE⟩ := energy_nbr
  constructor
  · refine energy_near_finite hw _ E fun n h => ?_
    unfold opB
    rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
    obtain ⟨h0, h1, h2⟩ := energy_near_zero hE0 hE h x i
    rw [h0, h1, h2]
    ring
  · refine energy_near_finite hw _ E fun n h => ?_
    unfold opC
    rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
    obtain ⟨-, h1, h2⟩ := energy_near_zero hE0 hE h x i
    rw [h1, h2]
    ring

private lemma energy_pairComm_finite (δ : ℝ) (c : Option (Fin 4 × Bool) → Plane → ℂ)
    {w : Site N → Plane → ℂ} (hw : ∀ x, (w x).support.Finite) (x : Site N) :
    (pairComm δ c w x).support.Finite := by
  obtain ⟨E, hE0, hE⟩ := energy_nbr
  refine energy_near_finite hw _ E fun n h => ?_
  unfold pairComm
  exact Finset.sum_eq_zero fun t _ => by rw [energy_step_zero hE0 hE h, mul_zero]

private lemma energy_block_finite {w : Site N → Plane → ℂ} (hw : ∀ x, (w x).support.Finite)
    (κ : Site N) : (block w κ).support.Finite := by
  refine energy_near_finite hw _ {0} fun n h => ?_
  unfold block
  rw [Finset.sum_eq_zero fun x _ => ?_, mul_zero]
  have h0 := h 0 (Finset.mem_singleton_self _) x
  rw [add_zero] at h0
  rw [h0, mul_zero]

end Pair

/-! ### The weight -/

private lemma energy_cosh {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp t + Real.exp (-t) - 2 ≤ t ^ 2 + t ^ 4 / 2 := by
  have h1 := Real.exp_bound ht (n := 4) (by norm_num)
  have h2 := Real.exp_bound (x := -t) (by rwa [abs_neg]) (n := 4) (by norm_num)
  have h4 : |t| ^ 4 = t ^ 4 := by
    rw [← abs_pow]
    exact abs_of_nonneg (Even.pow_nonneg (by decide) t)
  rw [abs_neg] at h2
  rw [h4] at h1 h2
  have h5 := (abs_le.1 h1).2
  have h6 := (abs_le.1 h2).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h5 h6
  have h7 : (0 : ℝ) ≤ t ^ 4 := Even.pow_nonneg (by decide) t
  have h8 : (-t) ^ 3 = -t ^ 3 := by ring
  rw [h8] at h6
  linarith

private lemma energy_sqrt_lip (x y : ℝ) :
    |Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)| ≤ |x - y| := by
  have h : ∀ x : ℝ, Real.sqrt (1 + x ^ 2) = ‖(⟨1, x⟩ : ℂ)‖ := fun x => by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    ring
  have h2 : (⟨1, x⟩ : ℂ) - ⟨1, y⟩ = ((x - y : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h, h]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  rw [h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The exponent `√(1 + |δ n|²)` changes by at most `δ` over one unit step. -/
private lemma energy_exponent {δ : ℝ} (hδ : 0 ≤ δ) (n e : Plane) (he : lenZ e ≤ 1) :
    |Real.sqrt (1 + (δ * lenZ (n + e)) ^ 2) - Real.sqrt (1 + (δ * lenZ n) ^ 2)| ≤ δ := by
  refine (energy_sqrt_lip _ _).trans ?_
  have h : |lenZ (n + e) - lenZ n| ≤ lenZ e := by
    have h1 : (⟨(n + e).1, (n + e).2⟩ : ℂ) - ⟨n.1, n.2⟩ = ⟨e.1, e.2⟩ := by
      apply Complex.ext <;> simp
    rw [energy_lenZ_eq, energy_lenZ_eq, energy_lenZ_eq, ← h1]
    exact abs_norm_sub_norm_le _ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hδ]
  exact (mul_le_mul_of_nonneg_left (h.trans he) hδ).trans_eq (mul_one δ)

private lemma energy_lenZ_fwd (j : Fin 2) : lenZ (fwd j) ≤ 1 ∧ lenZ (-fwd j) ≤ 1 := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals constructor <;> simp [lenZ, fwd]

private lemma energy_wgt_pos (δ : ℝ) (n : Plane) : 0 < wgt δ n := Real.exp_pos _

/-- The squared increment of `ω ^ s` between two sites, `s = ±1`. -/
private lemma energy_wgt_sq (δ : ℝ) {s : ℤ} (hs : s = 1 ∨ s = -1) (n m : Plane) :
    (wgt δ m ^ s - wgt δ n ^ s) ^ 2 =
      (Real.exp (Real.sqrt (1 + (δ * lenZ m) ^ 2) - Real.sqrt (1 + (δ * lenZ n) ^ 2)) +
        Real.exp (-(Real.sqrt (1 + (δ * lenZ m) ^ 2) - Real.sqrt (1 + (δ * lenZ n) ^ 2))) - 2) *
        (wgt δ n ^ s * wgt δ m ^ s) := by
  unfold wgt
  set a := Real.sqrt (1 + (δ * lenZ n) ^ 2)
  set b := Real.sqrt (1 + (δ * lenZ m) ^ 2)
  obtain rfl | rfl := hs
  · simp only [zpow_one]
    rw [neg_sub, Real.exp_sub, Real.exp_sub, Real.exp_neg, Real.exp_neg]
    field_simp
    ring
  · simp only [zpow_neg_one, ← Real.exp_neg, neg_neg]
    rw [neg_sub, Real.exp_sub, Real.exp_sub]
    field_simp
    ring

/-! ### Summation by parts -/

/-- The bond identity and summation by parts along a bijection `τ`, for the kinetic pairing with a
weight `ρ`, proof of (26.7) [eq:P7]. -/
private lemma energy_bond {S : Type*} (τ : S ≃ S) (f : S → ℂ) (hf : f.support.Finite)
    (ρ κ : S → ℝ) (hκ : ∀ p, 0 ≤ κ p)
    (h : ∀ p, (ρ (τ p) - ρ p) ^ 2 ≤ 2 * κ p * (ρ p * ρ (τ p))) :
    (∑' p, ‖(ρ (τ p) : ℂ) * f (τ p) - (ρ p : ℂ) * f p‖ ^ 2) -
        ∑' p, (κ p + κ (τ.symm p)) * (ρ p * ‖f p‖) ^ 2 ≤
      ∑' p, ρ p ^ 2 * (star (f p) * ((f p - f (τ p)) + (f p - f (τ.symm p)))).re := by
  have hfτ : (fun p => f (τ p)).support.Finite := hf.preimage τ.injective.injOn
  have z0 : ∀ p, p ∉ f.support → f p = 0 := fun p hp => Function.notMem_support.1 hp
  have sA : Summable fun p => ρ p ^ 2 * (star (f p) * (f p - f (τ p))).re :=
    energy_summable (hf.subset fun p hp h0 => hp (by simp [h0]))
  have sB : Summable fun p => ρ p ^ 2 * (star (f p) * (f p - f (τ.symm p))).re :=
    energy_summable (hf.subset fun p hp h0 => hp (by simp [h0]))
  have sC : Summable fun p => ρ (τ p) ^ 2 * (star (f (τ p)) * (f (τ p) - f p)).re :=
    energy_summable (hfτ.subset fun p hp h0 => hp (by simp [h0]))
  have sD : Summable fun p => ‖(ρ (τ p) : ℂ) * f (τ p) - (ρ p : ℂ) * f p‖ ^ 2 := by
    refine energy_summable ((hfτ.union hf).subset fun p hp => ?_)
    by_contra h0
    rw [Set.mem_union, not_or] at h0
    have h1 : f (τ p) = 0 := Function.notMem_support.1 h0.1
    exact hp (by simp [h1, z0 p h0.2])
  have sκ1 : Summable fun p => κ p * (ρ p * ‖f p‖) ^ 2 :=
    energy_summable (hf.subset fun p hp h0 => hp (by simp [h0]))
  have sκ2 : Summable fun p => κ p * (ρ (τ p) * ‖f (τ p)‖) ^ 2 :=
    energy_summable (hfτ.subset fun p hp h0 => hp (by simp [h0]))
  have sκ3 : Summable fun p => κ (τ.symm p) * (ρ p * ‖f p‖) ^ 2 :=
    energy_summable (hf.subset fun p hp h0 => hp (by simp [h0]))
  have hκsum : ∑' p, (κ p + κ (τ.symm p)) * (ρ p * ‖f p‖) ^ 2 =
      ∑' p, (κ p * (ρ p * ‖f p‖) ^ 2 + κ p * (ρ (τ p) * ‖f (τ p)‖) ^ 2) := by
    have e : ∑' p, κ (τ.symm p) * (ρ p * ‖f p‖) ^ 2 =
        ∑' p, κ p * (ρ (τ p) * ‖f (τ p)‖) ^ 2 := by
      rw [← τ.tsum_eq fun p => κ (τ.symm p) * (ρ p * ‖f p‖) ^ 2]
      simp only [Equiv.symm_apply_apply]
    rw [tsum_congr fun p => add_mul (κ p) (κ (τ.symm p)) _, sκ1.tsum_add sκ3, e,
      ← sκ1.tsum_add sκ2]
  have hB : ∑' p, ρ p ^ 2 * (star (f p) * (f p - f (τ.symm p))).re =
      ∑' p, ρ (τ p) ^ 2 * (star (f (τ p)) * (f (τ p) - f p)).re := by
    rw [← τ.tsum_eq fun p => ρ p ^ 2 * (star (f p) * (f p - f (τ.symm p))).re]
    simp only [Equiv.symm_apply_apply]
  have hsplit : (fun p => ρ p ^ 2 * (star (f p) * ((f p - f (τ p)) + (f p - f (τ.symm p)))).re) =
      fun p => ρ p ^ 2 * (star (f p) * (f p - f (τ p))).re +
        ρ p ^ 2 * (star (f p) * (f p - f (τ.symm p))).re := by
    funext p
    rw [mul_add, Complex.add_re, mul_add]
  rw [hsplit, sA.tsum_add sB, hB, ← sA.tsum_add sC, hκsum, ← sD.tsum_sub (sκ1.add sκ2)]
  refine Summable.tsum_le_tsum (fun p => ?_) (sD.sub (sκ1.add sκ2)) (sA.add sC)
  have hid : ρ p ^ 2 * (star (f p) * (f p - f (τ p))).re +
      ρ (τ p) ^ 2 * (star (f (τ p)) * (f (τ p) - f p)).re =
      ‖(ρ (τ p) : ℂ) * f (τ p) - (ρ p : ℂ) * f p‖ ^ 2 -
        (ρ (τ p) - ρ p) ^ 2 * (f p * star (f (τ p))).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have h1 : (f p * star (f (τ p))).re ≤ ‖f p‖ * ‖f (τ p)‖ :=
    (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  have h2 : (ρ (τ p) - ρ p) ^ 2 * (f p * star (f (τ p))).re ≤
      κ p * (ρ p * ‖f p‖) ^ 2 + κ p * (ρ (τ p) * ‖f (τ p)‖) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (ρ (τ p) - ρ p))
    have h4 := mul_le_mul_of_nonneg_right (h p)
      (mul_nonneg (norm_nonneg (f p)) (norm_nonneg (f (τ p))))
    have h5 := mul_nonneg (hκ p) (sq_nonneg (ρ p * ‖f p‖ - ρ (τ p) * ‖f (τ p)‖))
    nlinarith
  rw [hid]
  linarith

/-- The bond bound for the weight `ω` along a shift which moves the difference by one step. -/
private lemma energy_bond_wgt {S : Type*} [AddCommGroup S] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (t : S) (m : S → Plane) (f : S → ℂ) (hf : f.support.Finite)
    (ht : ∀ p, |Real.sqrt (1 + (δ * lenZ (m (p + t))) ^ 2) -
      Real.sqrt (1 + (δ * lenZ (m p)) ^ 2)| ≤ δ) :
    (∑' p, ‖(wgt δ (m (p + t)) : ℂ) * f (p + t) - (wgt δ (m p) : ℂ) * f p‖ ^ 2) -
        4 * δ ^ 2 * ∑' p, (wgt δ (m p) * ‖f p‖) ^ 2 ≤
      ∑' p, wgt δ (m p) ^ 2 * (star (f p) * ((f p - f (p + t)) + (f p - f (p - t)))).re := by
  have h := energy_bond (Equiv.addRight t) f hf (fun p => wgt δ (m p)) (fun _ => 2 * δ ^ 2)
    (fun _ => by positivity) (fun p => ?_)
  · simp only [Equiv.coe_addRight, Equiv.addRight_symm, ← sub_eq_add_neg] at h
    have e : ∑' p, (2 * δ ^ 2 + 2 * δ ^ 2) * (wgt δ (m p) * ‖f p‖) ^ 2 =
        4 * δ ^ 2 * ∑' p, (wgt δ (m p) * ‖f p‖) ^ 2 := by
      rw [tsum_mul_left]
      ring
    rwa [e] at h
  · simp only [Equiv.coe_addRight]
    have h1 := energy_wgt_sq δ (s := 1) (Or.inl rfl) (m p) (m (p + t))
    simp only [zpow_one] at h1
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (energy_wgt_pos _ _).le (energy_wgt_pos _ _).le)
    have h2 := ht p
    set τ := Real.sqrt (1 + (δ * lenZ (m (p + t))) ^ 2) -
      Real.sqrt (1 + (δ * lenZ (m p)) ^ 2)
    have h3 := energy_cosh (h2.trans hδ1)
    have h4 : τ ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h5 : τ ^ 4 ≤ δ ^ 2 := by
      have h6 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
      nlinarith [sq_nonneg τ]
    nlinarith

/-! ### The norms through the weighted function -/

private lemma energy_h1 (δ : ℝ) (s : ℤ) (α : ℝ) (f g : Plane → ℂ)
    (hg : ∀ n, g n = ((wgt δ n ^ s : ℝ) : ℂ) * f n) (hf : f.support.Finite) :
    l2Sq δ s f = δ ^ 2 * ∑' n, ‖g n‖ ^ 2 ∧
      h1Sq δ s α f = (1 + α ^ 2) * l2Sq δ s f + ∑ j : Fin 2, ∑' n, ‖g (n + fwd j) - g n‖ ^ 2 := by
  have hgf : g.support.Finite := hf.subset fun n hn h => hn (by rw [hg, h, mul_zero])
  have hn : ∀ n, wgt δ n ^ s * ‖f n‖ = ‖g n‖ := fun n => by
    rw [hg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zpow_nonneg (energy_wgt_pos δ n).le _)]
  refine ⟨by simp only [l2Sq, hn], ?_⟩
  simp only [h1Sq, ← hg]
  rw [Summable.tsum_finsetSum fun j _ => ?_]
  exact energy_diff_summable (Equiv.addRight (fwd j)) hgf

private lemma energy_l2_nonneg (δ : ℝ) (s : ℤ) (f : Plane → ℂ) : 0 ≤ l2Sq δ s f :=
  mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

private lemma energy_l2_le_h1 (δ : ℝ) (s : ℤ) (α : ℝ) (f : Plane → ℂ) :
    l2Sq δ s f ≤ h1Sq δ s α f := by
  unfold h1Sq
  have h1 := mul_nonneg (sq_nonneg α) (energy_l2_nonneg δ s f)
  have h2 : (0 : ℝ) ≤ ∑' n, ∑ j, ‖(wgt δ (n + fwd j) ^ s : ℝ) * f (n + fwd j) -
      (wgt δ n ^ s : ℝ) * f n‖ ^ 2 :=
    tsum_nonneg fun n => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

private lemma energy_h1_nonneg (δ : ℝ) (s : ℤ) (α : ℝ) (f : Plane → ℂ) : 0 ≤ h1Sq δ s α f :=
  (energy_l2_nonneg δ s f).trans (energy_l2_le_h1 δ s α f)

/-- The reciprocal weight of the test `ω ^ (2 s) f` is the weight of `f`. -/
private lemma energy_test_wgt (δ : ℝ) (s : ℤ) (n : Plane) (z : ℂ) :
    ((wgt δ n ^ (-s) : ℝ) : ℂ) * ((((wgt δ n ^ s) ^ 2 : ℝ) : ℂ) * z) =
        ((wgt δ n ^ s : ℝ) : ℂ) * z ∧
      wgt δ n ^ (-s) * ‖(((wgt δ n ^ s) ^ 2 : ℝ) : ℂ) * z‖ = wgt δ n ^ s * ‖z‖ := by
  have h : wgt δ n ^ (-s) * (wgt δ n ^ s) ^ 2 = wgt δ n ^ s := by
    rw [zpow_neg, sq, ← mul_assoc,
      inv_mul_cancel₀ (zpow_ne_zero _ (energy_wgt_pos δ n).ne'), one_mul]
  refine ⟨by rw [← mul_assoc, ← Complex.ofReal_mul, h], ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc, h]

private lemma energy_h1_test (δ : ℝ) (s : ℤ) (α : ℝ) (f : Plane → ℂ) :
    h1Sq δ (-s) α (fun n => (((wgt δ n ^ s) ^ 2 : ℝ) : ℂ) * f n) = h1Sq δ s α f := by
  simp only [h1Sq, l2Sq, fun n => (energy_test_wgt δ s n (f n)).1,
    fun n => (energy_test_wgt δ s n (f n)).2]

private lemma energy_pairH1_test {N : ℕ} [NeZero N] (δ : ℝ) (w : Site N → Plane → ℂ) :
    pairH1Sq δ (-1) (fun x n => (((wgt δ n ^ (1 : ℤ)) ^ 2 : ℝ) : ℂ) * w x n) =
      pairH1Sq δ 1 w := by
  unfold pairH1Sq pairL2Sq
  simp only [fun x n => (energy_test_wgt δ 1 n (w x n)).1,
    fun x n => (energy_test_wgt δ 1 n (w x n)).2]

/-- The first norm of a function of a pair on the pair lattice. -/
private lemma energy_pairH1 {N : ℕ} [NeZero N] (δ : ℝ) (w : Site N → Plane → ℂ)
    (hw : ∀ x, (w x).support.Finite) (g : Site N × Plane → ℂ)
    (hg : ∀ x n, g (x, n) = (wgt δ n : ℂ) * w x n) :
    pairL2Sq δ 1 w = (δ / N) ^ 2 * ∑' p, ‖g p‖ ^ 2 ∧
      pairH1Sq δ 1 w = pairL2Sq δ 1 w + (1 / (2 * (N : ℝ))) ^ 2 * ∑ j : Fin 2,
        ((∑' p, ‖g (p + (toSite (fwd j), fwd j)) - g p‖ ^ 2) +
          ∑' p, ‖g (p + (0, -fwd j)) - g p‖ ^ 2) := by
  have hgf : g.support.Finite := by
    refine (energy_prod_finite hw).subset fun p hp h => hp ?_
    have h' : w p.1 p.2 = 0 := h
    rw [← Prod.mk.eta (p := p), hg, h', mul_zero]
  have hn : ∀ x n, wgt δ n ^ (1 : ℤ) * ‖w x n‖ = ‖g (x, n)‖ := fun x n => by
    rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (energy_wgt_pos δ n).le, zpow_one]
  have sg : Summable fun p => ‖g p‖ ^ 2 :=
    energy_summable (hgf.subset fun p hp h => hp (by simp [h]))
  have s1 : ∀ j : Fin 2, Summable fun p => ‖g (p + (toSite (fwd j), fwd j)) - g p‖ ^ 2 :=
    fun j => energy_diff_summable (Equiv.addRight (toSite (fwd j), fwd j)) hgf
  have s2 : ∀ j : Fin 2, Summable fun p => ‖g (p + (0, -fwd j)) - g p‖ ^ 2 :=
    fun j => energy_diff_summable (Equiv.addRight ((0 : Site N), -fwd j)) hgf
  have hL : pairL2Sq δ 1 w = (δ / N) ^ 2 * ∑' p, ‖g p‖ ^ 2 := by
    unfold pairL2Sq
    simp only [hn]
    rw [energy_sum_tsum sg]
  refine ⟨hL, ?_⟩
  unfold pairH1Sq
  dsimp only
  congr 2
  have e : ∀ (x : Site N) (n : Plane), ∑ j : Fin 2,
      (‖((wgt δ (n + fwd j) ^ (1 : ℤ) : ℝ) : ℂ) * w (x + toSite (fwd j)) (n + fwd j) -
          ((wgt δ n ^ (1 : ℤ) : ℝ) : ℂ) * w x n‖ ^ 2 +
        ‖((wgt δ (n - fwd j) ^ (1 : ℤ) : ℝ) : ℂ) * w x (n - fwd j) -
          ((wgt δ n ^ (1 : ℤ) : ℝ) : ℂ) * w x n‖ ^ 2) =
      ∑ j : Fin 2, (‖g ((x, n) + (toSite (fwd j), fwd j)) - g (x, n)‖ ^ 2 +
        ‖g ((x, n) + (0, -fwd j)) - g (x, n)‖ ^ 2) := by
    intro x n
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [zpow_one, Prod.mk_add_mk, add_zero, ← sub_eq_add_neg, hg]
  simp only [e]
  have s3 : ∀ j : Fin 2, Summable fun p => ‖g (p + (toSite (fwd j), fwd j)) - g p‖ ^ 2 +
      ‖g (p + (0, -fwd j)) - g p‖ ^ 2 := fun j => (s1 j).add (s2 j)
  rw [energy_sum_tsum (h := fun p => ∑ j : Fin 2,
      (‖g (p + (toSite (fwd j), fwd j)) - g p‖ ^ 2 + ‖g (p + (0, -fwd j)) - g p‖ ^ 2))
      (summable_sum fun j _ => s3 j), Summable.tsum_finsetSum fun j _ => s3 j]
  exact Finset.sum_congr rfl fun j _ => (s1 j).tsum_add (s2 j)

/-! ### The weighted lower bounds -/

/-- The weighted kinetic pairing of the sum operator controls the first norm up to the second norm,
because `|∇ log ω| ≤ 1`; proof of (26.7) [eq:P7]. -/
theorem pair_energy_ge : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∀ w : Site N → Plane → ℂ, (∀ x, (w x).support.Finite) →
    c * pairH1Sq δ 1 w - C * pairL2Sq δ 1 w ≤
      (δ / N) ^ 2 * ∑ x, ∑' n, wgt δ n ^ 2 * (star (w x n) * opB δ w x n).re := by
  refine ⟨2, 10, by norm_num, by norm_num, fun N _ δ hδ hδ1 w hw => ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  set f : Site N × Plane → ℂ := fun p => w p.1 p.2 with hf
  have hff : f.support.Finite := energy_prod_finite hw
  obtain ⟨hL, hH⟩ := energy_pairH1 δ w hw (fun p => (wgt δ p.2 : ℂ) * f p) fun _ _ => rfl
  set S := ∑' p : Site N × Plane, (wgt δ p.2 * ‖f p‖) ^ 2 with hS
  have hgS : ∑' p : Site N × Plane, ‖(wgt δ p.2 : ℂ) * f p‖ ^ 2 = S :=
    tsum_congr fun p => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (energy_wgt_pos δ p.2).le]
  set R : Site N × Plane → Site N × Plane → ℝ := fun t p =>
    wgt δ p.2 ^ 2 * (star (f p) * ((f p - f (p + t)) + (f p - f (p - t)))).re with hR
  have sR : ∀ t, Summable (R t) := fun t =>
    energy_summable (hff.subset fun p hp h0 => hp (by simp [hR, h0]))
  have hbond : ∀ (t : Site N × Plane) (e : Plane), t.2 = e → lenZ e ≤ 1 →
      (∑' p, ‖(wgt δ (p + t).2 : ℂ) * f (p + t) - (wgt δ p.2 : ℂ) * f p‖ ^ 2) -
        4 * δ ^ 2 * S ≤
        ∑' p, R t p := by
    intro t e ht he
    refine energy_bond_wgt hδ hδ1 t Prod.snd f hff fun p => ?_
    rw [Prod.snd_add, ht]
    exact energy_exponent hδ.le _ _ he
  have h1 := fun j : Fin 2 => hbond (toSite (fwd j), fwd j) (fwd j) rfl (energy_lenZ_fwd j).1
  have h2 := fun j : Fin 2 =>
    hbond ((0 : Site N), -fwd j) (-fwd j) rfl (energy_lenZ_fwd j).2
  have hop : ∀ p : Site N × Plane, ((2 * δ ^ 2 : ℝ) : ℂ) * opB δ w p.1 p.2 =
      ∑ j : Fin 2, (((f p - f (p + (toSite (fwd j), fwd j))) +
          (f p - f (p - (toSite (fwd j), fwd j)))) +
        ((f p - f (p + (0, -fwd j))) + (f p - f (p - (0, -fwd j))))) := by
    rintro ⟨x, n⟩
    have e1 : ((2 * δ ^ 2 : ℝ) : ℂ) * ((1 / (2 * δ ^ 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_one_div_cancel (by positivity), Complex.ofReal_one]
    have u0 : unitStep 0 = fwd 0 := rfl
    have u1 : unitStep 1 = -fwd 0 := rfl
    have u2 : unitStep 2 = fwd 1 := rfl
    have u3 : unitStep 3 = -fwd 1 := rfl
    have hneg : ∀ e : Plane, (toSite (-e) : Site N) = -toSite e := fun e => by simp [toSite]
    unfold opB
    rw [← mul_assoc, e1, one_mul, Fin.sum_univ_four, Fin.sum_univ_two, u0, u1, u2, u3]
    simp only [hf, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, sub_neg_eq_add, hneg,
      ← sub_eq_add_neg]
    ring
  have hpt : ∀ p : Site N × Plane, wgt δ p.2 ^ 2 * (star (f p) * opB δ w p.1 p.2).re =
      (1 / (2 * δ ^ 2)) * ∑ j : Fin 2,
        (R (toSite (fwd j), fwd j) p + R (0, -fwd j) p) := by
    intro p
    have e : (star (f p) * (((2 * δ ^ 2 : ℝ) : ℂ) * opB δ w p.1 p.2)).re =
        2 * δ ^ 2 * (star (f p) * opB δ w p.1 p.2).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    rw [hop, Finset.mul_sum, Complex.re_sum] at e
    have e' : ∑ j : Fin 2, (R (toSite (fwd j), fwd j) p + R (0, -fwd j) p) =
        wgt δ p.2 ^ 2 * (2 * δ ^ 2 * (star (f p) * opB δ w p.1 p.2).re) := by
      rw [← e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hR, mul_add, Complex.add_re]
    rw [e']
    field_simp
  have hsum : ∑ x, ∑' n, wgt δ n ^ 2 * (star (w x n) * opB δ w x n).re =
      (1 / (2 * δ ^ 2)) * ∑ j : Fin 2,
        ((∑' p, R (toSite (fwd j), fwd j) p) + ∑' p, R (0, -fwd j) p) := by
    have s0 : Summable fun p : Site N × Plane =>
        wgt δ p.2 ^ 2 * (star (f p) * opB δ w p.1 p.2).re :=
      energy_summable (hff.subset fun p hp h0 => hp (by simp [h0]))
    have e := energy_sum_tsum s0
    simp only [hf] at e
    rw [e]
    have e2 : ∑' p : Site N × Plane, wgt δ p.2 ^ 2 * (star (f p) * opB δ w p.1 p.2).re =
        (1 / (2 * δ ^ 2)) * ∑ j : Fin 2,
          ((∑' p, R (toSite (fwd j), fwd j) p) + ∑' p, R (0, -fwd j) p) := by
      rw [tsum_congr hpt, tsum_mul_left,
        Summable.tsum_finsetSum fun j _ => (sR _).add (sR _)]
      congr 1
      exact Finset.sum_congr rfl fun j _ => (sR _).tsum_add (sR _)
    exact e2
  rw [hsum, hH, hL, hgS]
  simp only [Fin.sum_univ_two]
  set D₁ := ∑' p, ‖(wgt δ (p + (toSite (fwd 0), fwd 0)).2 : ℂ) * f (p + (toSite (fwd 0), fwd 0)) -
    (wgt δ p.2 : ℂ) * f p‖ ^ 2
  set D₂ := ∑' p, ‖(wgt δ (p + (toSite (fwd 1), fwd 1)).2 : ℂ) * f (p + (toSite (fwd 1), fwd 1)) -
    (wgt δ p.2 : ℂ) * f p‖ ^ 2
  set D₃ := ∑' p : Site N × Plane, ‖(wgt δ (p + (0, -fwd 0)).2 : ℂ) * f (p + (0, -fwd 0)) -
    (wgt δ p.2 : ℂ) * f p‖ ^ 2
  set D₄ := ∑' p : Site N × Plane, ‖(wgt δ (p + (0, -fwd 1)).2 : ℂ) * f (p + (0, -fwd 1)) -
    (wgt δ p.2 : ℂ) * f p‖ ^ 2
  have k1 := h1 0
  have k2 := h1 1
  have k3 := h2 0
  have k4 := h2 1
  have hsumk : D₁ + D₃ + (D₂ + D₄) - 16 * δ ^ 2 * S ≤
      (∑' p, R (toSite (fwd 0), fwd 0) p) + (∑' p, R (0, -fwd 0) p) +
        ((∑' p, R (toSite (fwd 1), fwd 1) p) + ∑' p, R (0, -fwd 1) p) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsumk (show (0 : ℝ) ≤ 1 / (2 * (N : ℝ) ^ 2) by positivity)
  have e3 : (δ / N) ^ 2 * (1 / (2 * δ ^ 2)) = 1 / (2 * (N : ℝ) ^ 2) := by field_simp
  have e4 : (1 / (2 * (N : ℝ) ^ 2)) * (D₁ + D₃ + (D₂ + D₄) - 16 * δ ^ 2 * S) =
      2 * ((δ / N) ^ 2 * S + (1 / (2 * (N : ℝ))) ^ 2 * (D₁ + D₃ + (D₂ + D₄))) -
        10 * ((δ / N) ^ 2 * S) := by
    field_simp
    ring
  rw [← mul_assoc ((δ / (N : ℝ)) ^ 2), e3, ← e4]
  exact hmul

/-- The same bound for the profile; proof of (26.7) [eq:P7]. -/
theorem profile_energy_ge : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ a : Plane → ℂ, a.support.Finite → c * h1Sq δ 1 0 a - C * l2Sq δ 1 a ≤
      δ ^ 2 * ∑' n, wgt δ n ^ 2 * (star (a n) * blkB δ (0, 0) a n).re := by
  refine ⟨1, 9, one_pos, by norm_num, fun δ hδ hδ1 a ha => ?_⟩
  obtain ⟨hl, hh⟩ := energy_h1 δ 1 0 a (fun n => (wgt δ n : ℂ) * a n)
    (fun n => by simp only [zpow_one]) ha
  set S := ∑' n, (wgt δ n * ‖a n‖) ^ 2 with hS
  have hgS : ∑' n, ‖(wgt δ n : ℂ) * a n‖ ^ 2 = S :=
    tsum_congr fun n => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (energy_wgt_pos δ n).le]
  set R : Fin 2 → Plane → ℝ := fun j n =>
    wgt δ n ^ 2 * (star (a n) * ((a n - a (n + fwd j)) + (a n - a (n - fwd j)))).re with hR
  have sR : ∀ j, Summable (R j) := fun j =>
    energy_summable (ha.subset fun n hn h0 => hn (by simp [hR, h0]))
  have hbond : ∀ j : Fin 2,
      (∑' n, ‖(wgt δ (n + fwd j) : ℂ) * a (n + fwd j) - (wgt δ n : ℂ) * a n‖ ^ 2) -
        4 * δ ^ 2 * S ≤ ∑' n, R j n := fun j =>
    energy_bond_wgt hδ hδ1 (fwd j) id a ha fun n =>
      energy_exponent hδ.le _ _ (energy_lenZ_fwd j).1
  have hpt : ∀ n, δ ^ 2 * (wgt δ n ^ 2 * (star (a n) * blkB δ (0, 0) a n).re) =
      ∑ j, R j n := by
    intro n
    have e : ((δ ^ 2 : ℝ) : ℂ) * blkB δ (0, 0) a n =
        ∑ j : Fin 2, ((a n - a (n + fwd j)) + (a n - a (n - fwd j))) := by
      have e1 : ((δ ^ 2 : ℝ) : ℂ) * ((1 / δ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_one_div_cancel (by positivity), Complex.ofReal_one]
      have u0 : ((1, 0) : Plane) = fwd 0 := rfl
      have u1 : ((0, 1) : Plane) = fwd 1 := rfl
      unfold blkB
      rw [← mul_assoc, e1, one_mul, Fin.sum_univ_two, u0, u1]
      simp only [mul_zero, Real.cos_zero, sub_self, add_zero, Complex.ofReal_one, one_mul,
        Complex.ofReal_zero, zero_mul]
      ring
    have e2 : (star (a n) * (((δ ^ 2 : ℝ) : ℂ) * blkB δ (0, 0) a n)).re =
        δ ^ 2 * (star (a n) * blkB δ (0, 0) a n).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    rw [e, Finset.mul_sum, Complex.re_sum] at e2
    simp only [hR]
    rw [← Finset.mul_sum, e2]
    ring
  have hsum : δ ^ 2 * ∑' n, wgt δ n ^ 2 * (star (a n) * blkB δ (0, 0) a n).re =
      ∑ j, ∑' n, R j n := by
    rw [← tsum_mul_left, tsum_congr hpt, Summable.tsum_finsetSum fun j _ => sR j]
  rw [hsum, hh, hl, hgS]
  simp only [Fin.sum_univ_two]
  have k1 := hbond 0
  have k2 := hbond 1
  have hS0 : 0 ≤ δ ^ 2 * S := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  linarith

/-! ### Dual norms -/

private lemma energy_cs (s : ℤ) (δ : ℝ) (g f : Plane → ℂ) (hg : g.support.Finite)
    (hf : f.support.Finite) :
    ‖∑' n, star (g n) * f n‖ ≤ Real.sqrt (∑' n, (wgt δ n ^ s * ‖g n‖) ^ 2) *
      Real.sqrt (∑' n, (wgt δ n ^ (-s) * ‖f n‖) ^ 2) := by
  classical
  set T := hg.toFinset ∪ hf.toFinset with hT
  have h1 : ∀ n ∉ T, g n = 0 ∧ f n = 0 := by
    intro n hn
    simp only [hT, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or,
      not_not] at hn
    exact hn
  rw [tsum_eq_sum (s := T) fun n hn => by simp [h1 n hn],
    tsum_eq_sum (s := T) fun n hn => by simp [h1 n hn],
    tsum_eq_sum (s := T) fun n hn => by simp [h1 n hn]]
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (Real.sum_mul_le_sqrt_mul_sqrt T _ _))
  refine Finset.sum_congr rfl fun n _ => ?_
  have hw := energy_wgt_pos δ n
  rw [norm_mul, norm_star, _root_.zpow_neg]
  field_simp

private lemma energy_dual_finite (δ α : ℝ) (s : ℤ) (g : Plane → ℂ) (hg : g.support.Finite) :
    DualLe δ s α g (Real.sqrt (l2Sq δ s g)) := by
  refine ⟨Real.sqrt_nonneg _, fun f hf => ?_⟩
  have h := energy_cs s δ g f hg hf
  calc ‖(δ : ℂ) ^ 2 * ∑' n, star (g n) * f n‖ = δ ^ 2 * ‖∑' n, star (g n) * f n‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ δ ^ 2 * (Real.sqrt (∑' n, (wgt δ n ^ s * ‖g n‖) ^ 2) *
          Real.sqrt (∑' n, (wgt δ n ^ (-s) * ‖f n‖) ^ 2)) := by gcongr
    _ = Real.sqrt (l2Sq δ s g) * Real.sqrt (l2Sq δ (-s) f) := by
        unfold l2Sq
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
          ← sq_abs δ]
        ring
    _ ≤ Real.sqrt (l2Sq δ s g) * Real.sqrt (h1Sq δ (-s) α f) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (energy_l2_le_h1 _ _ _ _))
          (Real.sqrt_nonneg _)

private lemma energy_dual_mono {δ α t t' : ℝ} {s : ℤ} {g : Plane → ℂ} (h : DualLe δ s α g t)
    (htt : t ≤ t') : DualLe δ s α g t' :=
  ⟨h.1.trans htt, fun f hf =>
    (h.2 f hf).trans (mul_le_mul_of_nonneg_right htt (Real.sqrt_nonneg _))⟩

private lemma energy_dual_add {δ α t₁ t₂ : ℝ} {s : ℤ} {g₁ g₂ : Plane → ℂ}
    (h₁ : DualLe δ s α g₁ t₁) (h₂ : DualLe δ s α g₂ t₂) :
    DualLe δ s α (fun n => g₁ n + g₂ n) (t₁ + t₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun f hf => ?_⟩
  have s1 : ∀ g : Plane → ℂ, Summable fun n => star (g n) * f n := fun g =>
    energy_summable (hf.subset fun n hn h => hn (by simp [h]))
  have e : ∑' n, star (g₁ n + g₂ n) * f n =
      (∑' n, star (g₁ n) * f n) + ∑' n, star (g₂ n) * f n := by
    rw [← (s1 g₁).tsum_add (s1 g₂)]
    exact tsum_congr fun n => by rw [star_add, add_mul]
  rw [e, mul_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁.2 f hf) (h₂.2 f hf))

private lemma energy_dual_smul {δ α t : ℝ} {s : ℤ} {g : Plane → ℂ} (c : ℂ)
    (h : DualLe δ s α g t) : DualLe δ s α (fun n => c * g n) (‖c‖ * t) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1, fun f hf => ?_⟩
  have e : ∑' n, star (c * g n) * f n = star c * ∑' n, star (g n) * f n := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by rw [star_mul', mul_assoc]
  rw [e, mul_left_comm, norm_mul, norm_star, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 f hf) (norm_nonneg _)

private lemma energy_pair_finite {N : ℕ} [NeZero N] (δ : ℝ) (s : ℤ)
    (g : Site N → Plane → ℂ) (hg : ∀ x, (g x).support.Finite) :
    PairDualLe δ s g (Real.sqrt (pairL2Sq δ s g)) := by
  refine ⟨Real.sqrt_nonneg _, fun f hf => ?_⟩
  have h : ‖∑ x, ∑' n, star (g x n) * f x n‖ ≤
      Real.sqrt (∑ x, ∑' n, (wgt δ n ^ s * ‖g x n‖) ^ 2) *
        Real.sqrt (∑ x, ∑' n, (wgt δ n ^ (-s) * ‖f x n‖) ^ 2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ =>
      energy_cs s δ (g x) (f x) (hg x) (hf x)).trans ?_)
    refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _).trans (le_of_eq ?_)
    congr 2 <;> exact Finset.sum_congr rfl fun x _ =>
      Real.sq_sqrt (tsum_nonneg fun n => by positivity)
  have h2 : pairL2Sq δ (-s) f ≤ pairH1Sq δ (-s) f := by
    unfold pairH1Sq
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
      tsum_nonneg fun n => Finset.sum_nonneg fun j _ => by positivity))
  calc ‖((δ / N : ℝ) : ℂ) ^ 2 * ∑ x, ∑' n, star (g x n) * f x n‖
      = (δ / N) ^ 2 * ‖∑ x, ∑' n, star (g x n) * f x n‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ (δ / N) ^ 2 * (Real.sqrt (∑ x, ∑' n, (wgt δ n ^ s * ‖g x n‖) ^ 2) *
          Real.sqrt (∑ x, ∑' n, (wgt δ n ^ (-s) * ‖f x n‖) ^ 2)) := by gcongr
    _ = Real.sqrt (pairL2Sq δ s g) * Real.sqrt (pairL2Sq δ (-s) f) := by
        unfold pairL2Sq
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
          ← sq_abs (δ / N)]
        ring
    _ ≤ Real.sqrt (pairL2Sq δ s g) * Real.sqrt (pairH1Sq δ (-s) f) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)

private lemma energy_pair_mono {N : ℕ} [NeZero N] {δ t t' : ℝ} {s : ℤ} {g : Site N → Plane → ℂ}
    (h : PairDualLe δ s g t) (htt : t ≤ t') : PairDualLe δ s g t' :=
  ⟨h.1.trans htt, fun f hf =>
    (h.2 f hf).trans (mul_le_mul_of_nonneg_right htt (Real.sqrt_nonneg _))⟩

private lemma energy_pair_add {N : ℕ} [NeZero N] {δ t₁ t₂ : ℝ} {s : ℤ}
    {g₁ g₂ : Site N → Plane → ℂ} (h₁ : PairDualLe δ s g₁ t₁) (h₂ : PairDualLe δ s g₂ t₂) :
    PairDualLe δ s (fun x n => g₁ x n + g₂ x n) (t₁ + t₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun f hf => ?_⟩
  have s1 : ∀ (g : Site N → Plane → ℂ) x, Summable fun n => star (g x n) * f x n := fun g x =>
    energy_summable ((hf x).subset fun n hn h => hn (by simp [h]))
  have e : ∑ x, ∑' n, star (g₁ x n + g₂ x n) * f x n =
      (∑ x, ∑' n, star (g₁ x n) * f x n) + ∑ x, ∑' n, star (g₂ x n) * f x n := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← (s1 g₁ x).tsum_add (s1 g₂ x)]
    exact tsum_congr fun n => by rw [star_add, add_mul]
  rw [e, mul_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁.2 f hf) (h₂.2 f hf))

private lemma energy_pair_smul {N : ℕ} [NeZero N] {δ t : ℝ} {s : ℤ} {g : Site N → Plane → ℂ}
    (c : ℂ) (h : PairDualLe δ s g t) : PairDualLe δ s (fun x n => c * g x n) (‖c‖ * t) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1, fun f hf => ?_⟩
  have e : ∑ x, ∑' n, star (c * g x n) * f x n = star c * ∑ x, ∑' n, star (g x n) * f x n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by rw [star_mul', mul_assoc]
  rw [e, mul_left_comm, norm_mul, norm_star, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 f hf) (norm_nonneg _)

private lemma energy_pair_smul_real {N : ℕ} [NeZero N] {δ t : ℝ} {s : ℤ}
    {g : Site N → Plane → ℂ} {k : ℝ} (hk : 0 ≤ k) (h : PairDualLe δ s g t) :
    PairDualLe δ s (fun x n => (k : ℂ) * g x n) (k * t) := by
  have := energy_pair_smul (k : ℂ) h
  rwa [Complex.norm_real, Real.norm_of_nonneg hk] at this

/-- The real part of the pairing with the test `ω ^ (2 s) a`. -/
private lemma energy_test_re (δ : ℝ) (s : ℤ) (g a : Plane → ℂ) (ha : a.support.Finite) :
    ((δ : ℂ) ^ 2 * ∑' n, star (g n) * ((((wgt δ n ^ s) ^ 2 : ℝ) : ℂ) * a n)).re =
      δ ^ 2 * ∑' n, (wgt δ n ^ s) ^ 2 * (star (a n) * g n).re := by
  have hs : Summable fun n => star (g n) * ((((wgt δ n ^ s) ^ 2 : ℝ) : ℂ) * a n) :=
    energy_summable (ha.subset fun n hn h => hn (by simp [h]))
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_tsum hs]
  congr 1
  refine tsum_congr fun n => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul]
  congr 1
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma energy_pair_test_re {N : ℕ} [NeZero N] (δ : ℝ) (g w : Site N → Plane → ℂ)
    (hw : ∀ x, (w x).support.Finite) :
    (((δ / N : ℝ) : ℂ) ^ 2 *
        ∑ x, ∑' n, star (g x n) * ((((wgt δ n ^ (1 : ℤ)) ^ 2 : ℝ) : ℂ) * w x n)).re =
      (δ / N) ^ 2 * ∑ x, ∑' n, wgt δ n ^ 2 * (star (w x n) * g x n).re := by
  have hs : ∀ x, Summable fun n =>
      star (g x n) * ((((wgt δ n ^ (1 : ℤ)) ^ 2 : ℝ) : ℂ) * w x n) := fun x =>
    energy_summable ((hw x).subset fun n hn h => hn (by simp [h]))
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.re_tsum (hs x)]
  refine tsum_congr fun n => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul, zpow_one]
  congr 1
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-! ### The commutator -/

private lemma energy_parseval {N : ℕ} [NeZero N] (F : Site N → Plane → ℂ)
    (hF : ∀ x, (F x).support.Finite) : pairL2Sq δ 1 F = ∑ κ, l2Sq δ 1 (block F κ) := by
  have s1 : ∀ x : Site N, Summable fun n => (wgt δ n ^ (1 : ℤ) * ‖F x n‖) ^ 2 := fun x =>
    energy_summable ((hF x).subset fun n hn h => hn (by simp [h]))
  have s2 : ∀ κ : Site N, Summable fun n => (wgt δ n ^ (1 : ℤ) * ‖block F κ n‖) ^ 2 := fun κ =>
    energy_summable ((energy_block_finite hF κ).subset fun n hn h => hn (by simp [h]))
  have h1 : ∀ n, ∑ κ, (wgt δ n ^ (1 : ℤ) * ‖block F κ n‖) ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * ∑ x, (wgt δ n ^ (1 : ℤ) * ‖F x n‖) ^ 2 := by
    intro n
    simp only [mul_pow, ← Finset.mul_sum]
    rw [block_parseval]
    ring
  unfold pairL2Sq l2Sq
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun κ _ => s2 κ,
    ← Summable.tsum_finsetSum fun x _ => s1 x, tsum_congr h1, tsum_mul_left]
  ring

private lemma energy_comm : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (δ Γ : ℝ), 0 < δ → δ ≤ 1 →
    ∀ c : Option (Fin 4 × Bool) → Plane → ℂ, (∀ t, CoefLe Γ (c t)) →
    ∀ w : Site N → Plane → ℂ, (∀ x, (w x).support.Finite) →
    PairDualLe δ 1 (pairComm δ c w) (C * Γ * Real.sqrt (pairH1Sq δ 1 w)) := by
  obtain ⟨Cc, hCc, hgap⟩ := block_comm_gap
  obtain ⟨_, Ch, -, hCh, hh1⟩ := block_h1
  refine ⟨Cc * Real.sqrt Ch, mul_pos hCc (Real.sqrt_pos.2 hCh),
    fun N _ δ Γ hδ hδ1 c hc w hw => ?_⟩
  have hfin : ∀ x, (pairComm δ c w x).support.Finite := energy_pairComm_finite δ c hw
  have hΓ : 0 ≤ Γ := le_trans
    (mul_nonneg (norm_nonneg _) (pow_nonneg
      (by have : 0 ≤ lenZ 0 := Real.sqrt_nonneg _; linarith) _)) (hc none 0)
  refine energy_pair_mono (energy_pair_finite δ 1 _ hfin) ?_
  have h1 := hgap N δ Γ 0 hδ hδ1 le_rfl c hc Finset.univ Finset.univ
    (fun _ _ _ _ => Real.sqrt_nonneg _) w hw (fun κ hκ => absurd (Finset.mem_univ κ) hκ)
  have h2 := (hh1 N δ 1 hδ w fun x =>
    energy_summable ((hw x).subset fun n hn h => hn (by simp [h]))).2
  rw [← energy_parseval _ hfin, add_zero, one_pow, div_one] at h1
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  refine (Real.sqrt_le_sqrt h3).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hCc.le hΓ), Real.sqrt_mul hCh.le]
  ring

/-! ### The parameters -/

private lemma energy_rpow_le_exp (p : ℝ) {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    ∀ᶠ u : ℝ in Filter.atTop, u ^ p ≤ k * Real.exp (c * u) := by
  filter_upwards [(isLittleO_rpow_exp_pos_mul_atTop p hc).bound hk] with u hu
  exact (le_abs_self _).trans (by simpa using hu)

/-- The sizes of the parameters of Lemma 24 [lem:trace] for large `u`. -/
private lemma energy_par (ℓ₀ : ℝ) {B : ℝ} (hB : max 1 (|ℓ₀| + 1) ≤ B) (U : ℝ) :
    ∃ u₀ : ℝ, ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
      U ≤ u ∧ 16 ≤ u ∧ u ^ 12 ≤ parK u B ∧ 0 < parEps M N ∧ parEps M N ≤ 1 / parK u B ^ 2 ∧
      1 / parK u B ^ 2 ≤ 2 * parEps M N ∧ 0 < parMesh u B N ∧ parMesh u B N ≤ 1 ∧
      (N : ℝ) * parMesh u B N = parK u B / 2 ∧
      Real.sqrt (1 + Real.log (1 / parMesh u B N)) ≤ 3 * u ∧
      |d| * (N : ℝ) ^ 2 ≤ 2 * u * parEps M N ^ 2 ∧
      u ^ ℓ₀ / parK u B ≤ 1 / u ∧
      Real.exp (-(100 * u)) ≤ parEps M N / parK u B := by
  have hB1 : 1 ≤ B := (le_max_left _ _).trans hB
  have hBℓ : ℓ₀ + 1 ≤ B :=
    (add_le_add (le_abs_self ℓ₀) le_rfl).trans ((le_max_right _ _).trans hB)
  obtain ⟨u₁, h1⟩ := Filter.eventually_atTop.1
    ((energy_rpow_le_exp (36 * B) (by norm_num : (0 : ℝ) < 100) (by norm_num : (0 : ℝ) < 1 / 2)).and
      ((Filter.eventually_ge_atTop U).and (Filter.eventually_ge_atTop (16 : ℝ))))
  refine ⟨u₁, fun u M d N _ hp => ?_⟩
  obtain ⟨hexp, hU, h16⟩ := h1 u hp.large
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hK12 : u ^ 12 ≤ parK u B := by
    rw [parK, ← Real.rpow_natCast u 12]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
  have hK0 : 0 < parK u B := Real.rpow_pos_of_pos hu0 _
  have huK : u ≤ parK u B := (le_self_pow₀ hu1 (by norm_num : 12 ≠ 0)).trans hK12
  have hK1 : 1 ≤ parK u B := hu1.trans huK
  have hK2 : parK u B ^ 2 = u ^ (24 * B) := by
    rw [parK, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    congr 1
    push_cast
    ring
  have hK3 : parK u B ^ 3 = u ^ (36 * B) := by
    rw [parK, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    congr 1
    push_cast
    ring
  have hM0 : 0 < M := by linarith [hp.one_le]
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
  have hKN : parK u B ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)).trans hp.fine
  have hN16 : (16 : ℝ) ≤ N := h16.trans (huK.trans hKN)
  have hN0 : (0 : ℝ) < N := by linarith
  have hR : Real.sqrt M * u ^ (-(24 * B)) = Real.sqrt M / parK u B ^ 2 := by
    rw [hK2, Real.rpow_neg hu0.le, div_eq_mul_inv]
  have hNle : (N : ℝ) * parK u B ^ 2 ≤ Real.sqrt M := by
    rw [← le_div_iff₀ (by positivity), ← hR, hp.side]
    exact Nat.floor_le (by positivity)
  have hNlt : Real.sqrt M < (N + 1) * parK u B ^ 2 := by
    rw [← div_lt_iff₀ (by positivity), ← hR, hp.side]
    exact Nat.lt_floor_add_one _
  have hε0 : 0 < parEps M N := div_pos hN0 hsM
  have hε1 : parEps M N ≤ 1 / parK u B ^ 2 := by
    rw [parEps, div_le_div_iff₀ hsM (by positivity), one_mul]
    exact hNle
  have hε2 : 1 / parK u B ^ 2 ≤ 2 * parEps M N := by
    rw [parEps, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hsM, one_mul]
    have h := mul_le_mul_of_nonneg_right (show (N : ℝ) + 1 ≤ 2 * N by linarith)
      (sq_nonneg (parK u B))
    exact hNlt.le.trans h
  have hδ0 : 0 < parMesh u B N := div_pos hK0 (by positivity)
  have hδ1 : parMesh u B N ≤ 1 := by
    rw [parMesh, div_le_one (by positivity)]
    linarith
  have hside : (N : ℝ) * parMesh u B N = parK u B / 2 := by
    rw [parMesh]
    field_simp
  have hNM : (N : ℝ) ≤ Real.sqrt M :=
    (le_mul_of_one_le_right hN0.le (one_le_pow₀ hK1)).trans hNle
  have hlog : Real.sqrt (1 + Real.log (1 / parMesh u B N)) ≤ 3 * u := by
    have h2 : 1 / parMesh u B N ≤ 2 * Real.sqrt M := by
      rw [parMesh, one_div_div, div_le_iff₀ hK0]
      have h := mul_le_mul hNM hK1 zero_le_one hsM.le
      linarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul two_ne_zero hsM.ne', Real.log_sqrt hM0.le] at h3
    have h4 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
    have h5 := hp.log_le
    have h6 : 1 + Real.log (1 / parMesh u B N) ≤ (3 * u) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt h6).trans_eq (Real.sqrt_sq (by positivity))
  have hmass : |d| * (N : ℝ) ^ 2 ≤ 2 * u * parEps M N ^ 2 := by
    have e : |d| * (N : ℝ) ^ 2 = (|d| * M) * parEps M N ^ 2 := by
      rw [parEps, div_pow, Real.sq_sqrt hM0.le]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hp.shift_le (sq_nonneg _)
  have hcoef : u ^ ℓ₀ / parK u B ≤ 1 / u := by
    rw [div_le_div_iff₀ hK0 hu0, one_mul, parK]
    calc u ^ ℓ₀ * u = u ^ (ℓ₀ + 1) := by rw [Real.rpow_add hu0, Real.rpow_one]
      _ ≤ u ^ (12 * B) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have hcut : Real.exp (-(100 * u)) ≤ parEps M N / parK u B := by
    have h2 : 1 / (2 * parK u B ^ 3) ≤ parEps M N / parK u B := by
      have h3 : 1 / (2 * parK u B ^ 3) = (1 / parK u B ^ 2 / 2) / parK u B := by
        field_simp
      rw [h3]
      exact div_le_div_of_nonneg_right (by linarith) hK0.le
    refine le_trans ?_ h2
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [hK3]
    linarith
  exact ⟨hU, h16, hK12, hε0, hε1, hε2, hδ0, hδ1, hside, hlog, hmass, hcoef, hcut⟩

private lemma energy_supp {A B u M d Γ : ℝ} {N : ℕ} [NeZero N] {X : Site N → ℝ}
    {w : Site N → Plane → ℂ} {a : Plane → ℂ} (hL : Loc A B u M d Γ X w a)
    (hδ : 0 < parMesh u B N) : (∀ x, (w x).support.Finite) ∧ a.support.Finite := by
  have h := energy_ball hδ (2 * parCut A u)
  exact ⟨fun x => h.subset fun n hn => not_lt.1 fun h' => hn (hL.supp_pair x n h'),
    h.subset fun n hn => not_lt.1 fun h' => hn (hL.supp_slot n h')⟩

/-- `H² ≤ P² + Q H` bounds `H`. -/
private lemma energy_quad {H P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : H ^ 2 ≤ P ^ 2 + Q * H) : H ≤ P + Q := by
  by_contra hc
  rw [not_le] at hc
  nlinarith [mul_le_mul_of_nonneg_left hc.le hP,
    mul_lt_mul_of_pos_right (show P < H - Q by linarith) (show 0 < H by linarith)]

/-- Absorption: `c H² - E ≤ (α + β H) H` with `β ≤ c / 2` bounds `H`. -/
private lemma energy_absorb {H c E α β P : ℝ} (hc : 0 < c) (hα : 0 ≤ α)
    (hβ : β ≤ c / 2) (hP : 0 ≤ P) (hE : 2 * E / c ≤ P ^ 2)
    (h : c * H ^ 2 - E ≤ (α + β * H) * H) : H ≤ P + 2 * α / c := by
  refine energy_quad hP (div_nonneg (by positivity) hc.le) ?_
  have h1 := mul_le_mul_of_nonneg_right hβ (sq_nonneg H)
  have h2 : c / 2 * H ^ 2 ≤ E + α * H := by nlinarith
  have h3 : H ^ 2 ≤ 2 * E / c + 2 * α / c * H := by
    have e : 2 * E / c + 2 * α / c * H = (E + α * H) / (c / 2) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-! ### The energy bounds -/

set_option maxHeartbeats 400000 in
-- all the bounds of (26.7) are derived in one proof, with shared parameter facts
/-- The bounds (26.7) [eq:P7] with their dependence on `u`, and the dual norm of the sum operator
without its commutator term. -/
private lemma energy_main (ℓ₀ C₀ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, max 1 (|ℓ₀| + 1) ≤ B →
    ∃ u₀ : ℝ, ∀ (A u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
    ∀ X : Site N → ℝ, GoodField (C₀ * u ^ 2) X → ∀ (w : Site N → Plane → ℂ) (a : Plane → ℂ),
    Loc A B u M d (C₀ * u ^ ℓ₀ / parK u B) X w a →
    (16 ≤ u ∧ u ^ 12 ≤ parK u B ∧ 0 < parEps M N ∧ parEps M N ≤ 1 / parK u B ^ 2 ∧
      1 / parK u B ^ 2 ≤ 2 * parEps M N ∧ 0 < parMesh u B N ∧ parMesh u B N ≤ 1 ∧
      (N : ℝ) * parMesh u B N = parK u B / 2 ∧ u ^ ℓ₀ / parK u B ≤ 1 / u) ∧
    0 ≤ C₀ ∧ (∀ x, (w x).support.Finite) ∧ a.support.Finite ∧
    pairH1Sq (parMesh u B N) 1 w ≤ C ^ 2 ∧
    h1Sq (parMesh u B N) 1 0 a ≤ (C * parEps M N) ^ 2 ∧
    DualLe (parMesh u B N) 1 0 (blkB (parMesh u B N) (0, 0) a)
      (C * u ^ max ℓ₀ 2 * parEps M N / parK u B) ∧
    PairDualLe (parMesh u B N) 1 (opB (parMesh u B N) w) (C * u ^ max ℓ₀ 2 / parK u B) ∧
    PairDualLe (parMesh u B N) 1 (opC (parMesh u B N) w) (C * u ^ max ℓ₀ 2 / parK u B) ∧
    ∃ c : Option (Fin 4 × Bool) → Plane → ℂ, (∀ t, CoefLe (C₀ * u ^ ℓ₀ / parK u B) (c t)) ∧
      PairDualLe (parMesh u B N) 1
        (fun x n => opB (parMesh u B N) w x n - pairComm (parMesh u B N) c w x n)
        (C * u ^ 2 * parEps M N / parK u B) := by
  obtain ⟨Cs, hCs, hsrc⟩ := source_dual_le
  obtain ⟨Cg, hCg, hfield⟩ := field_pair_dual
  obtain ⟨Cf, hCf, hprof⟩ := field_profile_dual
  obtain ⟨Cc, hCc, hcomm⟩ := energy_comm
  obtain ⟨ce, Ce, hce, hCe, hpe⟩ := pair_energy_ge
  obtain ⟨cp, Cp, hcp, hCp, hpp⟩ := profile_energy_ge
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = |C₀| := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hGdef ▸ abs_nonneg _
  obtain ⟨H₀, hH₀⟩ : ∃ H₀ : ℝ, H₀ = Real.sqrt (2 * Ce / ce) + 2 * (2 + 6 * Cs) / ce :=
    ⟨_, rfl⟩
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : ℝ, H₁ = Real.sqrt (2 * Cp / cp) + 4 / cp := ⟨_, rfl⟩
  have hH₀0 : 0 ≤ H₀ := by rw [hH₀]; positivity
  have hH₁0 : 0 ≤ H₁ := by rw [hH₁]; positivity
  obtain ⟨T₁, hT₁⟩ : ∃ T : ℝ, T = (2 + 6 * Cs) + (2 * Cg * G + Cc * G) * H₀ := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T : ℝ, T = 2 + (2 * Cf * G + G) * H₁ := ⟨_, rfl⟩
  obtain ⟨T₃, hT₃⟩ : ∃ T : ℝ, T = (2 + 6 * Cs) + 2 * Cg * G * H₀ := ⟨_, rfl⟩
  have hT₁0 : 0 ≤ T₁ := by rw [hT₁]; positivity
  have hT₂0 : 0 ≤ T₂ := by rw [hT₂]; positivity
  have hT₃0 : 0 ≤ T₃ := by rw [hT₃]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 + H₀ + H₁ + T₁ + T₂ + T₃ := ⟨_, rfl⟩
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC0, fun B hB => ?_⟩
  obtain ⟨u₀, hpar⟩ := energy_par ℓ₀ hB
    (max (2 * (2 * Cg * G + Cc * G) / ce) (2 * (2 * Cf * G + G) / cp))
  refine ⟨u₀, fun A u M d N _ hp X hX w a hL => ?_⟩
  obtain ⟨hU, h16, hK12, hε0, hε1, hε2, hδ0, hδ1, hside, hlog, hmass, hcoef, hcut⟩ :=
    hpar u M d N hp
  obtain ⟨hwf, haf⟩ := energy_supp hL hδ0
  have hnormal := hL.normal
  obtain ⟨r, hr, hrn, hre⟩ := hL.eq_slot
  obtain ⟨c, e, hc, hef, hen, heq⟩ := hL.eq_sum
  obtain ⟨c', e', hc', hef', hen', heq'⟩ := hL.eq_diff
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hK0 : 0 < parK u B := lt_of_lt_of_le (by positivity) hK12
  have hC₀ : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hX.1 0)) (by positivity)
  have hGC : G = C₀ := by rw [hGdef, abs_of_nonneg hC₀]
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = u ^ max ℓ₀ 2 := ⟨_, rfl⟩
  have hV2 : u ^ 2 ≤ V := by
    rw [hVdef, ← Real.rpow_natCast u 2]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; exact le_max_right _ _)
  have hVℓ : u ^ ℓ₀ ≤ V := hVdef ▸ Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _)
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
  have hV1 : 1 ≤ V := hu2.trans hV2
  rw [← hVdef]
  have huℓ : 0 ≤ u ^ ℓ₀ := (Real.rpow_pos_of_pos hu0 _).le
  have hu3K : u ^ 3 ≤ parK u B := (pow_le_pow_right₀ hu1 (by norm_num)).trans hK12
  have h8uK : 8 * u ≤ parK u B := by
    refine le_trans ?_ hu3K
    have h : 8 ≤ u ^ 2 := by nlinarith
    calc 8 * u ≤ u ^ 2 * u := mul_le_mul_of_nonneg_right h hu0.le
      _ = u ^ 3 := by ring
  have hK8 : 8 ≤ parK u B := le_trans (by linarith) h8uK
  refine ⟨⟨h16, hK12, hε0, hε1, hε2, hδ0, hδ1, hside, hcoef⟩, hC₀, hwf, haf, ?_⟩
  set K := parK u B with hK
  set ε := parEps M N with hε
  set δ := parMesh u B N with hδ
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = 1 / K := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hkdef]; positivity
  have hkK : k * K = 1 := by rw [hkdef, one_div_mul_cancel hK0.ne']
  have hk1 : k ≤ 1 := by rw [hkdef, div_le_one hK0]; linarith
  have hεk : ε ≤ k ^ 2 := by rw [hkdef, one_div_pow]; exact hε1
  have hu3k : u ^ 3 * k ≤ 1 := by
    rw [hkdef, mul_one_div, div_le_one hK0]; exact hu3K
  have h8uk : 8 * u * k ≤ 1 := by
    rw [hkdef, mul_one_div, div_le_one hK0]; exact h8uK
  have h8k : 8 * k ≤ 1 := by
    rw [hkdef, mul_one_div, div_le_one hK0]; exact hK8
  have hk2 : k ^ 2 ≤ 1 := pow_le_one₀ hk0.le hk1
  have hε1' : ε ≤ 1 := hεk.trans hk2
  have hεk' : ε ≤ k := hεk.trans (by nlinarith)
  have hℓk : u ^ ℓ₀ * k ≤ 1 / u := by rw [hkdef, mul_one_div]; exact hcoef
  have hexpk : Real.exp (-(100 * u)) ≤ ε * k := by rw [hkdef, mul_one_div]; exact hcut
  have hdiv : ∀ x : ℝ, x / K = x * k := fun x => by rw [hkdef, mul_one_div]
  have hdiv2 : ∀ x : ℝ, x / K ^ 2 = x * k ^ 2 := fun x => by
    rw [hkdef, one_div_pow, mul_one_div]
  have hΓ : C₀ * u ^ ℓ₀ / K = C₀ * (u ^ ℓ₀ * k) := by rw [hdiv, mul_assoc]
  have hΓ0 : 0 ≤ C₀ * u ^ ℓ₀ / K := by rw [hΓ]; positivity
  have hNδ : (N : ℝ) * δ = K / 2 := hside
  have hNδ1 : 1 ≤ (N : ℝ) * δ := by rw [hNδ]; linarith
  have hNδ2 : 2 ≤ (N : ℝ) * δ := by rw [hNδ]; linarith
  have hu2εk : u ^ 2 * ε * k * u ≤ 1 := by
    have h1 : ε * k ≤ k := mul_le_of_le_one_left hk0.le hε1'
    calc u ^ 2 * ε * k * u = u ^ 3 * (ε * k) := by ring
      _ ≤ u ^ 3 * k := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := hu3k
  have hwl : Real.sqrt (pairL2Sq δ 1 w) ≤ 1 := by
    have h : 0 ≤ ε⁻¹ * Real.sqrt (l2Sq δ 1 a) :=
      mul_nonneg (inv_nonneg.2 hε0.le) (Real.sqrt_nonneg _)
    linarith
  have hal : Real.sqrt (l2Sq δ 1 a) ≤ ε := by
    have h : ε⁻¹ * Real.sqrt (l2Sq δ 1 a) ≤ 1 := by
      linarith [Real.sqrt_nonneg (pairL2Sq δ 1 w)]
    rwa [inv_mul_le_iff₀ hε0, mul_one] at h
  -- the profile
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = Real.sqrt (h1Sq δ 1 0 a) := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hHdef ▸ Real.sqrt_nonneg _
  have hHsq : H ^ 2 = h1Sq δ 1 0 a := by
    rw [hHdef]; exact Real.sq_sqrt (energy_h1_nonneg _ _ _ _)
  obtain ⟨αa, hαa⟩ : ∃ x : ℝ, x = 4 * k ^ 2 * (|d| * N ^ 2) * ε + Real.exp (-(100 * u)) :=
    ⟨_, rfl⟩
  obtain ⟨βa, hβa⟩ : ∃ x : ℝ, x = 2 * Cf * C₀ * (u ^ 2 * ε * k) + C₀ * (u ^ ℓ₀ * k) :=
    ⟨_, rfl⟩
  have hDa : DualLe δ 1 0 (blkB δ (0, 0) a) (αa + βa * H) := by
    have h4 : 4 / K ^ 2 = 4 * k ^ 2 := hdiv2 4
    have h4' : 0 ≤ 4 / K ^ 2 := by positivity
    have ha1 := energy_dual_smul ((4 / K ^ 2 * (d * N ^ 2) : ℝ) : ℂ)
      (energy_dual_finite δ 0 1 a haf)
    have ha2 := energy_dual_smul ((4 / K ^ 2 * ε : ℝ) : ℂ)
      (hprof N δ (C₀ * u ^ 2) X hδ0 hδ1 hNδ1 hX a haf)
    have ha3 := energy_dual_mono (energy_dual_finite δ 0 1 r hr) hrn
    have e : blkB δ (0, 0) a = fun n => ((4 / K ^ 2 * (d * N ^ 2) : ℝ) : ℂ) * a n +
        ((4 / K ^ 2 * ε : ℝ) : ℂ) * (((N * X (toSite n) : ℝ) : ℂ) * a n) + r n := by
      funext n
      rw [hre]
      push_cast
      ring
    rw [e]
    refine energy_dual_mono (energy_dual_add (energy_dual_add ha1 ha2) ha3) ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg h4',
      abs_of_nonneg (sq_nonneg (N : ℝ)), abs_of_nonneg hε0.le, ← hHdef]
    have h5 : 4 / K ^ 2 * (|d| * N ^ 2) * Real.sqrt (l2Sq δ 1 a) ≤
        4 * k ^ 2 * (|d| * N ^ 2) * ε := by
      rw [h4]
      exact mul_le_mul_of_nonneg_left hal (by positivity)
    have h6 : 4 / K ^ 2 * ε * (Cf * (C₀ * u ^ 2) * (N * δ) * H) =
        2 * Cf * C₀ * (u ^ 2 * ε * k) * H := by
      rw [h4, hNδ]
      linear_combination (2 * Cf * C₀ * u ^ 2 * ε * k * H) * hkK
    rw [hαa, hβa, ← hΓ]
    linarith
  have hαk : αa ≤ 2 * (ε * k) := by
    have h5 : |d| * (N : ℝ) ^ 2 ≤ 2 * u * ε ^ 2 := hmass
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5
      (show (0 : ℝ) ≤ 4 * k ^ 2 by positivity)) hε0.le
    have h7 : 4 * k ^ 2 * (2 * u * ε ^ 2) * ε = (8 * u * k) * (ε * ε) * (ε * k) := by ring
    have h8 : (8 * u * k) * (ε * ε) ≤ 1 :=
      (mul_le_of_le_one_left (mul_nonneg hε0.le hε0.le) h8uk).trans
        ((mul_le_of_le_one_left hε0.le hε1').trans hε1')
    have h9 := mul_le_of_le_one_left (mul_nonneg hε0.le hk0.le) h8
    rw [hαa]
    linarith
  have hHa : H ≤ H₁ * ε := by
    have h1 := hpp δ hδ0 hδ1 a haf
    have h2 := hDa.2 _ (show (fun n => (((wgt δ n ^ (1 : ℤ)) ^ 2 : ℝ) : ℂ) * a n).support.Finite
      from haf.subset fun n hn h => hn (by simp [h]))
    rw [energy_h1_test, ← hHdef] at h2
    have h3 := (Complex.re_le_norm _).trans h2
    rw [energy_test_re δ 1 _ a haf] at h3
    simp only [zpow_one] at h3
    have hl : l2Sq δ 1 a ≤ ε ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hal 2
      rwa [Real.sq_sqrt (energy_l2_nonneg _ _ _)] at h
    have h4 : cp * H ^ 2 - Cp * ε ^ 2 ≤ (αa + βa * H) * H := by
      rw [hHsq]
      have h5 := mul_le_mul_of_nonneg_left hl hCp.le
      linarith
    have hβc : βa ≤ cp / 2 := by
      have h5 : u ^ 2 * ε * k ≤ 1 / u := by rw [le_div_iff₀ hu0]; exact hu2εk
      have h6 : βa ≤ (2 * Cf * C₀ + C₀) * (1 / u) := by
        rw [hβa, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h5 (by positivity))
          (mul_le_mul_of_nonneg_left hℓk hC₀)
      refine h6.trans ?_
      have h7 := (le_max_right _ _).trans hU
      rw [hGC, div_le_iff₀ hcp] at h7
      rw [mul_one_div, div_le_iff₀ hu0]
      linarith
    have hα0 : 0 ≤ αa := by rw [hαa]; positivity
    have h5 := energy_absorb (P := Real.sqrt (2 * Cp / cp) * ε) hcp hα0 hβc
      (mul_nonneg (Real.sqrt_nonneg _) hε0.le)
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; exact le_of_eq (by ring)) h4
    have h6 : 2 * αa / cp ≤ 4 / cp * ε := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hcp.le
      have h7 := mul_le_of_le_one_right hε0.le hk1
      linarith
    rw [hH₁, add_mul]
    linarith
  have hTa : αa + βa * H ≤ C * V * ε / K := by
    have hβ0 : 0 ≤ βa := by rw [hβa]; positivity
    have h1 : αa ≤ 2 * (V * (ε * k)) :=
      hαk.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (mul_nonneg hε0.le hk0.le) hV1) two_pos.le)
    have h2 : βa ≤ (2 * Cf * C₀ + C₀) * (V * k) := by
      have h3 : u ^ 2 * ε * k ≤ V * k :=
        mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (sq_nonneg u) hε1').trans hV2) hk0.le
      rw [hβa, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVℓ hk0.le) hC₀)
    have h3 : βa * H ≤ (2 * Cf * C₀ + C₀) * (V * k) * (H₁ * ε) :=
      mul_le_mul h2 hHa hH0 (mul_nonneg (by positivity) (mul_nonneg (by positivity) hk0.le))
    have h4 : T₂ ≤ C := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4
      (show 0 ≤ V * (ε * k) from mul_nonneg (by positivity) (mul_nonneg hε0.le hk0.le))
    rw [hdiv]
    rw [hT₂, hGC] at h5
    linear_combination h1 + h3 + h5
  -- the pair
  obtain ⟨Hw, hHw⟩ : ∃ x : ℝ, x = Real.sqrt (pairH1Sq δ 1 w) := ⟨_, rfl⟩
  have hHw0 : 0 ≤ Hw := hHw ▸ Real.sqrt_nonneg _
  have hpH0 : 0 ≤ pairH1Sq δ 1 w := by
    obtain ⟨hl, hh⟩ := energy_pairH1 δ w hwf (fun p => (wgt δ p.2 : ℂ) * w p.1 p.2) fun _ _ => rfl
    rw [hh, hl]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ =>
        add_nonneg (tsum_nonneg fun _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)))
  have hHwsq : Hw ^ 2 = pairH1Sq δ 1 w := by rw [hHw]; exact Real.sq_sqrt hpH0
  have hwsum : ∀ x, Summable fun n => (wgt δ n * ‖w x n‖) ^ 2 := fun x =>
    energy_summable ((hwf x).subset fun n hn h => hn (by simp [h]))
  obtain ⟨hF1, hF2⟩ := hfield N δ (C₀ * u ^ 2) X hδ0 hδ1 hNδ1 hX w hwsum
  obtain ⟨hS1, hS2⟩ := hsrc N δ hδ0 hδ1 hNδ2 a
    (energy_summable (haf.subset fun n hn h => hn (by simp [h])))
  rw [← hHw] at hF1 hF2
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hS0 : Cs * (δ / N) * Real.sqrt (1 + Real.log (1 / δ)) * Real.sqrt (l2Sq δ 1 a) ≤
      Cs * (δ / N) * (3 * u) * ε :=
    mul_le_mul (mul_le_mul_of_nonneg_left hlog (mul_nonneg hCs.le (div_nonneg hδ0.le hN0.le))) hal
      (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hCs.le (div_nonneg hδ0.le hN0.le))
        (by positivity))
  have hS1' := energy_pair_mono hS1 hS0
  have hS2' := energy_pair_mono hS2 hS0
  have hsrcnorm : ∀ q : ℝ, q * k ^ 2 * (N : ℝ) ^ 2 * (Cs * (δ / N) * (3 * u) * ε) =
      q * (3 / 2) * Cs * (u * ε * k) := by
    intro q
    have h : (N : ℝ) ^ 2 * (δ / N) = K / 2 := by rw [← hNδ]; field_simp
    linear_combination (q * k ^ 2 * Cs * (3 * u) * ε) * h + (q * Cs * (3 / 2) * u * ε * k) * hkK
  have hfnorm : k ^ 2 * ε * (Cg * (C₀ * u ^ 2) * (N * δ) * Hw) =
      Cg * C₀ * (u ^ 2 * ε * k) * Hw / 2 := by
    rw [hNδ]
    linear_combination (Cg * C₀ * u ^ 2 * ε * k * Hw / 2) * hkK
  have hCm := hcomm N δ _ hδ0 hδ1 c hc w hwf
  have hCm' := hcomm N δ _ hδ0 hδ1 c' hc' w hwf
  rw [← hHw] at hCm hCm'
  have hE := energy_pair_mono (energy_pair_finite δ 1 e hef) hen
  have hE' := energy_pair_mono (energy_pair_finite δ 1 e' hef') hen'
  obtain ⟨α, hα⟩ : ∃ x : ℝ,
      x = 8 * u * ε ^ 2 * k ^ 2 + 6 * Cs * (u * ε * k) + Real.exp (-(100 * u)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ x : ℝ,
      x = 2 * Cg * C₀ * (u ^ 2 * ε * k) + Cc * (C₀ * (u ^ ℓ₀ * k)) := ⟨_, rfl⟩
  have hrest : PairDualLe δ 1 (fun x n => opB δ w x n - pairComm δ c w x n)
      (α + 2 * Cg * C₀ * (u ^ 2 * ε * k) * Hw) := by
    have h2 : (2 : ℝ) / K ^ 2 = 2 * k ^ 2 := hdiv2 2
    have hw1 := energy_pair_smul (((2 * k ^ 2) * (2 * (d * N ^ 2)) : ℝ) : ℂ)
      (energy_pair_finite δ 1 w hwf)
    have hf1 := energy_pair_smul_real (k := 2 * k ^ 2 * ε) (by positivity) hF1
    have hf2 := energy_pair_smul_real (k := 2 * k ^ 2 * ε) (by positivity) hF2
    have hs1 := energy_pair_smul_real (k := 2 * k ^ 2 * (N : ℝ) ^ 2) (by positivity) hS1'
    have hs2 := energy_pair_smul_real (k := 2 * k ^ 2 * (N : ℝ) ^ 2) (by positivity) hS2'
    have eq : (fun x n => opB δ w x n - pairComm δ c w x n) = fun x n =>
        (((2 * k ^ 2) * (2 * (d * N ^ 2)) : ℝ) : ℂ) * w x n +
        ((2 * k ^ 2 * ε : ℝ) : ℂ) * (((N * X x : ℝ) : ℂ) * w x n) +
        ((2 * k ^ 2 * ε : ℝ) : ℂ) * (((N * X (x - toSite n) : ℝ) : ℂ) * w x n) +
        ((2 * k ^ 2 * (N : ℝ) ^ 2 : ℝ) : ℂ) * srcX a x n +
        ((2 * k ^ 2 * (N : ℝ) ^ 2 : ℝ) : ℂ) * srcY a x n + e x n := by
      funext x n
      rw [heq, h2]
      push_cast
      ring
    rw [eq]
    refine energy_pair_mono (energy_pair_add (energy_pair_add (energy_pair_add
      (energy_pair_add (energy_pair_add hw1 hf1) hf2) hs1) hs2) hE) ?_
    have h3 : ‖(((2 * k ^ 2) * (2 * (d * N ^ 2)) : ℝ) : ℂ)‖ * Real.sqrt (pairL2Sq δ 1 w) ≤
        8 * u * ε ^ 2 * k ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 * k ^ 2 by positivity), abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), abs_mul,
        abs_of_nonneg (sq_nonneg (N : ℝ))]
      have h4 : |d| * (N : ℝ) ^ 2 ≤ 2 * u * ε ^ 2 := hmass
      refine (mul_le_of_le_one_right (by positivity) hwl).trans ?_
      have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 4 * k ^ 2 by positivity)
      linear_combination h5
    have h4 : 2 * k ^ 2 * ε * (Cg * (C₀ * u ^ 2) * (N * δ) * Hw) =
        Cg * C₀ * (u ^ 2 * ε * k) * Hw := by linear_combination 2 * hfnorm
    have h5 : 2 * k ^ 2 * (N : ℝ) ^ 2 * (Cs * (δ / N) * (3 * u) * ε) = 3 * Cs * (u * ε * k) := by
      linear_combination hsrcnorm 2
    rw [h4, h5, hα]
    linarith
  have hB' : PairDualLe δ 1 (opB δ w) (α + β * Hw) := by
    have h := energy_pair_add hrest hCm
    have eq : (fun x n => (opB δ w x n - pairComm δ c w x n) + pairComm δ c w x n) = opB δ w := by
      funext x n
      ring
    rw [eq, hΓ] at h
    refine energy_pair_mono h (le_of_eq ?_)
    rw [hβ]
    ring
  have hα' : α ≤ (2 + 6 * Cs) * (u ^ 2 * ε * k) := by
    have h1 : 8 * u * ε ^ 2 * k ^ 2 ≤ u * ε * k := by
      have h2 : 8 * (ε * k) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hk0.le hε1') (by norm_num)) h8k
      have h3 := mul_le_of_le_one_right
        (show 0 ≤ u * ε * k by exact mul_nonneg (mul_nonneg hu0.le hε0.le) hk0.le) h2
      linear_combination h3
    have h4 : u * ε * k ≤ u ^ 2 * ε * k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_self_pow₀ hu1 two_ne_zero) hε0.le) hk0.le
    have h5 : ε * k ≤ u ^ 2 * ε * k :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hε0.le hu2) hk0.le
    have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 6 * Cs by positivity)
    rw [hα]
    linarith
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hu2εk1 : u ^ 2 * ε * k ≤ 1 / u := by rw [le_div_iff₀ hu0]; exact hu2εk
  have hu2εk2 : u ^ 2 * ε * k ≤ 1 :=
    hu2εk1.trans (by rw [div_le_one hu0]; exact hu1)
  have hHwb : Hw ≤ H₀ := by
    have h1 := hpe N δ hδ0 hδ1 w hwf
    have h2 := hB'.2 (fun x n => (((wgt δ n ^ (1 : ℤ)) ^ 2 : ℝ) : ℂ) * w x n)
      fun x => (hwf x).subset fun n hn h => hn (by simp [h])
    rw [energy_pairH1_test, ← hHw] at h2
    have h3 := (Complex.re_le_norm _).trans h2
    rw [energy_pair_test_re δ _ w hwf] at h3
    have hl : pairL2Sq δ 1 w ≤ 1 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hwl 2
      have h0 : 0 ≤ pairL2Sq δ 1 w := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ =>
        tsum_nonneg fun _ => sq_nonneg _)
      rwa [Real.sq_sqrt h0, one_pow] at h
    have h4 : ce * Hw ^ 2 - Ce ≤ (α + β * Hw) * Hw := by
      rw [hHwsq]
      have h5 := mul_le_mul_of_nonneg_left hl hCe.le
      linarith
    have hβc : β ≤ ce / 2 := by
      have h6 : β ≤ (2 * Cg * C₀ + Cc * C₀) * (1 / u) := by
        rw [hβ, add_mul, mul_assoc Cc C₀]
        exact add_le_add (mul_le_mul_of_nonneg_left hu2εk1 (by positivity))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓk hC₀) hCc.le)
      refine h6.trans ?_
      have h7 := (le_max_left _ _).trans hU
      rw [hGC, div_le_iff₀ hce] at h7
      rw [mul_one_div, div_le_iff₀ hu0]
      linarith
    have h5 := energy_absorb (P := Real.sqrt (2 * Ce / ce)) hce hα0 hβc (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt (by positivity)]) h4
    have h6 : 2 * α / ce ≤ 2 * (2 + 6 * Cs) / ce := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ two_pos.le) hce.le
      exact hα'.trans (mul_le_of_le_one_right (by positivity) hu2εk2)
    rw [hH₀]
    linarith
  have hu2V : u ^ 2 * ε * k ≤ V * k :=
    mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (sq_nonneg u) hε1').trans hV2) hk0.le
  have hTw : α + β * Hw ≤ C * V / K := by
    have h1 : α ≤ (2 + 6 * Cs) * (V * k) :=
      hα'.trans (mul_le_mul_of_nonneg_left hu2V (by positivity))
    have h2 : β ≤ (2 * Cg * C₀ + Cc * C₀) * (V * k) := by
      rw [hβ, add_mul, mul_assoc Cc C₀]
      exact add_le_add (mul_le_mul_of_nonneg_left hu2V (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hVℓ hk0.le) hC₀) hCc.le)
    have h3 : β * Hw ≤ (2 * Cg * C₀ + Cc * C₀) * (V * k) * H₀ :=
      mul_le_mul h2 hHwb hHw0 (mul_nonneg (by positivity) (mul_nonneg (by positivity) hk0.le))
    have h4 : T₁ ≤ C := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4
      (show 0 ≤ V * k from mul_nonneg (by positivity) hk0.le)
    rw [hdiv]
    rw [hT₁, hGC] at h5
    linear_combination h1 + h3 + h5
  have hTr : α + 2 * Cg * C₀ * (u ^ 2 * ε * k) * Hw ≤ C * u ^ 2 * ε / K := by
    have h1 := mul_le_mul_of_nonneg_left hHwb
      (show 0 ≤ 2 * Cg * C₀ * (u ^ 2 * ε * k) from
        mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (sq_nonneg u) hε0.le) hk0.le))
    have h4 : T₃ ≤ C := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4
      (show 0 ≤ u ^ 2 * ε * k from mul_nonneg (mul_nonneg (sq_nonneg u) hε0.le) hk0.le)
    rw [hdiv]
    rw [hT₃, hGC] at h5
    linear_combination hα' + h1 + h5
  have hC' : PairDualLe δ 1 (opC δ w) (α + β * Hw) := by
    have h1 : (1 : ℝ) / K ^ 2 = k ^ 2 := (hdiv2 1).trans (one_mul _)
    have hf1 := energy_pair_smul_real (k := k ^ 2 * ε) (by positivity) hF1
    have hf2 := energy_pair_smul ((-(k ^ 2 * ε) : ℝ) : ℂ) hF2
    have hs1 := energy_pair_smul_real (k := k ^ 2 * (N : ℝ) ^ 2) (by positivity) hS1'
    have hs2 := energy_pair_smul ((-(k ^ 2 * (N : ℝ) ^ 2) : ℝ) : ℂ) hS2'
    have eq : opC δ w = fun x n =>
        ((k ^ 2 * ε : ℝ) : ℂ) * (((N * X x : ℝ) : ℂ) * w x n) +
        ((-(k ^ 2 * ε) : ℝ) : ℂ) * (((N * X (x - toSite n) : ℝ) : ℂ) * w x n) +
        ((k ^ 2 * (N : ℝ) ^ 2 : ℝ) : ℂ) * srcX a x n +
        ((-(k ^ 2 * (N : ℝ) ^ 2) : ℝ) : ℂ) * srcY a x n + pairComm δ c' w x n + e' x n := by
      funext x n
      rw [heq', h1]
      push_cast
      ring
    rw [eq]
    refine energy_pair_mono (energy_pair_add (energy_pair_add (energy_pair_add
      (energy_pair_add (energy_pair_add hf1 hf2) hs1) hs2) hCm') hE') ?_
    have n1 : ‖((-(k ^ 2 * ε) : ℝ) : ℂ)‖ = k ^ 2 * ε := by
      rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
    have n2 : ‖((-(k ^ 2 * (N : ℝ) ^ 2) : ℝ) : ℂ)‖ = k ^ 2 * (N : ℝ) ^ 2 := by
      rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
    have h5 : k ^ 2 * (N : ℝ) ^ 2 * (Cs * (δ / N) * (3 * u) * ε) =
        3 / 2 * Cs * (u * ε * k) := by linear_combination hsrcnorm 1
    rw [n1, n2, hfnorm, h5, hΓ, hα, hβ]
    have h6 : 0 ≤ Cg * C₀ * (u ^ 2 * ε * k) * Hw :=
      mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (sq_nonneg u) hε0.le) hk0.le)) hHw0
    have h7 : 0 ≤ Cs * (u * ε * k) :=
      mul_nonneg hCs.le (mul_nonneg (mul_nonneg hu0.le hε0.le) hk0.le)
    have h8 : 0 ≤ 8 * u * ε ^ 2 * k ^ 2 := by positivity
    linear_combination h6 + 3 * h7 + h8
  refine ⟨?_, ?_, energy_dual_mono hDa hTa, energy_pair_mono hB' hTw,
    energy_pair_mono hC' hTw, c, hc, energy_pair_mono hrest hTr⟩
  · rw [← hHwsq]
    exact pow_le_pow_left₀ hHw0 (hHwb.trans (by linarith)) 2
  · rw [← hHsq]
    refine pow_le_pow_left₀ hH0 (hHa.trans (mul_le_mul_of_nonneg_right ?_ hε0.le)) 2
    linarith

/-- The energy bounds (26.7) [eq:P7]. -/
theorem loc_energy (ℓ₀ : ℝ) : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ A C₀ : ℝ, 20 < A → ∃ C B₁ : ℝ, 0 < C ∧
    ∀ B : ℝ, B₁ ≤ B → ∃ u₀ : ℝ, ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
    ∀ X : Site N → ℝ, GoodField (C₀ * u ^ 2) X → ∀ (w : Site N → Plane → ℂ) (a : Plane → ℂ),
    Loc A B u M d (C₀ * u ^ ℓ₀ / parK u B) X w a →
    pairH1Sq (parMesh u B N) 1 w ≤ (C * u ^ ℓ) ^ 2 ∧
      h1Sq (parMesh u B N) 1 0 a ≤ (C * u ^ ℓ * parEps M N) ^ 2 ∧
      DualLe (parMesh u B N) 1 0 (blkB (parMesh u B N) (0, 0) a)
        (C * u ^ ℓ * parEps M N / parK u B) ∧
      PairDualLe (parMesh u B N) 1 (opB (parMesh u B N) w) (C * u ^ ℓ / parK u B) ∧
      PairDualLe (parMesh u B N) 1 (opC (parMesh u B N) w) (C * u ^ ℓ / parK u B) := by
  refine ⟨max ℓ₀ 2, le_trans (by norm_num) (le_max_right _ _), fun A C₀ _ => ?_⟩
  obtain ⟨C, hC, h⟩ := energy_main ℓ₀ C₀
  refine ⟨C, max 1 (|ℓ₀| + 1), hC, fun B hB => ?_⟩
  obtain ⟨u₀, h⟩ := h B hB
  refine ⟨u₀, fun u M d N _ hp X hX w a hL => ?_⟩
  obtain ⟨hP, -, -, -, hH, hHa, hDa, hB', hC', -⟩ := h A u M d N hp X hX w a hL
  have hV : 1 ≤ u ^ max ℓ₀ 2 :=
    Real.one_le_rpow (le_trans (by norm_num) hP.1) (le_trans (by norm_num) (le_max_right _ _))
  have hCV : C ≤ C * u ^ max ℓ₀ 2 := le_mul_of_one_le_right hC.le hV
  refine ⟨hH.trans (pow_le_pow_left₀ hC.le hCV 2), hHa.trans ?_, hDa, hB', hC'⟩
  exact pow_le_pow_left₀ (mul_nonneg hC.le hP.2.2.1.le)
    (mul_le_mul_of_nonneg_right hCV hP.2.2.1.le) 2

/-- The energy bounds in the Fourier blocks, (26.9) [eq:P9]. -/
theorem loc_blocks (ℓ₀ : ℝ) : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ A C₀ : ℝ, 20 < A → ∃ C B₁ : ℝ, 0 < C ∧
    ∀ B : ℝ, B₁ ≤ B → ∃ u₀ : ℝ, ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
    ∀ X : Site N → ℝ, GoodField (C₀ * u ^ 2) X → ∀ (w : Site N → Plane → ℂ) (a : Plane → ℂ),
    Loc A B u M d (C₀ * u ^ ℓ₀ / parK u B) X w a →
    let δ := parMesh u B N
    ∑ κ, h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) ≤ (C * u ^ ℓ) ^ 2 ∧
      ∃ τ : Site N → ℝ, ∑ κ, τ κ ^ 2 ≤ (C * u ^ ℓ / parK u B) ^ 2 ∧ ∀ κ,
        DualLe δ 1 (lenR (scaledFreq δ κ)) (blkB δ (scaledFreq δ κ) (block w κ)) (τ κ) ∧
        DualLe δ 1 (lenR (scaledFreq δ κ)) (blkC δ (scaledFreq δ κ) (block w κ)) (τ κ) := by
  obtain ⟨ℓ, hℓ, h⟩ := loc_energy ℓ₀
  obtain ⟨_, Ch, -, hCh, hh1⟩ := block_h1
  obtain ⟨Cd, hCd, hdual⟩ := block_dual
  refine ⟨ℓ, hℓ, fun A C₀ hA => ?_⟩
  obtain ⟨C, B₁, hC, h⟩ := h A C₀ hA
  obtain ⟨C', hC'⟩ : ∃ x : ℝ, x = C * (1 + Real.sqrt Ch + Real.sqrt (2 * Cd)) := ⟨_, rfl⟩
  have hC'0 : 0 < C' := by rw [hC']; positivity
  have hsq : Ch * C ^ 2 ≤ C' ^ 2 ∧ 2 * Cd * C ^ 2 ≤ C' ^ 2 := by
    have key : ∀ x : ℝ, 0 ≤ x → Real.sqrt x ≤ 1 + Real.sqrt Ch + Real.sqrt (2 * Cd) →
        x * C ^ 2 ≤ C' ^ 2 := by
      intro x hx hle
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg x) hle 2
      rw [Real.sq_sqrt hx] at h1
      rw [hC', mul_pow, mul_comm (C ^ 2)]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg C)
    exact ⟨key Ch hCh.le (by linarith [Real.sqrt_nonneg (2 * Cd)]),
      key (2 * Cd) (by positivity) (by linarith [Real.sqrt_nonneg Ch])⟩
  refine ⟨C', B₁, hC'0, fun B hB => ?_⟩
  obtain ⟨u₀, h⟩ := h B hB
  refine ⟨max u₀ 1, fun u M d N _ hp X hX w a hL => ?_⟩
  intro δ
  have hu : 1 ≤ u := (le_max_right _ _).trans hp.large
  have hu0 : 0 < u := by linarith
  obtain ⟨hH, -, -, hB', hC''⟩ :=
    h u M d N { hp with large := (le_max_left _ _).trans hp.large } X hX w a hL
  have hK0 : 0 < parK u B := Real.rpow_pos_of_pos hu0 _
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hδ : 0 < δ := div_pos hK0 (by positivity)
  obtain ⟨hwf, -⟩ := energy_supp hL hδ
  have hsum : ∀ (g : Site N → Plane → ℂ), (∀ x, (g x).support.Finite) →
      ∀ x, Summable fun n => (wgt δ n ^ (1 : ℤ) * ‖g x n‖) ^ 2 := fun g hg x =>
    energy_summable ((hg x).subset fun n hn h => hn (by simp [h]))
  have huℓ : 0 ≤ u ^ ℓ := (Real.rpow_pos_of_pos hu0 _).le
  constructor
  · refine (hh1 N δ 1 hδ w (hsum w hwf)).2.trans ((mul_le_mul_of_nonneg_left hH hCh.le).trans ?_)
    rw [mul_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsq.1 (sq_nonneg _)
  · obtain ⟨τB, hτB, hsB⟩ := hdual N δ _ 1 hδ (opB δ w)
      (hsum _ fun x => (energy_op_finite δ hwf x).1) hB'
    obtain ⟨τC, hτC, hsC⟩ := hdual N δ _ 1 hδ (opC δ w)
      (hsum _ fun x => (energy_op_finite δ hwf x).2) hC''
    refine ⟨fun κ => Real.sqrt (τB κ ^ 2 + τC κ ^ 2), ?_, fun κ => ⟨?_, ?_⟩⟩
    · have e : ∑ κ, Real.sqrt (τB κ ^ 2 + τC κ ^ 2) ^ 2 = (∑ κ, τB κ ^ 2) + ∑ κ, τC κ ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun κ _ => Real.sq_sqrt (by positivity)
      have h1 : (C' * u ^ ℓ / parK u B) ^ 2 = C' ^ 2 * (u ^ ℓ / parK u B) ^ 2 := by ring
      have h2 : (C * u ^ ℓ / parK u B) ^ 2 = C ^ 2 * (u ^ ℓ / parK u B) ^ 2 := by ring
      have h3 := mul_le_mul_of_nonneg_right hsq.2 (sq_nonneg (u ^ ℓ / parK u B))
      rw [e, h1]
      rw [h2] at hsB hsC
      linarith
    · have h1 := hτB κ
      rw [(block_op hδ.ne' w κ).1] at h1
      refine energy_dual_mono h1 (Real.le_sqrt_of_sq_le ?_)
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have h1 := hτC κ
      rw [(block_op hδ.ne' w κ).2] at h1
      refine energy_dual_mono h1 (Real.le_sqrt_of_sq_le ?_)
      exact le_add_of_nonneg_left (sq_nonneg _)

/-! ### Upper frequencies -/

/-- The gradient of `√(1 + |b|²)` over one step: `φ' - φ` is at most about `δ |b_j| / φ`. -/
private lemma energy_grad {δ b φ φ' : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hφ : 1 ≤ φ)
    (hb : |b| ≤ φ) (hsq : φ' ^ 2 = φ ^ 2 + 2 * δ * b + δ ^ 2) (hφ' : 0 ≤ φ')
    (hlip : |φ' - φ| ≤ δ) : (φ' - φ) ^ 2 ≤ δ ^ 2 * ((b / φ) ^ 2 + 8 * δ) := by
  have hφ0 : 0 < φ := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = |b| / φ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hφ0]; exact hb
  have hbx : |b| = x * φ := by rw [hx]; field_simp
  have h1 : (φ' - φ) * (φ' + φ) = 2 * δ * b + δ ^ 2 := by linear_combination hsq
  have h2 : 2 * φ - δ ≤ φ' + φ := by linarith [(abs_le.1 hlip).1]
  have h3 : |φ' - φ| * (φ' + φ) ≤ δ * (2 * |b| + δ) := by
    rw [← abs_of_nonneg (show 0 ≤ φ' + φ by linarith), ← abs_mul, h1]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos (show 0 < 2 * δ by linarith), abs_of_nonneg (sq_nonneg δ)]
    ring
  have h4 : |φ' - φ| * (2 - δ) * φ ≤ δ * (2 * x + δ) * φ := by
    have h5 : (2 - δ) * φ ≤ 2 * φ - δ := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left (h5.trans h2) (abs_nonneg (φ' - φ))
    have h7 : δ * (2 * |b| + δ) ≤ δ * (2 * x + δ) * φ := by
      rw [hbx]
      nlinarith [mul_le_mul_of_nonneg_left hφ (sq_nonneg δ)]
    rw [mul_assoc]
    exact h6.trans (h3.trans h7)
  have h8 : |φ' - φ| * (2 - δ) ≤ δ * (2 * x + δ) := le_of_mul_le_mul_right h4 hφ0
  have h9 : |φ' - φ| ≤ δ * (x + 2 * δ) := by
    refine le_of_mul_le_mul_right (h8.trans ?_) (show 0 < 2 - δ by linarith)
    nlinarith [mul_nonneg (mul_nonneg hδ.le hδ.le)
      (show 0 ≤ 3 - x - 2 * δ by linarith)]
  have h10 := pow_le_pow_left₀ (abs_nonneg _) h9 2
  rw [sq_abs] at h10
  have h11 : (b / φ) ^ 2 = x ^ 2 := by rw [hx, div_pow, div_pow, sq_abs]
  rw [h11]
  refine h10.trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  nlinarith

/-- Half of the squared relative bond differences of the weight, `κ δ n m`: it is symmetric and
nonnegative, and the four values at one vertex add up to at most `δ² (1 + 17 δ)`, proof of
(27.8) [eq:P17]. -/
private lemma energy_vertex : ∃ κ : ℝ → Plane → Plane → ℝ,
    (∀ δ n m, κ δ n m = κ δ m n) ∧ (∀ δ n m, 0 ≤ κ δ n m) ∧
    (∀ (δ : ℝ) (s : ℤ), s = 1 ∨ s = -1 → ∀ n m,
      (wgt δ m ^ s - wgt δ n ^ s) ^ 2 = 2 * κ δ n m * (wgt δ n ^ s * wgt δ m ^ s)) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ n, (κ δ n (n + fwd 0) + κ δ n (n - fwd 0)) +
      (κ δ n (n + fwd 1) + κ δ n (n - fwd 1)) ≤ δ ^ 2 * (1 + 17 * δ) := by
  refine ⟨fun δ n m =>
    (Real.exp (Real.sqrt (1 + (δ * lenZ m) ^ 2) - Real.sqrt (1 + (δ * lenZ n) ^ 2)) +
      Real.exp (-(Real.sqrt (1 + (δ * lenZ m) ^ 2) - Real.sqrt (1 + (δ * lenZ n) ^ 2))) - 2) / 2,
    fun δ n m => ?_, fun δ n m => ?_, fun δ s hs n m => ?_, fun δ hδ hδ1 n => ?_⟩
  · dsimp only
    rw [neg_sub, neg_sub, add_comm]
  · dsimp only
    have h1 := Real.add_one_le_exp
      (Real.sqrt (1 + (δ * lenZ m) ^ 2) - Real.sqrt (1 + (δ * lenZ n) ^ 2))
    have h2 := Real.add_one_le_exp
      (-(Real.sqrt (1 + (δ * lenZ m) ^ 2) - Real.sqrt (1 + (δ * lenZ n) ^ 2)))
    linarith
  · dsimp only
    rw [energy_wgt_sq δ hs n m]
    ring
  dsimp only
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = Real.sqrt (1 + (δ * lenZ n) ^ 2) := ⟨_, rfl⟩
  have hlen : ∀ m : Plane, lenZ m ^ 2 = (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 := fun m =>
    Real.sq_sqrt (by positivity)
  have hφ2 : φ ^ 2 = 1 + δ ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) := by
    rw [hφ, Real.sq_sqrt (by positivity), mul_pow, hlen]
  have hφ1 : 1 ≤ φ := by
    rw [hφ]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (δ * lenZ n)])
  have hφ0 : 0 < φ := by linarith
  have habs : |δ * (n.1 : ℝ)| ≤ φ ∧ |δ * (n.2 : ℝ)| ≤ φ := by
    constructor <;> refine abs_le_of_sq_le_sq ?_ hφ0.le <;>
      nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg (n.1 : ℝ)),
        mul_nonneg (sq_nonneg δ) (sq_nonneg (n.2 : ℝ))]
  -- one bond
  have hbond : ∀ (e : Plane) (b : ℝ), lenZ e ≤ 1 → |b| ≤ φ →
      δ ^ 2 * (((n + e).1 : ℝ) ^ 2 + ((n + e).2 : ℝ) ^ 2) =
        δ ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) + 2 * δ * b + δ ^ 2 →
      (Real.exp (Real.sqrt (1 + (δ * lenZ (n + e)) ^ 2) - Real.sqrt (1 + (δ * lenZ n) ^ 2)) +
        Real.exp (-(Real.sqrt (1 + (δ * lenZ (n + e)) ^ 2) -
          Real.sqrt (1 + (δ * lenZ n) ^ 2))) - 2) / 2 ≤
        δ ^ 2 * ((b / φ) ^ 2 + 8 * δ) / 2 + δ ^ 4 / 4 := by
    intro e b he hb hq
    have hlip := energy_exponent hδ.le n e he
    have hsq : Real.sqrt (1 + (δ * lenZ (n + e)) ^ 2) ^ 2 = φ ^ 2 + 2 * δ * b + δ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, hlen, hφ2, hq]
      ring
    rw [← hφ] at hlip
    have hg := energy_grad hδ hδ1 hφ1 hb hsq (Real.sqrt_nonneg _) hlip
    rw [← hφ]
    set t := Real.sqrt (1 + (δ * lenZ (n + e)) ^ 2) - φ
    have h1 := energy_cosh (hlip.trans hδ1)
    have h2 : t ^ 4 ≤ δ ^ 4 := by
      have h3 := pow_le_pow_left₀ (abs_nonneg _) hlip 4
      rwa [(show Even 4 by decide).pow_abs] at h3
    linarith
  have u0 : (fwd 0 : Plane) = (1, 0) := rfl
  have u1 : (fwd 1 : Plane) = (0, 1) := rfl
  have h1 := hbond (fwd 0) (δ * n.1) (energy_lenZ_fwd 0).1 habs.1
    (by simp only [u0, Prod.fst_add, Prod.snd_add]; push_cast; ring)
  have h2 := hbond (-fwd 0) (-(δ * n.1)) (energy_lenZ_fwd 0).2 (by rw [abs_neg]; exact habs.1)
    (by simp only [u0, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; push_cast; ring)
  have h3 := hbond (fwd 1) (δ * n.2) (energy_lenZ_fwd 1).1 habs.2
    (by simp only [u1, Prod.fst_add, Prod.snd_add]; push_cast; ring)
  have h4 := hbond (-fwd 1) (-(δ * n.2)) (energy_lenZ_fwd 1).2 (by rw [abs_neg]; exact habs.2)
    (by simp only [u1, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; push_cast; ring)
  rw [← sub_eq_add_neg] at h2 h4
  rw [neg_div, neg_sq] at h2 h4
  have hx : (δ * n.1 / φ) ^ 2 + (δ * n.2 / φ) ^ 2 ≤ 1 := by
    rw [div_pow, div_pow, ← add_div, div_le_one (by positivity), mul_pow, mul_pow, hφ2]
    linarith
  have hd2 := mul_le_mul_of_nonneg_left hx (sq_nonneg δ)
  have hd4 : δ ^ 4 ≤ δ ^ 3 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
  linear_combination h1 + h2 + h3 + h4 + hd2 + hd4

/-- Upper frequencies, (27.8) [eq:P17], in the weight and in the reciprocal weight. -/
theorem upper_le : ∃ C : ℝ, 0 < C ∧ ∀ (u δ t : ℝ) (a : ℝ × ℝ) (s : ℤ), 1 ≤ u → 0 < δ →
    C * u * δ ≤ 1 → 1 + 1 / u ≤ lenR a → δ * |a.1| ≤ Real.pi / 2 → δ * |a.2| ≤ Real.pi / 2 →
    s = 1 ∨ s = -1 → ∀ f : Plane → ℂ, f.support.Finite → DualLe δ s (lenR a) (blkB δ a f) t →
    Real.sqrt (h1Sq δ s (lenR a) f) ≤ C * u * t := by
  refine ⟨300, by norm_num, fun u δ t a s hu hδ hCu ha hb1 hb2 hs f hf hd => ?_⟩
  have hu0 : 0 < u := by linarith
  have hδu : 300 * δ ≤ 1 := le_trans (by nlinarith) hCu
  have hδ1 : δ ≤ 1 := by linarith
  have huδ : 18 * δ ≤ 1 / u := by rw [le_div_iff₀ hu0]; nlinarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = lenR a := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := hα ▸ Real.sqrt_nonneg _
  have hα2 : α ^ 2 = a.1 ^ 2 + a.2 ^ 2 := by rw [hα]; exact Real.sq_sqrt (by positivity)
  rw [← hα] at ha hd ⊢
  have hα1 : 1 ≤ α := le_trans (le_add_of_nonneg_right (by positivity)) ha
  have hρ0 : ∀ n, 0 ≤ wgt δ n ^ s := fun n => zpow_nonneg (energy_wgt_pos δ n).le _
  obtain ⟨hl, hh⟩ := energy_h1 δ s α f (fun n => ((wgt δ n ^ s : ℝ) : ℂ) * f n)
    (fun _ => rfl) hf
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑' n, (wgt δ n ^ s * ‖f n‖) ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ tsum_nonneg fun _ => sq_nonneg _
  have hgS : ∑' n, ‖((wgt δ n ^ s : ℝ) : ℂ) * f n‖ ^ 2 = S :=
    (tsum_congr fun n => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ0 n)]).trans hS.symm
  have hgf : (fun n => ((wgt δ n ^ s : ℝ) : ℂ) * f n).support.Finite :=
    hf.subset fun n hn h => hn (by simp [h])
  obtain ⟨D, hD⟩ : ∃ D : Fin 2 → ℝ, D = fun j => ∑' n,
      ‖((wgt δ (n + fwd j) ^ s : ℝ) : ℂ) * f (n + fwd j) - ((wgt δ n ^ s : ℝ) : ℂ) * f n‖ ^ 2 :=
    ⟨_, rfl⟩
  have hD0 : ∀ j, 0 ≤ D j := fun j => by rw [hD]; exact tsum_nonneg fun _ => sq_nonneg _
  have hD4 : ∀ j, D j ≤ 4 * S := by
    intro j
    have sg : Summable fun n => ‖((wgt δ n ^ s : ℝ) : ℂ) * f n‖ ^ 2 :=
      energy_summable (hgf.subset fun n hn h => hn (by simp only [h, norm_zero]; ring))
    have sg' : Summable fun n => ‖((wgt δ (n + fwd j) ^ s : ℝ) : ℂ) * f (n + fwd j)‖ ^ 2 :=
      sg.comp_injective (Equiv.addRight (fwd j)).injective
    have e : ∑' n, ‖((wgt δ (n + fwd j) ^ s : ℝ) : ℂ) * f (n + fwd j)‖ ^ 2 = S :=
      ((Equiv.addRight (fwd j)).tsum_eq fun n => ‖((wgt δ n ^ s : ℝ) : ℂ) * f n‖ ^ 2).trans hgS
    have h1 : D j ≤ ∑' n, (2 * ‖((wgt δ (n + fwd j) ^ s : ℝ) : ℂ) * f (n + fwd j)‖ ^ 2 +
        2 * ‖((wgt δ n ^ s : ℝ) : ℂ) * f n‖ ^ 2) := by
      rw [hD]
      refine Summable.tsum_le_tsum (fun n => ?_)
        (energy_diff_summable (g := fun n => ((wgt δ n ^ s : ℝ) : ℂ) * f n)
          (Equiv.addRight (fwd j)) hgf) ((sg'.mul_left 2).add (sg.mul_left 2))
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le (((wgt δ (n + fwd j) ^ s : ℝ) : ℂ) * f (n + fwd j))
          (((wgt δ n ^ s : ℝ) : ℂ) * f n)) 2
      nlinarith [sq_nonneg (‖((wgt δ (n + fwd j) ^ s : ℝ) : ℂ) * f (n + fwd j)‖ -
        ‖((wgt δ n ^ s : ℝ) : ℂ) * f n‖)]
    rw [(sg'.mul_left 2).tsum_add (sg.mul_left 2), tsum_mul_left, tsum_mul_left, e, hgS] at h1
    linarith
  -- the bonds
  obtain ⟨κ, hκs, hκ0, hκw, hκv⟩ := energy_vertex
  obtain ⟨R, hR⟩ : ∃ R : Fin 2 → Plane → ℝ, R = fun j n => (wgt δ n ^ s) ^ 2 *
      (star (f n) * ((f n - f (n + fwd j)) + (f n - f (n - fwd j)))).re := ⟨_, rfl⟩
  have sR : ∀ j, Summable (R j) := fun j =>
    energy_summable (hf.subset fun n hn h0 => hn (by simp [hR, h0]))
  have sE : ∀ j : Fin 2, Summable fun n =>
      (κ δ n (n + fwd j) + κ δ n (n - fwd j)) *
        (wgt δ n ^ s * ‖f n‖) ^ 2 := fun j =>
    energy_summable (hf.subset fun n hn h0 => hn (by simp [h0]))
  have hbond : ∀ j : Fin 2, D j - ∑' n,
      (κ δ n (n + fwd j) + κ δ n (n - fwd j)) *
        (wgt δ n ^ s * ‖f n‖) ^ 2 ≤ ∑' n, R j n := by
    intro j
    have h := energy_bond (Equiv.addRight (fwd j)) f hf (fun n => wgt δ n ^ s)
      (fun n => κ δ n (n + fwd j)) (fun n => hκ0 _ _ _)
      (fun n => le_of_eq (hκw δ s hs n (n + fwd j)))
    have e : ∀ n, κ δ (n - fwd j) (n - fwd j + fwd j) = κ δ n (n - fwd j) := fun n => by
      rw [sub_add_cancel, hκs]
    simp only [Equiv.coe_addRight, Equiv.addRight_symm, ← sub_eq_add_neg, e] at h
    rw [hD, hR]
    exact h
  have hE : (∑' n, (κ δ n (n + fwd 0) + κ δ n (n - fwd 0)) *
        (wgt δ n ^ s * ‖f n‖) ^ 2) +
      ∑' n, (κ δ n (n + fwd 1) + κ δ n (n - fwd 1)) *
        (wgt δ n ^ s * ‖f n‖) ^ 2 ≤ δ ^ 2 * (1 + 17 * δ) * S := by
    have sS : Summable fun n => (wgt δ n ^ s * ‖f n‖) ^ 2 :=
      energy_summable (hf.subset fun n hn h0 => hn (by simp [h0]))
    rw [← (sE 0).tsum_add (sE 1), hS, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) ((sE 0).add (sE 1)) (sS.mul_left _)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hκv δ hδ hδ1 n) (sq_nonneg _)
  have hEn : ∀ j : Fin 2, 0 ≤ ∑' n,
      (κ δ n (n + fwd j) + κ δ n (n - fwd j)) *
        (wgt δ n ^ s * ‖f n‖) ^ 2 := fun j =>
    tsum_nonneg fun n => mul_nonneg
      (add_nonneg (hκ0 _ _ _) (hκ0 _ _ _)) (sq_nonneg _)
  -- the block
  obtain ⟨x, hx⟩ : ∃ x : Fin 2 → ℝ, x = ![δ * a.1, δ * a.2] := ⟨_, rfl⟩
  have hx0 : x 0 = δ * a.1 := by rw [hx]; rfl
  have hx1 : x 1 = δ * a.2 := by rw [hx]; rfl
  have hxα : x 0 ^ 2 + x 1 ^ 2 = δ ^ 2 * α ^ 2 := by rw [hx0, hx1, hα2]; ring
  have hxp : ∀ j, |x j| ≤ Real.pi / 2 := fun j => by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [hx0, abs_mul, abs_of_pos hδ]; exact hb1
    · rw [hx1, abs_mul, abs_of_pos hδ]; exact hb2
  have hc0 : ∀ j, 0 ≤ Real.cos (x j) := fun j =>
    Real.cos_nonneg_of_mem_Icc ⟨(abs_le.1 (hxp j)).1, (abs_le.1 (hxp j)).2⟩
  have hc1 : ∀ j, Real.cos (x j) ≤ 1 := fun j => Real.cos_le_one _
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 2 * ((1 - Real.cos (x 0)) + (1 - Real.cos (x 1))) := ⟨_, rfl⟩
  have hblk : ∀ n, ((δ ^ 2 : ℝ) : ℂ) * blkB δ a f n =
      (Real.cos (x 0) : ℂ) * ((f n - f (n + fwd 0)) + (f n - f (n - fwd 0))) +
      (Real.cos (x 1) : ℂ) * ((f n - f (n + fwd 1)) + (f n - f (n - fwd 1))) +
      (μ : ℂ) * f n := by
    intro n
    have e1 : ((δ ^ 2 : ℝ) : ℂ) * ((1 / δ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_one_div_cancel (by positivity), Complex.ofReal_one]
    have u0 : ((1, 0) : Plane) = fwd 0 := rfl
    have u1 : ((0, 1) : Plane) = fwd 1 := rfl
    unfold blkB
    rw [← mul_assoc, e1, one_mul, u0, u1, ← hx0, ← hx1, hμ]
    push_cast
    ring
  have hpt : ∀ n, δ ^ 2 * ((wgt δ n ^ s) ^ 2 * (star (f n) * blkB δ a f n).re) =
      Real.cos (x 0) * R 0 n + Real.cos (x 1) * R 1 n + μ * (wgt δ n ^ s * ‖f n‖) ^ 2 := by
    intro n
    have e : (star (f n) * (((δ ^ 2 : ℝ) : ℂ) * blkB δ a f n)).re =
        δ ^ 2 * (star (f n) * blkB δ a f n).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    have hn : (star (f n) * f n).re = ‖f n‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hblk, mul_add, mul_add, Complex.add_re, Complex.add_re, mul_left_comm (star (f n)),
      mul_left_comm (star (f n)), mul_left_comm (star (f n)), Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hn] at e
    simp only [hR]
    linear_combination (-(wgt δ n ^ s) ^ 2) * e
  have hQ : ∑' n, δ ^ 2 * ((wgt δ n ^ s) ^ 2 * (star (f n) * blkB δ a f n).re) =
      Real.cos (x 0) * (∑' n, R 0 n) + Real.cos (x 1) * (∑' n, R 1 n) + μ * S := by
    have sS : Summable fun n => (wgt δ n ^ s * ‖f n‖) ^ 2 :=
      energy_summable (hf.subset fun n hn h0 => hn (by simp [h0]))
    rw [tsum_congr hpt, (((sR 0).mul_left _).add ((sR 1).mul_left _)).tsum_add (sS.mul_left _),
      ((sR 0).mul_left _).tsum_add ((sR 1).mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_mul_left, hS]
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ,
      Q = Real.cos (x 0) * (∑' n, R 0 n) + Real.cos (x 1) * (∑' n, R 1 n) + μ * S := ⟨_, rfl⟩
  -- the test
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = Real.sqrt (h1Sq δ s α f) := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hH ▸ Real.sqrt_nonneg _
  have hHsq : H ^ 2 = h1Sq δ s α f := by rw [hH]; exact Real.sq_sqrt (energy_h1_nonneg _ _ _ _)
  have hQt : Q ≤ t * H := by
    have h2 := hd.2 _ (show (fun n => (((wgt δ n ^ s) ^ 2 : ℝ) : ℂ) * f n).support.Finite
      from hf.subset fun n hn h => hn (by simp [h]))
    rw [energy_h1_test, ← hH] at h2
    have h3 := (Complex.re_le_norm _).trans h2
    rw [energy_test_re δ s _ f hf, ← tsum_mul_left, hQ, ← hQdef] at h3
    exact h3
  -- the margin
  have hb0 := hbond 0
  have hb1' := hbond 1
  have hQlow : Real.cos (x 0) * D 0 + Real.cos (x 1) * D 1 +
      (μ - δ ^ 2 * (1 + 17 * δ)) * S ≤ Q := by
    have h1 : ∀ j : Fin 2, Real.cos (x j) * D j - ∑' n,
        (κ δ n (n + fwd j) + κ δ n (n - fwd j)) *
          (wgt δ n ^ s * ‖f n‖) ^ 2 ≤ Real.cos (x j) * ∑' n, R j n := fun j => by
      have h2 := mul_le_mul_of_nonneg_left (hbond j) (hc0 j)
      have h3 := mul_le_of_le_one_left (hEn j) (hc1 j)
      rw [mul_sub] at h2
      linarith
    have h4 := h1 0
    have h5 := h1 1
    rw [hQdef]
    linarith
  have hHexp : H ^ 2 = (1 + α ^ 2) * (δ ^ 2 * S) + (D 0 + D 1) := by
    rw [hHsq, hh, hl, hgS, Fin.sum_univ_two, hD]
  have hDS : 0 ≤ δ ^ 2 * S := mul_nonneg (sq_nonneg _) hS0
  have hmain : H ^ 2 ≤ 23 * u * Q ∧ 0 ≤ Q := by
    by_cases hα4 : α ≤ 4
    · have hxb : ∀ j, |x j| ≤ 4 * δ := fun j => by
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        have h1 : x j ^ 2 ≤ δ ^ 2 * α ^ 2 := by
          obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          · rw [← hxα]; exact le_add_of_nonneg_right (sq_nonneg _)
          · rw [← hxα]; exact le_add_of_nonneg_left (sq_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα0 hα4 2) (sq_nonneg δ)
        linear_combination h1 + h2
      have hc2 : ∀ j, 1 / 2 ≤ Real.cos (x j) := fun j => by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := x j)
        have h2 : x j ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) ((hxb j).trans (by linarith))
        linarith
      have hμlow : δ ^ 2 * α ^ 2 - (δ ^ 2 * α ^ 2) ^ 2 ≤ μ := by
        have h1 : ∀ j, x j ^ 2 / 2 - x j ^ 4 * (5 / 96) ≤ 1 - Real.cos (x j) := fun j => by
          have h2 := Real.cos_bound (x := x j) ((hxb j).trans (by linarith))
          have h3 := (abs_le.1 h2).2
          rw [(show Even 4 by decide).pow_abs] at h3
          linarith
        have h4 := h1 0
        have h5 := h1 1
        have h6 : x 0 ^ 4 + x 1 ^ 4 ≤ (δ ^ 2 * α ^ 2) ^ 2 := by
          rw [← hxα]
          nlinarith [mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))]
        have h7 : 0 ≤ x 0 ^ 4 + x 1 ^ 4 :=
          add_nonneg (Even.pow_nonneg (by decide) _) (Even.pow_nonneg (by decide) _)
        rw [hμ]
        linarith
      have hmargin : δ ^ 2 * (α ^ 2 - 1 - 1 / u) ≤ μ - δ ^ 2 * (1 + 17 * δ) := by
        have h1 : α ^ 4 ≤ 256 := (pow_le_pow_left₀ hα0 hα4 4).trans_eq (by norm_num)
        have h2 : (δ ^ 2 * α ^ 2) ^ 2 ≤ δ ^ 2 * δ := by
          have h3 : 256 * δ ≤ 1 := by linarith
          have h4 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hδ.le 4)
          have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ δ ^ 3 by positivity)
          linear_combination h4 + h5
        have h6 := mul_le_mul_of_nonneg_left huδ (sq_nonneg δ)
        linear_combination hμlow + h2 + h6
      have hα21 : 2 / u ≤ α ^ 2 - 1 := by
        have h1 := pow_le_pow_left₀ (show 0 ≤ 1 + 1 / u by positivity) ha 2
        have h2 : (1 + 1 / u) ^ 2 = 1 + 2 / u + (1 / u) ^ 2 := by ring
        have h3 := sq_nonneg (1 / u)
        linarith
      have h2u : 2 / u = 1 / u + 1 / u := by ring
      have hm1 : 1 / u ≤ α ^ 2 - 1 - 1 / u := by linarith
      have hm0 : 0 ≤ α ^ 2 - 1 - 1 / u := le_trans (by positivity) hm1
      have hQ1 : (D 0 + D 1) / 2 + (α ^ 2 - 1 - 1 / u) * (δ ^ 2 * S) ≤ Q := by
        have h1 := mul_le_mul_of_nonneg_right (hc2 0) (hD0 0)
        have h2 := mul_le_mul_of_nonneg_right (hc2 1) (hD0 1)
        have h3 := mul_le_mul_of_nonneg_right hmargin hS0
        linear_combination hQlow + h1 + h2 + h3
      have hQ0 : 0 ≤ Q :=
        le_trans (add_nonneg (div_nonneg (add_nonneg (hD0 0) (hD0 1)) two_pos.le)
          (mul_nonneg hm0 hDS)) hQ1
      refine ⟨?_, hQ0⟩
      have h1 := mul_le_mul_of_nonneg_left hQ1 (show 0 ≤ 23 * u by positivity)
      have h2 : 1 ≤ u * (α ^ 2 - 1 - 1 / u) := by
        have h3 := mul_le_mul_of_nonneg_left hm1 hu0.le
        rwa [mul_one_div_cancel hu0.ne'] at h3
      have h4 : 1 + α ^ 2 ≤ 23 := by
        have h5 := pow_le_pow_left₀ hα0 hα4 2
        linarith
      have h6 := mul_le_mul_of_nonneg_right (h4.trans (le_mul_of_one_le_right
        (show (0 : ℝ) ≤ 23 by norm_num) h2)) hDS
      have h7 := mul_le_mul_of_nonneg_right hu (add_nonneg (hD0 0) (hD0 1))
      have h8 := add_nonneg (hD0 0) (hD0 1)
      rw [hHexp]
      linear_combination h1 + h6 + (23 / 2) * h7 + (21 / 2) * h8
    · rw [not_le] at hα4
      have hμlow : 2 / 5 * (δ ^ 2 * α ^ 2) ≤ μ := by
        have hpi : Real.pi ^ 2 ≤ 10 := by
          have h1 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
          exact h1.trans (by norm_num)
        have h1 : ∀ j, x j ^ 2 / 5 ≤ 1 - Real.cos (x j) := fun j => by
          have h2 := Real.cos_le_one_sub_mul_cos_sq (x := x j)
            ((hxp j).trans (by linarith [Real.pi_pos]))
          have h3 : 1 / 5 ≤ 2 / Real.pi ^ 2 := by
            rw [div_le_div_iff₀ (by norm_num) (pow_pos Real.pi_pos 2)]
            linarith
          have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (x j))
          linarith
        have h4 := h1 0
        have h5 := h1 1
        rw [hμ, ← hxα]
        linarith
      have hα16 : 16 ≤ α ^ 2 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hα4.le 2)
      have hmargin : 27 / 100 * (δ ^ 2 * α ^ 2) ≤ μ - δ ^ 2 * (1 + 17 * δ) := by
        have h1 : 1 + 17 * δ ≤ 13 / 100 * α ^ 2 := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg δ)
        linear_combination hμlow + h2
      have hDj : ∀ j, D j ≤ 2 * (Real.cos (x j) * D j) + 4 * x j ^ 2 * S := by
        intro j
        by_cases hxj : |x j| ≤ 1
        · have h1 := Real.one_sub_sq_div_two_le_cos (x := x j)
          have h2 : x j ^ 2 ≤ 1 := by
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) hxj
          have h3 := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ Real.cos (x j) by linarith) (hD0 j)
          have h4 : 0 ≤ 4 * x j ^ 2 * S := mul_nonneg (by positivity) hS0
          linarith
        · rw [not_le] at hxj
          have h1 : 1 ≤ x j ^ 2 := by
            rw [← sq_abs]
            exact one_le_pow₀ hxj.le
          have h2 := mul_nonneg (hc0 j) (hD0 j)
          have h3 := mul_le_mul_of_nonneg_right h1 hS0
          linarith [hD4 j]
      have hQ1 : Real.cos (x 0) * D 0 + Real.cos (x 1) * D 1 +
          27 / 100 * (α ^ 2 * (δ ^ 2 * S)) ≤ Q := by
        have h1 := mul_le_mul_of_nonneg_right hmargin hS0
        linear_combination hQlow + h1
      have hcD := add_nonneg (mul_nonneg (hc0 0) (hD0 0)) (mul_nonneg (hc0 1) (hD0 1))
      have hαS := mul_nonneg (sq_nonneg α) hDS
      have hQ0 : 0 ≤ Q := by linarith
      refine ⟨?_, hQ0⟩
      have h1 := hDj 0
      have h2 := hDj 1
      have h3 : 4 * x 0 ^ 2 * S + 4 * x 1 ^ 2 * S = 4 * (α ^ 2 * (δ ^ 2 * S)) := by
        linear_combination (4 * S) * hxα
      have h4 : δ ^ 2 * S ≤ α ^ 2 * (δ ^ 2 * S) :=
        le_mul_of_one_le_left hDS (one_le_pow₀ hα1)
      have h5 : 23 * Q ≤ 23 * u * Q :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hu) hQ0
      rw [hHexp]
      linarith
  have ht0 : 0 ≤ t := hd.1
  have hHt : H ≤ 23 * u * t := by
    rcases eq_or_lt_of_le hH0 with h | h
    · rw [← h]
      exact mul_nonneg (by positivity) ht0
    refine le_of_mul_le_mul_right ?_ h
    have h1 := mul_le_mul_of_nonneg_left hQt (show 0 ≤ 23 * u by positivity)
    linear_combination hmain.1 + h1
  rw [← hH]
  exact hHt.trans (mul_le_mul_of_nonneg_right (by nlinarith) ht0)

/-! ### All upper blocks -/

/-- The function of a pair with given blocks, by Fourier inversion in the center. -/
private lemma energy_synth {N : ℕ} [NeZero N] (φ : Site N → Plane → ℂ)
    (hφ : ∀ κ, (φ κ).support.Finite) :
    ∃ f : Site N → Plane → ℂ, (∀ x, (f x).support.Finite) ∧ ∀ κ, block f κ = φ κ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hunit : ∀ (κ : Site N) (n : Plane), halfPhase κ n * star (halfPhase κ n) = 1 := by
    intro κ n
    have h : ‖halfPhase κ n‖ = 1 := by
      have e : halfPhase κ n = Complex.exp
          (((Real.pi * (((lift κ).1 * n.1 + (lift κ).2 * n.2 : ℤ) : ℝ) / N : ℝ) : ℂ) *
            Complex.I) := by
        unfold halfPhase
        congr 1
        push_cast
        ring
      rw [e, Complex.norm_exp_ofReal_mul_I]
    rw [Complex.star_def, Complex.mul_conj', h]
    simp
  have hneg : ∀ κ x : Site N, star (phase N κ x) = phase N κ (-x) := by
    intro κ x
    simp only [phase, star_mul', Complex.star_def, Prod.fst_neg, Prod.snd_neg, mul_neg,
      AddChar.map_neg_eq_conj]
  have hsub : ∀ κ μ x : Site N,
      star (phase N (κ - μ) x) = star (phase N κ x) * phase N μ x := by
    intro κ μ x
    have h : ∀ a b : ZMod N, (ZMod.stdAddChar (-(a - b)) : ℂ) =
        ZMod.stdAddChar (-a) * ZMod.stdAddChar b := fun a b => by
      rw [← AddChar.map_add_eq_mul, neg_sub, sub_eq_neg_add]
    rw [hneg, hneg]
    simp only [phase, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, mul_neg, sub_mul, h]
    ring
  refine ⟨fun x n => ∑ μ : Site N, phase N μ x * star (halfPhase μ n) * φ μ n,
    fun x => ?_, fun κ => funext fun n => ?_⟩
  · refine (Set.finite_iUnion hφ).subset fun n hn => ?_
    by_contra h
    rw [Set.mem_iUnion, not_exists] at h
    refine hn (Finset.sum_eq_zero fun μ _ => ?_)
    rw [Function.notMem_support.1 (h μ), mul_zero]
  have h1 : ∀ μ : Site N, ∑ x, star (phase N κ x) * halfPhase κ n *
      (phase N μ x * star (halfPhase μ n) * φ μ n) =
      if μ = κ then (N : ℂ) ^ 2 * φ μ n else 0 := by
    intro μ
    have h2 : ∑ x, star (phase N κ x) * halfPhase κ n *
          (phase N μ x * star (halfPhase μ n) * φ μ n) =
        halfPhase κ n * star (halfPhase μ n) * φ μ n * star (∑ x, phase N (κ - μ) x) := by
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsub]
      ring
    rw [h2, phase_sum]
    by_cases h : μ = κ
    · subst h
      rw [sub_self, ite_eq_left rfl, ite_eq_left rfl, hunit, one_mul, star_pow, star_natCast,
        mul_comm]
    · have h' : κ - μ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      rw [ite_eq_right h', ite_eq_right h, star_zero, mul_zero]
  unfold block
  have h3 : ∑ x, star (phase N κ x) * halfPhase κ n *
      (∑ μ : Site N, phase N μ x * star (halfPhase μ n) * φ μ n) = (N : ℂ) ^ 2 * φ κ n := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun μ _ => h1 μ, Finset.sum_ite_eq']
    exact ite_eq_left (Finset.mem_univ _)
  rw [h3, inv_mul_cancel_left₀ (pow_ne_zero 2 hN0)]

private lemma energy_lenR_freq {N : ℕ} [NeZero N] {δ : ℝ} (hδ : 0 < δ) (κ : Site N) :
    lenR (scaledFreq δ κ) = Real.pi / (N * δ) * lenZ (lift κ) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold lenR scaledFreq lenZ
  have e : (Real.pi * (lift κ).1 / (N * δ)) ^ 2 + (Real.pi * (lift κ).2 / (N * δ)) ^ 2 =
      (Real.pi / (N * δ)) ^ 2 * (((lift κ).1 : ℝ) ^ 2 + ((lift κ).2 : ℝ) ^ 2) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- The distance on the torus of frequencies satisfies the triangle inequality. -/
private lemma energy_lift_tri {N : ℕ} [NeZero N] (κ μ : Site N) :
    lenZ (lift κ) ≤ lenZ (lift (κ - μ)) + lenZ (lift μ) := by
  have hle : ∀ p : Plane, lenZ (lift (toSite p : Site N)) ≤ lenZ p := by
    intro p
    have h : ∀ a : ℤ, ((a : ZMod N).valMinAbs : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by
      intro a
      have h1 := ZMod.natAbs_min_of_le_div_two N (a : ZMod N).valMinAbs a
        (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
      have h2 : |((a : ZMod N).valMinAbs : ℝ)| ≤ |(a : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_natAbs]
        exact_mod_cast h1
      rw [← sq_abs, ← sq_abs (a : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    exact Real.sqrt_le_sqrt (add_le_add (h p.1) (h p.2))
  have hsite : (toSite (lift (κ - μ) + lift μ) : Site N) = κ := by
    have h : ∀ x : Site N, (toSite (lift x) : Site N) = x := fun x => by
      simp [toSite, lift, ZMod.coe_valMinAbs]
    have h2 : ∀ p q : Plane, (toSite (p + q) : Site N) = toSite p + toSite q := fun p q => by
      simp [toSite]
    rw [h2, h, h, sub_add_cancel]
  have h := hle (lift (κ - μ) + lift μ)
  rw [hsite] at h
  exact h.trans (energy_lenZ_add _ _)

private lemma energy_comm_add {N : ℕ} [NeZero N] (δ : ℝ) (c : Option (Fin 4 × Bool) → Plane → ℂ)
    (w₁ w₂ : Site N → Plane → ℂ) (x : Site N) (n : Plane) :
    pairComm δ c (fun x n => w₁ x n + w₂ x n) x n =
      pairComm δ c w₁ x n + pairComm δ c w₂ x n := by
  unfold pairComm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_add]
  congr 1
  rcases t with - | ⟨i, b⟩
  · rfl
  · cases b <;> simp only [pairStep] <;> ring

private lemma energy_block_add {N : ℕ} [NeZero N] (F G : Site N → Plane → ℂ) (κ : Site N)
    (n : Plane) : block (fun x m => F x m + G x m) κ n = block F κ n + block G κ n := by
  unfold block
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma energy_l2_add (δ : ℝ) {f g : Plane → ℂ} (hf : f.support.Finite)
    (hg : g.support.Finite) :
    l2Sq δ 1 (fun n => f n + g n) ≤ 2 * l2Sq δ 1 f + 2 * l2Sq δ 1 g := by
  have s : ∀ h : Plane → ℂ, h.support.Finite →
      Summable fun n => (wgt δ n ^ (1 : ℤ) * ‖h n‖) ^ 2 := fun h hh =>
    energy_summable (hh.subset fun n hn h0 => hn (by simp [h0]))
  have sfg : (fun n => f n + g n).support.Finite :=
    (hf.union hg).subset (Function.support_add f g)
  have key : ∑' n, (wgt δ n ^ (1 : ℤ) * ‖f n + g n‖) ^ 2 ≤
      2 * (∑' n, (wgt δ n ^ (1 : ℤ) * ‖f n‖) ^ 2) +
        2 * ∑' n, (wgt δ n ^ (1 : ℤ) * ‖g n‖) ^ 2 := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← ((s f hf).mul_left 2).tsum_add ((s g hg).mul_left 2)]
    refine Summable.tsum_le_tsum (fun n => ?_) (s _ sfg)
      (((s f hf).mul_left 2).add ((s g hg).mul_left 2))
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f n) (g n)) 2
    have h2 : ‖f n + g n‖ ^ 2 ≤ 2 * ‖f n‖ ^ 2 + 2 * ‖g n‖ ^ 2 := by
      nlinarith [sq_nonneg (‖f n‖ - ‖g n‖)]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (wgt δ n ^ (1 : ℤ)))
    linear_combination h3
  unfold l2Sq
  have := mul_le_mul_of_nonneg_left key (sq_nonneg δ)
  linear_combination this

set_option maxHeartbeats 400000 in
-- the two steps across frequency gaps are in one proof
/-- The upper blocks: size `1 / K` above `K (1 + 1/u)`, and size `ε / K` above `K (1 + 3/(2u))`
after three steps across a frequency gap, §27.4 [sub:modes-4]. -/
theorem upper_total (ℓ₀ : ℝ) : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ A C₀ : ℝ, 20 < A → ∃ C B₁ : ℝ, 0 < C ∧
    ∀ B : ℝ, B₁ ≤ B → ∃ u₀ : ℝ, ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
    ∀ X : Site N → ℝ, GoodField (C₀ * u ^ 2) X → ∀ (w : Site N → Plane → ℂ) (a : Plane → ℂ),
    Loc A B u M d (C₀ * u ^ ℓ₀ / parK u B) X w a →
    let δ := parMesh u B N
    ∑ κ ∈ upSet N δ (1 + 1 / u), h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) ≤
        (C * u ^ ℓ / parK u B) ^ 2 ∧
      ∑ κ ∈ upSet N δ (1 + 3 / (2 * u)), h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) ≤
        (C * u ^ ℓ * parEps M N / parK u B) ^ 2 := by
  obtain ⟨Cu, hCu, hup⟩ := upper_le
  obtain ⟨Cd, hCd, hdual⟩ := block_dual
  obtain ⟨Cc, hCc, hgap⟩ := block_comm_gap
  obtain ⟨_, Ch, -, hCh, hh1⟩ := block_h1
  have hm2 : (2 : ℝ) ≤ max ℓ₀ 2 := le_max_right _ _
  refine ⟨3 * max ℓ₀ 2 + 3, by linarith, fun A C₀ _ => ?_⟩
  obtain ⟨C, hC, h⟩ := energy_main ℓ₀ C₀
  obtain ⟨E₁, hE₁⟩ : ∃ x : ℝ, x = Cu ^ 2 * Cd * C ^ 2 := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ x : ℝ,
      x = 2 * Cu ^ 2 * (Cd * C ^ 2 + 2 * Cc ^ 2 * C₀ ^ 2 * (E₁ + Ch * C ^ 2)) := ⟨_, rfl⟩
  obtain ⟨E₃, hE₃⟩ : ∃ x : ℝ,
      x = 2 * Cu ^ 2 * (Cd * C ^ 2 + 8 * Cc ^ 2 * C₀ ^ 2 * (E₂ + Ch * C ^ 2)) := ⟨_, rfl⟩
  have hE₁0 : 0 ≤ E₁ := by rw [hE₁]; positivity
  have hE₂0 : 0 ≤ E₂ := by rw [hE₂]; positivity
  have hE₃0 : 0 ≤ E₃ := by rw [hE₃]; positivity
  obtain ⟨C', hC'⟩ : ∃ x : ℝ, x = 1 + Real.sqrt E₁ + Real.sqrt E₃ := ⟨_, rfl⟩
  have hC'0 : 0 < C' := by rw [hC']; positivity
  have hsqC : E₁ ≤ C' ^ 2 ∧ E₃ ≤ C' ^ 2 := by
    have key : ∀ x : ℝ, 0 ≤ x → Real.sqrt x ≤ C' → x ≤ C' ^ 2 := fun x hx hle => by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg x) hle 2
      rwa [Real.sq_sqrt hx] at h1
    exact ⟨key E₁ hE₁0 (by rw [hC']; linarith [Real.sqrt_nonneg E₃]),
      key E₃ hE₃0 (by rw [hC']; linarith [Real.sqrt_nonneg E₁])⟩
  refine ⟨C', max 1 (|ℓ₀| + 1), hC'0, fun B hB => ?_⟩
  obtain ⟨u₀, h⟩ := h B hB
  refine ⟨max u₀ Cu, fun u M d N _ hp X hX w a hL => ?_⟩
  intro δ
  have hCuu : Cu ≤ u := (le_max_right _ _).trans hp.large
  obtain ⟨⟨h16, hK12, hε0, hε1, hε2, hδ0, hδ1, hside, hcoef⟩, hC₀, hwf, -, hH, -, -, hB', -,
    c, hc, hrest⟩ :=
    h A u M d N { hp with large := (le_max_left _ _).trans hp.large } X hX w a hL
  have hB1 : 1 ≤ B := (le_max_left _ _).trans hB
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hK0 : 0 < parK u B := lt_of_lt_of_le (by positivity) hK12
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  -- the mesh is small against `1 / (Cu u)`
  have hCδ : Cu * u * δ ≤ 1 := by
    have h1 : parK u B * u ^ 2 ≤ N := by
      refine le_trans ?_ hp.fine
      rw [parK, ← Real.rpow_natCast u 2, ← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
    have h2 : δ * u ^ 2 ≤ 1 := by
      have h3 : δ * u ^ 2 = parK u B * u ^ 2 / (2 * N) := by
        change parK u B / (2 * N) * u ^ 2 = _
        ring
      rw [h3, div_le_one (by positivity)]
      linarith
    calc Cu * u * δ ≤ u * u * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCuu hu0.le) hδ0.le
      _ = δ * u ^ 2 := by ring
      _ ≤ 1 := h2
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = u ^ max ℓ₀ 2 := ⟨_, rfl⟩
  have hV2 : u ^ 2 ≤ V := by
    rw [hVdef, ← Real.rpow_natCast u 2]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; exact hm2)
  have hVℓ : u ^ ℓ₀ ≤ V := hVdef ▸ Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _)
  have hV1 : 1 ≤ V := (one_le_pow₀ hu1).trans hV2
  have huℓ : u ^ (3 * max ℓ₀ 2 + 3) = V ^ 3 * u ^ 3 := by
    rw [Real.rpow_add hu0, mul_comm 3 (max ℓ₀ 2), Real.rpow_mul hu0.le, ← hVdef]
    norm_num
  rw [← hVdef] at hB'
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = 1 / parK u B := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hkdef]; positivity
  have hdiv : ∀ x : ℝ, x / parK u B = x * k := fun x => by rw [hkdef, mul_one_div]
  have hk1 : k ≤ 1 := by
    rw [hkdef, div_le_one hK0]
    exact (one_le_pow₀ hu1).trans hK12
  have hεk : parEps M N ≤ k ^ 2 := by rw [hkdef, one_div_pow]; exact hε1
  have hkε : k ^ 2 ≤ 2 * parEps M N := by rw [hkdef, one_div_pow]; exact hε2
  -- the blocks
  obtain ⟨H2, hH2⟩ : ∃ H2 : Site N → ℝ,
      H2 = fun κ => h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) := ⟨_, rfl⟩
  have hH20 : ∀ κ, 0 ≤ H2 κ := fun κ => by rw [hH2]; exact energy_h1_nonneg _ _ _ _
  have hbf : ∀ κ, (block w κ).support.Finite := energy_block_finite hwf
  have hsum : ∀ (g : Site N → Plane → ℂ), (∀ x, (g x).support.Finite) →
      ∀ x, Summable fun n => (wgt δ n ^ (1 : ℤ) * ‖g x n‖) ^ 2 := fun g hg x =>
    energy_summable ((hg x).subset fun n hn h => hn (by simp [h]))
  have hstep1 : ∀ v : ℝ, 1 ≤ v → ∀ κ ∈ upSet N δ (1 + v / u), ∀ σ : ℝ,
      DualLe δ 1 (lenR (scaledFreq δ κ)) (blkB δ (scaledFreq δ κ) (block w κ)) σ →
      H2 κ ≤ (Cu * u) ^ 2 * σ ^ 2 := by
    intro v hv κ hκ σ hσ
    have h1 : 1 + 1 / u ≤ lenR (scaledFreq δ κ) := by
      have h2 := (Finset.mem_filter.1 hκ).2
      refine le_trans ?_ h2
      have h3 := div_le_div_of_nonneg_right hv hu0.le
      linarith
    have hcomp : ∀ z : ZMod N, δ * |Real.pi * z.valMinAbs / (N * δ)| ≤ Real.pi / 2 := by
      intro z
      have h2 := ZMod.natAbs_valMinAbs_le z
      have h3 : 2 * z.valMinAbs.natAbs ≤ N := by omega
      have h4 : 2 * |(z.valMinAbs : ℝ)| ≤ N := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast h3
      have h5 : δ * |Real.pi * z.valMinAbs / (N * δ)| =
          Real.pi * |(z.valMinAbs : ℝ)| / N := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (mul_pos hN0 hδ0)]
        field_simp
        exact mul_comm _ _
      rw [h5, div_le_div_iff₀ hN0 two_pos]
      nlinarith [Real.pi_pos]
    have h6 := hup u δ σ (scaledFreq δ κ) 1 hu1 hδ0 hCδ h1 (hcomp κ.1) (hcomp κ.2) (Or.inl rfl)
      _ (hbf κ) hσ
    have h7 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h6 2
    rw [Real.sq_sqrt (energy_h1_nonneg _ _ _ _), mul_pow] at h7
    rw [hH2]
    exact h7
  obtain ⟨τ, hτ, hτs⟩ := hdual N δ _ 1 hδ0 (opB δ w)
    (hsum _ fun x => (energy_op_finite δ hwf x).1) hB'
  have hrf : ∀ x, ((fun x n => opB δ w x n - pairComm δ c w x n) x).support.Finite := fun x =>
    (((energy_op_finite δ hwf x).1.union (energy_pairComm_finite δ c hwf x)).subset
      (Function.support_sub _ _))
  obtain ⟨τr, hτr, hτrs⟩ := hdual N δ _ 1 hδ0 _ (hsum _ hrf) hrest
  have hfirst : ∑ κ ∈ upSet N δ (1 + 1 / u), H2 κ ≤ E₁ * (V * u * k) ^ 2 := by
    have h1 : ∑ κ ∈ upSet N δ (1 + 1 / u), H2 κ ≤
        ∑ κ ∈ upSet N δ (1 + 1 / u), (Cu * u) ^ 2 * τ κ ^ 2 :=
      Finset.sum_le_sum fun κ hκ => hstep1 1 le_rfl κ hκ (τ κ)
        (by rw [← (block_op hδ0.ne' w κ).1]; exact hτ κ)
    have h2 : ∑ κ ∈ upSet N δ (1 + 1 / u), τ κ ^ 2 ≤ Cd * (C * V / parK u B) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => sq_nonneg _).trans hτs
    rw [← Finset.mul_sum] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (le_of_eq ?_))
    rw [hdiv, hE₁]
    ring
  have hHw : ∑ κ, H2 κ ≤ Ch * C ^ 2 := by
    rw [hH2]
    exact (hh1 N δ 1 hδ0 w (hsum w hwf)).2.trans (mul_le_mul_of_nonneg_left hH hCh.le)
  -- one step across a frequency gap
  have hstep : ∀ v v' : ℝ, 1 ≤ v → v' = v + 1 / 6 →
      ∑ κ ∈ upSet N δ (1 + v' / u), H2 κ ≤ 2 * (Cu * u) ^ 2 *
        (Cd * (C * u ^ 2 * parEps M N * k) ^ 2 +
          2 * Cc ^ 2 * ((C₀ * V * k) ^ 2 * (∑ κ ∈ upSet N δ (1 + v / u), H2 κ) +
            (C₀ * V * k ^ 3) ^ 2 * (Ch * C ^ 2))) := by
    intro v v' hv hv'
    obtain ⟨U, hU⟩ : ∃ U : Finset (Site N), U = upSet N δ (1 + v / u) := ⟨_, rfl⟩
    obtain ⟨U', hU'⟩ : ∃ U' : Finset (Site N), U' = upSet N δ (1 + v' / u) := ⟨_, rfl⟩
    obtain ⟨win, hwinf, hwinb⟩ := energy_synth (fun μ => if μ ∈ U then block w μ else 0)
      (fun μ => by
        by_cases hμ : μ ∈ U
        · rw [ite_eq_left hμ]; exact hbf μ
        · rw [ite_eq_right hμ]; simp)
    obtain ⟨wout, hwout⟩ : ∃ wout : Site N → Plane → ℂ, wout = fun x n => w x n - win x n :=
      ⟨_, rfl⟩
    have hwoutf : ∀ x, (wout x).support.Finite := fun x => by
      rw [hwout]
      exact ((hwf x).union (hwinf x)).subset (Function.support_sub _ _)
    have hsplit : w = fun x n => win x n + wout x n := by
      funext x n
      rw [hwout]
      ring
    have hwoutb : ∀ μ, block wout μ = if μ ∈ U then 0 else block w μ := by
      intro μ
      funext n
      have h1 : block w μ n = block win μ n + block wout μ n := by
        rw [← energy_block_add, ← hsplit]
      rw [hwinb] at h1
      by_cases hμ : μ ∈ U
      · rw [ite_eq_left hμ] at h1
        rw [ite_eq_left hμ]
        exact left_eq_add.1 h1
      · rw [ite_eq_right hμ, Pi.zero_apply, zero_add] at h1
        rw [ite_eq_right hμ]
        exact h1.symm
    have h1in : ∀ μ, h1Sq δ 1 (lenR (scaledFreq δ μ)) (block win μ) =
        if μ ∈ U then H2 μ else 0 := by
      intro μ
      rw [hwinb, hH2]
      by_cases hμ : μ ∈ U
      · simp only [ite_eq_left hμ]
      · simp only [ite_eq_right hμ]
        simp [h1Sq, l2Sq]
    have h1out : ∀ μ, h1Sq δ 1 (lenR (scaledFreq δ μ)) (block wout μ) ≤ H2 μ := by
      intro μ
      rw [hwoutb]
      by_cases hμ : μ ∈ U
      · rw [ite_eq_left hμ]
        refine le_trans (le_of_eq ?_) (hH20 μ)
        simp [h1Sq, l2Sq]
      · rw [ite_eq_right hμ, hH2]
    have hΓ : C₀ * u ^ ℓ₀ / parK u B ≤ C₀ * V * k := by
      rw [hdiv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVℓ hC₀) hk0.le
    have hΓ0 : 0 ≤ C₀ * u ^ ℓ₀ / parK u B :=
      div_nonneg (mul_nonneg hC₀ (Real.rpow_pos_of_pos hu0 _).le) hK0.le
    -- the part inside
    have hin : ∑ κ ∈ U', l2Sq δ 1 (block (pairComm δ c win) κ) ≤
        (Cc * (C₀ * V * k)) ^ 2 * ∑ κ ∈ U, H2 κ := by
      have h1 := hgap N δ _ 0 hδ0 hδ1 le_rfl c hc U' Finset.univ
        (fun _ _ _ _ => Real.sqrt_nonneg _) win hwinf (fun κ hκ => absurd (Finset.mem_univ κ) hκ)
      rw [add_zero, one_pow, div_one, Finset.sum_congr rfl fun μ _ => h1in μ,
        Finset.sum_ite_mem, Finset.univ_inter] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hCc.le hΓ0)
        (mul_le_mul_of_nonneg_left hΓ hCc.le) 2) (Finset.sum_nonneg fun κ _ => hH20 κ))
    -- the part outside
    have hout : ∑ κ ∈ U', l2Sq δ 1 (block (pairComm δ c wout) κ) ≤
        (Cc * (C₀ * V * k ^ 3)) ^ 2 * (Ch * C ^ 2) := by
      obtain ⟨g, hg⟩ : ∃ g : ℝ, g = parK u B / (12 * Real.pi * u) := ⟨_, rfl⟩
      have hg0 : 0 ≤ g := by rw [hg]; positivity
      have hsep : ∀ κ ∈ U', ∀ μ ∈ Uᶜ, g ≤ lenZ (lift (κ - μ)) := by
        intro κ hκ μ hμ
        rw [hU'] at hκ
        have h1 : 1 + v' / u ≤ lenR (scaledFreq δ κ) := (Finset.mem_filter.1 hκ).2
        have h2 : lenR (scaledFreq δ μ) < 1 + v / u := by
          refine not_le.1 fun hle => (Finset.mem_compl.1 hμ) ?_
          rw [hU]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩
        have h3 : Real.pi / (N * δ) = 2 * Real.pi / parK u B := by
          have h4 : (N : ℝ) * δ = parK u B / 2 := hside
          rw [h4]
          field_simp
        rw [energy_lenR_freq hδ0, h3] at h1 h2
        have h5 := energy_lift_tri κ μ
        have h6 : v' / u = v / u + 1 / (6 * u) := by rw [hv']; field_simp
        have h7 : 1 / (6 * u) ≤ 2 * Real.pi / parK u B * lenZ (lift (κ - μ)) := by
          have h8 := mul_le_mul_of_nonneg_left h5
            (show 0 ≤ 2 * Real.pi / parK u B by positivity)
          rw [mul_add] at h8
          linarith
        have h9 : g = 1 / (6 * u) / (2 * Real.pi / parK u B) := by
          rw [hg]
          field_simp
          ring
        rw [h9, div_le_iff₀ (by positivity), mul_comm (lenZ _)]
        exact h7
      have h1 := hgap N δ _ g hδ0 hδ1 hg0 c hc U' Uᶜ hsep wout hwoutf (fun κ hκ => by
        rw [Finset.mem_compl, not_not] at hκ
        rw [hwoutb, ite_eq_left hκ])
      have hbig : parK u B ^ 2 ≤ (1 + g) ^ 18 := by
        have h2 : parK u B / u ^ 3 ≤ g := by
          rw [hg]
          refine div_le_div_of_nonneg_left hK0.le (by positivity) ?_
          have h3 : 12 * Real.pi ≤ u ^ 2 := by
            have h4 := mul_le_mul h16 h16 (by norm_num) hu0.le
            linear_combination 12 * Real.pi_le_four + h4 + (208 : ℝ) * zero_le_one' ℝ
          calc 12 * Real.pi * u ≤ u ^ 2 * u := mul_le_mul_of_nonneg_right h3 hu0.le
            _ = u ^ 3 := by ring
        have h5 : u ^ 54 ≤ parK u B ^ 16 := by
          refine le_trans (pow_le_pow_right₀ hu1 (show 54 ≤ 12 * 16 by norm_num)) ?_
          rw [pow_mul]
          exact pow_le_pow_left₀ (by positivity) hK12 16
        have h6 : parK u B ^ 2 ≤ (parK u B / u ^ 3) ^ 18 := by
          rw [div_pow, ← pow_mul, le_div_iff₀ (by positivity)]
          calc parK u B ^ 2 * u ^ (3 * 18) ≤ parK u B ^ 2 * parK u B ^ 16 :=
                mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
            _ = parK u B ^ 18 := by ring
        exact h6.trans (pow_le_pow_left₀ (div_nonneg hK0.le (by positivity))
          (h2.trans (le_add_of_nonneg_left zero_le_one)) 18)
      have h7 : Cc * (C₀ * u ^ ℓ₀ / parK u B) / (1 + g) ^ 18 ≤ Cc * (C₀ * V * k ^ 3) := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hCc.le
        have h8 : C₀ * V * k ^ 3 = (C₀ * V * k) / parK u B ^ 2 := by
          rw [hkdef]
          field_simp
        rw [h8]
        exact div_le_div₀ (mul_nonneg (mul_nonneg hC₀ (by linarith)) hk0.le) hΓ (by positivity)
          hbig
      have h9 : ∑ κ, h1Sq δ 1 (lenR (scaledFreq δ κ)) (block wout κ) ≤ Ch * C ^ 2 :=
        (Finset.sum_le_sum fun μ _ => h1out μ).trans hHw
      refine h1.trans (mul_le_mul (pow_le_pow_left₀ ?_ h7 2) h9
        (Finset.sum_nonneg fun κ _ => energy_h1_nonneg _ _ _ _) (sq_nonneg _))
      exact div_nonneg (mul_nonneg hCc.le hΓ0) (by positivity)
    -- the blocks at the higher threshold
    have hcomm : ∀ κ, l2Sq δ 1 (block (pairComm δ c w) κ) ≤
        2 * l2Sq δ 1 (block (pairComm δ c win) κ) +
          2 * l2Sq δ 1 (block (pairComm δ c wout) κ) := by
      intro κ
      have e : block (pairComm δ c w) κ = fun n =>
          block (pairComm δ c win) κ n + block (pairComm δ c wout) κ n := by
        funext n
        have e1 : pairComm δ c w = fun x n => pairComm δ c win x n + pairComm δ c wout x n := by
          funext x n
          rw [← energy_comm_add, ← hsplit]
        rw [e1]
        exact energy_block_add _ _ _ _
      rw [e]
      exact energy_l2_add δ (energy_block_finite (energy_pairComm_finite δ c hwinf) κ)
        (energy_block_finite (energy_pairComm_finite δ c hwoutf) κ)
    have hκ : ∀ κ ∈ U', H2 κ ≤ (Cu * u) ^ 2 *
        (2 * τr κ ^ 2 + 2 * l2Sq δ 1 (block (pairComm δ c w) κ)) := by
      intro κ hκ
      have hcf := energy_block_finite (energy_pairComm_finite δ c hwf) κ
      have hd1 := energy_dual_add (hτr κ)
        (energy_dual_finite δ (lenR (scaledFreq δ κ)) 1 _ hcf)
      have e : (fun n => block (fun x n => opB δ w x n - pairComm δ c w x n) κ n +
          block (pairComm δ c w) κ n) = blkB δ (scaledFreq δ κ) (block w κ) := by
        funext n
        have e1 := energy_block_add (fun x n => opB δ w x n - pairComm δ c w x n)
          (pairComm δ c w) κ n
        have e2 : (fun x m => opB δ w x m - pairComm δ c w x m + pairComm δ c w x m) =
            opB δ w := by
          funext x m
          ring
        rw [e2, (block_op hδ0.ne' w κ).1] at e1
        exact e1.symm
      rw [e] at hd1
      rw [hU'] at hκ
      have h1 := hstep1 v' (by rw [hv']; linarith) κ hκ _ hd1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have h2 := Real.sq_sqrt (energy_l2_nonneg δ 1 (block (pairComm δ c w) κ))
      nlinarith [sq_nonneg (τr κ - Real.sqrt (l2Sq δ 1 (block (pairComm δ c w) κ)))]
    have hτr' : ∑ κ ∈ U', τr κ ^ 2 ≤ Cd * (C * u ^ 2 * parEps M N * k) ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => sq_nonneg _).trans (hτrs.trans_eq ?_)
      rw [hdiv]
    have hcsum : ∑ κ ∈ U', l2Sq δ 1 (block (pairComm δ c w) κ) ≤
        2 * ((Cc * (C₀ * V * k)) ^ 2 * ∑ κ ∈ U, H2 κ) +
          2 * ((Cc * (C₀ * V * k ^ 3)) ^ 2 * (Ch * C ^ 2)) := by
      refine (Finset.sum_le_sum fun κ _ => hcomm κ).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith
    have hsum2 := Finset.sum_le_sum hκ
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum2
    rw [← hU', ← hU]
    refine hsum2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hτr' two_pos.le) (mul_le_mul_of_nonneg_left hcsum two_pos.le))
      (sq_nonneg (Cu * u))
    refine h3.trans (le_of_eq ?_)
    ring
  have hfin1 : ∑ κ ∈ upSet N δ (1 + 1 / u), H2 κ ≤
      (C' * u ^ (3 * max ℓ₀ 2 + 3) / parK u B) ^ 2 := by
    refine hfirst.trans ?_
    rw [hdiv, huℓ]
    have h1 : V * u * k ≤ V ^ 3 * u ^ 3 * k :=
      mul_le_mul_of_nonneg_right (mul_le_mul (le_self_pow₀ hV1 (by norm_num : 3 ≠ 0))
        (le_self_pow₀ hu1 (by norm_num : 3 ≠ 0)) hu0.le (by positivity)) hk0.le
    have h2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by linarith) hu0.le) hk0.le) h1 2
    refine (mul_le_mul hsqC.1 h2 (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
    ring
  have hfin2 : ∑ κ ∈ upSet N δ (1 + 3 / (2 * u)), H2 κ ≤
      (C' * u ^ (3 * max ℓ₀ 2 + 3) * parEps M N / parK u B) ^ 2 := by
    have hsub : ∑ κ ∈ upSet N δ (1 + 3 / (2 * u)), H2 κ ≤
        ∑ κ ∈ upSet N δ (1 + 4 / 3 / u), H2 κ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun κ hκ => ?_) fun κ _ _ => hH20 κ
      have h1 := (Finset.mem_filter.1 hκ).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans ?_ h1⟩
      have h2 : 3 / (2 * u) = (3 / 2) / u := by field_simp
      have h3 := div_le_div_of_nonneg_right (show (4 : ℝ) / 3 ≤ 3 / 2 by norm_num) hu0.le
      linarith
    have s1 := hstep 1 (7 / 6) le_rfl (by norm_num)
    have s2 := hstep (7 / 6) (4 / 3) (by norm_num) (by norm_num)
    -- the sizes of the two steps
    have hu2V4 : u ^ 2 ≤ V ^ 4 := hV2.trans (le_self_pow₀ hV1 (by norm_num : 4 ≠ 0))
    have hk2 : k ^ 2 ≤ 1 := pow_le_one₀ hk0.le hk1
    have hε2k : parEps M N ^ 2 ≤ k ^ 2 := by
      refine pow_le_pow_left₀ hε0.le (hεk.trans ?_) 2
      calc k ^ 2 = k * k := sq k
        _ ≤ k := mul_le_of_le_one_left hk0.le hk1
    have hA : u ^ 6 * parEps M N ^ 2 * k ^ 2 ≤ V ^ 4 * u ^ 4 * k ^ 4 := by
      have h1 := mul_le_mul hu2V4 hε2k (sq_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ u ^ 4 * k ^ 2 by positivity)
      linear_combination h2
    have hBk : V ^ 2 * u ^ 2 * k ^ 6 ≤ V ^ 4 * u ^ 4 * k ^ 4 := by
      have h1 : V ^ 2 * u ^ 2 ≤ V ^ 4 * u ^ 4 :=
        mul_le_mul (pow_le_pow_right₀ hV1 (by norm_num)) (pow_le_pow_right₀ hu1 (by norm_num))
          (by positivity) (by positivity)
      have h2 : k ^ 6 ≤ k ^ 4 := pow_le_pow_of_le_one hk0.le hk1 (by norm_num)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have t1 : ∑ κ ∈ upSet N δ (1 + 7 / 6 / u), H2 κ ≤ E₂ * (V ^ 4 * u ^ 4 * k ^ 4) := by
      have h1 := mul_le_mul_of_nonneg_left hfirst (sq_nonneg (C₀ * V * k))
      have h2 : ∑ κ ∈ upSet N δ (1 + 7 / 6 / u), H2 κ ≤
          2 * (Cu * u) ^ 2 * (Cd * (C * u ^ 2 * parEps M N * k) ^ 2 +
            2 * Cc ^ 2 * ((C₀ * V * k) ^ 2 * (E₁ * (V * u * k) ^ 2) +
              (C₀ * V * k ^ 3) ^ 2 * (Ch * C ^ 2))) := by
        refine s1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by positivity))
      refine h2.trans ?_
      have h3 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2 * Cu ^ 2 * (Cd * C ^ 2) by positivity)
      have h4 := mul_le_mul_of_nonneg_left hBk
        (show 0 ≤ 2 * Cu ^ 2 * (2 * Cc ^ 2 * C₀ ^ 2 * (Ch * C ^ 2)) by positivity)
      rw [hE₂]
      linear_combination h3 + h4
    have hk4 : k ^ 4 ≤ 4 * parEps M N ^ 2 := by
      have h1 := pow_le_pow_left₀ (sq_nonneg k) hkε 2
      linear_combination h1
    have hk6 : k ^ 6 ≤ 4 * parEps M N ^ 2 * k ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hk4 (sq_nonneg k)
      linear_combination h1
    have t2 : ∑ κ ∈ upSet N δ (1 + 4 / 3 / u), H2 κ ≤
        E₃ * (V ^ 3 * u ^ 3 * parEps M N * k) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left t1 (sq_nonneg (C₀ * V * k))
      have h2 : ∑ κ ∈ upSet N δ (1 + 4 / 3 / u), H2 κ ≤
          2 * (Cu * u) ^ 2 * (Cd * (C * u ^ 2 * parEps M N * k) ^ 2 +
            2 * Cc ^ 2 * ((C₀ * V * k) ^ 2 * (E₂ * (V ^ 4 * u ^ 4 * k ^ 4)) +
              (C₀ * V * k ^ 3) ^ 2 * (Ch * C ^ 2))) := by
        refine s2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by positivity))
      refine h2.trans ?_
      have hu6 : u ^ 6 ≤ V ^ 6 * u ^ 6 :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hV1)
      have hVu : V ^ 2 * u ^ 2 ≤ V ^ 6 * u ^ 6 :=
        mul_le_mul (pow_le_pow_right₀ hV1 (by norm_num)) (pow_le_pow_right₀ hu1 (by norm_num))
          (by positivity) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right hu6
        (show 0 ≤ 2 * Cu ^ 2 * (Cd * C ^ 2) * (parEps M N ^ 2 * k ^ 2) by positivity)
      have h4 := mul_le_mul_of_nonneg_left hk6
        (show 0 ≤ 4 * Cu ^ 2 * Cc ^ 2 * C₀ ^ 2 * E₂ * (V ^ 6 * u ^ 6) by positivity)
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul hVu hk6 (by positivity) (by positivity))
        (show 0 ≤ 4 * Cu ^ 2 * Cc ^ 2 * C₀ ^ 2 * (Ch * C ^ 2) by positivity)
      rw [hE₃]
      linear_combination h3 + h4 + h5
    refine (hsub.trans t2).trans ?_
    rw [hdiv, huℓ]
    exact (mul_le_mul_of_nonneg_right hsqC.2 (sq_nonneg _)).trans_eq (by ring)
  rw [hH2] at hfin1 hfin2
  exact ⟨hfin1, hfin2⟩

end AndersonEdge.Chart
