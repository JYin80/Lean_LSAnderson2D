module

public import Anderson2D.Grid.GaussConc
public import AndersonEdge.Packet.Space

/-!
# The form guard before the real shifts

The bounds (49.1) [eq:P65] of the potential form at every small scale, for the product Gaussian law
and for every law dominated by an exponential multiple of it, §49.1 [sub:readings-1].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Readings

open Packet

variable {N : ℕ} [NeZero N]

/-- The first bound of (49.1) [eq:P65] at every scale `h ≤ s ≤ 1`, with relative constant
`C m₀ s`. -/
def SmallForm (C m₀ h : ℝ) (S : Set (Site N)) (V : Site N → ℝ) : Prop :=
  ∀ s : ℝ, h ≤ s → s ≤ 1 → ∀ (a : Site N) (f : Site N → ℝ),
    SuppIn {x | x ∈ S ∧ h * torusDist x a ≤ s} f →
    |latPair h f fun x => V x * f x| ≤ C * m₀ * s * (latGrad f + latMass h f / s ^ 2)

/-- (49.1) [eq:P65] on the region `S` with the constants `C m₀ s`, `C m₀²`; `m₀ = 1` in §49. -/
structure GuardOK (C m₀ h : ℝ) (S : Set (Site N)) (V : Site N → ℝ) : Prop where
  /-- The relative bound at small scales. -/
  small : SmallForm C m₀ h S V
  /-- The lower bound `A ⪰ ½ L_h - C m₀²`. -/
  lower : ∀ f, SuppIn S f →
    latGrad f / 2 - C * m₀ ^ 2 * latMass h f ≤ latGrad f + latPair h f fun x => V x * f x
  /-- The norm of the potential from `H¹` to `H⁻¹`. -/
  upper : ∀ f g, SuppIn S f → SuppIn S g → |latPair h f fun x => V x * g x| ≤
    C * m₀ ^ 2 * (Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g))

/-- The scaled potential `-(d/h² + X/(h √r))` of `h⁻² (E - H)`. -/
def guardV (h r d : ℝ) (X : Site N → ℝ) (x : Site N) : ℝ :=
  -(d / h ^ 2 + X x / (h * Real.sqrt r))

/-! ### The distance and the number of sites in a square -/

private lemma guard_cyc (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private lemma guard_dist (x y : Site N) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  rw [torusDist, guard_cyc, guard_cyc]

private lemma guard_dist_self (x : Site N) : torusDist x x = 0 := by simp [guard_dist]

private lemma guard_dist_sub (x a : Site N) : torusDist x a = torusDist (x - a) 0 := by
  simp only [guard_dist, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, sub_zero]

private lemma guard_tri (x y z : Site N) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have key : ∀ a b c : ZMod N, (a - c).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := fun a b c => by
    have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h
    exact h.trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  simp only [guard_dist]
  omega

omit [NeZero N] in
private lemma guard_comm (x y : Site N) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

private lemma guard_unit : (1 : ZMod N).valMinAbs.natAbs ≤ 1 := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  exact (min_le_left _ _).trans ((ZMod.val_one_eq_one_mod N).trans_le (Nat.mod_le _ _))

private lemma guard_step {e : Site N} (he : e = (1, 0) ∨ e = (0, 1)) (x : Site N) :
    torusDist (x + e) x ≤ 1 ∧ torusDist x (x + e) ≤ 1 := by
  have h1 := guard_unit (N := N)
  have h2 : (-1 : ZMod N).valMinAbs.natAbs ≤ 1 := by rwa [ZMod.natAbs_valMinAbs_neg]
  rcases he with rfl | rfl <;> constructor <;> simpa [guard_dist] using by assumption

private lemma guard_count_le (a : Site N) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Finset.univ.filter fun x : Site N => (torusDist x a : ℝ) ≤ ρ).card : ℝ) ≤
      (2 * ρ + 1) ^ 2 := by
  set n := ⌊ρ⌋₊
  set I : Finset ℤ := Finset.Icc (-(n : ℤ)) n
  have hI : I.card = 2 * n + 1 := by rw [Int.card_Icc]; omega
  have h : (Finset.univ.filter fun x : Site N => (torusDist x a : ℝ) ≤ ρ).card ≤ (I ×ˢ I).card := by
    refine Finset.card_le_card_of_injOn
      (fun x => ((x.1 - a.1).valMinAbs, (x.2 - a.2).valMinAbs)) (fun x hx => ?_) ?_
    · have hx' := Nat.le_floor (Finset.mem_filter.1 hx).2
      rw [guard_dist] at hx'
      change _ ≤ n at hx'
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, I, Finset.mem_Icc]
      omega
    · intro x _ y _ hxy
      rw [Prod.mk.injEq] at hxy
      exact Prod.ext (sub_left_injective (ZMod.injective_valMinAbs hxy.1))
        (sub_left_injective (ZMod.injective_valMinAbs hxy.2))
  rw [Finset.card_product, hI] at h
  have hn : (n : ℝ) ≤ ρ := Nat.floor_le hρ
  calc _ ≤ (((2 * n + 1) * (2 * n + 1) : ℕ) : ℝ) := by exact_mod_cast h
    _ = (2 * (n : ℝ) + 1) ^ 2 := by push_cast; ring
    _ ≤ _ := by gcongr

private lemma guard_count_ge (a : Site N) {ρ : ℝ} (hρ : 0 ≤ ρ) (hN : ρ + 1 ≤ N) :
    ρ ^ 2 ≤ ((Finset.univ.filter fun x : Site N => (torusDist a x : ℝ) ≤ ρ).card : ℝ) := by
  set n := ⌊ρ⌋₊
  have hn : (n : ℝ) ≤ ρ := Nat.floor_le hρ
  have hn1 : ρ < n + 1 := Nat.lt_floor_add_one ρ
  have hnN : n + 1 ≤ N := by exact_mod_cast (by linarith : (n : ℝ) + 1 ≤ N)
  have hval : ∀ i : ℕ, i ∈ Finset.range (n + 1) → ((i : ZMod N)).val = i := fun i hi =>
    ZMod.val_natCast_of_lt ((Finset.mem_range.1 hi).trans_le hnN)
  have habs : ∀ i : ℕ, i ∈ Finset.range (n + 1) → ((i : ZMod N)).valMinAbs.natAbs ≤ n :=
    fun i hi => by
      rw [ZMod.valMinAbs_natAbs_eq_min, hval i hi]
      exact (min_le_left _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have h : (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).card ≤
      (Finset.univ.filter fun x : Site N => (torusDist a x : ℝ) ≤ ρ).card := by
    refine Finset.card_le_card_of_injOn
      (fun i => (a.1 - (i.1 : ZMod N), a.2 - (i.2 : ZMod N))) (fun i hi => ?_) ?_
    · rw [Finset.mem_coe, Finset.mem_product] at hi
      have h1 : torusDist a (a.1 - (i.1 : ZMod N), a.2 - (i.2 : ZMod N)) ≤ n := by
        simp only [guard_dist, sub_sub_cancel]
        exact max_le (habs _ hi.1) (habs _ hi.2)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact (Nat.cast_le.2 h1).trans hn
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_product] at hi hj
      rw [Prod.mk.injEq] at hij
      have h1 := congrArg ZMod.val (sub_right_injective hij.1)
      have h2 := congrArg ZMod.val (sub_right_injective hij.2)
      rw [hval _ hi.1, hval _ hj.1] at h1
      rw [hval _ hi.2, hval _ hj.2] at h2
      exact Prod.ext h1 h2
  rw [Finset.card_product, Finset.card_range] at h
  calc ρ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by gcongr
    _ = (((n + 1) * (n + 1) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast h

/-! ### The partition with squared sum one -/

private lemma guard_partition {t : ℝ} (ht : 1 ≤ t) (hN : 4 * t ≤ N) :
    ∃ χ : Site N → Site N → ℝ, (∀ x, ∑ a, χ a x ^ 2 = 1) ∧
      (∀ a x, t < torusDist x a → χ a x = 0) ∧
      ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
        ∑ a, (χ a (x + e) - χ a x) ^ 2 ≤ 400 / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  set ψ : Site N → Site N → ℝ := fun a x => max 0 (1 - torusDist x a / t) with hψ
  set Z : ℝ := ∑ b : Site N, max 0 (1 - torusDist b 0 / t) ^ 2 with hZ
  have hsum : ∀ x, ∑ a, ψ a x ^ 2 = Z := fun x => by
    rw [hZ, ← Equiv.sum_comp (Equiv.subLeft x)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hψ, Equiv.subLeft_apply]
    simp only
    rw [guard_dist_sub x (x - a), sub_sub_cancel]
  have hZt : t ^ 2 / 16 ≤ Z := by
    have h1 := guard_count_ge (0 : Site N) (ρ := t / 2) (by linarith) (by linarith)
    rw [← hsum 0]
    calc t ^ 2 / 16 = (t / 2) ^ 2 * (1 / 4) := by ring
      _ ≤ ((Finset.univ.filter fun x : Site N => (torusDist 0 x : ℝ) ≤ t / 2).card : ℝ) *
          (1 / 4) := by gcongr
      _ = ∑ x ∈ Finset.univ.filter fun x : Site N => (torusDist 0 x : ℝ) ≤ t / 2, (1 / 4 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Finset.univ.filter fun x : Site N => (torusDist 0 x : ℝ) ≤ t / 2, ψ x 0 ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h2 : (torusDist 0 x : ℝ) / t ≤ 1 / 2 := by
            rw [div_le_iff₀ ht0]; linarith [(Finset.mem_filter.1 hx).2]
          have h3 : 1 / 2 ≤ ψ x 0 := le_max_of_le_right (by linarith)
          nlinarith
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) hZt
  have hdiv : ∀ a x, (ψ a x / Real.sqrt Z) ^ 2 = ψ a x ^ 2 / Z := fun a x => by
    rw [div_pow, Real.sq_sqrt hZ0.le]
  refine ⟨fun a x => ψ a x / Real.sqrt Z, fun x => ?_, fun a x hx => ?_, fun e he x => ?_⟩
  · simp only [hdiv]
    rw [← Finset.sum_div, hsum, div_self hZ0.ne']
  · have : ψ a x = 0 := max_eq_left (by
      have : 1 < (torusDist x a : ℝ) / t := by rwa [lt_div_iff₀ ht0, one_mul]
      linarith)
    simp only [this, zero_div]
  · have hstep := guard_step he x
    have hd : ∀ a, |(torusDist (x + e) a : ℝ) - torusDist x a| ≤ 1 := fun a => by
      have h1 := guard_tri (x + e) x a
      have h2 := guard_tri x (x + e) a
      have h1' : (torusDist (x + e) a : ℝ) ≤ 1 + torusDist x a := by
        exact_mod_cast h1.trans (Nat.add_le_add_right hstep.1 _)
      have h2' : (torusDist x a : ℝ) ≤ 1 + torusDist (x + e) a := by
        exact_mod_cast h2.trans (Nat.add_le_add_right hstep.2 _)
      rw [abs_le]; constructor <;> linarith
    have hlip : ∀ a, (ψ a (x + e) - ψ a x) ^ 2 ≤ 1 / t ^ 2 := fun a => by
      have h1 : |ψ a (x + e) - ψ a x| ≤ 1 / t := by
        refine (abs_max_sub_max_le_max _ _ _ _).trans
          (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
        rw [show 1 - (torusDist (x + e) a : ℝ) / t - (1 - torusDist x a / t) =
          -((torusDist (x + e) a - torusDist x a) / t) by ring, abs_neg, abs_div, abs_of_pos ht0]
        gcongr
        exact hd a
      rw [← sq_abs, ← one_div_pow]
      gcongr
    have hzero : ∀ a, ¬ (torusDist a x : ℝ) ≤ 2 * t → ψ a (x + e) - ψ a x = 0 := fun a ha => by
      rw [guard_comm] at ha
      have h1 := (abs_le.1 (hd a)).1
      have g : ∀ z : ℝ, t ≤ z → max 0 (1 - z / t) = 0 := fun z hz =>
        max_eq_left (by have : 1 ≤ z / t := by rwa [le_div_iff₀ ht0, one_mul]
                        linarith)
      simp only [hψ]
      rw [g _ (by linarith), g _ (by linarith), sub_zero]
    have hcount := guard_count_le x (ρ := 2 * t) (by linarith)
    calc ∑ a, (ψ a (x + e) / Real.sqrt Z - ψ a x / Real.sqrt Z) ^ 2
        = (∑ a, (ψ a (x + e) - ψ a x) ^ 2) / Z := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← sub_div, div_pow, Real.sq_sqrt hZ0.le]
      _ = (∑ a ∈ Finset.univ.filter fun a : Site N => (torusDist a x : ℝ) ≤ 2 * t,
            (ψ a (x + e) - ψ a x) ^ 2) / Z := by
          congr 1
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_).symm
          rw [hzero a fun h => ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)]
          ring
      _ ≤ ((2 * (2 * t) + 1) ^ 2 * (1 / t ^ 2)) / (t ^ 2 / 16) := by
          have := Finset.sum_le_card_nsmul _ _ _ fun a (_ : a ∈ Finset.univ.filter
            fun a : Site N => (torusDist a x : ℝ) ≤ 2 * t) => hlip a
          rw [nsmul_eq_mul] at this
          gcongr
          exact this.trans (by gcongr)
      _ ≤ (25 * t ^ 2 * (1 / t ^ 2)) / (t ^ 2 / 16) := by gcongr; nlinarith
      _ = 400 / t ^ 2 := by field_simp; norm_num

/-! ### From small scales to the region -/

private lemma guard_mass_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latMass h f :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma guard_grad_nonneg (f : Site N → ℝ) : 0 ≤ latGrad f :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma guard_reflect (F : Site N → ℝ) (x : Site N) : ∑ y, F (x - y) = ∑ y, F y :=
  Equiv.sum_comp (Equiv.subLeft x) F

private lemma guard_shift (F : Site N → ℝ) (v : Site N) : ∑ x, F (x + v) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight v) F

private lemma guard_grad_le (f : Site N → ℝ) : latGrad f ≤ 8 * ∑ x, f x ^ 2 := by
  calc latGrad f ≤ ∑ x, (2 * f (x + (1, 0)) ^ 2 + 2 * f (x + (0, 1)) ^ 2 + 4 * f x ^ 2) :=
        Finset.sum_le_sum fun x _ => by
          nlinarith [sq_nonneg (f (x + (1, 0)) + f x), sq_nonneg (f (x + (0, 1)) + f x)]
    _ = 8 * ∑ x, f x ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, guard_shift fun x => f x ^ 2, guard_shift fun x => f x ^ 2]
        ring

/-- The cutoff energy of the partition. -/
private lemma guard_cutoff {t : ℝ} {χ : Site N → Site N → ℝ} (h1 : ∀ x, ∑ a, χ a x ^ 2 = 1)
    (h2 : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      ∑ a, (χ a (x + e) - χ a x) ^ 2 ≤ 400 / t ^ 2) (f : Site N → ℝ) :
    ∑ a, latGrad (fun x => χ a x * f x) ≤ 2 * latGrad f + 1600 / t ^ 2 * ∑ x, f x ^ 2 := by
  have key : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      ∑ a, (χ a (x + e) * f (x + e) - χ a x * f x) ^ 2 ≤
        2 * (f (x + e) - f x) ^ 2 + 800 / t ^ 2 * f x ^ 2 := fun e he x => by
    calc _ ≤ ∑ a, (2 * (f (x + e) - f x) ^ 2 * χ a (x + e) ^ 2 +
          2 * f x ^ 2 * (χ a (x + e) - χ a x) ^ 2) := Finset.sum_le_sum fun a _ => by
            nlinarith [sq_nonneg (χ a (x + e) * (f (x + e) - f x) - f x * (χ a (x + e) - χ a x))]
      _ = 2 * (f (x + e) - f x) ^ 2 + 2 * f x ^ 2 * ∑ a, (χ a (x + e) - χ a x) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, mul_one]
      _ ≤ 2 * (f (x + e) - f x) ^ 2 + 2 * f x ^ 2 * (400 / t ^ 2) := by
            gcongr; exact h2 e he x
      _ = _ := by ring
  unfold latGrad
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_add_distrib]
  have a := key (1, 0) (Or.inl rfl) x
  have b := key (0, 1) (Or.inr rfl) x
  linarith [show 1600 / t ^ 2 * f x ^ 2 = 800 / t ^ 2 * f x ^ 2 + 800 / t ^ 2 * f x ^ 2 by ring]

private lemma guard_H1_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latH1 h f :=
  add_nonneg (guard_mass_nonneg h f) (guard_grad_nonneg f)

private lemma guard_zero {h : ℝ} (hh : 0 < h) {f : Site N → ℝ} (h0 : latH1 h f = 0) (x : Site N) :
    f x = 0 := by
  have h1 := guard_mass_nonneg h f
  have h2 := guard_grad_nonneg f
  have h3 : latMass h f = 0 := by unfold latH1 at h0; linarith
  have h4 : ∑ x, f x ^ 2 = 0 := (mul_eq_zero.1 h3).resolve_left (by positivity)
  exact pow_eq_zero_iff (two_ne_zero) |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (f x)).1 h4 x (Finset.mem_univ x))

private lemma guard_H1_smul (h c : ℝ) (f : Site N → ℝ) :
    latH1 h (fun x => c * f x) = c ^ 2 * latH1 h f := by
  have e1 : latMass h (fun x => c * f x) = c ^ 2 * latMass h f := by
    simp only [latMass, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : latGrad (fun x => c * f x) = c ^ 2 * latGrad f := by
    simp only [latGrad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [latH1, latH1, e1, e2]
  ring

/-- Polarization of a bound of a diagonal form by the square of the norm of `H¹`. -/
private lemma guard_polar {h K : ℝ} (hh : 0 < h) {S : Set (Site N)} {V : Site N → ℝ}
    (hd : ∀ f, SuppIn S f → |latPair h f fun x => V x * f x| ≤ K * latH1 h f)
    {f g : Site N → ℝ} (hf : SuppIn S f) (hg : SuppIn S g) :
    |latPair h f fun x => V x * g x| ≤ K * (Real.sqrt (latH1 h f) * Real.sqrt (latH1 h g)) := by
  have half : ∀ f g, SuppIn S f → SuppIn S g →
      |latPair h f fun x => V x * g x| ≤ K / 2 * (latH1 h f + latH1 h g) := fun f g hf hg => by
    have a := hd (fun x => f x + g x) fun x hx => by simp only [hf x hx, hg x hx, add_zero]
    have b := hd (fun x => f x - g x) fun x hx => by simp only [hf x hx, hg x hx, sub_zero]
    have e1 : (latPair h (fun x => f x + g x) fun x => V x * (f x + g x)) -
        (latPair h (fun x => f x - g x) fun x => V x * (f x - g x)) =
        4 * latPair h f fun x => V x * g x := by
      simp only [latPair, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : latH1 h (fun x => f x + g x) + latH1 h (fun x => f x - g x) =
        2 * (latH1 h f + latH1 h g) := by
      simp only [latH1, latMass, latGrad, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have a' := abs_le.1 a
    have b' := abs_le.1 b
    have e3 : K * latH1 h (fun x => f x + g x) + K * latH1 h (fun x => f x - g x) =
        2 * (K * (latH1 h f + latH1 h g)) := by rw [← mul_add, e2]; ring
    rw [abs_le]
    constructor <;> linarith [a'.1, a'.2, b'.1, b'.2]
  have hf0 := guard_H1_nonneg h f
  have hg0 := guard_H1_nonneg h g
  set A := Real.sqrt (latH1 h f) with hA
  set B := Real.sqrt (latH1 h g) with hB
  have hA2 : A ^ 2 = latH1 h f := Real.sq_sqrt hf0
  have hB2 : B ^ 2 = latH1 h g := Real.sq_sqrt hg0
  rcases (Real.sqrt_nonneg (latH1 h f)).eq_or_lt with h0 | hA0
  · have hz := guard_zero hh (f := f) (by rw [← hA2, hA, ← h0]; ring)
    have : (latPair h f fun x => V x * g x) = 0 := by
      simp only [latPair, hz, zero_mul, Finset.sum_const_zero, mul_zero]
    rw [this, hA, ← h0]
    simp
  rcases (Real.sqrt_nonneg (latH1 h g)).eq_or_lt with h0 | hB0
  · have hz := guard_zero hh (f := g) (by rw [← hB2, hB, ← h0]; ring)
    have : (latPair h f fun x => V x * g x) = 0 := by
      simp only [latPair, hz, mul_zero, Finset.sum_const_zero]
    rw [this, hB, ← h0]
    simp
  have key := half (fun x => B * f x) (fun x => A * g x)
    (fun x hx => by simp only [hf x hx, mul_zero])
    fun x hx => by simp only [hg x hx, mul_zero]
  have e : (latPair h (fun x => B * f x) fun x => V x * (A * g x)) =
      A * B * latPair h f fun x => V x * g x := by
    simp only [latPair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hAB : 0 < A * B := mul_pos hA0 hB0
  rw [e, guard_H1_smul, guard_H1_smul, ← hA2, ← hB2, abs_mul, abs_of_pos hAB] at key
  refine le_of_mul_le_mul_left (key.trans_eq ?_) hAB
  ring

/-! ### Linear functions of a Gaussian vector -/

section Gauss

variable {ι : Type*} [Fintype ι]

private lemma guard_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

private lemma guard_mgf (a : ι → ℝ) :
    Integrable (fun X => Real.exp (∑ i, a i * X i)) (stdGauss ι) ∧
      ∫ X, Real.exp (∑ i, a i * X i) ∂stdGauss ι = Real.exp ((∑ i, a i ^ 2) / 2) := by
  have e : (fun X : ι → ℝ => Real.exp (∑ i, a i * X i)) = fun X => ∏ i, Real.exp (a i * X i) :=
    funext fun X => Real.exp_sum _ _
  have h1 : ∀ i, ∫ x, Real.exp (a i * x) ∂ProbabilityTheory.gaussianReal 0 1 =
      Real.exp (a i ^ 2 / 2) := fun i => by
    have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1)) (a i)
    simpa [ProbabilityTheory.mgf] using h
  rw [e]
  constructor
  · exact Integrable.fintype_prod (f := fun i (x : ℝ) => Real.exp (a i * x)) fun i =>
      ProbabilityTheory.integrable_exp_mul_gaussianReal (a i)
  · unfold stdGauss
    rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => Real.exp (a i * x))]
    simp only [h1]
    rw [← Real.exp_sum, Finset.sum_div]

/-- The second and fourth moments of a linear function. -/
private lemma guard_moment (a : ι → ℝ) {v : ℝ} (hv : 0 < v) (ha : ∑ i, a i ^ 2 ≤ v) :
    (Integrable (fun X => (∑ i, a i * X i) ^ 2) (stdGauss ι) ∧
      ∫ X, (∑ i, a i * X i) ^ 2 ∂stdGauss ι ≤ 8 * v) ∧
    (Integrable (fun X => (∑ i, a i * X i) ^ 4) (stdGauss ι) ∧
      ∫ X, (∑ i, a i * X i) ^ 4 ∂stdGauss ι ≤ 96 * v ^ 2) := by
  set r := Real.sqrt v with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hv
  have hr2 : r ^ 2 = v := Real.sq_sqrt hv.le
  set W : (ι → ℝ) → ℝ := fun X => Real.exp (∑ i, a i / r * X i) +
    Real.exp (∑ i, -(a i / r) * X i) with hW
  have m1 := guard_mgf fun i => a i / r
  have m2 := guard_mgf fun i => -(a i / r)
  have hWi : Integrable W (stdGauss ι) := m1.1.add m2.1
  have hs : ∑ i, (a i / r) ^ 2 ≤ 1 := by
    simp only [div_pow, hr2]
    rw [← Finset.sum_div]
    exact (div_le_one hv).2 ha
  have hW4 : ∫ X, W X ∂stdGauss ι ≤ 4 := by
    have h2 : Real.exp ((∑ i, (a i / r) ^ 2) / 2) ≤ 2 := by
      have h3 := Real.one_sub_le_exp_neg (1 / 2)
      have h4 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
      have h5 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
      exact (Real.exp_le_exp.2 (by linarith)).trans h5
    rw [hW, integral_add m1.1 m2.1, m1.2, m2.2]
    simp only [neg_sq]
    linarith
  have hexp : ∀ (n : ℕ), Even n → ∀ X, (∑ i, a i * X i) ^ n ≤ n.factorial * r ^ n * W X :=
    fun n hn X => by
      set y := ∑ i, a i / r * X i with hy
      have e1 : ∑ i, a i * X i = r * y := by
        rw [hy, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by field_simp
      have e2 : W X = Real.exp y + Real.exp (-y) := by
        simp only [hW, hy, neg_mul, Finset.sum_neg_distrib]
      have h1 : |y| ^ n / n.factorial ≤ Real.exp |y| :=
        Real.pow_div_factorial_le_exp _ (abs_nonneg _) n
      have h2 : Real.exp |y| ≤ W X := by
        rw [e2]
        rcases abs_cases y with h | h <;> rw [h.1] <;>
          linarith [Real.exp_pos y, Real.exp_pos (-y)]
      have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
      rw [div_le_iff₀ hf, hn.pow_abs] at h1
      rw [e1, mul_pow]
      calc r ^ n * y ^ n ≤ r ^ n * (Real.exp |y| * n.factorial) := by gcongr
        _ ≤ r ^ n * (W X * n.factorial) := by gcongr
        _ = _ := by ring
  have hcont : ∀ n : ℕ, AEStronglyMeasurable (fun X : ι → ℝ => (∑ i, a i * X i) ^ n) (stdGauss ι) :=
    fun n => (by fun_prop : Continuous fun X : ι → ℝ => (∑ i, a i * X i) ^ n).aestronglyMeasurable
  have hall : ∀ n : ℕ, Even n → Integrable (fun X => (∑ i, a i * X i) ^ n) (stdGauss ι) ∧
      ∫ X, (∑ i, a i * X i) ^ n ∂stdGauss ι ≤ n.factorial * r ^ n * 4 := fun n hn => by
    have hi : Integrable (fun X => (∑ i, a i * X i) ^ n) (stdGauss ι) := by
      refine (hWi.const_mul (n.factorial * r ^ n)).mono' (hcont n) (ae_of_all _ fun X => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hn.pow_nonneg _)]
      exact hexp n hn X
    refine ⟨hi, (integral_mono hi (hWi.const_mul _) (hexp n hn)).trans ?_⟩
    rw [integral_const_mul]
    gcongr
  have h2 := hall 2 even_two
  have h4 := hall 4 (by decide)
  refine ⟨⟨h2.1, h2.2.trans_eq ?_⟩, h4.1, h4.2.trans_eq ?_⟩
  · rw [hr2]; norm_num [Nat.factorial]; ring
  · rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]; norm_num [Nat.factorial]; ring

/-- The tail of a supremum of linear functions with coefficient vectors of length at most `L`, from
a majorant with mean at most `E`. -/
private lemma guard_sup_tail (A : Set (ι → ℝ)) {L E p : ℝ} (hL : 0 < L) (hp : 0 ≤ p)
    (hA : ∀ a ∈ A, ∑ i, a i ^ 2 ≤ L ^ 2) {Φ : (ι → ℝ) → ℝ} (hΦ : Integrable Φ (stdGauss ι))
    (hle : ∀ X, ∀ a ∈ A, |∑ i, X i * a i| ≤ Φ X) (hE : ∫ X, Φ X ∂stdGauss ι ≤ E) :
    stdGauss ι {X : ι → ℝ | ∃ a ∈ A, E + L * Real.sqrt (2 * p) < |∑ i, X i * a i|} ≤
      ENNReal.ofReal (Real.exp (-p)) := by
  have := guard_prob (ι := ι)
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  have : Nonempty A := hne.to_subtype
  have hcs : ∀ X : ι → ℝ, ∀ a ∈ A, |∑ i, X i * a i| ≤ L * Real.sqrt (∑ i, X i ^ 2) :=
    fun X a ha => by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ X a
      have h2 : (0 : ℝ) ≤ ∑ i, X i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt h2]
      calc _ ≤ _ := h1
        _ ≤ (∑ i, X i ^ 2) * L ^ 2 := by gcongr; exact hA a ha
        _ = _ := by ring
  set F : (ι → ℝ) → ℝ := fun X => ⨆ a : A, |∑ i, X i * a.val i| with hF
  have hbdd : ∀ X : ι → ℝ, BddAbove (Set.range fun a : A => |∑ i, X i * a.val i|) := fun X =>
    ⟨L * Real.sqrt (∑ i, X i ^ 2), by
      rintro _ ⟨a, rfl⟩
      exact hcs X a.val a.property⟩
  have hge : ∀ X : ι → ℝ, ∀ a ∈ A, |∑ i, X i * a i| ≤ F X := fun X a ha => le_ciSup (hbdd X) ⟨a, ha⟩
  have hone : ∀ X Y, F X - F Y ≤ L * Real.sqrt (∑ i, (X i - Y i) ^ 2) := fun X Y => by
    rw [sub_le_iff_le_add]
    refine ciSup_le fun a => ?_
    have h1 := hcs (fun i => X i - Y i) a.val a.property
    have h2 := hge Y a.val a.property
    have h3 : ∑ i, X i * a.val i = (∑ i, (X i - Y i) * a.val i) + ∑ i, Y i * a.val i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hlip : ∀ X Y, |F X - F Y| ≤ L * Real.sqrt (∑ i, (X i - Y i) ^ 2) := fun X Y => by
    rw [abs_le]
    refine ⟨?_, hone X Y⟩
    have h := hone Y X
    rw [show (∑ i, (Y i - X i) ^ 2) = ∑ i, (X i - Y i) ^ 2 from
      Finset.sum_congr rfl fun i _ => by ring] at h
    linarith
  set m := ∫ X, F X ∂stdGauss ι with hm
  set w := Real.sqrt (2 * p) with hw
  have hw2 : w ^ 2 = 2 * p := Real.sq_sqrt (by positivity)
  obtain ⟨hFi, hei, hel⟩ := gauss_conc F L (w / L) hL.le hlip
  have hmE : m ≤ E :=
    (integral_mono hFi hΦ fun X => ciSup_le fun a => hle X a.val a.property).trans hE
  have hsub : {X : ι → ℝ | ∃ a ∈ A, E + L * w < |∑ i, X i * a i|} ⊆ {X | L * w ≤ F X - m} := by
    rintro X ⟨a, ha, h⟩
    have := hge X a ha
    change L * w ≤ F X - m
    linarith
  have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := stdGauss ι)
    (X := fun X => F X - m) (L * w) (by positivity : 0 ≤ w / L) hei
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (hch.trans ?_)
  calc _ ≤ Real.exp (-(w / L) * (L * w)) * Real.exp ((w / L) ^ 2 * L ^ 2 / 2) := by
        gcongr; exact hel
    _ = Real.exp (-p) := by
        rw [← Real.exp_add]
        congr 1
        field_simp
        rw [hw2]
        ring

end Gauss

/-! ### The Green function -/

/-- The column of `(L_q + 1)⁻¹` at the origin on a periodic square with mesh `q`. Its energy is at
most logarithmic in `1/q`. -/
private lemma guard_green : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (q : ℝ), 0 < q → q ≤ 1 →
    1 ≤ q * N → ∃ u : Site N → ℝ,
      (∀ x, latLap q u x + u x = if x = 0 then (q ^ 2)⁻¹ else 0) ∧
        latH1 q u ≤ C * (1 + Real.log (1 / q)) := by
  obtain ⟨C, hC, H⟩ := lat_sup_le
  refine ⟨C, hC, fun N _ q hq hq1 hN => ?_⟩
  let T : (Site N → ℝ) →ₗ[ℝ] (Site N → ℝ) :=
    { toFun := fun f x => latLap q f x + f x
      map_add' := fun f g => by
        funext x; simp only [latLap, Pi.add_apply]; ring
      map_smul' := fun c f => by
        funext x; simp only [latLap, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hform : ∀ f : Site N → ℝ, latPair q f (T f) = latH1 q f := fun f => by
    have h1 : latPair q f (T f) = latPair q f (latLap q f) + latMass q f := by
      simp only [latPair, latMass, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by
        change f x * (latLap q f x + f x) = _
        ring
    rw [h1, latPair_latLap hq.ne', latH1, add_comm, latGrad]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun f hf => by
    have h1 := hform f
    rw [hf] at h1
    refine funext fun x => guard_zero hq ?_ x
    rw [← h1]
    simp [latPair]
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hinj
    fun x => if x = 0 then (q ^ 2)⁻¹ else 0
  refine ⟨u, fun x => congrFun hu x, ?_⟩
  have h1 : u 0 = latH1 q u := by
    rw [← hform u, hu]
    simp only [latPair, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
  have h2 := H N q hq hq1 hN u 0
  rcases (guard_H1_nonneg q u).eq_or_lt with h0 | h0
  · rw [← h0]
    have : 0 ≤ Real.log (1 / q) := Real.log_nonneg ((one_le_div hq).2 hq1)
    positivity
  · rw [h1] at h2
    exact le_of_mul_le_mul_right (by rw [← sq]; exact h2) h0

/-! ### Summation by parts on one square -/

/-- The sites at distance at most `2/q` from `a`. -/
private lemma guard_box_card {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (a : Site N) :
    ((Finset.univ.filter fun x : Site N => (torusDist x a : ℝ) ≤ 2 / q).card : ℝ) ≤
      25 / q ^ 2 := by
  refine (guard_count_le a (by positivity)).trans ?_
  have h1 : 1 ≤ 1 / q := (one_le_div hq).2 hq1
  calc (2 * (2 / q) + 1) ^ 2 ≤ (2 * (2 / q) + 1 / q) ^ 2 := by gcongr
    _ = 25 / q ^ 2 := by field_simp; norm_num

private lemma guard_young (a b : ℝ) {e : ℝ} (he : 0 < e) :
    |a * b| ≤ e / 2 * a ^ 2 + b ^ 2 / (2 * e) := by
  have h := sq_nonneg (e * |a| - |b|)
  rw [abs_mul, ← sq_abs a, ← sq_abs b, ← sub_nonneg]
  have : e / 2 * |a| ^ 2 + |b| ^ 2 / (2 * e) - |a| * |b| = (e * |a| - |b|) ^ 2 / (2 * e) := by
    field_simp; ring
  rw [this]
  positivity

/-- One direction of the gradient term. -/
private lemma guard_dir {q w K : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hw : 0 < w) (a : Site N)
    {e : Site N} (he : e = (1, 0) ∨ e = (0, 1)) {f : Site N → ℝ}
    (hf : SuppIn {x | q * torusDist x a ≤ 1} f) (h4 : ∑ x, f x ^ 4 ≤ K / q ^ 2) (g : Site N → ℝ) :
    ∑ x, |(f (x + e) ^ 2 - f x ^ 2) * (g (x + e) - g x)| ≤
      w / (2 * q) * (∑ x, (f (x + e) - f x) ^ 2) + 4 * K * (w / q) +
        q / (4 * w ^ 3) * ∑ x ∈ Finset.univ.filter fun x : Site N => (torusDist x a : ℝ) ≤ 2 / q,
          (g (x + e) - g x) ^ 4 := by
  set B := Finset.univ.filter fun x : Site N => (torusDist x a : ℝ) ≤ 2 / q
  have hout : ∀ x ∉ B, f x = 0 ∧ f (x + e) = 0 := fun x hx => by
    have h1 : 2 / q < torusDist x a := not_le.1 fun h =>
      hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have h2 : (torusDist x a : ℝ) ≤ 1 + torusDist (x + e) a := by
      exact_mod_cast (guard_tri x (x + e) a).trans (Nat.add_le_add_right (guard_step he x).2 _)
    have h3 : 1 ≤ 1 / q := (one_le_div hq).2 hq1
    have h4 : 2 / q = 1 / q + 1 / q := by ring
    have h5 : ∀ y : Site N, 1 / q < torusDist y a → f y = 0 := fun y hy => hf y fun h => by
      rw [div_lt_iff₀ hq] at hy
      have h : q * torusDist y a ≤ 1 := h
      linarith
    exact ⟨h5 x (by linarith), h5 (x + e) (by linarith)⟩
  have hfour : ∑ x, (f (x + e) + f x) ^ 4 ≤ 16 * (K / q ^ 2) := by
    calc _ ≤ ∑ x, (8 * f (x + e) ^ 4 + 8 * f x ^ 4) := Finset.sum_le_sum fun x _ => by
          nlinarith [sq_nonneg (f (x + e) - f x), sq_nonneg (f (x + e) ^ 2 - f x ^ 2),
            sq_nonneg (f (x + e) + f x), sq_nonneg ((f (x + e) - f x) ^ 2),
            mul_nonneg (sq_nonneg (f (x + e) - f x)) (sq_nonneg (f (x + e) + f x)),
            mul_nonneg (sq_nonneg (f (x + e) - f x)) (sq_nonneg (f x)),
            mul_nonneg (sq_nonneg (f (x + e) - f x)) (sq_nonneg (f (x + e)))]
      _ = 16 * ∑ x, f x ^ 4 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            guard_shift fun x => f x ^ 4]
          ring
      _ ≤ _ := by gcongr
  have hpt : ∀ x, |(f (x + e) ^ 2 - f x ^ 2) * (g (x + e) - g x)| ≤
      w / (2 * q) * (f (x + e) - f x) ^ 2 + q * w / 4 * (f (x + e) + f x) ^ 4 +
        if x ∈ B then q / (4 * w ^ 3) * (g (x + e) - g x) ^ 4 else 0 := fun x => by
    by_cases hx : x ∈ B
    · rw [ite_eq_left hx]
      have h1 := guard_young (f (x + e) - f x) ((f (x + e) + f x) * (g (x + e) - g x))
        (e := w / q) (by positivity)
      have h2 := guard_young ((f (x + e) + f x) ^ 2) ((g (x + e) - g x) ^ 2)
        (e := w ^ 2) (by positivity)
      rw [abs_of_nonneg (by positivity)] at h2
      rw [show (f (x + e) ^ 2 - f x ^ 2) * (g (x + e) - g x) =
        (f (x + e) - f x) * ((f (x + e) + f x) * (g (x + e) - g x)) by ring]
      refine h1.trans ?_
      calc _ = w / (2 * q) * (f (x + e) - f x) ^ 2 +
            q / (2 * w) * ((f (x + e) + f x) ^ 2 * (g (x + e) - g x) ^ 2) := by field_simp
        _ ≤ w / (2 * q) * (f (x + e) - f x) ^ 2 + q / (2 * w) * (w ^ 2 / 2 *
            ((f (x + e) + f x) ^ 2) ^ 2 + ((g (x + e) - g x) ^ 2) ^ 2 / (2 * w ^ 2)) := by gcongr
        _ = _ := by field_simp; ring
    · rw [ite_eq_right hx, (hout x hx).1, (hout x hx).2]
      simp
  calc _ ≤ _ := Finset.sum_le_sum fun x _ => hpt x
    _ = w / (2 * q) * (∑ x, (f (x + e) - f x) ^ 2) + q * w / 4 * (∑ x, (f (x + e) + f x) ^ 4) +
        q / (4 * w ^ 3) * ∑ x ∈ B, (g (x + e) - g x) ^ 4 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    _ ≤ w / (2 * q) * (∑ x, (f (x + e) - f x) ^ 2) + q * w / 4 * (16 * (K / q ^ 2)) +
        q / (4 * w ^ 3) * ∑ x ∈ B, (g (x + e) - g x) ^ 4 := by gcongr
    _ = _ := by field_simp; ring

/-- The pairing of `X` with `f²` for `(L_q + 1) g = q⁻² X`. -/
private lemma guard_det {q w K : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hw : 0 < w) (a : Site N)
    {f X g : Site N → ℝ} (hf : SuppIn {x | q * torusDist x a ≤ 1} f)
    (h4 : ∑ x, f x ^ 4 ≤ K / q ^ 2) (h1 : latH1 q f ≤ 1)
    (hg : ∀ x, latLap q g x + g x = (q ^ 2)⁻¹ * X x) :
    |∑ x, X x * f x ^ 2| ≤ (1 / 2 + 9 * K) * (w / q) +
      ∑ x ∈ Finset.univ.filter fun x : Site N => (torusDist x a : ℝ) ≤ 2 / q,
        (q / (4 * w ^ 3) * ((g (x + (1, 0)) - g x) ^ 4 + (g (x + (0, 1)) - g x) ^ 4) +
          q ^ 3 / w * g x ^ 2) := by
  set B := Finset.univ.filter fun x : Site N => (torusDist x a : ℝ) ≤ 2 / q with hB
  have hK : 0 ≤ K / q ^ 2 := (Finset.sum_nonneg fun x _ => by positivity).trans h4
  have hK0 : 0 ≤ K := by
    have := mul_nonneg hK (sq_nonneg q)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have e1 : ∑ x, X x * f x ^ 2 = latPair q (fun x => f x ^ 2) (latLap q g) +
      q ^ 2 * ∑ x, f x ^ 2 * g x := by
    rw [latPair, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_add, hg x]
    field_simp
  have d1 := guard_dir hq hq1 hw a (Or.inl rfl) hf h4 g
  have d2 := guard_dir hq hq1 hw a (Or.inr rfl) hf h4 g
  rw [← hB] at d1 d2
  have e2 : |latPair q (fun x => f x ^ 2) (latLap q g)| ≤
      (∑ x, |(f (x + (1, 0)) ^ 2 - f x ^ 2) * (g (x + (1, 0)) - g x)|) +
        ∑ x, |(f (x + (0, 1)) ^ 2 - f x ^ 2) * (g (x + (0, 1)) - g x)| := by
    rw [latPair_latLap hq.ne', ← Finset.sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => abs_add_le _ _)
  have hin : ∀ x ∉ B, f x = 0 := fun x hx => hf x fun h => hx (Finset.mem_filter.2
    ⟨Finset.mem_univ _, by
      have h : q * torusDist x a ≤ 1 := h
      rw [le_div_iff₀ hq]; linarith⟩)
  have e3 : |q ^ 2 * ∑ x, f x ^ 2 * g x| ≤ K * (w / q) + ∑ x ∈ B, q ^ 3 / w * g x ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
    have hpt : ∀ x, |f x ^ 2 * g x| ≤ w / q / 2 * f x ^ 4 +
        if x ∈ B then q / w * g x ^ 2 else 0 := fun x => by
      by_cases hx : x ∈ B
      · rw [ite_eq_left hx]
        refine (guard_young (f x ^ 2) (g x) (e := w / q) (by positivity)).trans ?_
        rw [show (f x ^ 2) ^ 2 = f x ^ 4 by ring,
          show g x ^ 2 / (2 * (w / q)) = q / w * g x ^ 2 / 2 by field_simp]
        have : 0 ≤ q / w * g x ^ 2 := by positivity
        linarith
      · rw [ite_eq_right hx, hin x hx]; simp
    calc _ ≤ q ^ 2 * (w / q / 2 * (∑ x, f x ^ 4) + q / w * ∑ x ∈ B, g x ^ 2) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun x _ => hpt x).trans ?_)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
            ← Finset.mul_sum]
      _ ≤ q ^ 2 * (w / q / 2 * (K / q ^ 2) + q / w * ∑ x ∈ B, g x ^ 2) := by gcongr
      _ = K * (w / q) / 2 + ∑ x ∈ B, q ^ 3 / w * g x ^ 2 := by
          rw [← Finset.mul_sum]; field_simp
      _ ≤ _ := by
          have : 0 ≤ K * (w / q) := by positivity
          linarith
  have hgr : w / (2 * q) * latGrad f ≤ w / (2 * q) := by
    have := guard_mass_nonneg q f
    rw [latH1] at h1
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hgr' : w / (2 * q) * latGrad f = w / (2 * q) * (∑ x, (f (x + (1, 0)) - f x) ^ 2) +
      w / (2 * q) * ∑ x, (f (x + (0, 1)) - f x) ^ 2 := by
    rw [latGrad, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  have e5 : (1 / 2 + 9 * K) * (w / q) = w / (2 * q) + 4 * K * (w / q) + 4 * K * (w / q) +
    K * (w / q) := by field_simp; ring
  rw [e5]
  linarith

/-- The fluctuation on one square at the mesh `q` relative to its side: at most
`C (√(1 + log (1/q)) + √p)/q` times the square of the norm of `H¹`, outside probability `e^{-p}`. -/
private lemma guard_core : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (q p : ℝ) (a : Site N),
    0 < q → q ≤ 1 → 1 ≤ q * N → 0 ≤ p →
    stdGauss (Site N) {X | ∃ f : Site N → ℝ, SuppIn {x | q * torusDist x a ≤ 1} f ∧
      latH1 q f ≤ 1 ∧ C * ((Real.sqrt (1 + Real.log (1 / q)) + Real.sqrt p) / q) <
        |∑ x, X x * f x ^ 2|} ≤ ENNReal.ofReal (Real.exp (-p)) := by
  obtain ⟨G, hG, HG⟩ := guard_green
  obtain ⟨K, hK, HK⟩ := lat_ladyzhenskaya
  set E₀ : ℝ := 1 / 2 + 9 * K + 1200 * G ^ 2 + 200 * G with hE₀
  refine ⟨E₀ + Real.sqrt (2 * K), by positivity, fun N _ q p a hq hq1 hN hp => ?_⟩
  have := guard_prob (ι := Site N)
  obtain ⟨u, hu, huG⟩ := HG N q hq hq1 hN
  set ℓ : ℝ := 1 + Real.log (1 / q) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    have := Real.log_nonneg ((one_le_div hq).2 hq1)
    linarith
  set w := Real.sqrt ℓ with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 (by linarith)
  have hw2 : w ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  rw [← hw2] at huG
  have hGw : 0 < G * w ^ 2 := by positivity
  set g : (Site N → ℝ) → Site N → ℝ := fun X x => ∑ y, u (x - y) * X y with hgdef
  have hg : ∀ X x, latLap q (g X) x + g X x = (q ^ 2)⁻¹ * X x := fun X x => by
    have e1 : latLap q (g X) x + g X x = ∑ y, (latLap q u (x - y) + u (x - y)) * X y := by
      simp only [latLap, hgdef, add_mul, Finset.sum_add_distrib, mul_sub, sub_mul, mul_add,
        Finset.mul_sum, Finset.sum_sub_distrib, add_sub_right_comm, sub_right_comm x _ (_ : Site N),
        mul_assoc]
    rw [e1]
    simp only [hu, sub_eq_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hvar : ∀ x, ∑ y, u (x - y) ^ 2 ≤ G * w ^ 2 / q ^ 2 := fun x => by
    rw [guard_reflect (fun z => u z ^ 2) x, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((le_add_of_nonneg_right (guard_grad_nonneg u)).trans huG)
    rw [latMass, mul_comm]
  have hdiff : ∀ X x e, g X (x + e) - g X x = ∑ y, (u (x - y + e) - u (x - y)) * X y :=
    fun X x e => by
      simp only [hgdef, sub_mul, Finset.sum_sub_distrib, add_sub_right_comm]
  have hvard : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      ∑ y, (u (x - y + e) - u (x - y)) ^ 2 ≤ G * w ^ 2 := fun e he x => by
    rw [guard_reflect (fun z => (u (z + e) - u z) ^ 2) x]
    refine le_trans ?_ ((le_add_of_nonneg_left (guard_mass_nonneg q u)).trans huG)
    rw [latGrad, Finset.sum_add_distrib]
    rcases he with rfl | rfl
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set B := Finset.univ.filter fun x : Site N => (torusDist x a : ℝ) ≤ 2 / q with hB
  have hBc : (B.card : ℝ) ≤ 25 / q ^ 2 := guard_box_card hq hq1 a
  have m2 : ∀ x, Integrable (fun X => g X x ^ 2) (stdGauss (Site N)) ∧
      ∫ X, g X x ^ 2 ∂stdGauss (Site N) ≤ 8 * (G * w ^ 2 / q ^ 2) := fun x =>
    (guard_moment (fun y => u (x - y)) (by positivity) (hvar x)).1
  have m4 : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      Integrable (fun X => (g X (x + e) - g X x) ^ 4) (stdGauss (Site N)) ∧
      ∫ X, (g X (x + e) - g X x) ^ 4 ∂stdGauss (Site N) ≤ 96 * (G * w ^ 2) ^ 2 := fun e he x => by
    simp only [hdiff]
    exact (guard_moment (fun y => u (x - y + e) - u (x - y)) hGw (hvard e he x)).2
  set Ψ : Site N → (Site N → ℝ) → ℝ := fun x X =>
    q / (4 * w ^ 3) * ((g X (x + (1, 0)) - g X x) ^ 4 + (g X (x + (0, 1)) - g X x) ^ 4) +
      q ^ 3 / w * g X x ^ 2 with hΨ
  have hΨi : ∀ x, Integrable (Ψ x) (stdGauss (Site N)) ∧
      ∫ X, Ψ x X ∂stdGauss (Site N) ≤ (48 * G ^ 2 + 8 * G) * (q * w) := fun x => by
    have a1 := m4 _ (Or.inl rfl) x
    have a2 := m4 _ (Or.inr rfl) x
    have a3 := m2 x
    have i1 := (a1.1.add a2.1).const_mul (q / (4 * w ^ 3))
    have i2 := a3.1.const_mul (q ^ 3 / w)
    refine ⟨i1.add i2, ?_⟩
    calc _ = q / (4 * w ^ 3) * (∫ X, (g X (x + (1, 0)) - g X x) ^ 4 ∂stdGauss (Site N) +
          ∫ X, (g X (x + (0, 1)) - g X x) ^ 4 ∂stdGauss (Site N)) +
            q ^ 3 / w * ∫ X, g X x ^ 2 ∂stdGauss (Site N) := by
          rw [← integral_add a1.1 a2.1, ← integral_const_mul, ← integral_const_mul]
          exact integral_add i1 i2
      _ ≤ q / (4 * w ^ 3) * (96 * (G * w ^ 2) ^ 2 + 96 * (G * w ^ 2) ^ 2) +
            q ^ 3 / w * (8 * (G * w ^ 2 / q ^ 2)) := by
          have := a1.2
          have := a2.2
          have := a3.2
          gcongr
      _ = _ := by field_simp; ring
  set Φ : (Site N → ℝ) → ℝ := fun X => (1 / 2 + 9 * K) * (w / q) + ∑ x ∈ B, Ψ x X with hΦ
  have hsi : Integrable (fun X => ∑ x ∈ B, Ψ x X) (stdGauss (Site N)) :=
    integrable_finsetSum _ fun x _ => (hΨi x).1
  have hΦi : Integrable Φ (stdGauss (Site N)) := (integrable_const _).add hsi
  have hΦE : ∫ X, Φ X ∂stdGauss (Site N) ≤ E₀ * (w / q) := by
    calc _ = (1 / 2 + 9 * K) * (w / q) + ∑ x ∈ B, ∫ X, Ψ x X ∂stdGauss (Site N) := by
          rw [← integral_finsetSum _ fun x _ => (hΨi x).1]
          refine (integral_add (integrable_const _) hsi).trans ?_
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ (1 / 2 + 9 * K) * (w / q) + B.card * ((48 * G ^ 2 + 8 * G) * (q * w)) := by
          gcongr
          rw [← nsmul_eq_mul]
          exact Finset.sum_le_card_nsmul _ _ _ fun x _ => (hΨi x).2
      _ ≤ (1 / 2 + 9 * K) * (w / q) + 25 / q ^ 2 * ((48 * G ^ 2 + 8 * G) * (q * w)) := by gcongr
      _ = _ := by rw [hE₀]; field_simp; ring
  have hfour : ∀ f : Site N → ℝ, latH1 q f ≤ 1 → ∑ x, f x ^ 4 ≤ K / q ^ 2 := fun f hf => by
    have h1 := HK N q hq hq1 hN f
    have h2 := guard_mass_nonneg q f
    have h3 : latMass q f ≤ 1 := (le_add_of_nonneg_right (guard_grad_nonneg f)).trans hf
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine h1.trans ?_
    calc K * latMass q f * latH1 q f ≤ K * 1 * 1 := by
          gcongr
          exact (guard_H1_nonneg q f)
      _ = K := by ring
  set A : Set (Site N → ℝ) := {b | ∃ f : Site N → ℝ, SuppIn {x | q * torusDist x a ≤ 1} f ∧
    latH1 q f ≤ 1 ∧ b = fun x => f x ^ 2} with hA
  have hKs : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
  have hKs0 : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have hT := guard_sup_tail A (L := Real.sqrt K / q) (E := E₀ * (w / q)) (p := p)
    (by positivity) hp (by
      rintro _ ⟨f, _, hf1, rfl⟩
      rw [div_pow, hKs]
      refine le_trans (le_of_eq ?_) (hfour f hf1)
      exact Finset.sum_congr rfl fun x _ => by ring) hΦi (by
      rintro X _ ⟨f, hf, hf1, rfl⟩
      exact guard_det hq hq1 hw0 a hf (hfour f hf1) hf1 (hg X)) hΦE
  refine (measure_mono ?_).trans hT
  rintro X ⟨f, hf, hf1, hlt⟩
  refine ⟨fun x => f x ^ 2, ⟨f, hf, hf1, rfl⟩, lt_of_le_of_lt ?_ hlt⟩
  rw [Real.sqrt_mul (by norm_num) p, Real.sqrt_mul (by norm_num) K]
  have h1 : 0 ≤ E₀ * (Real.sqrt p / q) := by positivity
  have h2 : 0 ≤ Real.sqrt 2 * Real.sqrt K * (w / q) := by positivity
  calc _ ≤ E₀ * (w / q) + Real.sqrt K / q * (Real.sqrt 2 * Real.sqrt p) +
        (E₀ * (Real.sqrt p / q) + Real.sqrt 2 * Real.sqrt K * (w / q)) := by linarith
    _ = _ := by ring

/-! ### The bounds (49.1) [eq:P65] -/

/-- One square: the relative bound at one scale `s`, outside probability `e^{-D k}`. -/
theorem guard_box : ∀ CA D : ℝ, 0 < CA → 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ r k M d : ℝ, 1 ≤ r → r ≤ k →
    r ≤ M → Real.log M ≤ CA * k → |d| * M ≤ CA * r → ∀ (N : ℕ) [NeZero N] (s : ℝ) (a : Site N),
    let h := Real.sqrt (r / M)
    4 ≤ h * N → h ≤ s → s ≤ 1 →
    stdGauss (Site N) {X | ¬ ∀ f : Site N → ℝ, SuppIn {x | h * torusDist x a ≤ s} f →
      |latPair h f fun x => guardV h r d X x * f x| ≤
        C * Real.sqrt (k / r) * s * (latGrad f + latMass h f / s ^ 2)} ≤
      ENNReal.ofReal (Real.exp (-(D * k))) := by
  intro CA D hCA hD
  obtain ⟨C₀, hC₀, H⟩ := guard_core
  set C₁ : ℝ := C₀ * (Real.sqrt (1 + CA) + Real.sqrt D) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨C₁ + CA, by positivity, fun r k M d hr hrk hrM hlog hd N _ s a => ?_⟩
  intro h hN hs hs1
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < k := by linarith
  have hM0 : 0 < M := by linarith
  have hh0 : 0 < h := Real.sqrt_pos.2 (by positivity)
  have hh2 : h ^ 2 = r / M := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := hh0.trans_le hs
  set q := h / s with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := (div_le_one hs0).2 hs
  have hhq : h ≤ q := by rw [hq, le_div_iff₀ hs0]; nlinarith
  have hlogq : Real.log (1 / q) ≤ CA * k := by
    have h1 : (1 / q) ^ 2 ≤ M := by
      calc (1 / q) ^ 2 ≤ (1 / h) ^ 2 := by gcongr
        _ = M / r := by rw [one_div_pow, hh2, one_div_div]
        _ ≤ M := div_le_self hM0.le hr
    have h2 : 0 ≤ Real.log (1 / q) := Real.log_nonneg ((one_le_div hq0).2 hq1)
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith
  have hsum : Real.sqrt (1 + Real.log (1 / q)) + Real.sqrt (D * k) ≤
      (Real.sqrt (1 + CA) + Real.sqrt D) * Real.sqrt k := by
    rw [add_mul, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hD.le]
    gcongr
    nlinarith
  refine (measure_mono fun X hX => ?_).trans
    (H N q (D * k) a hq0 hq1 (by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by positivity))
  by_contra hgood
  refine hX fun f hf => ?_
  have hX1 : ∀ f : Site N → ℝ, SuppIn {x | q * torusDist x a ≤ 1} f → latH1 q f ≤ 1 →
      |∑ x, X x * f x ^ 2| ≤ C₁ * (Real.sqrt k / q) := fun f hf hf1 => by
    refine (not_lt.1 fun hlt => hgood ⟨f, hf, hf1, hlt⟩).trans ?_
    calc _ ≤ C₀ * ((Real.sqrt (1 + CA) + Real.sqrt D) * Real.sqrt k / q) := by gcongr
      _ = _ := by rw [hC₁]; ring
  have hfq : SuppIn {x | q * torusDist x a ≤ 1} f := fun x hx => hf x fun h' => hx (by
    have h' : h * torusDist x a ≤ s := h'
    change q * torusDist x a ≤ 1
    rw [hq, div_mul_eq_mul_div]
    exact (div_le_one hs0).2 h')
  have hX2 : |∑ x, X x * f x ^ 2| ≤ C₁ * (Real.sqrt k / q) * latH1 q f := by
    rcases (guard_H1_nonneg q f).eq_or_lt with h0 | h0
    · have hz := guard_zero hq0 h0.symm
      rw [← h0]
      simp [hz]
    · set t := Real.sqrt (latH1 q f) with ht
      have ht0 : 0 < t := Real.sqrt_pos.2 h0
      have ht2 : t ^ 2 = latH1 q f := Real.sq_sqrt h0.le
      have h1 := hX1 (fun x => t⁻¹ * f x) (fun x hx => by simp only [hfq x hx, mul_zero]) (by
        rw [guard_H1_smul, ← ht2, inv_pow, inv_mul_cancel₀ (by positivity)])
      have e : ∑ x, X x * (t⁻¹ * f x) ^ 2 = (∑ x, X x * f x ^ 2) / t ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by field_simp
      rw [e, abs_div, abs_of_pos (by positivity : 0 < t ^ 2), div_le_iff₀ (by positivity)] at h1
      rwa [← ht2]
  have hH : latH1 q f = latGrad f + latMass h f / s ^ 2 := by
    rw [latH1, latMass, latMass, hq]; ring
  have hm := guard_mass_nonneg h f
  have hgr := guard_grad_nonneg f
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr0
  have hm1 : 1 ≤ Real.sqrt (k / r) := Real.one_le_sqrt.2 ((one_le_div hr0).2 hrk)
  have e : (latPair h f fun x => guardV h r d X x * f x) =
      -(d / h ^ 2 * latMass h f + h / Real.sqrt r * ∑ x, X x * f x ^ 2) := by
    simp only [latPair, latMass, guardV, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by field_simp
  have hdet : |d / h ^ 2 * latMass h f| ≤
      CA * Real.sqrt (k / r) * s * (latGrad f + latMass h f / s ^ 2) := by
    have h1 : |d / h ^ 2| ≤ CA := by
      rw [hh2, abs_div, abs_of_pos (by positivity : 0 < r / M), div_div_eq_mul_div,
        div_le_iff₀ hr0]
      exact hd
    rw [abs_mul, abs_of_nonneg hm]
    have h2 : latMass h f ≤ s * (latGrad f + latMass h f / s ^ 2) := by
      have e1 : s * (latGrad f + latMass h f / s ^ 2) = s * latGrad f + latMass h f / s := by
        field_simp
      have e2 : latMass h f ≤ latMass h f / s := (le_div_iff₀ hs0).2 (by nlinarith)
      have := mul_nonneg hs0.le hgr
      linarith
    calc |d / h ^ 2| * latMass h f ≤ CA * (s * (latGrad f + latMass h f / s ^ 2)) := by gcongr
      _ ≤ CA * (Real.sqrt (k / r) * (s * (latGrad f + latMass h f / s ^ 2))) := by
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hm1) hCA.le
      _ = _ := by ring
  have hfl : |h / Real.sqrt r * ∑ x, X x * f x ^ 2| ≤
      C₁ * Real.sqrt (k / r) * s * (latGrad f + latMass h f / s ^ 2) := by
    rw [abs_mul, abs_of_pos (by positivity), ← hH]
    calc _ ≤ h / Real.sqrt r * (C₁ * (Real.sqrt k / q) * latH1 q f) := by gcongr
      _ = _ := by rw [Real.sqrt_div hk0.le, hq]; field_simp
  rw [e, abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add hdet hfl).trans_eq ?_)
  ring

/-- The bounds on the region from the relative bound at small scales, for every potential. -/
theorem guard_of_small : ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N] (m₀ h : ℝ)
    (S : Set (Site N)) (V : Site N → ℝ), 1 ≤ m₀ → 0 < h → h ≤ 1 → 4 ≤ h * N → SmallForm C m₀ h S V →
      GuardOK K m₀ h S V := by
  intro C hC
  set c : ℝ := min 1 (1 / (4 * C)) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hCc : C * c ≤ 1 / 4 := by
    calc C * c ≤ C * (1 / (4 * C)) := by gcongr; exact min_le_right _ _
      _ = 1 / 4 := by field_simp
  have hCc' : C ≤ C / c := by rw [le_div_iff₀ hc0]; nlinarith
  refine ⟨1 / 2 + 1601 * (C / c), by positivity, fun N _ m₀ h S V hm hh hh1 hN hV => ?_⟩
  have hm0 : 0 < m₀ := by linarith
  have hm2 : 1 ≤ m₀ ^ 2 := one_le_pow₀ hm
  set K₁ : ℝ := 1601 * (C / c) with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  have main : ∀ f, SuppIn S f → |latPair h f fun x => V x * f x| ≤
      latGrad f / 2 + K₁ * m₀ ^ 2 * latMass h f := fun f hf => by
    have g0 := guard_grad_nonneg f
    have p0 := guard_mass_nonneg h f
    rcases le_or_gt h (c / m₀) with hle | hgt
    · set s : ℝ := c / m₀ with hs
      have hs0 : 0 < s := by positivity
      have hs1 : s ≤ 1 := (div_le_one hm0).2 (hc1.trans hm)
      obtain ⟨χ, h1, h2, h3⟩ := guard_partition (N := N) (t := s / h) ((one_le_div hh).2 hle) (by
        rw [mul_div_assoc', div_le_iff₀ hh]; nlinarith)
      have hcut := guard_cutoff h1 h3 f
      have e1 : ∑ a, (latPair h (fun x => χ a x * f x) fun x => V x * (χ a x * f x)) =
          latPair h f fun x => V x * f x := by
        simp only [latPair]
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        calc _ = f x * (V x * f x) * ∑ a, χ a x ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
          _ = _ := by rw [h1, mul_one]
      have e2 : ∑ a, latMass h (fun x => χ a x * f x) = latMass h f := by
        simp only [latMass]
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        calc _ = f x ^ 2 * ∑ a, χ a x ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
          _ = _ := by rw [h1, mul_one]
      have e3 : 1600 / (s / h) ^ 2 * ∑ x, f x ^ 2 = 1600 * latMass h f / s ^ 2 := by
        unfold latMass; field_simp
      calc |latPair h f fun x => V x * f x|
          ≤ ∑ a, |latPair h (fun x => χ a x * f x) fun x => V x * (χ a x * f x)| := by
            rw [← e1]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, C * m₀ * s * (latGrad (fun x => χ a x * f x) +
              latMass h (fun x => χ a x * f x) / s ^ 2) := by
            refine Finset.sum_le_sum fun a _ => hV s hle hs1 a _ fun x hx => ?_
            by_cases hxS : x ∈ S
            · have : s < h * torusDist x a := not_le.1 fun h' => hx ⟨hxS, h'⟩
              rw [h2 a x (by rwa [div_lt_iff₀ hh, mul_comm]), zero_mul]
            · rw [hf x hxS, mul_zero]
        _ = C * m₀ * s * ((∑ a, latGrad fun x => χ a x * f x) + latMass h f / s ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, e2]
        _ ≤ C * m₀ * s * (2 * latGrad f + 1600 * latMass h f / s ^ 2 + latMass h f / s ^ 2) := by
            rw [e3] at hcut; gcongr
        _ = 2 * (C * c) * latGrad f + K₁ * m₀ ^ 2 * latMass h f := by
            rw [hs, hK₁]; field_simp; ring
        _ ≤ _ := by nlinarith
    · have hsite : ∀ x ∈ S, |V x| ≤ 9 * (C / c) * m₀ ^ 2 := fun x hx => by
        have hd := hV h le_rfl hh1 x (fun y => if y = x then 1 else 0) fun y hy => by
          refine ite_eq_right fun hyx => hy ?_
          rw [hyx]
          exact ⟨hx, by rw [guard_dist_self]; simpa using hh.le⟩
        have s1 : ∑ y, (if y = x then (1 : ℝ) else 0) ^ 2 = 1 := by simp
        have g1 := guard_grad_le fun y => if y = x then (1 : ℝ) else 0
        have e1 : (latPair h (fun y => if y = x then (1 : ℝ) else 0) fun y =>
            V y * if y = x then 1 else 0) = h ^ 2 * V x := by simp [latPair]
        have e2 : latMass h (fun y => if y = x then (1 : ℝ) else 0) / h ^ 2 = 1 := by
          rw [latMass, s1]; field_simp
        rw [s1] at g1
        rw [e1, e2, abs_mul, abs_of_nonneg (sq_nonneg h)] at hd
        have h3 : h ^ 2 * |V x| ≤ C * m₀ * h * 9 := hd.trans (by gcongr; linarith)
        have h4 : h * |V x| ≤ 9 * C * m₀ :=
          le_of_mul_le_mul_left (by linarith [show h * (h * |V x|) = h ^ 2 * |V x| by ring,
            show h * (9 * C * m₀) = C * m₀ * h * 9 by ring]) hh
        have h5 : c / m₀ * |V x| ≤ 9 * C * m₀ :=
          (mul_le_mul_of_nonneg_right hgt.le (abs_nonneg _)).trans h4
        rw [div_mul_eq_mul_div, div_le_iff₀ hm0] at h5
        rw [show 9 * (C / c) * m₀ ^ 2 = 9 * C * m₀ * m₀ / c by ring, le_div_iff₀ hc0]
        linarith
      calc |latPair h f fun x => V x * f x|
          ≤ h ^ 2 * ∑ x, |f x * (V x * f x)| := by
            rw [latPair, abs_mul, abs_of_nonneg (sq_nonneg h)]
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ h ^ 2 * ∑ x, 9 * (C / c) * m₀ ^ 2 * f x ^ 2 := by
            gcongr with x
            by_cases hxS : x ∈ S
            · rw [show f x * (V x * f x) = V x * f x ^ 2 by ring, abs_mul,
                abs_of_nonneg (sq_nonneg (f x))]
              gcongr
              exact hsite x hxS
            · simp [hf x hxS]
        _ = 9 * (C / c) * m₀ ^ 2 * latMass h f := by rw [← Finset.mul_sum, latMass]; ring
        _ ≤ latGrad f / 2 + K₁ * m₀ ^ 2 * latMass h f := by
            have : 9 * (C / c) * m₀ ^ 2 * latMass h f ≤ K₁ * m₀ ^ 2 * latMass h f := by
              rw [hK₁]; gcongr; norm_num
            linarith
  have hK : K₁ * m₀ ^ 2 ≤ (1 / 2 + K₁) * m₀ ^ 2 := by gcongr; linarith
  refine ⟨fun s hs hs1 a f hf => (hV s hs hs1 a f hf).trans ?_, fun f hf => ?_,
    fun f g hf hg => guard_polar hh (fun f hf => (main f hf).trans ?_) hf hg⟩
  · have g0 := guard_grad_nonneg f
    have p0 := guard_mass_nonneg h f
    have : C ≤ 1 / 2 + K₁ := by rw [hK₁]; linarith [div_pos hC hc0]
    have hs0 : 0 < s := hh.trans_le hs
    gcongr
  · have p0 := guard_mass_nonneg h f
    have h1 := (abs_le.1 (main f hf)).1
    have h2 := mul_le_mul_of_nonneg_right hK p0
    linarith
  · have g0 := guard_grad_nonneg f
    have p0 := guard_mass_nonneg h f
    have h2 := mul_le_mul_of_nonneg_right hK p0
    have h3 : latGrad f / 2 ≤ (1 / 2 + K₁) * m₀ ^ 2 * latGrad f := by
      have h4 : 1 / 2 ≤ (1 / 2 + K₁) * m₀ ^ 2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right h4 g0]
    rw [latH1, mul_add]
    linarith

/-- The number of centres whose square of radius `1/h` meets `S`. -/
private lemma guard_centres {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (S : Finset (Site N)) :
    ((Finset.univ.filter fun a : Site N => ∃ x ∈ S, h * torusDist x a ≤ 1).card : ℝ) ≤
      S.card * (9 / h ^ 2) := by
  have hsub : (Finset.univ.filter fun a : Site N => ∃ x ∈ S, h * torusDist x a ≤ 1) ⊆
      S.biUnion fun x => Finset.univ.filter fun a : Site N => (torusDist a x : ℝ) ≤ 1 / h := by
    intro a ha
    obtain ⟨x, hx, hxa⟩ := (Finset.mem_filter.1 ha).2
    refine Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rw [guard_comm, le_div_iff₀ hh, mul_comm]
    exact hxa
  have h1 : 1 ≤ 1 / h := (one_le_div hh).2 hh1
  calc _ ≤ ((∑ x ∈ S, (Finset.univ.filter fun a : Site N => (torusDist a x : ℝ) ≤ 1 / h).card : ℕ) :
          ℝ) := by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, 9 / h ^ 2 := by
        push_cast
        refine Finset.sum_le_sum fun x _ => (guard_count_le x (by positivity)).trans ?_
        calc (2 * (1 / h) + 1) ^ 2 ≤ (2 * (1 / h) + 1 / h) ^ 2 := by gcongr
          _ = 9 / h ^ 2 := by field_simp; norm_num
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A dyadic multiple of `h` between `s` and `2 s`. -/
private lemma guard_scale {h s : ℝ} (hh : 0 < h) (hs : h ≤ s) (hs1 : s ≤ 1) :
    ∃ j ∈ Finset.range (⌊2 * Real.log (2 / h)⌋₊ + 1), s ≤ 2 ^ j * h ∧ 2 ^ j * h ≤ 2 * s := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near ((one_le_div hh).2 hs) (one_lt_two (α := ℝ))
  rw [le_div_iff₀ hh] at h1
  rw [div_lt_iff₀ hh] at h2
  have h3 : (2 : ℝ) ^ (n + 1) * h ≤ 2 * s := by rw [pow_succ]; linarith
  refine ⟨n + 1, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), h2.le, h3⟩
  have h4 : (2 : ℝ) ^ (n + 1) ≤ 2 / h := by rw [le_div_iff₀ hh]; linarith
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_pow] at h5
  have h6 := Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))
  have h7 : ((n + 1 : ℕ) : ℝ) * (1 / 2) ≤ ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
    gcongr; linarith
  linarith

/-- (49.1) [eq:P65]: for each order `D` a constant `C` and a threshold, uniformly for `r ≤ k`, both
signs of `d`, regions of at most `e^{CA k}` sites and laws `β` dominated by `e^{CA k}` times the
Gaussian law. -/
theorem guard_tail : ∀ CA D : ℝ, 0 < CA → 0 < D → ∃ C r₀ : ℝ, 0 < C ∧ ∀ r k M d : ℝ, r₀ ≤ r →
    1 ≤ r → r ≤ k → r ≤ M → Real.log M ≤ CA * k → |d| * M ≤ CA * r → ∀ (N : ℕ) [NeZero N]
    (S : Finset (Site N)) (β : Measure (Site N → ℝ)),
    let h := Real.sqrt (r / M)
    4 ≤ h * N → (S.card : ℝ) ≤ Real.exp (CA * k) →
    β ≤ ENNReal.ofReal (Real.exp (CA * k)) • stdGauss (Site N) →
    β {X | ¬ GuardOK C (Real.sqrt (k / r)) h (S : Set (Site N)) (guardV h r d X)} ≤
      ENNReal.ofReal (Real.exp (-(D * k))) := by
  intro CA D hCA hD
  obtain ⟨C₀, hC₀, H⟩ := guard_box CA (D + 4 * CA) hCA (by positivity)
  obtain ⟨K, hK, HK⟩ := guard_of_small (2 * C₀) (by positivity)
  refine ⟨K, 10 / CA, hK, fun r k M d hr0 hr hrk hrM hlog hd N _ S β => ?_⟩
  intro h hN hS hβ
  have hr' : 0 < r := by linarith
  have hk' : 0 < k := by linarith
  have hM' : 0 < M := by linarith
  have hh0 : 0 < h := Real.sqrt_pos.2 (by positivity)
  have hh2 : h ^ 2 = r / M := Real.sq_sqrt (by positivity)
  have hh1 : h ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hM').2 hrM)
  have hm1 : 1 ≤ Real.sqrt (k / r) := Real.one_le_sqrt.2 ((one_le_div hr').2 hrk)
  set t := CA * k with ht
  have ht10 : 10 ≤ t := by
    rw [div_le_iff₀ hCA] at hr0
    nlinarith
  have hMexp : M ≤ Real.exp t := (Real.log_le_iff_le_exp hM').1 hlog
  have hinv : 1 / h ^ 2 ≤ Real.exp t := by
    rw [hh2, one_div_div]
    exact (div_le_self hM'.le hr).trans hMexp
  set A := Finset.univ.filter fun a : Site N => ∃ x ∈ S, h * torusDist x a ≤ 1 with hA
  set J := Finset.range (⌊2 * Real.log (2 / h)⌋₊ + 1) with hJ
  set bad : ℕ → Site N → Set (Site N → ℝ) := fun j a =>
    {X | ¬ ∀ f : Site N → ℝ, SuppIn {x | h * torusDist x a ≤ min 1 (2 ^ j * h)} f →
      |latPair h f fun x => guardV h r d X x * f x| ≤ C₀ * Real.sqrt (k / r) * min 1 (2 ^ j * h) *
        (latGrad f + latMass h f / min 1 (2 ^ j * h) ^ 2)} with hbad
  have hbadP : ∀ j a, stdGauss (Site N) (bad j a) ≤
      ENNReal.ofReal (Real.exp (-((D + 4 * CA) * k))) := fun j a => by
    refine H r k M d hr hrk hrM hlog hd N (min 1 (2 ^ j * h)) a hN (le_min hh1 ?_) (min_le_left _ _)
    exact le_mul_of_one_le_left hh0.le (one_le_pow₀ one_le_two)
  have hsub : {X | ¬ GuardOK K (Real.sqrt (k / r)) h (S : Set (Site N)) (guardV h r d X)} ⊆
      ⋃ j ∈ J, ⋃ a ∈ A, bad j a := by
    intro X hX
    by_contra hgood
    simp only [Set.mem_iUnion, not_exists] at hgood
    refine hX (HK N _ h _ _ hm1 hh0 hh1 hN fun s hs hs1 a f hf => ?_)
    have hs0 : 0 < s := hh0.trans_le hs
    have hgr := guard_grad_nonneg f
    have hm := guard_mass_nonneg h f
    by_cases ha : a ∈ A
    · obtain ⟨j, hj, h1, h2⟩ := guard_scale hh0 hs hs1
      have h3 := not_not.1 (hgood j hj a ha) f fun x hx => hf x fun h' => hx (h'.2.trans
        (le_min hs1 h1))
      have h4 : s ≤ min 1 (2 ^ j * h) := le_min hs1 h1
      have h5 : min 1 (2 ^ j * h) ≤ 2 * s := (min_le_right _ _).trans h2
      calc _ ≤ _ := h3
        _ ≤ C₀ * Real.sqrt (k / r) * (2 * s) * (latGrad f + latMass h f / s ^ 2) := by gcongr
        _ = _ := by ring
    · have hz : ∀ x, f x = 0 := fun x => hf x fun h' => ha
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, h'.1, h'.2.trans hs1⟩)
      have e : (latPair h f fun x => guardV h r d X x * f x) = 0 := by simp [latPair, hz]
      rw [e, abs_zero]
      positivity
  have hcount : ((J.card * A.card : ℕ) : ℝ) ≤ (3 + t) * (9 * Real.exp t * Real.exp t) := by
    have hl : Real.log (2 / h) ≤ 1 + t / 2 := by
      have h1 : Real.log (1 / h ^ 2) ≤ t := (Real.log_le_iff_le_exp (by positivity)).2 hinv
      rw [← one_div_pow, Real.log_pow] at h1
      push_cast at h1
      have h2 := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
      rw [show 2 / h = 2 * (1 / h) by ring, Real.log_mul two_ne_zero (by positivity)]
      linarith
    have hl0 : 0 ≤ Real.log (2 / h) :=
      Real.log_nonneg (by rw [le_div_iff₀ hh0]; linarith)
    have hJc : (J.card : ℝ) ≤ 3 + t := by
      rw [hJ, Finset.card_range]
      push_cast
      have := Nat.floor_le (by positivity : 0 ≤ 2 * Real.log (2 / h))
      linarith
    have hAc : (A.card : ℝ) ≤ 9 * Real.exp t * Real.exp t := by
      calc (A.card : ℝ) ≤ S.card * (9 / h ^ 2) := guard_centres hh0 hh1 S
        _ = S.card * (9 * (1 / h ^ 2)) := by ring
        _ ≤ Real.exp t * (9 * Real.exp t) := by gcongr
        _ = _ := by ring
    push_cast
    gcongr
  have hG : stdGauss (Site N) (⋃ j ∈ J, ⋃ a ∈ A, bad j a) ≤
      ENNReal.ofReal ((3 + t) * (9 * Real.exp t * Real.exp t) *
        Real.exp (-((D + 4 * CA) * k))) := by
    calc _ ≤ ∑ j ∈ J, ∑ a ∈ A, stdGauss (Site N) (bad j a) :=
          (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun j _ => measure_biUnion_finset_le _ _)
      _ ≤ ∑ _j ∈ J, ∑ _a ∈ A, ENNReal.ofReal (Real.exp (-((D + 4 * CA) * k))) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => hbadP j a
      _ = ENNReal.ofReal ((J.card * A.card : ℕ) * Real.exp (-((D + 4 * CA) * k))) := by
          rw [Finset.sum_const, Finset.sum_const, smul_smul, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)
  have hnum : 9 * (3 + t) ≤ Real.exp t := by
    have h1 := Real.pow_div_factorial_le_exp t (by linarith) 3
    have h2 : 9 * (3 + t) ≤ t ^ 3 / (Nat.factorial 3 : ℕ) := by
      norm_num [Nat.factorial]
      nlinarith [mul_nonneg (by linarith : 0 ≤ t - 10) (by linarith : 0 ≤ t),
        mul_nonneg (mul_nonneg (by linarith : 0 ≤ t - 10) (by linarith : 0 ≤ t))
          (by linarith : 0 ≤ t)]
    exact h2.trans h1
  calc β _ ≤ β (⋃ j ∈ J, ⋃ a ∈ A, bad j a) := measure_mono hsub
    _ ≤ (ENNReal.ofReal (Real.exp t) • stdGauss (Site N)) (⋃ j ∈ J, ⋃ a ∈ A, bad j a) := hβ _
    _ ≤ ENNReal.ofReal (Real.exp t) * ENNReal.ofReal ((3 + t) * (9 * Real.exp t * Real.exp t) *
        Real.exp (-((D + 4 * CA) * k))) := by
          rw [smul_apply, smul_eq_mul]
          gcongr
    _ ≤ ENNReal.ofReal (Real.exp (-(D * k))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : Real.exp (-((D + 4 * CA) * k)) = Real.exp (-(D * k)) *
              (Real.exp t ^ 4)⁻¹ := by
            rw [← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add]
            congr 1
            rw [ht]; push_cast; ring
          have hE := Real.exp_pos t
          calc _ = Real.exp (-(D * k)) * (9 * (3 + t) / Real.exp t) := by rw [e]; field_simp
            _ ≤ Real.exp (-(D * k)) * 1 := by
                gcongr
                exact (div_le_one hE).2 hnum
            _ = _ := mul_one _

end AndersonEdge.Readings
