module

public import AndersonEdge.Shift.LateTile
public import Anderson2D.Variation.Experiment
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Data.Int.CardIntervalMod

/-!
# Averages of locally dependent rows

The variance estimate of §63.4 [ss:localize:4]: a sum of bounded variables that are functions of few
independent coordinates, and the number of centres of tiles in a square.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation

/-- The mean deviation of a sum over `T` of variables with values in `[0, B]`, each of which is
dependent on at most `K` of them, is at most `B √(K |T|)`, §63.4 [ss:localize:4]. -/
theorem dep_sum_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (T : Finset ι) {Y : ι → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {B : ℝ}
    (hB : ∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ B) {K : ℕ} (D : ι → Finset ι) (hD : ∀ i, (D i).card ≤ K)
    (hi : ∀ i ∈ T, ∀ j ∈ T, j ∉ D i → IndepFun (Y i) (Y j) μ) :
    ∫ ω, |∑ i ∈ T, (Y i ω - ∫ ω', Y i ω' ∂μ)| ∂μ ≤ B * Real.sqrt (K * T.card) := by
  classical
  rcases T.eq_empty_or_nonempty with hT | ⟨i₀, -⟩
  · simp [hT]
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hB0 : 0 ≤ B := by
    obtain ⟨ω⟩ := this
    exact (hB i₀ ω).1.trans (hB i₀ ω).2
  have hmem : ∀ i, MemLp (Y i) 2 μ := fun i =>
    MemLp.of_bound (hY i).aestronglyMeasurable B (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hB i ω).1]
      exact (hB i ω).2)
  have hint : ∀ i, Integrable (Y i) μ := fun i => (hmem i).integrable one_le_two
  have hmean : ∀ i, 0 ≤ ∫ ω, Y i ω ∂μ ∧ ∫ ω, Y i ω ∂μ ≤ B := by
    intro i
    refine ⟨integral_nonneg fun ω => (hB i ω).1, ?_⟩
    have h := integral_mono (hint i) (integrable_const B) fun ω => (hB i ω).2
    simpa using h
  have hdev : ∀ i ω, |Y i ω - ∫ ω', Y i ω' ∂μ| ≤ B := by
    intro i ω
    rw [abs_le]
    constructor <;> linarith [(hB i ω).1, (hB i ω).2, (hmean i).1, (hmean i).2]
  -- each covariance is at most `B²` in modulus
  have hcov : ∀ i j, cov[Y i, Y j; μ] ≤ B ^ 2 := by
    intro i j
    have h : ‖∫ ω, (Y i ω - ∫ ω', Y i ω' ∂μ) * (Y j ω - ∫ ω', Y j ω' ∂μ) ∂μ‖ ≤ B ^ 2 := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (C := B ^ 2)
        (f := fun ω => (Y i ω - ∫ ω', Y i ω' ∂μ) * (Y j ω - ∫ ω', Y j ω' ∂μ))
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul (hdev i ω) (hdev j ω) (abs_nonneg _) hB0)
      simpa using this
    exact (le_abs_self _).trans h
  have hrow : ∀ i ∈ T, ∑ j ∈ T, cov[Y i, Y j; μ] ≤ K * B ^ 2 := by
    intro i hiT
    have h0 : ∑ j ∈ T, cov[Y i, Y j; μ] = ∑ j ∈ T with j ∈ D i, cov[Y i, Y j; μ] := by
      refine (Finset.sum_filter_of_ne fun j hj hne => ?_).symm
      by_contra hjD
      exact hne ((hi i hiT j hj hjD).covariance_eq_zero (hmem i) (hmem j))
    have hcard : (T.filter fun j => j ∈ D i).card ≤ K :=
      (Finset.card_le_card fun j hj => (Finset.mem_filter.1 hj).2).trans (hD i)
    rw [h0]
    refine (Finset.sum_le_card_nsmul _ _ (B ^ 2) fun j _ => hcov i j).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg B)
  set S : Ω → ℝ := fun ω => ∑ i ∈ T, Y i ω with hS
  have hSmem : MemLp S 2 μ := memLp_finsetSum T fun i _ => hmem i
  have hvar : Var[S; μ] ≤ B ^ 2 * (K * T.card) := by
    have h : Var[S; μ] = ∑ i ∈ T, ∑ j ∈ T, cov[Y i, Y j; μ] := by
      have hfun : S = ∑ i ∈ T, Y i := by
        funext ω
        simp [hS]
      rw [hfun, variance_sum' fun i _ => hmem i]
    rw [h]
    refine (Finset.sum_le_card_nsmul _ _ _ hrow).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]
    ring
  set Z : Ω → ℝ := fun ω => S ω - ∫ ω', S ω' ∂μ with hZ
  have hZeq : ∀ ω, ∑ i ∈ T, (Y i ω - ∫ ω', Y i ω' ∂μ) = Z ω := by
    intro ω
    rw [Finset.sum_sub_distrib, ← integral_finsetSum T fun i _ => hint i]
  have hZmem : MemLp Z 2 μ := hSmem.sub (memLp_const _)
  have hZabs : MemLp (fun ω => |Z ω|) 2 μ := hZmem.norm
  have hsq : (∫ ω, |Z ω| ∂μ) ^ 2 ≤ Var[S; μ] := by
    have h1 := variance_nonneg (fun ω => |Z ω|) μ
    rw [variance_eq_sub hZabs] at h1
    have h2 : ∫ ω, ((fun ω => |Z ω|) ^ 2) ω ∂μ = Var[S; μ] := by
      rw [variance_eq_integral hSmem.aemeasurable]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp [hZ])
    rw [h2] at h1
    linarith
  calc ∫ ω, |∑ i ∈ T, (Y i ω - ∫ ω', Y i ω' ∂μ)| ∂μ = ∫ ω, |Z ω| ∂μ := by simp only [hZeq]
    _ ≤ Real.sqrt (B ^ 2 * (K * T.card)) := Real.le_sqrt_of_sq_le (hsq.trans hvar)
    _ = B * Real.sqrt (K * T.card) := by rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB0]

/-- Functions of disjoint sets of coordinates of a product law are independent,
§63.4 [ss:localize:4]. -/
theorem indep_coords {θ : Type*} [Fintype θ] {X : θ → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {f g : (∀ i, X i) → ℝ}
    (hf : Measurable f) (hg : Measurable g) {S T : Finset θ} (hST : Disjoint S T)
    (hfS : ∀ w w', (∀ i ∈ S, w i = w' i) → f w = f w')
    (hgT : ∀ w w', (∀ i ∈ T, w i = w' i) → g w = g w') :
    IndepFun f g (Measure.pi μ) := by
  classical
  have hne : ∀ i, Nonempty (X i) := fun i => nonempty_of_isProbabilityMeasure (μ i)
  let w₀ : ∀ i, X i := fun i => Classical.choice (hne i)
  -- the point equal to `v` on `U` and to the base point off `U`
  let ext : (U : Finset θ) → (∀ i : U, X i) → ∀ i, X i := fun U v i =>
    if h : i ∈ U then v ⟨i, h⟩ else w₀ i
  have hext : ∀ U : Finset θ, Measurable (ext U) := fun U => by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i ∈ U
    · simp only [ext, dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [ext, dite_eq_right h]
      exact measurable_const
  have hcoord : iIndepFun (fun (i : θ) (w : ∀ i, X i) => w i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h := (hcoord.indepFun_finset S T hST fun i => measurable_pi_apply i).comp
    (hf.comp (hext S)) (hg.comp (hext T))
  have h1 : (f ∘ ext S) ∘ (fun (w : ∀ i, X i) (i : S) => w i) = f := by
    funext w
    exact hfS _ _ fun i hi => by simp [ext, hi]
  have h2 : (g ∘ ext T) ∘ (fun (w : ∀ i, X i) (i : T) => w i) = g := by
    funext w
    exact hgT _ _ fun i hi => by simp [ext, hi]
  rwa [h1, h2] at h

/-- The number of integers `j < l` with `(s + j) % b = h` differs from `l / b` by less than one,
§63.4 [ss:localize:4]. -/
private theorem localVar_count {b h : ℕ} (hb : 0 < b) (hh : h < b) (s l : ℕ) :
    l ≤ b * ((Finset.range l).filter fun j => (s + j) % b = h).card + b ∧
      b * ((Finset.range l).filter fun j => (s + j) % b = h).card ≤ l + b := by
  set v : ℕ := h + (b - s % b) with hv
  have hsv : (s + v) % b = h := by
    have h1 : s + v = h + b * (s / b + 1) := by
      have h2 := Nat.mod_add_div s b
      have h3 := Nat.mod_lt s hb
      rw [hv, mul_add, mul_one]
      omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]
  have hiff : ∀ j, (s + j) % b = h ↔ j ≡ v [MOD b] := by
    intro j
    constructor
    · intro hj
      exact Nat.ModEq.add_left_cancel' s (show s + j ≡ s + v [MOD b] from hj.trans hsv.symm)
    · intro hj
      exact Eq.trans (Nat.ModEq.add_left s hj) hsv
  have hcard : ((Finset.range l).filter fun j => (s + j) % b = h).card =
      l / b + if v % b < l % b then 1 else 0 := by
    rw [← Nat.count_modEq_card l hb v, Nat.count_eq_card_filter_range]
    exact congrArg Finset.card (Finset.filter_congr fun j _ => hiff j)
  have h1 := Nat.mod_add_div l b
  have h2 := Nat.mod_lt l hb
  rw [hcard, mul_add]
  split_ifs <;> omega

/-- The number of centres of tiles in one direction of a cyclic arc of `l` sites,
§63.4 [ss:localize:4]. -/
private theorem localVar_arc {b m l : ℕ} [NeZero b] [NeZero m] (hl : l ≤ b * m)
    (a : ZMod (b * m)) :
    l ≤ b * (Finset.univ.filter fun c : ZMod m =>
          ∃ j ∈ Finset.range l, a + (j : ZMod (b * m)) = ((c.val * b + b / 2 : ℕ))).card + b ∧
      b * (Finset.univ.filter fun c : ZMod m =>
          ∃ j ∈ Finset.range l, a + (j : ZMod (b * m)) = ((c.val * b + b / 2 : ℕ))).card ≤
        l + b := by
  have hb : 0 < b := Nat.pos_of_neZero b
  have hh : b / 2 < b := Nat.div_lt_self hb one_lt_two
  set A := Finset.univ.filter fun c : ZMod m =>
    ∃ j ∈ Finset.range l, a + (j : ZMod (b * m)) = ((c.val * b + b / 2 : ℕ)) with hA
  set J := (Finset.range l).filter fun j => (a.val + j) % b = b / 2 with hJ
  set f : ZMod m → ZMod (b * m) := fun c => ((c.val * b + b / 2 : ℕ)) with hf
  have hfval : ∀ c : ZMod m, (f c).val = c.val * b + b / 2 := by
    intro c
    refine ZMod.val_natCast_of_lt ?_
    have h1 : c.val + 1 ≤ m := ZMod.val_lt c
    calc c.val * b + b / 2 < c.val * b + b := by omega
      _ = b * (c.val + 1) := by ring
      _ ≤ b * m := Nat.mul_le_mul_left b h1
  have hfinj : Function.Injective f := by
    intro c c' h
    have h1 := congrArg ZMod.val h
    rw [hfval, hfval] at h1
    exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_right hb (by omega))
  have hmod : ∀ j : ℕ, (a + (j : ZMod (b * m))).val % b = (a.val + j) % b := by
    intro j
    have h1 : a + (j : ZMod (b * m)) = ((a.val + j : ℕ) : ZMod (b * m)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_mul_right_mod]
  have himg : A.image f = J.image fun j : ℕ => a + (j : ZMod (b * m)) := by
    ext r
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨j, hj, hjc⟩ := (Finset.mem_filter.1 hc).2
      refine ⟨j, Finset.mem_filter.2 ⟨hj, ?_⟩, hjc⟩
      rw [← hmod, hjc]
      change (f c).val % b = b / 2
      rw [hfval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hh]
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      set r := a + (j : ZMod (b * m)) with hr
      have hrb : r.val % b = b / 2 := by rw [hr, hmod, hj2]
      have hq : r.val / b < m := Nat.div_lt_of_lt_mul (ZMod.val_lt r)
      have hfc : f ((r.val / b : ℕ) : ZMod m) = r := by
        apply ZMod.val_injective
        rw [hfval, ZMod.val_natCast_of_lt hq, ← hrb]
        exact Nat.div_add_mod' _ _
      exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj1, hfc.symm⟩, hfc⟩
  have hJinj : Set.InjOn (fun j : ℕ => a + (j : ZMod (b * m))) J := by
    intro i hi j hj h
    have hi' : i < b * m := (Finset.mem_range.1 (Finset.mem_filter.1 hi).1).trans_le hl
    have hj' : j < b * m := (Finset.mem_range.1 (Finset.mem_filter.1 hj).1).trans_le hl
    have h1 := congrArg ZMod.val (add_left_cancel h)
    rwa [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at h1
  have hcard : A.card = J.card := by
    rw [← Finset.card_image_of_injective A hfinj, himg, Finset.card_image_of_injOn hJinj]
  rw [hcard]
  exact localVar_count hb hh a.val l

open Classical in
/-- The number of centres of tiles of `b` units in a square of side `l ≥ b`,
§63.4 [ss:localize:4]. -/
theorem centres_card {b m : ℕ} [NeZero b] [NeZero m] {l : ℕ} (hb : b ≤ l) (hl : l ≤ b * m)
    (z : Site (b * m)) :
    |(b : ℝ) ^ 2 * ((Finset.univ.filter fun c : Site m =>
        unitCentre b m c ∈ boxSq (b * m) l z).card : ℝ) / (l : ℝ) ^ 2 - 1| ≤ 3 * (b : ℝ) / l := by
  set A : ZMod (b * m) → Finset (ZMod m) := fun a => Finset.univ.filter fun c : ZMod m =>
    ∃ j ∈ Finset.range l, a + (j : ZMod (b * m)) = ((c.val * b + b / 2 : ℕ)) with hA
  -- the count factorizes over the two directions
  have hprod : (Finset.univ.filter fun c : Site m => unitCentre b m c ∈ boxSq (b * m) l z) =
      A z.1 ×ˢ A z.2 := by
    ext c
    simp only [hA, boxSq, unitCentre, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, h1, h2⟩
      exact ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
    · rintro ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
      exact ⟨i, j, ⟨hi, hj⟩, h1, h2⟩
  have hb0 : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_neZero b
  have hl0 : (0 : ℝ) < l := lt_of_lt_of_le hb0 (by exact_mod_cast hb)
  have hd1 : (b : ℝ) / l ≤ 1 := (div_le_one hl0).2 (by exact_mod_cast hb)
  have hx : ∀ a, |(b : ℝ) * (A a).card / l - 1| ≤ (b : ℝ) / l := by
    intro a
    obtain ⟨h1, h2⟩ := localVar_arc hl a
    have h1' : (l : ℝ) ≤ b * (A a).card + b := by exact_mod_cast h1
    have h2' : (b : ℝ) * (A a).card ≤ l + b := by exact_mod_cast h2
    rw [div_sub_one hl0.ne', abs_div, abs_of_pos hl0]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  rw [hprod, Finset.card_product, Nat.cast_mul]
  set x : ℝ := (b : ℝ) * (A z.1).card / l - 1 with hx1
  set y : ℝ := (b : ℝ) * (A z.2).card / l - 1 with hy1
  have h : (b : ℝ) ^ 2 * ((A z.1).card * (A z.2).card) / (l : ℝ) ^ 2 - 1 = x + y + x * y := by
    rw [hx1, hy1]
    ring
  have hxy : |x * y| ≤ (b : ℝ) / l := by
    rw [abs_mul]
    exact (mul_le_mul (hx z.1) ((hx z.2).trans hd1) (abs_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  rw [h, mul_div_assoc]
  calc |x + y + x * y| ≤ |x| + |y| + |x * y| := abs_add_three _ _ _
    _ ≤ 3 * ((b : ℝ) / l) := by linarith [hx z.1, hx z.2]

end AndersonEdge
