module

public import AndersonEdge.Exposure.Fine
public import AndersonEdge.Exposure.PinTile
public import AndersonEdge.Exposure.Positive
public import AndersonEdge.Exposure.Transport
public import AndersonEdge.Packet.Adaptive
public import AndersonEdge.Removal.CentralShift
public import Mathlib.Probability.Kernel.Representation

/-!
# The adapted realization of the marked law

The flag and the changed field are chosen from a standard normal field before an independent
increment, §46.1 [sub:exposure-1]; (46.1) [eq:P35] and (46.2) [eq:P36] for every central shift law
of the class (47.2) [eq:P52].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge

open Chart Packet Exposure

/-- The joint law (46.1) [eq:P35] of the flag and of the field on presence and on absence. -/
def markLaw {b q : ℕ} (t : Tile b q) (s : TileScale) (ν : Measure ℝ) :
    Measure (Bool × TileField (b * q)) :=
  (Measure.dirac true).prod
      ((tileGauss (b * q)).withDensity fun x => ENNReal.ofReal s.p * t.F₁ x) +
    (Measure.dirac false).prod ((tileGauss (b * q)).withDensity (t.absent s ν))

/-- The law of the flag and of the final field when flag and changed field are chosen from a
standard normal field and a uniform coin, before the increment of length `step`. -/
def exposedLaw {P : ℕ} (step : ℝ) (mark : TileField P × ℝ → Bool)
    (move : TileField P → TileField P) : Measure (Bool × TileField P) :=
  (((tileGauss P).prod (volume.restrict (Set.Icc (0 : ℝ) 1))).prod (tileGauss P)).map
    fun w => (mark w.1, rotField step (move w.1.1) w.2)

/-- (46.1) [eq:P35] with error `ε` and (46.2) [eq:P36] with displacement `δ` at every input. -/
structure IsRealization {b q : ℕ} [NeZero b] [NeZero q] (t : Tile b q) (s : TileScale)
    (ν : Measure ℝ) (step δ ε : ℝ) (mark : TileField (b * q) × ℝ → Bool)
    (move : TileField (b * q) → TileField (b * q)) : Prop where
  /-- The flag is measurable. -/
  meas_mark : Measurable mark
  /-- The changed field is measurable. -/
  meas_move : Measurable move
  /-- The change is supported on the central square. -/
  supp : ∀ x, ∀ i ∉ tileSquare b q (4 * s.chartN), move x i = x i
  /-- The change is small at every input. -/
  small : ∀ x, vlen (move x - x) ≤ δ
  /-- The total variation error. -/
  law : ∀ A : Set (Bool × TileField (b * q)), MeasurableSet A →
    |(exposedLaw step mark move).real A - (markLaw t s ν).real A| ≤ ε

/-! ### Bounded functions, the semigroup and averages -/

section General

open Function

variable {S : Type} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
private theorem main_prob : IsProbabilityMeasure (stdGauss S) := by
  unfold stdGauss; infer_instance

attribute [local instance] main_prob

/-- The two notations for the product Gaussian law on a square. -/
private theorem main_gauss (P : ℕ) : tileGauss P = stdGauss (Fin P × Fin P) := by
  rw [tileGauss, stdGauss]

private theorem main_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)

omit [Fintype S] [DecidableEq S] in
private theorem main_meas_rot (t : ℝ) :
    Measurable fun w : (S → ℝ) × (S → ℝ) => rotField t w.1 w.2 := by
  unfold rotField; fun_prop

omit [DecidableEq S] in
/-- The semigroup is the mean over the independent increment. -/
private theorem main_semi_eq {f : (S → ℝ) → ℝ} (hf : Measurable f) (t : ℝ) (x : S → ℝ) :
    semi t f x = ∫ w, f (rotField t x w) ∂stdGauss S := by
  set σ := √(1 - Real.exp (-(2 * t))) with hσ
  have hmul : Measurable fun (w : S → ℝ) (i : S) => σ * w i := by fun_prop
  have h1 : (ProbabilityTheory.gaussianReal 0 1).map (fun y => σ * y) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-(2 * t))) / 1)) := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one, div_one]
    refine congrArg _ (NNReal.eq ?_)
    rw [NNReal.coe_mk, hσ, Real.sq_sqrt', Real.coe_toNNReal']
  have hmap : (stdGauss S).map (fun w i => σ * w i) = Measure.pi fun _ : S =>
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-(2 * t))) / 1)) := by
    unfold stdGauss
    rw [Measure.pi_map_pi (f := fun _ y => σ * y) (fun _ => by fun_prop)]
    simp_rw [h1]
  unfold semi Anderson2D.Sampling.ouSemigroup
  have mz : Measurable fun z : S → ℝ => f (Real.exp (-t) • x + z) := hf.comp (by fun_prop)
  rw [← hmap, integral_map hmul.aemeasurable mz.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun w => congrArg f (funext fun i => ?_))
  simp [rotField, hσ]

private theorem main_semi_meas {f : (S → ℝ) → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) : Measurable (semi t f) ∧ ∀ x, |semi t f x| ≤ B :=
  ⟨(semi_basic hf hf hB hB ht ht).1, (semi_basic hf hf hB hB ht ht).2.1⟩

omit [DecidableEq S] in
private theorem main_semi_nonneg {f : (S → ℝ) → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (t : ℝ) (x : S → ℝ) : 0 ≤ semi t f x := by
  rw [main_semi_eq hf]
  exact integral_nonneg fun w => h0 _

omit [DecidableEq S] in
/-- Linearity of the semigroup on bounded functions. -/
private theorem main_semi_lin {f g : (S → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B B' : ℝ} (hB : ∀ x, |f x| ≤ B) (hB' : ∀ x, |g x| ≤ B') (a b c t : ℝ) (x : S → ℝ) :
    semi t (fun y => a + b * f y + c * g y) x = a + b * semi t f x + c * semi t g x := by
  have hr : Measurable fun w : S → ℝ => rotField t x w :=
    (main_meas_rot t).comp measurable_prodMk_left
  have i1 : Integrable (fun w => f (rotField t x w)) (stdGauss S) :=
    main_int (hf.comp hr) fun w => hB _
  have i2 : Integrable (fun w => g (rotField t x w)) (stdGauss S) :=
    main_int (hg.comp hr) fun w => hB' _
  have i3 : Integrable (fun w => a + b * f (rotField t x w)) (stdGauss S) :=
    (integrable_const a).add (i1.const_mul b)
  rw [main_semi_eq (by fun_prop), main_semi_eq hf, main_semi_eq hg,
    integral_add i3 (i2.const_mul c), integral_add (integrable_const a) (i1.const_mul b),
    integral_const_mul, integral_const_mul]
  simp

private theorem main_interp_meas {f : (S → ℝ) → ℝ} (hf : Measurable f) {B A s : ℝ} {J : ℕ}
    (hB : ∀ x, |f x| ≤ B) (hA : ∑ j : Fin J, |nodeC J j| ≤ A) (hs : 0 ≤ s) :
    Measurable (interp J s f) ∧ ∀ x, |interp J s f x| ≤ A * B := by
  have h := fun j : Fin J => main_semi_meas hf hB (t := s * 2 ^ j.val) (by positivity)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨Finset.measurable_sum _ fun j _ => (h j).1.const_mul _, fun x => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hA hB0))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((h j).2 x) (abs_nonneg _)

omit [DecidableEq S] in
private theorem main_interp_sub {f g : (S → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) (hB' : ∀ x, |g x| ≤ B) (J : ℕ) (s : ℝ) (x : S → ℝ) :
    interp J s (fun y => f y - g y) x = interp J s f x - interp J s g x := by
  unfold Exposure.interp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := main_semi_lin hf hg hB hB' 0 1 (-1) (s * 2 ^ j.val) x
  have e : (fun y => 0 + 1 * f y + -1 * g y) = fun y => f y - g y := funext fun y => by ring
  rw [e] at h
  rw [h]
  ring

section Average

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
  {G : Ω × (S → ℝ) → ℝ} {B : ℝ}

omit [IsProbabilityMeasure κ] in
/-- The semigroup of a family is jointly measurable, with the same bound. -/
private theorem main_family_semi (hG : Measurable G) (hB : ∀ w, |G w| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun w : Ω × (S → ℝ) => semi t (fun y => G (w.1, y)) w.2) ∧
      ∀ w : Ω × (S → ℝ), |semi t (fun y => G (w.1, y)) w.2| ≤ B := by
  have hm : ∀ ω, Measurable fun y => G (ω, y) := fun ω => hG.comp measurable_prodMk_left
  refine ⟨?_, fun w => (main_semi_meas (hm w.1) (fun x => hB _) ht).2 _⟩
  have e : (fun w : Ω × (S → ℝ) => semi t (fun y => G (w.1, y)) w.2) = fun w =>
      ∫ v, G (w.1, rotField t w.2 v) ∂stdGauss S := funext fun w => main_semi_eq (hm w.1) t w.2
  rw [e]
  refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
    (f := fun (w : Ω × (S → ℝ)) v => G (w.1, rotField t w.2 v)) (Measurable.stronglyMeasurable ?_))
  exact hG.comp ((measurable_fst.comp measurable_fst).prodMk ((main_meas_rot t).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

omit [DecidableEq S] in
/-- The semigroup commutes with an average over parameters. -/
private theorem main_avg_semi (hG : Measurable G) (hB : ∀ w, |G w| ≤ B) (t : ℝ) (x : S → ℝ) :
    semi t (fun y => ∫ ω, G (ω, y) ∂κ) x = ∫ ω, semi t (fun y => G (ω, y)) x ∂κ := by
  have hF : Measurable fun y => ∫ ω, G (ω, y) ∂κ :=
    (StronglyMeasurable.integral_prod_right (f := fun y ω => G (ω, y))
      (hG.comp measurable_swap).stronglyMeasurable).measurable
  have hr : Measurable fun w : S → ℝ => rotField t x w :=
    (main_meas_rot t).comp measurable_prodMk_left
  rw [main_semi_eq hF, integral_integral_swap (f := fun v ω => G (ω, rotField t x v))
    (main_int (hG.comp (measurable_snd.prodMk (hr.comp measurable_fst))) fun w => hB _)]
  exact integral_congr_ae (ae_of_all _ fun ω =>
    (main_semi_eq (hG.comp measurable_prodMk_left) t x).symm)

omit [IsProbabilityMeasure κ] in
private theorem main_family_interp (hG : Measurable G) (hB : ∀ w, |G w| ≤ B) {A s : ℝ} {J : ℕ}
    (hA : ∑ j : Fin J, |nodeC J j| ≤ A) (hs : 0 ≤ s) :
    Measurable (fun w : Ω × (S → ℝ) => interp J s (fun y => G (w.1, y)) w.2) ∧
      ∀ w : Ω × (S → ℝ), |interp J s (fun y => G (w.1, y)) w.2| ≤ A * B :=
  ⟨Finset.measurable_sum _ fun j _ =>
      (main_family_semi hG hB (t := s * 2 ^ j.val) (by positivity)).1.const_mul _,
    fun w => (main_interp_meas (hG.comp measurable_prodMk_left) (fun x => hB _) hA hs).2 _⟩

/-- The interpolation commutes with an average over parameters. -/
private theorem main_avg_interp (hG : Measurable G) (hB : ∀ w, |G w| ≤ B) {s : ℝ} {J : ℕ}
    (hs : 0 ≤ s) (x : S → ℝ) :
    interp J s (fun y => ∫ ω, G (ω, y) ∂κ) x = ∫ ω, interp J s (fun y => G (ω, y)) x ∂κ := by
  unfold Exposure.interp
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ => by rw [main_avg_semi hG hB, integral_const_mul]
  · intro j _
    have h := main_family_semi hG hB (t := s * 2 ^ j.val) (by positivity)
    exact (main_int (h.1.comp measurable_prodMk_right) fun ω => h.2 (ω, x)).const_mul _

omit [DecidableEq S] in
/-- Jensen and Fubini: a function below the average of a nonnegative family is integrated by the
integrals of the family. -/
private theorem main_avg_le {N : Ω × (S → ℝ) → ℝ} (hN : Measurable N) (h0 : ∀ w, 0 ≤ N w)
    (hB : ∀ w, |N w| ≤ B) {a : (S → ℝ) → ℝ} (ha0 : ∀ x, 0 ≤ a x)
    (ha : ∀ x, a x ≤ ∫ ω, N (ω, x) ∂κ) {e : ℝ} (he : 0 ≤ e)
    (h : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (N (ω, x)) ∂stdGauss S ∂κ ≤ ENNReal.ofReal e) :
    ∫ x, a x ∂stdGauss S ≤ e := by
  have hi : Integrable N (κ.prod (stdGauss S)) := main_int hN hB
  calc ∫ x, a x ∂stdGauss S ≤ ∫ x, ∫ ω, N (ω, x) ∂κ ∂stdGauss S :=
        integral_mono_of_nonneg (ae_of_all _ ha0) hi.integral_prod_right (ae_of_all _ ha)
    _ = ∫ w, N w ∂κ.prod (stdGauss S) := (integral_prod_symm _ hi).symm
    _ = (∫⁻ w, ENNReal.ofReal (N w) ∂κ.prod (stdGauss S)).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hN.aestronglyMeasurable
    _ ≤ e := by
        rw [lintegral_prod _ hN.ennreal_ofReal.aemeasurable]
        exact ENNReal.toReal_le_of_le_ofReal he h

/-- The two bounds of (46.5) [eq:P39] pass to the average of a family. -/
private theorem main_avg_bounds (hG : Measurable G) (hB : ∀ w, |G w| ≤ B) {s e : ℝ} {J : ℕ}
    (hs : 0 ≤ s) (he : 0 ≤ e)
    (h1 : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal |semi s (interp J s fun y => G (ω, y)) x - G (ω, x)|
      ∂stdGauss S ∂κ ≤ ENNReal.ofReal e)
    (h2 : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (-interp J s (fun y => G (ω, y)) x)
      ∂stdGauss S ∂κ ≤ ENNReal.ofReal e) {F : (S → ℝ) → ℝ} (hF : F = fun x => ∫ ω, G (ω, x) ∂κ) :
    ∫ x, |semi s (interp J s F) x - F x| ∂stdGauss S ≤ e ∧
      ∫ x, max (-interp J s F x) 0 ∂stdGauss S ≤ e := by
  obtain ⟨m1, b1⟩ := main_family_interp hG hB (le_refl (∑ j : Fin J, |nodeC J j|)) hs
  obtain ⟨m2, b2⟩ := main_family_semi m1 b1 hs
  have hI : interp J s F = fun x => ∫ ω, interp J s (fun y => G (ω, y)) x ∂κ := by
    rw [hF]; exact funext fun x => main_avg_interp hG hB hs x
  constructor
  · refine main_avg_le (κ := κ) (B := (∑ j : Fin J, |nodeC J j|) * B + B)
      (N := fun w => |semi s (interp J s fun y => G (w.1, y)) w.2 - G w|)
      (measurable_norm.comp (m2.sub hG)) (fun w => abs_nonneg _) (fun w => ?_)
      (fun x => abs_nonneg _) (fun x => ?_) he h1
    · rw [abs_abs]
      exact (abs_sub _ _).trans (add_le_add (b2 w) (hB w))
    · have e1 : semi s (interp J s F) x - F x =
          ∫ ω, (semi s (interp J s fun y => G (ω, y)) x - G (ω, x)) ∂κ := by
        have j1 : Integrable (fun ω => semi s (interp J s fun y => G (ω, y)) x) κ :=
          main_int (m2.comp measurable_prodMk_right) fun ω => b2 (ω, x)
        have j2 : Integrable (fun ω => G (ω, x)) κ :=
          main_int (hG.comp measurable_prodMk_right) fun ω => hB _
        rw [integral_sub j1 j2, hI,
          main_avg_semi (G := fun w => interp J s (fun y => G (w.1, y)) w.2) m1 b1, hF]
      rw [e1]
      exact abs_integral_le_integral_abs
  · refine main_avg_le (κ := κ) (B := (∑ j : Fin J, |nodeC J j|) * B)
      (N := fun w => max (-interp J s (fun y => G (w.1, y)) w.2) 0)
      (m1.neg.max measurable_const) (fun w => le_max_right _ _) (fun w => ?_)
      (fun x => le_max_right _ _) (fun x => ?_) he (by simpa [ENNReal.ofReal_max] using h2)
    · rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((neg_le_abs _).trans (b1 w)) ((abs_nonneg _).trans (b1 w))
    · have i1 : Integrable (fun ω => interp J s (fun y => G (ω, y)) x) κ :=
        main_int (m1.comp measurable_prodMk_right) fun ω => b1 (ω, x)
      refine max_le ?_ (integral_nonneg fun ω => le_max_right _ _)
      rw [hI, ← integral_neg]
      exact integral_mono i1.neg (i1.neg.sup (integrable_const 0)) fun ω => le_max_left _ _

end Average

/-- Reversibility: the increment of a point of density `g` has density `P_t g`. -/
private theorem main_reverse {g : (S → ℝ) → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x, 0 ≤ g x ∧ g x ≤ B) {t : ℝ} (ht : 0 ≤ t) {A : Set (S → ℝ)} (hA : MeasurableSet A) :
    ∫⁻ z, ENNReal.ofReal (g z) * stdGauss S {w | rotField t z w ∈ A} ∂stdGauss S =
      (stdGauss S).withDensity (fun x => ENNReal.ofReal (semi t g x)) A := by
  set f : (S → ℝ) → ℝ := A.indicator fun _ => 1 with hf
  have mf : Measurable f := measurable_const.indicator hA
  have f0 : ∀ x, 0 ≤ f x := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have f1 : ∀ x, |f x| ≤ max B 1 := fun x => by
    rw [abs_of_nonneg (f0 x)]
    exact (Set.indicator_le_self' (fun _ _ => zero_le_one) x).trans (le_max_right _ _)
  have g1 : ∀ x, |g x| ≤ max B 1 := fun x => by
    rw [abs_of_nonneg (hB x).1]; exact (hB x).2.trans (le_max_left _ _)
  have e1 : ∀ z, stdGauss S {w | rotField t z w ∈ A} = ENNReal.ofReal (semi t f z) := fun z => by
    have hm : MeasurableSet {w | rotField t z w ∈ A} :=
      ((main_meas_rot t).comp measurable_prodMk_left) hA
    have e : (fun w => f (rotField t z w)) = {w | rotField t z w ∈ A}.indicator fun _ => 1 := rfl
    rw [main_semi_eq mf, e, integral_indicator_const _ hm, smul_eq_mul, mul_one,
      ofReal_measureReal]
  obtain ⟨m1, b1⟩ := main_semi_meas mf f1 ht
  obtain ⟨m2, b2⟩ := main_semi_meas hg g1 ht
  have hBB : ∀ {h k : (S → ℝ) → ℝ}, (∀ x, |h x| ≤ max B 1) → (∀ x, |k x| ≤ max B 1) →
      ∀ x, |h x * k x| ≤ max B 1 * max B 1 := fun hh hk x => by
    rw [abs_mul]
    exact mul_le_mul (hh x) (hk x) (abs_nonneg _) ((abs_nonneg _).trans (hh x))
  have e2 : ∀ x, A.indicator (fun x => ENNReal.ofReal (semi t g x)) x =
      ENNReal.ofReal (semi t g x * f x) := fun x => by
    by_cases hx : x ∈ A <;> simp [hf, hx]
  have i1 : Integrable (fun x => semi t g x * f x) (stdGauss S) :=
    main_int (m2.mul mf) (hBB b2 f1)
  have i2 : Integrable (fun x => g x * semi t f x) (stdGauss S) :=
    main_int (hg.mul m1) (hBB g1 b1)
  rw [withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_congr e2,
    ← ofReal_integral_eq_lintegral_ofReal i1
      (ae_of_all _ fun x => mul_nonneg (main_semi_nonneg hg (fun x => (hB x).1) t x) (f0 x)),
    (semi_basic hg mf g1 f1 ht ht).2.2.2.1,
    ofReal_integral_eq_lintegral_ofReal i2
      (ae_of_all _ fun x => mul_nonneg (hB x).1 (main_semi_nonneg mf f0 t x))]
  exact lintegral_congr fun z => by rw [e1, ENNReal.ofReal_mul (hB z).1]

omit [DecidableEq S] in
/-- A law of a flag and a field, by its two densities. -/
private theorem main_real_pair {f h : (S → ℝ) → ℝ} (hf : Measurable f) (hh : Measurable h)
    {B : ℝ} (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hB' : ∀ x, 0 ≤ h x ∧ h x ≤ B)
    {A : Set (Bool × (S → ℝ))} (hA : MeasurableSet A) :
    ((Measure.dirac true).prod ((stdGauss S).withDensity fun x => ENNReal.ofReal (f x)) +
      (Measure.dirac false).prod ((stdGauss S).withDensity fun x => ENNReal.ofReal (h x))).real A =
      ∫ x in Prod.mk true ⁻¹' A, f x ∂stdGauss S + ∫ x in Prod.mk false ⁻¹' A, h x ∂stdGauss S := by
  have key : ∀ (b : Bool) {k : (S → ℝ) → ℝ}, Measurable k → (∀ x, 0 ≤ k x ∧ k x ≤ B) →
      ((Measure.dirac b).prod ((stdGauss S).withDensity fun x => ENNReal.ofReal (k x))) A =
        ENNReal.ofReal (∫ x in Prod.mk b ⁻¹' A, k x ∂stdGauss S) := fun b k hk h0 => by
    have hs : MeasurableSet (Prod.mk b ⁻¹' A) := measurable_prodMk_left hA
    have hi : Integrable k (stdGauss S) :=
      main_int hk (B := B) fun x => by rw [abs_of_nonneg (h0 x).1]; exact (h0 x).2
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hA, withDensity_apply _ hs,
      ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ fun x => (h0 x).1)]
  have n1 : 0 ≤ ∫ x in Prod.mk true ⁻¹' A, f x ∂stdGauss S := integral_nonneg fun x => (hB x).1
  have n2 : 0 ≤ ∫ x in Prod.mk false ⁻¹' A, h x ∂stdGauss S := integral_nonneg fun x => (hB' x).1
  rw [measureReal_def, add_apply, key true hf hB, key false hh hB',
    ← ENNReal.ofReal_add n1 n2, ENNReal.toReal_ofReal (add_nonneg n1 n2)]

omit [DecidableEq S] in
/-- The total variation distance of two such laws. -/
private theorem main_tv {f f' h h' : (S → ℝ) → ℝ} (hf : Measurable f) (hf' : Measurable f')
    (hh : Measurable h) (hh' : Measurable h') {B : ℝ} (bf : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (bf' : ∀ x, 0 ≤ f' x ∧ f' x ≤ B) (bh : ∀ x, 0 ≤ h x ∧ h x ≤ B)
    (bh' : ∀ x, 0 ≤ h' x ∧ h' x ≤ B) {A : Set (Bool × (S → ℝ))} (hA : MeasurableSet A) :
    |((Measure.dirac true).prod ((stdGauss S).withDensity fun x => ENNReal.ofReal (f x)) +
        (Measure.dirac false).prod
          ((stdGauss S).withDensity fun x => ENNReal.ofReal (h x))).real A -
      ((Measure.dirac true).prod ((stdGauss S).withDensity fun x => ENNReal.ofReal (f' x)) +
        (Measure.dirac false).prod
          ((stdGauss S).withDensity fun x => ENNReal.ofReal (h' x))).real A| ≤
      ∫ x, |f x - f' x| ∂stdGauss S + ∫ x, |h x - h' x| ∂stdGauss S := by
  have hi : ∀ {k : (S → ℝ) → ℝ}, Measurable k → (∀ x, 0 ≤ k x ∧ k x ≤ B) →
      Integrable k (stdGauss S) := fun hk h0 =>
    main_int hk (B := B) fun x => by rw [abs_of_nonneg (h0 x).1]; exact (h0 x).2
  have key : ∀ {k k' : (S → ℝ) → ℝ} (D : Set (S → ℝ)), Integrable k (stdGauss S) →
      Integrable k' (stdGauss S) →
      |∫ x in D, k x ∂stdGauss S - ∫ x in D, k' x ∂stdGauss S| ≤
        ∫ x, |k x - k' x| ∂stdGauss S := fun D hk hk' => by
    rw [← integral_sub hk.integrableOn hk'.integrableOn]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_le_integral (hk.sub hk').abs (ae_of_all _ fun x => abs_nonneg _))
  rw [main_real_pair hf hh bf bh hA, main_real_pair hf' hh' bf' bh' hA, add_sub_add_comm]
  exact (abs_add_le _ _).trans
    (add_le_add (key _ (hi hf bf) (hi hf' bf')) (key _ (hi hh bh) (hi hh' bh')))

end General

/-! ### The selection of the flag -/

/-- A uniform coin below the threshold `G/W`. -/
private theorem main_coin {G W : ℝ} (hW : 0 < W) (hG : 0 ≤ G) (hGW : G ≤ W) (a b : ℝ≥0∞) :
    ENNReal.ofReal W * ∫⁻ c in Set.Icc (0 : ℝ) 1, (if c * W < G then a else b) =
      ENNReal.ofReal G * a + ENNReal.ofReal (W - G) * b := by
  have hq0 : 0 ≤ G / W := by positivity
  have hq1 : G / W ≤ 1 := (div_le_one hW).2 hGW
  have e : (fun c : ℝ => if c * W < G then a else b) = fun c =>
      (Set.Iio (G / W)).indicator (fun _ => a) c + (Set.Ici (G / W)).indicator (fun _ => b) c := by
    funext c
    by_cases hc : c < G / W
    · rw [ite_eq_left ((lt_div_iff₀ hW).1 hc), Set.indicator_of_mem (Set.mem_Iio.2 hc),
        Set.indicator_of_notMem (by simpa using hc), add_zero]
    · rw [ite_eq_right fun h => hc ((lt_div_iff₀ hW).2 h),
        Set.indicator_of_notMem (by simpa using hc),
        Set.indicator_of_mem (by simpa using hc), zero_add]
  have e1 : Set.Iio (G / W) ∩ Set.Icc 0 1 = Set.Ico 0 (G / W) := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hq1⟩⟩
  have e2 : Set.Ici (G / W) ∩ Set.Icc 0 1 = Set.Icc (G / W) 1 := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hq0.trans h.1, h.2⟩⟩
  rw [e, lintegral_add_left (measurable_const.indicator measurableSet_Iio),
    lintegral_indicator_const measurableSet_Iio, lintegral_indicator_const measurableSet_Ici,
    Measure.restrict_apply measurableSet_Iio, Measure.restrict_apply measurableSet_Ici, e1, e2,
    Real.volume_Ico, Real.volume_Icc, sub_zero, mul_add, mul_left_comm, mul_left_comm _ b,
    ← ENNReal.ofReal_mul hW.le, ← ENNReal.ofReal_mul hW.le, mul_sub, mul_one,
    mul_div_cancel₀ _ hW.ne', mul_comm a, mul_comm b]

/-- The selection of the flag at the transported point, end of §46.4 [sub:exposure-4]: if `Φ`
carries the Gaussian law to the density `W₀` and `0 ≤ g ≤ W₀`, the flag of conditional probability
`g/W₀` at `Φ(x)` gives, after the increment, the densities `P_s g` and `P_s (W₀ - g)`. -/
theorem selection_law {P : ℕ} {W₀ g : TileField P → ℝ} (hW : Measurable W₀) (hg : Measurable g)
    (hW₀ : ∀ x, 1 / 2 ≤ W₀ x ∧ W₀ x ≤ 3 / 2) (hg₀ : ∀ x, 0 ≤ g x ∧ g x ≤ W₀ x)
    {Φ : TileField P → TileField P} (hΦ : Measurable Φ)
    (hlaw : (tileGauss P).map Φ = (tileGauss P).withDensity fun x => ENNReal.ofReal (W₀ x))
    {step : ℝ} (hs : 0 ≤ step) :
    ∃ mark : TileField P × ℝ → Bool, Measurable mark ∧ exposedLaw step mark Φ =
      (Measure.dirac true).prod
          ((tileGauss P).withDensity fun x => ENNReal.ofReal (semi step g x)) +
        (Measure.dirac false).prod
          ((tileGauss P).withDensity fun x => ENNReal.ofReal (semi step (fun z => W₀ z - g z) x)) :=
  by
  have := main_prob (S := Fin P × Fin P)
  rw [main_gauss] at hlaw ⊢
  set γ := stdGauss (Fin P × Fin P) with hγ
  set mark : TileField P × ℝ → Bool :=
    fun w => if w.2 * W₀ (Φ w.1) < g (Φ w.1) then true else false with hmark
  have mm : Measurable mark := Measurable.ite
    (measurableSet_lt (measurable_snd.mul (hW.comp (hΦ.comp measurable_fst)))
      (hg.comp (hΦ.comp measurable_fst))) measurable_const measurable_const
  refine ⟨mark, mm, Measure.ext fun A hA => ?_⟩
  -- the probability of the final point, given the flag and the changed field
  set h : Bool → TileField P → ℝ≥0∞ := fun b z => γ {w | (b, rotField step z w) ∈ A} with hh
  have hAb : ∀ b, MeasurableSet (Prod.mk b ⁻¹' A : Set (TileField P)) :=
    fun b => measurable_prodMk_left hA
  have mh : ∀ b, Measurable (h b) := fun b =>
    measurable_measure_prodMk_left ((main_meas_rot step) (hAb b))
  have mE : Measurable fun w : (TileField P × ℝ) × TileField P =>
      (mark w.1, rotField step (Φ w.1.1) w.2) :=
    (mm.comp measurable_fst).prodMk ((main_meas_rot step).comp
      ((hΦ.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
  have mI : ∀ z, ENNReal.ofReal (W₀ z) *
      ∫⁻ c in Set.Icc (0 : ℝ) 1, (if c * W₀ z < g z then h true z else h false z) =
        ENNReal.ofReal (g z) * h true z + ENNReal.ofReal (W₀ z - g z) * h false z := fun z =>
    main_coin (by linarith [(hW₀ z).1]) (hg₀ z).1 (hg₀ z).2 _ _
  have mK : Measurable fun w : TileField P × ℝ =>
      if w.2 * W₀ w.1 < g w.1 then h true w.1 else h false w.1 := Measurable.ite
    (measurableSet_lt (measurable_snd.mul (hW.comp measurable_fst)) (hg.comp measurable_fst))
    ((mh true).comp measurable_fst) ((mh false).comp measurable_fst)
  have mL : Measurable fun z => ∫⁻ c in Set.Icc (0 : ℝ) 1,
      (if c * W₀ z < g z then h true z else h false z) := mK.lintegral_prod_right'
  have lhs : exposedLaw step mark Φ A = ∫⁻ z, ENNReal.ofReal (g z) * h true z ∂γ +
      ∫⁻ z, ENNReal.ofReal (W₀ z - g z) * h false z ∂γ := by
    rw [exposedLaw, main_gauss, ← hγ, Measure.map_apply mE hA, Measure.prod_apply (mE hA)]
    have e1 : ∀ w : TileField P × ℝ, γ (Prod.mk w ⁻¹' ((fun w : (TileField P × ℝ) × TileField P =>
        (mark w.1, rotField step (Φ w.1.1) w.2)) ⁻¹' A)) =
          if w.2 * W₀ (Φ w.1) < g (Φ w.1) then h true (Φ w.1) else h false (Φ w.1) := fun w => by
      have e0 : γ (Prod.mk w ⁻¹' ((fun w : (TileField P × ℝ) × TileField P =>
        (mark w.1, rotField step (Φ w.1.1) w.2)) ⁻¹' A)) = h (mark w) (Φ w.1) := by
          simp only [hh, Set.preimage]
          rfl
      rw [e0, hmark]
      dsimp only
      split_ifs <;> rfl
    have mK' : Measurable fun w : TileField P × ℝ =>
        if w.2 * W₀ (Φ w.1) < g (Φ w.1) then h true (Φ w.1) else h false (Φ w.1) :=
      mK.comp ((hΦ.comp measurable_fst).prodMk measurable_snd)
    rw [lintegral_congr e1, lintegral_prod _ mK'.aemeasurable,
      ← lintegral_map (f := fun z => ∫⁻ c in Set.Icc (0 : ℝ) 1,
        (if c * W₀ z < g z then h true z else h false z)) mL hΦ, hlaw,
      lintegral_withDensity_eq_lintegral_mul _ hW.ennreal_ofReal mL,
      ← lintegral_add_left (f := fun z => ENNReal.ofReal (g z) * h true z)
        (hg.ennreal_ofReal.mul (mh true))]
    exact lintegral_congr mI
  have r1 := main_reverse hg (fun x => ⟨(hg₀ x).1, (hg₀ x).2.trans (hW₀ x).2⟩) hs (hAb true)
  have r2 := main_reverse (hW.sub hg) (B := 3 / 2) (fun x => ⟨sub_nonneg.2 (hg₀ x).2,
    by simp only [Pi.sub_apply]; linarith [(hg₀ x).1, (hW₀ x).2]⟩) hs (hAb false)
  rw [lhs, add_apply, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left hA, Measure.map_apply measurable_prodMk_left hA]
  exact congrArg₂ (· + ·) r1 r2

/-! ### The output densities of a tile with pins -/

section Pinned

open Filter Topology

attribute [local instance] main_prob

/-- The angle of the smoothing. -/
private theorem main_angle {t : ℝ} (ht : 0 ≤ t) : Real.arccos (Real.exp (-t)) ^ 2 ≤ 8 * t := by
  set θ := Real.arccos (Real.exp (-t)) with hθ
  have h1 : Real.cos θ = Real.exp (-t) := Real.cos_arccos
    (by linarith [Real.exp_pos (-t)]) (Real.exp_le_one_iff.2 (by linarith))
  have h2 : Real.cos θ ≤ 1 - 2 / Real.pi ^ 2 * θ ^ 2 := Real.cos_le_one_sub_mul_cos_sq
    (by rw [abs_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _)
  have h3 := Real.add_one_le_exp (-t)
  have h4 : 2 / Real.pi ^ 2 * θ ^ 2 ≤ t := by linarith
  have hπ := Real.pi_pos
  have h5 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h4
  nlinarith [mul_le_mul_of_nonneg_left h5 ht]

/-- `arccos (e^{-r}) ≤ u^{-2C₁}` for large `u`, with `r = e^{-u^{0.4}}`. -/
private theorem main_ev_angle (C₁ : ℝ) : ∀ᶠ u : ℝ in atTop,
    Real.arccos (Real.exp (-expR u)) ≤ (u ^ (-C₁)) ^ 2 := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * C₁) 1 one_pos).comp
    (tendsto_rpow_atTop (show (0 : ℝ) < 0.4 by norm_num))
  filter_upwards [h1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)),
    eventually_gt_atTop 0] with u hu hu0
  have e1 : (u ^ (0.4 : ℝ)) ^ (10 * C₁) = u ^ (4 * C₁) := by
    rw [← Real.rpow_mul hu0.le]; ring_nf
  have e2 : ((u ^ (-C₁)) ^ 2) ^ 2 = (u ^ (4 * C₁))⁻¹ := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_neg hu0.le]
    push_cast
    ring_nf
  have h2 : expR u * u ^ (4 * C₁) ≤ 1 / 8 := by
    simp only [Function.comp_apply, e1, neg_mul, one_mul] at hu
    rw [expR, mul_comm]
    exact hu
  have h3 : 0 < u ^ (4 * C₁) := Real.rpow_pos_of_pos hu0 _
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  refine (main_angle (Real.exp_pos _).le).trans ?_
  rw [e2, ← one_div, le_div_iff₀ h3]
  unfold expR at h2
  linarith

/-- The families of §46.2 [sub:exposure-2] at every admissible parameter, and the bounds of the
output densities at every parameter. -/
private theorem main_circle (C₁ : ℝ) (hC₁ : 0 < C₁) : ∃ u₀ : ℝ, ∀ (P : ℕ) [NeZero P]
    (s : TileScale) (D' a' c Cn W : ℝ) (p : PinTile P 1), u₀ ≤ s.v →
    IsPinned s D' a' c C₁ Cn W p →
    (∀ k : (p.J → ℝ) × ℝ, (∀ j, |k.1 j| ≤ 1) → |k.2| ≤ s.R → ∃ f 𝒷 Lf η,
      IsCircle s.v C₁ (expR s.v) (Real.exp (s.v ^ (0.85 : ℝ))) p.skLaw f (p.out k) 𝒷 Lf η) ∧
    (Measurable fun w : ((p.J → ℝ) × ℝ) × (p.Sk × TileField (P * 1)) =>
      p.out w.1 w.2.1 w.2.2) ∧
    ∀ k ℓ x, 0 ≤ p.out k ℓ x ∧ p.out k ℓ x ≤ 3 * Real.exp (s.v ^ (0.85 : ℝ)) := by
  obtain ⟨u₁, h1⟩ := circle_rep C₁ hC₁
  obtain ⟨u₂, h2⟩ := eventually_atTop.1 (main_ev_angle C₁)
  refine ⟨max u₁ u₂, fun P _ s D' a' c Cn W p hu hp => ?_⟩
  have := hp.borel
  obtain ⟨q, Dom, Ret, T, DomC, Ψ, Λ, hR⟩ := hp.circles
  have key := h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ((le_max_left _ _).trans hu)
    (Real.exp_pos _) (h2 _ ((le_max_right _ _).trans hu)) le_rfl hR
  refine ⟨fun k k1 k2 => ?_, hR.meas_out, fun k ℓ x => ?_⟩
  · obtain ⟨𝒷, Lf, η, h⟩ := key k ⟨k1, k2⟩
    exact ⟨_, 𝒷, Lf, η, h⟩
  · by_cases hk : k ∈ {k : (p.J → ℝ) × ℝ | (∀ j, |k.1 j| ≤ 1) ∧ |k.2| ≤ s.R}
    · obtain ⟨𝒷, Lf, η, h⟩ := key k hk
      exact h.out_le ℓ x
    · rw [hR.out_off k ℓ x fun h => absurd h hk]
      exact ⟨le_rfl, by positivity⟩

private theorem main_cube (J : Type) [Fintype J] : ∀ᵐ θ ∂cubeLaw J, ∀ j, |θ j| ≤ 1 := by
  refine ae_all_iff.2 fun j => ?_
  have h1 : ∀ᵐ x ∂jitter, |x| ≤ 1 := by
    unfold jitter
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact abs_le.2 hx
  have : IsFiniteMeasure jitter := ⟨by
    rw [jitter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  exact (Measure.quasiMeasurePreserving_eval (fun _ : J => jitter) j).ae h1

variable {P : ℕ} {p : PinTile P 1} {Λ₀ : ℝ}

/-- The output density at a central shift, integrated over the labels and the pins. -/
def main_shift (p : PinTile P 1) (y : ℝ) (x : TileField (P * 1)) : ℝ :=
  ∫ ℓ, p.out (ℓ.2, y) ℓ.1 x ∂p.skLaw.prod (cubeLaw p.J)

private theorem main_shift_meas
    (hm : Measurable fun w : ((p.J → ℝ) × ℝ) × (p.Sk × TileField (P * 1)) => p.out w.1 w.2.1 w.2.2)
    (hs : IsProbabilityMeasure p.skLaw) :
    Measurable fun w : ℝ × TileField (P * 1) => main_shift p w.1 w.2 := by
  have h : Measurable fun w : (ℝ × TileField (P * 1)) × (p.Sk × (p.J → ℝ)) =>
      p.out (w.2.2, w.1.1) w.2.1 w.1.2 :=
    hm.comp (f := fun w : (ℝ × TileField (P * 1)) × (p.Sk × (p.J → ℝ)) =>
      ((w.2.2, w.1.1), (w.2.1, w.1.2))) (by fun_prop)
  exact (StronglyMeasurable.integral_prod_right
    (f := fun (w : ℝ × TileField (P * 1)) (ℓ : p.Sk × (p.J → ℝ)) => p.out (ℓ.2, w.1) ℓ.1 w.2)
    h.stronglyMeasurable).measurable

private theorem main_shift_le (hs : IsProbabilityMeasure p.skLaw)
    (hb : ∀ k ℓ x, 0 ≤ p.out k ℓ x ∧ p.out k ℓ x ≤ Λ₀) (y : ℝ) (x : TileField (P * 1)) :
    0 ≤ main_shift p y x ∧ main_shift p y x ≤ Λ₀ := by
  refine ⟨integral_nonneg fun _ => (hb _ _ _).1, ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => (hb _ _ _).1) (integrable_const Λ₀)
    (ae_of_all _ fun _ => (hb _ _ _).2)).trans_eq (by simp)

/-- `F_c` is the average over the central shift. -/
private theorem main_Fc (hs : IsProbabilityMeasure p.skLaw)
    (hm : Measurable fun w : ((p.J → ℝ) × ℝ) × (p.Sk × TileField (P * 1)) => p.out w.1 w.2.1 w.2.2)
    (hb : ∀ k ℓ x, 0 ≤ p.out k ℓ x ∧ p.out k ℓ x ≤ Λ₀) {ν : Measure ℝ}
    (hν : IsProbabilityMeasure ν) (x : TileField (P * 1)) :
    p.toTile.Fc ν x = ENNReal.ofReal (∫ y, main_shift p y x ∂ν) := by
  have h0 := main_shift_le hs hb
  have hi : Integrable (fun y => main_shift p y x) ν :=
    main_int (B := Λ₀) ((main_shift_meas hm hs).comp measurable_prodMk_right)
      fun y => by rw [abs_of_nonneg (h0 y x).1]; exact (h0 y x).2
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => (h0 y x).1)]
  exact lintegral_congr fun y => by rw [PinTile.toTile, main_shift]

/-- `F₁` is the output density at the shift zero. -/
private theorem main_F₁ (hs : IsProbabilityMeasure p.skLaw)
    (hm : Measurable fun w : ((p.J → ℝ) × ℝ) × (p.Sk × TileField (P * 1)) => p.out w.1 w.2.1 w.2.2)
    (hb : ∀ k ℓ x, 0 ≤ p.out k ℓ x ∧ p.out k ℓ x ≤ Λ₀) (x : TileField (P * 1)) :
    p.toTile.F₁ x = ENNReal.ofReal (main_shift p 0 x) := by
  have hm' : Measurable fun ℓ : p.Sk × (p.J → ℝ) => p.out (ℓ.2, 0) ℓ.1 x :=
    hm.comp (f := fun ℓ : p.Sk × (p.J → ℝ) => ((ℓ.2, 0), (ℓ.1, x))) (by fun_prop)
  rw [main_shift, ofReal_integral_eq_lintegral_ofReal
    (main_int (B := Λ₀) hm' fun ℓ => by rw [abs_of_nonneg (hb _ _ _).1]; exact (hb _ _ _).2)
    (ae_of_all _ fun ℓ => (hb _ _ _).1)]
  exact lintegral_congr fun ℓ => by simp only [PinTile.toTile]

/-- An average over the shift, the labels and the pins is bounded by the averages over the labels
at the admissible parameters. -/
private theorem main_param (hs : IsProbabilityMeasure p.skLaw) {ν : Measure ℝ}
    (hν : IsProbabilityMeasure ν) {R : ℝ} (hR : ∀ᵐ y ∂ν, |y| ≤ R)
    {N : ℝ × (p.Sk × (p.J → ℝ)) → ℝ≥0∞} (hN : Measurable N) {e : ℝ≥0∞}
    (h : ∀ y θ, |y| ≤ R → (∀ j, |θ j| ≤ 1) → ∫⁻ ℓ, N (y, (ℓ, θ)) ∂p.skLaw ≤ e) :
    ∫⁻ ω, N ω ∂ν.prod (p.skLaw.prod (cubeLaw p.J)) ≤ e := by
  rw [lintegral_prod _ hN.aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => e) (hR.mono fun y hy => ?_)).trans_eq (by simp)
  have hNy : Measurable fun z : p.Sk × (p.J → ℝ) => N (y, z) := hN.comp measurable_prodMk_left
  rw [lintegral_prod_symm _ hNy.aemeasurable]
  exact (lintegral_mono_ae (g := fun _ => e)
    ((main_cube p.J).mono fun θ hθ => h y θ hy hθ)).trans_eq (by simp)

/-- (46.5) [eq:P39] for the output densities of a tile with pins, integrated over the labels, the
pins and the central shift. -/
theorem pinned_interp (C₁ De : ℝ) (hC₁ : 0 < C₁) (hDe : 0 < De) : ∃ u₀ : ℝ, ∀ (P : ℕ) [NeZero P]
    (s : TileScale) (D' a' c Cn W : ℝ) (p : PinTile P 1), u₀ ≤ s.v →
    IsPinned s D' a' c C₁ Cn W p → ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
    (∀ᵐ y ∂ν, |y| ≤ s.R) → ∀ F : TileField (P * 1) → ℝ,
      F = (fun x => (p.toTile.F₁ x).toReal) ∨ F = (fun x => (p.toTile.Fc ν x).toReal) →
      ∫ x, |semi (expS s.v) (interp (expJ De s.v) (expS s.v) F) x - F x| ∂tileGauss (P * 1) +
        ∫ x, max (-interp (expJ De s.v) (expS s.v) F x) 0 ∂tileGauss (P * 1) ≤
      Real.exp (-(2 * (De + 1) * expP s.v)) := by
  obtain ⟨u₁, h1⟩ := main_circle C₁ hC₁
  obtain ⟨u₂, h2⟩ := interp_accuracy C₁ De hC₁ hDe
  obtain ⟨u₃, h3⟩ := interp_negative C₁ De hC₁ hDe
  obtain ⟨C₄, u₄, -, h4⟩ := exposure_scales De hDe
  refine ⟨max (max u₁ u₂) (max u₃ u₄), fun P _ s D' a' c Cn W p hu hp => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu1, hu2⟩, hu3, hu4⟩ := hu
  obtain ⟨hC, hm, hb⟩ := h1 P s D' a' c Cn W p hu1 hp
  have hs0 : 0 ≤ expS s.v := (h4 _ hu4).1.le
  have hsk := hp.prior
  set e := Real.exp (-(2 * (De + 1) * expP s.v)) with he
  -- the bound for one law of the shift
  have main : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∀ᵐ y ∂μ, |y| ≤ s.R) →
      ∀ F : TileField (P * 1) → ℝ, F = (fun x => ∫ y, main_shift p y x ∂μ) →
      ∫ x, |semi (expS s.v) (interp (expJ De s.v) (expS s.v) F) x - F x| ∂tileGauss (P * 1) +
          ∫ x, max (-interp (expJ De s.v) (expS s.v) F x) 0 ∂tileGauss (P * 1) ≤ e := by
    intro μ hμ hR F hF
    set G : (ℝ × (p.Sk × (p.J → ℝ))) × TileField (P * 1) → ℝ :=
      fun w => p.out (w.1.2.2, w.1.1) w.1.2.1 w.2 with hG
    have mG : Measurable G := hm.comp
      (f := fun w : (ℝ × (p.Sk × (p.J → ℝ))) × TileField (P * 1) =>
        ((w.1.2.2, w.1.1), (w.1.2.1, w.2))) (by fun_prop)
    have bG : ∀ w, |G w| ≤ 3 * Real.exp (s.v ^ (0.85 : ℝ)) := fun w => by
      rw [abs_of_nonneg (hb _ _ _).1]; exact (hb _ _ _).2
    obtain ⟨m1, b1⟩ := main_family_interp mG bG
      (le_refl (∑ j : Fin (expJ De s.v), |nodeC (expJ De s.v) j|)) hs0
    obtain ⟨m2, -⟩ := main_family_semi m1 b1 hs0
    have k1 := main_param (N := fun ω => ∫⁻ x, ENNReal.ofReal
        |semi (expS s.v) (interp (expJ De s.v) (expS s.v) fun y => G (ω, y)) x - G (ω, x)|
          ∂stdGauss _) hsk hμ hR
      (measurable_norm.comp (m2.sub mG)).ennreal_ofReal.lintegral_prod_right' (e := ENNReal.ofReal
        (e / 2)) fun y θ hy hθ => by
          obtain ⟨f, 𝒷, Lf, η, hc⟩ := hC (θ, y) hθ hy
          exact h2 _ _ _ _ _ _ _ _ _ hu2 hc
    have k2 := main_param (N := fun ω => ∫⁻ x, ENNReal.ofReal
        (-interp (expJ De s.v) (expS s.v) (fun y => G (ω, y)) x) ∂stdGauss _) hsk hμ hR
      m1.neg.ennreal_ofReal.lintegral_prod_right' (e := ENNReal.ofReal (e / 2))
        fun y θ hy hθ => by
          obtain ⟨f, 𝒷, Lf, η, hc⟩ := hC (θ, y) hθ hy
          exact h3 _ _ _ _ _ _ _ _ _ hu3 hc
    have hFG : F = fun x => ∫ ω, G (ω, x) ∂μ.prod (p.skLaw.prod (cubeLaw p.J)) := by
      rw [hF]
      exact funext fun x => (integral_prod _
        (main_int (mG.comp measurable_prodMk_right) fun ω => bG (ω, x))).symm
    obtain ⟨r1, r2⟩ := main_avg_bounds mG bG hs0 (by positivity) k1 k2 hFG
    rw [main_gauss]
    linarith
  intro ν hν hR F hF
  rcases hF with hF | hF
  · obtain ⟨y, hy⟩ := hR.exists
    have hR0 : |(0 : ℝ)| ≤ s.R := by rw [abs_zero]; exact (abs_nonneg y).trans hy
    refine main (Measure.dirac 0) inferInstance
      ((ae_dirac_iff (measurableSet_le measurable_norm measurable_const)).2 hR0) F ?_
    rw [hF]
    funext x
    rw [main_F₁ hsk hm hb, ENNReal.toReal_ofReal (main_shift_le hsk hb 0 x).1, integral_dirac]
  · refine main ν hν hR F ?_
    rw [hF]
    funext x
    rw [main_Fc hsk hm hb hν, ENNReal.toReal_ofReal
      (integral_nonneg fun y => (main_shift_le hsk hb y x).1)]

/-! ### The realization -/

/-- The exponent row of §46.4 [sub:exposure-4]: `u^{0.85}` and logarithms are below `η P`. -/
private theorem main_ev_exp (K a : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ u : ℝ in atTop,
    K + u ^ (0.85 : ℝ) + a * Real.log u ≤ η * expP u := by
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.85 by norm_num)).bound one_pos
  filter_upwards [h1, eventually_ge_atTop 1, (tendsto_rpow_atTop
    (show (0 : ℝ) < 0.05 by norm_num)).eventually_ge_atTop ((|K| + 1 + |a|) / η)] with u h1 h2 h3
  have hu : 0 < u := by linarith
  have hlog : |Real.log u| ≤ u ^ (0.85 : ℝ) := by
    rwa [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)] at h1
  have hp : 1 ≤ u ^ (0.85 : ℝ) := Real.one_le_rpow h2 (by norm_num)
  have e : expP u = u ^ (0.05 : ℝ) * u ^ (0.85 : ℝ) := by
    rw [expP, ← Real.rpow_add hu]; norm_num
  have k1 : K ≤ |K| * u ^ (0.85 : ℝ) :=
    (le_abs_self K).trans (le_mul_of_one_le_right (abs_nonneg _) hp)
  have k2 : a * Real.log u ≤ |a| * u ^ (0.85 : ℝ) :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have k3 : |K| + 1 + |a| ≤ η * u ^ (0.05 : ℝ) := by
    rwa [div_le_iff₀' hη] at h3
  calc K + u ^ (0.85 : ℝ) + a * Real.log u ≤ (|K| + 1 + |a|) * u ^ (0.85 : ℝ) := by linarith
    _ ≤ η * u ^ (0.05 : ℝ) * u ^ (0.85 : ℝ) := by gcongr
    _ = η * expP u := by rw [e]; ring

/-- The displacement row: `2 p A B ≤ p² e^{ηP}` with `B = 3 e^{u^{0.85}} u^{C_Θ} E|y|`. -/
private theorem main_ev_disp {A η : ℝ} (hA : 1 ≤ A) (hη : 0 < η) (CΘ C₀ : ℝ) : ∀ᶠ u : ℝ in atTop,
    2 * Real.exp (-expP u) * A * (3 * Real.exp (u ^ (0.85 : ℝ)) * u ^ CΘ *
      (3 * Real.exp (-expP u) * (1 + Real.log (u ^ (-C₀) / Real.exp (-expP u))))) ≤
      Real.exp (-expP u) ^ 2 * Real.exp (η * expP u) := by
  have hK : 0 < 18 * A * (2 + |C₀|) := by positivity
  filter_upwards [main_ev_exp (Real.log (18 * A * (2 + |C₀|))) (CΘ + 1) hη,
    eventually_ge_atTop 1] with u h1 h2
  have hu : 0 < u := by linarith
  have h3 : Real.log (u ^ (-C₀) / Real.exp (-expP u)) = expP u - C₀ * Real.log u := by
    rw [Real.log_div (Real.rpow_pos_of_pos hu _).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_rpow hu]
    ring
  have hl0 := Real.log_nonneg h2
  have hl : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu).trans (by linarith)
  have h4 : 1 + (expP u - C₀ * Real.log u) ≤ (2 + |C₀|) * u := by
    have k1 : expP u ≤ u := by
      have := Real.rpow_le_rpow_of_exponent_le h2 (show (0.9 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have k2 : -(C₀ * Real.log u) ≤ |C₀| * u := by
      rw [← neg_mul]
      exact mul_le_mul (neg_le_abs _) hl hl0 (abs_nonneg _)
    linarith
  have h5 : 18 * A * Real.exp (u ^ (0.85 : ℝ)) * u ^ CΘ * ((2 + |C₀|) * u) ≤
      Real.exp (η * expP u) := by
    refine le_trans (le_of_eq ?_) (Real.exp_le_exp.2 h1)
    rw [Real.exp_add, Real.exp_add, Real.exp_log hK, mul_comm (CΘ + 1), ← Real.rpow_def_of_pos hu,
      Real.rpow_add hu, Real.rpow_one]
    ring
  have h6 : 0 ≤ 18 * A * Real.exp (u ^ (0.85 : ℝ)) * u ^ CΘ := by
    have := Real.rpow_nonneg hu.le CΘ
    positivity
  rw [h3]
  calc _ = Real.exp (-expP u) ^ 2 * (18 * A * Real.exp (u ^ (0.85 : ℝ)) * u ^ CΘ *
        (1 + (expP u - C₀ * Real.log u))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h4 h6).trans h5)
        (sq_nonneg _)

/-- The adapted realization of §46.1 [sub:exposure-1] for the tile of §44 with pins, for every
central shift law of the class; the threshold on `u` is chosen before the law. -/
theorem pinned_realization (C₁ De η CΘ C₀ : ℝ) (hC₁ : 0 < C₁) (hDe : 0 < De) (hη : 0 < η) :
    ∃ u₀ : ℝ, ∀ (M E a₀ Bch D' a' c Cn W : ℝ) (P : ℕ) [NeZero P] (p : PinTile P 1),
    1 < M → 0 ≤ E → E ≤ 4 → u₀ ≤ edgeU M E →
    let s := edgeTile M E η a₀ Bch CΘ C₀
    IsPinned s D' a' c C₁ Cn W p → ∀ ν : Measure ℝ, IsCentralShift 3 (s.v ^ (-C₀)) s.p s.R ν →
      ∃ mark move, IsRealization p.toTile s ν (expS s.v)
        (s.p ^ 2 * Real.exp (η * expP s.v)) (Real.exp (-(De * expP s.v))) mark move := by
  obtain ⟨A, hA1, hA⟩ := nodeC_abs
  obtain ⟨u₁, h1⟩ := main_circle C₁ hC₁
  obtain ⟨u₂, h2⟩ := pinned_interp C₁ De hC₁ hDe
  obtain ⟨C₃, u₃, -, h3⟩ := exposure_scales De hDe
  obtain ⟨u₄, h4⟩ := eventually_atTop.1 (main_ev_disp hA1 hη CΘ C₀)
  obtain ⟨u₅, h5⟩ := eventually_atTop.1 (main_ev_exp (Real.log (6 * A)) 0 one_pos)
  refine ⟨max (max (max u₁ u₂) (max u₃ u₄)) (max u₅ 1),
    fun M E a₀ Bch D' a' c Cn W P _ p _ _ _ hu => ?_⟩
  intro s hp ν hν
  have hsv : s.v = edgeU M E := by simp only [s, edgeTile]
  have hsC : s.CΘ = CΘ := by simp only [s, edgeTile]
  have hsp' : s.p' = 0 := by simp only [s, edgeTile]
  have hsp : s.p = Real.exp (-expP s.v) := by
    simp only [s, edgeTile, edgeP, expP]
    norm_num
  rw [← hsv] at hu
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨hu1, hu2⟩, hu3, hu4⟩, hu5, hu6⟩ := hu
  obtain ⟨-, hm, hb⟩ := h1 P s D' a' c Cn W p hu1 hp
  have hs0 := (h3 _ hu3).1
  have hsk := hp.prior
  have hν1 := hν.prob
  have hu0 : 0 < s.v := by linarith
  have hp0 : 0 < s.p := by rw [hsp]; exact Real.exp_pos _
  have hP1 : 1 ≤ expP s.v := Real.one_le_rpow hu6 (by norm_num)
  set L := 3 * Real.exp (s.v ^ (0.85 : ℝ)) with hL
  have hL0 : 0 < L := by positivity
  set J := expJ De s.v
  set s₀ := expS s.v
  set e := Real.exp (-(2 * (De + 1) * expP s.v)) with he
  have hpAL : s.p * A * L ≤ 1 / 2 := by
    have k := Real.exp_le_exp.2 (h5 _ hu5)
    rw [zero_mul, add_zero, one_mul, Real.exp_add, Real.exp_log (by positivity)] at k
    have k2 : s.p * Real.exp (expP s.v) = 1 := by rw [hsp, ← Real.exp_add]; simp
    have k3 := mul_le_mul_of_nonneg_left k hp0.le
    rw [k2] at k3
    rw [hL]
    linarith
  -- the two integrated densities
  have hsm := main_shift_meas hm hsk
  have hsb := main_shift_le hsk hb
  set a : TileField (P * 1) → ℝ := main_shift p 0 with ha
  set b : TileField (P * 1) → ℝ := fun x => ∫ y, main_shift p y x ∂ν with hbdef
  have ma : Measurable a := hsm.comp measurable_prodMk_left
  have mb : Measurable b := (StronglyMeasurable.integral_prod_right
    (f := fun x y => main_shift p y x) (hsm.comp measurable_swap).stronglyMeasurable).measurable
  have ba : ∀ x, 0 ≤ a x ∧ a x ≤ L := hsb 0
  have bb : ∀ x, 0 ≤ b x ∧ b x ≤ L := fun x => ⟨integral_nonneg fun y => (hsb y x).1,
    (integral_mono_of_nonneg (ae_of_all _ fun y => (hsb y x).1) (integrable_const L)
      (ae_of_all _ fun y => (hsb y x).2)).trans_eq (by simp)⟩
  have eF₁ : ∀ x, p.toTile.F₁ x = ENNReal.ofReal (a x) := main_F₁ hsk hm hb
  have eFc : ∀ x, p.toTile.Fc ν x = ENNReal.ofReal (b x) := main_Fc hsk hm hb hν1
  have baA : ∀ x, |a x| ≤ L := fun x => by rw [abs_of_nonneg (ba x).1]; exact (ba x).2
  have bbA : ∀ x, |b x| ≤ L := fun x => by rw [abs_of_nonneg (bb x).1]; exact (bb x).2
  -- the current of the central map
  have hpr : IsProbabilityMeasure p.toTile.present := ⟨hp.tile.mass⟩
  obtain ⟨Jc, j1, j2, j3, j4⟩ := exists_current (μ := p.toTile.present) (R := s.R) (V := s.v ^ CΘ)
    (Real.rpow_nonneg hu0.le _) hL0.le (tileSquare P 1 (4 * s.chartN))
    (fun y w => p.toTile.chg w.1 y w.2)
    (hp.tile.meas_chg.comp (measurable_snd.prodMk measurable_fst))
    (fun w => hp.speed.1 (w.1.1, w.2)) (fun w y hy => by
      obtain ⟨v, v1, v2, v3⟩ := hp.speed.2 (w.1.1, w.2) y hy
      exact ⟨v, v1, hsC ▸ v2, v3⟩)
    (main_shift p) hsm hsb (fun y hy => by
      rw [hp.tile.shift_law y hy, main_gauss]
      refine congrArg _ (funext fun x => ?_)
      rw [PinTile.toTile, main_shift]) hν.support
  set B := L * s.v ^ CΘ * ∫ y, |y| ∂ν with hB
  -- the transport
  obtain ⟨Φ, f1, f2, f3, f4⟩ := exists_transport (fun j : Fin J => s₀ * 2 ^ j.val) (nodeC J)
    (fun j => by positivity) (hA J) hp0.le (ma.sub mb) (B' := L)
    (fun x => abs_sub_le_iff.2 ⟨by linarith [(ba x).2, (bb x).1], by linarith [(bb x).2, (ba x).1]⟩)
    hpAL j1 j2 _ j3 j4
  obtain ⟨mQa, bQa⟩ := main_interp_meas ma baA (hA J) hs0.le
  obtain ⟨mQb, bQb⟩ := main_interp_meas mb bbA (hA J) hs0.le
  set Qa := interp J s₀ a with hQa
  set Qb := interp J s₀ b with hQb
  set W₀ : TileField (P * 1) → ℝ := fun x => 1 + s.p * (Qa x - Qb x) with hW₀
  set g : TileField (P * 1) → ℝ := fun x => s.p * max (Qa x) 0 with hg
  set n : TileField (P * 1) → ℝ := fun x => max (-Qa x) 0 with hn
  have mW : Measurable W₀ := ((mQa.sub mQb).const_mul _).const_add _
  have mg : Measurable g := (mQa.max measurable_const).const_mul _
  have mn : Measurable n := mQa.neg.max measurable_const
  have bn : ∀ x, |n x| ≤ A * L := fun x => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (bQa x)) (by positivity)
  have hpL : s.p * L ≤ 1 / 2 := by
    refine le_trans ?_ hpAL
    have := mul_le_mul_of_nonneg_left hA1 (mul_pos hp0 hL0).le
    linarith
  have hQ : ∀ x, |s.p * (Qa x - Qb x)| ≤ 1 / 2 := fun x => by
    have k := (main_interp_meas (ma.sub mb) (B := L) (fun x => abs_sub_le_iff.2
      ⟨by linarith [(ba x).2, (bb x).1], by linarith [(bb x).2, (ba x).1]⟩) (hA J) hs0.le).2 x
    have k' : interp J s₀ (a - b) x = Qa x - Qb x := main_interp_sub ma mb baA bbA J s₀ x
    rw [k'] at k
    rw [abs_mul, abs_of_pos hp0]
    exact (mul_le_mul_of_nonneg_left k hp0.le).trans (by linarith)
  have bW : ∀ x, 1 / 2 ≤ W₀ x ∧ W₀ x ≤ 3 / 2 := fun x => by
    have k := abs_le.1 (hQ x)
    simp only [hW₀]
    constructor <;> linarith
  have bg : ∀ x, 0 ≤ g x ∧ g x ≤ 1 / 2 := fun x => by
    refine ⟨mul_nonneg hp0.le (le_max_right _ _), ?_⟩
    have k : max (Qa x) 0 ≤ A * L := max_le ((le_abs_self _).trans (bQa x)) (by positivity)
    exact (mul_le_mul_of_nonneg_left k hp0.le).trans (by linarith)
  have hlaw : (tileGauss (P * 1)).map Φ =
      (tileGauss (P * 1)).withDensity fun x => ENNReal.ofReal (W₀ x) := by
    rw [main_gauss, f4]
    refine congrArg _ (funext fun x => ?_)
    have k' : interp J s₀ (a - b) x = Qa x - Qb x := main_interp_sub ma mb baA bbA J s₀ x
    rw [Exposure.interp] at k'
    simp only [hW₀, ← k']
  obtain ⟨mark, k1, k2⟩ := selection_law mW mg bW
    (fun x => ⟨(bg x).1, (bg x).2.trans (bW x).1⟩) f1 hlaw hs0.le
  refine ⟨mark, Φ, k1, f1, f3, fun x => (f2 x).trans ?_, fun D hD => ?_⟩
  · -- the displacement
    have hfst := hν.first
    have hV : 0 ≤ s.v ^ CΘ := Real.rpow_nonneg hu0.le _
    calc 2 * s.p * A * B ≤ 2 * s.p * A * (L * s.v ^ CΘ *
          (3 * s.p * (1 + Real.log (s.v ^ (-C₀) / s.p)))) := by
          rw [hB]; gcongr
      _ ≤ s.p ^ 2 * Real.exp (η * expP s.v) := by
          rw [hsp]; exact h4 _ hu4
  · -- the total variation
    have eM : markLaw p.toTile s ν = (Measure.dirac true).prod
          ((stdGauss _).withDensity fun x => ENNReal.ofReal (s.p * a x)) +
        (Measure.dirac false).prod
          ((stdGauss _).withDensity fun x => ENNReal.ofReal (1 - s.p * b x)) := by
      have q1 : (fun x => ENNReal.ofReal s.p * p.toTile.F₁ x) = fun x =>
          ENNReal.ofReal (s.p * a x) := funext fun x => by rw [eF₁, ENNReal.ofReal_mul hp0.le]
      have q2 : p.toTile.absent s ν = fun x => ENNReal.ofReal (1 - s.p * b x) :=
        funext fun x => by
          rw [Tile.absent, hsp', eFc, ENNReal.ofReal_zero, zero_mul, add_zero,
            ← ENNReal.ofReal_mul hp0.le, ENNReal.ofReal_sub _ (mul_nonneg hp0.le (bb x).1),
            ENNReal.ofReal_one]
      rw [markLaw, q1, q2, main_gauss]
    have mWg : Measurable fun z => W₀ z - g z := mW.sub mg
    have bWg : ∀ z, 0 ≤ W₀ z - g z ∧ W₀ z - g z ≤ 3 / 2 := fun z =>
      ⟨by linarith [(bg z).2, (bW z).1], by linarith [(bg z).1, (bW z).2]⟩
    have sg := main_semi_meas mg (B := 3 / 2) (fun x => by
      rw [abs_of_nonneg (bg x).1]; linarith [(bg x).2]) hs0.le
    have sW := main_semi_meas mWg (B := 3 / 2) (fun x => by
      rw [abs_of_nonneg (bWg x).1]; exact (bWg x).2) hs0.le
    have hpa : ∀ x, 0 ≤ s.p * a x ∧ s.p * a x ≤ 1 / 2 := fun x =>
      ⟨mul_nonneg hp0.le (ba x).1, (mul_le_mul_of_nonneg_left (ba x).2 hp0.le).trans hpL⟩
    have hpb : ∀ x, 0 ≤ s.p * b x ∧ s.p * b x ≤ 1 / 2 := fun x =>
      ⟨mul_nonneg hp0.le (bb x).1, (mul_le_mul_of_nonneg_left (bb x).2 hp0.le).trans hpL⟩
    rw [k2, eM, main_gauss]
    refine (main_tv sg.1 (ma.const_mul _) sW.1 ((mb.const_mul _).const_sub _) (B := 3 / 2)
      (fun x => ⟨main_semi_nonneg mg (fun x => (bg x).1) _ x, (le_abs_self _).trans (sg.2 x)⟩)
      (fun x => ⟨(hpa x).1, by linarith [(hpa x).2]⟩)
      (fun x => ⟨main_semi_nonneg mWg (fun x => (bWg x).1) _ x, (le_abs_self _).trans (sW.2 x)⟩)
      (fun x => ⟨by linarith [(hpb x).2], by linarith [(hpb x).1]⟩) hD).trans ?_
    -- the two defects of the interpolation
    have i1 := h2 P s D' a' c Cn W p hu2 hp ν hν1 hν.support a
      (Or.inl (funext fun x => by rw [eF₁, ENNReal.toReal_ofReal (ba x).1]))
    have i2 := h2 P s D' a' c Cn W p hu2 hp ν hν1 hν.support b
      (Or.inr (funext fun x => by rw [eFc, ENNReal.toReal_ofReal (bb x).1]))
    rw [main_gauss] at i1 i2
    obtain ⟨tQa, uQa⟩ := main_semi_meas mQa bQa hs0.le
    obtain ⟨tQb, uQb⟩ := main_semi_meas mQb bQb hs0.le
    obtain ⟨tn, un⟩ := main_semi_meas mn bn hs0.le
    have n1 : ∫ x, |semi s₀ n x| ∂stdGauss _ ≤ ∫ x, n x ∂stdGauss _ := by
      refine (semi_basic mn mn bn bn hs0.le hs0.le).2.2.2.2.trans_eq ?_
      exact integral_congr_ae (ae_of_all _ fun x => abs_of_nonneg (le_max_right _ _))
    have n2 : 0 ≤ ∫ x, max (-Qb x) 0 ∂stdGauss (Fin (P * 1) × Fin (P * 1)) :=
      integral_nonneg fun x => le_max_right _ _
    have ja : Integrable (fun x => |semi s₀ Qa x - a x|) (stdGauss _) :=
      ((main_int tQa uQa).sub (main_int ma baA)).abs
    have jb : Integrable (fun x => |semi s₀ Qb x - b x|) (stdGauss _) :=
      ((main_int tQb uQb).sub (main_int mb bbA)).abs
    have jn : Integrable (fun x => |semi s₀ n x|) (stdGauss _) := (main_int tn un).abs
    have eg : g = fun x => 0 + s.p * Qa x + s.p * n x := funext fun x => by
      simp only [hg, hn]
      rcases le_total (Qa x) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have eWg : (fun z => W₀ z - g z) = fun x => 1 + -s.p * Qb x + -s.p * n x := funext fun x => by
      rw [eg]; simp only [hW₀]; ring
    have t1 : ∫ x, |semi s₀ g x - s.p * a x| ∂stdGauss _ ≤
        s.p * (∫ x, |semi s₀ Qa x - a x| ∂stdGauss _ + ∫ x, |semi s₀ n x| ∂stdGauss _) := by
      rw [← integral_add ja jn, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
        ((ja.add jn).const_mul _) (ae_of_all _ fun x => ?_)
      have q : semi s₀ g x - s.p * a x = s.p * ((semi s₀ Qa x - a x) + semi s₀ n x) := by
        rw [eg, main_semi_lin mQa mn bQa bn]; ring
      dsimp only
      rw [q, abs_mul, abs_of_pos hp0]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hp0.le
    have t2 : ∫ x, |semi s₀ (fun z => W₀ z - g z) x - (1 - s.p * b x)| ∂stdGauss _ ≤
        s.p * (∫ x, |semi s₀ Qb x - b x| ∂stdGauss _ + ∫ x, |semi s₀ n x| ∂stdGauss _) := by
      rw [← integral_add jb jn, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
        ((jb.add jn).const_mul _) (ae_of_all _ fun x => ?_)
      have q : semi s₀ (fun z => W₀ z - g z) x - (1 - s.p * b x) =
          -(s.p * ((semi s₀ Qb x - b x) + semi s₀ n x)) := by
        rw [eWg, main_semi_lin mQb mn bQb bn]; ring
      dsimp only
      rw [q, abs_neg, abs_mul, abs_of_pos hp0]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hp0.le
    have n3 : 0 ≤ ∫ x, |semi s₀ Qa x - a x| ∂stdGauss (Fin (P * 1) × Fin (P * 1)) :=
      integral_nonneg fun x => abs_nonneg _
    have t3 : ∫ x, |semi s₀ g x - s.p * a x| ∂stdGauss _ +
        ∫ x, |semi s₀ (fun z => W₀ z - g z) x - (1 - s.p * b x)| ∂stdGauss _ ≤ s.p * (3 * e) := by
      refine (add_le_add t1 t2).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hp0.le
    refine t3.trans ?_
    have k3 : 3 ≤ Real.exp ((De + 3) * expP s.v) := by
      have := Real.add_one_le_exp ((De + 3) * expP s.v)
      nlinarith
    calc s.p * (3 * e) = 3 * Real.exp (-((2 * De + 3) * expP s.v)) := by
          rw [hsp, he, mul_left_comm, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((De + 3) * expP s.v) * Real.exp (-((2 * De + 3) * expP s.v)) := by gcongr
      _ = Real.exp (-(De * expP s.v)) := by rw [← Real.exp_add]; ring_nf

end Pinned

end AndersonEdge
