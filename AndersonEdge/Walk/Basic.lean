module

public import AndersonEdge.MainDefs
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# The walk of §9 [density]

The return event and the time set of equal positions on the plane and on a torus, measurability,
independent increments, and the agreement of the two spaces on paths that stay near the origin.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- Two positions of the lifted walk are the same site of the space, §9.2 [ss:density:2]: positions
on a torus are taken modulo its period. -/
def Space.same : Space → Plane → Plane → Prop
  | plane, x, y => x = y
  | torus l _, x, y => (x.1 : ZMod l) = y.1 ∧ (x.2 : ZMod l) = y.2

/-- `|{0 < s < r < T : X_s = X_r}|`, the integral in (9.4) [disp:density:4]. -/
def walkMeet (X : Space) (T : ℝ) (w : WalkSample) : ℝ :=
  (volume {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < T ∧
    X.same (walkPos T w p.1) (walkPos T w p.2)}).toReal

/-- The event `X_T = 0` of (9.4) [disp:density:4]. -/
def walkReturn (X : Space) (T : ℝ) : Set WalkSample := {w | X.same (walkPos T w T) 0}

/-- The transition probability `p_T(x)` of the walk on the plane, §9.2 [ss:density:2]. -/
def walkProb (T : ℝ≥0) (x : Plane) : ℝ := (walkLaw T {w | walkPos T w T = x}).toReal

/-- The law of one step is a probability measure. -/
private lemma step_prob :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- The law of the walk is a probability measure. -/
theorem walkLaw_prob (T : ℝ≥0) : IsProbabilityMeasure (walkLaw T) := by
  have := step_prob
  unfold walkLaw
  infer_instance

/-- The position is jointly measurable in the time and the sample. -/
private lemma pos_joint (T : ℝ) :
    Measurable fun q : ℝ × WalkSample => walkPos T q.2 q.1 := by
  have h : Measurable fun q : ℕ × ℝ × (ℕ → unitInterval) × (ℕ → Fin 4) =>
      walkPos T (q.1, q.2.2) q.2.1 := by
    refine measurable_from_prod_countable_right fun n => ?_
    have hi : ∀ i ∈ Finset.range n, Measurable fun q : ℝ × (ℕ → unitInterval) × (ℕ → Fin 4) =>
        if T * (q.2.1 i : ℝ) ≤ q.1 then unitStep (q.2.2 i) else 0 := fun i _ => by
      have h1 : Measurable fun q : ℝ × (ℕ → unitInterval) × (ℕ → Fin 4) =>
        T * (q.2.1 i : ℝ) := by fun_prop
      have h2 : Measurable fun q : ℝ × (ℕ → unitInterval) × (ℕ → Fin 4) => q.2.2 i := by
        fun_prop
      exact Measurable.ite (measurableSet_le h1 measurable_fst)
        ((measurable_of_countable unitStep).comp h2) measurable_const
    exact Finset.measurable_fun_sum _ hi
  exact h.comp (f := fun q : ℝ × WalkSample => (q.2.1, q.1, q.2.2)) (by fun_prop)

/-- The positions, the time set of equal positions and the return event are measurable. -/
theorem walk_measurable (X : Space) (T : ℝ) : (∀ s : ℝ, Measurable fun w => walkPos T w s) ∧
    Measurable (walkMeet X T) ∧ MeasurableSet (walkReturn X T) := by
  have h1 : ∀ s : ℝ, Measurable fun w => walkPos T w s := fun s =>
    (pos_joint T).comp (f := fun w : WalkSample => (s, w)) (by fun_prop)
  refine ⟨h1, ?_, ?_⟩
  · have hS : MeasurableSet {q : WalkSample × ℝ × ℝ | 0 < q.2.1 ∧ q.2.1 < q.2.2 ∧ q.2.2 < T ∧
        X.same (walkPos T q.1 q.2.1) (walkPos T q.1 q.2.2)} := by
      have b1 : Measurable fun q : WalkSample × ℝ × ℝ => q.2.1 := by fun_prop
      have b2 : Measurable fun q : WalkSample × ℝ × ℝ => q.2.2 := by fun_prop
      have a : Measurable fun q : WalkSample × ℝ × ℝ =>
          (walkPos T q.1 q.2.1, walkPos T q.1 q.2.2) :=
        ((pos_joint T).comp (f := fun q : WalkSample × ℝ × ℝ => (q.2.1, q.1)) (by fun_prop)).prodMk
          ((pos_joint T).comp (f := fun q : WalkSample × ℝ × ℝ => (q.2.2, q.1)) (by fun_prop))
      have b3 : MeasurableSet {q : WalkSample × ℝ × ℝ |
          X.same (walkPos T q.1 q.2.1) (walkPos T q.1 q.2.2)} :=
        a (Set.to_countable {z : Plane × Plane | X.same z.1 z.2}).measurableSet
      exact (measurableSet_lt measurable_const b1).inter ((measurableSet_lt b1 b2).inter
        ((measurableSet_lt b2 measurable_const).inter b3))
    exact (measurable_measure_prodMk_left hS).ennreal_toReal
  · exact h1 T (Set.to_countable {z : Plane | X.same z 0}).measurableSet

/-! ### The transform of the walk -/

/-- The mean of a product over the first `m` coordinates of an infinite product measure. -/
private lemma prod_mean {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {g : ℕ → X → ℂ} (hg : ∀ i, Measurable (g i)) (m : ℕ) :
    ∫ ω, ∏ i ∈ Finset.range m, g i (ω i) ∂Measure.infinitePi (fun _ : ℕ => μ) =
      ∏ i ∈ Finset.range m, ∫ x, g i x ∂μ := by
  have h := integral_restrict_infinitePi (μ := fun _ : ℕ => μ) (s := Finset.range m)
    (f := fun y => ∏ i : Finset.range m, g i (y i)) (by
      refine Measurable.aestronglyMeasurable ?_
      exact Finset.measurable_fun_prod _ fun i _ => (hg i).comp (measurable_pi_apply i))
  rw [integral_fintype_prod_eq_prod (fun (i : Finset.range m) x => g i x),
    Finset.prod_coe_sort (Finset.range m) fun i => ∫ x, g i x ∂μ] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact (Finset.prod_coe_sort (Finset.range m) fun i => g i (ω i)).symm

/-- The mean of a product over the jumps of the walk, §9.2 [ss:density:2]: a Poisson number of
independent factors. -/
private lemma jump_mean (T : ℝ≥0) {g : unitInterval → Fin 4 → ℂ}
    (hg : ∀ e, Measurable fun u => g u e) (hb : ∀ u e, ‖g u e‖ ≤ 1) :
    ∫ w, ∏ i ∈ Finset.range w.1, g (w.2.1 i) (w.2.2 i) ∂walkLaw T =
      Complex.exp (4 * T * ((∫ u, ∫ e, g u e
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) - 1)) := by
  have := step_prob
  have := walkLaw_prob T
  have hg2 : Measurable fun p : unitInterval × Fin 4 => g p.1 p.2 :=
    measurable_from_prod_countable_left hg
  have hm : Measurable fun w : WalkSample => ∏ i ∈ Finset.range w.1, g (w.2.1 i) (w.2.2 i) := by
    refine measurable_from_prod_countable_right fun n => ?_
    have hi : ∀ i ∈ Finset.range n,
        Measurable fun x : (ℕ → unitInterval) × (ℕ → Fin 4) => g (x.1 i) (x.2 i) := fun i _ =>
      hg2.comp (f := fun x : (ℕ → unitInterval) × (ℕ → Fin 4) => (x.1 i, x.2 i)) (by fun_prop)
    exact Finset.measurable_fun_prod _ hi
  have hbd : ∀ (n : ℕ) (x : (ℕ → unitInterval) × (ℕ → Fin 4)),
      ‖∏ i ∈ Finset.range n, g (x.1 i) (x.2 i)‖ ≤ 1 := fun n x => by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hb _ _
  have hi : Integrable (fun w : WalkSample => ∏ i ∈ Finset.range w.1, g (w.2.1 i) (w.2.2 i))
      (walkLaw T) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun w => hbd w.1 w.2)
  have hin : ∀ n : ℕ, ∫ x, ∏ i ∈ Finset.range n, g (x.1 i) (x.2 i)
      ∂((Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)).prod
        (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)))) =
      (∫ u, ∫ e, g u e ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) ^ n := by
    intro n
    rw [integral_prod]
    · have : ∀ u : ℕ → unitInterval, ∫ ξ : ℕ → Fin 4, ∏ i ∈ Finset.range n, g (u i) (ξ i)
          ∂Measure.infinitePi (fun _ : ℕ =>
            ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) =
          ∏ i ∈ Finset.range n, ∫ e, g (u i) e
            ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)) := fun u =>
        prod_mean _ (g := fun i e => g (u i) e) (fun i => measurable_of_countable _) n
      simp only [this]
      rw [prod_mean _ (g := fun _ u => ∫ e, g u e
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))), Finset.prod_const,
        Finset.card_range]
      exact fun _ => (hg2.stronglyMeasurable.integral_prod_right).measurable
    · refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ (hbd n))
      exact hm.comp (f := fun x : (ℕ → unitInterval) × (ℕ → Fin 4) => ((n, x) : WalkSample))
        (by fun_prop)
  unfold walkLaw at hi ⊢
  rw [integral_prod _ hi]
  simp only [hin]
  rw [ProbabilityTheory.integral_poissonMeasure]
  generalize (∫ u, ∫ e, g u e ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) = a
  have hs := (NormedSpace.expSeries_div_hasSum_exp (4 * T * a : ℂ)).mul_left
    (Complex.exp (-(4 * T)))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at hs
  rw [show (4 * T * (a - 1) : ℂ) = -(4 * T) + 4 * T * a by ring, ← hs.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [Complex.real_smul]
  push_cast
  rw [mul_pow _ a]
  ring

/-- A site of the plane as a point of `ℝ²`. -/
def basic_vec : Plane →+ ℝ × ℝ :=
  (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)

/-- Different sites of the plane are different points of `ℝ²`. -/
private lemma vec_inj : Function.Injective basic_vec := by
  intro x y h
  have h1 : ((x.1 : ℝ), (x.2 : ℝ)) = ((y.1 : ℝ), (y.2 : ℝ)) := h
  simpa [Prod.ext_iff] using h1

/-- The character of the plane given by a linear functional. -/
def basic_char (L : StrongDual ℝ (ℝ × ℝ)) (x : Plane) : ℂ :=
  Complex.exp (L (basic_vec x) * Complex.I)

/-- The character has modulus one. -/
private lemma char_norm (L : StrongDual ℝ (ℝ × ℝ)) (x : Plane) : ‖basic_char L x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The character of a sum of the steps selected by `c` is the product of their characters. -/
private lemma char_sum (L : StrongDual ℝ (ℝ × ℝ)) {ι : Type*} (s : Finset ι) (c : ι → Prop)
    [DecidablePred c] (v : ι → Plane) :
    basic_char L (∑ i ∈ s, if c i then v i else 0) =
      ∏ i ∈ s, if c i then basic_char L (v i) else 1 := by
  have e : ∀ i, (if c i then basic_char L (v i) else 1) =
      Complex.exp (L (basic_vec (if c i then v i else 0)) * Complex.I) := fun i => by
    by_cases h : c i <;> simp [h, basic_char]
  simp only [e]
  rw [← Complex.exp_sum, basic_char, map_sum, map_sum, Complex.ofReal_sum, Finset.sum_mul]

/-- The transform of the position at the final time. -/
private lemma pos_char (T : ℝ≥0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ w, basic_char L (walkPos T w T) ∂walkLaw T =
      Complex.exp (4 * T * ((∫ e, basic_char L (unitStep e)
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) - 1)) := by
  have h := jump_mean T (g := fun _ e => basic_char L (unitStep e)) (fun _ => measurable_const)
    fun _ _ => (char_norm _ _).le
  rw [integral_const, probReal_univ, one_smul] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have hle : ∀ i, (T : ℝ) * (w.2.1 i : ℝ) ≤ T := fun i =>
    mul_le_of_le_one_right T.property (w.2.1 i).property.2
  simp only [walkPos]
  rw [char_sum]
  simp only [hle, ite_true]

/-- The times of a jump that falls in `(a, b]` have probability `(b - a) / T`. -/
private lemma jump_vol {T a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    MeasurableSet {u : unitInterval | a < T * u ∧ T * u ≤ b} ∧
      T * volume.real {u : unitInterval | a < T * u ∧ T * u ≤ b} = b - a := by
  have hm : Measurable fun u : unitInterval => T * (u : ℝ) := by fun_prop
  refine ⟨(measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const), ?_⟩
  rcases (ha.trans (hab.trans hb)).eq_or_lt with h | h
  · subst h; rw [zero_mul]; linarith
  · have e : {u : unitInterval | a < T * u ∧ T * u ≤ b} =
        Set.Ioc ⟨a / T, by positivity, (div_le_one h).2 (hab.trans hb)⟩
          ⟨b / T, div_nonneg (ha.trans hab) h.le, (div_le_one h).2 hb⟩ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_Ioc, ← Subtype.coe_lt_coe, ← Subtype.coe_le_coe,
        div_lt_iff₀ h, le_div_iff₀ h, mul_comm]
    rw [e, Measure.real, unitInterval.volume_Ioc, ENNReal.toReal_ofReal]
    · field_simp
    · exact sub_nonneg.2 (div_le_div_of_nonneg_right hab h.le)

/-- An increment is the sum of the steps whose times fall in the interval. -/
private lemma pos_sub (T : ℝ) (w : WalkSample) {a b : ℝ} (hab : a ≤ b) :
    walkPos T w b - walkPos T w a = ∑ i ∈ Finset.range w.1,
      if a < T * (w.2.1 i : ℝ) ∧ T * (w.2.1 i : ℝ) ≤ b then unitStep (w.2.2 i) else 0 := by
  rw [walkPos, walkPos, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : T * (w.2.1 i : ℝ) ≤ a
  · simp [h1, h1.trans hab, not_lt.2 h1]
  · simp [h1, not_le.1 h1]

/-- The joint transform of the increments over consecutive intervals. -/
private lemma incr_char (T : ℝ≥0) {n : ℕ} {τ : Fin (n + 1) → ℝ≥0} (hτ : Monotone τ)
    (hT : τ (Fin.last n) ≤ T) (L : Fin n → StrongDual ℝ (ℝ × ℝ)) :
    ∫ w, ∏ i, basic_char (L i) (walkPos T w (τ i.succ) - walkPos T w (τ i.castSucc)) ∂walkLaw T =
      ∏ i, Complex.exp (4 * ((τ i.succ - τ i.castSucc : ℝ≥0) : ℝ) *
        ((∫ e, basic_char (L i) (unitStep e)
          ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) - 1)) := by
  classical
  have := step_prob
  have hle : ∀ i : Fin n, τ i.castSucc ≤ τ i.succ := fun i => hτ i.castSucc_lt_succ.le
  have hlT : ∀ i : Fin n, (τ i.succ : ℝ) ≤ T := fun i =>
    NNReal.coe_le_coe.2 ((hτ (Fin.le_last _)).trans hT)
  let c : Fin n → unitInterval → Prop := fun i u =>
    (τ i.castSucc : ℝ) < T * (u : ℝ) ∧ (T : ℝ) * (u : ℝ) ≤ τ i.succ
  have hv : ∀ i, MeasurableSet {u | c i u} ∧
      (T : ℝ) * volume.real {u | c i u} = τ i.succ - τ i.castSucc := fun i =>
    jump_vol (τ i.castSucc).property (NNReal.coe_le_coe.2 (hle i)) (hlT i)
  let g : unitInterval → Fin 4 → ℂ := fun u e =>
    ∏ i, if c i u then basic_char (L i) (unitStep e) else 1
  have hgm : ∀ e, Measurable fun u => g u e := fun e =>
    Finset.measurable_fun_prod _ fun i _ =>
      Measurable.ite (hv i).1 measurable_const measurable_const
  have hgb : ∀ u e, ‖g u e‖ ≤ 1 := fun u e => by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    split_ifs
    · exact (char_norm _ _).le
    · simp
  have h := jump_mean T hgm hgb
  have hl : ∀ w : WalkSample, ∏ i ∈ Finset.range w.1, g (w.2.1 i) (w.2.2 i) =
      ∏ i, basic_char (L i) (walkPos T w (τ i.succ) - walkPos T w (τ i.castSucc)) := by
    intro w
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pos_sub T w (NNReal.coe_le_coe.2 (hle i)), char_sum]
  simp only [hl] at h
  rw [h, ← Complex.exp_sum]
  -- at most one of the intervals contains the time of a jump
  have huniq : ∀ u i j, c i u → c j u → i = j := by
    have key : ∀ u i j, c i u → c j u → ¬ i < j := fun u i j hi hj hij => by
      have : (τ i.succ : ℝ) ≤ τ j.castSucc := NNReal.coe_le_coe.2 (hτ (by
        rw [Fin.le_def]; simpa using hij))
      exact absurd (hi.2.trans this) (not_le.2 hj.1)
    exact fun u i j hi hj => le_antisymm (not_lt.1 (key u j i hj hi)) (not_lt.1 (key u i j hi hj))
  have hg1 : ∀ u e, g u e = 1 + ∑ i, {u | c i u}.indicator
      (fun _ => basic_char (L i) (unitStep e) - 1) u := by
    intro u e
    by_cases hu : ∃ i, c i u
    · obtain ⟨i, hi⟩ := hu
      have hj : ∀ j, j ≠ i → ¬ c j u := fun j hj h => hj (huniq u j i h hi)
      have a1 : g u e = basic_char (L i) (unitStep e) := by
        refine (Finset.prod_eq_single i (fun j _ h => ite_eq_right (hj j h)) (by simp)).trans ?_
        exact ite_eq_left hi
      rw [a1, Finset.sum_eq_single i (fun j _ h => Set.indicator_of_notMem (hj j h) _) (by simp),
        Set.indicator_of_mem (show u ∈ {u | c i u} from hi)]
      ring
    · push Not at hu
      have a1 : g u e = 1 := Finset.prod_eq_one fun i _ => ite_eq_right (hu i)
      rw [a1, Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (hu i) _, add_zero]
  have hfin : ∀ f : Fin 4 → ℂ,
      Integrable f (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) := fun f =>
    Integrable.of_finite
  have hinner : ∀ u, ∫ e, g u e ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4)) =
      1 + ∑ i, {u | c i u}.indicator (fun _ => (∫ e, basic_char (L i) (unitStep e)
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) - 1) u := by
    intro u
    simp only [hg1]
    rw [integral_add (hfin _) (hfin _), integral_finsetSum _ fun i _ => hfin _, integral_const,
      probReal_univ, one_smul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hi : u ∈ {u | c i u}
    · simp only [Set.indicator_of_mem hi]
      rw [integral_sub (hfin _) (hfin _), integral_const, probReal_univ, one_smul]
    · simp only [Set.indicator_of_notMem hi, integral_zero]
  have hint : ∀ (i : Fin n) (z : ℂ),
      Integrable ({u | c i u}.indicator fun _ => z) (volume : Measure unitInterval) := fun i z =>
    (integrable_const z).indicator (hv i).1
  simp only [hinner]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hint i _),
    integral_finsetSum _ fun i _ => hint i _, integral_const, probReal_univ, one_smul,
    add_sub_cancel_left, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_indicator_const _ (hv i).1, Complex.real_smul, NNReal.coe_sub (hle i), ← (hv i).2]
  push_cast
  ring

/-- The increments of the walk over consecutive intervals are independent, and an increment over a
time `r` has the law of the position at time `r`, §9.2 [ss:density:2]. -/
theorem walk_increments (T : ℝ≥0) {n : ℕ} {τ : Fin (n + 1) → ℝ≥0} (hτ : Monotone τ)
    (hT : τ (Fin.last n) ≤ T) (x : Fin n → Plane) :
    walkLaw T {w | ∀ i : Fin n, walkPos T w (τ i.succ) - walkPos T w (τ i.castSucc) = x i} =
      ∏ i : Fin n, ENNReal.ofReal (walkProb (τ i.succ - τ i.castSucc) (x i)) := by
  classical
  have := fun S : ℝ≥0 => walkLaw_prob S
  have hvec : Measurable basic_vec := measurable_of_countable _
  have hpos : ∀ (S : ℝ≥0) (s : ℝ), Measurable fun w => basic_vec (walkPos S w s) := fun S s =>
    hvec.comp ((walk_measurable Space.plane S).1 s)
  let Δ : Fin n → ℝ≥0 := fun i => τ i.succ - τ i.castSucc
  let V : WalkSample → Fin n → ℝ × ℝ := fun w i =>
    basic_vec (walkPos T w (τ i.succ) - walkPos T w (τ i.castSucc))
  have hV : Measurable V := Measurable.of_eval fun i =>
    hvec.comp (((walk_measurable Space.plane T).1 _).sub ((walk_measurable Space.plane T).1 _))
  let μ : Fin n → Measure (ℝ × ℝ) := fun i =>
    (walkLaw (Δ i)).map fun w => basic_vec (walkPos (Δ i) w (Δ i))
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hpos _ _).aemeasurable).2 (walkLaw_prob _)
  have : IsProbabilityMeasure ((walkLaw T).map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 (walkLaw_prob _)
  have hlaw : (walkLaw T).map V = Measure.pi μ := by
    rw [← charFunDual_eq_pi_iff]
    intro L
    have hr : ∀ i, charFunDual (μ i) (L.comp (.single ℝ (fun _ => ℝ × ℝ) i)) =
        Complex.exp (4 * ((Δ i : ℝ≥0) : ℝ) *
          ((∫ e, basic_char (L.comp (.single ℝ (fun _ => ℝ × ℝ) i)) (unitStep e)
            ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 4))) - 1)) := fun i => by
      rw [← pos_char, charFunDual_apply, integral_map (hpos _ _).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      rfl
    simp only [hr]
    rw [← incr_char T hτ hT, charFunDual_apply, integral_map hV.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [basic_char]
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    have : L (V w) = ∑ i, (L.comp (.single ℝ (fun _ => ℝ × ℝ) i)) (V w i) := by
      conv_lhs => rw [← Finset.univ_sum_single (V w), map_sum]
      rfl
    rw [this]
  have h1 : {w | ∀ i : Fin n, walkPos T w (τ i.succ) - walkPos T w (τ i.castSucc) = x i} =
      V ⁻¹' {fun i => basic_vec (x i)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, V,
      vec_inj.eq_iff]
  rw [h1, ← Measure.map_apply hV (measurableSet_singleton _), hlaw, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [walkProb, ENNReal.ofReal_toReal (measure_ne_top _ _),
    Measure.map_apply (hpos _ _) (measurableSet_singleton _)]
  refine congrArg _ ?_
  ext w
  exact vec_inj.eq_iff

/-! ### The path -/

/-- The path is constant to the right of every time, and it moves by at most one site at each
jump. -/
theorem walkPos_path (T s : ℝ) (w : WalkSample) :
    (∀ᶠ r in 𝓝[>] s, walkPos T w r = walkPos T w s) ∧ planeDist (walkPos T w s) 0 ≤ w.1 := by
  constructor
  · have h : ∀ i ∈ Finset.range w.1, ∀ᶠ r in 𝓝[>] s,
        (T * (w.2.1 i : ℝ) ≤ r ↔ T * (w.2.1 i : ℝ) ≤ s) := by
      intro i _
      by_cases h : T * (w.2.1 i : ℝ) ≤ s
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact iff_of_true (h.trans (le_of_lt hr)) h
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 h))] with r hr
        exact iff_of_false (not_le.2 hr) h
    filter_upwards [(Filter.eventually_all_finset _).2 h] with r hr
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hr i hi]
  · have hstep : ∀ e, (unitStep e).1.natAbs ≤ 1 ∧ (unitStep e).2.natAbs ≤ 1 := by decide
    have hterm : ∀ i, ((if T * (w.2.1 i : ℝ) ≤ s then unitStep (w.2.2 i) else 0) : Plane).1.natAbs
        ≤ 1 ∧ ((if T * (w.2.1 i : ℝ) ≤ s then unitStep (w.2.2 i) else 0) : Plane).2.natAbs ≤ 1 := by
      intro i
      split_ifs
      · exact hstep _
      · simp
    have hsum : ∀ m : ℕ, ∀ f : ℕ → Plane, (∀ i, (f i).1.natAbs ≤ 1 ∧ (f i).2.natAbs ≤ 1) →
        (∑ i ∈ Finset.range m, f i).1.natAbs ≤ m ∧ (∑ i ∈ Finset.range m, f i).2.natAbs ≤ m := by
      intro m f hf
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Prod.fst_add, Prod.snd_add]
        have := hf m
        omega
    have := hsum w.1 _ hterm
    simpa [planeDist, walkPos] using this

/-- The triangle `0 < s < r < T` has area at most `T² / 2`. -/
private lemma triangle_area {T : ℝ} (hT : 0 ≤ T) :
    volume {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < T} ≤ ENNReal.ofReal (T ^ 2 / 2) := by
  have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < T} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hs : ∀ s : ℝ, volume (Prod.mk s ⁻¹' {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < T}) =
      (Set.Ioc 0 T).indicator (fun s => ENNReal.ofReal (T - s)) s := by
    intro s
    by_cases h : s ∈ Set.Ioc 0 T
    · rw [Set.indicator_of_mem h, ← Real.volume_Ioo]
      refine congrArg _ ?_
      ext r
      exact ⟨fun hr => hr.2, fun hr => ⟨h.1, hr⟩⟩
    · rw [Set.indicator_of_notMem h]
      refine measure_mono_null (t := ∅) (fun r hr => h ?_) measure_empty
      exact ⟨hr.1, (hr.2.1.trans hr.2.2).le⟩
  simp only [hs]
  rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal,
    ← intervalIntegral.integral_of_le hT]
  · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s h => sub_nonneg.2 h.2)

/-- The time set of equal positions has area between zero and `T² / 2`; the bound of the integrand
in (9.4) [disp:density:4]. -/
theorem walkMeet_bounds (X : Space) {T : ℝ} (hT : 0 ≤ T) (w : WalkSample) :
    0 ≤ walkMeet X T w ∧ walkMeet X T w ≤ T ^ 2 / 2 := by
  refine ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (by positivity) ?_⟩
  refine (measure_mono ?_).trans (triangle_area hT)
  exact fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩

/-- Two integers of absolute value below `l / 4` that agree modulo `l` are equal. -/
private lemma near_eq {l : ℕ} {a b : ℤ} (ha : 4 * a.natAbs < l) (hb : 4 * b.natAbs < l) :
    (a : ZMod l) = b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub a b l).1 h
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- Equality of two positions near the origin is the same on the torus and on the plane. -/
private lemma near_same {l : ℕ} (hl : 0 < l) {x y : Plane} (hx : 4 * planeDist x 0 < l)
    (hy : 4 * planeDist y 0 < l) : (Space.torus l hl).same x y ↔ Space.plane.same x y := by
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at hx hy
  rw [Space.same, Space.same, near_eq (by omega) (by omega), near_eq (by omega) (by omega),
    Prod.ext_iff]

/-- A path that stays within max radius `l / 4` returns and meets itself on the torus of side `l`
exactly when it does so on the plane, §9.2 [ss:density:2]. -/
theorem walk_near_same {l : ℕ} (hl : 0 < l) {T : ℝ} (hT : 0 ≤ T) {w : WalkSample}
    (hw : ∀ s : ℝ, 0 ≤ s → s ≤ T → 4 * planeDist (walkPos T w s) 0 < l) :
    (w ∈ walkReturn (Space.torus l hl) T ↔ w ∈ walkReturn Space.plane T) ∧
      walkMeet (Space.torus l hl) T w = walkMeet Space.plane T w := by
  have h0 : 4 * planeDist 0 0 < l := by simpa [planeDist] using hl
  refine ⟨near_same hl (hw T hT le_rfl) h0, ?_⟩
  rw [walkMeet, walkMeet]
  refine congrArg (fun S : Set (ℝ × ℝ) => (volume S).toReal) ?_
  ext p
  refine and_congr_right fun h1 => and_congr_right fun h2 => and_congr_right fun h3 => ?_
  exact near_same hl (hw _ h1.le (h2.trans h3).le) (hw _ (h1.trans h2).le h3.le)

end AndersonEdge
