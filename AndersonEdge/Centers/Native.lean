module

public import AndersonEdge.Centers.Charts
public import AndersonEdge.Centers.Choice
public import AndersonEdge.Native.Event

/-!
# The native field at the time `i` and the selected sites

§36.1 [inw:30.1]: the standardized native field, its law and its later values, the failure of the
tests at a candidate, and the exceptional event of the selection under the unconditional law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Anderson2D.Flow Anderson2D.Grid AndersonEdge.Lower AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

variable {l n : ℕ} {Ωs : Fin (n + 1) → Type} {κ ι : Type}

/-- The native field at the node `k`, standardized to variance one: `X = √M' Z`, with `M'` at the
elapsed time from the physical time zero at the node `n₀`, §36.1 [inw:30.1]. -/
def stdNative (g : GridNodes n) (u h : ℝ) (n₀ k : ℕ) (ω : GridSpace (Site l) n Ωs) (x : Site l) :
    ℝ :=
  √(lateM u h (gridTime g k - gridTime g n₀)) * nativeX g (1 / u) n₀ k ω x

/-- The selected site of a box: the first candidate that passes the tests of all late times, §36.1
[inw:30.1]. -/
def centerSite {k : ℕ} (q : ι → Fin (k + 1) → Site l) (F : Site l → Set (Site l → ℝ))
    (X : Site l → ℝ) (j : ι) : Site l :=
  q j (firstGood (fun c => F (q j c)) X)

open Classical in
/-- The exception of §36.1 [inw:30.1]: no candidate of some box passes, or at least `m₂` nominal
candidates of some tile fail. -/
def centerBad [Fintype ι] {k : ℕ} (A : BoxFam l κ) (B : BoxFam l ι)
    (q : ι → Fin (k + 1) → Site l) (F : Site l → Set (Site l → ℝ)) (m₂ : ℕ) :
    Set (Site l → ℝ) :=
  {X | (∃ j, ∀ c, X ∈ F (q j c)) ∨
    ∃ a, m₂ ≤ ((B.over A {a}).filter fun j => X ∈ F (q j 0)).card}

variable [NeZero l] [∀ k, MeasurableSpace (Ωs k)]

/-! ### Laws of the increments of the native field -/

/-- The standard Gaussian law is a probability law. -/
private theorem native_gauss (σ : Type) [Fintype σ] : IsProbabilityMeasure (stdGauss σ) := by
  unfold stdGauss
  infer_instance

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The time of a node, §36.1 [inw:30.1]. -/
private theorem native_time (g : GridNodes n) {m : ℕ} (hm : m < n + 1) :
    g.time ⟨m, hm⟩ = gridTime g m := by
  unfold gridTime
  exact congrArg g.time (Fin.ext (min_eq_left (Nat.lt_succ_iff.1 hm)).symm)

/-- The times of the nodes increase strictly up to the last node, §36.1 [inw:30.1]. -/
private theorem native_time_lt (g : GridNodes n) {m m' : ℕ} (h : m < m') (h' : m' ≤ n) :
    gridTime g m < gridTime g m' := by
  rw [← native_time g (by omega : m < n + 1), ← native_time g (by omega : m' < n + 1)]
  exact g.strictMono (Fin.mk_lt_mk.2 h)

/-- The variance of an increment after the physical time zero `s₀ = −2 log h`, §36.1 [inw:30.1]:
`(h²/u)(e^{−(s − s₀)} − e^{−(t − s₀)})`. -/
private theorem native_var {u h : ℝ} (hh : 0 < h) {s₀ : ℝ} (h0 : s₀ = -(2 * Real.log h))
    (s t : ℝ) : remVar (1 / u) s - remVar (1 / u) t =
      h ^ 2 / u * (Real.exp (-(s - s₀)) - Real.exp (-(t - s₀))) := by
  have e1 : Real.exp (2 * Real.log h) = h ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hh, sq]
  have e2 : ∀ r : ℝ, Real.exp (-r) = h ^ 2 * Real.exp (-(r - s₀)) := fun r => by
    rw [← e1, ← Real.exp_add, h0]
    congr 1
    ring
  unfold remVar
  rw [e2 s, e2 t]
  ring

/-- A centered Gaussian vector with independent coordinates of variance `v`, multiplied by a number
`c` with `c²v = 1`, is a standard Gaussian vector. -/
private theorem native_scale {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → Site l → ℝ}
    (hW : Measurable W) {v c : ℝ} (hv : 0 ≤ v) (hc : c ^ 2 * v = 1)
    (hl : μ.map W = Measure.pi fun _ : Site l => gaussianReal 0 v.toNNReal) :
    μ.map (fun ω x => c * W ω x) = stdGauss (Site l) := by
  have h1 : (Measure.pi fun _ : Site l => gaussianReal 0 v.toNNReal).map (fun X x => c * X x) =
      stdGauss (Site l) := by
    refine (Measure.pi_map_pi (μ := fun _ : Site l => gaussianReal 0 v.toNNReal)
      (f := fun _ y => c * y) fun _ => by fun_prop).trans ?_
    refine congrArg Measure.pi (funext fun _ => ?_)
    rw [gaussianReal_map_const_mul, mul_zero]
    refine congrArg _ (NNReal.eq ?_)
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hv]
    exact hc
  rw [← h1, ← hl, Measure.map_map (by fun_prop) hW]
  rfl

omit [NeZero l] in
/-- The native diagonal at a node is a function of the past of every later node, §36.1
[inw:30.1]. -/
private theorem native_gridX_meas (g : GridNodes n) (γ : ℝ) {m k : ℕ} (hm : m ≤ k) (x : Site l) :
    Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs => gridX g γ m ω x := by
  unfold gridX
  refine @Finset.measurable_sum _ _ _ _ _ _ (gridPast k) _ _ fun j _ => ?_
  by_cases hj : (j : ℕ) < m
  · simp only [hj, ite_true]
    have h1 : Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs => ω.2.1 j :=
      Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le j (hj.trans_le hm) le_rfl))
    exact ((measurable_const_mul _).comp (measurable_pi_apply x)).comp h1
  · simp only [hj, ite_false]
    exact measurable_const

omit [NeZero l] in
/-- The increment between two nodes is a function of the past of the later node, §36.1
[inw:30.1]. -/
private theorem native_inc_meas (g : GridNodes n) (γ : ℝ) {m k : ℕ} (hm : m ≤ k) :
    Measurable[gridPast k] fun (ω : GridSpace (Site l) n Ωs) (x : Site l) =>
      gridX g γ k ω x - gridX g γ m ω x := by
  have h1 := native_gridX_meas (l := l) (Ωs := Ωs) g γ (le_refl k)
  have h2 := native_gridX_meas (l := l) (Ωs := Ωs) g γ hm
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  exact Measurable.of_eval fun x => (h1 x).sub (h2 x)

/-- The local parameter of a positive elapsed time is positive, §36.1 [inw:30.1]. -/
private theorem native_lateM_pos {u h t : ℝ} (hu : 0 < u) (hh : 0 < h) (ht : 0 < t) :
    0 < lateM u h t := by
  have e1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  exact div_pos hu (mul_pos (pow_pos hh 2) (by linarith))

/-- The elapsed times and the amplitude of the new part, §39.1 [inw:33.1]: for `0 < r < t` the
parameters `M_r`, `M_t` and `s` satisfy `M_t/M_r = 1 − s²` and `M_t(h²/u)(e^{−r} − e^{−t}) = s²`. -/
private theorem native_amp {u h r t : ℝ} (hu : 0 < u) (hh : 0 < h) (hr : 0 < r) (ht : r < t) :
    0 < newAmp r t ∧ √(lateM u h t) = √(1 - newAmp r t ^ 2) * √(lateM u h r) ∧
      lateM u h t * (h ^ 2 / u * (Real.exp (-r) - Real.exp (-t))) = newAmp r t ^ 2 := by
  have e1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e2 : Real.exp (-t) < Real.exp (-r) := Real.exp_lt_exp.2 (by linarith)
  have hs : newAmp r t ^ 2 = (Real.exp (-r) - Real.exp (-t)) / (1 - Real.exp (-t)) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have d1 : 1 - Real.exp (-r) ≠ 0 := by linarith
  have d2 : 1 - Real.exp (-t) ≠ 0 := by linarith
  have hs' : 1 - newAmp r t ^ 2 = (1 - Real.exp (-r)) / (1 - Real.exp (-t)) := by
    rw [hs]
    field_simp
    ring
  refine ⟨Real.sqrt_pos.2 (div_pos (by linarith) (by linarith)), ?_, ?_⟩
  · rw [hs', ← Real.sqrt_mul (div_nonneg (by linarith) (by linarith))]
    unfold lateM
    congr 1
    field_simp
  · rw [hs]
    unfold lateM
    field_simp

/-! ### The native field at a node -/

/-- The standardized native field is a standard Gaussian vector under the unconditional law, and it
is a function of the past of its node, §36.1 [inw:30.1]. -/
theorem stdNative_law (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {u h : ℝ} (hu : 0 < u) (hh : 0 < h) {n₀ k : ℕ} (hn : n₀ < k) (hk : k ≤ n)
    (h0 : gridTime g n₀ = -(2 * Real.log h)) :
    (gridMeasure P).map (stdNative (l := l) (Ωs := Ωs) g u h n₀ k) = stdGauss (Site l) ∧
      Measurable[gridPast k] (stdNative (l := l) (Ωs := Ωs) g u h n₀ k) := by
  have hr : 0 < gridTime g k - gridTime g n₀ := sub_pos.2 (native_time_lt g hn hk)
  have e1 : Real.exp (-(gridTime g k - gridTime g n₀)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hm := native_inc_meas (l := l) (Ωs := Ωs) g (1 / u) hn.le
  have hlaw := (gridX_increment (ι := Site l) P g (one_div_pos.2 hu) ⟨n₀, by omega⟩ ⟨k, by omega⟩
    (Fin.mk_le_mk.2 hn.le)).2
  rw [native_time, native_time, native_var hh h0, sub_self, neg_zero, Real.exp_zero] at hlaw
  constructor
  · refine native_scale (hm.mono (gridPast_le k) le_rfl)
      (mul_nonneg (by positivity) (by linarith)) ?_ hlaw
    have d1 : 1 - Real.exp (-(gridTime g k - gridTime g n₀)) ≠ 0 := by linarith
    rw [Real.sq_sqrt (native_lateM_pos hu hh hr).le]
    unfold lateM
    field_simp
  · let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
    exact Measurable.of_eval fun x => ((measurable_pi_apply x).comp hm).const_mul _

/-- The later value `X' = aX + sZ`, `a² + s² = 1`, with a standard Gaussian vector `Z` that is
independent of the past, §39.1 [inw:33.1]; `s` is `newAmp` of the two elapsed times. -/
theorem stdNative_split (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {u h : ℝ} (hu : 0 < u) (hh : 0 < h) {n₀ k k' : ℕ} (hn : n₀ < k)
    (hk : k < k') (hk' : k' ≤ n) (h0 : gridTime g n₀ = -(2 * Real.log h)) :
    let s := newAmp (gridTime g k - gridTime g n₀) (gridTime g k' - gridTime g n₀)
    ∃ Z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable Z ∧
      (gridMeasure P).map Z = stdGauss (Site l) ∧
      Indep (gridPast k) (MeasurableSpace.comap Z inferInstance) (gridMeasure P) ∧
      ∀ ω x, stdNative g u h n₀ k' ω x = √(1 - s ^ 2) * stdNative g u h n₀ k ω x + s * Z ω x := by
  intro s
  have hr : 0 < gridTime g k - gridTime g n₀ :=
    sub_pos.2 (native_time_lt g hn (hk.le.trans hk'))
  have ht : gridTime g k - gridTime g n₀ < gridTime g k' - gridTime g n₀ :=
    sub_lt_sub_right (native_time_lt g hk hk') _
  obtain ⟨a1, a2, a3⟩ := native_amp hu hh hr ht
  have hs0 : s ≠ 0 := a1.ne'
  have e2 := Real.exp_lt_exp.2 (neg_lt_neg ht)
  have e3 : Real.exp (-(gridTime g k' - gridTime g n₀)) < 1 :=
    Real.exp_lt_one_iff.2 (by linarith)
  have hm := (native_inc_meas (l := l) (Ωs := Ωs) g (1 / u) hk.le).mono (gridPast_le k') le_rfl
  obtain ⟨hind, hlaw⟩ := gridX_increment (ι := Site l) P g (one_div_pos.2 hu) ⟨k, by omega⟩
    ⟨k', by omega⟩ (Fin.mk_le_mk.2 hk.le)
  rw [native_time, native_time, native_var hh h0] at hlaw
  have hc : Measurable fun (X : Site l → ℝ) (x : Site l) =>
      √(lateM u h (gridTime g k' - gridTime g n₀)) / s * X x := by fun_prop
  refine ⟨fun ω x => √(lateM u h (gridTime g k' - gridTime g n₀)) / s *
      (gridX g (1 / u) k' ω x - gridX g (1 / u) k ω x), hc.comp hm, ?_, ?_, fun ω x => ?_⟩
  · refine native_scale hm (mul_nonneg (by positivity) (by linarith)) ?_ hlaw
    rw [div_pow, Real.sq_sqrt (native_lateM_pos hu hh (hr.trans ht)).le,
      div_mul_eq_mul_div, a3]
    exact div_self (pow_ne_zero 2 hs0)
  · refine indep_of_indep_of_le_right hind (Measurable.comap_le ?_)
    exact hc.comp (comap_measurable _)
  · have h1 : s * (√(lateM u h (gridTime g k' - gridTime g n₀)) / s *
        (gridX g (1 / u) k' ω x - gridX g (1 / u) k ω x)) =
        √(lateM u h (gridTime g k' - gridTime g n₀)) *
          (gridX g (1 / u) k' ω x - gridX g (1 / u) k ω x) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hs0]
    have h2 : √(1 - s ^ 2) * (√(lateM u h (gridTime g k - gridTime g n₀)) *
        (gridX g (1 / u) k ω x - gridX g (1 / u) n₀ ω x)) =
        √(lateM u h (gridTime g k' - gridTime g n₀)) *
          (gridX g (1 / u) k ω x - gridX g (1 / u) n₀ ω x) := by
      rw [← mul_assoc, ← a2]
    unfold stdNative nativeX
    rw [h1, h2]
    ring

/-! ### The selection -/

/-- The probability of the exception for a standard Gaussian field, §36.1 [inw:30.1]: with at most
`N_a` boxes in each tile, `p` for each test and `K` tiles it is at most
`KN_ap^{k+1} + K(N_ap)^{m₂}`. -/
theorem centerBad_prob {h Lc H₀ : ℝ} [Fintype κ] {A : BoxFam l κ} [Fintype ι] {B : BoxFam l ι}
    (hB : CenterBoxes h Lc H₀ A B) {m k : ℕ} {q : ι → Fin (k + 1) → Site l} (hq : CandFam m k B q)
    {F : Site l → Set (Site l → ℝ)} (hF : ∀ c, MeasurableSet (F c))
    (hr : ∀ c (X X' : Site l → ℝ), (∀ x, torusDist c x ≤ m → X x = X' x) → (X ∈ F c ↔ X' ∈ F c))
    {p Na K : ℝ} (hp : 0 ≤ p) (hP : ∀ c, stdGauss (Site l) (F c) ≤ ENNReal.ofReal p)
    (hN : ∀ a, ((B.over A {a}).card : ℝ) ≤ Na) (hK : (Fintype.card κ : ℝ) ≤ K) (m₂ : ℕ) :
    MeasurableSet (centerBad A B q F m₂) ∧
      stdGauss (Site l) (centerBad A B q F m₂) ≤
        ENNReal.ofReal (K * Na * p ^ (k + 1) + K * (Na * p) ^ m₂) := by
  classical
  have := native_gauss (Site l)
  have hind : iIndepSet (fun i : ι × Fin (k + 1) => F (q i.1 i.2)) (stdGauss (Site l)) := by
    refine tests_indep (fun _ : Site l => gaussianReal 0 1)
      (fun i : ι × Fin (k + 1) => univ.filter fun x => torusDist (q i.1 i.2) x ≤ m) ?_ _
      (fun i => hF _) fun i X X' h => hr _ X X' fun x hx => h x (by simpa using hx)
    rintro ⟨j, c⟩ ⟨j', c'⟩ hne
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    simp only [mem_filter, mem_univ, true_and] at hx hx'
    by_cases hj : j = j'
    · subst hj
      exact hne (by rw [hq.apart j c c' x hx hx'])
    · exact Finset.disjoint_left.1 (hB.disjoint j j' hj) (hq.inside _ _ _ hx) (hq.inside _ _ _ hx')
  have hsub : ∀ {τ : Type} {f : τ → ι × Fin (k + 1)}, Function.Injective f →
      iIndepSet (fun i => F (q (f i).1 (f i).2)) (stdGauss (Site l)) := fun {τ} {f} hf => by
    have := iIndepSet.precomp (s := fun i : ι × Fin (k + 1) => F (q i.1 i.2)) hf hind
    exact this
  have hκ : Nonempty κ := by
    obtain ⟨j, -⟩ := hB.cover 0
    exact ⟨(hB.tile j).choose⟩
  have hNa : 0 ≤ Na := (Nat.cast_nonneg _).trans (hN hκ.some)
  have hK0 : 0 ≤ K := (Nat.cast_nonneg _).trans hK
  have hcard : (Fintype.card ι : ℝ) ≤ K * Na := by
    have h1 : (univ : Finset ι) ⊆ univ.biUnion fun a => B.over A {a} := fun j _ => by
      obtain ⟨a, ha⟩ := hB.tile j
      exact mem_biUnion.2 ⟨a, mem_univ _, by simpa [BoxFam.over] using ha⟩
    have h2 : (Fintype.card ι : ℝ) ≤ ∑ a, ((B.over A {a}).card : ℝ) := by
      have := (card_le_card h1).trans card_biUnion_le
      rw [card_univ] at this
      exact_mod_cast this
    refine h2.trans ((sum_le_sum fun a _ => hN a).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hK hNa
  have e : centerBad A B q F m₂ = {X | ∃ j, ∀ c, X ∈ F (q j c)} ∪
      ⋃ a, {X | m₂ ≤ ((B.over A {a}).filter fun j => X ∈ F (q j 0)).card} := by
    ext X; simp [centerBad]
  have hcm : ∀ a, MeasurableSet
      {X : Site l → ℝ | m₂ ≤ ((B.over A {a}).filter fun j => X ∈ F (q j 0)).card} := by
    intro a
    have : Measurable fun X : Site l → ℝ =>
        ((B.over A {a}).filter fun j => X ∈ F (q j 0)).card := by
      simp only [card_filter]
      exact Finset.measurable_sum _ fun j _ =>
        Measurable.ite (hF _) measurable_const measurable_const
    exact measurableSet_le measurable_const this
  have hexc : MeasurableSet {X : Site l → ℝ | ∃ j, ∀ c, X ∈ F (q j c)} := by
    have : {X : Site l → ℝ | ∃ j, ∀ c, X ∈ F (q j c)} = ⋃ j, ⋂ c, F (q j c) := by ext; simp
    rw [this]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iInter fun c => hF _
  refine ⟨e ▸ hexc.union (MeasurableSet.iUnion hcm), ?_⟩
  rw [e, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (no_success (F := fun j c => F (q j c)) (fun j c => hF _)
      (fun j => hsub (f := fun c => (j, c)) fun c c' h => (Prod.mk.inj h).2)
      fun j c => hP _).trans ?_
    rw [← ENNReal.ofReal_pow hp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
  · refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    have h1 : ∀ a ∈ (univ : Finset κ), stdGauss (Site l)
        {X : Site l → ℝ | m₂ ≤ ((B.over A {a}).filter fun j => X ∈ F (q j 0)).card} ≤
        ENNReal.ofReal ((Na * p) ^ m₂) := fun a _ => by
      refine (many_failures (B.over A {a}) (F := fun j => F (q j 0)) (fun j => hF _)
        (hsub (f := fun j => (j, 0)) fun c c' h => (Prod.mk.inj h).1) (fun j => hP _) m₂).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_pow (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hN a) hp) _)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK (by positivity))

/-- The selection is a measurable function of the field; off the exception every selected site
passes its tests, and fewer than `m₂` boxes of each tile are moved, §36.1 [inw:30.1]. -/
theorem centerSite_spec {k : ℕ} (A : BoxFam l κ) [Fintype ι] (B : BoxFam l ι)
    (q : ι → Fin (k + 1) → Site l) {F : Site l → Set (Site l → ℝ)}
    (hF : ∀ c, MeasurableSet (F c)) (m₂ : ℕ) : open Classical in
    (∀ j, Measurable fun X => centerSite q F X j) ∧
      ∀ X ∉ centerBad A B q F m₂, (∀ j, X ∉ F (centerSite q F X j)) ∧
        ∀ a, ((B.over A {a}).filter fun j => centerSite q F X j ≠ q j 0).card < m₂ := by
  classical
  refine ⟨fun j => (measurable_from_top (f := q j)).comp (firstGood_meas fun c => hF (q j c)),
    fun X hX => ?_⟩
  simp only [centerBad, Set.mem_ofPred_eq, not_or, not_exists, not_forall, not_le] at hX
  refine ⟨fun j => ?_, fun a => lt_of_le_of_lt (card_le_card fun j hj => ?_) (hX.2 a)⟩
  · obtain ⟨c, hc⟩ := hX.1 j
    exact (firstGood_spec (fun c => F (q j c)) X).1 ⟨c, hc⟩
  · rw [mem_filter] at hj ⊢
    refine ⟨hj.1, (firstGood_spec (fun c => F (q j c)) X).2 fun h0 => hj.2 ?_⟩
    rw [centerSite, h0]

end AndersonEdge
