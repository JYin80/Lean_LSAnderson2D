module

public import AndersonEdge.Lower.TreeBound
public import Anderson2D.Forest.Cutoff

/-!
# The probability that a deterministic component is incoming (§31.3)

The premises (31.1) [eq:R1] and (31.6) [eq:R6] as a record, the backward integration over the
ordinary failures, (31.9) [eq:R9] and its sum over all sets and levels. The first `σ`-algebra of the
filtration is the warm one; the `n`-th one contains the tests of the levels up to `n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Forest

noncomputable section

namespace AndersonEdge.Lower

/-! ### Functions of the charges with finitely many values -/

section Charges

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- A function with finitely many values, whose rule depends measurably on a finite parameter. -/
private theorem forestLaw_bind {β γ : Type*} [Finite β] {f : Ω → β}
    (hf : Measurable[m, ⊤] f) {g : β → Ω → γ} (hg : ∀ i, Measurable[m, ⊤] (g i)) :
    Measurable[m, ⊤] fun ω => g (f ω) ω := by
  intro s _
  have h : (fun ω => g (f ω) ω) ⁻¹' s = ⋃ i, f ⁻¹' {i} ∩ g i ⁻¹' s := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iUnion fun i =>
    (hf (MeasurableSpace.measurableSet_top)).inter (hg i (MeasurableSpace.measurableSet_top))

/-- A filtered finite set is measurable if every condition is an event. -/
private theorem forestLaw_filter {β : Type*} [Finite β] (X : Finset β)
    {p : Ω → β → Prop} [∀ ω, DecidablePred (p ω)] (hp : ∀ y, MeasurableSet[m] {ω | p ω y}) :
    Measurable[m, ⊤] fun ω => X.filter (p ω) := by
  classical
  let _ : MeasurableSpace (Finset β) := ⊤
  refine @measurable_to_countable' _ _ _ _ m _ fun T => ?_
  have h : (fun ω => X.filter (p ω)) ⁻¹' {T} = ⋂ y, {ω | (y ∈ X ∧ p ω y) ↔ y ∈ T} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Finset.ext_iff, Finset.mem_filter]
  rw [h]
  refine MeasurableSet.iInter fun y => ?_
  by_cases h1 : y ∈ X <;> by_cases h2 : y ∈ T <;>
    simp only [h1, h2, true_and, false_and, iff_true, iff_false]
  · exact hp y
  · exact (hp y).compl
  · exact MeasurableSet.const _
  · exact MeasurableSet.const _

private theorem forestLaw_event {β : Type*} {f : Ω → β}
    (hf : Measurable[m, ⊤] f) (p : β → Prop) : MeasurableSet[m] {ω | p (f ω)} :=
  hf (t := {i | p i}) MeasurableSpace.measurableSet_top

private theorem forestLaw_imp {p q : Ω → Prop} (hp : MeasurableSet[m] {ω | p ω})
    (hq : MeasurableSet[m] {ω | q ω}) : MeasurableSet[m] {ω | p ω → q ω} := by
  have h : {ω | p ω → q ω} = {ω | p ω}ᶜ ∪ {ω | q ω} := by
    ext ω
    exact imp_iff_not_or
  rw [h]
  exact hp.compl.union hq

private theorem forestLaw_comp {β γ : Type*} [mγ : MeasurableSpace γ] {f : Ω → β}
    (hf : Measurable[m, ⊤] f) (g : β → γ) : Measurable[m, mγ] fun ω => g (f ω) :=
  fun s _ => hf (t := g ⁻¹' s) MeasurableSpace.measurableSet_top

variable {α : Type*} {B : Ω → α → ℝ}

private theorem forestLaw_weight (hB : ∀ x, Measurable[m] fun ω => B ω x) (P : Finset α) :
    Measurable[m] fun ω => ∑ x ∈ P, B ω x :=
  Finset.measurable_fun_sum P fun x _ => hB x

variable [Fintype α]

private theorem forestLaw_static (hB : ∀ x, Measurable[m] fun ω => B ω x) (Λ : LevelData)
    (ds : α → α → ℝ) (n : ℕ) : Measurable[m, ⊤] fun ω => staticSet Λ ds (B ω) n := by
  classical
  unfold staticSet
  induction n with
  | zero =>
    simp only [staticSel]
    exact forestLaw_filter _ fun x => measurableSet_lt measurable_const (hB x)
  | succ n ih =>
    simp only [staticSel]
    refine forestLaw_bind ih (g := fun X ω => X.filter fun x => Λ.drop * Λ.cut (n + 1) <
      compWeight (distGraph ds (Real.exp (11 * Λ.time (n + 1)))) X (B ω) x) fun X => ?_
    refine forestLaw_filter _ fun x => measurableSet_lt measurable_const ?_
    unfold compWeight
    exact forestLaw_weight hB _

private theorem forestLaw_graph (hB : ∀ x, Measurable[m] fun ω => B ω x) (Λ : LevelData)
    (ds : α → α → ℝ) (n : ℕ) : Measurable[m, ⊤] fun ω => actGraph Λ ds (B ω) n := by
  unfold actGraph
  exact @forestLaw_comp _ _ _ _ ⊤ _ (forestLaw_static hB Λ ds Λ.ord) fun C : Finset α =>
    distGraph ds (Real.exp (10 * Λ.time n)) ⊔ SimpleGraph.fromRel fun x y =>
      n ≤ Λ.ord ∧ x ∈ C ∧ y ∈ C ∧ ds x y ≤ Real.exp (11 * Λ.time n)

private theorem forestLaw_eligible (hB : ∀ x, Measurable[m] fun ω => B ω x) (Λ : LevelData)
    (ds : α → α → ℝ) (n : ℕ) (P : Finset α) :
    MeasurableSet[m] {ω | Eligible Λ ds (B ω) n P} :=
  (forestLaw_event (forestLaw_static hB Λ ds Λ.ord) fun C => Disjoint P C).inter
    (measurableSet_le (forestLaw_weight hB P) measurable_const)

open Classical in
/-- The eligible parts of `S` at level `n` are known with the charges. -/
private theorem forestLaw_parts (hB : ∀ x, Measurable[m] fun ω => B ω x) (Λ : LevelData)
    (ds : α → α → ℝ) (n : ℕ) (S : Finset α) : Measurable[m, ⊤] fun ω =>
      (partsIn (actGraph Λ ds (B ω) n) S).filter fun P => Eligible Λ ds (B ω) n P :=
  forestLaw_bind (forestLaw_graph hB Λ ds n)
    (g := fun G ω => (partsIn G S).filter fun P => Eligible Λ ds (B ω) n P)
    fun _ => forestLaw_filter _ fun P => forestLaw_eligible hB Λ ds n P

private theorem forestLaw_eligNum (hB : ∀ x, Measurable[m] fun ω => B ω x) (Λ : LevelData)
    (ds : α → α → ℝ) (n : ℕ) (S : Finset α) :
    Measurable[m] fun ω => (eligNum Λ ds (B ω) n S : ℝ) := by
  classical
  unfold eligNum
  exact forestLaw_comp (forestLaw_parts hB Λ ds n S) fun 𝒬 : Finset (Finset α) => (𝒬.card : ℝ)

private theorem forestLaw_failSum (hB : ∀ x, Measurable[m] fun ω => B ω x) (Λ : LevelData)
    (ds : α → α → ℝ) (r : ℕ) (S : Finset α) :
    Measurable[m] fun ω => failSum Λ ds (B ω) r S := by
  unfold failSum
  exact Finset.measurable_fun_sum _ fun n _ => (forestLaw_eligNum hB Λ ds n S).mul_const _

end Charges

/-! ### The law and the incoming event -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

section Law

variable {α : Type*} [Fintype α]

/-- The premises of §31.3 on the law. `Fail n Q` is the failure of the part `Q` at level `n`, and
`guard n` the common estimates through the test of level `n`. The moment (31.1) [eq:R1] is taken
with the right side `e^{−λ|S|}` of (32.4) [eq:L9], `λ = H_act/128`. -/
structure ForestLaw (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (Λ : LevelData) (ds : α → α → ℝ)
    (B : Ω → α → ℝ) (Fail : ℕ → Finset α → Set Ω) (guard : ℕ → Set Ω) (a b h lam : ℝ) : Prop where
  /-- The charges are measurable at the end of the warm stage. -/
  charge_meas : ∀ x, Measurable[ℱ 0] fun ω => B ω x
  /-- The charges are nonnegative. -/
  charge_nonneg : ∀ ω x, 0 ≤ B ω x
  /-- A positive charge is at least `h = H_act`, §31. -/
  charge_floor : ∀ ω x, 0 < B ω x → h ≤ B ω x
  /-- The test of level `n` is known at level `n`. -/
  fail_meas : ∀ n Q, MeasurableSet[ℱ n] (Fail n Q)
  /-- The common estimates through the test of level `n` are known at level `n`. -/
  guard_meas : ∀ n, MeasurableSet[ℱ n] (guard n)
  /-- (31.1) [eq:R1] with the right side of (32.4) [eq:L9]. -/
  moment : ∀ S : Finset α, S.Nonempty →
    ∫⁻ ω in {ω | ∀ x ∈ S, 0 < B ω x}, ENNReal.ofReal (Real.exp (a * ∑ x ∈ S, B ω x)) ∂P ≤
      ENNReal.ofReal (Real.exp (-(lam * S.card)))
  /-- (31.6) [eq:R6]: the joint failure of eligible parts that are specified at the incoming time.
  -/
  joint : ∀ n, 1 ≤ n → n ≤ Λ.ord → ∀ (𝒬 : Finset (Finset α)) (E : Set Ω),
    MeasurableSet[ℱ (n - 1)] E →
    (∀ ω ∈ E, ∀ Q ∈ 𝒬, Eligible Λ ds (B ω) n Q ∧ Q ∈ partsIn (actGraph Λ ds (B ω) n)
      (alive Λ ds (B ω) (fun k R => ω ∈ Fail k R) (n - 1))) →
    P (E ∩ (guard n ∩ ⋂ Q ∈ 𝒬, Fail n Q)) ≤
      ENNReal.ofReal (Real.exp (-(b * (𝒬.card * Λ.cost n)))) * P E

/-- The event that `S` is incoming at level `r` on the estimates of the earlier levels. -/
def incomingSet (Λ : LevelData) (ds : α → α → ℝ) (B : Ω → α → ℝ) (Fail : ℕ → Finset α → Set Ω)
    (guard : ℕ → Set Ω) (r : ℕ) (S : Finset α) : Set Ω :=
  {ω | Incoming Λ ds (B ω) (fun k R => ω ∈ Fail k R) r S ∧ ∀ n, 1 ≤ n → n < r → ω ∈ guard n}

/-- The surviving set after level `n` is known at level `n`. -/
private theorem forestLaw_alive {ℱ : Filtration ℕ mΩ} {B : Ω → α → ℝ}
    {Fail : ℕ → Finset α → Set Ω} (hB : ∀ x, Measurable[ℱ 0] fun ω => B ω x)
    (hF : ∀ n Q, MeasurableSet[ℱ n] (Fail n Q)) (Λ : LevelData) (ds : α → α → ℝ) (n : ℕ) :
    Measurable[ℱ n, ⊤] fun ω => alive Λ ds (B ω) (fun k R => ω ∈ Fail k R) n := by
  classical
  induction n with
  | zero =>
    simp only [alive]
    exact forestLaw_filter _ fun x => measurableSet_lt measurable_const (hB x)
  | succ n ih =>
    have hBn : ∀ x, Measurable[ℱ (n + 1)] fun ω => B ω x :=
      fun x => (hB x).mono (ℱ.mono (Nat.zero_le _)) le_rfl
    have ih' := ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl
    simp only [alive]
    refine forestLaw_bind ih' (g := fun A ω => A.filter fun x =>
      if n + 1 ≤ Λ.ord then
        Eligible Λ ds (B ω) (n + 1) (partOf (actGraph Λ ds (B ω) (n + 1)) A x) →
          ω ∈ Fail (n + 1) (partOf (actGraph Λ ds (B ω) (n + 1)) A x)
      else Λ.cut (n + 1) < ∑ y ∈ partOf (actGraph Λ ds (B ω) (n + 1)) A x, B ω y) fun A => ?_
    refine forestLaw_bind (forestLaw_graph hBn Λ ds (n + 1)) (g := fun G ω => A.filter fun x =>
      if n + 1 ≤ Λ.ord then
        Eligible Λ ds (B ω) (n + 1) (partOf G A x) → ω ∈ Fail (n + 1) (partOf G A x)
      else Λ.cut (n + 1) < ∑ y ∈ partOf G A x, B ω y) fun G => ?_
    refine forestLaw_filter _ fun x => ?_
    by_cases hn : n + 1 ≤ Λ.ord
    · simp only [hn, ite_true]
      exact forestLaw_imp (forestLaw_eligible hBn Λ ds (n + 1) _) (hF (n + 1) _)
    · simp only [hn, ite_false]
      exact measurableSet_lt measurable_const (forestLaw_weight hBn _)

/-! ### The backward integration -/

/-- The sum over the levels before `r`, with the rate `0` at the late rounds, is `F_r(S)`. -/
private theorem forestLaw_rate (Λ : LevelData) (ds : α → α → ℝ) (B : α → ℝ) (r : ℕ)
    (S : Finset α) : ∑ k ∈ Finset.range (r - 1),
      (if k + 1 ≤ Λ.ord then (eligNum Λ ds B (k + 1) S : ℝ) * Λ.cost (k + 1) else 0) =
        failSum Λ ds B r S := by
  unfold failSum
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => ?_) (fun _ _ _ _ h => by omega)
    (fun n hn => ?_) fun _ _ => rfl
  · rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_Ico, lt_min_iff]
    omega
  · rw [Finset.mem_Ico, lt_min_iff] at hn
    exact ⟨n - 1, by rw [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩

open Classical in
/-- One level: the eligible parts of `S` are true parts and all fail, on the guard of the level. -/
private theorem forestLaw_step {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Λ : LevelData}
    {ds : α → α → ℝ} {B : Ω → α → ℝ} {Fail : ℕ → Finset α → Set Ω} {guard : ℕ → Set Ω}
    {a b h lam : ℝ} (hL : ForestLaw P ℱ Λ ds B Fail guard a b h lam) {k : ℕ} (hk : k + 1 ≤ Λ.ord)
    (S : Finset α) {Adm : Set Ω} (hAdm : MeasurableSet[ℱ k] Adm)
    (hparts : ∀ ω ∈ Adm, ∀ Q ∈ (partsIn (actGraph Λ ds (B ω) (k + 1)) S).filter
      fun Q => Eligible Λ ds (B ω) (k + 1) Q, Q ∈ partsIn (actGraph Λ ds (B ω) (k + 1))
        (alive Λ ds (B ω) (fun j R => ω ∈ Fail j R) k))
    (E : Set Ω) (hE : MeasurableSet[ℱ k] E) :
    P (E ∩ (Adm ∩ (guard (k + 1) ∩ {ω | ∀ Q ∈ (partsIn (actGraph Λ ds (B ω) (k + 1)) S).filter
      fun Q => Eligible Λ ds (B ω) (k + 1) Q, ω ∈ Fail (k + 1) Q}))) ≤
      ∫⁻ ω in E, ENNReal.ofReal
        (Real.exp (-(b * ((eligNum Λ ds (B ω) (k + 1) S : ℝ) * Λ.cost (k + 1))))) ∂P := by
  have hBk : ∀ x, Measurable[ℱ k] fun ω => B ω x :=
    fun x => (hL.charge_meas x).mono (ℱ.mono (Nat.zero_le _)) le_rfl
  have hpre : ∀ 𝒬 : Finset (Finset α), MeasurableSet[ℱ k]
      ((fun ω => (partsIn (actGraph Λ ds (B ω) (k + 1)) S).filter
        fun Q => Eligible Λ ds (B ω) (k + 1) Q) ⁻¹' {𝒬}) := fun 𝒬 =>
    forestLaw_parts hBk Λ ds (k + 1) S MeasurableSpace.measurableSet_top
  refine stepBound_of_joint P (ℱ k) (ℱ.le k) (fun ω =>
    (partsIn (actGraph Λ ds (B ω) (k + 1)) S).filter fun Q => Eligible Λ ds (B ω) (k + 1) Q)
    hpre _ (fun 𝒬 => (𝒬.card : ℝ) * Λ.cost (k + 1)) b (fun 𝒬 E' hE' => ?_) E hE
  have hj := hL.joint (k + 1) (by omega) hk 𝒬 _ ((hE'.inter hAdm).inter (hpre 𝒬)) (by
    rintro ω ⟨⟨-, hA⟩, hω⟩ Q hQ
    have hQ' := hω.symm.subset hQ
    exact ⟨(Finset.mem_filter.1 hQ').2, hparts ω hA Q hQ'⟩)
  refine (measure_mono ?_).trans (hj.trans (mul_le_mul_right (measure_mono ?_) _))
  · rintro ω ⟨h1, ⟨h2, h3, h4⟩, h5⟩
    exact ⟨⟨⟨h1, h2⟩, h5⟩, h3, Set.mem_iInter₂.2 fun Q hQ => h4 Q (h5.symm.subset hQ)⟩
  · exact fun ω hω => hω.1.1

/-- The backward integration of (31.6) [eq:R6] after (31.7) [eq:R7]: conditional on the warm data,
`S` is incoming at level `r` with probability at most `e^{−bF_r(S)}`. -/
theorem incoming_integral {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last) {ds : α → α → ℝ} {B : Ω → α → ℝ}
    {Fail : ℕ → Finset α → Set Ω} {guard : ℕ → Set Ω} {a b h lam : ℝ}
    (hL : ForestLaw P ℱ Λ ds B Fail guard a b h lam) {r : ℕ} (hr : 1 ≤ r) (hrl : r ≤ last)
    (S : Finset α) (E : Set Ω) (hE : MeasurableSet[ℱ 0] E) :
    P (incomingSet Λ ds B Fail guard r S ∩ E) ≤
      ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-(b * failSum Λ ds (B ω) r S))) ∂P := by
  classical
  have hB := hL.charge_meas
  -- the eligible parts of `S` at level `k + 1`
  let presc : ℕ → Ω → Finset (Finset α) := fun k ω =>
    (partsIn (actGraph Λ ds (B ω) (k + 1)) S).filter fun Q => Eligible Λ ds (B ω) (k + 1) Q
  let Adm : ℕ → Set Ω := fun k => {ω | k + 1 ≤ Λ.ord → ∀ Q ∈ presc k ω,
    Q ∈ partsIn (actGraph Λ ds (B ω) (k + 1)) (alive Λ ds (B ω) (fun j R => ω ∈ Fail j R) k)}
  let Bad : ℕ → Set Ω := fun k => Adm k ∩ {ω | k + 1 ≤ Λ.ord →
    ω ∈ guard (k + 1) ∧ ∀ Q ∈ presc k ω, ω ∈ Fail (k + 1) Q}
  let q : ℕ → Ω → ℝ := fun k ω =>
    if k + 1 ≤ Λ.ord then (eligNum Λ ds (B ω) (k + 1) S : ℝ) * Λ.cost (k + 1) else 0
  have hBk : ∀ k x, Measurable[ℱ k] fun ω => B ω x :=
    fun k x => (hB x).mono (ℱ.mono (Nat.zero_le _)) le_rfl
  have hpre : ∀ k j, Measurable[ℱ j, ⊤] (presc k) := fun k j =>
    forestLaw_parts (hBk j) Λ ds (k + 1) S
  have hAdm : ∀ k, MeasurableSet[ℱ k] (Adm k) := by
    intro k
    refine forestLaw_imp (MeasurableSet.const (k + 1 ≤ Λ.ord)) ?_
    refine forestLaw_event (p := fun p : Prop => p) (f := fun ω => ∀ Q ∈ presc k ω,
      Q ∈ partsIn (actGraph Λ ds (B ω) (k + 1))
        (alive Λ ds (B ω) (fun j R => ω ∈ Fail j R) k)) ?_
    refine forestLaw_bind (hpre k k) (g := fun 𝒬 ω => ∀ Q ∈ 𝒬,
      Q ∈ partsIn (actGraph Λ ds (B ω) (k + 1))
        (alive Λ ds (B ω) (fun j R => ω ∈ Fail j R) k)) fun 𝒬 => ?_
    refine forestLaw_bind (forestLaw_graph (hBk k) Λ ds (k + 1)) (g := fun G ω => ∀ Q ∈ 𝒬,
      Q ∈ partsIn G (alive Λ ds (B ω) (fun j R => ω ∈ Fail j R) k)) fun G => ?_
    exact @forestLaw_comp _ _ _ _ ⊤ _ (forestLaw_alive hB hL.fail_meas Λ ds k)
      fun A => ∀ Q ∈ 𝒬, Q ∈ partsIn G A
  have hBad : ∀ k, MeasurableSet[ℱ (k + 1)] (Bad k) := by
    intro k
    refine (ℱ.mono (Nat.le_succ k) _ (hAdm k)).inter ?_
    have h : {ω | ∀ Q ∈ presc k ω, ω ∈ Fail (k + 1) Q} =
        ⋃ 𝒬, presc k ⁻¹' {𝒬} ∩ ⋂ Q ∈ 𝒬, Fail (k + 1) Q := by
      ext ω
      simp
    have h1 : MeasurableSet[ℱ (k + 1)] {ω | ∀ Q ∈ presc k ω, ω ∈ Fail (k + 1) Q} := by
      rw [h]
      exact MeasurableSet.iUnion fun 𝒬 => (hpre k (k + 1) MeasurableSpace.measurableSet_top).inter
        (Finset.measurableSet_biInter _ fun Q _ => hL.fail_meas (k + 1) Q)
    exact forestLaw_imp (q := fun ω => ω ∈ guard (k + 1) ∧ ∀ Q ∈ presc k ω, ω ∈ Fail (k + 1) Q)
      (MeasurableSet.const (k + 1 ≤ Λ.ord)) ((hL.guard_meas (k + 1)).inter h1)
  have hq : ∀ k, Measurable[ℱ 0] (q k) := by
    intro k
    by_cases hk : k + 1 ≤ Λ.ord
    · simp only [q, hk, ite_true]
      exact (forestLaw_eligNum hB Λ ds (k + 1) S).mul_const _
    · simp only [q, hk, ite_false]
      exact measurable_const
  have hstep : ∀ k, ∀ E', MeasurableSet[ℱ k] E' → E' ⊆ Adm k → P (E' ∩ Bad k) ≤
      ∫⁻ ω in E', ENNReal.ofReal (Real.exp (-(b * q k ω))) ∂P := by
    intro k E' hE' _
    by_cases hk : k + 1 ≤ Λ.ord
    · simp only [q, hk, ite_true]
      refine (measure_mono ?_).trans (forestLaw_step hL hk S (hAdm k) (fun ω hω => hω hk) E' hE')
      rintro ω ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3 hk⟩
    · simp only [q, hk, ite_false, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
        setLIntegral_one]
      exact measure_mono Set.inter_subset_left
  have htower := failure_tower P ℱ Adm Bad q b hAdm (fun _ => Set.inter_subset_left) hBad hq hstep
    (r - 1) E hE
  simp only [q, forestLaw_rate] at htower
  refine (measure_mono ?_).trans htower
  rintro ω ⟨⟨hinc, hguard⟩, hω⟩
  refine ⟨hω, Set.mem_iInter₂.2 fun k hk => ?_⟩
  have hkr : k + 1 < r := by have := Finset.mem_range.1 hk; omega
  refine ⟨fun _ Q hQ => ?_, fun hko => ⟨hguard (k + 1) (by omega) hkr, fun Q hQ => ?_⟩⟩
  · exact (incoming_parts hΛ ds (B ω) _ hr hrl hinc).2.2 (k + 1) (by omega) hkr
      (Finset.mem_filter.1 hQ).1
  · exact (incoming_history hΛ ds (B ω) _ hrl hinc (by omega) hkr
      (Finset.mem_filter.1 hQ).1).1 hko (Finset.mem_filter.1 hQ).2

end Law

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]

private theorem forestLaw_failSum_nonneg {Λ : LevelData} {last : ℕ} (hΛ : LevelSteps Λ last)
    {α : Type*} [Fintype α] (ds : α → α → ℝ) (B : α → ℝ) (r : ℕ) (S : Finset α) :
    0 ≤ failSum Λ ds B r S := by
  have htime : ∀ n, 1 ≤ n → n ≤ last → 2 ≤ Λ.time n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => hΛ.two_le
    | succ n hn ih =>
      intro hnl
      have h1 := ih (by omega)
      have h2 := hΛ.step n hn (by omega)
      linarith
  unfold failSum
  refine Finset.sum_nonneg fun n hn => mul_nonneg (Nat.cast_nonneg _) ?_
  rw [Finset.mem_Ico, lt_min_iff] at hn
  have h1 := htime n hn.1 (by have := hΛ.ord_le; omega)
  unfold LevelData.cost
  exact div_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))

/-- (31.9) [eq:R9] for one deterministic set: the exponent is `−𝒟(S) − ΓT/2 − λ|S|/4`. -/
theorem incoming_cutoff {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Λ : LevelData} {last : ℕ} {a b h lam : ℝ} (hΛ : ForestRows Λ last a b h)
    {ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ} (hds : ∀ x y, ds x y = ds y x)
    (hidx : ∀ x y, (indexDist x y : ℝ) ≤ 3 + ds x y) {B : Ω → TileIndex n₁ n₂ → ℝ}
    {Fail : ℕ → Finset (TileIndex n₁ n₂) → Set Ω} {guard : ℕ → Set Ω} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlam : 0 ≤ lam) (hL : ForestLaw P ℱ Λ ds B Fail guard a b h lam) {r : ℕ} (hr : 1 ≤ r)
    (hrl : r ≤ last) {S : Finset (TileIndex n₁ n₂)} (hS : S.Nonempty) (Γ T : ℝ) :
    P (incomingSet Λ ds B Fail guard r S ∩
        {ω | Γ * T < a * (∑ x ∈ S, B ω x) + b * failSum Λ ds (B ω) r S}) ≤
      ENNReal.ofReal (Real.exp (-treeCost S - Γ * T / 2 - lam * S.card / 4)) := by
  have hB := hL.charge_meas
  have hs : (0 : ℝ) ≤ lam * S.card := mul_nonneg hlam (Nat.cast_nonneg _)
  have hBS := forestLaw_weight hB S
  have hFS := forestLaw_failSum hB Λ ds r S
  have hpos : MeasurableSet[ℱ 0] {ω | ∀ x ∈ S, 0 < B ω x} := by
    have h : {ω | ∀ x ∈ S, 0 < B ω x} = ⋂ x ∈ S, {ω | 0 < B ω x} := by
      ext ω
      simp
    rw [h]
    exact Finset.measurableSet_biInter _ fun x _ => measurableSet_lt measurable_const (hB x)
  have hcut := tree_cutoff P (ℱ 0) (ℱ.le 0) (fun ω => ∑ x ∈ S, B ω x)
    (fun ω => failSum Λ ds (B ω) r S)
    ({ω | ∀ x ∈ S, 0 < B ω x} ∩ {ω | 4 * treeCost S ≤
      a * (∑ x ∈ S, B ω x) + b * failSum Λ ds (B ω) r S + lam * S.card})
    (incomingSet Λ ds B Fail guard r S) (a := a) (c₁ := b) (lam := lam) (s := S.card)
    (D := treeCost S) (u := Γ * T) ha hb hBS hFS
    (hpos.inter (measurableSet_le measurable_const
      (((hBS.const_mul a).add (hFS.const_mul b)).add_const _)))
    (fun ω => Finset.sum_nonneg fun x _ => hL.charge_nonneg ω x)
    (fun ω => forestLaw_failSum_nonneg hΛ.steps ds (B ω) r S)
    ((lintegral_mono_set Set.inter_subset_left).trans (hL.moment S hS))
    (fun E hE => incoming_integral hΛ.steps hL hr hrl S E hE)
    (fun ω hω => ⟨(incoming_parts hΛ.steps ds (B ω) _ hr hrl hω.1).2.1, by
      have h := treeCost_quarter hΛ hds hidx (hL.charge_nonneg ω) (hL.charge_floor ω) _ hr hrl hω.1
      rw [Set.mem_ofPred_eq]
      linarith⟩)
    fun ω hω => hω.2
  refine (measure_mono ?_).trans hcut
  rintro ω ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [Set.mem_ofPred_eq] at h2 ⊢
  linarith

/-- The sum of (31.9) [eq:R9] over all levels, roots and sizes: with at most `e^{12T}` tiles and `Γ
= 4(A + 20)` the exceptional event has probability at most `e^{−(A+3)T}`. -/
theorem incoming_union {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Λ : LevelData} {last : ℕ} {a b h lam : ℝ} (hΛ : ForestRows Λ last a b h)
    {ds : TileIndex n₁ n₂ → TileIndex n₁ n₂ → ℝ} (hds : ∀ x y, ds x y = ds y x)
    (hidx : ∀ x y, (indexDist x y : ℝ) ≤ 3 + ds x y) {B : Ω → TileIndex n₁ n₂ → ℝ}
    {Fail : ℕ → Finset (TileIndex n₁ n₂) → Set Ω} {guard : ℕ → Set Ω} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hL : ForestLaw P ℱ Λ ds B Fail guard a b h lam) {A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (htiles : (n₁ : ℝ) * n₂ ≤ Real.exp (12 * T))
    (hlam : 2 * walkConst ^ 2 * Real.exp (-(lam / 4)) ≤ 1)
    (hlast : 2 * last * Real.exp (-(lam / 4)) ≤ 1) :
    P (⋃ r ∈ Finset.Icc 1 last, ⋃ S ∈ {S : Finset (TileIndex n₁ n₂) | S.Nonempty},
        incomingSet Λ ds B Fail guard r S ∩
          {ω | 4 * (A + 20) * T < a * (∑ x ∈ S, B ω x) + b * failSum Λ ds (B ω) r S}) ≤
      ENNReal.ofReal (Real.exp (-((A + 3) * T))) := by
  have hlam0 : 0 ≤ lam := by
    by_contra hneg
    have h1 : 1 ≤ Real.exp (-(lam / 4)) := Real.one_le_exp (by linarith)
    have h2 : 1 ≤ walkConst ^ 2 := one_le_pow₀ walkConst_bounds.1
    nlinarith
  have hun := forest_union P last (fun k S => incomingSet Λ ds B Fail guard (k + 1) S)
    (fun k S ω => a * (∑ x ∈ S, B ω x) + b * failSum Λ ds (B ω) (k + 1) S)
    (lam := lam) (u := 4 * (A + 20) * T) hlam fun k hk S hS =>
      incoming_cutoff hΛ hds hidx ha hb hlam0 hL (by omega) (by omega) hS (4 * (A + 20)) T
  refine (measure_mono ?_).trans (hun.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine Set.iUnion₂_subset fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    exact Set.subset_biUnion_of_mem (u := fun k => ⋃ S ∈ {S : Finset (TileIndex n₁ n₂) |
      S.Nonempty}, incomingSet Λ ds B Fail guard (k + 1) S ∩ {ω | 4 * (A + 20) * T <
        a * (∑ x ∈ S, B ω x) + b * failSum Λ ds (B ω) (k + 1) S})
      (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
  · have hE : 0 ≤ Real.exp (-(4 * (A + 20) * T / 2)) := (Real.exp_pos _).le
    calc 2 * (last : ℝ) * n₁ * n₂ * Real.exp (-(lam / 4)) * Real.exp (-(4 * (A + 20) * T / 2))
        = 2 * last * Real.exp (-(lam / 4)) *
            ((n₁ : ℝ) * n₂ * Real.exp (-(4 * (A + 20) * T / 2))) := by ring
      _ ≤ 1 * (Real.exp (12 * T) * Real.exp (-(4 * (A + 20) * T / 2))) :=
          mul_le_mul hlast (mul_le_mul_of_nonneg_right htiles hE) (by positivity) zero_le_one
      _ = Real.exp (12 * T + -(4 * (A + 20) * T / 2)) := by rw [one_mul, ← Real.exp_add]
      _ ≤ Real.exp (-((A + 3) * T)) := by
          refine Real.exp_le_exp.2 ?_
          have := mul_nonneg hA hT
          linarith

end AndersonEdge.Lower
