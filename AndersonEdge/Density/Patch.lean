module

public import AndersonEdge.Density.FlowRate
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Maps on disjoint squares and the integration over their times

§39.1 [inw:33.1]: the native field on the torus is moved on the disjoint squares of one candidate
only. The law of `X'` for a fixed `X` is a product over these squares and the remaining sites, so
the changes of measure multiply. The average over the times of the inverse maps is a double
integral: for a fixed image point the times that reach it are the necessary set of §39.2
[inw:33.2]. -/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge

variable {ι κ σ : Type}

/-- The squares `p j`, `j ∈ K`, are embedded and disjoint. -/
def Apart (K : Finset σ) (p : σ → κ → ι) : Prop :=
  ∀ j ∈ K, ∀ j' ∈ K, ∀ v v', p j v = p j' v' → j = j' ∧ v = v'

open Classical in
/-- The field `y` with the map `Ψ j` applied on the square `p j` for every `j ∈ K`, §39.1
[inw:33.1]. -/
def patchMove (K : Finset σ) (p : σ → κ → ι) (Ψ : σ → (κ → ℝ) → κ → ℝ) (y : ι → ℝ) : ι → ℝ :=
  fun i => if h : ∃ q : σ × κ, q.1 ∈ K ∧ p q.1 q.2 = i then Ψ h.choose.1 (y ∘ p h.choose.1)
    h.choose.2 else y i

/-- The moved field on a square and off all squares, §39.1 [inw:33.1]. -/
theorem patchMove_spec {K : Finset σ} {p : σ → κ → ι} (hp : Apart K p)
    (Ψ : σ → (κ → ℝ) → κ → ℝ) (y : ι → ℝ) :
    (∀ j ∈ K, patchMove K p Ψ y ∘ p j = Ψ j (y ∘ p j)) ∧
      ∀ i, (∀ j ∈ K, ∀ v, p j v ≠ i) → patchMove K p Ψ y i = y i := by
  classical
  refine ⟨fun j hj => funext fun v => ?_, fun i hi => ?_⟩
  · have h : ∃ q : σ × κ, q.1 ∈ K ∧ p q.1 q.2 = p j v := ⟨(j, v), hj, rfl⟩
    obtain ⟨h1, h2⟩ := hp _ h.choose_spec.1 j hj _ v h.choose_spec.2
    rw [Function.comp_apply]
    unfold patchMove
    rw [dite_eq_left h, h1, h2]
  · unfold patchMove
    rw [dite_eq_right]
    rintro ⟨q, hq, hqi⟩
    exact hi q.1 hq q.2 hqi

/-- A subfamily of disjoint squares is disjoint. -/
private lemma patch_apart_mono {K L : Finset σ} {p : σ → κ → ι} (hp : Apart K p) (h : L ⊆ K) :
    Apart L p :=
  fun j hj j' hj' => hp j (h hj) j' (h hj')

/-- The field moved on one square is unchanged on every other square. -/
private lemma patch_other {K : Finset σ} {p : σ → κ → ι} (hp : Apart K p) {j k : σ} (hj : j ∈ K)
    (hk : k ∈ K) (hjk : j ≠ k) (Ψ : σ → (κ → ℝ) → κ → ℝ) (y : ι → ℝ) :
    patchMove {j} p Ψ y ∘ p k = y ∘ p k := by
  funext v
  refine (patchMove_spec (patch_apart_mono hp (Finset.singleton_subset_iff.2 hj)) Ψ y).2 (p k v)
    fun m hm w hw => ?_
  rw [Finset.mem_singleton] at hm
  subst hm
  exact hjk (hp _ hj k hk w v hw).1

/-- The maps on the squares of `insert j L` are the map on the square `j` followed by those on
`L`. -/
private lemma patch_insert [DecidableEq σ] {j : σ} {L : Finset σ} (hj : j ∉ L) {p : σ → κ → ι}
    (hp : Apart (insert j L) p) (Ψ : σ → (κ → ℝ) → κ → ℝ) (y : ι → ℝ) :
    patchMove (insert j L) p Ψ y = patchMove L p Ψ (patchMove {j} p Ψ y) := by
  have hL : Apart L p := patch_apart_mono hp (Finset.subset_insert j L)
  have h1 : Apart {j} p :=
    patch_apart_mono hp (Finset.singleton_subset_iff.2 (Finset.mem_insert_self j L))
  funext i
  by_cases hi : ∃ k ∈ insert j L, ∃ v, p k v = i
  · obtain ⟨k, hk, v, rfl⟩ := hi
    have hl := congrFun ((patchMove_spec hp Ψ y).1 k hk) v
    rw [Function.comp_apply] at hl
    rw [hl]
    rcases Finset.mem_insert.1 hk with rfl | hkL
    · rw [(patchMove_spec hL Ψ (patchMove {k} p Ψ y)).2 (p k v) fun m hm w hw => ?_]
      · exact (congrFun ((patchMove_spec h1 Ψ y).1 k (Finset.mem_singleton_self k)) v).symm
      · have := (hp m (Finset.mem_insert_of_mem hm) k hk w v hw).1
        exact hj (this ▸ hm)
    · have hr := congrFun ((patchMove_spec hL Ψ (patchMove {j} p Ψ y)).1 k hkL) v
      rw [Function.comp_apply] at hr
      rw [hr, patch_other hp (Finset.mem_insert_self j L) hk (fun h => hj (h ▸ hkL))]
  · push Not at hi
    rw [(patchMove_spec hp Ψ y).2 i hi,
      (patchMove_spec hL Ψ _).2 i fun k hk => hi k (Finset.mem_insert_of_mem hk),
      (patchMove_spec h1 Ψ y).2 i fun k hk => ?_]
    rw [Finset.mem_singleton] at hk
    subst hk
    exact hi _ (Finset.mem_insert_self _ L)

/-- The moved field determines the field if every square of the field lies where the map of that
square is one-to-one. -/
private lemma patch_injOn {K : Finset σ} {p : σ → κ → ι} (hp : Apart K p)
    {Ψ : σ → (κ → ℝ) → κ → ℝ} {D : σ → Set (κ → ℝ)} (hinj : ∀ j ∈ K, Set.InjOn (Ψ j) (D j))
    {A : Set (ι → ℝ)} (hA : ∀ y ∈ A, ∀ j ∈ K, y ∘ p j ∈ D j) :
    Set.InjOn (patchMove K p Ψ) A := by
  intro y hy y' hy' he
  have hsq : ∀ j ∈ K, y ∘ p j = y' ∘ p j := fun j hj => by
    refine hinj j hj (hA y hy j hj) (hA y' hy' j hj) ?_
    rw [← (patchMove_spec hp Ψ y).1 j hj, ← (patchMove_spec hp Ψ y').1 j hj, he]
  funext i
  by_cases hi : ∃ j ∈ K, ∃ v, p j v = i
  · obtain ⟨j, hj, v, rfl⟩ := hi
    exact congrFun (hsq j hj) v
  · push Not at hi
    rw [← (patchMove_spec hp Ψ y).2 i hi, ← (patchMove_spec hp Ψ y').2 i hi, he]

/-- The moved field is measurable in the field if the maps of the squares are measurable. -/
private lemma patch_meas {K : Finset σ} {p : σ → κ → ι} {Ψ : σ → (κ → ℝ) → κ → ℝ}
    (hΨ : ∀ j ∈ K, Measurable (Ψ j)) : Measurable (patchMove K p Ψ : (ι → ℝ) → ι → ℝ) := by
  classical
  refine Measurable.of_eval fun i => ?_
  by_cases h : ∃ q : σ × κ, q.1 ∈ K ∧ p q.1 q.2 = i
  · simp only [patchMove, dite_eq_left h]
    have h1 : Measurable fun y : ι → ℝ => y ∘ p h.choose.1 :=
      Measurable.of_eval fun v => measurable_pi_apply _
    exact (measurable_pi_apply h.choose.2).comp ((hΨ _ h.choose_spec.1).comp h1)
  · simp only [patchMove, dite_eq_right h]
    exact measurable_pi_apply i

/-- The group law on every square gives the group law of the moved fields, §39.1 [inw:33.1]. -/
theorem patchMove_comp {K : Finset σ} {p : σ → κ → ι} (hp : Apart K p)
    {Ψ Ψ' Ψ'' : σ → (κ → ℝ) → κ → ℝ} {y : ι → ℝ}
    (h : ∀ j ∈ K, Ψ' j (Ψ j (y ∘ p j)) = Ψ'' j (y ∘ p j)) :
    patchMove K p Ψ' (patchMove K p Ψ y) = patchMove K p Ψ'' y := by
  funext i
  by_cases hi : ∃ j ∈ K, ∃ v, p j v = i
  · obtain ⟨j, hj, v, rfl⟩ := hi
    have h1 := congrFun ((patchMove_spec hp Ψ' (patchMove K p Ψ y)).1 j hj) v
    have h2 := congrFun ((patchMove_spec hp Ψ'' y).1 j hj) v
    rw [Function.comp_apply] at h1 h2
    rw [h1, h2, (patchMove_spec hp Ψ y).1 j hj, h j hj]
  · push Not at hi
    rw [(patchMove_spec hp Ψ' _).2 i hi, (patchMove_spec hp Ψ y).2 i hi,
      (patchMove_spec hp Ψ'' y).2 i hi]

/-- The moved field is measurable jointly in the times and the field, §39.1 [inw:33.1]. -/
theorem patchMove_meas [Finite ι] [Finite κ] [Finite σ] (K : Finset σ) (p : σ → κ → ι)
    {Φ : ℝ → (κ → ℝ) → κ → ℝ} (hΦ : Measurable fun q : ℝ × (κ → ℝ) => Φ q.1 q.2) :
    Measurable fun q : (σ → ℝ) × (ι → ℝ) => patchMove K p (fun j => Φ (q.1 j)) q.2 := by
  classical
  refine Measurable.of_eval fun i => ?_
  by_cases h : ∃ q : σ × κ, q.1 ∈ K ∧ p q.1 q.2 = i
  · simp only [patchMove, dite_eq_left h]
    have h1 : Measurable fun q : (σ → ℝ) × (ι → ℝ) => (q.1 h.choose.1, q.2 ∘ p h.choose.1) :=
      ((measurable_pi_apply _).comp measurable_fst).prodMk
        (Measurable.of_eval fun v => (measurable_pi_apply _).comp measurable_snd)
    exact (measurable_pi_apply h.choose.2).comp (hΦ.comp h1)
  · simp only [patchMove, dite_eq_right h]
    exact (measurable_pi_apply i).comp measurable_snd

/-- The law of `X'` for a fixed `X` is a product over the sites. -/
private lemma patch_law [Fintype κ] (a s : ℝ) (X : κ → ℝ) :
    condLaw a s X = Measure.pi fun i =>
      (ProbabilityTheory.gaussianReal 0 1).map fun z => a * X i + s * z := by
  rw [← Measure.pi_map_pi fun i => (by fun_prop :
    AEMeasurable (fun z => a * X i + s * z) (ProbabilityTheory.gaussianReal 0 1))]
  unfold condLaw stdGauss
  refine congrArg (fun g => Measure.map g
    (Measure.pi fun _ : κ => ProbabilityTheory.gaussianReal 0 1))
    (funext fun Z => funext fun i => ?_)
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- The change of measure for one square of the torus: the law of `X'` splits into the law on the
square and the law on the other sites. -/
private lemma patch_one [Fintype ι] [Fintype κ] {j : σ} {p : σ → κ → ι} (hp : Apart {j} p)
    {a s : ℝ} (X : ι → ℝ) {c : ENNReal} (hc : c ≠ ⊤) {Ψ : σ → (κ → ℝ) → κ → ℝ}
    (hΨ : Measurable (Ψ j)) {D : Set (κ → ℝ)} (hinj : Set.InjOn (Ψ j) D)
    (h : ∀ A ⊆ D, MeasurableSet A →
      condLaw a s (X ∘ p j) A ≤ c * condLaw a s (X ∘ p j) (Ψ j '' A))
    {A : Set (ι → ℝ)} (hA : ∀ y ∈ A, y ∘ p j ∈ D) (hAm : MeasurableSet A) :
    condLaw a s X A ≤ c * condLaw a s X (patchMove {j} p Ψ '' A) := by
  classical
  have hj : j ∈ ({j} : Finset σ) := Finset.mem_singleton_self j
  have hpj : Function.Injective (p j) := fun v v' hv => (hp j hj j hj v v' hv).2
  have hBm : MeasurableSet (patchMove {j} p Ψ '' A) := by
    refine hAm.image_of_measurable_injOn (patch_meas fun k hk => ?_)
      (patch_injOn hp (D := fun _ => D) (fun k hk => ?_) fun y hy k hk => ?_)
    · rw [Finset.mem_singleton.1 hk]; exact hΨ
    · rw [Finset.mem_singleton.1 hk]; exact hinj
    · rw [Finset.mem_singleton.1 hk]; exact hA y hy
  set ν : ι → Measure ℝ := fun i =>
    (ProbabilityTheory.gaussianReal 0 1).map fun z => a * X i + s * z with hν
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => by rw [hν]; infer_instance
  set P : ι → Prop := fun i => ∃ v, p j v = i with hP
  set f : κ ≃ Subtype P := Equiv.ofBijective (fun v => ⟨p j v, v, rfl⟩)
    ⟨fun v v' hv => hpj (congrArg Subtype.val hv), fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩ with hf
  set e : (ι → ℝ) ≃ᵐ (κ → ℝ) × ({i // ¬ P i} → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) P).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.piCongrLeft (fun _ : Subtype P => ℝ) f).symm
        (MeasurableEquiv.refl _)) with he
  set γ := condLaw a s (X ∘ p j) with hγ
  set ρ := Measure.pi fun i : {i // ¬ P i} => ν i with hρ
  have h3 : γ = Measure.pi fun v => ν (f v) := by rw [hγ, patch_law]; rfl
  have : SFinite γ := by rw [h3]; infer_instance
  have hmp : MeasurePreserving e (condLaw a s X) (γ.prod ρ) := by
    have h1 := measurePreserving_piEquivPiSubtypeProd ν P
    have h2 := MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ : Subtype P => ℝ) f)
      (measurePreserving_piCongrLeft (fun i : Subtype P => ν i) f)
    rw [patch_law a s X, h3]
    exact (h2.prod (MeasurePreserving.id ρ)).comp h1
  have hsymm : MeasurePreserving e.symm (γ.prod ρ) (condLaw a s X) := hmp.symm e
  have hfst : ∀ y, (e y).1 = y ∘ p j := fun y => funext fun v => rfl
  have hsnd : ∀ y i, (e y).2 i = y i.val := fun y i => rfl
  rw [← hsymm.measure_preimage hAm.nullMeasurableSet,
    ← hsymm.measure_preimage hBm.nullMeasurableSet,
    Measure.prod_apply_symm (e.symm.measurable hAm),
    Measure.prod_apply_symm (e.symm.measurable hBm),
    ← lintegral_const_mul' c _ hc]
  refine lintegral_mono fun w => ?_
  set Aw : Set (κ → ℝ) := (fun x => (x, w)) ⁻¹' (e.symm ⁻¹' A) with hAw
  have hAwm : MeasurableSet Aw := measurable_prodMk_right (e.symm.measurable hAm)
  have hAwD : Aw ⊆ D := fun x hx => by
    have h1 := hA _ hx
    rwa [← hfst, e.apply_symm_apply] at h1
  refine (h Aw hAwD hAwm).trans (mul_le_mul_right (measure_mono ?_) c)
  rintro _ ⟨x, hx, rfl⟩
  have h1 : (e (e.symm (x, w))).1 = x := by rw [e.apply_symm_apply]
  have h2 : (e (e.symm (x, w))).2 = w := by rw [e.apply_symm_apply]
  rw [hfst] at h1
  refine ⟨e.symm (x, w), hx, e.injective ?_⟩
  rw [e.apply_symm_apply]
  refine Prod.ext ?_ (funext fun i => ?_)
  · rw [hfst, (patchMove_spec hp Ψ _).1 j hj, h1]
  · rw [hsnd, (patchMove_spec hp Ψ _).2 i.val fun k hk v hv => ?_]
    · exact (hsnd _ i).symm.trans (congrFun h2 i)
    · rw [Finset.mem_singleton] at hk
      subst hk
      exact i.property ⟨v, hv⟩

/-- **The product over the squares**, §39.1 [inw:33.1]: if on every square a set of good outputs is
at most `c` times as likely as its image, for the law of `X'` with `X` fixed, then on the torus the
factor is `c^{|K|}`; the moved field determines the field. -/
theorem patch_move [Fintype ι] [Fintype κ] {K : Finset σ} {p : σ → κ → ι} (hp : Apart K p)
    {a s : ℝ} (X : ι → ℝ) {c : ENNReal} (hc : c ≠ ⊤) {Ψ : σ → (κ → ℝ) → κ → ℝ}
    {D : σ → Set (κ → ℝ)} (hD : ∀ j ∈ K, MeasurableSet (D j)) (hΨ : ∀ j ∈ K, Measurable (Ψ j))
    (hinj : ∀ j ∈ K, Set.InjOn (Ψ j) (D j))
    (h : ∀ j ∈ K, ∀ A ⊆ D j, MeasurableSet A →
      condLaw a s (X ∘ p j) A ≤ c * condLaw a s (X ∘ p j) (Ψ j '' A))
    {A : Set (ι → ℝ)} (hA : ∀ y ∈ A, ∀ j ∈ K, y ∘ p j ∈ D j) (hAm : MeasurableSet A) :
    Set.InjOn (patchMove K p Ψ) A ∧
      condLaw a s X A ≤ c ^ K.card * condLaw a s X (patchMove K p Ψ '' A) := by
  classical
  refine ⟨patch_injOn hp hinj hA, ?_⟩
  have key : ∀ L : Finset σ, L ⊆ K → ∀ B : Set (ι → ℝ), MeasurableSet B →
      (∀ y ∈ B, ∀ j ∈ L, y ∘ p j ∈ D j) →
      condLaw a s X B ≤ c ^ L.card * condLaw a s X (patchMove L p Ψ '' B) := by
    intro L
    induction L using Finset.induction_on with
    | empty =>
      intro _ B _ _
      have h0 : patchMove ∅ p Ψ = (id : (ι → ℝ) → ι → ℝ) := funext fun y => funext fun i =>
        (patchMove_spec (patch_apart_mono hp (Finset.empty_subset K)) Ψ y).2 i (by simp)
      rw [h0, Set.image_id, Finset.card_empty, pow_zero, one_mul]
    | insert j L hj ih =>
      intro hsub B hBm hB
      have hjK : j ∈ K := hsub (Finset.mem_insert_self j L)
      have hLK : L ⊆ K := (Finset.subset_insert j L).trans hsub
      have hpj : Apart {j} p := patch_apart_mono hp (Finset.singleton_subset_iff.2 hjK)
      have hBj : ∀ y ∈ B, y ∘ p j ∈ D j := fun y hy => hB y hy j (Finset.mem_insert_self j L)
      have h1 := patch_one hpj X hc (hΨ j hjK) (hinj j hjK) (h j hjK) hBj hBm
      have hBm' : MeasurableSet (patchMove {j} p Ψ '' B) := by
        refine hBm.image_of_measurable_injOn (patch_meas fun k hk => ?_)
          (patch_injOn hpj (D := D) (fun k hk => ?_) fun y hy k hk => ?_)
        · rw [Finset.mem_singleton.1 hk]; exact hΨ j hjK
        · rw [Finset.mem_singleton.1 hk]; exact hinj j hjK
        · rw [Finset.mem_singleton.1 hk]; exact hBj y hy
      have hB' : ∀ y ∈ patchMove {j} p Ψ '' B, ∀ k ∈ L, y ∘ p k ∈ D k := by
        rintro _ ⟨y, hy, rfl⟩ k hk
        rw [patch_other hp hjK (hLK hk) (fun hjk => hj (hjk ▸ hk))]
        exact hB y hy k (Finset.mem_insert_of_mem hk)
      have h2 := ih hLK _ hBm' hB'
      have h3 : patchMove (insert j L) p Ψ '' B = patchMove L p Ψ '' (patchMove {j} p Ψ '' B) := by
        rw [Set.image_image]
        exact Set.image_congr fun y _ => patch_insert hj (patch_apart_mono hp hsub) Ψ y
      rw [Finset.card_insert_of_notMem hj, pow_succ', mul_assoc, h3]
      exact h1.trans (mul_le_mul_right h2 c)
  exact key K subset_rfl A hAm hA

section Fibre

variable {α β : Type} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
  [StandardBorelSpace β]

/-- The points `(w, F_w y)`, `y ∈ A`, form a measurable set if the maps are one-to-one on `A`,
§39.1 [inw:33.1]. -/
theorem fibre_meas {F : β → α → α} (hF : Measurable fun p : β × α => F p.1 p.2) {A : Set α}
    (hA : MeasurableSet A) {I : Set β} (hI : MeasurableSet I) (hinj : ∀ w ∈ I, Set.InjOn (F w) A) :
    MeasurableSet {p : β × α | p.1 ∈ I ∧ p.2 ∈ F p.1 '' A} := by
  have h : {p : β × α | p.1 ∈ I ∧ p.2 ∈ F p.1 '' A} =
      (fun q : β × α => (q.1, F q.1 q.2)) '' I ×ˢ A := by
    ext p
    constructor
    · rintro ⟨hp, y, hy, hyp⟩
      exact ⟨(p.1, y), ⟨hp, hy⟩, Prod.ext rfl hyp⟩
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact ⟨hq1, q.2, hq2, rfl⟩
  rw [h]
  refine (hI.prod hA).image_of_measurable_injOn (measurable_fst.prodMk hF) ?_
  intro q hq q' hq' he
  have h1 : q.1 = q'.1 := (Prod.ext_iff.1 he).1
  have h2 : F q.1 q.2 = F q'.1 q'.2 := (Prod.ext_iff.1 he).2
  rw [← h1] at h2
  exact Prod.ext h1 (hinj q.1 hq.1 hq.2 hq'.2 h2)

/-- **The double integral of §39.1 [inw:33.1]**: if `A` is at most `c` times as likely as each of
its images, and every point is reached with probability at most `B` over the parameters in `I`, then
the probability of `A` is at most `cB/λ(I)`. -/
theorem fibre_bound {γ : Measure α} [IsProbabilityMeasure γ] {lam : Measure β}
    [IsProbabilityMeasure lam] {F : β → α → α} (hF : Measurable fun p : β × α => F p.1 p.2)
    {A : Set α} (hA : MeasurableSet A) {I : Set β} (hI : MeasurableSet I)
    (hinj : ∀ w ∈ I, Set.InjOn (F w) A) {c B : ENNReal} (hc : ∀ w ∈ I, γ A ≤ c * γ (F w '' A))
    (hB : ∀ y, lam {w | w ∈ I ∧ y ∈ F w '' A} ≤ B) : lam I * γ A ≤ c * B := by
  have hE := fibre_meas hF hA hI hinj
  set E : Set (β × α) := {p | p.1 ∈ I ∧ p.2 ∈ F p.1 '' A} with hEdef
  have hsec : ∀ w, I.indicator (fun _ => γ A) w ≤ c * γ (Prod.mk w ⁻¹' E) := by
    intro w
    by_cases hw : w ∈ I
    · have h1 : Prod.mk w ⁻¹' E = F w '' A := by
        ext y
        exact and_iff_right hw
      rw [Set.indicator_of_mem hw, h1]
      exact hc w hw
    · rw [Set.indicator_of_notMem hw]
      exact zero_le
  calc lam I * γ A = ∫⁻ w, I.indicator (fun _ => γ A) w ∂lam := by
        rw [lintegral_indicator_const hI, mul_comm]
    _ ≤ ∫⁻ w, c * γ (Prod.mk w ⁻¹' E) ∂lam := lintegral_mono hsec
    _ = c * (lam.prod γ) E := by
        rw [lintegral_const_mul c (measurable_measure_prodMk_left hE), Measure.prod_apply hE]
    _ = c * ∫⁻ y, lam ((fun w => (w, y)) ⁻¹' E) ∂γ := by rw [Measure.prod_apply_symm hE]
    _ ≤ c * ∫⁻ _, B ∂γ := mul_le_mul_right (lintegral_mono fun y => hB y) c
    _ = c * B := by rw [lintegral_const, measure_univ, mul_one]

end Fibre

end AndersonEdge
