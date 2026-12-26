module

public import AndersonEdge.Returns.Elapsed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The columns of the signed blocks

(32.3) [eq:L8] and (42.1) [eq:L35]: a signed block of a tile is `W diag(s) Wᵗ` with columns of
polynomial first norm. The estimates of §34 [sec:response] and §37 [sec:discard] read the columns as
functions of the past at `s_w`. They can be chosen so, because the possible columns of a block form
a compact set that depends on the block in a closed way.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Return

noncomputable section

namespace AndersonEdge

/-- The fibres of a closed set over a parameter: the parameters for which there is a bounded point
with a first coordinate at most `t` form a closed set. -/
theorem closed_proj {X : Type} [TopologicalSpace X] {n : ℕ} {R : ℝ}
    {F : Set (X × (Fin (n + 1) → ℝ))} (hF : IsClosed F) (hR : ∀ p ∈ F, ∀ i, |p.2 i| ≤ R) (t : ℝ) :
    IsClosed {x | ∃ w, (x, w) ∈ F ∧ w 0 ≤ t} := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin (n + 1) => Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hKs : CompactSpace (Set.univ.pi fun _ : Fin (n + 1) => Set.Icc (-R) R) :=
    isCompact_iff_compactSpace.1 hK
  have h0 : Continuous fun p : X × (Set.univ.pi fun _ : Fin (n + 1) => Set.Icc (-R) R) =>
      (p.1, (p.2 : Fin (n + 1) → ℝ)) := by fun_prop
  have h1 : IsClosed ({p : X × (Set.univ.pi fun _ : Fin (n + 1) => Set.Icc (-R) R) |
      (p.1, (p.2 : Fin (n + 1) → ℝ)) ∈ F} ∩ {p | (p.2 : Fin (n + 1) → ℝ) 0 ≤ t}) :=
    (hF.preimage h0).inter (isClosed_le ((continuous_apply 0).comp (continuous_subtypeVal.comp
      continuous_snd)) continuous_const)
  have h2 := isClosedMap_fst_of_compactSpace _ h1
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨w, hw, ht⟩
    exact ⟨(x, ⟨w, fun i _ => abs_le.1 (hR _ hw i)⟩), ⟨hw, ht⟩, rfl⟩
  · rintro ⟨⟨x', w⟩, ⟨hw, ht⟩, rfl⟩
    exact ⟨w, hw, ht⟩

/-- **A measurable choice**: a closed set with bounded fibres has a measurable section over the
parameters with a nonempty fibre. The coordinates are minimized one after the other. -/
theorem closed_select (R : ℝ) : ∀ (n : ℕ) {X : Type} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (F : Set (X × (Fin n → ℝ))),
    IsClosed F → (∀ p ∈ F, ∀ i, |p.2 i| ≤ R) →
      ∃ g : X → Fin n → ℝ, Measurable g ∧ ∀ x, (∃ w, (x, w) ∈ F) → (x, g x) ∈ F := by
  intro n
  induction n with
  | zero =>
    intro X _ _ _ _ F _ _
    refine ⟨fun _ => 0, measurable_const, fun x ⟨w, hw⟩ => ?_⟩
    rwa [Subsingleton.elim w 0] at hw
  | succ n ih =>
    intro X _ _ _ _ F hF hR
    obtain ⟨g', hg', hsec⟩ := ih (X := X × ℝ) {p | (p.1.1, (Fin.cons p.1.2 p.2 : Fin (n + 1) → ℝ))
      ∈ F} (hF.preimage (by fun_prop)) fun p hp i => by simpa using hR _ hp i.succ
    -- the least first coordinate
    obtain ⟨f, hf⟩ : ∃ f : X → ℝ, ∀ x, f x = sInf {t | ∃ w, (x, w) ∈ F ∧ w 0 = t} :=
      ⟨_, fun _ => rfl⟩
    have hatt : ∀ x, (∃ w, (x, w) ∈ F) → (∃ w, (x, w) ∈ F ∧ w 0 = f x) ∧
        ∀ w, (x, w) ∈ F → f x ≤ w 0 := by
      intro x hx
      have hb : BddBelow {t | ∃ w, (x, w) ∈ F ∧ w 0 = t} :=
        ⟨-R, by rintro t ⟨w, hw, rfl⟩; exact (abs_le.1 (hR _ hw 0)).1⟩
      have hle : ∀ w, (x, w) ∈ F → f x ≤ w 0 := fun w hw => by
        rw [hf]; exact csInf_le hb ⟨w, hw, rfl⟩
      refine ⟨?_, hle⟩
      have hcl : IsClosed {w : Fin (n + 1) → ℝ | (x, w) ∈ F} := hF.preimage (by fun_prop)
      have hcp : IsCompact {w : Fin (n + 1) → ℝ | (x, w) ∈ F} :=
        (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl
          fun w hw i _ => abs_le.1 (hR _ hw i)
      obtain ⟨w, hw, hmin⟩ := hcp.exists_isMinOn hx
        ((continuous_apply (0 : Fin (n + 1))).continuousOn)
      refine ⟨w, hw, le_antisymm ?_ (hle w hw)⟩
      rw [hf]
      refine le_csInf ⟨_, w, hw, rfl⟩ ?_
      rintro t ⟨w', hw', rfl⟩
      exact hmin hw'
    have hdom : IsClosed {x | ∃ w, (x, w) ∈ F} := by
      have := closed_proj hF hR R
      convert this using 1
      ext x
      exact ⟨fun ⟨w, hw⟩ => ⟨w, hw, (abs_le.1 (hR _ hw 0)).2⟩, fun ⟨w, hw, _⟩ => ⟨w, hw⟩⟩
    have hfm : Measurable f := by
      refine measurable_of_Iic fun t => ?_
      have e : f ⁻¹' Set.Iic t = {x | ∃ w, (x, w) ∈ F ∧ w 0 ≤ t} ∪
          ({x | ∃ w, (x, w) ∈ F}ᶜ ∩ {_x | 0 ≤ t}) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, Set.mem_ofPred_eq]
        by_cases hx : ∃ w, (x, w) ∈ F
        · obtain ⟨⟨w, hw, hw0⟩, hle⟩ := hatt x hx
          constructor
          · exact fun h => Or.inl ⟨w, hw, hw0.trans_le h⟩
          · rintro (⟨w', hw', h⟩ | h)
            · exact (hle w' hw').trans h
            · exact absurd hx h.1
        · have h0 : f x = 0 := by
            rw [hf, show {t | ∃ w, (x, w) ∈ F ∧ w 0 = t} = ∅ from
              Set.eq_empty_of_forall_notMem fun t ⟨w, hw, _⟩ => hx ⟨w, hw⟩, Real.sInf_empty]
          rw [h0]
          constructor
          · exact fun h => Or.inr ⟨hx, h⟩
          · rintro (⟨w', hw', -⟩ | h)
            · exact absurd ⟨w', hw'⟩ hx
            · exact h.2
      rw [e]
      exact (closed_proj hF hR t).measurableSet.union
        (hdom.measurableSet.compl.inter (MeasurableSet.const _))
    refine ⟨fun x => Fin.cons (f x) (g' (x, f x)), ?_, fun x hx => ?_⟩
    · refine measurable_pi_iff.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hfm
      · have h : Measurable fun x => g' (x, f x) j :=
          (measurable_pi_apply j).comp (hg'.comp (measurable_id.prodMk hfm))
        have e : (fun x => (Fin.cons (f x) (g' (x, f x)) : Fin (n + 1) → ℝ) j.succ) =
            fun x => g' (x, f x) j := funext fun x => by simp
        rwa [e]
    · obtain ⟨⟨w, hw, hw0⟩, -⟩ := hatt x hx
      refine hsec (x, f x) ⟨Fin.tail w, ?_⟩
      change (x, (Fin.cons (f x) (Fin.tail w) : Fin (n + 1) → ℝ)) ∈ F
      rwa [← hw0, Fin.cons_self_tail]

/-- The columns `W` and the coefficients `s` of a signed block `R` on the tile `F`, (32.3) [eq:L8]
and (42.1) [eq:L35]: `R = W diag(s) Wᵗ` with `|s| ≤ 1`, columns supported on the tile with sum of
squared first norms at most `M`, and no column after the first `r`. -/
structure BlockCols {l N : ℕ} [NeZero l] (M : ℝ) (F : Finset (Site l))
    (R : Matrix (Site l) (Site l) ℂ) (W : Matrix (Site l) (Fin N) ℝ) (s : Fin N → ℝ) (r : ℕ) :
    Prop where
  /-- The factorization. -/
  eq : R = toC (W * diagonal s * Wᵀ)
  /-- The coefficients. -/
  coeff : ∀ i, |s i| ≤ 1
  /-- The columns are supported on the tile. -/
  supp : ∀ x i, W x i ≠ 0 → x ∈ F
  /-- The first norms of the columns. -/
  cols : ∑ i, (∑ x, |W x i|) ^ 2 ≤ M
  /-- The number of columns. -/
  many : ∀ i : Fin N, r ≤ i → ∀ x, W x i = 0

/-- The columns of a block that is a function of the past can be chosen as functions of the past,
with the least possible number of columns. -/
theorem factor_select {Ω : Type} (mp : MeasurableSpace Ω) {l : ℕ} [NeZero l] (N : ℕ) (M : ℝ)
    (F : Finset (Site l)) {R : Ω → Matrix (Site l) (Site l) ℂ} (hR : Measurable[mp] R)
    (h : ∀ ω, ∃ (r : ℕ) (W : Matrix (Site l) (Fin N) ℝ) (s : Fin N → ℝ),
      BlockCols M F (R ω) W s r) :
    ∃ (W : Ω → Matrix (Site l) (Fin N) ℝ) (s : Ω → Fin N → ℝ) (r : Ω → ℕ),
      (Measurable[mp] W ∧ Measurable[mp] s ∧ Measurable[mp] r) ∧ ∀ ω,
        BlockCols M F (R ω) (W ω) (s ω) (r ω) ∧ ∀ (r' : ℕ) (W' : Matrix (Site l) (Fin N) ℝ)
          (s' : Fin N → ℝ), BlockCols M F (R ω) W' s' r' → r ω ≤ r' := by
  classical
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty ((Site l × Fin N) ⊕ Fin N ≃ Fin n) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Set ((Site l → Site l → ℂ) × (Fin n → ℝ)), ∀ r p, p ∈ T r ↔
      BlockCols M F (Matrix.of p.1) (Matrix.of fun x i => p.2 (e (Sum.inl (x, i))))
        (fun i => p.2 (e (Sum.inr i))) r := ⟨fun r => {p | _}, fun _ _ => Iff.rfl⟩
  have hcl : ∀ r, IsClosed (T r) := by
    intro r
    have e1 : T r = {p | (∀ x z, p.1 x z = ((∑ i, p.2 (e (Sum.inl (x, i))) *
          p.2 (e (Sum.inr i)) * p.2 (e (Sum.inl (z, i))) : ℝ) : ℂ)) ∧
        (∀ i, |p.2 (e (Sum.inr i))| ≤ 1) ∧
        (∀ x i, x ∉ F → p.2 (e (Sum.inl (x, i))) = 0) ∧
        ∑ i, (∑ x, |p.2 (e (Sum.inl (x, i)))|) ^ 2 ≤ M ∧
        ∀ i : Fin N, r ≤ i → ∀ x, p.2 (e (Sum.inl (x, i))) = 0} := by
      ext p
      rw [hT]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨fun x z => ?_, h2, fun x i hx => ?_, h4, h5⟩
        · have := congrFun (congrFun h1 x) z
          simpa [toC, Matrix.mul_apply, Matrix.diagonal_apply] using this
        · by_contra h6
          exact hx (h3 x i h6)
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨?_, h2, fun x i hx => ?_, h4, h5⟩
        · ext x z
          simpa [toC, Matrix.mul_apply, Matrix.diagonal_apply] using h1 x z
        · by_contra h6
          exact hx (h3 x i h6)
    rw [e1]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun x => isClosed_iInter fun z => isClosed_eq (by fun_prop)
      (by fun_prop)).inter ((isClosed_iInter fun i => isClosed_le (by fun_prop)
        continuous_const).inter ((isClosed_iInter fun x => isClosed_iInter fun i =>
          isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const).inter
            ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_iInter fun i =>
              isClosed_iInter fun _ => isClosed_iInter fun x => isClosed_eq (by fun_prop)
                continuous_const))))
  have hbd : ∀ r, ∀ p ∈ T r, ∀ j, |p.2 j| ≤ 1 + M := by
    intro r p hp j
    obtain ⟨-, h2, -, h4, -⟩ := (hT r p).1 hp
    have hM : 0 ≤ M := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans h4
    obtain ⟨y, rfl⟩ := e.surjective j
    rcases y with ⟨x, i⟩ | i
    · obtain ⟨v, hv⟩ : ∃ v, v = |p.2 (e (Sum.inl (x, i)))| := ⟨_, rfl⟩
      have h5 : v ≤ ∑ x, |p.2 (e (Sum.inl (x, i)))| := by
        rw [hv]
        exact Finset.single_le_sum (f := fun x => |p.2 (e (Sum.inl (x, i)))|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
      have hv0 : 0 ≤ v := by rw [hv]; exact abs_nonneg _
      have h6 : v ^ 2 ≤ M := (pow_le_pow_left₀ hv0 h5 2).trans ((Finset.single_le_sum
        (f := fun i => (∑ x, |p.2 (e (Sum.inl (x, i)))|) ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)).trans h4)
      rw [← hv]
      nlinarith [sq_nonneg (v - 1)]
    · exact (h2 i).trans (by linarith)
  choose g hg hsec using fun r => closed_select (1 + M) n (T r) (hcl r) (hbd r)
  -- the least number of columns
  have hex : ∀ ω, ∃ r, (R ω, g r (R ω)) ∈ T r := by
    intro ω
    obtain ⟨r, W, s, hW⟩ := h ω
    refine ⟨r, hsec r _ ⟨fun j => Sum.elim (fun q => W q.1 q.2) s (e.symm j), ?_⟩⟩
    rw [hT]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    exact hW
  have hR' : Measurable[mp] fun ω => (R ω : Site l → Site l → ℂ) := hR
  have hgm : ∀ r, Measurable[mp] fun ω => g r (R ω) := fun r => (hg r).comp hR'
  have hrm : Measurable[mp] fun ω => Nat.find (hex ω) := by
    refine measurable_find hex fun r => ?_
    exact (hcl r).measurableSet.preimage (hR'.prodMk (hgm r))
  have hGm : Measurable[mp] fun ω => g (Nat.find (hex ω)) (R ω) := by
    have h1 : Measurable fun q : ℕ × (Site l → Site l → ℂ) => g q.1 q.2 :=
      measurable_from_prod_countable_right hg
    exact h1.comp (hrm.prodMk hR')
  refine ⟨fun ω => Matrix.of fun x i => g (Nat.find (hex ω)) (R ω) (e (Sum.inl (x, i))),
    fun ω i => g (Nat.find (hex ω)) (R ω) (e (Sum.inr i)), fun ω => Nat.find (hex ω),
    ⟨?_, ?_, hrm⟩, fun ω => ⟨(hT _ _).1 (Nat.find_spec (hex ω)), fun r' W' s' hW' => ?_⟩⟩
  · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun i =>
      (measurable_pi_apply (e (Sum.inl (x, i)))).comp hGm
  · exact measurable_pi_iff.2 fun i => (measurable_pi_apply (e (Sum.inr i))).comp hGm
  · refine Nat.find_min' (hex ω) (hsec r' _ ⟨fun j => Sum.elim (fun q => W' q.1 q.2) s'
      (e.symm j), ?_⟩)
    rw [hT]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    exact hW'

end AndersonEdge
