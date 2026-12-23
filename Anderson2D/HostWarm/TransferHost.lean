module

public import Anderson2D.HostWarm.Pair
public import Anderson2D.HostWarm.ResidTools
public import Anderson2D.Host.GramTransfer
public import Anderson2D.Stage.PairTestsDrift
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace

/-!
# From a primary square to the host

The steps of the transfer of the sources to the host, §§27.6 and 28.6: the change of scale, the
fourth norm and the Gram matrix of a source under a comparison of two resolvents, the passage from
the primary square of a tile to the host, and a measurable choice of the source.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

variable {n : ℕ}

/-! ### Cyclic distances -/

/-- The cyclic distance of two residues is at most the distance of the integers. -/
lemma transfer_cyc_le {l : ℕ} (a b : ℤ) :
    cyclicDist (a : ZMod l) (b : ZMod l) ≤ (a - b).natAbs := by
  obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (a - b)
  · refine (min_le_left _ _).trans ?_
    have h : (a : ZMod l) - b = ((m : ℕ) : ZMod l) := by
      rw [← Int.cast_sub, hm, Int.cast_natCast]
    rw [h, ZMod.val_natCast, hm, Int.natAbs_natCast]
    exact Nat.mod_le _ _
  · refine (min_le_right _ _).trans ?_
    have h : (b : ZMod l) - a = ((m : ℕ) : ZMod l) := by
      rw [← Int.cast_sub, ← neg_sub a b, hm, neg_neg, Int.cast_natCast]
    rw [h, ZMod.val_natCast, hm, Int.natAbs_neg, Int.natAbs_natCast]
    exact Nat.mod_le _ _

/-- A cyclic distance is the size of an integer shift. -/
lemma transfer_cyc_exists {l : ℕ} [NeZero l] (x y : ZMod l) :
    ∃ d : ℤ, d.natAbs = cyclicDist x y ∧ x = y + d := by
  rcases le_total (x - y).val (y - x).val with h | h
  · refine ⟨((x - y).val : ℤ), ?_, ?_⟩
    · rw [cyclicDist, min_eq_left h, Int.natAbs_natCast]
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
  · refine ⟨-((y - x).val : ℤ), ?_, ?_⟩
    · rw [cyclicDist, min_eq_right h, Int.natAbs_neg, Int.natAbs_natCast]
    · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring

/-! ### A measurable source with the largest rank -/

section Select

/-- The least value of a continuous function on the sections of a closed relation with compact
sections is measurable and is attained. -/
private lemma transfer_argmin {α X E : Type*} [MeasurableSpace α] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace E] [T2Space E] {T : Set (X × E)}
    (hT : IsClosed T) {K : Set E} (hK : IsCompact K) (hTK : ∀ p ∈ T, p.2 ∈ K) {φ : E → ℝ}
    (hφ : Continuous φ) {g : α → X} (hg : Measurable g) {A : Set α} (hA : MeasurableSet A)
    (hne : ∀ ω ∈ A, ∃ e, (g ω, e) ∈ T) :
    ∃ m : α → ℝ, Measurable m ∧ ∀ ω ∈ A, (∃ e, (g ω, e) ∈ T ∧ φ e = m ω) ∧
      ∀ e, (g ω, e) ∈ T → m ω ≤ φ e := by
  classical
  have hmin : ∀ ω ∈ A, ∃ e, (g ω, e) ∈ T ∧ ∀ e', (g ω, e') ∈ T → φ e ≤ φ e' := by
    intro ω hω
    have h1 : IsCompact {e | (g ω, e) ∈ T} := hK.of_isClosed_subset
      (hT.preimage (Continuous.prodMk_right (g ω))) fun e he => hTK _ he
    obtain ⟨e, he, h2⟩ := h1.exists_isMinOn (hne ω hω) hφ.continuousOn
    exact ⟨e, he, fun e' he' => h2 he'⟩
  obtain ⟨m, hm⟩ : ∃ m : α → ℝ, m = fun ω => if h : ω ∈ A then φ (hmin ω h).choose else 0 :=
    ⟨_, rfl⟩
  have hmA : ∀ ω ∈ A, (∃ e, (g ω, e) ∈ T ∧ φ e = m ω) ∧ ∀ e, (g ω, e) ∈ T → m ω ≤ φ e := by
    intro ω hω
    rw [hm]
    simp only [hω, dite_true]
    exact ⟨⟨_, (hmin ω hω).choose_spec.1, rfl⟩, (hmin ω hω).choose_spec.2⟩
  refine ⟨m, measurable_of_Iic fun c => ?_, hmA⟩
  have hKc : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hproj : IsClosed (Prod.fst '' {p : X × K | (p.1, (p.2 : E)) ∈ T ∧ φ p.2 ≤ c}) := by
    have h1 : Continuous fun p : X × K => (p.1, (p.2 : E)) :=
      continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
    have h2 : IsClosed {p : X × K | φ p.2 ≤ c} :=
      isClosed_le (hφ.comp (continuous_subtypeVal.comp continuous_snd)) continuous_const
    exact isClosedMap_fst_of_compactSpace _ ((hT.preimage h1).inter h2)
  have hset : m ⁻¹' Set.Iic c = (A ∩ g ⁻¹' (Prod.fst '' {p : X × K | (p.1, (p.2 : E)) ∈ T ∧
      φ p.2 ≤ c})) ∪ (Aᶜ ∩ {_ω | (0 : ℝ) ≤ c}) := by
    ext ω
    by_cases h : ω ∈ A
    · obtain ⟨⟨e, h1, h2⟩, h3⟩ := hmA ω h
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, h, true_and,
        Set.mem_compl_iff, not_true_eq_false, false_and, or_false, Set.mem_Iic]
      constructor
      · intro hc
        exact ⟨(g ω, ⟨e, hTK _ h1⟩), ⟨h1, h2.trans_le hc⟩, rfl⟩
      · rintro ⟨⟨x, e'⟩, ⟨h4, h5⟩, h6⟩
        simp only at h6
        subst h6
        exact (h3 _ h4).trans h5
    · have h1 : m ω = 0 := by
        rw [hm]
        simp only [h, dite_false]
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, h, false_and, h1,
        Set.mem_compl_iff, not_false_eq_true, true_and, false_or, Set.mem_ofPred_eq, Set.mem_Iic]
  rw [hset]
  exact (hA.inter (hg hproj.measurableSet)).union (hA.compl.inter (MeasurableSet.const _))

/-- A measurable selection of a closed relation with values in a cube, one coordinate at a time:
each coordinate is the least one that the previous coordinates allow. -/
private lemma transfer_select_fin {α : Type*} [MeasurableSpace α] {A : Set α}
    (hA : MeasurableSet A) (B : ℝ) : ∀ (N : ℕ) {X : Type} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {T : Set (X × (Fin N → ℝ))}, IsClosed T → (∀ p ∈ T, ∀ i, |p.2 i| ≤ B) →
    ∀ {g : α → X}, Measurable g → (∀ ω ∈ A, ∃ e, (g ω, e) ∈ T) →
    ∃ q : α → Fin N → ℝ, Measurable q ∧ ∀ ω ∈ A, (g ω, q ω) ∈ T := by
  intro N
  induction N with
  | zero =>
    intro X _ _ _ _ T hT hTB g hg hne
    refine ⟨fun _ => Fin.elim0, measurable_const, fun ω hω => ?_⟩
    obtain ⟨e, he⟩ := hne ω hω
    rwa [Subsingleton.elim (Fin.elim0 : Fin 0 → ℝ) e]
  | succ N ih =>
    intro X _ _ _ _ T hT hTB g hg hne
    have hK : IsCompact (Set.univ.pi fun _ : Fin (N + 1) => Set.Icc (-B) B) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨m, hm, hmA⟩ := transfer_argmin hT hK
      (fun p hp => Set.mem_univ_pi.2 fun i => abs_le.1 (hTB p hp i))
      (continuous_apply (0 : Fin (N + 1))) hg hA hne
    have hc : Continuous fun p : (X × ℝ) × (Fin N → ℝ) =>
        ((p.1.1, Fin.cons p.1.2 p.2) : X × (Fin (N + 1) → ℝ)) := by
      refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i => ?_)
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        exact continuous_snd.comp continuous_fst
      · simp only [Fin.cons_succ]
        exact (continuous_apply i).comp continuous_snd
    obtain ⟨q, hq, hqA⟩ := ih (X := X × ℝ) (hT.preimage hc)
      (fun p hp i => by simpa using hTB _ hp i.succ) (hg.prodMk hm) fun ω hω => by
        obtain ⟨⟨e, he, he0⟩, -⟩ := hmA ω hω
        refine ⟨Fin.tail e, ?_⟩
        change (g ω, Fin.cons (m ω) (Fin.tail e)) ∈ T
        rw [← he0, Fin.cons_self_tail]
        exact he
    refine ⟨fun ω => Fin.cons (m ω) (q ω), Measurable.of_eval fun i => ?_, hqA⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact hm
    · simp only [Fin.cons_succ]
      exact (measurable_pi_apply i).comp hq

/-- The rank of an orthogonal projection is its trace. -/
private lemma transfer_rank_trace {kk : ℕ} {P : Matrix (Fin kk) (Fin kk) ℝ} (h : P * P = P) :
    (P.rank : ℝ) = P.trace := by
  have h1 : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P ∘ₗ Matrix.toLin' P = _
    rw [← Matrix.toLin'_mul, h]
  have h2 := (LinearMap.IsIdempotentElem.isProj_range _ h1).trace
  rw [Matrix.trace_toLin'_eq] at h2
  rw [h2, ← Matrix.finrank_range_mulVecLin]
  rfl

/-- A measurable choice of the source of `WarmEnd`: where a source with `dim` directions exists,
the one chosen has the largest number of directions, so it reads the matrix and the root only. -/
lemma transfer_select_source {α : Type*} [MeasurableSpace α] {l : ℕ} [NeZero l] {K β : ℝ}
    {H : α → Matrix (Site l) (Site l) ℂ} (hH : Measurable H) {ν : α → Site l → ℂ}
    (hν : Measurable ν) {A : Set α} (hA : MeasurableSet A) {kk : ℕ} (p : Fin kk → Site l)
    {C Y : ℝ} (hY : 0 ≤ Y) (dim : α → ℝ)
    (h : ∀ ω ∈ A, ∃ q : Src l kk, WarmEnd (Host.resp K β (H ω) (ν ω)) p C Y (dim ω) q) :
    ∃ q : α → Src l kk, Measurable q ∧
      ∀ ω ∈ A, WarmEnd (Host.resp K β (H ω) (ν ω)) p C Y (dim ω) (q ω) := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : Type, J = ((Site l × Fin kk) ⊕ (Fin kk × Fin kk)) := ⟨_, rfl⟩
  subst hJ
  let N := Fintype.card ((Site l × Fin kk) ⊕ (Fin kk × Fin kk))
  let f : ((Site l × Fin kk) ⊕ (Fin kk × Fin kk)) ≃ Fin N := Fintype.equivFin _
  let S : (Fin N → ℝ) → Matrix (Site l) (Fin kk) ℝ := fun e => of fun x j => e (f (Sum.inl (x, j)))
  let R : (Fin N → ℝ) → Matrix (Fin kk) (Fin kk) ℝ := fun e => of fun i j => e (f (Sum.inr (i, j)))
  have hSc : Continuous S := continuous_matrix fun x j => continuous_apply _
  have hRc : Continuous R := continuous_matrix fun x j => continuous_apply _
  have hSR : ∀ q : Src l kk, ∃ e, S e = q.1 ∧ R e = q.2 := fun q =>
    ⟨fun i => Sum.elim (fun t => q.1 t.1 t.2) (fun t => q.2 t.1 t.2) (f.symm i),
      by ext x j; simp [S], by ext x j; simp [R]⟩
  let X := (Site l → Site l → ℂ) × (Site l → Site l → ℝ) × (Site l → ℝ)
  have hB1 : BorelSpace ((Site l → Site l → ℝ) × (Site l → ℝ)) := inferInstance
  have hXB : BorelSpace X := Prod.borelSpace (α := Site l → Site l → ℂ)
    (β := (Site l → Site l → ℝ) × (Site l → ℝ))
  have hXS : SecondCountableTopology X := inferInstanceAs (SecondCountableTopology
    ((Site l → Site l → ℂ) × (Site l → Site l → ℝ) × (Site l → ℝ)))
  let Rel : X → (Fin N → ℝ) → Prop := fun x e =>
    (∀ y, (∀ i, p i ≠ y) → ∀ j, S e y j = 0) ∧ IsOrthProj (R e) ∧ S e * R e = S e ∧
      (S e)ᵀ * of x.2.1 * S e = R e ∧
      (∀ v : Fin kk → ℝ, ∑ y, (S e *ᵥ v) y ^ 2 ≤ C ^ 2 * Y * ∑ j, v j ^ 2) ∧
      ∀ v : Fin kk → ℝ, ∑ a, ‖(of x.1 *ᵥ colVec (S e) v) a‖ ^ 4 * x.2.2 a ≤
        C * (∑ j, (R e *ᵥ v) j ^ 2) ^ 2
  let g : α → X := fun ω => (fun a b => (Rmat (Host.resp K β (H ω) (ν ω)) *
      (Host.resp K β (H ω) (ν ω)).G) a b, fun a b => (Host.green (H ω) β (ν ω) a b).im,
    fun a => ((Host.resp K β (H ω) (ν ω)).mass a)⁻¹)
  have hrel : ∀ ω dm e, WarmEnd (Host.resp K β (H ω) (ν ω)) p C Y dm (S e, R e) ↔
      Rel (g ω) e ∧ dm ≤ ((R e).rank : ℝ) := by
    intro ω dm e
    have h1 : ∀ v, Fq (Host.resp K β (H ω) (ν ω)) (colVec (S e) v) =
        ∑ a, ‖(of (g ω).1 *ᵥ colVec (S e) v) a‖ ^ 4 * (g ω).2.2 a := fun v => by
      unfold Fq fourthC
      exact Finset.sum_congr rfl fun a _ => div_eq_mul_inv _ _
    have h2 : srcGram (Host.resp K β (H ω) (ν ω)) (S e) = (S e)ᵀ * of (g ω).2.1 * S e := rfl
    unfold WarmEnd SrcIn DirFourth
    simp only [h1, h2, Rel]
    tauto
  -- the green function is measurable
  have hGm : Measurable fun ω => Host.green (H ω) β (ν ω) := by
    have hP : Measurable fun ω => fieldPencil (H ω) 0 β (ν ω) := by
      refine Measurable.of_eval_matrix _ fun x z => ?_
      simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply]
      refine (hH.eval_matrix.sub_const _).sub (Measurable.const_mul ?_ _)
      by_cases hxz : x = z
      · subst hxz
        simp only [diagonal_apply_eq]
        exact (measurable_pi_apply x).comp hν
      · simp only [diagonal_apply_ne _ hxz]
        exact measurable_const
    have hB : BorelSpace (Matrix (Site l) (Site l) ℂ) :=
      inferInstanceAs (BorelSpace (Site l → Site l → ℂ))
    refine Measurable.of_eval_matrix _ fun x z => ?_
    unfold Host.green
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det).measurable.comp hP).inv.mul
      ((continuous_id.matrix_adjugate.matrix_elem x z).measurable.comp hP)
  have hym : ∀ a, Measurable fun ω => (ν ω a).im := fun a =>
    Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hg : Measurable g := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
      simp only [Rmat, diagonal_mul]
      exact (Complex.measurable_ofReal.comp ((hym a).const_mul β).sqrt).mul hGm.eval_matrix
    · exact Measurable.of_eval fun a => Measurable.of_eval fun b =>
        Complex.measurable_im.comp hGm.eval_matrix
    · refine Measurable.of_eval fun a => ?_
      exact (((hym a).pow_const 2).const_mul (β / K)).inv
  -- the relation is closed and its sections are bounded
  let T : Set (X × (Fin N → ℝ)) := {t | Rel t.1 t.2}
  have hS2 : Continuous fun t : X × (Fin N → ℝ) => S t.2 := hSc.comp continuous_snd
  have hR2 : Continuous fun t : X × (Fin N → ℝ) => R t.2 := hRc.comp continuous_snd
  have hM2 : Continuous fun t : X × (Fin N → ℝ) => (of t.1.1 : Matrix (Site l) (Site l) ℂ) :=
    continuous_fst.comp continuous_fst
  have hD2 : Continuous fun t : X × (Fin N → ℝ) => (of t.1.2.1 : Matrix (Site l) (Site l) ℝ) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hb2 : ∀ a, Continuous fun t : X × (Fin N → ℝ) => t.1.2.2 a := fun a =>
    (continuous_apply a).comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hT : IsClosed T := by
    have c1 : IsClosed {t : X × (Fin N → ℝ) | ∀ y, (∀ i, p i ≠ y) → ∀ j, S t.2 y j = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun j =>
        isClosed_eq (hS2.matrix_elem y j) continuous_const
    have c2 : IsClosed {t : X × (Fin N → ℝ) | IsOrthProj (R t.2)} :=
      (isClosed_eq hR2.matrix_transpose hR2).inter (isClosed_eq (hR2.matrix_mul hR2) hR2)
    have c3 : IsClosed {t : X × (Fin N → ℝ) | S t.2 * R t.2 = S t.2} :=
      isClosed_eq (hS2.matrix_mul hR2) hS2
    have c4 : IsClosed {t : X × (Fin N → ℝ) | (S t.2)ᵀ * of t.1.2.1 * S t.2 = R t.2} :=
      isClosed_eq ((hS2.matrix_transpose.matrix_mul hD2).matrix_mul hS2) hR2
    have c5 : IsClosed {t : X × (Fin N → ℝ) | ∀ v : Fin kk → ℝ,
        ∑ y, (S t.2 *ᵥ v) y ^ 2 ≤ C ^ 2 * Y * ∑ j, v j ^ 2} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le (continuous_finsetSum _ fun y _ =>
        ((continuous_apply y).comp (hS2.matrix_mulVec continuous_const)).pow 2) continuous_const
    have c6 : IsClosed {t : X × (Fin N → ℝ) | ∀ v : Fin kk → ℝ,
        ∑ a, ‖(of t.1.1 *ᵥ colVec (S t.2) v) a‖ ^ 4 * t.1.2.2 a ≤
          C * (∑ j, (R t.2 *ᵥ v) j ^ 2) ^ 2} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun v => isClosed_le (continuous_finsetSum _ fun a _ => ?_)
        (continuous_const.mul ((continuous_finsetSum _ fun j _ =>
          ((continuous_apply j).comp (hR2.matrix_mulVec continuous_const)).pow 2).pow 2))
      have hcol : Continuous fun t : X × (Fin N → ℝ) => colVec (S t.2) v :=
        continuous_pi fun a => Complex.continuous_ofReal.comp
          ((continuous_apply a).comp (hS2.matrix_mulVec continuous_const))
      exact (((continuous_apply a).comp (hM2.matrix_mulVec hcol)).norm.pow 4).mul (hb2 a)
    exact c1.inter (c2.inter (c3.inter (c4.inter (c5.inter c6))))
  let B : ℝ := 1 + C ^ 2 * Y
  have hTB : ∀ t ∈ T, ∀ i, |t.2 i| ≤ B := by
    rintro ⟨x, e⟩ ⟨-, h2, -, -, h5, -⟩ i
    change IsOrthProj (R e) at h2
    change ∀ v : Fin kk → ℝ, ∑ y, (S e *ᵥ v) y ^ 2 ≤ C ^ 2 * Y * ∑ j, v j ^ 2 at h5
    have hCY : 0 ≤ C ^ 2 * Y := by positivity
    have habs : ∀ s : ℝ, s ^ 2 ≤ B → |s| ≤ B := fun s hs => by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      nlinarith [hs, hCY]
    obtain ⟨i, rfl⟩ := f.surjective i
    refine habs _ ?_
    rcases i with ⟨y, j⟩ | ⟨i, j⟩
    · have h6 := h5 (Pi.single j 1)
      have h7 : (S e *ᵥ (Pi.single j 1 : Fin kk → ℝ)) y ^ 2 ≤
          ∑ y, (S e *ᵥ (Pi.single j 1 : Fin kk → ℝ)) y ^ 2 :=
        Finset.single_le_sum (f := fun y => (S e *ᵥ (Pi.single j 1 : Fin kk → ℝ)) y ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
      have h8 : ∑ i, (Pi.single j 1 : Fin kk → ℝ) i ^ 2 = 1 := by
        rw [Finset.sum_eq_single j] <;> simp +contextual
      rw [h8] at h6
      rw [mulVec_single_one] at h7 h6
      have h9 : (S e).col j y = e (f (Sum.inl (y, j))) := rfl
      rw [h9] at h7
      change e (f (Sum.inl (y, j))) ^ 2 ≤ 1 + C ^ 2 * Y
      linarith
    · have h6 : R e j j = ∑ i, R e i j ^ 2 := by
        conv_lhs => rw [← h2.2, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [h2.1.apply i j, sq]
      have h7 : ∀ i, R e i j ^ 2 ≤ R e j j := fun i => by
        rw [h6]
        exact Finset.single_le_sum (f := fun i => R e i j ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
      have h8 : R e j j ≤ 1 := by nlinarith [h7 j, sq_nonneg (R e j j)]
      have h9 := h7 i
      change (R e i j) ^ 2 ≤ 1 + C ^ 2 * Y
      linarith
  have hne : ∀ ω ∈ A, ∃ e, (g ω, e) ∈ T ∧ dim ω ≤ ((R e).rank : ℝ) := by
    intro ω hω
    obtain ⟨q, hq⟩ := h ω hω
    obtain ⟨e, h1, h2⟩ := hSR q
    refine ⟨e, (hrel ω (dim ω) e).1 ?_⟩
    rw [h1, h2]
    exact hq
  have hφ : Continuous fun e => -(R e).trace := hRc.matrix_trace.neg
  obtain ⟨m, hm, hmA⟩ := transfer_argmin hT
    (isCompact_univ_pi fun _ : Fin N => isCompact_Icc (a := -B) (b := B))
    (fun t ht => Set.mem_univ_pi.2 fun i => abs_le.1 (hTB t ht i)) hφ hg hA
    fun ω hω => (hne ω hω).imp fun e he => he.1
  have hT' : IsClosed {t : (X × ℝ) × (Fin N → ℝ) | (t.1.1, t.2) ∈ T ∧ -(R t.2).trace = t.1.2} :=
    (hT.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inter
      (isClosed_eq (hφ.comp continuous_snd) (continuous_snd.comp continuous_fst))
  obtain ⟨q, hq, hqA⟩ := transfer_select_fin hA B N hT' (fun t ht i => hTB _ ht.1 i)
    (hg.prodMk hm) fun ω hω => (hmA ω hω).1
  refine ⟨fun ω => (S (q ω), R (q ω)), Measurable.prodMk ?_ ?_, fun ω hω => ?_⟩
  · exact Measurable.of_eval_matrix _ fun x j =>
      (measurable_pi_apply (f (Sum.inl (x, j)))).comp hq
  · exact Measurable.of_eval_matrix _ fun x j =>
      (measurable_pi_apply (f (Sum.inr (x, j)))).comp hq
  · obtain ⟨h1, h2⟩ := hqA ω hω
    obtain ⟨e, h3, h4⟩ := hne ω hω
    refine (hrel ω (dim ω) (q ω)).2 ⟨h1, h4.trans ?_⟩
    have h5 := (hmA ω hω).2 e h3
    have h6 : -(R (q ω)).trace = m ω := h2
    rw [transfer_rank_trace h3.2.1.2, transfer_rank_trace h1.2.1.2]
    linarith

end Select

/-! ### The change of scale and the mixed bound -/

section Scale

variable {l : ℕ} [NeZero l] {kk : ℕ}

omit [NeZero l] in
/-- The pencil at `E = 0` as a diagonal shift. -/
private lemma transfer_pencil (H : Matrix (Site l) (Site l) ℂ) (β : ℝ) (ν : Site l → ℂ) :
    fieldPencil H 0 β ν = H - diagonal (fun z => (β : ℂ) * ν z) := by
  rw [fieldPencil, ← diagonal_smul, Complex.ofReal_zero, zero_smul, sub_zero]
  rfl

omit [NeZero l] in
private lemma transfer_pencil_scale {r : ℝ} (hr : 0 < r) (H : Matrix (Site l) (Site l) ℂ) (β : ℝ)
    (ν : Site l → ℂ) : fieldPencil ((r : ℂ) • H) 0 (r ^ 2 * β) (fun x => ν x / r) =
      (r : ℂ) • fieldPencil H 0 β ν := by
  have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [transfer_pencil, transfer_pencil, smul_sub]
  congr 1
  rw [← diagonal_smul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

private lemma transfer_green_scale {r : ℝ} (hr : 0 < r) {H : Matrix (Site l) (Site l) ℂ} {β : ℝ}
    {ν : Site l → ℂ} (hu : IsUnit (fieldPencil H 0 β ν).det) :
    Host.green ((r : ℂ) • H) (r ^ 2 * β) (fun x => ν x / r) =
      ((r : ℂ)⁻¹) • Host.green H β ν := by
  have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold Host.green
  rw [transfer_pencil_scale hr]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ h, one_smul,
    nonsing_inv_mul _ hu]

/-- A positive root in the units of `Y` is one in the units of `rY`. -/
lemma transfer_root_scale {r : ℝ} (hr : 0 < r) {H : Matrix (Site l) (Site l) ℂ} {β : ℝ}
    {ν : Site l → ℂ} (h : IsPositiveRoot H 0 β ν) :
    IsPositiveRoot ((r : ℂ) • H) 0 (r ^ 2 * β) (fun x => ν x / r) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · rw [transfer_pencil_scale hr, det_smul]
    exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ hr0)).mul h.1
  · have h1 := transfer_green_scale hr h.1
    unfold Host.green at h1
    rw [h1, Matrix.smul_apply, ← h.2.1 x, smul_eq_mul]
    exact div_eq_inv_mul _ _
  · rw [Complex.div_ofReal_im]
    exact div_pos (h.2.2 x) hr

/-- A source in the units of `Y` is one in the units of `rY`, `r ≥ 1/2`: the Gram matrix and the
vectors `RGSv` do not change, the masses and `‖S‖²` get the factor `r`. -/
lemma transfer_source_scale {r : ℝ} (hr : 1 / 2 ≤ r) {H : Matrix (Site l) (Site l) ℂ}
    {K β : ℝ} {ν : Site l → ℂ} (h : IsPositiveRoot H 0 β ν)
    {p : Fin kk → Site l} {Cw Y dim : ℝ} (hCw : 0 ≤ Cw) (hY : 0 ≤ Y) {q : Src l kk}
    (hq : WarmEnd (Host.resp K β H ν) p Cw Y dim q) :
    WarmEnd (Host.resp (K / r) (r ^ 2 * β) ((r : ℂ) • H) (fun x => ν x / r)) p (2 * Cw) (r * Y) dim
      (Real.sqrt r • q.1, q.2) := by
  have hr0 : 0 < r := by linarith
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hrr : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
  have hG := transfer_green_scale hr0 h.1
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := hq
  refine ⟨⟨fun x hx j => ?_, h2, ?_, ?_, fun v => ?_, h6⟩, fun v => ?_⟩
  · simp only [Matrix.smul_apply, h1 x hx j, smul_zero]
  · simp only [Matrix.smul_mul, h3]
  · have e : (Host.green ((r : ℂ) • H) (r ^ 2 * β) fun x => ν x / r).map Complex.im =
        r⁻¹ • (Host.green H β ν).map Complex.im := by
      rw [hG]
      ext x z
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_inv,
        Complex.im_ofReal_mul]
    change (Real.sqrt r • q.1)ᵀ * (Host.green ((r : ℂ) • H) (r ^ 2 * β) fun x => ν x / r).map
      Complex.im * (Real.sqrt r • q.1) = q.2
    have e2 : (Real.sqrt r • q.1)ᵀ * (r⁻¹ • (Host.green H β ν).map Complex.im) *
        (Real.sqrt r • q.1) = (Real.sqrt r * Real.sqrt r * r⁻¹) •
          (q.1ᵀ * (Host.green H β ν).map Complex.im * q.1) := by
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      ring
    rw [e, e2, hrr, mul_inv_cancel₀ hr0.ne', one_smul]
    exact h4
  · have h8 := h5 v
    have h9 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e : ∑ x, ((Real.sqrt r • q.1) *ᵥ v) x ^ 2 = r * ∑ x, (q.1 *ᵥ v) x ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hr0.le]
    rw [e]
    have h10 : 0 ≤ Cw ^ 2 * (r * Y) * ∑ j, v j ^ 2 := by positivity
    calc r * ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ r * (Cw ^ 2 * Y * ∑ j, v j ^ 2) :=
          mul_le_mul_of_nonneg_left h8 hr0.le
      _ ≤ _ := by nlinarith
  · have h8 := h7 v
    have hcol : ∀ x, ((Rmat (Host.resp (K / r) (r ^ 2 * β) ((r : ℂ) • H) fun x => ν x / r) *
        (Host.resp (K / r) (r ^ 2 * β) ((r : ℂ) • H) fun x => ν x / r).G) *ᵥ
          colVec (Real.sqrt r • q.1) v) x =
        ((Rmat (Host.resp K β H ν) * (Host.resp K β H ν).G) *ᵥ colVec q.1 v) x := by
      intro x
      have e1 : colVec (Real.sqrt r • q.1) v = (Real.sqrt r : ℂ) • colVec q.1 v := by
        funext a
        simp [colVec, smul_mulVec]
      have e2 : (Host.resp (K / r) (r ^ 2 * β) ((r : ℂ) • H) fun x => ν x / r).G =
          ((r : ℂ)⁻¹) • Host.green H β ν := hG
      have e3 : (r ^ 2 * β) * (ν x / r).im = r * (β * (ν x).im) := by
        rw [Complex.div_ofReal_im]
        field_simp
      rw [e1, e2, Matrix.mul_smul, smul_mulVec, mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul, ← mulVec_mulVec, Rmat, mulVec_diagonal]
      change (r : ℂ)⁻¹ * ((Real.sqrt r : ℂ) * ((Real.sqrt ((r ^ 2 * β) * (ν x / r).im) : ℂ) *
        (Host.green H β ν *ᵥ colVec q.1 v) x)) = (Real.sqrt (β * (ν x).im) : ℂ) *
        (Host.green H β ν *ᵥ colVec q.1 v) x
      rw [e3, Real.sqrt_mul hr0.le]
      have hrr' : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = r := by exact_mod_cast hrr
      push_cast
      field_simp
      linear_combination (Real.sqrt (β * (ν x).im) : ℂ) * (Host.green H β ν *ᵥ colVec q.1 v) x *
        hrr'
    have hm : ∀ x, (Host.resp (K / r) (r ^ 2 * β) ((r : ℂ) • H) fun x => ν x / r).mass x =
        r * (Host.resp K β H ν).mass x := by
      intro x
      change (r ^ 2 * β) / (K / r) * (ν x / r).im ^ 2 = r * (β / K * (ν x).im ^ 2)
      rw [Complex.div_ofReal_im]
      field_simp
    have e : Fq (Host.resp (K / r) (r ^ 2 * β) ((r : ℂ) • H) fun x => ν x / r)
        (colVec (Real.sqrt r • q.1) v) = r⁻¹ * Fq (Host.resp K β H ν) (colVec q.1 v) := by
      unfold Fq fourthC
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hcol, hm, div_mul_eq_div_div_swap, div_eq_inv_mul _ r]
    rw [e]
    have h9 : 0 ≤ (∑ j, (q.2 *ᵥ v) j ^ 2) ^ 2 := sq_nonneg _
    have h10 : r⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hr0 two_pos]
      linarith
    calc r⁻¹ * Fq (Host.resp K β H ν) (colVec q.1 v)
        ≤ r⁻¹ * (Cw * (∑ j, (q.2 *ᵥ v) j ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left h8 (inv_pos.2 hr0).le
      _ ≤ 2 * (Cw * (∑ j, (q.2 *ᵥ v) j ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_right h10 (mul_nonneg hCw h9)
      _ = _ := by ring

/-- The resolvent of a real symmetric matrix is symmetric. -/
private lemma transfer_green_symm {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) (β : ℝ)
    (ν : Site l → ℂ) : (Host.green H β ν)ᵀ = Host.green H β ν := by
  have h1 : Hᵀ = H := by
    ext x z
    have h2 := hH.1.apply x z
    rw [transpose_apply, ← h2]
    exact Complex.ext (by simp) (by simp [hH.2])
  unfold Host.green
  rw [transpose_nonsing_inv, transfer_pencil, transpose_sub, h1, diagonal_transpose]

private lemma transfer_wnorm_star (p : ℝ) (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm p c (star x) = wNorm p c x := by
  unfold wNorm
  simp only [Pi.star_apply, norm_star]

/-- The mixed bound at the width `1` from that of the response matrix: `N_1 = (C − C*)/(2i)`, and
`C` is symmetric. -/
lemma transfer_mix {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {K β : ℝ}
    (hK : 0 < K) (hβ : 0 < β) {ν : Site l → ℂ} (hν : IsPositiveRoot H 0 β ν) {t : ℝ}
    (h : MixLe (Host.resp K β H ν).mass (Host.resp K β H ν).C t) :
    MixLe (Host.resp K β H ν).mass (passiveN (Host.resp K β H ν).C 1) t := by
  have hc : ∀ a, 0 < (Host.resp K β H ν).mass a := fun a =>
    mul_pos (div_pos hβ hK) (pow_pos (hν.2.2 a) 2)
  have hdet : IsUnit (Host.resp K β H ν).C.det := by
    have hD : IsUnit (diagonal fun x => (Real.sqrt (ν x).im : ℂ)).det := by
      rw [det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.2 fun x _ =>
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hν.2.2 x)).ne'
    have e : (Host.resp K β H ν).C = (β : ℂ) • ((diagonal fun x => (Real.sqrt (ν x).im : ℂ)) *
        Host.green H β ν * diagonal fun x => (Real.sqrt (ν x).im : ℂ)) := by
      ext a b
      rw [Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
      change (β : ℂ) * (Real.sqrt (ν a).im : ℂ) * Host.green H β ν a b * (Real.sqrt (ν b).im : ℂ) =
        _
      ring
    rw [e, det_smul, det_mul, det_mul]
    exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hβ.ne'))).mul
      ((hD.mul (isUnit_nonsing_inv_det _ hν.1)).mul hD)
  have hsym : (Host.resp K β H ν).Cᵀ = (Host.resp K β H ν).C := by
    ext a b
    have h1 : Host.green H β ν b a = Host.green H β ν a b :=
      congrFun (congrFun (transfer_green_symm hH β ν) a) b
    change (β : ℂ) * (Real.sqrt (ν b).im : ℂ) * Host.green H β ν b a * (Real.sqrt (ν a).im : ℂ) =
      (β : ℂ) * (Real.sqrt (ν a).im : ℂ) * Host.green H β ν a b * (Real.sqrt (ν b).im : ℂ)
    rw [h1]
    ring
  generalize (Host.resp K β H ν).C = C at h hdet hsym ⊢
  have hstar : MixLe (Host.resp K β H ν).mass Cᴴ t := by
    intro x
    have hT : Cᴴᵀ = Cᴴ := by
      ext a b
      rw [transpose_apply, conjTranspose_apply, conjTranspose_apply]
      exact congrArg star (congrFun (congrFun hsym b) a)
    have e : Cᴴ *ᵥ x = star (C *ᵥ star x) := by
      rw [star_mulVec, star_star, ← mulVec_transpose, hT]
    rw [e, transfer_wnorm_star]
    exact (h (star x)).trans_eq (by rw [transfer_wnorm_star])
  have hC1 : passiveC C 1 = C := by
    simp [passiveC, nonsing_inv_nonsing_inv _ hdet]
  have h2 := Stage.pair_mix_smul hc (2 * Complex.I)⁻¹ (Stage.pair_mix_add hc h
    (Stage.pair_mix_smul hc (-1) hstar))
  have e : passiveN C 1 = (2 * Complex.I)⁻¹ • (C + (-1 : ℂ) • Cᴴ) := by
    rw [passiveN, hC1, neg_one_smul, sub_eq_add_neg]
  rw [e]
  refine Stage.pair_mix_le hc h2 (le_of_eq ?_)
  simp
  ring

end Scale

/-! ### The fourth norm on the host -/

section Fourth

set_option maxHeartbeats 800000 in
-- the near part, the far part and the masses are estimated in one proof
/-- The fourth norm of a source on the host against the one of its image on a primary square: near
the sites the resolvents and the roots agree up to `ε`, away from the sites the resolvent is at
most `ε`, and the `ℓ²` bounds of the resolvents make the errors summable. -/
private lemma transfer_fourth {l l' : ℕ} [NeZero l] [NeZero l'] {H : Matrix (Site l) (Site l) ℂ}
    {H' : Matrix (Site l') (Site l') ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    {K β Z ε : ℝ} (hK : 0 < K) (hβ : 0 < β) (hβ4 : β ≤ 4) (hβZ : β⁻¹ ≤ Z) (hKZ : K / β ≤ Z)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) {ν : Site l → ℂ} {ν' : Site l' → ℂ}
    (hν : ∀ x, 1 / 2 ≤ (ν x).im ∧ (ν x).im ≤ 3 / 2)
    (hν' : ∀ x, 1 / 2 ≤ (ν' x).im ∧ (ν' x).im ≤ 3 / 2) (e : Site l → Site l')
    {T U : Finset (Site l)} (hTU : T ⊆ U) (he : Set.InjOn e U) (hT : (T.card : ℝ) ≤ Z)
    (hfar : ∀ x, x ∉ U → ∀ z ∈ T, ‖Host.green H β ν x z‖ ≤ ε)
    (hnear : ∀ x ∈ U, ∀ z ∈ T,
      ‖Host.green H β ν x z - Host.green H' β ν' (e x) (e z)‖ ≤ ε)
    (hνU : ∀ x ∈ U, ‖ν x - ν' (e x)‖ ≤ ε) {s : Site l → ℝ} (hs : ∀ x, x ∉ T → s x = 0)
    {s' : Site l' → ℝ} (hs' : ∀ x ∈ T, s' (e x) = s x)
    (hs0 : ∀ y, (∀ x ∈ T, e x ≠ y) → s' y = 0) :
    Fq (Host.resp K β H ν) (fun x => (s x : ℂ)) ≤
      16 * Fq (Host.resp K β H' ν') (fun y => (s' y : ℂ)) +
        16000 * Z ^ 3 * ε ^ 2 * (∑ x, s x ^ 2) ^ 2 := by
  classical
  have hZ0 : 0 < Z := (inv_pos.2 hβ).trans_le hβZ
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ x, s x ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAT : ∑ x ∈ T, s x ^ 2 = A := by
    rw [hA]
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [hs x hx]; simp
  have heT : Set.InjOn e T := he.mono (Finset.coe_subset.2 hTU)
  have hpush : ∀ f : Site l' → ℂ, ∑ y, f y * (s' y : ℂ) = ∑ x ∈ T, f (e x) * (s x : ℂ) := by
    intro f
    rw [← Finset.sum_subset (Finset.subset_univ (T.image e)) fun y _ hy => ?_,
      Finset.sum_image fun x hx x' hx' h => heT hx hx' h]
    · exact Finset.sum_congr rfl fun x hx => by rw [hs' x hx]
    · rw [hs0 y fun x hx h => hy (Finset.mem_image.2 ⟨x, hx, h⟩)]
      simp
  have hA' : ∑ y, s' y ^ 2 = A := by
    rw [← hAT, ← Finset.sum_subset (Finset.subset_univ (T.image e)) fun y _ hy => ?_,
      Finset.sum_image fun x hx x' hx' h => heT hx hx' h]
    · exact Finset.sum_congr rfl fun x hx => by rw [hs' x hx]
    · rw [hs0 y fun x hx h => hy (Finset.mem_image.2 ⟨x, hx, h⟩)]
      simp
  have hpull : ∀ f : Site l → ℂ, ∑ x, f x * (s x : ℂ) = ∑ x ∈ T, f x * (s x : ℂ) := fun f =>
    (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by rw [hs x hx]; simp).symm
  -- the smallness of a sum over the sites
  have hCS : ∀ m : Site l → ℂ, (∀ z ∈ T, ‖m z‖ ≤ ε) →
      ‖∑ z ∈ T, m z * (s z : ℂ)‖ ^ 2 ≤ Z * ε ^ 2 * A := by
    intro m hm
    have h1 : ‖∑ z ∈ T, m z * (s z : ℂ)‖ ≤ ∑ z ∈ T, ε * |s z| :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hm z hz) (abs_nonneg _))
    calc ‖∑ z ∈ T, m z * (s z : ℂ)‖ ^ 2 ≤ (∑ z ∈ T, ε * |s z|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ T.card * ∑ z ∈ T, (ε * |s z|) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = T.card * (ε ^ 2 * A) := by
          have h2 : ∑ z ∈ T, (ε * |s z|) ^ 2 = ε ^ 2 * A := by
            rw [← hAT, Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by rw [mul_pow, sq_abs]
          rw [h2]
      _ ≤ Z * (ε ^ 2 * A) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = _ := by ring
  -- the vectors `RGs` on the two tori
  obtain ⟨g, hg⟩ : ∃ g : Site l → ℂ, g = Host.green H β ν *ᵥ fun x => (s x : ℂ) := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g : Site l' → ℂ, g = Host.green H' β ν' *ᵥ fun x => (s' x : ℂ) :=
    ⟨_, rfl⟩
  have hgx : ∀ x, g x = ∑ z ∈ T, Host.green H β ν x z * (s z : ℂ) := fun x => by
    rw [hg]; exact hpull _
  have hgx' : ∀ y, g' y = ∑ z ∈ T, Host.green H' β ν' y (e z) * (s z : ℂ) := fun y => by
    rw [hg']; exact hpush _
  have hl2 : ∑ x, ‖g x‖ ^ 2 ≤ (2 / β) ^ 2 * A := by
    have h1 := (Host.green_gap hH hβ fun x => (hν x).1).2 fun x => (s x : ℂ)
    rw [hg, hA]
    refine h1.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hl2' : ∑ x, ‖g' x‖ ^ 2 ≤ (2 / β) ^ 2 * A := by
    have h1 := (Host.green_gap hH' hβ fun x => (hν' x).1).2 fun x => (s' x : ℂ)
    rw [hg', ← hA']
    refine h1.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hβi : 0 < β⁻¹ := inv_pos.2 hβ
  have h6 : ∀ {m : ℕ} [NeZero m] (μ : Site m → ℂ) (γ : Site m → ℂ),
      (∀ x, 1 / 2 ≤ (μ x).im ∧ (μ x).im ≤ 3 / 2) → ∑ x, ‖γ x‖ ^ 2 ≤ (2 / β) ^ 2 * A →
      ∑ x, β * (μ x).im * ‖γ x‖ ^ 2 ≤ 6 * Z * A := by
    intro m _ μ γ hμ hγ
    calc ∑ x, β * (μ x).im * ‖γ x‖ ^ 2 ≤ ∑ x, β * (3 / 2) * ‖γ x‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hμ x).2 hβ.le) (sq_nonneg _)
      _ = β * (3 / 2) * ∑ x, ‖γ x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ β * (3 / 2) * ((2 / β) ^ 2 * A) := mul_le_mul_of_nonneg_left hγ (by positivity)
      _ = 6 * β⁻¹ * A := by field_simp; ring
      _ ≤ 6 * Z * A := by gcongr
  have hz2 := h6 ν g hν hl2
  have hz2' := h6 ν' g' hν' hl2'
  obtain ⟨z, hz⟩ : ∃ z : Site l → ℂ, z = fun x => (Real.sqrt (β * (ν x).im) : ℂ) * g x :=
    ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z : Site l' → ℂ, z = fun x => (Real.sqrt (β * (ν' x).im) : ℂ) * g' x :=
    ⟨_, rfl⟩
  have hnz : ∀ x, ‖z x‖ ^ 2 = β * (ν x).im * ‖g x‖ ^ 2 := fun x => by
    rw [hz]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Real.sq_sqrt (mul_nonneg hβ.le (by linarith [(hν x).1]))]
  have hnz' : ∀ x, ‖z' x‖ ^ 2 = β * (ν' x).im * ‖g' x‖ ^ 2 := fun x => by
    rw [hz']
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Real.sq_sqrt (mul_nonneg hβ.le (by linarith [(hν' x).1]))]
  simp only [← hnz] at hz2
  simp only [← hnz'] at hz2'
  obtain ⟨c, hc⟩ : ∃ c : Site l → ℝ, c = fun x => β / K * (ν x).im ^ 2 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c : Site l' → ℝ, c = fun x => β / K * (ν' x).im ^ 2 := ⟨_, rfl⟩
  have hF : Fq (Host.resp K β H ν) (fun x => (s x : ℂ)) = ∑ x, ‖z x‖ ^ 4 / c x := by
    unfold Fq fourthC
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mulVec_mulVec, Rmat, mulVec_diagonal, hz, hc, hg]
    rfl
  have hF' : Fq (Host.resp K β H' ν') (fun x => (s' x : ℂ)) = ∑ x, ‖z' x‖ ^ 4 / c' x := by
    unfold Fq fourthC
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mulVec_mulVec, Rmat, mulVec_diagonal, hz', hc', hg']
    rfl
  have hc0 : ∀ x, 0 < c x := fun x => by
    rw [hc]
    have := (hν x).1
    positivity
  have hc0' : ∀ x, 0 < c' x := fun x => by
    rw [hc']
    have := (hν' x).1
    positivity
  have hci : ∀ x, (c x)⁻¹ ≤ 4 * Z := fun x => by
    have h1 : β / K * (1 / 4) ≤ c x := by
      rw [hc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [(hν x).1]) (by positivity)
    calc (c x)⁻¹ ≤ (β / K * (1 / 4))⁻¹ := inv_anti₀ (by positivity) h1
      _ = 4 * (K / β) := by field_simp
      _ ≤ 4 * Z := by linarith
  have hZε : 0 ≤ Z * ε ^ 2 * A := by positivity
  -- away from the sites
  have hout : ∑ x ∈ Finset.univ.filter (fun x => x ∉ U), ‖z x‖ ^ 4 / c x ≤
      144 * Z ^ 3 * ε ^ 2 * A ^ 2 := by
    have h1 : ∀ x ∈ Finset.univ.filter (fun x => x ∉ U), ‖z x‖ ^ 4 / c x ≤
        4 * Z * (6 * (Z * ε ^ 2 * A)) * ‖z x‖ ^ 2 := by
      intro x hx
      have hxU := (Finset.mem_filter.1 hx).2
      have h2 : ‖z x‖ ^ 2 ≤ 6 * (Z * ε ^ 2 * A) := by
        rw [hnz, hgx]
        have h3 := hCS _ (hfar x hxU)
        have h4 : β * (ν x).im ≤ 6 := by nlinarith [(hν x).1, (hν x).2]
        calc _ ≤ 6 * ‖∑ z ∈ T, Host.green H β ν x z * (s z : ℂ)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
          _ ≤ _ := by linarith
      rw [div_eq_inv_mul, show ‖z x‖ ^ 4 = ‖z x‖ ^ 2 * ‖z x‖ ^ 2 by ring, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul (hci x) h2 (sq_nonneg _) (by positivity)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => x ∉ U), ‖z x‖ ^ 2 ≤ 6 * Z * A :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        sq_nonneg _).trans hz2
    calc _ ≤ 4 * Z * (6 * (Z * ε ^ 2 * A)) * (6 * Z * A) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  -- near the sites
  obtain ⟨D, hD⟩ : ∃ D : Site l → ℂ, D = fun x => z x - z' (e x) := ⟨_, rfl⟩
  have hDs : ∀ x ∈ U, ‖D x‖ ^ 2 ≤ 20 * (Z * ε ^ 2 * A) := by
    intro x hx
    obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (β * (ν x).im) := ⟨_, rfl⟩
    obtain ⟨r', hr'⟩ : ∃ r, r = Real.sqrt (β * (ν' (e x)).im) := ⟨_, rfl⟩
    have e1 : D x = (r' : ℂ) * (g x - g' (e x)) + ((r - r' : ℝ) : ℂ) * g x := by
      rw [hD, hz, hz', hr, hr']
      push_cast
      ring
    have h1 : ‖g x - g' (e x)‖ ^ 2 ≤ Z * ε ^ 2 * A := by
      rw [hgx, hgx', ← Finset.sum_sub_distrib]
      have h2 := hCS _ (hnear x hx)
      simpa only [sub_mul] using h2
    have h2 : r' ^ 2 ≤ 6 := by
      rw [hr', Real.sq_sqrt (mul_nonneg hβ.le (by linarith [(hν' (e x)).1]))]
      nlinarith [(hν' (e x)).1, (hν' (e x)).2]
    have h3 : (r - r') ^ 2 ≤ β * ε ^ 2 := by
      have hrs : r ^ 2 = β * (ν x).im := by
        rw [hr]; exact Real.sq_sqrt (mul_nonneg hβ.le (by linarith [(hν x).1]))
      have hrs' : r' ^ 2 = β * (ν' (e x)).im := by
        rw [hr']; exact Real.sq_sqrt (mul_nonneg hβ.le (by linarith [(hν' (e x)).1]))
      have hr0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
      have hr0' : 0 ≤ r' := hr' ▸ Real.sqrt_nonneg _
      have h4 : |(ν x).im - (ν' (e x)).im| ≤ ε := by
        rw [← Complex.sub_im]
        exact (Complex.abs_im_le_norm _).trans (hνU x hx)
      have h5 : β ≤ (r + r') ^ 2 := by
        nlinarith [mul_nonneg hr0 hr0', (hν x).1, (hν' (e x)).1]
      have h6 : (r - r') ^ 2 * (r + r') ^ 2 = β ^ 2 * ((ν x).im - (ν' (e x)).im) ^ 2 := by
        rw [← mul_pow, show (r - r') * (r + r') = r ^ 2 - r' ^ 2 by ring, hrs, hrs']
        ring
      have h7 : ((ν x).im - (ν' (e x)).im) ^ 2 ≤ ε ^ 2 := sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
      have h8 : (r - r') ^ 2 * β ≤ β * ε ^ 2 * β :=
        calc (r - r') ^ 2 * β ≤ (r - r') ^ 2 * (r + r') ^ 2 :=
              mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
          _ = β ^ 2 * ((ν x).im - (ν' (e x)).im) ^ 2 := h6
          _ ≤ β ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_left h7 (sq_nonneg _)
          _ = _ := by ring
      exact le_of_mul_le_mul_right h8 hβ
    have h4 : ‖g x‖ ^ 2 ≤ (2 / β) ^ 2 * A :=
      (Finset.single_le_sum (f := fun x => ‖g x‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ x)).trans hl2
    have h5 : (r - r') ^ 2 * ‖g x‖ ^ 2 ≤ 4 * (Z * ε ^ 2 * A) :=
      calc (r - r') ^ 2 * ‖g x‖ ^ 2 ≤ β * ε ^ 2 * ((2 / β) ^ 2 * A) :=
            mul_le_mul h3 h4 (sq_nonneg _) (by positivity)
        _ = 4 * (β⁻¹ * ε ^ 2 * A) := by field_simp; ring
        _ ≤ 4 * (Z * ε ^ 2 * A) := by gcongr
    have h6 : r' ^ 2 * ‖g x - g' (e x)‖ ^ 2 ≤ 6 * (Z * ε ^ 2 * A) :=
      mul_le_mul h2 h1 (sq_nonneg _) (by norm_num)
    have h7 : ‖D x‖ ≤ r' * ‖g x - g' (e x)‖ + |r - r'| * ‖g x‖ := by
      rw [e1]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (hr' ▸ Real.sqrt_nonneg _ : 0 ≤ r')]
    calc ‖D x‖ ^ 2 ≤ (r' * ‖g x - g' (e x)‖ + |r - r'| * ‖g x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h7 2
      _ ≤ 2 * (r' ^ 2 * ‖g x - g' (e x)‖ ^ 2) + 2 * ((r - r') ^ 2 * ‖g x‖ ^ 2) := by
          rw [← sq_abs (r - r')]
          nlinarith [sq_nonneg (r' * ‖g x - g' (e x)‖ - |r - r'| * ‖g x‖)]
      _ ≤ _ := by linarith
  have himg : ∀ f : Site l' → ℝ, (∀ y, 0 ≤ f y) → ∑ x ∈ U, f (e x) ≤ ∑ y, f y := by
    intro f hf
    rw [← Finset.sum_image (f := f) fun x hx x' hx' h => he hx hx' h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hf y
  have hD2 : ∑ x ∈ U, ‖D x‖ ^ 2 ≤ 24 * Z * A := by
    have h1 : ∀ x ∈ U, ‖D x‖ ^ 2 ≤ 2 * ‖z x‖ ^ 2 + 2 * ‖z' (e x)‖ ^ 2 := by
      intro x _
      have h2 : ‖D x‖ ≤ ‖z x‖ + ‖z' (e x)‖ := by rw [hD]; exact norm_sub_le _ _
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (‖z x‖ - ‖z' (e x)‖)]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 : ∑ x ∈ U, ‖z x‖ ^ 2 ≤ 6 * Z * A :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        sq_nonneg _).trans hz2
    have h3 := (himg (fun y => ‖z' y‖ ^ 2) fun _ => sq_nonneg _).trans hz2'
    linarith
  have hin : ∑ x ∈ U, ‖z x‖ ^ 4 / c x ≤ 16 * (∑ y, ‖z' y‖ ^ 4 / c' y) +
      15360 * Z ^ 3 * ε ^ 2 * A ^ 2 := by
    have h1 : ∀ x ∈ U, ‖z x‖ ^ 4 / c x ≤ 16 * (‖z' (e x)‖ ^ 4 / c' (e x)) +
        8 * (4 * Z * (20 * (Z * ε ^ 2 * A))) * ‖D x‖ ^ 2 := by
      intro x hx
      have h2 : ‖z x‖ ^ 4 ≤ 8 * ‖z' (e x)‖ ^ 4 + 8 * ‖D x‖ ^ 4 := by
        have h3 : ‖z x‖ ≤ ‖z' (e x)‖ + ‖D x‖ := by
          have : z x = z' (e x) + D x := by rw [hD]; ring
          rw [this]
          exact norm_add_le _ _
        refine (pow_le_pow_left₀ (norm_nonneg _) h3 4).trans ?_
        have h4 := add_pow_le (norm_nonneg (z' (e x))) (norm_nonneg (D x)) 4
        norm_num at h4
        linarith
      have h3 : (c x)⁻¹ ≤ 2 * (c' (e x))⁻¹ := by
        have h4 : c' (e x) ≤ 2 * c x := by
          rw [hc, hc']
          have h5 : (ν' (e x)).im ≤ (ν x).im + ε := by
            have h6 := (Complex.abs_im_le_norm _).trans (hνU x hx)
            rw [Complex.sub_im] at h6
            linarith [(abs_le.1 h6).1]
          have h6 : (ν' (e x)).im ^ 2 ≤ 2 * (ν x).im ^ 2 := by
            nlinarith [(hν x).1, (hν' (e x)).1]
          have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ β / K)
          simp only
          linarith
        rw [show 2 * (c' (e x))⁻¹ = (c' (e x) / 2)⁻¹ by rw [inv_div]; ring]
        exact inv_anti₀ (by linarith [hc0' (e x)]) (by linarith)
      have h4 : (c x)⁻¹ * ‖D x‖ ^ 4 ≤ 4 * Z * (20 * (Z * ε ^ 2 * A)) * ‖D x‖ ^ 2 := by
        rw [show ‖D x‖ ^ 4 = ‖D x‖ ^ 2 * ‖D x‖ ^ 2 by ring, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hci x) (hDs x hx) (sq_nonneg _) (by positivity)) (sq_nonneg _)
      have h5 : (c x)⁻¹ * ‖z' (e x)‖ ^ 4 ≤ 2 * (c' (e x))⁻¹ * ‖z' (e x)‖ ^ 4 :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      have h6 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 (hc0 x)).le
      rw [div_eq_inv_mul, div_eq_inv_mul]
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 := himg (fun y => ‖z' y‖ ^ 4 / c' y) fun y => div_nonneg (by positivity) (hc0' y).le
    have h3 : 8 * (4 * Z * (20 * (Z * ε ^ 2 * A))) * ∑ x ∈ U, ‖D x‖ ^ 2 ≤
        8 * (4 * Z * (20 * (Z * ε ^ 2 * A))) * (24 * Z * A) :=
      mul_le_mul_of_nonneg_left hD2 (by positivity)
    have h4 : 8 * (4 * Z * (20 * (Z * ε ^ 2 * A))) * (24 * Z * A) =
        15360 * Z ^ 3 * ε ^ 2 * A ^ 2 := by ring
    linarith
  have hsplit : ∑ x, ‖z x‖ ^ 4 / c x = (∑ x ∈ U, ‖z x‖ ^ 4 / c x) +
      ∑ x ∈ Finset.univ.filter (fun x => x ∉ U), ‖z x‖ ^ 4 / c x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ U)]
    congr 1
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [hF, hF', ← hA, hsplit]
  have hpos : 0 ≤ Z ^ 3 * ε ^ 2 * A ^ 2 := by positivity
  linarith

end Fourth

/-! ### The whitening on the host -/

section Whiten

private lemma transfer_gram_quad {l kk : ℕ} [NeZero l] (d : RespData l)
    (S : Matrix (Site l) (Fin kk) ℝ) (u : Fin kk → ℝ) :
    u ⬝ᵥ (srcGram d S *ᵥ u) =
      ∑ x, ∑ z, (S *ᵥ u) x * (d.G x z).im * (S *ᵥ u) z := by
  have h : u ⬝ᵥ (srcGram d S *ᵥ u) = (S *ᵥ u) ⬝ᵥ (d.G.map Complex.im *ᵥ (S *ᵥ u)) :=
    resid_emb_quad S (d.G.map Complex.im) u
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (S *ᵥ u) x * ∑ z, (d.G x z).im * (S *ᵥ u) z = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- A source on a primary square carried to the host: the vectors are moved to the sites, and the
Gram matrix, close to the identity on the range of the projection, is normalized there. -/
private lemma transfer_whiten {l l' : ℕ} [NeZero l] [NeZero l'] {H : Matrix (Site l) (Site l) ℂ}
    {H' : Matrix (Site l') (Site l') ℂ} (hH : RealSym H) (hH' : RealSym H')
    {K β Z ε : ℝ} (hK : 0 < K) (hβ : 0 < β) (hβ4 : β ≤ 4) (hβZ : β⁻¹ ≤ Z) (hKZ : K / β ≤ Z)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) {ν : Site l → ℂ} {ν' : Site l' → ℂ}
    (hν : ∀ x, 1 / 2 ≤ (ν x).im ∧ (ν x).im ≤ 3 / 2)
    (hν' : ∀ x, 1 / 2 ≤ (ν' x).im ∧ (ν' x).im ≤ 3 / 2) (e : Site l → Site l')
    {T U : Finset (Site l)} (hTU : T ⊆ U) (he : Set.InjOn e U) (hT : (T.card : ℝ) ≤ Z)
    (hfar : ∀ x, x ∉ U → ∀ z ∈ T, ‖Host.green H β ν x z‖ ≤ ε)
    (hnear : ∀ x ∈ U, ∀ z ∈ T,
      ‖Host.green H β ν x z - Host.green H' β ν' (e x) (e z)‖ ≤ ε)
    (hνU : ∀ x ∈ U, ‖ν x - ν' (e x)‖ ≤ ε) {kk : ℕ} (p : Fin kk → Site l)
    (hp : ∀ x, x ∈ T ↔ ∃ i, p i = x) {C₁ Yo ε₂ D : ℝ} (hC₁ : 1 ≤ C₁) (hYo : 0 ≤ Yo)
    (hε₂ : 0 ≤ ε₂)
    (hgram : ∀ s : Site l → ℝ, |∑ x ∈ T, ∑ z ∈ T, s x * ((Host.green H β ν x z).im -
      (Host.green H' β ν' (e x) (e z)).im) * s z| ≤ ε₂ * ∑ x ∈ T, s x ^ 2)
    (h₂ : ε₂ * (C₁ ^ 2 * Yo) ≤ 1 / 2) (h₄ : 16000 * Z ^ 3 * ε ^ 2 * (C₁ ^ 2 * Yo) ^ 2 ≤ 1)
    {q' : Src l' kk}
    (hq : WarmEnd (Host.resp K β H' ν') (fun i => e (p i)) C₁ Yo D q') :
    ∃ q : Src l kk, WarmEnd (Host.resp K β H ν) p (68 * C₁) Yo D q := by
  classical
  obtain ⟨S', P⟩ := q'
  obtain ⟨⟨h1, hP, h3, h4, h5, h6⟩, h7⟩ := hq
  simp only at h1 hP h3 h4 h5 h6
  have heT : Set.InjOn e T := he.mono (Finset.coe_subset.2 hTU)
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Site l) (Fin kk) ℝ,
    S = of fun x j => if x ∈ T then S' (e x) j else 0 := ⟨_, rfl⟩
  have hSv : ∀ u x, (S *ᵥ u) x = if x ∈ T then (S' *ᵥ u) (e x) else 0 := by
    intro u x
    rw [hS]
    unfold mulVec dotProduct
    simp only [of_apply]
    split_ifs with h
    · rfl
    · simp
  have hS'0 : ∀ u y, (∀ x ∈ T, e x ≠ y) → (S' *ᵥ u) y = 0 := by
    intro u y hy
    have h8 : ∀ j, S' y j = 0 := h1 y fun i => hy _ ((hp _).2 ⟨i, rfl⟩)
    change ∑ j, S' y j * u j = 0
    exact Finset.sum_eq_zero fun j _ => by rw [h8, zero_mul]
  have hSs : ∀ u, ∑ x, (S *ᵥ u) x ^ 2 = ∑ x ∈ T, (S' *ᵥ u) (e x) ^ 2 := by
    intro u
    rw [← Finset.sum_subset (Finset.subset_univ T) fun x _ hx => by rw [hSv, ite_eq_right hx]; simp]
    exact Finset.sum_congr rfl fun x hx => by rw [hSv, ite_eq_left hx]
  have hSb : ∀ u, ∑ x, (S *ᵥ u) x ^ 2 ≤ C₁ ^ 2 * Yo * ∑ j, u j ^ 2 := by
    intro u
    refine le_trans ?_ (h5 u)
    rw [hSs, ← Finset.sum_image (f := fun y => (S' *ᵥ u) y ^ 2) fun x hx x' hx' h => heT hx hx' h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => sq_nonneg _
  have hSP : S * P = S := by
    ext x j
    have h8 := congrFun (congrFun h3 (e x)) j
    rw [Matrix.mul_apply] at h8 ⊢
    rw [hS]
    simp only [of_apply]
    split_ifs with h
    · exact h8
    · simp
  obtain ⟨A, hA⟩ : ∃ A, A = srcGram (Host.resp K β H ν) S := ⟨_, rfl⟩
  have hGs : ((Host.resp K β H ν).G.map Complex.im)ᵀ = (Host.resp K β H ν).G.map Complex.im := by
    rw [← transpose_map]
    exact congrArg (fun M => Matrix.map M Complex.im) (transfer_green_symm hH β ν)
  have hAs : A.IsSymm := by
    rw [hA]
    unfold Matrix.IsSymm srcGram
    rw [transpose_mul, transpose_mul, transpose_transpose, hGs, Matrix.mul_assoc]
  have hPA : P * A = A := by
    rw [hA]
    unfold srcGram
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 2
    conv_rhs => rw [← hSP, transpose_mul, hP.1.eq]
  have hPv : ∀ u, ∑ j, (P *ᵥ u) j ^ 2 = (P *ᵥ u) ⬝ᵥ (P *ᵥ (P *ᵥ u)) := by
    intro u
    rw [mulVec_mulVec, hP.2]
    simp [dotProduct, sq]
  have hlow : ∀ u : Fin kk → ℝ, 1 / 2 * ∑ j, (P *ᵥ u) j ^ 2 ≤ u ⬝ᵥ (A *ᵥ u) := by
    intro u
    obtain ⟨u', hu'⟩ : ∃ u', u' = P *ᵥ u := ⟨_, rfl⟩
    have e1 : S *ᵥ u = S *ᵥ u' := by rw [hu', mulVec_mulVec, hSP]
    have e2 : u ⬝ᵥ (A *ᵥ u) = ∑ x ∈ T, ∑ z ∈ T, (S' *ᵥ u') (e x) *
        (Host.green H β ν x z).im * (S' *ᵥ u') (e z) := by
      rw [hA, transfer_gram_quad, e1]
      rw [← Finset.sum_subset (Finset.subset_univ T) fun x _ hx => by
        simp only [hSv, ite_eq_right hx, zero_mul, Finset.sum_const_zero]]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_subset (Finset.subset_univ T) fun z _ hz => by
        simp only [hSv, ite_eq_right hz, mul_zero]]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [hSv, hSv, ite_eq_left hx, ite_eq_left hz]
      rfl
    have hsum : ∀ f : Site l' → ℝ, (∀ y, (∀ x ∈ T, e x ≠ y) → f y = 0) →
        ∑ y, f y = ∑ x ∈ T, f (e x) := by
      intro f hf
      rw [← Finset.sum_image (f := f) fun x hx x' hx' h => heT hx hx' h]
      exact (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => hf y fun x hx h =>
        hy (Finset.mem_image.2 ⟨x, hx, h⟩)).symm
    have e3 : ∑ j, u' j ^ 2 = ∑ x ∈ T, ∑ z ∈ T, (S' *ᵥ u') (e x) *
        (Host.green H' β ν' (e x) (e z)).im * (S' *ᵥ u') (e z) := by
      have h8 := transfer_gram_quad (Host.resp K β H' ν') S' u'
      rw [h4] at h8
      rw [hu', hPv, ← hu', h8, hsum _ fun y hy => by
        simp only [hS'0 _ y hy, zero_mul, Finset.sum_const_zero]]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsum _ fun y hy => by rw [hS'0 _ y hy, mul_zero]]
      rfl
    have h8 := hgram fun x => (S' *ᵥ u') (e x)
    have e4 : ∑ x ∈ T, ∑ z ∈ T, (S' *ᵥ u') (e x) * ((Host.green H β ν x z).im -
        (Host.green H' β ν' (e x) (e z)).im) * (S' *ᵥ u') (e z) =
        u ⬝ᵥ (A *ᵥ u) - ∑ j, u' j ^ 2 := by
      rw [e2, e3, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e4, ← hSs] at h8
    have h9 : ε₂ * ∑ x, (S *ᵥ u') x ^ 2 ≤ 1 / 2 * ∑ j, u' j ^ 2 :=
      calc ε₂ * ∑ x, (S *ᵥ u') x ^ 2 ≤ ε₂ * (C₁ ^ 2 * Yo * ∑ j, u' j ^ 2) :=
            mul_le_mul_of_nonneg_left (hSb u') hε₂
        _ = ε₂ * (C₁ ^ 2 * Yo) * ∑ j, u' j ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [← hu']
    have h10 := (abs_le.1 h8).1
    linarith
  obtain ⟨hN1, hN2, hN3, hN4⟩ := srcNorm_spec hAs hP hPA (by norm_num : (0 : ℝ) < 1 / 2) hlow
  generalize srcNorm A P = N at hN1 hN2 hN3 hN4
  have hNP : N * P = N := by
    have h8 := congrArg Matrix.transpose hN2
    rwa [transpose_mul, hN1.eq, hP.1.eq] at h8
  have hNv : ∀ v, ∑ j, (N *ᵥ v) j ^ 2 ≤ 2 * ∑ j, (P *ᵥ v) j ^ 2 := by
    intro v
    have h8 := hN4 (P *ᵥ v)
    rw [mulVec_mulVec, hNP] at h8
    linarith
  refine ⟨(S * N, P), ⟨⟨fun x hx j => ?_, hP, ?_, ?_, fun v => ?_, h6⟩, fun v => ?_⟩⟩
  · change (S * N) x j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h8 : x ∉ T := fun h => by
      obtain ⟨i, hi⟩ := (hp x).1 h
      exact hx i hi
    rw [hS, of_apply, ite_eq_right h8, zero_mul]
  · change S * N * P = S * N
    rw [Matrix.mul_assoc, hNP]
  · have h8 : srcGram (Host.resp K β H ν) (S * N) = N * A * N := by
      rw [hA]
      unfold srcGram
      rw [transpose_mul, hN1.eq]
      simp only [Matrix.mul_assoc]
    exact h8.trans hN3
  · change ∑ x, ((S * N) *ᵥ v) x ^ 2 ≤ _
    rw [← mulVec_mulVec]
    have h8 := hN4 v
    have h9 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h10 : 0 ≤ C₁ ^ 2 * Yo := by positivity
    calc _ ≤ C₁ ^ 2 * Yo * ∑ j, (N *ᵥ v) j ^ 2 := hSb _
      _ ≤ C₁ ^ 2 * Yo * (2 * ∑ j, v j ^ 2) := mul_le_mul_of_nonneg_left (by linarith) h10
      _ ≤ (68 * C₁) ^ 2 * Yo * ∑ j, v j ^ 2 := by
          have := mul_nonneg h10 h9
          nlinarith
  · obtain ⟨u, hu⟩ : ∃ u, u = N *ᵥ v := ⟨_, rfl⟩
    have e1 : colVec (S * N) v = fun x => (((S *ᵥ u) x : ℝ) : ℂ) := by
      funext x
      rw [hu, mulVec_mulVec]
      rfl
    have h8 := transfer_fourth hH.1 hH'.1 hK hβ hβ4 hβZ hKZ hε hε1 hν hν' e hTU he hT hfar hnear
      hνU (s := S *ᵥ u) (fun x hx => by rw [hSv, ite_eq_right hx]) (s' := S' *ᵥ u)
      (fun x hx => by rw [hSv, ite_eq_left hx]) (hS'0 u)
    have h9 : Fq (Host.resp K β H' ν') (fun y => (((S' *ᵥ u) y : ℝ) : ℂ)) ≤
      C₁ * (∑ j, (P *ᵥ u) j ^ 2) ^ 2 := h7 u
    have e2 : P *ᵥ u = u := by rw [hu, mulVec_mulVec, hN2]
    rw [e2] at h9
    obtain ⟨a, ha⟩ : ∃ a, a = ∑ j, u j ^ 2 := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := ha ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h10 := hSb u
    rw [← ha] at h9 h10
    have h11 : 16000 * Z ^ 3 * ε ^ 2 * (∑ x, (S *ᵥ u) x ^ 2) ^ 2 ≤ a ^ 2 := by
      have hZ0 : 0 < Z := (inv_pos.2 hβ).trans_le hβZ
      calc _ ≤ 16000 * Z ^ 3 * ε ^ 2 * (C₁ ^ 2 * Yo * a) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) h10 2) (by positivity)
        _ = 16000 * Z ^ 3 * ε ^ 2 * (C₁ ^ 2 * Yo) ^ 2 * a ^ 2 := by ring
        _ ≤ 1 * a ^ 2 := mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)
        _ = a ^ 2 := one_mul _
    have h12 : a ≤ 2 * ∑ j, (P *ᵥ v) j ^ 2 := by
      rw [ha, hu]
      exact hNv v
    change Fq _ (colVec (S * N) v) ≤ 68 * C₁ * (∑ j, (P *ᵥ v) j ^ 2) ^ 2
    rw [e1]
    have h13 : a ^ 2 ≤ (2 * ∑ j, (P *ᵥ v) j ^ 2) ^ 2 := pow_le_pow_left₀ ha0 h12 2
    calc _ ≤ 16 * (C₁ * a ^ 2) + a ^ 2 := by linarith
      _ ≤ 17 * C₁ * a ^ 2 := by nlinarith [sq_nonneg a]
      _ ≤ 17 * C₁ * (2 * ∑ j, (P *ᵥ v) j ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h13 (by linarith)
      _ = _ := by ring

end Whiten

/-! ### From a primary square to the host -/

section Tile

private lemma transfer_cyc_triangle {l : ℕ} [NeZero l] (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  obtain ⟨d₁, h1, e1⟩ := transfer_cyc_exists a b
  obtain ⟨d₂, h2, e2⟩ := transfer_cyc_exists b c
  have h3 := transfer_cyc_le (l := l) (c.val + (d₂ + d₁)) c.val
  have e3 : (((c.val : ℤ) + (d₂ + d₁) : ℤ) : ZMod l) = a := by
    push_cast
    rw [ZMod.natCast_zmod_val, e1, e2, add_assoc]
  rw [e3, Int.cast_natCast, ZMod.natCast_zmod_val] at h3
  omega

private lemma transfer_dist_comm {l : ℕ} (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

private lemma transfer_dist_triangle {l : ℕ} [NeZero l] (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := transfer_cyc_triangle x.1 y.1 z.1
  have h2 := transfer_cyc_triangle x.2 y.2 z.2
  unfold torusDist
  omega

private lemma transfer_near_add {L k : ℕ} [NeZero L] {a : ℕ × ℕ} {r r' : ℕ} {x y : Site L}
    (hx : Host.NearTile L k a r x) (hxy : torusDist y x ≤ r') :
    Host.NearTile L k a (r + r') y := by
  obtain ⟨z, hz1, hz2, hz⟩ := hx
  exact ⟨z, hz1, hz2, (transfer_dist_triangle y x z).trans (by omega)⟩

private lemma transfer_near_mono {L k : ℕ} [NeZero L] {a : ℕ × ℕ} {r r' : ℕ} {x : Site L}
    (hx : Host.NearTile L k a r x) (h : r ≤ r') : Host.NearTile L k a r' x := by
  obtain ⟨z, hz1, hz2, hz⟩ := hx
  exact ⟨z, hz1, hz2, hz.trans h⟩

/-- The smallness of the error of the comparison, `2500 Z¹⁹ e^{−Z⁵}`. -/
private lemma transfer_small (C₁ : ℝ) : ∃ Z₀ : ℝ, 3 ≤ Z₀ ∧ ∀ Z : ℝ, Z₀ ≤ Z →
    2500 * Z ^ 19 * Real.exp (-Z ^ 5) ≤ 1 / 10 ∧
    Z * (2500 * Z ^ 19 * Real.exp (-Z ^ 5)) * (C₁ ^ 2 * Z) ≤ 1 / 2 ∧
    16000 * Z ^ 3 * (2500 * Z ^ 19 * Real.exp (-Z ^ 5)) ^ 2 * (C₁ ^ 2 * Z) ^ 2 ≤ 1 := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 22).const_mul (2500 * (1 + C₁ ^ 2))
  rw [mul_zero] at h1
  obtain ⟨Z₁, hZ₁⟩ := Filter.eventually_atTop.1
    (h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 200))
  refine ⟨max Z₁ 3, le_max_right _ _, fun Z hZ => ?_⟩
  have h2 := hZ₁ Z ((le_max_left _ _).trans hZ)
  have hZ3 : 3 ≤ Z := (le_max_right _ _).trans hZ
  have hZ1 : 1 ≤ Z := by linarith
  have h3 : Real.exp (-Z ^ 5) ≤ Real.exp (-Z) :=
    Real.exp_le_exp.2 (neg_le_neg (le_self_pow₀ hZ1 (by norm_num)))
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 2500 * Z ^ 19 * Real.exp (-Z ^ 5) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := hε ▸ by positivity
  have h4 : Z ^ 3 * ((1 + C₁ ^ 2) * ε) ≤ 1 / 200 :=
    calc Z ^ 3 * ((1 + C₁ ^ 2) * ε)
        = 2500 * (1 + C₁ ^ 2) * (Z ^ 22 * Real.exp (-Z ^ 5)) := by rw [hε]; ring
      _ ≤ 2500 * (1 + C₁ ^ 2) * (Z ^ 22 * Real.exp (-Z)) := by gcongr
      _ ≤ 1 / 200 := h2
  rw [← hε]
  have hC : 0 ≤ C₁ ^ 2 := sq_nonneg _
  have hZp : 1 ≤ Z ^ 3 := one_le_pow₀ hZ1
  have h5 : ε ≤ Z ^ 3 * ((1 + C₁ ^ 2) * ε) := by
    have : ε ≤ (1 + C₁ ^ 2) * ε := by nlinarith
    exact this.trans (le_mul_of_one_le_left (by positivity) hZp)
  have h6 : Z ^ 2 * (C₁ ^ 2 * ε) ≤ 1 / 200 := by
    refine le_trans ?_ h4
    exact mul_le_mul (pow_le_pow_right₀ hZ1 (by norm_num)) (by nlinarith) (by positivity)
      (by positivity)
  refine ⟨by linarith, ?_, ?_⟩
  · calc Z * ε * (C₁ ^ 2 * Z) = Z ^ 2 * (C₁ ^ 2 * ε) := by ring
      _ ≤ 1 / 2 := by linarith
  · have h7 : Z ^ 3 * (C₁ ^ 2 * ε) ≤ 1 / 200 := by
      refine le_trans ?_ h4
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h8 : Z ^ 3 * ε ^ 2 * (C₁ ^ 2 * Z) ^ 2 ≤ (Z ^ 3 * (C₁ ^ 2 * ε)) ^ 2 := by
      have : Z ^ 5 ≤ Z ^ 6 := pow_le_pow_right₀ hZ1 (by norm_num)
      calc Z ^ 3 * ε ^ 2 * (C₁ ^ 2 * Z) ^ 2 = Z ^ 5 * (C₁ ^ 2 * ε) ^ 2 := by ring
        _ ≤ Z ^ 6 * (C₁ ^ 2 * ε) ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = _ := by ring
    have h9 : (Z ^ 3 * (C₁ ^ 2 * ε)) ^ 2 ≤ (1 / 200) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h7 2
    calc 16000 * Z ^ 3 * ε ^ 2 * (C₁ ^ 2 * Z) ^ 2
        = 16000 * (Z ^ 3 * ε ^ 2 * (C₁ ^ 2 * Z) ^ 2) := by ring
      _ ≤ 16000 * (1 / 200) ^ 2 := by linarith
      _ ≤ 1 := by norm_num

/-- A source on the primary square of a tile gives one on the host, on the same sites, with a
constant times larger (§§27.6 and 28.6): the resolvents agree near the sites, and both decay. The
threshold does not see the side of the host. -/
lemma transfer_tile (B₀ C₁ : ℝ) (hB₀ : 4000 < B₀) (hC₁ : 1 ≤ C₁) :
    ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ (L k np : ℕ) [NeZero L] [NeZero np],
    k = Host.tileCount L (Host.tileTarget M B₀) → 4 ≤ k → np = 6 * Host.tileLen L k →
    ∀ (K β Yo : ℝ) (w : ℂ), 0 < K → 0 < β → β⁻¹ ≤ M ^ 100 → K / β ≤ M ^ 100 → 0 ≤ Yo →
    Yo ≤ M ^ 100 → w.im = 1 → ∀ (H : Matrix (Site L) (Site L) ℂ)
      (Hp : Matrix (Site np) (Site np) ℂ) (νp : Site np → ℂ) (ν : Site L → ℂ) (a : Tl k),
    RealSym H → Host.RangeLe H (M ^ 100) → Host.RowSumLe H (M ^ 100) →
    RealSym Hp → Host.RangeLe Hp (M ^ 100) → Host.RowSumLe Hp (M ^ 100) →
    (∀ x z, Host.inWindow L k (ix a) x → Host.inWindow L k (ix a) z →
      Hp (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) = H x z) →
    IsPositiveRoot H 0 β ν → (∀ x, ‖ν x - w‖ ≤ 1 / 2) → (∀ x, ‖νp x - w‖ ≤ 1 / 16) →
    (∀ x, Host.NearTile L k (ix a) (Host.tileLen L k / 3) x →
      ‖ν x - νp (Host.primEmb L k np (ix a) x)‖ ≤ Real.exp (-(M ^ 100) ^ 5)) →
    ∀ (kk : ℕ) (p : Fin kk → Site L), (kk : ℝ) ≤ M →
    (∀ i, Host.NearTile L k (ix a) (Host.tileLen L k / 4) (p i)) → ∀ (D : ℝ) (q' : Src np kk),
    WarmEnd (Host.resp K β Hp νp) (fun i => Host.primEmb L k np (ix a) (p i)) C₁ Yo D q' →
    ∃ q : Src L kk, WarmEnd (Host.resp K β H ν) p (68 * C₁) Yo D q := by
  obtain ⟨Z₀, hZ₀, hsmall⟩ := transfer_small C₁
  refine ⟨max Z₀ 100, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro M hM L k np _ _ hk hk4 hnp K β Yo w hK hβ hβZ hKZ hYo hYoZ hw H Hp νp ν a hH hR hS hHp hRp
    hSp hag hroot hν hνp hclose kk p hkk hp D q' hq'
  classical
  have hM100 : 100 ≤ M := (le_max_right _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = M ^ 100 := ⟨_, rfl⟩
  have hMZ : M ≤ Z := hZ ▸ le_self_pow₀ hM1 (by norm_num)
  have hZ1 : 1 ≤ Z := hM1.trans hMZ
  have hZ3 : 3 ≤ Z := by linarith
  have hN₀ : 1 ≤ Host.tileTarget M B₀ := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hM0 _)
  obtain ⟨hNlo, -, hkL, -⟩ := Host.tileLen_bounds hN₀ hk hk4
  have hN : Z ^ 40 ≤ (Host.tileLen L k : ℝ) := by
    have h4 : M ^ (4000 : ℝ) = Z ^ 40 := by
      rw [hZ, ← pow_mul]
      exact_mod_cast Real.rpow_natCast M 4000
    calc Z ^ 40 = M ^ (4000 : ℝ) := h4.symm
      _ ≤ M ^ B₀ := Real.rpow_le_rpow_of_exponent_le hM1 hB₀.le
      _ ≤ (Host.tileTarget M B₀ : ℝ) := Nat.le_ceil _
      _ ≤ (Host.tileLen L k : ℝ) := by exact_mod_cast hNlo
  rw [← hZ] at hβZ hKZ hYoZ hR hS hRp hSp hclose
  obtain ⟨s1, s2, s3⟩ := hsmall Z (((le_max_left _ _).trans hM).trans hMZ)
  obtain ⟨N, hNe⟩ : ∃ N, N = Host.tileLen L k := ⟨_, rfl⟩
  rw [← hNe] at hN hp hclose
  obtain ⟨ρ, hρe⟩ : ∃ ρ, ρ = N / 24 := ⟨_, rfl⟩
  have hρ : 2 * Z ^ 13 ≤ (ρ : ℝ) := by
    have h1 : N ≤ 24 * ρ + 23 := by omega
    have h2 : (N : ℝ) ≤ 24 * (ρ : ℝ) + 23 := by exact_mod_cast h1
    have h3 : 100 * Z ^ 13 ≤ Z ^ 40 := by
      calc 100 * Z ^ 13 ≤ Z ^ 27 * Z ^ 13 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (hM100.trans hMZ).trans (le_self_pow₀ hZ1 (by norm_num))
        _ = Z ^ 40 := by ring
    have h4 : 1 ≤ Z ^ 13 := one_le_pow₀ hZ1
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 2500 * Z ^ 19 * Real.exp (-Z ^ 5) := ⟨_, rfl⟩
  rw [← hε] at s1 s2 s3
  have hE0 := Real.exp_pos (-Z ^ 5)
  have hε0 : 0 ≤ ε := hε ▸ by positivity
  have hZ19 : 1 ≤ Z ^ 19 := one_le_pow₀ hZ1
  have hεe : Real.exp (-Z ^ 5) ≤ ε := by
    rw [hε]
    refine le_mul_of_one_le_left hE0.le ?_
    linarith
  -- fields
  have hy : ∀ (c : ℝ) (u : ℂ), c ≤ 1 / 2 → ‖u - w‖ ≤ c → 1 / 2 ≤ u.im ∧ u.im ≤ 3 / 2 := by
    intro c u hc h
    have h' := (Complex.abs_im_le_norm (u - w)).trans (h.trans hc)
    rw [Complex.sub_im, hw] at h'
    exact ⟨by linarith [(abs_le.1 h').1], by linarith [(abs_le.1 h').2]⟩
  have hyν : ∀ x, 1 / 2 ≤ (ν x).im ∧ (ν x).im ≤ 3 / 2 := fun x => hy _ _ le_rfl (hν x)
  have hyνp : ∀ x, 1 / 2 ≤ (νp x).im ∧ (νp x).im ≤ 3 / 2 := fun x =>
    hy _ _ (by norm_num) (hνp x)
  have hβ4 : β ≤ 4 := Host.root_beta_le hH.1 hβ hroot fun x => (hyν x).1
  -- the chart
  obtain ⟨e, he⟩ : ∃ e, e = Host.primEmb L k np (ix a) := ⟨_, rfl⟩
  rw [← he] at hag hclose hq'
  have hC : Host.ChartPair {x | Host.inWindow L k (ix a) x} id e H Hp :=
    ⟨Set.injOn_id _, he ▸ Host.primEmb_injOn hk4 hkL hnp _,
      fun _ _ _ => ⟨fun _ _ => rfl, fun z hz => ⟨z, hz, rfl⟩⟩,
      fun y ρ hy => he ▸ Host.primEmb_ball hk4 hkL hnp _ y ρ hy,
      fun y hy y' hy' => (hag y y' hy hy').symm⟩
  have hself : ∀ x : Site L, torusDist x x = 0 := fun x => by simp [torusDist, cyclicDist]
  have hwin : ∀ x, Host.NearTile L k (ix a) (N / 4 + ρ) x → Host.inWindow L k (ix a) x :=
    fun x hx => Host.window_depth hk4 (ρ := 0) hx (by omega) x (by rw [hself])
  obtain ⟨T, hT⟩ : ∃ T : Finset (Site L), T = Finset.univ.image p := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset (Site L),
    U = Finset.univ.filter (Host.NearTile L k (ix a) (N / 4 + ρ)) := ⟨_, rfl⟩
  have hTn : ∀ z ∈ T, Host.NearTile L k (ix a) (N / 4) z := by
    intro z hz
    rw [hT] at hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact hp i
  have hUn : ∀ x, x ∈ U ↔ Host.NearTile L k (ix a) (N / 4 + ρ) x := fun x => by
    rw [hU]
    simp
  have hTU : T ⊆ U := fun z hz => (hUn z).2 (transfer_near_mono (hTn z hz) (by omega))
  have hTc : (T.card : ℝ) ≤ Z := by
    have h1 : T.card ≤ kk := by
      rw [hT]
      exact Finset.card_image_le.trans (by simp)
    exact (le_trans (by exact_mod_cast h1) hkk).trans hMZ
  have hexp : ∀ d : ℝ, 2 * Z ^ 13 ≤ d → Real.exp (-(Z ^ 8)⁻¹ * d / 2) ≤ Real.exp (-Z ^ 5) := by
    intro d hd
    refine Real.exp_le_exp.2 ?_
    have h1 : (Z ^ 8)⁻¹ * (2 * Z ^ 13) = 2 * Z ^ 5 := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_left hd (inv_nonneg.2 (by positivity : 0 ≤ Z ^ 8))
    rw [h1] at h2
    linarith
  have hfar : ∀ x, x ∉ U → ∀ z ∈ T, ‖Host.green H β ν x z‖ ≤ ε := by
    intro x hx z hz
    have h1 := (Host.green_decay hH hZ3 hR hS hβ hβZ fun x => (hyν x).1).2 x z
    have h2 : ρ < torusDist x z := by
      by_contra h
      exact hx ((hUn x).2 (transfer_near_add (hTn z hz) (not_lt.1 h)))
    have h3 : 2 * Z ^ 13 ≤ (torusDist x z : ℝ) := hρ.trans (by exact_mod_cast h2.le)
    have h4 := hexp _ h3
    have h5 : Real.exp (-(Z ^ 8)⁻¹ * (torusDist x z : ℝ)) ≤
        Real.exp (-(Z ^ 8)⁻¹ * (torusDist x z : ℝ) / 2) := by
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ (Z ^ 8)⁻¹ * (torusDist x z : ℝ) := by positivity
      linarith
    have h6 : 4 / β ≤ 4 * Z := by
      rw [div_eq_mul_inv]
      linarith
    calc _ ≤ 4 / β * Real.exp (-(Z ^ 8)⁻¹ * (torusDist x z : ℝ)) := h1
      _ ≤ 4 * Z * Real.exp (-Z ^ 5) :=
          mul_le_mul h6 (h5.trans h4) (Real.exp_pos _).le (by positivity)
      _ ≤ ε := by
          rw [hε]
          refine mul_le_mul_of_nonneg_right ?_ hE0.le
          have h7 : Z ≤ Z ^ 19 := le_self_pow₀ hZ1 (by norm_num)
          linarith
  have hnear : ∀ x ∈ U, ∀ z ∈ T, ‖Host.green H β ν x z - Host.green Hp β νp (e x) (e z)‖ ≤ ε := by
    intro x hx z hz
    have hxn := (hUn x).1 hx
    have h1 := Host.green_compare (u₁ := ν) (u₂ := νp) hH hHp hZ3 hR hS hRp hSp hβ hβZ
      (fun x => (hyν x).1) (fun x => (hyνp x).1) hC (x := x) (r := ρ)
      (fun y hy => Host.window_depth hk4 hxn (by omega) y hy)
      (η := Real.exp (-Z ^ 5)) (fun y hy => hclose y (transfer_near_mono (transfer_near_add hxn
        ((transfer_dist_comm _ _).trans_le hy)) (by omega))) (fun y _ => by
          refine (norm_sub_le_norm_sub_add_norm_sub _ w _).trans ?_
          rw [norm_sub_rev w]
          exact (add_le_add (hν y) (hνp _)).trans (by norm_num))
      (hwin z (transfer_near_mono (hTn z hz) (by omega)))
    refine h1.trans ?_
    have h2 := hexp ρ hρ
    have h3 : Z ^ 17 ≤ Z ^ 19 := pow_le_pow_right₀ hZ1 (by norm_num)
    calc _ ≤ 2200 * Z ^ 19 * Real.exp (-Z ^ 5) + 257 * Z ^ 19 * Real.exp (-Z ^ 5) := by gcongr
      _ = 2457 * (Z ^ 19 * Real.exp (-Z ^ 5)) := by ring
      _ ≤ 2500 * (Z ^ 19 * Real.exp (-Z ^ 5)) := by
          have : 0 ≤ Z ^ 19 * Real.exp (-Z ^ 5) := by positivity
          linarith
      _ = ε := by rw [hε]; ring
  have hgram : ∀ s : Site L → ℝ, |∑ x ∈ T, ∑ z ∈ T, s x * ((Host.green H β ν x z).im -
      (Host.green Hp β νp (e x) (e z)).im) * s z| ≤ Z * ε * ∑ x ∈ T, s x ^ 2 := by
    intro s
    have h1 : ∀ x ∈ T, |∑ z ∈ T, s x * ((Host.green H β ν x z).im -
        (Host.green Hp β νp (e x) (e z)).im) * s z| ≤ ∑ z ∈ T, ε * (|s x| * |s z|) := by
      intro x hx
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
      rw [abs_mul, abs_mul, ← Complex.sub_im]
      have h2 := (Complex.abs_im_le_norm _).trans (hnear x (hTU hx) z hz)
      calc _ ≤ |s x| * ε * |s z| := by gcongr
        _ = _ := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    have h2 : ∑ x ∈ T, ∑ z ∈ T, ε * (|s x| * |s z|) = ε * (∑ x ∈ T, |s x|) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    have h3 : (∑ x ∈ T, |s x|) ^ 2 ≤ T.card * ∑ x ∈ T, |s x| ^ 2 := sq_sum_le_card_mul_sum_sq
    simp only [sq_abs] at h3
    have h4 : 0 ≤ ∑ x ∈ T, s x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [h2]
    calc ε * (∑ x ∈ T, |s x|) ^ 2 ≤ ε * (Z * ∑ x ∈ T, s x ^ 2) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right hTc h4)) hε0
      _ = _ := by ring
  have hCY : C₁ ^ 2 * Yo ≤ C₁ ^ 2 * Z := mul_le_mul_of_nonneg_left hYoZ (sq_nonneg _)
  refine transfer_whiten hH hHp hK hβ hβ4 hβZ hKZ hε0 s1 hyν hyνp e hTU
    ((he ▸ Host.primEmb_injOn hk4 hkL hnp (ix a) : Set.InjOn e _).mono fun x hx =>
      hwin x ((hUn x).1 hx)) hTc hfar hnear
    (fun x hx => (hclose x (transfer_near_mono ((hUn x).1 hx) (by omega))).trans hεe) p
    (fun x => by rw [hT]; simp) hC₁ hYo (by positivity) hgram ?_ ?_ hq'
  · exact (mul_le_mul_of_nonneg_left hCY (by positivity)).trans s2
  · refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hCY 2) ?_) s3
    positivity

end Tile

end Anderson2D.Assign
