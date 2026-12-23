module

public import Anderson2D.MainDefs
public import Anderson2D.Plane.Fsigma
public import Mathlib.Data.Prod.Lex

/-!
# Measurability of the anchored plane counts

The energies counted by `anchoredCount` are the section of the projection, along the compact unit
polydisc, of an F_σ set of normalized eigenvectors; for tests given by an F_σ set after
normalization at the origin, the count is therefore a measurable function of the potential.
-/

@[expose] public section

open MeasureTheory Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-! ### P3: normalization at the origin -/

/-- The closed unit polydisc `{φ | ∀ y, |φ(y)| ≤ 1}` in `ℂ^{ℤ²}` with the product topology. -/
def unitPolydisc : Set (Plane → ℂ) := {φ | ∀ y, ‖φ y‖ ≤ 1}

/-- The unit polydisc is compact (Tychonoff). -/
theorem isCompact_unitPolydisc : IsCompact unitPolydisc := by
  have h := isCompact_univ_pi fun _ : Plane => isCompact_closedBall (0 : ℂ) 1
  convert h using 1
  ext φ
  simp [unitPolydisc, Set.mem_pi]

/-- Triples `((ω, e), φ)` with `e ∈ W` and `φ` an eigenvector at `e` normalized by
`φ(0) = 1`, bounded by `1`, strictly below `1 - δ` before the origin in the lexicographic
order, with bounded finite square sums, and `(e, φ) ∈ T`: conditions (C1)–(C6). -/
def anchoredGraph (M : ℝ) (W : Set ℝ) (T : Set (ℝ × (Plane → ℂ))) :
    Set (((Plane → ℝ) × ℝ) × (Plane → ℂ)) :=
  {p | p.1.2 ∈ W ∧ p.2 0 = 1 ∧ (∀ y, ‖p.2 y‖ ≤ 1) ∧
    (∃ δ : ℚ, 0 < δ ∧ ∀ y : Plane, toLex y < toLex (0 : Plane) → ‖p.2 y‖ ≤ 1 - (δ : ℝ)) ∧
    (∃ N : ℕ, ∀ F : Finset Plane, ∑ y ∈ F, ‖p.2 y‖ ^ 2 ≤ N) ∧
    (∀ x, planeApply M p.1.1 p.2 x = (p.1.2 : ℂ) * p.2 x) ∧ (p.1.2, p.2) ∈ T}

/-- The graph lies over the unit polydisc. -/
theorem anchoredGraph_subset (M : ℝ) (W : Set ℝ) (T : Set (ℝ × (Plane → ℂ))) :
    ∀ p ∈ anchoredGraph M W T, p.2 ∈ unitPolydisc :=
  fun _ hp => hp.2.2.1

/-- The preimage of an F_σ set under a continuous map is F_σ. -/
private theorem isFsigma_preimage_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {s : Set Y} (hs : IsFsigma s) :
    IsFsigma (f ⁻¹' s) := by
  obtain ⟨F, hF, rfl⟩ := hs
  exact ⟨fun n => f ⁻¹' F n, fun n => (hF n).preimage hf, Set.preimage_iUnion⟩

/-- A union of closed sets indexed by `ℚ` is F_σ. -/
private theorem isFsigma_iUnion_rat {X : Type*} [TopologicalSpace X] {s : ℚ → Set X}
    (hs : ∀ q, IsClosed (s q)) : IsFsigma (⋃ q, s q) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  rw [← hf.iUnion_comp s]
  exact ⟨fun n => s (f n), fun _ => hs _, rfl⟩

/-- The plane operator commutes with division by a constant. -/
private theorem planeApply_div_const (M : ℝ) (ω : Plane → ℝ) (ψ : Plane → ℂ) (a : ℂ)
    (x : Plane) : planeApply M ω (fun y => ψ y / a) x = planeApply M ω ψ x / a := by
  simp only [planeApply]
  ring

/-- The graph is F_σ when `W` is closed and `T` is F_σ, for every `M`. -/
theorem isFsigma_anchoredGraph (M : ℝ) {W : Set ℝ} (hW : IsClosed W)
    {T : Set (ℝ × (Plane → ℂ))} (hT : IsFsigma T) : IsFsigma (anchoredGraph M W T) := by
  have hφ : ∀ y : Plane, Continuous fun p : ((Plane → ℝ) × ℝ) × (Plane → ℂ) => p.2 y :=
    fun y => (continuous_apply y).comp continuous_snd
  have h1 : IsClosed {p : ((Plane → ℝ) × ℝ) × (Plane → ℂ) | p.1.2 ∈ W} :=
    hW.preimage (continuous_snd.comp continuous_fst)
  have h2 : IsClosed {p : ((Plane → ℝ) × ℝ) × (Plane → ℂ) | p.2 0 = 1} :=
    isClosed_eq (hφ 0) continuous_const
  have h3 : IsClosed {p : ((Plane → ℝ) × ℝ) × (Plane → ℂ) | ∀ y, ‖p.2 y‖ ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_le (hφ y).norm continuous_const
  have h4 : IsFsigma {p : ((Plane → ℝ) × ℝ) × (Plane → ℂ) | ∃ δ : ℚ, 0 < δ ∧
      ∀ y : Plane, toLex y < toLex (0 : Plane) → ‖p.2 y‖ ≤ 1 - (δ : ℝ)} := by
    simp only [Set.ofPred_exists]
    refine isFsigma_iUnion_rat fun δ => ?_
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact isClosed_const.inter (isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (hφ y).norm continuous_const)
  have h5 : IsFsigma {p : ((Plane → ℝ) × ℝ) × (Plane → ℂ) |
      ∃ N : ℕ, ∀ F : Finset Plane, ∑ y ∈ F, ‖p.2 y‖ ^ 2 ≤ N} := by
    simp only [Set.ofPred_exists]
    refine IsFsigma.iUnion fun N => isFsigma_of_isClosed ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun F => isClosed_le
      (continuous_finsetSum _ fun y _ => (hφ y).norm.pow 2) continuous_const
  have h6 : IsClosed {p : ((Plane → ℝ) × ℝ) × (Plane → ℂ) |
      ∀ x, planeApply M p.1.1 p.2 x = (p.1.2 : ℂ) * p.2 x} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_eq ?_ ?_
    · simp only [planeApply]
      fun_prop
    · fun_prop
  have h7 : IsFsigma {p : ((Plane → ℝ) × ℝ) × (Plane → ℂ) | (p.1.2, p.2) ∈ T} :=
    isFsigma_preimage_continuous ((continuous_snd.comp continuous_fst).prodMk continuous_snd) hT
  exact (isFsigma_of_isClosed h1).inter ((isFsigma_of_isClosed h2).inter
    ((isFsigma_of_isClosed h3).inter (h4.inter (h5.inter ((isFsigma_of_isClosed h6).inter h7)))))

/-- P3: when `test` agrees with `T` on unit anchored vectors after normalization at the
origin, the set counted by `anchoredCount M W test ω` is the `ω`-section of the projection
of the graph. -/
theorem anchoredCount_set_eq (M : ℝ) (W : Set ℝ) {test : ℝ → (Plane → ℂ) → Prop}
    {T : Set (ℝ × (Plane → ℂ))}
    (hT : ∀ e ψ, IsUnitVec ψ → AnchoredAtOrigin ψ → (test e ψ ↔ (e, fun y => ψ y / ψ 0) ∈ T))
    (ω : Plane → ℝ) :
    {e | e ∈ W ∧ ∃ ψ, IsPlaneEigen M ω e ψ ∧ IsUnitVec ψ ∧ AnchoredAtOrigin ψ ∧ test e ψ} =
      {e | (ω, e) ∈ Prod.fst '' anchoredGraph M W T} := by
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨heW, ψ, ⟨-, hψne, heig⟩, hu, ha, htest⟩
    have h0 : ψ 0 ≠ 0 := by
      intro h0
      apply hψne
      funext y
      have := ha.1 y
      rw [h0, norm_zero] at this
      exact norm_le_zero_iff.1 this
    have hrpos : 0 < ‖ψ 0‖ := norm_pos_iff.2 h0
    have hsum : Summable fun y => ‖ψ y‖ ^ 2 := by
      by_contra hns
      have := hu.2
      rw [tsum_eq_zero_of_not_summable hns] at this
      exact zero_ne_one this
    have hfin : {y | ‖ψ 0‖ / 2 ≤ ‖ψ y‖}.Finite := by
      have hev : ∀ᶠ y in Filter.cofinite, ‖ψ y‖ ^ 2 < (‖ψ 0‖ / 2) ^ 2 :=
        hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds (by positivity))
      refine (Filter.eventually_cofinite.1 hev).subset fun y hy => ?_
      simp only [Set.mem_ofPred_eq, not_lt] at hy ⊢
      exact pow_le_pow_left₀ (by positivity) hy 2
    set s := hfin.toFinset.filter fun y => toLex y < toLex (0 : Plane) with hs
    have hc : s.sup (fun y => ‖ψ y‖₊) < ‖ψ 0‖₊ := by
      rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 (by simpa using h0))]
      intro y hy
      have hlt : toLex y < toLex (0 : Plane) := (Finset.mem_filter.1 hy).2
      have hne : ‖ψ y‖ ≠ ‖ψ 0‖ := fun h => absurd (ha.2 y h) (not_le.2 hlt)
      have : ‖ψ y‖ < ‖ψ 0‖ := lt_of_le_of_ne (ha.1 y) hne
      exact_mod_cast this
    have hm : max (‖ψ 0‖ / 2) ((s.sup fun y => ‖ψ y‖₊ : NNReal) : ℝ) < ‖ψ 0‖ :=
      max_lt (by linarith) (by exact_mod_cast hc)
    have hbound : ∀ y, toLex y < toLex (0 : Plane) →
        ‖ψ y‖ ≤ max (‖ψ 0‖ / 2) ((s.sup fun y => ‖ψ y‖₊ : NNReal) : ℝ) := by
      intro y hy
      by_cases hy2 : ‖ψ 0‖ / 2 ≤ ‖ψ y‖
      · have hys : y ∈ s := Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hy2, hy⟩
        have : ‖ψ y‖₊ ≤ s.sup fun y => ‖ψ y‖₊ := Finset.le_sup (f := fun y => ‖ψ y‖₊) hys
        exact le_trans (by exact_mod_cast this) (le_max_right _ _)
      · exact le_trans (not_le.1 hy2).le (le_max_left _ _)
    obtain ⟨δ, hδ0, hδ1⟩ := exists_rat_btwn (sub_pos.2 ((div_lt_one hrpos).2 hm))
    refine ⟨((ω, e), fun y => ψ y / ψ 0), ⟨heW, div_self h0, fun y => ?_,
      ⟨δ, by exact_mod_cast hδ0, fun y hy => ?_⟩, ⟨⌈1 / ‖ψ 0‖ ^ 2⌉₊, fun F => ?_⟩, fun x => ?_,
      (hT e ψ hu ha).1 htest⟩, rfl⟩
    · rw [norm_div]
      exact div_le_one_of_le₀ (ha.1 y) (norm_nonneg _)
    · rw [norm_div]
      have := div_le_div_of_nonneg_right (hbound y hy) hrpos.le
      linarith
    · have hF : ∑ y ∈ F, ‖ψ y / ψ 0‖ ^ 2 = (∑ y ∈ F, ‖ψ y‖ ^ 2) / ‖ψ 0‖ ^ 2 := by
        rw [Finset.sum_div]
        simp only [norm_div, div_pow]
      rw [hF]
      calc (∑ y ∈ F, ‖ψ y‖ ^ 2) / ‖ψ 0‖ ^ 2 ≤ 1 / ‖ψ 0‖ ^ 2 := by
            gcongr
            rw [← hu.2]
            exact hsum.sum_le_tsum F fun i _ => sq_nonneg _
        _ ≤ _ := Nat.le_ceil _
    · rw [planeApply_div_const, heig x, mul_div_assoc]
  · rintro ⟨⟨⟨ω', e'⟩, φ⟩, ⟨heW, hφ0, hφ1, ⟨δ, hδ, hδy⟩, ⟨N, hN⟩, heig, hφT⟩, hp⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hp
    subst ω' e'
    dsimp only at heW hφ0 hφ1 hδy hN heig hφT
    have hsum : Summable fun y => ‖φ y‖ ^ 2 :=
      summable_of_sum_le (fun y => sq_nonneg _) hN
    have hS1 : 1 ≤ ∑' y, ‖φ y‖ ^ 2 := by
      have := hsum.le_tsum 0 fun j _ => sq_nonneg _
      rwa [hφ0, norm_one, one_pow] at this
    have hs0 : 0 < Real.sqrt (∑' y, ‖φ y‖ ^ 2) := Real.sqrt_pos.2 (by linarith)
    have hss : Real.sqrt (∑' y, ‖φ y‖ ^ 2) ^ 2 = ∑' y, ‖φ y‖ ^ 2 := Real.sq_sqrt (by linarith)
    have hsC : ((Real.sqrt (∑' y, ‖φ y‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hs0.ne'
    set S := ∑' y, ‖φ y‖ ^ 2 with hS
    set r := Real.sqrt S with hr
    set ψ : Plane → ℂ := fun y => φ y / (r : ℂ) with hψ
    have hnorm : ∀ y, ‖ψ y‖ = ‖φ y‖ / r := fun y => by
      simp only [hψ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    have hsq : (fun y => ‖ψ y‖ ^ 2) = fun y => ‖φ y‖ ^ 2 / S :=
      funext fun y => by rw [hnorm, div_pow, hss]
    have hmem : Memℓp ψ 2 := by
      refine memℓp_gen ?_
      rw [show ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) by norm_num]
      simp_rw [Real.rpow_natCast]
      rw [hsq]
      exact hsum.div_const S
    have hu : IsUnitVec ψ := ⟨hmem, by rw [hsq, tsum_div_const, div_self (by linarith)]⟩
    have ha : AnchoredAtOrigin ψ := by
      refine ⟨fun y => ?_, fun y hy => ?_⟩
      · rw [hnorm, hnorm, hφ0, norm_one]
        exact div_le_div_of_nonneg_right (hφ1 y) hs0.le
      · rw [hnorm, hnorm, hφ0, norm_one] at hy
        have h1 : ‖φ y‖ = 1 := by field_simp at hy; linarith
        by_contra hlt
        have := hδy y (not_le.1 hlt)
        have : (0 : ℝ) < δ := by exact_mod_cast hδ
        linarith
    have hev : IsPlaneEigen M ω e ψ := by
      refine ⟨hmem, fun h => ?_, fun x => ?_⟩
      · have := congrFun h 0
        simp [hψ, hφ0, hsC] at this
      · simp only [hψ]
        rw [planeApply_div_const, heig x, mul_div_assoc]
    refine ⟨heW, ψ, hev, hu, ha, (hT e ψ hu ha).2 ?_⟩
    have : (fun y => ψ y / ψ 0) = φ := funext fun y => by
      simp only [hψ, hφ0]
      field_simp
    rw [this]
    exact hφT

/-! ### P4: admissible tests -/

/-- A test is admissible when, on unit vectors anchored at the origin, it is membership of
`(e, ψ / ψ(0))` in an F_σ set. -/
def AdmissibleTest (test : ℝ → (Plane → ℂ) → Prop) : Prop :=
  ∃ T : Set (ℝ × (Plane → ℂ)), IsFsigma T ∧
    ∀ e ψ, IsUnitVec ψ → AnchoredAtOrigin ψ → (test e ψ ↔ (e, fun y => ψ y / ψ 0) ∈ T)

/-- The trivial test is admissible. -/
theorem admissibleTest_true : AdmissibleTest fun _ _ => True :=
  ⟨Set.univ, isFsigma_of_isClosed isClosed_univ, fun _ _ _ _ => by simp⟩

/-- Admissible tests are closed under disjunction. -/
theorem AdmissibleTest.or {t t' : ℝ → (Plane → ℂ) → Prop} (ht : AdmissibleTest t)
    (ht' : AdmissibleTest t') : AdmissibleTest fun e ψ => t e ψ ∨ t' e ψ := by
  obtain ⟨T, hT, h⟩ := ht
  obtain ⟨T', hT', h'⟩ := ht'
  exact ⟨T ∪ T', hT.union hT', fun e ψ hu ha => or_congr (h e ψ hu ha) (h' e ψ hu ha)⟩

/-! ### P5: the main measurability statement (assembly) -/

/-- P5: for every `M`, every closed `W` and every admissible test, the anchored count is
measurable. -/
theorem measurable_anchoredCount (M : ℝ) {W : Set ℝ} (hW : IsClosed W)
    {test : ℝ → (Plane → ℂ) → Prop} (ht : AdmissibleTest test) :
    Measurable (anchoredCount M W test) := by
  obtain ⟨T, hT, h⟩ := ht
  have hP : IsFsigma (Prod.fst '' anchoredGraph M W T) :=
    isFsigma_image_fst (isFsigma_anchoredGraph M hW hT) isCompact_unitPolydisc
      (anchoredGraph_subset M W T)
  have heq : anchoredCount M W test = fun ω =>
      ((({t | (ω, t) ∈ Prod.fst '' anchoredGraph M W T} : Set ℝ).encard : ℕ∞) : ℝ≥0∞) := by
    funext ω
    unfold anchoredCount
    rw [anchoredCount_set_eq M W h ω]
  rw [heq]
  exact measurable_encard_section hP

end Anderson2D
