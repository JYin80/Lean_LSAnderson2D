module

public import Anderson2D.Stage.Process

/-!
# Measurability of the corrected process and the root at a join

For an adapted correction family the incoming state at a join and the corrected process at every
node are measurable for the past; on a successful incoming root the incoming state is the positive
solution, the hypothesis of Proposition 9 at the join.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- Matrices over a σ-compact space form a σ-compact space. -/
private theorem pj_matSigma {m n α : Type*} [Finite m] [Finite n] [TopologicalSpace α]
    [SigmaCompactSpace α] : SigmaCompactSpace (Matrix m n α) :=
  inferInstanceAs (SigmaCompactSpace (m → n → α))

/-- Matrices over a pseudo-metrizable space form a pseudo-metrizable space. -/
private theorem pj_matMetr {m n α : Type*} [Finite m] [Finite n] [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] :
    TopologicalSpace.PseudoMetrizableSpace (Matrix m n α) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (m → n → α))

/-- Matrices over a second-countable space form a second-countable space. -/
private theorem pj_matSecond {m n α : Type*} [Countable m] [Countable n] [TopologicalSpace α]
    [SecondCountableTopology α] : SecondCountableTopology (Matrix m n α) :=
  inferInstanceAs (SecondCountableTopology (m → n → α))

attribute [local instance] pj_matSigma pj_matMetr pj_matSecond

/-- A map that is continuous on each set of a countable cover by compact sets. -/
def processJoin_pwc {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∃ S : Set (Set X), S.Countable ∧ (∀ K ∈ S, IsCompact K ∧ ContinuousOn f K) ∧
    ∀ x, ∃ K ∈ S, x ∈ K

section PwC

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A continuous map on a σ-compact space is piecewise continuous. -/
private theorem pwc_of_continuous [SigmaCompactSpace X] {f : X → Y} (hf : Continuous f) :
    processJoin_pwc f :=
  ⟨Set.range (compactCovering X), Set.countable_range _,
    by rintro _ ⟨n, rfl⟩; exact ⟨isCompact_compactCovering X n, hf.continuousOn⟩,
    fun x => ⟨_, ⟨_, rfl⟩, (exists_mem_compactCovering x).choose_spec⟩⟩

/-- A continuous map after a piecewise continuous map. -/
private theorem processJoin_pwc.comp_cont {f : X → Y} {g : Y → Z} (hf : processJoin_pwc f)
    (hg : Continuous g) :
    processJoin_pwc fun x => g (f x) := by
  obtain ⟨S, hS, hK, hc⟩ := hf
  exact ⟨S, hS, fun K hK' => ⟨(hK K hK').1, hg.comp_continuousOn (hK K hK').2⟩, hc⟩

/-- A piecewise continuous map after a piecewise continuous map. -/
private theorem processJoin_pwc.comp [T2Space X] [T2Space Y] {f : X → Y} {g : Y → Z}
    (hf : processJoin_pwc f) (hg : processJoin_pwc g) : processJoin_pwc fun x => g (f x) := by
  obtain ⟨S, hS, hK, hc⟩ := hf
  obtain ⟨T, hT, hL, hd⟩ := hg
  refine ⟨Set.image2 (fun K L => K ∩ f ⁻¹' L) S T, hS.image2 hT _, ?_, fun x => ?_⟩
  · rintro _ ⟨K, hK', L, hL', rfl⟩
    have hcl : IsClosed (K ∩ f ⁻¹' L) :=
      (hK K hK').2.preimage_isClosed_of_isClosed (hK K hK').1.isClosed (hL L hL').1.isClosed
    exact ⟨(hK K hK').1.of_isClosed_subset hcl Set.inter_subset_left,
      (hL L hL').2.comp ((hK K hK').2.mono Set.inter_subset_left) fun x hx => hx.2⟩
  · obtain ⟨K, hK', hx⟩ := hc x
    obtain ⟨L, hL', hy⟩ := hd (f x)
    exact ⟨_, ⟨K, hK', L, hL', rfl⟩, hx, hy⟩

/-- The pair of two piecewise continuous maps. -/
private theorem processJoin_pwc.prodMk [T2Space X] {f : X → Y} {g : X → Z} (hf : processJoin_pwc f)
    (hg : processJoin_pwc g) :
    processJoin_pwc fun x => (f x, g x) := by
  obtain ⟨S, hS, hK, hc⟩ := hf
  obtain ⟨T, hT, hL, hd⟩ := hg
  refine ⟨Set.image2 (· ∩ ·) S T, hS.image2 hT _, ?_, fun x => ?_⟩
  · rintro _ ⟨K, hK', L, hL', rfl⟩
    exact ⟨(hK K hK').1.inter (hL L hL').1,
      ((hK K hK').2.mono Set.inter_subset_left).prodMk ((hL L hL').2.mono Set.inter_subset_right)⟩
  · obtain ⟨K, hK', hx⟩ := hc x
    obtain ⟨L, hL', hy⟩ := hd x
    exact ⟨_, ⟨K, hK', L, hL', rfl⟩, hx, hy⟩

/-- A finite family of piecewise continuous coordinates. -/
private theorem processJoin_pwc.pi [T2Space X] {ι : Type*} [Finite ι] [Nonempty ι] {f : X → ι → Y}
    (hf : ∀ i, processJoin_pwc fun x => f x i) : processJoin_pwc f := by
  choose S hS hK hc using hf
  have : ∀ i, Countable (S i) := fun i => (hS i).to_subtype
  refine ⟨Set.range fun σ : (∀ i, S i) => ⋂ i, (σ i : Set X), Set.countable_range _, ?_,
    fun x => ?_⟩
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨(hK i₀ _ (σ i₀).property).1.of_isClosed_subset
      (isClosed_iInter fun i => (hK i _ (σ i).property).1.isClosed) (Set.iInter_subset _ i₀), ?_⟩
    exact continuousOn_pi.2 fun i => (hK i _ (σ i).property).2.mono (Set.iInter_subset _ i)
  · choose K hK' hx using fun i => hc i x
    exact ⟨_, ⟨fun i => ⟨K i, hK' i⟩, rfl⟩, Set.mem_iInter.2 hx⟩

/-- An open set of a pseudo-metrizable space is a countable union of closed sets. -/
private theorem pj_open_closed [TopologicalSpace.PseudoMetrizableSpace X] {U : Set X}
    (hU : IsOpen U) : ∃ T : Set (Set X), T.Countable ∧ (∀ t ∈ T, IsClosed t) ∧ U = ⋃₀ T := by
  obtain ⟨T, hTo, hT, hUc⟩ := hU.isClosed_compl.isGδ
  refine ⟨compl '' T, hT.image _, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (hTo t ht).isClosed_compl
  · rw [← compl_compl U, hUc, Set.compl_sInter]

/-- A map that is continuous on a closed set and on an open set that cover the space. -/
private theorem pwc_of_cover [SigmaCompactSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    {f : X → Y} {A B : Set X} (hA : IsClosed A) (hB : IsOpen B) (hAB : ∀ x, x ∈ A ∨ x ∈ B)
    (fA : ContinuousOn f A) (fB : ContinuousOn f B) : processJoin_pwc f := by
  obtain ⟨T, hT, hTc, rfl⟩ := pj_open_closed hB
  refine ⟨Set.range (fun n => compactCovering X n ∩ A) ∪
    Set.image2 (fun n t => compactCovering X n ∩ t) Set.univ T,
    (Set.countable_range _).union (Set.countable_univ.image2 hT _), ?_, fun x => ?_⟩
  · rintro _ (⟨n, rfl⟩ | ⟨n, -, t, ht, rfl⟩)
    · exact ⟨(isCompact_compactCovering X n).inter_right hA, fA.mono Set.inter_subset_right⟩
    · exact ⟨(isCompact_compactCovering X n).inter_right (hTc t ht),
        fB.mono (Set.inter_subset_right.trans (Set.subset_sUnion_of_mem ht))⟩
  · obtain ⟨n, hn⟩ := exists_mem_compactCovering x
    rcases hAB x with h | ⟨t, ht, hxt⟩
    · exact ⟨_, Or.inl ⟨n, rfl⟩, hn, h⟩
    · exact ⟨_, Or.inr ⟨n, trivial, t, ht, rfl⟩, hn, hxt⟩

/-- The inverse of a normed field with proper topology is piecewise continuous. -/
private theorem pwc_inv {𝕜 : Type*} [NormedField 𝕜] [ProperSpace 𝕜] :
    processJoin_pwc fun z : 𝕜 => z⁻¹ :=
  pwc_of_cover (A := {0}) (B := {0}ᶜ) isClosed_singleton isOpen_compl_singleton
    (fun _ => em _) (Set.subsingleton_singleton.continuousOn _) continuousOn_inv₀

/-- The inverse of a piecewise continuous complex matrix. -/
private theorem processJoin_pwc.matInv [T2Space X] {n : Type*} [Fintype n] [DecidableEq n]
    {f : X → Matrix n n ℂ} (hf : processJoin_pwc f) : processJoin_pwc fun x => (f x)⁻¹ := by
  have h := ((hf.comp_cont (continuous_id.matrix_det)).comp pwc_inv).prodMk
    (hf.comp_cont (continuous_id.matrix_adjugate))
  have h2 := h.comp_cont (g := fun p : ℂ × Matrix n n ℂ => p.1 • p.2)
    (continuous_fst.smul continuous_snd)
  convert h2 using 2 with x
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rfl

/-- A piecewise continuous map is Borel. -/
private theorem processJoin_pwc.measurable [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : processJoin_pwc f) : Measurable f := by
  obtain ⟨S, hS, hK, hc⟩ := hf
  refine measurable_of_isClosed fun F hF => ?_
  have h : f ⁻¹' F = ⋃ K ∈ S, K ∩ f ⁻¹' F := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    constructor
    · intro hx
      obtain ⟨K, hK', hxK⟩ := hc x
      exact ⟨K, hK', hxK, hx⟩
    · rintro ⟨_, _, _, hx⟩
      exact hx
  rw [h]
  exact MeasurableSet.biUnion hS fun K hK' =>
    ((hK K hK').2.preimage_isClosed_of_isClosed (hK K hK').1.isClosed hF).measurableSet

/-- The preimage of an open set intersected with a closed set under a piecewise continuous map
is σ-compact. -/
private theorem processJoin_pwc.sigma_preimage [T2Space X]
    [TopologicalSpace.PseudoMetrizableSpace X] {f : X → Y} (hf : processJoin_pwc f) {U F : Set Y}
    (hU : IsOpen U) (hF : IsClosed F) :
    IsSigmaCompact (f ⁻¹' (U ∩ F)) := by
  obtain ⟨S, hS, hK, hc⟩ := hf
  have hpiece : ∀ K ∈ S, IsSigmaCompact (K ∩ f ⁻¹' (U ∩ F)) := by
    intro K hK'
    obtain ⟨W, hW, hWK⟩ := (continuousOn_iff'.1 (hK K hK').2) U hU
    obtain ⟨T, hT, hTc, rfl⟩ := pj_open_closed hW
    have hcl : IsClosed (K ∩ f ⁻¹' F) :=
      (hK K hK').2.preimage_isClosed_of_isClosed (hK K hK').1.isClosed hF
    have h : K ∩ f ⁻¹' (U ∩ F) = ⋃ t ∈ T, (K ∩ f ⁻¹' F) ∩ t := by
      ext x
      have := congrArg (x ∈ ·) hWK
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_sUnion, eq_iff_iff] at this
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hxK, hxU, hxF⟩
        obtain ⟨t, ht, hxt⟩ := (this.1 ⟨hxU, hxK⟩).1
        exact ⟨t, ht, ⟨hxK, hxF⟩, hxt⟩
      · rintro ⟨t, ht, ⟨hxK, hxF⟩, hxt⟩
        exact ⟨hxK, (this.2 ⟨⟨t, ht, hxt⟩, hxK⟩).1, hxF⟩
    rw [h]
    exact isSigmaCompact_biUnion hT fun t ht =>
      ((hK K hK').1.of_isClosed_subset (hcl.inter (hTc t ht))
        (Set.inter_subset_left.trans Set.inter_subset_left)).isSigmaCompact
  have h : f ⁻¹' (U ∩ F) = ⋃ K ∈ S, K ∩ f ⁻¹' (U ∩ F) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    constructor
    · intro hx
      obtain ⟨K, hK', hxK⟩ := hc x
      exact ⟨K, hK', hxK, hx⟩
    · rintro ⟨_, _, _, hx⟩
      exact hx
  rw [h]
  exact isSigmaCompact_biUnion hS hpiece

/-- A σ-compact set of a Hausdorff space is Borel. -/
private theorem pj_sigma_meas [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {s : Set X} (hs : IsSigmaCompact s) : MeasurableSet s := by
  obtain ⟨K, hK, rfl⟩ := hs
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- A σ-compact set intersected with a closed set is σ-compact. -/
private theorem pj_sigma_inter_closed {s F : Set X} (hs : IsSigmaCompact s) (hF : IsClosed F) :
    IsSigmaCompact (s ∩ F) := by
  obtain ⟨K, hK, rfl⟩ := hs
  rw [Set.iUnion_inter]
  exact isSigmaCompact_iUnion_of_isCompact _ fun n => (hK n).inter_right hF

/-- A compact set intersected with an open set of a pseudo-metrizable space is σ-compact. -/
private theorem pj_compact_inter_open [TopologicalSpace.PseudoMetrizableSpace X] {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) : IsSigmaCompact (K ∩ U) := by
  obtain ⟨T, hT, hTc, rfl⟩ := pj_open_closed hU
  rw [Set.sUnion_eq_biUnion, Set.inter_iUnion₂]
  exact isSigmaCompact_biUnion hT fun t ht => (hK.inter_right (hTc t ht)).isSigmaCompact

/-- Selection of the unique solution: for a σ-compact solution set, the set of parameters with
exactly one solution is Borel, and so is the solution (a fixed value elsewhere). -/
private theorem pj_select [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (S : X → Y → Prop) (hS : IsSigmaCompact {y : X × Y | S y.1 y.2}) :
    MeasurableSet {x | ∃! v, S x v} ∧
      ∀ v₀ : Y, Measurable fun x => by
        classical exact if h : ∃! v, S x v then h.exists.choose else v₀ := by
  classical
  have hE : MeasurableSet {x | ∃ v, S x v} := by
    have h : {x | ∃ v, S x v} = Prod.fst '' {y : X × Y | S y.1 y.2} := by
      ext x
      constructor
      · rintro ⟨v, hv⟩
        exact ⟨(x, v), hv, rfl⟩
      · rintro ⟨⟨x', v⟩, hv, rfl⟩
        exact ⟨v, hv⟩
    rw [h]
    exact pj_sigma_meas (hS.image continuous_fst)
  have hD : MeasurableSet {x | ∃ v v', S x v ∧ S x v' ∧ v ≠ v'} := by
    obtain ⟨K, hK, hKS⟩ := hS
    let f₁ : X × Y × Y → X × Y := fun y => (y.1, y.2.1)
    let f₂ : X × Y × Y → X × Y := fun y => (y.1, y.2.2)
    have hf₁ : Continuous f₁ := by fun_prop
    have hf₂ : Continuous f₂ := by fun_prop
    have hA : ∀ a b, IsCompact (f₁ ⁻¹' K a ∩ f₂ ⁻¹' K b) := fun a b =>
      (((hK a).image continuous_fst).prod (((hK a).image continuous_snd).prod
        ((hK b).image continuous_snd))).of_isClosed_subset
        (((hK a).isClosed.preimage hf₁).inter ((hK b).isClosed.preimage hf₂))
        (fun y hy => ⟨⟨_, hy.1, rfl⟩, ⟨_, hy.1, rfl⟩, ⟨_, hy.2, rfl⟩⟩)
    have hne : IsOpen {y : X × Y × Y | y.2.1 ≠ y.2.2} := isOpen_ne_fun (by fun_prop) (by fun_prop)
    have h : {x | ∃ v v', S x v ∧ S x v' ∧ v ≠ v'} =
        Prod.fst '' ⋃ a, ⋃ b, (f₁ ⁻¹' K a ∩ f₂ ⁻¹' K b) ∩ {y | y.2.1 ≠ y.2.2} := by
      have hm : ∀ x v, S x v ↔ ∃ a, (x, v) ∈ K a := fun x v => by
        have := congrArg ((x, v) ∈ ·) hKS
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, eq_iff_iff] at this
        exact this.symm
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_preimage, f₁, f₂, Prod.exists]
      constructor
      · rintro ⟨v, v', hv, hv', hvv⟩
        obtain ⟨a, ha⟩ := (hm x v).1 hv
        obtain ⟨b, hb⟩ := (hm x v').1 hv'
        exact ⟨x, v, v', ⟨a, b, ⟨ha, hb⟩, hvv⟩, rfl⟩
      · rintro ⟨x', v, v', ⟨a, b, ⟨ha, hb⟩, hvv⟩, rfl⟩
        exact ⟨v, v', (hm x' v).2 ⟨a, ha⟩, (hm x' v').2 ⟨b, hb⟩, hvv⟩
    rw [h]
    exact pj_sigma_meas ((isSigmaCompact_iUnion _ fun a => isSigmaCompact_iUnion _ fun b =>
      pj_compact_inter_open (hA a b) hne).image continuous_fst)
  have hU : MeasurableSet {x | ∃! v, S x v} := by
    have h : {x | ∃! v, S x v} =
        {x | ∃ v, S x v} \ {x | ∃ v v', S x v ∧ S x v' ∧ v ≠ v'} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨v, hv, huniq⟩
        refine ⟨⟨v, hv⟩, ?_⟩
        rintro ⟨a, b, ha, hb, hne⟩
        exact hne ((huniq a ha).trans (huniq b hb).symm)
      · rintro ⟨⟨v, hv⟩, hno⟩
        refine ⟨v, hv, fun w hw => ?_⟩
        by_contra hne
        exact hno ⟨w, v, hw, hv, hne⟩
    rw [h]
    exact hE.diff hD
  refine ⟨hU, fun v₀ => measurable_of_isClosed fun F hF => ?_⟩
  have hSF := pj_sigma_inter_closed hS (hF.preimage continuous_snd)
  have h : (fun x => if h : ∃! v, S x v then h.exists.choose else v₀) ⁻¹' F =
      ({x | ∃! v, S x v} ∩ Prod.fst '' ({y : X × Y | S y.1 y.2} ∩ Prod.snd ⁻¹' F)) ∪
        ({x | ∃! v, S x v}ᶜ ∩ {_x | v₀ ∈ F}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_compl_iff, Set.mem_image, Prod.exists]
    by_cases hx : ∃! v, S x v
    · rw [dite_eq_left_of_eq_true (eq_true hx)]
      constructor
      · intro hF'
        exact Or.inl ⟨hx, x, _, ⟨hx.exists.choose_spec, hF'⟩, rfl⟩
      · rintro (⟨-, x', w, ⟨hw, hwF⟩, rfl⟩ | ⟨hn, -⟩)
        · rwa [hx.unique hx.exists.choose_spec hw]
        · exact absurd hx hn
    · rw [dite_eq_right_of_eq_false (eq_false hx)]
      constructor
      · intro h0
        exact Or.inr ⟨hx, h0⟩
      · rintro (⟨hu, -⟩ | ⟨-, h0⟩)
        · exact absurd hu hx
        · exact h0
  rw [h]
  exact (hU.inter (pj_sigma_meas (hSF.image continuous_fst))).union
    (hU.compl.inter (MeasurableSet.const _))

end PwC

/-! ### The installed correction -/

section Install

open Filter Topology Polynomial

/-- Polynomials converging pointwise on `ℝ` to `t ↦ (√t)⁻¹` (which is `0` for `t ≤ 0`). -/
private theorem pj_poly_approx : ∃ p : ℕ → ℝ[X], ∀ t : ℝ,
    Tendsto (fun k => (p k).eval t) atTop (𝓝 (Real.sqrt t)⁻¹) := by
  let f : ℕ → ℝ → ℝ := fun k t =>
    (Real.sqrt (max t (1 / ((k : ℝ) + 1))))⁻¹ * min 1 (max 0 (((k : ℝ) + 1) * t))
  have hf : ∀ k, Continuous (f k) := fun k => by
    have hpos : ∀ t, Real.sqrt (max t (1 / ((k : ℝ) + 1))) ≠ 0 := fun t =>
      (Real.sqrt_pos.2 (lt_max_of_lt_right (by positivity))).ne'
    exact ((Real.continuous_sqrt.comp (continuous_id.max continuous_const)).inv₀ hpos).mul
      (continuous_const.min (continuous_const.max (continuous_const.mul continuous_id)))
  choose p hp using fun k : ℕ => exists_polynomial_near_of_continuousOn
    (-((k : ℝ) + 1)) ((k : ℝ) + 1) (f k) (hf k).continuousOn (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨p, fun t => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop ⌈|t| + |t|⁻¹⌉₊] with k hk
  have hk' : |t| + |t|⁻¹ ≤ (k : ℝ) + 1 := by
    have h1 := Nat.le_ceil (|t| + |t|⁻¹)
    have h2 : (⌈|t| + |t|⁻¹⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hfk : f k t = (Real.sqrt t)⁻¹ := by
    simp only [f]
    rcases le_or_gt t 0 with ht | ht
    · have hz : max 0 (((k : ℝ) + 1) * t) = 0 :=
        max_eq_left (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity])
      rw [hz, min_eq_right zero_le_one, mul_zero, Real.sqrt_eq_zero'.2 ht, _root_.inv_zero]
    · have h1 : t⁻¹ ≤ (k : ℝ) + 1 := by
        rw [abs_of_pos ht] at hk'
        linarith [inv_pos.2 ht]
      have h2 : 1 / ((k : ℝ) + 1) ≤ t := by
        rw [div_le_iff₀ (by positivity)]
        rw [inv_le_iff_one_le_mul₀' ht] at h1
        linarith
      have h3 : 1 ≤ ((k : ℝ) + 1) * t := by
        rw [div_le_iff₀ (by positivity)] at h2
        linarith
      rw [max_eq_left h2, max_eq_right (by linarith), min_eq_left h3, mul_one]
  have hmem : t ∈ Set.Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) := by
    have := abs_le.1 (show |t| ≤ (k : ℝ) + 1 by linarith [inv_nonneg.2 (abs_nonneg t)])
    exact ⟨this.1, this.2⟩
  rw [Real.dist_eq, ← hfk]
  exact (hp k t hmem).le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `V ↦ V^{−1/2}` (the continuous functional calculus of `t ↦ (√t)⁻¹`) is Borel. -/
private theorem pj_cfc_measurable :
    Measurable fun V : Matrix ι ι ℝ => cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V := by
  obtain ⟨p, hp⟩ := pj_poly_approx
  have hH : MeasurableSet {V : Matrix ι ι ℝ | V.IsHermitian} :=
    (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet
  refine measurable_of_tendsto_metrizable (f := fun k V => cfc (fun t => (p k).eval t) V)
    (fun k => ?_) (tendsto_pi_nhds.2 fun V => ?_)
  · have h : (fun V : Matrix ι ι ℝ => cfc (fun t => (p k).eval t) V) =
        fun V => if V.IsHermitian then aeval V (p k) else 0 := by
      funext V
      split_ifs with hV
      · exact cfc_polynomial (p k) V hV
      · exact cfc_apply_of_not_predicate V hV
    rw [h]
    exact Measurable.ite hH (Polynomial.continuous_aeval _).measurable measurable_const
  · by_cases hV : V.IsHermitian
    · set U : Matrix ι ι ℝ := (hV.eigenvectorUnitary : Matrix ι ι ℝ) with hU
      have e : ∀ g : ℝ → ℝ, cfc g V = U * diagonal (fun i => g (hV.eigenvalues i)) * star U :=
        fun g => by
          rw [hV.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
          rfl
      simp only [e]
      have hc : Continuous fun D : ι → ℝ =>
          (hV.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal D * star (hV.eigenvectorUnitary :
            Matrix ι ι ℝ) :=
        (continuous_const.matrix_mul (continuous_id.matrix_diagonal)).matrix_mul
          continuous_const
      exact (hc.tendsto _).comp (tendsto_pi_nhds.2 fun i => hp _)
    · have h0 : ∀ g : ℝ → ℝ, cfc g V = 0 := fun g => cfc_apply_of_not_predicate V hV
      simp only [h0]
      exact tendsto_const_nhds

/-- The installation `V^{−1/2}ΦV^{−1/2}` of (15.1) [co:metric] is Borel in `(V, Φ)`. -/
private theorem pj_install_measurable :
    Measurable fun q : Matrix ι ι ℝ × Matrix ι ι ℝ => install q.1 q.2 := by
  have hc : Continuous fun r : Matrix ι ι ℝ × Matrix ι ι ℝ => r.1 * r.2 * r.1 :=
    (continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst
  have h1 : Measurable fun r : Matrix ι ι ℝ × Matrix ι ι ℝ => r.1 * r.2 * r.1 := by
    exact hc.measurable
  have h2 := h1.comp ((pj_cfc_measurable (ι := ι)).comp measurable_fst |>.prodMk measurable_snd)
  unfold install
  exact h2

end Install

/-! ### The continuation step for a base matrix and the continued state -/

section Steps

/-- One continuation step for a base matrix is Borel in the base, the state and the previous
root: its success and its value (`0` on failure). -/
private theorem pj_baseStep_measurable (E γ ρ : ℝ) :
    Measurable (fun q : (Matrix (Site l) (Site l) ℂ × ((Site l → ℝ) × ℝ)) × (Site l → ℂ) =>
      (baseStep q.1.1 E γ ρ q.1.2 q.2).isSome) ∧
    Measurable (fun q : (Matrix (Site l) (Site l) ℂ × ((Site l → ℝ) × ℝ)) × (Site l → ℂ) =>
      (baseStep q.1.1 E γ ρ q.1.2 q.2).getD 0) := by
  classical
  let S : (Matrix (Site l) (Site l) ℂ × ((Site l → ℝ) × ℝ)) × (Site l → ℂ) → (Site l → ℂ) →
      Prop := fun q ν =>
    IsPositiveRoot (respHam' q.1.1 q.1.2.1) E (remVar γ q.1.2.2) ν ∧ ∀ x, ‖ν x - q.2 x‖ ≤ ρ
  let P : ((Matrix (Site l) (Site l) ℂ × ((Site l → ℝ) × ℝ)) × (Site l → ℂ)) × (Site l → ℂ) →
      Matrix (Site l) (Site l) ℂ := fun y =>
    fieldPencil (respHam' y.1.1.1 y.1.1.2.1) E (remVar γ y.1.1.2.2) y.2
  have hP : Continuous P := by
    simp only [P, fieldPencil, respHam', remVar]
    fun_prop
  have hF : processJoin_pwc fun y => ((P y).det, y.2, (fun x => (P y)⁻¹ x x), y.1.2) :=
    (pwc_of_continuous (hP.matrix_det)).prodMk ((pwc_of_continuous continuous_snd).prodMk
      ((((pwc_of_continuous hP).matInv).comp_cont (continuous_pi fun x =>
        (continuous_apply x).comp (continuous_apply x))).prodMk
        (pwc_of_continuous (continuous_snd.comp continuous_fst))))
  have hσ : IsSigmaCompact {y : ((Matrix (Site l) (Site l) ℂ × ((Site l → ℝ) × ℝ)) ×
      (Site l → ℂ)) × (Site l → ℂ) | S y.1 y.2} := by
    have h := hF.sigma_preimage
      (U := {z : ℂ × (Site l → ℂ) × (Site l → ℂ) × (Site l → ℂ) | z.1 ≠ 0} ∩
        ⋂ x, {z | 0 < (z.2.1 x).im})
      (F := {z | z.2.1 = z.2.2.1} ∩ ⋂ x, {z | ‖z.2.1 x - z.2.2.2 x‖ ≤ ρ})
      ((isOpen_ne_fun continuous_fst continuous_const).inter
        (isOpen_iInter_of_finite fun x => isOpen_lt continuous_const
          (Complex.continuous_im.comp ((continuous_apply x).comp
            (continuous_fst.comp continuous_snd)))))
      ((isClosed_eq (continuous_fst.comp continuous_snd)
          (continuous_fst.comp (continuous_snd.comp continuous_snd))).inter
        (isClosed_iInter fun x => isClosed_le
          (((continuous_apply x).comp (continuous_fst.comp continuous_snd)).sub
            ((continuous_apply x).comp (continuous_snd.comp
              (continuous_snd.comp continuous_snd)))).norm continuous_const))
    convert h using 1
    ext y
    simp only [S, P, IsPositiveRoot, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_iInter, isUnit_iff_ne_zero, funext_iff]
    tauto
  obtain ⟨hU, hV⟩ := pj_select S hσ
  have hsome : ∀ q, (baseStep q.1.1 E γ ρ q.1.2 q.2).isSome = decide (∃! ν, S q ν) := by
    intro q
    unfold baseStep
    split_ifs with h
    · exact (decide_eq_true h).symm
    · exact (decide_eq_false h).symm
  have hval : ∀ q, (baseStep q.1.1 E γ ρ q.1.2 q.2).getD 0 =
      if h : ∃! ν, S q ν then h.exists.choose else 0 := by
    intro q
    unfold baseStep
    split_ifs <;> rfl
  refine ⟨?_, ?_⟩
  · simp only [hsome]
    refine measurable_to_bool ?_
    have h : (fun q => decide (∃! ν, S q ν)) ⁻¹' {true} = {q | ∃! ν, S q ν} := by
      ext q
      simp
    rw [h]
    exact hU
  · simp only [hval]
    exact hV 0

/-- The resolvent and the field of the state (11.1) for a base matrix are Borel in the base, the
native diagonal and the root. -/
private theorem pj_baseData_measurable (E γ Y s : ℝ) :
    Measurable (fun q : (Matrix (Site l) (Site l) ℂ × (Site l → ℝ)) × (Site l → ℂ) =>
      (baseData q.1.1 E γ Y (q.1.2, s) q.2).G) ∧
    Measurable (fun q : (Matrix (Site l) (Site l) ℂ × (Site l → ℝ)) × (Site l → ℂ) =>
      (baseData q.1.1 E γ Y (q.1.2, s) q.2).ν) := by
  have hP : Continuous fun q : (Matrix (Site l) (Site l) ℂ × (Site l → ℝ)) × (Site l → ℂ) =>
      fieldPencil (respHam' q.1.1 q.1.2) E (remVar γ s) q.2 := by
    simp only [fieldPencil, respHam']
    fun_prop
  refine ⟨?_, ?_⟩
  · exact (((pwc_of_continuous hP).matInv).comp_cont (continuous_const_smul _)).measurable
  · exact (by fun_prop : Continuous fun q : (Matrix (Site l) (Site l) ℂ × (Site l → ℝ)) ×
      (Site l → ℂ) => fun x => q.2 x / (Y : ℂ)).measurable

/-- A state from its coordinates `((𝔪, β), (G, ν))`. -/
def processJoin_mk (w : (ℝ × ℝ) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))) : RespData l :=
  ⟨w.1.1, w.1.2, w.2.1, w.2.2⟩

/-- The coordinates `((𝔪, β), (G, ν))` of a state. -/
def processJoin_coord (d : RespData l) : (ℝ × ℝ) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) :=
  ((d.m, d.β), (d.G, d.ν))

/-- The continued state of Proposition 9 [co:jump] is Borel in the coordinates of the incoming
state and the correction: the set where the fixed point in the `t`-ball is unique, the field and
the resolvent. -/
private theorem pj_jump_measurable (t : ℝ) :
    MeasurableSet {w : ((ℝ × ℝ) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))) ×
      Matrix (Site l) (Site l) ℝ | JumpOk (processJoin_mk w.1) w.2 t} ∧
    Measurable (fun w : ((ℝ × ℝ) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))) ×
      Matrix (Site l) (Site l) ℝ => (jumpState (processJoin_mk w.1) w.2 t).ν) ∧
    Measurable (fun w : ((ℝ × ℝ) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))) ×
      Matrix (Site l) (Site l) ℝ => (jumpState (processJoin_mk w.1) w.2 t).G) := by
  classical
  let D := (((ℝ × ℝ) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))) ×
    Matrix (Site l) (Site l) ℝ) × (Site l → ℂ)
  have : OpensMeasurableSpace ((ℝ × ℝ) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))) :=
    inferInstance
  have : OpensMeasurableSpace (((ℝ × ℝ) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))) ×
    Matrix (Site l) (Site l) ℝ) := Prod.opensMeasurableSpace
  have : OpensMeasurableSpace D := Prod.opensMeasurableSpace
  have hC : Continuous fun y : D => (processJoin_mk y.1.1).C := by
    refine continuous_matrix fun a b => ?_
    simp only [RespData.C, RespData.y, processJoin_mk, Matrix.of_apply]
    fun_prop
  have hL : processJoin_pwc fun y : D => realL (processJoin_mk y.1.1) :=
    (pwc_of_continuous hC).matInv.comp_cont
      (continuous_matrix fun a b => Complex.continuous_re.comp (continuous_id.matrix_elem a b))
  have hR : processJoin_pwc fun y : D => jumpRinv (processJoin_mk y.1.1) :=
    processJoin_pwc.pi fun x =>
      (pwc_of_continuous (by simp only [RespData.y, processJoin_mk]; fun_prop :
        Continuous fun y : D =>
          Real.sqrt ((processJoin_mk y.1.1).β * (processJoin_mk y.1.1).y x))).comp pwc_inv
  have hΦ : processJoin_pwc fun y : D => jumpPhi (processJoin_mk y.1.1) y.1.2 :=
    (hR.prodMk (pwc_of_continuous (continuous_snd.comp continuous_fst))).comp_cont
      (g := fun r : (Site l → ℝ) × Matrix (Site l) (Site l) ℝ =>
        diagonal r.1 * r.2 * diagonal r.1)
      (((continuous_fst.matrix_diagonal).matrix_mul continuous_snd).matrix_mul
        (continuous_fst.matrix_diagonal))
  have hpen : Continuous fun r : Matrix (Site l) (Site l) ℝ × Matrix (Site l) (Site l) ℝ ×
      (Site l → ℂ) => CommonJump.pencil r.1 1 r.2.1 r.2.2 := by
    simp only [CommonJump.pencil, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    exact (((continuous_fst.matrix_map Complex.continuous_ofReal).sub continuous_const).add
      ((continuous_fst.comp continuous_snd).matrix_map Complex.continuous_ofReal)).sub
      ((continuous_snd.comp continuous_snd).matrix_diagonal)
  have hP : processJoin_pwc fun y : D =>
      (CommonJump.pencil (realL (processJoin_mk y.1.1)) 1 (jumpPhi (processJoin_mk y.1.1) y.1.2)
        y.2)⁻¹ :=
    ((hL.prodMk (hΦ.prodMk (pwc_of_continuous continuous_snd))).comp_cont hpen).matInv
  have hres : processJoin_pwc fun y : D => CommonJump.resolvent (realL (processJoin_mk y.1.1)) :=
    (hL.comp_cont ((continuous_id.matrix_map Complex.continuous_ofReal).sub
      continuous_const)).matInv
  have hwinv : processJoin_pwc fun y : D => fun x => ((jumpW (processJoin_mk y.1.1) x : ℝ) : ℂ)⁻¹ :=
    processJoin_pwc.pi fun x =>
      (pwc_of_continuous (by simp only [jumpW, RespData.y, processJoin_mk]; fun_prop :
        Continuous fun y : D => ((jumpW (processJoin_mk y.1.1) x : ℝ) : ℂ))).comp pwc_inv
  have hΨ : processJoin_pwc fun y : D =>
      fieldMap (realL (processJoin_mk y.1.1)) 1 (jumpPhi (processJoin_mk y.1.1) y.1.2)
        (jumpW (processJoin_mk y.1.1)) y.2 := by
    refine processJoin_pwc.pi fun x => ?_
    have h := (hP.prodMk (hres.prodMk hwinv)).comp_cont
      (g := fun r : Matrix (Site l) (Site l) ℂ × Matrix (Site l) (Site l) ℂ × (Site l → ℂ) =>
        (r.1 - r.2.1) x x * r.2.2 x) (by fun_prop)
    convert h using 2 with y
    simp only [fieldMap, div_eq_mul_inv, Matrix.sub_apply]
  let S : (((ℝ × ℝ) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))) ×
      Matrix (Site l) (Site l) ℝ) → (Site l → ℂ) → Prop := fun w v =>
    (∀ x, ‖v x‖ ≤ t) ∧ fieldMap (realL (processJoin_mk w.1)) 1 (jumpPhi (processJoin_mk w.1) w.2)
      (jumpW (processJoin_mk w.1)) v = v
  have hσ : IsSigmaCompact {y : D | S y.1 y.2} := by
    have h := (hΨ.prodMk (pwc_of_continuous continuous_snd)).sigma_preimage
      (U := Set.univ) (F := {z : (Site l → ℂ) × (Site l → ℂ) | z.1 = z.2} ∩
        ⋂ x, {z | ‖z.2 x‖ ≤ t}) isOpen_univ
      ((isClosed_eq continuous_fst continuous_snd).inter (isClosed_iInter fun x =>
        isClosed_le ((continuous_apply x).comp continuous_snd).norm continuous_const))
    convert h using 1
    ext y
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.univ_inter, Set.mem_inter_iff,
      Set.mem_iInter]
    tauto
  obtain ⟨hU, hV⟩ := pj_select S hσ
  set u := fun w => if h : ∃! v, S w v then h.exists.choose else 0 with hu
  have hJ : {w : ((ℝ × ℝ) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))) ×
      Matrix (Site l) (Site l) ℝ | JumpOk (processJoin_mk w.1) w.2 t} = {w | ∃! v, S w v} := rfl
  have hν : (fun w : ((ℝ × ℝ) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))) ×
      Matrix (Site l) (Site l) ℝ => (jumpState (processJoin_mk w.1) w.2 t).ν) =
      fun w => if ∃! v, S w v then (fun x => w.1.2.2 x + ((w.1.2.2 x).im : ℂ) * u w x)
        else w.1.2.2 := by
    funext w
    unfold jumpState
    by_cases h : ∃! v, S w v
    · have h' : JumpOk (processJoin_mk w.1) w.2 t := h
      simp only [h', ↓reduceDIte, h, ↓reduceIte, hu]
      rfl
    · have h' : ¬ JumpOk (processJoin_mk w.1) w.2 t := h
      simp only [h', ↓reduceDIte, h, ↓reduceIte]
      rfl
  have hG : (fun w : ((ℝ × ℝ) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))) ×
      Matrix (Site l) (Site l) ℝ => (jumpState (processJoin_mk w.1) w.2 t).G) =
      fun w => if ∃! v, S w v then
        (fun y : D => (diagonal (jumpRinv (processJoin_mk y.1.1))).map Complex.ofReal *
          (CommonJump.pencil (realL (processJoin_mk y.1.1)) 1 (jumpPhi (processJoin_mk y.1.1) y.1.2)
            y.2)⁻¹ *
          (diagonal (jumpRinv (processJoin_mk y.1.1))).map Complex.ofReal) (w, u w)
        else w.1.2.1 := by
    funext w
    unfold jumpState
    by_cases h : ∃! v, S w v
    · have h' : JumpOk (processJoin_mk w.1) w.2 t := h
      simp only [h', ↓reduceDIte, h, ↓reduceIte, hu]
    · have h' : ¬ JumpOk (processJoin_mk w.1) w.2 t := h
      simp only [h', ↓reduceDIte, h, ↓reduceIte]
      rfl
  have hum : Measurable u := hV 0
  have hH : processJoin_pwc fun y : D =>
      (diagonal (jumpRinv (processJoin_mk y.1.1))).map Complex.ofReal *
      (CommonJump.pencil (realL (processJoin_mk y.1.1)) 1 (jumpPhi (processJoin_mk y.1.1) y.1.2)
        y.2)⁻¹ *
      (diagonal (jumpRinv (processJoin_mk y.1.1))).map Complex.ofReal :=
    (hR.prodMk hP).comp_cont
      (g := fun r : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ =>
        (diagonal r.1).map Complex.ofReal * r.2 * (diagonal r.1).map Complex.ofReal)
      ((((continuous_fst.matrix_diagonal).matrix_map Complex.continuous_ofReal).matrix_mul
        continuous_snd).matrix_mul
        ((continuous_fst.matrix_diagonal).matrix_map Complex.continuous_ofReal))
  refine ⟨hJ ▸ hU, ?_, ?_⟩
  · rw [hν]
    refine Measurable.ite hU ?_ (by fun_prop)
    have hc : Continuous fun y : (((ℝ × ℝ) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))) ×
        Matrix (Site l) (Site l) ℝ) × (Site l → ℂ) => fun x => y.1.1.2.2 x +
          ((y.1.1.2.2 x).im : ℂ) * y.2 x := by fun_prop
    exact hc.measurable.comp (measurable_id.prodMk hum)
  · rw [hG]
    exact Measurable.ite hU (hH.measurable.comp (measurable_id.prodMk hum)) (by fun_prop)

/-- The resolvent and the field of the state (11.1) for a base matrix, along measurable maps. -/
private theorem pj_baseData_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} (E γ Y s : ℝ)
    {H : Ω → Matrix (Site l) (Site l) ℂ} {X : Ω → Site l → ℝ} {ν : Ω → Site l → ℂ}
    (hH : Measurable H) (hX : Measurable X) (hν : Measurable ν) :
    Measurable (fun ω => (baseData (H ω) E γ Y (X ω, s) (ν ω)).G) ∧
      Measurable (fun ω => (baseData (H ω) E γ Y (X ω, s) (ν ω)).ν) := by
  have h1 := (pj_baseData_measurable (l := l) E γ Y s).1
  have h2 := (pj_baseData_measurable (l := l) E γ Y s).2
  have hq := (hH.prodMk hX).prodMk hν
  have e1 := h1.comp hq
  have e2 := h2.comp hq
  exact ⟨e1, e2⟩

end Steps

/-! ### Measurability of the corrected process -/

section ProcessMeas

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem pj_gridX_measurable (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[gridPast k]
      (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

omit [NeZero l] in
/-- Binding an option-valued step: success and value through `isSome` and `getD`. -/
private theorem pj_bind {Ω P : Type*} [MeasurableSpace P] {mΩ : MeasurableSpace Ω}
    {F : P × (Site l → ℂ) → Option (Site l → ℂ)} (hF1 : Measurable fun z => (F z).isSome)
    (hF2 : Measurable fun z => (F z).getD 0) {o : Ω → Option (Site l → ℂ)}
    (ho1 : Measurable fun ω => (o ω).isSome) (ho2 : Measurable fun ω => (o ω).getD 0)
    {q : Ω → P} (hq : Measurable q) :
    Measurable (fun ω => ((o ω).bind fun a => F (q ω, a)).isSome) ∧
      Measurable (fun ω => ((o ω).bind fun a => F (q ω, a)).getD 0) := by
  have e1 : (fun ω => ((o ω).bind fun a => F (q ω, a)).isSome) =
      fun ω => (o ω).isSome && (F (q ω, (o ω).getD 0)).isSome := by
    funext ω
    cases o ω <;> rfl
  have e2 : (fun ω => ((o ω).bind fun a => F (q ω, a)).getD 0) =
      fun ω => if (o ω).isSome = true then (F (q ω, (o ω).getD 0)).getD 0 else 0 := by
    funext ω
    cases o ω <;> rfl
  have hS : MeasurableSet {ω | (o ω).isSome = true} := ho1 (measurableSet_singleton true)
  rw [e1, e2]
  exact ⟨(measurable_of_countable fun b : Bool × Bool => b.1 && b.2).comp
      (ho1.prodMk (hF1.comp (hq.prodMk ho2))),
    Measurable.ite hS (hF2.comp (hq.prodMk ho2)) measurable_const⟩

variable (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
  (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ)

/-- The installed correction at join `j` is measurable for the past at `k_j`. -/
private theorem pj_corrE_measurable
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (j : ℕ) :
    Measurable[gridPast (k j)] fun ω => stageCorrE c j ω := by
  classical
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j)
  have hblock : ∀ i, Measurable fun ω => cellBlock c.cell i (c.V j ω i) := fun i =>
    Measurable.of_eval_matrix _ fun x z => by
      simp only [cellBlock, Matrix.of_apply]
      split_ifs
      · exact (hV j i).eval_matrix
      · exact measurable_const
  have hsym : Continuous fun A : Matrix (Site l) (Site l) ℝ => (1 / 2 : ℝ) • (A + Aᵀ) :=
    (continuous_const_smul _).comp (continuous_id.add continuous_id.matrix_transpose)
  unfold stageCorrE
  convert Finset.measurable_sum (Finset.univ.image c.cell) fun i _ =>
    pj_install_measurable.comp ((hblock i).prodMk (hsym.measurable.comp (hΦ j i))) using 1
  funext ω
  simp only [Function.comp_apply]

/-- The base matrix `H₀^{(j')}` for `j' ≤ j + 1` is measurable for the past at `k_j`. -/
private theorem pj_base_measurable (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) {j j' : ℕ} (hj : j' ≤ j + 1) :
    Measurable[gridPast (k j)] fun ω => stageBase m.im c ω j' := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j)
  have hsum : Measurable fun ω => ∑ j'' ∈ Finset.range j', stageCorrE c j'' ω := by
    convert Finset.measurable_sum (Finset.range j') fun j'' hj'' =>
      (pj_corrE_measurable c k hΦ hV j'' |>.mono (gridPast_mono (hk (show j'' ≤ j by
        have := Finset.mem_range.1 hj''; omega))) le_rfl) using 1
  have hc : Continuous fun A : Matrix (Site l) (Site l) ℝ =>
      hopping l + ((m.im⁻¹ : ℝ) : ℂ) • A.map Complex.ofReal :=
    continuous_const.add ((continuous_const_smul _).comp
      (continuous_id.matrix_map Complex.continuous_ofReal))
  exact hc.measurable.comp hsum

/-- The corrected root of one join from the base, the native diagonal and the correction at the
join, and the incoming root: `Y` times the field of `jumpState`, or `none`. -/
def processJoin_postStep (E 𝔪 𝔟 : ℝ) (m : ℂ) (s : ℝ)
    (z : ((Matrix (Site l) (Site l) ℂ × (Site l → ℝ)) × Matrix (Site l) (Site l) ℝ) ×
      (Site l → ℂ)) : Option (Site l → ℂ) := by
  classical
  exact if JumpOk (baseData z.1.1.1 E (1 / 𝔪) m.im (z.1.1.2, s) z.2) z.1.2 (tStar 𝔟) then
    some fun x => (m.im : ℂ) *
      (jumpState (baseData z.1.1.1 E (1 / 𝔪) m.im (z.1.1.2, s) z.2) z.1.2 (tStar 𝔟)).ν x
  else none

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The corrected root at join `j` as a bind of one step in the base, the native diagonal at
`k_j` and the installed correction. -/
private theorem pj_post_eq (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ)) :
    stagePost E 𝔪 𝔟 m g c k ω j ν = ν.bind fun a => processJoin_postStep E 𝔪 𝔟 m (gridTime g (k j))
      (((stageBase m.im c ω j, gridX g (1 / 𝔪) (k j) ω), stageCorrE c j ω), a) := by
  classical
  cases ν
  · simp only [stagePost, Option.bind_none]
  · simp only [stagePost, processJoin_postStep, stagePreOf, Option.bind_some, Option.getD_some]
    exact if_congr Iff.rfl rfl rfl

/-- The corrected root of one join is Borel in its data: success and value. -/
private theorem pj_postStep_measurable (s : ℝ) :
    Measurable (fun z => (processJoin_postStep (l := l) E 𝔪 𝔟 m s z).isSome) ∧
      Measurable (fun z => (processJoin_postStep (l := l) E 𝔪 𝔟 m s z).getD 0) := by
  classical
  let w : ((Matrix (Site l) (Site l) ℂ × (Site l → ℝ)) × Matrix (Site l) (Site l) ℝ) ×
      (Site l → ℂ) → ((ℝ × ℝ) × (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))) ×
      Matrix (Site l) (Site l) ℝ := fun z =>
    (processJoin_coord (baseData z.1.1.1 E (1 / 𝔪) m.im (z.1.1.2, s) z.2), z.1.2)
  have hw : Measurable w := by
    obtain ⟨hG, hν⟩ := pj_baseData_measurable (l := l) E (1 / 𝔪) m.im s
    have h1 : Measurable fun z : ((Matrix (Site l) (Site l) ℂ × (Site l → ℝ)) ×
        Matrix (Site l) (Site l) ℝ) × (Site l → ℂ) => ((z.1.1.1, z.1.1.2), z.2) := by fun_prop
    have hm : Measurable fun z : ((Matrix (Site l) (Site l) ℂ × (Site l → ℝ)) ×
        Matrix (Site l) (Site l) ℝ) × (Site l → ℂ) =>
        (baseData z.1.1.1 E (1 / 𝔪) m.im (z.1.1.2, s) z.2).m := measurable_const
    have hβ : Measurable fun z : ((Matrix (Site l) (Site l) ℂ × (Site l → ℝ)) ×
        Matrix (Site l) (Site l) ℝ) × (Site l → ℂ) =>
        (baseData z.1.1.1 E (1 / 𝔪) m.im (z.1.1.2, s) z.2).β := by
      simp only [baseData]
      exact measurable_const
    exact ((hm.prodMk hβ).prodMk
      ((hG.comp h1).prodMk (hν.comp h1))).prodMk (measurable_snd.comp measurable_fst)
  obtain ⟨hJ, hJν, -⟩ := pj_jump_measurable (l := l) (tStar 𝔟)
  have hS := hw hJ
  refine ⟨measurable_to_bool ?_, ?_⟩
  · convert hS using 1
    ext z
    change (processJoin_postStep E 𝔪 𝔟 m s z).isSome = true ↔
      JumpOk (baseData z.1.1.1 E (1 / 𝔪) m.im (z.1.1.2, s) z.2) z.1.2 (tStar 𝔟)
    unfold processJoin_postStep
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by simp) h
  · have e : (fun z => (processJoin_postStep (l := l) E 𝔪 𝔟 m s z).getD 0) = fun z =>
        if z ∈ w ⁻¹' {w | JumpOk (processJoin_mk w.1) w.2 (tStar 𝔟)} then
          (fun x => (m.im : ℂ) * (jumpState (processJoin_mk (w z).1) (w z).2 (tStar 𝔟)).ν x)
        else 0 := by
      funext z
      by_cases h : JumpOk (baseData z.1.1.1 E (1 / 𝔪) m.im (z.1.1.2, s) z.2) z.1.2 (tStar 𝔟)
      · have h' : z ∈ w ⁻¹' {w | JumpOk (processJoin_mk w.1) w.2 (tStar 𝔟)} := h
        simp only [h', ↓reduceIte, processJoin_postStep, h, Option.getD_some]
        rfl
      · have h' : z ∉ w ⁻¹' {w | JumpOk (processJoin_mk w.1) w.2 (tStar 𝔟)} := h
        simp only [h', ↓reduceIte, processJoin_postStep, h, Option.getD_none]
    rw [e]
    have hc : Continuous fun v : Site l → ℂ => fun x => (m.im : ℂ) * v x := by fun_prop
    exact Measurable.ite hS (hc.measurable.comp (hJν.comp hw)) measurable_const

/-- The corrected root at join `j` is measurable for the past at `k_j` when the incoming root
is. -/
private theorem pj_post_measurable (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (j : ℕ)
    {o : GridSpace (Site l) n Ωs → Option (Site l → ℂ)}
    (ho1 : Measurable[gridPast (k j)] fun ω => (o ω).isSome)
    (ho2 : Measurable[gridPast (k j)] fun ω => (o ω).getD 0) :
    Measurable[gridPast (k j)] (fun ω => (stagePost E 𝔪 𝔟 m g c k ω j (o ω)).isSome) ∧
      Measurable[gridPast (k j)] (fun ω => (stagePost E 𝔪 𝔟 m g c k ω j (o ω)).getD 0) := by
  simp only [pj_post_eq]
  obtain ⟨hF1, hF2⟩ := pj_postStep_measurable (l := l) E 𝔪 𝔟 m (gridTime g (k j))
  have hq : Measurable[gridPast (k j)] fun ω : GridSpace (Site l) n Ωs =>
      ((stageBase m.im c ω j, gridX g (1 / 𝔪) (k j) ω), stageCorrE c j ω) :=
    ((pj_base_measurable m c k hk hΦ hV (Nat.le_succ j)).prodMk
      (pj_gridX_measurable g _ le_rfl)).prodMk (pj_corrE_measurable c k hΦ hV j)
  exact pj_bind hF1 hF2 ho1 ho2 hq

/-- The run of a stage from node `k₀` is measurable for the past at `k₀ + r`, `r` nodes later,
when the base and the starting root are measurable for the past at `k₀`. -/
private theorem pj_run_measurable (γ : ℝ) (k₀ : ℕ)
    {H : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ} (hH : Measurable[gridPast k₀] H)
    {o : GridSpace (Site l) n Ωs → Option (Site l → ℂ)}
    (ho1 : Measurable[gridPast k₀] fun ω => (o ω).isSome)
    (ho2 : Measurable[gridPast k₀] fun ω => (o ω).getD 0) (r : ℕ) :
    Measurable[gridPast (k₀ + r)] (fun ω => (baseRun (H ω) E γ ρ g ω k₀ (o ω) r).isSome) ∧
      Measurable[gridPast (k₀ + r)] (fun ω => (baseRun (H ω) E γ ρ g ω k₀ (o ω) r).getD 0) := by
  induction r with
  | zero => exact ⟨ho1, ho2⟩
  | succ r ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hmono : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (k₀ + r) ≤ gridPast (k₀ + (r + 1)) :=
      gridPast_mono (by omega)
    have hq : Measurable[gridPast (k₀ + (r + 1))] fun ω : GridSpace (Site l) n Ωs =>
        (H ω, (gridX g γ (k₀ + r + 1) ω, gridTime g (k₀ + r + 1))) :=
      (hH.mono (gridPast_mono (by omega)) le_rfl).prodMk
        ((pj_gridX_measurable g γ le_rfl).prodMk measurable_const)
    obtain ⟨hF1, hF2⟩ := pj_baseStep_measurable (l := l) E γ ρ
    have h := pj_bind (mΩ := gridPast (k₀ + (r + 1)))
      (F := fun z : (Matrix (Site l) (Site l) ℂ × ((Site l → ℝ) × ℝ)) × (Site l → ℂ) =>
        baseStep z.1.1 E γ ρ z.1.2 z.2) hF1 hF2
      (ih1.mono hmono le_rfl) (ih2.mono hmono le_rfl) hq
    exact h

/-- The incoming root at join `j` is measurable for the past at `k_j`. -/
private theorem pj_preRoot_measurable (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) : ∀ j,
    Measurable[gridPast (k j)] (fun ω => (stagePreRoot E 𝔪 𝔟 ρ m g c k ω j).isSome) ∧
      Measurable[gridPast (k j)] (fun ω => (stagePreRoot E 𝔪 𝔟 ρ m g c k ω j).getD 0)
  | 0 => by
    simp only [stagePreRoot]
    exact rootPath_measurable E (1 / 𝔪) ρ m g (k 0)
  | j + 1 => by
    obtain ⟨ih1, ih2⟩ := pj_preRoot_measurable hk hΦ hV j
    obtain ⟨hp1, hp2⟩ := pj_post_measurable E 𝔪 𝔟 m g c k hk hΦ hV j ih1 ih2
    have h := pj_run_measurable E ρ g (1 / 𝔪) (k j)
      (pj_base_measurable m c k hk hΦ hV (le_refl (j + 1))) hp1 hp2 (k (j + 1) - k j)
    rw [Nat.add_sub_cancel' (hk (Nat.le_succ j))] at h
    simp only [stagePreRoot]
    exact h

end ProcessMeas

/-! ### The positive root at a join -/

section JoinRoot

variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The base matrix before the first join is the hopping matrix. -/
private theorem pj_stageBase_zero {Ω κ : Type*} (Y : ℝ) (c : StageCorr l Ω κ) (ω : Ω) :
    stageBase Y c ω 0 = hopping l := by
  ext x z
  simp [stageBase]

/-- The base matrices have real entries. -/
private theorem pj_stageBase_im {Ω κ : Type*} (Y : ℝ) (c : StageCorr l Ω κ) (ω : Ω) (j : ℕ)
    (x z : Site l) : (stageBase Y c ω j x z).im = 0 := by
  simp [stageBase, hopping, apply_ite Complex.im]

/-- A continuation step returns a positive root at its state. -/
private theorem pj_contStep_root {E γ ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ ν : Site l → ℂ}
    (h : contStep E γ ρ p ν₀ = some ν) : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν := by
  unfold contStep at h
  split_ifs at h with h'
  obtain rfl := Option.some.inj h
  exact h'.exists.choose_spec.1

/-- A step with base `H₀` returns a positive root for `H₀ + diag(Z)` at its state. -/
private theorem pj_baseStep_root {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν₀ ν : Site l → ℂ} (h : baseStep H0 E γ ρ p ν₀ = some ν) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν := by
  unfold baseStep at h
  split_ifs at h with h'
  obtain rfl := Option.some.inj h
  exact h'.exists.choose_spec.1

/-- The §13 root is a positive root at each node where it exists. -/
private theorem pj_rootPath_root {E γ ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} : ∀ (i : ℕ) {ν : Site l → ℂ}, rootPath E γ ρ m g ω i = some ν →
      IsPositiveRoot (respHam (gridX g γ i ω)) E (remVar γ (gridTime g i)) ν
  | 0, _, h => by
    have h' := pj_contStep_root h
    exact h'
  | i + 1, _, h => by
    rw [rootPath] at h
    obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.1 h
    have h' := pj_contStep_root h2
    exact h'

/-- A stage run after at least one step is a positive root at its node. -/
private theorem pj_baseRun_root {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ} {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} {k₀ : ℕ} {ν₀ : Option (Site l → ℂ)} (r : ℕ) {ν : Site l → ℂ}
    (h : baseRun H0 E γ ρ g ω k₀ ν₀ (r + 1) = some ν) :
    IsPositiveRoot (respHam' H0 (gridX g γ (k₀ + r + 1) ω)) E
      (remVar γ (gridTime g (k₀ + r + 1))) ν := by
  rw [baseRun] at h
  obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.1 h
  have h' := pj_baseStep_root h2
  exact h'

/-- The incoming root at join `j` is a positive root for the base `H₀^{(j)}` at node `k_j`. -/
private theorem pj_stagePreRoot_root {κ : Type*} {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {c : StageCorr l (GridSpace (Site l) n Ωs) κ} {k : ℕ → ℕ} (hk : StrictMono k)
    {ω : GridSpace (Site l) n Ωs} : ∀ (j : ℕ) {ν : Site l → ℂ},
      stagePreRoot E 𝔪 𝔟 ρ m g c k ω j = some ν →
      IsPositiveRoot (respHam' (stageBase m.im c ω j) (gridX g (1 / 𝔪) (k j) ω)) E
        (remVar (1 / 𝔪) (gridTime g (k j))) ν
  | 0, _, h => by
    rw [pj_stageBase_zero]
    exact pj_rootPath_root (k 0) h
  | j + 1, _, h => by
    obtain ⟨r, hr⟩ : ∃ r, k (j + 1) - k j = r + 1 :=
      ⟨k (j + 1) - k j - 1, by have := hk (Nat.lt_add_one j); omega⟩
    have hn : k j + r + 1 = k (j + 1) := by have := hk (Nat.lt_add_one j); omega
    simp only [stagePreRoot, hr] at h
    have := pj_baseRun_root r h
    rwa [hn] at this

/-- The root identity at a positive root of (4.2) for a base with real entries: the state (11.1)
has `β > 0` and `C⁻¹ = L − i`. -/
private theorem pj_baseData_root (H0 : Matrix (Site l) (Site l) ℂ)
    (hH0 : ∀ x z, (H0 x z).im = 0) (E γ Y : ℝ) (hγ : 0 < γ) (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ)
    (hν : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) :
    0 < (baseData H0 E γ Y p ν).β ∧
      (baseData H0 E γ Y p ν).C⁻¹ = (realL (baseData H0 E γ Y p ν)).map Complex.ofReal -
        Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
  classical
  set d := baseData H0 E γ Y p ν with hd
  set b := remVar γ p.2 with hb
  set P := fieldPencil (respHam' H0 p.1) E b ν with hP
  have hb0 : 0 < b := mul_pos hγ (Real.exp_pos _)
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hβ : d.β = Y ^ 2 * b := rfl
  have hβ0 : 0 < d.β := by rw [hβ]; positivity
  have hdν : ∀ x, d.ν x = ν x / (Y : ℂ) := fun x => rfl
  have hy : ∀ x, d.y x = (ν x).im / Y := fun x => by
    simp only [RespData.y, hdν, Complex.div_ofReal_im]
  have hy0 : ∀ x, 0 < d.y x := fun x => by rw [hy]; exact div_pos (hν.2.2 x) hY
  have hsy : ∀ x, Real.sqrt (d.y x) ≠ 0 := fun x => (Real.sqrt_pos.2 (hy0 x)).ne'
  have hG : d.G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  set M : Matrix (Site l) (Site l) ℂ := Matrix.of fun a z =>
    ((Y / d.β * (Real.sqrt (d.y a))⁻¹ * (Real.sqrt (d.y z))⁻¹ : ℝ) : ℂ) * P a z with hM
  have hC : d.C = diagonal (fun a => ((d.β * Y⁻¹ * Real.sqrt (d.y a) : ℝ) : ℂ)) * P⁻¹ *
      diagonal (fun a => ((Real.sqrt (d.y a) : ℝ) : ℂ)) := by
    ext a z
    simp only [RespData.C, hG, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hM' : M = diagonal (fun a => (((Real.sqrt (d.y a))⁻¹ : ℝ) : ℂ)) * P *
      diagonal (fun a => ((Y / d.β * (Real.sqrt (d.y a))⁻¹ : ℝ) : ℂ)) := by
    ext a z
    simp only [hM, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    push_cast
    ring
  have hCM : d.C * M = 1 := by
    have h1 : diagonal (fun a => ((Real.sqrt (d.y a) : ℝ) : ℂ)) *
        diagonal (fun a => (((Real.sqrt (d.y a))⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext a
      push_cast
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hsy a))
    rw [hC, hM']
    rw [show ∀ A B C D F G : Matrix (Site l) (Site l) ℂ,
        A * B * C * (D * F * G) = A * (B * (C * D) * F) * G by
          intros; simp only [Matrix.mul_assoc], h1, Matrix.mul_one, nonsing_inv_mul P hν.1,
      Matrix.mul_one, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    push_cast
    have h1' := Complex.ofReal_ne_zero.2 hβ0.ne'
    have h2' := Complex.ofReal_ne_zero.2 (hsy a)
    field_simp
  have hCinv : d.C⁻¹ = M := Matrix.inv_eq_right_inv hCM
  refine ⟨hβ0, ?_⟩
  have hLM : (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) = M := by
    ext x z
    apply Complex.ext
    · simp [realL, hCinv, Matrix.one_apply, apply_ite Complex.re]
    · simp only [realL, hCinv, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply,
        Complex.ofReal_im, Matrix.smul_apply, smul_eq_mul, Complex.mul_im, Matrix.one_apply, hM,
        Complex.ofReal_re, hP, fieldPencil, respHam', Matrix.add_apply, diagonal_apply]
      split_ifs with hxz
      · subst hxz
        simp only [Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.add_im]
        have hs : Real.sqrt (d.y x) * Real.sqrt (d.y x) = d.y x := Real.mul_self_sqrt (hy0 x).le
        have hνx := (hν.2.2 x).ne'
        rw [hH0, Complex.I_re, Complex.I_im]
        simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one, zero_sub]
        rw [mul_assoc (Y / d.β), ← mul_inv, hs, hy x, hβ]
        field_simp
      · simp [hH0]
  rw [hCinv, hLM]

end JoinRoot

section ProcessPins

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- the incoming state at join `j` is measurable for the past at `k_j`, for every adapted
correction family. -/
theorem stagePre_measurable (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (j : ℕ) :
    Measurable[gridPast (k j)] (fun ω => (stagePreRoot E 𝔪 𝔟 ρ m g c k ω j).isSome) ∧
    Measurable[gridPast (k j)] (fun ω => (stagePre E 𝔪 𝔟 ρ m g c k ω j).G) ∧
    Measurable[gridPast (k j)] (fun ω => (stagePre E 𝔪 𝔟 ρ m g c k ω j).ν) := by
  obtain ⟨h1, h2⟩ := pj_preRoot_measurable E 𝔪 𝔟 ρ m g c k hk hΦ hV j
  have h := pj_baseData_comp (mΩ := gridPast (k j)) E (1 / 𝔪) m.im (gridTime g (k j))
    (pj_base_measurable m c k hk hΦ hV (Nat.le_succ j)) (pj_gridX_measurable g (1 / 𝔪) le_rfl) h2
  exact ⟨h1, h⟩

/-- the corrected process at node `i` is measurable for the past at `i`. -/
theorem stageData_measurable (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (i : ℕ) :
    Measurable[gridPast i] (fun ω => (stageRoot E 𝔪 𝔟 ρ m g c k ω i).isSome) ∧
    Measurable[gridPast i] (fun ω => (stageData E 𝔪 𝔟 ρ m g c k ω i).G) ∧
    Measurable[gridPast i] (fun ω => (stageData E 𝔪 𝔟 ρ m g c k ω i).ν) := by
  have hX := pj_gridX_measurable (l := l) (Ωs := Ωs) g (1 / 𝔪) (le_refl i)
  by_cases hi : i < k 0
  · have hR : ∀ ω, stageRoot E 𝔪 𝔟 ρ m g c k ω i = rootPath E (1 / 𝔪) ρ m g ω i := fun ω => by
      simp only [stageRoot, hi, ↓reduceIte]
    have hD : ∀ ω, stageData E 𝔪 𝔟 ρ m g c k ω i =
        baseData (hopping l) E (1 / 𝔪) m.im (gridX g (1 / 𝔪) i ω, gridTime g i)
          ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) := fun ω => by
      simp only [stageData, hi, ↓reduceIte]
      rfl
    obtain ⟨h1, h2⟩ := rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g i
    have h := pj_baseData_comp E (1 / 𝔪) m.im (gridTime g i)
      (measurable_const (a := hopping l)) hX h2
    simp only [hR, hD]
    exact ⟨h1, h⟩
  · set J := lastJoin k i with hJdef
    have hJ : k J ≤ i := Nat.findGreatest_spec (P := fun j => k j ≤ i) (Nat.zero_le i)
      (not_lt.1 hi)
    obtain ⟨p1, p2⟩ := pj_preRoot_measurable E 𝔪 𝔟 ρ m g c k hk hΦ hV J
    obtain ⟨q1, q2⟩ := pj_post_measurable E 𝔪 𝔟 m g c k hk hΦ hV J p1 p2
    have hB := pj_base_measurable m c k hk hΦ hV (le_refl (J + 1))
    have hrun := pj_run_measurable E ρ g (1 / 𝔪) (k J) hB q1 q2 (i - k J)
    rw [Nat.add_sub_cancel' hJ] at hrun
    have hR : ∀ ω, stageRoot E 𝔪 𝔟 ρ m g c k ω i =
        baseRun (stageBase m.im c ω (J + 1)) E (1 / 𝔪) ρ g ω (k J)
          (stagePost E 𝔪 𝔟 m g c k ω J (stagePreRoot E 𝔪 𝔟 ρ m g c k ω J)) (i - k J) :=
      fun ω => by simp only [stageRoot, hi, ↓reduceIte, hJdef]
    have hD : ∀ ω, stageData E 𝔪 𝔟 ρ m g c k ω i =
        baseData (stageBase m.im c ω (J + 1)) E (1 / 𝔪) m.im (gridX g (1 / 𝔪) i ω, gridTime g i)
          ((stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0) := fun ω => by
      simp only [stageData, hi, ↓reduceIte, hJdef]
    obtain ⟨r1, r2⟩ := hrun
    have hB' := hB.mono (gridPast_mono hJ) le_rfl
    have h := pj_baseData_comp E (1 / 𝔪) m.im (gridTime g i) hB' hX r2
    simp only [hD, hR]
    exact ⟨r1, h⟩

/-- The incoming state at join `j` is the positive solution: on a successful incoming root,
`β > 0` and `C⁻¹ = L − i` (the base `H₀^{(j)}` has real entries and the root has `Im ν > 0`), the
hypothesis of `jump_rest` at the join. -/
theorem stagePre_root (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hpre : (stagePreRoot E 𝔪 𝔟 ρ m g c k ω j).isSome) :
    0 < (stagePre E 𝔪 𝔟 ρ m g c k ω j).β ∧
    (stagePre E 𝔪 𝔟 ρ m g c k ω j).C⁻¹ =
      (realL (stagePre E 𝔪 𝔟 ρ m g c k ω j)).map Complex.ofReal -
        Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hpre
  have hroot := pj_stagePreRoot_root (𝔟 := 𝔟) (ρ := ρ) (c := c) hk j hν
  have hpre' : stagePre E 𝔪 𝔟 ρ m g c k ω j = baseData (stageBase m.im c ω j) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) (k j) ω, gridTime g (k j)) ν := by
    simp only [stagePre, stagePreOf, hν, Option.getD_some]
  rw [hpre']
  exact pj_baseData_root _ (pj_stageBase_im m.im c ω j) E (1 / 𝔪) m.im (one_div_pos.2 h𝔪) hY _ ν
    hroot

end ProcessPins

end Anderson2D.Stage
