module

public import AndersonEdge.Removal.TileLaw
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Images of a bounded joint density

The density of a joint law of labels and field after one-to-one maps of the field with small log
Jacobian, §46.2 [sub:exposure-2]: joint measurability in the parameters, a bound at every point, and
dependence on the core only.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The uniform law on `[-1, 1]`. -/
def jitter : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1) 1)

/-- The uniform law on the cube `[-1, 1]^J` (§46.1). -/
def cubeLaw (J : Type*) [Fintype J] : Measure (J → ℝ) := Measure.pi fun _ => jitter

/-- The uniform law on the cube is a probability law. -/
theorem cubeLaw_isProbability (J : Type*) [Fintype J] : IsProbabilityMeasure (cubeLaw J) := by
  have : IsProbabilityMeasure jitter := ⟨by
    rw [jitter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  unfold cubeLaw
  infer_instance

attribute [instance] cubeLaw_isProbability

/-- A family of maps of the field with parameters `k ∈ adm` and labels `ℓ`: on the domain `Dom` they
are one-to-one and change the Gaussian law with density `exp j`, `|j| ≤ κ`; domain, map and log
Jacobian depend on the coordinates in `C` only, and the other coordinates are fixed. -/
structure SmallMaps {P : ℕ} {K L : Type*} [MeasurableSpace K] [MeasurableSpace L] (κ : ℝ)
    (C : Set (Fin P × Fin P)) (adm : Set K) (Dom : Set (L × TileField P))
    (T : K → L × TileField P → TileField P) (j : K → L × TileField P → ℝ) : Prop where
  /-- The admissible parameters. -/
  meas_adm : MeasurableSet adm
  /-- The domain is measurable. -/
  meas_dom : MeasurableSet Dom
  /-- The maps are jointly measurable. -/
  meas_map : Measurable fun w : K × (L × TileField P) => T w.1 w.2
  /-- The log Jacobians are jointly measurable. -/
  meas_jac : Measurable fun w : K × (L × TileField P) => j w.1 w.2
  /-- The log Jacobians are small. -/
  small : ∀ k ∈ adm, ∀ w ∈ Dom, |j k w| ≤ κ
  /-- The maps are one-to-one at fixed parameters and labels. -/
  inj : ∀ k ∈ adm, ∀ ℓ, Set.InjOn (fun x => T k (ℓ, x)) {x | (ℓ, x) ∈ Dom}
  /-- The change of the Gaussian law. -/
  density : ∀ k ∈ adm, ∀ ℓ, ∀ A ⊆ {x | (ℓ, x) ∈ Dom}, MeasurableSet A →
    tileGauss P ((fun x => T k (ℓ, x)) '' A) =
      ∫⁻ x in A, ENNReal.ofReal (Real.exp (j k (ℓ, x))) ∂tileGauss P
  /-- Coordinates outside `C` are fixed. -/
  fixed : ∀ k w, ∀ i ∉ C, T k w i = w.2 i
  /-- Domain, map and log Jacobian depend on the coordinates in `C` only. -/
  core : ∀ ℓ x x', (∀ i ∈ C, x i = x' i) → ((ℓ, x) ∈ Dom ↔ (ℓ, x') ∈ Dom) ∧
    ∀ k, j k (ℓ, x) = j k (ℓ, x') ∧ ∀ i ∈ C, T k (ℓ, x) i = T k (ℓ, x') i

/-- The product Gaussian law on a square is a probability law. -/
private theorem image_tileGauss_prob (P : ℕ) : IsProbabilityMeasure (tileGauss P) := by
  unfold tileGauss
  infer_instance

/-- Change of variables for a map known through the measures of the images of the subsets of `D`. -/
private theorem image_setLIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → α}
    (hf : Measurable f) {D : Set α} (hD : MeasurableSet D) {g φ : α → ℝ≥0∞} (hg : Measurable g)
    (hφ : Measurable φ) (h : ∀ A ⊆ D, MeasurableSet A → μ (f '' A) = ∫⁻ x in A, g x ∂μ) :
    ∫⁻ y in f '' D, φ y ∂μ = ∫⁻ x in D, g x * φ (f x) ∂μ := by
  have key : μ.restrict (f '' D) = ((μ.restrict D).withDensity g).map f := by
    ext B hB
    rw [Measure.restrict_apply hB, Measure.map_apply hf hB, withDensity_apply _ (hf hB),
      Measure.restrict_restrict (hf hB), Set.inter_comm B, ← Set.image_inter_preimage,
      h _ Set.inter_subset_left (hD.inter (hf hB)), Set.inter_comm]
  have hφf : Measurable fun x => φ (f x) := hφ.comp hf
  rw [key, lintegral_map hφ hf, lintegral_withDensity_eq_lintegral_mul _ hg hφf]
  rfl

/-- The standard Gaussian law translated by `a`. -/
private theorem image_gauss_shift (a : ℝ) : ProbabilityTheory.gaussianReal a 1 =
    (ProbabilityTheory.gaussianReal 0 1).withDensity
      fun u => ENNReal.ofReal (Real.exp (a * u - a ^ 2 / 2)) := by
  open ProbabilityTheory in
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext u
  simp only [Pi.mul_apply, ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc (_)⁻¹, ← Real.exp_add]
  congr 3
  simp
  ring

/-- The product standard Gaussian law translated by the vector `v`. -/
private theorem image_gauss_translate {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (Measure.pi fun _ : ι => ProbabilityTheory.gaussianReal 0 1).map (fun x => x + v) =
      (Measure.pi fun _ : ι => ProbabilityTheory.gaussianReal 0 1).withDensity
        fun x => ENNReal.ofReal (Real.exp (∑ i, (v i * x i - v i ^ 2 / 2))) := by
  open ProbabilityTheory in
  have h1 : (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x => x + v) =
      Measure.pi fun i : ι => gaussianReal (v i) 1 := by
    have := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1)
      (f := fun i (u : ℝ) => u + v i) (fun i => by fun_prop)
    simp only [gaussianReal_map_add_const, zero_add] at this
    exact this
  rw [h1]
  refine Measure.pi_eq fun B hB => ?_
  set g : ι → ℝ → ℝ≥0∞ := fun i =>
    (B i).indicator fun u => ENNReal.ofReal (Real.exp (v i * u - v i ^ 2 / 2)) with hgdef
  have hg : ∀ i, Measurable (g i) := fun i => Measurable.indicator (by fun_prop) (hB i)
  have hrw : (Set.univ.pi B).indicator
      (fun x => ENNReal.ofReal (Real.exp (∑ i, (v i * x i - v i ^ 2 / 2)))) =
      fun x => ∏ i, g i (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi B
    · have hx' : ∀ i, x i ∈ B i := fun i => hx i (Set.mem_univ i)
      rw [Set.indicator_of_mem hx, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun i _ => Real.exp_nonneg _]
      exact Finset.prod_congr rfl fun i _ => by simp [hgdef, hx' i]
    · obtain ⟨i, hi⟩ : ∃ i, x i ∉ B i := by simpa [Set.mem_pi] using hx
      rw [Set.indicator_of_notMem hx, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hgdef, hi])]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hB),
    ← lintegral_indicator (MeasurableSet.univ_pi hB), hrw]
  have := ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun
    (μ := Measure.pi fun _ : ι => gaussianReal 0 1) Finset.univ (fun i (x : ι → ℝ) => g i (x i))
    (ProbabilityTheory.iIndepFun_pi (X := g) fun i => (hg i).aemeasurable)
    (fun i => (hg i).comp (measurable_pi_apply i))
  rw [this]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).lintegral_comp (hg i), hgdef,
    lintegral_indicator (hB i), image_gauss_shift (v i), withDensity_apply _ (hB i)]

/-- On a coordinate of one of maps on disjoint sets of coordinates, the joint map is that map. -/
private theorem image_joint_mem {P : ℕ} {K L J : Type*} (S : J → Set (Fin P × Fin P))
    (hS : ∀ a b, a ≠ b → Disjoint (S a) (S b)) (T : J → K → L × TileField P → TileField P)
    (hfix : ∀ a k w, ∀ i ∉ S a, T a k w i = w.2 i) (F : Finset J) (k : J → K)
    (w : L × TileField P) {a : J} (ha : a ∈ F) {i : Fin P × Fin P} (hi : i ∈ S a) :
    w.2 i + ∑ b ∈ F, (T b (k b) w i - w.2 i) = T a (k a) w i := by
  rw [Finset.sum_eq_single_of_mem a ha]
  · ring
  · intro b _ hb
    rw [hfix b _ _ i (Set.disjoint_left.1 (hS a b hb.symm) hi), sub_self]

/-- Off the coordinates of the maps, the joint map is the identity. -/
private theorem image_joint_notMem {P : ℕ} {K L J : Type*} (S : J → Set (Fin P × Fin P))
    (T : J → K → L × TileField P → TileField P)
    (hfix : ∀ a k w, ∀ i ∉ S a, T a k w i = w.2 i) (F : Finset J) (k : J → K)
    (w : L × TileField P) {i : Fin P × Fin P} (hi : ∀ a ∈ F, i ∉ S a) :
    w.2 i + ∑ b ∈ F, (T b (k b) w i - w.2 i) = w.2 i := by
  rw [Finset.sum_eq_zero, add_zero]
  intro b hb
  rw [hfix b _ _ i (hi b hb), sub_self]

variable {P : ℕ} {K L : Type} [MeasurableSpace K] [StandardBorelSpace K] [MeasurableSpace L]
  [StandardBorelSpace L] {κ : ℝ} {C : Set (Fin P × Fin P)} {adm : Set K}
  {Dom : Set (L × TileField P)} {T : K → L × TileField P → TileField P}
  {j : K → L × TileField P → ℝ}

/-- The image of a joint law with density at most `Λ₀`, carried by the domain, has at every
admissible parameter a density at most `e^κ Λ₀` relative to the same prior. The density is defined
at every point, is jointly measurable, and depends on the core only when the first one does. Its
value at an image point is the density of the first law times the inverse Jacobian. -/
theorem image_density (h : SmallMaps κ C adm Dom T j) (π : Measure L) [IsProbabilityMeasure π]
    {Λ₀ : ℝ} (hΛ : 0 ≤ Λ₀) (q : L × TileField P → ℝ≥0∞) (hq : Measurable q)
    (hqΛ : ∀ w, q w ≤ ENNReal.ofReal Λ₀) (hqD : ∀ w ∉ Dom, q w = 0)
    (hqC : ∀ ℓ x x', (∀ i ∈ C, x i = x' i) → q (ℓ, x) = q (ℓ, x')) :
    ∃ q' : K × (L × TileField P) → ℝ≥0∞, Measurable q' ∧
      (∀ w, q' w ≤ ENNReal.ofReal (Real.exp κ * Λ₀)) ∧
      (∀ k ℓ x x', (∀ i ∈ C, x i = x' i) → q' (k, ℓ, x) = q' (k, ℓ, x')) ∧
      (∀ k ∈ adm, ∀ w ∈ Dom,
        q' (k, w.1, T k w) = q w * ENNReal.ofReal (Real.exp (-j k w))) ∧
      (∀ k ∈ adm, ∀ ℓ z, (∀ x, (ℓ, x) ∈ Dom → T k (ℓ, x) ≠ z) → q' (k, ℓ, z) = 0) ∧
      ∀ k ∈ adm, ((π.prod (tileGauss P)).withDensity q).map (fun w => (w.1, T k w)) =
        (π.prod (tileGauss P)).withDensity fun w => q' (k, w) := by
  classical
  have := image_tileGauss_prob P
  -- The admissible triples, on which `(k, ℓ, x) ↦ (k, ℓ, T)` is a measurable embedding.
  set S : Set (K × (L × TileField P)) := adm ×ˢ Dom with hS
  have mS : MeasurableSet S := h.meas_adm.prod h.meas_dom
  have := mS.standardBorel
  set Φ : S → K × (L × TileField P) := fun s => (s.val.1, s.val.2.1, T s.val.1 s.val.2) with hΦ
  have mΦ : Measurable Φ := by
    refine (measurable_fst.comp measurable_subtypeVal).prodMk ?_
    refine (measurable_fst.comp (measurable_snd.comp measurable_subtypeVal)).prodMk ?_
    exact h.meas_map.comp measurable_subtypeVal
  have iΦ : Function.Injective Φ := by
    rintro ⟨⟨k, ℓ, x⟩, hk, hx⟩ ⟨⟨k', ℓ', x'⟩, hk', hx'⟩ e
    simp only [hΦ, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    obtain rfl : x = x' := h.inj k hk ℓ hx hx' e
    rfl
  have emb : MeasurableEmbedding Φ := mΦ.measurableEmbedding iΦ
  set g : S → ℝ≥0∞ := fun s => q s.val.2 * ENNReal.ofReal (Real.exp (-j s.val.1 s.val.2)) with hg
  have mg : Measurable g := by
    refine (hq.comp (measurable_snd.comp measurable_subtypeVal)).mul ?_
    exact (Real.measurable_exp.comp (h.meas_jac.comp measurable_subtypeVal).neg).ennreal_ofReal
  set q' : K × (L × TileField P) → ℝ≥0∞ := Function.extend Φ g fun _ => 0 with hq'
  have mq' : Measurable q' := emb.measurable_extend mg measurable_const
  have value : ∀ k ∈ adm, ∀ w ∈ Dom,
      q' (k, w.1, T k w) = q w * ENNReal.ofReal (Real.exp (-j k w)) := fun k hk w hw =>
    iΦ.extend_apply g (fun _ => 0) ⟨(k, w), hk, hw⟩
  have off : ∀ w, (¬ ∃ s, Φ s = w) → q' w = 0 := fun w hw =>
    Function.extend_apply' g (fun _ => 0) w hw
  have offT : ∀ k ∈ adm, ∀ ℓ z, (∀ x, (ℓ, x) ∈ Dom → T k (ℓ, x) ≠ z) → q' (k, ℓ, z) = 0 := by
    intro k _ ℓ z hz
    refine off _ ?_
    rintro ⟨⟨⟨k₀, ℓ₀, x₀⟩, _, hx₀⟩, e⟩
    simp only [hΦ, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    exact hz x₀ hx₀ e
  have transport : ∀ k ℓ (x x' : TileField P), (∀ i ∈ C, x i = x' i) →
      (∃ s, Φ s = (k, ℓ, x)) → q' (k, ℓ, x') = q' (k, ℓ, x) := by
    rintro k ℓ x x' hxx ⟨⟨⟨k₀, ℓ₀, x₀⟩, hk, hx₀⟩, e⟩
    simp only [hΦ, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    -- The preimage of `x'`: that of `x` on the core, `x'` itself off the core.
    set x₁ : TileField P := fun i => if i ∈ C then x₀ i else x' i with hx₁
    have agree : ∀ i ∈ C, x₀ i = x₁ i := fun i hi => by simp [hx₁, hi]
    have hc := h.core ℓ₀ x₀ x₁ agree
    have hx₁D : (ℓ₀, x₁) ∈ Dom := hc.1.1 hx₀
    have hT : T k₀ (ℓ₀, x₁) = x' := by
      funext i
      by_cases hi : i ∈ C
      · rw [← (hc.2 k₀).2 i hi]
        exact hxx i hi
      · rw [h.fixed k₀ (ℓ₀, x₁) i hi]
        simp [hx₁, hi]
    have e1 : q' (k₀, ℓ₀, x') = q (ℓ₀, x₁) * ENNReal.ofReal (Real.exp (-j k₀ (ℓ₀, x₁))) := by
      rw [← hT]
      exact value k₀ hk (ℓ₀, x₁) hx₁D
    rw [e1, value k₀ hk (ℓ₀, x₀) hx₀, hqC ℓ₀ x₀ x₁ agree, (hc.2 k₀).1]
  refine ⟨q', mq', fun w => ?_, fun k ℓ x x' hxx => ?_, value, offT, fun k hk => ?_⟩
  · by_cases hw : ∃ s, Φ s = w
    · obtain ⟨⟨⟨k, v⟩, hk, hv⟩, rfl⟩ := hw
      rw [hq', iΦ.extend_apply]
      simp only [hg]
      rw [mul_comm (Real.exp κ), ENNReal.ofReal_mul hΛ]
      exact mul_le_mul' (hqΛ v) (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 ((neg_le_abs _).trans (h.small k hk v hv))))
    · rw [off w hw]
      exact zero_le
  · by_cases hx : ∃ s, Φ s = (k, ℓ, x)
    · exact (transport k ℓ x x' hxx hx).symm
    by_cases hx' : ∃ s, Φ s = (k, ℓ, x')
    · exact transport k ℓ x' x (fun i hi => (hxx i hi).symm) hx'
    rw [off _ hx, off _ hx']
  · have mT : Measurable fun w : L × TileField P => (w.1, T k w) :=
      measurable_fst.prodMk (h.meas_map.comp measurable_prodMk_left)
    have mqk : Measurable fun w : L × TileField P => q' (k, w) := mq'.comp measurable_prodMk_left
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    have mφT : Measurable fun w : L × TileField P => φ (w.1, T k w) := hφ.comp mT
    have m1 : Measurable fun w : L × TileField P => q w * φ (w.1, T k w) := hq.mul mφT
    have m2 : Measurable fun w : L × TileField P => q' (k, w) * φ w := mqk.mul hφ
    rw [lintegral_map hφ mT, lintegral_withDensity_eq_lintegral_mul _ hq mφT,
      lintegral_withDensity_eq_lintegral_mul _ mqk hφ]
    simp only [Pi.mul_apply]
    rw [lintegral_prod _ m1.aemeasurable, lintegral_prod _ m2.aemeasurable]
    refine lintegral_congr fun ℓ => ?_
    set D : Set (TileField P) := {x | (ℓ, x) ∈ Dom} with hD
    have mD : MeasurableSet D := h.meas_dom.preimage measurable_prodMk_left
    set f : TileField P → TileField P := fun x => T k (ℓ, x) with hf
    have mf : Measurable f := h.meas_map.comp (measurable_const.prodMk measurable_prodMk_left)
    have left : ∫⁻ x, q (ℓ, x) * φ (ℓ, f x) ∂tileGauss P =
        ∫⁻ x in D, q (ℓ, x) * φ (ℓ, f x) ∂tileGauss P := by
      refine (setLIntegral_eq_of_support_subset fun x hx => ?_).symm
      by_contra hxD
      refine hx ?_
      change q (ℓ, x) * φ (ℓ, f x) = 0
      rw [hqD (ℓ, x) hxD, zero_mul]
    have right : ∫⁻ z, q' (k, ℓ, z) * φ (ℓ, z) ∂tileGauss P =
        ∫⁻ z in f '' D, q' (k, ℓ, z) * φ (ℓ, z) ∂tileGauss P := by
      refine (setLIntegral_eq_of_support_subset fun z hz => ?_).symm
      by_contra hzD
      refine hz ?_
      change q' (k, ℓ, z) * φ (ℓ, z) = 0
      rw [offT k hk ℓ z fun x hx e => hzD ⟨x, hx, e⟩, zero_mul]
    have me : Measurable fun x => ENNReal.ofReal (Real.exp (j k (ℓ, x))) :=
      (Real.measurable_exp.comp (h.meas_jac.comp
        (measurable_const.prodMk measurable_prodMk_left))).ennreal_ofReal
    have mψ : Measurable fun z => q' (k, ℓ, z) * φ (ℓ, z) :=
      (mqk.comp measurable_prodMk_left).mul (hφ.comp measurable_prodMk_left)
    change ∫⁻ x, q (ℓ, x) * φ (ℓ, f x) ∂tileGauss P = ∫⁻ z, q' (k, ℓ, z) * φ (ℓ, z) ∂tileGauss P
    rw [left, right, image_setLIntegral (tileGauss P) mf mD me mψ (h.density k hk ℓ)]
    refine setLIntegral_congr_fun mD fun x hx => ?_
    have hv : q' (k, ℓ, f x) = q (ℓ, x) * ENNReal.ofReal (Real.exp (-j k (ℓ, x))) :=
      value k hk (ℓ, x) hx
    have one : ENNReal.ofReal (Real.exp (j k (ℓ, x))) *
        ENNReal.ofReal (Real.exp (-j k (ℓ, x))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, ENNReal.ofReal_one]
    calc q (ℓ, x) * φ (ℓ, f x)
        = (ENNReal.ofReal (Real.exp (j k (ℓ, x))) * ENNReal.ofReal (Real.exp (-j k (ℓ, x)))) *
            (q (ℓ, x) * φ (ℓ, f x)) := by rw [one, one_mul]
      _ = ENNReal.ofReal (Real.exp (j k (ℓ, x))) * (q' (k, ℓ, f x) * φ (ℓ, f x)) := by
          rw [hv]
          ring

/-- Maps on disjoint sets of coordinates act independently: the joint map is again a family of small
maps, with the sum of the bounds of the log Jacobians. -/
theorem smallMaps_disjoint {J : Type} [Fintype J] (κ : J → ℝ) (S : J → Set (Fin P × Fin P))
    (hS : ∀ a b, a ≠ b → Disjoint (S a) (S b)) (adm : J → Set K) (Dom : J → Set (L × TileField P))
    (T : J → K → L × TileField P → TileField P) (j : J → K → L × TileField P → ℝ)
    (h : ∀ a, SmallMaps (κ a) (S a) (adm a) (Dom a) (T a) (j a)) :
    SmallMaps (∑ a, κ a) (⋃ a, S a) {k : J → K | ∀ a, k a ∈ adm a} (⋂ a, Dom a)
      (fun k w i => w.2 i + ∑ a, (T a (k a) w i - w.2 i)) (fun k w => ∑ a, j a (k a) w) := by
  classical
  have hfix : ∀ a k w, ∀ i ∉ S a, T a k w i = w.2 i := fun a => (h a).fixed
  -- Measurability of the joint map of a subfamily, at fixed parameters and labels.
  have mF : ∀ (F : Finset J) (k : J → K) (ℓ : L), Measurable fun (x : TileField P) i =>
      x i + ∑ a ∈ F, (T a (k a) (ℓ, x) i - x i) := fun F k ℓ => by
    refine Measurable.of_eval fun i => (measurable_pi_apply i).add ?_
    refine Finset.measurable_sum F fun a _ => (Measurable.sub ?_ (measurable_pi_apply i))
    exact (measurable_pi_apply i).comp
      ((h a).meas_map.comp (measurable_const.prodMk measurable_prodMk_left))
  -- It is one-to-one on the common domain.
  have iF : ∀ (F : Finset J) (k : J → K), (∀ a, k a ∈ adm a) → ∀ ℓ : L,
      Set.InjOn (fun (x : TileField P) i => x i + ∑ a ∈ F, (T a (k a) (ℓ, x) i - x i))
        {x | ∀ a ∈ F, (ℓ, x) ∈ Dom a} := by
    intro F k hk ℓ x hx x' hx' e
    funext i
    by_cases hi : ∃ a ∈ F, i ∈ S a
    · obtain ⟨a, ha, hia⟩ := hi
      set x'' : TileField P := fun i => if i ∈ S a then x' i else x i with hx''
      have agree : ∀ i ∈ S a, x' i = x'' i := fun i hi => by simp [hx'', hi]
      have hc := (h a).core ℓ x' x'' agree
      have hx''D : (ℓ, x'') ∈ Dom a := hc.1.1 (hx' a ha)
      have eT : T a (k a) (ℓ, x'') = T a (k a) (ℓ, x) := by
        funext m
        by_cases hm : m ∈ S a
        · rw [← (hc.2 (k a)).2 m hm, ← image_joint_mem S hS T hfix F k (ℓ, x') ha hm,
            ← image_joint_mem S hS T hfix F k (ℓ, x) ha hm]
          exact (congrFun e m).symm
        · rw [hfix a (k a) (ℓ, x'') m hm, hfix a (k a) (ℓ, x) m hm]
          simp [hx'', hm]
      have := congrFun ((h a).inj (k a) (hk a) ℓ hx''D (hx a ha) eT) i
      simpa [hx'', hia] using this.symm
    · have hi' : ∀ a ∈ F, i ∉ S a := fun a ha hia => hi ⟨a, ha, hia⟩
      have e1 : x i + ∑ a ∈ F, (T a (k a) (ℓ, x) i - x i) =
          x' i + ∑ a ∈ F, (T a (k a) (ℓ, x') i - x' i) := congrFun e i
      rwa [image_joint_notMem S T hfix F k (ℓ, x) hi',
        image_joint_notMem S T hfix F k (ℓ, x') hi'] at e1
  -- The change of the Gaussian law, by induction over the maps.
  have dF : ∀ (k : J → K), (∀ a, k a ∈ adm a) → ∀ (ℓ : L) (F : Finset J) (A : Set (TileField P)),
      (∀ x ∈ A, ∀ a ∈ F, (ℓ, x) ∈ Dom a) → MeasurableSet A →
      tileGauss P ((fun x i => x i + ∑ a ∈ F, (T a (k a) (ℓ, x) i - x i)) '' A) =
        ∫⁻ x in A, ENNReal.ofReal (Real.exp (∑ a ∈ F, j a (k a) (ℓ, x))) ∂tileGauss P := by
    intro k hk ℓ F
    induction F using Finset.induction_on with
    | empty =>
      intro A _ _
      simp
    | insert a F ha ih =>
      intro A hA mA
      set f : TileField P → TileField P :=
        fun x i => x i + ∑ b ∈ F, (T b (k b) (ℓ, x) i - x i) with hf
      have hAF : ∀ x ∈ A, ∀ b ∈ F, (ℓ, x) ∈ Dom b := fun x hx b hb =>
        hA x hx b (Finset.mem_insert_of_mem hb)
      have off : ∀ i ∈ S a, ∀ b ∈ F, i ∉ S b := fun i hi b hb =>
        Set.disjoint_left.1 (hS a b fun e => ha (e ▸ hb)) hi
      have agree : ∀ x, ∀ i ∈ S a, x i = f x i := fun x i hi =>
        (image_joint_notMem S T hfix F k (ℓ, x) (off i hi)).symm
      have comp : ∀ x, (fun i => x i + ∑ b ∈ insert a F, (T b (k b) (ℓ, x) i - x i)) =
          T a (k a) (ℓ, f x) := fun x => by
        funext i
        rw [Finset.sum_insert ha]
        by_cases hi : i ∈ S a
        · have e1 := image_joint_notMem S T hfix F k (ℓ, x) (off i hi)
          have e2 := (((h a).core ℓ x (f x) (agree x)).2 (k a)).2 i hi
          rw [← e2]
          dsimp only at e1 ⊢
          linarith
        · rw [hfix a (k a) (ℓ, x) i hi, hfix a (k a) (ℓ, f x) i hi]
          simp [hf]
      have himg : (fun x i => x i + ∑ b ∈ insert a F, (T b (k b) (ℓ, x) i - x i)) '' A =
          (fun y => T a (k a) (ℓ, y)) '' (f '' A) := by
        rw [Set.image_image]
        exact Set.image_congr fun x _ => comp x
      have mfA : MeasurableSet (f '' A) :=
        mA.image_of_measurable_injOn (mF F k ℓ)
          ((iF F k hk ℓ).mono (show A ⊆ {x | ∀ b ∈ F, (ℓ, x) ∈ Dom b} from hAF))
      have sub : f '' A ⊆ {y | (ℓ, y) ∈ Dom a} := by
        rintro _ ⟨x, hx, rfl⟩
        exact ((h a).core ℓ x (f x) (agree x)).1.1 (hA x hx a (Finset.mem_insert_self _ _))
      have me : Measurable fun x => ENNReal.ofReal (Real.exp (∑ b ∈ F, j b (k b) (ℓ, x))) :=
        (Real.measurable_exp.comp (Finset.measurable_sum F fun b _ =>
          (h b).meas_jac.comp (measurable_const.prodMk measurable_prodMk_left))).ennreal_ofReal
      have ma : Measurable fun y => ENNReal.ofReal (Real.exp (j a (k a) (ℓ, y))) :=
        (Real.measurable_exp.comp ((h a).meas_jac.comp
          (measurable_const.prodMk measurable_prodMk_left))).ennreal_ofReal
      rw [himg, (h a).density (k a) (hk a) ℓ _ sub mfA,
        image_setLIntegral (tileGauss P) (mF F k ℓ) mA me ma fun B hB mB =>
          ih B (fun x hx => hAF x (hB hx)) mB]
      refine setLIntegral_congr_fun mA fun x _ => ?_
      have hj : j a (k a) (ℓ, f x) = j a (k a) (ℓ, x) :=
        (((h a).core ℓ x (f x) (agree x)).2 (k a)).1.symm
      change _ * ENNReal.ofReal (Real.exp (j a (k a) (ℓ, f x))) = _
      rw [hj, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, Finset.sum_insert ha,
        add_comm]
  refine
    { meas_adm := ?_
      meas_dom := MeasurableSet.iInter fun a => (h a).meas_dom
      meas_map := ?_
      meas_jac := ?_
      small := fun k hk w hw => ?_
      inj := fun k hk ℓ => ?_
      density := fun k hk ℓ A hA mA => ?_
      fixed := fun k w i hi => ?_
      core := fun ℓ x x' hxx => ?_ }
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => (h a).meas_adm.preimage (measurable_pi_apply a)
  · refine Measurable.of_eval fun i => ?_
    have mi : Measurable fun w : (J → K) × (L × TileField P) => w.2.2 i :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
    refine mi.add (Finset.measurable_sum _ fun a _ => Measurable.sub ?_ mi)
    have ma : Measurable fun w : (J → K) × (L × TileField P) => (w.1 a, w.2) :=
      ((measurable_pi_apply a).comp measurable_fst).prodMk measurable_snd
    have mT : Measurable fun w : (J → K) × (L × TileField P) => T a (w.1 a) w.2 :=
      (h a).meas_map.comp ma
    exact (measurable_pi_apply i).comp mT
  · refine Finset.measurable_sum _ fun a _ => ?_
    have ma : Measurable fun w : (J → K) × (L × TileField P) => (w.1 a, w.2) :=
      ((measurable_pi_apply a).comp measurable_fst).prodMk measurable_snd
    exact (h a).meas_jac.comp ma
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
      (h a).small (k a) (hk a) w (Set.mem_iInter.1 hw a))
  · exact (iF Finset.univ k hk ℓ).mono (show {x | (ℓ, x) ∈ ⋂ a, Dom a} ⊆
      {x | ∀ a ∈ Finset.univ, (ℓ, x) ∈ Dom a} from fun x hx a _ => Set.mem_iInter.1 hx a)
  · exact dF k hk ℓ Finset.univ A (fun x hx a _ => Set.mem_iInter.1 (hA hx) a) mA
  · exact image_joint_notMem S T hfix Finset.univ k w fun a _ ha =>
      hi (Set.mem_iUnion.2 ⟨a, ha⟩)
  · have ha : ∀ a, ∀ i ∈ S a, x i = x' i := fun a i hi => hxx i (Set.mem_iUnion.2 ⟨a, hi⟩)
    refine ⟨?_, fun k => ⟨?_, fun i hi => ?_⟩⟩
    · simp only [Set.mem_iInter]
      exact forall_congr' fun a => ((h a).core ℓ x x' (ha a)).1
    · exact Finset.sum_congr rfl fun a _ => (((h a).core ℓ x x' (ha a)).2 (k a)).1
    · obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hi
      exact (image_joint_mem S hS T hfix _ k (ℓ, x) (Finset.mem_univ b) hb).trans
        ((((h b).core ℓ x x' (ha b)).2 (k b)).2 i hb |>.trans
          (image_joint_mem S hS T hfix _ k (ℓ, x') (Finset.mem_univ b) hb).symm)

/-- The translation of finitely many coordinates by `√M y`, on `|x_i| < 2 u²`, end of §29.3
[sub:map-3]. -/
theorem smallMaps_translation {J : Type} [Fintype J] (pos : J → Fin P × Fin P)
    (hpos : Function.Injective pos) {M w u : ℝ} (hM : 0 ≤ M) (hw : 0 ≤ w) (hu : 0 ≤ u) :
    SmallMaps (L := L)
      (Fintype.card J * (Real.sqrt M * w * (2 * u ^ 2) + (Real.sqrt M * w) ^ 2 / 2))
      (Set.range pos) {k : J → ℝ | ∀ a, |k a| ≤ w} {x | ∀ a, |x.2 (pos a)| < 2 * u ^ 2}
      (fun k x => x.2 + ∑ a, Pi.single (pos a) (Real.sqrt M * k a))
      (fun k x => ∑ a, (-(Real.sqrt M * k a * x.2 (pos a)) - (Real.sqrt M * k a) ^ 2 / 2)) := by
  classical
  refine
    { meas_adm := ?_
      meas_dom := ?_
      meas_map := ?_
      meas_jac := by fun_prop
      small := fun k hk x hx => ?_
      inj := fun k _ ℓ x _ x' _ e => add_right_cancel e
      density := fun k _ ℓ A _ mA => ?_
      fixed := fun k x i hi => ?_
      core := fun ℓ x x' hxx => ?_ }
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a =>
      measurableSet_le (measurable_pi_apply a).norm measurable_const
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => measurableSet_lt
      ((measurable_pi_apply (pos a)).comp measurable_snd).norm measurable_const
  · refine Measurable.of_eval fun i => ?_
    simp only [Pi.add_apply, Finset.sum_apply]
    refine Measurable.add (by fun_prop) (Finset.measurable_sum _ fun a _ => ?_)
    by_cases hi : i = pos a
    · subst hi
      simp only [Pi.single_eq_same]
      fun_prop
    · simp only [Pi.single_eq_of_ne hi]
      exact measurable_const
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ => Real.sqrt M * w * (2 * u ^ 2) + (Real.sqrt M * w) ^ 2 / 2)
      fun a _ => ?_).trans_eq ?_)
    · have hc : |Real.sqrt M * k a| ≤ Real.sqrt M * w := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg M)]
        exact mul_le_mul_of_nonneg_left (hk a) (Real.sqrt_nonneg M)
      have h1 : |Real.sqrt M * k a * x.2 (pos a)| ≤ Real.sqrt M * w * (2 * u ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul hc (hx a).le (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg M) hw)
      have h2 : (Real.sqrt M * k a) ^ 2 ≤ (Real.sqrt M * w) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (show 0 ≤ (Real.sqrt M * k a) ^ 2 / 2 by positivity)]
      linarith
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · set v : TileField P := ∑ a, Pi.single (pos a) (Real.sqrt M * k a) with hv
    have v1 : ∀ a, v (pos a) = Real.sqrt M * k a := fun a => by
      rw [hv, Finset.sum_apply, Finset.sum_eq_single a]
      · simp
      · exact fun b _ hb => Pi.single_eq_of_ne (hpos.ne hb.symm) _
      · simp
    have v0 : ∀ i ∉ Set.range pos, v i = 0 := fun i hi => by
      rw [hv, Finset.sum_apply]
      exact Finset.sum_eq_zero fun a _ => Pi.single_eq_of_ne (fun e => hi ⟨a, e.symm⟩) _
    change tileGauss P ((fun x => x + v) '' A) = _
    have mv : Measurable fun x : TileField P => x + -v := by fun_prop
    rw [Set.image_add_right, ← Measure.map_apply mv mA]
    unfold tileGauss
    rw [image_gauss_translate, withDensity_apply _ mA]
    refine setLIntegral_congr_fun mA fun x _ => ?_
    dsimp only
    congr 2
    symm
    refine Fintype.sum_of_injective pos hpos _ _ (fun i hi => ?_) fun a => ?_
    · simp [v0 i hi]
    · rw [Pi.neg_apply, v1 a]
      ring
  · change x.2 i + (∑ a, Pi.single (pos a) (Real.sqrt M * k a) : TileField P) i = x.2 i
    rw [Finset.sum_apply, Finset.sum_eq_zero, add_zero]
    exact fun a _ => Pi.single_eq_of_ne (fun e => hi ⟨a, e.symm⟩) _
  · have hp : ∀ a, x (pos a) = x' (pos a) := fun a => hxx _ ⟨a, rfl⟩
    refine ⟨by simp [hp], fun k => ⟨by simp [hp], fun i hi => ?_⟩⟩
    simp only [Pi.add_apply, hxx i hi]

end AndersonEdge
