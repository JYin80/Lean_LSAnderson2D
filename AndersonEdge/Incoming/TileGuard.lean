module

public import AndersonEdge.Incoming.Scales
public import AndersonEdge.Removal.Start
public import AndersonEdge.Restart.LocalForm
public import AndersonEdge.Restart.FormSum

/-!
# The guard on a torus of independent tiles

§53.3: domination of the tile law on a bounded number of tiles by the Gaussian
law, the local forms on one rectangle, and the guard `𝒲` with failure `e^{−32T}`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open Anderson2D Anderson2D.Transmission
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge.Incoming

/-! ### Tiles and sites -/

/-- The standard Gaussian fields of the tiles, read at the sites, are a standard Gaussian field on
the torus of sites. -/
theorem gauss_tiles (P m : ℕ) [NeZero P] [NeZero m] :
    MeasurePreserving
      (fun (g : Site m → TileField (P * 1)) (x : Site (P * m * 1)) =>
        g (tileOf P 1 m x) (tilePos P 1 m x))
      (Measure.pi fun _ : Site m => tileGauss (P * 1))
      (Measure.pi fun _ : Site (P * m * 1) => ProbabilityTheory.gaussianReal 0 1) := by
  have hγ : IsProbabilityMeasure (tileGauss (P * 1)) := by
    unfold tileGauss
    infer_instance
  have hm : Measurable fun (g : Site m → TileField (P * 1)) (x : Site (P * m * 1)) =>
      g (tileOf P 1 m x) (tilePos P 1 m x) :=
    Measurable.of_eval fun x => (measurable_pi_apply _).comp (measurable_pi_apply _)
  refine ⟨hm, (Measure.pi_eq fun S hS => ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hS)]
  have h1 : (fun (g : Site m → TileField (P * 1)) (x : Site (P * m * 1)) =>
        g (tileOf P 1 m x) (tilePos P 1 m x)) ⁻¹' Set.univ.pi S =
      Set.univ.pi fun c => Set.univ.pi fun p => S (masked_Site P 1 m c p) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h c p
      have h2 := h (masked_Site P 1 m c p)
      rwa [masked_tileOf_site, masked_tilePos_site] at h2
    · intro h x
      have h2 := h (tileOf P 1 m x) (tilePos P 1 m x)
      rwa [masked_site_tile] at h2
  let e : Site m × (Fin (P * 1) × Fin (P * 1)) ≃ Site (P * m * 1) :=
    { toFun := fun z => masked_Site P 1 m z.1 z.2
      invFun := fun x => (tileOf P 1 m x, tilePos P 1 m x)
      left_inv := fun z => Prod.ext (masked_tileOf_site _ _) (masked_tilePos_site _ _)
      right_inv := fun x => masked_site_tile x }
  rw [h1, Measure.pi_pi]
  simp only [tileGauss, Measure.pi_pi]
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv e _ _ fun z => by simp [e]

/-! ### Products of measures -/

/-- Products of finitely many measures on `Fin n` are monotone in the factors. -/
private theorem tileGuard_pi_mono_fin {α : Type*} [MeasurableSpace α] :
    ∀ (n : ℕ) (μ ν : Fin n → Measure α) [∀ i, IsFiniteMeasure (μ i)]
      [∀ i, IsFiniteMeasure (ν i)], (∀ i, μ i ≤ ν i) → Measure.pi μ ≤ Measure.pi ν := by
  intro n
  induction n with
  | zero =>
    intro μ ν _ _ _
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | succ n ih =>
    intro μ ν _ _ h
    have h1 := (measurePreserving_piFinSuccAbove μ 0).symm _
    have h2 := (measurePreserving_piFinSuccAbove ν 0).symm _
    rw [← h1.map_eq, ← h2.map_eq]
    exact Measure.map_mono (Measure.prod_mono (h 0) (ih _ _ fun j => h _))
      (MeasurableEquiv.measurable _)

/-- Products of finitely many measures are monotone in the factors. -/
private theorem tileGuard_pi_mono {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ ν : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  have h1 := measurePreserving_piCongrLeft μ (Fintype.equivFin ι).symm
  have h2 := measurePreserving_piCongrLeft ν (Fintype.equivFin ι).symm
  rw [← h1.map_eq, ← h2.map_eq]
  exact Measure.map_mono (tileGuard_pi_mono_fin _ _ _ fun j => h _) (MeasurableEquiv.measurable _)

/-! ### Domination by the Gaussian law -/

/-- The law of flag and field of one tile is at most `(pΛ δ₁ + δ₀) × γ`. -/
private theorem tileGuard_one {P : ℕ} [NeZero P] {s : TileScale} {t : Tile P 1} {ν : Measure ℝ}
    (ht : t.IsTileLaw s) (hp : s.p' = 0) :
    (t.law s ν).map (fun w => (w.1, w.2.2)) ≤
      (ENNReal.ofReal (s.p * s.Λ) • Measure.dirac (1 : Fin 3) + Measure.dirac 0).prod
        (tileGauss (P * 1)) := by
  have hγ : IsProbabilityMeasure (tileGauss (P * 1)) := by
    unfold tileGauss
    infer_instance
  have hprior := ht.prior
  have hpres : IsProbabilityMeasure t.present := ⟨ht.mass⟩
  have hlaw : t.law s ν = (Measure.dirac 1).prod (ENNReal.ofReal s.p • t.present) +
      (Measure.dirac 0).prod (t.prior.prod ((tileGauss (P * 1)).withDensity (t.absent s ν))) := by
    unfold Tile.law
    rw [hp, ENNReal.ofReal_zero, zero_smul, Measure.prod_zero, add_zero]
  have hf : (fun w : t.Sample => (w.1, w.2.2)) = Prod.map id Prod.snd := by
    funext w
    simp [Prod.map]
  have hmf : Measurable (Prod.map (id : Fin 3 → Fin 3)
      (Prod.snd : t.Lab × TileField (P * 1) → TileField (P * 1))) :=
    measurable_id.prodMap measurable_snd
  rw [hlaw, hf, Measure.map_add _ _ hmf, ← Measure.map_prod_map _ _ measurable_id measurable_snd,
    ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id, Measure.map_id,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.add_prod, Measure.prod_smul_left,
    ← Measure.prod_smul_right]
  have h1 : t.present.map Prod.snd ≤ ENNReal.ofReal s.Λ • tileGauss (P * 1) := by
    have h2 : t.present ≤ ENNReal.ofReal s.Λ • t.prior.prod (tileGauss (P * 1)) := by
      refine (withDensity_mono (ae_of_all _ ht.sup_dens)).trans (le_of_eq ?_)
      exact withDensity_const _
    refine (Measure.map_mono h2 measurable_snd).trans (le_of_eq ?_)
    rw [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, measure_univ,
      one_smul]
  have h3 : (tileGauss (P * 1)).withDensity (t.absent s ν) ≤ tileGauss (P * 1) := by
    refine (withDensity_mono (ae_of_all _ fun x => ?_)).trans (le_of_eq withDensity_one)
    exact tsub_le_self
  have h4 : (ENNReal.ofReal s.p • t.present).map Prod.snd ≤
      ENNReal.ofReal (s.p * s.Λ) • tileGauss (P * 1) := by
    rw [Measure.map_smul _ measurable_snd.aemeasurable, ENNReal.ofReal_mul ht.p_pos.le, mul_smul]
    exact Measure.le_iff'.2 fun S => by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_right (Measure.le_iff'.1 h1 S) _
  exact add_le_add (Measure.prod_mono le_rfl h4) (Measure.prod_mono le_rfl h3)

/-- Domination with the flags fixed on a set `J` of tiles, §53.3: the mean over the tile law is at
most `(3/2)^|J|` times a bound for the mean over new Gaussian fields on `J`. -/
private theorem tileGuard_dom {P m : ℕ} [NeZero P] [NeZero m] {s : TileScale} {t : Tile P 1}
    {ν : Measure ℝ} (ht : t.IsTileLaw s) (hp : s.p' = 0) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (J : Finset (Site m))
    {f : (Site m → Fin 3) × (Site m → TileField (P * 1)) → ℝ≥0∞} (hf : Measurable f) {K : ℝ≥0∞}
    (hK : ∀ (z : Site m → Fin 3) (x : Site m → TileField (P * 1)),
      ∫⁻ g, f (z, fun c => if c ∈ J then g c else x c)
        ∂(Measure.pi fun _ : Site m => tileGauss (P * 1)) ≤ K) :
    ∫⁻ w, f (fun c => (w c).1, fun c => (w c).2.2) ∂startLaw s t ν m ≤
      ENNReal.ofReal (3 / 2) ^ J.card * K := by
  have hγ : IsProbabilityMeasure (tileGauss (P * 1)) := by
    unfold tileGauss
    infer_instance
  have hlaw : IsProbabilityMeasure (t.law s ν) := t.law_isProbability ht hν hR
  have hmm : Measurable fun w : t.Sample => (w.1, w.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  set τ := (t.law s ν).map (fun w => (w.1, w.2.2)) with hτ
  have hτp : IsProbabilityMeasure τ :=
    (Measure.isProbabilityMeasure_map_iff hmm.aemeasurable).2 hlaw
  set fl : Measure (Fin 3) :=
    ENNReal.ofReal (s.p * s.Λ) • Measure.dirac 1 + Measure.dirac 0 with hfl
  have hflf : IsFiniteMeasure fl := by
    have : IsFiniteMeasure (ENNReal.ofReal (s.p * s.Λ) • Measure.dirac (1 : Fin 3)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    rw [hfl]
    infer_instance
  set D := fl.prod (tileGauss (P * 1)) with hD
  have hDu : D Set.univ ≤ ENNReal.ofReal (3 / 2) := by
    have h1 : s.p * s.Λ ≤ 1 / 2 := by
      have h2 := ht.small
      rw [hp, zero_mul, add_zero] at h2
      exact h2
    have h3 : D Set.univ = ENNReal.ofReal (s.p * s.Λ) + 1 := by
      rw [hD, ← Set.univ_prod_univ, Measure.prod_prod,
        measure_univ (μ := tileGauss (P * 1)), mul_one, hfl]
      simp
    rw [h3, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      ENNReal.ofReal_add (by norm_num) zero_le_one, ENNReal.ofReal_one]
    exact add_le_add (ENNReal.ofReal_le_ofReal h1) le_rfl
  set π : Site m → Measure (Fin 3 × TileField (P * 1)) := fun c => if c ∈ J then D else τ with hπ
  have hπf : ∀ c, IsFiniteMeasure (π c) := fun c => by
    simp only [hπ]
    split_ifs <;> infer_instance
  have hG : Measurable fun u : Site m → Fin 3 × TileField (P * 1) =>
      f (fun c => (u c).1, fun c => (u c).2) :=
    hf.comp ((Measurable.of_eval fun c => measurable_fst.comp (measurable_pi_apply c)).prodMk
      (Measurable.of_eval fun c => measurable_snd.comp (measurable_pi_apply c)))
  have hmp : MeasurePreserving (fun (w : Site m → t.Sample) c => ((w c).1, (w c).2.2))
      (startLaw s t ν m) (Measure.pi fun _ : Site m => τ) := by
    unfold startLaw
    exact measurePreserving_pi _ _ fun _ => ⟨hmm, hτ.symm⟩
  have hle : (Measure.pi fun _ : Site m => τ) ≤ Measure.pi π := by
    refine tileGuard_pi_mono _ _ fun c => ?_
    simp only [hπ]
    split_ifs
    · exact tileGuard_one ht hp
    · exact le_rfl
  -- resample the fields of the tiles of `J`
  let φ : Site m → (Fin 3 × TileField (P * 1)) × TileField (P * 1) → Fin 3 × TileField (P * 1) :=
    fun c a => if c ∈ J then (a.1.1, a.2) else a.1
  have hφ : ∀ c, MeasurePreserving (φ c) ((π c).prod (tileGauss (P * 1))) (π c) := by
    intro c
    by_cases hc : c ∈ J
    · have e1 : φ c = Prod.map Prod.fst id := by
        funext a
        simp [φ, hc, Prod.map]
      have e2 : π c = D := ite_eq_left hc
      rw [e1, e2]
      refine ⟨measurable_fst.prodMap measurable_id, ?_⟩
      rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id, hD,
        Measure.map_fst_prod, measure_univ, one_smul]
    · have e1 : φ c = Prod.fst := by
        funext a
        simp [φ, hc]
      rw [e1]
      refine ⟨measurable_fst, ?_⟩
      rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h2 := measurePreserving_pi (fun c => (π c).prod (tileGauss (P * 1))) π hφ
  have h3 := measurePreserving_arrowProdEquivProdArrow (Fin 3 × TileField (P * 1))
    (TileField (P * 1)) (Site m) π (fun _ => tileGauss (P * 1))
  have h4 := h3.symm (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)
  have hin : ∀ v : Site m → Fin 3 × TileField (P * 1),
      ∫⁻ g, f (fun c => (φ c (v c, g c)).1, fun c => (φ c (v c, g c)).2)
        ∂(Measure.pi fun _ : Site m => tileGauss (P * 1)) ≤ K := by
    intro v
    refine le_trans (le_of_eq (lintegral_congr fun g => ?_))
      (hK (fun c => (v c).1) fun c => (v c).2)
    refine congrArg f (Prod.ext (funext fun c => ?_) (funext fun c => ?_)) <;>
      by_cases hc : c ∈ J <;> simp [φ, hc]
  have hH : Measurable fun a : Site m → (Fin 3 × TileField (P * 1)) × TileField (P * 1) =>
      f (fun c => (φ c (a c)).1, fun c => (φ c (a c)).2) := hG.comp h2.measurable
  calc ∫⁻ w, f (fun c => (w c).1, fun c => (w c).2.2) ∂startLaw s t ν m
      = ∫⁻ u, f (fun c => (u c).1, fun c => (u c).2) ∂(Measure.pi fun _ : Site m => τ) :=
        hmp.lintegral_comp hG
    _ ≤ ∫⁻ u, f (fun c => (u c).1, fun c => (u c).2) ∂Measure.pi π := lintegral_mono' hle le_rfl
    _ = ∫⁻ a, f (fun c => (φ c (a c)).1, fun c => (φ c (a c)).2)
          ∂Measure.pi fun c => (π c).prod (tileGauss (P * 1)) := (h2.lintegral_comp hG).symm
    _ = ∫⁻ q, f (fun c => (φ c (q.1 c, q.2 c)).1, fun c => (φ c (q.1 c, q.2 c)).2)
          ∂(Measure.pi π).prod (Measure.pi fun _ : Site m => tileGauss (P * 1)) :=
        (h4.lintegral_comp hH).symm
    _ = ∫⁻ v, ∫⁻ g, f (fun c => (φ c (v c, g c)).1, fun c => (φ c (v c, g c)).2)
          ∂(Measure.pi fun _ : Site m => tileGauss (P * 1)) ∂Measure.pi π :=
        lintegral_prod _ (hH.comp h4.measurable).aemeasurable
    _ ≤ ∫⁻ _, K ∂Measure.pi π := lintegral_mono hin
    _ = K * ∏ c, π c Set.univ := by rw [lintegral_const, Measure.pi_univ]
    _ ≤ K * ∏ c, (if c ∈ J then ENNReal.ofReal (3 / 2) else 1) := by
        refine mul_le_mul_right (Finset.prod_le_prod fun c _ => ?_) _
        simp only [hπ]
        split_ifs
        exacts [hDu, prob_le_one]
    _ = ENNReal.ofReal (3 / 2) ^ J.card * K := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, mul_comm]

/-- Domination by the Gaussian law with the flags fixed, §53.3: if the mean of a
nonnegative function of the flags and of the fields over new Gaussian fields on at most four tiles
is at most `K` for every choice of the other data, its mean over the tile law is at most `6K`. The
mass of one tile is at most `1 + pF_1 ≤ 3/2`. -/
theorem tile_average {P m : ℕ} [NeZero P] [NeZero m] {s : TileScale} {t : Tile P 1} {ν : Measure ℝ}
    (ht : t.IsTileLaw s) (hp : s.p' = 0) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (J : Finset (Site m)) (hJ : J.card ≤ 4)
    {f : (Site m → Fin 3) × (Site m → TileField (P * 1)) → ℝ≥0∞} (hf : Measurable f) {K : ℝ≥0∞}
    (hK : ∀ (z : Site m → Fin 3) (x : Site m → TileField (P * 1)),
      ∫⁻ g, f (z, fun c => if c ∈ J then g c else x c)
        ∂(Measure.pi fun _ : Site m => tileGauss (P * 1)) ≤ K) :
    ∫⁻ w, f (fun c => (w c).1, fun c => (w c).2.2) ∂startLaw s t ν m ≤ ENNReal.ofReal 6 * K := by
  refine (tileGuard_dom ht hp hν hR J hf hK).trans (mul_le_mul_left ?_ K)
  calc ENNReal.ofReal (3 / 2) ^ J.card ≤ ENNReal.ofReal (3 / 2) ^ 4 :=
        pow_le_pow_right₀ (ENNReal.one_le_ofReal.2 (by norm_num)) hJ
    _ = ENNReal.ofReal ((3 / 2) ^ 4) := (ENNReal.ofReal_pow (by norm_num) 4).symm
    _ ≤ ENNReal.ofReal 6 := ENNReal.ofReal_le_ofReal (by norm_num)

/-! ### The terminal inverse -/

/-- Absolute continuity passes to powers over `Fin n`. -/
private theorem tileGuard_ac_fin {β : Type*} [MeasurableSpace β] {μ ν : Measure β}
    [IsProbabilityMeasure μ] [SigmaFinite ν] (h : μ ≪ ν) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ) ≪ Measure.pi fun _ : Fin n => ν := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty (fun _ : Fin 0 => μ), Measure.pi_of_empty (fun _ : Fin 0 => ν)]
  | succ n ih =>
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm _
    have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm _
    rw [← h1.map_eq, ← h2.map_eq]
    exact (h.prod ih).map (MeasurableEquiv.measurable _)

/-- The product standard Gaussian is absolutely continuous with respect to Lebesgue measure. -/
private theorem tileGuard_gauss_ac (α : Type*) [Fintype α] :
    (Measure.pi fun _ : α => ProbabilityTheory.gaussianReal 0 1) ≪
      (volume : Measure (α → ℝ)) := by
  have h := ProbabilityTheory.gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero
  have h1 := measurePreserving_piCongrLeft (fun _ : α => ProbabilityTheory.gaussianReal 0 1)
    (Fintype.equivFin α).symm
  have h2 := measurePreserving_piCongrLeft (fun _ : α => (volume : Measure ℝ))
    (Fintype.equivFin α).symm
  rw [volume_pi, ← h1.map_eq, ← h2.map_eq]
  exact (tileGuard_ac_fin h _).map (MeasurableEquiv.measurable _)

open Matrix in
/-- A matrix with independent Gaussian diagonal entries is almost surely invertible. -/
private theorem tileGuard_det_ae {α : Type*} [Fintype α] [DecidableEq α] (C : Matrix α α ℂ)
    {M : ℝ} (hM : 0 < M) (E : ℝ) :
    ∀ᵐ x ∂(Measure.pi fun _ : α => ProbabilityTheory.gaussianReal 0 1),
      (diagonal (fun i => ((x i / Real.sqrt M - E : ℝ) : ℂ)) + C).det ≠ 0 := by
  have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  set Z : Set (α → ℝ) :=
    {x | (diagonal (fun i => ((x i / Real.sqrt M - E : ℝ) : ℂ)) + C).det = 0} with hZ
  have hZm : MeasurableSet Z := by
    have : Continuous fun x : α → ℝ =>
        (diagonal (fun i => ((x i / Real.sqrt M - E : ℝ) : ℂ)) + C).det :=
      Continuous.matrix_det ((Continuous.matrix_diagonal (continuous_pi fun i =>
        Complex.continuous_ofReal.comp
          (((continuous_apply i).div_const _).sub continuous_const))).add continuous_const)
    exact this.measurable (measurableSet_singleton 0)
  set w : α → ℝ := fun _ => Real.sqrt M with hw
  have hline : ∀ x : α → ℝ, volume {lam : ℝ | x + lam • w ∈ Z} = 0 := by
    intro x
    set N := diagonal (fun i => ((x i / Real.sqrt M - E : ℝ) : ℂ)) + C with hN
    have h1 : {lam : ℝ | x + lam • w ∈ Z} ⊆ Complex.ofReal ⁻¹' {u | (-N).charpoly.IsRoot u} := by
      intro lam hlam
      have h2 : scalar α (lam : ℂ) - -N =
          diagonal (fun i => (((x + lam • w) i / Real.sqrt M - E : ℝ) : ℂ)) + C := by
        rw [sub_neg_eq_add, hN, ← add_assoc, scalar_apply, diagonal_add]
        refine congrArg (fun d : α → ℂ => diagonal d + C) (funext fun i => ?_)
        simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        have : (Real.sqrt M : ℂ) ≠ 0 := by exact_mod_cast hsM
        field_simp
        ring
      rw [Set.mem_preimage, Set.mem_ofPred_eq, Polynomial.IsRoot.def, eval_charpoly, h2]
      exact hlam
    refine measure_mono_null h1 (Set.Finite.measure_zero ?_ _)
    exact (Polynomial.finite_setOfPred_isRoot (charpoly_monic _).ne_zero).preimage
      Complex.ofReal_injective.injOn
  have hvol : volume Z = 0 := by
    have hm : Measurable fun p : (α → ℝ) × ℝ => p.1 + p.2 • w := by fun_prop
    have h1 : ∀ lam : ℝ, ∫⁻ x, Z.indicator 1 (x + lam • w) = volume Z := fun lam => by
      rw [lintegral_add_right_eq_self (fun x => Z.indicator (1 : (α → ℝ) → ℝ≥0∞) x) (lam • w),
        lintegral_indicator_one hZm]
    have h2 : ∫⁻ lam in Set.Icc (0 : ℝ) 1, ∫⁻ x, Z.indicator 1 (x + lam • w) = volume Z := by
      simp only [h1, setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    rw [← h2, lintegral_lintegral_swap]
    · refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
      refine lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_ae ?_)
      exact (measure_eq_zero_iff_ae_notMem.1 (hline x)).mono fun lam hlam =>
        Set.indicator_of_notMem (show x + lam • w ∉ Z from hlam) _
    · exact ((measurable_one.indicator hZm).comp
        (hm.comp measurable_swap)).aemeasurable
  exact measure_eq_zero_iff_ae_notMem.1 (tileGuard_gauss_ac α hvol)

/-- The pencil at height zero of a potential `X/√M` is a diagonal in `X` plus a constant matrix. -/
private theorem tileGuard_arg {N : ℕ} [NeZero N] (X a : Site N → ℝ) (M E : ℝ) :
    scatArg (Anderson2D.Sampling.torusHam N fun y => X y / Real.sqrt M) a E 0 =
      Matrix.diagonal (fun i => ((X i / Real.sqrt M - E : ℝ) : ℂ)) +
        (((Anderson2D.hopping N).map Complex.re).map (fun r => (r : ℂ)) -
          Complex.I • Matrix.diagonal fun x => ((a x : ℝ) : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [scatArg, Anderson2D.Sampling.torusHam]
    ring
  · simp [scatArg, Anderson2D.Sampling.torusHam, h]

/-- The terminal inverse of §53.3 exists almost surely, by the full diagonal
monomial and absolute continuity. -/
theorem start_det_ae {P m : ℕ} [NeZero P] [NeZero m] {s : TileScale} {t : Tile P 1}
    {ν : Measure ℝ} (ht : t.IsTileLaw s) (hp : s.p' = 0) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    ∀ᵐ w ∂startLaw s t ν m,
      IsUnit (scatArg (startHam s t m w) (atCentres P 1 m (startStr s w)) s.E 0).det := by
  have hγ : IsProbabilityMeasure (tileGauss (P * 1)) := by
    unfold tileGauss
    infer_instance
  let str : (Site m → Fin 3) → Site m → ℝ := fun z c =>
    if z c = 1 then s.p else if z c = 2 then s.σ' else 0
  set B : Set ((Site m → Fin 3) × (Site m → TileField (P * 1))) :=
    {q | (scatArg (Anderson2D.Sampling.torusHam (P * m * 1) (gluePot P 1 m s.M q.2))
      (atCentres P 1 m (str q.1)) s.E 0).det = 0} with hB
  have harg : ∀ (z : Site m → Fin 3) (x : Site m → TileField (P * 1)),
      scatArg (Anderson2D.Sampling.torusHam (P * m * 1) (gluePot P 1 m s.M x))
        (atCentres P 1 m (str z)) s.E 0 =
        Matrix.diagonal (fun i => ((x (tileOf P 1 m i) (tilePos P 1 m i) / Real.sqrt s.M - s.E :
          ℝ) : ℂ)) + (((Anderson2D.hopping (P * m * 1)).map Complex.re).map (fun r => (r : ℂ)) -
            Complex.I • Matrix.diagonal fun i => ((atCentres P 1 m (str z) i : ℝ) : ℂ)) := by
    intro z x
    have e : gluePot P 1 m s.M x =
        fun y => x (tileOf P 1 m y) (tilePos P 1 m y) / Real.sqrt s.M := by
      funext y
      rw [gluePot]
    rw [e]
    exact tileGuard_arg (fun y => x (tileOf P 1 m y) (tilePos P 1 m y)) _ s.M s.E
  have hBm : MeasurableSet B := by
    have e : B = ⋃ z : Site m → Fin 3, {z} ×ˢ
        {x | (scatArg (Anderson2D.Sampling.torusHam (P * m * 1) (gluePot P 1 m s.M x))
          (atCentres P 1 m (str z)) s.E 0).det = 0} := by
      ext q
      simp [hB]
    rw [e]
    refine MeasurableSet.iUnion fun z => (measurableSet_singleton z).prod ?_
    have hc : Continuous fun x : Site m → TileField (P * 1) =>
        (scatArg (Anderson2D.Sampling.torusHam (P * m * 1) (gluePot P 1 m s.M x))
          (atCentres P 1 m (str z)) s.E 0).det := by
      simp only [harg]
      have hx : ∀ i : Site (P * m * 1), Continuous fun x : Site m → TileField (P * 1) =>
          x (tileOf P 1 m i) (tilePos P 1 m i) := fun i =>
        (continuous_apply (tilePos P 1 m i)).comp (continuous_apply (tileOf P 1 m i))
      exact Continuous.matrix_det ((Continuous.matrix_diagonal (continuous_pi fun i =>
        Complex.continuous_ofReal.comp (((hx i).div_const _).sub continuous_const))).add
          continuous_const)
    exact hc.measurable (measurableSet_singleton 0)
  have h := tileGuard_dom ht hp hν hR (Finset.univ : Finset (Site m))
    (f := B.indicator fun _ => 1) (measurable_const.indicator hBm) (K := 0) (fun z x => ?_)
  · rw [mul_zero, nonpos_iff_eq_zero] at h
    have hmw : Measurable fun w : Site m → t.Sample =>
        B.indicator (fun _ => (1 : ℝ≥0∞)) (fun c => (w c).1, fun c => (w c).2.2) :=
      (measurable_const.indicator hBm).comp
        ((Measurable.of_eval fun c => measurable_fst.comp (measurable_pi_apply c)).prodMk
          (Measurable.of_eval fun c =>
            (measurable_snd.comp measurable_snd).comp (measurable_pi_apply c)))
    filter_upwards [(lintegral_eq_zero_iff hmw).1 h] with w hw
    rw [isUnit_iff_ne_zero]
    intro hd
    have e1 : startStr s w = str fun c => (w c).1 := by
      funext c
      simp only [startStr, str]
    have e2 : startHam s t m w =
        Anderson2D.Sampling.torusHam (P * m * 1) (gluePot P 1 m s.M fun c => (w c).2.2) := by
      rw [startHam]
    have hmem : (fun c => (w c).1, fun c => (w c).2.2) ∈ B := by
      rw [e1, e2] at hd
      exact hd
    rw [Set.indicator_of_mem hmem] at hw
    exact one_ne_zero hw
  · have hg : ∀ g : Site m → TileField (P * 1),
        (fun c => if c ∈ (Finset.univ : Finset (Site m)) then g c else x c) = g := fun g => by
      funext c
      rw [ite_eq_left (Finset.mem_univ c)]
    simp only [hg]
    refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero ?_)
    have h1 := tileGuard_det_ae (α := Site (P * m * 1))
      (((Anderson2D.hopping (P * m * 1)).map Complex.re).map (fun r => (r : ℂ)) -
        Complex.I • Matrix.diagonal fun i => ((atCentres P 1 m (str z) i : ℝ) : ℂ))
      ht.M_pos s.E
    have h2 := (gauss_tiles P m).quasiMeasurePreserving.ae h1
    filter_upwards [h2] with g hg'
    refine Set.indicator_of_notMem (fun hmem => hg' ?_) _
    rw [← harg z g]
    exact hmem

/-! ### Rectangles -/

/-- A rectangle with sides at most the pitch meets at most four tiles. -/
theorem box_tiles {P m : ℕ} [NeZero P] [NeZero m] (x : Site (P * m * 1)) {m₁ m₂ : ℕ}
    (h₁ : m₁ ≤ P) (h₂ : m₂ ≤ P) :
    ∃ J : Finset (Site m), J.card ≤ 4 ∧ ∀ y ∈ latBox x m₁ m₂, tileOf P 1 m y ∈ J := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hN : P * m * 1 = (P * 1) * m := by ring
  have key : ∀ (a : ZMod (P * m * 1)) (i : ℕ), i < P →
      ((((a + (i : ZMod (P * m * 1))).val / (P * 1) : ℕ)) : ZMod m) ∈
        ({((a.val / (P * 1) : ℕ) : ZMod m), ((a.val / (P * 1) : ℕ) : ZMod m) + 1} :
          Finset (ZMod m)) := by
    intro a i hi
    have hv : (a + (i : ZMod (P * m * 1))).val = (a.val + i) % (P * 1 * m) := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, ← hN]
    rw [hv, Nat.mod_mul_right_div_self, ZMod.natCast_mod, show P * 1 = P from mul_one P]
    have h3 : a.val / P ≤ (a.val + i) / P := Nat.div_le_div_right (Nat.le_add_right _ _)
    have h4 : (a.val + i) / P ≤ a.val / P + 1 := by
      rw [← Nat.add_div_right _ hP]
      exact Nat.div_le_div_right (by omega)
    rcases (show (a.val + i) / P = a.val / P ∨ (a.val + i) / P = a.val / P + 1 by omega) with
      h | h
    · rw [h]
      exact Finset.mem_insert_self _ _
    · rw [h, Nat.cast_add, Nat.cast_one]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine ⟨{((x.1.val / (P * 1) : ℕ) : ZMod m), ((x.1.val / (P * 1) : ℕ) : ZMod m) + 1} ×ˢ
    {((x.2.val / (P * 1) : ℕ) : ZMod m), ((x.2.val / (P * 1) : ℕ) : ZMod m) + 1}, ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hi
    exact Finset.mem_product.2
      ⟨key x.1 i.1 (lt_of_lt_of_le hi.1 h₁), key x.2 i.2 (lt_of_lt_of_le hi.2 h₂)⟩

/-! ### The local form on one rectangle -/

/-- The potential of tiles given by measurable functions is measurable. -/
private theorem tileGuard_glue_meas {P m : ℕ} [NeZero P] [NeZero m] (M : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {f : Site m → Ω → TileField (P * 1)} (hf : ∀ c, Measurable (f c)) :
    Measurable fun w => gluePot P 1 m M fun c => f c w := by
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply _).comp (hf _)).div_const _

/-- New fields on the tiles of `J` give the same potential at a site of a tile of `J`. -/
private theorem tileGuard_glue_mix {P m : ℕ} [NeZero P] [NeZero m] (M : ℝ) (J : Finset (Site m))
    (g x : Site m → TileField (P * 1)) {y : Site (P * m * 1)} (hy : tileOf P 1 m y ∈ J) :
    gluePot P 1 m M (fun c => if c ∈ J then g c else x c) y = gluePot P 1 m M g y := by
  simp only [gluePot, hy, ite_true]

/-- The potential of Gaussian tiles has independent coordinates of variance `1/M`. -/
private theorem tileGuard_glue_gauss (P m : ℕ) [NeZero P] [NeZero m] {M : ℝ} (hM : 0 < M) :
    MeasurePreserving (fun g => gluePot P 1 m M g)
      (Measure.pi fun _ : Site m => tileGauss (P * 1)) (fieldLaw fun _ => 1 / M) := by
  have h1 : MeasurePreserving (fun (g : Site (P * m * 1) → ℝ) y => g y / Real.sqrt M)
      (Measure.pi fun _ : Site (P * m * 1) => ProbabilityTheory.gaussianReal 0 1)
      (fieldLaw fun _ => 1 / M) := by
    unfold fieldLaw
    refine measurePreserving_pi _ _ fun y => ⟨measurable_id.div_const _, ?_⟩
    have h2 := ProbabilityTheory.gaussianReal_map_div_const (μ := 0) (v := 1) (Real.sqrt M)
    refine h2.trans ?_
    rw [zero_div]
    refine congrArg _ (NNReal.eq ?_)
    rw [Real.coe_toNNReal _ (by positivity)]
    simp [Real.sq_sqrt hM.le]
  exact h1.comp (gauss_tiles P m)

/-- The set of potentials that satisfy the form bound of (22.2) [eq:G28] is measurable. -/
private theorem tileGuard_form_meas {N : ℕ} [NeZero N] (h : ℝ) (S : Finset (Site N)) (a : ℝ) :
    MeasurableSet {Z : Site N → ℝ | FormOn h S Z a} := by
  have : {Z : Site N → ℝ | FormOn h S Z a} = ⋂ f : Site N → ℂ, ⋂ g : Site N → ℂ,
      {Z | ‖∑ x ∈ S, star (f x) * ((Z x : ℝ) : ℂ) * g x‖ ≤
        a * (Real.sqrt (AndersonEdge.Annular.h1Sq h f) *
          Real.sqrt (AndersonEdge.Annular.h1Sq h g))} := by
    ext Z
    simp [FormOn]
  rw [this]
  refine IsClosed.measurableSet (isClosed_iInter fun f => isClosed_iInter fun g =>
    isClosed_le ?_ continuous_const)
  refine continuous_norm.comp (continuous_finsetSum _ fun x _ => ?_)
  exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply x))).mul
    continuous_const

/-- The form bound on a rectangle depends on the potential on the rectangle only. -/
private theorem tileGuard_form_congr {N : ℕ} [NeZero N] {h : ℝ} {S : Finset (Site N)}
    {Z Z' : Site N → ℝ} {a : ℝ} (H : ∀ x ∈ S, Z x = Z' x) : FormOn h S Z a ↔ FormOn h S Z' a := by
  unfold FormOn
  refine forall_congr' fun f => forall_congr' fun g => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [H x hx]]

/-- The ranges of §22.1 [sub:restart-1] on the torus of tiles. -/
private theorem tileGuard_scale : ∃ u₀ : ℝ, 100 ≤ u₀ ∧ ∀ (M E : ℝ) (P m : ℕ) [NeZero P]
    [NeZero m], 1 < M → 7 / 2 ≤ E → E ≤ 4 → u₀ ≤ edgeU M E → IsPitch M P →
    RestartScale (P * m * 1) (edgeU M E) (edgeMesh M E) E := by
  obtain ⟨u₀, -, H⟩ := pitch_rows
  refine ⟨max u₀ 100, le_max_right _ _, fun M E P m _ _ hM hE hE4 hu hP => ?_⟩
  have hu1 : 100 ≤ edgeU M E := (le_max_right _ _).trans hu
  obtain ⟨r1, -, r3, r4, r5, -, r7, -, -⟩ := H M E P hM hE hE4 ((le_max_left _ _).trans hu) hP
  have hsq : 1 ≤ Real.sqrt (edgeU M E) := Real.one_le_sqrt.2 (by linarith)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨by linarith, ⟨r3, r4⟩, ?_, ?_, r7, hE4⟩
  · push_cast
    have h2 : 0 ≤ edgeMesh M E * P := by positivity
    nlinarith
  · have h2 : Real.log (1 / edgeMesh M E) ≤ 7 * edgeU M E := by
      rw [one_div, ← Real.log_exp (7 * edgeU M E)]
      exact Real.log_le_log (inv_pos.2 r3) r5
    linarith

/-- (22.2) [eq:G28] for the potential of a tile law on one rectangle with sides at most the
pitch: the form exceeds `C√(qu)·hr` with probability at most `6e^{−q}`. -/
theorem tile_box_form : ∃ C u₀ : ℝ, 0 < C ∧ ∀ (M E η a₀ Bch CΘ C₀ q : ℝ) (P m : ℕ) [NeZero P]
    [NeZero m] (t : Tile P 1) (ν : Measure ℝ), 1 < M → 7 / 2 ≤ E → E ≤ 4 → u₀ ≤ edgeU M E →
    IsPitch M P → t.IsTileLaw (edgeTile M E η a₀ Bch CΘ C₀) → IsProbabilityMeasure ν →
    (∀ᵐ y ∂ν, |y| ≤ (edgeTile M E η a₀ Bch CΘ C₀).R) → 2 ≤ q →
    ∀ (x : Site (P * m * 1)) (m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≤ P → m₂ ≤ P →
      startLaw (edgeTile M E η a₀ Bch CΘ C₀) t ν m
        {w | ¬ FormOn (edgeMesh M E) (latBox x m₁ m₂) (gluePot P 1 m M fun c => (w c).2.2)
          (C * Real.sqrt q * Real.sqrt (edgeU M E) * (edgeMesh M E * max (m₁ : ℝ) m₂))} ≤
        ENNReal.ofReal (6 * Real.exp (-q)) := by
  obtain ⟨C, hC, H4⟩ := restart_form_box 1 one_pos
  obtain ⟨u₀, hu₀, H5'⟩ := tileGuard_scale
  obtain ⟨u₁, -, H5⟩ := pitch_rows
  refine ⟨C, max u₀ u₁, hC, ?_⟩
  intro M E η a₀ Bch CΘ C₀ q P m _ _ t ν hM hE hE4 hu hP ht hν hR hq x m₁ m₂ h1 h2 h1' h2'
  have hsc := H5' M E P m hM hE hE4 ((le_max_left _ _).trans hu) hP
  obtain ⟨-, -, r3, -, -, r6, -, -, -⟩ := H5 M E P hM hE hE4 ((le_max_right _ _).trans hu) hP
  have hM0 : 0 < M := by linarith
  set A := C * Real.sqrt q * Real.sqrt (edgeU M E) * (edgeMesh M E * max (m₁ : ℝ) m₂) with hA
  have hPm : P ≤ P * m * 1 := by
    rw [mul_one]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne m))
  have hG := H4 (P * m * 1) (edgeU M E) (edgeMesh M E) E 0 q (fun _ => 1 / M) hsc le_rfl
    (fun _ => by positivity) ?_ hq x m₁ m₂ h1 h2 (h1'.trans hPm) (h2'.trans hPm)
  · rw [add_zero] at hG
    obtain ⟨J, hJ, hJ'⟩ := box_tiles (m := m) x h1' h2'
    set bad : Set (Site (P * m * 1) → ℝ) :=
      {Z | ¬ FormOn (edgeMesh M E) (latBox x m₁ m₂) Z A} with hbaddef
    have hbad : MeasurableSet bad := (tileGuard_form_meas _ _ _).compl
    have hgm : Measurable fun g : Site m → TileField (P * 1) => gluePot P 1 m M g :=
      tileGuard_glue_meas M (f := fun c (g : Site m → TileField (P * 1)) => g c) fun c =>
        measurable_pi_apply c
    let f : (Site m → Fin 3) × (Site m → TileField (P * 1)) → ℝ≥0∞ := fun w =>
      bad.indicator (fun _ => 1) (gluePot P 1 m M w.2)
    have hf : Measurable f := (measurable_const.indicator hbad).comp (hgm.comp measurable_snd)
    have hms : MeasurableSet {w : Site m → t.Sample | gluePot P 1 m M (fun c => (w c).2.2) ∈ bad} :=
      (tileGuard_glue_meas M (f := fun c (w : Site m → t.Sample) => (w c).2.2) fun c =>
        (measurable_snd.comp measurable_snd).comp (measurable_pi_apply c)) hbad
    have hpr : ∀ w : Site m → t.Sample, f (fun c => (w c).1, fun c => (w c).2.2) =
        {w : Site m → t.Sample | gluePot P 1 m M (fun c => (w c).2.2) ∈ bad}.indicator
          (fun _ => 1) w := fun w => by
      classical
      simp only [f, Set.indicator_apply, Set.mem_ofPred_eq]
    have hp : (edgeTile M E η a₀ Bch CΘ C₀).p' = 0 := by simp only [edgeTile]
    have h := tile_average ht hp hν hR J hJ hf (K := ENNReal.ofReal (Real.exp (-q))) ?_
    · rw [lintegral_congr hpr, lintegral_indicator_const hms, one_mul] at h
      refine h.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by norm_num)]
    · intro z y
      have e1 : ∀ g : Site m → TileField (P * 1), f (z, fun c => if c ∈ J then g c else y c) =
          ((fun g => gluePot P 1 m M g) ⁻¹' bad).indicator (fun _ => 1) g := by
        intro g
        have e2 : gluePot P 1 m M (fun c => if c ∈ J then g c else y c) ∈ bad ↔
            gluePot P 1 m M g ∈ bad :=
          not_congr (tileGuard_form_congr fun v hv => tileGuard_glue_mix M J g y (hJ' v hv))
        classical
        simp only [f, Set.indicator_apply, Set.mem_preimage, e2]
      rw [lintegral_congr e1, lintegral_indicator_const (hgm hbad), one_mul,
        (tileGuard_glue_gauss P m hM0).measure_preimage hbad.nullMeasurableSet]
      exact hG
  · intro y k₁ k₂ _ _ _ _
    have hc : ((latBox y k₁ k₂).card : ℝ) ≤ k₁ * k₂ := by
      have : (latBox y k₁ k₂).card ≤ k₁ * k₂ := by
        unfold latBox
        refine Finset.card_image_le.trans (le_of_eq ?_)
        rw [Finset.card_product, Finset.card_range, Finset.card_range]
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul, add_zero, one_mul, mul_pow,
      le_div_iff₀ (by linarith [hsc.size])]
    have h3 : (k₁ : ℝ) ≤ max (k₁ : ℝ) k₂ := le_max_left _ _
    have h4 : (k₂ : ℝ) ≤ max (k₁ : ℝ) k₂ := le_max_right _ _
    have hsize := hsc.size
    calc ((latBox y k₁ k₂).card : ℝ) * (1 / M) * edgeU M E
        ≤ k₁ * k₂ * (1 / M) * edgeU M E := by gcongr
      _ = edgeMesh M E ^ 2 * (k₁ * k₂) := by rw [← r6]; field_simp
      _ ≤ edgeMesh M E ^ 2 * max (k₁ : ℝ) k₂ ^ 2 := by
          rw [sq (max _ _)]
          gcongr

/-! ### The guard -/

/-- The coefficient of the mass in (22.3) [eq:G29] may be increased. -/
private theorem tileGuard_potForm_mono {l : ℕ} [NeZero l] {κ κ' : ℝ} {Z : Site l → ℝ}
    (h : PotForm κ Z) (hκ : κ ≤ κ') : PotForm κ' Z := fun f => (h f).trans (by gcongr)

/-- The form norm of (22.2) [eq:G28] may be increased. -/
private theorem tileGuard_formOn_mono {l : ℕ} [NeZero l] {h a a' : ℝ} {S : Finset (Site l)}
    {Z : Site l → ℝ} (H : FormOn h S Z a) (ha : a ≤ a') : FormOn h S Z a' := fun f g =>
  (H f g).trans (by gcongr)

/-- The kinetic energy is at most eight times the mass. -/
private theorem tileGuard_energy_le {l : ℕ} [NeZero l] (f : Site l → ℂ) :
    gridEnergy f ≤ 8 * ∑ x, ‖f x‖ ^ 2 := by
  have h2 : ∀ a b : ℂ, ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    have := norm_sub_le a b
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a - b), sq_nonneg (‖a‖ - ‖b‖)]
  have hs : ∀ e : Site l, ∑ x, ‖f (x + e)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun e =>
    Fintype.sum_equiv (Equiv.addRight e) _ _ fun x => by rw [Equiv.coe_addRight]
  unfold gridEnergy
  calc _ ≤ ∑ x, ((2 * ‖f (x + (1, 0))‖ ^ 2 + 2 * ‖f x‖ ^ 2) +
        (2 * ‖f (x + (0, 1))‖ ^ 2 + 2 * ‖f x‖ ^ 2)) :=
        Finset.sum_le_sum fun x _ => add_le_add (h2 _ _) (h2 _ _)
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
        ring

/-- The value at a site from the form on this site. -/
private theorem tileGuard_point {l : ℕ} [NeZero l] {h a : ℝ} {x : Site l} {Z : Site l → ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h ∧ h ≤ 1) (H : FormOn h (latBox x 1 1) Z a) : |Z x| ≤ 9 * a := by
  have h1 := H (Pi.single x 1) (Pi.single x 1)
  have e1 : latBox x 1 1 = {x} := by simp [latBox]
  have e2 : ∑ y, ‖(Pi.single x (1 : ℂ) : Site l → ℂ) y‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [Pi.single_eq_of_ne hy]) (by simp)]
    simp
  have h2 : AndersonEdge.Annular.h1Sq h (Pi.single x (1 : ℂ) : Site l → ℂ) ≤ 9 := by
    unfold AndersonEdge.Annular.h1Sq
    have h3 := tileGuard_energy_le (Pi.single x (1 : ℂ) : Site l → ℂ)
    rw [e2] at h3 ⊢
    nlinarith [hh.1, hh.2]
  have h3 : 0 ≤ AndersonEdge.Annular.h1Sq h (Pi.single x (1 : ℂ) : Site l → ℂ) := by
    unfold AndersonEdge.Annular.h1Sq gridEnergy
    positivity
  rw [e1, Finset.sum_singleton, Real.mul_self_sqrt h3] at h1
  simp only [Pi.single_eq_same, star_one, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
    at h1
  nlinarith

/-- The guard `𝒲` of §53.3, by (22.3) [eq:G29]: outside probability `e^{−32T}`
the potential is small against `4 − A` at the scale `u³h²`, on every torus with `log N ≤ C_l u`. The
constant `C_l` enters the threshold only. -/
theorem tile_guard (Cl : ℝ) : ∃ u₀ : ℝ, ∀ (M E η a₀ Bch CΘ C₀ : ℝ) (P m : ℕ) [NeZero P]
    [NeZero m] (t : Tile P 1) (ν : Measure ℝ), 1 < M → 7 / 2 ≤ E → E ≤ 4 → u₀ ≤ edgeU M E →
    IsPitch M P → t.IsTileLaw (edgeTile M E η a₀ Bch CΘ C₀) → IsProbabilityMeasure ν →
    (∀ᵐ y ∂ν, |y| ≤ (edgeTile M E η a₀ Bch CΘ C₀).R) →
    Real.log (P * m : ℕ) ≤ Cl * edgeU M E →
    ∃ W : Set (Site m → t.Sample), MeasurableSet W ∧
      startLaw (edgeTile M E η a₀ Bch CΘ C₀) t ν m Wᶜ ≤
        ENNReal.ofReal (Real.exp (-(32 * upT (edgeU M E)))) ∧
      ∀ w ∈ W, PotForm (edgeU M E ^ (3 : ℝ) * edgeMesh M E ^ 2)
        (gluePot P 1 m M fun c => (w c).2.2) := by
  obtain ⟨C, u₁, hC, H1⟩ := tile_box_form
  obtain ⟨c, C', hc, hC', H2⟩ := restart_potForm
  obtain ⟨u₂, hu₂, H5⟩ := tileGuard_scale
  obtain ⟨u₃, -, H3⟩ := pitch_rows
  obtain ⟨u₄, -, H4⟩ := clock_rows 1
  set D : ℝ := 4 * |Cl| + 34 with hD
  have hD0 : 34 ≤ D := by
    have := abs_nonneg Cl
    linarith
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.2 (by linarith)
  -- the radius of the rectangles is `r = b / u`
  set b : ℝ := c / (4 * C * Real.sqrt D) with hb
  have hb0 : 0 < b := by positivity
  refine ⟨max (max u₁ (max u₂ u₃)) (max u₄ (max (8 * b) (max (C' * b⁻¹ ^ 2)
    (72 * C * Real.sqrt D * b⁻¹)))), ?_⟩
  intro M E η a₀ Bch CΘ C₀ P m _ _ t ν hM hE hE4 hu hP ht hν hR hlog
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu1, hu2, hu3⟩, hu4, hu5, hu6, hu7⟩ := hu
  have hsc := H5 M E P m hM hE hE4 hu2 hP
  obtain ⟨r1, -, r3, r4, -, -, -, -, -⟩ := H3 M E P hM hE hE4 hu3 hP
  obtain ⟨-, c2, -, -, -⟩ := H4 _ hu4
  set u := edgeU M E with hudef
  set h := edgeMesh M E with hh
  have hu100 : 100 ≤ u := hu₂.trans hu2
  have hpr : IsProbabilityMeasure (t.law (edgeTile M E η a₀ Bch CΘ C₀) ν) :=
    t.law_isProbability ht hν hR
  set μ := startLaw (edgeTile M E η a₀ Bch CΘ C₀) t ν m with hμ
  set q := D * u with hq
  set Z : (Site m → t.Sample) → Site (P * m * 1) → ℝ := fun w =>
    gluePot P 1 m M fun c => (w c).2.2 with hZdef
  have hZm : Measurable Z :=
    tileGuard_glue_meas M (f := fun c (w : Site m → t.Sample) => (w c).2.2)
      fun c => (measurable_snd.comp measurable_snd).comp (measurable_pi_apply c)
  set Q : Finset (Site (P * m * 1) × ℕ × ℕ) :=
    Finset.univ ×ˢ (Finset.Icc 1 P ×ˢ Finset.Icc 1 P) with hQ
  set bad : Site (P * m * 1) × ℕ × ℕ → Set (Site m → t.Sample) := fun i =>
    {w | ¬ FormOn h (latBox i.1 i.2.1 i.2.2) (Z w)
      (C * Real.sqrt q * Real.sqrt u * (h * max (i.2.1 : ℝ) i.2.2))} with hbad
  have hbadm : ∀ i, MeasurableSet (bad i) := fun i => hZm (tileGuard_form_meas _ _ _).compl
  refine ⟨(⋃ i ∈ Q, bad i)ᶜ, (Finset.measurableSet_biUnion _ fun i _ => hbadm i).compl, ?_, ?_⟩
  · rw [compl_compl]
    have hP1 : P ≤ P * m := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne m))
    have hN0 : (0 : ℝ) < ((P * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P * m))
    have hsite : Fintype.card (Site (P * m * 1)) = (P * m) * (P * m) := by
      rw [Fintype.card_prod, ZMod.card, mul_one]
    have hcard : (Q.card : ℝ) ≤ ((P * m : ℕ) : ℝ) ^ 4 := by
      have h1 : (Q.card : ℝ) = ((P * m : ℕ) : ℝ) ^ 2 * ((P : ℝ) * P) := by
        rw [hQ, Finset.card_product, Finset.card_product, Nat.card_Icc, Finset.card_univ, hsite,
          Nat.add_sub_cancel]
        push_cast
        ring
      have h2 : (P : ℝ) ≤ ((P * m : ℕ) : ℝ) := by exact_mod_cast hP1
      rw [h1]
      calc _ ≤ ((P * m : ℕ) : ℝ) ^ 2 * (((P * m : ℕ) : ℝ) * ((P * m : ℕ) : ℝ)) := by gcongr
        _ = _ := by ring
    have hN4 : ((P * m : ℕ) : ℝ) ^ 4 ≤ Real.exp (4 * |Cl| * u) := by
      have h1 : Real.log ((P * m : ℕ) : ℝ) ≤ |Cl| * u :=
        hlog.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
      calc _ = Real.exp (Real.log ((P * m : ℕ) : ℝ)) ^ 4 := by rw [Real.exp_log hN0]
        _ = Real.exp (4 * Real.log ((P * m : ℕ) : ℝ)) := by
            rw [← Real.exp_natCast_mul]
            norm_num
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h6 : (6 : ℝ) ≤ Real.exp (2 * u) := by
      linarith [Real.add_one_le_exp (2 * u)]
    calc μ (⋃ i ∈ Q, bad i) ≤ ∑ i ∈ Q, μ (bad i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ Q, ENNReal.ofReal (6 * Real.exp (-q)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp only [hQ, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hi
          exact H1 M E η a₀ Bch CΘ C₀ q P m t ν hM hE hE4 hu1 hP ht hν hR (by nlinarith) i.1
            i.2.1 i.2.2 hi.1.1 hi.2.1 hi.1.2 hi.2.2
      _ = ENNReal.ofReal (Q.card * (6 * Real.exp (-q))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (Q.card : ℝ) * (6 * Real.exp (-q))
              ≤ Real.exp (4 * |Cl| * u) * (Real.exp (2 * u) * Real.exp (-q)) := by
                gcongr
                exact hcard.trans hN4
            _ = Real.exp (-(32 * u)) := by
                rw [← Real.exp_add, ← Real.exp_add, hq, hD]
                ring_nf
            _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · intro w hw
    have hgood : ∀ (x : Site (P * m * 1)) (m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≤ P → m₂ ≤ P →
        FormOn h (latBox x m₁ m₂) (Z w) (C * Real.sqrt D * u * (h * max (m₁ : ℝ) m₂)) := by
      intro x m₁ m₂ h1 h2 h3 h4
      have h5 : w ∉ bad (x, m₁, m₂) := fun h6 => hw (Set.mem_iUnion₂.2 ⟨(x, m₁, m₂), by
        simp only [hQ, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
        exact ⟨⟨h1, h3⟩, h2, h4⟩, h6⟩)
      have h7 := not_not.1 h5
      have h8 : C * Real.sqrt q * Real.sqrt u = C * Real.sqrt D * u := by
        rw [hq, Real.sqrt_mul (by linarith)]
        rw [mul_assoc, mul_assoc, mul_assoc, Real.mul_self_sqrt (by linarith)]
      rw [h8] at h7
      exact h7
    have hu3e : u ^ (3 : ℝ) = u ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hu3e]
    have hu0 : 0 < u := by linarith
    have hZw : (gluePot P 1 m M fun c => (w c).2.2) = Z w := by simp only [hZdef]
    rw [hZw]
    have hhP : 1 ≤ h * P := by
      have : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 (by linarith)
      linarith
    by_cases hcase : 8 * h ≤ b / u
    · have hr : b / u ≤ 1 / 8 := by
        rw [div_le_iff₀ hu0]
        linarith
      have h1 := H2 (P * m * 1) u h E (b / u) (Z w) hsc hcase hr ?_
      · refine tileGuard_potForm_mono h1 ?_
        have h2 : C' * (b / u)⁻¹ ^ 2 = C' * b⁻¹ ^ 2 * u ^ 2 := by field_simp
        rw [h2]
        calc C' * b⁻¹ ^ 2 * u ^ 2 * h ^ 2 ≤ u * u ^ 2 * h ^ 2 := by gcongr
          _ = _ := by ring
      · intro x m₁ m₂ h1 h2 _ _ h3
        have hle : ∀ k : ℕ, (k : ℝ) ≤ max (m₁ : ℝ) m₂ → k ≤ P := fun k hk => by
          have h4 : h * (k : ℝ) ≤ h * P := by
            calc h * (k : ℝ) ≤ h * max (m₁ : ℝ) m₂ := by gcongr
              _ ≤ 4 * (b / u) := h3
              _ ≤ 1 := by linarith
              _ ≤ _ := hhP
          exact_mod_cast le_of_mul_le_mul_left h4 r3
        refine tileGuard_formOn_mono (hgood x m₁ m₂ h1 h2 (hle _ (le_max_left _ _))
          (hle _ (le_max_right _ _))) ?_
        calc C * Real.sqrt D * u * (h * max (m₁ : ℝ) m₂)
            ≤ C * Real.sqrt D * u * (4 * (b / u)) := by gcongr
          _ = c := by
              rw [hb]
              field_simp
    · push Not at hcase
      refine restart_potForm_sup fun x => ?_
      have hP1 : 1 ≤ P := Nat.pos_of_ne_zero (NeZero.ne P)
      have h1 := hgood x 1 1 le_rfl le_rfl hP1 hP1
      have e1 : h * max ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) = h := by simp
      rw [e1] at h1
      have h2 := tileGuard_point (by positivity) ⟨r3.le, r4⟩ h1
      have h3 : 1 ≤ 8 * h * u * b⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hb0]
        exact ((div_lt_iff₀ hu0).1 hcase).le
      calc |Z w x| ≤ 9 * (C * Real.sqrt D * u * h) := h2
        _ ≤ 9 * (C * Real.sqrt D * u * h) * (8 * h * u * b⁻¹) :=
            le_mul_of_one_le_right (by positivity) h3
        _ = 72 * C * Real.sqrt D * b⁻¹ * u ^ 2 * h ^ 2 := by ring
        _ ≤ u * u ^ 2 * h ^ 2 := by gcongr
        _ = _ := by ring

end AndersonEdge.Incoming
