module

public import Anderson2D.Evol.TypicalImprove
public import Anderson2D.Evol.ShiftIdentity
public import Anderson2D.Free.Real

/-!
# Tools of the bootstrap of §13.7

The Gaussian enlargement on the grid draws, the potential displacement from the draw distance,
the column overshoot at a grid step, the node `0` bound and the induction over nodes.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Norms in `μ` -/

section Norms

variable {L : ℕ} [NeZero L]

/-- `η Σ |f|^p ≥ 0`. -/
private lemma ft_sum_nonneg {η : ℝ} (hη : 0 ≤ η) (p : ℝ) (f : Site L → ℂ) :
    0 ≤ η * ∑ x, ‖f x‖ ^ p :=
  mul_nonneg hη (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)

/-- `‖f‖_{p,μ} ≥ 0`. -/
private lemma ft_muNorm_nonneg {η p : ℝ} (hη : 0 ≤ η) (f : Site L → ℂ) :
    0 ≤ muNorm L η p f :=
  Real.rpow_nonneg (ft_sum_nonneg hη p f) _

/-- `‖0‖_{p,μ} = 0` for `p ≠ 0`. -/
private lemma ft_muNorm_zero (η p : ℝ) (hp : p ≠ 0) : muNorm L η p (0 : Site L → ℂ) = 0 := by
  unfold muNorm
  simp [Real.zero_rpow hp, one_div, inv_ne_zero hp]

/-- `‖f‖_{2,μ} = √(η Σ |f|²)`. -/
private lemma ft_muNorm_two (η : ℝ) (f : Site L → ℂ) :
    muNorm L η 2 f = Real.sqrt (η * ∑ x, ‖f x‖ ^ 2) := by
  unfold muNorm
  rw [Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

/-- Pointwise domination `|a| ≤ c|b|` gives `‖a‖_{p,μ} ≤ c‖b‖_{p,μ}`. -/
private lemma ft_muNorm_le {η p c : ℝ} (hη : 0 ≤ η) (hp : 0 < p) (hc : 0 ≤ c)
    {a b : Site L → ℂ} (hab : ∀ x, ‖a x‖ ≤ c * ‖b x‖) :
    muNorm L η p a ≤ c * muNorm L η p b := by
  have h0 : ∑ x, ‖a x‖ ^ p ≤ c ^ p * ∑ x, ‖b x‖ ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Real.mul_rpow hc (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hab x) hp.le
  have h1 : η * ∑ x, ‖a x‖ ^ p ≤ c ^ p * (η * ∑ x, ‖b x‖ ^ p) := by
    calc η * ∑ x, ‖a x‖ ^ p ≤ η * (c ^ p * ∑ x, ‖b x‖ ^ p) :=
          mul_le_mul_of_nonneg_left h0 hη
      _ = c ^ p * (η * ∑ x, ‖b x‖ ^ p) := by ring
  calc muNorm L η p a ≤ (c ^ p * (η * ∑ x, ‖b x‖ ^ p)) ^ (1 / p) :=
        Real.rpow_le_rpow (ft_sum_nonneg hη p a) h1 (by positivity)
    _ = c * muNorm L η p b := by
        rw [Real.mul_rpow (Real.rpow_nonneg hc _) (ft_sum_nonneg hη p b),
          ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one, muNorm]

/-- Minkowski's inequality in `μ`: `|c| ≤ |a| + |b|` gives `‖c‖_{p,μ} ≤ ‖a‖_{p,μ} + ‖b‖_{p,μ}`
for `p ≥ 1`. -/
private lemma ft_muNorm_tri {η p : ℝ} (hη : 0 ≤ η) (hp : 1 ≤ p) {a b c : Site L → ℂ}
    (habc : ∀ x, ‖c x‖ ≤ ‖a x‖ + ‖b x‖) :
    muNorm L η p c ≤ muNorm L η p a + muNorm L η p b := by
  have hp0 : 0 < p := by linarith
  have hS : ∀ g : Site L → ℝ, (∀ x, 0 ≤ g x) → 0 ≤ ∑ x, g x ^ p := fun g hg =>
    Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hg x) _
  have hmono : muNorm L η p c ≤ (η * ∑ x, (‖a x‖ + ‖b x‖) ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (ft_sum_nonneg hη p c)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
        Real.rpow_le_rpow (norm_nonneg _) (habc x) hp0.le) hη) (by positivity)
  have hmk := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := fun x => ‖a x‖)
    (g := fun x => ‖b x‖) hp (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  refine hmono.trans ?_
  rw [Real.mul_rpow hη (hS _ fun x => add_nonneg (norm_nonneg _) (norm_nonneg _)), muNorm,
    muNorm, Real.mul_rpow hη (hS _ fun x => norm_nonneg _),
    Real.mul_rpow hη (hS _ fun x => norm_nonneg _), ← mul_add]
  exact mul_le_mul_of_nonneg_left hmk (Real.rpow_nonneg hη _)

end Norms

/-! ### Tools of the bootstrap -/

/-- The Gaussian enlargement after (13.29) on the grid draws: for any set `A` of draw
vectors whose preimage has probability at least `1/2`, the draws lie at Euclidean distance
`> √(2 log 2) + u` from every point of `A` with probability at most `e^{−u²/2}`. -/
theorem grid_enlarge {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (A : Set (Fin n → ι → ℝ))
    (hA : 1 / 2 ≤ (gridMeasure P).real {ω : GridSpace ι n Ωs | ω.2.1 ∈ A})
    (u : ℝ) (hu : 0 ≤ u) :
    (gridMeasure P).real {ω : GridSpace ι n Ωs | ∀ ξ ∈ A, Real.sqrt (2 * Real.log 2) + u <
      Real.sqrt (∑ j, ∑ i, (ω.2.1 j i - ξ j i) ^ 2)} ≤ Real.exp (-u ^ 2 / 2) := by
  have hpG : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hpM : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by
    unfold gridMeasure; infer_instance
  set e := MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : ι) => ℝ) with he
  set ν := stdGauss ((_ : Fin n) × ι) with hν
  have hmap : ν.map e = Measure.pi fun _ : Fin n => stdGauss ι := by
    have h := Measure.infinitePi_map_piCurry (X := fun (_ : Fin n) (_ : ι) => ℝ)
      (fun (_ : Fin n) (_ : ι) => gaussianReal 0 1)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  set π : GridSpace ι n Ωs → ((_ : Fin n) × ι → ℝ) := fun ω => e.symm ω.2.1 with hπdef
  have hπ : MeasurePreserving π (gridMeasure P) ν := by
    have a := measurePreserving_snd (μ := Measure.pi P)
      (ν := (Measure.pi fun _ : Fin n => stdGauss ι).prod (stdGauss ι))
    have b := measurePreserving_fst (μ := Measure.pi fun _ : Fin n => stdGauss ι)
      (ν := stdGauss ι)
    have c : MeasurePreserving e.symm (Measure.pi fun _ : Fin n => stdGauss ι) ν :=
      MeasurePreserving.symm e ⟨e.measurable, hmap⟩
    exact c.comp (b.comp a)
  -- the outer measure of a preimage is at most the outer measure of the set
  have hout : ∀ S : Set ((_ : Fin n) × ι → ℝ), (gridMeasure P).real (π ⁻¹' S) ≤ ν.real S := by
    intro S
    calc (gridMeasure P).real (π ⁻¹' S) ≤ (gridMeasure P).real (π ⁻¹' toMeasurable ν S) :=
          measureReal_mono (Set.preimage_mono (subset_toMeasurable _ _))
      _ = ν.real (toMeasurable ν S) :=
          hπ.measureReal_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
      _ = ν.real S := by rw [measureReal_def, measureReal_def, measure_toMeasurable]
  have hsum : ∀ (w : Fin n → ι → ℝ) (y : (_ : Fin n) × ι → ℝ),
      ∑ p, (e.symm w p - y p) ^ 2 = ∑ j, ∑ i, (w j i - e y j i) ^ 2 := fun w y => by
    rw [Fintype.sum_sigma]
    rfl
  have he_symm : ∀ w : Fin n → ι → ℝ, e (e.symm w) = w := fun w => e.apply_symm_apply w
  set B : Set ((_ : Fin n) × ι → ℝ) := e ⁻¹' A with hB
  set A' : Set ((_ : Fin n) × ι → ℝ) := closure B with hA'
  have hA'm : MeasurableSet A' := isClosed_closure.measurableSet
  have hA2 : 1 / 2 ≤ ν.real A' := by
    have hsub : {ω : GridSpace ι n Ωs | ω.2.1 ∈ A} ⊆ π ⁻¹' A' := fun ω hω => by
      refine subset_closure ?_
      change e (e.symm ω.2.1) ∈ A
      rw [he_symm]
      exact hω
    calc (1 / 2 : ℝ) ≤ (gridMeasure P).real {ω : GridSpace ι n Ωs | ω.2.1 ∈ A} := hA
      _ ≤ (gridMeasure P).real (π ⁻¹' A') := measureReal_mono hsub
      _ = ν.real A' := hπ.measureReal_preimage hA'm.nullMeasurableSet
  set c : ℝ := Real.sqrt (2 * Real.log 2) with hc
  set E1 : Set (GridSpace ι n Ωs) := {ω | ∀ ξ ∈ A, c + u <
      Real.sqrt (∑ j, ∑ i, (ω.2.1 j i - ξ j i) ^ 2)} with hE1
  -- the bound below every `u' ∈ [0, u)`
  have hbound : ∀ u' : ℝ, 0 ≤ u' → u' < u → (gridMeasure P).real E1 ≤ Real.exp (-u' ^ 2 / 2) := by
    intro u' hu'0 hu'u
    have hG := gauss_enlarge A' hA'm hA2 u' hu'0
    refine le_trans ?_ hG
    refine le_trans (measureReal_mono ?_) (hout _)
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    intro y hy
    set f : ((_ : Fin n) × ι → ℝ) → ℝ := fun y => Real.sqrt (∑ p, (π ω p - y p) ^ 2) with hf
    have hfc : Continuous f := by fun_prop
    have hBsub : B ⊆ {y | c + u ≤ f y} := fun y hyB => by
      simp only [Set.mem_ofPred_eq, hf, hπdef, hsum]
      exact (hω (e y) hyB).le
    have hcl : A' ⊆ {y | c + u ≤ f y} :=
      closure_minimal hBsub (isClosed_le continuous_const hfc)
    have h1 : c + u ≤ f y := hcl hy
    simp only [hf] at h1
    linarith
  rcases eq_or_lt_of_le hu with h0 | hpos
  · subst h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    exact measureReal_le_one
  · have hlim : Filter.Tendsto (fun v : ℝ => Real.exp (-v ^ 2 / 2)) (nhdsWithin u (Set.Iio u))
        (nhds (Real.exp (-u ^ 2 / 2))) :=
      ((by fun_prop : Continuous fun v : ℝ => Real.exp (-v ^ 2 / 2)).tendsto u).mono_left
        nhdsWithin_le_nhds
    have hev : ∀ᶠ v in nhdsWithin u (Set.Iio u), (gridMeasure P).real E1 ≤
        Real.exp (-v ^ 2 / 2) := by
      filter_upwards [Ioo_mem_nhdsLT hpos] with v hv
      exact hbound v hv.1.le hv.2
    exact ge_of_tendsto hlim hev

/-- The sum of the step variances is at most `γ`. -/
private lemma ft_sum_stepVar {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) :
    (∀ j, 0 ≤ g.stepVar γ j) ∧ ∑ j : Fin n, g.stepVar γ j ≤ γ := by
  set f : ℕ → ℝ := fun j => remVar γ (gridTime g j) with hf
  have hv : ∀ j : Fin n, g.stepVar γ j = f j - f (j + 1) := fun j => by
    have h1 : gridTime g j = g.time j.castSucc := by
      simp only [gridTime]
      congr 1
      ext
      simp
    have h2 : gridTime g (j + 1) = g.time j.succ := by
      simp only [gridTime]
      congr 1
      ext
      simp
    simp only [hf, GridNodes.stepVar, h1, h2]
  refine ⟨fun j => ?_, ?_⟩
  · rw [hv]
    simp only [hf, remVar]
    obtain ⟨-, -, hΔ, -, -⟩ := typicalImproveSteps_time g j
    have := Real.exp_le_exp.2 (neg_le_neg (show gridTime g j ≤ gridTime g (j + 1) by linarith))
    nlinarith
  · rw [Finset.sum_congr rfl fun j _ => hv j,
      Fin.sum_univ_eq_sum_range (fun j => f j - f (j + 1)) n, Finset.sum_range_sub']
    have h0 : f 0 = γ := by
      simp only [hf, gridTime, Nat.zero_min, remVar]
      rw [show (⟨0, _⟩ : Fin (n + 1)) = 0 from rfl, g.time_zero, neg_zero, Real.exp_zero, mul_one]
    have hn : 0 ≤ f n := mul_nonneg hγ.le (Real.exp_pos _).le
    linarith

/-- The potential displacement of §13.7: if the draws of two samples are at Euclidean distance
at most `R₀√Y`, then at every node the native potentials differ by `ηh` with
`‖h‖_{2,μ} ≤ R₀`, `η = γY`. -/
theorem grid_shiftNorm {n : ℕ} {Ωs : Fin (n + 1) → Type*} (g : GridNodes n) {γ Y R₀ : ℝ}
    (hγ : 0 < γ) (hY : 0 < Y) (ω y : GridSpace (Site l) n Ωs)
    (hd : Real.sqrt (∑ j, ∑ i, (ω.2.1 j i - y.2.1 j i) ^ 2) ≤ R₀ * Real.sqrt Y) (k : ℕ) :
    muNorm l (γ * Y) 2
      (fun i => (((gridX g γ k ω i - gridX g γ k y i) / (γ * Y) : ℝ) : ℂ)) ≤ R₀ := by
  obtain ⟨hv0, hvs⟩ := ft_sum_stepVar g hγ
  have hηY : 0 < γ * Y := mul_pos hγ hY
  have hR₀ : 0 ≤ R₀ := by
    have h1 := (Real.sqrt_nonneg _).trans hd
    exact nonneg_of_mul_nonneg_left h1 (Real.sqrt_pos.2 hY)
  set a : Fin n → ℝ := fun j => if (j : ℕ) < k then Real.sqrt (g.stepVar γ j) else 0 with ha
  set S : ℝ := ∑ j, ∑ i, (ω.2.1 j i - y.2.1 j i) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSle : S ≤ R₀ ^ 2 * Y := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2
    rwa [Real.sq_sqrt hS0, mul_pow, Real.sq_sqrt hY.le] at h1
  have hdiff : ∀ i, gridX g γ k ω i - gridX g γ k y i =
      ∑ j, a j * (ω.2.1 j i - y.2.1 j i) := fun i => by
    simp only [gridX, ← Finset.sum_sub_distrib, ha]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have ha2 : ∑ j, a j ^ 2 ≤ γ := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hvs
    simp only [ha]
    split_ifs
    · rw [Real.sq_sqrt (hv0 j)]
    · simpa using hv0 j
  have hX : ∑ i, (gridX g γ k ω i - gridX g γ k y i) ^ 2 ≤ γ * S := by
    calc ∑ i, (gridX g γ k ω i - gridX g γ k y i) ^ 2
        ≤ ∑ i, (∑ j, a j ^ 2) * ∑ j, (ω.2.1 j i - y.2.1 j i) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [hdiff]
            exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ ∑ i, γ * ∑ j, (ω.2.1 j i - y.2.1 j i) ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ha2
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = γ * S := by rw [← Finset.mul_sum, hS, Finset.sum_comm]
  rw [ft_muNorm_two]
  have e : (γ * Y) * ∑ i, ‖((((gridX g γ k ω i - gridX g γ k y i) / (γ * Y) : ℝ)) : ℂ)‖ ^ 2 =
      (∑ i, (gridX g γ k ω i - gridX g γ k y i) ^ 2) / (γ * Y) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div]
    field_simp
  rw [e, Real.sqrt_le_left hR₀, div_le_iff₀ hηY]
  calc ∑ i, (gridX g γ k ω i - gridX g γ k y i) ^ 2 ≤ γ * S := hX
    _ ≤ γ * (R₀ ^ 2 * Y) := mul_le_mul_of_nonneg_left hSle hγ.le
    _ = R₀ ^ 2 * (γ * Y) := by ring

/-! ### One grid step of the resolvent and of the column tests -/

section Step

variable {L : ℕ} [NeZero L]

/-- `‖1‖_{p,μ} ≤ 2L²` for `0 ≤ η ≤ 1` and `p ≥ 1`. -/
private lemma ft_muNorm_one {η p : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hp : 1 ≤ p) :
    muNorm L η p (fun _ => (1 : ℂ)) ≤ 2 * (L : ℝ) ^ 2 := by
  have hN : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := typicalImproveSteps_card
  have hN1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    nlinarith
  have e : muNorm L η p (fun _ => (1 : ℂ)) = (η * (L : ℝ) ^ 2) ^ (1 / p) := by
    simp only [muNorm, norm_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, hN]
  rw [e]
  set x := η * (L : ℝ) ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hxN : x ≤ (L : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hη1 (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 2)
    linarith
  have hp1 : 1 / p ≤ 1 := by rw [div_le_one (by linarith)]; exact hp
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx0 h (by positivity : (0 : ℝ) ≤ 1 / p)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hp1
    rw [Real.rpow_one] at this
    linarith

/-- A pointwise bound `|f| ≤ c` gives `‖f‖_{p,μ} ≤ 2L²c` for `0 ≤ η ≤ 1` and `p ≥ 1`. -/
private lemma ft_muNorm_sup {η p c : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hp : 1 ≤ p) (hc : 0 ≤ c)
    {f : Site L → ℂ} (hf : ∀ x, ‖f x‖ ≤ c) : muNorm L η p f ≤ 2 * (L : ℝ) ^ 2 * c := by
  have h := ft_muNorm_le (L := L) (η := η) (p := p) hη (by linarith) hc
    (b := fun _ => (1 : ℂ)) (a := f) fun x => by rw [norm_one, mul_one]; exact hf x
  calc muNorm L η p f ≤ c * muNorm L η p (fun _ => (1 : ℂ)) := h
    _ ≤ c * (2 * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (ft_muNorm_one hη hη1 hp) hc
    _ = 2 * (L : ℝ) ^ 2 * c := by ring

/-- A kernel with entries at most `κ` maps `L²(μ)` to `L²(μ)` with norm at most `κL²`, for
`0 < η ≤ 1`. -/
private lemma ft_muApply_small {η κ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hκ : 0 ≤ κ)
    {K : Matrix (Site L) (Site L) ℂ} (hK : ∀ x y, ‖K x y‖ ≤ κ) (f : Site L → ℂ) :
    muNorm L η 2 (muApply L η K f) ≤ κ * (L : ℝ) ^ 2 * muNorm L η 2 f := by
  have hN : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := typicalImproveSteps_card
  set N : ℝ := (L : ℝ) ^ 2 with hNdef
  have hN0 : 0 ≤ N := by positivity
  set S : ℝ := ∑ y, ‖f y‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ y, ‖f y‖) ^ 2 ≤ N * S := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun y => ‖f y‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hN] at h
    exact h
  have hpt : ∀ x, ‖muApply L η K f x‖ ^ 2 ≤ η ^ 2 * κ ^ 2 * (N * S) := fun x => by
    have h1 : ‖muApply L η K f x‖ ≤ η * (κ * ∑ y, ‖f y‖) := by
      simp only [muApply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
      refine mul_le_mul_of_nonneg_left ?_ hη.le
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hK x y) (norm_nonneg _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc ‖muApply L η K f x‖ ^ 2 ≤ (η * (κ * ∑ y, ‖f y‖)) ^ 2 := h2
      _ = η ^ 2 * κ ^ 2 * (∑ y, ‖f y‖) ^ 2 := by ring
      _ ≤ η ^ 2 * κ ^ 2 * (N * S) := mul_le_mul_of_nonneg_left hcs (by positivity)
  have hsum : η * ∑ x, ‖muApply L η K f x‖ ^ 2 ≤ (κ * N) ^ 2 * (η * S) := by
    have h1 : ∑ x, ‖muApply L η K f x‖ ^ 2 ≤ N * (η ^ 2 * κ ^ 2 * (N * S)) := by
      refine (Finset.sum_le_sum fun x _ => hpt x).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    have hη2 : η ^ 2 ≤ 1 := by nlinarith
    calc η * ∑ x, ‖muApply L η K f x‖ ^ 2 ≤ η * (N * (η ^ 2 * κ ^ 2 * (N * S))) :=
          mul_le_mul_of_nonneg_left h1 hη.le
      _ = η ^ 2 * ((κ * N) ^ 2 * (η * S)) := by ring
      _ ≤ 1 * ((κ * N) ^ 2 * (η * S)) :=
          mul_le_mul_of_nonneg_right hη2 (by positivity)
      _ = (κ * N) ^ 2 * (η * S) := one_mul _
  rw [ft_muNorm_two, ft_muNorm_two]
  calc Real.sqrt (η * ∑ x, ‖muApply L η K f x‖ ^ 2) ≤ Real.sqrt ((κ * N) ^ 2 * (η * S)) :=
        Real.sqrt_le_sqrt hsum
    _ = κ * N * Real.sqrt (η * S) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hκ hN0)]

/-- A kernel bound survives a perturbation with entries at most `κ`. -/
private lemma ft_muBounded_add {η C κ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hκ : 0 ≤ κ)
    {K D : Matrix (Site L) (Site L) ℂ} (hKC : MuBounded L η 2 2 C K)
    (hD : ∀ x y, ‖D x y‖ ≤ κ) : MuBounded L η 2 2 (C + κ * (L : ℝ) ^ 2) (K + D) := by
  intro f
  have hsplit : ∀ x, muApply L η (K + D) f x = muApply L η K f x + muApply L η D f x := by
    intro x
    simp only [muApply, Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  calc muNorm L η 2 (muApply L η (K + D) f)
      ≤ muNorm L η 2 (muApply L η K f) + muNorm L η 2 (muApply L η D f) :=
        ft_muNorm_tri hη.le one_le_two fun x => by rw [hsplit]; exact norm_add_le _ _
    _ ≤ C * muNorm L η 2 f + κ * (L : ℝ) ^ 2 * muNorm L η 2 f :=
        add_le_add (hKC f) (ft_muApply_small hη hη1 hκ hD f)
    _ = (C + κ * (L : ℝ) ^ 2) * muNorm L η 2 f := by ring

/-- `0 ≤ p_u(x) ≤ 𝔪` when `1/𝔪 ≤ η` and `𝔪 ≥ 1`. -/
private lemma ft_colProfile_le {z : ℂ} {𝔪 : ℝ} (h𝔪 : 1 ≤ 𝔪) (hz : 1 / 𝔪 ≤ z.im)
    (u x : Site L) : 0 ≤ colProfile L z u x ∧ colProfile L z u x ≤ 𝔪 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hη : 0 < z.im := lt_of_lt_of_le (by positivity) hz
  have hw : 1 ≤ crossWeight L x u := by
    unfold crossWeight
    have h1 : (0 : ℝ) ≤ (cyclicDist (x.1 + x.2) (u.1 + u.2) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (cyclicDist (x.1 - x.2) (u.1 - u.2) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hR : 0 < kernelRatio z := by
    unfold kernelRatio
    exact div_pos (by positivity) hη
  set t := z.im * crossWeight L x u with ht
  have ht0 : 0 < t := by positivity
  have htη : 1 / 𝔪 ≤ t := by
    have : z.im ≤ t := by
      have := mul_le_mul_of_nonneg_left hw hη.le
      linarith
    linarith
  obtain ⟨hlo, hhi⟩ := convProfile_bounds (kernelRatio z) hR t ht0 (1 / 32)
    ⟨le_rfl, by norm_num⟩
  refine ⟨le_trans (le_min (Real.rpow_nonneg ht0.le _) (inv_nonneg.2 ht0.le)) hlo, ?_⟩
  refine hhi.trans ?_
  calc t ^ (-(1 / 32 : ℝ)) ≤ (1 / 𝔪) ^ (-(1 / 32 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) htη (by norm_num)
    _ = 𝔪 ^ (1 / 32 : ℝ) := by
        rw [one_div, Real.inv_rpow h𝔪0.le, ← Real.rpow_neg h𝔪0.le, neg_neg]
    _ ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪 (by norm_num)
    _ = 𝔪 := Real.rpow_one 𝔪

end Step

/-- The Ward bounds at a positive root with `Im ν ≥ c > 0`: every column and every row of
`G = (H − E − β[ν])⁻¹` has `β c Σ|G|² ≤ Im ν`. -/
private lemma ft_ward {Z : Site l → ℝ} {E β c : ℝ} (hβ : 0 < β) {ν : Site l → ℂ}
    (hν : IsPositiveRoot (respHam Z) E β ν) (hc : ∀ x, c ≤ (ν x).im) (i : Site l) :
    β * c * ∑ a, ‖(fieldPencil (respHam Z) E β ν)⁻¹ a i‖ ^ 2 ≤ (ν i).im ∧
      β * c * ∑ a, ‖(fieldPencil (respHam Z) E β ν)⁻¹ i a‖ ^ 2 ≤ (ν i).im := by
  set G := (fieldPencil (respHam Z) E β ν)⁻¹ with hG
  set A := respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hAdef
  have hA : A.IsHermitian :=
    (gen_herm Z).sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hK : fieldPencil (respHam Z) E β ν = A - diagonal (fun z => (β : ℂ) * ν z) := by
    rw [fieldPencil, ← diagonal_smul]
    rfl
  have hKG : (A - diagonal (fun z => (β : ℂ) * ν z)) * G = 1 := by
    rw [← hK, hG]
    exact mul_nonsing_inv _ hν.1
  have hGi : G i i = ν i := (hν.2.1 i).symm
  have hcol := Ward.weighted_column hA hKG i
  have hrow := Ward.weighted_row hA hKG i
  rw [hGi] at hcol hrow
  have key : ∀ w : Site l → ℝ, (∀ a, 0 ≤ w a) →
      β * c * ∑ a, w a ≤ ∑ a, ((β : ℂ) * ν a).im * w a := fun w hw => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Complex.im_ofReal_mul]
    have := mul_le_mul_of_nonneg_left (hc a) hβ.le
    exact mul_le_mul_of_nonneg_right this (hw a)
  exact ⟨by rw [hcol]; exact key _ fun a => sq_nonneg _,
    by rw [hrow]; exact key _ fun a => sq_nonneg _⟩

/-- One grid step of the resolvent: for two positive roots, the entries of `G' − G` are at most
`d (Σ_a|G'_ia|² + Σ_a|G_aj|²)/2`, where `d` bounds the diagonal of the pencil difference. -/
private lemma ft_resolvent_step {Z Z' : Site l → ℝ} {E β β' dm : ℝ} {ν ν' : Site l → ℂ}
    (hν : IsPositiveRoot (respHam Z) E β ν) (hν' : IsPositiveRoot (respHam Z') E β' ν')
    (hd : ∀ a, ‖((Z a - Z' a : ℝ) : ℂ) - (β : ℂ) * ν a + (β' : ℂ) * ν' a‖ ≤ dm)
    (hdm : 0 ≤ dm) (i j : Site l) :
    ‖(fieldPencil (respHam Z') E β' ν')⁻¹ i j - (fieldPencil (respHam Z) E β ν)⁻¹ i j‖ ≤
      dm * (((∑ a, ‖(fieldPencil (respHam Z') E β' ν')⁻¹ i a‖ ^ 2) +
        ∑ a, ‖(fieldPencil (respHam Z) E β ν)⁻¹ a j‖ ^ 2) / 2) := by
  set P := fieldPencil (respHam Z) E β ν with hP
  set P' := fieldPencil (respHam Z') E β' ν' with hP'
  set D : Site l → ℂ := fun a => ((Z a - Z' a : ℝ) : ℂ) - (β : ℂ) * ν a + (β' : ℂ) * ν' a
    with hD
  have hPP : P - P' = diagonal D := by
    ext a b
    simp only [hP, hP', fieldPencil, respHam, hD, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      push_cast
      ring
    · ring
  have hdiff : P'⁻¹ - P⁻¹ = P'⁻¹ * diagonal D * P⁻¹ := by
    have h1 : P * P⁻¹ = 1 := mul_nonsing_inv _ hν.1
    have h2 : P'⁻¹ * P' = 1 := nonsing_inv_mul _ hν'.1
    rw [← hPP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h1, h2, Matrix.mul_one,
      Matrix.one_mul]
  have he : P'⁻¹ i j - P⁻¹ i j = ∑ a, P'⁻¹ i a * D a * P⁻¹ a j := by
    rw [← Matrix.sub_apply, hdiff, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have hr : dm * (((∑ a, ‖P'⁻¹ i a‖ ^ 2) + ∑ a, ‖P⁻¹ a j‖ ^ 2) / 2) =
      ∑ a, dm * ((‖P'⁻¹ i a‖ ^ 2 + ‖P⁻¹ a j‖ ^ 2) / 2) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  rw [hr]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_mul, norm_mul]
  have h1 : ‖P'⁻¹ i a‖ * ‖P⁻¹ a j‖ ≤ (‖P'⁻¹ i a‖ ^ 2 + ‖P⁻¹ a j‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖P'⁻¹ i a‖ - ‖P⁻¹ a j‖)]
  calc ‖P'⁻¹ i a‖ * ‖D a‖ * ‖P⁻¹ a j‖ = ‖D a‖ * (‖P'⁻¹ i a‖ * ‖P⁻¹ a j‖) := by ring
    _ ≤ dm * ((‖P'⁻¹ i a‖ ^ 2 + ‖P⁻¹ a j‖ ^ 2) / 2) :=
        mul_le_mul (hd a) h1 (by positivity) hdm

/-- The node conditions of the claim after (13.7) give a positive root with
`‖ν − m‖_∞ ≤ Y/8`. -/
private lemma ft_margin {E 𝔪 cg : ℝ} {m : ℂ} {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hY : 0 < m.im) (h : comparisonNode_margin E 𝔪 cg m p ν) :
    IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν ∧ ∀ x, ‖ν x - m‖ ≤ m.im / 8 := by
  obtain ⟨hroot, hsup, -⟩ := h
  refine ⟨hroot, fun x => ?_⟩
  have h1 := (le_ciSup (Finite.bddAbove_range
    (fun x => ‖(clData E (1 / 𝔪) m.im p ν).ν x - m / (m.im : ℂ)‖)) x).trans hsup
  simp only [clData] at h1
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY,
    div_le_iff₀ hY] at h1
  linarith

/-- At a node in the window: `‖ν‖_∞ ≤ 2𝔪`, and every column and row of `G` has squared
`ℓ²` norm at most `3𝔪⁹`, when `Y ≥ 1`, `‖m‖ + Y/8 ≤ 2𝔪` and `e^s ≤ 𝔪⁷`. -/
private lemma ft_node {E 𝔪 s : ℝ} {m : ℂ} {Z : Site l → ℝ} {ν : Site l → ℂ} (h𝔪 : 1 ≤ 𝔪)
    (hY : 1 ≤ m.im) (hm : ‖m‖ + m.im / 8 ≤ 2 * 𝔪) (hs : Real.exp s ≤ 𝔪 ^ 7)
    (hroot : IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) s) ν)
    (hnear : ∀ x, ‖ν x - m‖ ≤ m.im / 8) :
    (∀ x, ‖ν x‖ ≤ 2 * 𝔪) ∧ ∀ i,
      ∑ a, ‖(fieldPencil (respHam Z) E (remVar (1 / 𝔪) s) ν)⁻¹ a i‖ ^ 2 ≤ 3 * 𝔪 ^ 9 ∧
      ∑ a, ‖(fieldPencil (respHam Z) E (remVar (1 / 𝔪) s) ν)⁻¹ i a‖ ^ 2 ≤ 3 * 𝔪 ^ 9 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hν : ∀ x, ‖ν x‖ ≤ 2 * 𝔪 := fun x => by
    have h1 : ‖ν x‖ ≤ ‖m‖ + ‖ν x - m‖ := by
      have := norm_add_le m (ν x - m)
      rwa [add_sub_cancel] at this
    linarith [hnear x]
  have him : ∀ x, 7 / 8 ≤ (ν x).im := fun x => by
    have h1 := Complex.abs_im_le_norm (ν x - m)
    rw [Complex.sub_im] at h1
    have h2 := (abs_le.1 (h1.trans (hnear x))).1
    linarith
  set β := remVar (1 / 𝔪) s with hβ
  have hβ0 : 0 < β := mul_pos (by positivity) (Real.exp_pos _)
  have hβ8 : 1 ≤ β * 𝔪 ^ 8 := by
    have e : β * 𝔪 ^ 8 = Real.exp (-s) * 𝔪 ^ 7 := by
      rw [hβ, remVar]
      field_simp
    rw [e]
    have h1 : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 := mul_le_mul_of_nonneg_left hs (Real.exp_pos (-s)).le
    linarith
  refine ⟨hν, fun i => ?_⟩
  obtain ⟨hc, hr⟩ := ft_ward hβ0 hroot him i
  have hi : (ν i).im ≤ 2 * 𝔪 := (Complex.im_le_norm _).trans (hν i)
  have key : ∀ S : ℝ, 0 ≤ S → β * (7 / 8) * S ≤ 2 * 𝔪 → S ≤ 3 * 𝔪 ^ 9 := fun S hS h => by
    have h1 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 𝔪 ^ 8)
    have h2 : 7 / 8 * S ≤ β * 𝔪 ^ 8 * (7 / 8 * S) := by
      have := mul_le_mul_of_nonneg_right hβ8 (by positivity : (0 : ℝ) ≤ 7 / 8 * S)
      linarith
    have h3 : β * 𝔪 ^ 8 * (7 / 8 * S) = β * (7 / 8) * S * 𝔪 ^ 8 := by ring
    have h4 : 2 * 𝔪 * 𝔪 ^ 8 = 2 * 𝔪 ^ 9 := by ring
    have h5 : 0 ≤ 𝔪 ^ 9 := by positivity
    linarith
  exact ⟨key _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hc.trans hi),
    key _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hr.trans hi)⟩

/-- `V^{−8}` and `V^{−19}` steps are below `V^{−4}` after the factor `6V𝔪^{11}`, for `V ≥ 256`
and `𝔪^{11} ≤ V²`. -/
private lemma ft_arith {V 𝔪 dm : ℝ} (hV : 256 ≤ V) (h11 : 𝔪 ^ 11 ≤ V ^ 2)
    (hdm0 : 0 ≤ dm) (hdm : dm ≤ 2 * V ^ (-(8 : ℝ)) + V ^ (-(19 : ℝ))) :
    2 * V * (𝔪 ^ 2 * (dm * (3 * 𝔪 ^ 9))) ≤ V ^ (-(4 : ℝ)) := by
  have hV0 : 0 < V := by linarith
  have hconv : ∀ k : ℕ, V ^ (-(k : ℝ)) = V⁻¹ ^ k := fun k => by
    rw [Real.rpow_neg hV0.le, Real.rpow_natCast, inv_pow]
  have e8 : V ^ (-(8 : ℝ)) = V⁻¹ ^ 8 := by exact_mod_cast hconv 8
  have e19 : V ^ (-(19 : ℝ)) = V⁻¹ ^ 19 := by exact_mod_cast hconv 19
  have e4 : V ^ (-(4 : ℝ)) = V⁻¹ ^ 4 := by exact_mod_cast hconv 4
  rw [e8, e19] at hdm
  rw [e4]
  set u := V⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hV0
  have hVu : V * u = 1 := mul_inv_cancel₀ hV0.ne'
  have hu1 : 18 * u ≤ 1 := by
    rw [hu, ← div_eq_mul_inv, div_le_one hV0]
    linarith
  have hule : u ≤ 1 := by linarith
  have h1 : 2 * V * (𝔪 ^ 2 * (dm * (3 * 𝔪 ^ 9))) = 6 * V * 𝔪 ^ 11 * dm := by ring
  have h2 : 6 * V * 𝔪 ^ 11 * dm ≤ 6 * V * V ^ 2 * dm :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h11 (by positivity)) hdm0
  have h3 : 6 * V * V ^ 2 * dm ≤ 6 * V ^ 3 * (2 * u ^ 8 + u ^ 19) := by
    have := mul_le_mul_of_nonneg_left hdm (by positivity : (0 : ℝ) ≤ 6 * V ^ 3)
    nlinarith
  have e5 : V ^ 3 * u ^ 8 = u ^ 5 := by
    rw [show u ^ 8 = u ^ 3 * u ^ 5 by ring, ← mul_assoc, ← mul_pow, hVu, one_pow, one_mul]
  have e16 : V ^ 3 * u ^ 19 = u ^ 16 := by
    rw [show u ^ 19 = u ^ 3 * u ^ 16 by ring, ← mul_assoc, ← mul_pow, hVu, one_pow, one_mul]
  have h4 : 6 * V ^ 3 * (2 * u ^ 8 + u ^ 19) = 12 * u ^ 5 + 6 * u ^ 16 := by
    linear_combination 12 * e5 + 6 * e16
  have h5 : u ^ 16 ≤ u ^ 5 := pow_le_pow_of_le_one hu0.le hule (by norm_num)
  have h6 : 18 * u ^ 5 ≤ u ^ 4 := by
    have := mul_le_mul_of_nonneg_right hu1 (by positivity : (0 : ℝ) ≤ u ^ 4)
    nlinarith
  rw [h1]
  linarith

/-- The column overshoot at a grid step: in the window, if node `k` passes the node tests at
level `T₁`, node `k + 1` is good with `s_{k+1} ≤ C_T log 𝔪`, and the step from `k` to `k + 1`
has `‖X_{k+1} − X_k‖_∞ + Δs_k < V^{−A_r}` with `A_r ≥ A_{ov}`, then the three column tests
(13.18) hold at node `k + 1` at level `T₁ + V^{−4}`. -/
theorem fixed_overshoot (aE : ℝ) (haE : 0 < aE) : ∀ CT aρ : ℝ, CT ≤ 7 → 19 ≤ aρ →
    ∃ Aov 𝔪₀ : ℝ, 0 ≤ Aov ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (ω : GridSpace (Site l) n Ωs) (cg T₁ Ar : ℝ) (k : ℕ),
    Aov ≤ Ar → gridTime g (k + 1) ≤ CT * Real.log 𝔪 →
    typNode E 𝔪 cg ρ m g T₁ T₁ T₁ ω k → comparisonStep_good E 𝔪 cg ρ m g ω (k + 1) →
    ‖gridX g (1 / 𝔪) (k + 1) ω - gridX g (1 / 𝔪) k ω‖ + (gridTime g (k + 1) - gridTime g k) <
      V ^ (-Ar) →
    ColTests l z (typData E 𝔪 ρ m g ω (k + 1)).G (T₁ + V ^ (-(4 : ℝ))) (T₁ + V ^ (-(4 : ℝ)))
      (T₁ + V ^ (-(4 : ℝ))) := by
  intro CT aρ hCT haρ
  obtain ⟨𝔪w, -, hW⟩ := typicalImproveSteps_window aE haE
  set cY : ℝ := min aE 1 / (4 * Real.pi) with hcY
  have hcY0 : 0 < cY := div_pos (lt_min haE one_pos) (by positivity)
  refine ⟨8, max (max 𝔪w (Real.exp (1 / cY))) 2, by norm_num, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm z V ρ n Ωs _ g ω cg T₁ Ar k hAr hsT hnode hgood hstep
  have h𝔪w : 𝔪w ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪e : Real.exp (1 / cY) ≤ 𝔪 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  obtain ⟨hYlo, hYhi, hre⟩ := hW 𝔪 h𝔪w l hl E hE m hm
  -- the window: `Y ≥ 1`, `‖m‖ + Y/8 ≤ 2𝔪`, `1/𝔪 ≤ η ≤ 1`
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hlog1 : Real.log 𝔪 ≤ 𝔪 - 1 := Real.log_le_sub_one_of_pos h𝔪0
  have hY1 : 1 ≤ m.im := by
    have h1 : 1 / cY ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪0).2 h𝔪e
    have h2 : cY * (1 / cY) ≤ cY * Real.log 𝔪 := mul_le_mul_of_nonneg_left h1 hcY0.le
    rw [mul_one_div_cancel hcY0.ne'] at h2
    linarith
  have hY0 : 0 < m.im := by linarith
  have hmn : ‖m‖ + m.im / 8 ≤ 2 * 𝔪 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY0] at h1
    linarith
  have hzim : z.im = 1 / 𝔪 * m.im := by
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
  have hη0 : 0 < z.im := by rw [hzim]; positivity
  have hη1 : z.im ≤ 1 := by
    rw [hzim, one_div, inv_mul_le_iff₀ h𝔪0]
    linarith
  have hηlo : 1 / 𝔪 ≤ z.im := by
    rw [hzim]
    have := mul_le_mul_of_nonneg_left hY1 (by positivity : (0 : ℝ) ≤ 1 / 𝔪)
    linarith
  -- the side: `𝔪⁸ ≤ V`, `V ≥ 256`
  have hVdef : V = (l : ℝ) ^ 2 := rfl
  have hm8 : 𝔪 ^ 8 ≤ V := by
    have := pow_le_pow_left₀ (by positivity) hl 2
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ (l : ℝ) ^ 2 := this
  have h256 : (256 : ℝ) ≤ 𝔪 ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) h𝔪2 8
    norm_num at this
    exact this
  have hV256 : 256 ≤ V := h256.trans hm8
  have hV1 : 1 ≤ V := by linarith
  have h11 : 𝔪 ^ 11 ≤ V ^ 2 := by
    have h1 : 𝔪 ^ 11 ≤ 𝔪 ^ 16 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    have h2 : 𝔪 ^ 16 = (𝔪 ^ 8) ^ 2 := by ring
    have h3 := pow_le_pow_left₀ (by positivity) hm8 2
    linarith
  -- the times
  obtain ⟨hs0, -, hΔ0, -, -⟩ := typicalImproveSteps_time g k
  set s := gridTime g k with hs
  set s' := gridTime g (k + 1) with hs'
  have hs'7 : s' ≤ 7 * Real.log 𝔪 := hsT.trans (mul_le_mul_of_nonneg_right hCT hlog0)
  have hexp7 : Real.exp (7 * Real.log 𝔪) = 𝔪 ^ 7 := by
    rw [show 7 * Real.log 𝔪 = Real.log (𝔪 ^ 7) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have he' : Real.exp s' ≤ 𝔪 ^ 7 := hexp7 ▸ Real.exp_le_exp.2 hs'7
  have he : Real.exp s ≤ 𝔪 ^ 7 := le_trans (Real.exp_le_exp.2 (by linarith)) he'
  set β := remVar (1 / 𝔪) s with hβ
  set β' := remVar (1 / 𝔪) s' with hβ'
  have hβ'0 : 0 ≤ β' := mul_nonneg (by positivity) (Real.exp_pos _).le
  have hβ'1 : β' ≤ 1 := by
    have h1 : Real.exp (-s') ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪1
    calc β' = 1 / 𝔪 * Real.exp (-s') := rfl
      _ ≤ 1 * 1 := mul_le_mul h2 h1 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hββ' : |β' - β| ≤ (s' - s) / 𝔪 := by
    have h1 : Real.exp (-s') ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-s') = Real.exp (-s) * Real.exp (-(s' - s)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 := Real.add_one_le_exp (-(s' - s))
    have h4 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 : Real.exp (-s) - Real.exp (-s') ≤ s' - s := by
      rw [h2]
      have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-s)).le
      nlinarith [Real.exp_pos (-s)]
    rw [abs_sub_comm, abs_of_nonneg]
    · calc β - β' = (Real.exp (-s) - Real.exp (-s')) / 𝔪 := by
            simp only [hβ, hβ', remVar]; ring
        _ ≤ (s' - s) / 𝔪 := div_le_div_of_nonneg_right h5 h𝔪0.le
    · simp only [hβ, hβ', remVar]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / 𝔪)
      linarith
  -- the roots at the two nodes
  obtain ⟨⟨hsome0, hmarg0⟩, hcol0⟩ := hnode
  obtain ⟨hsome1, hmarg1⟩ := hgood
  obtain ⟨ν0, hν0⟩ := Option.isSome_iff_exists.1 hsome0
  obtain ⟨ν1, hν1⟩ := Option.isSome_iff_exists.1 hsome1
  have hr1 : rootPath E (1 / 𝔪) ρ m g ω (k + 1) =
      contStep E (1 / 𝔪) ρ (gridX g (1 / 𝔪) (k + 1) ω, gridTime g (k + 1)) ν0 := by
    change (rootPath E (1 / 𝔪) ρ m g ω k).bind _ = _
    rw [hν0]
    rfl
  have hρstep := (contStep_spec (hr1 ▸ hν1)).2
  rw [hν0, Option.getD_some] at hmarg0
  rw [hν1, Option.getD_some] at hmarg1
  obtain ⟨hroot0, hnear0⟩ := ft_margin hY0 hmarg0
  obtain ⟨hroot1, hnear1⟩ := ft_margin hY0 hmarg1
  set X := gridX g (1 / 𝔪) k ω with hX
  set X' := gridX g (1 / 𝔪) (k + 1) ω with hX'
  obtain ⟨hνb0, hG0⟩ := ft_node h𝔪1 hY1 hmn he hroot0 hnear0
  obtain ⟨-, hG1⟩ := ft_node h𝔪1 hY1 hmn he' hroot1 hnear1
  set G := (fieldPencil (respHam X) E β ν0)⁻¹ with hGdef
  set G' := (fieldPencil (respHam X') E β' ν1)⁻¹ with hG'def
  have hGk : (typData E 𝔪 ρ m g ω k).G = G := by
    simp only [typData, branchData, hν0, Option.getD_some]
    rfl
  have hGk1 : (typData E 𝔪 ρ m g ω (k + 1)).G = G' := by
    simp only [typData, branchData, hν1, Option.getD_some]
    rfl
  rw [hGk] at hcol0
  rw [hGk1]
  -- the pencil difference and the entries of `G' − G`
  set dm : ℝ := ‖X' - X‖ + 2 * (s' - s) + ρ with hdm
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by positivity) _
  have hdm0 : 0 ≤ dm := by positivity
  have hd : ∀ a, ‖((X a - X' a : ℝ) : ℂ) - (β : ℂ) * ν0 a + (β' : ℂ) * ν1 a‖ ≤ dm := fun a => by
    have e : ((X a - X' a : ℝ) : ℂ) - (β : ℂ) * ν0 a + (β' : ℂ) * ν1 a =
        ((X a - X' a : ℝ) : ℂ) + ((β' : ℂ) * (ν1 a - ν0 a) + ((β' - β : ℝ) : ℂ) * ν0 a) := by
      push_cast
      ring
    have h1 : ‖((X a - X' a : ℝ) : ℂ)‖ ≤ ‖X' - X‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      have := norm_le_pi_norm (X' - X) a
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    have h2 : ‖(β' : ℂ) * (ν1 a - ν0 a)‖ ≤ ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ'0]
      calc β' * ‖ν1 a - ν0 a‖ ≤ 1 * ρ :=
            mul_le_mul hβ'1 (hρstep a) (norm_nonneg _) zero_le_one
        _ = ρ := one_mul ρ
    have h3 : ‖((β' - β : ℝ) : ℂ) * ν0 a‖ ≤ 2 * (s' - s) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |β' - β| * ‖ν0 a‖ ≤ (s' - s) / 𝔪 * (2 * 𝔪) :=
            mul_le_mul hββ' (hνb0 a) (norm_nonneg _) (by positivity)
        _ = 2 * (s' - s) := by field_simp
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h4 := norm_add_le ((β' : ℂ) * (ν1 a - ν0 a)) (((β' - β : ℝ) : ℂ) * ν0 a)
    simp only [hdm]
    linarith
  set δ : ℝ := dm * (3 * 𝔪 ^ 9) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hΔ : ∀ i j, ‖G' i j - G i j‖ ≤ δ := fun i j => by
    have h1 := ft_resolvent_step hroot0 hroot1 hd hdm0 i j
    have h2 : ((∑ a, ‖G' i a‖ ^ 2) + ∑ a, ‖G a j‖ ^ 2) / 2 ≤ 3 * 𝔪 ^ 9 := by
      linarith [(hG1 i).2, (hG0 j).1]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hdm0)
  -- the change of the three tests is below `V^{−4}`
  have hdmV : dm ≤ 2 * V ^ (-(8 : ℝ)) + V ^ (-(19 : ℝ)) := by
    have h1 : V ^ (-Ar) ≤ V ^ (-(8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg hAr)
    have h2 : ρ ≤ V ^ (-(19 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg haρ)
    have h3 : 0 ≤ ‖X' - X‖ := norm_nonneg _
    have h4 : ‖X' - X‖ + (s' - s) < V ^ (-Ar) := hstep
    simp only [hdm]
    linarith
  have hfin := ft_arith hV256 h11 hdm0 hdmV
  have hm2 : 1 ≤ 𝔪 ^ 2 := one_le_pow₀ h𝔪1
  have hext1 : 2 * V * δ ≤ V ^ (-(4 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ0 hm2)
      (by positivity : (0 : ℝ) ≤ 2 * V)
    linarith
  have hext2 : 2 * V * (𝔪 * δ) ≤ V ^ (-(4 : ℝ)) := by
    have h1 : 𝔪 * δ ≤ 𝔪 ^ 2 * δ := by
      have : 𝔪 ≤ 𝔪 ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hδ0
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * V)
    linarith
  have hext3 : 𝔪 ^ 2 * δ * V ≤ V ^ (-(4 : ℝ)) := by
    have h1 : 0 ≤ 𝔪 ^ 2 * δ * V := by positivity
    linarith
  have hP := ft_colProfile_le (L := l) h𝔪1 hηlo
  refine ⟨fun x => ?_, fun o x => ?_, fun o x => ?_⟩
  · -- `L'`
    have htri : muNorm l z.im 4 (wCol l z G' x) ≤
        muNorm l z.im 4 (wCol l z G x) + muNorm l z.im 4 (fun j => G' j x - G j x) :=
      ft_muNorm_tri hη0.le (by norm_num) fun j => by
        have e : wCol l z G' x j = wCol l z G x j + (G' j x - G j x) := by
          simp only [wCol]
          ring
        rw [e]
        exact norm_add_le _ _
    have hsm : muNorm l z.im 4 (fun j => G' j x - G j x) ≤ 2 * V * δ :=
      ft_muNorm_sup hη0.le hη1 (by norm_num) hδ0 fun j => hΔ j x
    linarith [hcol0.1 x]
  · -- `H'`
    have htri : muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) * wCol l z G' x j) ≤
        muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) * wCol l z G x j) +
          muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) * (G' j x - G j x)) :=
      ft_muNorm_tri hη0.le one_le_two fun j => by
        have e : (colProfile l z o j : ℂ) * wCol l z G' x j =
            (colProfile l z o j : ℂ) * wCol l z G x j +
              (colProfile l z o j : ℂ) * (G' j x - G j x) := by
          simp only [wCol]
          ring
        rw [e]
        exact norm_add_le _ _
    have hsm : muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) * (G' j x - G j x)) ≤
        2 * V * (𝔪 * δ) :=
      ft_muNorm_sup hη0.le hη1 one_le_two (by positivity) fun j => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP o j).1]
        exact mul_le_mul (hP o j).2 (hΔ j x) (norm_nonneg _) h𝔪0.le
    linarith [hcol0.2.1 o x]
  · -- `U'`
    have e : weightedKernel l (colProfile l z o) (colProfile l z x) G' =
        weightedKernel l (colProfile l z o) (colProfile l z x) G +
          weightedKernel l (colProfile l z o) (colProfile l z x) (G' - G) := by
      ext a b
      simp only [weightedKernel, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply]
      ring
    have hent : ∀ a b, ‖weightedKernel l (colProfile l z o) (colProfile l z x) (G' - G) a b‖ ≤
        𝔪 ^ 2 * δ := fun a b => by
      simp only [weightedKernel, Matrix.of_apply, Matrix.sub_apply, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hP o a).1, abs_of_nonneg (hP x b).1]
      calc colProfile l z o a * ‖G' a b - G a b‖ * colProfile l z x b ≤ 𝔪 * δ * 𝔪 :=
            mul_le_mul (mul_le_mul (hP o a).2 (hΔ a b) (norm_nonneg _) h𝔪0.le) (hP x b).2
              (hP x b).1 (by positivity)
        _ = 𝔪 ^ 2 * δ := by ring
    have hB := ft_muBounded_add hη0 hη1 (by positivity) (hcol0.2.2 o x) hent
    rw [e]
    intro f
    refine (hB f).trans (mul_le_mul_of_nonneg_right ?_ (ft_muNorm_nonneg hη0.le f))
    have : 𝔪 ^ 2 * δ * (l : ℝ) ^ 2 = 𝔪 ^ 2 * δ * V := rfl
    linarith

/-- Node `0` (§13.7): in the window, once the continuation from `m` succeeds at node `0`,
`G̃ = F` there, so `L' = H' = 0` and `U' ≤ C_U`. -/
theorem fixed_node0 (aE : ℝ) (haE : 0 < aE) : ∃ CU 𝔪₀ : ℝ, 0 < CU ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → ∀ ρ : ℝ, 0 ≤ ρ →
    ∀ {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (ω : GridSpace (Site l) n Ωs),
    (rootPath E (1 / 𝔪) ρ m g ω 0).isSome →
    ColTests l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) (typData E 𝔪 ρ m g ω 0).G 0 0 CU := by
  obtain ⟨r₀, hr₀, hK⟩ := realKernel_bound
  obtain ⟨CU, hCU, hK1⟩ := hK 1 one_pos
  obtain ⟨Cw, -, hW⟩ := freeRoot_window aE haE
  obtain ⟨𝔪w, hW'⟩ := hW r₀ hr₀
  obtain ⟨Ch, 𝔪₁, -, h0⟩ := typicalImproveSteps_node0 aE haE
  refine ⟨CU, max (max 𝔪w 𝔪₁) 1, hCU, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm ρ hρ n Ωs _ g ω hsome
  have h𝔪w : 𝔪w ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪₁ : 𝔪₁ ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  set z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m with hz
  obtain ⟨hη, hre, hηL, -⟩ := hW' 𝔪 h𝔪w l hl E hE m hm
  obtain ⟨hfix, -⟩ := h0 𝔪 h𝔪₁ l hl E hE m hm ρ hρ g ω hsome
  have hx0 : gridX g (1 / 𝔪) 0 ω = 0 := by
    funext x
    simp [gridX]
  have hs0 : gridTime g 0 = 0 := by
    simp only [gridTime, Nat.zero_min]
    exact g.time_zero
  obtain ⟨hinv, -⟩ := typicalImproveSteps_freePencil (l := l) E (1 / 𝔪) hγ m hm
  have hG : (typData E 𝔪 ρ m g ω 0).G = freeKernel l z := by
    simp only [typData, branchData, hfix, Option.getD_some, hx0, hs0]
    exact hinv
  have hR : realKernel l z 0 = freeKernel l z := by
    have e : hopping l + Matrix.diagonal (fun x => ((z.im * (0 : Site l → ℝ) x : ℝ) : ℂ)) -
        z • (1 : Matrix (Site l) (Site l) ℂ) = hopping l - z • 1 := by
      simp
    rw [realKernel, e]
    exact Matrix.inv_eq_right_inv (hopping_sub_smul_mul_freeKernel z hη.ne')
  have hw : ∀ x, wCol l z (freeKernel l z) x = 0 := fun x => by
    funext j
    simp [wCol]
  have hh0 : muNorm l z.im 2 (fun y => (((0 : Site l → ℝ) y : ℝ) : ℂ)) ≤ 1 := by
    have e : (fun y => (((0 : Site l → ℝ) y : ℝ) : ℂ)) = 0 := by
      funext y
      simp
    rw [e, ft_muNorm_zero _ _ (by norm_num)]
    exact zero_le_one
  rw [hG]
  refine ⟨fun x => ?_, fun o x => ?_, fun o x => ?_⟩
  · rw [hw, ft_muNorm_zero _ _ (by norm_num)]
  · have e : (fun j => (colProfile l z o j : ℂ) * wCol l z (freeKernel l z) x j) = 0 := by
      funext j
      rw [hw]
      simp
    rw [e, ft_muNorm_zero _ _ (by norm_num)]
  · have h := (hK1 l z hη hre hηL 0 hh0 o x).2.1
    rwa [hR] at h

/-- The bootstrap over nodes after (13.32): if for every node `k₀ ≤ K`,
`P(τ < k₀) ≤ 1/4` implies `P(τ ≤ k₀, τ < K) ≤ ε`, and `ε ≤ 1/4`, then `P(τ < K) ≤ ε`. -/
theorem fixed_induction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → ℕ) (K : ℕ)
    (ε : ℝ) (hε : ε ≤ 1 / 4)
    (hI : ∀ k₀ : ℕ, k₀ ≤ K → μ.real {ω | τ ω < k₀} ≤ 1 / 4 →
      μ.real {ω | τ ω ≤ k₀ ∧ τ ω < K} ≤ ε) :
    μ.real {ω | τ ω < K} ≤ ε := by
  have hε0 : 0 ≤ ε := by
    have h0 : {ω | τ ω < 0} = (∅ : Set Ω) := by
      ext ω
      simp
    refine le_trans measureReal_nonneg (hI 0 (Nat.zero_le K) ?_)
    rw [h0, measureReal_empty]
    norm_num
  have key : ∀ k : ℕ, k ≤ K → μ.real {ω | τ ω < k} ≤ ε := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : {ω | τ ω < 0} = (∅ : Set Ω) := by
        ext ω
        simp
      rw [h0, measureReal_empty]
      exact hε0
    | succ k ih =>
      intro hk
      have hkK : k < K := hk
      have h1 := hI k hkK.le ((ih hkK.le).trans hε)
      have e : {ω | τ ω < k + 1} = {ω | τ ω ≤ k ∧ τ ω < K} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro h
          exact ⟨Nat.lt_succ_iff.1 h, lt_of_lt_of_le h hk⟩
        · intro h
          exact Nat.lt_succ_iff.2 h.1
      rw [e]
      exact h1
  exact key K le_rfl

end Anderson2D.Evol
