module

public import Anderson2D.Spectral.PurePoint
public import AndersonEdge.Decay.Corr
public import AndersonEdge.Decay.PlaneWeight

/-!
# Block spectral measures and localization on the plane

(4.2) [fmm:corr] on the plane and the spectral statement of Proposition 13 [fmm:prop].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The closed ball of radius `r` in the max distance of the plane. -/
def pball (x : Plane) (r : ℕ) : Finset Plane := square (x.1 - r, x.2 - r) (2 * r + 1)

/-! ### Balls of the plane and of a torus -/

/-- Membership in a ball of the plane is the bound on the max distance. -/
private theorem planeSpec_mem_pball {x z : Plane} {r : ℕ} : z ∈ pball x r ↔ planeDist z x ≤ r := by
  simp only [pball, square, Finset.mem_product, Finset.mem_Ico, planeDist, max_le_iff]
  push_cast
  omega

/-- The max distance on the plane is symmetric. -/
private theorem planeSpec_dist_comm (x y : Plane) : planeDist x y = planeDist y x := by
  simp only [planeDist]
  omega

/-- The norm of a function of the plane on a ball is a finite sum. -/
private theorem planeSpec_block (ψ : Plane → ℂ) (x : Plane) (R : ℕ) :
    planeBlock ψ x R = Real.sqrt (∑ z ∈ pball x R, ‖ψ z‖ ^ 2) := by
  rw [planeBlock,
    tsum_eq_sum (s := pball x R) fun z hz => ite_eq_right (mt planeSpec_mem_pball.2 hz)]
  exact congrArg Real.sqrt
    (Finset.sum_congr rfl fun z hz => ite_eq_left (planeSpec_mem_pball.1 hz))

section Torus

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the representative of least absolute value. -/
private theorem planeSpec_cyclic_eq (a b : ZMod l) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Integers at distance less than half the side keep their distance on the torus. -/
private theorem planeSpec_cyclic {a b : ℤ} (h : 2 * (a - b).natAbs < l) :
    cyclicDist (a : ZMod l) (b : ZMod l) = (a - b).natAbs := by
  have h1 : ((a - b : ℤ) : ZMod l).valMinAbs = a - b :=
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩
  rw [planeSpec_cyclic_eq, ← Int.cast_sub, h1]

/-- Sites of the plane at distance less than half the side keep their distance on the torus. -/
private theorem planeSpec_torusDist {x y : Plane} (h : 2 * planeDist x y < l) :
    torusDist (((x.1 : ZMod l), (x.2 : ZMod l)) : Site l) ((y.1 : ZMod l), (y.2 : ZMod l)) =
      planeDist x y := by
  simp only [planeDist] at h ⊢
  rw [torusDist, planeSpec_cyclic (by omega), planeSpec_cyclic (by omega)]

/-- The norm on a ball of the plane of a torus function read periodically is its norm on the ball
of the torus, when the ball embeds, §4.5 [ext:3.5]. -/
private theorem planeSpec_torusBlock {R : ℕ} (hR : 2 * R < l) (ψ : Site l → ℂ) (x : Plane) :
    Real.sqrt (∑ z ∈ pball x R, ‖pullOn ψ z‖ ^ 2) =
      torusBlock ψ ((x.1 : ZMod l), (x.2 : ZMod l)) R := by
  rw [torusBlock, ← Finset.sum_filter]
  congr 1
  refine Finset.sum_bij (fun z _ => (((z.1 : ZMod l), (z.2 : ZMod l)) : Site l))
    (fun z hz => ?_) (fun a ha b hb hab => ?_) (fun w hw => ?_) fun z _ => rfl
  · have h := planeSpec_mem_pball.1 hz
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [planeSpec_torusDist (by omega)]
    exact h
  · have h1 := planeSpec_mem_pball.1 ha
    have h2 := planeSpec_mem_pball.1 hb
    simp only [planeDist] at h1 h2
    have key : ∀ u v c : ℤ, (u - c).natAbs ≤ R → (v - c).natAbs ≤ R → (u : ZMod l) = v → u = v := by
      intro u v c hu hv huv
      have h3 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        ((ZMod.intCast_eq_intCast_iff_dvd_sub u v l).1 huv) (by omega)
      omega
    exact Prod.ext (key _ _ x.1 (by omega) (by omega) (congrArg Prod.fst hab))
      (key _ _ x.2 (by omega) (by omega) (congrArg Prod.snd hab))
  · have h := (Finset.mem_filter.1 hw).2
    rw [torusDist, max_le_iff, planeSpec_cyclic_eq, planeSpec_cyclic_eq] at h
    refine ⟨(x.1 + (w.1 - (x.1 : ZMod l)).valMinAbs, x.2 + (w.2 - (x.2 : ZMod l)).valMinAbs),
      planeSpec_mem_pball.2 ?_, Prod.ext (by simp) (by simp)⟩
    simp only [planeDist, add_sub_cancel_left]
    exact max_le h.1 h.2

end Torus

/-! ### Entries of the block measure and their variation -/

/-- The variation of an entry is at most the variation of the block measure. -/
private theorem planeSpec_entry_le (μ : Plane → Plane → ComplexMeasure ℝ) {X Y : Finset Plane}
    {a b : Plane} (ha : a ∈ X) (hb : b ∈ Y) :
    (μ a b).variation ≤ (blockMeasure μ X Y).variation := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun E _ => ?_
  refine le_trans ?_ (VectorMeasure.eNorm_measure_le_variation _ E)
  have h := PiLp.norm_apply_le (blockMeasure μ X Y E) (⟨a, ha⟩, ⟨b, hb⟩)
  rw [blockMeasure_apply] at h
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

/-- The mean variation of `μ_yx` is at most that of the block measure on balls about `y` and
`x`. -/
private theorem planeSpec_mean_le (M : ℝ) (R : ℕ) (x y : Plane) (J : Set ℝ) :
    ∫⁻ ω, (planeKernel M ω y x).variation J ∂planeLaw ≤
      ∫⁻ ω, (blockMeasure (planeKernel M ω) (pball y R) (pball x R)).variation J ∂planeLaw :=
  lintegral_mono fun ω => planeSpec_entry_le (planeKernel M ω)
    (planeSpec_mem_pball.2 (by simp [planeDist])) (planeSpec_mem_pball.2 (by simp [planeDist])) J

/-- The variation of `μ_yx` on a Borel set is measurable in the sample. -/
private theorem planeSpec_measurable (M : ℝ) (x y : Plane) {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable fun ω => (planeKernel M ω y x).variation s := by
  have := fun ω => Anderson2D.ComplexMeasure.isFiniteMeasure_variation
    (Anderson2D.spectralKernel M ω y x)
  simp only [planeKernel_eq]
  exact (Measure.measurable_coe hs).comp <| Measurable.measure_of_isPiSystem
    (S := {s : Set ℝ | IsOpen s}) BorelSpace.measurable_eq isPiSystem_isOpen
    (fun _ h => Anderson2D.variationOpen_measurable M x y h)
    (Anderson2D.variationOpen_measurable M x y isOpen_univ)

/-! ### From the weighted sum of the variations to the spectral statement -/

/-- A weighted sum of variations with finite mean is finite for almost every sample. -/
private theorem planeSpec_ae_ne_top {M β : ℝ} {x : Plane} {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∑' y : Plane, ENNReal.ofReal (Real.exp (β * planeDist x y)) *
      ∫⁻ ω, (planeKernel M ω y x).variation s ∂planeLaw ≠ ∞) :
    ∀ᵐ ω ∂planeLaw, ∑' y : Plane, ENNReal.ofReal (Real.exp (β * planeDist x y)) *
      (planeKernel M ω y x).variation s ≠ ∞ := by
  have hm : ∀ y : Plane, AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (β * planeDist x y)) *
      (planeKernel M ω y x).variation s) planeLaw := fun y =>
    ((planeSpec_measurable M x y hs).const_mul _).aemeasurable
  have h1 : ∫⁻ ω, ∑' y : Plane, ENNReal.ofReal (Real.exp (β * planeDist x y)) *
      (planeKernel M ω y x).variation s ∂planeLaw ≠ ∞ := by
    rw [lintegral_tsum hm,
      tsum_congr fun y => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact h
  exact (ae_lt_top' (AEMeasurable.tsum hm) h1).mono fun ω hω => hω.ne

/-- `μ_xx(S) = Σ_y |μ_yx(S)|²` for every Borel set `S`, §4.5 [ext:3.5]. -/
private theorem planeSpec_parseval (M : ℝ) (ω : Plane → ℝ) (x : Plane) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (planeKernel M ω x x).variation s = ∑' y : Plane, ‖planeKernel M ω y x s‖ₑ ^ 2 := by
  rw [planeKernel_eq]
  have := Anderson2D.ComplexMeasure.isFiniteMeasure_variation (Anderson2D.spectralKernel M ω x x)
  have h := Anderson2D.spectralKernel_parseval M ω (f := s.indicator fun _ => (1 : ℂ))
    (measurable_const.indicator hs) (B := 1)
    (fun v => (norm_indicator_le_norm_self _ _).trans (by simp)) x
  have h2 : (fun v => ‖s.indicator (fun _ => (1 : ℂ)) v‖ ^ 2) = s.indicator fun _ => (1 : ℝ) := by
    ext v; by_cases hv : v ∈ s <;> simp [hv]
  rw [h2, integral_indicator_const _ hs, smul_eq_mul, mul_one] at h
  have h3 : ∀ y, ‖(Anderson2D.spectralKernel M ω y x).integral (s.indicator fun _ => (1 : ℂ))
      (ContinuousLinearMap.mul ℝ ℂ)‖ = ‖Anderson2D.spectralKernel M ω y x s‖ := fun y => by
    have := Anderson2D.ComplexMeasure.isFiniteMeasure_variation (Anderson2D.spectralKernel M ω y x)
    rw [VectorMeasure.integral_indicator_const (1 : ℂ) hs]; simp
  simp only [h3] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Anderson2D.spectralKernel M ω x x).variation s)]
  change ENNReal.ofReal ((Anderson2D.spectralKernel M ω x x).variation.real s) = _
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable]
  refine tsum_congr fun y => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Pure point spectrum at one sample: if `Σ_y |μ_yx|(S n) < ∞` for every `n` and `x`, then every
diagonal spectral measure is the sum of its atoms on `⋃ n, S n`, §4.5 [ext:3.5]. -/
private theorem planeSpec_purePoint {M : ℝ} {ω : Plane → ℝ} {S : ℕ → Set ℝ}
    (hS : ∀ n, MeasurableSet (S n))
    (h : ∀ n, ∀ x : Plane, ∑' y : Plane, (planeKernel M ω y x).variation (S n) ≠ ∞) :
    PurePointOn (⋃ n, S n) (planeKernel M ω) := by
  intro x
  set ν : Measure ℝ := (planeKernel M ω x x).variation with hν
  have : IsFiniteMeasure ν := by
    rw [hν, planeKernel_eq]
    exact Anderson2D.ComplexMeasure.isFiniteMeasure_variation _
  set A : Set ℝ := {e | 0 < ν {e}} with hA
  have hAc : A.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id
  -- no mass off the atoms on each set
  have h0 : ∀ n, ν (S n \ A) = 0 := fun n => by
    set ρ : Measure ℝ := (Measure.sum fun y => (planeKernel M ω y x).variation).restrict (S n)
      with hρ
    have : IsFiniteMeasure ρ := ⟨by
      rw [hρ, Measure.restrict_apply_univ, Measure.sum_apply _ (hS n)]
      exact (h n x).lt_top⟩
    rw [Anderson2D.purePoint_measure_eq_tsum_singleton (ρ := ρ) ((hS n).diff hAc.measurableSet)
      fun s hs hsub => ?_]
    · exact (tsum_congr fun e => le_antisymm (not_lt.1 e.property.2) zero_le).trans tsum_zero
    · have hsS : s ⊆ S n := hsub.trans Set.sdiff_subset
      have h1 : ρ s = ∑' y, (planeKernel M ω y x).variation s := by
        rw [hρ, Measure.restrict_apply hs, Set.inter_eq_left.2 hsS, Measure.sum_apply _ hs]
      rw [hν, planeSpec_parseval M ω x hs, h1, sq, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun y => ?_
      rw [sq]
      exact mul_le_mul' (VectorMeasure.eNorm_measure_le_variation _ _)
        ((VectorMeasure.eNorm_measure_le_variation _ _).trans
          (le_tsum (fun y => (planeKernel M ω y x).variation s) y))
  have h1 : ν ((⋃ n, S n) \ A) = 0 := by
    rw [Set.iUnion_sdiff]
    exact measure_iUnion_null h0
  have h2 : ν (⋃ n, S n) = ν ((⋃ n, S n) ∩ A) := by
    rw [← measure_inter_add_sdiff (⋃ n, S n) hAc.measurableSet, h1, add_zero]
  have hc : ((⋃ n, S n) ∩ A).Countable := hAc.mono Set.inter_subset_right
  have h3 : ν ((⋃ n, S n) ∩ A) = ∑' e : ((⋃ n, S n) ∩ A : Set ℝ), ν {(e : ℝ)} := by
    rw [← measure_biUnion hc (fun a _ b _ hab => Set.disjoint_singleton.2 hab)
      fun a _ => measurableSet_singleton a, Set.biUnion_of_singleton]
  rw [h2, h3, tsum_subtype ((⋃ n, S n) ∩ A) fun e => ν {e},
    tsum_subtype (⋃ n, S n) fun e => ν {e}]
  refine tsum_congr fun e => ?_
  by_cases he : e ∈ ⋃ n, S n
  · by_cases ha : e ∈ A
    · rw [Set.indicator_of_mem (show e ∈ (⋃ n, S n) ∩ A from ⟨he, ha⟩), Set.indicator_of_mem he]
    · rw [Set.indicator_of_notMem fun h' : e ∈ (⋃ n, S n) ∩ A => ha h'.2,
        Set.indicator_of_mem he]
      exact (le_antisymm (not_lt.1 ha) zero_le).symm
  · rw [Set.indicator_of_notMem he, Set.indicator_of_notMem fun h' : e ∈ (⋃ n, S n) ∩ A => he h'.1]

/-- Decay at one sample: if the eigenvalue `e ∈ I` is simple and `Σ_y e^{β d(x,y)} |μ_yx|(I) < ∞`
for every `x` with `β > 0`, then every eigenvector at `e` decays exponentially,
§4.5 [ext:3.5]. -/
private theorem planeSpec_decay {M β e : ℝ} {ω : Plane → ℝ} {I : Set ℝ} {ψ : Plane → ℂ}
    (hβ : 0 < β) (he : e ∈ I) (hS : SimpleOn M ω {e}) (hψ : IsPlaneEigen M ω e ψ)
    (hsum : ∀ x : Plane, ∑' y : Plane, ENNReal.ofReal (Real.exp (β * planeDist x y)) *
      (planeKernel M ω y x).variation I ≠ ∞) :
    ∃ D α : ℝ, 0 < D ∧ 0 < α ∧ ∀ y, ‖ψ y‖ ≤ D * Real.exp (-α * (planeDist 0 y : ℝ)) := by
  -- normalize the eigenvector
  set N : ℝ := ∑' y, ‖ψ y‖ ^ 2 with hN
  have hsq : Summable fun y => ‖ψ y‖ ^ 2 := by
    have h := hψ.1.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa using h
  have hN0 : 0 < N := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hψ.2.1
    exact hsq.tsum_pos (fun _ => sq_nonneg _) y (pow_pos (norm_pos_iff.2 hy) 2)
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  set a : ℂ := (((Real.sqrt N)⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hr.ne')
  set u : Plane → ℂ := a • ψ with hu
  have hnorm : ∀ y, ‖u y‖ = (Real.sqrt N)⁻¹ * ‖ψ y‖ := fun y => by
    rw [hu, Pi.smul_apply, smul_eq_mul, norm_mul, ha, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  have huℓ : Memℓp u 2 := hψ.1.const_smul a
  have hue : IsPlaneEigen M ω e u := by
    refine ⟨huℓ, smul_ne_zero ha0 hψ.2.1, fun w => ?_⟩
    have h := hψ.2.2 w
    simp only [planeApply, hu, Pi.smul_apply, smul_eq_mul] at h ⊢
    linear_combination a * h
  have hunit : IsUnitVec u := by
    refine ⟨huℓ, ?_⟩
    have h : ∀ y, ‖u y‖ ^ 2 = N⁻¹ * ‖ψ y‖ ^ 2 := fun y => by
      rw [hnorm, mul_pow, inv_pow, Real.sq_sqrt hN0.le]
    rw [tsum_congr h, tsum_mul_left, ← hN, inv_mul_cancel₀ hN0.ne']
  -- a site where the eigenvector does not vanish
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hue.2.1
  have hx0 : 0 < ‖u x‖ := norm_pos_iff.2 hx
  set T : ℝ := (∑' y, ENNReal.ofReal (Real.exp (β * (planeDist x y : ℝ))) *
    (planeKernel M ω y x).variation I).toReal with hT
  -- the atom at `e` is controlled by the variation on `I`
  have hkey : ∀ y, Real.exp (β * (planeDist x y : ℝ)) * (‖u y‖ * ‖u x‖) ≤ T := by
    intro y
    have : IsFiniteMeasure (planeKernel M ω y x).variation := by
      rw [planeKernel_eq]
      exact Anderson2D.ComplexMeasure.isFiniteMeasure_variation _
    have h1 : ‖u y‖ * ‖u x‖ ≤ ((planeKernel M ω y x).variation I).toReal := by
      have h2 : ‖planeKernel M ω y x {e}‖ₑ ≤ (planeKernel M ω y x).variation I :=
        (VectorMeasure.eNorm_measure_le_variation _ _).trans
          (measure_mono (Set.singleton_subset_iff.2 he))
      have h3 := ENNReal.toReal_mono (measure_ne_top _ _) h2
      have h5 : planeKernel M ω y x {e} = u y * star (u x) := by
        rw [planeKernel_eq]
        exact Anderson2D.spectralKernel_atom_eq hS hue hunit x y
      rwa [toReal_eNorm, h5, norm_mul, norm_star] at h3
    have h4 := ENNReal.toReal_mono (hsum x) (le_tsum (fun y =>
      ENNReal.ofReal (Real.exp (β * (planeDist x y : ℝ))) *
        (planeKernel M ω y x).variation I) y)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h4
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans h4
  have hT0 : 0 < T :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (mul_pos hx0 hx0)) (hkey x)
  refine ⟨Real.sqrt N * T * Real.exp (β * (planeDist 0 x : ℝ)) / ‖u x‖, β,
    div_pos (mul_pos (mul_pos hr hT0) (Real.exp_pos _)) hx0, hβ, fun y => ?_⟩
  have htri : (planeDist 0 y : ℝ) ≤ planeDist 0 x + planeDist x y := by
    have h : planeDist 0 y ≤ planeDist 0 x + planeDist x y := by
      simp only [planeDist, Prod.fst_zero, Prod.snd_zero]
      omega
    exact_mod_cast h
  have h1 : ‖u y‖ ≤ T * Real.exp (-β * (planeDist x y : ℝ)) / ‖u x‖ := by
    rw [le_div_iff₀ hx0, neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
      mul_comm]
    exact hkey y
  have h2 : Real.exp (-β * (planeDist x y : ℝ)) ≤
      Real.exp (β * (planeDist 0 x : ℝ)) * Real.exp (-β * (planeDist 0 y : ℝ)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left htri hβ.le]
  have h3 : ‖ψ y‖ = Real.sqrt N * ‖u y‖ := by
    rw [hnorm, mul_inv_cancel_left₀ hr.ne']
  calc ‖ψ y‖ = Real.sqrt N * ‖u y‖ := h3
    _ ≤ Real.sqrt N * (T * (Real.exp (β * (planeDist 0 x : ℝ)) *
          Real.exp (-β * (planeDist 0 y : ℝ))) / ‖u x‖) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hr.le
        gcongr
    _ = Real.sqrt N * T * Real.exp (β * (planeDist 0 x : ℝ)) / ‖u x‖ *
          Real.exp (-β * (planeDist 0 y : ℝ)) := by ring

/-- Pure point spectrum, simple eigenvalues and exponential decay from a weighted sum of the
variations, §4.5 [ext:3.5]. The energy set is exhausted by the sets `S n`, each with its own
rate. -/
theorem planeLocalized_of_variation {M : ℝ} (hM : 0 < M) {S : ℕ → Set ℝ}
    (hS : ∀ n, MeasurableSet (S n)) (h : ∀ n, ∃ β : ℝ, 0 < β ∧ ∀ x : Plane,
      ∑' y : Plane, ENNReal.ofReal (Real.exp (β * planeDist x y)) *
        ∫⁻ ω, (planeKernel M ω y x).variation (S n) ∂planeLaw ≠ ∞) :
    PlaneLocalized M (⋃ n, S n) := by
  choose β hβ h using h
  have hsum : ∀ᵐ ω ∂planeLaw, ∀ n, ∀ x : Plane,
      ∑' y : Plane, ENNReal.ofReal (Real.exp (β n * planeDist x y)) *
        (planeKernel M ω y x).variation (S n) ≠ ∞ :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun x => planeSpec_ae_ne_top (hS n) (h n x)
  have hsimp : ∀ᵐ ω ∂planeLaw, SimpleOn M ω Set.univ := Anderson2D.ae_simpleOn_univ hM
  filter_upwards [hsum, hsimp] with ω hω hs
  refine ⟨planeSpec_purePoint hS fun n x => ?_, fun e _ => hs e (Set.mem_univ e),
    fun e he ψ hψ => ?_⟩
  · refine ne_top_of_le_ne_top (hω n x) (tsum_le_tsum fun y => ?_)
    refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
    have := (hβ n).le
    positivity
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 he
    exact planeSpec_decay (hβ n) hn (fun e' _ => hs e' (Set.mem_univ e')) hψ (hω n)

/-! ### The block estimate on the plane -/

/-- (4.2) [fmm:corr] for the variation of the block measure on the plane. -/
theorem blockMeasure_decay {τ₀ : ℝ} (hτ : 0 < τ₀) : ∃ s₀ c C : ℝ, 1 ≤ s₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ lam s : ℝ, 0 < lam → s₀ ≤ s → lam * Real.sqrt s ≤ 1 → ∀ sg, IsEdgeSign sg →
      ∀ J : Set ℝ, MeasurableSet J →
      (∀ E ∈ J, τ₀ * (lam ^ 2 * s) ≤ sg * E - shiftedEdge lam) → ∀ x y : Plane,
        ∫⁻ ω, (blockMeasure (planeKernel (invDisorder lam) ω) (pball x (10 * scaleLen lam s))
            (pball y (10 * scaleLen lam s))).variation J ∂planeLaw ≤
          ENNReal.ofReal (C * (1 + s) ^ C * (scaleLen lam s : ℝ) ^ 2 *
            Real.exp (-c * planeDist x y / scaleLen lam s)) * volume J := by
  obtain ⟨s₀, c, C, hs₀, hc, hC, h⟩ := corr_torus (τ₀ := τ₀ / 2) (half_pos hτ)
  refine ⟨s₀, c, C, hs₀, hc, hC, fun lam s hl hs hh sg hsg J hJ hE x y => ?_⟩
  have hs1 : 1 ≤ s := hs₀.trans hs
  have h2 : 0 < lam ^ 2 * s := mul_pos (pow_pos hl 2) (by linarith)
  have hL : 1 ≤ scaleLen lam s :=
    Nat.one_le_ceil_iff.2 (div_pos one_pos (mul_pos hl (Real.sqrt_pos.2 (by linarith))))
  set G : Set ℝ := {E | τ₀ / 2 * (lam ^ 2 * s) < sg * E - shiftedEdge lam} with hG
  have hGo : IsOpen G :=
    isOpen_lt continuous_const ((continuous_const.mul continuous_id).sub continuous_const)
  have hJG : J ⊆ G := fun E hE' => by
    have := mul_pos hτ h2
    change τ₀ / 2 * (lam ^ 2 * s) < sg * E - shiftedEdge lam
    linarith [hE E hE']
  refine ((blockMeasure_lintegral_le (M := invDisorder lam) (inv_pos.2 (pow_pos hl 2)) _ _ hGo
    (w := fun _ => ENNReal.ofReal (C * (1 + s) ^ C * (scaleLen lam s : ℝ) ^ 2 *
      Real.exp (-c * planeDist x y / scaleLen lam s))) measurable_const
    (fun K hK _ => by
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_ne_top)
    (max (500 * scaleLen lam s) (2 * planeDist x y + 1))
    (fun l _ hle J' hJ' hJG' => ?_) hJ hJG).2).trans_eq (setLIntegral_const _ _)
  have h500 : 500 * scaleLen lam s ≤ l := (le_max_left _ _).trans hle
  have hd : 2 * planeDist x y + 1 ≤ l := (le_max_right _ _).trans hle
  have key := h lam s hl hs hh sg hsg J' hJ' (fun E hE' => (hJG' hE').le) l h500
    ((x.1 : ZMod l), (x.2 : ZMod l)) ((y.1 : ZMod l), (y.2 : ZMod l))
  rw [setLIntegral_const]
  rw [planeSpec_torusDist (by omega)] at key
  simpa only [planeSpec_torusBlock (l := l) (R := 10 * scaleLen lam s) (by omega)] using key

/-! ### The spectral statement on the plane -/

/-- A sum over the plane with weight `e^{c d}` of terms bounded by `K e^{-2 c d}` is finite. -/
private theorem planeSpec_sum_ne_top {c K : ℝ} (hc : 0 < c) {x : Plane} {F : Plane → ℝ≥0∞}
    (hF : ∀ y, F y ≤ ENNReal.ofReal (K * Real.exp (-(2 * c) * planeDist x y))) :
    ∑' y : Plane, ENNReal.ofReal (Real.exp (c * planeDist x y)) * F y ≠ ∞ := by
  have hs : Summable fun y : Plane => K * Real.exp (-c * planeDist x y) :=
    (Anderson2D.purePoint_summable_exp_planeDist hc x).mul_left K
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun y => ?_)
  refine (mul_le_mul' le_rfl (hF y)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add]
  congr 3
  ring

/-- The part of a window of length `n` on the branch of sign `sg` has length at most `n`. -/
private theorem planeSpec_branch {sg a B n : ℝ} (hsg : IsEdgeSign sg) :
    volume {E : ℝ | a ≤ sg * E - B ∧ sg * E - B ≤ a + n} ≤ ENNReal.ofReal n := by
  rcases hsg with rfl | rfl
  · refine (measure_mono (t := Set.Icc (B + a) (B + a + n)) fun E hE => ?_).trans_eq ?_
    · exact ⟨by linarith [hE.1], by linarith [hE.2]⟩
    · rw [Real.volume_Icc]; congr 1; ring
  · refine (measure_mono (t := Set.Icc (-(B + a + n)) (-(B + a))) fun E hE => ?_).trans_eq ?_
    · exact ⟨by linarith [hE.2], by linarith [hE.1]⟩
    · rw [Real.volume_Icc]; congr 1; ring

/-- (4.2) [fmm:corr] on the plane and the spectral statement for both signs, in the form of
Theorem 8 [main:decay]. -/
theorem corr_plane {τ₀ : ℝ} (hτ : 0 < τ₀) : ∃ s₀ c C : ℝ, 1 ≤ s₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ lam s : ℝ, 0 < lam → s₀ ≤ s → lam * Real.sqrt s ≤ 1 →
      (∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J →
        (∀ E ∈ J, τ₀ * (lam ^ 2 * s) ≤ sg * E - shiftedEdge lam) → ∀ x y : Plane,
          ∫⁻ ω, planeSum (invDisorder lam) J (fun _ ψ => ENNReal.ofReal
              (planeBlock ψ x (10 * scaleLen lam s) * planeBlock ψ y (10 * scaleLen lam s))) ω
              ∂planeLaw ≤
            ENNReal.ofReal (C * (1 + s) ^ C * (scaleLen lam s : ℝ) ^ 2 *
              Real.exp (-c * planeDist x y / scaleLen lam s)) * volume J) ∧
      PlaneLocalized (invDisorder lam) {E | τ₀ * (lam ^ 2 * s) ≤ |E| - shiftedEdge lam} := by
  obtain ⟨s₀, c, C, hs₀, hc, hC, h⟩ := blockMeasure_decay hτ
  refine ⟨s₀, c, C, hs₀, hc, hC, fun lam s hl hs hh => ?_⟩
  have hs1 : 1 ≤ s := hs₀.trans hs
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hl 2)
  refine ⟨fun sg hsg J hJ hE x y => ?_, ?_⟩
  · have hae : ∀ᵐ ω ∂planeLaw, SimpleOn (invDisorder lam) ω Set.univ :=
      Anderson2D.ae_simpleOn_univ hM
    refine (lintegral_mono_ae (hae.mono fun ω hω => ?_)).trans (h lam s hl hs hh sg hsg J hJ hE x y)
    simp only [planeSpec_block]
    exact planeSum_block_le hJ (fun e _ => hω e (Set.mem_univ e)) _ _
  have hL : 1 ≤ scaleLen lam s :=
    Nat.one_le_ceil_iff.2 (div_pos one_pos (mul_pos hl (Real.sqrt_pos.2 (by linarith))))
  have hL0 : (0 : ℝ) < scaleLen lam s := by exact_mod_cast (by omega : 0 < scaleLen lam s)
  have hβ : 0 < c / (2 * scaleLen lam s) := by positivity
  set a : ℝ := τ₀ * (lam ^ 2 * s) with ha
  set B : ℝ := shiftedEdge lam with hB
  -- the energy set as an increasing family of bounded sets of both signs
  set S : ℕ → Set ℝ := fun n => {E | a ≤ |E| - B ∧ |E| - B ≤ a + n} with hSdef
  set T : ℝ → ℕ → Set ℝ := fun sg n => {E | a ≤ sg * E - B ∧ sg * E - B ≤ a + n} with hTdef
  have hU : {E : ℝ | a ≤ |E| - B} = ⋃ n, S n := by
    ext E
    refine ⟨fun hE => ?_, fun hE => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge (|E| - B - a)
      exact Set.mem_iUnion.2 ⟨n, hE, by linarith⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hE
      exact hn.1
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    ((isClosed_le continuous_const (continuous_abs.sub continuous_const)).inter
      (isClosed_le (continuous_abs.sub continuous_const) continuous_const)).measurableSet
  have hTm : ∀ sg n, MeasurableSet (T sg n) := fun sg n =>
    ((isClosed_le continuous_const ((continuous_const.mul continuous_id).sub
      continuous_const)).inter (isClosed_le ((continuous_const.mul continuous_id).sub
        continuous_const) continuous_const)).measurableSet
  have hsub : ∀ n, S n ⊆ T 1 n ∪ T (-1) n := fun n E hE => by
    rcases abs_cases E with ⟨h1, -⟩ | ⟨h1, -⟩
    · left
      change a ≤ 1 * E - B ∧ 1 * E - B ≤ a + n
      rw [one_mul, ← h1]
      exact hE
    · right
      change a ≤ -1 * E - B ∧ -1 * E - B ≤ a + n
      rw [neg_one_mul, ← h1]
      exact hE
  rw [hU]
  refine planeLocalized_of_variation hM hSm fun n => ⟨_, hβ, fun x => ?_⟩
  set K₀ : ℝ := C * (1 + s) ^ C * (scaleLen lam s : ℝ) ^ 2 with hK₀
  have hK : 0 ≤ K₀ := by positivity
  refine planeSpec_sum_ne_top hβ (K := 2 * n * K₀) fun y => ?_
  have key : ∀ sg, IsEdgeSign sg →
      ∫⁻ ω, (planeKernel (invDisorder lam) ω y x).variation (T sg n) ∂planeLaw ≤
        ENNReal.ofReal (K₀ * Real.exp (-c * planeDist x y / scaleLen lam s)) *
          ENNReal.ofReal n := by
    intro sg hsg
    refine (planeSpec_mean_le _ (10 * scaleLen lam s) x y _).trans ?_
    refine (h lam s hl hs hh sg hsg (T sg n) (hTm sg n) (fun E hE => hE.1) y x).trans ?_
    rw [planeSpec_dist_comm y x]
    exact mul_le_mul' le_rfl (planeSpec_branch hsg)
  calc ∫⁻ ω, (planeKernel (invDisorder lam) ω y x).variation (S n) ∂planeLaw
      ≤ ∫⁻ ω, ((planeKernel (invDisorder lam) ω y x).variation (T 1 n) +
          (planeKernel (invDisorder lam) ω y x).variation (T (-1) n)) ∂planeLaw :=
        lintegral_mono fun ω => (measure_mono (hsub n)).trans (measure_union_le _ _)
    _ = ∫⁻ ω, (planeKernel (invDisorder lam) ω y x).variation (T 1 n) ∂planeLaw +
          ∫⁻ ω, (planeKernel (invDisorder lam) ω y x).variation (T (-1) n) ∂planeLaw :=
        lintegral_add_left (planeSpec_measurable _ x y (hTm 1 n)) _
    _ ≤ _ := add_le_add (key 1 (Or.inl rfl)) (key (-1) (Or.inr rfl))
    _ = ENNReal.ofReal (2 * n * K₀ *
          Real.exp (-(2 * (c / (2 * scaleLen lam s))) * planeDist x y)) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [show -(2 * (c / (2 * scaleLen lam s))) * (planeDist x y : ℝ) =
          -c * planeDist x y / scaleLen lam s by field_simp]
        ring

end AndersonEdge
