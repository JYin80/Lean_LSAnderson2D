module

public import AndersonEdge.Chart.Interface
public import AndersonEdge.Exposure.PinTile
public import AndersonEdge.Packet.Main

/-!
# The tile with pins in the literal regime

The law of §45 with an empty mask and translations at all core sites, end of §29.3 [sub:map-3].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge

open Chart Packet

/-! ### The number of sites in the literal regime -/

/-- In the literal regime the number of sites is a power of `u`: `√M ≤ 2 u^{1200024 B}`. -/
theorem sqrt_le_of_not_isFine {s : TileScale} (h : ¬ s.IsFine) (hv : 1 ≤ s.v) (hB : 0 ≤ s.Bch) :
    Real.sqrt s.M ≤ 2 * s.v ^ (1200024 * s.Bch) := by
  have hv0 : 0 < s.v := by linarith
  have hK : 1 ≤ s.chartK := Real.one_le_rpow hv (by positivity)
  have hK0 : 0 < s.chartK := by linarith
  rw [TileScale.IsFine, not_le] at h
  have h1 : Real.sqrt s.M * s.chartK ^ (-2 : ℝ) < s.chartN + 1 := Nat.lt_floor_add_one _
  have h2 : 1 ≤ s.chartK ^ (100000 : ℝ) := Real.one_le_rpow hK (by norm_num)
  have h3 : Real.sqrt s.M * s.chartK ^ (-2 : ℝ) ≤ 2 * s.chartK ^ (100000 : ℝ) := by linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hK0.le 2)
  rw [mul_assoc, mul_assoc, ← Real.rpow_add hK0, ← Real.rpow_add hK0, neg_add_cancel,
    Real.rpow_zero, mul_one] at h4
  refine h4.trans (le_of_eq ?_)
  rw [TileScale.chartK, ← Real.rpow_mul hv0.le]
  ring_nf

/-! ### The rotations of a bounded field -/

section Orbit

open Filter

private theorem literal_tail {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.gaussianReal 0 1).real {x | t ≤ |x|} ≤ 2 * Real.exp (-(t ^ 2 / 2)) := by
  have hm : ∀ s : ℝ, ProbabilityTheory.mgf id (ProbabilityTheory.gaussianReal 0 1) s =
      Real.exp (s ^ 2 / 2) := by
    intro s
    rw [ProbabilityTheory.mgf_id_gaussianReal]
    simp
  have h1 := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := ProbabilityTheory.gaussianReal 0 1)
    (X := id) t ht (ProbabilityTheory.integrable_exp_mul_gaussianReal t)
  have h2 := ProbabilityTheory.measure_le_le_exp_mul_mgf (μ := ProbabilityTheory.gaussianReal 0 1)
    (X := id) (t := -t) (-t) (neg_nonpos.2 ht)
    (ProbabilityTheory.integrable_exp_mul_gaussianReal (-t))
  rw [hm, ← Real.exp_add] at h1 h2
  have e1 : -t * t + t ^ 2 / 2 = -(t ^ 2 / 2) := by ring
  have e2 : - -t * -t + (-t) ^ 2 / 2 = -(t ^ 2 / 2) := by ring
  rw [e1] at h1
  rw [e2] at h2
  have hsub : {x : ℝ | t ≤ |x|} ⊆ {x | t ≤ id x} ∪ {x | id x ≤ -t} := by
    intro x (hx : t ≤ |x|)
    rcases le_abs.1 hx with h | h
    · exact Or.inl h
    · exact Or.inr (show x ≤ -t by linarith)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- One of the coordinates of two independent normal vectors reaches `t`. -/
private theorem literal_pair_tail {S : Type} [Fintype S] {t : ℝ} (ht : 0 ≤ t) :
    ((stdGauss S).prod (stdGauss S)) {p | ∃ i, t ≤ |p.1 i| ∨ t ≤ |p.2 i|} ≤
      ENNReal.ofReal (Fintype.card S * (4 * Real.exp (-(t ^ 2 / 2)))) := by
  have : IsProbabilityMeasure (stdGauss S) := by unfold stdGauss; infer_instance
  have h0 : ∀ i, stdGauss S {X | t ≤ |X i|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / 2))) := by
    intro i
    have h : stdGauss S {X | t ≤ |X i|} = ProbabilityTheory.gaussianReal 0 1 {x | t ≤ |x|} :=
      (measurePreserving_eval (fun _ : S => ProbabilityTheory.gaussianReal 0 1)
        i).measure_preimage
        (measurableSet_le measurable_const measurable_norm).nullMeasurableSet
    rw [h, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (literal_tail ht)
  have h1 : ∀ i, ((stdGauss S).prod (stdGauss S)) {p | t ≤ |p.1 i| ∨ t ≤ |p.2 i|} ≤
      ENNReal.ofReal (4 * Real.exp (-(t ^ 2 / 2))) := by
    intro i
    have e1 : {p : (S → ℝ) × (S → ℝ) | t ≤ |p.1 i|} = {X | t ≤ |X i|} ×ˢ Set.univ := by
      ext; simp
    have e2 : {p : (S → ℝ) × (S → ℝ) | t ≤ |p.2 i|} = Set.univ ×ˢ {X | t ≤ |X i|} := by
      ext; simp
    have k1 : ((stdGauss S).prod (stdGauss S)) {p | t ≤ |p.1 i|} ≤
        ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / 2))) := by
      rw [e1, Measure.prod_prod, measure_univ, mul_one]; exact h0 i
    have k2 : ((stdGauss S).prod (stdGauss S)) {p | t ≤ |p.2 i|} ≤
        ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / 2))) := by
      rw [e2, Measure.prod_prod, measure_univ, one_mul]; exact h0 i
    refine (measure_union_le {p : (S → ℝ) × (S → ℝ) | t ≤ |p.1 i|}
      {p | t ≤ |p.2 i|}).trans ((add_le_add k1 k2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsub : {p : (S → ℝ) × (S → ℝ) | ∃ i, t ≤ |p.1 i| ∨ t ≤ |p.2 i|} ⊆
      ⋃ i, {p | t ≤ |p.1 i| ∨ t ≤ |p.2 i|} := fun p hp => Set.mem_iUnion.2 hp
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h1 i).trans_eq ?_
  rw [Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- `cos z` and `sin z` near zero. -/
private theorem literal_trig {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.cos z‖ ≤ 1 + ‖z‖ ^ 2 ∧ ‖Complex.sin z‖ ≤ ‖z‖ + ‖z‖ ^ 2 := by
  have a := Complex.norm_exp_sub_one_sub_id_le (x := z * Complex.I) (by simpa using hz)
  have b := Complex.norm_exp_sub_one_sub_id_le (x := -z * Complex.I) (by simpa using hz)
  rw [norm_mul, Complex.norm_I, mul_one] at a
  rw [norm_mul, Complex.norm_I, mul_one, norm_neg] at b
  set p := Complex.exp (z * Complex.I) - 1 - z * Complex.I with hp
  set m := Complex.exp (-z * Complex.I) - 1 - -z * Complex.I with hm
  constructor
  · have e : Complex.cos z = 1 + (p + m) / 2 := by
      rw [Complex.cos, hp, hm]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_div, Complex.norm_ofNat]
    have := norm_add_le p m
    linarith
  · have e : Complex.sin z = z + (m - p) * Complex.I / 2 := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      rw [Complex.sin, hp, hm]
      linear_combination (-z) * hI
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    have := norm_sub_le m p
    linarith

private theorem literal_coord_le {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (v : ι → 𝕜) (i : ι) :
    ‖v i‖ ≤ vlen v := by
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- A coordinate of the orbit point (29.6) [eq:P31] when the two directions are at most `u²/2`. -/
private theorem literal_orbit_lt {S : Type} [Fintype S] {u δ α : ℝ} {z : ℂ} (hu : 2 ≤ u)
    (hδ : δ ≤ 1 / 16) (x W V : S → ℝ) (v' : S → ℂ) (i : S) (hx : |x i| ≤ u ^ 2)
    (hW : |W i| ≤ u ^ 2 / 2) (hV : |V i| ≤ u ^ 2 / 2) (hα : |α| ≤ δ ^ 2) (hz : ‖z‖ ≤ δ)
    (hv : vlen v' ≤ 9 * δ) : ‖orbitPt x W V α z v' i‖ < 3 / 2 * u ^ 2 := by
  have hu2 : 4 ≤ u ^ 2 := by nlinarith
  have hδ0 : 0 ≤ δ := (norm_nonneg z).trans hz
  have hz1 : ‖z‖ ≤ 1 / 16 := hz.trans hδ
  have hα1 : |α| ≤ (1 / 16) ^ 2 := hα.trans (pow_le_pow_left₀ hδ0 hδ 2)
  have hz2 : ‖z‖ ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz1 2
  obtain ⟨hc, hs⟩ := literal_trig (hz1.trans (by norm_num))
  have hv0 : ‖v' i‖ ≤ 9 / 16 := (literal_coord_le v' i).trans (by linarith)
  have b1 : |x i * Real.cos α + W i * Real.sin α| ≤ u ^ 2 * (1 + 1 / 512) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have k1 := (mul_le_of_le_one_right (abs_nonneg (x i)) (Real.abs_cos_le_one α)).trans hx
    have k2 := mul_le_mul hW (Real.abs_sin_le_abs.trans hα1) (abs_nonneg _) (by positivity)
    linarith
  have c1 : ‖((x i * Real.cos α + W i * Real.sin α : ℝ) : ℂ) * Complex.cos z‖ ≤
      u ^ 2 * (1 + 1 / 512) * (1 + 1 / 256) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul b1 (by linarith) (norm_nonneg _) (by positivity)
  have c2 : ‖(V i : ℂ) * Complex.sin z‖ ≤ u ^ 2 / 2 * (17 / 256) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hV (by linarith) (norm_nonneg _) (by positivity)
  have h : ‖orbitPt x W V α z v' i‖ ≤
      u ^ 2 * (1 + 1 / 512) * (1 + 1 / 256) + u ^ 2 / 2 * (17 / 256) + 9 / 16 :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add c1 c2)) hv0)
  linarith

/-- The rotations of a field with `|x_i| ≤ u²` on polynomially many sites stay in `|x_i| < 2 u²`,
with real and complex displacements, outside probability `e^{-2u²}`; the literal part of §46.2
[sub:exposure-2]. -/
theorem literal_orbit (Cn C₁ : ℝ) (hC₁ : 0 < C₁) : ∃ u₀ : ℝ, ∀ (S : Type) [Fintype S] (u : ℝ),
    u₀ ≤ u → (Fintype.card S : ℝ) ≤ u ^ Cn → ∀ x : S → ℝ, (∀ i, |x i| ≤ u ^ 2) →
    ((stdGauss S).prod (stdGauss S)) {p | ∃ (α : ℝ) (z : ℂ) (v' : S → ℂ), |α| ≤ (u ^ (-C₁)) ^ 2 ∧
      ‖z‖ ≤ u ^ (-C₁) ∧ vlen v' ≤ 9 * u ^ (-C₁) ∧
        ∃ i, 3 / 2 * u ^ 2 ≤ ‖orbitPt x p.1 p.2 α z v' i‖} ≤
    ENNReal.ofReal (Real.exp (-(2 * u ^ 2))) := by
  have h1 : ∀ᶠ u : ℝ in atTop, u ^ Cn ≤ Real.exp u := by
    filter_upwards [(isLittleO_rpow_exp_pos_mul_atTop Cn one_pos).bound one_pos] with u hu
    refine (le_abs_self _).trans ?_
    rwa [one_mul, one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)] at hu
  have h2 : ∀ᶠ u : ℝ in atTop, u ^ (-C₁) ≤ 1 / 16 :=
    (tendsto_rpow_neg_atTop hC₁).eventually (ge_mem_nhds (by norm_num))
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.1 (h1.and (h2.and (eventually_ge_atTop 5)))
  refine ⟨u₀, fun S _ u hu hS x hx => ?_⟩
  obtain ⟨k1, k2, k3⟩ := hu₀ u hu
  refine (measure_mono ?_).trans ((literal_pair_tail (S := S) (t := u ^ 2 / 2)
    (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro p ⟨α, z, v', hα, hz, hv, i, hi⟩
    refine ⟨i, ?_⟩
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    exact absurd hi (not_le.2 (literal_orbit_lt (by linarith) k2 x p.1 p.2 v' i (hx i) hc.1.le
      hc.2.le hα hz hv))
  · have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith
    calc Fintype.card S * (4 * Real.exp (-((u ^ 2 / 2) ^ 2 / 2)))
        ≤ Real.exp u * (Real.exp 2 * Real.exp (-((u ^ 2 / 2) ^ 2 / 2))) := by
          gcongr
          exact hS.trans k1
      _ = Real.exp (u + (2 + -((u ^ 2 / 2) ^ 2 / 2))) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have h5 : 25 ≤ u ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg u)]

end Orbit

/-! ### Gaussian fields with some of the coordinates drawn again -/

private theorem literal_std (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

private theorem literal_tileGauss (P : ℕ) : tileGauss P = stdGauss (Fin P × Fin P) := rfl

private theorem literal_tileGauss_prob (P : ℕ) : IsProbabilityMeasure (tileGauss P) := by
  rw [literal_tileGauss]
  exact literal_std _

section Gauss

attribute [local instance] literal_std literal_tileGauss_prob

variable {α β : Type*} [Fintype α] [Fintype β]

omit [Fintype α] [Fintype β] in
private theorem literal_extend_meas {𝕜 Ω : Type*} [MeasurableSpace 𝕜] [MeasurableSpace Ω]
    {e : α → β} (he : Function.Injective e) {g : Ω → α → 𝕜} {x : Ω → β → 𝕜} (hg : Measurable g)
    (hx : Measurable x) : Measurable fun w => Function.extend e (g w) (x w) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : ∃ p, e p = i
  · obtain ⟨p, rfl⟩ := hi
    simp only [he.extend_apply]
    exact (measurable_pi_apply p).comp hg
  · simp only [Function.extend_apply' _ _ _ hi]
    exact (measurable_pi_apply i).comp hx

/-- Drawing some of the coordinates again does not change the Gaussian law. -/
private theorem literal_resample {e : α → β} (he : Function.Injective e) :
    MeasurePreserving (fun p : (α → ℝ) × (β → ℝ) => Function.extend e p.1 p.2)
      ((stdGauss α).prod (stdGauss β)) (stdGauss β) := by
  classical
  refine ⟨literal_extend_meas he measurable_fst measurable_snd, ?_⟩
  refine (Measure.pi_eq fun B hB => ?_).symm
  rw [Measure.map_apply (literal_extend_meas he measurable_fst measurable_snd)
    (MeasurableSet.univ_pi hB)]
  have hset : (fun p : (α → ℝ) × (β → ℝ) => Function.extend e p.1 p.2) ⁻¹' Set.univ.pi B =
      (Set.univ.pi fun p => B (e p)) ×ˢ
        (Set.univ.pi fun i => if ∃ p, e p = i then Set.univ else B i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun i => ?_⟩
      · have := h (e a)
        rwa [he.extend_apply] at this
      · split_ifs with hi
        · trivial
        · have := h i
          rwa [Function.extend_apply' _ _ _ hi] at this
    · rintro ⟨h1, h2⟩ i
      by_cases hi : ∃ p, e p = i
      · obtain ⟨a, rfl⟩ := hi
        rw [he.extend_apply]
        exact h1 a
      · rw [Function.extend_apply' _ _ _ hi]
        have := h2 i
        rwa [ite_eq_right hi] at this
  rw [hset, Measure.prod_prod]
  unfold stdGauss
  rw [Measure.pi_pi, Measure.pi_pi, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i => ∃ p, e p = i) fun i => ProbabilityTheory.gaussianReal 0 1 (B i)]
  congr 1
  · have : (Finset.univ.filter fun i => ∃ p, e p = i) = Finset.univ.image e := by
      ext i; simp
    rw [this, Finset.prod_image fun a _ b _ h => he h]
  · rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : ∃ p, e p = i
    · rw [ite_eq_left hi, ite_eq_right (not_not.2 hi), measure_univ]
    · rw [ite_eq_right hi, ite_eq_left hi]

private theorem literal_marginal {e : α → β} (he : Function.Injective e) :
    MeasurePreserving (fun x : β → ℝ => x ∘ e) (stdGauss β) (stdGauss α) := by
  have hm : Measurable fun x : β → ℝ => x ∘ e :=
    measurable_pi_iff.2 fun p => measurable_pi_apply (e p)
  refine ⟨hm, ?_⟩
  have h := literal_resample he
  rw [← h.map_eq, Measure.map_map hm h.measurable]
  have : ((fun x : β → ℝ => x ∘ e) ∘ fun p : (α → ℝ) × (β → ℝ) => Function.extend e p.1 p.2) =
      Prod.fst := by
    funext p a
    exact he.extend_apply _ _ a
  rw [this]
  exact (measurePreserving_fst (μ := stdGauss α) (ν := stdGauss β)).map_eq

end Gauss

/-! ### Smoothing of a joint density -/

section Smooth

open Exposure

attribute [local instance] literal_std

variable {S L : Type} [Fintype S] [DecidableEq S] [MeasurableSpace L]

omit [Fintype S] [DecidableEq S] in
private theorem literal_rot_meas (θ : ℝ) : Measurable fun p : (S → ℝ) × (S → ℝ) => rotPt p θ := by
  unfold rotPt
  fun_prop

omit [DecidableEq S] in
private theorem literal_neg_mp : MeasurePreserving (fun x : S → ℝ => fun i => -x i) (stdGauss S)
    (stdGauss S) := by
  refine measurePreserving_pi _ _ fun _ => ⟨measurable_neg, ?_⟩
  have := ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  rwa [neg_zero] at this

/-- `P_t f(X)` is the mean of `f` over one rotation. -/
private theorem literal_semi_rot {f : (S → ℝ) → ℝ} {B t : ℝ} (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (ht : 0 ≤ t) (x : S → ℝ) :
    semi t f x = ∫ y, f (rotPt (x, y) (Real.arccos (Real.exp (-t)))) ∂stdGauss S := by
  set θ := Real.arccos (Real.exp (-t)) with hθ
  have hm : ∀ s, Measurable fun y => f (rotPt (x, y) s) := fun s =>
    hf.comp ((literal_rot_meas s).comp measurable_prodMk_left)
  have hi : ∀ s, Integrable (fun y => f (rotPt (x, y) s)) (stdGauss S) := fun s =>
    Integrable.of_bound (hm s).aestronglyMeasurable B (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hB _)
  have h1 : ∫ y, f (rotPt (x, y) (-θ)) ∂stdGauss S = ∫ y, f (rotPt (x, y) θ) ∂stdGauss S := by
    have h2 := (literal_neg_mp (S := S)).integral_comp' (f := MeasurableEquiv.neg (S → ℝ))
      (fun y => f (rotPt (x, y) θ))
    rw [← h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => congrArg f (funext fun i => ?_))
    simp [rotPt]
  rw [semi_rotation hf hB ht x, integral_div, integral_add (hi _) (hi _), ← hθ, h1,
    add_self_div_two]

private theorem literal_sm_rot {q : (S → ℝ) × L → ℝ} {B t : ℝ} (hq : Measurable q)
    (hB : ∀ w, |q w| ≤ B) (ht : 0 ≤ t) (w : (S → ℝ) × L) : circle_sm t q w =
      ∫ y, q (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) ∂stdGauss S :=
  literal_semi_rot (hq.comp measurable_prodMk_right) (fun x => hB (x, w.2)) ht w.1

private theorem literal_sm_meas {q : (S → ℝ) × L → ℝ} {B t : ℝ} (hq : Measurable q)
    (hB : ∀ w, |q w| ≤ B) (ht : 0 ≤ t) : Measurable (circle_sm t q) := by
  have e : circle_sm t q = fun w : (S → ℝ) × L =>
      ∫ y, q (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) ∂stdGauss S :=
    funext fun w => literal_sm_rot hq hB ht w
  rw [e]
  have h2 : StronglyMeasurable (Function.uncurry fun (w : (S → ℝ) × L) (y : S → ℝ) =>
      q (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2)) :=
    (hq.comp (((literal_rot_meas _).comp (by fun_prop)).prodMk (by fun_prop))).stronglyMeasurable
  exact h2.integral_prod_right.measurable

private theorem literal_sm_abs {q : (S → ℝ) × L → ℝ} {B t : ℝ} (hq : Measurable q)
    (hB : ∀ w, |q w| ≤ B) (ht : 0 ≤ t) (w : (S → ℝ) × L) : |circle_sm t q w| ≤ B :=
  (semi_basic (hq.comp measurable_prodMk_right) (hq.comp measurable_prodMk_right)
    (fun x => hB (x, w.2)) (fun x => hB (x, w.2)) ht ht).2.1 w.1

private theorem literal_sm_nonneg {q : (S → ℝ) × L → ℝ} {B t : ℝ} (hq : Measurable q)
    (hB : ∀ w, |q w| ≤ B) (h0 : ∀ w, 0 ≤ q w) (ht : 0 ≤ t) (w : (S → ℝ) × L) :
    0 ≤ circle_sm t q w := by
  rw [literal_sm_rot hq hB ht]
  exact integral_nonneg fun y => h0 _

omit [DecidableEq S] in
private theorem literal_int {π : Measure L} [IsProbabilityMeasure π] {f : (S → ℝ) × L → ℝ} {B : ℝ}
    (hf : Measurable f) (hB : ∀ w, |f w| ≤ B) : Integrable f ((stdGauss S).prod π) :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs]; exact hB w)

/-- The smoothing of a joint density moves to the test function. -/
private theorem literal_sm_dual {π : Measure L} [IsProbabilityMeasure π] {q g : (S → ℝ) × L → ℝ}
    {B t : ℝ} (hq : Measurable q) (hg : Measurable g) (hB : ∀ w, |q w| ≤ B)
    (hB' : ∀ w, |g w| ≤ B) (ht : 0 ≤ t) :
    ∫ w, circle_sm t q w * g w ∂(stdGauss S).prod π =
      ∫ w, q w * circle_sm t g w ∂(stdGauss S).prod π := by
  have hb : ∀ {a c : ℝ}, |a| ≤ B → |c| ≤ B → |a * c| ≤ B * B := fun ha hc => by
    rw [abs_mul]
    exact mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha)
  have i1 : Integrable (fun w => circle_sm t q w * g w) ((stdGauss S).prod π) :=
    literal_int ((literal_sm_meas hq hB ht).mul hg) fun w => hb (literal_sm_abs hq hB ht w) (hB' w)
  have i2 : Integrable (fun w => q w * circle_sm t g w) ((stdGauss S).prod π) :=
    literal_int (hq.mul (literal_sm_meas hg hB' ht)) fun w => hb (hB w) (literal_sm_abs hg hB' ht w)
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ℓ => ?_)
  exact (semi_basic (hq.comp measurable_prodMk_right) (hg.comp measurable_prodMk_right)
    (fun x => hB (x, ℓ)) (fun x => hB' (x, ℓ)) ht ht).2.2.2.1

/-- An event that has small probability after the rotation of almost every pair of the first law
has small mass under the smoothed density. -/
private theorem literal_sm_transfer {π : Measure L} [IsProbabilityMeasure π] {q : (S → ℝ) × L → ℝ}
    {Λ t δ : ℝ} (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λ)
    (h1 : ∫ w, q w ∂(stdGauss S).prod π = 1) (ht : 0 ≤ t) (hδ : 0 ≤ δ) {A : Set ((S → ℝ) × L)}
    (hA : MeasurableSet A) (h : ∀ᵐ w ∂(stdGauss S).prod π, q w ≠ 0 →
      stdGauss S {y | (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) ∈ A} ≤
        ENNReal.ofReal δ) :
    0 ≤ ∫ w, A.indicator (circle_sm t q) w ∂(stdGauss S).prod π ∧
      ∫ w, A.indicator (circle_sm t q) w ∂(stdGauss S).prod π ≤ δ := by
  have hB : ∀ w, |q w| ≤ max Λ 1 := fun w => by
    rw [abs_of_nonneg (h0 w)]; exact (hΛ w).trans (le_max_left _ _)
  have hg : Measurable (A.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hA
  have hgB : ∀ w, |A.indicator (fun _ => (1 : ℝ)) w| ≤ max Λ 1 := fun w => by
    refine le_trans ?_ (le_max_right _ _)
    by_cases hw : w ∈ A <;> simp [hw]
  refine ⟨integral_nonneg fun w => Set.indicator_nonneg (fun w _ =>
    literal_sm_nonneg hq hB h0 ht w) w, ?_⟩
  have e : (fun w => A.indicator (circle_sm t q) w) =
      fun w => circle_sm t q w * A.indicator (fun _ => (1 : ℝ)) w := by
    funext w
    by_cases hw : w ∈ A <;> simp [hw]
  rw [e, literal_sm_dual hq hg hB hgB ht]
  have h2 : ∫ w, q w * δ ∂(stdGauss S).prod π = δ := by rw [integral_mul_const, h1, one_mul]
  conv_rhs => rw [← h2]
  have hbd : ∀ {a c : ℝ}, |a| ≤ max Λ 1 → |c| ≤ max Λ 1 → |a * c| ≤ max Λ 1 * max Λ 1 :=
    fun ha hc => by
      rw [abs_mul]
      exact mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha)
  refine integral_mono_ae (literal_int (hq.mul (literal_sm_meas hg hgB ht))
    fun w => hbd (hB w) (literal_sm_abs hg hgB ht w)) ((literal_int hq hB).mul_const δ) ?_
  filter_upwards [h] with w hw
  rcases eq_or_ne (q w) 0 with hz | hz
  · simp [hz]
  · refine mul_le_mul_of_nonneg_left ?_ (h0 w)
    rw [literal_sm_rot hg hgB ht]
    have hm : MeasurableSet {y : S → ℝ | (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) ∈ A} :=
      (((literal_rot_meas _).comp measurable_prodMk_left).prodMk measurable_const) hA
    have e2 : (fun y : S → ℝ => A.indicator (fun _ => (1 : ℝ))
        (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2)) =
        {y : S → ℝ | (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) ∈ A}.indicator 1 := by
      funext y
      by_cases hy : (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) ∈ A <;> simp [hy]
    rw [e2, integral_indicator_one hm]
    exact ENNReal.toReal_le_of_le_ofReal hδ (hw hz)

private theorem literal_sm_one {π : Measure L} [IsProbabilityMeasure π] {q : (S → ℝ) × L → ℝ}
    {Λ t : ℝ} (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λ)
    (h1 : ∫ w, q w ∂(stdGauss S).prod π = 1) (ht : 0 ≤ t) :
    ∫ w, circle_sm t q w ∂(stdGauss S).prod π = 1 := by
  have hB : ∀ w, |q w| ≤ max Λ 1 := fun w => by
    rw [abs_of_nonneg (h0 w)]; exact (hΛ w).trans (le_max_left _ _)
  have h2 := literal_sm_dual (π := π) (g := fun _ => 1) hq measurable_const hB
    (fun w => by rw [abs_one]; exact le_max_right _ _) ht
  have h3 : ∀ w : (S → ℝ) × L, circle_sm t (fun _ => (1 : ℝ)) w = 1 := fun w => by
    rw [literal_sm_rot (B := 1) measurable_const (fun _ => by simp) ht]
    simp
  simp only [h3, mul_one] at h2
  rw [h2, h1]

/-- The mass of the inner domain under the smoothed density. -/
private theorem literal_norm_bd {π : Measure L} [IsProbabilityMeasure π] {q : (S → ℝ) × L → ℝ}
    {Λ t δ : ℝ} (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λ)
    (h1 : ∫ w, q w ∂(stdGauss S).prod π = 1) (ht : 0 ≤ t) (hδ : 0 ≤ δ) {D : Set ((S → ℝ) × L)}
    (hD : MeasurableSet D) (h : ∀ w, q w ≠ 0 →
      stdGauss S {y | (rotPt (w.1, y) (Real.arccos (Real.exp (-t))), w.2) ∉ D} ≤
        ENNReal.ofReal δ) :
    1 - δ ≤ circle_norm t π q D ∧ circle_norm t π q D ≤ 1 := by
  have hB : ∀ w, |q w| ≤ max Λ 1 := fun w => by
    rw [abs_of_nonneg (h0 w)]; exact (hΛ w).trans (le_max_left _ _)
  have h2 := literal_sm_transfer hq h0 hΛ h1 ht hδ hD.compl (Filter.Eventually.of_forall h)
  have hi := literal_int (π := π) (literal_sm_meas hq hB ht) (literal_sm_abs hq hB ht)
  have h3 := integral_add_compl hD hi
  rw [integral_indicator hD.compl] at h2
  rw [literal_sm_one hq h0 hΛ h1 ht] at h3
  rw [circle_norm, integral_indicator hD]
  constructor <;> linarith [h2.1, h2.2]

private theorem literal_sm_core {q : (S → ℝ) × L → ℝ} {B t : ℝ} (hq : Measurable q)
    (hB : ∀ w, |q w| ≤ B) (ht : 0 ≤ t) {C : Set S}
    (hC : ∀ ℓ x x', (∀ i ∈ C, x i = x' i) → q (x, ℓ) = q (x', ℓ)) (ℓ : L) {x x' : S → ℝ}
    (hx : ∀ i ∈ C, x i = x' i) : circle_sm t q (x, ℓ) = circle_sm t q (x', ℓ) := by
  have e : ∀ z : S → ℝ, circle_sm t q (z, ℓ) =
      ∫ y, q (rotPt (z, y) (Real.arccos (Real.exp (-t))), ℓ) ∂stdGauss S := fun z =>
    literal_sm_rot hq hB ht (z, ℓ)
  rw [e, e]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => hC ℓ _ _ fun i hi => ?_)
  simp only [rotPt, hx i hi]

omit [Fintype S] [DecidableEq S] in
/-- The rotation of §45.5 is the rotation by the angle `arccos (e^{-r})`. -/
private theorem literal_rotField {r : ℝ} (hr : 0 ≤ r) (X U : S → ℝ) :
    rotField r X U = rotPt (X, U) (Real.arccos (Real.exp (-r))) := by
  have h1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : Real.exp (-(2 * r)) = Real.exp (-r) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  funext i
  simp only [rotField, rotPt]
  rw [Real.cos_arccos (by linarith [Real.exp_pos (-r)]) h1, Real.sin_arccos, h2]
  ring

end Smooth

/-! ### The base law and the output densities -/

section Dens

open Exposure

attribute [local instance] literal_std literal_tileGauss_prob

variable {L : Type} [MeasurableSpace L] {Q : ℕ}

/-- The density of the base law: the smoothed density, restricted to `D` and normalized. -/
def literal_dens (r : ℝ) (π : Measure L) (q : TileField Q × L → ℝ) (D : Set (L × TileField Q))
    (w : L × TileField Q) : ENNReal :=
  ENNReal.ofReal ((circle_norm r π q (Prod.swap ⁻¹' D))⁻¹ *
    (Prod.swap ⁻¹' D).indicator (circle_sm r q) w.swap)

variable {r Λ : ℝ} {π : Measure L} [IsProbabilityMeasure π] {q : TileField Q × L → ℝ}
  {D : Set (L × TileField Q)}

private theorem literal_dens_props (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λ)
    (hr : 0 ≤ r) (hD : MeasurableSet D) (hZ : 1 / 2 ≤ circle_norm r π q (Prod.swap ⁻¹' D)) :
    Measurable (literal_dens r π q D) ∧ (∀ w, literal_dens r π q D w ≤ ENNReal.ofReal (2 * Λ)) ∧
      (∀ w ∉ D, literal_dens r π q D w = 0) ∧
      ((π.prod (tileGauss Q)).withDensity (literal_dens r π q D)) Set.univ = 1 := by
  have hB : ∀ w, |q w| ≤ Λ := fun w => by rw [abs_of_nonneg (h0 w)]; exact hΛ w
  have hsw : MeasurableSet (Prod.swap ⁻¹' D : Set (TileField Q × L)) := hD.preimage measurable_swap
  set Z := circle_norm r π q (Prod.swap ⁻¹' D) with hZd
  have hZ0 : 0 < Z := by linarith
  have hm : Measurable ((Prod.swap ⁻¹' D : Set (TileField Q × L)).indicator (circle_sm r q)) :=
    (literal_sm_meas hq hB hr).indicator hsw
  have hn : ∀ w, 0 ≤ (Prod.swap ⁻¹' D : Set (TileField Q × L)).indicator (circle_sm r q) w :=
    fun w => Set.indicator_nonneg (fun w _ => literal_sm_nonneg hq hB h0 hr w) w
  have hdm : Measurable (literal_dens r π q D) :=
    ((hm.comp measurable_swap).const_mul _).ennreal_ofReal
  have hle : ∀ w, (Prod.swap ⁻¹' D : Set (TileField Q × L)).indicator (circle_sm r q) w ≤ Λ := by
    intro w
    refine Set.indicator_le' (fun w _ => ?_) (fun w _ => (h0 w).trans (hΛ w)) w
    exact (le_abs_self _).trans (literal_sm_abs hq hB hr w)
  refine ⟨hdm, fun w => ENNReal.ofReal_le_ofReal ?_, fun w hw => ?_, ?_⟩
  · refine mul_le_mul ?_ (hle _) (hn _) zero_le_two
    rw [inv_le_comm₀ hZ0 zero_lt_two]
    linarith
  · rw [literal_dens, Set.indicator_of_notMem (show w.swap ∉ (Prod.swap ⁻¹' D : Set _) from hw),
      mul_zero, ENNReal.ofReal_zero]
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have e := (Measure.measurePreserving_swap (μ := tileGauss Q) (ν := π)).lintegral_comp hdm
    rw [← e]
    simp only [literal_dens, Prod.swap_swap]
    rw [← hZd, literal_tileGauss, ← ofReal_integral_eq_lintegral_ofReal
      ((literal_int (B := Λ) hm fun w => by rw [abs_of_nonneg (hn w)]; exact hle w).const_mul _)
      (Filter.Eventually.of_forall fun w => mul_nonneg (inv_nonneg.2 hZ0.le) (hn w)),
      integral_const_mul]
    change ENNReal.ofReal (Z⁻¹ * Z) = 1
    rw [inv_mul_cancel₀ hZ0.ne', ENNReal.ofReal_one]

omit [IsProbabilityMeasure π] in
private theorem literal_dens_core (hq : Measurable q) (hB : ∀ w, |q w| ≤ Λ) (hr : 0 ≤ r)
    {C : Set (Fin Q × Fin Q)}
    (hC : ∀ ℓ x x', (∀ i ∈ C, x i = x' i) → q (x, ℓ) = q (x', ℓ))
    (hDC : ∀ ℓ x x', (∀ i ∈ C, x i = x' i) → ((ℓ, x) ∈ D ↔ (ℓ, x') ∈ D)) (ℓ : L)
    {x x' : TileField Q} (hx : ∀ i ∈ C, x i = x' i) :
    literal_dens r π q D (ℓ, x) = literal_dens r π q D (ℓ, x') := by
  have h1 := literal_sm_core hq hB hr hC ℓ hx
  have h2 := hDC ℓ x x' hx
  rw [literal_dens, literal_dens]
  congr 2
  by_cases h : (ℓ, x) ∈ D
  · rw [Set.indicator_of_mem (show (ℓ, x).swap ∈ (Prod.swap ⁻¹' D : Set _) from h),
      Set.indicator_of_mem (show (ℓ, x').swap ∈ (Prod.swap ⁻¹' D : Set _) from h2.1 h)]
    exact h1
  · rw [Set.indicator_of_notMem (show (ℓ, x).swap ∉ (Prod.swap ⁻¹' D : Set _) from h),
      Set.indicator_of_notMem (show (ℓ, x').swap ∉ (Prod.swap ⁻¹' D : Set _) from
        fun h' => h (h2.2 h'))]

/-- The density of the image under a family of small maps, as a real function that is zero at the
parameters outside `adm`. -/
private theorem literal_out {K₀ K : Type} [MeasurableSpace K₀] [StandardBorelSpace K₀]
    [MeasurableSpace K] [StandardBorelSpace L] {κ Λ : ℝ} {C : Set (Fin Q × Fin Q)} {adm₀ : Set K₀}
    {F : K₀ → L × TileField Q → TileField Q} {i : K₀ → L × TileField Q → ℝ}
    (h : SmallMaps κ C adm₀ D F i) (hΛ : 0 ≤ Λ) {g : L × TileField Q → ENNReal}
    (hg : Measurable g) (hgΛ : ∀ w, g w ≤ ENNReal.ofReal Λ) (hgD : ∀ w ∉ D, g w = 0)
    (hgC : ∀ ℓ x x', (∀ i ∈ C, x i = x' i) → g (ℓ, x) = g (ℓ, x')) {adm : Set K}
    (hadm : MeasurableSet adm) {sh : K → K₀} (hsh : Measurable sh)
    (hsa : ∀ k ∈ adm, sh k ∈ adm₀) :
    ∃ out : K → L → TileField Q → ℝ,
      (Measurable fun w : K × (L × TileField Q) => out w.1 w.2.1 w.2.2) ∧
      (∀ k ℓ x, 0 ≤ out k ℓ x ∧ out k ℓ x ≤ Real.exp κ * Λ) ∧
      (∀ k ℓ x x', (∀ i ∈ C, x i = x' i) → out k ℓ x = out k ℓ x') ∧
      (∀ k ∈ adm, ∀ w ∈ D, out k w.1 (F (sh k) w) = (g w).toReal * Real.exp (-i (sh k) w)) ∧
      (∀ k ℓ z, (k ∈ adm → ∀ x, (ℓ, x) ∈ D → F (sh k) (ℓ, x) ≠ z) → out k ℓ z = 0) ∧
      ∀ k ∈ adm, ((π.prod (tileGauss Q)).withDensity g).map (fun w => (w.1, F (sh k) w)) =
        (π.prod (tileGauss Q)).withDensity fun w => ENNReal.ofReal (out k w.1 w.2) := by
  classical
  obtain ⟨q', m1, m2, m3, m4, m5, m6⟩ := image_density h π hΛ g hg hgΛ hgD hgC
  have hfin : ∀ w, q' w ≠ ⊤ := fun w => ((m2 w).trans_lt ENNReal.ofReal_lt_top).ne
  have hexp : 0 ≤ Real.exp κ * Λ := mul_nonneg (Real.exp_nonneg _) hΛ
  refine ⟨fun k ℓ x => if k ∈ adm then (q' (sh k, ℓ, x)).toReal else 0, ?_, fun k ℓ x => ?_,
    fun k ℓ x x' hx => ?_, fun k hk w hw => ?_, fun k ℓ z hz => ?_, fun k hk => ?_⟩
  · refine Measurable.ite (hadm.preimage measurable_fst) ?_ measurable_const
    exact (m1.comp ((hsh.comp measurable_fst).prodMk measurable_snd)).ennreal_toReal
  · dsimp only
    split_ifs
    · exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hexp (m2 _)⟩
    · exact ⟨le_rfl, hexp⟩
  · dsimp only
    rw [m3 (sh k) ℓ x x' hx]
  · dsimp only
    rw [ite_eq_left hk, m4 (sh k) (hsa k hk) w hw, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  · dsimp only
    by_cases hk : k ∈ adm
    · rw [ite_eq_left hk, m5 (sh k) (hsa k hk) ℓ z (hz hk), ENNReal.toReal_zero]
    · rw [ite_eq_right hk]
  · rw [m6 (sh k) (hsa k hk)]
    refine congrArg _ (funext fun w => ?_)
    dsimp only
    rw [ite_eq_left hk, ENNReal.ofReal_toReal (hfin _)]

/-- A map with an independent parameter: the density of the joint image is the density at fixed
parameter. -/
private theorem literal_fiber {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ}
    [IsProbabilityMeasure ν] {β : Measure (L × TileField Q)} [SFinite β]
    {g : Θ → L × TileField Q → ENNReal} {F : Θ → L × TileField Q → TileField Q}
    (hg : Measurable fun w : Θ × (L × TileField Q) => g w.1 w.2)
    (hF : Measurable fun w : Θ × (L × TileField Q) => F w.1 w.2)
    (h : ∀ᵐ θ ∂ν, β.map (fun w => (w.1, F θ w)) = (π.prod (tileGauss Q)).withDensity (g θ)) :
    ((π.prod ν).prod (tileGauss Q)).withDensity (fun w => g w.1.2 (w.1.1, w.2)) =
      (β.prod ν).map fun w => ((w.1.1, w.2), F w.2 w.1) := by
  have mT : Measurable fun w : (L × TileField Q) × Θ => ((w.1.1, w.2), F w.2 w.1) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (hF.comp measurable_swap)
  have mg : Measurable fun w : (L × Θ) × TileField Q => g w.1.2 (w.1.1, w.2) :=
    hg.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have mgs : ∀ θ, Measurable (g θ) := fun θ => hg.comp measurable_prodMk_left
  have mφs : ∀ θ, Measurable fun w : L × TileField Q => φ ((w.1, θ), w.2) := fun θ =>
    hφ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have mφ' : Measurable fun w : (L × TileField Q) × Θ => φ ((w.1.1, w.2), F w.2 w.1) := hφ.comp mT
  have mφ'' : Measurable fun w : (L × Θ) × TileField Q => g w.1.2 (w.1.1, w.2) * φ w := mg.mul hφ
  have mφ3 : Measurable fun w : Θ × (L × TileField Q) =>
      g w.1 w.2 * φ ((w.2.1, w.1), w.2.2) :=
    hg.mul (hφ.comp (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))
  rw [lintegral_map hφ mT, lintegral_withDensity_eq_lintegral_mul _ mg hφ,
    lintegral_prod_symm _ mφ'.aemeasurable]
  have right : ∫⁻ θ, ∫⁻ w, φ ((w.1, θ), F θ w) ∂β ∂ν =
      ∫⁻ θ, ∫⁻ w, g θ w * φ ((w.1, θ), w.2) ∂π.prod (tileGauss Q) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [h] with θ hθ
    have mFθ : Measurable fun w : L × TileField Q => (w.1, F θ w) :=
      measurable_fst.prodMk (hF.comp measurable_prodMk_left)
    have e1 := lintegral_map (μ := β) (mφs θ) mFθ
    rw [hθ, lintegral_withDensity_eq_lintegral_mul _ (mgs θ) (mφs θ)] at e1
    exact e1.symm
  rw [right]
  change ∫⁻ w, g w.1.2 (w.1.1, w.2) * φ w ∂(π.prod ν).prod (tileGauss Q) = _
  rw [lintegral_prod _ mφ''.aemeasurable, lintegral_prod_symm _
    (mφ''.lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun θ => ?_
  exact (lintegral_prod _ (mφ3.comp measurable_prodMk_left).aemeasurable).symm

private theorem literal_cube (J : Type) [Fintype J] :
    ∀ᵐ θ ∂cubeLaw J, ∀ j, |θ j| ≤ 1 := by
  refine ae_all_iff.2 fun j => ?_
  have h1 : ∀ᵐ x ∂jitter, |x| ≤ 1 := by
    unfold jitter
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact abs_le.2 hx
  have : IsFiniteMeasure jitter := ⟨by
    rw [jitter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  exact (Measure.quasiMeasurePreserving_eval (fun _ : J => jitter) j).ae h1

private theorem literal_snd_density {L : Type} [MeasurableSpace L] {Q : ℕ} (π : Measure L)
    [IsProbabilityMeasure π] {G : L × TileField Q → ENNReal} (hG : Measurable G) :
    ((π.prod (tileGauss Q)).withDensity G).map Prod.snd =
      (tileGauss Q).withDensity fun x => ∫⁻ ℓ, G (ℓ, x) ∂π := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have m1 : Measurable fun w : L × TileField Q => φ w.2 := hφ.comp measurable_snd
  have m2 : Measurable fun w : L × TileField Q => G w * φ w.2 := hG.mul m1
  have m3 : Measurable fun x : TileField Q => ∫⁻ ℓ, G (ℓ, x) ∂π := hG.lintegral_prod_left'
  rw [lintegral_map hφ measurable_snd, lintegral_withDensity_eq_lintegral_mul _ hG m1,
    lintegral_withDensity_eq_lintegral_mul _ m3 hφ]
  change ∫⁻ w, G w * φ w.2 ∂π.prod (tileGauss Q) = _
  rw [lintegral_prod_symm _ m2.aemeasurable]
  refine lintegral_congr fun x => ?_
  have m4 : Measurable fun ℓ => G (ℓ, x) := hG.comp measurable_prodMk_right
  exact lintegral_mul_const (φ x) m4

end Dens

/-! ### The selected density on the tile -/

section Select

open Exposure

attribute [local instance] literal_std literal_tileGauss_prob

/-- A law dominated by a multiple of `ν` has a density that is bounded at every point. -/
private theorem literal_rn {X : Type*} [MeasurableSpace X] {ν β : Measure X} [IsFiniteMeasure ν]
    [IsFiniteMeasure β] {c : ENNReal} (hc : c ≠ ⊤) (h : β ≤ c • ν) :
    ∃ f : X → ENNReal, Measurable f ∧ (∀ x, f x ≤ c) ∧ β = ν.withDensity f := by
  have : IsFiniteMeasure (c • ν) := ⟨by
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have h1 := Measure.withDensity_rnDeriv_eq β (c • ν) (Measure.absolutelyContinuous_of_le h)
  have h2 := Measure.rnDeriv_le_one_of_le h
  have hm : Measurable fun x => min (β.rnDeriv (c • ν) x) 1 :=
    (Measure.measurable_rnDeriv _ _).min measurable_const
  refine ⟨fun x => c * min (β.rnDeriv (c • ν) x) 1, hm.const_mul c, fun x => ?_, ?_⟩
  · exact (mul_le_mul_right (min_le_right _ _) c).trans_eq (mul_one c)
  · have h3 : (c • ν).withDensity (fun x => min (β.rnDeriv (c • ν) x) 1) = β := by
      refine Eq.trans (withDensity_congr_ae ?_) h1
      filter_upwards [h2] with x hx
      exact min_eq_left hx
    refine h3.symm.trans ?_
    rw [withDensity_smul_measure, ← withDensity_smul _ hm]
    rfl

variable {α L : Type} [Fintype α] [MeasurableSpace L] {π : Measure L} [IsProbabilityMeasure π]
  {Q : ℕ} {e : α → Fin Q × Fin Q} {Λ : ℝ} {β : Measure ((α → ℝ) × L)} [IsProbabilityMeasure β]

private theorem literal_select (he : Function.Injective e) (hΛ : 0 ≤ Λ)
    (hβ : β ≤ ENNReal.ofReal Λ • (stdGauss α).prod π) {G : (α → ℝ) × L → Prop}
    (hG : ∀ᵐ w ∂β, G w) {R : Set ((α → ℝ) × L)} (hR : MeasurableSet R) (hRβ : ∀ᵐ w ∂β, w ∈ R) :
    ∃ q : TileField Q × L → ℝ, Measurable q ∧ (∀ w, 0 ≤ q w) ∧ (∀ w, q w ≤ Λ) ∧
      ∫ w, q w ∂(tileGauss Q).prod π = 1 ∧ (∀ w, (w.1 ∘ e, w.2) ∉ R → q w = 0) ∧
      (∀ ℓ x x', (∀ i ∈ Set.range e, x i = x' i) → q (x, ℓ) = q (x', ℓ)) ∧
      ∀ᵐ w ∂(tileGauss Q).prod π, q w ≠ 0 → G (w.1 ∘ e, w.2) := by
  obtain ⟨f, hf, hfΛ, hfβ⟩ := literal_rn ENNReal.ofReal_ne_top hβ
  set F : (α → ℝ) × L → ENNReal := R.indicator f with hFd
  have hF : Measurable F := hf.indicator hR
  have hFf : ∀ w, F w ≤ f w := fun w => Set.indicator_le_self _ _ _
  have hFt : ∀ w, F w ≠ ⊤ := fun w =>
    (((hFf w).trans (hfΛ w)).trans_lt ENNReal.ofReal_lt_top).ne
  have hmp : MeasurePreserving (fun w : TileField Q × L => (w.1 ∘ e, w.2))
      ((tileGauss Q).prod π) ((stdGauss α).prod π) :=
    (literal_marginal he).prod (MeasurePreserving.id π)
  have hq : Measurable fun w : TileField Q × L => (F (w.1 ∘ e, w.2)).toReal :=
    (hF.comp hmp.measurable).ennreal_toReal
  refine ⟨fun w => (F (w.1 ∘ e, w.2)).toReal, hq, fun w => ENNReal.toReal_nonneg,
    fun w => ENNReal.toReal_le_of_le_ofReal hΛ ((hFf _).trans (hfΛ _)), ?_, fun w hw => ?_,
    fun ℓ x x' hx => ?_, ?_⟩
  · have hm : ∫⁻ w, F w ∂(stdGauss α).prod π = 1 := by
      have h1 : β R = 1 := by
        have := measure_congr (μ := β) (s := R) (t := Set.univ)
          (Filter.eventuallyEqSet_univ.2 hRβ)
        rw [this, measure_univ]
      rw [hFd, lintegral_indicator hR, ← withDensity_apply _ hR, ← hfβ, h1]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun w => ENNReal.toReal_nonneg) hq.aestronglyMeasurable]
    have h2 : ∫⁻ w, ENNReal.ofReal (F (w.1 ∘ e, w.2)).toReal ∂(tileGauss Q).prod π = 1 := by
      rw [← hm, ← hmp.lintegral_comp hF]
      exact lintegral_congr fun w => ENNReal.ofReal_toReal (hFt _)
    rw [h2, ENNReal.toReal_one]
  · dsimp only
    rw [hFd, Set.indicator_of_notMem hw, ENNReal.toReal_zero]
  · have h1 : x ∘ e = x' ∘ e := funext fun p => hx _ ⟨p, rfl⟩
    dsimp only
    rw [h1]
  · rw [hfβ, ae_withDensity_iff hf] at hG
    filter_upwards [hmp.quasiMeasurePreserving.ae hG] with w hw hq0
    refine hw fun h0 => hq0 ?_
    have h1 := hFf (w.1 ∘ e, w.2)
    rw [h0, nonpos_iff_eq_zero] at h1
    rw [h1, ENNReal.toReal_zero]

end Select

/-! ### The witness under the base law -/

section Witness

open Exposure

attribute [local instance] literal_std literal_tileGauss_prob

private theorem literal_cont_op {N : ℕ} [NeZero N] (M d : ℝ) (x : Site N) :
    Continuous fun p : (Site N → ℝ) × (Site N → ℝ) => packOp M d p.1 p.2 x := by
  unfold packOp latLap
  fun_prop

/-- The fields with the form bounds and a witness are a closed set. -/
private theorem literal_good_closed {N : ℕ} [NeZero N] (a b t : ℝ) {M d : ℝ} (hh : 0 < packH M d) :
    IsClosed {X : Site N → ℝ | ∃ ψ, FormOK a b M d X ∧ IsDualWitness t M d X ψ} := by
  have hpair : ∀ f : Site N → ℝ, Continuous fun p : (Site N → ℝ) × (Site N → ℝ) =>
      latPair (packH M d) f (packOp M d p.1 p.2) := fun f => by
    unfold latPair
    exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
      continuous_const.mul (literal_cont_op M d x))
  have hform : IsClosed {X : Site N → ℝ | FormOK a b M d X} := by
    have hc : ∀ f g : Site N → ℝ,
        Continuous fun X : Site N → ℝ => latPair (packH M d) f (packOp M d X g) := fun f g =>
      (hpair f).comp (continuous_id.prodMk continuous_const)
    simp only [FormOK, Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => (isClosed_le continuous_const (hc f f)).inter
        (isClosed_le (hc f g).abs continuous_const)
  set B : ℝ := edgeU M (4 - d) ^ 6 / packH M d with hB
  have hB0 : 0 ≤ B := by positivity
  have hbd : ∀ X ψ : Site N → ℝ, IsDualWitness t M d X ψ → ψ ∈ Metric.closedBall 0 B := by
    intro X ψ h
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB0]
    intro x
    rw [Real.norm_eq_abs, hB, le_div_iff₀ hh]
    refine (abs_le_of_sq_le_sq (a := |ψ x| * packH M d) ?_ (by positivity)).trans' (le_abs_self _)
    refine le_trans ?_ h.2.2.1
    have hg : 0 ≤ latGrad ψ := Finset.sum_nonneg fun y _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    refine le_trans ?_ (le_add_of_nonneg_right hg)
    rw [mul_pow, sq_abs, mul_comm, latMass]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun y => ψ y ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)) (sq_nonneg _)
  have hcl : IsClosed {p : (Site N → ℝ) × Metric.closedBall (0 : Site N → ℝ) B |
      FormOK a b M d p.1 ∧ IsDualWitness t M d p.1 p.2} := by
    have hv : Continuous fun p : (Site N → ℝ) × Metric.closedBall (0 : Site N → ℝ) B =>
        (p.2 : Site N → ℝ) := continuous_subtypeVal.comp continuous_snd
    have hψ : ∀ x, Continuous fun p : (Site N → ℝ) × Metric.closedBall (0 : Site N → ℝ) B =>
        (p.2 : Site N → ℝ) x := fun x => (continuous_apply x).comp hv
    rw [Set.ofPred_and]
    refine (hform.preimage continuous_fst).inter ?_
    simp only [IsDualWitness, Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · simp only [SuppIn, Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (hψ x) continuous_const
    · exact isClosed_eq (hψ 0) continuous_const
    · refine isClosed_le ?_ continuous_const
      unfold latH1 latMass latGrad
      fun_prop
    · simp only [Packet.DualLe, Set.ofPred_forall]
      exact isClosed_iInter fun f => isClosed_iInter fun _ =>
        isClosed_le ((hpair f).comp (continuous_fst.prodMk hv)).abs continuous_const
  have : CompactSpace (Metric.closedBall (0 : Site N → ℝ) B) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have himg := isClosedMap_fst_of_compactSpace _ hcl
  convert himg using 1
  ext X
  constructor
  · rintro ⟨ψ, h⟩
    exact ⟨(X, ⟨ψ, hbd X ψ h.2⟩), h, rfl⟩
  · rintro ⟨p, h, rfl⟩
    exact ⟨_, h⟩

variable {L : Type} [MeasurableSpace L] {π : Measure L} [IsProbabilityMeasure π] {Q : ℕ}
  {q : TileField Q × L → ℝ} {Λ r δ : ℝ} {D : Set (L × TileField Q)}

/-- The base law of an event is at most twice its mass under the smoothed density. -/
private theorem literal_base_le (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λ)
    (hr : 0 ≤ r) (hZ : 1 / 2 ≤ circle_norm r π q (Prod.swap ⁻¹' D)) {A : Set (L × TileField Q)}
    (hA : MeasurableSet A)
    (h : ∫ w, (Prod.swap ⁻¹' A : Set (TileField Q × L)).indicator (circle_sm r q) w
      ∂(tileGauss Q).prod π ≤ δ) :
    ((π.prod (tileGauss Q)).withDensity (literal_dens r π q D)) A ≤ ENNReal.ofReal (2 * δ) := by
  have hB : ∀ w, |q w| ≤ Λ := fun w => by rw [abs_of_nonneg (h0 w)]; exact hΛ w
  have hsA : MeasurableSet (Prod.swap ⁻¹' A : Set (TileField Q × L)) := hA.preimage measurable_swap
  have hn := literal_sm_nonneg hq hB h0 hr
  set g : TileField Q × L → ℝ := fun w =>
    2 * (Prod.swap ⁻¹' A : Set (TileField Q × L)).indicator (circle_sm r q) w with hg
  have hgm : Measurable g := ((literal_sm_meas hq hB hr).indicator hsA).const_mul 2
  have hin : ∀ w, 0 ≤ (Prod.swap ⁻¹' A : Set (TileField Q × L)).indicator (circle_sm r q) w ∧
      (Prod.swap ⁻¹' A : Set (TileField Q × L)).indicator (circle_sm r q) w ≤ Λ := fun w =>
    ⟨Set.indicator_nonneg (fun w _ => hn w) w, Set.indicator_le'
      (fun w _ => (le_abs_self _).trans (literal_sm_abs hq hB hr w))
      (fun w _ => (h0 w).trans (hΛ w)) w⟩
  have hgi : Integrable g ((tileGauss Q).prod π) := by
    refine Integrable.const_mul (Integrable.of_bound
      ((literal_sm_meas hq hB hr).indicator hsA).aestronglyMeasurable Λ
      (Filter.Eventually.of_forall fun w => ?_)) 2
    rw [Real.norm_of_nonneg (hin w).1]
    exact (hin w).2
  rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  refine (lintegral_mono (g := fun w => ENNReal.ofReal (g w.swap)) fun w => ?_).trans ?_
  · by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hg]
      dsimp only
      rw [Set.indicator_of_mem (show w.swap ∈ (Prod.swap ⁻¹' A : Set _) from hw)]
      refine mul_le_mul ?_ (Set.indicator_le_self' (fun w _ => hn w) _)
        (Set.indicator_nonneg (fun w _ => hn w) _) zero_le_two
      rw [inv_le_comm₀ (by linarith) zero_lt_two]
      linarith
    · rw [Set.indicator_of_notMem hw]
      exact zero_le
  · rw [(Measure.measurePreserving_swap (μ := π) (ν := tileGauss Q)).lintegral_comp
      hgm.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal hgi
      (Filter.Eventually.of_forall fun w => mul_nonneg zero_le_two (hin w).1), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- An event on some of the coordinates that has small probability after the rotation of almost all
fields of the first law. -/
private theorem literal_rotated {α : Type} [Fintype α] {e : α → Fin Q × Fin Q}
    (he : Function.Injective e) (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λ)
    (h1 : ∫ w, q w ∂(tileGauss Q).prod π = 1) (hr : 0 ≤ r)
    (hZ : 1 / 2 ≤ circle_norm r π q (Prod.swap ⁻¹' D)) (hδ : 0 ≤ δ) {B : Set (α → ℝ)}
    (hB : MeasurableSet B) (h : ∀ᵐ w ∂(tileGauss Q).prod π, q w ≠ 0 →
      stdGauss α {U | rotField r (w.1 ∘ e) U ∈ B} ≤ ENNReal.ofReal δ) :
    ((π.prod (tileGauss Q)).withDensity (literal_dens r π q D)) {w | w.2 ∘ e ∈ B} ≤
      ENNReal.ofReal (2 * δ) := by
  have hme : Measurable fun x : TileField Q => x ∘ e := (literal_marginal he).measurable
  have hA : MeasurableSet {w : L × TileField Q | w.2 ∘ e ∈ B} :=
    hB.preimage (hme.comp measurable_snd)
  refine literal_base_le hq h0 hΛ hr hZ hA (literal_sm_transfer (δ := δ) hq h0 hΛ h1 hr hδ
    (hA.preimage measurable_swap) ?_).2
  filter_upwards [h] with w hw hw0
  refine le_trans ?_ (hw hw0)
  refine le_trans (le_of_eq ?_) ((literal_marginal he).measure_preimage_le _)
  refine congrArg _ (Set.ext fun y => ?_)
  change (fun i => rotPt (w.1, y) (Real.arccos (Real.exp (-r))) (e i)) ∈ B ↔
    rotField r (w.1 ∘ e) (y ∘ e) ∈ B
  rw [literal_rotField hr]
  rfl

end Witness

/-! ### The core square as sites of the tile -/

section Sites

variable {N r P : ℕ} [NeZero N] [NeZero P]

omit [NeZero N] in
private theorem literal_abs_le (hN : N = 2 * r + 1) (x : ZMod N) : |x.valMinAbs| ≤ r := by
  subst hN
  have h := ZMod.valMinAbs_mem_Ioc x
  simp only [Set.mem_Ioc] at h
  exact abs_le.2 (by omega)

private theorem literal_core_val (hN : N = 2 * r + 1)
    (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1) (z : Site N) :
    ((coreSite P z).1.val : ℤ) = (P / 2 * 1 : ℕ) + (cen z).1 ∧
      ((coreSite P z).2.val : ℤ) = (P / 2 * 1 : ℕ) + (cen z).2 := by
  have h1 := abs_le.1 (literal_abs_le hN z.1)
  have h2 := abs_le.1 (literal_abs_le hN z.2)
  have key : ∀ x : ℤ, -(r : ℤ) ≤ x → x ≤ r →
      ((Fin.ofNat (P * 1) (((P / 2 * 1 : ℕ) : ℤ) + x).toNat).val : ℤ) = (P / 2 * 1 : ℕ) + x := by
    intro x hx hx'
    have e : (Fin.ofNat (P * 1) (((P / 2 * 1 : ℕ) : ℤ) + x).toNat).val =
        (((P / 2 * 1 : ℕ) : ℤ) + x).toNat := Nat.mod_eq_of_lt (by omega)
    rw [e]
    omega
  exact ⟨key _ h1.1 h1.2, key _ h2.1 h2.2⟩

private theorem literal_mem_square (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1)
    (x : Fin (P * 1) × Fin (P * 1)) (m : ℕ) :
    x ∈ tileSquare P 1 m ↔ |(x.1.val : ℤ) - (P / 2 * 1 : ℕ)| ≤ m ∧
      |(x.2.val : ℤ) - (P / 2 * 1 : ℕ)| ≤ m := by
  have h : P / 2 * 1 < P * 1 := by omega
  have e : (tileCtr P 1).1.val = P / 2 * 1 ∧ (tileCtr P 1).2.val = P / 2 * 1 :=
    ⟨Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h⟩
  simp only [tileSquare, Set.mem_ofPred_eq]
  rw [e.1, e.2]

/-- The core square is the set of the sites at distance at most `r` from the centre. -/
private theorem literal_core (hN : N = 2 * r + 1)
    (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1) :
    Function.Injective (coreSite P : Site N → _) ∧
      (∀ z : Site N, coreSite P z ∈ tileSquare P 1 r) ∧ coreSite P (0 : Site N) = tileCtr P 1 := by
  refine ⟨fun z z' h => ?_, fun z => ?_, ?_⟩
  · have h1 := literal_core_val hN hr z
    have h2 := literal_core_val hN hr z'
    rw [h] at h1
    refine Prod.ext (ZMod.injective_valMinAbs ?_) (ZMod.injective_valMinAbs ?_)
    · change (cen z).1 = (cen z').1
      omega
    · change (cen z).2 = (cen z').2
      omega
  · have h1 := literal_core_val hN hr z
    rw [literal_mem_square hr, h1.1, h1.2, add_sub_cancel_left, add_sub_cancel_left]
    exact ⟨(literal_abs_le hN z.1), (literal_abs_le hN z.2)⟩
  · have h1 := literal_core_val hN hr (0 : Site N)
    have h : P / 2 * 1 < P * 1 := by omega
    have e : (tileCtr P 1).1.val = P / 2 * 1 ∧ (tileCtr P 1).2.val = P / 2 * 1 :=
      ⟨Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h⟩
    have e0 : (cen (0 : Site N)).1 = 0 ∧ (cen (0 : Site N)).2 = 0 :=
      ⟨ZMod.valMinAbs_zero _, ZMod.valMinAbs_zero _⟩
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Every site of the core square is the position of a site of the torus of the core. -/
private theorem literal_range (hN : N = 2 * r + 1)
    (hr : r + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + r + 2 ≤ P * 1) :
    Set.range (coreSite P : Site N → _) = tileSquare P 1 r := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 (literal_core hN hr).2.1) fun i hi => ?_
  rw [literal_mem_square hr, abs_le, abs_le] at hi
  subst hN
  have key : ∀ c : ℤ, -(r : ℤ) ≤ c → c ≤ r → ((c : ZMod (2 * r + 1))).valMinAbs = c := by
    intro c h h'
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_⟩
    simp only [Set.mem_Ioc]
    omega
  refine ⟨(((i.1.val : ℤ) - (P / 2 * 1 : ℕ) : ℤ), ((i.2.val : ℤ) - (P / 2 * 1 : ℕ) : ℤ)), ?_⟩
  have h1 := literal_core_val (P := P) rfl hr
    ((((i.1.val : ℤ) - (P / 2 * 1 : ℕ) : ℤ), ((i.2.val : ℤ) - (P / 2 * 1 : ℕ) : ℤ)) :
      Site (2 * r + 1))
  have h2 := key _ hi.1.1 hi.1.2
  have h3 := key _ hi.2.1 hi.2.2
  simp only [cen] at h1
  rw [h2, h3] at h1
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

end Sites

/-! ### The translations of the core sites -/

section Move

variable {J L : Type} [Fintype J] {Q : ℕ} {pos : J → Fin Q × Fin Q} {M : ℝ}

/-- The translation of the field at the sites `pos a` by `√M k_a`, for the shifts `k_a` of `H`. -/
def literal_move (M : ℝ) (pos : J → Fin Q × Fin Q) (k : J → ℝ) (w : L × TileField Q) :
    TileField Q := w.2 + ∑ a, Pi.single (pos a) (Real.sqrt M * k a)

private theorem literal_move_at (hpos : Function.Injective pos) (k : J → ℝ) (w : L × TileField Q)
    (a : J) : literal_move M pos k w (pos a) = w.2 (pos a) + Real.sqrt M * k a := by
  classical
  rw [literal_move, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single a]
  · simp
  · exact fun b _ hb => Pi.single_eq_of_ne (hpos.ne hb.symm) _
  · simp

private theorem literal_move_off (k : J → ℝ) (w : L × TileField Q) {i : Fin Q × Fin Q}
    (hi : i ∉ Set.range pos) : literal_move M pos k w i = w.2 i := by
  rw [literal_move, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero, add_zero]
  exact fun a _ => Pi.single_eq_of_ne (fun e => hi ⟨a, e.symm⟩) _

private theorem literal_move_eq (hpos : Function.Injective pos) (k : J → ℝ)
    (w : L × TileField Q) (i : Fin Q × Fin Q) [DecidablePred fun a => pos a = i] :
    literal_move M pos k w i = w.2 i + Real.sqrt M * ∑ a, if pos a = i then k a else 0 := by
  by_cases hi : i ∈ Set.range pos
  · obtain ⟨a, rfl⟩ := hi
    rw [literal_move_at hpos, Finset.sum_eq_single a]
    · rw [ite_eq_left rfl]
    · exact fun b _ hb => ite_eq_right fun h => hb (hpos h)
    · exact fun h => absurd (Finset.mem_univ a) h
  · rw [literal_move_off _ _ hi, Finset.sum_eq_zero, mul_zero, add_zero]
    exact fun a _ => ite_eq_right fun h => hi ⟨a, h⟩

open Classical in
/-- The shift of `H` at each core site: the pin with uniform variable `k.1 a`, and the central shift
`k.2` at the site `o`, which has a pin too. -/
def literal_shift (amp : ℝ) (o : J) (k : (J → ℝ) × ℝ) : J → ℝ := fun a =>
  amp * k.1 a + if a = o then k.2 else 0

/-- The central shift after the pins. -/
private theorem literal_move_shift (hpos : Function.Injective pos) (amp : ℝ) (o : J)
    (k : (J → ℝ) × ℝ) (w : L × TileField Q) :
    literal_move M pos (literal_shift amp o k) w =
      literal_move M pos (fun a => amp * k.1 a) w + Pi.single (pos o) (Real.sqrt M * k.2) := by
  funext i
  rw [Pi.add_apply]
  by_cases hi : i ∈ Set.range pos
  · obtain ⟨a, rfl⟩ := hi
    rw [literal_move_at hpos, literal_move_at hpos, literal_shift]
    by_cases ha : a = o
    · subst ha
      rw [ite_eq_left rfl, Pi.single_eq_same]
      ring
    · rw [ite_eq_right ha, Pi.single_eq_of_ne (hpos.ne ha)]
      ring
  · rw [literal_move_off _ _ hi, literal_move_off _ _ hi,
      Pi.single_eq_of_ne fun e => hi ⟨o, e.symm⟩, add_zero]

omit [Fintype J] in
private theorem literal_shift_le {amp R : ℝ} (ha : 0 ≤ amp) (hR : 0 ≤ R) (o : J)
    {k : (J → ℝ) × ℝ} (h1 : ∀ j, |k.1 j| ≤ 1) (h2 : |k.2| ≤ R) (a : J) :
    |literal_shift amp o k a| ≤ amp + R := by
  classical
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha (h1 a)
  · split_ifs
    · exact h2
    · rw [abs_zero]; exact hR

omit [Fintype J] in
private theorem literal_shift_meas (amp : ℝ) (o : J) :
    Measurable (literal_shift (J := J) amp o) := by
  classical
  refine measurable_pi_iff.2 fun a => ?_
  have h1 : Measurable fun k : (J → ℝ) × ℝ => amp * k.1 a :=
    Measurable.const_mul (f := fun k : (J → ℝ) × ℝ => k.1 a)
      ((measurable_pi_apply a).comp measurable_fst) amp
  refine h1.add ?_
  split_ifs
  · exact measurable_snd
  · exact measurable_const

variable [MeasurableSpace L]

private theorem literal_move_meas :
    Measurable fun w : (J → ℝ) × (L × TileField Q) => literal_move M pos w.1 w.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [literal_move, Pi.add_apply, Finset.sum_apply]
  refine Measurable.add ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    (Finset.measurable_sum _ fun a _ => ?_)
  by_cases hi : i = pos a
  · subst hi
    simp only [Pi.single_eq_same]
    exact ((measurable_pi_apply a).comp measurable_fst).const_mul _
  · simp only [Pi.single_eq_of_ne hi]
    exact measurable_const

/-- The fields below the bound `t` at the sites `pos a`. -/
def literal_dom (L : Type) (pos : J → Fin Q × Fin Q) (t : ℝ) : Set (L × TileField Q) :=
  {w | ∀ a, |w.2 (pos a)| < t}

/-- The fields with `|x| ≤ t` at the sites `pos a`. -/
def literal_ret (L : Type) (pos : J → Fin Q × Fin Q) (t : ℝ) : Set (L × TileField Q) :=
  {w | ∀ a, |w.2 (pos a)| ≤ t}

private theorem literal_dom_meas (t : ℝ) :
    MeasurableSet (literal_dom L pos t) ∧ MeasurableSet (literal_ret L pos t) := by
  have hm : ∀ a, Measurable fun w : L × TileField Q => |w.2 (pos a)| := fun a =>
    ((measurable_pi_apply (pos a)).comp measurable_snd).norm
  constructor
  · rw [literal_dom, Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => measurableSet_lt (hm a) measurable_const
  · rw [literal_ret, Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => measurableSet_le (hm a) measurable_const

/-- The log Jacobian of the translation, in terms of the field before it. -/
def literal_jac (M : ℝ) (pos : J → Fin Q × Fin Q) (k : J → ℝ) (w : L × TileField Q) : ℝ :=
  ∑ a, (-(Real.sqrt M * k a * w.2 (pos a)) - (Real.sqrt M * k a) ^ 2 / 2)

private theorem literal_small_mono {Q : ℕ} {A L : Type*} [MeasurableSpace A] [MeasurableSpace L]
    {κ κ' : ℝ} {C C' : Set (Fin Q × Fin Q)} {adm : Set A} {D : Set (L × TileField Q)}
    {F : A → L × TileField Q → TileField Q} {i : A → L × TileField Q → ℝ}
    (h : SmallMaps κ C adm D F i) (hκ : κ ≤ κ') (hC : C ⊆ C') : SmallMaps κ' C' adm D F i := by
  refine { h with
    small := fun k hk w hw => (h.small k hk w hw).trans hκ
    fixed := fun k w i hi => h.fixed k w i fun hc => hi (hC hc)
    core := fun ℓ x x' hx => ?_ }
  obtain ⟨h1, h2⟩ := h.core ℓ x x' fun i hi => hx i (hC hi)
  refine ⟨h1, fun k => ⟨(h2 k).1, fun i hi => ?_⟩⟩
  by_cases hi' : i ∈ C
  · exact (h2 k).2 i hi'
  · rw [h.fixed k _ i hi', h.fixed k _ i hi']
    exact hx i hi

/-- The translations by at most `w` at every site are small maps. -/
private theorem literal_small [StandardBorelSpace L] (hpos : Function.Injective pos) (hM : 0 ≤ M)
    {w u κ : ℝ} (hw : 0 ≤ w) (hu : 1 ≤ u) (hc : Real.sqrt M * w ≤ 1)
    (hκ : Fintype.card J * (Real.sqrt M * w * (4 * u ^ 2)) ≤ κ) :
    SmallMaps (L := L) κ (Set.range pos) {k : J → ℝ | ∀ a, |k a| ≤ w}
      (literal_dom L pos (2 * u ^ 2)) (literal_move M pos) (literal_jac M pos) := by
  refine literal_small_mono (smallMaps_translation pos hpos hM hw (by linarith : 0 ≤ u))
    (le_trans ?_ hκ) subset_rfl
  have h0 : 0 ≤ Real.sqrt M * w := mul_nonneg (Real.sqrt_nonneg _) hw
  have h1 : (Real.sqrt M * w) ^ 2 ≤ Real.sqrt M * w := by nlinarith
  have h2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
  have h3 : Real.sqrt M * w ≤ Real.sqrt M * w * u ^ 2 := le_mul_of_one_le_right h0 h2
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith

end Move

/-! ### The system of the translations -/

section System

open Exposure

attribute [local instance] literal_std literal_tileGauss_prob

variable {J L : Type} [Fintype J] [MeasurableSpace L] {Q : ℕ} {pos : J → Fin Q × Fin Q}
  {M u C₁ : ℝ}

/-- The field at the sites `pos a`, zero at the other sites. -/
private theorem literal_cut (pos : J → Fin Q × Fin Q) {t : ℝ} (ht : 0 ≤ t) {x : TileField Q}
    (hx : ∀ a, |x (pos a)| ≤ t) :
    ∃ x' : TileField Q, (∀ i, |x' i| ≤ t) ∧ ∀ a, x' (pos a) = x (pos a) := by
  classical
  refine ⟨fun i => if i ∈ Set.range pos then x i else 0, fun i => ?_, fun a =>
    ite_eq_left ⟨a, rfl⟩⟩
  dsimp only
  split_ifs with hi
  · obtain ⟨a, rfl⟩ := hi
    exact hx a
  · rw [abs_zero]; exact ht

/-- The conclusion of `literal_orbit` on the sites of a tile. -/
def literal_Orbit (Q : ℕ) (u C₁ : ℝ) : Prop := ∀ x : Fin Q × Fin Q → ℝ, (∀ i, |x i| ≤ u ^ 2) →
  ((stdGauss (Fin Q × Fin Q)).prod (stdGauss (Fin Q × Fin Q)))
    {p | ∃ (α : ℝ) (z : ℂ) (v' : Fin Q × Fin Q → ℂ), |α| ≤ (u ^ (-C₁)) ^ 2 ∧
      ‖z‖ ≤ u ^ (-C₁) ∧ vlen v' ≤ 9 * u ^ (-C₁) ∧
        ∃ i, 3 / 2 * u ^ 2 ≤ ‖orbitPt x p.1 p.2 α z v' i‖} ≤
    ENNReal.ofReal (Real.exp (-(2 * u ^ 2)))

/-- The orbits of a field that is bounded at the sites `pos a` only. -/
private theorem literal_orbit_pos (h : literal_Orbit Q u C₁) (pos : J → Fin Q × Fin Q)
    {x : TileField Q} (hx : ∀ a, |x (pos a)| ≤ u ^ 2) :
    ((stdGauss (Fin Q × Fin Q)).prod (stdGauss (Fin Q × Fin Q)))
      {p | ∃ (α : ℝ) (z : ℂ) (v' : Fin Q × Fin Q → ℂ), |α| ≤ (u ^ (-C₁)) ^ 2 ∧
        ‖z‖ ≤ u ^ (-C₁) ∧ vlen v' ≤ 9 * u ^ (-C₁) ∧
          ∃ a, 3 / 2 * u ^ 2 ≤ ‖orbitPt x p.1 p.2 α z v' (pos a)‖} ≤
      ENNReal.ofReal (Real.exp (-(2 * u ^ 2))) := by
  obtain ⟨x', h1, h2⟩ := literal_cut pos (sq_nonneg u) hx
  refine (measure_mono ?_).trans (h x' h1)
  rintro p ⟨α, z, v', hα, hz, hv, a, ha⟩
  refine ⟨α, z, v', hα, hz, hv, pos a, ?_⟩
  have e : orbitPt x' p.1 p.2 α z v' (pos a) = orbitPt x p.1 p.2 α z v' (pos a) := by
    simp only [orbitPt, h2 a]
  rw [e]
  exact ha

private theorem literal_vlen_cvec {ι : Type*} [Fintype ι] (v : ι → ℝ) : vlen (cvec v) = vlen v := by
  unfold vlen cvec
  simp only [Complex.norm_real]

/-- The Euclidean norm is at most the sum of the coordinates. -/
private theorem literal_vlen_le {ι : Type*} [Fintype ι] (v : ι → ℝ) : vlen v ≤ ∑ i, |v i| := by
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _

/-- The complex inverse of the translation by `√M k`. -/
def literal_inv (M : ℝ) (pos : J → Fin Q × Fin Q) (k : J → ℝ) (Z : Fin Q × Fin Q → ℂ) :
    Fin Q × Fin Q → ℂ :=
  Z - cvec (∑ a, Pi.single (pos a) (Real.sqrt M * k a) : TileField Q)

/-- The log Jacobian of the inverse, in terms of the translated field: a linear form plus a constant
(§46.2). -/
def literal_log (M : ℝ) (pos : J → Fin Q × Fin Q) (k : J → ℝ) (Z : Fin Q × Fin Q → ℂ) : ℂ :=
  ∑ a, (((Real.sqrt M * k a : ℝ) : ℂ) * Z (pos a) - (((Real.sqrt M * k a) ^ 2 / 2 : ℝ) : ℂ))

omit [MeasurableSpace L] in
private theorem literal_log_move (hpos : Function.Injective pos) (k : J → ℝ)
    (w : L × TileField Q) : literal_log M pos k (cvec (literal_move M pos k w)) =
      ((-literal_jac M pos k w : ℝ) : ℂ) := by
  rw [literal_log, literal_jac, ← Finset.sum_neg_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cvec, literal_move_at hpos, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  congr 1
  ring

omit [MeasurableSpace L] in
private theorem literal_inv_move (k : J → ℝ) (w : L × TileField Q) :
    literal_inv M pos k (cvec (literal_move M pos k w)) = cvec w.2 := by
  funext i
  rw [literal_inv, Pi.sub_apply, cvec, cvec, cvec, literal_move, Pi.add_apply, Complex.ofReal_add,
    add_sub_cancel_right]

/-- The total translation at all sites. -/
private theorem literal_sum_le (hpos : Function.Injective pos) (k : J → ℝ) :
    vlen (∑ a, Pi.single (pos a) (Real.sqrt M * k a) : TileField Q) ≤
      ∑ a, |Real.sqrt M * k a| := by
  classical
  refine (literal_vlen_le _).trans (le_of_eq ?_)
  have h : ∀ i, (∑ a, Pi.single (pos a) (Real.sqrt M * k a) : TileField Q) i =
      literal_move M pos k ((0 : ℕ), (0 : TileField Q)) i := fun i => by
    simp [literal_move]
  refine (Fintype.sum_of_injective pos hpos _ _ (fun i hi => ?_) fun a => ?_).symm
  · rw [h, literal_move_off _ _ hi]
    simp
  · rw [h, literal_move_at hpos]
    simp

private theorem literal_inv_small (hpos : Function.Injective pos) {w κ : ℝ} (hu : 1 ≤ u)
    (hw : 0 ≤ w) (hc : Real.sqrt M * w ≤ 1)
    (hκ : Fintype.card J * (Real.sqrt M * w * (4 * u ^ 2)) ≤ κ) {k : J → ℝ}
    (hk : ∀ a, |k a| ≤ w) {Z : Fin Q × Fin Q → ℂ} (hZ : ∀ a, ‖Z (pos a)‖ < 2 * u ^ 2 + 1) :
    vlen (literal_inv M pos k Z - Z) ≤ κ ∧ ‖literal_log M pos k Z‖ ≤ κ := by
  have h0 : 0 ≤ Real.sqrt M * w := mul_nonneg (Real.sqrt_nonneg _) hw
  have h1 : (Real.sqrt M * w) ^ 2 ≤ Real.sqrt M * w := by nlinarith
  have h2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
  have h3 : Real.sqrt M * w ≤ Real.sqrt M * w * u ^ 2 := le_mul_of_one_le_right h0 h2
  have hb : ∀ a, |Real.sqrt M * k a| ≤ Real.sqrt M * w := fun a => by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg M)]
    exact mul_le_mul_of_nonneg_left (hk a) (Real.sqrt_nonneg M)
  have hsum : ∀ f : J → ℝ, (∀ a, f a ≤ Real.sqrt M * w * (4 * u ^ 2)) → ∑ a, f a ≤ κ := by
    intro f hf
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => hf a).trans (le_trans (le_of_eq ?_) hκ)
    rw [Finset.card_univ, nsmul_eq_mul]
  constructor
  · have e : literal_inv M pos k Z - Z =
        cvec (-(∑ a, Pi.single (pos a) (Real.sqrt M * k a) : TileField Q)) := by
      funext i
      rw [Pi.sub_apply, literal_inv, Pi.sub_apply, cvec, cvec, Pi.neg_apply, Complex.ofReal_neg]
      ring
    have e' : vlen (-(∑ a, Pi.single (pos a) (Real.sqrt M * k a) : TileField Q)) =
        vlen (∑ a, Pi.single (pos a) (Real.sqrt M * k a) : TileField Q) := by
      unfold vlen
      simp only [Pi.neg_apply, norm_neg]
    rw [e, literal_vlen_cvec, e']
    exact (literal_sum_le hpos k).trans (hsum _ fun a => (hb a).trans (by linarith))
  · refine (norm_sum_le _ _).trans (hsum _ fun a => ?_)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt M * k a) ^ 2 / 2)]
    have k1 := mul_le_mul (hb a) (hZ a).le (norm_nonneg _) h0
    have k2 : (Real.sqrt M * k a) ^ 2 ≤ (Real.sqrt M * w) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb a) 2
    linarith

variable {q : TileField Q × L → ℝ} {π : Measure L} [IsProbabilityMeasure π] {Λq r : ℝ}

/-- The mass of the inner domain after the smoothing. -/
private theorem literal_norm (h : literal_Orbit Q u C₁) (hu : 1 ≤ u)
    (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λq)
    (h1 : ∫ w, q w ∂(tileGauss Q).prod π = 1)
    (hret : ∀ w, w.swap ∉ literal_ret L pos (u ^ 2) → q w = 0) (hr : 0 ≤ r)
    (hang : Real.arccos (Real.exp (-r)) ≤ (u ^ (-C₁)) ^ 2) :
    1 / 2 ≤ circle_norm r π q (Prod.swap ⁻¹' literal_dom L pos (2 * u ^ 2)) := by
  have hu0 : 0 < u := by linarith
  have hD : MeasurableSet (Prod.swap ⁻¹' literal_dom L pos (2 * u ^ 2) : Set (TileField Q × L)) :=
    (literal_dom_meas _).1.preimage measurable_swap
  have hδ : Real.exp (-(2 * u ^ 2)) ≤ 1 / 2 := by
    have h2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
    refine (Real.exp_le_exp.2 (by linarith : -(2 * u ^ 2) ≤ -1)).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  refine le_trans ?_ (literal_norm_bd (δ := Real.exp (-(2 * u ^ 2))) hq h0 hΛ h1 hr
    (Real.exp_nonneg _) hD fun w hw => ?_).1
  · linarith
  · have hwr : w.swap ∈ literal_ret L pos (u ^ 2) := by
      by_contra hc
      exact hw (hret w hc)
    have h2 := literal_orbit_pos h pos (x := w.1) hwr
    set B : Set (TileField Q) := {y | (rotPt (w.1, y) (Real.arccos (Real.exp (-r))), w.2) ∉
      (Prod.swap ⁻¹' literal_dom L pos (2 * u ^ 2) : Set (TileField Q × L))} with hB
    have e : stdGauss (Fin Q × Fin Q) B =
        ((stdGauss (Fin Q × Fin Q)).prod (stdGauss (Fin Q × Fin Q))) (B ×ˢ Set.univ) := by
      rw [Measure.prod_prod, measure_univ, mul_one]
    rw [e]
    refine (measure_mono ?_).trans h2
    rintro p ⟨hp, -⟩
    obtain ⟨a, ha⟩ := not_forall.1 hp
    have hR0 : 0 ≤ u ^ (-C₁) := Real.rpow_nonneg hu0.le _
    refine ⟨Real.arccos (Real.exp (-r)), 0, 0, ?_, by rwa [norm_zero], ?_, a, ?_⟩
    · rwa [abs_of_nonneg (Real.arccos_nonneg _)]
    · have : vlen (0 : Fin Q × Fin Q → ℂ) = 0 := by simp [vlen]
      rw [this]
      linarith
    · have e2 : orbitPt w.1 p.1 p.2 (Real.arccos (Real.exp (-r))) 0 0 (pos a) =
          ((rotPt (w.1, p.1) (Real.arccos (Real.exp (-r))) (pos a) : ℝ) : ℂ) := by
        simp [orbitPt, rotPt]
      rw [e2, Complex.norm_real, Real.norm_eq_abs]
      have ha' : 2 * u ^ 2 ≤ |rotPt (w.1, p.1) (Real.arccos (Real.exp (-r))) (pos a)| :=
        not_lt.1 ha
      linarith [sq_nonneg u]

variable {K : Type} [MeasurableSpace K] {adm : Set K} {sh : K → J → ℝ} {κ w₀ : ℝ}
  {out : K → L → TileField Q → ℝ}

/-- The system of §46.2 [sub:exposure-2] of the translations. -/
private theorem literal_system [StandardBorelSpace L] (h : literal_Orbit Q u C₁) (hu : 2 ≤ u)
    (hpos : Function.Injective pos) (hM : 0 ≤ M) (hw : 0 ≤ w₀) (hc : Real.sqrt M * w₀ ≤ 1)
    (hκ : Fintype.card J * (Real.sqrt M * w₀ * (4 * u ^ 2)) ≤ κ)
    (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λq)
    (h1 : ∫ w, q w ∂(tileGauss Q).prod π = 1)
    (hret : ∀ w, w.swap ∉ literal_ret L pos (u ^ 2) → q w = 0)
    (hsh : ∀ k ∈ adm, ∀ a, |sh k a| ≤ w₀) (hr : 0 ≤ r)
    (hout : Measurable fun w : K × (L × TileField Q) => out w.1 w.2.1 w.2.2)
    (ho1 : ∀ k ∈ adm, ∀ w ∈ literal_dom L pos (2 * u ^ 2),
      out k w.1 (literal_move M pos (sh k) w) =
        (literal_dens r π q (literal_dom L pos (2 * u ^ 2)) w).toReal *
          Real.exp (-literal_jac M pos (sh k) w))
    (ho2 : ∀ k ℓ z, (k ∈ adm → ∀ x, (ℓ, x) ∈ literal_dom L pos (2 * u ^ 2) →
      literal_move M pos (sh k) (ℓ, x) ≠ z) → out k ℓ z = 0) :
    RotSystem u C₁ r Λq κ π adm q (Prod.swap ⁻¹' literal_dom L pos (2 * u ^ 2))
      (Prod.swap ⁻¹' literal_ret L pos (u ^ 2))
      (fun k w => literal_move M pos (sh k) w.swap) out
      (fun _ => {Z | ∀ a, ‖Z (pos a)‖ < 2 * u ^ 2 + 1})
      (fun k _ => literal_inv M pos (sh k)) (fun k _ => literal_log M pos (sh k)) := by
  have hu1 : 1 ≤ u := by linarith
  have hu2 : 4 ≤ u ^ 2 := by nlinarith
  have hSM := literal_small (L := L) hpos hM hw hu1 hc hκ
  have hb : ∀ k ∈ adm, ∀ a, |Real.sqrt M * sh k a| ≤ 1 := fun k hk a => by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg M)]
    exact (mul_le_mul_of_nonneg_left (hsh k hk a) (Real.sqrt_nonneg M)).trans hc
  refine
    { prior := inferInstance
      meas_dens := hq
      dens_le := fun w => ⟨h0 w, hΛ w⟩
      mass := h1
      dens_ret := hret
      meas_dom := (literal_dom_meas _).1.preimage measurable_swap
      meas_ret := (literal_dom_meas _).2.preimage measurable_swap
      ret_sub := fun w hw a => (hw a).trans_lt (by linarith)
      meas_map := fun k => hSM.meas_map.comp (measurable_const.prodMk measurable_swap)
      isOpen := fun _ => ?_
      hol := fun k _ _ => ⟨?_, ?_⟩
      small := fun k hk _ Z hZ => literal_inv_small hpos hu1 hw hc hκ (hsh k hk) hZ
      inv := fun k hk w hw => ⟨literal_inv_move (sh k) w.swap, ?_, fun a => ?_⟩
      density := fun k hk ℓ A hA hAm => ?_
      orbit := fun w hw => ?_
      orbit_real := fun w hw => ?_
      meas_out := hout
      out := fun k hk w hw => ?_
      out_off := fun k ℓ z hz => ho2 k ℓ z hz }
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a =>
      isOpen_lt (continuous_apply (pos a)).norm continuous_const
  · exact (differentiable_id.sub_const _).differentiableOn
  · unfold literal_log
    fun_prop
  · rw [literal_log_move hpos, Complex.ofReal_im]
  · rw [cvec, literal_move_at hpos, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (hw a) (hb k hk a))
  · refine (hSM.density (sh k) (hsh k hk) ℓ A hA hAm).trans ?_
    refine setLIntegral_congr_fun hAm fun x hx => ?_
    rw [Prod.swap_prod_mk, literal_log_move hpos, Complex.ofReal_re, neg_neg]
  · refine (measure_mono ?_).trans (literal_orbit_pos h pos (x := w.1) hw)
    rintro p ⟨α, z, v', hα, hz, hv, hp⟩
    obtain ⟨a, ha⟩ := not_forall.1 hp
    exact ⟨α, z, v', hα, hz, hv, a, le_trans (by linarith) (not_lt.1 ha)⟩
  · refine (measure_mono ?_).trans (literal_orbit_pos h pos (x := w.1) hw)
    rintro p ⟨α, θ, v', hα, hθ, hv, hp⟩
    refine ⟨α, θ, cvec v', hα, by rwa [Complex.norm_real], by rwa [literal_vlen_cvec], ?_⟩
    by_contra hno
    refine hp ?_
    set X : TileField Q := fun x =>
      (w.1 x * Real.cos α + p.1 x * Real.sin α) * Real.cos θ + p.2 x * Real.sin θ + v' x with hX
    have key : ∀ a, |X (pos a)| < 3 / 2 * u ^ 2 := by
      intro a
      have h2 := not_le.1 (not_exists.1 hno a)
      have e : orbitPt w.1 p.1 p.2 α θ (cvec v') (pos a) = ((X (pos a) : ℝ) : ℂ) := by
        simp only [orbitPt, cvec, hX]
        push_cast
        ring
      rwa [e, Complex.norm_real, Real.norm_eq_abs] at h2
    refine ⟨fun a => (key a).trans (by linarith), fun k hk => ?_⟩
    refine ⟨X - ∑ a, Pi.single (pos a) (Real.sqrt M * sh k a), fun a => ?_, ?_⟩
    · have e : (∑ a, Pi.single (pos a) (Real.sqrt M * sh k a) : TileField Q) (pos a) =
          Real.sqrt M * sh k a := by
        have := literal_move_at (M := M) hpos (sh k) ((0 : ℕ), (0 : TileField Q)) a
        simpa [literal_move] using this
      change |X (pos a) - (∑ a, Pi.single (pos a) (Real.sqrt M * sh k a) : TileField Q) (pos a)| < _
      rw [e]
      refine (abs_sub _ _).trans_lt ?_
      linarith [key a, hb k hk a]
    · exact sub_add_cancel X _
  · refine (ho1 k hk w.swap hw).trans ?_
    have hB : ∀ w, |q w| ≤ Λq := fun w => by rw [abs_of_nonneg (h0 w)]; exact hΛ w
    rw [literal_log_move hpos, Complex.ofReal_re, literal_dens, Prod.swap_swap,
      Set.indicator_of_mem (show w ∈ Prod.swap ⁻¹' literal_dom L pos (2 * u ^ 2) from hw),
      ENNReal.toReal_ofReal]
    · rfl
    · refine mul_nonneg (inv_nonneg.2 (integral_nonneg fun w' => ?_)) ?_
      · exact Set.indicator_nonneg (fun w' _ => literal_sm_nonneg hq hB h0 hr w') w'
      · exact literal_sm_nonneg hq hB h0 hr w

end System

/-! ### The tile with pins -/

section Pin

open Exposure

attribute [local instance] literal_std literal_tileGauss_prob

variable {J : Type} [Fintype J] {P : ℕ} [NeZero P]

/-- The tile with a pin at every site `pos a`, one label and no charts. -/
def literal_pin (M amp : ℝ) (pos : J → Fin (P * 1) × Fin (P * 1))
    (g : Unit × TileField (P * 1) → ENNReal)
    (out : (J → ℝ) × ℝ → Unit → TileField (P * 1) → ℝ) : PinTile P 1 where
  Sk := Unit
  skLaw := Measure.dirac ()
  J := J
  pos := pos
  amp := amp
  baseDens := g
  region := ∅
  pinMap t := literal_move M pos t
  cenMap y w := w.2 + Pi.single (tileCtr P 1) (Real.sqrt M * y)
  out := out

variable {M amp R : ℝ} {pos : J → Fin (P * 1) × Fin (P * 1)} {o : J}
  {g : Unit × TileField (P * 1) → ENNReal}
  {out : (J → ℝ) × ℝ → Unit → TileField (P * 1) → ℝ}

/-- The output laws at fixed uniform variables and central shift. -/
def literal_IsOut (M amp R : ℝ) (pos : J → Fin (P * 1) × Fin (P * 1)) (o : J)
    (g : Unit × TileField (P * 1) → ENNReal)
    (out : (J → ℝ) × ℝ → Unit → TileField (P * 1) → ℝ) : Prop :=
  ∀ θ : J → ℝ, (∀ j, |θ j| ≤ 1) → ∀ y : ℝ, |y| ≤ R →
    (((Measure.dirac ()).prod (tileGauss (P * 1))).withDensity g).map
      (fun w => (w.1, literal_move M pos (literal_shift amp o (θ, y)) w)) =
    ((Measure.dirac ()).prod (tileGauss (P * 1))).withDensity
      fun w => ENNReal.ofReal (out (θ, y) w.1 w.2)

omit [NeZero P] in
private theorem literal_joint
    (hgm : ((Measure.dirac ()).prod (tileGauss (P * 1))).withDensity g Set.univ = 1)
    (hout : Measurable fun w : ((J → ℝ) × ℝ) × (Unit × TileField (P * 1)) => out w.1 w.2.1 w.2.2)
    (hO : literal_IsOut M amp R pos o g out) {y : ℝ} (hy : |y| ≤ R) :
    (((Measure.dirac ()).prod (cubeLaw J)).prod (tileGauss (P * 1))).withDensity
        (fun w => ENNReal.ofReal (out (w.1.2, y) w.1.1 w.2)) =
      ((((Measure.dirac ()).prod (tileGauss (P * 1))).withDensity g).prod (cubeLaw J)).map fun w =>
          ((w.1.1, w.2), literal_move M pos (literal_shift amp o (w.2, y)) w.1) := by
  have : IsProbabilityMeasure (((Measure.dirac ()).prod (tileGauss (P * 1))).withDensity g) := ⟨hgm⟩
  refine literal_fiber (g := fun θ w => ENNReal.ofReal (out (θ, y) w.1 w.2))
    (F := fun θ w => literal_move M pos (literal_shift amp o (θ, y)) w) ?_ ?_ ?_
  · exact (hout.comp ((measurable_fst.prodMk measurable_const).prodMk
      measurable_snd)).ennreal_ofReal
  · exact literal_move_meas.comp (((literal_shift_meas amp o).comp
      (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)
  · filter_upwards [literal_cube J] with θ hθ
    exact hO θ hθ y hy

omit [Fintype J] [NeZero P] in
private theorem literal_shift_zero (θ : J → ℝ) :
    literal_shift amp o (θ, 0) = fun a => amp * θ a := by
  funext a
  simp [literal_shift]

/-- The law on presence is the image of the base law and of the cube. -/
private theorem literal_present
    (hgm : ((Measure.dirac ()).prod (tileGauss (P * 1))).withDensity g Set.univ = 1)
    (hout : Measurable fun w : ((J → ℝ) × ℝ) × (Unit × TileField (P * 1)) => out w.1 w.2.1 w.2.2)
    (hR : 0 ≤ R) (hO : literal_IsOut M amp R pos o g out) :
    (literal_pin M amp pos g out).toTile.present =
      ((literal_pin M amp pos g out).base.prod (cubeLaw J)).map fun w =>
        ((w.1.1, w.2), (literal_pin M amp pos g out).pinMap (fun j => amp * w.2 j) w.1) := by
  have h := literal_joint hgm hout hO (y := 0) (abs_zero.trans_le hR)
  simp only [literal_shift_zero] at h
  exact h

variable {s : TileScale}

/-- The properties of a tile law for the tile with translations. -/
private theorem literal_tileLaw (hpos : Function.Injective pos) (ho : pos o = tileCtr P 1)
    (hr : s.rc + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + s.rc + 2 ≤ P * 1) (hc : 16 * s.chartN ≤ s.rc)
    (hM : 0 < s.M) (hp : 0 < s.p) (hp' : s.p' = 0) (hσ' : s.σ' = 0) (hΛ' : s.Λ' = 1)
    (hΛ : 0 ≤ s.Λ) (hsm : s.p * s.Λ ≤ 1 / 2) (hf : ¬ s.IsFine) (hR0 : 0 ≤ s.R)
    (hgm : ((Measure.dirac ()).prod (tileGauss (P * 1))).withDensity g Set.univ = 1)
    (hout : Measurable fun w : ((J → ℝ) × ℝ) × (Unit × TileField (P * 1)) => out w.1 w.2.1 w.2.2)
    (hob : ∀ k ℓ x, 0 ≤ out k ℓ x ∧ out k ℓ x ≤ s.Λ)
    (hoc : ∀ k ℓ x x', (∀ i ∈ tileSquare P 1 s.rc, x i = x' i) → out k ℓ x = out k ℓ x')
    (hO : literal_IsOut s.M amp s.R pos o g out) :
    (literal_pin s.M amp pos g out).toTile.IsTileLaw s := by
  have hβ : IsProbabilityMeasure
      (((Measure.dirac ()).prod (tileGauss (P * 1))).withDensity g) := ⟨hgm⟩
  set t := (literal_pin s.M amp pos g out).toTile with ht
  set π : Measure (Unit × (J → ℝ)) := (Measure.dirac ()).prod (cubeLaw J) with hπ
  have hpr : t.present = ((((Measure.dirac ()).prod (tileGauss (P * 1))).withDensity g).prod
      (cubeLaw J)).map fun w =>
        ((w.1.1, w.2), literal_move s.M pos (fun j => amp * w.2 j) w.1) :=
    literal_present hgm hout hR0 hO
  have hswap : ∀ y : ℝ, Measurable fun w : (Unit × (J → ℝ)) × TileField (P * 1) =>
      (((w.1.2, y) : (J → ℝ) × ℝ), ((w.1.1, w.2) : Unit × TileField (P * 1))) :=
    fun y => ((measurable_snd.comp measurable_fst).prodMk measurable_const).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hpinM : Measurable fun w : (Unit × TileField (P * 1)) × (J → ℝ) =>
      ((w.1.1, w.2), literal_move s.M pos (fun j => amp * w.2 j) w.1) := by
    refine ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (literal_move_meas.comp (Measurable.prodMk ?_ measurable_fst))
    refine measurable_pi_iff.2 fun j => Measurable.const_mul ?_ amp
    exact (measurable_pi_apply j).comp measurable_snd
  have hsingle : Measurable fun y : ℝ =>
      (Pi.single (tileCtr P 1) (Real.sqrt s.M * y) : TileField (P * 1)) :=
    (measurable_pi_iff.2 fun i => by
      by_cases hi : i = tileCtr P 1
      · subst hi
        simp only [Pi.single_eq_same]
        exact measurable_id.const_mul _
      · simp only [Pi.single_eq_of_ne hi]
        exact measurable_const)
  have hcen : Measurable fun w : ((Unit × (J → ℝ)) × TileField (P * 1)) × ℝ =>
      w.1.2 + (Pi.single (tileCtr P 1) (Real.sqrt s.M * w.2) : TileField (P * 1)) :=
    (measurable_snd.comp measurable_fst).add (hsingle.comp measurable_snd)
  have hint : ∀ (y : ℝ) (x : TileField (P * 1)),
      Integrable (fun ℓ : Unit × (J → ℝ) => out (ℓ.2, y) ℓ.1 x) π := fun y x =>
    Integrable.of_bound ((hout.comp (hswap y)).comp measurable_prodMk_right).aestronglyMeasurable
      s.Λ (Filter.Eventually.of_forall fun ℓ => by
        rw [Real.norm_of_nonneg (hob _ _ _).1]; exact (hob _ _ _).2)
  refine
    { M_pos := hM
      p_pos := hp
      late_nonneg := ⟨hp'.ge, hσ'.ge⟩
      dens_nonneg := ⟨hΛ, by rw [hΛ']; exact zero_le_one⟩
      small := by rw [hp', zero_mul, add_zero]; exact hsm
      room := hr
      chart_core := hc
      prior := inferInstanceAs (IsProbabilityMeasure π)
      meas_dens := (hout.comp (hswap 0)).ennreal_ofReal
      sup_dens := fun w => ENNReal.ofReal_le_ofReal (hob _ _ _).2
      mass := ?_
      core_dens := fun ℓ x x' hx => congrArg ENNReal.ofReal (hoc _ _ x x' hx)
      meas_chg := hcen
      meas_shift := ?_
      sup_shift := fun y _ x => ENNReal.ofReal_le_ofReal ?_
      core_shift := fun y _ x x' hx => ?_
      shift_law := fun y hy => ?_
      literal := fun _ _ _ _ => rfl
      moves := fun h => absurd h hf
      exterior := fun h => absurd h hf
      meas_late := ⟨measurable_const, measurable_const⟩
      sup_late := fun x => ?_
      mass_late := ?_
      core_late := fun x x' _ => ⟨rfl, rfl⟩ }
  · refine (congrArg (fun ν : Measure ((Unit × (J → ℝ)) × TileField (P * 1)) => ν Set.univ)
      hpr).trans ((Measure.map_apply hpinM MeasurableSet.univ).trans ?_)
    rw [Set.preimage_univ]
    exact measure_univ
  · have hsw : Measurable fun p : (ℝ × TileField (P * 1)) × (Unit × (J → ℝ)) =>
        (((p.2.2, p.1.1) : (J → ℝ) × ℝ), ((p.2.1, p.1.2) : Unit × TileField (P * 1))) :=
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))
    have h2 : StronglyMeasurable (Function.uncurry fun (w : ℝ × TileField (P * 1))
        (ℓ : Unit × (J → ℝ)) => out (ℓ.2, w.1) ℓ.1 w.2) :=
      (hout.comp hsw).stronglyMeasurable
    have h3 : Measurable fun w : ℝ × TileField (P * 1) => ∫ ℓ, out (ℓ.2, w.1) ℓ.1 w.2 ∂π :=
      h2.integral_prod_right.measurable
    exact h3.ennreal_ofReal
  · refine (integral_mono (hint y x) (integrable_const s.Λ) fun ℓ => (hob _ _ _).2).trans ?_
    simp
  · refine congrArg ENNReal.ofReal (integral_congr_ae (Filter.Eventually.of_forall fun ℓ => ?_))
    exact hoc _ _ x x' hx
  · have h1 := literal_joint hgm hout hO hy
    have h2 := congrArg (Measure.map Prod.snd) h1
    have h0 : Measurable fun w : (Unit × (J → ℝ)) × TileField (P * 1) =>
        ENNReal.ofReal (out (w.1.2, y) w.1.1 w.2) := (hout.comp (hswap y)).ennreal_ofReal
    rw [literal_snd_density _ h0, Measure.map_map measurable_snd ?_] at h2
    · have h3 : Measurable fun w : (Unit × (J → ℝ)) × TileField (P * 1) =>
          w.2 + (Pi.single (tileCtr P 1) (Real.sqrt s.M * y) : TileField (P * 1)) :=
        hcen.comp measurable_prodMk_right
      rw [hpr]
      refine (Measure.map_map h3 hpinM).trans ?_
      refine Eq.trans ?_ (h2.symm.trans ?_)
      · refine congrArg (fun f => Measure.map f _) (funext fun w => ?_)
        change literal_move s.M pos (fun j => amp * w.2 j) w.1 +
            Pi.single (tileCtr P 1) (Real.sqrt s.M * y) =
          literal_move s.M pos (literal_shift amp o (w.2, y)) w.1
        rw [literal_move_shift hpos, ho]
      · refine congrArg _ (funext fun x => ?_)
        exact (ofReal_integral_eq_lintegral_ofReal (hint y x)
          (Filter.Eventually.of_forall fun ℓ => (hob _ _ _).1)).symm
    · exact ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (literal_move_meas.comp (((literal_shift_meas amp o).comp
          (measurable_snd.prodMk measurable_const)).prodMk measurable_fst))
  · rw [hΛ', ENNReal.ofReal_one]
    exact ⟨le_rfl, le_rfl⟩
  · have e : ∫⁻ _, (1 : ENNReal) ∂tileGauss (P * 1) = 1 := by simp
    exact ⟨e, e⟩

open Classical in
/-- The comparison of the two Schur terms on an empty set of sites. -/
private theorem literal_schur {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set ι} (hS : S = ∅)
    (A B : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 ≤ ε) : IsUnit (blockOf A S).det ∧
      IsUnit (blockOf B S).det ∧ OpLe (blockSchur A S - blockSchur B S) ε := by
  subst hS
  have hz : ∀ C : Matrix ι ι ℝ, blockSchur C (∅ : Set ι) = 0 := fun C => by
    ext i j
    simp [blockSchur, Matrix.mul_apply]
  have hd : ∀ {κ : Type _} {_ : Fintype κ} {_ : DecidableEq κ} [IsEmpty κ] (C : Matrix κ κ ℝ),
      IsUnit C.det := fun C => by rw [Matrix.det_isEmpty]; exact isUnit_one
  have hop : ∀ {κ : Type _} {_ : Fintype κ}, OpLe (0 : Matrix κ κ ℝ) ε := fun {κ} _ v => by
    rw [Matrix.zero_mulVec]
    refine le_trans (le_of_eq ?_) (mul_nonneg hε (Real.sqrt_nonneg _))
    simp [vlen]
  refine ⟨hd _, hd _, ?_⟩
  rw [hz, hz, sub_zero]
  exact hop

/-- With an empty region of the charts the comparison at the pins holds everywhere. -/
private theorem literal_pinsOK {ε : ℝ} (hε : 0 ≤ ε) (t : J → ℝ)
    (w : Unit × TileField (P * 1)) : (literal_pin M amp pos g out).PinsOK s ε t w :=
  literal_schur (S := (literal_pin M amp pos g out).region) rfl
    (siteMat s.M s.E ((literal_pin M amp pos g out).pinMap t w))
    ((literal_pin M amp pos g out).ideal s t w.2) hε

end Pin

/-! ### The tile with pins from the selected density -/

section Assemble

open Exposure

attribute [local instance] literal_std literal_tileGauss_prob

variable {s : TileScale} {P : ℕ} [NeZero P] {q : TileField (P * 1) × Unit → ℝ}
  {Λq D' a' c C₁ Cn W δ : ℝ}

private theorem literal_isPinned (horb : literal_Orbit (P * 1) s.v C₁) (hv : 2 ≤ s.v)
    (hrc : s.rc = ⌈8 * Real.sqrt s.M⌉₊)
    (hr : s.rc + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + s.rc + 2 ≤ P * 1) (hc : 16 * s.chartN ≤ s.rc)
    (hM : 0 < s.M) (hp : 0 < s.p) (hp' : s.p' = 0) (hσ' : s.σ' = 0) (hΛ' : s.Λ' = 1)
    (hsm : s.p * s.Λ ≤ 1 / 2) (hf : ¬ s.IsFine) (hR0 : 0 ≤ s.R)
    (hKΘ : Real.sqrt s.M ≤ s.v ^ s.CΘ) (hh : 0 < packH s.M (4 - s.E))
    (hn : ((coreSide s.M : ℕ) : ℝ) ^ 2 ≤ s.v ^ Cn)
    (hang : Real.arccos (Real.exp (-expR s.v)) ≤ (s.v ^ (-C₁)) ^ 2)
    (hC₁ : 0 ≤ C₁)
    (hκ : ((coreSide s.M : ℕ) : ℝ) ^ 2 * (Real.sqrt s.M * (s.v ^ (-W) + s.R) * (4 * s.v ^ 2)) ≤
      s.v ^ (-C₁) / 100)
    (hΛ0 : 0 ≤ Λq) (hΛ1 : 2 * Λq ≤ Real.exp (s.v ^ (0.85 : ℝ)))
    (hΛ2 : Real.exp (s.v ^ (-C₁) / 100) * (2 * Λq) ≤ s.Λ)
    (hq : Measurable q) (h0 : ∀ w, 0 ≤ q w) (hΛ : ∀ w, q w ≤ Λq)
    (h1 : ∫ w, q w ∂(tileGauss (P * 1)).prod (Measure.dirac ()) = 1)
    (hret : ∀ w, w.swap ∉ literal_ret Unit (coreSite P : Site (coreSide s.M) → _) (s.v ^ 2) →
      q w = 0)
    (hqC : ∀ ℓ x x', (∀ i ∈ tileSquare P 1 s.rc, x i = x' i) → q (x, ℓ) = q (x', ℓ))
    (hδ0 : 0 ≤ δ) (hδ : 2 * δ ≤ Real.exp (-(D' * s.v)))
    (hwit : ∀ᵐ w ∂(tileGauss (P * 1)).prod (Measure.dirac ()),
      q w ≠ 0 → stdGauss (Site (coreSide s.M)) {U | ¬ ∃ ψ,
        FormOK (1 / 2) (s.v ^ 6) s.M (4 - s.E) (rotField (expR s.v) (w.1 ∘ coreSite P) U) ∧
        IsDualWitness (Real.exp (-(c * s.v ^ (0.005 : ℝ)))) s.M (4 - s.E)
          (rotField (expR s.v) (w.1 ∘ coreSite P) U) ψ} ≤ ENNReal.ofReal δ) :
    ∃ p : PinTile P 1, IsPinned s D' a' c C₁ Cn W p := by
  have hv0 : 0 < s.v := by linarith
  have hv1 : 1 ≤ s.v := by linarith
  have hN : coreSide s.M = 2 * s.rc + 1 := by rw [coreSide, hrc]
  obtain ⟨hinj, hsq, hzero⟩ := literal_core (P := P) hN hr
  have hrange := literal_range (P := P) hN hr
  set pos : Site (coreSide s.M) → Fin (P * 1) × Fin (P * 1) := coreSite P with hpos
  have hcard : (Fintype.card (Site (coreSide s.M)) : ℝ) = ((coreSide s.M : ℕ) : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  set amp := s.v ^ (-W) with hamp
  have hamp0 : 0 ≤ amp := Real.rpow_nonneg hv0.le _
  have hw0 : 0 ≤ amp + s.R := add_nonneg hamp0 hR0
  set κ := s.v ^ (-C₁) / 100 with hκd
  have hκ' : Fintype.card (Site (coreSide s.M)) *
      (Real.sqrt s.M * (amp + s.R) * (4 * s.v ^ 2)) ≤ κ := by rw [hcard]; exact hκ
  have hκ1 : κ ≤ 1 := by
    have : s.v ^ (-C₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv1 (by linarith)
    rw [hκd]; linarith
  have hc1 : Real.sqrt s.M * (amp + s.R) ≤ 1 := by
    have k0 : 0 ≤ Real.sqrt s.M * (amp + s.R) := mul_nonneg (Real.sqrt_nonneg _) hw0
    have k1 : (1 : ℝ) ≤ Fintype.card (Site (coreSide s.M)) := by
      exact_mod_cast Fintype.card_pos (α := Site (coreSide s.M))
    have k2 : 1 ≤ 4 * s.v ^ 2 := by nlinarith
    have k3 := le_mul_of_one_le_right k0 k2
    have k4 := le_mul_of_one_le_left (k0.trans k3) k1
    linarith
  set r := expR s.v with hrd
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hB : ∀ w, |q w| ≤ Λq := fun w => by rw [abs_of_nonneg (h0 w)]; exact hΛ w
  set D : Set (Unit × TileField (P * 1)) := literal_dom Unit pos (2 * s.v ^ 2) with hD
  have hZ : 1 / 2 ≤ circle_norm r (Measure.dirac ()) q (Prod.swap ⁻¹' D) :=
    literal_norm horb hv1 hq h0 hΛ h1 hret hr0 hang
  have hDm : MeasurableSet D := (literal_dom_meas _).1
  obtain ⟨g1, g2, g3, g4⟩ := literal_dens_props (D := D) hq h0 hΛ hr0 hDm hZ
  have hSM := literal_small (L := Unit) hinj hM.le hw0 hv1 hc1 hκ'
  rw [hrange] at hSM
  have gC : ∀ ℓ x x', (∀ i ∈ tileSquare P 1 s.rc, x i = x' i) →
      literal_dens r (Measure.dirac ()) q D (ℓ, x) =
        literal_dens r (Measure.dirac ()) q D (ℓ, x') :=
    fun ℓ x x' hx => literal_dens_core hq hB hr0 hqC
      (fun ℓ x x' hx => (hSM.core ℓ x x' hx).1) ℓ hx
  set g := literal_dens r (Measure.dirac ()) q D with hg
  set adm : Set ((Site (coreSide s.M) → ℝ) × ℝ) := {k | (∀ j, |k.1 j| ≤ 1) ∧ |k.2| ≤ s.R}
    with hadm
  have hadmM : MeasurableSet adm := by
    have e : adm = (⋂ j, {k : (Site (coreSide s.M) → ℝ) × ℝ | |k.1 j| ≤ 1}) ∩
        {k | |k.2| ≤ s.R} := by
      ext k; simp [hadm]
    rw [e]
    refine (MeasurableSet.iInter fun j => ?_).inter
      (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)
    exact measurableSet_le (continuous_abs.measurable.comp
      ((measurable_pi_apply j).comp measurable_fst)) measurable_const
  have hsa : ∀ k ∈ adm, ∀ a, |literal_shift amp (0 : Site (coreSide s.M)) k a| ≤ amp + s.R :=
    fun k hk => literal_shift_le hamp0 hR0 0 hk.1 hk.2
  obtain ⟨out, o1, o2, o3, o4, o5, o6⟩ := literal_out (π := Measure.dirac ()) hSM
    (by linarith : 0 ≤ 2 * Λq) g1 g2 g3 gC hadmM (literal_shift_meas amp 0) hsa
  have hO : literal_IsOut s.M amp s.R pos 0 g out := fun θ hθ y hy => o6 (θ, y) ⟨hθ, hy⟩
  have ob : ∀ k ℓ x, 0 ≤ out k ℓ x ∧ out k ℓ x ≤ s.Λ := fun k ℓ x =>
    ⟨(o2 k ℓ x).1, (o2 k ℓ x).2.trans hΛ2⟩
  have hsΛ : 0 ≤ s.Λ := (mul_nonneg (Real.exp_nonneg _) (by linarith)).trans hΛ2
  have hsys := literal_system (π := Measure.dirac ()) (out := out) (adm := adm) (κ := κ)
    (Λq := Real.exp (s.v ^ (0.85 : ℝ))) horb hv hinj hM.le hw0 hc1 hκ' hq h0
    (fun w => (hΛ w).trans (by linarith)) h1 hret hsa hr0 o1 o4 o5
  refine ⟨literal_pin s.M amp pos g out, ?_⟩
  refine
    { tile := literal_tileLaw hinj hzero hr hc hM hp hp' hσ' hΛ' hsΛ hsm hf hR0 g4 o1 ob o3 hO
      prior := (inferInstance : IsProbabilityMeasure (Measure.dirac ()))
      borel := inferInstanceAs (StandardBorelSpace Unit)
      meas_base := g1
      base_le := fun w => (g2 w).trans (ENNReal.ofReal_le_ofReal hΛ1)
      base_mass := g4
      base_core := gC
      meas_pin := literal_move_meas
      present := literal_present g4 o1 hR0 hO
      amp_eq := rfl
      card_le := hcard.trans_le hn
      pos_inj := hinj
      pos_core := hsq
      region_core := ⟨Set.empty_subset _, Set.notMem_empty _⟩
      pin_off := fun t w i _ => literal_move_eq hinj t w i
      net := Or.inl hrange
      speed := ⟨fun w => ?_, fun w y _ => ⟨Pi.single (tileCtr P 1) (Real.sqrt s.M), ?_, ?_,
        fun i hi => Pi.single_eq_of_ne (fun h => hi ?_) _⟩⟩
      circles := ⟨q, _, _, _, _, _, _, hsys⟩
      compare := ?_
      witness := ?_ }
  · change w.2 + Pi.single (tileCtr P 1) (Real.sqrt s.M * 0) = w.2
    rw [mul_zero, Pi.single_zero, add_zero]
  · refine hasDerivAt_pi.2 fun i => ?_
    change HasDerivAt (fun y' : ℝ => w.2 i +
      (Pi.single (tileCtr P 1) (Real.sqrt s.M * y') : TileField (P * 1)) i) _ y
    by_cases hi : i = tileCtr P 1
    · subst hi
      simp only [Pi.single_eq_same]
      simpa using ((hasDerivAt_id y).const_mul (Real.sqrt s.M)).const_add (w.2 (tileCtr P 1))
    · simp only [Pi.single_eq_of_ne hi]
      exact hasDerivAt_const _ _
  · refine le_trans (le_trans (literal_vlen_le _) (le_of_eq ?_)) hKΘ
    rw [Finset.sum_eq_single (tileCtr P 1)]
    · rw [Pi.single_eq_same, abs_of_nonneg (Real.sqrt_nonneg _)]
    · exact fun b _ hb => by rw [Pi.single_eq_of_ne hb, abs_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [h]
    simp [tileSquare]
  · refine le_trans (le_of_eq ?_) zero_le
    refine measure_mono_null (t := ∅) (fun w hw => hw ?_) measure_empty
    exact literal_pinsOK (Real.exp_nonneg _) _ _
  · have hcl := (literal_good_closed (N := coreSide s.M) (1 / 2) (s.v ^ 6)
      (Real.exp (-(c * s.v ^ (0.005 : ℝ)))) hh).measurableSet.compl
    have h := literal_rotated (π := Measure.dirac ()) hinj hq h0 hΛ h1 hr0 hZ hδ0 hcl hwit
    exact h.trans (ENNReal.ofReal_le_ofReal hδ)

end Assemble

/-! ### Large values of the scale -/

section Numerics

open Filter Topology

/-- The angle of the smoothing. -/
private theorem literal_angle {t : ℝ} (ht : 0 ≤ t) : Real.arccos (Real.exp (-t)) ^ 2 ≤ 8 * t := by
  set θ := Real.arccos (Real.exp (-t)) with hθ
  have h0 : 0 ≤ θ := Real.arccos_nonneg _
  have h1 : θ ≤ Real.pi := Real.arccos_le_pi _
  have h2 : Real.cos θ = Real.exp (-t) := Real.cos_arccos
    (by linarith [Real.exp_pos (-t)]) (Real.exp_le_one_iff.2 (by linarith))
  have h3 : Real.cos θ ≤ 1 - 2 / Real.pi ^ 2 * θ ^ 2 := by
    have k1 := Real.mul_le_sin (show 0 ≤ θ / 2 by linarith) (by linarith)
    have k2 := Real.cos_sq' (θ / 2)
    have k3 := Real.cos_sq (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at k3
    have k4 := pow_le_pow_left₀ (by have := Real.pi_pos; positivity) k1 2
    have k5 : (2 / Real.pi * (θ / 2)) ^ 2 = 1 / Real.pi ^ 2 * θ ^ 2 := by ring
    have k6 : 2 / Real.pi ^ 2 * θ ^ 2 = 2 * (1 / Real.pi ^ 2 * θ ^ 2) := by ring
    linarith
  have h4 := Real.add_one_le_exp (-t)
  have h5 : 2 / Real.pi ^ 2 * θ ^ 2 ≤ t := by linarith
  have h6 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have h7 : 2 / 16 * θ ^ 2 ≤ 2 / Real.pi ^ 2 * θ ^ 2 := by
    have := Real.pi_pos
    gcongr
  linarith

private theorem literal_ev_angle (C₁ : ℝ) : ∀ᶠ u : ℝ in atTop,
    Real.arccos (Real.exp (-Exposure.expR u)) ≤ (u ^ (-C₁)) ^ 2 := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * C₁) 1 one_pos).comp
    (tendsto_rpow_atTop (show (0 : ℝ) < 0.4 by norm_num))
  filter_upwards [h1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)),
    eventually_gt_atTop 0] with u hu hu0
  have h2 := literal_angle (Real.exp_pos (-u ^ (0.4 : ℝ))).le
  have h3 : 0 < u ^ (-C₁) := Real.rpow_pos_of_pos hu0 _
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine h2.trans ?_
  have e1 : (u ^ (0.4 : ℝ)) ^ (10 * C₁) = u ^ (4 * C₁) := by
    rw [← Real.rpow_mul hu0.le]; ring_nf
  have e2 : ((u ^ (-C₁)) ^ 2) ^ 2 * u ^ (4 * C₁) = 1 := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
    push_cast
    ring_nf
    exact Real.rpow_zero _
  simp only [Function.comp_apply, e1, neg_mul, one_mul] at hu
  have h4 : 0 < u ^ (4 * C₁) := Real.rpow_pos_of_pos hu0 _
  refine le_of_mul_le_mul_right ?_ h4
  rw [e2]
  linarith

private theorem literal_ev_dens (K : ℝ) : ∀ᶠ u : ℝ in atTop,
    1 + K * (1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ))) ≤
      u ^ (0.85 : ℝ) := by
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.005 by norm_num)).bound one_pos
  filter_upwards [h1, eventually_ge_atTop 1, (tendsto_rpow_atTop
    (show (0 : ℝ) < 0.034 by norm_num)).eventually_ge_atTop (1 + 4 * |K|)] with u h1 h2 h3
  have hu : 0 < u := by linarith
  have hlog : Real.log u ≤ u ^ (0.005 : ℝ) := by
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)] at h1
    exact (le_abs_self _).trans h1
  have hp : 1 ≤ u ^ (0.816 : ℝ) := Real.one_le_rpow h2 (by norm_num)
  have h4 : u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ)) ≤ 2 * u ^ (0.816 : ℝ) := by
    calc u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ))
        ≤ u ^ (0.75 : ℝ) * (u ^ (0.005 : ℝ) + u ^ (0.005 : ℝ)) := by gcongr
      _ = 2 * u ^ (0.755 : ℝ) := by
        rw [← two_mul, mul_left_comm, ← Real.rpow_add hu]; norm_num
      _ ≤ 2 * u ^ (0.816 : ℝ) := by
        gcongr
        norm_num
  have h5 : 0 ≤ u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg hu.le _)
      (add_nonneg (Real.log_nonneg h2) (Real.rpow_nonneg hu.le _))
  calc _ ≤ 1 + |K| * (1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ))) := by
        have := mul_le_mul_of_nonneg_right (le_abs_self K) (show 0 ≤ 1 + u ^ (0.816 : ℝ) +
          u ^ (0.75 : ℝ) * (Real.log u + u ^ (0.005 : ℝ)) by linarith)
        linarith
    _ ≤ u ^ (0.816 : ℝ) + |K| * (4 * u ^ (0.816 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (show 1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) *
          (Real.log u + u ^ (0.005 : ℝ)) ≤ 4 * u ^ (0.816 : ℝ) by linarith) (abs_nonneg K)
        linarith
    _ = (1 + 4 * |K|) * u ^ (0.816 : ℝ) := by ring
    _ ≤ u ^ (0.034 : ℝ) * u ^ (0.816 : ℝ) := by gcongr
    _ = u ^ (0.85 : ℝ) := by rw [← Real.rpow_add hu]; norm_num

private theorem literal_ev_gap {η : ℝ} (hη : 0 < η) : ∀ᶠ u : ℝ in atTop,
    1 + u ^ (0.85 : ℝ) ≤ η * u ^ (9 / 10 : ℝ) ∧ 2 ≤ u ^ (9 / 10 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop
    (show (0 : ℝ) < 0.05 by norm_num)).eventually_ge_atTop (2 / η), (tendsto_rpow_atTop
    (show (0 : ℝ) < 9 / 10 by norm_num)).eventually_ge_atTop 2] with u h1 h2 h3
  refine ⟨?_, h3⟩
  have hu : 0 < u := by linarith
  have h4 : 1 ≤ u ^ (0.85 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  calc 1 + u ^ (0.85 : ℝ) ≤ η * (2 / η) * u ^ (0.85 : ℝ) := by
        rw [mul_div_cancel₀ _ hη.ne']; linarith
    _ ≤ η * u ^ (0.05 : ℝ) * u ^ (0.85 : ℝ) := by gcongr
    _ = η * u ^ (9 / 10 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hu]; norm_num

end Numerics

section Threshold

open Filter Topology

/-- The rows in powers of `u` for `√M ≤ 2 u^β`. -/
private theorem literal_num_pow {β C₁ Cn CΘ C₀ W u y n : ℝ} {P : ℕ}
    (h1 : 2 * β + 1 ≤ Cn) (h2 : β + 1 ≤ CΘ) (h3 : 3 * β + C₁ + 7 ≤ C₀) (h4 : 3 * β + C₁ + 4 ≤ W)
    (hu : 1520 ≤ u) (hy : 1 ≤ y) (hyu : y ≤ 2 * u ^ β) (hn0 : 0 ≤ n) (hn : n ≤ 16 * y + 3)
    (hP : (P : ℝ) ≤ 100 * y + 2) :
    y ≤ u ^ CΘ ∧ n ^ 2 ≤ u ^ Cn ∧ (P : ℝ) ^ 2 ≤ u ^ (2 * β + 2) ∧
      n ^ 2 * (y * (u ^ (-W) + u ^ 3 * u ^ (-C₀)) * (4 * u ^ 2)) ≤ u ^ (-C₁) / 100 := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have e2 : u ^ (2 : ℕ) = u ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have e3 : u ^ (3 : ℕ) = u ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have eβ : (u ^ β) ^ 2 = u ^ (2 * β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; push_cast; ring_nf
  have hb0 : 0 < u ^ β := Real.rpow_pos_of_pos hu0 _
  have hb2 : 0 < u ^ (2 * β) := Real.rpow_pos_of_pos hu0 _
  have hn2 : n ^ 2 ≤ 1444 * u ^ (2 * β) := by
    rw [← eβ]
    calc n ^ 2 ≤ (38 * u ^ β) ^ 2 := pow_le_pow_left₀ hn0 (by linarith) 2
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc y ≤ u ^ (1 : ℝ) * u ^ β := by
          rw [Real.rpow_one]
          exact hyu.trans (mul_le_mul_of_nonneg_right (by linarith) hb0.le)
      _ = u ^ (β + 1) := by rw [← Real.rpow_add hu0, add_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hu1 h2
  · calc n ^ 2 ≤ u ^ (1 : ℝ) * u ^ (2 * β) := by
          rw [Real.rpow_one]
          exact hn2.trans (mul_le_mul_of_nonneg_right (by linarith) hb2.le)
      _ = u ^ (2 * β + 1) := by rw [← Real.rpow_add hu0, add_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hu1 h1
  · calc (P : ℝ) ^ 2 ≤ (204 * u ^ β) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
      _ = 41616 * u ^ (2 * β) := by rw [← eβ]; ring
      _ ≤ u ^ (2 : ℕ) * u ^ (2 * β) := mul_le_mul_of_nonneg_right (by nlinarith) hb2.le
      _ = _ := by rw [e2, ← Real.rpow_add hu0, add_comm]
  · have k1 : u ^ (3 * β) * u ^ 2 * u ^ (-W) ≤ u ^ (-C₁ - 2) := by
      rw [e2, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have k2 : u ^ (3 * β) * u ^ 2 * (u ^ 3 * u ^ (-C₀)) ≤ u ^ (-C₁ - 2) := by
      rw [e2, e3, ← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have k3 : u ^ (-C₁ - 2) * u ^ 2 = u ^ (-C₁) := by
      rw [e2, ← Real.rpow_add hu0]; norm_num
    have k4 : 0 < u ^ (-C₁ - 2) := Real.rpow_pos_of_pos hu0 _
    have k5 : (2310400 : ℝ) ≤ u ^ 2 := by nlinarith
    have k6 := mul_le_mul_of_nonneg_left k5 k4.le
    rw [k3] at k6
    have k7 : u ^ (2 * β) * u ^ β = u ^ (3 * β) := by rw [← Real.rpow_add hu0]; ring_nf
    have k8 : 0 ≤ u ^ (-W) + u ^ 3 * u ^ (-C₀) := by positivity
    calc n ^ 2 * (y * (u ^ (-W) + u ^ 3 * u ^ (-C₀)) * (4 * u ^ 2))
        ≤ 1444 * u ^ (2 * β) * (2 * u ^ β * (u ^ (-W) + u ^ 3 * u ^ (-C₀)) * (4 * u ^ 2)) := by
          gcongr
      _ = 11552 * (u ^ (3 * β) * u ^ 2 * u ^ (-W) +
            u ^ (3 * β) * u ^ 2 * (u ^ 3 * u ^ (-C₀))) := by rw [← k7]; ring
      _ ≤ _ := by linarith

private theorem literal_num_exp {C₁ Cl η D' : ℝ} (hC : 0 ≤ C₁) (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    ∃ U : ℝ, 1520 ≤ U ∧ ∀ u : ℝ, U ≤ u →
    Real.arccos (Real.exp (-Exposure.expR u)) ≤ (u ^ (-C₁)) ^ 2 ∧
    2 * Real.exp (Cl * (1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) *
      (Real.log u + u ^ (0.005 : ℝ)))) ≤ Real.exp (u ^ (0.85 : ℝ)) ∧
    Real.exp (u ^ (-C₁) / 100) * (2 * Real.exp (Cl * (1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) *
      (Real.log u + u ^ (0.005 : ℝ))))) ≤ Real.exp (η * u ^ (9 / 10 : ℝ)) ∧
    2 * Real.exp (-((D' + 1) * u)) ≤ Real.exp (-(D' * u)) ∧
    Real.exp (-u ^ (9 / 10 : ℝ)) * Real.exp (η * u ^ (9 / 10 : ℝ)) ≤ 1 / 2 := by
  have h1 := (literal_ev_angle C₁).and ((literal_ev_dens Cl).and ((literal_ev_gap hη).and
    (eventually_ge_atTop 1520)))
  obtain ⟨U, hU⟩ := eventually_atTop.1 h1
  refine ⟨max U 1520, le_max_right _ _, fun u hu => ?_⟩
  obtain ⟨k1, k3, ⟨k4, k5⟩, k6⟩ := hU u ((le_max_left _ _).trans hu)
  set Y := Real.exp (Cl * (1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) *
    (Real.log u + u ^ (0.005 : ℝ)))) with hY
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hY0 : 0 < Y := Real.exp_pos _
  have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hhalf : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos hexp2
  have hY1 : 2 * Y ≤ Real.exp (u ^ (0.85 : ℝ)) := by
    calc 2 * Y ≤ Real.exp 1 * Y := by gcongr
      _ = Real.exp (1 + Cl * (1 + u ^ (0.816 : ℝ) + u ^ (0.75 : ℝ) *
        (Real.log u + u ^ (0.005 : ℝ)))) := by rw [hY, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 k3
  refine ⟨k1, hY1, ?_, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left hY1 (Real.exp_nonneg _)) ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 (le_trans ?_ k4)
    have : u ^ (-C₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
    linarith
  · calc 2 * Real.exp (-((D' + 1) * u)) ≤ Real.exp u * Real.exp (-((D' + 1) * u)) := by
          gcongr
          exact hexp2.trans (Real.exp_le_exp.2 hu1)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · rw [← Real.exp_add]
    refine (Real.exp_le_exp.2 ?_).trans hhalf
    have := mul_le_mul_of_nonneg_right hη' (show 0 ≤ u ^ (9 / 10 : ℝ) by linarith)
    linarith

/-- The room for the core in a tile of side about `100 √M`. -/
private theorem literal_room {M x : ℝ} {P n₀ : ℕ} (hM : 1 ≤ M) (hP : IsPitch M P) (hx : x ≤ 1 / 2)
    (hn : (n₀ : ℝ) ≤ Real.sqrt M * x) :
    (⌈8 * Real.sqrt M⌉₊ + 1 ≤ P / 2 * 1 ∧ P / 2 * 1 + ⌈8 * Real.sqrt M⌉₊ + 2 ≤ P * 1) ∧
      16 * n₀ ≤ ⌈8 * Real.sqrt M⌉₊ := by
  have hy : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM
  obtain ⟨⟨k, hk⟩, hP⟩ := hP
  have h1 := (abs_le.1 hP).1
  have h2 := (Nat.ceil_lt_add_one (show 0 ≤ 8 * Real.sqrt M by positivity)).le
  have h3 := Nat.le_ceil (8 * Real.sqrt M)
  have h4 : (P : ℝ) = 2 * k := by rw [hk]; push_cast; ring
  have h5 : ⌈8 * Real.sqrt M⌉₊ + 2 ≤ k := by
    have : ((⌈8 * Real.sqrt M⌉₊ + 2 : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  refine ⟨by omega, ?_⟩
  have h6 : (n₀ : ℝ) ≤ Real.sqrt M * (1 / 2) :=
    hn.trans (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))
  have h7 : ((16 * n₀ : ℕ) : ℝ) ≤ ⌈8 * Real.sqrt M⌉₊ := by push_cast; linarith
  exact_mod_cast h7

/-- The scale `u_E` near the edge. -/
private theorem literal_scale {M E K : ℝ} (hM : 1 < M) (hE : 0 ≤ E) (hE' : E ≤ 4)
    (hK : 4 * Real.pi * K ≤ edgeScale M E) :
    K ≤ edgeU M E ∧ Real.log M ≤ 13 * edgeU M E ∧ |4 - E| * M ≤ 2 * edgeU M E := by
  have hl : 0 < Real.log M := Real.log_pos hM
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ4 : 4 * Real.pi ≤ 13 := by linarith [Real.pi_lt_d2]
  have h1 : 0 ≤ M * (4 - E) := mul_nonneg (by linarith) (by linarith)
  have h2 : 4 * Real.pi * edgeU M E = 4 * Real.pi * (M * (4 - E)) + Real.log M := by
    rw [edgeU, abs_of_nonneg hE]; field_simp
  have h3 : edgeScale M E = M * (4 - E) + Real.log M := by rw [edgeScale, abs_of_nonneg hE]
  have h5 : M * (4 - E) ≤ 4 * Real.pi * (M * (4 - E)) :=
    le_mul_of_one_le_left h1 (by linarith)
  have h6 : 0 ≤ 4 * Real.pi * (M * (4 - E)) := by positivity
  have h7 : 0 < edgeU M E := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * Real.pi by positivity) (not_lt.1 hc)
    linarith
  refine ⟨le_of_mul_le_mul_left (by linarith) (show 0 < 4 * Real.pi by positivity), ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hπ4 h7.le
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ 4 - E), mul_comm]
    have h8 : M * (4 - E) ≤ edgeU M E := by
      refine le_of_mul_le_mul_left ?_ (show 0 < 4 * Real.pi by positivity)
      linarith
    linarith

end Threshold

attribute [local instance] literal_std literal_tileGauss_prob in
/-- §§45, 46 in the literal regime: every core site is a pin and the region of the charts is
empty. -/
theorem pinned_literal : PinnedTileExists fun s => ¬ s.IsFine := by
  obtain ⟨d₁, cp, Cl, hd₁, hcp, hCl, HL⟩ := packet_law
  obtain ⟨d₂, hd₂, HR⟩ := packet_rotated
  obtain ⟨u₁, HL⟩ := HL 1 one_pos
  refine ⟨min (min d₁ d₂) 1, cp / 2, lt_min (lt_min hd₁ hd₂) one_pos, min_le_right _ _,
    by linarith, fun c D' η a₀ a' _ hc' hη hη' _ _ => ?_⟩
  obtain ⟨u₂, HR⟩ := HR cp (D' + 1) hcp
  refine ⟨1, one_pos, fun Bch hB => ⟨1, one_pos, fun C₁ hC₁ => ?_⟩⟩
  obtain ⟨u₃, HO⟩ := literal_orbit (2 * (1200024 * Bch) + 2) C₁ (by linarith)
  obtain ⟨U, hU1, hU⟩ := literal_num_exp (C₁ := C₁) (Cl := Cl) (D' := D') (by linarith) hη hη'
  refine ⟨3 * (1200024 * Bch) + C₁ + 7, by linarith, fun Cn CΘ C₀ W h1 h2 h3 h4 =>
    ⟨4 * Real.pi * max U (max u₁ (max u₂ u₃)), fun M E hM hE hE' hK P _ hP hreg => ?_⟩⟩
  have hd1 : 4 - E ≤ 1 := by linarith [min_le_right (min d₁ d₂) 1]
  have hd12 : 4 - E ≤ d₁ ∧ 4 - E ≤ d₂ := by
    have := min_le_left (min d₁ d₂) 1
    exact ⟨by linarith [min_le_left d₁ d₂], by linarith [min_le_right d₁ d₂]⟩
  obtain ⟨hu, -, -⟩ := literal_scale hM (by linarith) hE' hK
  simp only [max_le_iff] at hu
  obtain ⟨hu0, hu1, hu2, hu3⟩ := hu
  have hu15 : 1520 ≤ edgeU M E := hU1.trans hu0
  obtain ⟨n1, n2, n3, n4, n5⟩ := hU _ hu0
  set s := edgeTile M E η a₀ Bch CΘ C₀ with hs
  have e4 : 4 - (4 - s.E) = s.E := by ring
  have hv : 0 < s.v := by change 0 < edgeU M E; linarith
  have hy : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM.le
  have hsq : Real.sqrt M ≤ 2 * edgeU M E ^ (1200024 * Bch) :=
    sqrt_le_of_not_isFine hreg (show 1 ≤ edgeU M E by linarith) (show 0 ≤ Bch by linarith)
  have hcs : ((coreSide M : ℕ) : ℝ) ≤ 16 * Real.sqrt M + 3 := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ 8 * Real.sqrt M by positivity)).le
    rw [coreSide]
    push_cast
    linarith
  obtain ⟨p1, p2, p3, p4⟩ := literal_num_pow (P := P) (β := 1200024 * Bch) (C₁ := C₁) (Cn := Cn)
    (CΘ := CΘ) (C₀ := C₀) (W := W) (by linarith) (by linarith) (by linarith) (by linarith)
    hu15 hy hsq (Nat.cast_nonneg (coreSide M)) hcs
    (by linarith [(abs_le.1 hP.2).2])
  have hn' : (s.chartN : ℝ) ≤ Real.sqrt M * edgeU M E ^ (-(24 * Bch)) := by
    refine (Nat.floor_le (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg
      (Real.rpow_nonneg hv.le _) _))).trans (le_of_eq ?_)
    change Real.sqrt M * (edgeU M E ^ (12 * Bch)) ^ (-2 : ℝ) = _
    rw [← Real.rpow_mul (by linarith)]
    ring_nf
  have hx : edgeU M E ^ (-(24 * Bch)) ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ edgeU M E)
      (show -(24 * Bch) ≤ -1 by linarith)).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ two_pos (by linarith)
  obtain ⟨hr, hc16⟩ := literal_room hM.le hP hx hn'
  have hN : coreSide s.M = 2 * s.rc + 1 := rfl
  obtain ⟨hinj, hcore, -⟩ := literal_core (P := P) hN hr
  have horb : literal_Orbit (P * 1) s.v C₁ := by
    refine HO (Fin (P * 1) × Fin (P * 1)) (edgeU M E) hu3 ?_
    rw [Fintype.card_prod, Fintype.card_fin, mul_one, Nat.cast_mul, ← sq]
    exact p3
  -- the packet with one label and no test
  have HL := HL s.M (4 - s.E) hM.le (sub_nonneg.2 hE') hd12.1
  have HR := HR s.M (4 - s.E) hM.le (sub_nonneg.2 hE') hd12.2
  simp only [e4] at HL HR
  obtain ⟨β, _, hβle, hβae⟩ := HL hu1 ∅
    (by rw [Finset.card_empty, Nat.cast_zero, mul_zero]; exact Real.rpow_nonneg hv.le _)
    Unit (Measure.dirac ()) Empty (fun a => a.elim)
    (by rw [Fintype.card_empty, Nat.cast_zero, one_mul]; exact Real.rpow_nonneg hv.le _)
    (fun a => a.elim) (fun a => a.elim) (fun a => a.elim)
  have hRm : MeasurableSet {w : (Site (coreSide s.M) → ℝ) × Unit | ∀ x, |w.1 x| ≤ s.v ^ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => measurableSet_le
      ((measurable_pi_apply x).comp measurable_fst).norm measurable_const
  obtain ⟨q, w1, w2, w3, w4, w5, w6, w7⟩ := literal_select (Q := P * 1) hinj (Real.exp_nonneg _)
    hβle (G := fun w => FormOK (3 / 4) (edgeU s.M s.E ^ 6 / 2) s.M (4 - s.E) w.1 ∧
      ∃ ψ, IsWitness (Real.exp (-(cp * edgeU s.M s.E ^ (0.005 : ℝ)))) s.M (4 - s.E) w.1 ψ)
    (hβae.mono fun w hw => hw.2.2) hRm (hβae.mono fun w hw => hw.2.1)
  refine literal_isPinned (s := s) (Λq := _) (δ := Real.exp (-((D' + 1) * edgeU M E))) horb
    (show 2 ≤ edgeU M E by linarith) rfl hr hc16 (zero_lt_one.trans hM) (Real.exp_pos _) rfl rfl rfl
    n5 hreg (mul_nonneg (pow_nonneg hv.le _) (Real.rpow_nonneg hv.le _)) p1 ?_ p2 n1 (by linarith)
    p4 (Real.exp_nonneg _) n2 n3 w1 w2 w3 w4 (fun w hw => w5 w hw) (fun ℓ x x' hx => w6 ℓ x x' ?_)
    (Real.exp_nonneg _) n4 ?_
  · refine Real.sqrt_pos.2 (div_pos ?_ (zero_lt_one.trans hM))
    change 0 < edgeU s.M (4 - (4 - s.E))
    rw [e4]
    exact hv
  · rintro _ ⟨z, rfl⟩
    exact hx _ (hcore z)
  · filter_upwards [w7] with w hw hqw
    obtain ⟨k1, ψ, k2⟩ := hw hqw
    refine le_trans (measure_mono ?_) (HR hu2 _ ψ k1 k2)
    intro X hX hgood
    refine hX ?_
    obtain ⟨g1, g2, g3, g4, g5⟩ := hgood
    refine ⟨ψ, g1, g2, g3, g4, fun f hf => (g5 f hf).trans ?_⟩
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hv.le _)

end AndersonEdge
