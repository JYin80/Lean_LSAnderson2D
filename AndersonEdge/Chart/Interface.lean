module

public import AndersonEdge.Chart.Form

/-!
# The statement of Proposition 23 [pr:chart] and the coarse case

The conclusion of Proposition 23 [pr:chart] in three parts: the maps with their Gaussian law, the
holomorphic extensions along Gaussian rotations, and the response seen from the exterior. The
translation used for small `N`, §29.3 [sub:map-3], satisfies the first two for every `M` bounded by
a power of `u`, and its response is an identity.
-/

@[expose] public section

open Matrix MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Chart

/-- The first part of Proposition 23 [pr:chart]. The data are the inner domain `Dom` and the
retained set `Ret` of pairs (field, sketch), the field `b`, its flow `Φ`, the time `τ` and the log
Jacobian `J` of `Θ_y = Φ_τ`. The radius of the rotations is `R = u^(-C₁)`; `D` is the discard
exponent. -/
structure ChartMap (u C C₁ D : ℝ) {n : ℕ} (o : Sq n) {Υ : Type} [MeasurableSpace Υ]
    (μ : Measure Υ) (Dom Ret : Set ((Sq n → ℝ) × Υ)) (b : (Sq n → ℝ) × Υ → Sq n → ℝ)
    (Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ) (τ J : ℝ → (Sq n → ℝ) × Υ → ℝ) : Prop where
  /-- The radius of the domain of the flow is below the radius of the rotations. -/
  exponents : 0 < C₁ ∧ C₁ + 1 ≤ C
  /-- The inner domain is measurable. -/
  meas_dom : MeasurableSet Dom
  /-- The retained set is measurable. -/
  meas_ret : MeasurableSet Ret
  /-- Retained pairs are in the inner domain. -/
  ret_sub : Ret ⊆ Dom
  /-- The field is measurable. -/
  meas_field : Measurable b
  /-- The flow is jointly measurable. -/
  meas_flow : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => Φ p.1 p.2
  /-- The time is jointly measurable. -/
  meas_time : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => τ p.1 p.2
  /-- The log Jacobian is jointly measurable. -/
  meas_jac : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => J p.1 p.2
  /-- The inverse polynomial discard. -/
  discard : ((stdGauss (Sq n)).prod μ) Retᶜ ≤ ENNReal.ofReal (u ^ (-D))
  /-- The first rotation in (29.6) [eq:P31]: from a retained pair almost all fresh directions stay
  in the inner domain, for all angles up to `R²`. -/
  rotate : ∀ w ∈ Ret, stdGauss (Sq n) {W | ∃ α : ℝ, |α| ≤ (u ^ (-C₁)) ^ 2 ∧
    ((fun x => w.1 x * Real.cos α + W x * Real.sin α), w.2) ∉ Dom} ≤
      ENNReal.ofReal (Real.exp (-(3 * u ^ 2)))
  /-- The field is supported in the central square. -/
  supp : ∀ w x, ¬ InCenter o x → b w x = 0
  /-- The start of the flow. -/
  start : ∀ w ∈ Dom, Φ 0 w = w.1
  /-- The equation of the flow, with the bounds of the field and of its Gaussian divergence. -/
  flow : ∀ w ∈ Dom, ∀ t : ℝ, |t| ≤ u ^ (-C) →
    HasDerivAt (fun s => Φ s w) (b (Φ t w, w.2)) t ∧ vlen (b (Φ t w, w.2)) ≤ u ^ C ∧
    DifferentiableAt ℝ (fun X => b (X, w.2)) (Φ t w) ∧
    |gaussDiv (fun X => b (X, w.2)) (Φ t w)| ≤ u ^ C
  /-- The Lipschitz bound of the field along a path. -/
  flow_lip : ∀ w ∈ Dom, ∀ s t : ℝ, |s| ≤ u ^ (-C) → |t| ≤ u ^ (-C) →
    vlen (b (Φ t w, w.2) - b (Φ s w, w.2)) ≤ u ^ C * |t - s|
  /-- The group law. -/
  flow_group : ∀ w ∈ Dom, ∀ s t : ℝ, |s| + |t| ≤ u ^ (-C) → Φ t (Φ s w, w.2) = Φ (s + t) w
  /-- The flow maps are one-to-one and change the Gaussian law with density `exp ∫ L_b`. -/
  flow_density : ∀ t : ℝ, |t| ≤ u ^ (-C) → ∀ Y, Set.InjOn (fun X => Φ t (X, Y)) {X | (X, Y) ∈ Dom} ∧
    ∀ A ⊆ {X | (X, Y) ∈ Dom}, MeasurableSet A →
      stdGauss (Sq n) ((fun X => Φ t (X, Y)) '' A) = ∫⁻ X in A, ENNReal.ofReal (Real.exp
        (∫ s in (0 : ℝ)..t, gaussDiv (fun X' => b (X', Y)) (Φ s (X, Y)))) ∂stdGauss (Sq n)
  /-- Retained fields are values of the flow maps. -/
  flow_cover : ∀ w ∈ Ret, ∀ t : ℝ, |t| ≤ u ^ (-C) →
    ∃ X', (X', w.2) ∈ Dom ∧ Φ t (X', w.2) = w.1
  /-- The time is in the domain of the flow and close to `y`. -/
  time_close : ∀ w ∈ Dom, ∀ y : ℝ, |y| ≤ u ^ (-(2 * C)) →
    |τ y w| ≤ u ^ (-C) ∧ |τ y w - y| ≤ u ^ C * y ^ 2
  /-- Displacement and log Jacobian of `Θ_y` are at most `u^C |y|`. -/
  move_small : ∀ w ∈ Dom, ∀ y : ℝ, |y| ≤ u ^ (-(2 * C)) →
    vlen (Φ (τ y w) w - w.1) ≤ u ^ C * |y| ∧ |J y w| ≤ u ^ C * |y|
  /-- The speed of `Θ_y` in `y`. -/
  move_speed : ∀ w ∈ Dom, ∀ y : ℝ, |y| ≤ u ^ (-(2 * C)) →
    ∃ v, HasDerivAt (fun y' => Φ (τ y' w) w) v y ∧ vlen v ≤ u ^ C
  /-- The maps `Θ_y` are one-to-one and change the Gaussian law with density `exp J_y`. -/
  move_density : ∀ y : ℝ, |y| ≤ u ^ (-(2 * C)) → ∀ Y,
    Set.InjOn (fun X => Φ (τ y (X, Y)) (X, Y)) {X | (X, Y) ∈ Dom} ∧
    ∀ A ⊆ {X | (X, Y) ∈ Dom}, MeasurableSet A →
      stdGauss (Sq n) ((fun X => Φ (τ y (X, Y)) (X, Y)) '' A) =
        ∫⁻ X in A, ENNReal.ofReal (Real.exp (J y (X, Y))) ∂stdGauss (Sq n)
  /-- Retained fields are values of `Θ_y`. -/
  move_cover : ∀ w ∈ Ret, ∀ y : ℝ, |y| ≤ u ^ (-(2 * C)) →
    ∃ X', (X', w.2) ∈ Dom ∧ Φ (τ y (X', w.2)) (X', w.2) = w.1
  /-- The orbits (29.6) [eq:P31] of a retained pair at real angles and real displacements: outside
  one small set of fresh directions, all their points are in the inner domain and are values of
  every `Θ_y` from the inner domain. -/
  orbit_real : ∀ w ∈ Ret, ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {q |
      ∃ (α θ : ℝ) (v' : Sq n → ℝ), |α| ≤ (u ^ (-C₁)) ^ 2 ∧ |θ| ≤ u ^ (-C₁) ∧
        vlen v' ≤ 9 * u ^ (-C₁) ∧
        let X : Sq n → ℝ := fun x =>
          (w.1 x * Real.cos α + q.1 x * Real.sin α) * Real.cos θ + q.2 x * Real.sin θ + v' x
        ¬ ((X, w.2) ∈ Dom ∧ ∀ y : ℝ, |y| ≤ u ^ (-(2 * C)) →
          ∃ X', (X', w.2) ∈ Dom ∧ Φ (τ y (X', w.2)) (X', w.2) = X)} ≤
    ENNReal.ofReal (Real.exp (-(3 * u ^ 2)))

/-- The second part of Proposition 23 [pr:chart], used for complex angles: an open complex domain
`DomC` that contains balls about `Dom` and the orbits (29.6) [eq:P31] of retained pairs, the
holomorphic extension `bC` of the field, and the holomorphic inverse `Ψ_y` of `Θ_y` with its log
Jacobian `Λ_y`. -/
structure ChartComplex (u C C₁ : ℝ) {n : ℕ} {Υ : Type} (Dom Ret : Set ((Sq n → ℝ) × Υ))
    (b : (Sq n → ℝ) × Υ → Sq n → ℝ) (Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ)
    (τ J : ℝ → (Sq n → ℝ) × Υ → ℝ) (DomC : Υ → Set (Sq n → ℂ))
    (bC : Υ → (Sq n → ℂ) → Sq n → ℂ) (Ψ : ℝ → Υ → (Sq n → ℂ) → Sq n → ℂ)
    (Λ : ℝ → Υ → (Sq n → ℂ) → ℂ) : Prop where
  /-- The complex domain is open. -/
  isOpen : ∀ Y, IsOpen (DomC Y)
  /-- The complex domain contains balls about the inner domain. -/
  ball : ∀ w ∈ Dom, ∀ Z, vlen (Z - cvec w.1) ≤ u ^ (-C) → Z ∈ DomC w.2
  /-- The extended field is holomorphic. -/
  hol : ∀ Y, DifferentiableOn ℂ (bC Y) (DomC Y)
  /-- The bounds of the extended field and of its Gaussian divergence. -/
  bound : ∀ Y, ∀ Z ∈ DomC Y, vlen (bC Y Z) ≤ u ^ C ∧ ‖holDiv (bC Y) Z‖ ≤ u ^ C
  /-- The extended field restricts to the field. -/
  restrict : ∀ w ∈ Dom, bC w.2 (cvec w.1) = cvec (b w)
  /-- (29.6) [eq:P31]: the orbits of a retained pair stay in the complex domain. -/
  orbit : ∀ w ∈ Ret, ((stdGauss (Sq n)).prod (stdGauss (Sq n))) {q |
      ∃ (α : ℝ) (z : ℂ) (v' : Sq n → ℂ), |α| ≤ (u ^ (-C₁)) ^ 2 ∧ ‖z‖ ≤ u ^ (-C₁) ∧
        vlen v' ≤ 10 * u ^ (-C₁) ∧ orbitPt w.1 q.1 q.2 α z v' ∉ DomC w.2} ≤
    ENNReal.ofReal (Real.exp (-(3 * u ^ 2)))
  /-- The inverse map and its log Jacobian are holomorphic. -/
  hol_inv : ∀ y : ℝ, |y| ≤ u ^ (-(2 * C)) → ∀ Y,
    DifferentiableOn ℂ (Ψ y Y) (DomC Y) ∧ DifferentiableOn ℂ (Λ y Y) (DomC Y)
  /-- The inverse map is close to the identity and its log Jacobian is small. -/
  inv_small : ∀ y : ℝ, |y| ≤ u ^ (-(2 * C)) → ∀ Y, ∀ Z ∈ DomC Y,
    vlen (Ψ y Y Z - Z) ≤ u ^ C * |y| ∧ ‖Λ y Y Z‖ ≤ u ^ C * |y|
  /-- The inverse map inverts `Θ_y` on the inner domain. -/
  inv_apply : ∀ y : ℝ, |y| ≤ u ^ (-(2 * C)) → ∀ w ∈ Dom,
    Ψ y w.2 (cvec (Φ (τ y w) w)) = cvec w.1 ∧ Λ y w.2 (cvec (Φ (τ y w) w)) = ((-J y w : ℝ) : ℂ)

/-- The third part of Proposition 23 [pr:chart], on the fine lattice: the form bound (29.1)
[eq:P26] on the complex domain, the additional test `Sk` of (29.3) [eq:P28], the time change (29.7)
[eq:P32], the solution of `Ṡ = -v vᵀ`, `v̇ = -g v` from every time of the flow, and the exterior
Schur error (29.9) [eq:P34]. -/
structure ChartFine (u C a₀ Cp M d : ℝ) {n : ℕ} (o : Sq n) {Υ : Type} [MeasurableSpace Υ]
    (μ : Measure Υ) (Dom Sk : Set ((Sq n → ℝ) × Υ)) (Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ)
    (τ : ℝ → (Sq n → ℝ) × Υ → ℝ) (DomC : Υ → Set (Sq n → ℂ)) : Prop where
  /-- The form bound on the complex domain. -/
  form : ∀ Y, ∀ Z ∈ DomC Y, FormLe M d n Z (1 / 2)
  /-- The flow stays in the complex domain. -/
  stay : ∀ w ∈ Dom, ∀ t : ℝ, |t| ≤ u ^ (-C) → cvec (Φ t w) ∈ DomC w.2
  /-- The additional test is measurable. -/
  meas_test : MeasurableSet Sk
  /-- The additional test fails with probability `O(exp (-a u))`, `a = 100 (a₀ + 100)`. -/
  test_prob : ((stdGauss (Sq n)).prod μ) Skᶜ ≤ ENNReal.ofReal (Cp * Real.exp (-(accA a₀ * u)))
  /-- The time change (29.7) [eq:P32]. -/
  time_eq : ∀ w ∈ Dom, ∀ y : ℝ, |y| ≤ u ^ (-(2 * C)) →
    1 + y * (chartPencil M d n w.1)⁻¹ o o ≠ 0 ∧
    ∫ t in (0 : ℝ)..τ y w, pathC (fun s => (chartPencil M d n (Φ s w))⁻¹ o o) t ^ 2 =
      y / (1 + y * (chartPencil M d n w.1)⁻¹ o o)
  /-- `S` and `v` along the flow, from any time `s`. -/
  response : ∀ w ∈ Dom ∩ Sk, ∀ s t : ℝ, |s| ≤ u ^ (-C) → |s + t| ≤ u ^ (-C) →
    let A := fun r => chartPencil M d n (Φ r w)
    let c := pathC fun r => (A (s + r))⁻¹ o o
    let v := schurV (bdry ℝ n) (A s) o
    OpLe (schurS (bdry ℝ n) (A (s + t)) - (schurS (bdry ℝ n) (A s) -
        (∫ r in (0 : ℝ)..t, c r ^ 2) • vecMulVec v v)) (Real.exp (-(a₀ * u))) ∧
      vlen (schurV (bdry ℝ n) (A (s + t)) o - c t • v) ≤ Real.exp (-(a₀ * u))
  /-- (29.9) [eq:P34], with both inverses genuine. -/
  exterior : ∀ w ∈ Dom ∩ Sk, ∀ y : ℝ, |y| ≤ u ^ (-(2 * C)) →
    IsUnit (chartPencil M d n (Φ (τ y w) w)).det ∧
    IsUnit (chartPencil M d n w.1 + y • pointProj ℝ o).det ∧
    OpLe (schurS (bdry ℝ n) (chartPencil M d n (Φ (τ y w) w)) -
      schurS (bdry ℝ n) (chartPencil M d n w.1 + y • pointProj ℝ o)) (Real.exp (-(a₀ * u)))

/-! ### One-dimensional tails and the shift of the Gaussian law -/

private lemma interface_gauss (c : ℝ) :
    ProbabilityTheory.gaussianReal c 1 = (ProbabilityTheory.gaussianReal 0 1).withDensity
      fun x => ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2)) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero c one_ne_zero,
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (ProbabilityTheory.measurable_gaussianPDF 0 1) (by fun_prop)]
  congr 1
  funext x
  rw [Pi.mul_apply, ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDF,
    ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  ring

private lemma interface_shift {n : ℕ} (o : Sq n) (c : ℝ) :
    (stdGauss (Sq n)).map (fun X => X + Pi.single o c) =
      (stdGauss (Sq n)).withDensity
        fun X => ENNReal.ofReal (Real.exp (c * X o - c ^ 2 / 2)) := by
  have : ∀ i : Sq n, SigmaFinite ((ProbabilityTheory.gaussianReal 0 1).map
      (fun x => x + (Pi.single o c : Sq n → ℝ) i)) := fun i => by
    rw [ProbabilityTheory.gaussianReal_map_add_const]; infer_instance
  have h1 : (fun X : Sq n → ℝ => X + Pi.single o c) =
      fun X i => X i + (Pi.single o c : Sq n → ℝ) i := rfl
  rw [h1]
  unfold stdGauss
  rw [Measure.pi_map_pi (f := fun (i : Sq n) x => x + (Pi.single o c : Sq n → ℝ) i)
    (fun i => by fun_prop)]
  simp only [ProbabilityTheory.gaussianReal_map_add_const, zero_add]
  refine Measure.pi_eq fun S hS => ?_
  have hf : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2)) := by fun_prop
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), Measure.restrict_pi_pi,
    ← lintegral_map hf (measurable_pi_apply o),
    show (fun a : Sq n → ℝ => a o) = Function.eval o from rfl, Measure.pi_map_eval,
    lintegral_smul_measure, ← withDensity_apply _ (hS o), ← interface_gauss,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ o), Pi.single_eq_same, smul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), Measure.restrict_apply_univ]

/-! ### The central coordinate along the translation, §29.3 [sub:map-3] -/

/-- The Gaussian law under the translation of the central coordinate, end of §29.3 [sub:map-3];
no condition on `M`. -/
theorem literal_density {n : ℕ} (o : Sq n) (M y : ℝ) {A : Set (Sq n → ℝ)} (hA : MeasurableSet A) :
    stdGauss (Sq n) ((fun X => X - Pi.single o (Real.sqrt M * y)) '' A) =
      ∫⁻ X in A, ENNReal.ofReal (Real.exp (Real.sqrt M * y * X o - (Real.sqrt M * y) ^ 2 / 2))
        ∂stdGauss (Sq n) := by
  have h : (fun X => X - Pi.single o (Real.sqrt M * y)) '' A =
      (fun Z => Z + Pi.single o (Real.sqrt M * y)) ⁻¹' A :=
    congrFun (Set.image_eq_preimage_of_inverse (fun X => sub_add_cancel X _)
      (fun X => add_sub_cancel_right X _)) A
  rw [h, ← Measure.map_apply (measurable_add_const _) hA, interface_shift, withDensity_apply _ hA]

end AndersonEdge.Chart
