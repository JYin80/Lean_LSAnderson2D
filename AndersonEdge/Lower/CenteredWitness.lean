module

public import AndersonEdge.Lower.CenteredTruncation
public import AndersonEdge.Lower.Augment

/-!
# The determinant comparison (§40)

(40.2) [eq:D13] with explicit rates: `e^{R/100}` for `e^{o(R)}`. The premises are collected in the
record `DetHyp`; its fields name the estimates of §§34, 38, 41 and 43 that give them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator
open Anderson2D.TwoGauss

noncomputable section

namespace AndersonEdge.Lower

/-- The hypotheses of (40.2) [eq:D13] at a fixed base point: `n` varied sites, `r₀` added
coordinates, lists `D` with frames `U_D` of `k` columns, the real shifts `d = Pd_S + ξ` on the
varied sites, the weights `w`, the real scalar `g`, and a smallness constant `ε`. -/
structure DetHyp {n r₀ m k : ℕ} (ε R : ℝ) (Cp : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ)
    (Bp : Matrix (Fin m) (Fin (n + r₀)) ℂ) (𝒟 : Finset (Finset (Fin n)))
    (U : Finset (Fin n) → Matrix (Fin n) (Fin k) ℂ) (d : Fin n → ℝ) (σ a : ℝ) (w : Fin n → ℝ)
    (g H ℓ : ℝ) : Prop where
  /-- The dimension of a list is at most the number of varied sites. -/
  dim_le : k ≤ n
  /-- The rank of the unmarked corrections and the forcing is `o(k)`, §31.4. -/
  added_le : 300 * r₀ ≤ k
  /-- The scale of the first perturbation, (39.3) [eq:D10]. -/
  dev_pos : 0 < σ
  /-- `σ ≤ a`. -/
  dev_le : σ ≤ a
  /-- `a ≤ 2σ`. -/
  dev_ge : a ≤ 2 * σ
  /-- `log n = o(R)`. -/
  sites : Real.log n ≤ ε * R
  /-- (40.1) [eq:D12], the entries: (34.1) [eq:L15] and the Ward identity. -/
  entries : Real.posLog (‖Cp‖ + ‖Bp‖) ≤ ε * R
  /-- The number of lists, §40. -/
  lists : Real.log 𝒟.card ≤ ε * k * R
  /-- The frames are orthonormal and supported in the lists. -/
  frames : ∀ D ∈ 𝒟, IsFrame (U D) D
  /-- The weights dominate the shifts, §40.1. -/
  shift_le : ∀ i, |d i| + a ≤ w i
  /-- The weights have logarithm `o(R)`. -/
  weights : Real.posLog (‖rdiag w‖ + ‖rdiag w⁻¹‖) ≤ ε * R
  /-- (30.4) [eq:D5]: `J₀(1 + 𝓗) = o(kR)`. -/
  volume : (H + 1) * centeredQ σ w g ≤ ε * k * R
  /-- The loss of the Gram bound is nonnegative. -/
  loss_nonneg : 0 ≤ ℓ
  /-- (40.1) [eq:D12], the Gram bound: (43.1) [eq:L43]. -/
  gram : ∀ D ∈ 𝒟, Real.exp (-ℓ) ≤ sv (coreB Bp * U D) (k - 1)
  /-- (30.5) [eq:D6]: the logarithmic costs per column times `J₀` are `o(R)`. -/
  column : (1 + Real.posLog (‖coreB Bp‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖)) + ℓ) * centeredQ σ w g ≤ ε * R
  /-- (38.2) [eq:D11] at the realization. -/
  budget : CenteredBudget k (coreC Cp) w g H

/-- The event of (40.2) [eq:D13]: some `η`, some `f` on the added coordinates and some list `D`
satisfy the three conditions; the random shifts are zero on the added coordinates. -/
def centeredWitness {n r₀ m : ℕ} (R : ℝ) (Cp : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ)
    (Bp : Matrix (Fin m) (Fin (n + r₀)) ℂ) (𝒟 : Finset (Finset (Fin n))) (d : Fin n → ℝ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | (padVec r₀ p.1, padVec r₀ p.2) ∈
    witnessSet R Cp Bp (padLists r₀ 𝒟) (padVec r₀ d) (addedSpace n r₀)}

/-- The law of `(X^{(1)}, X^{(2)})`: independent coordinates, uniform on `[−a, a]` and Gaussian of
deviation `e^{−20R}`, (39.3) [eq:D10] and §40. -/
def centeredLaw (n : ℕ) (a R : ℝ) : Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (Measure.pi fun _ : Fin n => intervalLaw a).prod
    (Measure.pi fun _ : Fin n => gaussianReal 0 (Real.exp (-(40 * R))).toNNReal)

/-! ### The padded shifts -/

/-- A padded shift on the varied sites. -/
private theorem centeredWitness_padVec_left {n : ℕ} (r₀ : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    padVec r₀ x (Fin.castAdd r₀ i) = x i :=
  Fin.append_left _ _ _

/-- A padded shift vanishes on the added coordinates. -/
private theorem centeredWitness_padVec_right {n : ℕ} (r₀ : ℕ) (x : Fin n → ℝ) (j : Fin r₀) :
    padVec r₀ x (Fin.natAdd n j) = 0 :=
  Fin.append_right _ _ _

/-- The extension by zero is continuous. -/
private theorem centeredWitness_continuous_padVec (n r₀ : ℕ) :
    Continuous (padVec r₀ : (Fin n → ℝ) → Fin (n + r₀) → ℝ) := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [centeredWitness_padVec_left]
    exact continuous_apply i
  · simp only [centeredWitness_padVec_right]
    exact continuous_const

/-- The event of (40.2) [eq:D13] is closed. -/
private theorem centeredWitness_isClosed {n r₀ m : ℕ} (R : ℝ)
    (Cp : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ) (Bp : Matrix (Fin m) (Fin (n + r₀)) ℂ)
    (𝒟 : Finset (Finset (Fin n))) (d : Fin n → ℝ) :
    IsClosed (centeredWitness R Cp Bp 𝒟 d) :=
  (witnessSet_isClosed R Cp Bp (padLists r₀ 𝒟) (padVec r₀ d) (addedSpace n r₀)).preimage
    (((centeredWitness_continuous_padVec n r₀).comp continuous_fst).prodMk
      ((centeredWitness_continuous_padVec n r₀).comp continuous_snd))

/-- A matrix with a diagonal factor, applied to a padded shift, uses the first `n` columns only. -/
private theorem centeredWitness_apply_pad {n r₀ m : ℕ} (M : Matrix (Fin m) (Fin (n + r₀)) ℂ)
    (ω : Fin (n + r₀) → ℂ) (z : Fin n → ℝ) :
    toEuclideanLin (M * diagonal ω) (WithLp.toLp 2 fun i => (padVec r₀ z i : ℂ)) =
      toEuclideanLin (coreB M * (1 : Matrix (Fin n) (Fin n) ℂ) *
        diagonal fun i => ω (Fin.castAdd r₀ i)) (WithLp.toLp 2 fun i => (z i : ℂ)) := by
  rw [Matrix.mul_one]
  ext l
  simp [toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.mul_diagonal,
    centeredWitness_padVec_left, centeredWitness_padVec_right, coreB]

/-! ### The second integration -/

/-- `3e^{R/100}/e^{−40R} ≤ e^{41R}` for `R ≥ 600`, the base of the numbers of net points. -/
private theorem centeredWitness_net_base {R : ℝ} (hR : 600 ≤ R) :
    3 * Real.exp (R / 100) / Real.exp (-(40 * R)) ≤ Real.exp (41 * R) := by
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- The two nets cost at most `e^{kR}`: their dimensions are at most `k/300`. -/
private theorem centeredWitness_nets {R x y : ℝ} {k a b : ℕ} (hR : 600 ≤ R) (ha : 300 * a ≤ k)
    (hb : 300 * b < k) (hy0 : 0 ≤ y)
    (hx : x ≤ (3 * Real.exp (R / 100) / Real.exp (-(40 * R))) ^ (2 * a))
    (hy : y ≤ (3 * Real.exp (R / 100) / Real.exp (-(40 * R))) ^ (2 * b)) :
    x * y * Real.exp (-(4 * k * R)) ≤ Real.exp (-(3 * k * R)) := by
  have hb0 : 0 ≤ 3 * Real.exp (R / 100) / Real.exp (-(40 * R)) := by positivity
  have hpow : ∀ j : ℕ, (3 * Real.exp (R / 100) / Real.exp (-(40 * R))) ^ j ≤
      Real.exp (j * (41 * R)) := fun j => by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hb0 (centeredWitness_net_base hR) j
  have hab : (300 : ℝ) * (a + b) ≤ 2 * k := by
    exact_mod_cast (show 300 * (a + b) ≤ 2 * k by omega)
  have hxy : x * y ≤ Real.exp (k * R) := by
    refine (mul_le_mul (hx.trans (hpow _)) (hy.trans (hpow _)) hy0 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h := mul_le_mul_of_nonneg_right hab (by linarith : 0 ≤ R)
    have hk : 0 ≤ (k : ℝ) * R := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    push_cast
    linarith
  refine (mul_le_mul_of_nonneg_right hxy (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- The second integration of §40.2: for a first perturbation with a truncated inverse on the
augmented space, the section of the event has probability at most `2ne^{−(Rn)²/2} + e^{−3kR}`. -/
theorem augmented_section_le {n r₀ m k : ℕ} (R ε σ : ℝ)
    (Cp : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ) (Bp : Matrix (Fin m) (Fin (n + r₀)) ℂ)
    (𝒟 : Finset (Finset (Fin n))) (d x : Fin n → ℝ) (hR : 600 ≤ R) (hk : 9 ≤ k) (hkn : k ≤ n)
    (hr : 300 * r₀ ≤ k) (hε : 0 < ε) (hε' : ε ≤ 1 / 1000000) (h1 : Real.log (n + r₀ : ℕ) ≤ ε * R)
    (h1' : Real.posLog (‖Cp‖ + ‖Bp‖) ≤ ε * R) (h2 : Real.log 𝒟.card ≤ ε * k * R)
    (hx : TruncGood k R σ Cp Bp (padLists r₀ 𝒟) (padVec r₀ d) (padVec r₀ x)) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 (Real.exp (-(40 * R))).toNNReal)
        {z | (x, z) ∈ centeredWitness R Cp Bp 𝒟 d} ≤
      ENNReal.ofReal (2 * n * Real.exp (-((R * n) ^ 2 / 2)) + Real.exp (-(3 * k * R))) := by
  classical
  obtain ⟨-, J, hJ, hJh, hJi, hker, hsv⟩ := hx
  have hδr : Real.exp (-(40 * R)) ≤ Real.exp (R / 100) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨Nf, hNfc, hNf⟩ := exists_subspace_net (addedSpace n r₀) (Real.exp (R / 100))
    (Real.exp (-(40 * R))) (Real.exp_pos _) hδr
  obtain ⟨Nv, hNvc, hNv⟩ := exists_subspace_net
    (LinearMap.ker (toEuclideanLin (J * (1 + rdiag (padVec r₀ d + padVec r₀ x) * Cp))))
    (Real.exp (R / 100)) (Real.exp (-(40 * R))) (Real.exp_pos _) hδr
  rw [finrank_addedSpace] at hNfc
  set ν := Measure.pi fun _ : Fin n => gaussianReal 0 (Real.exp (-(40 * R))).toNNReal with hν
  -- the small ball of one pair of net points, in the variables on the varied sites
  set ω : EuclideanSpace ℂ (Fin (n + r₀)) → EuclideanSpace ℂ (Fin (n + r₀)) → Fin (n + r₀) → ℂ :=
    fun f v i => toEuclideanLin Cp (toEuclideanLin J f + v) i with hω
  set T : EuclideanSpace ℂ (Fin (n + r₀)) → EuclideanSpace ℂ (Fin (n + r₀)) → Set (Fin n → ℝ) :=
    fun f v => {z | (∃ D ∈ 𝒟, ∀ i ∈ D, Real.exp (-R) / 2 ≤ ‖ω f v (Fin.castAdd r₀ i)‖) ∧
      ‖toEuclideanLin Bp (toEuclideanLin J f + v) -
          toEuclideanLin (coreB (Bp * J) * (1 : Matrix (Fin n) (Fin n) ℂ) *
            diagonal fun i => ω f v (Fin.castAdd r₀ i)) (WithLp.toLp 2 fun i => (z i : ℂ))‖ ≤
        Real.exp (-(34 * R))} with hT
  have hTle : ∀ f v, ν (T f v) ≤ ENNReal.ofReal (Real.exp (-(4 * k * R))) := by
    intro f v
    by_cases h : ∃ D ∈ 𝒟, ∀ i ∈ D, Real.exp (-R) / 2 ≤ ‖ω f v (Fin.castAdd r₀ i)‖
    · obtain ⟨D, hD, hωD⟩ := h
      have hs := hsv _ (Finset.mem_image_of_mem _ hD)
      rw [sv_padList] at hs
      refine (measure_mono fun z hz => ?_).trans
        (smallBall_net_point R k (coreB (Bp * J)) 1 D (fun i => ω f v (Fin.castAdd r₀ i))
          (toEuclideanLin Bp (toEuclideanLin J f + v)) hR hk (by rwa [Matrix.mul_one]) hωD)
      exact hz.2
    · have he : T f v = ∅ := Set.eq_empty_of_forall_notMem fun z hz => h hz.1
      rw [he, measure_empty]
      exact bot_le
  -- the cutoff of the second perturbation
  have htail := coord_tail n (Real.exp (-(20 * R))) (R * n) (Real.exp_pos _) (by positivity)
  have hsq : Real.exp (-(20 * R)) ^ 2 = Real.exp (-(40 * R)) := by
    rw [← Real.exp_natCast_mul]
    exact congrArg Real.exp (by push_cast; ring)
  rw [hsq] at htail
  have hcover : {z | (x, z) ∈ centeredWitness R Cp Bp 𝒟 d} ⊆
      {z | ¬ ∀ i, |z i| ≤ Real.exp (-(20 * R)) * (R * n)} ∪ ⋃ f ∈ Nf, ⋃ v ∈ Nv, T f v := by
    intro z hz
    by_cases hcut : ∀ i, |z i| ≤ Real.exp (-(20 * R)) * (R * n)
    · right
      have hcut' : ∀ i, |padVec r₀ z i| ≤ Real.exp (-(20 * R)) * (R * (n + r₀ : ℕ)) := by
        intro i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · rw [centeredWitness_padVec_left]
          refine (hcut i).trans ?_
          have : (n : ℝ) ≤ (n + r₀ : ℕ) := by exact_mod_cast Nat.le_add_right n r₀
          gcongr
        · rw [centeredWitness_padVec_right, abs_zero]
          positivity
      obtain ⟨f, hf, v, hv, D', hD', hmin, hres⟩ :=
        witness_net_reduction R ε Cp Bp (padLists r₀ 𝒟) (padVec r₀ d) (addedSpace n r₀) J Nf Nv
          (padVec r₀ x) (padVec r₀ z) hR hε hε' h1 h1' hJ hJh hJi hcut' hNf hNv hz
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hD'
      rw [centeredWitness_apply_pad] at hres
      simp only [Set.mem_iUnion]
      exact ⟨f, hf, v, hv, ⟨D, hD, fun i hi =>
        hmin _ (Finset.mem_map_of_mem (Fin.castAddEmb r₀) hi)⟩, hres⟩
    · exact Or.inl hcut
  have hunion : ν (⋃ f ∈ Nf, ⋃ v ∈ Nv, T f v) ≤ ENNReal.ofReal (Real.exp (-(3 * k * R))) := by
    calc ν (⋃ f ∈ Nf, ⋃ v ∈ Nv, T f v) ≤ ∑ f ∈ Nf, ∑ v ∈ Nv, ν (T f v) :=
          (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun f _ => measure_biUnion_finset_le _ _)
      _ ≤ ∑ _f ∈ Nf, ∑ _v ∈ Nv, ENNReal.ofReal (Real.exp (-(4 * k * R))) :=
          Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun v _ => hTle f v
      _ = ENNReal.ofReal ((Nf.card : ℝ) * Nv.card * Real.exp (-(4 * k * R))) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal
          (centeredWitness_nets hR hr hker (Nat.cast_nonneg _) hNfc hNvc)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add htail hunion))

/-! ### The two integrations together -/

/-- Under the uniform law on `[−a, a]` every coordinate has modulus at most `a`, almost surely. -/
private theorem centeredWitness_interval_null (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (Measure.pi fun _ : Fin n => intervalLaw a) {x | ∃ i, a < |x i|} = 0 := by
  have := (halfMoment_interval ha).1
  have h1 : intervalLaw a {y | a < |y|} = 0 := by
    have hm : MeasurableSet {y : ℝ | a < |y|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    have he : {y : ℝ | a < |y|} ∩ Set.Icc (-a) a = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy => absurd (abs_le.2 hy.2) (not_le.2 hy.1)
    rw [intervalLaw, _root_.smul_apply, Measure.restrict_apply hm, he, measure_empty, smul_zero]
  have h2 : {x : Fin n → ℝ | ∃ i, a < |x i|} = ⋃ i, Function.eval i ⁻¹' {y : ℝ | a < |y|} := by
    ext x
    simp
  rw [h2]
  exact measure_iUnion_null fun i => Measure.pi_eval_preimage_null _ h1

/-- `x ≤ e^s` if `log⁺ x ≤ s`. -/
private theorem centeredWitness_le_exp {x s : ℝ} (h : Real.posLog x ≤ s) : x ≤ Real.exp s := by
  rcases le_or_gt x 0 with h0 | h0
  · exact h0.trans (Real.exp_pos _).le
  · rw [← Real.log_le_iff_le_exp h0]
    exact (le_max_right _ _).trans h

/-- The sum of the three exceptional probabilities: with `0 < c ≤ 1`, `cR ≥ 3`, `R ≥ 600` and
`9 ≤ k ≤ n` it is at most `e^{−ckR/2}`. -/
private theorem centeredWitness_sum {R c s : ℝ} {k n : ℕ} (hR : 600 ≤ R) (hk : 9 ≤ k)
    (hkn : k ≤ n) (hc1 : c ≤ 1) (hcR : 3 ≤ c * R) (hs : c * k * R ≤ s) :
    Real.exp (-s) + (2 * n * Real.exp (-((R * n) ^ 2 / 2)) + Real.exp (-(3 * k * R))) ≤
      Real.exp (-(c / 2 * k * R)) := by
  have hk' : (9 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hkR : 0 ≤ (k : ℝ) * R := by positivity
  have hy1 : c * k * R ≤ k * R := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left hkR hc1
  have hy27 : 27 ≤ c * k * R := by
    have h := mul_le_mul hk' hcR (by norm_num) (Nat.cast_nonneg k)
    linarith
  have hyn : c * k * R ≤ R * n :=
    hy1.trans (by rw [mul_comm R]; exact mul_le_mul_of_nonneg_right hkn' (by linarith))
  set y := c * k * R with hy
  have hE1 : Real.exp (-s) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
  have hE3 : Real.exp (-(3 * k * R)) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
  have hE2 : 2 * n * Real.exp (-((R * n) ^ 2 / 2)) ≤ Real.exp (-y) := by
    have h2n : (2 * n : ℝ) ≤ Real.exp (2 * n) := by linarith [Real.add_one_le_exp (2 * n : ℝ)]
    have h600 : 600 * (n : ℝ) ≤ R * n := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg n)
    refine (mul_le_mul_of_nonneg_right h2n (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hsq : 4 * (R * n) ≤ (R * n) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h3 : 3 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have hsplit : Real.exp (-(c / 2 * k * R)) = Real.exp (y / 2) * Real.exp (-y) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by rw [hy]; ring)
  rw [hsplit]
  linarith [mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-y)).le]

/-- The rate `R' = R/(1 + 3ε)` of the truncation on the varied sites: `R ≤ 2R'`, and the norm of
the truncated inverse on the augmented space is at most `e^R`. -/
private theorem centeredWitness_rate {ε R w₀ b : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2000000)
    (hR : 0 ≤ R) (hεR : 2 ≤ ε * R) (hw0 : 0 ≤ w₀) (hw : w₀ ≤ Real.exp (ε * R))
    (hb : b ≤ Real.exp (ε * R)) :
    R ≤ 2 * (R / (1 + 3 * ε)) ∧ R / (1 + 3 * ε) ≤ R ∧
      Real.exp (R / (1 + 3 * ε)) * (1 + w₀ * b) + 1 ≤ Real.exp R := by
  have h1 : 0 < 1 + 3 * ε := by linarith
  set r := R / (1 + 3 * ε) with hr
  have hRr : R = r + 3 * (ε * r) := by
    have h : r * (1 + 3 * ε) = R := div_mul_cancel₀ _ h1.ne'
    linarith
  have hr0 : 0 ≤ r := div_nonneg hR h1.le
  have hεr : 0 ≤ ε * r := mul_nonneg hε.le hr0
  have hεr' : ε * r ≤ 1 / 2000000 * r := mul_le_mul_of_nonneg_right hε' hr0
  have hεεr : ε * (ε * r) ≤ 1 / 2000000 * (ε * r) := mul_le_mul_of_nonneg_right hε' hεr
  have hεR' : ε * R = ε * r + 3 * (ε * (ε * r)) := by
    linear_combination ε * hRr
  refine ⟨by linarith, by linarith, ?_⟩
  have h3 : 3 ≤ Real.exp (9 / 5) := by
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by norm_num))
    norm_num
  have hX : 1 ≤ Real.exp (2 * (ε * R)) := Real.one_le_exp (by linarith)
  have hP : w₀ * b ≤ Real.exp (2 * (ε * R)) := by
    refine (mul_le_mul_of_nonneg_left hb hw0).trans
      ((mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add, two_mul]
  have hY : 1 ≤ Real.exp r * Real.exp (2 * (ε * R)) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp hr0) hX
  calc Real.exp r * (1 + w₀ * b) + 1
      ≤ Real.exp r * (2 * Real.exp (2 * (ε * R))) + Real.exp r * Real.exp (2 * (ε * R)) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le) hY
    _ = 3 * (Real.exp r * Real.exp (2 * (ε * R))) := by ring
    _ ≤ Real.exp (9 / 5) * (Real.exp r * Real.exp (2 * (ε * R))) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = Real.exp (9 / 5 + (r + 2 * (ε * R))) := by rw [Real.exp_add, Real.exp_add r]
    _ ≤ Real.exp R := Real.exp_le_exp.2 (by linarith)

/-- (40.2) [eq:D13]: the event has probability at most `e^{−ckR}`, with absolute `c`, `ε`, `R₀`,
`k₀`. -/
theorem centered_frozen : ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ R₀ : ℝ, ∃ k₀ : ℕ,
    ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, k₀ ≤ k → ∀ (n r₀ m : ℕ) (Cp : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ)
      (Bp : Matrix (Fin m) (Fin (n + r₀)) ℂ) (𝒟 : Finset (Finset (Fin n)))
      (U : Finset (Fin n) → Matrix (Fin n) (Fin k) ℂ) (d : Fin n → ℝ) (σ a : ℝ) (w : Fin n → ℝ)
      (g H ℓ : ℝ), DetHyp ε R Cp Bp 𝒟 U d σ a w g H ℓ →
      centeredLaw n a R (centeredWitness R Cp Bp 𝒟 d) ≤
        ENNReal.ofReal (Real.exp (-(c * k * R))) := by
  obtain ⟨cT, hcT, εT, hεT, RT, kT, hT⟩ := centered_truncation
  set ε := min (εT / 2) (1 / 2000000) with hεdef
  set c := min (cT / 2) 1 with hcdef
  have hε : 0 < ε := lt_min (half_pos hεT) (by norm_num)
  have hc : 0 < c := lt_min (half_pos hcT) one_pos
  have hεT2 : 2 * ε ≤ εT := by linarith [min_le_left (εT / 2) (1 / 2000000)]
  have hε6 : ε ≤ 1 / 2000000 := min_le_right _ _
  have hcT2 : 2 * c ≤ cT := by linarith [min_le_left (cT / 2) 1]
  refine ⟨c / 2, half_pos hc, ε, hε, max 1200 (max (2 * RT) (max (2 / ε) (3 / c))), max kT 9, ?_⟩
  intro R hR k hk n r₀ m Cp Bp 𝒟 U d σ a w g H ℓ h
  simp only [max_le_iff] at hR hk
  obtain ⟨hR12, hRT, hRε, hRc⟩ := hR
  obtain ⟨hkT, hk9⟩ := hk
  have hεR : 2 ≤ ε * R := by
    rw [div_le_iff₀ hε] at hRε
    linarith
  have hcR : 3 ≤ c * R := by
    rw [div_le_iff₀ hc] at hRc
    linarith
  have ha : 0 < a := h.dev_pos.trans_le h.dev_le
  have hprob := (halfMoment_interval ha).1
  -- the weights bound the shifts almost surely
  have hwn : ∀ i, w i ≤ ‖rdiag w‖ := fun i => by
    rw [rdiag, l2_opNorm_diagonal]
    have h1 := norm_le_pi_norm (fun i => (w i : ℂ)) i
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have hW : ‖rdiag w‖ ≤ Real.exp (ε * R) :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (centeredWitness_le_exp h.weights)
  have hC : ‖Cp‖ ≤ Real.exp (ε * R) :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (centeredWitness_le_exp h.entries)
  obtain ⟨hR2, hRR, hJ⟩ :=
    centeredWitness_rate hε hε6 (by linarith) hεR (norm_nonneg (rdiag w)) hW hC
  set R' := R / (1 + 3 * ε) with hR'
  have hR'0 : 0 ≤ R' := by linarith
  -- the first integration at the rate `R'`
  have hm1 : ε * R ≤ εT * R' := by
    have h1 := mul_le_mul_of_nonneg_left hR2 hε.le
    have h2 := mul_le_mul_of_nonneg_right hεT2 hR'0
    linarith
  have hm2 : ε * k * R ≤ εT * k * R' := by
    have h1 := mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg (α := ℝ) k)
    linarith
  have hbad := hT R' (by linarith) k hkT n h.dim_le m (coreC Cp) (coreB Bp) 𝒟 U d σ a w g H ℓ
    h.dev_pos h.dev_le h.dev_ge (h.lists.trans hm2) h.frames h.shift_le (h.weights.trans hm1)
    (h.volume.trans hm2) h.loss_nonneg h.gram (h.column.trans hm1) h.budget
  set μ := Measure.pi fun _ : Fin n => intervalLaw a with hμ
  set ν := Measure.pi fun _ : Fin n => gaussianReal 0 (Real.exp (-(40 * R))).toNNReal with hν
  -- the second integration, for a good first perturbation
  have hsites : Real.log (n + r₀ : ℕ) ≤ 2 * ε * R := by
    have hrk := h.added_le
    have hkn := h.dim_le
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h2n : ((n + r₀ : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast (show n + r₀ ≤ 2 * n by omega)
    have h1 : Real.log (n + r₀ : ℕ) ≤ Real.log (2 * n) :=
      Real.log_le_log (by exact_mod_cast (show 0 < n + r₀ by omega)) h2n
    rw [Real.log_mul two_ne_zero hn0.ne'] at h1
    linarith [h.sites, Real.log_two_lt_d9]
  set b := 2 * n * Real.exp (-((R * n) ^ 2 / 2)) + Real.exp (-(3 * k * R)) with hb
  have hsec : ∀ x : Fin n → ℝ, TruncGood k R' σ (coreC Cp) (coreB Bp) 𝒟 d x → (∀ i, |x i| ≤ a) →
      ν (Prod.mk x ⁻¹' centeredWitness R Cp Bp 𝒟 d) ≤ ENNReal.ofReal b := by
    intro x hx hxa
    have hv : ∀ i, |d i + x i| ≤ ‖rdiag w‖ := fun i =>
      (abs_add_le _ _).trans (by linarith [hxa i, h.shift_le i, hwn i])
    refine augmented_section_le R (2 * ε) σ Cp Bp 𝒟 d x (by linarith) hk9 h.dim_le h.added_le
      (by linarith) (by linarith) hsites (h.entries.trans (by linarith)) (h.lists.trans ?_)
      (truncGood_augment Cp Bp 𝒟 d x h.dev_pos.le hR'0 hRR hv hJ hx)
    have h1 : 0 ≤ ε * k * R := mul_nonneg (mul_nonneg hε.le (Nat.cast_nonneg _)) (by linarith)
    linarith
  -- the exceptional set of the first perturbation
  set S := {x : Fin n → ℝ | ¬ TruncGood k R' σ (coreC Cp) (coreB Bp) 𝒟 d x} ∪
    {x | ∃ i, a < |x i|} with hS
  set M := toMeasurable μ S with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hμM : μ M ≤ ENNReal.ofReal (Real.exp (-(cT * k * R'))) := by
    rw [hM, measure_toMeasurable]
    refine (measure_union_le _ _).trans ?_
    rw [centeredWitness_interval_null n ha, add_zero]
    exact hbad
  have hpt : ∀ x, ν (Prod.mk x ⁻¹' centeredWitness R Cp Bp 𝒟 d) ≤
      M.indicator 1 x + ENNReal.ofReal b := by
    intro x
    by_cases hx : x ∈ M
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact prob_le_one.trans le_self_add
    · have hxS : x ∉ S := fun h => hx (subset_toMeasurable μ S h)
      rw [hS, Set.mem_union, not_or] at hxS
      exact (hsec x (not_not.1 hxS.1) fun i => not_lt.1 fun hi => hxS.2 ⟨i, hi⟩).trans
        le_add_self
  have hcs : c * k * R ≤ cT * k * R' := by
    have h1 := mul_le_mul_of_nonneg_left hR2 hc.le
    have h2 := mul_le_mul_of_nonneg_right hcT2 hR'0
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (by linarith : _ ≤ cT * R'))
      (Nat.cast_nonneg (α := ℝ) k)
    linarith
  calc centeredLaw n a R (centeredWitness R Cp Bp 𝒟 d)
      = ∫⁻ x, ν (Prod.mk x ⁻¹' centeredWitness R Cp Bp 𝒟 d) ∂μ :=
        Measure.prod_apply (centeredWitness_isClosed R Cp Bp 𝒟 d).measurableSet
    _ ≤ ∫⁻ x, (M.indicator 1 x + ENNReal.ofReal b) ∂μ := lintegral_mono hpt
    _ = μ M + ENNReal.ofReal b := by
        rw [lintegral_add_left (measurable_one.indicator hMm), lintegral_indicator_one hMm,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (Real.exp (-(cT * k * R'))) + ENNReal.ofReal b := add_le_add_left hμM _
    _ = ENNReal.ofReal (Real.exp (-(cT * k * R')) + b) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        (centeredWitness_sum (by linarith) hk9 h.dim_le (min_le_right _ _) hcR hcs)

end AndersonEdge.Lower
