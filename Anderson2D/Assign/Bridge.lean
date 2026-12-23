module

public import Anderson2D.Assign.Defs

/-!
# The endpoint and the bridge of a stage

The endpoint of a stage in the grid law, and the law of a square glued from shared and private
draws, §27.3.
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

/-- The step variances of a grid are positive for a positive scale. -/
private theorem bridge_stepVar_pos (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (i : Fin n) :
    0 < g.stepVar γ i := by
  have h : g.time i.castSucc < g.time i.succ := g.strictMono i.castSucc_lt_succ
  unfold GridNodes.stepVar remVar
  exact sub_pos.2 (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg h)) hγ)

/-- The standardized endpoint of a stage of positive variance is the linear combination of the
draws with a coefficient vector `e` of unit length, and the replacement of the endpoint moves the
draws along `e`. -/
private theorem bridge_coeff (ι : Type) (F : Fr n) (j : ℕ) (hv : 0 < F.var j) (hp : 0 < F.𝔪) :
    ∃ e : Fin n → ℝ, ∑ i, e i ^ 2 = 1 ∧
      (∀ (G : Fin n → ι → ℝ) (x : ι), F.stEnd j G x = ∑ i, e i * G i x) ∧
      ∀ (G : Fin n → ι → ℝ) (z : ι → ℝ) (i : Fin n) (x : ι),
        F.stSet j G z i x = G i x + e i * (z x - F.stEnd j G x) := by
  refine ⟨fun i => if F.lo j ≤ i ∧ (i : ℕ) < F.k j then
    Real.sqrt (F.g.stepVar (1 / F.𝔪) i) / Real.sqrt (F.var j) else 0, ?_, fun G x => ?_,
    fun G z i x => ?_⟩
  · have h : ∀ i : Fin n, (if F.lo j ≤ i ∧ (i : ℕ) < F.k j then
          Real.sqrt (F.g.stepVar (1 / F.𝔪) i) / Real.sqrt (F.var j) else 0) ^ 2 =
        (if F.lo j ≤ i ∧ (i : ℕ) < F.k j then F.g.stepVar (1 / F.𝔪) i else 0) / F.var j := by
      intro i
      split_ifs
      · rw [div_pow, Real.sq_sqrt (bridge_stepVar_pos _ (one_div_pos.2 hp) _).le,
          Real.sq_sqrt hv.le]
      · simp
    simp_rw [h, ← Finset.sum_div]
    exact div_self hv.ne'
  · unfold Fr.stEnd
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    split_ifs
    · rw [div_mul_eq_mul_div]
    · simp
  · unfold Fr.stSet
    dsimp only
    split_ifs
    · rfl
    · simp

/-- The endpoint after the replacement is the new vector. -/
private theorem bridge_end {ι : Type} (F : Fr n) (j : ℕ) {e : Fin n → ℝ}
    (h1 : ∑ i, e i ^ 2 = 1)
    (hE : ∀ (G : Fin n → ι → ℝ) (x : ι), F.stEnd j G x = ∑ i, e i * G i x)
    (hS : ∀ (G : Fin n → ι → ℝ) (z : ι → ℝ) (i : Fin n) (x : ι),
      F.stSet j G z i x = G i x + e i * (z x - F.stEnd j G x))
    (G : Fin n → ι → ℝ) (z : ι → ℝ) : F.stEnd j (F.stSet j G z) = z := by
  funext x
  have h : ∀ i, e i * F.stSet j G z i x =
      e i * G i x + e i ^ 2 * (z x - F.stEnd j G x) := by
    intro i
    rw [hS]
    ring
  rw [hE, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ← Finset.sum_mul,
    h1, ← hE G x]
  ring

/-- The bridge does not change when the endpoint is replaced. -/
private theorem bridge_reset {ι : Type} (F : Fr n) (j : ℕ) {e : Fin n → ℝ}
    (hend : ∀ (G : Fin n → ι → ℝ) (z : ι → ℝ), F.stEnd j (F.stSet j G z) = z)
    (hS : ∀ (G : Fin n → ι → ℝ) (z : ι → ℝ) (i : Fin n) (x : ι),
      F.stSet j G z i x = G i x + e i * (z x - F.stEnd j G x))
    (G : Fin n → ι → ℝ) (z : ι → ℝ) : F.stSet j (F.stSet j G z) 0 = F.stSet j G 0 := by
  funext i x
  rw [hS, hend, hS, hS G 0]
  simp only [Pi.zero_apply]
  ring

/-- The replacement of the endpoint is a continuous linear map of the draws and the new vector. -/
private theorem bridge_clm {ι : Type} [Finite ι] (F : Fr n) (j : ℕ) {e : Fin n → ℝ}
    (hE : ∀ (G : Fin n → ι → ℝ) (x : ι), F.stEnd j G x = ∑ i, e i * G i x)
    (hS : ∀ (G : Fin n → ι → ℝ) (z : ι → ℝ) (i : Fin n) (x : ι),
      F.stSet j G z i x = G i x + e i * (z x - F.stEnd j G x)) :
    ∃ A : ((Fin n → ι → ℝ) × (ι → ℝ)) →L[ℝ] (Fin n → ι → ℝ), ∀ p, A p = F.stSet j p.1 p.2 := by
  have := Fintype.ofFinite ι
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := fun p => F.stSet j p.1 p.2
      map_add' := fun p q => ?_
      map_smul' := fun c p => ?_ }, fun p => rfl⟩
  · funext i x
    simp only [hS, hE, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · funext i x
    simp only [hS, hE, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.sum_congr rfl fun k _ => mul_left_comm (e k) c (p.1 k x), ← Finset.mul_sum]
    ring

/-- The standard Gaussian law on a finite product is a probability measure. -/
private theorem bridge_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

/-- The characteristic function of the standard Gaussian law on the line. -/
private theorem bridge_char_real (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = Complex.exp (-((L 1 ^ 2 : ℝ) : ℂ) / 2) := by
  have h : (L : ℝ → ℝ) = fun x => L 1 * x := by
    funext x
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [charFunDual_eq_charFun_map_one, h, gaussianReal_map_const_mul, charFun_gaussianReal]
  congr 1
  simp [neg_div]

/-- The characteristic function of the standard Gaussian vector. -/
private theorem bridge_char {ι : Type} [Fintype ι] [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (stdGauss ι) L =
      Complex.exp (-((∑ x, L (Pi.single x 1) ^ 2 : ℝ) : ℂ) / 2) := by
  unfold stdGauss
  rw [charFunDual_pi]
  simp_rw [bridge_char_real]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  rfl

/-- The characteristic function of independent standard Gaussian vectors, one for each step. -/
private theorem bridge_char_pi {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : StrongDual ℝ (Fin n → ι → ℝ)) :
    charFunDual (Measure.pi fun _ : Fin n => stdGauss ι) L =
      Complex.exp (-((∑ i, ∑ x, L (Pi.single i (Pi.single x 1)) ^ 2 : ℝ) : ℂ) / 2) := by
  have := bridge_prob ι
  rw [charFunDual_pi]
  simp_rw [bridge_char]
  rw [← Complex.exp_sum]
  congr 1
  rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  rfl

/-- The replacement of the endpoint by an independent standard vector keeps the law. -/
private theorem bridge_mp {ι : Type} [Fintype ι] (F : Fr n) (j : ℕ) {e : Fin n → ℝ}
    (h1 : ∑ i, e i ^ 2 = 1)
    (hE : ∀ (G : Fin n → ι → ℝ) (x : ι), F.stEnd j G x = ∑ i, e i * G i x)
    (hS : ∀ (G : Fin n → ι → ℝ) (z : ι → ℝ) (i : Fin n) (x : ι),
      F.stSet j G z i x = G i x + e i * (z x - F.stEnd j G x)) :
    MeasurePreserving (fun p : (Fin n → ι → ℝ) × (ι → ℝ) => F.stSet j p.1 p.2)
      ((Measure.pi fun _ : Fin n => stdGauss ι).prod (stdGauss ι))
      (Measure.pi fun _ : Fin n => stdGauss ι) := by
  classical
  have := bridge_prob ι
  obtain ⟨A, hA⟩ := bridge_clm F j hE hS
  have hfun : (fun p : (Fin n → ι → ℝ) × (ι → ℝ) => F.stSet j p.1 p.2) = A :=
    funext fun p => (hA p).symm
  rw [hfun]
  refine ⟨A.continuous.measurable, Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  rw [charFunDual_map, charFunDual_prod, bridge_char_pi, bridge_char, bridge_char_pi,
    ← Complex.exp_add]
  congr 1
  rw [← add_div, ← neg_add, ← Complex.ofReal_add]
  congr 3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  -- the images of the coordinate vectors
  have hw : ∀ x : ι, A (0, Pi.single x 1) = fun k => Pi.single x (e k) := by
    intro x
    rw [hA]
    funext k y
    rw [hS, hE]
    by_cases h : y = x
    · subst h
      simp
    · simp [h]
  have hv : ∀ (i : Fin n) (x : ι), A (Pi.single i (Pi.single x 1), 0) =
      Pi.single i (Pi.single x 1) - e i • A (0, Pi.single x 1) := by
    intro i x
    have hs : ∀ y : ι, F.stEnd j (Pi.single i (Pi.single x 1) : Fin n → ι → ℝ) y =
        e i * (Pi.single x 1 : ι → ℝ) y := by
      intro y
      rw [hE, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]
      · intro k _ hk
        rw [Pi.single_eq_of_ne hk, Pi.zero_apply, mul_zero]
      · simp
    rw [hw, hA]
    funext k y
    rw [hS, hs]
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : y = x
    · subst h
      simp only [Pi.single_eq_same]
      ring
    · simp [h]
  have hc : ∀ x : ι, L (A (0, Pi.single x 1)) =
      ∑ k, e k * L (Pi.single k (Pi.single x 1)) := by
    intro x
    have h : A (0, Pi.single x 1) =
        ∑ k, e k • (Pi.single k (Pi.single x 1) : Fin n → ι → ℝ) := by
      rw [hw]
      funext k y
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
        by_cases h : y = x
        · subst h
          simp
        · simp [h]
      · intro k' _ hk
        rw [Pi.smul_apply, Pi.single_eq_of_ne hk.symm, smul_zero, Pi.zero_apply]
      · simp
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  simp_rw [hv, map_sub, map_smul, smul_eq_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∀ i, (L (Pi.single i (Pi.single x 1)) -
        e i * L (A (0, Pi.single x 1))) ^ 2 =
      L (Pi.single i (Pi.single x 1)) ^ 2 -
        2 * L (A (0, Pi.single x 1)) * (e i * L (Pi.single i (Pi.single x 1))) +
        L (A (0, Pi.single x 1)) ^ 2 * e i ^ 2 := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← hc, h1]
  ring

/-- The endpoint and the bridge of a stage in the grid law: replacing the endpoint by an
independent standard vector keeps the law, the new endpoint is that vector, and the endpoint is
independent of the rest. -/
theorem stage_bridge {ι : Type} [Fintype ι] (F : Fr n) (j : ℕ) (hv : 0 < F.var j)
    (hp : 0 < F.𝔪) :
    MeasurePreserving (fun p : (Fin n → ι → ℝ) × (ι → ℝ) => F.stSet j p.1 p.2)
      ((Measure.pi fun _ : Fin n => stdGauss ι).prod (stdGauss ι))
      (Measure.pi fun _ : Fin n => stdGauss ι) ∧
    (∀ (G : Fin n → ι → ℝ) (z : ι → ℝ), F.stEnd j (F.stSet j G z) = z) ∧
    IndepFun (fun G : Fin n → ι → ℝ => F.stEnd j G) (fun G => F.stSet j G 0)
      (Measure.pi fun _ : Fin n => stdGauss ι) := by
  have := bridge_prob ι
  obtain ⟨e, h1, hE, hS⟩ := bridge_coeff ι F j hv hp
  have hmp := bridge_mp F j h1 hE hS
  have hend := bridge_end F j h1 hE hS
  refine ⟨hmp, hend, ?_⟩
  have hf : Measurable fun G : Fin n → ι → ℝ => F.stEnd j G := by
    have h : (fun G : Fin n → ι → ℝ => F.stEnd j G) =
        fun G x => ∑ i, e i * G i x :=
      funext fun G => funext fun x => hE G x
    rw [h]
    fun_prop
  have hg : Measurable fun G : Fin n → ι → ℝ => F.stSet j G 0 :=
    hmp.measurable.comp (measurable_id.prodMk measurable_const)
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  have hpair : (Measure.pi fun _ : Fin n => stdGauss ι).map
        (fun G => (F.stEnd j G, F.stSet j G 0)) =
      (stdGauss ι).prod ((Measure.pi fun _ : Fin n => stdGauss ι).map fun G => F.stSet j G 0) := by
    conv_lhs => arg 2; rw [← hmp.map_eq]
    rw [Measure.map_map (hf.prodMk hg) hmp.measurable]
    have h : (fun G => (F.stEnd j G, F.stSet j G 0)) ∘
          (fun p : (Fin n → ι → ℝ) × (ι → ℝ) => F.stSet j p.1 p.2) =
        Prod.map id (fun G => F.stSet j G 0) ∘ Prod.swap := by
      funext p
      simp only [Function.comp_apply, hend, bridge_reset F j hend hS]
      rfl
    rw [h, ← Measure.map_map (measurable_id.prodMap hg) measurable_swap, Measure.prod_swap,
      ← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id]
  have hfst : (Measure.pi fun _ : Fin n => stdGauss ι).map (fun G => F.stEnd j G) =
      stdGauss ι := by
    conv_lhs => arg 2; rw [← hmp.map_eq]
    rw [Measure.map_map hf hmp.measurable]
    have h : (fun G => F.stEnd j G) ∘
          (fun p : (Fin n → ι → ℝ) × (ι → ℝ) => F.stSet j p.1 p.2) = Prod.snd :=
      funext fun p => hend _ _
    rw [h]
    exact measurePreserving_snd.map_eq
  rw [hpair, hfst]

end Anderson2D.Assign
