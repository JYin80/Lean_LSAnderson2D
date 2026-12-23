module

public import Anderson2D.Return.JointCover
public import Anderson2D.Return.BlockLaw
public import Anderson2D.Forest.Cutoff

/-!
# The joint lemma

Lemma 14 [re:joint] with a random prescription fixed at the window start: the conditional failure
bound of the inverse tests over all components of the window.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return
open scoped NNReal

noncomputable section

namespace Anderson2D.Return

open Anderson2D.Host

variable {L : ℕ} [NeZero L]

/-! ### Gaussian law of a block increment -/

/-- Independent vectors with i.i.d. centered Gaussian coordinates add their variances. -/
private theorem jointFail_law_add {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ι → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (h : IndepFun X Y μ) {a b : ℝ≥0}
    (hXl : μ.map X = Measure.pi fun _ : ι => gaussianReal 0 a)
    (hYl : μ.map Y = Measure.pi fun _ : ι => gaussianReal 0 b) :
    μ.map (fun ω => X ω + Y ω) = Measure.pi fun _ : ι => gaussianReal 0 (a + b) := by
  have hp := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h
  rw [hXl, hYl, ← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => gaussianReal 0 a)
    (fun _ => gaussianReal 0 b)).map_eq] at hp
  have h2 := congrArg (Measure.map fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2) hp
  rw [Measure.map_map (by fun_prop) (hX.prodMk hY),
    Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)] at h2
  refine h2.trans ?_
  refine (Measure.pi_map_pi (μ := fun _ : ι => (gaussianReal 0 a).prod (gaussianReal 0 b))
    (f := fun _ p => p.1 + p.2) fun _ => by fun_prop).trans ?_
  exact congrArg Measure.pi (funext fun _ => Anderson2D.Gaussian.pairLaw_map_sum a b)

/-- A multiple of a standard Gaussian vector has i.i.d. centered Gaussian coordinates. -/
private theorem jointFail_law_smul {ι : Type*} [Fintype ι] (c : ℝ) :
    (stdGauss ι).map (fun w x => c * w x) =
      Measure.pi fun _ : ι => gaussianReal 0 (c ^ 2).toNNReal := by
  unfold stdGauss
  refine (Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) (f := fun _ y => c * y)
    fun _ => by fun_prop).trans ?_
  refine congrArg Measure.pi (funext fun _ => ?_)
  rw [gaussianReal_map_const_mul, mul_zero, mul_one, Real.toNNReal_of_nonneg (sq_nonneg c)]

/-- The weighted sum `∑_{j ∈ t} √a_j w_j` of independent standard Gaussian vectors has i.i.d.
centered Gaussian coordinates of variance `∑_{j ∈ t} a_j`. -/
private theorem jointFail_law_draws {ι κ : Type*} [Fintype ι] [Fintype κ] (a : κ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (t : Finset κ) :
    (Measure.pi fun _ : κ => stdGauss ι).map
        (fun w x => ∑ j ∈ t, Real.sqrt (a j) * w j x) =
      Measure.pi fun _ : ι => gaussianReal 0 (∑ j ∈ t, a j).toNNReal := by
  classical
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Real.toNNReal_zero, gaussianReal_zero_var]
    have h := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) (f := fun _ _ => (0 : ℝ))
      fun _ => aemeasurable_const
    simp only [Measure.map_const, measure_univ, one_smul] at h
    rw [Measure.map_const, measure_univ, one_smul]
    exact h
  | insert i t hi ih =>
    have hind : iIndepFun (fun (j : κ) (w : κ → ι → ℝ) => Real.sqrt (a j) • w j)
        (Measure.pi fun _ : κ => stdGauss ι) :=
      iIndepFun_pi (μ := fun _ : κ => stdGauss ι)
        (X := fun j (v : ι → ℝ) => Real.sqrt (a j) • v) fun j => by fun_prop
    have hsum : (fun (w : κ → ι → ℝ) (x : ι) => ∑ j ∈ t, Real.sqrt (a j) * w j x) =
        ∑ j ∈ t, fun w : κ → ι → ℝ => Real.sqrt (a j) • w j := by
      funext w x
      simp [Finset.sum_apply]
    have hstep : (Measure.pi fun _ : κ => stdGauss ι).map
        (fun w x => Real.sqrt (a i) * w i x) =
        Measure.pi fun _ : ι => gaussianReal 0 (a i).toNNReal := by
      have h := jointFail_law_smul (ι := ι) (Real.sqrt (a i))
      rw [Real.sq_sqrt (ha i), ← (measurePreserving_eval (fun _ : κ => stdGauss ι) i).map_eq]
        at h
      exact (Measure.map_map (μ := Measure.pi fun _ : κ => stdGauss ι)
        (g := fun (v : ι → ℝ) x => Real.sqrt (a i) * v x) (by fun_prop)
        (measurable_pi_apply i)).symm.trans h
    have hxy : IndepFun (fun (w : κ → ι → ℝ) (x : ι) => Real.sqrt (a i) * w i x)
        (fun (w : κ → ι → ℝ) (x : ι) => ∑ j ∈ t, Real.sqrt (a j) * w j x)
        (Measure.pi fun _ : κ => stdGauss ι) := by
      rw [hsum]
      exact (hind.indepFun_finsetSum_of_notMem (fun j => by fun_prop) hi).symm
    have h := jointFail_law_add (by fun_prop) (by fun_prop) hxy hstep ih
    rw [Finset.sum_insert hi, Real.toNNReal_add (ha i) (Finset.sum_nonneg fun j _ => ha j), ← h]
    refine congrArg (fun F => Measure.map F _) (funext fun w => funext fun x => ?_)
    rw [Finset.sum_insert hi]
    rfl

/-- Currying `ℝ^{κ × ι} → (ℝ^ι)^κ` carries the standard Gaussian law to the product of standard
Gaussian laws. -/
private theorem jointFail_mp_curry {κ ι : Type*} [Fintype κ] [Fintype ι] :
    MeasurePreserving (MeasurableEquiv.curry κ ι ℝ) (stdGauss (κ × ι))
      (Measure.pi fun _ : κ => stdGauss ι) := by
  have h : MeasurePreserving (MeasurableEquiv.curry κ ι ℝ).symm
      (Measure.pi fun _ : κ => stdGauss ι) (stdGauss (κ × ι)) := by
    unfold stdGauss
    refine ⟨(MeasurableEquiv.curry κ ι ℝ).symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [MeasurableEquiv.map_apply]
    have h : (MeasurableEquiv.curry κ ι ℝ).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
      ext w
      simp [Set.mem_pi, MeasurableEquiv.coe_curry_symm, Prod.forall]
    rw [h, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : κ × ι => gaussianReal 0 1 (s p))).symm
  exact h.symm _

/-- The block increment `z ↦ ∑_j √v_j w_{(j,z)}` of standard Gaussian block draws has i.i.d.
centered Gaussian coordinates of variance `σ_b² = ∑_j v_j` (proof of Lemma 14 [re:joint]). -/
private theorem jointFail_blockLaw {κ ι : Type*} [Fintype κ] [Fintype ι] (v : κ → ℝ)
    (hv : ∀ j, 0 ≤ v j) :
    (stdGauss (κ × ι)).map (fun w z => ∑ j, Real.sqrt (v j) * w (j, z)) =
      Measure.pi fun _ : ι => gaussianReal 0 (∑ j, v j).toNNReal := by
  have hc := (jointFail_mp_curry (κ := κ) (ι := ι)).map_eq
  have h := jointFail_law_draws (ι := ι) v hv Finset.univ
  rw [← hc, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)] at h
  exact h

/-! ### Step variances of the window -/

/-- The step variances are nonnegative for `γ > 0`. -/
private theorem jointFail_stepVar_nonneg {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ)
    (j : Fin n) : 0 ≤ g.stepVar γ j := by
  have h : g.time j.castSucc ≤ g.time j.succ :=
    (g.strictMono (Fin.castSucc_lt_succ (i := j))).le
  unfold GridNodes.stepVar remVar
  exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h)) hγ.le)

/-- The step variances between two nodes telescope: `∑_{k ≤ j < m} v_j = β_{s_k} − β_{s_m}`. -/
private theorem jointFail_sum_stepVar {n : ℕ} (g : GridNodes n) (γ : ℝ) (k m : Fin (n + 1))
    (hkm : k ≤ m) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => (k : ℕ) ≤ j ∧ (j : ℕ) < m), g.stepVar γ j =
      remVar γ (g.time k) - remVar γ (g.time m) := by
  set f : ℕ → ℝ := fun i => if h : i < n + 1 then remVar γ (g.time ⟨i, h⟩) else 0 with hf
  have hfv : ∀ i : Fin (n + 1), f i = remVar γ (g.time i) := fun i => by
    simp only [hf, dite_eq_left i.isLt, Fin.eta]
  have hstep : ∀ j : Fin n, g.stepVar γ j = f j - f (j + 1) := fun j => by
    rw [GridNodes.stepVar, ← hfv j.castSucc, ← hfv j.succ, Fin.val_castSucc, Fin.val_succ]
  have hkm' : (k : ℕ) ≤ m := hkm
  have hm : (m : ℕ) ≤ n := Nat.lt_succ_iff.1 m.isLt
  have hset : (Finset.range n).filter (fun i => (k : ℕ) ≤ i ∧ i < m) = Finset.Ico (k : ℕ) m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [Finset.sum_filter, Finset.sum_congr rfl fun j _ => by rw [hstep j],
    Fin.sum_univ_eq_sum_range (fun i => if (k : ℕ) ≤ i ∧ i < m then f i - f (i + 1) else 0) n,
    ← Finset.sum_filter, hset, Finset.sum_Ico_eq_sum_range]
  have htel := Finset.sum_range_sub' (fun i => f (k + i)) ((m : ℕ) - k)
  simp only [← add_assoc, add_zero, Nat.add_sub_cancel' hkm', hfv] at htel
  exact htel

/-- The block variance of the window `[k_τ, k_T)`:
`σ_b² = ∑_{window} v_j = β_{s_{k_τ}} − β_{s_{k_T}}`. -/
private theorem jointFail_sum_window {n : ℕ} (g : GridNodes n) (γ : ℝ) (k m : Fin (n + 1))
    (hkm : k ≤ m) :
    ∑ j : jointWindow n k m, g.stepVar γ j.val = remVar γ (g.time k) - remVar γ (g.time m) := by
  rw [← jointFail_sum_stepVar g γ k m hkm]
  exact (Finset.sum_subtype _ (fun j => by simp) _).symm

/-! ### Sections of the past -/

/-- Points with the same image under `f` lie together in every set measurable for the pullback of
a σ-algebra along `f`. -/
private theorem jointFail_comap_iff {α β : Type*} [mβ : MeasurableSpace β] {f : α → β}
    {U : Set α} (hU : MeasurableSet[MeasurableSpace.comap f mβ] U) {ω ω' : α}
    (h : f ω = f ω') : ω ∈ U ↔ ω' ∈ U := by
  obtain ⟨t, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hU
  simp only [Set.mem_preimage, h]

omit [NeZero L] in
/-- The native diagonal at a site depends only on the draws at that site. -/
private theorem jointFail_gridX_congr {n : ℕ} {Ωs : Fin (n + 1) → Type*} (g : GridNodes n)
    (γ : ℝ) (k : ℕ) {ω ω' : GridSpace (Site L) n Ωs} {x : Site L}
    (h : ∀ j : Fin n, ω.2.1 j x = ω'.2.1 j x) : gridX g γ k ω x = gridX g γ k ω' x := by
  simp only [gridX, h]

/-! ### The joint lemma -/

/-- Lemma 14 [re:joint], (18.11) [re:failure], with a random prescription: supports, blocks and
pairs finite-valued and fixed at the window start `k_τ`, changes and host constant off the window
blocks; clock `γ = 1/K`, window `[k_τ, k_T)` with `s_{k_τ} ≤ τT`, `s_{k_T} = T`. -/
theorem joint_failure' {τ d₁ ε α T K γ : ℝ} {k r : ℕ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2) (hd : 0 < d₁) (hd' : d₁ ≤ 1) (hε : 0 < ε)
    (hε' : ε ≤ τ / 200) (hα : 0 < α) (hα' : α ≤ τ / 10 ^ 5)
    (hT : max (30 / τ) (2 / α) ≤ T) (hk : ⌈24 * (3 * τ + 7) / (d₁ * τ)⌉₊ ≤ k)
    (hr : (r : ℝ) ≤ d₁ / 72 * k)
    {n : ℕ} (g : GridNodes n) (hK : 1 ≤ K) (hγ : γ = 1 / K)
    (hKZ : K ≤ Real.exp (α * T) ^ (1 / 10 : ℝ))
    (kτ kT : Fin (n + 1)) (hτk : kτ < kT) (hgτ : g.time kτ ≤ τ * T) (hgT : g.time kT = T)
    {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {ι' : Type*} [Fintype ι'] (F A : ι' → GridSpace (Site L) n Ωs → Finset (Site L))
    (Δ : ι' → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ)
    (pairs : ι' → GridSpace (Site L) n Ωs → Finset (Finset (Site L) × Finset (Site L)))
    (hFm : ∀ i s, MeasurableSet[gridPast kτ] {ω | F i ω = s})
    (hAm : ∀ i s, MeasurableSet[gridPast kτ] {ω | A i ω = s})
    (hpm : ∀ i s, MeasurableSet[gridPast kτ] {ω | pairs i ω = s})
    (hF : ∀ i ω, (F i ω).Nonempty) (hFA : ∀ i ω, F i ω ⊆ A i ω)
    (hFc : ∀ i ω, ((F i ω).card : ℝ) ≤ Real.exp (α * T) ^ (1 / 10 : ℝ))
    (hAc : ∀ i ω, ((A i ω).card : ℝ) ≤ Real.exp (α * T) ^ (1 / 10 : ℝ))
    (hΔ : ∀ i ω, RealSym (Δ i ω)) (hΔF : ∀ i ω x z, x ∉ F i ω ∨ z ∉ F i ω → Δ i ω x z = 0)
    (hΔr : ∀ i ω, (Δ i ω).rank ≤ r)
    (hΔn : ∀ i ω, OpNormLe (Δ i ω) (Real.exp (α * T) ^ (1 / 10 : ℝ)))
    (hsep : ∀ ω i j, i ≠ j → ∀ x ∈ A i ω, ∀ z ∈ A j ω,
      Real.exp (10 * T) / 2 ≤ (torusDist x z : ℝ))
    (hpairs : ∀ i ω, ∀ p ∈ pairs i ω, p.2 ⊆ p.1 ∧ p.1 ⊆ A i ω)
    (Href : GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ)
    (d : GridSpace (Site L) n Ωs → RespData L)
    (Good : Set (GridSpace (Site L) n Ωs)) (hGood : MeasurableSet Good)
    (Fail : ι' → Set (GridSpace (Site L) n Ωs)) (hFail : ∀ i, MeasurableSet (Fail i))
    (hH1 : ∀ ω ω', JointAgreeOffBlocks kτ kT (fun i => A i ω) ω ω' →
      (∀ i, Δ i ω' = Δ i ω) ∧
      Href ω - diagonal (fun x => (jointXinc g γ 1 kτ kT ω x : ℂ)) =
        Href ω' - diagonal (fun x => (jointXinc g γ 1 kτ kT ω' x : ℂ)))
    (hH2 : ∀ ω ∈ Good, JointGood' (d ω) (Href ω) (Real.exp (α * T)) T ∧
      (d ω).β = K⁻¹ * Real.exp (-T) ∧
      ∀ x, |jointXinc g γ 1 kτ kT ω x| ≤ K * Real.exp (-(τ * T / 2)))
    (hH3 : ∀ ω ∈ Good, ∀ i,
      JointProtected (Href ω) (d ω).β (d ω).ν (pairs i ω) d₁ k ε T)
    (hH4 : ∀ i, ∀ ω ∈ Good ∩ Fail i, ∃ isNorm x χ,
      JointWitness (gB (d ω) (Δ i ω)) (F i ω) (A i ω) (Real.exp (α * T)) τ T isNorm x χ ∧
      ∃ p ∈ pairs i ω, ∀ z ∈ p.2, Real.exp (-(ε * T)) ≤
        ‖jointWitnessVec (gB (d ω) (Δ i ω)) (F i ω) χ z‖)
    (hH5 : Real.log (Fintype.card (Site L)) ≤ Real.exp T) :
    JointFailureBound (gridMeasure P) (gridPast kτ) (Good ∩ ⋂ i, Fail i)
      (Real.exp (-(d₁ * τ / 12) * Fintype.card ι' * T * k)) := by
  classical
  -- scalar rows: the clock, the block variance, the cutoff and the rate
  have hK0 : 0 < K := by linarith
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hαT : 2 ≤ α * T := by
    have := (le_max_right _ _).trans hT
    rw [div_le_iff₀ hα] at this
    linarith
  have hv : ∀ j : jointWindow n kτ kT, 0 ≤ g.stepVar γ j.val := fun j =>
    jointFail_stepVar_nonneg g hγ0 j.val
  have hσ : jointVar K τ T ≤ ∑ j : jointWindow n kτ kT, g.stepVar γ j.val := by
    rw [jointFail_sum_window g γ kτ kT hτk.le, remVar, remVar, hgT, jointVar, hγ, one_div]
    have h1 : Real.exp (-(τ * T)) ≤ Real.exp (-g.time kτ) := Real.exp_le_exp.2 (by linarith)
    have h2 : 0 ≤ K⁻¹ := by positivity
    nlinarith
  have h2K : 2 * K ≤ Real.exp (α * T) := by
    have h1 : Real.exp (α * T) ^ (1 / 10 : ℝ) = Real.exp (α * T / 10) := by
      rw [← Real.exp_mul]
      ring_nf
    have h2 : Real.exp (α * T) = Real.exp (α * T / 10) * Real.exp (9 * (α * T) / 10) := by
      rw [← Real.exp_add]
      ring_nf
    have h3 : 2 ≤ Real.exp (9 * (α * T) / 10) := by
      have := Real.add_one_le_exp (9 * (α * T) / 10)
      linarith
    have hKZ' := hKZ
    rw [h1] at hKZ'
    rw [h2]
    nlinarith [Real.exp_pos (α * T / 10)]
  set Bd : ℝ := jointCount (Real.exp (α * T)) T τ r * jointRatio K τ ε T ^ ⌈d₁ * k⌉₊ with hBd
  have hrows : Bd ≤ Real.exp (-(d₁ * τ / 12) * T * k) :=
    joint_rows hτ hτ' hd hd' hε hε' hα hα' hT hk hr hK hKZ
  have hrate : ∏ _c : ι', ENNReal.ofReal Bd ≤
      ENNReal.ofReal (Real.exp (-(d₁ * τ / 12) * Fintype.card ι' * T * k)) := by
    calc ∏ _c : ι', ENNReal.ofReal Bd
        ≤ ∏ _c : ι', ENNReal.ofReal (Real.exp (-(d₁ * τ / 12) * T * k)) :=
          Finset.prod_le_prod fun _ _ => ENNReal.ofReal_le_ofReal hrows
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
            ← Real.exp_natCast_mul]
          congr 2
          ring
  -- the pieces `{A = a}` of the prescription
  have hPm : ∀ a : ι' → Finset (Site L),
      MeasurableSet[gridPast kτ] {ω : GridSpace (Site L) n Ωs | ∀ c, A c ω = a c} := by
    intro a
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun c => hAm c (a c)
  have hpiece : ∀ (a : ι' → Finset (Site L)) (E : Set (GridSpace (Site L) n Ωs)),
      MeasurableSet[gridPast kτ] E →
      gridMeasure P ((E ∩ {ω | ∀ c, A c ω = a c}) ∩ (Good ∩ ⋂ i, Fail i)) ≤
        ENNReal.ofReal (Real.exp (-(d₁ * τ / 12) * Fintype.card ι' * T * k)) *
          gridMeasure P (E ∩ {ω | ∀ c, A c ω = a c}) := by
    intro a E hE
    set Ea := E ∩ {ω | ∀ c, A c ω = a c} with hEa
    have hEam : MeasurableSet[gridPast kτ] Ea := hE.inter (hPm a)
    by_cases hne : ∃ ω₁ : GridSpace (Site L) n Ωs, ∀ c, A c ω₁ = a c
    swap
    · have h0 : Ea = ∅ := by
        ext ω
        simp only [hEa, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hne ⟨ω, h.2⟩
      simp [h0]
    obtain ⟨ω₁, hω₁⟩ := hne
    -- the blocks are disjoint
    have hdisj : Pairwise fun i j => Disjoint (a i) (a j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have h := hsep ω₁ i j hij x (by rw [hω₁]; exact hxi) x (by rw [hω₁]; exact hxj)
      have h0 : torusDist x x = 0 := by simp [torusDist, cyclicDist]
      rw [h0] at h
      have := Real.exp_pos (10 * T)
      push_cast at h
      linarith
    -- the block law (J1)
    obtain ⟨e, he, hpast, hinc, -, hagree⟩ := joint_blockLaw P a hdisj g γ kτ kT hτk.le
    obtain ⟨B, hBm, hB⟩ := MeasurableSpace.measurableSet_comap.1 (hpast _ hEam)
    set ν := (Measure.pi P).prod ((stdGauss (jointRestIdx n kτ kT a)).prod (stdGauss (Site L)))
      with hν
    set μ := fun i => stdGauss (jointBlockIdx n kτ kT (a i)) with hμ
    have hBadm : MeasurableSet (Good ∩ ⋂ i, Fail i) := hGood.inter (MeasurableSet.iInter hFail)
    have hEa' : MeasurableSet Ea := gridPast_le _ _ hEam
    set S := e.symm ⁻¹' (Ea ∩ (Good ∩ ⋂ i, Fail i)) with hS
    have hSm : MeasurableSet S := e.symm.measurable (hEa'.inter hBadm)
    have hPS : (ν.prod (Measure.pi μ)) S = gridMeasure P (Ea ∩ (Good ∩ ⋂ i, Fail i)) :=
      (he.symm _).measure_preimage (hEa'.inter hBadm).nullMeasurableSet
    have hPE : gridMeasure P Ea = ν B := by
      rw [← hB]
      have h1 : (fun ω => (e ω).1) ⁻¹' B = e ⁻¹' (Prod.fst ⁻¹' B) := rfl
      rw [h1, he.measure_preimage (measurable_fst hBm).nullMeasurableSet, ← Set.prod_univ,
        Measure.prod_prod, measure_univ, mul_one]
    have hSB : S ⊆ B ×ˢ Set.univ := by
      intro p hp
      have h1 : e.symm p ∈ Ea := hp.1
      rw [← hB] at h1
      simpa using h1
    have hres : (ν.prod (Measure.pi μ)) S = ((ν.restrict B).prod (Measure.pi μ)) S := by
      have h := Measure.prod_restrict (μ := ν) (ν := Measure.pi μ) B Set.univ
      rw [Measure.restrict_univ] at h
      rw [h, Measure.restrict_apply hSm, Set.inter_eq_left.2 hSB]
    -- the cover of each section (J5′ at a comparison point)
    have hcov : ∀ ω₀, ∃ C : ∀ i, Set (jointBlockIdx n kτ kT (a i) → ℝ),
        (∀ i, μ i (C i) ≤ ENNReal.ofReal Bd) ∧ {x | (ω₀, x) ∈ S} ⊆ Set.pi Set.univ C := by
      intro ω₀
      by_cases hx : ∃ x, (ω₀, x) ∈ S
      swap
      · exact ⟨fun _ => ∅, fun i => by simp, fun x hxS => absurd ⟨x, hxS⟩ hx⟩
      obtain ⟨x₀, hx₀⟩ := hx
      set ωa := e.symm (ω₀, x₀) with hωa
      have hωaE : ωa ∈ Ea ∩ (Good ∩ ⋂ i, Fail i) := hx₀
      have hωaA : ∀ c, A c ωa = a c := hωaE.1.2
      have hωaG : ωa ∈ Good := hωaE.2.1
      obtain ⟨hga, hβa, hcuta⟩ := hH2 ωa hωaG
      have hsepa : ∀ j j', j ≠ j' → ∀ x ∈ a j, ∀ z ∈ a j',
          Real.exp (10 * T) / 2 ≤ (torusDist x z : ℝ) := by
        intro j j' hjj x hx z hz
        exact hsep ωa j j' hjj x (by rw [hωaA]; exact hx) z (by rw [hωaA]; exact hz)
      choose C hCμ hCmem using fun c => joint_cover' hτ hτ' hd hd' hε hε' hα hα' hT hK hKZ hσ
        (d ωa) (jointXinc g γ 1 kτ kT ωa) hga hβa a c (F c ωa) (Δ c ωa) (pairs c ωa)
        (hH3 ωa hωaG c) (by rw [← hωaA c]; exact hpairs c ωa) hsepa (hΔ c ωa) (hΔF c ωa)
        (hΔr c ωa) (hΔn c ωa) (hF c ωa) (by rw [← hωaA c]; exact hFA c ωa) (hFc c ωa)
        (by rw [← hωaA c]; exact hAc c ωa) hH5
      let Λ : ∀ c, (jointBlockIdx n kτ kT (a c) → ℝ) → (a c → ℝ) := fun c w z =>
        ∑ j : jointWindow n kτ kT, Real.sqrt (g.stepVar γ j.val) * w (j, z)
      refine ⟨fun c => Λ c ⁻¹' C c, fun c => ?_, fun x hxS => ?_⟩
      · have hlaw := jointFail_blockLaw (κ := jointWindow n kτ kT) (ι := a c)
          (fun j => g.stepVar γ j.val) hv
        calc μ c (Λ c ⁻¹' C c) ≤ (μ c).map (Λ c) (C c) :=
              Measure.le_map_apply (by fun_prop) _
          _ = _ := by rw [hμ]; exact congrArg (fun m : Measure (a c → ℝ) => m (C c)) hlaw
          _ ≤ ENNReal.ofReal Bd := hCμ c
      · simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_preimage]
        intro c
        set ω := e.symm (ω₀, x) with hω
        have hωE : ω ∈ Ea ∩ (Good ∩ ⋂ i, Fail i) := hxS
        have heω : e ω = (ω₀, x) := e.apply_symm_apply _
        have heωa : e ωa = (ω₀, x₀) := e.apply_symm_apply _
        have hfst : (e ωa).1 = (e ω).1 := by rw [heω, heωa]
        have hag := hagree ωa ω hfst
        have hωA : ∀ c, A c ω = a c := hωE.1.2
        have hωG : ω ∈ Good := hωE.2.1
        have hωF : ω ∈ Fail c := Set.mem_iInter.1 hωE.2.2 c
        obtain ⟨hgω, hβω, hcutω⟩ := hH2 ω hωG
        have hAa : (fun i => A i ωa) = a := funext hωaA
        obtain ⟨hΔeq, hHeq⟩ := hH1 ωa ω (by rw [hAa]; exact hag)
        have hpastiff : ∀ U, MeasurableSet[gridPast kτ] U → (ωa ∈ U ↔ ω ∈ U) := fun U hU =>
          jointFail_comap_iff (hpast _ hU) hfst
        have hFeq : F c ω = F c ωa := ((hpastiff _ (hFm c (F c ωa))).1 rfl)
        have hpeq : pairs c ω = pairs c ωa := ((hpastiff _ (hpm c (pairs c ωa))).1 rfl)
        obtain ⟨isNorm, x', χ, hW, p, hp, hpz⟩ := hH4 c ω ⟨hωG, hωF⟩
        rw [hΔeq c, hFeq, hωA c] at hW
        rw [hΔeq c, hFeq] at hpz
        rw [hpeq] at hp
        set Xa := jointXinc g γ 1 kτ kT ωa with hXa
        set Xω := jointXinc g γ 1 kτ kT ω with hXω
        have hmem := hCmem c (d ω) (Href ω) (fun z => Xa z - Xω z) isNorm x' χ hgω
          (by rw [hβω, hβa]) ?_ ?_ ?_ hW ⟨p, hp, hpz⟩
        · have hΛ : Λ c (x c) = fun z : a c => Xa z - (Xa z - Xω z) := by
            funext z
            rw [sub_sub_cancel, hXω, jointXinc, one_mul, hinc ω c z, heω]
          rw [hΛ]
          exact hmem
        · have h1 : Href ωa = Href ω - diagonal (fun z => (Xω z : ℂ)) +
              diagonal (fun z => (Xa z : ℂ)) := by
            rw [← hHeq]
            abel
          have h2 : diagonal (fun z => ((Xa z - Xω z : ℝ) : ℂ)) =
              diagonal (fun z => (Xa z : ℂ)) - diagonal (fun z => (Xω z : ℂ)) := by
            rw [diagonal_sub]
            congr 1
            funext z
            push_cast
            rfl
          rw [h2, h1]
          abel
        · intro z hz
          have hj : ∀ j : Fin n, ωa.2.1 j z = ω.2.1 j z := fun j =>
            hag.2.2 j z fun h => hz h.2.2.choose h.2.2.choose_spec
          rw [hXa, hXω, jointXinc, jointXinc, jointFail_gridX_congr g γ kT hj,
            jointFail_gridX_congr g γ kτ hj, sub_self]
        · intro z
          have h1 := abs_le.1 (hcuta z)
          have h2 := abs_le.1 (hcutω z)
          have he0 := Real.exp_pos (-(τ * T / 2))
          have h3 : 2 * K * Real.exp (-(τ * T / 2)) ≤
              Real.exp (α * T) * Real.exp (-(τ * T / 2)) :=
            mul_le_mul_of_nonneg_right h2K he0.le
          rw [abs_le]
          constructor <;> nlinarith
    -- the product over the components (`section_product_bound`)
    have hsec := section_product_bound (ν.restrict B) μ S hSm (fun _ => ENNReal.ofReal Bd) hcov
    rw [Measure.restrict_apply_univ] at hsec
    calc gridMeasure P (Ea ∩ (Good ∩ ⋂ i, Fail i)) = (ν.prod (Measure.pi μ)) S := hPS.symm
      _ = ((ν.restrict B).prod (Measure.pi μ)) S := hres
      _ ≤ ν B * ∏ _c : ι', ENNReal.ofReal Bd := hsec
      _ ≤ ν B * ENNReal.ofReal (Real.exp (-(d₁ * τ / 12) * Fintype.card ι' * T * k)) :=
          by gcongr
      _ = _ := by rw [hPE, mul_comm]
  -- the sum over the pieces
  intro E hE
  have hEm : MeasurableSet E := gridPast_le _ _ hE
  have hPa : ∀ a : ι' → Finset (Site L),
      MeasurableSet {ω : GridSpace (Site L) n Ωs | ∀ c, A c ω = a c} := fun a =>
    gridPast_le _ _ (hPm a)
  have hcov1 : E ∩ (Good ∩ ⋂ i, Fail i) =
      ⋃ a : ι' → Finset (Site L), (E ∩ {ω | ∀ c, A c ω = a c}) ∩ (Good ∩ ⋂ i, Fail i) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨fun c => A c ω, ⟨h.1, fun _ => rfl⟩, h.2⟩, fun ⟨_, h1, h2⟩ => ⟨h1.1, h2⟩⟩
  have hcov2 : E = ⋃ a : ι' → Finset (Site L), E ∩ {ω | ∀ c, A c ω = a c} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨fun c => A c ω, h, fun _ => rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have hdisj : Pairwise (Function.onFun Disjoint
      fun a : ι' → Finset (Site L) => E ∩ {ω | ∀ c, A c ω = a c}) := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab (funext fun c => ?_)
    rw [← h1.2 c, ← h2.2 c]
  calc gridMeasure P (E ∩ (Good ∩ ⋂ i, Fail i))
      ≤ ∑' a : ι' → Finset (Site L),
          gridMeasure P ((E ∩ {ω | ∀ c, A c ω = a c}) ∩ (Good ∩ ⋂ i, Fail i)) := by
        rw [hcov1]
        exact measure_iUnion_le _
    _ ≤ ∑' a : ι' → Finset (Site L),
          ENNReal.ofReal (Real.exp (-(d₁ * τ / 12) * Fintype.card ι' * T * k)) *
            gridMeasure P (E ∩ {ω | ∀ c, A c ω = a c}) :=
        tsum_le_tsum fun a => hpiece a E hE
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj fun a => hEm.inter (hPa a), ← hcov2]

end Anderson2D.Return
