module

public import Anderson2D.Native.Energy

/-!
# The native output of the two-copy process

Proposition 19 [prop:sharp] gives the native output (40.7) [ct:prob], (40.17) [ct:aux]: the
probability bound of the good event and the energy bound of the scattering matrix on it, with the
constants `c_κ ≤ C_κ` fixed before the budget.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

open Filter

/-! ### Scalar identities of §40.1–40.2 -/

/-- `𝔪 > 0` for `M > 0`. -/
theorem nativeOut_trialMass_pos {M : ℝ} (hM : 0 < M) : 0 < trialMass M := by
  unfold trialMass etaF
  positivity

/-- `𝔪 ≤ M` for `M > 0`. -/
theorem nativeOut_trialMass_le {M : ℝ} (hM : 0 < M) : trialMass M ≤ M := by
  unfold trialMass
  have he : 0 < etaF M := by unfold etaF; positivity
  rw [inv_le_comm₀ (by positivity) hM]
  linarith

/-- At the marking time `i` of (40.2) [ct:times] the remaining variance is `β_i = Y²(η_f + r)`. -/
theorem nativeOut_remVar_mark {M Y : ℝ} (hM : 0 < M) (hY : 0 < Y) :
    remVar (Y / trialMass M) (markTime M Y) = Y ^ 2 * (etaF M + markVar M) := by
  have hm := nativeOut_trialMass_pos hM
  have he : 0 < etaF M := by unfold etaF; positivity
  have hr : 0 < markVar M := by unfold markVar; positivity
  have hx : 0 < trialMass M * Y * (etaF M + markVar M) := by positivity
  unfold remVar markTime
  rw [trialMassOf_transmission]
  simp only [unusedVar, excessVar]
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hx]
  field_simp

/-- At the terminal time `T_g`: `e^{T_g} = 1/(𝔪 Y η_f)`. -/
theorem nativeOut_exp_obs {M Y : ℝ} (hM : 0 < M) (hY : 0 < Y) :
    Real.exp (obsTime .transmission M Y) = 1 / (trialMass M * Y * etaF M) := by
  have hm := nativeOut_trialMass_pos hM
  have he : 0 < etaF M := by unfold etaF; positivity
  unfold obsTime
  rw [trialMassOf_transmission]
  simp only [excessVar]
  rw [Real.exp_log (by positivity)]

/-- `L_* ≥ M⁴e^{64P}`. -/
theorem nativeOut_hostSide_ge {M : ℝ} (hM : 0 < M) :
    M ^ 4 * Real.exp (64 * transP M) ≤ (hostSide .transmission M : ℝ) := by
  have hc : 1 ≤ cellSide M := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hM _)
  have hP : (0 : ℝ) < (candPeriod M : ℝ) := by
    unfold candPeriod
    push_cast
    have : (1 : ℝ) ≤ (cellSide M : ℝ) := by exact_mod_cast hc
    linarith
  unfold hostSide
  simp only [volP]
  push_cast
  have h1 := Nat.le_ceil (M ^ 4 * Real.exp (64 * transP M) / (candPeriod M : ℝ))
  calc M ^ 4 * Real.exp (64 * transP M) =
        (candPeriod M : ℝ) * (M ^ 4 * Real.exp (64 * transP M) / (candPeriod M : ℝ)) := by
          field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hP.le

/-- The window premise of (40.16) [ct:energy]: `(1/γ)²e^{T_g} = 𝔪/(Y³η_f) ≤ L_*²` once
`𝔪 ≤ M⁸Y³`. -/
theorem nativeOut_window {M Y : ℝ} (hM : 0 < M) (hY : 0 < Y)
    (h : trialMass M ≤ M ^ 8 * Y ^ 3) :
    (1 / (Y / trialMass M)) ^ 2 * Real.exp (obsTime .transmission M Y) ≤
      ((hostSide .transmission M : ℕ) : ℝ) ^ 2 := by
  have hm := nativeOut_trialMass_pos hM
  have he : 0 < etaF M := by unfold etaF; positivity
  have hL := nativeOut_hostSide_ge hM
  have hη : etaF M * Real.exp (64 * transP M) ^ 2 = 1 := by
    unfold etaF
    rw [← Real.exp_natCast_mul, ← Real.exp_add,
      show -128 * transP M + ((2 : ℕ) : ℝ) * (64 * transP M) = 0 by push_cast; ring,
      Real.exp_zero]
  rw [nativeOut_exp_obs hM hY]
  have h2 : (M ^ 4 * Real.exp (64 * transP M)) ^ 2 ≤ ((hostSide .transmission M : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hL 2
  refine le_trans ?_ h2
  rw [show (1 / (Y / trialMass M)) ^ 2 * (1 / (trialMass M * Y * etaF M)) =
      trialMass M / (Y ^ 3 * etaF M) by field_simp]
  rw [div_le_iff₀ (by positivity)]
  have hE : 0 < Real.exp (64 * transP M) := Real.exp_pos _
  calc trialMass M ≤ M ^ 8 * Y ^ 3 := h
    _ = (M ^ 4 * Real.exp (64 * transP M)) ^ 2 * (Y ^ 3 * etaF M) := by
        rw [show (M ^ 4 * Real.exp (64 * transP M)) ^ 2 * (Y ^ 3 * etaF M) =
          M ^ 8 * Y ^ 3 * (etaF M * Real.exp (64 * transP M) ^ 2) by ring, hη, mul_one]

/-! ### The tests of (40.3) [ct:real] at `−i` are measurable

The start event of (40.7) [ct:prob] is "measurable through `i`": the tests at a node are a Borel
condition on (potential, strengths), since the root of (40.6) [ct:ward] and its resolvent are
continuous on nonnegative strengths. -/

/-- A set cut out of an open set `O` by inequalities `f_i ≤ 0`, each `f_i` continuous on `O`, is
measurable. -/
theorem nativeOut_meas_open_inter {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {O : Set X} (hO : IsOpen O) (f : ι → X → ℝ)
    (hf : ∀ i, ContinuousOn (f i) O) : MeasurableSet (O ∩ {u | ∀ i, f i u ≤ 0}) := by
  have he : O ∩ {u | ∀ i, f i u ≤ 0} = O \ ⋃ i, (O ∩ f i ⁻¹' Set.Ioi 0) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion,
      Set.mem_preimage, Set.mem_Ioi, not_exists, not_and, not_lt]
    exact ⟨fun h => ⟨h.1, fun i _ => h.2 i⟩, fun h => ⟨h.1, fun i => h.2 i h.1⟩⟩
  rw [he]
  exact hO.measurableSet.diff (isOpen_iUnion fun i =>
    (hf i).isOpen_inter_preimage hO isOpen_Ioi).measurableSet

variable {L : ℕ} [NeZero L]

/-- The weighted norm `‖x‖_{p,c}` depends continuously on `(c, x)` where no mass vanishes. -/
theorem nativeOut_wNorm_contOn {X : Type*} [TopologicalSpace X] {s : Set X} {p : ℝ} (hp : 0 < p)
    (c : X → Site L → ℝ) (v : X → Site L → ℂ) (hc : ∀ a, ContinuousOn (fun u => c u a) s)
    (hc0 : ∀ u ∈ s, ∀ a, c u a ≠ 0) (hv : ∀ a, ContinuousOn (fun u => v u a) s) :
    ContinuousOn (fun u => wNorm p (c u) (v u)) s := by
  unfold wNorm
  refine ContinuousOn.rpow_const ?_ (fun _ _ => Or.inr (by positivity))
  refine continuousOn_finsetSum _ fun a _ => ?_
  exact ((hc a).rpow_const (fun u hu => Or.inl (hc0 u hu a))).mul
    (((hv a).norm).rpow_const (fun _ _ => Or.inr hp.le))

/-- The tests of (40.3) [ct:real] at fixed `𝔪, β` are a Borel condition on (field, resolvent). -/
theorem nativeOut_testsSet_meas (m β : ℝ) (hm : 0 < m) (hβ : 0 < β) (q env C₀ Cn : ℝ) (o : ℕ)
    (G : CellGrid L) :
    MeasurableSet {u : (Site L → ℂ) × (Site L → Site L → ℂ) |
      CtRegTests (⟨m, β, Matrix.of u.2, u.1⟩ : RespData L) q env C₀ Cn o G} := by
  set d : (Site L → ℂ) × (Site L → Site L → ℂ) → RespData L :=
    fun u => ⟨m, β, Matrix.of u.2, u.1⟩ with hd
  have hy : ∀ a, Continuous fun u : (Site L → ℂ) × (Site L → Site L → ℂ) => (d u).y a :=
    fun a => Complex.continuous_im.comp ((continuous_apply a).comp continuous_fst)
  have hmass : ∀ a, Continuous fun u => (d u).mass a := by
    intro a
    simp only [hd, RespData.mass, RespData.h, RespData.y]
    fun_prop
  have hC : ∀ a b, Continuous fun u => (d u).C a b := by
    intro a b
    simp only [hd, RespData.C, RespData.y, Matrix.of_apply]
    fun_prop
  have hh : ∀ u, (d u).h = β / m := fun u => rfl
  have hh0 : 0 < β / m := div_pos hβ hm
  set O : Set ((Site L → ℂ) × (Site L → Site L → ℂ)) := {u | ∀ a, 0 < (d u).y a} with hO
  have hOo : IsOpen O := by
    rw [hO, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_lt continuous_const (hy a)
  have hmass0 : ∀ u ∈ O, ∀ a, (d u).mass a ≠ 0 := by
    intro u hu a
    simp only [RespData.mass, hh]
    exact (mul_pos hh0 (pow_pos (hu a) 2)).ne'
  -- the gap: an intersection of closed conditions
  set f1 : (Site L → ℂ) → (Site L → ℂ) × (Site L → Site L → ℂ) → ℝ := fun x u =>
    (∑ a, ‖(analyticQ (d u).G (d u).β *ᵥ x) a‖ ^ 2) - q ^ 2 * ∑ a, ‖x a‖ ^ 2 with hf1
  have hf1c : ∀ x, ContinuousOn (f1 x) O := by
    intro x
    refine Continuous.continuousOn ?_
    simp only [hf1, hd, analyticQ, Matrix.mulVec, dotProduct, Matrix.of_apply]
    fun_prop
  -- `CellWeighted`: an intersection of conditions continuous on `O`
  set S : Bool → (Site L → ℂ) × (Site L → Site L → ℂ) → Matrix (Site L) (Site L) ℂ :=
    fun b u => if b then (d u).C else (d u).Cᴴ with hS
  have hSc : ∀ b a c, Continuous fun u => S b u a c := by
    intro b a c
    cases b
    · simp only [hS, Bool.false_eq_true, ite_false, Matrix.conjTranspose_apply]
      exact continuous_star.comp (hC c a)
    · simp only [hS, ite_true]
      exact hC a c
  set f5 : Bool × (Fin G.k₁ × Fin G.k₂) × (Site L → ℂ) →
      (Site L → ℂ) × (Site L → Site L → ℂ) → ℝ := fun i u =>
    wNorm 4 (d u).mass (fun y => ((1 + rhoSet (d u) (cellSet G i.2.1) y) ^ o : ℝ) *
      (S i.1 u *ᵥ restrictTo (cellSet G i.2.1) i.2.2) y) -
      Cn * wNorm (4 / 3) (d u).mass (restrictTo (cellSet G i.2.1) i.2.2) with hf5
  have hrho : ∀ u B y, rhoSet (d u) B y = rhoSet (d 0) B y := fun u B y => rfl
  have hf5c : ∀ i, ContinuousOn (f5 i) O := by
    intro i
    refine ContinuousOn.sub ?_ (continuousOn_const.mul ?_)
    · refine nativeOut_wNorm_contOn (by norm_num) _ _ (fun a => (hmass a).continuousOn)
        hmass0 fun a => ?_
      simp only [hrho]
      refine Continuous.continuousOn (continuous_const.mul ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun c _ => (hSc i.1 a c).mul continuous_const
    · exact nativeOut_wNorm_contOn (by norm_num) _ _ (fun a => (hmass a).continuousOn)
        hmass0 fun a => continuousOn_const
  -- the remaining clauses are measurable
  have hm2 : MeasurableSet {u : (Site L → ℂ) × (Site L → Site L → ℂ) |
      ∀ a, 0 < (d u).y a ∧ ‖(d u).ν a‖ + 1 / (d u).y a ≤ env} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun a => ?_
    have hν : Continuous fun u : (Site L → ℂ) × (Site L → Site L → ℂ) => (d u).ν a :=
      (continuous_apply a).comp continuous_fst
    exact (measurableSet_lt measurable_const (hy a).measurable).inter
      (measurableSet_le (hν.norm.measurable.add (measurable_const.div (hy a).measurable))
        measurable_const)
  have hm3 : MeasurableSet {u : (Site L → ℂ) × (Site L → Site L → ℂ) |
      ∀ I, Real.sqrt (d u).h * Real.sqrt (∑ a ∈ cellSet G I, ‖(d u).ν a‖ ^ 2) ≤ C₀} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun I => measurableSet_le ?_ measurable_const
    refine (Continuous.measurable ?_)
    simp only [hd, RespData.h]
    fun_prop
  have hJ : ∀ k, Measurable fun u => (d u).J k := by
    intro k
    simp only [RespData.J]
    refine Measurable.iSup fun a => Finset.measurable_sum _ fun b _ => ?_
    have h1 := (hmass b).measurable
    have h2 := (hmass a).measurable
    have h3 := (hC a b).norm.measurable
    have hr : ∀ u, (d u).rho a b = (d 0).rho a b := fun u => rfl
    have hm' : ∀ u, (d u).m = m := fun u => rfl
    simp only [RespData.D, hr, hm']
    fun_prop
  have hm4 : MeasurableSet {u : (Site L → ℂ) × (Site L → Site L → ℂ) |
      (d u).J 0 + (d u).J (2 * o) ≤ Cn} :=
    measurableSet_le ((hJ 0).add (hJ _)) measurable_const
  have hset : {u : (Site L → ℂ) × (Site L → Site L → ℂ) |
      CtRegTests (⟨m, β, Matrix.of u.2, u.1⟩ : RespData L) q env C₀ Cn o G} =
      ((O ∩ {u | ∀ x, f1 x u ≤ 0}) ∩ (O ∩ {u | ∀ i, f5 i u ≤ 0})) ∩
        ({u | ∀ a, 0 < (d u).y a ∧ ‖(d u).ν a‖ + 1 / (d u).y a ≤ env} ∩
          {u | ∀ I, Real.sqrt (d u).h * Real.sqrt (∑ a ∈ cellSet G I, ‖(d u).ν a‖ ^ 2) ≤ C₀} ∩
          {u | (d u).J 0 + (d u).J (2 * o) ≤ Cn}) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, CtRegTests, OpNormLe, CellWeighted]
    change (OpNormLe _ _ ∧ _) ↔ _
    unfold OpNormLe
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      have hOu : u ∈ O := fun a => (h2 a).1
      refine ⟨⟨⟨hOu, fun x => by simp only [hf1]; linarith [h1 x]⟩, hOu, fun i => ?_⟩,
        ⟨h2, h3⟩, h4⟩
      simp only [hf5]
      have hmem : S i.1 u ∈ ({(d u).C, (d u).Cᴴ} : Set (Matrix (Site L) (Site L) ℂ)) := by
        cases i.1
        · simp only [hS, Bool.false_eq_true, ite_false]
          exact Or.inr rfl
        · simp only [hS, ite_true]
          exact Or.inl rfl
      have := h5 (S i.1 u) hmem i.2.1 i.2.2
      linarith
    · rintro ⟨⟨⟨hOu, h1⟩, -, h5⟩, ⟨h2, h3⟩, h4⟩
      refine ⟨fun x => by have := h1 x; simp only [hf1] at this; linarith, h2, h3, h4, ?_⟩
      intro T hT I x
      rcases hT with rfl | hT
      · have := h5 (true, I, x)
        simp only [hf5, hS, ite_true] at this
        linarith
      · rw [Set.mem_singleton_iff] at hT
        subst hT
        have := h5 (false, I, x)
        simp only [hf5, hS, Bool.false_eq_true, ite_false] at this
        linarith
  rw [hset]
  exact ((nativeOut_meas_open_inter hOo f1 hf1c).inter
    (nativeOut_meas_open_inter hOo f5 hf5c)).inter ((hm2.inter hm3).inter hm4)

/-- The torus Hamiltonian is symmetric. -/
theorem nativeOut_torusHam_symm (v : Site L → ℝ) : (torusHam L v).IsSymm := by
  have hhop : ((hopping L).map Complex.re)ᵀ = (hopping L).map Complex.re := by
    ext x y
    have h₁ : ∀ e : Site L, (x = y + e) ↔ (y = x - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site L, (x = y - e) ↔ (y = x + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
    ring_nf
  unfold Matrix.IsSymm
  simp only [torusHam, Matrix.transpose_add, hhop, Matrix.diagonal_transpose]

/-- The root of (40.6) [ct:ward] at `z = −i` and the inverse pencil are continuous in
(potential, strengths) on nonnegative strengths. -/
theorem nativeOut_root_contOn (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) :
    ContinuousOn (fun w : (Site L → ℝ) × (Site L → ℝ) =>
        ctRoot (torusHam L w.1) w.2 E δ η (-Complex.I)) {w | ∀ x, 0 ≤ w.2 x} ∧
    ContinuousOn (fun w : (Site L → ℝ) × (Site L → ℝ) =>
        (ctPencil (torusHam L w.1) w.2 E δ η (-Complex.I)
          (ctRoot (torusHam L w.1) w.2 E δ η (-Complex.I)))⁻¹) {w | ∀ x, 0 ≤ w.2 x} := by
  have hA2 := ctRoot_continuousOn (L := L) E δ η hδ hη
  have hg : Continuous fun w : (Site L → ℝ) × (Site L → ℝ) => (w.1, w.2, -Complex.I) := by
    fun_prop
  have hmaps : Set.MapsTo (fun w : (Site L → ℝ) × (Site L → ℝ) => (w.1, w.2, -Complex.I))
      {w | ∀ x, 0 ≤ w.2 x} {p | (∀ x, 0 ≤ p.2.1 x) ∧ p.2.2.im ≤ 0} := fun w hw => ⟨hw, by simp⟩
  have h1 : ContinuousOn (fun w : (Site L → ℝ) × (Site L → ℝ) =>
      ctRoot (torusHam L w.1) w.2 E δ η (-Complex.I)) {w | ∀ x, 0 ≤ w.2 x} := by
    have h := hA2.1.comp hg.continuousOn hmaps
    exact h
  have h2 : ContinuousOn (fun w : (Site L → ℝ) × (Site L → ℝ) =>
      (ctPencil (torusHam L w.1) w.2 E δ η (-Complex.I)
        (ctRoot (torusHam L w.1) w.2 E δ η (-Complex.I)))⁻¹) {w | ∀ x, 0 ≤ w.2 x} := by
    have h := hA2.2.comp hg.continuousOn hmaps
    exact h
  exact ⟨h1, h2⟩

/-- The field and the resolvent of the regularized state at time `s`, as a function of
(potential, strengths). -/
def nativeOut_rg (Y E δ γ s : ℝ) (p : (Site L → ℝ) × (Site L → ℝ)) :
    (Site L → ℂ) × (Site L → Site L → ℂ) :=
  ((ctRegState Y E δ γ s p.1 p.2 (-Complex.I)).ν,
    fun a b => (ctRegState Y E δ γ s p.1 p.2 (-Complex.I)).G a b)

/-- The field and the resolvent of the regularized state are continuous on nonnegative
strengths. -/
theorem nativeOut_rg_contOn (Y E δ γ s : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 ≤ γ) :
    ContinuousOn (nativeOut_rg (L := L) Y E δ γ s) {p | ∀ x, 0 ≤ p.2 x} := by
  have hη : 0 ≤ remVar γ s / Y ^ 2 := by unfold remVar; positivity
  obtain ⟨h1, h2⟩ := nativeOut_root_contOn (L := L) E δ (remVar γ s / Y ^ 2) hδ hη
  refine ContinuousOn.prodMk ?_ ?_
  · refine continuousOn_pi.2 fun x => ?_
    exact continuousOn_const.mul (continuousOn_pi.1 h1 x)
  · refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    simp only [ctRegState, Matrix.smul_apply, smul_eq_mul]
    exact continuousOn_const.mul (continuousOn_pi.1 (continuousOn_pi.1 h2 a) b)

/-- The tests of (40.3) [ct:real] at `−i` at time `s` are a Borel condition on (potential,
nonnegative strengths). -/
theorem nativeOut_tests_meas (Y E δ γ s : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (q env C₀ Cn : ℝ) (o : ℕ) (G : CellGrid L) :
    MeasurableSet {p : (Site L → ℝ) × (Site L → ℝ) | (∀ x, 0 ≤ p.2 x) ∧
      CtRegTests (ctRegState Y E δ γ s p.1 p.2 (-Complex.I)) q env C₀ Cn o G} := by
  classical
  set S' : Set ((Site L → ℝ) × (Site L → ℝ)) := {p | ∀ x, 0 ≤ p.2 x} with hS'
  have hS'c : IsClosed S' := by
    rw [hS', Set.ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_le continuous_const ((continuous_apply x).comp continuous_snd)
  have hmeas : Measurable (S'.piecewise (nativeOut_rg Y E δ γ s) (fun _ => 0)) :=
    (nativeOut_rg_contOn Y E δ γ s hY hδ hγ.le).measurable_piecewise continuousOn_const
      hS'c.measurableSet
  have hT := nativeOut_testsSet_meas (L := L) (1 / γ) (remVar γ s) (by positivity)
    (by unfold remVar; positivity) q env C₀ Cn o G
  have he : {p : (Site L → ℝ) × (Site L → ℝ) | (∀ x, 0 ≤ p.2 x) ∧
      CtRegTests (ctRegState Y E δ γ s p.1 p.2 (-Complex.I)) q env C₀ Cn o G} =
      S' ∩ (S'.piecewise (nativeOut_rg Y E δ γ s) (fun _ => 0)) ⁻¹'
        {u : (Site L → ℂ) × (Site L → Site L → ℂ) |
          CtRegTests (⟨1 / γ, remVar γ s, Matrix.of u.2, u.1⟩ : RespData L) q env C₀ Cn o G} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hp, ht⟩
      refine ⟨hp, ?_⟩
      rw [Set.piecewise_eq_of_mem _ _ _ hp]
      exact ht
    · rintro ⟨hp, ht⟩
      rw [Set.piecewise_eq_of_mem _ _ _ hp] at ht
      exact ⟨hp, ht⟩
  rw [he]
  exact hS'c.measurableSet.inter (hmeas hT)

/-! ### Measurability along the history -/

variable {n : ℕ}

omit [NeZero L] in
/-- The pair (potential at node `k`, strengths) of the history is known at node `k ≥ k₁`. -/
theorem nativeOut_pair_meas (Y γ : ℝ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (hk : k₀ < k₁)
    {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)} (hΦ : Measurable Φ)
    {k : ℕ} (hk1 : (k₁ : ℕ) ≤ k) :
    Measurable[gridPast k] (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      (ctHistPot Y γ g k₀ k₁ Φ ω k, ctHistStr Y γ g k₀ k₁ Φ ω)) := by
  let _ : MeasurableSpace (GridSpace (Site L) n fun _ => Site L → ℝ) := gridPast k
  have hk0 : (k₀ : ℕ) ≤ k := (Fin.lt_def.1 hk).le.trans hk1
  have hVi : Measurable (ctHistVi (L := L) Y γ g k₀ k₁) := by
    unfold ctHistVi
    exact (energy_seed_meas (L := L) k₀ hk0).add (((energy_Z_meas (L := L) g γ hk1).sub
      (energy_Z_meas (L := L) g γ hk0)).const_smul Y⁻¹)
  have hP : Measurable fun ω => Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁) :=
    hΦ.comp (hVi.prodMk (energy_seed_meas (L := L) k₁ hk1))
  refine Measurable.prodMk ?_ hP.snd
  unfold ctHistPot
  exact (hVi.add hP.fst).add (((energy_Z_meas (L := L) g γ le_rfl).sub
    (energy_Z_meas (L := L) g γ hk1)).const_smul Y⁻¹)

/-- The tests at node `k ≥ k₁` of the history are an event known at node `k`. -/
theorem nativeOut_node_tests_meas (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (hk : k₀ < k₁)
    {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)} (hΦ : Measurable Φ)
    (hΦ2 : ∀ w x, 0 ≤ (Φ w).2 x) (q env C₀ Cn : ℝ) (o : ℕ) (G : CellGrid L) {k : ℕ}
    (hk1 : (k₁ : ℕ) ≤ k) :
    MeasurableSet[gridPast k] {ω : GridSpace (Site L) n (fun _ => Site L → ℝ) |
      CtRegTests (ctNode Y E δ γ g k₀ k₁ Φ ω k) q env C₀ Cn o G} := by
  have he : {ω : GridSpace (Site L) n (fun _ => Site L → ℝ) |
      CtRegTests (ctNode Y E δ γ g k₀ k₁ Φ ω k) q env C₀ Cn o G} =
      (fun ω => (ctHistPot Y γ g k₀ k₁ Φ ω k, ctHistStr Y γ g k₀ k₁ Φ ω)) ⁻¹'
        {p : (Site L → ℝ) × (Site L → ℝ) | (∀ x, 0 ≤ p.2 x) ∧
          CtRegTests (ctRegState Y E δ γ (gridTime g k) p.1 p.2 (-Complex.I)) q env C₀ Cn o G} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun h => ⟨fun x => hΦ2 _ x, h⟩, fun h => h.2⟩
  rw [he]
  exact nativeOut_pair_meas Y γ g k₀ k₁ hk hΦ hk1
    (nativeOut_tests_meas Y E δ γ (gridTime g k) hY hδ hγ q env C₀ Cn o G)

/-- The good event on the grid is measurable. -/
theorem nativeOut_good_meas (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (hk : k₀ < k₁)
    {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)} (hΦ : Measurable Φ)
    (hΦ2 : ∀ w x, 0 ≤ (Φ w).2 x) {A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)}
    (hA : MeasurableSet A) (q env C₀ Cn : ℝ) (o : ℕ) (Gr : ℕ → CellGrid L) :
    MeasurableSet (ctGood Y E δ γ g k₀ k₁ Φ A q env C₀ Cn o Gr) := by
  unfold ctGood
  refine hA.inter ?_
  have he : {ω : GridSpace (Site L) n (fun _ => Site L → ℝ) | ∀ k : ℕ, (k₁ : ℕ) ≤ k → k ≤ n →
      CtRegTests (ctNode Y E δ γ g k₀ k₁ Φ ω k) q env C₀ Cn o (Gr k)} =
      ⋂ k : ℕ, ⋂ (_ : (k₁ : ℕ) ≤ k), ⋂ (_ : k ≤ n),
        {ω | CtRegTests (ctNode Y E δ γ g k₀ k₁ Φ ω k) q env C₀ Cn o (Gr k)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk1 => MeasurableSet.iInter
    fun _ => gridPast_le k _ (nativeOut_node_tests_meas Y E δ γ hY hδ hγ g k₀ k₁ hk hΦ hΦ2
      q env C₀ Cn o (Gr k) hk1)

/-- The energy `𝓔_f` of the history at node `k ≥ k₁` is measurable and lies in `[0, E_f]`. -/
theorem nativeOut_energy_node (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (hk : k₀ < k₁)
    {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)} (hΦ : Measurable Φ)
    (hΦ2 : ∀ w x, 0 ≤ (Φ w).2 x) (f : Site L → ℝ) (k : ℕ) :
    Measurable (fun ω : GridSpace (Site L) n (fun _ => Site L → ℝ) =>
      ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k)) f) ∧
    ∀ ω, 0 ≤ ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k)) f ∧
      ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k)) f ≤
        energy_Ef f := by
  have he : ∀ ω, ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
      (ctNode Y E δ γ g k₀ k₁ Φ ω k)) f = energy_E Y E δ γ f
        (energy_th Y γ g k₀ k₁ Φ ω, (ctGridZ g γ ω k - ctGridZ g γ ω k₁, gridTime g k)) := by
    intro ω
    obtain ⟨h1, h2⟩ := energy_node_eq Y E δ γ g k₀ k₁ Φ hΦ2 ω k
    rw [h1, h2]
    rfl
  refine ⟨?_, fun ω => by rw [he]; exact energy_E_bounds Y E δ γ hY hδ hγ f _⟩
  simp only [he]
  refine (energy_E_contDiff Y E δ γ hY hδ hγ f).continuous.measurable.comp ?_
  refine ((energy_th_meas Y γ g k₀ k₁ hk hΦ).mono (gridPast_le _) le_rfl).prodMk
    (Measurable.prodMk ?_ measurable_const)
  exact ((energy_Z_meas (L := L) g γ (le_refl k)).mono (gridPast_le _) le_rfl).sub
    ((energy_Z_meas (L := L) g γ (le_refl (k₁ : ℕ))).mono (gridPast_le _) le_rfl)

/-- The mixed moment `J` of the history at any node is nonnegative (`γ ≤ 1`). -/
theorem nativeOut_J_node_nonneg (Y E δ γ : ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    {Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)}
    (hΦ2 : ∀ w x, 0 ≤ (Φ w).2 x) (kk : ℕ) (ω : GridSpace (Site L) n (fun _ => Site L → ℝ))
    (k : ℕ) :
    0 ≤ ctJ kk (ctNode Y E δ γ g k₀ k₁ Φ ω k)
      (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k)) := by
  obtain ⟨h1, h2⟩ := energy_node_eq Y E δ γ g k₀ k₁ Φ hΦ2 ω k
  rw [h1, h2]
  exact (energy_J_bounds Y E δ γ hY hδ hγ hγ1 kk _).1

/-! ### The integrand of (40.17) [ct:aux] -/

/-- The integrand `∑_{x,y} chordSq·|(S_g)_yx|²` of (40.17) [ct:aux]. -/
def nativeOut_F (E δ η : ℝ) (w : (Site L → ℝ) × (Site L → ℝ)) : ℝ :=
  ∑ x, ∑ y, chordSq L x y * ‖ctScat (torusHam L w.1) w.2 E δ η y x‖ ^ 2

/-- At nonnegative strengths `0 ≤ ∑_{x,y} chordSq·|(S_g)_yx|² ≤ 8V²`, since `S_g` is a
contraction by (40.6) [ct:ward] and `chordSq ≤ 8L²/π²`. -/
theorem nativeOut_F_bounds (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η)
    (w : (Site L → ℝ) × (Site L → ℝ)) (hw : ∀ x, 0 ≤ w.2 x) :
    0 ≤ nativeOut_F E δ η w ∧ nativeOut_F E δ η w ≤ 8 * ((L : ℝ) ^ 2) ^ 2 := by
  classical
  have hch0 : ∀ x y : Site L, 0 ≤ chordSq L x y := fun x y => by unfold chordSq; positivity
  refine ⟨Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (hch0 x y) (sq_nonneg _), ?_⟩
  set S := ctScat (torusHam L w.1) w.2 E δ η with hS
  have hc := ctScat_contract (torusHam L w.1) (nativeOut_torusHam_symm w.1) w.2 hw E δ η hδ hη
  have hcol : ∀ x, ∑ y, ‖S y x‖ ^ 2 ≤ 1 := by
    intro x
    have h := hc (Pi.single x 1)
    rw [Matrix.mulVec_single_one] at h
    have h1 : ∑ a, ‖(Pi.single x (1 : ℂ) : Site L → ℂ) a‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
      simp
    rw [h1, one_pow, one_mul] at h
    simpa [Matrix.transpose_apply] using h
  have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hch : ∀ x y : Site L, chordSq L x y ≤ 8 * (L : ℝ) ^ 2 := by
    intro x y
    refine (chordSq_le_diam x y).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (L : ℝ)]
  have hcard : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
    simp [Site, ZMod.card, sq]
  calc nativeOut_F E δ η w = ∑ x, ∑ y, chordSq L x y * ‖S y x‖ ^ 2 := rfl
    _ ≤ ∑ x : Site L, ∑ y, 8 * (L : ℝ) ^ 2 * ‖S y x‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (hch x y) (sq_nonneg _)
    _ = ∑ x : Site L, 8 * (L : ℝ) ^ 2 * ∑ y, ‖S y x‖ ^ 2 := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ x : Site L, 8 * (L : ℝ) ^ 2 * 1 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcol x) (by positivity)
    _ = 8 * ((L : ℝ) ^ 2) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        ring

/-! ### The native output at one scale -/

/-- (40.7) [ct:prob] and (40.17) [ct:aux] at one scale `M`, one height `Y` and one grid, from:
the bound on the complement of the start event `A`, the contact bound on `A`, (40.16)
[ct:energy] for the four halved chord coordinates, and (40.11) [ct:initial] at the node of `i`
where the tests hold. -/
theorem nativeOut_fixed (M Y E δ T₀ : ℝ) (kk o : ℕ) (q env C₀ Cn Ci Ac Cst Cc Cs : ℝ)
    (g : GridNodes n) (k₀ k₁ : Fin (n + 1))
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)) (c₀ : Site L)
    (hΦ : CtShiftProps M L c₀ Φ)
    (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
    (Gr : ℕ → CellGrid L) (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ))
    (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < Y / trialMass M) (hγ1 : Y / trialMass M ≤ 1)
    (hk : k₀ < k₁)
    (hmap : (gridMeasure P).map (ctHistTerm Y (Y / trialMass M) g k₀ k₁ Φ) = ctTermLaw M L Φ)
    (hη : remVar (Y / trialMass M) (gridTime g n) / Y ^ 2 = etaF M)
    (hA : MeasurableSet[gridPast k₁] A)
    (hAc : gridMeasure P Aᶜ ≤ ENNReal.ofReal (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ) + etaF M ^ 20))
    (hcon : gridMeasure P (A ∩ {ω | ∃ k : ℕ, (k₁ : ℕ) ≤ k ∧ k ≤ n ∧
        ¬ CtRegTests (ctNode Y E δ (Y / trialMass M) g k₀ k₁ Φ ω k) q env C₀ Cn o (Gr k)}) ≤
      ENNReal.ofReal (Cc * etaF M ^ 20))
    (hE : ∀ A' : Set (GridSpace (Site L) n fun _ => Site L → ℝ), MeasurableSet[gridPast k₁] A' →
      A' ⊆ A → ∀ c : Fin 4,
      ∫ ω in ctGood Y E δ (Y / trialMass M) g k₀ k₁ Φ A' q env C₀ Cn o Gr,
          ctEnergy (ctTwo Y δ (ctHistStr Y (Y / trialMass M) g k₀ k₁ Φ ω)
            (ctNode Y E δ (Y / trialMass M) g k₀ k₁ Φ ω n)) (ctChordCoord L c)
          ∂(gridMeasure P) ≤
        ∫ ω in A', (ctEnergy (ctTwo Y δ (ctHistStr Y (Y / trialMass M) g k₀ k₁ Φ ω)
            (ctNode Y E δ (Y / trialMass M) g k₀ k₁ Φ ω k₁)) (ctChordCoord L c) +
          Ac * (L : ℝ) ^ 2 * ctJ kk (ctNode Y E δ (Y / trialMass M) g k₀ k₁ Φ ω k₁)
            (ctTwo Y δ (ctHistStr Y (Y / trialMass M) g k₀ k₁ Φ ω)
              (ctNode Y E δ (Y / trialMass M) g k₀ k₁ Φ ω k₁))) ∂(gridMeasure P) +
        Cst * (L : ℝ) ^ 2 * T₀ + 1)
    (hI : ∀ ω ∈ A, CtRegTests (ctNode Y E δ (Y / trialMass M) g k₀ k₁ Φ ω k₁) q env C₀ Cn o
        (Gr k₁) →
      (∀ c : Fin 4, ctEnergy (ctTwo Y δ (ctHistStr Y (Y / trialMass M) g k₀ k₁ Φ ω)
          (ctNode Y E δ (Y / trialMass M) g k₀ k₁ Φ ω k₁)) (ctChordCoord L c) ≤
        Ci * (trialMass M / Y) * (L : ℝ) ^ 2) ∧
      ctJ kk (ctNode Y E δ (Y / trialMass M) g k₀ k₁ Φ ω k₁)
        (ctTwo Y δ (ctHistStr Y (Y / trialMass M) g k₀ k₁ Φ ω)
          (ctNode Y E δ (Y / trialMass M) g k₀ k₁ Φ ω k₁)) ≤ Ci)
    (hT : T₀ ≤ trialMass M / Y)
    (hρ : (L : ℝ) ^ 2 * (2 * ((L : ℝ) ^ 2) ^ (-60 : ℝ) + (1 + Cc) * etaF M ^ 20) ≤ 1)
    (hF : (Y + Y⁻¹) * env ≤ etaF M ^ (-(1 / 30 : ℝ)))
    (hCs : 128 * (Ci * (1 + Ac) + Cst + 1) + Cc + 9 ≤ Cs)
    (hCi : 0 ≤ Ci) (hAc0 : 0 ≤ Ac) (hCst : 0 ≤ Cst) (hCc : 0 ≤ Cc) :
    Integrable (nativeOut_F E δ (etaF M)) (ctTermLaw M L Φ) ∧
    ((L : ℝ) ^ 2)⁻¹ * ∫ w, nativeOut_F E δ (etaF M) w ∂(ctTermLaw M L Φ) ≤
      Cs * (trialMass M / Y) ∧
    ctTermLaw M L Φ {w | ∃ x, etaF M ^ (-(1 / 30 : ℝ)) <
        ‖ctRoot (torusHam L w.1) w.2 E δ (etaF M) (-Complex.I) x‖ +
          1 / (ctRoot (torusHam L w.1) w.2 E δ (etaF M) (-Complex.I) x).im} ≤
      ENNReal.ofReal (3 * ((L : ℝ) ^ 2) ^ (-60 : ℝ) + Cs * etaF M ^ 20) := by
  classical
  have hm : 0 < trialMass M := (div_pos_iff_of_pos_left hY).1 hγ
  set γ := Y / trialMass M with hγdef
  have hgp : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
    unfold gridMeasure
    infer_instance
  set μ := gridMeasure (ι := Site L) P with hμdef
  set V := (L : ℝ) ^ 2 with hV
  set K := trialMass M / Y with hK
  have hV1 : 1 ≤ V := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    rw [hV]
    nlinarith
  have hK1 : 1 ≤ K := by
    rw [hK, le_div_iff₀ hY, one_mul]
    rw [hγdef, div_le_one hm] at hγ1
    exact hγ1
  have hηn : 0 ≤ etaF M := by unfold etaF; positivity
  have hΦm : Measurable Φ := hΦ.1
  have hΦ2 : ∀ w x, 0 ≤ (Φ w).2 x := by
    intro w x
    rcases hΦ.2.2.2 w x with h | ⟨_, h⟩
    · rw [h]
    · rw [h, markProb]
      exact (Real.exp_pos _).le
  have hkn : (k₁ : ℕ) ≤ n := Nat.lt_succ_iff.1 k₁.isLt
  -- the start event `A'` (tests at the node of `i`) and the good event
  set A' := A ∩ {ω | CtRegTests (ctNode Y E δ γ g k₀ k₁ Φ ω k₁) q env C₀ Cn o (Gr k₁)}
    with hA'
  have hA'm : MeasurableSet[gridPast k₁] A' :=
    hA.inter (nativeOut_node_tests_meas Y E δ γ hY hδ hγ g k₀ k₁ hk hΦm hΦ2 q env C₀ Cn o
      (Gr k₁) le_rfl)
  set Gd := ctGood Y E δ γ g k₀ k₁ Φ A' q env C₀ Cn o Gr with hGd
  have hGdm : MeasurableSet Gd :=
    nativeOut_good_meas Y E δ γ hY hδ hγ g k₀ k₁ hk hΦm hΦ2 (gridPast_le _ _ hA'm) q env C₀ Cn
      o Gr
  set ρ := 2 * V ^ (-60 : ℝ) + (1 + Cc) * etaF M ^ 20 with hρdef
  have hV60 : 0 ≤ V ^ (-60 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hρ0 : 0 ≤ ρ := by positivity
  have hGc : μ Gdᶜ ≤ ENNReal.ofReal ρ := by
    have hsub : Gdᶜ ⊆ Aᶜ ∪ (A ∩ {ω | ∃ k : ℕ, (k₁ : ℕ) ≤ k ∧ k ≤ n ∧
        ¬ CtRegTests (ctNode Y E δ γ g k₀ k₁ Φ ω k) q env C₀ Cn o (Gr k)}) := by
      intro ω hω
      by_cases hωA : ω ∈ A
      · right
        refine ⟨hωA, ?_⟩
        by_contra hno
        simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at hno
        exact hω ⟨⟨hωA, hno k₁ le_rfl hkn⟩, fun k h1 h2 => hno k h1 h2⟩
      · exact Or.inl hωA
    calc μ Gdᶜ ≤ μ Aᶜ + μ (A ∩ {ω | ∃ k : ℕ, (k₁ : ℕ) ≤ k ∧ k ≤ n ∧
          ¬ CtRegTests (ctNode Y E δ γ g k₀ k₁ Φ ω k) q env C₀ Cn o (Gr k)}) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (2 * V ^ (-60 : ℝ) + etaF M ^ 20) +
          ENNReal.ofReal (Cc * etaF M ^ 20) := add_le_add hAc hcon
      _ = ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          rw [hρdef]
          ring
  have hGcr : μ.real Gdᶜ ≤ ρ := ENNReal.toReal_le_of_le_ofReal hρ0 hGc
  -- the terminal pair and the transport to the terminal law
  have hTm : Measurable (ctHistTerm Y γ g k₀ k₁ Φ) :=
    (nativeOut_pair_meas Y γ g k₀ k₁ hk hΦm hkn).mono (gridPast_le _) le_rfl
  have hprob : IsProbabilityMeasure (ctTermLaw M L Φ) := by
    rw [← hmap]
    exact (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).2 inferInstance
  have hFaesm : AEStronglyMeasurable (nativeOut_F E δ (etaF M)) (ctTermLaw M L Φ) := by
    have h := (ctRoot_aemeas (L := L) E δ (etaF M) hδ hηn (ctTermLaw M L Φ)
      (ctTermLaw_strength_nonneg M c₀ Φ hΦ)).2
    have hc : Continuous fun S : Matrix (Site L) (Site L) ℂ =>
        ∑ x, ∑ y, chordSq L x y * ‖S y x‖ ^ 2 :=
      continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        continuous_const.mul ((continuous_id.matrix_elem y x).norm.pow 2)
    exact hc.comp_aestronglyMeasurable h
  have hae : ∀ᵐ w ∂(ctTermLaw M L Φ), ∀ x, 0 ≤ w.2 x := by
    have h0 := ctTermLaw_strength_nonneg M c₀ Φ hΦ
    rw [ae_iff]
    convert h0 using 2
    ext w
    simp [not_le]
  have hFint : Integrable (nativeOut_F E δ (etaF M)) (ctTermLaw M L Φ) :=
    Integrable.of_bound hFaesm (8 * V ^ 2) (hae.mono fun w hw => by
      obtain ⟨h0, h1⟩ := nativeOut_F_bounds E δ (etaF M) hδ hηn w hw
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1)
  have hFaesm' : AEStronglyMeasurable (nativeOut_F E δ (etaF M))
      (μ.map (ctHistTerm Y γ g k₀ k₁ Φ)) := by
    rw [hmap]
    exact hFaesm
  have hint_eq : ∫ w, nativeOut_F E δ (etaF M) w ∂(ctTermLaw M L Φ) =
      ∫ ω, nativeOut_F E δ (etaF M) (ctHistTerm Y γ g k₀ k₁ Φ ω) ∂μ := by
    rw [← hmap]
    exact integral_map hTm.aemeasurable hFaesm'
  have hFTint : Integrable (fun ω => nativeOut_F E δ (etaF M) (ctHistTerm Y γ g k₀ k₁ Φ ω)) μ :=
    (integrable_map_measure hFaesm' hTm.aemeasurable).1 (by rw [hmap]; exact hFint)
  -- pointwise bounds of the integrand
  have hFT_le : ∀ ω, nativeOut_F E δ (etaF M) (ctHistTerm Y γ g k₀ k₁ Φ ω) ≤
      32 * ∑ c : Fin 4, ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
        (ctNode Y E δ γ g k₀ k₁ Φ ω n)) (ctChordCoord L c) := by
    intro ω
    have h := ctScat_chord_le Y E δ γ (gridTime g n) (ctHistPot Y γ g k₀ k₁ Φ ω n)
      (ctHistStr Y γ g k₀ k₁ Φ ω) hY hδ hγ (fun x => hΦ2 _ x)
    rw [hη] at h
    exact h
  have hFT_bd : ∀ ω, 0 ≤ nativeOut_F E δ (etaF M) (ctHistTerm Y γ g k₀ k₁ Φ ω) ∧
      nativeOut_F E δ (etaF M) (ctHistTerm Y γ g k₀ k₁ Φ ω) ≤ 8 * V ^ 2 :=
    fun ω => nativeOut_F_bounds E δ (etaF M) hδ hηn _ (fun x => hΦ2 _ x)
  have hEc : ∀ c : Fin 4, Integrable (fun ω => ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
      (ctNode Y E δ γ g k₀ k₁ Φ ω n)) (ctChordCoord L c)) μ := by
    intro c
    obtain ⟨hm', hb⟩ := nativeOut_energy_node Y E δ γ hY hδ hγ g k₀ k₁ hk hΦm hΦ2
      (ctChordCoord L c) n
    refine Integrable.of_bound hm'.aestronglyMeasurable (energy_Ef (ctChordCoord L c))
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]
    exact (hb ω).2
  -- the good event: (40.16) [ct:energy] and the chord bound
  have hGd_int : ∫ ω in Gd, nativeOut_F E δ (etaF M) (ctHistTerm Y γ g k₀ k₁ Φ ω) ∂μ ≤
      32 * ∑ c : Fin 4, ∫ ω in Gd, ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
        (ctNode Y E δ γ g k₀ k₁ Φ ω n)) (ctChordCoord L c) ∂μ := by
    calc ∫ ω in Gd, nativeOut_F E δ (etaF M) (ctHistTerm Y γ g k₀ k₁ Φ ω) ∂μ ≤
        ∫ ω in Gd, 32 * ∑ c : Fin 4, ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
          (ctNode Y E δ γ g k₀ k₁ Φ ω n)) (ctChordCoord L c) ∂μ :=
          setIntegral_mono_on hFTint.integrableOn
            ((integrable_finsetSum _ fun c _ => hEc c).const_mul 32).integrableOn hGdm
            fun ω _ => hFT_le ω
      _ = 32 * ∑ c : Fin 4, ∫ ω in Gd, ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
          (ctNode Y E δ γ g k₀ k₁ Φ ω n)) (ctChordCoord L c) ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun c _ => (hEc c).integrableOn]
  -- the start value: (40.11) [ct:initial] on `A'`
  have hstart : ∀ c : Fin 4, ∫ ω in A', (ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
        (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) (ctChordCoord L c) +
      Ac * V * ctJ kk (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)
        (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k₁))) ∂μ ≤
      Ci * K * V + Ac * V * Ci := by
    intro c
    have hb : ∀ ω ∈ A', ‖ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
        (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) (ctChordCoord L c) +
        Ac * V * ctJ kk (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)
          (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k₁))‖ ≤
        Ci * K * V + Ac * V * Ci := by
      intro ω hω
      obtain ⟨h1, h2⟩ := hI ω hω.1 hω.2
      have e0 := ((nativeOut_energy_node Y E δ γ hY hδ hγ g k₀ k₁ hk hΦm hΦ2
        (ctChordCoord L c) k₁).2 ω).1
      have j0 := nativeOut_J_node_nonneg Y E δ γ hY hδ hγ hγ1 g k₀ k₁ hΦ2 kk ω k₁
      have hAV : 0 ≤ Ac * V := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg e0 (mul_nonneg hAV j0))]
      exact add_le_add (h1 c) (mul_le_mul_of_nonneg_left h2 hAV)
    have hC0 : 0 ≤ Ci * K * V + Ac * V * Ci := by positivity
    calc _ ≤ ‖∫ ω in A', (ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
          (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)) (ctChordCoord L c) +
          Ac * V * ctJ kk (ctNode Y E δ γ g k₀ k₁ Φ ω k₁)
            (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y E δ γ g k₀ k₁ Φ ω k₁))) ∂μ‖ :=
          Real.le_norm_self _
      _ ≤ (Ci * K * V + Ac * V * Ci) * μ.real A' :=
          norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hb
      _ ≤ (Ci * K * V + Ac * V * Ci) * 1 :=
          mul_le_mul_of_nonneg_left measureReal_le_one hC0
      _ = Ci * K * V + Ac * V * Ci := mul_one _
  -- the failure event: `S_g` is contractive even on failure
  have hGc_int : ∫ ω in Gdᶜ, nativeOut_F E δ (etaF M) (ctHistTerm Y γ g k₀ k₁ Φ ω) ∂μ ≤
      8 * V ^ 2 * ρ := by
    have hb : ∀ ω ∈ Gdᶜ, ‖nativeOut_F E δ (etaF M) (ctHistTerm Y γ g k₀ k₁ Φ ω)‖ ≤ 8 * V ^ 2 :=
      fun ω _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hFT_bd ω).1]
        exact (hFT_bd ω).2
    calc _ ≤ ‖∫ ω in Gdᶜ, nativeOut_F E δ (etaF M) (ctHistTerm Y γ g k₀ k₁ Φ ω) ∂μ‖ :=
          Real.le_norm_self _
      _ ≤ 8 * V ^ 2 * μ.real Gdᶜ := norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hb
      _ ≤ 8 * V ^ 2 * ρ := mul_le_mul_of_nonneg_left hGcr (by positivity)
  have htot : ∫ ω, nativeOut_F E δ (etaF M) (ctHistTerm Y γ g k₀ k₁ Φ ω) ∂μ ≤
      32 * (4 * (Ci * K * V + Ac * V * Ci + Cst * V * T₀ + 1)) + 8 * V ^ 2 * ρ := by
    rw [← integral_add_compl hGdm hFTint]
    have hsum : ∑ c : Fin 4, ∫ ω in Gd, ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
        (ctNode Y E δ γ g k₀ k₁ Φ ω n)) (ctChordCoord L c) ∂μ ≤
        ∑ _c : Fin 4, (Ci * K * V + Ac * V * Ci + Cst * V * T₀ + 1) :=
      Finset.sum_le_sum fun c _ => (hE A' hA'm Set.inter_subset_left c).trans
        (by linarith [hstart c])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    push_cast at hsum
    linarith [hGd_int, hGc_int]
  -- (O2): the entry stop on the good event
  have hO2 : ctTermLaw M L Φ {w | ∃ x, etaF M ^ (-(1 / 30 : ℝ)) <
        ‖ctRoot (torusHam L w.1) w.2 E δ (etaF M) (-Complex.I) x‖ +
          1 / (ctRoot (torusHam L w.1) w.2 E δ (etaF M) (-Complex.I) x).im} ≤
      ENNReal.ofReal (3 * V ^ (-60 : ℝ) + Cs * etaF M ^ 20) := by
    set S' : Set ((Site L → ℝ) × (Site L → ℝ)) := {w | ∀ x, 0 ≤ w.2 x} with hS'
    have hS'c : IsClosed S' := by
      rw [hS', Set.ofPred_forall]
      exact isClosed_iInter fun x =>
        isClosed_le continuous_const ((continuous_apply x).comp continuous_snd)
    have hr := (nativeOut_root_contOn (L := L) E δ (etaF M) hδ hηn).1
    set r' := S'.piecewise (fun w => ctRoot (torusHam L w.1) w.2 E δ (etaF M) (-Complex.I))
      (fun _ => 0) with hr'
    have hr'm : Measurable r' := hr.measurable_piecewise continuousOn_const hS'c.measurableSet
    set B' := {w : (Site L → ℝ) × (Site L → ℝ) | ∃ x, w.2 x < 0} ∪
      (S' ∩ {w | ∃ x, etaF M ^ (-(1 / 30 : ℝ)) < ‖r' w x‖ + 1 / (r' w x).im}) with hB'
    have hB'm : MeasurableSet B' := by
      refine MeasurableSet.union ?_ (hS'c.measurableSet.inter ?_)
      · have he : {w : (Site L → ℝ) × (Site L → ℝ) | ∃ x, w.2 x < 0} =
            ⋃ x, {w | w.2 x < 0} := by
          ext w
          simp
        rw [he]
        exact MeasurableSet.iUnion fun x =>
          measurableSet_lt ((measurable_pi_apply x).comp measurable_snd) measurable_const
      · have he : {w : (Site L → ℝ) × (Site L → ℝ) | ∃ x, etaF M ^ (-(1 / 30 : ℝ)) <
            ‖r' w x‖ + 1 / (r' w x).im} =
            ⋃ x, {w | etaF M ^ (-(1 / 30 : ℝ)) < ‖r' w x‖ + 1 / (r' w x).im} := by
          ext w
          simp
        rw [he]
        refine MeasurableSet.iUnion fun x => measurableSet_lt measurable_const ?_
        have hx : Measurable fun w => r' w x := (measurable_pi_apply x).comp hr'm
        exact hx.norm.add (measurable_const.div (Complex.measurable_im.comp hx))
    have hsub : {w : (Site L → ℝ) × (Site L → ℝ) | ∃ x, etaF M ^ (-(1 / 30 : ℝ)) <
        ‖ctRoot (torusHam L w.1) w.2 E δ (etaF M) (-Complex.I) x‖ +
          1 / (ctRoot (torusHam L w.1) w.2 E δ (etaF M) (-Complex.I) x).im} ⊆ B' := by
      intro w hw
      by_cases hS : w ∈ S'
      · right
        refine ⟨hS, ?_⟩
        simp only [Set.mem_ofPred_eq, hr', Set.piecewise_eq_of_mem _ _ _ hS]
        exact hw
      · left
        simp only [hS', Set.mem_ofPred_eq, not_forall, not_le] at hS
        exact hS
    have hpre : ctHistTerm Y γ g k₀ k₁ Φ ⁻¹' B' ⊆ Gdᶜ := by
      intro ω hω hωG
      rcases hω with ⟨x, hx⟩ | ⟨hS, x, hx⟩
      · exact absurd hx (not_lt.2 (hΦ2 _ x))
      · simp only [hr', Set.piecewise_eq_of_mem _ _ _ hS] at hx
        have ht := (hωG.2 n hkn le_rfl).2.1 x
        set z := ctRoot (torusHam L (ctHistTerm Y γ g k₀ k₁ Φ ω).1)
          (ctHistTerm Y γ g k₀ k₁ Φ ω).2 E δ (etaF M) (-Complex.I) x with hz
        have hν : (ctNode Y E δ γ g k₀ k₁ Φ ω n).ν x = ((Y⁻¹ : ℝ) : ℂ) * z := by
          simp only [ctNode, ctRegState]
          rw [hη]
          rfl
        have hy : (ctNode Y E δ γ g k₀ k₁ Φ ω n).y x = Y⁻¹ * z.im := by
          rw [RespData.y, hν, Complex.im_ofReal_mul]
        rw [hy, hν, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hY)] at ht
        obtain ⟨hy0, hle⟩ := ht
        have hzi : 0 < z.im := by
          have := hy0
          rwa [mul_pos_iff_of_pos_left (inv_pos.2 hY)] at this
        have e1 : ‖z‖ = Y * (Y⁻¹ * ‖z‖) := by field_simp
        have e2 : 1 / z.im = Y⁻¹ * (1 / (Y⁻¹ * z.im)) := by field_simp
        have ha : 0 ≤ Y⁻¹ * ‖z‖ := by positivity
        have hb : 0 ≤ 1 / (Y⁻¹ * z.im) := by positivity
        have hYi : 0 < Y⁻¹ := inv_pos.2 hY
        have key : ‖z‖ + 1 / z.im ≤ (Y + Y⁻¹) * env := by
          rw [e1, e2]
          calc Y * (Y⁻¹ * ‖z‖) + Y⁻¹ * (1 / (Y⁻¹ * z.im)) ≤
              (Y + Y⁻¹) * (Y⁻¹ * ‖z‖ + 1 / (Y⁻¹ * z.im)) := by nlinarith
            _ ≤ (Y + Y⁻¹) * env := mul_le_mul_of_nonneg_left hle (by positivity)
        linarith
    calc ctTermLaw M L Φ {w | ∃ x, etaF M ^ (-(1 / 30 : ℝ)) <
          ‖ctRoot (torusHam L w.1) w.2 E δ (etaF M) (-Complex.I) x‖ +
            1 / (ctRoot (torusHam L w.1) w.2 E δ (etaF M) (-Complex.I) x).im} ≤
          ctTermLaw M L Φ B' := measure_mono hsub
      _ = μ (ctHistTerm Y γ g k₀ k₁ Φ ⁻¹' B') := by
          rw [← hmap, Measure.map_apply hTm hB'm]
      _ ≤ μ Gdᶜ := measure_mono hpre
      _ ≤ ENNReal.ofReal ρ := hGc
      _ ≤ ENNReal.ofReal (3 * V ^ (-60 : ℝ) + Cs * etaF M ^ 20) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h20 : 0 ≤ etaF M ^ 20 := by positivity
          have hCs' : 1 + Cc ≤ Cs := by nlinarith
          rw [hρdef]
          nlinarith
  refine ⟨hFint, ?_, hO2⟩
  -- (O1): the energy bound (40.17) [ct:aux]
  rw [hint_eq, inv_mul_le_iff₀ (by positivity)]
  refine htot.trans ?_
  have hVρ : V * ρ ≤ 1 := hρ
  have hV0 : 0 ≤ V := by positivity
  have h1 : 8 * V ^ 2 * ρ ≤ 8 * (K * V) :=
    calc 8 * V ^ 2 * ρ = 8 * V * (V * ρ) := by ring
      _ ≤ 8 * V * 1 := mul_le_mul_of_nonneg_left hVρ (by positivity)
      _ = 8 * (1 * V) := by ring
      _ ≤ 8 * (K * V) := by gcongr
  have h2 : Cst * V * T₀ ≤ Cst * (K * V) :=
    calc Cst * V * T₀ ≤ Cst * V * K := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = Cst * (K * V) := by ring
  have h3 : Ac * V * Ci ≤ Ac * Ci * (K * V) :=
    calc Ac * V * Ci = Ac * Ci * (1 * V) := by ring
      _ ≤ Ac * Ci * (K * V) := by gcongr
  have h4 : (1 : ℝ) ≤ K * V := one_le_mul_of_one_le_of_one_le hK1 hV1
  have h5 : (128 * (Ci * (1 + Ac) + Cst + 1) + 8) * (K * V) ≤ Cs * (K * V) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc 32 * (4 * (Ci * K * V + Ac * V * Ci + Cst * V * T₀ + 1)) + 8 * V ^ 2 * ρ ≤
      128 * (Ci * (K * V)) + 128 * (Ac * Ci * (K * V)) + 128 * (Cst * (K * V)) +
        128 * (K * V) + 8 * (K * V) := by
        have : Ci * K * V = Ci * (K * V) := by ring
        linarith
    _ = (128 * (Ci * (1 + Ac) + Cst + 1) + 8) * (K * V) := by ring
    _ ≤ Cs * (K * V) := h5
    _ = V * (Cs * K) := by ring

/-! ### The remaining parameter rows -/

/-- The parameter rows of the assembly beyond `ct_rows`, for large `M`: `M > 1`, `K₀ ≤ 128P`,
`P ≥ 8`, `M⁷c_κ³ ≥ 1`, and the entry envelope `(Y + Y⁻¹)·4env′η_f^{−1/100} ≤ η_f^{−1/30}` on the
window `c_κ ≤ Y ≤ C_κ log M` (the entry stop before (40.17) [ct:aux]). -/
theorem nativeOut_rows (K₀ env' cκ Cκ : ℝ) (hc : 0 < cκ) (hcC : cκ ≤ Cκ) (henv : 0 < env') :
    ∀ᶠ M in atTop, 1 < M ∧ K₀ ≤ 128 * transP M ∧ 8 ≤ transP M ∧ 1 ≤ M ^ 7 * cκ ^ 3 ∧
      ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
        (Y + Y⁻¹) * (4 * (env' * etaF M ^ (-(1 / 100 : ℝ)))) ≤ etaF M ^ (-(1 / 30 : ℝ)) := by
  have hCκ : 0 < Cκ := hc.trans_le hcC
  have hr : (0 : ℝ) < 1 - 5 / 10 ^ 9 := by norm_num
  have hP : Tendsto transP atTop atTop := by
    refine (tendsto_rpow_atTop hr).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact (transP_eq_rpow hM).symm
  have hlog := (isLittleO_log_rpow_atTop hr).def (c := 1) one_pos
  set Cb := 4 * env' * (Cκ + 1 / cκ) with hCb
  have hCb0 : 0 < Cb := by positivity
  filter_upwards [eventually_gt_atTop (max 1 (1 / cκ ^ 3)),
    hP.eventually_ge_atTop (max (max (K₀ / 128) 8) (Real.log Cb)), hlog] with M hM hPM hlM
  have hM1 : 1 < M := (le_max_left _ _).trans_lt hM
  have hM0 : 0 < M := by linarith
  have hPK : K₀ / 128 ≤ transP M := (le_max_left _ _).trans ((le_max_left _ _).trans hPM)
  have hP8 : 8 ≤ transP M := (le_max_right _ _).trans ((le_max_left _ _).trans hPM)
  have hPC : Real.log Cb ≤ transP M := (le_max_right _ _).trans hPM
  have hΛ0 : 0 ≤ Real.log M := Real.log_nonneg hM1.le
  have hΛP : Real.log M ≤ transP M := by
    rw [Real.norm_of_nonneg hΛ0, Real.norm_of_nonneg (Real.rpow_nonneg hM0.le _), one_mul,
      ← transP_eq_rpow hM0] at hlM
    exact hlM
  refine ⟨hM1, by linarith, hP8, ?_, fun Y hY1 hY2 => ?_⟩
  · have h1 : 1 / cκ ^ 3 < M := (le_max_right _ _).trans_lt hM
    have h2 : M ≤ M ^ 7 := by
      calc M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ 7 := pow_le_pow_right₀ hM1.le (by norm_num)
    have h3 : 1 / cκ ^ 3 ≤ M ^ 7 := by linarith
    rw [div_le_iff₀ (by positivity)] at h3
    linarith
  · have hY0 : 0 < Y := hc.trans_le hY1
    have hYi : Y⁻¹ ≤ 1 / cκ := by
      rw [one_div]
      exact inv_anti₀ hc hY1
    have h1 : (Y + Y⁻¹) * (4 * env') ≤ Cb * (Real.log M + 1) := by
      have hs : Y + Y⁻¹ ≤ Cκ * Real.log M + 1 / cκ := by linarith
      have hs' : Cκ * Real.log M + 1 / cκ ≤ (Cκ + 1 / cκ) * (Real.log M + 1) := by
        have : 0 ≤ 1 / cκ * Real.log M + Cκ := by positivity
        nlinarith
      calc (Y + Y⁻¹) * (4 * env') ≤ (Cκ * Real.log M + 1 / cκ) * (4 * env') :=
            mul_le_mul_of_nonneg_right hs (by positivity)
        _ ≤ (Cκ + 1 / cκ) * (Real.log M + 1) * (4 * env') :=
            mul_le_mul_of_nonneg_right hs' (by positivity)
        _ = Cb * (Real.log M + 1) := by rw [hCb]; ring
    have h2 : Cb ≤ Real.exp (transP M) := by
      rw [← Real.exp_log hCb0]
      exact Real.exp_le_exp.2 hPC
    have h3 : Real.log M + 1 ≤ Real.exp (transP M) := by
      linarith [Real.add_one_le_exp (transP M)]
    have h4 : (Y + Y⁻¹) * (4 * env') ≤ Real.exp (transP M) * Real.exp (transP M) :=
      h1.trans (mul_le_mul h2 h3 (by positivity) (Real.exp_pos _).le)
    unfold etaF
    rw [← Real.exp_mul, ← Real.exp_mul]
    calc (Y + Y⁻¹) * (4 * (env' * Real.exp (-128 * transP M * -(1 / 100 : ℝ)))) =
          (Y + Y⁻¹) * (4 * env') * Real.exp (-128 * transP M * -(1 / 100 : ℝ)) := by ring
      _ ≤ Real.exp (transP M) * Real.exp (transP M) *
          Real.exp (-128 * transP M * -(1 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (transP M + transP M + -128 * transP M * -(1 / 100 : ℝ)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-128 * transP M * -(1 / 30 : ℝ)) := Real.exp_le_exp.2 (by nlinarith)

/-- A diagonal entry of `Y(Ĥ_v − E)`: `‖Y(Ĥ_v − E)‖ ≤ t` gives `|v_z| ≤ t/Y + |E| + 4`. -/
theorem nativeOut_pot_le (Y E t : ℝ) (hY : 0 < Y) (v : Site L → ℝ)
    (h : OpNormLe (ctNative Y E v) t) (ht : 0 ≤ t) (z : Site L) : |v z| ≤ t / Y + |E| + 4 := by
  classical
  have h1 := h (Pi.single z 1)
  rw [Matrix.mulVec_single_one] at h1
  have hs : ∑ a, ‖(Pi.single z (1 : ℂ) : Site L → ℂ) a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [hs, mul_one] at h1
  have h2 : ‖ctNative Y E v z z‖ ^ 2 ≤ t ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun a => ‖(ctNative Y E v)ᵀ z a‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ z)) h1
  have h3 : ‖ctNative Y E v z z‖ ≤ t := by nlinarith [norm_nonneg (ctNative Y E v z z)]
  have hentry : ctNative Y E v z z = ((Y * ((hopping L z z).re + v z - E) : ℝ) : ℂ) := by
    simp only [ctNative, torusHam, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply,
      Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul]
    push_cast
    ring
  rw [hentry, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hY] at h3
  have hh : |(hopping L z z).re| ≤ 4 := by
    simp only [hopping, Matrix.of_apply]
    split_ifs <;> norm_num
  have h4 : |(hopping L z z).re + v z - E| ≤ t / Y := by
    rw [le_div_iff₀ hY]
    linarith
  calc |v z| = |((hopping L z z).re + v z - E) + E - (hopping L z z).re| := by ring_nf
    _ ≤ |(hopping L z z).re + v z - E| + |E| + |(hopping L z z).re| := by
        refine (abs_sub _ _).trans ?_
        linarith [abs_add_le ((hopping L z z).re + v z - E) E]
    _ ≤ t / Y + |E| + 4 := by linarith

/-- `GridSizes` is monotone in the lower bound `N₀` of the grid size. -/
theorem nativeOut_gridSizes_mono {g : GridNodes n} {γ Ng x N₀ N₀' AF : ℝ}
    (h : GridSizes L γ g Ng x N₀ AF 60) (hN : N₀' ≤ N₀) : GridSizes L γ g Ng x N₀' AF 60 :=
  ⟨h.1, h.2.1, h.2.2.1, hN.trans h.2.2.2.1, h.2.2.2.2⟩

/-! ### Proposition 19 [prop:sharp] implies (40.7) [ct:prob], (40.17) [ct:aux] -/

set_option maxHeartbeats 400000 in
-- the assembly elaborates all the constants of §40.3 in one proof context
/-- Proposition 19 [prop:sharp] implies the native output (40.7) [ct:prob], (40.17) [ct:aux]. -/
theorem ctNativeOut_of_sharp (κ C₀ C c : ℝ) (hκ : 0 < κ ∧ κ < 4) (hκS : SharpEntryHyp κ) :
    ∃ cκ Cκ : ℝ, 0 < cκ ∧ cκ ≤ Cκ ∧ CtNativeOut κ C₀ C c cκ Cκ := by
  classical
  -- the constants, in the order of §40.3
  obtain ⟨cκ, Cκ, hc0, hcC, Cm, ρ₀, κm, κp, hρ0, hρ1, hκm, h4κ, q₁, bf, Bf, mlo, mhi, hq10,
    hq11, hbf, hbB, hmlo, hmm, Klow, I1⟩ := ct_interval1 κ hκ.1 hκS
  have hκmp : κm ≤ κp := by linarith
  obtain ⟨q₂, hq20, hq21, I2⟩ := ct_interval2_reg q₁ ρ₀ bf Bf mlo mhi Cm κm κp cκ Cκ Klow
    ⟨hq10, hq11⟩ ⟨hρ0, hρ1⟩ ⟨hbf, hbB⟩ ⟨hmlo, hmm⟩ ⟨hκm, hκmp⟩ ⟨hc0, hcC⟩
  obtain ⟨q', hq'⟩ : ∃ q' : ℝ, q' = (1 + q₂) / 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 + q') / 2 := ⟨_, rfl⟩
  have hq2' : q₂ < q' := by rw [hq']; linarith
  have hq'1 : q' < 1 := by rw [hq']; linarith
  have hq'q : q' < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  have hq0 : 0 ≤ q' := by linarith
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = 2 * (⌈4 * ((1 - q)⁻¹) ^ 2⌉₊ + 5) := ⟨_, rfl⟩
  have hk : Even k ∧ 12 ≤ k ∧ 4 * ((1 - q)⁻¹) ^ 2 + 4 < (k : ℝ) / 2 := by
    subst hkdef
    have hc1 : 1 ≤ ⌈4 * ((1 - q)⁻¹) ^ 2⌉₊ :=
      Nat.one_le_ceil_iff.2 (mul_pos four_pos (pow_pos (inv_pos.2 (by linarith)) 2))
    refine ⟨⟨⌈4 * ((1 - q)⁻¹) ^ 2⌉₊ + 5, by ring⟩, by omega, ?_⟩
    have h := Nat.le_ceil (4 * ((1 - q)⁻¹) ^ 2)
    push_cast
    linarith
  obtain ⟨o₂, hko2, -, I2a⟩ := I2 (k + 20)
  obtain ⟨o₁, hko1, -, Chigh, hChigh, I1a⟩ := I1 (o₂ + 10)
  obtain ⟨env', C₀', Cn', henv, hC0', hCn', ei₂, hei, I2b⟩ :=
    I2a o₁ hko1 Chigh hChigh q' hq2' hq'1
  obtain ⟨Cc, Mc, hCc, Hc⟩ := ct_contact' q' q env' C₀' Cn' cκ Cκ o₂ o₂ ⟨hq0, hq'q, hq1⟩ henv
    hC0' hCn' ⟨hc0, hcC⟩
  obtain ⟨Cst, Ac, K₀, hCst, hAc0, HE⟩ := ct_energy q k o₂ (2 * C₀') (4 * Cn') κm κp
    ⟨by linarith, hq1⟩ hk hko2 ⟨by positivity, by positivity⟩ ⟨hκm, hκmp⟩
  obtain ⟨Ci, hCi, HI⟩ := ct_initial q k o₂ (2 * C₀') (4 * Cn') κm κp ⟨by linarith, hq1⟩
    ⟨hk.1, hk.2.1⟩ hko2 ⟨by positivity, by positivity⟩ ⟨hκm, hκmp⟩
  obtain ⟨b₀, hb₀, HA⟩ := ct_admit q₁ (min cκ 1) ⟨hq10, hq11⟩
    ⟨lt_min hc0 one_pos, min_le_right _ _⟩
  obtain ⟨AF₁, I1b⟩ := I1a (ei₂ / 2) 2 (by positivity) one_lt_two
  obtain ⟨AF₂, I2c⟩ := I2b (ei₂ / 2) (by positivity) le_rfl
  obtain ⟨AF, hAF⟩ : ∃ AF : ℝ, AF = max (max AF₁ AF₂) 0 := ⟨_, rfl⟩
  have hAF0 : 0 ≤ AF := hAF ▸ le_max_right _ _
  obtain ⟨N₁, M₁, I1F⟩ := I1b AF (hAF ▸ (le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨N₂, M₂, I2F⟩ := I2c AF (hAF ▸ (le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨Cs, hCsdef⟩ : ∃ Cs : ℝ, Cs = 128 * (Ci * (1 + Ac) + Cst + 1) + Cc + 9 := ⟨_, rfl⟩
  have hCs0 : 0 < Cs := by rw [hCsdef]; positivity
  have hrows := ct_rows cκ Cκ 2 1 1 1 1 κm 1 1 1 1 1 q₁ b₀ (1 + Cc) 1 o₂ ⟨hc0, hcC⟩
    ⟨one_pos, one_lt_two⟩ ⟨one_pos, one_pos⟩ ⟨one_pos, hκm⟩ hq11 hb₀ one_pos
  obtain ⟨M₃, hM₃⟩ := eventually_atTop.1 (hrows.and (nativeOut_rows K₀ env' cκ Cκ hc0 hcC henv))
  refine ⟨cκ, Cκ, hc0, hcC, Cs, hCs0, o₂, max (max M₁ M₂) (max Mc M₃),
    fun M hM cc hcc => ?_⟩
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM2 : M₂ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMc : Mc ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  obtain ⟨hR, hM1', hK₀P, hP8, hM7, hFrow⟩ :=
    hM₃ M ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hM0 : 0 < M := by linarith
  have hE := hcc.energy
  have hE4 : |cc.E| ≤ 4 := by linarith [hκ.1]
  -- the height `Y` and the time `j` of Proposition 19 [prop:sharp]
  obtain ⟨Y, hY1, hY2, hY3, hY4, j, hj1, hj2, I1L⟩ := I1F M hM1 cc.E hE
  refine ⟨Y, hY1, hY2, hY3, hY4, fun L _ hL c₀ Φ hΦ => ?_⟩
  have hL' : L = hostSide .transmission M := hL.trans (auxSide_eq_hostSide M)
  obtain ⟨⟨hγ0, hγ1, hγV⟩, ⟨-, hpv1, -⟩, ⟨hj0, hji, hiT, hej⟩, -, -, ⟨hvol1, hvol2⟩, -, -, -,
    hU, ⟨hβlo, hβhi, -⟩, ⟨hlogV, -⟩, ⟨-, hrb₀, -⟩, -, -, ⟨-, hTi⟩, -, ⟨-, hB6, -, hρrow⟩⟩ :=
    hR cc.E Y hY1 hY2 hY3 hY4 j hj1 hj2
  rw [← hL'] at hγV hpv1 hvol1 hvol2 hlogV hρrow
  have hY0 : 0 < Y := hc0.trans_le hY1
  have hm0 : 0 < trialMass M := nativeOut_trialMass_pos hM0
  have hη0 : 0 < etaF M := by unfold etaF; positivity
  have hη1 : etaF M ≤ 1 := by
    unfold etaF
    rw [Real.exp_le_one_iff]
    linarith
  have hσ : markProb M = Real.exp (-transP M) := rfl
  have hσ0 : 0 < markProb M := Real.exp_pos _
  have hr0 : 0 < markVar M := by unfold markVar; positivity
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = Y / trialMass M := ⟨_, rfl⟩
  rw [← hγdef] at hγ0 hγ1 hγV hvol1 hvol2 hβlo hβhi
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = etaF M ^ (100 * (o₂ + 100)) := ⟨_, rfl⟩
  rw [← hδdef] at hB6
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδη : δ ≤ etaF M := by
    rw [hδdef]
    exact pow_le_of_le_one hη0.le hη1 (by positivity)
  have hδσ : markProb M + δ ≤ Real.exp (transP M / 8) * markProb M := by
    have h1 : etaF M ≤ markProb M := by
      unfold etaF
      rw [hσ]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : 2 ≤ Real.exp (transP M / 8) := by
      linarith [Real.add_one_le_exp (transP M / 8)]
    nlinarith
  have hΦm : Measurable Φ := hΦ.1
  have hΦ2 : ∀ w x, 0 ≤ (Φ w).2 x ∧ (Φ w).2 x ≤ markProb M := by
    intro w x
    rcases hΦ.2.2.2 w x with h | ⟨_, h⟩
    · rw [h]
      exact ⟨le_rfl, hσ0.le⟩
    · rw [h]
      exact ⟨hσ0.le, le_rfl⟩
  have hσ1 : markProb M ≤ 1 := by
    rw [hσ, Real.exp_le_one_iff]
    linarith
  have hΦ1 : ∀ w x, |(Φ w).1 x| ≤ 1 := by
    intro w x
    refine (hΦ.2.2.1 w x).trans ?_
    have : Real.exp (-transP M + transP M / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    calc markProb M * Real.exp (-transP M + transP M / 2) ≤ 1 * 1 :=
          mul_le_mul hσ1 this (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  -- the window premise and `K₀ ≤ 1/γ`
  have hwin : (1 / γ) ^ 2 * Real.exp (obsTime .transmission M Y) ≤ (L : ℝ) ^ 2 := by
    rw [hγdef, hL']
    refine nativeOut_window hM0 hY0 ((nativeOut_trialMass_le hM0).trans ?_)
    have h1 : cκ ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ hc0.le hY1 3
    calc M = M * 1 := (mul_one M).symm
      _ ≤ M * (M ^ 7 * cκ ^ 3) := mul_le_mul_of_nonneg_left hM7 hM0.le
      _ = M ^ 8 * cκ ^ 3 := by ring
      _ ≤ M ^ 8 * Y ^ 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hΛ0 : 0 ≤ Real.log M := Real.log_nonneg hM1'.le
  have hpv : 1 ≤ pVol L := by linarith
  have hK0 : K₀ ≤ 1 / γ := by
    have : pVol L ≤ 1 / γ := by simpa using hvol1
    linarith
  have hT : obsTime .transmission M Y - markTime M Y ≤ trialMass M / Y := by
    have : pVol L ≤ 1 / γ := by simpa using hvol1
    rw [hγdef, one_div_div] at this
    linarith
  have hη : remVar γ (obsTime .transmission M Y) / Y ^ 2 = etaF M := by
    rw [hγdef]
    exact ct_eta_terminal M Y hM1' hY0
  -- (40.16) [ct:energy] for the four halved chord coordinates
  obtain ⟨Pseed, hPseed⟩ : ∃ Pseed : Measure (Site L → ℝ), Pseed = Measure.pi (fun _ : Site L =>
      gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-j) / Y) / trialMass M))) := ⟨_, rfl⟩
  have hPs : IsProbabilityMeasure Pseed := by rw [hPseed]; infer_instance
  obtain ⟨env, henvdef⟩ : ∃ env : ℝ, env = 4 * (env' * etaF M ^ (-(1 / 100 : ℝ))) := ⟨_, rfl⟩
  have hN : ∀ c : Fin 4, ∃ N₀ : ℝ,
      ∀ (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (Ng x : ℝ)
      (P : ∀ _ : Fin (n + 1), Measure (Site L → ℝ)) [∀ k, IsProbabilityMeasure (P k)]
      (Gr : ℕ → CellGrid L) (A : Set (GridSpace (Site L) n fun _ => Site L → ℝ)),
      GridSizes L γ g Ng x N₀ AF 60 → k₀ < k₁ → g.time k₀ = j → g.time k₁ = markTime M Y →
      g.time (Fin.last n) = obsTime .transmission M Y → P k₀ = Pseed →
      P k₁ = Measure.pi (fun _ : Site L => unifLaw (1 / 2)) →
      (∀ k, (Gr k).Comparable κm κp (ellAt (1 / γ) (gridTime g k))) →
      MeasurableSet[gridPast k₁] A →
      (∀ ω ∈ A, ∀ z, |ω.1 k₀ z| ≤ (L : ℝ) ^ 2 / Y + |cc.E| + 4) →
      ∫ ω in ctGood Y cc.E δ γ g k₀ k₁ Φ A q env (2 * C₀') (4 * Cn') o₂ Gr,
          ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y cc.E δ γ g k₀ k₁ Φ ω n))
            (ctChordCoord L c) ∂(gridMeasure P) ≤
        ∫ ω in A,
          (ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y cc.E δ γ g k₀ k₁ Φ ω k₁))
              (ctChordCoord L c) +
            Ac * (L : ℝ) ^ 2 * ctJ k (ctNode Y cc.E δ γ g k₀ k₁ Φ ω k₁)
              (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y cc.E δ γ g k₀ k₁ Φ ω k₁)))
          ∂(gridMeasure P) +
        Cst * (L : ℝ) ^ 2 * (obsTime .transmission M Y - markTime M Y) + 1 :=
    fun c => HE L Y cc.E δ γ env ((L : ℝ) ^ 2 / Y + |cc.E| + 4) j (markTime M Y)
      (obsTime .transmission M Y) AF hY0 hδ0 hγ0 hγ1 hK0 hAF0 hwin Φ hΦm
      (fun w x => ⟨hΦ1 w x, (hΦ2 w x).1, (hΦ2 w x).2.trans hσ1⟩) Pseed (ctChordCoord L c)
      (ctChordCoord_lip c) 1 one_pos
  choose Nc hNc using hN
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ,
      N = max (max N₁ N₂) (Finset.univ.sup' Finset.univ_nonempty Nc) := ⟨_, rfl⟩
  have hN1 : N₁ ≤ N := hNdef ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hN2 : N₂ ≤ N := hNdef ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hNcN : ∀ c : Fin 4, Nc c ≤ N := fun c =>
    hNdef ▸ (Finset.le_sup' Nc (Finset.mem_univ c)).trans (le_max_right _ _)
  -- the grid and the cell grids
  obtain ⟨n, g, k₀, k₁, Ng, x, hk01, h0, h1, h2, hGS⟩ :=
    ct_gridNodes_exists L γ j (markTime M Y) (obsTime .transmission M Y) N AF
      ⟨hγ0, hγ1, hγV⟩ ⟨hj0, hji, hiT⟩ hAF0
  have hG : ∀ k : ℕ, ∃ G : CellGrid L, G.Comparable κm κp (ellAt (1 / γ) (gridTime g k)) := by
    intro k
    refine ct_cellGrid_exists κm κp _ ⟨hκm, h4κ⟩ ?_
    have hv : pVol L ≤ κm / γ := hvol2
    have he : 1 ≤ Real.exp (gridTime g k / 2) :=
      Real.one_le_exp (by linarith [energy_gridTime_nonneg g k])
    unfold ellAt
    have h1 : 1 ≤ κm / γ := hpv.trans hv
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ κm / γ * Real.exp (gridTime g k / 2) := mul_le_mul h1 he zero_le_one (by positivity)
      _ = κm * (1 / γ * Real.exp (gridTime g k / 2)) := by ring
  choose Gr hGr using hG
  have hGr' : ∀ k, (Gr k).Comparable κm κp (ellAt (1 / (Y / trialMass M)) (gridTime g k)) := by
    rw [← hγdef]
    exact hGr
  -- the laws of the seeds
  obtain ⟨P, hPdef⟩ : ∃ P : Fin (n + 1) → Measure (Site L → ℝ), P = fun i =>
      if i = k₁ then Measure.pi (fun _ : Site L => unifLaw (1 / 2)) else Pseed := ⟨_, rfl⟩
  have hu : IsProbabilityMeasure (unifLaw (1 / 2)) := by
    refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;> rw [Real.volume_Icc] <;> norm_num
  have hPp : ∀ i, IsProbabilityMeasure (P i) := by
    intro i
    rw [hPdef]
    dsimp only
    split_ifs <;> infer_instance
  have hP0 : P k₀ = Pseed := by
    rw [hPdef]
    simp only [ne_of_lt hk01, ↓reduceIte]
  have hP1 : P k₁ = Measure.pi (fun _ : Site L => unifLaw (1 / 2)) := by
    rw [hPdef]
    simp only [↓reduceIte]
  have hP0' := hP0
  rw [hPseed] at hP0'
  -- the start event of the first interval, the real tests and the contact bound
  obtain ⟨m, hm1, hm2, I1G⟩ := I1L L hL'
  obtain ⟨A, hAm, hAc, hAprop⟩ := I1G n g k₀ k₁ Ng x P Gr
    (by rw [← hγdef]; exact nativeOut_gridSizes_mono hGS hN1) hk01 h0 h1 h2 hP0' hGr'
  have hreal := I2F M hM2 cc.E Y hE4 hY1 hY2 hY3 hY4 L hL' n g k₀ k₁ Ng x P Gr Φ c₀ m A
    (by rw [← hγdef]; exact nativeOut_gridSizes_mono hGS hN2) hk01 h1 h2 hGr' hΦ hm1 hm2 hAm
    hAprop
  have hcon := Hc M hMc Y hY1 hY2 cc.E hE4 L hL' j n g k₀ k₁ Φ P c₀ hΦ hej hk01 h0 h1 h2 hP0'
    hP1 Gr A hAm hreal
  have hmap := ctHist_map M Y j n g k₀ k₁ Φ hΦm P hM1' hY0 hej hk01 h0 h1 h2 hP0' hP1
  -- the bound `|V_j| ≤ B_d` on the start event
  have hBd : ∀ ω ∈ A, ∀ z, |ω.1 k₀ z| ≤ (L : ℝ) ^ 2 / Y + |cc.E| + 4 :=
    fun ω hω z => nativeOut_pot_le Y cc.E _ hY0 _ (hAprop ω hω).1 (by positivity) z
  have hgt1 : gridTime g (k₁ : ℕ) = markTime M Y := by rw [energy_gridTime_fin, h1]
  have hgtn : gridTime g n = obsTime .transmission M Y := by
    have := energy_gridTime_fin g (Fin.last n)
    rw [Fin.val_last] at this
    rw [this, h2]
  -- (40.11) [ct:initial] at the node of `i`, with the admission bound
  have hI : ∀ ω ∈ A, CtRegTests (ctNode Y cc.E δ γ g k₀ k₁ Φ ω k₁) q env (2 * C₀') (4 * Cn') o₂
      (Gr k₁) →
      (∀ c : Fin 4, ctEnergy (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω)
          (ctNode Y cc.E δ γ g k₀ k₁ Φ ω k₁)) (ctChordCoord L c) ≤
        Ci * (trialMass M / Y) * (L : ℝ) ^ 2) ∧
      ctJ k (ctNode Y cc.E δ γ g k₀ k₁ Φ ω k₁)
        (ctTwo Y δ (ctHistStr Y γ g k₀ k₁ Φ ω) (ctNode Y cc.E δ γ g k₀ k₁ Φ ω k₁)) ≤ Ci := by
    intro ω hω htests
    obtain ⟨-, hmem, hcg⟩ := hAprop ω hω
    rw [← hγdef] at hmem hcg
    set w := (Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).1 with hw
    set a := ctHistStr Y γ g k₀ k₁ Φ ω with ha
    have ha0 : ∀ x, 0 ≤ a x := fun x => (hΦ2 _ x).1
    have hpert : ∀ x, Y * (|w x| + a x + δ) ≤ markVar M ^ (100 : ℕ) := by
      intro x
      refine le_trans ?_ hU
      refine mul_le_mul_of_nonneg_left ?_ hY0.le
      have h1 := hΦ.2.2.1 (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁) x
      have h2 := (hΦ2 (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁) x).2
      have h3 : a x = (Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).2 x := rfl
      linarith
    have hpot : ctHistPot Y γ g k₀ k₁ Φ ω k₁ =
        ω.1 k₀ + Y⁻¹ • (ctGridZ g γ ω k₁ - ctGridZ g γ ω k₀) + w := by
      simp only [ctHistPot, ctHistVi, hw, sub_self, smul_zero, add_zero]
    have hy : ∀ x, markVar M ^ (1 / 5 : ℝ) < (ctNode Y cc.E δ γ g k₀ k₁ Φ ω k₁).y x := by
      intro x
      have := HA (markVar M) hr0 hrb₀ L hlogV Y cc.E δ γ (markTime M Y) (ω.1 k₀)
        (ctGridZ g γ ω k₁ - ctGridZ g γ ω k₀) w a hY0 hδ0 hγ0 ha0 hβlo hβhi hmem hcg.1
        hcg.2.2.2.2.2.2.2.2 hpert x
      simp only [ctNode]
      rw [hgt1, hpot]
      exact this
    have hβ : (ctNode Y cc.E δ γ g k₀ k₁ Φ ω k₁).β = Y ^ 2 * (etaF M + markVar M) := by
      change remVar γ (gridTime g k₁) = _
      rw [hgt1, hγdef]
      exact nativeOut_remVar_mark hM0 hY0
    have hB : ∀ x, Y * (a x + δ) ≤ (ctNode Y cc.E δ γ g k₀ k₁ Φ ω k₁).β *
        (ctNode Y cc.E δ γ g k₀ k₁ Φ ω k₁).y x := by
      intro x
      have h1 : Y * (a x + δ) ≤ Y ^ 2 * markVar M ^ (6 / 5 : ℝ) := by
        refine le_trans ?_ hB6
        have h3 : a x = (Φ (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁)).2 x := rfl
        exact mul_le_mul_of_nonneg_left (by linarith [(hΦ2
          (ctHistVi Y γ g k₀ k₁ ω, ω.1 k₁) x).2]) hY0.le
      have h65 : markVar M ^ (6 / 5 : ℝ) = markVar M * markVar M ^ (1 / 5 : ℝ) := by
        rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num, Real.rpow_add hr0, Real.rpow_one]
      have h15 : 0 < markVar M ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hr0 _
      rw [hβ]
      have hyx := hy x
      have hY2' : 0 < Y ^ 2 := by positivity
      calc Y * (a x + δ) ≤ Y ^ 2 * markVar M ^ (6 / 5 : ℝ) := h1
        _ = Y ^ 2 * markVar M * markVar M ^ (1 / 5 : ℝ) := by rw [h65]; ring
        _ ≤ Y ^ 2 * (etaF M + markVar M) * markVar M ^ (1 / 5 : ℝ) := by
            gcongr
            linarith
        _ ≤ Y ^ 2 * (etaF M + markVar M) * (ctNode Y cc.E δ γ g k₀ k₁ Φ ω k₁).y x := by
            gcongr
    have hcomp : (Gr k₁).Comparable κm κp (ellOf (ctNode Y cc.E δ γ g k₀ k₁ Φ ω k₁)) := by
      have he := energy_ellOf Y cc.E δ γ hγ0 (ctHistPot Y γ g k₀ k₁ Φ ω k₁) a 0
        (gridTime g k₁)
      simp only [ctSt, smul_zero, add_zero] at he
      have he' : ellOf (ctNode Y cc.E δ γ g k₀ k₁ Φ ω k₁) = ellAt (1 / γ) (gridTime g k₁) := he
      rw [he']
      exact hGr k₁
    obtain ⟨hEf, hJ⟩ := HI L Y cc.E δ γ (gridTime g k₁) env (ctHistPot Y γ g k₀ k₁ Φ ω k₁) a
      (Gr k₁) hY0 hδ0 hγ0 hγ1 (energy_gridTime_nonneg g _) ha0 htests hcomp hB
    refine ⟨fun c => ?_, hJ⟩
    have := hEf (ctChordCoord L c) (ctChordCoord_lip c)
    have hm : (ctRegState Y cc.E δ γ (gridTime g k₁) (ctHistPot Y γ g k₀ k₁ Φ ω k₁) a
        (-Complex.I)).m = trialMass M / Y := by
      change 1 / γ = _
      rw [hγdef, one_div_div]
    rw [hm] at this
    exact this
  -- the native output at this scale
  have hfix := nativeOut_fixed M Y cc.E δ (obsTime .transmission M Y - markTime M Y) k o₂ q env
    (2 * C₀') (4 * Cn') Ci Ac Cst Cc Cs g k₀ k₁ Φ c₀ hΦ P Gr A hY0 hδ0
    (by rw [← hγdef]; exact hγ0) (by rw [← hγdef]; exact hγ1) hk01
    hmap (by rw [← hγdef, hgtn]; exact hη) hAm hAc
    (by rw [hδdef, henvdef]; exact hcon)
    (fun A' hA' hsub c => by
      rw [← hγdef]
      exact hNc c n g k₀ k₁ Ng x P Gr A' (nativeOut_gridSizes_mono hGS (hNcN c)) hk01 h0 h1 h2
        hP0 hP1 hGr hA' fun ω hω z => hBd ω (hsub hω) z)
    (by rw [← hγdef]; exact hI) hT hρrow
    (by rw [henvdef]; exact hFrow Y hY1 hY2) (by rw [hCsdef]) hCi.le hAc0.le hCst.le hCc.le
  obtain ⟨hInt, hO1, hO2⟩ := hfix
  rw [← hδdef]
  exact ⟨hInt, hO1, hO2, fun w hw => ctScat_contract (torusHam L w.1)
    (nativeOut_torusHam_symm w.1) w.2 hw cc.E δ (etaF M) hδ0 hη0.le⟩

end Anderson2D.Native
