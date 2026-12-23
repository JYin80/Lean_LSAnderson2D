module

public import Anderson2D.Return.TransferSquares
public import Anderson2D.Stage.BorelJoinStep
public import Anderson2D.Stage.ConjPassiveProb
public import Anderson2D.Stage.PropAssembly

/-!
# Proposition 8 with the late lines

Proposition 8 [wa:prop] with the bounded active mixed norm from `51 log 𝔪` and the pencil bounds
on every reached history, as §§24–28 read it.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.Regrade

variable {l : ℕ} [NeZero l]

/-- The late lines at one state of time `s`: `‖C‖_mix ≤ C_x` from `51 log 𝔪` ((26.2) [low:B:2])
and the pencil bounds `‖G⁻¹‖ ≤ 𝔟^d`, `β⁻¹ ≤ 𝔪^{61+d}`. -/
def LateLines (d : RespData l) (𝔪 𝔟 s Cx : ℝ) : Prop :=
  (51 * Real.log 𝔪 ≤ s → MixLe d.mass d.C Cx) ∧ IsUnit d.G.det ∧ OpNormLe d.G⁻¹ (𝔟 ^ dExp) ∧
    1 / d.β ≤ 𝔪 ^ (61 + dExp)

/-- The conclusion of Proposition 8 [wa:prop] on one frame, as in `StageTail`, with start and
rejection probabilities `p₀`, `r`, and on reached histories the late lines at every node and
incoming state and `JumpHyp` at every incoming state. -/
def CentralRun (cg Ca Bc Bs CP Cx : ℝ) (Cm Cv : ℕ → ℝ) (Mo : ℕ) (aρ Cc aS aEnd bS Cs : ℝ)
    (jmax : ℕ) (C ϑ 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ) (Fam : Finset (Site l → ℝ)) (p₀ r : ℝ) : Prop :=
  ∀ (κ : Type),
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let Δ := C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)
  let s₀ := dExp * Real.log 𝔟
  let Λ := Real.log 𝔪
  let A := capA (𝔪 / m.im) 𝔟 s₀
  let B := capB Bs (𝔪 / m.im) 𝔟 s₀
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let c₀ := d₀.β / d₀.m
  let Good : RespData l → ℝ → Prop := fun d s =>
    Ordinary d d₀ c₀ s m 𝔟 Λ (A s) (B s) CP C Δ ∧ SpatialFirst d ↑Fam aS bS (capLen 𝔟 s₀ s) C ∧
    (31 * Λ ≤ s → SpatialLate d aS bS (capLen 𝔟 s₀ s) C ∧ ∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ Cm m')
  let GoodPre : RespData l → ℝ → Prop := fun d s =>
    Good d s ∧ SpatialFirst d ↑Fam aEnd bS (capLen 𝔟 s₀ s) C
  let Term : RespData l → Prop := fun d =>
    SpatialEnd d aS bS 1 C ∧ ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (Cv v')
  let Start : Set (GridSpace (Site l) n Ωs) :=
    startEvent' E 𝔪 𝔟 cg ρ Ca Cs Bc jmax m g (k 0) ∩ startPot 𝔪 g (k 0)
  let GoodSet : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ → Set (GridSpace (Site l) n Ωs) :=
    fun c j => {ω |
      (∀ i, k j ≤ i → i ≤ k (j + 1) → (stageRoot' E 𝔪 𝔟 ρ m g c k ω i).isSome ∧
        Good (stageData' E 𝔪 𝔟 ρ m g c k ω i) (gridTime g i)) ∧
      (stagePreRoot' E 𝔪 𝔟 ρ m g c k ω (j + 1)).isSome ∧
      GoodPre (stagePre' E 𝔪 𝔟 ρ m g c k ω (j + 1)) (gridTime g (k (j + 1))) ∧
      (j + 1 = N → Term (stageData' E 𝔪 𝔟 ρ m g c k ω (k N)))}
  ∃ T : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ → Set (GridSpace (Site l) n Ωs),
  TestCausal' T ∧
  ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κ,
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i)) →
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) →
  (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' E 𝔪 𝔟 ρ m g c k ω j)) →
  (∀ j ω, j ≤ N → CellGeom (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
  let Pass : ℕ → Set (GridSpace (Site l) n Ωs) := fun j => GoodSet c j ∩ T c j
  1 - p₀ ≤ (gridMeasure P).real (stageReached Start Pass 0) ∧
  (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (T c j)) ∧
  (∀ j ≤ N, MeasurableSet[gridPast (k j)] (stageReached Start Pass j)) ∧
  (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (stageRej Start Pass j)) ∧
  (∀ j < N, stageReached Start Pass (j + 1) =
    stageReached Start Pass j ∩ (stageRej Start Pass j)ᶜ) ∧
  (∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j))
    (stageReached Start Pass j ∩ stageRej Start Pass j) r) ∧
  (∀ j ≤ N, ∀ ω ∈ stageReached Start Pass j,
    (∀ i, k 0 ≤ i → i ≤ k j → Good (stageData' E 𝔪 𝔟 ρ m g c k ω i) (gridTime g i)) ∧
    ∀ j' ≤ j, GoodPre (stagePre' E 𝔪 𝔟 ρ m g c k ω j') (gridTime g (k j'))) ∧
  (∀ j ≤ N, ∀ ω ∈ stageReached Start Pass j,
    (∀ i, k 0 ≤ i → i ≤ k j → LateLines (stageData' E 𝔪 𝔟 ρ m g c k ω i) 𝔪 𝔟 (gridTime g i) Cx) ∧
    ∀ j' ≤ j, LateLines (stagePre' E 𝔪 𝔟 ρ m g c k ω j') 𝔪 𝔟 (gridTime g (k j')) Cx ∧
      Stage.JumpHyp (stagePre' E 𝔪 𝔟 ρ m g c k ω j') d₀ c₀ (gridTime g (k j')) 𝔪 𝔟
        (A (gridTime g (k j'))) (B (gridTime g (k j'))) C aEnd bS
        (capLen 𝔟 s₀ (gridTime g (k j')))) ∧
  ∀ ω ∈ stageReached Start Pass N, Term (stageData' E 𝔪 𝔟 ρ m g c k ω (k N))

/-- Proposition 8 [wa:prop] with the late lines: the quantifier order of `StageProp''`, and `C_x`
with `C_{m'}, C'_{v'}`. -/
def StagePropG (aE cg Cg : ℝ) : Prop :=
  ∃ Ca Bc Bs CP : ℝ, 0 < Ca ∧ 0 < Bc ∧ 0 < Bs ∧ 0 < CP ∧
  ∀ Ab : ℝ, 1 ≤ Ab → ∃ (Cm Cv : ℕ → ℝ) (Cx : ℝ),
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc →
  ∃ aS aEnd bS L₀s : ℝ, 0 < aS ∧ aS < aEnd ∧ 0 < bS ∧ bS < 1 ∧ 0 < L₀s ∧
  ∀ L₀ : ℝ, L₀s ≤ L₀ →
  ∃ (Cs : ℝ) (jmax : ℕ) (C ϑ Ag 𝔪₀ : ℝ), 0 < Cs ∧ 0 < C ∧ 0 < ϑ ∧
  ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  StageFrame aE cg Cg Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
  ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
  CentralRun cg Ca Bc Bs CP Cx Cm Cv Mo aρ Cc aS aEnd bS Cs jmax C ϑ 𝔪 𝔟 l E m P g N k Fam
    (2 * 𝔪 ^ (-DS)) (𝔪 ^ (-DS))

/-! ### The increment test at every node of a stage -/

section Increment

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The increment test of stage `j` of Proposition 8 [wa:prop] at every node: the potential moves
from the stage start to every node of the stage by at most `𝔪^{−.4}` at every site. -/
def centralExport_incr (𝔪 : ℝ) (g : GridNodes n) (k : ℕ → ℕ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ i, k j ≤ i → i ≤ k (j + 1) → ∀ x,
    |gridX g (1 / 𝔪) i ω x - gridX g (1 / 𝔪) (k j) ω x| ≤ 𝔪 ^ (-(0.4 : ℝ))}

omit [NeZero l] in
/-- The potential at a node is measurable for the past at every later node. -/
private theorem ce_past (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) (x : Site l) :
    Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

/-- The increments of the potential after the node `a` are measurable for the future at `a`. -/
private theorem ce_future (g : GridNodes n) (γ : ℝ) {a i : ℕ} (hai : a ≤ i) (hi : i ≤ n)
    (x : Site l) :
    Measurable[gridFuture a]
      (fun ω : GridSpace (Site l) n Ωs => gridX g γ i ω x - gridX g γ a ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridFuture a
  induction i, hai using Nat.le_induction with
  | base => simp
  | succ i hai ih =>
    have hin : i < n := hi
    have e : (fun ω : GridSpace (Site l) n Ωs => gridX g γ (i + 1) ω x - gridX g γ a ω x) =
        fun ω => (gridX g γ i ω x - gridX g γ a ω x) +
          Real.sqrt (g.stepVarN γ i) * ω.2.1 ⟨i, hin⟩ x := by
      funext ω
      have h := congrFun (gridX_succ_sub g γ i hin ω) x
      simp only [Pi.sub_apply, drawAt, hin, ↓reduceDIte] at h
      linarith
    rw [e]
    have hd : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨i, hin⟩) :=
      Measurable.of_comap_le (le_sup_of_le_left (le_sup_of_le_right
        (le_iSup₂_of_le (⟨i, hin⟩ : Fin n) hai le_rfl)))
    exact (ih hin.le).add (((measurable_pi_apply x).comp hd).const_mul _)

/-- The potential leaves the ball of radius `𝔪^{−.4}` around its value at the node `a` before the
node `b` with probability at most `2l²e^{−𝔪^{.2}/2}` given any past event at `a`. -/
private theorem ce_jfb (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {k : ℕ → ℕ} {j : ℕ} (hk : k j < k (j + 1))
    (hn : k (j + 1) ≤ n) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k j))
      (centralExport_incr 𝔪 g k j : Set (GridSpace (Site l) n Ωs))ᶜ
      (2 * (l : ℝ) ^ 2 * Real.exp (-(𝔪 ^ (0.2 : ℝ)) / 2)) := by
  intro A hA
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪
  have hx : (0 : ℝ) ≤ 𝔪 ^ (0.1 : ℝ) := Real.rpow_nonneg h𝔪.le _
  set Bad : Set (GridSpace (Site l) n Ωs) := (centralExport_incr 𝔪 g k j)ᶜ with hBad
  have hmeas : MeasurableSet[gridFuture (k j)] Bad := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridFuture (k j)
    refine MeasurableSet.compl ?_
    have e : (centralExport_incr 𝔪 g k j : Set (GridSpace (Site l) n Ωs)) =
        ⋂ i : ℕ, ⋂ _ : k j ≤ i, ⋂ _ : i ≤ k (j + 1), ⋂ x : Site l,
          {ω | |gridX g (1 / 𝔪) i ω x - gridX g (1 / 𝔪) (k j) ω x| ≤ 𝔪 ^ (-(0.4 : ℝ))} := by
      ext ω
      simp [centralExport_incr]
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun h1 => MeasurableSet.iInter
      fun h2 => MeasurableSet.iInter fun x => measurableSet_le
        (continuous_abs.measurable.comp (ce_future g (1 / 𝔪) h1 (h2.trans hn) x)) measurable_const
  have hind : gridMeasure P (A ∩ Bad) = gridMeasure P A * gridMeasure P Bad :=
    (Indep_iff _ _ _).1 (gridFuture_indep P (k j)) A Bad hA hmeas
  rw [hind, mul_comm]
  gcongr
  have hfl := conjPassiveProb_fluct (l := l) P g hγ hk hn hx
  have e2 : -(𝔪 ^ (0.1 : ℝ)) ^ 2 / 2 = -(𝔪 ^ (0.2 : ℝ)) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪.le]
    norm_num
  rw [e2] at hfl
  refine (measure_mono fun ω hω => ?_).trans hfl
  simp only [hBad, centralExport_incr, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
    not_le] at hω
  obtain ⟨i, h1, h2, x, h3⟩ := hω
  refine ⟨i, h1, h2, x, lt_of_le_of_lt ?_ h3⟩
  have hV := Real.sqrt_le_sqrt (stb_sum_stepVar g hγ.le (k j) (k (j + 1)))
  refine (mul_le_mul_of_nonneg_left hV hx).trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg_one, ← Real.rpow_mul h𝔪.le,
    ← Real.rpow_add h𝔪]
  norm_num

/-- `256 𝔪^e e^{−𝔪^{.2}/2} ≤ 1` for large `𝔪`. -/
private theorem ce_num (e : ℝ) :
    ∃ M : ℝ, ∀ 𝔪 : ℝ, M ≤ 𝔪 → 256 * (𝔪 ^ e * Real.exp (-(𝔪 ^ (0.2 : ℝ)) / 2)) ≤ 1 := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 * e) (1 / 2)
    (by norm_num)).comp (tendsto_rpow_atTop (show (0 : ℝ) < 0.2 by norm_num))).const_mul 256
  rw [mul_zero] at h
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (h.eventually (eventually_le_nhds one_pos))
  refine ⟨max M 0, fun 𝔪 h1 => le_of_eq_of_le ?_ (hM 𝔪 (le_of_max_le_left h1))⟩
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul (le_of_max_le_right h1), show (0.2 : ℝ) * (5 * e) = e by ring,
    show -(𝔪 ^ (0.2 : ℝ)) / 2 = -(1 / 2) * 𝔪 ^ (0.2 : ℝ) by ring]

/-- The increment tests at every node are tests of rate `𝔪^{−D_*}/128` for large `𝔪`, on every torus
of side at most `𝔪^{B₀+1}`, every grid and every increasing sequence of stage nodes: they read no
correction, are events of the past at the end of the stage, and fail given the past at the stage
start with probability `O(l²e^{−𝔪^{.2}/2})`, whatever the number of nodes. -/
theorem centralExport_incr_tests (B₀ DS : ℝ) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (k : ℕ → ℕ)
      (N : ℕ), StrictMono k → k N ≤ n → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop,
      prop_Tests (𝔪 ^ (-DS) / 128) P k N Hyp fun _ j => centralExport_incr 𝔪 g k j := by
  obtain ⟨M, hM⟩ := ce_num (2 * B₀ + 2 + DS)
  refine ⟨max M 1, fun 𝔪 h𝔪 l _ n Ωs _ P _ g k N hk hkN hlB Hyp => ?_⟩
  have hnum := hM 𝔪 (le_of_max_le_left h𝔪)
  have h𝔪0 : 0 < 𝔪 := one_pos.trans_le (le_of_max_le_right h𝔪)
  have hn : ∀ j < N, k (j + 1) ≤ n := fun j hj => (hk.monotone (Nat.succ_le_of_lt hj)).trans hkN
  refine ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ => ⟨fun j hj => ?_, fun j hj =>
    stb_jfb_le ?_ (ce_jfb P g h𝔪0 (hk (Nat.lt_succ_self j)) (hn j hj))⟩⟩
  · have e : (centralExport_incr 𝔪 g k j : Set (GridSpace (Site l) n Ωs)) =
        ⋂ i : ℕ, ⋂ _ : k j ≤ i, ⋂ _ : i ≤ k (j + 1), ⋂ x : Site l,
          {ω | |gridX g (1 / 𝔪) i ω x - gridX g (1 / 𝔪) (k j) ω x| ≤ 𝔪 ^ (-(0.4 : ℝ))} := by
      ext ω
      simp [centralExport_incr]
    beta_reduce
    rw [e]
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun h1 => MeasurableSet.iInter
      fun h2 => MeasurableSet.iInter fun x => measurableSet_le (continuous_abs.measurable.comp
        ((ce_past g (1 / 𝔪) h2 x).sub (ce_past g (1 / 𝔪) (h1.trans h2) x))) measurable_const
  · have hl2 : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2
      rwa [← Real.rpow_natCast (𝔪 ^ (B₀ + 1)) 2, ← Real.rpow_mul h𝔪0.le,
        show (B₀ + 1) * ((2 : ℕ) : ℝ) = 2 * B₀ + 2 by push_cast; ring] at h
    have hDS0 : 0 < 𝔪 ^ DS := Real.rpow_pos_of_pos h𝔪0 _
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2 zero_le_two)
      (Real.exp_nonneg _)).trans ?_
    rw [Real.rpow_neg h𝔪0.le, le_div_iff₀ (by norm_num : (0 : ℝ) < 128), ← one_div,
      le_div_iff₀ hDS0]
    refine le_of_eq_of_le ?_ hnum
    rw [Real.rpow_add h𝔪0 (2 * B₀ + 2) DS]
    ring

omit [NeZero l] in
/-- On the start test and the increment tests of the stages `< J` the potential is at most
`(1 + J)𝔪^{−.4}` at every node of `[k_0, k_J]`. -/
theorem centralExport_potential {𝔪 : ℝ} {g : GridNodes n} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (h0 : ω ∈ startPot 𝔪 g (k 0)) (hk : Monotone k)
    {J : ℕ} (hT : ∀ j < J, ω ∈ centralExport_incr 𝔪 g k j) {i : ℕ} (hi : k 0 ≤ i) (hiJ : i ≤ k J)
    (x : Site l) : |gridX g (1 / 𝔪) i ω x| ≤ (1 + J) * 𝔪 ^ (-(0.4 : ℝ)) := by
  induction J generalizing i with
  | zero =>
    obtain rfl : i = k 0 := le_antisymm hiJ hi
    simpa using h0 x
  | succ J ih =>
    have ha : 0 ≤ 𝔪 ^ (-(0.4 : ℝ)) := (abs_nonneg _).trans (h0 x)
    have ih' := fun {i : ℕ} => ih (i := i) fun j hj => hT j (Nat.lt_succ_of_lt hj)
    push_cast
    rcases le_total i (k J) with h | h
    · have := ih' hi h
      linarith
    · have h3 := ih' (hk (Nat.zero_le J)) le_rfl
      have h4 := hT J (Nat.lt_succ_self J) i h hiJ x
      have h5 := abs_sub_abs_le_abs_sub (gridX g (1 / 𝔪) i ω x) (gridX g (1 / 𝔪) (k J) ω x)
      linarith

end Increment

/-! ### The pencil at the nodes -/

section Pencil

/-- The operator norm of a finite sum. -/
private theorem ce_opSum (A : ℕ → Matrix (Site l) (Site l) ℂ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ i < n, OpNormLe (A i) t) : OpNormLe (∑ i ∈ Finset.range n, A i) (n * t) := by
  open scoped Matrix.Norms.L2Operator in
  have h : ‖∑ i ∈ Finset.range n, A i‖ ≤ ∑ i ∈ Finset.range n, t :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
      lateSmoothSteps_norm_le ht (hA i (Finset.mem_range.1 hi)))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact (lateSmoothSteps_opNormLe_iff (mul_nonneg (Nat.cast_nonneg n) ht)).2 h

/-- The bound of one installed correction at `C_J = 2`, `β ≤ 𝔪^{−1/2}`:
`1.3·2^{1.735}𝔟^{.735d − b_c}β^{.265} ≤ 6𝔪^{−.13}`. -/
private theorem ce_corr {𝔪 𝔟 β : ℝ} (h𝔪 : 1 ≤ 𝔪) (h𝔟 : 1 ≤ 𝔟) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 𝔪 ^ (-(1 / 2) : ℝ)) :
    1.3 * (2 : ℝ) ^ (1.735 : ℝ) * 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) * β ^ (0.265 : ℝ) ≤
      6 * 𝔪 ^ (-(0.13 : ℝ)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h5 : β ^ (0.265 : ℝ) ≤ 𝔪 ^ (-(0.13 : ℝ)) := by
    refine (Real.rpow_le_rpow hβ0 hβ (by norm_num)).trans ?_
    rw [← Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪 (by norm_num)
  have h6 : 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) ≤ 1 := by
    rw [← Real.rpow_add h𝔟0]
    exact Real.rpow_le_one_of_one_le_of_nonpos h𝔟 (by norm_num [dExp, bcExp])
  have h7 : (2 : ℝ) ^ (1.735 : ℝ) ≤ 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two
      (show (1.735 : ℝ) ≤ ((2 : ℕ) : ℝ) by norm_num)).trans_eq ?_
    rw [Real.rpow_natCast]
    norm_num
  have h8 : 1.3 * (2 : ℝ) ^ (1.735 : ℝ) * (𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp)) ≤ 6 * 1 :=
    mul_le_mul (by linarith) h6 (mul_nonneg (Real.rpow_nonneg h𝔟0.le _)
      (Real.rpow_nonneg h𝔟0.le _)) (by norm_num)
  have h9 := mul_le_mul h8 h5 (Real.rpow_nonneg hβ0 _) (by norm_num)
  linear_combination h9

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The field of a base state against `m/Y`: it is not zero, `|y − 1| ≤ Δ`, and the unscaled field
is at most `|m| + Y/4`. -/
private theorem ce_field {H0 : Matrix (Site l) (Site l) ℂ} {E γ Δ : ℝ} {m : ℂ}
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ} (hY : 0 < m.im) (hΔ : Δ ≤ 1 / 4)
    (h : ∀ x, ‖(baseData H0 E γ m.im p ν).ν x - m / (m.im : ℂ)‖ ≤ Δ) (x : Site l) :
    ‖ν x‖ ≤ ‖m‖ + m.im / 4 := by
  have h2 := (norm_le_norm_add_norm_sub' ((baseData H0 E γ m.im p ν).ν x)
    (m / (m.im : ℂ))).trans (add_le_add le_rfl ((h x).trans hΔ))
  change ‖ν x / (m.im : ℂ)‖ ≤ _ at h2
  rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY,
    add_mul, div_mul_cancel₀ _ hY.ne'] at h2
  linarith

/-- A field near `m/Y` is not zero. -/
private theorem ce_ne_zero {d : RespData l} {Δ : ℝ} {m : ℂ} (hY : 0 < m.im) (hΔ : Δ ≤ 1 / 4)
    (h : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) : d.ν ≠ 0 := by
  intro h0
  have h1 := abs_le.1 (rowNode_y hY h 0)
  have h2 : d.y 0 = 0 := by
    change (d.ν 0).im = 0
    rw [h0]
    simp
  rw [h2] at h1
  linarith [h1.1]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state at a node from `k_0` on, with the corrections of the joins up to the last one. -/
private theorem ce_data_eq (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) :
    stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i =
      baseData (stageBaseE m.im ℰ ω (lastJoin k i + 1)) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) i ω, gridTime g i) ((stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i).getD 0) := by
  rw [stageDataE, ite_eq_right (not_lt.2 hi)]

/-- The pencil bound at a node of `[k_0, k_J]` for one realization: from the field line at the node,
the potential at most one there, and `‖G⁻¹‖ ≤ 𝔟^d` with the field line at the incoming states of the
joins up to `J`, the matrix `G` is invertible with `‖G⁻¹‖ ≤ 12 max(1, Y)`. -/
private theorem ce_pencil {E 𝔪 𝔟 ρ Δ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ} {N J i : ℕ}
    {ω : GridSpace (Site l) n Ωs} (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (h𝔪 : 1 ≤ 𝔪)
    (h𝔟 : 1 < 𝔟) (hY : 0 < m.im) (hY2 : m.im ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ)) (hm : ‖m‖ + m.im / 4 ≤ 𝔪)
    (hE : |E| ≤ 5) (hΔ : Δ ≤ 1 / 4) (hS : ((N : ℝ) + 1) * (6 * 𝔪 ^ (-(0.13 : ℝ))) ≤ 1)
    (hℰ : CorrNormLe (stagePreE E 𝔪 𝔟 ρ m g ℰ k) ℰ 𝔟 2 N) (hJ : J ≤ N)
    (hpre : ∀ j ≤ J, (∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j).ν x - m / (m.im : ℂ)‖ ≤ Δ) ∧
      OpNormLe (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j).G⁻¹ (𝔟 ^ dExp))
    (hi : k 0 ≤ i) (hiJ : i ≤ k J) (hX : ∀ x, |gridX g (1 / 𝔪) i ω x| ≤ 1)
    (hν : ∀ x, ‖(stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).ν x - m / (m.im : ℂ)‖ ≤ Δ) :
    IsUnit (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).G.det ∧
      OpNormLe (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).G⁻¹ (12 * max 1 m.im) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hrem : ∀ t : ℝ, 0 ≤ t → 0 ≤ remVar (1 / 𝔪) t ∧ remVar (1 / 𝔪) t ≤ 1 / 𝔪 := fun t ht =>
    ⟨mul_nonneg (one_div_nonneg.2 h𝔪0.le) (Real.exp_nonneg _),
      mul_le_of_le_one_right (one_div_nonneg.2 h𝔪0.le) (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))⟩
  have hroot : RootState (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) :=
    ((prop_asm_data_state E 𝔪 𝔟 ρ m g hs hk h𝔪0 hY h𝔟 ω hi).resolve_right
      fun h => ce_ne_zero hY hΔ hν h.2).2
  have hq : lastJoin k i ≤ J := by
    have h1 : k (lastJoin k i) ≤ i :=
      Nat.findGreatest_spec (P := fun j => k j ≤ i) (Nat.zero_le i) hi
    exact hk.le_iff_le.1 (h1.trans hiJ)
  rw [ce_data_eq E 𝔪 𝔟 ρ m g ℰ k ω hi] at hν hroot ⊢
  set μ := (stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i).getD 0
  set S : Matrix (Site l) (Site l) ℂ :=
    (∑ j ∈ Finset.range (lastJoin k i + 1), ℰ j ω).map Complex.ofReal with hSd
  have hbase : stageBaseE m.im ℰ ω (lastJoin k i + 1) =
      hopping l + ((m.im⁻¹ : ℝ) : ℂ) • S := rfl
  have h6 : 0 ≤ 6 * 𝔪 ^ (-(0.13 : ℝ)) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg h𝔪0.le _)
  -- each installed correction is small
  have hℰn : ∀ j < lastJoin k i + 1, OpNormLe ((ℰ j ω).map Complex.ofReal)
      (6 * 𝔪 ^ (-(0.13 : ℝ))) := by
    intro j hj
    obtain ⟨a1, a2⟩ := hpre j (by omega)
    have h1 := hℰ j ω (by omega) (fun x => by
      have h := abs_le.1 ((rowNode_y hY a1 x).trans hΔ)
      constructor
      · norm_num
        linarith [h.1]
      · linarith [h.2]) a2
    have hβ : (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j).β =
        m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k j)) := rfl
    obtain ⟨b1, b2⟩ := hrem _ (stb_time_nonneg g (k j))
    have hβ0 : 0 ≤ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j).β := by
      rw [hβ]
      exact mul_nonneg (sq_nonneg _) b1
    have hβle : (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j).β ≤ 𝔪 ^ (-(1 / 2) : ℝ) := by
      rw [hβ]
      refine (mul_le_mul hY2 b2 b1 (Real.rpow_nonneg h𝔪0.le _)).trans_eq ?_
      rw [one_div 𝔪, ← Real.rpow_neg_one 𝔪, ← Real.rpow_add h𝔪0]
      norm_num
    refine lateSteps_opNormLe_mono h1 ?_ (ce_corr h𝔪 h𝔟.le hβ0 hβle)
    have h𝔟0 : 0 ≤ 𝔟 := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg h𝔟0 _)) (Real.rpow_nonneg h𝔟0 _)) (Real.rpow_nonneg hβ0 _)
  have hS1 : OpNormLe S 1 := by
    have e : S = ∑ j ∈ Finset.range (lastJoin k i + 1), (ℰ j ω).map Complex.ofReal := by
      rw [hSd]
      ext a b
      simp only [Matrix.map_apply, Matrix.sum_apply, Complex.ofReal_sum]
    rw [e]
    refine lateSteps_opNormLe_mono (ce_opSum _ _ h6 hℰn) (mul_nonneg (Nat.cast_nonneg _) h6)
      ((mul_le_mul_of_nonneg_right ?_ h6).trans hS)
    push_cast
    have : (lastJoin k i : ℝ) ≤ N := by exact_mod_cast hq.trans hJ
    linarith
  rw [hbase] at hν hroot ⊢
  refine BorelJoinStep_incoming S E (1 / 𝔪) m.im hY _ μ (one_div_pos.2 h𝔪0) hroot hS1 hX hE
    fun x => ?_
  obtain ⟨b1, b2⟩ := hrem _ (stb_time_nonneg g i)
  refine (mul_le_mul b2 ((ce_field hY hΔ hν x).trans hm) (norm_nonneg _)
    (one_div_nonneg.2 h𝔪0.le)).trans_eq ?_
  exact one_div_mul_cancel h𝔪0.ne'

/-- The size conditions on `𝔪` of the pencil and of the mixed norm. -/
private theorem ce_sizes (c₀ C₀ Ab L₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hL₀ : 0 < L₀) : ∃ M : ℝ, ∀ 𝔪 : ℝ, M ≤ 𝔪 →
      16 ≤ 𝔪 ∧ 4 * C₀ + 2 * C₀ * Real.log 𝔪 ≤ 𝔪 / 2 ∧
      2 * C₀ + C₀ * Real.log 𝔪 ≤ 𝔪 ^ (1 / 4 : ℝ) ∧
      12 * (1 + 2 * C₀ + C₀ * Real.log 𝔪) ≤ 𝔪 ^ (dExp / Ab) ∧
      1 + 60 / L₀ * Real.log 𝔪 ≤ 𝔪 ^ (0.4 : ℝ) ∧
      6 * (1 + 60 / L₀ * Real.log 𝔪) ≤ 𝔪 ^ (0.13 : ℝ) ∧ (c₀ ^ 2)⁻¹ ≤ 𝔪 ^ dExp ∧
      c₀⁻¹ ^ (0.17 : ℝ) * Real.exp (0.018 * L₀) ≤ 𝔪 ^ (0.01 : ℝ) := by
  have hd : 0 < dExp := by norm_num [dExp]
  have hL : 0 ≤ 60 / L₀ := by positivity
  obtain ⟨m₁, -, h1⟩ := stb_log_large (K0 := 4 * C₀) (K1 := 2 * C₀) (K2 := 2) (e := 1)
    (by positivity) (by positivity) two_pos one_pos
  obtain ⟨m₂, -, h2⟩ := stb_log_large (K0 := 2 * C₀) (K1 := C₀) (K2 := 1) (e := 1 / 4)
    (by positivity) hC₀.le one_pos (by norm_num)
  obtain ⟨m₃, -, h3⟩ := stb_log_large (K0 := 1 + 2 * C₀) (K1 := C₀) (K2 := 12) (e := dExp / Ab)
    (by positivity) hC₀.le (by norm_num) (div_pos hd (by linarith))
  obtain ⟨m₄, -, h4⟩ := stb_log_large (K0 := 1) (K1 := 60 / L₀) (K2 := 1) (e := 0.4)
    zero_le_one hL one_pos (by norm_num)
  obtain ⟨m₅, -, h5⟩ := stb_log_large (K0 := 1) (K1 := 60 / L₀) (K2 := 6) (e := 0.13)
    zero_le_one hL (by norm_num) (by norm_num)
  obtain ⟨m₆, -, h6⟩ := stb_log_large (K0 := (c₀ ^ 2)⁻¹) (K1 := 0) (K2 := 1) (e := dExp)
    (by positivity) le_rfl one_pos hd
  obtain ⟨m₇, -, h7⟩ := stb_log_large (K0 := c₀⁻¹ ^ (0.17 : ℝ) * Real.exp (0.018 * L₀)) (K1 := 0)
    (K2 := 1) (e := 0.01) (by positivity) le_rfl one_pos (by norm_num)
  refine ⟨max (max 16 m₁) (max (max m₂ m₃) (max (max m₄ m₅) (max m₆ m₇))), fun 𝔪 h => ?_⟩
  simp only [max_le_iff] at h
  obtain ⟨⟨n0, n1⟩, ⟨n2, n3⟩, ⟨n4, n5⟩, n6, n7⟩ := h
  have a1 := h1 𝔪 n1
  have a2 := h2 𝔪 n2
  have a3 := h3 𝔪 n3
  have a4 := h4 𝔪 n4
  have a5 := h5 𝔪 n5
  have a6 := h6 𝔪 n6
  have a7 := h7 𝔪 n7
  rw [Real.rpow_one] at a1
  exact ⟨n0, a1, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- `1 < 𝔟` and `𝔪^{d/A_b} ≤ 𝔟^d` from `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem ce_base {𝔪 𝔟 Ab : ℝ} (h𝔪 : 1 < 𝔪) (h𝔟 : 0 < 𝔟) (hAb : 1 ≤ Ab)
    (h : 𝔪 ≤ 𝔟 ^ Ab) : 1 < 𝔟 ∧ 𝔪 ^ (dExp / Ab) ≤ 𝔟 ^ dExp := by
  have hAb0 : 0 < Ab := by linarith
  constructor
  · by_contra h'
    have := Real.rpow_le_one h𝔟.le (not_lt.1 h') hAb0.le
    linarith
  · have h2 := Real.rpow_le_rpow (by linarith) h (show 0 ≤ dExp / Ab from
      div_nonneg (by norm_num [dExp]) hAb0.le)
    rwa [← Real.rpow_mul h𝔟.le, mul_div_cancel₀ _ hAb0.ne'] at h2

omit [NeZero l] in
/-- The number of stages: `N L₀ ≤ s_w`. -/
private theorem ce_stages {g : GridNodes n} {L₀ s₀ sw : ℝ} {N : ℕ} {k : ℕ → ℕ}
    (h : IsStageDiv g L₀ s₀ sw N k) : (N : ℝ) * L₀ ≤ sw := by
  have h1 : ∑ i ∈ Finset.range N, L₀ ≤
      ∑ i ∈ Finset.range N, (gridTime g (k (i + 1)) - gridTime g (k i)) :=
    Finset.sum_le_sum fun i hi => (h.2.2.2.2 i (Finset.mem_range.1 hi)).1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub (fun i => gridTime g (k i)), h.2.2.2.1] at h1
  linarith [stb_time_nonneg g (k 0)]

/-- The pencil bounds of the late lines over a frame with R1, R2, R5 at large `𝔪`: on a history of
the start test that passes the increment tests of the stages `< J`, with the field line at the node
and the field line and `‖G⁻¹‖ ≤ 𝔟^d` at the incoming states of the joins up to `J`, every node of
`[k_0, k_J]` has an invertible `G` with `‖G⁻¹‖ ≤ 𝔟^d` and `β⁻¹ ≤ 𝔪^{61+d}`. -/
theorem centralExport_pencil {U : UnitFrame} {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hB : U.BaseOK) (hR : U.RootOK c₀ C₀) (hD : U.DeltaOK) {Ab : ℝ} (hAb : 1 ≤ Ab)
    (B₀ CF : ℝ) {L₀s : ℝ} (hL₀s : 0 < L₀s) (aρ : ℝ) :
    AsmTail U Ab B₀ CF L₀s (fun _ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ _ _ g N k _ =>
      ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ, (∀ j ω, (ℰ j ω).IsSymm) →
      let D := stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k
      let Pre := stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k
      let Δ := U.delta ⟨Cs, jmax, C, ϑ⟩ 𝔟 m.im
      CorrNormLe Pre ℰ 𝔟 2 N →
      ∀ ω ∈ startPot 𝔪 g (k 0), ∀ J ≤ N, (∀ j < J, ω ∈ centralExport_incr 𝔪 g k j) →
      (∀ j ≤ J, (∀ x, ‖(Pre ω j).ν x - m / (m.im : ℂ)‖ ≤ Δ) ∧
        OpNormLe (Pre ω j).G⁻¹ (𝔟 ^ dExp)) →
      ∀ i, k 0 ≤ i → i ≤ k J → (∀ x, ‖(D ω i).ν x - m / (m.im : ℂ)‖ ≤ Δ) →
        IsUnit (D ω i).G.det ∧ OpNormLe (D ω i).G⁻¹ (𝔟 ^ dExp) ∧
          1 / (D ω i).β ≤ 𝔪 ^ (61 + dExp)) := by
  obtain ⟨m₁, h1⟩ := hB Ab
  obtain ⟨m₂, h2⟩ := hR Ab
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ hok => ?_⟩⟩
  obtain ⟨-, -, hC, hϑ, -⟩ := hok
  obtain ⟨m₃, h3⟩ := hD ⟨Cs, jmax, C, ϑ⟩ hϑ (one_pos.trans_le hC) (1 / 4) (by norm_num) Ab
  obtain ⟨m₄, h4⟩ := ce_sizes c₀ C₀ Ab L₀ hc₀ hC₀ hAb (hL₀s.trans_le hL₀)
  refine ⟨0, max (max m₁ m₂) (max m₃ m₄), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _ ℰ hs D Pre Δ hℰ ω hω J hJ hT hpre i hi hiJ hν
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := h𝔪
  obtain ⟨h𝔟0, -, h𝔪𝔟, -, -, -, hfree, -, hdiv⟩ := h1 _ _ _ 𝔪 𝔟 l E m n g N k n1 hf
  obtain ⟨hYlo, hYhi, hre⟩ := h2 _ _ _ 𝔪 𝔟 l E m n g N k n2 hf
  obtain ⟨-, hΔ⟩ := h3 _ _ _ 𝔪 𝔟 l E m n g N k n3 hf
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, -⟩ := h4 𝔪 n4
  have hL₀0 : 0 < L₀ := hL₀s.trans_le hL₀
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  obtain ⟨h𝔟, h𝔟d⟩ := ce_base (by linarith) h𝔟0 hAb h𝔪𝔟
  have hmn : ‖m‖ ≤ C₀ + m.im := by
    have h := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY] at h
    linarith
  have hCΛ : 0 ≤ C₀ * Real.log 𝔪 := mul_nonneg hC₀.le hΛ
  have hm2 : ‖m‖ ≤ 𝔪 / 2 := by linarith
  have hY2 : m.im ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ) := by
    refine (pow_le_pow_left₀ hY.le (show m.im ≤ 𝔪 ^ (1 / 4 : ℝ) by linarith) 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    norm_num
  have hN : (N : ℝ) + 1 ≤ 1 + 60 / L₀ * Real.log 𝔪 := by
    have h := (le_div_iff₀ hL₀0).2 (ce_stages hdiv)
    have e : 60 / L₀ * Real.log 𝔪 = 60 * Real.log 𝔪 / L₀ := by ring
    rw [e]
    linarith
  have hX : ∀ x, |gridX g (1 / 𝔪) i ω x| ≤ 1 := fun x => by
    refine (centralExport_potential hω hdiv.1.monotone hT hi hiJ x).trans ?_
    have hJN : (J : ℝ) ≤ N := by exact_mod_cast hJ
    rw [Real.rpow_neg h𝔪0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔪0 _)]
    linarith
  have hS : ((N : ℝ) + 1) * (6 * 𝔪 ^ (-(0.13 : ℝ))) ≤ 1 := by
    rw [Real.rpow_neg h𝔪0.le, ← mul_assoc, ← div_eq_mul_inv,
      div_le_one (Real.rpow_pos_of_pos h𝔪0 _)]
    linarith
  obtain ⟨r1, r2⟩ := ce_pencil hs hdiv.1 (by linarith) h𝔟 hY hY2 (by linarith)
    (BorelJoinStep_energy s1 hfree hm2) hΔ hS hℰ hJ hpre hi hiJ hX hν
  refine ⟨r1, lateSteps_opNormLe_mono r2 (by positivity) (le_trans ?_ h𝔟d), ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num)) s4 <;> linarith
  · have hβ : (D ω i).β = m.im ^ 2 * (1 / 𝔪 * Real.exp (-gridTime g i)) := by
      change (stageDataE E 𝔪 𝔟 _ m g ℰ k ω i).β = _
      rw [ce_data_eq E 𝔪 𝔟 _ m g ℰ k ω hi]
      rfl
    have ht : gridTime g i ≤ 60 * Real.log 𝔪 := by
      rw [← hdiv.2.2.2.1]
      exact stb_time_mono g (hiJ.trans (hdiv.1.monotone hJ))
    have hexp : Real.exp (gridTime g i) ≤ 𝔪 ^ (60 : ℝ) := by
      rw [Real.rpow_def_of_pos h𝔪0]
      exact Real.exp_le_exp.2 (by linarith)
    have e : 1 / (D ω i).β = (m.im ^ 2)⁻¹ * (𝔪 * Real.exp (gridTime g i)) := by
      rw [hβ, Real.exp_neg]
      field_simp
    have hYi : (m.im ^ 2)⁻¹ ≤ 𝔪 ^ dExp :=
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ hc₀.le hYlo 2)).trans s7
    rw [e, show 61 + dExp = dExp + (1 + 60) by ring, Real.rpow_add h𝔪0, Real.rpow_add h𝔪0,
      Real.rpow_one]
    exact mul_le_mul hYi (mul_le_mul_of_nonneg_left hexp h𝔪0.le) (by positivity) (by positivity)

end Pencil

/-! ### The mixed norm from `51 log 𝔪` -/

section Mixed

/-- The mixed bound is monotone when the masses are nonnegative. -/
private theorem ce_mix_mono {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x) {M : Matrix (Site l) (Site l) ℂ}
    {s t : ℝ} (hst : s ≤ t) (h : MixLe c M s) : MixLe c M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right hst (Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _))

/-- The allowance of the first line of (14.18) [wa:pair] from `51 log 𝔪` on, over a frame with R1,
R2 at large `𝔪`: the place is after the first stage start `j ≥ 31 log 𝔪`, and
`A₀(s) ≤ 16(B'₀ + 1)` for `s ≥ i`, since `K^{.17}e^{−.009(s−j)} ≤ 1`. -/
theorem centralExport_pairCap {U : UnitFrame} {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hB : U.BaseOK) (hR : U.RootOK c₀ C₀) {Ab : ℝ} (hAb : 1 ≤ Ab) (B₀ CF : ℝ) {L₀s : ℝ}
    (hL₀s : 0 < L₀s) :
    AsmTail U Ab B₀ CF L₀s (fun _ _ _ _ _ 𝔪 _ _ _ _ m _ _ _ _ _ g N k _ =>
      ∀ B i s : ℝ, 0 ≤ B → i ≤ s → 51 * Real.log 𝔪 ≤ s →
        firstStart g k N (31 * Real.log 𝔪) ≤ s ∧
        0 ≤ pairCap B (𝔪 / m.im) i (firstStart g k N (31 * Real.log 𝔪)) s ∧
        pairCap B (𝔪 / m.im) i (firstStart g k N (31 * Real.log 𝔪)) s ≤ 16 * (B + 1)) := by
  obtain ⟨m₁, h1⟩ := hB Ab
  obtain ⟨m₂, h2⟩ := hR Ab
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ hok => ?_⟩⟩
  obtain ⟨m₄, h4⟩ := ce_sizes c₀ C₀ Ab L₀ hc₀ hC₀ hAb (hL₀s.trans_le hL₀)
  refine ⟨0, max (max m₁ m₂) (max m₄ (Real.exp L₀)), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _ B i s hB0 his hs
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨n1, n2⟩, n4, n5⟩ := h𝔪
  obtain ⟨h𝔟0, h𝔟2, -, -, -, -, -, -, hdiv⟩ := h1 _ _ _ 𝔪 𝔟 l E m n g N k n1 hf
  obtain ⟨hYlo, -, -⟩ := h2 _ _ _ 𝔪 𝔟 l E m n g N k n2 hf
  obtain ⟨s1, -, -, -, -, -, -, s8⟩ := h4 𝔪 n4
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  have hLΛ : L₀ ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪0).2 n5
  have hb : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    have h5 := Real.log_le_log h𝔟0 h𝔟2
    rw [Real.log_mul (by norm_num) h𝔪0.ne'] at h5
    linarith [Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 𝔪 by linarith)]
  have hj := terminal_firstStart hdiv (x := 31 * Real.log 𝔪) (by norm_num [dExp]; linarith)
    (by linarith)
  set j := firstStart g k N (31 * Real.log 𝔪)
  refine ⟨by linarith, ?_, ?_⟩
  · unfold pairCap
    have : 0 ≤ (𝔪 / m.im) ^ (0.17 : ℝ) := Real.rpow_nonneg (div_nonneg h𝔪0.le hY.le) _
    positivity
  unfold pairCap
  have e1 : max 1 (16 * Real.exp (-(0.0005 * (s - i)))) ≤ 16 := by
    refine max_le (by norm_num) (mul_le_of_le_one_right (by norm_num)
      (Real.exp_le_one_iff.2 ?_))
    linarith
  have hK : (𝔪 / m.im) ^ (0.17 : ℝ) ≤ 𝔪 ^ (0.17 : ℝ) * c₀⁻¹ ^ (0.17 : ℝ) := by
    rw [← Real.mul_rpow h𝔪0.le (inv_nonneg.2 hc₀.le), ← div_eq_mul_inv]
    exact Real.rpow_le_rpow (div_nonneg h𝔪0.le hY.le)
      (div_le_div_of_nonneg_left h𝔪0.le hc₀ hYlo) (by norm_num)
  have hexp : Real.exp (-(0.009 * (s - j))) ≤ Real.exp (0.018 * L₀) * 𝔪 ^ (-(0.18 : ℝ)) := by
    rw [Real.rpow_def_of_pos h𝔪0, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have e2 : (𝔪 / m.im) ^ (0.17 : ℝ) * Real.exp (-(0.009 * (s - j))) ≤ 1 := by
    refine (mul_le_mul hK hexp (Real.exp_nonneg _) (by positivity)).trans ?_
    have e : 𝔪 ^ (0.17 : ℝ) * c₀⁻¹ ^ (0.17 : ℝ) * (Real.exp (0.018 * L₀) * 𝔪 ^ (-(0.18 : ℝ))) =
        c₀⁻¹ ^ (0.17 : ℝ) * Real.exp (0.018 * L₀) * 𝔪 ^ (-(0.01 : ℝ)) := by
      rw [show -(0.01 : ℝ) = 0.17 + -0.18 by norm_num, Real.rpow_add h𝔪0]
      ring
    rw [e, Real.rpow_neg h𝔪0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔪0 _)]
    exact s8
  have : 0 ≤ (𝔪 / m.im) ^ (0.17 : ℝ) := Real.rpow_nonneg (div_nonneg h𝔪0.le hY.le) _
  exact mul_le_mul e1 (by linarith) (by positivity) (by norm_num)

end Mixed

/-! ### The joins and the corrections -/

/-- The frame of a realization at large `𝔪`, and Proposition 9 [co:jump] at every join, as a tail:
`0 < 𝔪`, `1 < 𝔟`, `0 < Y ≤ 𝔪^{1/2}`, `s₀ < 31Λ`, the stage division, and the outputs `JoinOK` from
`JumpHyp`, the local Poincaré inequality, cells of the join geometry and allowed corrections. -/
private theorem ce_joins (aE cg Cg : ℝ) (haE : 0 < aE) {Ab : ℝ} (hAb : 1 ≤ Ab) (B₀ CF aρ : ℝ)
    {Cc : ℝ} (hCc : 0 < Cc) {t6 : Tier6} (h6 : t6.OK) {Cgp : ℝ} (hCgp : 0 < Cgp) :
    AsmTail (centralFrame aE cg Cg) Ab B₀ CF t6.L₀s
      (fun L₀ _ _ C _ 𝔪 𝔟 l _ E m n Ωs _ _ _ g N k _ =>
      (0 < 𝔪 ∧ 1 < 𝔟 ∧ 0 < m.im ∧ m.im ^ 2 ≤ 𝔪 ∧ dExp * Real.log 𝔟 < 31 * Real.log 𝔪 ∧
        IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k) ∧
      ∀ (κ : Type) (a : StageCorr' l (GridSpace (Site l) n Ωs) κ) (ω : GridSpace (Site l) n Ωs)
        (j : ℕ) (d₀ : RespData l) (c₀ s₀ s B : ℝ) (A : ℝ → ℝ),
        let d := stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (stageCorrE' a) k ω j
        (stagePreRootE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (stageCorrE' a) k ω j).isSome → s₀ ≤ s →
        0 < A s → JumpHyp d d₀ c₀ s 𝔪 𝔟 (A s) B C t6.aEnd t6.bS (capLen 𝔟 s₀ s) →
        LocalPoinc d Cgp → CellGeom d (a.cell j) Cc → a.AllowedAt' (𝔟 ^ (-bcExp)) j ω d →
        JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀ d
          (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (stageCorrE' a) k ω (k j))
          (stageCorrE' a j ω) s) := by
  obtain ⟨m₁, h1⟩ := centralFrame_root aE cg Cg haE Ab
  obtain ⟨m₂, -, h2⟩ := stb_log_large (K0 := 2) (K1 := 1) (K2 := 1) (e := 1 / 2) (by norm_num)
    zero_le_one one_pos (by norm_num)
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ hok => ?_⟩⟩
  obtain ⟨m₃, h3⟩ := prop_asm_joinOK_jump C t6.aEnd t6.bS (B₀ + 1) Ab Cc Cgp
    (one_pos.trans_le hok.2.2.1) (h6.1.trans h6.2.1) h6.2.2.1 h6.2.2.2.1 hAb hCc hCgp
  refine ⟨0, max (max m₁ m₂) (max m₃ 2), fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _ => ?_⟩
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := h𝔪
  obtain ⟨r1, r2, -⟩ := h1 _ _ _ 𝔪 𝔟 l E m n g N k n1 hf
  obtain ⟨f1, f2, f3, f4, -, f6, -, -, -, -, f11⟩ := hf
  have hY : 0 < m.im := lt_of_lt_of_le (by norm_num) r1
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hl0 : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  have h𝔟 : 1 < 𝔟 := by
    by_contra h
    have := Real.rpow_le_one f1.le (not_lt.1 h) (by linarith : 0 ≤ Ab)
    linarith
  have hb : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    have h4 := Real.log_le_log f1 f2
    rw [Real.log_mul (by norm_num) h𝔪0.ne'] at h4
    have h5 := Real.log_le_log (by norm_num) n4
    linarith
  refine ⟨⟨h𝔪0, h𝔟, hY, ?_, ?_, f11⟩, fun κ a ω j d₀ c₀ s₀ s B A hroot hs hA hJ hP hcell hall =>
    h3 𝔪 𝔟 n3 f1 f2 f3 l f4 f6 n Ωs E _ m g k κ a hY f11.1 ω j d₀ c₀ s₀ s B A hroot hs hA hJ hP
      hcell hall⟩
  · have h4 := h2 𝔪 n2
    have h5 : m.im ≤ 𝔪 ^ (1 / 2 : ℝ) := by linarith
    calc m.im ^ 2 ≤ (𝔪 ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hY.le h5 2
      _ = 𝔪 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
        norm_num
  · have : dExp * Real.log 𝔟 ≤ dExp * (2 * Real.log 𝔪) :=
      mul_le_mul_of_nonneg_left hb (by norm_num [dExp])
    norm_num [dExp] at this ⊢
    linarith

/-- An adapted per-join family that is allowed at every incoming state, on cells of the join
geometry, has the hypotheses `CorrHyp` of the step units at `C_J = 2`. -/
private theorem ce_corrHyp {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ Cc : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ} {N : ℕ} (h𝔪 : 0 < 𝔪) (h𝔟 : 1 < 𝔟)
    (hY : 0 < m.im) (hYm : m.im ^ 2 ≤ 𝔪) {κ : Type} (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i))
    (hall : ∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω
      (stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j))
    (hgeom : ∀ j ω, j ≤ N → CellGeom (stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j) (c.cell j) Cc) :
    CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc (stageCorrE' c) := by
  have hs : ∀ j ω, (stageCorrE' c j ω).IsSymm := stageCorrE'_isSymm c
  refine ⟨⟨hs, stageCorrE'_measurable k c hΦ hV⟩,
    stageCorrE'_normLe c _ 𝔟 2 N h𝔟.le one_le_two (fun j ω _ => ?_)
      (fun j ω _ => stagePreE_realL_isSymm E 𝔪 𝔟 ρ m g _ k hs ω j) hall,
    stageCorrE'_range c _ Cc N hgeom⟩
  have ht : 0 ≤ gridTime g (k j) := by
    have h1 : g.time 0 ≤ g.time ⟨min (k j) n, by omega⟩ := g.strictMono.monotone (Fin.zero_le _)
    rwa [g.time_zero] at h1
  have e : (stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j).β =
      m.im ^ 2 * (1 / 𝔪 * Real.exp (-gridTime g (k j))) := rfl
  have h1 : Real.exp (-gridTime g (k j)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : m.im ^ 2 * (1 / 𝔪) ≤ 1 := by
    rw [mul_one_div, div_le_one h𝔪]
    exact hYm
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) h1).trans h2

/-! ### Proposition 8 with the late lines -/

/-- Proposition 8 [wa:prop] with the late lines, from the step units. -/
theorem rg_central_export (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg)
    (h : Asm.Units) : StagePropG aE cg Cg := by
  have hOK := centralFrame_ok aE cg Cg haE hcg hCg
  have hU := centralFrame_meshMono aE cg Cg
  -- `C_a, B_c`; `C_pass`; `C_P`; `B_*`
  obtain ⟨Ca, Bc, hCa, hBc, hprob⟩ := prop_start_prob aE cg Cg haE hcg hCg
  obtain ⟨Cgp, hCgp, h1⟩ := prop_asm_units_choice h (by norm_num) one_pos (by positivity)
    (by positivity) hcg hOK
  obtain ⟨Cpass, CPb, hpass, hCPb, h1⟩ := h1 Ca hCa
  obtain ⟨CPs, hCPs, hbase⟩ :=
    prop_start_tail start_active start_passive aE cg Cg haE hcg hCg Ca hCa
  obtain ⟨CP₁, hCP₁, hpc⟩ := prop_central_pieces aE cg Cg haE hcg hCg
  obtain ⟨CP, hCP⟩ : ∃ CP, CP = max (max CPb CP₁) (max Cpass CPs) := ⟨_, rfl⟩
  have p1 : CPb ≤ CP := hCP ▸ (le_max_left _ _).trans (le_max_left _ _)
  have p2 : CP₁ ≤ CP := hCP ▸ (le_max_right _ _).trans (le_max_left _ _)
  have p3 : Cpass ≤ CP := hCP ▸ (le_max_left _ _).trans (le_max_right _ _)
  have p4 : CPs ≤ CP := hCP ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Bs, hBs, hpc⟩ := hpc CP p2
  have h2 : Tier2.OK ⟨Ca, Bc, Bs, CP, Cpass⟩ := ⟨hCa, hBc, hBs, hCa.trans_le hpass, p3⟩
  refine ⟨Ca, Bc, Bs, CP, hCa, hBc, hBs, hCPb.trans_le p1, fun Ab hAb => ?_⟩
  -- the constants after `A_b`, and after `M_o, B₀, D_*, a_ρ, C_F, C_c`
  obtain ⟨t4, h4, hcm, h1⟩ := h1 _ h2 rfl rfl p1 Ab hAb
  refine ⟨t4.Cm, t4.Cv, (16 * (t4.B0' 0 + 1)) ^ 2, fun Mo B₀ DS aρ CF Cc h5 => ?_⟩
  obtain ⟨t6, h6, hr, -, hr', hL₁, hL₂, hun⟩ := h1 Mo B₀ DS aρ CF Cc h5
  have path := prop_asm_path hAb hU hOK.1 (by norm_num) hOK.2.1 hOK.2.2.2.2.1
    (prop_start_caps aE cg Cg haE hAb B₀ CF t6.L₀s h2) h2 h4 h6 hr hcm hun
    (fun 𝔪 h1 => mul_nonneg (by norm_num) (div_nonneg (Real.rpow_nonneg (by linarith) _)
      (by norm_num))) (hpc Ab B₀ DS aρ CF Cc Mo _ t4 t6 hAb h5 h2 h6 rfl le_rfl)
  have base := hbase Ab B₀ DS aρ CF Cc Mo _ t4 t6 hAb h5 h2 h4 h6 rfl hpass p4 hr' hL₁ hL₂
  have caps := prop_start_caps aE cg Cg haE hAb B₀ CF t6.L₀s h2
  have joins := ce_joins aE cg Cg haE hAb B₀ CF aρ h5.2.2.2.2 h6 hCgp
  have c7 : (0 : ℝ) < 1 / 7 := by norm_num
  have cf0 : 0 < cg / 7 := by positivity
  have cF0 : 0 < Real.pi ^ 2 * Cg := by positivity
  have jh := start_jumpHyp _ _ _ _ _ _ c7 one_pos cf0 cF0 hcg hOK _ h2 Ab hAb B₀ DS aρ CF Cc h5
    t6 h6
  have hL₀s : 0 < t6.L₀s := h6.2.2.2.2.1
  have pencil := centralExport_pencil c7 one_pos hOK.1 hOK.2.1 hOK.2.2.2.2.1 hAb B₀ CF hL₀s aρ
  have pair := centralExport_pairCap c7 one_pos hOK.1 hOK.2.1 hAb B₀ CF hL₀s
  obtain ⟨m₁, hincr⟩ := centralExport_incr_tests B₀ DS
  obtain ⟨jmax, H⟩ := AsmTail.and hU (AsmTail.and hU (AsmTail.and hU path base)
    (AsmTail.and hU caps joins)) (AsmTail.and hU jh (AsmTail.and hU pencil pair))
  refine ⟨t6.aS, t6.aEnd, t6.bS, t6.L₀s, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1,
    fun L₀ hL₀ => ?_⟩
  -- the constants after `L₀`
  obtain ⟨Cs, As, ms, hCs, hprob⟩ := hprob B₀ DS Ab aρ h5.1 h5.2.1 hAb h5.2.2.1 jmax
  obtain ⟨C, ϑ, hC, hϑ, H⟩ := H L₀ hL₀ Cs jmax hCs le_rfl
  obtain ⟨Ag, 𝔪₀, H⟩ := H C ϑ ⟨hCs, le_rfl, le_rfl, hϑ, le_rfl⟩
  refine ⟨Cs, jmax, C, ϑ, max Ag As, max 𝔪₀ (max ms m₁), hCs, hC, hϑ, ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hFam
  unfold CentralRun
  intro κ
  obtain ⟨⟨⟨⟨T, hT, hpath⟩, hstart⟩, ⟨hcaps, -⟩, ⟨h𝔪0, h𝔟, hY, hYm, hs31, hdiv⟩, hjoin⟩, hjh, hpen,
      hpair⟩ :=
    H 𝔪 𝔟 (le_of_max_le_left h𝔪) l E m n Ωs P g N k
      (hU _ _ _ _ _ _ _ l _ _ _ _ _ _ (le_max_left _ _) hf) Fam hFam
  obtain ⟨hpS, hmS⟩ := hprob 𝔪 𝔟 (le_of_max_le_left (le_of_max_le_right h𝔪)) l E m n Ωs P g N k L₀
    (hU _ _ _ _ _ _ _ l _ _ _ _ _ _ (le_max_right _ _) hf)
  have hI := hincr 𝔪 (le_of_max_le_right (le_of_max_le_right h𝔪)) l n Ωs P g k N hdiv.1 hdiv.2.1
    hf.2.2.2.2.2.1 (CorrHyp E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N 2 Cc)
  have h𝔪1 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
  have hT := hT.inter (by positivity) (by positivity) hI
  obtain ⟨hk, -, ht0, htN, -⟩ := hdiv
  intro ρ Δ s₀ Λ A B d₀ c₀ Good GoodPre Term Start GoodSet
  refine ⟨fun c j => T (stageCorrE' c) j ∩ centralExport_incr 𝔪 g k j, testCausal'_of_E hT.1,
    fun c hΦ hV hall hgeom => ?_⟩
  intro Pass
  have hℰ : CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc (stageCorrE' c) :=
    ce_corrHyp h𝔪0 h𝔟 hY hYm c hΦ hV hall hgeom
  have htime : ∀ j, s₀ ≤ gridTime g (k j) := fun j => by
    have h1 : gridTime g (k 0) ≤ gridTime g (k j) :=
      g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (hk.monotone (Nat.zero_le j))))
    exact ht0.symm.le.trans h1
  -- the history up to every join
  have hist : ∀ J ≤ N, ∀ ω ∈ Start, (∀ j < J, ω ∈ T (stageCorrE' c) j) →
      prop_History Ab ⟨Ca, Bc, Bs, CP, Cpass⟩ t4 t6 ⟨Cs, jmax, C, ϑ⟩
        (prop_Ctx DS 𝔪 𝔟 l E m g N k (centralCaps Bs 𝔪 𝔟 m.im)) Δ Cgp ↑Fam Mo ρ g k (stageCorrE' c)
        ω J := by
    intro J hJ ω hω htest
    obtain ⟨b1, -, b3⟩ := hstart ω hω
    obtain ⟨b4, -, -, b5, -, -⟩ := b3 κ c (hgeom 0 ω (Nat.zero_le N)) (hall 0 ω (Nat.zero_le N))
    refine hpath _ hℰ ω b1 b5 b4 (fun j hj hj' hroot hin => ?_) J hJ htest
    exact hjoin κ c ω j _ _ _ _ _ _ hroot (htime j)
      ((Real.rpow_pos_of_pos (by linarith) _).trans_le (hcaps.2.1 _ (htime j)).1) hin.2.1 hin.2.2
      (hgeom j ω hj') (hall j ω hj')
  -- the bounds of the statement from the stopped bundle
  have hgood : ∀ {dF : RespData l} {sF : ℝ} {d : RespData l} {s : ℝ},
      prop_Prov ⟨Ca, Bc, Bs, CP, Cpass⟩ t4 t6 ⟨Cs, jmax, C, ϑ⟩
        (prop_Ctx DS 𝔪 𝔟 l E m g N k (centralCaps Bs 𝔪 𝔟 m.im)) Δ ↑Fam Mo dF sF d s → Good d s :=
    fun h => ⟨h.1, h.2.1, h.2.2.1⟩
  have hG : ∀ j < N, ∀ ω ∈ Start, (∀ j' ≤ j,
      ω ∈ T (stageCorrE' c) j' ∩ centralExport_incr 𝔪 g k j') → ω ∈ GoodSet c j := by
    intro j hj ω hω htest
    have hh := hist (j + 1) hj ω hω fun j' hj' =>
      (htest j' (Nat.lt_succ_iff.1 hj')).1
    refine ⟨fun i hi hi' => ?_, (hh.pre (j + 1) le_rfl).1, ⟨hgood (hh.pre (j + 1) le_rfl).2,
      (hh.incoming (j + 1) (by omega) le_rfl).1⟩, fun hN => ?_⟩
    · have h1 := hh.node (by omega) i ((hk.monotone (Nat.zero_le j)).trans hi) hi'
      exact ⟨h1.1, hgood h1.2⟩
    · have h1 := hh.term (by omega) (by rw [hN, htN]; exact le_rfl)
      rw [hN] at h1
      exact h1
  obtain ⟨q1, q2, q3, -, q5⟩ := prop_stage_sets hk hmS (hT.2 _ hℰ).1 (hT.2 _ hℰ).2 hG
  refine ⟨hpS, (hT.2 _ hℰ).1, q1, q2, q3, fun j hj => stb_jfb_le (by linarith) (q5 j hj),
    fun j hj ω hω => ?_, fun j hj ω hω => ?_, fun ω hω => ?_⟩
  · obtain ⟨hωS, htest⟩ := (prop_reached_iff hG hj ω).1 hω
    have hh := hist j hj ω hωS fun j' hj' => (htest j' hj').1
    obtain ⟨-, b2, b3⟩ := hstart ω hωS
    obtain ⟨-, -, -, -, b6, b7⟩ := b3 κ c (hgeom 0 ω (Nat.zero_le N)) (hall 0 ω (Nat.zero_le N))
    refine ⟨fun i hi hi' => ?_, fun j' hj' => ⟨hgood (hh.pre j' hj').2, ?_⟩⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · obtain rfl : i = k 0 := le_antisymm hi' hi
        rw [ht0]
        exact ⟨b6, b7, fun h31 => absurd h31 (not_le.2 hs31)⟩
      · exact hgood (hh.node hj0 i hi hi').2
    · rcases Nat.eq_zero_or_pos j' with rfl | hj0
      · rw [ht0]
        exact (b2 (stageCorrE' c)).2.2.2.2
      · exact (hh.incoming j' hj0 hj').1
  · obtain ⟨hωS, htest⟩ := (prop_reached_iff hG hj ω).1 hω
    have hh := hist j hj ω hωS fun j' hj' => (htest j' hj').1
    obtain ⟨-, b2, b3⟩ := hstart ω hωS
    obtain ⟨-, -, -, -, b6, -⟩ := b3 κ c (hgeom 0 ω (Nat.zero_le N)) (hall 0 ω (Nat.zero_le N))
    -- the hypotheses of Proposition 9 at every incoming state
    have hJ : ∀ j' ≤ j, JumpHyp (stagePre' E 𝔪 𝔟 ρ m g c k ω j') d₀ c₀ (gridTime g (k j')) 𝔪 𝔟
        (A (gridTime g (k j'))) (B (gridTime g (k j'))) C t6.aEnd t6.bS
        (capLen 𝔟 s₀ (gridTime g (k j'))) := by
      intro j' hj'
      rcases Nat.eq_zero_or_pos j' with rfl | hj0
      · obtain ⟨-, -, o1, -, o3⟩ := b2 (stageCorrE' c)
        have h1 := hjh A B hcaps ω hωS (stageCorrE' c)
        simp only [ht0] at h1
        change JumpHyp _ d₀ c₀ (gridTime g (k 0)) 𝔪 𝔟 (A (gridTime g (k 0)))
          (B (gridTime g (k 0))) C t6.aEnd t6.bS (capLen 𝔟 s₀ (gridTime g (k 0)))
        rw [ht0]
        exact h1 o1 o3
      · exact (hh.incoming j' hj0 hj').2.1
    have hfield : ∀ {d : RespData l} {s : ℝ}, Good d s →
        ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ := fun h => h.1.1
    -- the mixed norm from `51 log 𝔪`
    have hmix : ∀ {dF d : RespData l} {sF s : ℝ}, RootState d → sF ≤ s →
        prop_Prov ⟨Ca, Bc, Bs, CP, Cpass⟩ t4 t6 ⟨Cs, jmax, C, ϑ⟩
          (prop_Ctx DS 𝔪 𝔟 l E m g N k (centralCaps Bs 𝔪 𝔟 m.im)) Δ ↑Fam Mo dF sF d s →
        51 * Λ ≤ s → MixLe d.mass d.C ((16 * (t4.B0' 0 + 1)) ^ 2) := by
      intro dF d sF s hd hF h h51
      have hB0 : 0 ≤ t4.B0' 0 := zero_le_one.trans (h4.2.2.2 0).2.2.2
      obtain ⟨a1, a2, a3⟩ := hpair (t4.B0' 0) sF s hB0 hF h51
      have h1 := ((h.2.2.2.2.2.2.2.2.2.2 a1).2 0 (Nat.zero_le Mo)).1
      exact ce_mix_mono (fun x => ((field_markov d hd).2.2.2.2.1 x).le)
        (pow_le_pow_left₀ a2 a3 2) h1
    have hsym : ∀ j ω, (stageCorrE' c j ω).IsSymm := stageCorrE'_isSymm c
    have hgoodPre : ∀ j' ≤ j, Good (stagePre' E 𝔪 𝔟 ρ m g c k ω j') (gridTime g (k j')) :=
      fun j' hj' => hgood (hh.pre j' hj').2
    refine ⟨fun i hi hi' => ?_, fun j' hj' => ⟨⟨fun h51 => ?_, ?_⟩, hJ j' hj'⟩⟩
    · have hgi : (∀ x, ‖(stageData' E 𝔪 𝔟 ρ m g c k ω i).ν x - m / (m.im : ℂ)‖ ≤ Δ) ∧
          (51 * Λ ≤ gridTime g i → MixLe (stageData' E 𝔪 𝔟 ρ m g c k ω i).mass
            (stageData' E 𝔪 𝔟 ρ m g c k ω i).C ((16 * (t4.B0' 0 + 1)) ^ 2)) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · obtain rfl : i = k 0 := le_antisymm hi' hi
          refine ⟨b6.1, fun h51 => ?_⟩
          rw [ht0] at h51
          have : 0 ≤ dExp * Real.log 𝔟 :=
            mul_nonneg (by norm_num [dExp]) (Real.log_nonneg h𝔟.le)
          exact absurd h51 (not_le.2 (by change _ < 51 * Real.log 𝔪; linarith))
        · obtain ⟨c1, c2⟩ := hh.node hj0 i hi hi'
          have hd := (prop_asm_data_state E 𝔪 𝔟 ρ m g hsym hk h𝔪0 hY h𝔟 ω hi).resolve_right
            fun h' => by
              change (stageRootE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω i).isSome at c1
              rw [h'.1] at c1
              exact absurd c1 (by simp)
          exact ⟨hfield (hgood c2), hmix hd.2 (stb_time_mono g
            (Nat.findGreatest_spec (P := fun j => k j ≤ i) (Nat.zero_le i) hi)) c2⟩
      exact ⟨hgi.2, hpen (stageCorrE' c) hsym hℰ.2.1 ω hωS.2 j hj (fun j' hj' => (htest j' hj').2)
        (fun j' hj' => ⟨hfield (hgoodPre j' hj'), (hJ j' hj').2.2.2.2.2.2.2.2.2.2.1⟩) i hi hi'
        hgi.1⟩
    · obtain ⟨c1, c2⟩ := hh.pre j' hj'
      have hd := (prop_asm_pre_state E 𝔪 𝔟 ρ m g hsym hk h𝔪0 hY h𝔟 ω j').resolve_right
        fun h' => by
          change (stagePreRootE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j').isSome at c1
          rw [h'.1] at c1
          exact absurd c1 (by simp)
      exact hmix hd.2.1 (stb_time_mono g (hk.monotone (Nat.sub_le j' 1))) c2 h51
    · obtain ⟨-, -, -, -, -, -, -, -, -, e1, e2, -, -, -, e3, -⟩ := hJ j' hj'
      exact ⟨e1, e2, e3⟩
  · obtain ⟨hωS, htest⟩ := (prop_reached_iff hG le_rfl ω).1 hω
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with rfl | h0
      · rw [ht0] at htN
        have hs0 : 0 ≤ dExp * Real.log 𝔟 :=
          mul_nonneg (by norm_num [dExp]) (Real.log_nonneg h𝔟.le)
        linarith
      · exact h0
    exact (hist N le_rfl ω hωS fun j' hj' => (htest j' hj').1).term hN (by rw [htN]; exact le_rfl)

/-- `CentralRun` with larger probabilities. -/
theorem centralRun_mono {cg Ca Bc Bs CP Cx : ℝ} {Cm Cv : ℕ → ℝ} {Mo : ℕ} {aρ Cc aS aEnd bS Cs : ℝ}
    {jmax : ℕ} {C ϑ 𝔪 𝔟 : ℝ} {E : ℝ} {m : ℂ} {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {P : ∀ k, Measure (Ωs k)} [∀ k, IsProbabilityMeasure (P k)]
    {g : GridNodes n} {N : ℕ} {k : ℕ → ℕ} {Fam : Finset (Site l → ℝ)} {p₀ r p₀' r' : ℝ}
    (hp : p₀ ≤ p₀') (hr : r ≤ r')
    (h : CentralRun cg Ca Bc Bs CP Cx Cm Cv Mo aρ Cc aS aEnd bS Cs jmax C ϑ 𝔪 𝔟 l E m P g N k Fam
      p₀ r) :
    CentralRun cg Ca Bc Bs CP Cx Cm Cv Mo aρ Cc aS aEnd bS Cs jmax C ϑ 𝔪 𝔟 l E m P g N k Fam
      p₀' r' := by
  intro κ
  obtain ⟨T, hT, hc⟩ := h κ
  refine ⟨T, hT, fun c h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hc c h1 h2 h3 h4
  exact ⟨by linarith, a2, a3, a4, a5, fun j hj E hE => (a6 j hj E hE).trans (by gcongr), a7⟩

end Anderson2D.Regrade
