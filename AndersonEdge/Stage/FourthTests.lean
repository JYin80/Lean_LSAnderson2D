module

public import AndersonEdge.Stage.StageNode
public import Anderson2D.Stage.FourthTests
public import AndersonEdge.Warm.FreeSymbol

/-!
# The stage tests of the fourth moments at the variance `γ` (§17.4 [sub:warm-4])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

/-- The factor `κ` with `1 + κβ = B₄(s)` of (18.1) [eq:W19] at `β = Y²γe^{−s}`. -/
def fourthTests_kappa (𝔪 γ Y j₀ : ℝ) : ℝ := 𝔪 ^ (0.01 : ℝ) * Real.exp j₀ / (Y ^ 2 * γ)

end

/-! ### The weighted norm, the root state and the node condition (§18.2 [inw:12.2]) -/

section

variable {l : ℕ} [NeZero l]

/-- The weighted norm is nonnegative for nonnegative weights. -/
private theorem fourthTests_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- At a root state `C` and `D` are symmetric, the masses are positive and the rows of `P` sum
to one. -/
private theorem fourthTests_root (d : RespData l) (hd : RootState d) :
    (∀ a b, d.C b a = d.C a b) ∧ (∀ a, 0 < d.mass a) ∧ (∀ a b, d.D b a = d.D a b) ∧
      ∀ a, ∑ b, d.mass b * d.D a b = 1 := by
  obtain ⟨-, hrow, -, -, hmass, -⟩ := field_markov d hd
  obtain ⟨-, -, H, E, hH, hroot, hG⟩ := hd
  have hGs : ∀ a b, d.G b a = d.G a b := fun a b => by
    rw [hG]
    exact root_resolvent_symm hH.1 hH.2 hroot.1 a b
  have hC : ∀ a b, d.C b a = d.C a b := fun a b => by
    simp only [RespData.C, of_apply, hGs a b]
    ring
  refine ⟨hC, hmass, fun a b => ?_, hrow⟩
  simp only [RespData.D, hC a b]
  ring

/-- The node condition is measurable in the resolvent and the field at a fixed mass scale and
width. -/
private theorem fourthTests_meas_node (p : FourthTests_Cst) (𝔪 B4 mm β : ℝ) :
    MeasurableSet {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
      fourthTests_node p 𝔪 B4 ⟨mm, β, q.1, q.2⟩} := by
  let d : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) → RespData l := fun q => ⟨mm, β, q.1, q.2⟩
  have hν : Measurable fun q => (d q).ν := measurable_snd
  have hG : Measurable fun q => (d q).G := measurable_fst
  have hy : ∀ x, Measurable fun q => (d q).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hmass : ∀ x, Measurable fun q => (d q).mass x := fun x => by
    have e : ∀ q, (d q).mass x = β / mm * (d q).y x ^ 2 := fun _ => rfl
    simp only [e]
    exact ((hy x).pow_const 2).const_mul _
  have hsy : ∀ x, Measurable fun q => ((Real.sqrt ((d q).y x) : ℝ) : ℂ) := fun x =>
    Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (hy x))
  have hC : ∀ x z, Measurable fun q => (d q).C x z := fun x z => by
    have e : ∀ q, (d q).C x z = (β : ℂ) * (Real.sqrt ((d q).y x) : ℂ) * (d q).G x z *
        (Real.sqrt ((d q).y z) : ℂ) := fun _ => rfl
    simp only [e]
    exact ((measurable_const.mul (hsy x)).mul (stp_meas_matrix.1 hG x z)).mul (hsy z)
  have hD : ∀ x z, Measurable fun q => (d q).D x z := fun x z => by
    simp only [RespData.D]
    exact ((hC x z).norm.pow_const 2).div (((hmass x).const_mul _).mul (hmass z))
  have hrho : ∀ x z, Measurable fun q => (d q).rho x z := fun x z => by
    have e : ∀ q, (d q).rho x z = (torusDist x z : ℝ) * Real.sqrt (β / mm) := fun _ => rfl
    simp only [e]
    exact measurable_const
  have hJ : Measurable fun q => (d q).J 0 := by
    refine Measurable.iSup fun a => Finset.measurable_sum _ fun b _ => ?_
    exact ((hmass b).mul ((hrho a b).pow_const _)).mul ((hD a b).pow_const 2)
  have hP : ∀ x z, Measurable fun q => (d q).P x z := fun x z => (hmass z).mul (hD x z)
  change MeasurableSet {q | fourthTests_node p 𝔪 B4 (d q)}
  simp only [fourthTests_node, FourthLine, Set.ofPred_and]
  refine (measurableSet_le hJ measurable_const).inter (MeasurableSet.inter ?_
    (MeasurableSet.inter ?_ ?_))
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => measurableSet_le
      (Finset.measurable_sum _ fun z _ => (hP x z).mul (hrho x z)) measurable_const
  · have eβ : ∀ q, (d q).β = β := fun _ => rfl
    simp only [eβ]
    refine measurableSet_le (Measurable.div_const (Finset.measurable_sum _ fun u _ =>
      Finset.measurable_sum _ fun v _ => Measurable.mul ?_ ((hC u v).norm.pow_const 2)) _)
      measurable_const
    exact (Real.measurable_exp.comp
      ((((hrho u v).div_const _).const_mul _).pow_const _)).pow_const _
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun l' => MeasurableSet.iInter fun _ => MeasurableSet.iInter
      fun _ => MeasurableSet.iInter fun x => measurableSet_le
      (Finset.measurable_sum _ fun z _ => ?_) measurable_const
    exact ((hmass z).mul (((hrho x z).const_mul _).pow_const _)).mul ((hD x z).pow_const 2)

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {κt : Type}

/-- The node condition of the stop of §17.4 [sub:warm-4] at the node `i`: the root exists, the
scalar part of `Ordinary` holds with `B = K𝔟^{−d/12}`, and `fourthTests_node` holds at the level
`B₄(s_i)` of (18.1) [eq:W19]. -/
def fourthTests_stop (p : FourthTests_Cst) (E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κt) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  let d₀ := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
  (stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i).isSome ∧
    passDiagData_OK d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪)
      (𝔪 / m.im * 𝔟 ^ (-(dExp / 12))) CP C Δ Cp (stageData E 𝔪 γ 𝔟 ρ m g c k ω i) ∧
    fourthTests_node p 𝔪 (rowB4 𝔪 j₀ (gridTime g i)) (stageData E 𝔪 γ 𝔟 ρ m g c k ω i)

/-- The stage tests of §17.4 [sub:warm-4] of the warm stage for the corrections `ℰ`: the draws, the
primitives and the second-order sums of the observables, stopped at the first node where
`fourthTests_stop` fails, with the tolerances `𝔟^{−d/200}` and `(l²)^{−4}`. -/
def fourthTests_T (p : FourthTests_Cst) (E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ : ℝ) (m : ℂ) (g : GridNodes n)
    (k : ℕ → ℕ) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k
    (fourthTests_stop p E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ m g (oneCell ℰ) k)
    (fourthTests_list l p (fourthTests_kappa 𝔪 γ m.im j₀))
    (fourthTests_list l p (fourthTests_kappa 𝔪 γ m.im j₀))
    (𝔟 ^ (-(dExp / 200))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}

/-- The tests of §17.4 [sub:warm-4] are causal: the tests of stage `j` read the corrections at
joins `≤ j` only. -/
private theorem fourthTests_causal (p : FourthTests_Cst) (E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ : ℝ) (m : ℂ)
    (g : GridNodes n) (k : ℕ → ℕ) (hk : StrictMono k) :
    TestCausalE (fourthTests_T (l := l) (Ωs := Ωs) p E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ m g k) := by
  intro ℰ ℰ' j ω h
  have hcell : (oneCell (l := l) ℰ).cell = (oneCell ℰ').cell := rfl
  have h' : ∀ j' ≤ j, (oneCell ℰ).V j' ω = (oneCell ℰ').V j' ω ∧
      (oneCell ℰ).Φ j' ω = (oneCell ℰ').Φ j' ω := fun j' hj' =>
    ⟨rfl, funext fun _ => h j' hj'⟩
  obtain ⟨-, hN⟩ := stepTestProb_node_causal E 𝔪 γ 𝔟 ρ m g _ _ hcell k hk ω j h'
  refine stepTestProb_stageTestOK_congr E 𝔪 γ 𝔟 ρ m g _ _ k hk _ _ _ _ _ _ ω j (fun r hr => ?_)
    fun i hi hi' X => (stepTestProb_local_causal E 𝔪 γ 𝔟 ρ m g _ _ hcell k hk ω j h' i hi hi').2 X
  obtain ⟨hR, hD⟩ := hN (k j + r) (by omega) (by omega)
  simp only [fourthTests_stop, hR, hD]

/-- A state is determined by its mass scale, width, resolvent and field. -/
private theorem fourthTests_data_eta (d : RespData l) {a b : ℝ} (hm : d.m = a) (hβ : d.β = b) :
    d = ⟨a, b, d.G, d.ν⟩ := by
  subst hm hβ
  rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The mass scale and the width of the state at a node: `K = 𝔪/Y`, `β = Y²γe^{−s}`. -/
private theorem fourthTests_data_scale (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κt) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    (stageData E 𝔪 γ 𝔟 ρ m g c k ω i).m = 𝔪 / m.im ∧
      (stageData E 𝔪 γ 𝔟 ρ m g c k ω i).β = m.im ^ 2 * remVar γ (gridTime g i) := by
  unfold stageData
  split_ifs
  · simp only [clData, and_self]
  · simp only [baseData, and_self]

/-- The stop of §17.4 [sub:warm-4] is measurable for the past at the node. -/
private theorem fourthTests_stop_measurable (p : FourthTests_Cst) (E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ : ℝ)
    (m : ℂ) (g : GridNodes n) (c : StageCorr l (GridSpace (Site l) n Ωs) κt) (k : ℕ → ℕ)
    (hk : Monotone k) (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (i : ℕ) :
    MeasurableSet[gridPast i]
      {ω | fourthTests_stop p E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ m g c k ω i} := by
  obtain ⟨hS, hG, hν⟩ := stageData_measurable E 𝔪 γ 𝔟 ρ m g c k hk hΦ hV i
  let d₀ := clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)
  have hO := passDiagData_OK_measurableSet (l := l) (𝔪 / m.im)
    (m.im ^ 2 * remVar γ (gridTime g i)) d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪)
    (𝔪 / m.im * 𝔟 ^ (-(dExp / 12))) CP C Δ Cp
  have hN := fourthTests_meas_node (l := l) p 𝔪 (rowB4 𝔪 j₀ (gridTime g i))
    (𝔪 / m.im) (m.im ^ 2 * remVar γ (gridTime g i))
  have e : {ω : GridSpace (Site l) n Ωs |
        fourthTests_stop p E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ m g c k ω i} =
      {ω | (stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i).isSome = true} ∩
        (fun ω => ((stageData E 𝔪 γ 𝔟 ρ m g c k ω i).G,
          (stageData E 𝔪 γ 𝔟 ρ m g c k ω i).ν)) ⁻¹'
          ({q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
              passDiagData_OK d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪)
                (𝔪 / m.im * 𝔟 ^ (-(dExp / 12))) CP C Δ Cp
                ⟨𝔪 / m.im, m.im ^ 2 * remVar γ (gridTime g i), q.1, q.2⟩} ∩
            {q | fourthTests_node p 𝔪 (rowB4 𝔪 j₀ (gridTime g i))
              ⟨𝔪 / m.im, m.im ^ 2 * remVar γ (gridTime g i), q.1, q.2⟩}) := by
    ext ω
    have hsc := fourthTests_data_scale E 𝔪 γ 𝔟 ρ m g c k ω i
    have hc := fourthTests_data_eta _ hsc.1 hsc.2
    simp only [fourthTests_stop, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, d₀]
    rw [← hc]
  rw [e]
  exact (hS (measurableSet_singleton true)).inter ((hG.prodMk hν) (hO.inter hN))

/-- The states of a stage under the stop (§17.4 [sub:warm-4]): for large `𝔪`, at a node
`k_j ≤ i < k_{j+1}` where the stop condition of a symmetric `ℰ` holds, the root `ν_i` satisfies the
hypotheses of the one-step expansion at the state `(Z_i, s_i)` of the base of stage `j`, the state
at `i` is the base data of `ν_i`, and `fourthTests_node` holds there. -/
theorem fourthTests_stageNode (p : FourthTests_Cst) (c₀ C₀ Ab B₀ : ℝ) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) : ∀ᶠ 𝔪 : ℝ in atTop,
    ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (E aρ CP C Δ Cp j₀ : ℝ)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → 19 ≤ aρ → Δ ≤ 1 / 4 → 1 ≤ Cp →
    ∀ (ω : GridSpace (Site l) n Ωs) (j i : ℕ), k j ≤ i → i < k (j + 1) → 0 ≤ gridTime g i →
      gridTime g i ≤ 60 * Real.log 𝔪 →
      fourthTests_stop p E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp j₀ m g (oneCell ℰ) k ω i →
      ∃ ν₀ : Site l → ℂ,
        stageRoot E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (oneCell ℰ) k ω i = some ν₀ ∧
        PassDiagNode_Pt (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im
          (((l : ℝ) ^ 2) ^ (-aρ)) ((l : ℝ) ^ 2) 𝔟 (Ab * (2 * B₀ + 64)) (2 * Cp)
          (𝔟 ^ (-(dExp / 12))) (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) ν₀ ∧
        stageData E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (oneCell ℰ) k ω i =
          baseData (stageBaseE m.im ℰ ω (j + 1)) E 𝔪 γ m.im
            (gridX g γ i ω, gridTime g i) ν₀ ∧
        fourthTests_node p 𝔪 (rowB4 𝔪 j₀ (gridTime g i))
          (stageData E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (oneCell ℰ) k ω i) := by
  filter_upwards [passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀] with 𝔪 hnode
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl63 hlB m hYlo hYhi hre n Ωs _ g E aρ CP C Δ Cp j₀ ℰ k hk
    hs haρ hΔ hCp ω j i hji hij hs0 hs1 hstop
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hR : stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i = stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i := by
    rw [stageRoot_eq_E, hcorr]
  have hD := stageDataE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs ω i
  obtain ⟨hsome, hOK, hN⟩ := hstop
  have hpass : passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i := by
    refine ⟨by rw [← hR]; exact hsome, ?_⟩
    rw [hD]
    exact hOK
  obtain ⟨ν₀, hν, hP, hdat⟩ := hnode γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre n Ωs g E
    aρ CP C Δ Cp ℰ k hk hs haρ hΔ hCp ω j i hji hij hs0 hs1 hpass
  exact ⟨ν₀, hR.trans hν, hP, hD.symm.trans hdat, hN⟩

end

/-! ### The column terms of the drift at the orders of the tests (§18.2 [inw:12.2]) -/

section

variable {l : ℕ} [NeZero l]

/-- With `b = (δ_lρ_a·)^l`, `l ≥ 1`: `𝓘 ≤ (3 + √J)B` when `∫D_x² dc ≤ J`, `∫D_xyρ_xy dc ≤
max(1, K₀)` and `∫b⁴D_x² dc ≤ B` with `B ≥ 1`, by the injection estimate. -/
private theorem fourthTests_colI (d : RespData l) (hd : RootState d) {Bs K₀ J B : ℝ} (hBs : 0 ≤ Bs)
    {n : ℕ} (hn : 1 ≤ n) (hM : ∀ x, ∑ y, d.P x y * d.rho x y ≤ max 1 K₀)
    (hJ : ∀ x, ∑ y, d.mass y * d.D x y ^ 2 ≤ J) (hB1 : 1 ≤ B)
    (hB : ∀ x, ∑ y, d.mass y * (fourth_delta Bs K₀ n * d.rho x y) ^ (4 * n) * d.D x y ^ 2 ≤ B)
    (a : Site l) :
    colI d 2 (fun y => (fourth_delta Bs K₀ n * d.rho a y) ^ n) a ≤ (3 + Real.sqrt J) * B := by
  obtain ⟨-, hc, hDs, hrow⟩ := fourthTests_root d hd
  have hmass : ∀ x, 0 ≤ d.mass x := fun x => (hc x).le
  have hm : 0 ≤ d.m := hd.2.1.le
  have hD0 : ∀ x y, 0 ≤ d.D x y := fun x y =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm (hmass x)) (hmass y))
  have hDs' : ∀ x y, d.D x y = d.D y x := fun x y => (hDs x y).symm
  have hM' : ∀ x, ∑ y, d.mass y * d.D x y * d.rho x y ≤ max 1 K₀ := hM
  have h := fourth_inject (c := d.mass) (D := d.D) (ρ := d.rho) (δ := fourth_delta Bs K₀ n)
    (J := J) (M := max 1 K₀) hn (fourth_delta_pos hBs K₀ n).le hmass hD0 hDs' hrow
    (fourth_rho_nonneg d) (fourth_rho_comm d) (fourth_rho_triangle d) hB hJ hM' a
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hsB : 1 ≤ Real.sqrt B := Real.one_le_sqrt.2 hB1
  have hsJ := Real.sqrt_nonneg J
  have h2 : 2 * (4 ^ n * fourth_delta Bs K₀ n) * max 1 K₀ ≤ 1 / 6 := by
    have h1 : 0 < max 1 K₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h3 : 0 < Bs + 3 := by linarith
    rw [fourth_delta_mul]
    have e : 2 * (4 * (max 1 K₀ * (Bs + 3)))⁻¹ * max 1 K₀ = 1 / (2 * (Bs + 3)) := by
      field_simp
      ring
    rw [e]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsum : 2 * Real.sqrt B + 2 * (4 ^ n * fourth_delta Bs K₀ n) * max 1 K₀ *
      (Real.sqrt J + Real.sqrt B) ≤ (3 + Real.sqrt J) * Real.sqrt B := by
    have h4 := mul_le_mul_of_nonneg_right h2 (add_nonneg hsJ (Real.sqrt_nonneg B))
    have h5 := le_mul_of_one_le_right hsJ hsB
    nlinarith
  have hinj : ∑ x, d.mass x * ((fourth_delta Bs K₀ n * d.rho a x) ^ (2 * n) *
      ∑ y, d.mass y * d.D x y * d.D a y) ^ 2 ≤ ((3 + Real.sqrt J) * Real.sqrt B) ^ 2 := by
    refine h.trans (pow_le_pow_left₀ (add_nonneg (by positivity) (mul_nonneg (mul_nonneg
      (mul_nonneg zero_le_two (mul_nonneg (pow_nonneg (by norm_num) _)
      (fourth_delta_pos hBs K₀ n).le)) (le_trans zero_le_one (le_max_left _ _)))
      (add_nonneg hsJ (Real.sqrt_nonneg B)))) hsum 2)
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℝ, f = fun x =>
    (fourth_delta Bs K₀ n * d.rho a x) ^ (2 * n) * d.D a x := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Site l → ℝ, g = fun x =>
    (fourth_delta Bs K₀ n * d.rho a x) ^ (2 * n) * ∑ y, d.mass y * d.D x y * d.D a y :=
    ⟨_, rfl⟩
  have hf2 : ∑ x, d.mass x * f x ^ 2 ≤ B := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hB a)
    rw [hf, show 4 * n = 2 * n * 2 by ring, pow_mul (fourth_delta Bs K₀ n * d.rho a x) (2 * n) 2]
    ring
  have hg2 : ∑ x, d.mass x * g x ^ 2 ≤ ((3 + Real.sqrt J) * Real.sqrt B) ^ 2 := by
    rw [hg]
    exact hinj
  have e : colI d 2 (fun y => (fourth_delta Bs K₀ n * d.rho a y) ^ n) a =
      ∑ x, d.mass x * (f x * g x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : ∑ y, d.P x y * d.D y a = ∑ y, d.mass y * d.D x y * d.D a y :=
      Finset.sum_congr rfl fun y _ => by
        rw [hDs' y a]
        rfl
    rw [e1, hDs' x a, show (2 : ℕ) - 1 = 1 from rfl, pow_one, ← pow_mul, hf, hg,
      show n * (2 * 2) = 2 * n + 2 * n by ring, pow_add]
    ring
  rw [e]
  have hcs : (∑ x, d.mass x * (f x * g x)) ^ 2 ≤
      (∑ x, d.mass x * f x ^ 2) * ∑ x, d.mass x * g x ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hmass x) (sq_nonneg _))
      (fun x _ => mul_nonneg (hmass x) (sq_nonneg _)) (fun x _ => le_of_eq (by ring))
  have hR : 0 ≤ (3 + Real.sqrt J) * B := mul_nonneg (by linarith) hB0
  refine le_of_pow_le_pow_left₀ two_ne_zero hR (hcs.trans ?_)
  refine (mul_le_mul hf2 hg2 (Finset.sum_nonneg fun x _ => mul_nonneg (hmass x) (sq_nonneg _))
    hB0).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt hB0]
  ring

/-- With `b ≡ 1`: `𝓘 ≤ J` when `∫D_x² dc ≤ J`. -/
private theorem fourthTests_colI_zero (d : RespData l) (hd : RootState d) {J : ℝ}
    (hJ : ∀ x, ∑ y, d.mass y * d.D x y ^ 2 ≤ J) (a : Site l) :
    colI d 2 (fun _ => 1) a ≤ J := by
  obtain ⟨-, hc, hDs, hrow⟩ := fourthTests_root d hd
  have hmass : ∀ x, 0 ≤ d.mass x := fun x => (hc x).le
  have hm : 0 ≤ d.m := hd.2.1.le
  have hD0 : ∀ x y, 0 ≤ d.D x y := fun x y =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm (hmass x)) (hmass y))
  have hDs' : ∀ x y, d.D x y = d.D y x := fun x y => (hDs x y).symm
  have hJ0 : 0 ≤ J := (Finset.sum_nonneg fun y _ => mul_nonneg (hmass y) (sq_nonneg _)).trans (hJ a)
  set g : Site l → ℝ := fun x => ∑ y, d.mass y * d.D x y * d.D a y with hg
  have e : colI d 2 (fun _ => 1) a = ∑ x, d.mass x * (d.D a x * g x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : ∑ y, d.P x y * d.D y a = g x :=
      Finset.sum_congr rfl fun y _ => by
        rw [hDs' y a]
        rfl
    rw [e1, hDs' x a, show (2 : ℕ) - 1 = 1 from rfl, pow_one, one_pow]
    ring
  have hg2 : ∑ x, d.mass x * g x ^ 2 ≤ J := by
    have h1 : ∀ x, g x ^ 2 ≤ ∑ y, (d.mass y * d.D x y) * d.D a y ^ 2 := by
      intro x
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (f := fun y => d.mass y * d.D x y) (g := fun y => (d.mass y * d.D x y) * d.D a y ^ 2)
        (r := fun y => d.mass y * d.D x y * d.D a y)
        (fun y _ => mul_nonneg (hmass y) (hD0 x y))
        (fun y _ => mul_nonneg (mul_nonneg (hmass y) (hD0 x y)) (sq_nonneg _))
        (fun y _ => le_of_eq (by ring)) |>.trans (le_of_eq ?_)
      rw [hrow x, one_mul]
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h1 x) (hmass x)).trans ?_
    have h2 : ∑ x, d.mass x * ∑ y, (d.mass y * d.D x y) * d.D a y ^ 2 =
        ∑ y, d.mass y * d.D a y ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h3 : ∀ x, d.mass x * (d.mass y * d.D x y * d.D a y ^ 2) =
          (d.mass y * d.D a y ^ 2) * (d.mass x * d.D y x) := fun x => by
        rw [hDs' x y]
        ring
      simp_rw [h3]
      rw [← Finset.mul_sum, hrow y, mul_one]
    rw [h2]
    exact hJ a
  rw [e]
  have hcs : (∑ x, d.mass x * (d.D a x * g x)) ^ 2 ≤
      (∑ x, d.mass x * d.D a x ^ 2) * ∑ x, d.mass x * g x ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hmass x) (sq_nonneg _))
      (fun x _ => mul_nonneg (hmass x) (sq_nonneg _)) (fun x _ => le_of_eq (by ring))
  refine le_of_pow_le_pow_left₀ two_ne_zero hJ0 (hcs.trans ?_)
  rw [sq]
  exact mul_le_mul (hJ a) hg2 (Finset.sum_nonneg fun x _ => mul_nonneg (hmass x) (sq_nonneg _))
    hJ0

end

/-! ### The rates (§18.2 [inw:12.2]) -/

/-- The primitives: with the bracket `𝔪^{−1/24}` per unit time over a stage of length at most
`2L₀` and the threshold `𝔟^{−d/200}`, their failure is at most `𝔪^{−D_*}/192`. -/
private theorem fourthTests_prim (DS B₀ L₀ : ℝ) (hDS : 0 ≤ DS) (hB₀ : 0 ≤ B₀) (hL₀ : 0 < L₀) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 V num : ℝ, 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 0 ≤ V → V ≤ 𝔪 ^ (2 * B₀ + 2) →
      0 ≤ num → num ≤ 𝔪 →
      num * (2 * V * Real.exp (-(𝔟 ^ (-(dExp / 200))) ^ 2 /
        (8 * (𝔪 ^ (-(1 / 24 : ℝ)) * (2 * L₀))))) ≤ 𝔪 ^ (-DS) / 192 := by
  have hd : dExp / 50 ≤ 1 / 48 := by norm_num [dExp]
  have hd0 : 0 < dExp := by norm_num [dExp]
  obtain ⟨M, -, hM⟩ := stb_log_large (K0 := Real.log 384) (K1 := DS + 2 * B₀ + 3)
    (K2 := 16 * L₀) (e := 1 / 48) (Real.log_nonneg (by norm_num)) (by linarith) (by positivity)
    (by norm_num)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (2 : ℝ)] with 𝔪 h𝔪M h𝔪2
  intro 𝔟 V num h𝔟 h𝔟2 hV0 hV hnum0 hnum
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  set θ := 𝔪 ^ (-(1 / 24 : ℝ)) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos h𝔪0 _
  have htol : (𝔟 ^ (-(dExp / 200))) ^ 2 = 𝔟 ^ (-(dExp / 100)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
    congr 1
    push_cast
    ring
  have h𝔟sq : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    exact h𝔟2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h𝔪2) h𝔪0.le)
  have hlow : 𝔪 ^ (-(dExp / 50)) ≤ 𝔟 ^ (-(dExp / 100)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos h𝔟 h𝔟sq (show -(dExp / 100) ≤ 0 by linarith)
    rwa [← Real.rpow_mul h𝔪0.le, show (2 : ℝ) * -(dExp / 100) = -(dExp / 50) by ring] at h1
  have hX : 𝔪 ^ (1 / 48 : ℝ) / (16 * L₀) ≤
      (𝔟 ^ (-(dExp / 200))) ^ 2 / (8 * (θ * (2 * L₀))) := by
    have hden0 : 0 < 8 * (θ * (2 * L₀)) := by positivity
    rw [htol, div_le_div_iff₀ (by positivity) hden0]
    have e1 : 𝔪 ^ (1 / 48 : ℝ) * θ ≤ 𝔪 ^ (-(dExp / 50)) := by
      rw [hθ, ← Real.rpow_add h𝔪0]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
    calc 𝔪 ^ (1 / 48 : ℝ) * (8 * (θ * (2 * L₀)))
        = (𝔪 ^ (1 / 48 : ℝ) * θ) * (16 * L₀) := by ring
      _ ≤ 𝔟 ^ (-(dExp / 100)) * (16 * L₀) :=
          mul_le_mul_of_nonneg_right (e1.trans hlow) (by positivity)
  have hbig : Real.log 384 + (DS + 2 * B₀ + 3) * Real.log 𝔪 ≤
      (𝔟 ^ (-(dExp / 200))) ^ 2 / (8 * (θ * (2 * L₀))) := (hM 𝔪 h𝔪M).trans hX
  have hexp : Real.exp (-(𝔟 ^ (-(dExp / 200))) ^ 2 / (8 * (θ * (2 * L₀)))) ≤
      𝔪 ^ (-(DS + 2 * B₀ + 3)) / 384 := by
    rw [neg_div]
    refine (Real.exp_le_exp.2 (neg_le_neg hbig)).trans (le_of_eq ?_)
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 384),
      Real.rpow_def_of_pos h𝔪0, show Real.log 𝔪 * -(DS + 2 * B₀ + 3) =
        -((DS + 2 * B₀ + 3) * Real.log 𝔪) by ring]
    ring
  have h1 : num * (2 * V) ≤ 2 * 𝔪 ^ (2 * B₀ + 3) := by
    have h2 : num * V ≤ 𝔪 * 𝔪 ^ (2 * B₀ + 2) := mul_le_mul hnum hV hV0 h𝔪0.le
    have h3 : 𝔪 * 𝔪 ^ (2 * B₀ + 2) = 𝔪 ^ (2 * B₀ + 3) := by
      rw [show 2 * B₀ + 3 = (2 * B₀ + 2) + 1 by ring, Real.rpow_add_one h𝔪0.ne', mul_comm]
    linarith
  have h4 : 𝔪 ^ (2 * B₀ + 3) * 𝔪 ^ (-(DS + 2 * B₀ + 3)) = 𝔪 ^ (-DS) := by
    rw [← Real.rpow_add h𝔪0]
    congr 1
    ring
  calc num * (2 * V * Real.exp (-(𝔟 ^ (-(dExp / 200))) ^ 2 / (8 * (θ * (2 * L₀)))))
      = num * (2 * V) *
          Real.exp (-(𝔟 ^ (-(dExp / 200))) ^ 2 / (8 * (θ * (2 * L₀)))) := by ring
    _ ≤ 2 * 𝔪 ^ (2 * B₀ + 3) * (𝔪 ^ (-(DS + 2 * B₀ + 3)) / 384) :=
        mul_le_mul h1 hexp (Real.exp_pos _).le
          (mul_nonneg (by norm_num) (Real.rpow_nonneg h𝔪0.le _))
    _ = 𝔪 ^ (2 * B₀ + 3) * 𝔪 ^ (-(DS + 2 * B₀ + 3)) / 192 := by ring
    _ = 𝔪 ^ (-DS) / 192 := by rw [h4]

/-- The second-order sums: with the squared Hessian cap `c V^E`, the variance at most `1/𝔪` and a
mesh `V^{−A_g}`, `A_g ≥ E + 14 + D_*`, their failure is at most `𝔪^{−D_*}/192`. -/
private theorem fourthTests_chaos (DS Ec c : ℝ) (hDS : 0 ≤ DS) (hc : 0 < c) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ V mesh Ag num K : ℝ, 0 ≤ γ → γ ≤ 1 / 𝔪 → 𝔪 ^ 64 ≤ V → 0 ≤ mesh →
      mesh ≤ V ^ (-Ag) → Ec + 14 + DS ≤ Ag → 0 ≤ num → num ≤ V → K ^ 2 ≤ c * V ^ Ec →
      num * (V ^ 2 * (8 * (γ * mesh * γ * V ^ 2 * K ^ 2) /
        (V ^ (-(4 : ℝ))) ^ 2)) ≤ 𝔪 ^ (-DS) / 192 := by
  filter_upwards [eventually_ge_atTop (192 * 8 * c), eventually_ge_atTop (1 : ℝ)] with 𝔪 hK h1
  intro γ V mesh Ag num K hγ0 hγ hV hmesh0 hmesh hAg hnum0 hnum hKc
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪64 : 𝔪 ≤ 𝔪 ^ 64 := le_self_pow₀ h1 (by norm_num)
  have h𝔪V : 𝔪 ≤ V := h𝔪64.trans hV
  have hV1 : 1 ≤ V := h1.trans h𝔪V
  have hV0 : 0 < V := by linarith
  have hmono : num * (V ^ 2 * (8 * (γ * mesh * γ * V ^ 2 * K ^ 2) /
        (V ^ (-(4 : ℝ))) ^ 2)) ≤
      num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * K ^ 2) /
        (V ^ (-(4 : ℝ))) ^ 2)) := by
    have h2 : γ * mesh * γ ≤ 1 / 𝔪 * mesh * (1 / 𝔪) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hγ hmesh0) hγ hγ0
        (mul_nonneg (one_div_pos.2 h𝔪0).le hmesh0)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
        (sq_nonneg _)) (sq_nonneg _)) (by norm_num)) (sq_nonneg _)) (sq_nonneg _)) hnum0
  refine hmono.trans ?_
  have e1 : (V ^ (-(4 : ℝ))) ^ 2 = (V ^ (8 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast (V ^ (-(4 : ℝ))), ← Real.rpow_mul hV0.le,
      ← Real.rpow_natCast V 8, ← Real.rpow_neg hV0.le]
    norm_num
  set X := V ^ Ec with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hV0 _
  have hbig : V ^ (13 : ℕ) * X * mesh ≤ V ^ (-(1 : ℝ) - DS) := by
    have h2 : V ^ (13 : ℕ) * X * V ^ (-Ag) ≤ V ^ (-(1 : ℝ) - DS) := by
      rw [hX, ← Real.rpow_natCast V 13, ← Real.rpow_add hV0, ← Real.rpow_add hV0]
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      push_cast
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hmesh
      (mul_nonneg (pow_nonneg hV0.le _) hX0.le)) h2
  have hVDS : V ^ (-(1 : ℝ) - DS) ≤ 𝔪 ^ (-DS) * V⁻¹ := by
    rw [show -(1 : ℝ) - DS = -DS + -1 by ring, Real.rpow_add hV0, Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪V (by linarith)) (inv_nonneg.2 hV0.le)
  have hsum : num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * K ^ 2) /
      (V ^ (-(4 : ℝ))) ^ 2)) ≤ 8 * c * (1 / 𝔪 ^ 2) * (V ^ (13 : ℕ) * X * mesh) := by
    rw [e1, div_inv_eq_mul]
    have h0 : num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * K ^ 2) * V ^ (8 : ℕ))) ≤
        num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * (c * X)) * V ^ (8 : ℕ))) := by
      have hpre : 0 ≤ 1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 := by
        have := one_div_pos.2 h𝔪0
        positivity
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKc hpre) (by norm_num))
        (pow_nonneg hV0.le _)) (sq_nonneg _)) hnum0
    refine h0.trans ?_
    have h3 : num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * (c * X)) * V ^ (8 : ℕ))) =
        num * (8 * c * (1 / 𝔪 ^ 2) * (V ^ (12 : ℕ) * X * mesh)) := by
      ring
    rw [h3]
    have h4 : 0 ≤ 8 * c * (1 / 𝔪 ^ 2) * (V ^ (12 : ℕ) * X * mesh) := by
      have := hX0.le
      positivity
    refine (mul_le_mul_of_nonneg_right hnum h4).trans (le_of_eq ?_)
    ring
  refine hsum.trans ?_
  have h4 : 8 * c * (1 / 𝔪 ^ 2) * (V ^ (13 : ℕ) * X * mesh) ≤
      8 * c * (1 / 𝔪 ^ 2) * (𝔪 ^ (-DS) * V⁻¹) :=
    mul_le_mul_of_nonneg_left (hbig.trans hVDS) (by positivity)
  refine h4.trans ?_
  have h5 : 8 * c * (1 / 𝔪 ^ 2) * V⁻¹ ≤ 1 / 192 := by
    have h6 : 192 * 8 * c ≤ V := hK.trans h𝔪V
    have h7 : (1 : ℝ) / 𝔪 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ h1
    have h8 : 8 * c * V⁻¹ ≤ 1 / 192 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hV0 (by norm_num)]
      linarith
    calc 8 * c * (1 / 𝔪 ^ 2) * V⁻¹ = 8 * c * V⁻¹ * (1 / 𝔪 ^ 2) := by ring
      _ ≤ 8 * c * V⁻¹ * 1 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ 1 / 192 := by rwa [mul_one]
  have h9 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
  calc 8 * c * (1 / 𝔪 ^ 2) * (𝔪 ^ (-DS) * V⁻¹)
      = 𝔪 ^ (-DS) * (8 * c * (1 / 𝔪 ^ 2) * V⁻¹) := by ring
    _ ≤ 𝔪 ^ (-DS) * (1 / 192) := mul_le_mul_of_nonneg_left h5 h9
    _ = 𝔪 ^ (-DS) / 192 := by ring

/-! ### The branch of a node (§18.1 [sub:closure-1]) -/

section

variable {l : ℕ} [NeZero l]

/-- The continuation branch of a node under the stop: the primitive caps on the step ball and the
branch state of the one-step expansion. -/
private theorem fourthTests_branch {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A) {H0 : Matrix (Site l) (Site l) ℂ}
    {E γ Y ρ V M a P η : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : PassDiagNode_Pt H0 E γ Y ρ V M a P η p ν₀) :
    BaseExpand_Prim H0 E γ (stepTestBound_nu H0 E γ ρ ν₀) (stepTestBound_U V ρ p) V
        ((Cd + 16) * V ^ (A + 2)) ∧
      BranchState' H0 E γ Y a (4 / 3) M (stepTestBound_nu H0 E γ ρ ν₀) (stepTestBound_U V ρ p) p ∧
      Anderson2D.Stage.baseBranch H0 E γ Y (stepTestBound_nu H0 E γ ρ ν₀) p =
        Anderson2D.Stage.baseData H0 E γ Y p ν₀ := by
  obtain ⟨hbranch, hpU, hνp, hstep, -, hder⟩ := hbr l H0 E γ V ρ p ν₀ h.realSym h.γ_pos h.side_le
    h.beta_le h.root h.inv h.cap h.ρ_pos h.ρ_le
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans h.side_le
  have hV0 : 0 < V := by linarith
  have hV18 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hV18' : 0 ≤ V ^ (-18 : ℝ) := Real.rpow_nonneg hV0.le _
  have hρ1 : ρ ≤ 1 / 1000 := by
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := h.ρ_le
      _ ≤ 1 / (1000 * (4 / 3)) * 1 := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hball : 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
    calc 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / (1000 * (4 / 3)) * 1 * 1 := by
          have := h.ρ_pos.le
          gcongr
          linarith
      _ ≤ 1 / 2 := by norm_num
  have hρV : ρ ≤ V⁻¹ := by
    have h1 : V ^ (-18 : ℝ) ≤ V ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := h.ρ_le
      _ ≤ 1 * V ^ (-18 : ℝ) := by gcongr; norm_num
      _ ≤ V⁻¹ := by rw [one_mul]; exact h1
  have hds : ∀ q ∈ stepTestBound_U V ρ p, |q.2 - p.2| < 1 / 2 := by
    intro q hq
    have h3 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ := hq
    have h4 := norm_nonneg (q.1 - p.1)
    linarith
  have hprim := (be_prim h.realSym h.γ_pos h.side_le h.beta_le h.root h.cap hρV hCd hA hbranch hds
    (fun q hq => (hstep q hq).2) hder).1
  have ed : Anderson2D.Stage.baseBranch H0 E γ Y (stepTestBound_nu H0 E γ ρ ν₀) p =
      Anderson2D.Stage.baseData H0 E γ Y p ν₀ := by
    change Anderson2D.Stage.baseData H0 E γ Y p (stepTestBound_nu H0 E γ ρ ν₀ p) = _
    rw [show stepTestBound_nu H0 E γ ρ ν₀ p = ν₀ from hνp]
  have hmass := passDiagNode_mass_pos h.γ_pos h.Y_pos (Y := Y) h.root
  obtain ⟨-, -, eQ, -⟩ := passDiagCaps_base_eq H0 E γ h.Y_pos p ν₀
  have hinv : InvBound (Anderson2D.Stage.baseData H0 E γ Y p ν₀) (4 / 3) := by
    have h1 := (invBound_iff_opNormLe (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3)
      (div_pos (mul_pos h.γ_pos (Real.exp_pos _)) (one_div_pos.2 h.γ_pos))
      (fun z => h.root.2.2 z)).1 h.inv
    refine (invBound_iff_opNormLe _ (4 / 3) (hmass (0, 0)).1 fun z => (hmass z).2.1).2 ?_
    rw [show analyticQ (Anderson2D.Stage.baseData H0 E γ Y p ν₀).G
      (Anderson2D.Stage.baseData H0 E γ Y p ν₀).β = _ from eQ]
    exact h1
  exact ⟨hprim, ⟨h.realSym, h.γ_pos, h.Y_pos, h.one_lt, hbranch, hpU, by rw [ed]; exact hinv,
    by rw [ed]; exact h.size⟩, ed⟩

end

/-! ### The failure probability (§17.4 [sub:warm-4], §18.2 [inw:12.2]) -/

section

variable {l : ℕ} [NeZero l]

/-- The stage tests of §17.4 [sub:warm-4] of the warm stage: causal in the corrections, measurable
for the past at the end of the stage, and failing with conditional probability at most
`𝔪^{−D_*}/64` given the past at its start. -/
theorem fourthTests_prob (p : FourthTests_Cst) (hp : p.OK) (c₀ C₀ Ab B₀ L₀ : ℝ) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hL₀ : 0 < L₀) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (E aρ CP C Δ Cp Cc Ag j₀ : ℝ) (N : ℕ) (k : ℕ → ℕ),
      Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag →
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k → 19 ≤ aρ → Δ ≤ 1 / 4 → 1 ≤ Cp →
      StepTestsE (l := l) 𝔪 p.DS P k N
        (CorrHyp E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N 2 Cc)
        (fourthTests_T (l := l) (Ωs := Ωs) p E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp j₀ m g
            k) := by
  obtain ⟨hBs, hJ, hDS, hδR, hζm, hbS, hbS1⟩ := id hp
  obtain ⟨Cd, A, hCd, hA, hbranch⟩ := stb_branch_ex
  set a := Ab * (2 * B₀ + 64) with ha_def
  have ha : 0 < a := mul_pos (by linarith) (by linarith)
  obtain ⟨Cst, hCst, hdrift⟩ :=
    fourthStep_drift (4 / 3) a (4 + Real.sqrt p.J + 2 * p.J) (by norm_num) ha
  have herr := fourthTests_err (4 / 3) a Ab p.J p.δR p.ζm p.bS p.DS p.lmax
    (fourthTests_delta p.Bs p.K₀) (by norm_num) ha (lt_of_lt_of_le one_pos hAb) hJ hδR hζm hbS
    hbS1 hDS (fun n => (fourthTests_delta_mem hBs p.K₀ n).1.le)
  set cK : ℝ := (8 ^ (2 * p.lmax + 6) * 576 ^ 2 * 2048 * (Cd + 16) ^ (14 * p.lmax + 18)) ^ 2
    with hcK
  set Ec : ℝ := (A + 2) * (28 * p.lmax + 36) with hEc
  have hcK0 : 0 < cK := by
    have : 0 < Cd + 16 := by linarith
    positivity
  have hEc0 : 0 ≤ Ec := mul_nonneg (by linarith) (by positivity)
  have hev : ∀ (K s : ℝ), 0 < s → ∀ᶠ 𝔪 : ℝ in atTop, K ≤ 𝔪 ^ s := fun K s hs =>
    (tendsto_rpow_atTop hs).eventually_ge_atTop K
  refine ⟨Ec + 14 + p.DS, ?_⟩
  filter_upwards [fourthTests_stageNode p c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀, herr,
    fourthTests_prim p.DS B₀ L₀ hDS hB₀ hL₀, fourthTests_chaos p.DS Ec cK hDS hcK0,
    eventually_ge_atTop (24 * (Nat.factorial 12 * 2 ^ 12 : ℝ)), eventually_ge_atTop (16 : ℝ),
    eventually_ge_atTop (1 / c₀), hev (22 * C₀) (1 / 20) (by norm_num),
    hev p.J (1 / 10) (by norm_num), hev (4 * (1 + p.J) + Cst) (1 / 16) (by norm_num),
    eventually_ge_atTop ((p.lmax : ℝ) + 1)]
    with 𝔪 hnode herr hprim hchaos hC12 h16 hc₀𝔪 h22 hJ10 h416 hlm
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl63 hlB m hYlo hYhi hre n Ωs _ P _ g E aρ CP C Δ Cp Cc Ag
    j₀ N k hAg hmesh hdiv haρ hΔ hCp
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hγ𝔪0 : 0 < 1 / 𝔪 := by positivity
  have hγ1 : γ ≤ 1 / 𝔪 := (le_div_iff₀ h𝔪0).2 hγ𝔪
  have hrv : ∀ i, remVar (1 / 𝔪) (gridTime g i + Real.log (1 / (𝔪 * γ))) =
      remVar γ (gridTime g i) := fun i => ((remVar_shift h𝔪0 hγ hγ𝔪 (gridTime g i)).2).symm
  have hk : StrictMono k := hdiv.1
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h0
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h0) (show (0 : ℝ) ≤ Ab by linarith)
    linarith
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  set V : ℝ := (l : ℝ) ^ 2 with hVdef
  have hl2 : 𝔪 ^ 64 ≤ V := by
    calc 𝔪 ^ 64 = 𝔪 * 𝔪 ^ 63 := by ring
      _ ≤ 𝔪 * (γ * V) := mul_le_mul_of_nonneg_left hl63 h𝔪0.le
      _ = (γ * 𝔪) * V := by ring
      _ ≤ V := mul_le_of_le_one_left (sq_nonneg _) hγ𝔪
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl2
  have hV1 : (1 : ℝ) ≤ V := h𝔪1.trans h𝔪V
  have hV0 : (0 : ℝ) < V := lt_of_lt_of_le one_pos hV1
  have hY10 : m.im ≤ 𝔪 ^ (1 / 10 : ℝ) := by
    have h20 : 1 ≤ 𝔪 ^ (1 / 20 : ℝ) := Real.one_le_rpow h𝔪1 (by norm_num)
    have hlog : Real.log 𝔪 ≤ 20 * 𝔪 ^ (1 / 20 : ℝ) := by
      have h := Real.log_le_rpow_div h𝔪0.le (show (0 : ℝ) < 1 / 20 by norm_num)
      have e : 𝔪 ^ (1 / 20 : ℝ) / (1 / 20) = 20 * 𝔪 ^ (1 / 20 : ℝ) := by ring
      linarith
    have h1 : m.im ≤ 22 * C₀ * 𝔪 ^ (1 / 20 : ℝ) := by
      refine hYhi.trans ?_
      have h2 : 2 + Real.log 𝔪 ≤ 22 * 𝔪 ^ (1 / 20 : ℝ) := by linarith
      calc C₀ * (2 + Real.log 𝔪) ≤ C₀ * (22 * 𝔪 ^ (1 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 hC₀.le
        _ = 22 * C₀ * 𝔪 ^ (1 / 20 : ℝ) := by ring
    refine h1.trans ((mul_le_mul_of_nonneg_right h22 (by positivity)).trans (le_of_eq ?_))
    rw [← Real.rpow_add h𝔪0]
    norm_num
  set κ := fourthTests_kappa 𝔪 γ m.im j₀ with hκ_def
  have hκ0 : 0 ≤ κ := by
    rw [hκ_def, fourthTests_kappa]
    have := Real.rpow_nonneg h𝔪0.le (0.01 : ℝ)
    positivity
  refine ⟨fourthTests_causal p E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ m g k hk, fun ℰ hℰ => ?_⟩
  have hadapt : CorrAdapted k ℰ := hℰ.1
  have hs := hadapt.1
  have hme := hadapt.2
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hΦ : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω u := fun j _ => hme j
  have hV' : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω u := fun j _ => measurable_const
  set OK := fourthTests_stop p E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ m g (oneCell ℰ) k with hOKdef
  have hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i} := fun i =>
    fourthTests_stop_measurable p E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ m g (oneCell ℰ) k hk.monotone hΦ hV' i
  set obs := fourthTests_list l p κ with hobs_def
  have hobs := fourthTests_list_borel (l := l) p κ
  rw [← hobs_def] at hobs
  -- the observable at a node under the stop, at the variance `1/𝔪` and the shifted time
  have hF : ∀ (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (ν₀ : Site l → ℂ),
      stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i = some ν₀ →
      ∀ (X : RespData l → Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ),
      stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ d => X d) i Z =
        X (Anderson2D.Stage.baseData (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im
          (Z, gridTime g i + Real.log (1 / (𝔪 * γ)))
          (stepTestBound_nu (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) ρ ν₀
            (Z, gridTime g i + Real.log (1 / (𝔪 * γ))))) := by
    intro ω j i ν₀ hν X Z
    rw [stageRoot_eq_E, hcorr] at hν
    rw [stageObsFn_eq_E, hcorr]
    change X (stageLocalE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i Z) = _
    unfold stageLocalE stepTestBound_nu
    rw [hν, Option.getD_some,
      (baseStep_shift h𝔪0 hγ (stageBaseE m.im ℰ ω (j + 1)) E m.im ρ X ν₀ Z (gridTime g i)).1,
      baseData_shift h𝔪0 hγ]
  -- the facts at the nodes before the stop
  have hpt : ∀ j < N, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → 0 ≤ gridTime g i ∧ ∃ ν₀ : Site l → ℂ,
        stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i = some ν₀ ∧
        PassDiagNode_Pt (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im ρ V 𝔟 a (2 * Cp)
          (𝔟 ^ (-(dExp / 12))) (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) ν₀ ∧
        fourthTests_node p 𝔪 (rowB4 𝔪 j₀ (gridTime g i))
          (baseData (stageBaseE m.im ℰ ω (j + 1)) E 𝔪 γ m.im
            (gridX g γ i ω, gridTime g i) ν₀) := by
    intro j hj ω i hji hib
    have hkj : k j < k (j + 1) := hk (Nat.lt_add_one j)
    have hτ := stepTestProb_stop_le (OK ω) k j
    have hij : i < k (j + 1) := by omega
    have hok : OK ω i := by
      have h := stepTestProb_stop_ok (OK ω) k j (r := i - k j) (by omega)
      rwa [show k j + (i - k j) = i by omega] at h
    obtain ⟨htimes, -⟩ := stb_stage (l := l) g hdiv hj h𝔟1.le h𝔪1 hγ hl63
    obtain ⟨ht0, ht1, -⟩ := htimes i hji hij
    obtain ⟨ν₀, hν, hP, hdat, hN⟩ := hnode γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre n
      Ωs g E aρ CP C Δ Cp j₀ ℰ k hk hs haρ hΔ hCp ω j i hji hij ht0 ht1 hok
    rw [hdat] at hN
    exact ⟨ht0, ν₀, hν, hP, hN⟩
  have hdiag : ∀ (δ : ℝ) (q : ℕ) (κ' : ℝ) (d : RespData l) (a b : Site l), a ≠ b →
      fourthStep_obs δ q κ' d a b = 0 := fun δ q κ' d a b hab => by
    simp only [fourthStep_obs, diagonal_apply_ne _ hab]
  -- smoothness of the observable at a node before the stop
  set K : ℝ := 8 ^ (2 * p.lmax + 6) * 576 ^ 2 * 2048 *
    ((Cd + 16) * V ^ (A + 2)) ^ (14 * p.lmax + 18) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ (Cd + 16) * V ^ (A + 2) := mul_nonneg (by linarith) (Real.rpow_nonneg hV0.le _)
    positivity
  have hsm : ∀ j < N, ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a' b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a' b)
        (gridX g γ i ω) ∧
      ∀ y y' : Site l,
        ‖iteratedFDeriv ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a' b)
          (gridX g γ i ω) ![Pi.single y 1, Pi.single y' 1]‖ ≤ K := by
    intro j hj X hX ω i hji hib a' b
    obtain ⟨-, ν₀, hν, hP, -⟩ := hpt j hj ω i hji hib
    obtain ⟨q, hq, rfl⟩ := fourthTests_list_mem hX
    have hqm : q ≤ p.lmax := by omega
    set H0 := stageBaseE m.im ℰ ω (j + 1) with hH0
    set δ' := fourthTests_delta p.Bs p.K₀ q with hδ'
    set κ' : ℝ := if q = 0 then 0 else κ with hκ'
    set pt : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ)))
      with hpt_def
    have hκ'0 : 0 ≤ κ' := by
      rw [hκ']
      split_ifs
      exacts [le_rfl, hκ0]
    have hfun : (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
        (fun _ d => fourthStep_obs δ' q κ' d) i Z a' b) = fun Z =>
        fourthStep_obs δ' q κ' (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im (Z, pt.2)
          (stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ (Z, pt.2))) a' b := by
      funext Z
      rw [hF ω j i ν₀ hν (fun d => fourthStep_obs δ' q κ' d) Z]
    by_cases hab : a' = b
    swap
    · have h0 : (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
          (fun _ d => fourthStep_obs δ' q κ' d) i Z a' b) = fun _ => (0 : ℂ) := by
        rw [hfun]
        funext Z
        exact hdiag _ _ _ _ _ _ hab
      rw [h0]
      refine ⟨contDiffAt_const, fun y y' => ?_⟩
      rw [iteratedFDeriv_const_of_ne two_ne_zero]
      simpa using hK0
    subst hab
    obtain ⟨hBE, -, -⟩ := fourthTests_branch hCd hA hbranch hP
    set G : (Site l → ℝ) × ℝ → ℂ := fun q' => fourthStep_obs δ' q κ'
      (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im q'
        (stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ q')) a' a' with hG
    have hδ'm := fourthTests_delta_mem hBs p.K₀ q
    have hcap : branchStep_cap (stepTestBound_U V ρ pt) G K := by
      refine fourthStep_cap (Y := m.im) hBE hγ𝔪0 hY ?_ ?_ ?_ ?_ hδ'm.1.le hδ'm.2 hκ'0 le_rfl hqm a'
      · rw [one_div]
        exact inv_anti₀ h𝔪0 h𝔪V
      · exact ((div_le_one h𝔪0).2 h𝔪1).trans hV1
      · refine le_trans ?_ hYlo
        refine inv_le_of_inv_le₀ hc₀ ?_
        rw [inv_eq_one_div]
        exact hc₀𝔪.trans h𝔪V
      · refine hY10.trans (le_trans ?_ h𝔪V)
        have h1 := Real.rpow_le_rpow_of_exponent_le h𝔪1 (show (1 / 10 : ℝ) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at h1
    have hpU : pt ∈ stepTestBound_U V ρ pt := (fourthTests_branch (Y := m.im) hCd hA hbranch
      hP).2.1.2.2.2.2.2.1
    have hUo : IsOpen (stepTestBound_U V ρ pt) := hBE.isOpen
    have hGp : ContDiffAt ℝ 3 G pt := hcap.2.1.contDiffAt (hUo.mem_nhds hpU)
    refine ⟨?_, fun y y' => ?_⟩
    · rw [hfun]
      exact (hGp.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).comp pt.1
        (contDiffAt_id.prodMk contDiffAt_const)
    · rw [hfun]
      exact (stb_quad_le hUo hcap.2.1 hpU y y').trans (hcap.2.2 pt hpU 2 (by norm_num))
  have hd2 : ∀ j < N, ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a' b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a' b)
        (gridX g γ i ω) := fun j hj X hX ω i hji hib a' b =>
    (hsm j hj X hX ω i hji hib a' b).1
  have hd : ∀ j < N, ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a' b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a' b)
        (gridX g γ i ω) := fun j hj X hX ω i hji hib a' b =>
    (hd2 j hj X hX ω i hji hib a' b).differentiableAt (by norm_num)
  have hset : ∀ j, fourthTests_T (l := l) (Ωs := Ωs) p E 𝔪 γ 𝔟 ρ CP C Δ Cp j₀ m g k ℰ j =
      {ω | StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k OK obs obs (𝔟 ^ (-(dExp / 200)))
        (V ^ (-(4 : ℝ))) ω j} := fun j => rfl
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [hset j]
    exact stepTestProb_stageTestOK_measurable E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' OK _ _
      _ _ j (fun i hi => gridPast_mono (ι := Site l) (Ωs := Ωs) hi.le _ (hOK i)) hobs hobs
      (hd j hj) (hd2 j hj)
  -- the failure bound
  set θ : ℝ := 𝔪 ^ (-(1 / 24 : ℝ)) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos h𝔪0 _
  have hbr : ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ w : Site l → ℂ,
      g.stepVarN γ i *
          ∑ y, ∑ q', ‖(stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i y *ᵥ w) q'‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ q', ‖w q'‖ ^ 2 ∧
      g.stepVarN γ i *
          ∑ y, ∑ q', ‖((stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i y)ᴴ *ᵥ w) q'‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ q', ‖w q'‖ ^ 2 := by
    intro X hX ω i hji hib w
    obtain ⟨ht0, ν₀, hν, hP, hNode⟩ := hpt j hj ω i hji hib
    obtain ⟨q, hq, rfl⟩ := fourthTests_list_mem hX
    have hqm : q ≤ p.lmax := by omega
    set H0 := stageBaseE m.im ℰ ω (j + 1) with hH0
    set δ' := fourthTests_delta p.Bs p.K₀ q with hδ'
    set κ' : ℝ := if q = 0 then 0 else κ with hκ'
    set pt : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ)))
      with hpt_def
    set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν_def
    set Xf : Site l → (Site l → ℝ) × ℝ → ℂ := fun x q' =>
      fourthStep_obs δ' q κ' (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν q') x x with hXf
    have hfun : ∀ a' b : Site l, (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
        (fun _ d => fourthStep_obs δ' q κ' d) i Z a' b) = fun Z =>
        fourthStep_obs δ' q κ' (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im (Z, pt.2)
          (ν (Z, pt.2))) a' b := by
      intro a' b
      funext Z
      rw [hF ω j i ν₀ hν (fun d => fourthStep_obs δ' q κ' d) Z]
    set D := fun y => stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
      (fun _ d => fourthStep_obs δ' q κ' d) i y with hD
    have hDoff : ∀ y a' b, a' ≠ b → D y a' b = 0 := by
      intro y a' b hab
      change fderiv ℝ (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
        (fun _ d => fourthStep_obs δ' q κ' d) i Z a' b) pt.1 (Pi.single y 1) = 0
      have h0 : (fun Z => fourthStep_obs δ' q κ'
          (Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im (Z, pt.2) (ν (Z, pt.2))) a' b) =
          fun _ => (0 : ℂ) := by
        funext Z
        exact hdiag _ _ _ _ _ _ hab
      rw [hfun a' b, h0, fderiv_const_apply]
      rfl
    have hDdiag : ∀ y x, D y x x = fderiv ℝ (fun Z => Xf x (Z, pt.2)) pt.1 (Pi.single y 1) := by
      intro y x
      change fderiv ℝ (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
        (fun _ d => fourthStep_obs δ' q κ' d) i Z x x) pt.1 (Pi.single y 1) = _
      rw [hfun x x]
      rfl
    have hD_mulVec : ∀ y (z : Site l → ℂ) x, (D y *ᵥ z) x = D y x x * z x := by
      intro y z x
      rw [mulVec, dotProduct]
      exact Finset.sum_eq_single x (fun b _ hb => by rw [hDoff y x b hb.symm, zero_mul])
        fun h => absurd (Finset.mem_univ x) h
    have hD_conj : ∀ y (z : Site l → ℂ) x, ((D y)ᴴ *ᵥ z) x = star (D y x x) * z x := by
      intro y z x
      rw [mulVec, dotProduct]
      refine Finset.sum_eq_single x (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ x) h
      rw [conjTranspose_apply, hDoff y b x hb, star_zero, zero_mul]
    -- the noise bound of the column moment at a site
    have hnoise : ∀ x, Real.sqrt (∑ y, ‖noiseCoef (1 / 𝔪) (Xf x) pt y‖ ^ 2) ≤
        𝔪 ^ (-(1 / 48 : ℝ)) := by
      intro x
      obtain ⟨-, hBS, ed⟩ := fourthTests_branch (Y := m.im) hCd hA hbranch hP
      rw [← hν_def] at hBS ed
      obtain ⟨d, hd_def⟩ : ∃ d : RespData l,
          d = baseData H0 E 𝔪 γ m.im (gridX g γ i ω, gridTime g i) ν₀ := ⟨_, rfl⟩
      have hshift : d = Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im pt ν₀ := by
        rw [hd_def, baseData_shift h𝔪0 hγ]
      rw [← hshift] at ed
      rw [← hd_def] at hNode
      obtain ⟨hJ0, hPρ, hZ, h4⟩ := hNode
      have hroot : RootState d := by
        rw [hshift]
        exact passDiagNode_baseRoot hP.realSym hγ𝔪0 hY pt ν₀ hP.root
      have hinv : InvBound d (4 / 3) := by
        have h := hBS.2.2.2.2.2.2.1
        rwa [ed] at h
      have hsize : PolySize d 𝔟 a := by
        rw [hshift]
        exact hP.size
      have hdm : d.m = 𝔪 / m.im := by
        rw [hd_def]
        simp only [baseData]
      have hdβ : d.β = m.im ^ 2 * remVar γ (gridTime g i) := by
        rw [hd_def]
        simp only [baseData]
      have hm9 : 𝔪 ^ (9 / 10 : ℝ) ≤ d.m := by
        rw [hdm, le_div_iff₀ hY]
        refine (mul_le_mul_of_nonneg_left hY10 (Real.rpow_nonneg h𝔪0.le _)).trans (le_of_eq ?_)
        rw [← Real.rpow_add h𝔪0, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num, Real.rpow_one]
      have hJ9 : p.J ≤ 𝔪 ^ (9 / 10 : ℝ) :=
        hJ10.trans (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num))
      have hβ : 0 < d.β := hroot.1
      have hβ1 : d.β ≤ 1 := by
        rw [hdβ]
        have h1 : remVar γ (gridTime g i) ≤ 1 / 𝔪 := by
          refine le_trans ?_ hγ1
          unfold remVar
          exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht0))
        have h2 : m.im ^ 2 ≤ 𝔪 := by
          refine (pow_le_pow_left₀ hY.le hY10 2).trans ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
          have h3 := Real.rpow_le_rpow_of_exponent_le h𝔪1
            (show (1 / 10 : ℝ) * ((2 : ℕ) : ℝ) ≤ 1 by norm_num)
          rwa [Real.rpow_one] at h3
        refine (mul_le_mul h2 h1 (mul_nonneg hγ.le (Real.exp_pos _).le) h𝔪0.le).trans ?_
        rw [mul_one_div_cancel h𝔪0.ne']
      have herr' := herr l d 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 hroot hinv hsize hJ0 hm9 hβ1 hZ q hqm
      -- the column moments
      have hrowJ : ∀ x', ∑ y, d.mass y * d.D x' y ^ 2 ≤ p.J := fun x' => by
        refine le_trans (le_of_eq ?_) (le_trans
          (le_ciSup (f := fun a' => ∑ b, d.mass b * d.rho a' b ^ (2 * 0) * d.D a' b ^ 2)
            (Set.finite_range _).bddAbove x') hJ0)
        simp
      have hmass : ∀ z, 0 ≤ d.mass z := fun z => ((field_markov d hroot).2.2.2.2.1 z).le
      have hρ0 := fourth_rho_nonneg d
      have hT1 : 1 ≤ 1 + κ' * d.β := le_add_of_nonneg_right (mul_nonneg
        (by rw [hκ']; split_ifs; exacts [le_rfl, hκ0]) hβ.le)
      have hsJ := Real.sqrt_nonneg p.J
      have hkey : fourthStep_V δ' q d x ≤ max 1 p.J * (1 + κ' * d.β) ∧
          colI d 2 (fun z => (δ' * d.rho x z) ^ q) x ≤
            (3 + Real.sqrt p.J + p.J) * (1 + κ' * d.β) := by
        rcases hq with h0 | ⟨h100, -⟩
        · have hκ0' : κ' = 0 := by rw [hκ', ite_eq_left h0]
          have hb : (fun z => (δ' * d.rho x z) ^ q) = fun _ => (1 : ℝ) := by
            funext z
            rw [h0, pow_zero]
          rw [hκ0', zero_mul, add_zero, mul_one, mul_one, hb]
          constructor
          · refine le_trans (le_of_eq ?_) ((hrowJ x).trans (le_max_right _ _))
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [h0, Nat.mul_zero, pow_zero, mul_one]
          · exact (fourthTests_colI_zero d hroot hrowJ x).trans (by linarith)
        · have hq0 : q ≠ 0 := by omega
          have hδq : δ' = fourth_delta p.Bs p.K₀ q := by
            rw [hδ', fourthTests_delta, ite_eq_right hq0]
          have hκq : κ' = κ := by rw [hκ', ite_eq_right hq0]
          have hT : 1 + κ' * d.β = rowB4 𝔪 j₀ (gridTime g i) := by
            have h2 : (Anderson2D.Stage.baseData H0 E γ m.im (gridX g γ i ω, gridTime g i) ν₀).β =
                m.im ^ 2 * remVar γ (gridTime g i) := by
              simp only [Anderson2D.Stage.baseData]
            rw [hκq, hκ_def, fourthTests_kappa, hdβ, ← h2]
            exact fourthStep_rowB4 H0 E hγ hY 𝔪 j₀ (gridX g γ i ω, gridTime g i) ν₀
          have hB : ∀ x', ∑ y, d.mass y * (fourth_delta p.Bs p.K₀ q * d.rho x' y) ^ (4 * q) *
              d.D x' y ^ 2 ≤ 1 + κ' * d.β := fun x' => by
            rw [hT]
            have h := h4 q h100 hqm x'
            rwa [one_mul] at h
          constructor
          · refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans hT1) (le_max_left _ _))
            rw [hδq]
            exact hB x
          · have h := fourthTests_colI d hroot (Bs := p.Bs) (K₀ := p.K₀) hBs
              (show 1 ≤ q by omega) hPρ hrowJ hT1 hB x
            rw [hδq]
            exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hT1))
      have hJd : (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν pt).J 0 ≤
          (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν pt).m := by
        rw [ed]
        exact hJ0.trans (hJ9.trans hm9)
      have hmaxJ : max 1 p.J ≤ 1 + p.J := max_le (by linarith) (by linarith)
      have hKT : fourthStep_V δ' q (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν pt) x +
          colI (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν pt) 2
            (fun z => (δ' * (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν pt).rho x z) ^ q) x ≤
          (4 + Real.sqrt p.J + 2 * p.J) *
            (1 + κ' * (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν pt).β) := by
        rw [ed]
        have h1 := hkey.1.trans (mul_le_mul_of_nonneg_right hmaxJ (zero_le_one.trans hT1))
        refine (add_le_add h1 hkey.2).trans (le_of_eq ?_)
        ring
      have hδ'0 : 0 ≤ δ' := (fourthTests_delta_mem hBs p.K₀ q).1.le
      have hκ'0 : 0 ≤ κ' := by rw [hκ']; split_ifs; exacts [le_rfl, hκ0]
      obtain ⟨-, hn⟩ := hdrift l H0 E (1 / 𝔪) m.im 𝔟 δ' κ' ν _ pt q x hBS hδ'0 hκ'0 hJd hKT
      rw [ed] at hn
      refine hn.trans ?_
      obtain ⟨hcolD, -⟩ := herr' x (1 + κ' * d.β) hT1
      have hVT : fourthStep_V δ' q d x / (1 + κ' * d.β) ≤ 1 + p.J := by
        rw [div_le_iff₀ (lt_of_lt_of_le one_pos hT1)]
        exact hkey.1.trans (mul_le_mul_of_nonneg_right hmaxJ (zero_le_one.trans hT1))
      have hVT0 : 0 ≤ fourthStep_V δ' q d x / (1 + κ' * d.β) :=
        div_nonneg (fourthStep_V_nonneg δ' q d hmass x) (zero_le_one.trans hT1)
      have h34 : (fourthStep_V δ' q d x / (1 + κ' * d.β)) ^ (3 / 4 : ℝ) ≤ 1 + p.J := by
        refine (Real.rpow_le_rpow hVT0 hVT (by norm_num)).trans ?_
        have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + p.J by linarith)
          (show (3 / 4 : ℝ) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at h
      have hcolD0 : 0 ≤ colD d 2 (fun z => (δ' * d.rho x z) ^ q) x (1 + κ' * d.β) := by
        unfold colD
        exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hT1) _)
          (Real.iSup_nonneg fun θ => fourthTests_wNorm_nonneg _ hmass _)
      have hsqrt : Real.sqrt (d.J 0 / d.m) ≤ 𝔪 ^ (-(1 / 12 : ℝ)) := by
        have h1 : d.J 0 / d.m ≤ 𝔪 ^ (-(1 / 6 : ℝ)) := by
          have h2 : d.J 0 / d.m ≤ 𝔪 ^ (1 / 10 : ℝ) / 𝔪 ^ (9 / 10 : ℝ) :=
            div_le_div₀ (Real.rpow_nonneg h𝔪0.le _) (hJ0.trans hJ10)
              (Real.rpow_pos_of_pos h𝔪0 _) hm9
          refine h2.trans ?_
          rw [← Real.rpow_sub h𝔪0]
          exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
        refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔪0.le]
        norm_num
      have h12 : 0 ≤ 𝔪 ^ (-(1 / 12 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
      refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h34 (by norm_num)) hcolD hcolD0
        (by positivity)) (mul_le_mul_of_nonneg_left hsqrt hCst.le)).trans ?_
      rw [← add_mul]
      refine (mul_le_mul_of_nonneg_right h416 h12).trans (le_of_eq ?_)
      rw [← Real.rpow_add h𝔪0]
      norm_num
    -- the bracket at a site
    have hsite : ∀ x, g.stepVarN γ i * ∑ y, ‖D y x x‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) := by
      intro x
      have hpt2 : remVar (1 / 𝔪) pt.2 = remVar γ (gridTime g i) := hrv i
      have hrem : 0 < remVar (1 / 𝔪) pt.2 := mul_pos hγ𝔪0 (Real.exp_pos _)
      have hnc : ∀ y, ‖noiseCoef (1 / 𝔪) (Xf x) pt y‖ ^ 2 =
          remVar (1 / 𝔪) pt.2 * ‖D y x x‖ ^ 2 := by
        intro y
        rw [noiseCoef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt hrem.le, hDdiag]
      have h1 : remVar (1 / 𝔪) pt.2 * ∑ y, ‖D y x x‖ ^ 2 ≤ θ := by
        rw [Finset.mul_sum]
        simp_rw [← hnc]
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hnoise x) 2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
        refine h2.trans (le_of_eq ?_)
        rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
        norm_num
      obtain ⟨-, hv⟩ := stb_stepVar g hγ.le i
      rw [← hpt2] at hv
      have h2 : 0 ≤ gridTime g (i + 1) - gridTime g i :=
        sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
      have h3 : 0 ≤ ∑ y, ‖D y x x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc g.stepVarN γ i * ∑ y, ‖D y x x‖ ^ 2
          ≤ remVar (1 / 𝔪) pt.2 * (gridTime g (i + 1) - gridTime g i) *
              ∑ y, ‖D y x x‖ ^ 2 := mul_le_mul_of_nonneg_right hv h3
        _ = remVar (1 / 𝔪) pt.2 * (∑ y, ‖D y x x‖ ^ 2) *
              (gridTime g (i + 1) - gridTime g i) := by ring
        _ ≤ θ * (gridTime g (i + 1) - gridTime g i) := mul_le_mul_of_nonneg_right h1 h2
    have hsum : ∀ (F : Site l → Site l → ℂ), (∀ y x, ‖F y x‖ = ‖D y x x‖ * ‖w x‖) →
        g.stepVarN γ i * ∑ y, ∑ x, ‖F y x‖ ^ 2 ≤
          θ * (gridTime g (i + 1) - gridTime g i) * ∑ x, ‖w x‖ ^ 2 := by
      intro F hF'
      have h1 : ∑ y, ∑ x, ‖F y x‖ ^ 2 = ∑ x, (∑ y, ‖D y x x‖ ^ 2) * ‖w x‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by rw [hF', mul_pow]
      rw [h1, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hsite x) (sq_nonneg _)
    refine ⟨hsum (fun y x => (D y *ᵥ w) x) fun y x => ?_,
      hsum (fun y x => ((D y)ᴴ *ᵥ w) x) fun y x => ?_⟩
    · rw [hD_mulVec, norm_mul]
    · rw [hD_conj, norm_mul, norm_star]
  have hhess : ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a' a'' y y' : Site l,
      ‖stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i)
        (gridX g γ i ω) a' a'' y y'‖ ≤ K := fun X hX ω i hji hib a' a'' y y' =>
    (hsm j hj X hX ω i hji hib a' a'').2 y y'
  obtain ⟨-, hT⟩ := stb_stage (l := l) g hdiv hj h𝔟1.le h𝔪1 hγ hl63
  have hfail := stb_stageFail (l := l) P E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' hγ h𝔪0 OK
    hOK obs obs hobs hobs (tol := 𝔟 ^ (-(dExp / 200))) (tolχ := V ^ (-(4 : ℝ))) (θ := θ)
    (T := 2 * L₀) (K := K) (M := γ * g.mesh) j (Real.rpow_pos_of_pos h𝔟0 _)
    (Real.rpow_pos_of_pos hV0 _) hθ0 (by linarith) hT (fun i => stb_stepVar_mesh g hγ.le i)
    (hd j hj) (hd2 j hj) hbr hhess
  rw [hset j]
  refine stb_jfb_le ?_ hfail
  have hmesh0 : 0 ≤ g.mesh := by
    have h1 := (stb_stepVar_mesh g hγ.le 0)
    have h2 := (stb_stepVar g hγ.le 0).1
    have h3 := h2.trans h1
    exact nonneg_of_mul_nonneg_right h3 hγ
  have hdraw : 2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico (k j) (min (k (j + 1)) n),
      Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-p.DS) / 192 := by
    have hC : 24 * (Nat.factorial 12 * 2 ^ 12 : ℝ) ≤ 𝔪 ^ 2 :=
      hC12.trans (le_self_pow₀ h𝔪1 (by norm_num))
    refine (stb_rate_draw (l := l) g hγ hγ𝔪 h𝔪1 (DS := p.DS + 1) hC h𝔪V hmesh (by linarith)
      (by linarith) (k j) (k (j + 1))).trans ?_
    have h1 : 𝔪 ^ (-(p.DS + 1)) = 𝔪 ^ (-p.DS) / 𝔪 := by
      rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv]
    rw [h1, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left (show (192 : ℝ) ≤ 𝔪 * 12 by linarith)
      (Real.rpow_nonneg h𝔪0.le (-p.DS))
    linarith
  have hlen0 : (0 : ℝ) ≤ (obs.length : ℝ) := Nat.cast_nonneg _
  have hlen : (obs.length : ℝ) ≤ 𝔪 := by
    refine le_trans ?_ hlm
    exact_mod_cast fourthTests_list_length (l := l) p κ
  have hVB : V ≤ 𝔪 ^ (2 * B₀ + 2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    congr 1
    push_cast
    ring
  have hprim' := hprim 𝔟 V _ h𝔟0 h𝔟2 hV0.le hVB hlen0 hlen
  have hKsq : K ^ 2 ≤ cK * V ^ Ec := by
    have hB0 : 0 ≤ Cd + 16 := by linarith
    have e2 : (V ^ (A + 2)) ^ (28 * p.lmax + 36) = V ^ Ec := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le, hEc]
      congr 1
      push_cast
      ring
    have e3 : K ^ 2 = cK * V ^ Ec := by
      rw [← e2, hK, hcK]
      generalize Cd + 16 = X
      generalize V ^ (A + 2) = Y
      ring
    exact e3.le
  have hchaos' := hchaos γ V g.mesh Ag _ K hγ.le hγ1 hl2 hmesh0 hmesh hAg hlen0 (hlen.trans h𝔪V)
    hKsq
  have hcard : (Fintype.card (Site l) : ℝ) = V := stb_card
  rw [hcard] at hdraw ⊢
  have hfin : 𝔪 ^ (-p.DS) / 192 + 𝔪 ^ (-p.DS) / 192 + 𝔪 ^ (-p.DS) / 192 =
      𝔪 ^ (-p.DS) / 64 := by ring
  rw [← hfin]
  exact add_le_add (add_le_add hdraw hprim') hchaos'

end

end AndersonEdge
