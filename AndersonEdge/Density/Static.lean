module

public import AndersonEdge.Assembly.PathNet
public import AndersonEdge.Density.Bridge
public import AndersonEdge.Density.Rows
public import AndersonEdge.Density.PathData
public import AndersonEdge.Density.CurveSup

/-!
# The static tests of the density comparison

§39.1 [inw:33.1]: the tests at the outputs for all prospective sites and all late times are bounded
by the unrestricted Gaussian law, before a site is selected and before anything is conditioned on
the warm stage. They are known at the node of the late time.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

/-! ### The sums of the draws and the elapsed times -/

/-- The standard Gaussian law is a probability law. -/
private theorem static_prob (κ : Type) [Fintype κ] : IsProbabilityMeasure (stdGauss κ) := by
  unfold stdGauss
  infer_instance

/-- The coordinates of the standard Gaussian field at different sites are a standard Gaussian
field. -/
private theorem static_restrict {ι κ : Type} [Fintype ι] [Fintype κ] {e : κ → ι}
    (he : Function.Injective e) :
    MeasurePreserving (fun x : ι → ℝ => x ∘ e) (stdGauss ι) (stdGauss κ) := by
  classical
  have hm : Measurable fun x : ι → ℝ => x ∘ e := Measurable.of_eval fun v => measurable_pi_apply _
  have hi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => ProbabilityTheory.gaussianReal 0 1)
    (X := fun _ x => x) fun _ => aemeasurable_id
  have h1 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun v : κ => (measurable_pi_apply (e v)).aemeasurable)).1 (hi.precomp he)
  have h2 : (fun v : κ => (Measure.pi fun _ : ι => ProbabilityTheory.gaussianReal 0 1).map
      fun x => x (e v)) = fun _ => ProbabilityTheory.gaussianReal 0 1 := funext fun v =>
    (measurePreserving_eval (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) (e v)).map_eq
  exact ⟨hm, h1.trans (congrArg Measure.pi h2)⟩

/-- The times of the nodes increase strictly up to the last node. -/
private theorem static_time_lt {n : ℕ} (g : GridNodes n) {m m' : ℕ} (h : m < m') (h' : m' ≤ n) :
    gridTime g m < gridTime g m' := by
  unfold gridTime
  exact g.strictMono (Fin.mk_lt_mk.2 (by omega))

/-- The variance of one step in the times of its nodes. -/
private theorem static_step {n : ℕ} (g : GridNodes n) (γ : ℝ) (j : Fin n) :
    g.stepVar γ j = γ * (Real.exp (-gridTime g j) - Real.exp (-gridTime g (j + 1))) := by
  have h1 : g.time j.castSucc = gridTime g j := by
    unfold gridTime
    exact congrArg g.time (Fin.ext (min_eq_left j.isLt.le).symm)
  have h2 : g.time j.succ = gridTime g (j + 1) := by
    unfold gridTime
    exact congrArg g.time (Fin.ext (min_eq_left (Nat.succ_le_of_lt j.isLt)).symm)
  unfold GridNodes.stepVar remVar
  rw [h1, h2]
  ring

/-- The variance of the increment between two nodes. -/
private theorem static_var {n : ℕ} (g : GridNodes n) {k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ n) :
    ∑ i : Fin n, (if k ≤ (i : ℕ) ∧ (i : ℕ) < k' then g.stepVar 1 i else 0) =
      Real.exp (-gridTime g k) - Real.exp (-gridTime g k') := by
  have h1 : ∑ i : Fin n, (if k ≤ (i : ℕ) ∧ (i : ℕ) < k' then g.stepVar 1 i else 0) =
      ∑ i ∈ Finset.range n, if k ≤ i ∧ i < k' then
        Real.exp (-gridTime g i) - Real.exp (-gridTime g (i + 1)) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if k ≤ i ∧ i < k' then
      Real.exp (-gridTime g i) - Real.exp (-gridTime g (i + 1)) else 0) n]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [static_step, one_mul]
  have h2 : (Finset.range n).filter (fun i => k ≤ i ∧ i < k') = Finset.Ico k k' := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h1, ← Finset.sum_filter, h2]
  have h3 := Finset.sum_Ico_sub (fun i => -Real.exp (-gridTime g i)) hk
  have h4 : ∀ i, Real.exp (-gridTime g i) - Real.exp (-gridTime g (i + 1)) =
      -Real.exp (-gridTime g (i + 1)) - -Real.exp (-gridTime g i) := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h4 i, h3]
  ring

/-- The increment of the native diagonal is a multiple of the standardized increment, §39.1
[inw:33.1]. -/
private theorem static_increment {l n : ℕ} {Ωs : Fin (n + 1) → Type} (g : GridNodes n) {γ : ℝ}
    (hγ : 0 ≤ γ) {k k' : ℕ} (hk : k < k') (hk' : k' ≤ n) (ω : GridSpace (Site l) n Ωs)
    (x : Site l) :
    gridX g γ k' ω x - gridX g γ k ω x =
      √(γ * (Real.exp (-gridTime g k) - Real.exp (-gridTime g k'))) * endDraw g k k' ω x := by
  have hV : 0 < Real.exp (-gridTime g k) - Real.exp (-gridTime g k') :=
    sub_pos.2 (Real.exp_lt_exp.2 (neg_lt_neg (static_time_lt g hk hk')))
  unfold gridX endDraw endCoef
  rw [static_var g hk.le hk', ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : g.stepVar γ j = γ * g.stepVar 1 j := by rw [static_step, static_step, one_mul]
  by_cases a1 : (j : ℕ) < k
  · rw [ite_eq_left (a1.trans hk), ite_eq_left a1, ite_eq_right (by omega)]
    ring
  · by_cases a2 : (j : ℕ) < k'
    · rw [ite_eq_left a2, ite_eq_right a1, ite_eq_left ⟨not_lt.1 a1, a2⟩, h1,
        Real.sqrt_mul hγ, Real.sqrt_mul hγ, sub_zero]
      have := (Real.sqrt_pos.2 hV).ne'
      field_simp
    · rw [ite_eq_right a2, ite_eq_right a1, ite_eq_right (by omega)]
      ring

/-- The elapsed times and the amplitude of the new part, §39.1 [inw:33.1]: for `0 < r < t` the
parameters `M_r`, `M_t` and `s` satisfy `M_t/M_r = 1 − s²` and `M_t(h²/u)(e^{−r} − e^{−t}) = s²`. -/
private theorem static_amp {u h r t : ℝ} (hu : 0 < u) (hh : 0 < h) (hr : 0 < r) (ht : r < t) :
    0 < newAmp r t ∧ √(lateM u h t) = √(1 - newAmp r t ^ 2) * √(lateM u h r) ∧
      √(lateM u h t) * √(h ^ 2 / u * (Real.exp (-r) - Real.exp (-t))) = newAmp r t := by
  have e1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e2 : Real.exp (-t) < Real.exp (-r) := Real.exp_lt_exp.2 (by linarith)
  have hs : newAmp r t ^ 2 = (Real.exp (-r) - Real.exp (-t)) / (1 - Real.exp (-t)) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have d1 : 1 - Real.exp (-r) ≠ 0 := by linarith
  have d2 : 1 - Real.exp (-t) ≠ 0 := by linarith
  have hM : 0 ≤ lateM u h t := div_nonneg hu.le (mul_nonneg (sq_nonneg h) (by linarith))
  have hs' : 1 - newAmp r t ^ 2 = (1 - Real.exp (-r)) / (1 - Real.exp (-t)) := by
    rw [hs]
    field_simp
    ring
  refine ⟨Real.sqrt_pos.2 (div_pos (by linarith) (by linarith)), ?_, ?_⟩
  · rw [hs', ← Real.sqrt_mul (div_nonneg (by linarith) (by linarith))]
    refine congrArg Real.sqrt ?_
    unfold lateM
    field_simp
  · rw [← Real.sqrt_mul hM]
    unfold newAmp
    refine congrArg Real.sqrt ?_
    unfold lateM
    field_simp

/-! ### The tests at one square -/

/-- The tests at one square fail rarely, §39.1 [inw:33.1], in the fine and in the literal case: the
bound is a summand of `static_row`. -/
theorem cell_exit (cc : ChartConst) (hcc : cc.Ok) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u h d r t : ℝ, u₀ ≤ u →
    0 < h → 1 + Real.log (1 / h) ≤ 8 * u → |d| ≤ h ^ 2 → insertTime u ≤ r → r ≤ insertTime u + 1 →
    r + 1 ≤ t → let D := cc.cell u h d t
      ((stdGauss (Sq D.side)).prod (stdGauss (Sq D.side))) {p | p.1 ∈ D.Ret ∧
        √(1 - newAmp r t ^ 2) • p.1 + newAmp r t • p.2 ∉ goodOut (√(1 - newAmp r t ^ 2))
          (newAmp r t) (flowTime u) (curveBd u) D.Dom D.b D.Φ p.1} ≤
      ENNReal.ofReal (Real.exp (-(3 * precU u ^ 2)) +
        3 * (|cc.Cp| * Real.exp (-(accA cc.a₀ * precU u))) + Real.exp (-(momOrd u : ℝ)) +
          2 * Real.exp (-(2 * u ^ 4))) := by
  obtain ⟨u₁, h₁, H₁⟩ := cell_ok cc hcc
  obtain ⟨u₂, -, H₂⟩ := chart_angle cc.C cc.C₁
  refine ⟨max u₁ u₂, h₁.trans (le_max_left _ _), ?_⟩
  intro u h d r t hu hh hlog hd hr hr' ht
  have hu1 := (le_max_left _ _).trans hu
  have hu2 : 2 ≤ u := h₁.trans hu1
  have hi : 0 < insertTime u := by unfold insertTime; positivity
  obtain ⟨a1, a2, -⟩ := amp_lower hi hr hr' ht
  have hok := H₁ u h d t hu1 hh hlog hd (by linarith)
  have hρ : 0 ≤ flowTime u := by unfold flowTime varDev; positivity
  have hΛ : 0 ≤ cellBd u := (Real.exp_pos _).le
  have hq : (2 : ℝ) ≤ momOrd u := by
    unfold momOrd
    have h5 : (2 : ℝ) ≤ precU u := by
      have h7 : 0 < listCost u := by unfold listCost; positivity
      have h6 : 1 ≤ listCost u := by
        unfold listCost; exact Real.one_le_rpow (by linarith) (by unfold fineExp; norm_num)
      unfold precU
      linarith [Real.add_one_le_exp (10 * listCost u)]
    exact le_trans (by nlinarith) (Nat.le_ceil _)
  have hW : Real.exp 1 * √(momOrd u) * ((1 + 2 * flowTime u) * cellBd u) ≤ curveBd u := le_rfl
  have has : √(1 - newAmp r t ^ 2) ^ 2 + newAmp r t ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith)]; ring
  obtain ⟨D, hD⟩ : ∃ D, D = cc.cell u h d t := ⟨_, rfl⟩
  dsimp only
  rw [← hD] at hok ⊢
  unfold ChartConst.cell at hD
  split_ifs at hD with hc
  · obtain ⟨Q, hQ⟩ : ∃ Q, Q = hc.2.some := ⟨_, rfl⟩
    rw [← hQ] at hD
    subst hD
    obtain ⟨α, b1, b2, b3⟩ := (H₂ u ((le_max_right _ _).trans hu)).2 r t
      (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    have h5 := chart_exit Q hok hρ hΛ b1 (by rw [b2]; exact a1) hq hW
    rw [b2, b3] at h5
    refine h5.trans ?_
    calc _ ≤ ENNReal.ofReal (Real.exp (-(3 * precU u ^ 2))) +
          ENNReal.ofReal (3 * (|cc.Cp| * Real.exp (-(accA cc.a₀ * precU u)))) +
            ENNReal.ofReal (Real.exp (-(momOrd u : ℝ))) := by
          gcongr; exact le_abs_self _
      _ = ENNReal.ofReal (Real.exp (-(3 * precU u ^ 2)) +
          3 * (|cc.Cp| * Real.exp (-(accA cc.a₀ * precU u))) + Real.exp (-(momOrd u : ℝ))) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-(2 * u ^ 4))])
  · subst hD
    have h5 := goodOut_tail hok.flow has a1 hρ hΛ hq hW
    have h6 : ((stdGauss (Sq 1)).prod (stdGauss (Sq 1))) {p | 2 * u ^ 2 <
        |(√(1 - newAmp r t ^ 2) • p.1 + newAmp r t • p.2) litPt|} ≤
          ENNReal.ofReal (2 * Real.exp (-(2 * u ^ 4))) := by
      have := static_prob (Sq 1)
      have hm : MeasurableSet {X : Sq 1 → ℝ | 2 * u ^ 2 < |X litPt|} :=
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (measurable_pi_apply litPt))
      have h7 := (rotate_pair (κ := Sq 1) has a1).measure_preimage
        (measurable_fst hm).nullMeasurableSet
      refine (le_of_eq h7).trans ?_
      have h8 : (Prod.fst ⁻¹' {X : Sq 1 → ℝ | 2 * u ^ 2 < |X litPt|} :
          Set ((Sq 1 → ℝ) × (Sq 1 → ℝ))) = {X | 2 * u ^ 2 < |X litPt|} ×ˢ Set.univ := by ext; simp
      rw [h8, Measure.prod_prod, measure_univ, mul_one]
      have h9 := PathPoint.std_tail litPt (show 0 ≤ 2 * u ^ 2 by positivity)
      rwa [show (2 * u ^ 2) ^ 2 / 2 = 2 * u ^ 4 by ring] at h9
    refine (measure_mono (t := {p | 2 * u ^ 2 <
        |(√(1 - newAmp r t ^ 2) • p.1 + newAmp r t • p.2) litPt|} ∪ _) ?_).trans
      ((measure_union_le _ _).trans ((add_le_add h6 h5).trans ?_))
    · rintro p ⟨-, hp⟩
      by_cases h9 : √(1 - newAmp r t ^ 2) • p.1 + newAmp r t • p.2 ∈ (litCell (lateM u h t) u).Dom
      · exact Or.inr ⟨h9, hp⟩
      · exact Or.inl (show 2 * u ^ 2 < _ from not_le.1 h9)
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ Real.exp (-(3 * precU u ^ 2)) +
        3 * (|cc.Cp| * Real.exp (-(accA cc.a₀ * precU u))) := by positivity
      linarith

/-! ### The pair of the field and of the increment -/

/-- The later field in the coordinates of the bridge: `X' = aX + sZ` with the endpoint `Z` of
`setEnd`, §39.1 [inw:33.1]. -/
theorem stdNative_end {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (g : GridNodes n) {u h : ℝ}
    (hu : 0 < u) (hh : 0 < h) {n₀ k k' : ℕ} (hn : n₀ < k) (hk : k < k') (hk' : k' ≤ n)
    (h0 : gridTime g n₀ = -(2 * Real.log h)) (ω : GridSpace (Site l) n Ωs) :
    let s := newAmp (gridTime g k - gridTime g n₀) (gridTime g k' - gridTime g n₀)
    stdNative g u h n₀ k' ω = √(1 - s ^ 2) • stdNative g u h n₀ k ω + s • endDraw g k k' ω := by
  dsimp only
  have hr : 0 < gridTime g k - gridTime g n₀ :=
    sub_pos.2 (static_time_lt g hn (hk.le.trans hk'))
  have ht : gridTime g k - gridTime g n₀ < gridTime g k' - gridTime g n₀ :=
    sub_lt_sub_right (static_time_lt g hk hk') _
  obtain ⟨-, a2, a3⟩ := static_amp hu hh hr ht
  have e1 : Real.exp (2 * Real.log h) = h ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hh, sq]
  have e2 : ∀ m, Real.exp (-gridTime g m) =
      h ^ 2 * Real.exp (-(gridTime g m - gridTime g n₀)) := fun m => by
    rw [← e1, ← Real.exp_add, h0]
    refine congrArg Real.exp ?_
    ring
  have e3 : 1 / u * (Real.exp (-gridTime g k) - Real.exp (-gridTime g k')) =
      h ^ 2 / u * (Real.exp (-(gridTime g k - gridTime g n₀)) -
        Real.exp (-(gridTime g k' - gridTime g n₀))) := by
    rw [e2 k, e2 k']
    ring
  funext x
  have h1 := static_increment g (γ := 1 / u) (by positivity) hk hk' ω x
  rw [e3] at h1
  have h2 : gridX g (1 / u) k' ω x - gridX g (1 / u) n₀ ω x =
      (gridX g (1 / u) k ω x - gridX g (1 / u) n₀ ω x) +
        (gridX g (1 / u) k' ω x - gridX g (1 / u) k ω x) := by ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdNative, nativeX]
  rw [h2, h1, mul_add, ← mul_assoc, a3, a2, mul_assoc]

/-- The law of the pair of the field at `i` and of the standardized increment on one square: two
independent standard vectors, §39.1 [inw:33.1]. -/
theorem pair_law {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {u h : ℝ}
    (hu : 0 < u) (hh : 0 < h) {n₀ k k' : ℕ} (hn : n₀ < k) (hk : k < k') (hk' : k' ≤ n)
    (h0 : gridTime g n₀ = -(2 * Real.log h)) {κ : Type} [Fintype κ] {p : κ → Site l}
    (hp : Function.Injective p) :
    MeasurePreserving (fun ω : GridSpace (Site l) n Ωs =>
        (stdNative g u h n₀ k ω ∘ p, endDraw g k k' ω ∘ p)) (gridMeasure P)
      ((stdGauss κ).prod (stdGauss κ)) := by
  have := static_prob κ
  have := static_prob (Site l)
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure
    infer_instance
  obtain ⟨hXl, hXm⟩ := stdNative_law (l := l) P g hu hh hn (hk.le.trans hk') h0
  obtain ⟨Z, hZ, hZl, hind, hsplit⟩ := stdNative_split (l := l) P g hu hh hn hk hk' h0
  have hr : 0 < gridTime g k - gridTime g n₀ :=
    sub_pos.2 (static_time_lt g hn (hk.le.trans hk'))
  obtain ⟨hs, -, -⟩ := static_amp hu hh hr
    (sub_lt_sub_right (static_time_lt g hk hk') (gridTime g n₀))
  -- the standard vector of the split is the standardized increment
  have hZe : Z = fun ω => endDraw g k k' ω := by
    funext ω x
    have h1 := congrFun (stdNative_end g hu hh hn hk hk' h0 ω) x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [hsplit ω x] at h1
    exact mul_left_cancel₀ hs.ne' (add_left_cancel h1)
  have hXm' := hXm.mono (gridPast_le k) le_rfl
  have hfun : ProbabilityTheory.IndepFun (stdNative g u h n₀ k) Z (gridMeasure P) :=
    ProbabilityTheory.indep_of_indep_of_le_left hind hXm.comap_le
  have hpair : MeasurePreserving (fun ω : GridSpace (Site l) n Ωs => (stdNative g u h n₀ k ω, Z ω))
      (gridMeasure P) ((stdGauss (Site l)).prod (stdGauss (Site l))) := by
    refine ⟨hXm'.prodMk hZ, ?_⟩
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hXm'.aemeasurable
      hZ.aemeasurable).1 hfun, hXl, hZl]
  rw [hZe] at hpair
  exact ((static_restrict hp).prod (static_restrict hp)).comp hpair

/-! ### The tests on the path -/

namespace AsmPath

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
  {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam}

/-- The standardized field at the time `i` is that of the node `1`. -/
private theorem static_std (Q : AsmPath l kt n Ωs) (H : HostPar) :
    Q.std H = stdNative Q.g H.u H.h Q.n₀ (Q.nd 1) := by
  funext ω x
  simp only [AsmPath.std, stdNative, lateM]

/-- The nodes of the stages increase, and they are nodes of the grid. -/
private theorem static_nodes (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) {m m' : ℕ}
    (hm' : m' ≤ lastLevel + 1) : (m ≤ m' → Q.nd m ≤ Q.nd m') ∧ (m < m' → Q.nd m < Q.nd m') ∧
      Q.n₀ < Q.nd m' ∧ Q.nd m' ≤ n := by
  have hmono : ∀ j ≤ lastLevel + 1, ∀ i ≤ j, Q.nd i ≤ Q.nd j := by
    intro j hj i hi
    induction j, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hQ.nodes.2.1 j (by omega)).le
  exact ⟨hmono m' hm' m, fun h => (hQ.nodes.2.1 m (by omega)).trans_le (hmono m' hm' (m + 1) h),
    hQ.nodes.1.trans_le (hmono m' hm' 0 (Nat.zero_le _)),
    (hmono _ le_rfl m' hm').trans hQ.nodes.2.2.1.le⟩

/-- The clock at the node of the physical time zero, and the elapsed time of a stage. -/
private theorem static_clock (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) :
    gridTime Q.g Q.n₀ = -(2 * Real.log H.h) ∧
      ∀ m, gridTime Q.g (Q.nd m) - gridTime Q.g Q.n₀ = Q.t H m := by
  obtain ⟨Ng, x, hg⟩ := hQ.grid
  have h1 := hg.start.2
  unfold physTime at h1
  have h2 : gridTime Q.g Q.n₀ = -(2 * Real.log H.h) := by linarith
  refine ⟨h2, fun m => ?_⟩
  rw [h2]
  unfold AsmPath.t physTime
  ring

/-- The amplitude at a late level in the time of the node of `i` and the time of the level. -/
private theorem static_level (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) {r : ℕ} (hr : 1 ≤ r)
    (hr' : r ≤ lastLevel) : Q.amp r = newAmp (Q.t H 1) (Q.τ r) := by
  obtain ⟨-, h⟩ := static_clock hQ
  unfold AsmPath.amp
  rw [h, h, hQ.times.2.2.2 r hr hr']

/-- The set of the sites at which the test of a level fails. -/
private theorem static_mem (Q : AsmPath l kt n Ωs) (cc : ChartConst) (H : HostPar) (r : ℕ)
    (ω : GridSpace (Site l) n Ωs) : ω ∈ Q.lateTests cc H r ↔
      ∀ c : Site l, Q.std H ω ∘ sqPt c (Q.lateCell cc H r).side ∈ (Q.lateCell cc H r).Ret →
        stdNative Q.g H.u H.h Q.n₀ (Q.nd (r + 1)) ω ∘ sqPt c (Q.lateCell cc H r).side ∈
          goodOut (√(1 - Q.amp r ^ 2)) (Q.amp r) (flowTime H.u) (curveBd H.u)
            (Q.lateCell cc H r).Dom (Q.lateCell cc H r).b (Q.lateCell cc H r).Φ
              (Q.std H ω ∘ sqPt c (Q.lateCell cc H r).side) := by
  simp only [AsmPath.lateTests, Set.mem_ofPred_eq]

end AsmPath

/-- The tests at a level are an event of the past at its node, §39.1 [inw:33.1]. -/
theorem lateTests_meas (cc : ChartConst) (hcc : cc.Ok) (κ : ℝ) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (K : StageConst) (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (𝒞 : SiteFam) (A₀ a ε N0 AF D : ℝ),
    u₀ ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → ∀ r, numOrd < r → r ≤ lastLevel →
      MeasurableSet[gridPast (Q.nd (r + 1))] (Q.lateTests cc H r) := by
  classical
  obtain ⟨u₁, h₁, H₁⟩ := cell_ok cc hcc
  obtain ⟨u₂, h₂, H₂⟩ := late_after
  refine ⟨max u₁ u₂, h₁.trans (le_max_left _ _), ?_⟩
  intro K H l kt n _ _ Ωs _ Q 𝒞 A₀ a ε N0 AF D hu hQ r hr hr'
  obtain ⟨u1, u2⟩ := max_le_iff.1 hu
  have hu0 : 0 < H.u := by linarith
  have hτ := H₂ _ u2 _ hQ.times.2.2.1 r hr
  have hi : 0 ≤ insertTime H.u := Real.rpow_nonneg hu0.le _
  obtain ⟨hh, hlog, hd, -⟩ := AsmPath.mesh_of_ok hQ
  have hc : (Q.lateCell cc H r).Ok (flowTime H.u) (cellBd H.u) :=
    H₁ H.u H.h H.d (Q.τ r) u1 hh hlog hd (by linarith)
  obtain ⟨h0, -⟩ := AsmPath.static_clock hQ
  obtain ⟨m1, -, -, -⟩ := AsmPath.static_nodes hQ (m := 1) (m' := r + 1) (by omega)
  obtain ⟨-, -, n1, n2⟩ := AsmPath.static_nodes hQ (m := 1) (m' := 1) (by omega)
  obtain ⟨-, -, n3, n4⟩ := AsmPath.static_nodes hQ (m := 1) (m' := r + 1) (by omega)
  -- both fields are functions of the past at the late node
  have hX : Measurable[gridPast (Q.nd (r + 1))] (Q.std H) := by
    rw [AsmPath.static_std]
    exact (stdNative_law (l := l) Q.P Q.g hu0 hh n1 n2 h0).2.mono
      (gridPast_mono (m1 (by omega))) le_rfl
  have hY := (stdNative_law (l := l) Q.P Q.g hu0 hh n3 n4 h0).2
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 1))
  have he : Q.lateTests cc H r = ⋂ c : Site l,
      ({ω | Q.std H ω ∘ sqPt c (Q.lateCell cc H r).side ∈ (Q.lateCell cc H r).Ret}ᶜ ∪
        {ω | stdNative Q.g H.u H.h Q.n₀ (Q.nd (r + 1)) ω ∘ sqPt c (Q.lateCell cc H r).side ∈
          goodOut (√(1 - Q.amp r ^ 2)) (Q.amp r) (flowTime H.u) (curveBd H.u)
            (Q.lateCell cc H r).Dom (Q.lateCell cc H r).b (Q.lateCell cc H r).Φ
              (Q.std H ω ∘ sqPt c (Q.lateCell cc H r).side)}) := by
    ext ω
    rw [AsmPath.static_mem]
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
  rw [he]
  refine MeasurableSet.iInter fun c => ?_
  have p1 : ∀ m, Measurable fun y : Site l → ℝ => y ∘ sqPt c m := fun m =>
    Measurable.of_eval fun v => measurable_pi_apply (sqPt c m v)
  have q1 : Measurable fun ω => Q.std H ω ∘ sqPt c (Q.lateCell cc H r).side := (p1 _).comp hX
  have q2 : Measurable fun ω => stdNative Q.g H.u H.h Q.n₀ (Q.nd (r + 1)) ω ∘
    sqPt c (Q.lateCell cc H r).side := (p1 _).comp hY
  exact (q1 hc.meas_ret).compl.union ((q1.prodMk q2) (goodOut_meas hc.flow _ _ _))

/-- **The static event of §39.1 [inw:33.1]**: off an event of probability at most `e^{−AT}`, for
every `A`, the tests hold at all sites and all late levels, under the unrestricted law. -/
theorem lateTests_fail (cc : ChartConst) (hcc : cc.Ok) (A : ℝ) {κ J cs : ℝ} (hJ : 1 ≤ J)
    (hcs : 0 < cs) (hJcs : (11 + 2 * J) * cs ≤ 1 / 2) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ (K : StageConst)
    (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (𝒞 : SiteFam) (A₀ a ε N0 AF D : ℝ),
    u₀ ≤ H.u → HostParams cs J (1 / 2) H.u H.T H.M H.d l → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D →
    gridMeasure Q.P {ω | ∀ r, numOrd < r → r ≤ lastLevel → ω ∈ Q.lateTests cc H r}ᶜ ≤
      ENNReal.ofReal (Real.exp (-(A * H.T))) := by
  classical
  obtain ⟨u₁, h₁, H₁⟩ := cell_exit cc hcc
  obtain ⟨u₂, h₂, H₂⟩ := cell_side_le cc hcc
  obtain ⟨u₃, h₃, H₃⟩ := late_after
  obtain ⟨u₄, h₄, H₄⟩ := static_row A (accA cc.a₀) cc.Cp hJ hcs hJcs (by
    unfold accA
    linarith [hcc.1])
  refine ⟨max (max u₁ u₂) (max u₃ u₄),
    h₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro K H l kt n _ _ Ωs _ Q 𝒞 A₀ a ε N0 AF D hu hH hQ
  simp only [max_le_iff] at hu
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := hu
  have hu0 : 0 < H.u := by linarith
  obtain ⟨m1, m2, m3, hhl⟩ := AsmPath.mesh_of_ok hQ
  obtain ⟨h0, htime⟩ := AsmPath.static_clock hQ
  -- one site and one level
  obtain ⟨B, hB⟩ : ∃ B, B = Real.exp (-(3 * precU H.u ^ 2)) +
    3 * (|cc.Cp| * Real.exp (-(accA cc.a₀ * precU H.u))) + Real.exp (-(momOrd H.u : ℝ)) +
      2 * Real.exp (-(2 * H.u ^ 4)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Site l → Set (GridSpace (Site l) n Ωs), F = fun r c => {ω |
      Q.std H ω ∘ sqPt c (Q.lateCell cc H r).side ∈ (Q.lateCell cc H r).Ret ∧
      stdNative Q.g H.u H.h Q.n₀ (Q.nd (r + 1)) ω ∘ sqPt c (Q.lateCell cc H r).side ∉
        goodOut (√(1 - Q.amp r ^ 2)) (Q.amp r) (flowTime H.u) (curveBd H.u) (Q.lateCell cc H r).Dom
          (Q.lateCell cc H r).b (Q.lateCell cc H r).Φ
            (Q.std H ω ∘ sqPt c (Q.lateCell cc H r).side)} := ⟨_, rfl⟩
  have hone : ∀ r, numOrd < r → r ≤ lastLevel → ∀ c : Site l,
      gridMeasure Q.P (F r c) ≤ ENNReal.ofReal B := by
    intro r hr hr' c
    have hτ := H₃ _ u3 _ hQ.times.2.2.1 r hr
    have hi : 0 ≤ insertTime H.u := Real.rpow_nonneg hu0.le _
    obtain ⟨-, -, n1, -⟩ := AsmPath.static_nodes hQ (m := 1) (m' := 1) (by omega)
    obtain ⟨-, n2, -, n3⟩ := AsmPath.static_nodes hQ (m := 1) (m' := r + 1) (by omega)
    have h5 := H₁ H.u H.h H.d (Q.t H 1) (Q.τ r) u1 m1 m2 m3 hQ.times.2.1.1 hQ.times.2.1.2
      (by linarith [hQ.times.2.1.2])
    have hside : (Q.lateCell cc H r).side ≤ l :=
      H₂ H.u H.h H.d (Q.τ r) l u2 m1 hhl (by linarith)
    have hlaw := pair_law Q.P Q.g hu0 m1 n1 (n2 (by omega)) n3 h0 (sqPt_inj hside c).1
    dsimp only at h5
    rw [← AsmPath.static_level hQ (by omega) hr', ← hB] at h5
    refine le_trans ?_ ((Measure.le_map_apply hlaw.measurable.aemeasurable _).trans
      ((le_of_eq (congrArg (fun μ : Measure _ => μ _) hlaw.map_eq)).trans h5))
    refine measure_mono fun ω hω => ?_
    have h7 := stdNative_end Q.g hu0 m1 n1 (n2 (by omega)) n3 h0 ω
    dsimp only at h7
    rw [htime, htime, hQ.times.2.2.2 r (by omega) hr', ← AsmPath.static_level hQ (by omega) hr']
      at h7
    rw [hF] at hω
    simp only [Set.mem_ofPred_eq, h7, AsmPath.static_std] at hω
    exact hω
  -- the union
  have hsub : {ω | ∀ r, numOrd < r → r ≤ lastLevel → ω ∈ Q.lateTests cc H r}ᶜ ⊆
      ⋃ r ∈ Finset.Ioc numOrd lastLevel, ⋃ c : Site l, F r c := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨r, hr, hr', hω⟩ := hω
    rw [AsmPath.static_mem] at hω
    simp only [not_forall] at hω
    obtain ⟨c, h1, h2⟩ := hω
    simp only [Set.mem_iUnion, hF]
    exact ⟨r, Finset.mem_Ioc.2 ⟨hr, hr'⟩, c, h1, h2⟩
  have hcard : Fintype.card (Site l) = l * l := by
    have h1 := Fintype.card_prod (ZMod l) (ZMod l)
    rw [ZMod.card] at h1
    exact h1
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc _ ≤ ∑ r ∈ Finset.Ioc numOrd lastLevel, ∑ _c : Site l, ENNReal.ofReal B := by
        refine Finset.sum_le_sum fun r hr => (measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun c _ => ?_)
        exact hone r (Finset.mem_Ioc.1 hr).1 (Finset.mem_Ioc.1 hr).2 c
    _ = ENNReal.ofReal (numLate * (l : ℝ) ^ 2 * B) := by
        rw [Finset.sum_const, Finset.sum_const, Nat.card_Ioc, Finset.card_univ, hcard,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ← Nat.cast_pow, ENNReal.ofReal_natCast,
          show lastLevel - numOrd = numLate by unfold lastLevel; omega, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := by
        rw [hB]
        exact ENNReal.ofReal_le_ofReal (H₄ _ _ _ _ _ u4 hH)

end AndersonEdge
