module

public import AndersonEdge.Sets.DriftNode

/-!
# The tests of the restricted squares on one stage (§18.4 [sec:compressions])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-! ### The tests of one width (§18.4 [sec:compressions]) -/

/-- The set kernel of §18.4 [sec:compressions] at the extra width `v` is Borel in the state. -/
private theorem driftTest_obs_borel (v : ℝ) :
    stepTestProb_ObsBorel (l := l) fun _ d => trDriftProb_obs v d := by
  refine stepTestProb_obsBorel_local (X := trDriftProb_obs v) fun mm β => ?_
  let d : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) → RespData l := fun q => ⟨mm, β, q.1, q.2⟩
  have hd : TsEvent_DatOK d mm β := ⟨fun _ => rfl, fun _ => rfl, measurable_fst, measurable_snd⟩
  have hC : Measurable fun q => (d q).C := measurable_pi_iff.mpr fun a =>
    measurable_pi_iff.mpr fun b => tsEvent_C hd a b
  have hW := tsEvent_passiveC_meas hC (passiveWidth β v)
  refine stp_meas_matrix.2 fun a b => ?_
  have h1 := stp_meas_matrix.1 hW a b
  have h2 := tsEvent_mass hd a
  have h3 := tsEvent_mass hd b
  have e : (fun q => trDriftProb_obs v (d q) a b) = fun q =>
      ((‖passiveC (d q).C (passiveWidth β v) a b‖ ^ 2 /
        (mm * Real.sqrt ((d q).mass a * (d q).mass b)) : ℝ) : ℂ) := by
    funext q
    simp only [trDriftProb_obs, gammaC, of_apply, d]
  rw [e]
  exact Complex.measurable_ofReal.comp ((h1.norm.pow_const 2).div
    (((h2.mul h3).sqrt).const_mul mm))

/-- The tests of one extra width on one stage (§18.4 [sec:compressions]): one matrix primitive at
the tolerance `u^{−.01}` and the second-order sums at `V^{−4}`, `V = l²`, up to the stop. They are
measurable for the past at the end of the stage; the conditional failure is at most the sum of the
rates of the draws, of the primitive with the bracket `u^{−.067}`, and of the second-order sums. -/
theorem driftTest_width (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {E u γ 𝔟 V ρ r K CE CP CI Cb ϑ v L₀ : ℝ} {m : ℂ} (g : GridNodes n) (k : ℕ → ℕ)
    (hk : StrictMono k) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (hℰ : CorrAdapted k ℰ) (h1 : 𝔟 ^ (-ϑ) < 1) (hu : 1 ≤ u) (hγ : 0 < γ) (hγu : γ * u ≤ 1)
    (hY : m.im ≠ 0) (hV : 0 < V) (hL₀ : 0 < L₀) (j : ℕ)
    (hlen : gridTime g (k (j + 1)) - gridTime g (k j) ≤ 2 * L₀)
    (hnode : ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i → i < k (j + 1) →
      driftNode_stop E u γ 𝔟 ρ CP CI Cb ϑ m g ℰ k v ω i → ∃ ν₀ : Site l → ℂ,
      stageRootE E u γ 𝔟 ρ m g ℰ k ω i = some ν₀ ∧
      TrDriftProb_Node (stageBaseE m.im ℰ ω (j + 1)) E u m.im ρ V r K CE v
        (gridX g γ i ω, gridTime g i + Real.log (1 / (u * γ))) ν₀
        (stageDataE E u γ 𝔟 ρ m g ℰ k ω i)) :
    MeasurableSet[gridPast (k (j + 1))] {ω | StageTestOKE E u γ 𝔟 ρ m g ℰ k
        (driftNode_stop E u γ 𝔟 ρ CP CI Cb ϑ m g ℰ k v) [fun _ d => trDriftProb_obs v d]
        [fun _ d => trDriftProb_obs v d] (u ^ (-(0.01 : ℝ))) (V ^ (-(4 : ℝ))) ω j} ∧
      Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k j))
        {ω | StageTestOKE E u γ 𝔟 ρ m g ℰ k
          (driftNode_stop E u γ 𝔟 ρ CP CI Cb ϑ m g ℰ k v) [fun _ d => trDriftProb_obs v d]
          [fun _ d => trDriftProb_obs v d] (u ^ (-(0.01 : ℝ))) (V ^ (-(4 : ℝ))) ω j}ᶜ
        ((2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico (k j) (min (k (j + 1)) n),
            Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2)) +
          2 * Fintype.card (Site l) * Real.exp (-(u ^ (-(0.01 : ℝ))) ^ 2 /
            (8 * (u ^ (-(0.067 : ℝ)) * (2 * L₀)))) +
          Fintype.card (Site l) ^ 2 * (8 * (1 / u * g.mesh * (1 / u) *
            Fintype.card (Site l) ^ 2 * K ^ 2) / (V ^ (-(4 : ℝ))) ^ 2)) := by
  have hu0 : 0 < u := by linarith
  have hγu' : γ ≤ 1 / u := (le_div_iff₀ hu0).2 hγu
  have hmesh0 : 0 ≤ g.mesh :=
    (passDiagPath_time_step g 0).1.trans (passDiagPath_time_step g 0).2
  have hs := hℰ.1
  have hme := hℰ.2
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hΦ : ∀ (j : ℕ) (a : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω a := fun j _ => hme j
  have hV' : ∀ (j : ℕ) (a : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω a := fun j _ => measurable_const
  set OK := driftNode_stop E u γ 𝔟 ρ CP CI Cb ϑ m g ℰ k v with hOKdef
  have hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i} := fun i =>
    (driftNode_measurable E u γ 𝔟 ρ CP CI Cb ϑ m g k hk h1 v).1 ℰ hℰ i
  set obs : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :=
    [fun _ d => trDriftProb_obs v d] with hobsdef
  have hmem : ∀ X ∈ obs, X = fun _ d => trDriftProb_obs v d := fun X hX => List.mem_singleton.1 hX
  have hobs : ∀ X ∈ obs, stepTestProb_ObsBorel X := fun X hX => by
    rw [hmem X hX]
    exact driftTest_obs_borel v
  have hset : {ω | StageTestOKE E u γ 𝔟 ρ m g ℰ k OK obs obs (u ^ (-(0.01 : ℝ)))
        (V ^ (-(4 : ℝ))) ω j} =
      {ω | StageTestOK E u γ 𝔟 ρ m g (oneCell ℰ) k OK obs obs (u ^ (-(0.01 : ℝ)))
        (V ^ (-(4 : ℝ))) ω j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, StageTestOK, StageTestOKE, stageObsFn_eq_E, hcorr]
  -- the observable at a node under the stop
  have hF : ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ) (ν₀ : Site l → ℂ),
      stageRootE E u γ 𝔟 ρ m g ℰ k ω i = some ν₀ → ∀ Z,
      stageObsFn E u γ 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ d => trDriftProb_obs v d) i Z =
        baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E (1 / u) m.im ρ (trDriftProb_obs v) ν₀
          (Z, gridTime g i + Real.log (1 / (u * γ))) := by
    intro ω i ν₀ hν Z
    rw [stageObsFn_eq_E, hcorr]
    unfold stageObsFnE stageLocalE
    rw [hν, Option.getD_some]
    exact (baseStep_shift hu0 hγ (stageBaseE m.im ℰ ω (j + 1)) E m.im ρ (trDriftProb_obs v) ν₀
      Z (gridTime g i)).2
  have hpt : ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i → i < k j + stageStop (OK ω) k j →
      ∃ ν₀ : Site l → ℂ, stageRootE E u γ 𝔟 ρ m g ℰ k ω i = some ν₀ ∧
      TrDriftProb_Node (stageBaseE m.im ℰ ω (j + 1)) E u m.im ρ V r K CE v
        (gridX g γ i ω, gridTime g i + Real.log (1 / (u * γ))) ν₀
        (stageDataE E u γ 𝔟 ρ m g ℰ k ω i) := by
    intro ω i hji hib
    have hkj : k j < k (j + 1) := hk (Nat.lt_add_one j)
    have hτ := stepTestProb_stop_le (OK ω) k j
    refine hnode ω i hji (by omega) ?_
    have h := stepTestProb_stop_ok (OK ω) k j (r := i - k j) (by omega)
    rwa [show k j + (i - k j) = i by omega] at h
  -- smoothness of the observable at a node before the stop
  have hsm : ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E u γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g γ i ω) ∧
      ∀ y y' : Site l,
        ‖iteratedFDeriv ℝ 2 (fun Z => stageObsFn E u γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
          (gridX g γ i ω) ![Pi.single y 1, Pi.single y' 1]‖ ≤ K := by
    intro X hX ω i hji hib a b
    rw [hmem X hX]
    obtain ⟨ν₀, hν, hP⟩ := hpt ω i hji hib
    set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + Real.log (1 / (u * γ))) with hp
    have hcap := hP.cap a b
    obtain ⟨hUo, -, -⟩ := be_W p (r * V ^ (-18 : ℝ) * ρ)
    have hpU : p ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| <
        r * V ^ (-18 : ℝ) * ρ} := by
      rw [Set.mem_ofPred_eq, sub_self, sub_self, norm_zero, abs_zero, add_zero]
      exact hP.rad
    set G : (Site l → ℝ) × ℝ → ℂ := fun q => baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E (1 / u)
      m.im ρ (trDriftProb_obs v) ν₀ q a b with hG
    have hfun : (fun Z => stageObsFn E u γ 𝔟 ρ m g (oneCell ℰ) k ω j
        (fun _ d => trDriftProb_obs v d) i Z a b) = fun Z => G (Z, p.2) := by
      funext Z
      rw [hF ω i ν₀ hν Z]
    have hGp : ContDiffAt ℝ 3 G p := hcap.2.1.contDiffAt (hUo.mem_nhds hpU)
    refine ⟨?_, fun y y' => ?_⟩
    · rw [hfun]
      exact (hGp.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).comp p.1
        (contDiffAt_id.prodMk contDiffAt_const)
    · rw [hfun]
      exact (stb_quad_le hUo hcap.2.1 hpU y y').trans (hcap.2.2 p hpU 2 (by norm_num))
  have hd2 : ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E u γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g γ i ω) := fun X hX ω i hji hib a b => (hsm X hX ω i hji hib a b).1
  have hd : ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E u γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g γ i ω) := fun X hX ω i hji hib a b =>
    (hd2 X hX ω i hji hib a b).differentiableAt (by norm_num)
  have hθ0 : 0 < u ^ (-(0.067 : ℝ)) := Real.rpow_pos_of_pos hu0 _
  have hbr : ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ w : Site l → ℂ,
      g.stepVarN γ i *
          ∑ y, ∑ p, ‖(stepTestBound_D E u γ 𝔟 ρ m g (oneCell ℰ) k ω j X i y *ᵥ w) p‖ ^ 2 ≤
        u ^ (-(0.067 : ℝ)) * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN γ i *
          ∑ y, ∑ p, ‖((stepTestBound_D E u γ 𝔟 ρ m g (oneCell ℰ) k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
        u ^ (-(0.067 : ℝ)) * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 := by
    intro X hX ω i hji hib w
    rw [hmem X hX]
    obtain ⟨ν₀, hν, hP⟩ := hpt ω i hji hib
    set D := fun y => stepTestBound_D E u γ 𝔟 ρ m g (oneCell ℰ) k ω j
      (fun _ d => trDriftProb_obs v d) i y with hD
    have hrv : remVar (1 / u) (gridTime g i + Real.log (1 / (u * γ))) =
        remVar γ (gridTime g i) := (remVar_shift hu0 hγ hγu (gridTime g i)).2.symm
    have hDn : ∀ y, noiseM (1 / u) (baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E (1 / u) m.im ρ
        (trDriftProb_obs v) ν₀) (gridX g γ i ω, gridTime g i + Real.log (1 / (u * γ))) y =
        ((Real.sqrt (remVar γ (gridTime g i)) : ℝ) : ℂ) • D y := by
      intro y
      ext a b
      have hfun : (fun Z => stageObsFn E u γ 𝔟 ρ m g (oneCell ℰ) k ω j
          (fun _ d => trDriftProb_obs v d) i Z a b) = fun Z =>
          baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E (1 / u) m.im ρ (trDriftProb_obs v) ν₀
            (Z, gridTime g i + Real.log (1 / (u * γ))) a b := by
        funext Z
        rw [hF ω i ν₀ hν Z]
      simp only [Matrix.smul_apply, smul_eq_mul, hD, stepTestBound_D, noiseM, noiseCoef, of_apply,
        hrv]
      rw [hfun]
    have hb := hP.br
    have hb' := hP.br'
    simp only [hDn] at hb hb'
    obtain ⟨hv0, hvle⟩ := stb_stepVar g hγ.le i
    have hβ : 0 < remVar γ (gridTime g i) := mul_pos hγ (Real.exp_pos _)
    have hΔ : 0 ≤ gridTime g (i + 1) - gridTime g i :=
      sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
    exact ⟨stb_br D hβ hvle hΔ hθ0.le hb w, stb_br' D hβ hvle hΔ hθ0.le hb' w⟩
  constructor
  · rw [hset]
    exact stepTestProb_stageTestOK_measurable E u γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY OK obs obs
      _ _ j (fun i hi => gridPast_mono (ι := Site l) (Ωs := Ωs) hi.le _ (hOK i)) hobs hobs hd hd2
  · rw [hset]
    have hfail := stb_stageFail P E u γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY hγ hu0 OK hOK obs obs
      hobs hobs (tol := u ^ (-(0.01 : ℝ))) (tolχ := V ^ (-(4 : ℝ))) (θ := u ^ (-(0.067 : ℝ)))
      (T := 2 * L₀) (K := K) (M := 1 / u * g.mesh) j (Real.rpow_pos_of_pos hu0 _)
      (Real.rpow_pos_of_pos hV _) hθ0 (by positivity) hlen
      (fun i => (stb_stepVar_mesh g hγ.le i).trans (mul_le_mul_of_nonneg_right hγu' hmesh0))
      hd hd2 hbr (fun X hX ω i hji hib a a' y y' => (hsm X hX ω i hji hib a a').2 y y')
    refine stb_jfb_le ?_ hfail
    simp only [hobsdef, List.length_singleton, Nat.cast_one, one_mul]
    have h0 : 0 ≤ 1 / u * g.mesh := mul_nonneg (by positivity) hmesh0
    have h2 : 1 / u * g.mesh * γ * (Fintype.card (Site l) : ℝ) ^ 2 * K ^ 2 ≤
        1 / u * g.mesh * (1 / u) * (Fintype.card (Site l) : ℝ) ^ 2 * K ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hγu' h0) (sq_nonneg _)) (sq_nonneg _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (by norm_num)) (sq_nonneg _)) (sq_nonneg _))

/-! ### Norms and the damped recursion -/

section Norms

/-- `opNorm` is nonnegative. -/
private theorem driftTest_op_nonneg (M : Matrix (Site l) (Site l) ℂ) : 0 ≤ opNorm M :=
  Real.sInf_nonneg fun _ h => h.1

open scoped Matrix.Norms.L2Operator in
/-- The triangle inequality for `opNorm`. -/
private theorem driftTest_op_add (A B : Matrix (Site l) (Site l) ℂ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  simp only [lateSmoothSteps_opNorm_eq]
  exact norm_add_le _ _

open scoped Matrix.Norms.L2Operator in
/-- `opNorm` of a finite sum. -/
private theorem driftTest_op_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Site l) (Site l) ℂ) : opNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, opNorm (f i) := by
  simp only [lateSmoothSteps_opNorm_eq]
  exact norm_sum_le _ _

open scoped Matrix.Norms.L2Operator in
/-- `opNorm` of a real multiple. -/
private theorem driftTest_op_smul (c : ℝ) (M : Matrix (Site l) (Site l) ℂ) :
    opNorm ((c : ℂ) • M) = |c| * opNorm M := by
  simp only [lateSmoothSteps_opNorm_eq]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

open scoped Matrix.Norms.L2Operator in
/-- Restriction to sets of rows and columns does not increase the norm. -/
private theorem driftTest_op_restr (F S : Finset (Site l)) (M : Matrix (Site l) (Site l) ℂ) :
    opNorm (restr F * M * restr S) ≤ opNorm M := by
  have h1 : ∀ S : Finset (Site l), ‖restr S‖ ≤ 1 := fun S => by
    refine (lateSmoothSteps_opNormLe_iff zero_le_one).1 fun x => ?_
    rw [one_pow, one_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [restr, mulVec_diagonal]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul, norm_zero, zero_pow two_ne_zero]
      positivity
  simp only [lateSmoothSteps_opNorm_eq]
  calc ‖restr F * M * restr S‖ ≤ ‖restr F‖ * ‖M‖ * ‖restr S‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖M‖ * 1 := by
        gcongr
        · exact h1 F
        · exact h1 S
    _ = ‖M‖ := by ring

/-- The norm from a bound of the entries. -/
private theorem driftTest_op_entry {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a b, ‖M a b‖ ≤ t) : opNorm M ≤ Fintype.card (Site l) * t := by
  have h0 : 0 ≤ (Fintype.card (Site l) : ℝ) * t := by positivity
  rw [lateSmoothSteps_opNorm_eq]
  refine (lateSmoothSteps_opNormLe_iff h0).1 fun x => ?_
  have hrow : ∀ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * (Fintype.card (Site l) * ∑ b, ‖x b‖ ^ 2) := by
    intro a
    have h1 : ‖(M *ᵥ x) a‖ ≤ t * ∑ b, ‖x b‖ := by
      rw [mulVec, dotProduct, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h a b) (norm_nonneg _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg t))
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Site l))) (f := fun b => ‖x b‖)
    rwa [Finset.card_univ] at this
  refine (Finset.sum_le_sum fun a _ => hrow a).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Restriction to all sites is the identity. -/
private theorem driftTest_restr_univ :
    (restr Finset.univ : Matrix (Site l) (Site l) ℂ) = 1 := by
  simp [restr]

/-- `opNorm` is at most every bound `OpNormLe`. -/
private theorem driftTest_op_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) : opNorm M ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, h⟩

end Norms

/-- Summation by parts: with nonnegative increasing weights at most one, the weighted sum is at
most the largest tail sum. -/
private theorem driftTest_parts {E' : Type*} [SeminormedAddCommGroup E'] [NormedSpace ℂ E']
    (w : ℕ → ℝ) (N : ℕ → E') {a i : ℕ} {τ : ℝ} (hai : a ≤ i) (hw : ∀ r, w r ≤ w (r + 1))
    (h0 : ∀ r, 0 ≤ w r) (h1 : w i ≤ 1)
    (hN : ∀ k, a ≤ k → k ≤ i → ‖∑ r ∈ Finset.Ico k i, N r‖ ≤ τ) :
    ‖∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • N r‖ ≤ τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans (hN a le_rfl hai)
  have key : ∀ m k, a ≤ k → k + m = i →
      ‖(∑ r ∈ Finset.Ico k i, ((w r : ℝ) : ℂ) • N r) -
        ((w k : ℝ) : ℂ) • ∑ r ∈ Finset.Ico k i, N r‖ ≤ (w i - w k) * τ := by
    intro m
    induction m with
    | zero =>
      intro k _ hk
      obtain rfl : k = i := by omega
      simp
    | succ m ih =>
      intro k hak hk
      have hki : k < i := by omega
      have h2 := ih (k + 1) (by omega) (by omega)
      have h3 := hN (k + 1) (by omega) (by omega)
      rw [Finset.sum_eq_sum_Ico_succ_bot hki, Finset.sum_eq_sum_Ico_succ_bot hki N]
      set S := ∑ r ∈ Finset.Ico (k + 1) i, ((w r : ℝ) : ℂ) • N r
      set P := ∑ r ∈ Finset.Ico (k + 1) i, N r
      have e : ((w k : ℝ) : ℂ) • N k + S - ((w k : ℝ) : ℂ) • (N k + P) =
          (S - ((w (k + 1) : ℝ) : ℂ) • P) + ((w (k + 1) - w k : ℝ) : ℂ) • P := by
        push_cast
        module
      rw [e]
      have h4 : ‖((w (k + 1) - w k : ℝ) : ℂ) • P‖ ≤ (w (k + 1) - w k) * τ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (hw k))]
        exact mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 (hw k))
      calc _ ≤ (w i - w (k + 1)) * τ + (w (k + 1) - w k) * τ :=
            (norm_add_le _ _).trans (add_le_add h2 h4)
        _ = (w i - w k) * τ := by ring
  have h2 := key (i - a) a le_rfl (by omega)
  have h3 : ‖((w a : ℝ) : ℂ) • ∑ r ∈ Finset.Ico a i, N r‖ ≤ w a * τ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (h0 a)]
    exact mul_le_mul_of_nonneg_left (hN a le_rfl hai) (h0 a)
  have h4 := norm_add_le ((∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • N r) -
    ((w a : ℝ) : ℂ) • ∑ r ∈ Finset.Ico a i, N r) (((w a : ℝ) : ℂ) • ∑ r ∈ Finset.Ico a i, N r)
  rw [sub_add_cancel] at h4
  calc _ ≤ (w i - w a) * τ + w a * τ := h4.trans (add_le_add h2 h3)
    _ = w i * τ := by ring
    _ ≤ τ := mul_le_of_le_one_left hτ h1

/-- The damped weights are increasing, nonnegative and at most one. -/
private theorem driftTest_weight {t : ℕ → ℝ} (ht : ∀ r, t r ≤ t (r + 1)) (i : ℕ) :
    (∀ r, Real.exp (-(t i - t (min (r + 1) i))) ≤ Real.exp (-(t i - t (min (r + 1 + 1) i)))) ∧
      Real.exp (-(t i - t (min (i + 1) i))) ≤ 1 := by
  have hm : Monotone t := monotone_nat_of_le_succ ht
  refine ⟨fun r => Real.exp_le_exp.2 ?_, ?_⟩
  · have : t (min (r + 1) i) ≤ t (min (r + 1 + 1) i) := hm (by omega)
    linarith
  · rw [show min (i + 1) i = i by omega, sub_self, neg_zero, Real.exp_zero]

/-- The damped solution of a one-step recursion `X_{r+1} = X_r + Δ_r(−X_r + S_r) + W_r`. -/
private theorem driftTest_damped {E' : Type*} [AddCommGroup E'] [Module ℂ E'] (t : ℕ → ℝ)
    (X S W : ℕ → E') {a i : ℕ} (hai : a ≤ i)
    (hstep : ∀ r, a ≤ r → r < i →
      X (r + 1) = X r + ((t (r + 1) - t r : ℝ) : ℂ) • (-X r + S r) + W r) :
    X i = ((Real.exp (-(t i - t a)) : ℝ) : ℂ) • X a +
      ∑ r ∈ Finset.Ico a i, ((Real.exp (-(t i - t (r + 1))) : ℝ) : ℂ) •
        (((t (r + 1) - t r : ℝ) : ℂ) • S r + W r +
          ((1 - (t (r + 1) - t r) - Real.exp (-(t (r + 1) - t r)) : ℝ) : ℂ) • X r) := by
  induction i, hai using Nat.le_induction with
  | base => simp
  | succ i hai ih =>
    have h1 := ih fun r h2 h3 => hstep r h2 (by omega)
    rw [Finset.sum_Ico_succ_top hai, hstep i hai (Nat.lt_succ_self i), sub_self, neg_zero,
      Real.exp_zero, Complex.ofReal_one, one_smul]
    have e1 : ∀ r, ((Real.exp (-(t (i + 1) - t (r + 1))) : ℝ) : ℂ) =
        ((Real.exp (-(t (i + 1) - t i)) : ℝ) : ℂ) * ((Real.exp (-(t i - t (r + 1))) : ℝ) : ℂ) := by
      intro r
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    have e2 : ((Real.exp (-(t (i + 1) - t a)) : ℝ) : ℂ) =
        ((Real.exp (-(t (i + 1) - t i)) : ℝ) : ℂ) * ((Real.exp (-(t i - t a)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    simp only [e1, mul_smul]
    rw [← Finset.smul_sum, e2, mul_smul, ← add_assoc, ← smul_add, ← h1]
    push_cast
    module

/-- `e^{−x} ≤ 1 − x + x²/2` for `x ≥ 0`. -/
private theorem driftTest_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-x)
  have h4 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, sq_nonneg (x ^ 2)]

/-- `|1 − x − e^{−x}| ≤ x²/2` for `x ≥ 0`. -/
private theorem driftTest_exp_second {x : ℝ} (hx : 0 ≤ x) :
    |1 - x - Real.exp (-x)| ≤ x ^ 2 / 2 := by
  have h1 := driftTest_exp_neg_le hx
  have h2 := Real.add_one_le_exp (-x)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x]

open scoped Matrix.Norms.L2Operator in
/-- The integrated drift from a one-step recursion of the kernel: primitives of size `τ`, small
second-order sums `τ'` entrywise and one-step errors `Δ_rη` entrywise. -/
private theorem driftTest_recursion (t : ℕ → ℝ) (ht : ∀ r, t r ≤ t (r + 1))
    (X S N Q R : ℕ → Matrix (Site l) (Site l) ℂ) {a i : ℕ} (hai : a ≤ i) {τ τ' η K : ℝ}
    (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hstep : ∀ r, a ≤ r → r < i →
      X (r + 1) = X r + ((t (r + 1) - t r : ℝ) : ℂ) • (-X r + S r) + (N r + Q r + R r))
    (hN : ∀ k, a ≤ k → k ≤ i → opNorm (∑ r ∈ Finset.Ico k i, N r) ≤ τ)
    (hQ : ∀ k, a ≤ k → k ≤ i → ∀ x z, ‖∑ r ∈ Finset.Ico k i, Q r x z‖ ≤ τ')
    (hR : ∀ r, a ≤ r → r < i → ∀ x z, ‖R r x z‖ ≤ (t (r + 1) - t r) * η)
    (hX : ∀ r, a ≤ r → r < i → ∀ x z, ‖X r x z‖ ≤ K)
    (hsm : ∀ r, a ≤ r → r < i → (t (r + 1) - t r) * K ≤ η) (F G : Finset (Site l)) :
    opNorm (restr F * X i * restr G) ≤
      Real.exp (-(t i - t a)) * opNorm (restr F * X a * restr G) +
        (∑ r ∈ Finset.Ico a i, Real.exp (-(t i - t (r + 1))) * (t (r + 1) - t r) *
          opNorm (restr F * S r * restr G)) +
        (τ + Fintype.card (Site l) * τ' + Fintype.card (Site l) * ((t i - t a) * (2 * η))) := by
  have hm : Monotone t := monotone_nat_of_le_succ ht
  have hΔ : ∀ r, 0 ≤ t (r + 1) - t r := fun r => sub_nonneg.2 (ht r)
  set w : ℕ → ℝ := fun r => Real.exp (-(t i - t (min (r + 1) i))) with hw
  have hwe : ∀ r, r < i → Real.exp (-(t i - t (r + 1))) = w r := fun r hr => by
    rw [hw]
    simp only
    rw [show min (r + 1) i = r + 1 by omega]
  obtain ⟨hw1, hw2⟩ := driftTest_weight ht i
  have hw0 : ∀ r, 0 ≤ w r := fun r => (Real.exp_pos _).le
  have hwle : ∀ r, w r ≤ 1 := fun r => by
    rw [hw]
    simp only
    rw [Real.exp_le_one_iff]
    have : t (min (r + 1) i) ≤ t i := hm (by omega)
    linarith
  set δ : ℕ → ℝ := fun r => 1 - (t (r + 1) - t r) - Real.exp (-(t (r + 1) - t r)) with hδ
  have hsol := driftTest_damped t X S (fun r => N r + Q r + R r) hai hstep
  -- the four parts of the sum
  have e : X i = ((Real.exp (-(t i - t a)) : ℝ) : ℂ) • X a +
      (∑ r ∈ Finset.Ico a i, ((w r * (t (r + 1) - t r) : ℝ) : ℂ) • S r) +
      ((∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • N r) +
        (∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • Q r) +
        ∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • (R r + ((δ r : ℝ) : ℂ) • X r)) := by
    rw [hsol, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hwe r (Finset.mem_Ico.1 hr).2]
    simp only [hδ]
    push_cast
    module
  have hN' : opNorm (∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • N r) ≤ τ := by
    rw [lateSmoothSteps_opNorm_eq]
    refine driftTest_parts w N hai hw1 hw0 hw2 fun k h1 h2 => ?_
    rw [← lateSmoothSteps_opNorm_eq]
    exact hN k h1 h2
  have hQ' : opNorm (∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • Q r) ≤
      Fintype.card (Site l) * τ' := by
    refine driftTest_op_entry ((norm_nonneg _).trans (hQ a le_rfl hai 0 0)) fun x z => ?_
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply]
    exact driftTest_parts w (fun r => Q r x z) hai hw1 hw0 hw2 fun k h1 h2 => hQ k h1 h2 x z
  have hR' : opNorm (∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • (R r + ((δ r : ℝ) : ℂ) • X r)) ≤
      Fintype.card (Site l) * ((t i - t a) * (2 * η)) := by
    have hta : 0 ≤ t i - t a := sub_nonneg.2 (hm hai)
    refine driftTest_op_entry (by positivity) fun x z => ?_
    rw [Matrix.sum_apply]
    have h1 : ∀ r ∈ Finset.Ico a i, ‖(((w r : ℝ) : ℂ) • (R r + ((δ r : ℝ) : ℂ) • X r)) x z‖ ≤
        (t (r + 1) - t r) * (2 * η) := by
      intro r hr
      obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hr
      rw [Matrix.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw0 r),
        Matrix.add_apply, Matrix.smul_apply]
      have h4 : ‖((δ r : ℝ) : ℂ) • X r x z‖ ≤ (t (r + 1) - t r) * η := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have h5 : |δ r| ≤ (t (r + 1) - t r) ^ 2 / 2 := driftTest_exp_second (hΔ r)
        have h6 := mul_le_mul h5 (hX r h2 h3 x z) (norm_nonneg _) (by positivity)
        have h7 := mul_le_mul_of_nonneg_left (hsm r h2 h3) (hΔ r)
        have h8 : 0 ≤ (t (r + 1) - t r) ^ 2 * K := by positivity
        nlinarith
      have h5 : ‖R r x z + ((δ r : ℝ) : ℂ) • X r x z‖ ≤ (t (r + 1) - t r) * (2 * η) := by
        refine (norm_add_le _ _).trans ?_
        linarith [hR r h2 h3 x z]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hwle r)).trans h5
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h1).trans (le_of_eq ?_))
    rw [← Finset.sum_mul, stb_tele t hai]
  have h1 : restr F * X i * restr G = ((Real.exp (-(t i - t a)) : ℝ) : ℂ) •
      (restr F * X a * restr G) + (∑ r ∈ Finset.Ico a i,
        ((w r * (t (r + 1) - t r) : ℝ) : ℂ) • (restr F * S r * restr G)) +
      restr F * ((∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • N r) +
        (∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • Q r) +
        ∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • (R r + ((δ r : ℝ) : ℂ) • X r)) * restr G := by
    conv_lhs => rw [e]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    congr 2
    · rw [Matrix.mul_smul, Matrix.smul_mul]
    · rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [h1]
  refine (driftTest_op_add _ _).trans
    (add_le_add ((driftTest_op_add _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [driftTest_op_smul, abs_of_pos (Real.exp_pos _)]
  · refine (driftTest_op_sum _ _).trans (le_of_eq (Finset.sum_congr rfl fun r hr => ?_))
    rw [driftTest_op_smul, abs_of_nonneg (mul_nonneg (hw0 r) (hΔ r)),
      hwe r (Finset.mem_Ico.1 hr).2]
  · exact (driftTest_op_restr F G _).trans ((driftTest_op_add _ _).trans
      (add_le_add ((driftTest_op_add _ _).trans (add_le_add hN' hQ')) hR'))

/-! ### One step of the path (§18.4 [sec:compressions]) -/

/-- The noise of one step of the kernel. -/
private theorem driftTest_lin_eq {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {p p' : (Site l → ℝ) × ℝ} {vn : ℝ} {w : Site l → ℝ}
    (hdZ : p'.1 - p.1 = fun y => Real.sqrt vn * w y) (x z : Site l) :
    (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin F p y x z) =
      (((Real.sqrt vn : ℝ) : ℂ) • ∑ y, ((w y : ℝ) : ℂ) •
        of fun a b => fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (Pi.single y 1)) x z := by
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 := congrFun hdZ y
  rw [Pi.sub_apply] at h1
  rw [h1, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  rfl

/-- The second-order part of one step of the kernel. -/
private theorem driftTest_quad_eq {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {p p' : (Site l → ℝ) × ℝ} {vn γ : ℝ} (hvn : 0 ≤ vn) {w : Site l → ℝ}
    (hdZ : p'.1 - p.1 = fun y => Real.sqrt vn * w y)
    (hvar : remVar γ p.2 - remVar γ p'.2 = vn) (x z : Site l) :
    (1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p x z *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
        (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) *
          (comparisonStep_quad F p x z).trace =
      ((vn / 2 : ℝ) : ℂ) * ((fun y => ((w y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p x z *ᵥ fun y => ((w y : ℝ) : ℂ)) -
        (comparisonStep_quad F p x z).trace) := by
  have hdZc : (fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) =
      ((Real.sqrt vn : ℝ) : ℂ) • fun y => ((w y : ℝ) : ℂ) := by
    funext y
    have h1 := congrFun hdZ y
    rw [Pi.sub_apply] at h1
    rw [h1, Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul]
  rw [hvar, hdZc, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hsq : ((Real.sqrt vn : ℝ) : ℂ) * ((Real.sqrt vn : ℝ) : ℂ) = (vn : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hvn]
  rw [← mul_assoc ((Real.sqrt vn : ℝ) : ℂ), hsq]
  push_cast
  ring

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the kernel of §18.4 [sec:compressions] along the path at the variance `γ`: the root
continues over the step and the kernel moves by the generator of the variance `1/u` at the time
`s + log(1/(uγ))`, by the noise and second-order parts of the draw, and by an error at most
`Δs·2K mesh^{1/4}` in every entry. -/
private theorem driftTest_onestep {H0 : Matrix (Site l) (Site l) ℂ}
    {E u γ Y V aρ C₀ K CE v : ℝ} {ν₀ : Site l → ℂ} {d : RespData l} (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hin : i < n) (hu : 1 ≤ u) (hγ : 0 < γ)
    (hγu : γ * u ≤ 1) (hC₀ : 0 < C₀) (hV : 2 * (1000 * C₀) < V) (hV1 : 1 ≤ V) (haρ : 0 ≤ aρ)
    (hmeshV : g.mesh ≤ V ^ (-(4 * (18 + aρ + 2))))
    (h : TrDriftProb_Node H0 E u Y (V ^ (-aρ)) V (1 / (1000 * C₀)) K CE v
      (gridX g γ i ω, gridTime g i + Real.log (1 / (u * γ))) ν₀ d) (hK : 0 ≤ K)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) :
    ∃ ν' : Site l → ℂ,
      baseStep H0 E γ (V ^ (-aρ)) (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν₀ = some ν' ∧
      ∀ x z : Site l,
        ‖trDriftProb_obs v (baseData H0 E u γ Y
              (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν') x z - trDriftProb_obs v d x z -
            ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
              genM (1 / u) (baseObsFn H0 E (1 / u) Y (V ^ (-aρ)) (trDriftProb_obs v) ν₀)
                (gridX g γ i ω, gridTime g i + Real.log (1 / (u * γ))) x z -
            (((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) • ∑ y, ((drawAt ω i y : ℝ) : ℂ) •
              of fun a b => fderiv ℝ (fun Z => baseObsFn H0 E (1 / u) Y (V ^ (-aρ))
                (trDriftProb_obs v) ν₀ (Z, gridTime g i + Real.log (1 / (u * γ))) a b)
                (gridX g γ i ω) (Pi.single y 1)) x z -
            ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
              ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
                (stageHess (fun Z => baseObsFn H0 E (1 / u) Y (V ^ (-aρ)) (trDriftProb_obs v) ν₀
                  (Z, gridTime g i + Real.log (1 / (u * γ)))) (gridX g γ i ω) x z *ᵥ
                  fun y => ((drawAt ω i y : ℝ) : ℂ)) -
                (stageHess (fun Z => baseObsFn H0 E (1 / u) Y (V ^ (-aρ)) (trDriftProb_obs v) ν₀
                  (Z, gridTime g i + Real.log (1 / (u * γ)))) (gridX g γ i ω) x z).trace)‖ ≤
          (gridTime g (i + 1) - gridTime g i) * (2 * K * g.mesh ^ (1 / 4 : ℝ)) := by
  have hu0 : 0 < u := by linarith
  have hγ1 : γ ≤ 1 := le_trans (le_mul_of_one_le_right hγ.le hu) hγu
  have hV0 : 0 < V := by linarith
  set ρ := V ^ (-aρ) with hρdef
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hV0 _
  set σ := Real.log (1 / (u * γ)) with hσ
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + σ) with hp
  set p' : (Site l → ℝ) × ℝ := (gridX g γ (i + 1) ω, gridTime g (i + 1) + σ) with hp'
  set F := baseObsFn H0 E (1 / u) Y ρ (trDriftProb_obs v) ν₀ with hF
  set Δ : ℝ := gridTime g (i + 1) - gridTime g i with hΔdef
  set vn : ℝ := g.stepVarN γ i with hvn
  have hΔp : p'.2 - p.2 = Δ := by
    simp only [hp, hp', hΔdef]
    ring
  obtain ⟨hh0', hhmesh'⟩ := passDiagPath_time_step g i
  have hh0 : 0 ≤ Δ := hh0'
  have hhmesh : Δ ≤ g.mesh := hhmesh'
  have hmesh0 : 0 ≤ g.mesh := hh0.trans hhmesh
  have hvn0 : 0 ≤ vn := (stb_stepVar g hγ.le i).1
  have ht0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  have hvh : vn ≤ Δ := by
    refine (stb_stepVar g hγ.le i).2.trans (mul_le_of_le_one_left hh0 ?_)
    refine le_trans ?_ hγ1
    unfold remVar
    exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht0))
  have hmesh1 : g.mesh ≤ 1 :=
    hmeshV.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have hh1 : Δ ≤ 1 := hhmesh.trans hmesh1
  have hdZ : p'.1 - p.1 = fun y => Real.sqrt vn * drawAt ω i y :=
    gridX_succ_sub g γ i hin ω
  have hdZn : ‖p'.1 - p.1‖ ≤ vn ^ (5 / 12 : ℝ) := by
    rw [hdZ]
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hvn0 _)).2 fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases eq_or_lt_of_le hvn0 with h0 | h0
    · rw [← h0, Real.sqrt_zero, zero_mul]
      exact Real.rpow_nonneg le_rfl _
    · refine (mul_le_mul_of_nonneg_left (hdraw y) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h0]
      norm_num
  have hdZh : ‖p'.1 - p.1‖ ≤ Δ ^ (5 / 12 : ℝ) :=
    hdZn.trans (Real.rpow_le_rpow hvn0 hvh (by norm_num))
  have hh512 : Δ ≤ Δ ^ (5 / 12 : ℝ) := by
    rcases eq_or_lt_of_le hh0 with h0 | h0
    · rw [← h0]
      exact Real.rpow_nonneg le_rfl _
    · have := Real.rpow_le_rpow_of_exponent_ge h0 hh1 (show (5 / 12 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
  have hsmall : ‖p'.1 - p.1‖ + |p'.2 - p.2| < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := by
    have e : |p'.2 - p.2| = Δ := by
      rw [hΔp]
      exact abs_of_nonneg hh0
    rw [e]
    have h1 : Δ ^ (5 / 12 : ℝ) ≤ V ^ (-((18 : ℝ) + aρ + 2)) := by
      refine (Real.rpow_le_rpow hh0 (hhmesh.trans hmeshV) (by norm_num)).trans ?_
      rw [← Real.rpow_mul hV0.le]
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      nlinarith
    have h2 : V ^ (-((18 : ℝ) + aρ + 2)) = V ^ (-18 : ℝ) * ρ * (V ^ 2)⁻¹ := by
      rw [hρdef, show -((18 : ℝ) + aρ + 2) = -18 + -aρ + -((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add hV0, Real.rpow_add hV0, Real.rpow_neg hV0.le ((2 : ℕ) : ℝ),
        Real.rpow_natCast]
    have h3 : 2 * (V ^ 2)⁻¹ < 1 / (1000 * C₀) := by
      have h4 : 2 * (1000 * C₀) < V ^ 2 := hV.trans_le (le_self_pow₀ hV1 two_ne_zero)
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h6 : 0 < V ^ (-18 : ℝ) * ρ := mul_pos (Real.rpow_pos_of_pos hV0 _) hρ0
    calc ‖p'.1 - p.1‖ + Δ ≤ 2 * V ^ (-((18 : ℝ) + aρ + 2)) := by
          linarith [hdZh.trans h1, hh512.trans h1]
      _ = 2 * (V ^ 2)⁻¹ * (V ^ (-18 : ℝ) * ρ) := by
          rw [h2]
          ring
      _ < 1 / (1000 * C₀) * (V ^ (-18 : ℝ) * ρ) := mul_lt_mul_of_pos_right h3 h6
      _ = 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := by ring
  have hstep : baseStep H0 E γ ρ (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν₀ =
      some ((baseStep H0 E (1 / u) ρ p' ν₀).getD 0) := by
    rw [(baseStep_shift hu0 hγ H0 E Y ρ (trDriftProb_obs v) ν₀ (gridX g γ (i + 1) ω)
      (gridTime g (i + 1))).1]
    exact h.step p' hsmall
  refine ⟨_, hstep, fun x z => ?_⟩
  have hE := h.expand p' hsmall (show p.2 ≤ p'.2 by linarith) x z
  have hvar : remVar (1 / u) p.2 - remVar (1 / u) p'.2 = vn := by
    have h1 := (remVar_shift hu0 hγ hγu (gridTime g i)).2
    have h2 := (remVar_shift hu0 hγ hγu (gridTime g (i + 1))).2
    simp only [hp, hp', hσ, hvn]
    rw [← h1, ← h2, stb_stepVar_eq]
  rw [driftTest_lin_eq hdZ x z, driftTest_quad_eq hvn0 hdZ hvar x z] at hE
  have hFp : F p x z = trDriftProb_obs v d x z := by
    have h3 : F p = trDriftProb_obs v d := by
      rw [h.data, hF]
      simp only [baseObsFn]
      rw [h.self]
    rw [h3]
  have hFp' : F p' x z = trDriftProb_obs v (baseData H0 E u γ Y
      (gridX g γ (i + 1) ω, gridTime g (i + 1)) ((baseStep H0 E (1 / u) ρ p' ν₀).getD 0)) x z := by
    have h3 : F p' = trDriftProb_obs v (baseData H0 E u γ Y
        (gridX g γ (i + 1) ω, gridTime g (i + 1)) ((baseStep H0 E (1 / u) ρ p' ν₀).getD 0)) := by
      rw [baseData_shift hu0 hγ, hF]
      simp only [baseObsFn, hp', hσ]
    rw [h3]
  have hrem : K * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) ≤
      Δ * (2 * K * g.mesh ^ (1 / 4 : ℝ)) := by
    rw [hΔp]
    have hpow : ∀ e : ℝ, 5 / 4 ≤ e → Δ ^ e ≤ Δ * g.mesh ^ (1 / 4 : ℝ) := by
      intro e he
      rcases eq_or_lt_of_le hh0 with h0 | h0
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      · have h1 := Real.rpow_le_rpow_of_exponent_ge h0 hh1 he
        refine h1.trans ?_
        rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add h0, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh0 hhmesh (by norm_num)) hh0
    have h1 : ‖p'.1 - p.1‖ ^ 3 ≤ Δ * g.mesh ^ (1 / 4 : ℝ) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hdZh 3).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh0]
      exact hpow _ (by norm_num)
    have h2 : Δ ^ (3 / 2 : ℝ) ≤ Δ * g.mesh ^ (1 / 4 : ℝ) := hpow _ (by norm_num)
    calc K * (‖p'.1 - p.1‖ ^ 3 + Δ ^ (3 / 2 : ℝ))
        ≤ K * (Δ * g.mesh ^ (1 / 4 : ℝ) + Δ * g.mesh ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK
      _ = Δ * (2 * K * g.mesh ^ (1 / 4 : ℝ)) := by ring
  have hE' := hE.trans hrem
  rw [← hF] at hE'
  rw [hFp, hFp', hΔp] at hE'
  exact hE'

/-! ### The integrated drift on a stage (§18.4 [sec:compressions]) -/

/-- The integrated drift of §18.4 [sec:compressions] on a stage, from the facts at its nodes and
the bounds of the tests of one width up to the node `i`. -/
theorem driftTest_integrated {E u γ 𝔟 V aρ C₀ K CE CE' v L₀ : ℝ} {m : ℂ} (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (hk : StrictMono k)
    (ω : GridSpace (Site l) n Ωs) {j i : ℕ} (hji : k j ≤ i) (hij : i ≤ k (j + 1))
    (hjn : k (j + 1) ≤ n) (hu : 1 ≤ u) (hγ : 0 < γ) (hγu : γ * u ≤ 1) (hC₀ : 0 < C₀)
    (hV : 2 * (1000 * C₀) < V) (hV1 : 1 ≤ V) (hlV : (l : ℝ) ^ 2 = V) (haρ : 0 ≤ aρ)
    (hmeshV : g.mesh ≤ V ^ (-(4 * (18 + aρ + 2)))) (hK : 0 ≤ K) (hv : 0 ≤ v) (hCE : 0 < CE)
    (hCE' : CE ≤ CE') (h3 : 3 ≤ CE') (hlen : gridTime g i - gridTime g (k j) ≤ 2 * L₀)
    (hnode : ∀ r, k j ≤ r → r < i → ∃ ν₀ : Site l → ℂ,
      stageRootE E u γ 𝔟 (V ^ (-aρ)) m g ℰ k ω r = some ν₀ ∧
      TrDriftProb_Node (stageBaseE m.im ℰ ω (j + 1)) E u m.im (V ^ (-aρ)) V (1 / (1000 * C₀)) K CE v
        (gridX g γ r ω, gridTime g r + Real.log (1 / (u * γ))) ν₀
        (stageDataE E u γ 𝔟 (V ^ (-aρ)) m g ℰ k ω r))
    (hdraw : ∀ r, k j ≤ r → r < i → ∀ y, |drawAt ω r y| ≤ g.stepVarN γ r ^ (-(1 / 12 : ℝ)))
    (hprim : ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ i →
      opNorm (gridPrimitive g γ (stageObsFnE E u γ 𝔟 (V ^ (-aρ)) m g ℰ k ω j
        fun _ d => trDriftProb_obs v d) ω k₁ k₂) ≤ u ^ (-(0.01 : ℝ)))
    (hchaos : ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ i → ∀ a a' : Site l,
      ‖∑ r ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ r / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω r y : ℝ) : ℂ)) ⬝ᵥ
          (stageHess (stageObsFnE E u γ 𝔟 (V ^ (-aρ)) m g ℰ k ω j
            (fun _ d => trDriftProb_obs v d) r) (gridX g γ r ω) a a' *ᵥ
              fun y => ((drawAt ω r y : ℝ) : ℂ)) -
          (stageHess (stageObsFnE E u γ 𝔟 (V ^ (-aρ)) m g ℰ k ω j
            (fun _ d => trDriftProb_obs v d) r) (gridX g γ r ω) a a').trace)‖ ≤ V ^ (-(4 : ℝ)))
    (hη1 : V * V ^ (-(4 : ℝ)) ≤ u ^ (-(0.01 : ℝ)))
    (hη2 : V * (2 * L₀ * (2 * (2 * K * g.mesh ^ (1 / 4 : ℝ)))) ≤ u ^ (-(0.01 : ℝ))) :
    TrDrift (stageRunDataE E u γ 𝔟 (V ^ (-aρ)) m g ℰ k ω j) (gridTime g) (k j) i u CE' v := by
  have hu0 : 0 < u := by linarith
  have hV0 : 0 < V := by linarith
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu
  set ρ := V ^ (-aρ) with hρdef
  set H0 := stageBaseE m.im ℰ ω (j + 1) with hH0
  set D := stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j with hD
  set X : ℕ → Matrix (Site l) (Site l) ℂ := fun r => trDriftProb_obs v (D r) with hX
  set t := gridTime g with ht
  have htm : ∀ r, t r ≤ t (r + 1) := fun r => stb_time_mono g (Nat.le_succ r)
  have hmesh0 : 0 ≤ g.mesh := (passDiagPath_time_step g 0).1.trans (passDiagPath_time_step g 0).2
  have hmesh1 : g.mesh ≤ 1 :=
    hmeshV.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have h14 : 0 ≤ g.mesh ^ (1 / 4 : ℝ) := Real.rpow_nonneg hmesh0 _
  have hmesh14 : g.mesh ≤ g.mesh ^ (1 / 4 : ℝ) := by
    rcases eq_or_lt_of_le hmesh0 with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num)]
    · have := Real.rpow_le_rpow_of_exponent_ge h0 hmesh1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
  have hDr : ∀ r, k j ≤ r → r < i → D r = stageDataE E u γ 𝔟 ρ m g ℰ k ω r := fun r h1 h2 =>
    stageRunDataE_eq_data E u γ 𝔟 ρ m g ℰ k hk ω j r h1 (h2.trans_le hij)
  set Fs := stageObsFnE E u γ 𝔟 ρ m g ℰ k ω j (fun _ d => trDriftProb_obs v d) with hFs
  set N : ℕ → Matrix (Site l) (Site l) ℂ := fun r =>
    ((Real.sqrt (g.stepVarN γ r) : ℝ) : ℂ) • ∑ y, ((drawAt ω r y : ℝ) : ℂ) •
      of fun a b => fderiv ℝ (fun Z => Fs r Z a b) (gridX g γ r ω) (Pi.single y 1) with hN
  set Q : ℕ → Matrix (Site l) (Site l) ℂ := fun r => of fun a a' =>
    ((g.stepVarN γ r / 2 : ℝ) : ℂ) *
      ((fun y => ((drawAt ω r y : ℝ) : ℂ)) ⬝ᵥ (stageHess (Fs r) (gridX g γ r ω) a a' *ᵥ
        fun y => ((drawAt ω r y : ℝ) : ℂ)) -
        (stageHess (Fs r) (gridX g γ r ω) a a').trace) with hQ
  set e : ℕ → ℝ := fun r => Real.sqrt ((D r).J 0 / (D r).m) with he
  set Vr : ℕ → ℝ := fun r => (1 + Real.log u) * e r +
    if 0 < v then passiveWidth (D r).β v ^ (-(1 / 2 : ℝ)) else 0 with hVr
  -- the generator at the nodes
  have hEr : ∀ r, ∃ Er : Matrix (Site l) (Site l) ℂ, k j ≤ r → r < i →
      (∀ x z, ‖X (r + 1) x z - (X r + ((t (r + 1) - t r : ℝ) : ℂ) • (-X r + (X r * X r + Er)) +
        (N r + Q r)) x z‖ ≤ (t (r + 1) - t r) * (2 * K * g.mesh ^ (1 / 4 : ℝ))) ∧
      (∀ x z, ‖X r x z‖ ≤ K) ∧
      (∀ S : Finset (Site l), opNorm (restr S * Er * restr S) ≤
        CE * Vr r * opNorm (restr S * X r * restr S) + CE * e r) ∧
      OpNormLe Er (CE * Vr r) ∧ 0 ≤ Vr r := by
    intro r
    by_cases hr : k j ≤ r ∧ r < i
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hr⟩
    obtain ⟨hr1, hr2⟩ := hr
    obtain ⟨ν₀, hν₀, hP⟩ := hnode r hr1 hr2
    set σ := Real.log (1 / (u * γ)) with hσ
    set F := baseObsFn H0 E (1 / u) m.im ρ (trDriftProb_obs v) ν₀ with hF
    set p : (Site l → ℝ) × ℝ := (gridX g γ r ω, t r + σ) with hp
    refine ⟨genM (1 / u) F p - (-X r + X r * X r), fun _ _ => ?_⟩
    have hDd := hDr r hr1 hr2
    have hFn : Fs r = fun Z => F (Z, t r + σ) := by
      funext Z
      rw [hFs]
      unfold stageObsFnE stageLocalE
      rw [hν₀, Option.getD_some]
      exact (baseStep_shift hu0 hγ H0 E m.im ρ (trDriftProb_obs v) ν₀ Z (t r)).2
    obtain ⟨ν', hν', hstep⟩ := driftTest_onestep g ω (hr2.trans_le (hij.trans hjn)) hu hγ hγu hC₀
      hV hV1 haρ hmeshV hP hK (hdraw r hr1 hr2)
    have hrun : stageRunE E u γ 𝔟 ρ m g ℰ k ω j r = some ν₀ := by
      rw [stageRunE_eq_root E u γ 𝔟 ρ m g ℰ k hk ω j r hr1 (hr2.trans_le hij), hν₀]
    have hrun' : stageRunE E u γ 𝔟 ρ m g ℰ k ω j (r + 1) = some ν' := by
      rw [stageRunE_succ E u γ 𝔟 ρ m g ℰ k ω j r hr1, hrun]
      exact hν'
    have hD' : D (r + 1) = baseData H0 E u γ m.im
        (gridX g γ (r + 1) ω, gridTime g (r + 1)) ν' := by
      simp only [hD, stageRunDataE, hrun', Option.getD_some, hH0]
    have hXr : X r = trDriftProb_obs v (stageDataE E u γ 𝔟 ρ m g ℰ k ω r) := by
      simp only [hX]
      rw [hDd]
    refine ⟨fun x z => ?_, fun x z => ?_, fun S => ?_, ?_, ?_⟩
    · have h1 := hstep x z
      rw [← hD', ← hXr] at h1
      refine (le_of_eq (congrArg norm ?_)).trans h1
      have hNr : N r = ((Real.sqrt (g.stepVarN γ r) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω r y : ℝ) : ℂ) • of fun a b =>
            fderiv ℝ (fun Z => F (Z, t r + σ) a b) (gridX g γ r ω) (Pi.single y 1) := by
        simp only [hN, hFn]
      have hQr : Q r x z = ((g.stepVarN γ r / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω r y : ℝ) : ℂ)) ⬝ᵥ
            (stageHess (fun Z => F (Z, t r + σ)) (gridX g γ r ω) x z *ᵥ
              fun y => ((drawAt ω r y : ℝ) : ℂ)) -
            (stageHess (fun Z => F (Z, t r + σ)) (gridX g γ r ω) x z).trace) := by
        simp only [hQ, of_apply, hFn]
      have e0 : -X r + (X r * X r + (genM (1 / u) F p - (-X r + X r * X r))) =
          genM (1 / u) F p := by abel
      rw [e0, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        hQr, hNr]
      simp only [hp, hF, ht, hρdef]
      ring
    · have hpU : p ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| <
          1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ} := by
        rw [Set.mem_ofPred_eq, sub_self, sub_self, norm_zero, abs_zero, add_zero]
        exact hP.rad
      have h1 := (hP.cap x z).2.2 p hpU 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero] at h1
      have h2 : F p x z = X r x z := by
        have h4 : F p = X r := by
          rw [hXr, hP.data, hF]
          simp only [baseObsFn]
          rw [hP.self]
        rw [h4]
      rw [← h2]
      exact h1
    · have h1 := hP.errS S
      rw [← hDd] at h1
      exact h1
    · have h1 := hP.err
      rw [← hDd] at h1
      exact h1
    · have hβ : 0 ≤ (D r).β := by
        rw [hDd, hP.data]
        exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
      have hw0 : 0 ≤ passiveWidth (D r).β v ^ (-(1 / 2 : ℝ)) := by
        refine Real.rpow_nonneg ?_ _
        have := div_nonneg hv hβ
        unfold passiveWidth
        linarith
      have he0 : 0 ≤ e r := Real.sqrt_nonneg _
      simp only [hVr]
      split_ifs <;> positivity
  choose Er hEr using hEr
  set S : ℕ → Matrix (Site l) (Site l) ℂ := fun r => X r * X r + Er r with hS
  set R : ℕ → Matrix (Site l) (Site l) ℂ := fun r =>
    X (r + 1) - (X r + ((t (r + 1) - t r : ℝ) : ℂ) • (-X r + S r) + (N r + Q r)) with hR
  have hcard : (Fintype.card (Site l) : ℝ) = V := by rw [stb_card, hlV]
  have hη0 : 0 ≤ 2 * K * g.mesh ^ (1 / 4 : ℝ) := by positivity
  have hta : 0 ≤ t i - t (k j) := sub_nonneg.2 (stb_time_mono g hji)
  have he0 : ∀ r, 0 ≤ e r := fun r => Real.sqrt_nonneg _
  have hmain := fun F G => driftTest_recursion t htm X S N Q R hji (τ := u ^ (-(0.01 : ℝ)))
    (τ' := V ^ (-(4 : ℝ))) hη0 hK
    (fun r _ _ => by
      simp only [hR]
      abel)
    (fun k₁ h1 h2 => hprim k₁ i h1 h2 le_rfl)
    (fun k₁ h1 h2 x z => by
      simp only [hQ, of_apply]
      exact hchaos k₁ i h1 h2 le_rfl x z)
    (fun r h1 h2 x z => (hEr r h1 h2).1 x z) (fun r h1 h2 => (hEr r h1 h2).2.1)
    (fun r _ _ => by
      calc (t (r + 1) - t r) * K ≤ g.mesh ^ (1 / 4 : ℝ) * K :=
            mul_le_mul_of_nonneg_right ((passDiagPath_time_step g r).2.trans hmesh14) hK
        _ ≤ 2 * K * g.mesh ^ (1 / 4 : ℝ) := by nlinarith [mul_nonneg hK h14]) F G
  have hrest : u ^ (-(0.01 : ℝ)) + Fintype.card (Site l) * V ^ (-(4 : ℝ)) +
      Fintype.card (Site l) * ((t i - t (k j)) * (2 * (2 * K * g.mesh ^ (1 / 4 : ℝ)))) ≤
      CE' * u ^ (-(0.01 : ℝ)) := by
    rw [hcard]
    have h1 : V * ((t i - t (k j)) * (2 * (2 * K * g.mesh ^ (1 / 4 : ℝ)))) ≤
        u ^ (-(0.01 : ℝ)) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen (by positivity)) hV0.le).trans hη2
    have h2 : 0 ≤ u ^ (-(0.01 : ℝ)) := Real.rpow_nonneg hu0.le _
    nlinarith
  intro G
  refine ⟨(hmain Finset.univ G).trans (add_le_add (add_le_add le_rfl
    (Finset.sum_le_sum fun r hr => ?_)) hrest), (hmain G G).trans (add_le_add (add_le_add le_rfl
    (Finset.sum_le_sum fun r hr => ?_)) hrest)⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr
    obtain ⟨-, -, -, h4, h5⟩ := hEr r h1 h2
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (htm r)))
    simp only [hS]
    rw [Matrix.mul_add, Matrix.add_mul]
    refine (driftTest_op_add _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [driftTest_restr_univ, Matrix.one_mul]
      rfl
    · refine (driftTest_op_restr _ _ _).trans
        ((driftTest_op_le (mul_nonneg hCE.le h5) h4).trans ?_)
      exact mul_le_mul_of_nonneg_right hCE' h5
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr
    obtain ⟨-, -, h4, -, h5⟩ := hEr r h1 h2
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (htm r)))
    simp only [hS]
    rw [Matrix.mul_add, Matrix.add_mul]
    refine (driftTest_op_add _ _).trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ((h4 G).trans (add_le_add ?_ ?_))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCE' h5)
        (driftTest_op_nonneg _)
    · exact mul_le_mul_of_nonneg_right hCE' (he0 r)

/-! ### The rates -/

/-- `𝔟^{−ϑ} ≤ 1/4` and `𝔟 > 1` for large `u`, when `u ≤ 𝔟^{A_b}`. -/
private theorem driftTest_small {Ab ϑ : ℝ} (hAb : 1 ≤ Ab) (hϑ : 0 < ϑ) :
    ∀ᶠ u : ℝ in Filter.atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → u ≤ 𝔟 ^ Ab → 𝔟 ^ (-ϑ) ≤ 1 / 4 ∧ 1 < 𝔟 := by
  have hM : (0 : ℝ) < 4 ^ (1 / ϑ) := by positivity
  filter_upwards [Filter.eventually_ge_atTop ((4 ^ (1 / ϑ) : ℝ) ^ Ab)] with u h 𝔟 h𝔟 hu𝔟
  have h4 : (4 : ℝ) ^ (1 / ϑ) ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff hM.le h𝔟.le (by linarith : (0 : ℝ) < Ab)).1 (h.trans hu𝔟)
  have h1 : (1 : ℝ) < 4 ^ (1 / ϑ) := Real.one_lt_rpow (by norm_num) (by positivity)
  refine ⟨?_, h1.trans_le h4⟩
  have h5 := Real.rpow_le_rpow (by positivity) h4 hϑ.le
  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hϑ.ne', Real.rpow_one] at h5
  rw [Real.rpow_neg h𝔟.le, one_div]
  exact inv_anti₀ (by norm_num) h5

/-- The rate of the primitives: `2l²e^{−u^{.047}/(16L₀)} ≤ u^{−D}/3`. -/
private theorem driftTest_rate_prim (D L₀ B₀ : ℝ) (hD : 0 ≤ D) (hL₀ : 0 < L₀) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ u : ℝ in Filter.atTop, ∀ V : ℝ, 0 ≤ V → V ≤ u ^ (2 * B₀ + 2) →
      2 * V * Real.exp (-(u ^ (-(0.01 : ℝ))) ^ 2 / (8 * (u ^ (-(0.067 : ℝ)) * (2 * L₀)))) ≤
        u ^ (-D) / 3 := by
  obtain ⟨M, hM1, hM⟩ := stb_log_large (K0 := Real.log 6) (K1 := D + 2 * B₀ + 2)
    (K2 := 16 * L₀) (e := 0.047) (Real.log_nonneg (by norm_num)) (by linarith) (by positivity)
    (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop M] with u hu V hV0 hV
  have hu1 : 1 ≤ u := hM1.trans hu
  have hu0 : 0 < u := by linarith
  have e1 : -(u ^ (-(0.01 : ℝ))) ^ 2 / (8 * (u ^ (-(0.067 : ℝ)) * (2 * L₀))) =
      -(u ^ (0.047 : ℝ) / (16 * L₀)) := by
    have h1 : (u ^ (-(0.01 : ℝ))) ^ 2 = u ^ (0.047 : ℝ) * u ^ (-(0.067 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hu0.le, ← Real.rpow_add hu0]
      norm_num
    have h2 : u ^ (-(0.067 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
    rw [h1]
    field_simp
    ring
  have h1 : Real.exp (-(u ^ (0.047 : ℝ) / (16 * L₀))) ≤ u ^ (-(D + 2 * B₀ + 2)) / 6 := by
    refine (Real.exp_le_exp.2 (neg_le_neg (hM u hu))).trans (le_of_eq ?_)
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 6),
      Real.rpow_def_of_pos hu0, show Real.log u * -(D + 2 * B₀ + 2) =
        -((D + 2 * B₀ + 2) * Real.log u) by ring]
    ring
  have h2 : u ^ (2 * B₀ + 2) * u ^ (-(D + 2 * B₀ + 2)) = u ^ (-D) := by
    rw [← Real.rpow_add hu0, show 2 * B₀ + 2 + -(D + 2 * B₀ + 2) = -D by ring]
  rw [e1]
  calc 2 * V * Real.exp (-(u ^ (0.047 : ℝ) / (16 * L₀)))
      ≤ 2 * u ^ (2 * B₀ + 2) * (u ^ (-(D + 2 * B₀ + 2)) / 6) :=
        mul_le_mul (by linarith) h1 (Real.exp_pos _).le
          (mul_nonneg zero_le_two (Real.rpow_nonneg hu0.le _))
    _ = u ^ (2 * B₀ + 2) * u ^ (-(D + 2 * B₀ + 2)) / 3 := by ring
    _ = u ^ (-D) / 3 := by rw [h2]

/-- The rate of the second-order sums, for a mesh `V^{−A_g}` with `A_g ≥ 2A₁ + 13 + D`. -/
private theorem driftTest_rate_chaos (D C₁ A₁ : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ u : ℝ in Filter.atTop, ∀ V mesh Ag : ℝ, u ≤ V → 0 ≤ mesh → mesh ≤ V ^ (-Ag) →
      2 * A₁ + 13 + D ≤ Ag →
      V ^ 2 * (8 * (1 / u * mesh * (1 / u) * V ^ 2 * (C₁ * V ^ A₁) ^ 2) / (V ^ (-(4 : ℝ))) ^ 2) ≤
        u ^ (-D) / 3 := by
  filter_upwards [Filter.eventually_ge_atTop (24 * C₁ ^ 2), Filter.eventually_ge_atTop (1 : ℝ)]
    with u hC hu1 V mesh Ag hV hm0 hm hAg
  have hu0 : 0 < u := by linarith
  have hV1 : 1 ≤ V := hu1.trans hV
  have hV0 : 0 < V := by linarith
  have e1 : (V ^ (-(4 : ℝ))) ^ 2 = (V ^ (8 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast (V ^ (-(4 : ℝ))), ← Real.rpow_mul hV0.le,
      ← Real.rpow_natCast V 8, ← Real.rpow_neg hV0.le]
    norm_num
  have e2 : (V ^ A₁) ^ 2 = V ^ (2 * A₁) := by
    rw [← Real.rpow_mul_natCast hV0.le, mul_comm, Nat.cast_ofNat]
  have h1 : V ^ (2 * A₁) * V ^ (12 : ℕ) * mesh ≤ V⁻¹ * u ^ (-D) := by
    have h2 : V ^ (2 * A₁) * V ^ (12 : ℕ) * V ^ (-Ag) ≤ V ^ (-(1 : ℝ) + -D) := by
      rw [← Real.rpow_natCast V 12, ← Real.rpow_add hV0, ← Real.rpow_add hV0]
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      push_cast
      linarith
    rw [Real.rpow_add hV0, Real.rpow_neg_one] at h2
    refine (mul_le_mul_of_nonneg_left hm (mul_nonneg (Real.rpow_nonneg hV0.le _)
      (pow_nonneg hV0.le _))).trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu0 hV (by linarith))
      (inv_nonneg.2 hV0.le)
  have h3 : 8 * C₁ ^ 2 * (1 / u ^ 2) * V⁻¹ ≤ 1 / 3 := by
    have h4 : (1 : ℝ) / u ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ hu1
    have h5 : 8 * C₁ ^ 2 * V⁻¹ ≤ 1 / 3 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hV0 (by norm_num)]
      linarith
    calc 8 * C₁ ^ 2 * (1 / u ^ 2) * V⁻¹ = 8 * C₁ ^ 2 * V⁻¹ * (1 / u ^ 2) := by ring
      _ ≤ 8 * C₁ ^ 2 * V⁻¹ * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ 1 / 3 := by rwa [mul_one]
  have hDm : 0 ≤ u ^ (-D) := Real.rpow_nonneg hu0.le _
  rw [e1, div_inv_eq_mul, mul_pow, e2]
  calc V ^ 2 * (8 * (1 / u * mesh * (1 / u) * V ^ 2 * (C₁ ^ 2 * V ^ (2 * A₁))) * V ^ (8 : ℕ))
      = 8 * C₁ ^ 2 * (1 / u ^ 2) * (V ^ (2 * A₁) * V ^ (12 : ℕ) * mesh) := by ring
    _ ≤ 8 * C₁ ^ 2 * (1 / u ^ 2) * (V⁻¹ * u ^ (-D)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 8 * C₁ ^ 2 * (1 / u ^ 2) * V⁻¹ * u ^ (-D) := by ring
    _ ≤ 1 / 3 * u ^ (-D) := mul_le_mul_of_nonneg_right h3 hDm
    _ = u ^ (-D) / 3 := by ring

/-- The one-step errors summed over a stage: at most `u^{−.01}` for a mesh `V^{−A_g}`,
`A_g ≥ 4(A₁ + 3)`. -/
private theorem driftTest_rate_error (L₀ C₁ A₁ : ℝ) (hL₀ : 0 < L₀) (hC₁ : 0 < C₁) :
    ∀ᶠ u : ℝ in Filter.atTop, ∀ V mesh Ag : ℝ, u ≤ V → 0 ≤ mesh → mesh ≤ V ^ (-Ag) →
      4 * (A₁ + 3) ≤ Ag →
      V * V ^ (-(4 : ℝ)) ≤ u ^ (-(0.01 : ℝ)) ∧
      V * (2 * L₀ * (2 * (2 * (C₁ * V ^ A₁) * mesh ^ (1 / 4 : ℝ)))) ≤ u ^ (-(0.01 : ℝ)) := by
  filter_upwards [Filter.eventually_ge_atTop (8 * L₀ * C₁), Filter.eventually_ge_atTop (1 : ℝ)]
    with u hC hu1 V mesh Ag hV hm0 hm hAg
  have hu0 : 0 < u := by linarith
  have hV1 : 1 ≤ V := hu1.trans hV
  have hV0 : 0 < V := by linarith
  have hneg : V ^ (-(1 : ℝ)) ≤ u ^ (-(0.01 : ℝ)) :=
    (Real.rpow_le_rpow_of_nonpos hu0 hV (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num))
  constructor
  · refine le_trans ?_ hneg
    nth_rewrite 1 [← Real.rpow_one V]
    rw [← Real.rpow_add hV0]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  · refine le_trans ?_ hneg
    have h1 : mesh ^ (1 / 4 : ℝ) ≤ V ^ (-(A₁ + 3)) := by
      refine (Real.rpow_le_rpow hm0 hm (by norm_num)).trans ?_
      rw [← Real.rpow_mul hV0.le]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h2 : V * V ^ A₁ * V ^ (-(A₁ + 3)) = V ^ (-(1 : ℝ)) * V⁻¹ := by
      nth_rewrite 1 [← Real.rpow_one V]
      rw [← Real.rpow_neg_one V, ← Real.rpow_add hV0, ← Real.rpow_add hV0, ← Real.rpow_add hV0,
        show 1 + A₁ + -(A₁ + 3) = (-1 : ℝ) + -1 by ring]
    have hA : 0 ≤ V ^ A₁ := Real.rpow_nonneg hV0.le _
    calc V * (2 * L₀ * (2 * (2 * (C₁ * V ^ A₁) * mesh ^ (1 / 4 : ℝ)))) =
          8 * L₀ * C₁ * (V * V ^ A₁ * mesh ^ (1 / 4 : ℝ)) := by ring
      _ ≤ 8 * L₀ * C₁ * (V * V ^ A₁ * V ^ (-(A₁ + 3))) := by gcongr
      _ = 8 * L₀ * C₁ * V⁻¹ * V ^ (-(1 : ℝ)) := by
          rw [h2]
          ring
      _ ≤ 1 * V ^ (-(1 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hV0.le _)
          rw [← div_eq_mul_inv, div_le_one hV0]
          exact hC.trans hV
      _ = V ^ (-(1 : ℝ)) := one_mul _

/-! ### Causality of the tests in the corrections -/

section Causal

/-- The last join of a node of stage `j` is `j`. -/
private theorem driftTest_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The base matrix at join `j` reads the corrections at joins `< j` only. -/
private theorem driftTest_base_congr (Y : ℝ)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) [NeZero l] (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE Y ℰ ω j = stageBaseE Y ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => hE j' (Finset.mem_range.1 hj')]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root after the jump at join `j` reads the corrections at joins `≤ j` only. -/
private theorem driftTest_post_congr (E u γ 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ))
    (hE : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stagePostE E u γ 𝔟 m g ℰ k ω j ν = stagePostE E u γ 𝔟 m g ℰ' k ω j ν := by
  have hB := driftTest_base_congr m.im ℰ ℰ' ω j fun j' hj' => hE j' hj'.le
  have hP : stagePreOfE E u γ m g ℰ k ω j ν = stagePreOfE E u γ m g ℰ' k ω j ν := by
    simp only [stagePreOfE, hB]
  unfold stagePostE
  rw [hP, hE j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root before join `j` reads the corrections at joins `< j` only. -/
private theorem driftTest_preRoot_congr (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j = stagePreRootE E u γ 𝔟 ρ m g ℰ' k ω j := by
  induction j with
  | zero => simp only [stagePreRootE]
  | succ j ih =>
    have ih' := ih fun j' hj' => hE j' (by omega)
    simp only [stagePreRootE]
    rw [driftTest_base_congr m.im ℰ ℰ' ω (j + 1) hE, ih',
      driftTest_post_congr E u γ 𝔟 m g ℰ ℰ' k ω j _ fun j' hj' => hE j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On stage `j` the observables of the tests read the corrections at joins `≤ j` only. -/
private theorem driftTest_obs_congr (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (hi : k j ≤ i)
    (hi' : i < k (j + 1)) (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω)
    (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :
    stageObsFnE E u γ 𝔟 ρ m g ℰ k ω j X i = stageObsFnE E u γ 𝔟 ρ m g ℰ' k ω j X i := by
  have hB := driftTest_base_congr m.im ℰ ℰ' ω (j + 1) fun j' hj' => h j' (by omega)
  have hR := driftTest_preRoot_congr E u γ 𝔟 ρ m g ℰ ℰ' k ω j fun j' hj' => h j' hj'.le
  have hP : ∀ ν, stagePostE E u γ 𝔟 m g ℰ k ω j ν = stagePostE E u γ 𝔟 m g ℰ' k ω j ν :=
    fun ν => driftTest_post_congr E u γ 𝔟 m g ℰ ℰ' k ω j ν h
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
  have hlj := driftTest_lastJoin hk hi hi'
  have hRoot : stageRootE E u γ 𝔟 ρ m g ℰ k ω i = stageRootE E u γ 𝔟 ρ m g ℰ' k ω i := by
    simp only [stageRootE, hk0, ↓reduceIte, hlj, hR, hP, hB]
  have hD : stageDataE E u γ 𝔟 ρ m g ℰ k ω i = stageDataE E u γ 𝔟 ρ m g ℰ' k ω i := by
    simp only [stageDataE, hk0, ↓reduceIte, hlj, hB, hRoot]
  have hL : stageLocalE E u γ 𝔟 ρ m g ℰ k ω j i = stageLocalE E u γ 𝔟 ρ m g ℰ' k ω j i := by
    funext Z
    simp only [stageLocalE, hB, hRoot]
  funext Z
  simp only [stageObsFnE, hD, hL]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The test of a stage reads the node condition and the observables only at the nodes of the
stage. -/
private theorem driftTest_testOK_congr [∀ k, MeasurableSpace (Ωs k)] (E u γ 𝔟 ρ : ℝ) (m : ℂ)
    (g : GridNodes n) (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (k : ℕ → ℕ) (hk : StrictMono k) (OK OK' : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hOK : ∀ r, r < k (j + 1) - k j → (OK ω (k j + r) ↔ OK' ω (k j + r)))
    (hF : ∀ i, k j ≤ i → i < k (j + 1) → ∀ X,
      stageObsFnE E u γ 𝔟 ρ m g ℰ k ω j X i = stageObsFnE E u γ 𝔟 ρ m g ℰ' k ω j X i) :
    StageTestOKE E u γ 𝔟 ρ m g ℰ k OK obs obsχ tol tolχ ω j ↔
      StageTestOKE E u γ 𝔟 ρ m g ℰ' k OK' obs obsχ tol tolχ ω j := by
  have hτ := stepTestProb_stop_congr (OK := OK ω) (OK' := OK' ω) k j hOK
  have hb : k j + stageStop (OK ω) k j ≤ k (j + 1) := by
    have := stepTestProb_stop_le (OK ω) k j
    have := hk (Nat.lt_add_one j)
    omega
  have hprim : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j →
      gridPrimitive g γ (stageObsFnE E u γ 𝔟 ρ m g ℰ k ω j X) ω k₁ k₂ =
        gridPrimitive g γ (stageObsFnE E u γ 𝔟 ρ m g ℰ' k ω j X) ω k₁ k₂ := by
    intro X k₁ k₂ h1 h2
    unfold gridPrimitive
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega) X]
  have hchaos : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j → ∀ a a',
      (∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E u γ 𝔟 ρ m g ℰ k ω j X i)
          (gridX g γ i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFnE E u γ 𝔟 ρ m g ℰ k ω j X i) (gridX g γ i ω) a a').trace)) =
      ∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E u γ 𝔟 ρ m g ℰ' k ω j X i)
          (gridX g γ i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFnE E u γ 𝔟 ρ m g ℰ' k ω j X i) (gridX g γ i ω) a a').trace) := by
    intro X k₁ k₂ h1 h2 a a'
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega) X]
  unfold StageTestOKE
  simp only [← hτ]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun X hX k₁ k₂ hk₁ hk₂ hk₃ => ?_, fun X hX k₁ k₂ hk₁ hk₂ hk₃ a a' => ?_⟩
    · rw [← hprim X k₁ k₂ hk₁ hk₃]
      exact h2 X hX k₁ k₂ hk₁ hk₂ hk₃
    · rw [← hchaos X k₁ k₂ hk₁ hk₃ a a']
      exact h3 X hX k₁ k₂ hk₁ hk₂ hk₃ a a'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun X hX k₁ k₂ hk₁ hk₂ hk₃ => ?_, fun X hX k₁ k₂ hk₁ hk₂ hk₃ a a' => ?_⟩
    · rw [hprim X k₁ k₂ hk₁ hk₃]
      exact h2 X hX k₁ k₂ hk₁ hk₂ hk₃
    · rw [hchaos X k₁ k₂ hk₁ hk₃ a a']
      exact h3 X hX k₁ k₂ hk₁ hk₂ hk₃ a a'

end Causal

/-! ### The drift of the restricted squares (§18.4 [sec:compressions]) -/

/-- The drift of the restricted squares of §18.4 [sec:compressions] at the edge: per stage a causal
Borel test with conditional failure at most `u^{−D_*}` on which the integrated drift inequality
holds at every node of the stage and at the incoming state of the next join, at the width zero and
at the widths of the dyadic grid. The tests do not depend on the base `Ξ`. -/
def EdgeDriftStmt : Prop :=
  ∀ c₀ C₀ CP CI Cb ϑ : ℝ, 0 < c₀ → 0 < C₀ → 0 < CP → 0 < CI → 0 < Cb → 0 < ϑ →
    ∃ CE : ℝ, 0 < CE ∧ ∀ Ab B₀ DS aρ L₀ : ℝ, 1 ≤ Ab → 32 ≤ B₀ → 0 < DS → 19 ≤ aρ → 1 ≤ L₀ →
    ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ), 2 ≤ E → E ≤ 4 →
    BasePt Ab B₀ u γ 𝔟 l E m → RootPt c₀ C₀ u m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log u) N k →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs), TestCausalE T ∧
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ, CorrAdapted k ℰ →
      ∀ j < N, MeasurableSet[gridPast (k (j + 1))] (T ℰ j) ∧
        Return.JointFailureBound (gridMeasure P) (gridPast (k j)) (T ℰ j)ᶜ (u ^ (-DS)) ∧
        ∀ ω ∈ T ℰ j,
          (∀ i, k j ≤ i → i ≤ k (j + 1) →
            TrInputs (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i) u 𝔟 CP CI Cb ϑ) →
          ∀ v ∈ insert 0 (dyadGrid (driftVlo u γ m.im) 1), ∀ i, k j ≤ i → i ≤ k (j + 1) →
            passiveWidth (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i).β v ≤ u ^ (0.002 : ℝ) →
            TrDrift (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j) (gridTime g) (k j) i u CE v

/-- `EdgeDriftStmt` holds. -/
theorem edge_drift : EdgeDriftStmt := by
  intro c₀ C₀ CP CI Cb ϑ hc₀ hC₀ hCP hCI hCb hϑ
  obtain ⟨CE, hCE, hfacts⟩ := driftNode_facts c₀ C₀ CP CI Cb ϑ hc₀ hC₀ hCP hCI hCb hϑ
  refine ⟨max CE 3, lt_of_lt_of_le hCE (le_max_left _ _),
    fun Ab B₀ DS aρ L₀ hAb hB₀ hDS haρ hL₀ => ?_⟩
  obtain ⟨C₁, A₁, u₁, hC₁, hA₁, hfacts⟩ := hfacts Ab B₀ hAb hB₀
  obtain ⟨W, u₂, hW, hgrid⟩ := driftNode_grid c₀ B₀ hc₀ hB₀
  have hL₀' : 0 < L₀ := by linarith
  have hC₀' : 0 < max 1 CI := lt_of_lt_of_le one_pos (le_max_left _ _)
  set D : ℝ := DS + 2 with hD
  have hD0 : 0 ≤ D := by linarith
  set Ag : ℝ := 4 * (18 + aρ + 2) + (1 + D) + (2 * A₁ + 13 + D) + 4 * (A₁ + 3) with hAg
  have hAg1 : 4 * (18 + aρ + 2) ≤ Ag := by linarith
  have hAg2 : 1 + D ≤ Ag := by linarith
  have hAg3 : 2 * A₁ + 13 + D ≤ Ag := by linarith
  have hAg4 : 4 * (A₁ + 3) ≤ Ag := by linarith
  refine ⟨Ag, ?_⟩
  obtain ⟨u₀, hev⟩ := Filter.eventually_atTop.1 ((Filter.eventually_ge_atTop u₁).and
    ((Filter.eventually_ge_atTop u₂).and ((driftTest_small hAb hϑ).and
    ((driftTest_rate_prim D L₀ B₀ hD0 hL₀' (by linarith)).and
    ((driftTest_rate_chaos D C₁ A₁ hD0).and ((driftTest_rate_error L₀ C₁ A₁ hL₀'
      (by linarith)).and ((Filter.eventually_ge_atTop (3 : ℝ)).and
    ((Filter.eventually_gt_atTop (2 * (1000 * max 1 CI))).and (Filter.eventually_ge_atTop
      (24 * (Nat.factorial 12 * 2 ^ 12 : ℝ)))))))))))
  refine ⟨u₀, ?_⟩
  intro u γ 𝔟 hu l _ E m hE2 hE4 hbase hroot n Ωs _ P _ g hmesh N k hdiv ρ
  obtain ⟨hu1', hu2', hsmall, hrprim, hrchaos, hrerr, hu3, huC, hu12⟩ := hev u hu
  have hbase' := hbase
  obtain ⟨hγ, hγu, h𝔟0, -, h𝔪𝔟, -, h63, hlB, -⟩ := hbase'
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  obtain ⟨h𝔟4, h𝔟1⟩ := hsmall 𝔟 h𝔟0 h𝔪𝔟
  have h𝔟lt : 𝔟 ^ (-ϑ) < 1 := by linarith
  have hroot' := hroot
  obtain ⟨hYlo, -, -⟩ := hroot'
  have hY : 0 < m.im := hc₀.trans_le hYlo
  -- the volume
  have hl2 : u ^ 64 ≤ (l : ℝ) ^ 2 := by
    calc u ^ 64 = u ^ 63 * u := by ring
      _ ≤ γ * (l : ℝ) ^ 2 * u := mul_le_mul_of_nonneg_right h63 hu0.le
      _ = (γ * u) * (l : ℝ) ^ 2 := by ring
      _ ≤ 1 * (l : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hγu (sq_nonneg _)
      _ = (l : ℝ) ^ 2 := one_mul _
  have huV : u ≤ (l : ℝ) ^ 2 := (le_self_pow₀ hu1 (by norm_num)).trans hl2
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := hu1.trans huV
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := lt_of_lt_of_le one_pos hV1
  have hmesh0 : 0 ≤ g.mesh := (passDiagPath_time_step g 0).1.trans (passDiagPath_time_step g 0).2
  have hmesh' : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) := hmesh
  have hk : StrictMono k := hdiv.1
  obtain ⟨hwcard, hw01, hwgrid⟩ := hgrid u γ m.im l hu2' hγ hYlo h63 hlB
  set T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs) := fun ℰ j => ⋂ v : driftNode_widths W u,
    {ω | StageTestOKE E u γ 𝔟 ρ m g ℰ k (driftNode_stop E u γ 𝔟 ρ CP CI Cb ϑ m g ℰ k v)
      [fun _ d => trDriftProb_obs v d] [fun _ d => trDriftProb_obs v d] (u ^ (-(0.01 : ℝ)))
      (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j} with hT
  refine ⟨T, ?_, fun ℰ hℰ j hj => ?_⟩
  · intro ℰ ℰ' j ω h
    simp only [hT, Set.mem_iInter, Set.mem_ofPred_eq]
    refine forall_congr' fun v => ?_
    have hcaus := (driftNode_measurable (l := l) (Ωs := Ωs) E u γ 𝔟 ρ CP CI Cb ϑ m g k hk
      h𝔟lt v).2
    refine driftTest_testOK_congr E u γ 𝔟 ρ m g ℰ ℰ' k hk _ _ _ _ _ _ ω j (fun r hr => ?_)
      (fun i hi hi' X => ?_)
    · exact hcaus ℰ ℰ' ω j (k j + r) (Nat.le_add_right _ _) (by omega) h
    · exact driftTest_obs_congr E u γ 𝔟 ρ m g ℰ ℰ' k hk ω j i hi hi' h X
  have hs := hℰ.1
  obtain ⟨htimes, hlen⟩ := stb_stage (l := l) g hdiv hj h𝔟1.le hu1 hγ h63
  have hjn : k (j + 1) ≤ n := (hk.monotone (Nat.succ_le_of_lt hj)).trans hdiv.2.1
  have hN : ∀ v, 0 ≤ v → v ≤ 1 → ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k (j + 1) → driftNode_stop E u γ 𝔟 ρ CP CI Cb ϑ m g ℰ k v ω i → ∃ ν₀ : Site l → ℂ,
      stageRootE E u γ 𝔟 ρ m g ℰ k ω i = some ν₀ ∧
      TrDriftProb_Node (stageBaseE m.im ℰ ω (j + 1)) E u m.im ρ ((l : ℝ) ^ 2)
        (1 / (1000 * max 1 CI)) (C₁ * ((l : ℝ) ^ 2) ^ A₁) CE v
        (gridX g γ i ω, gridTime g i + Real.log (1 / (u * γ))) ν₀
        (stageDataE E u γ 𝔟 ρ m g ℰ k ω i) :=
    fun v hv0 hv1 ω i h1 h2 hst => hfacts u γ 𝔟 hu1' l E m hE2 hE4 hbase hroot n Ωs g aρ ℰ k
      hk hs haρ ω j i h1 h2 (htimes i h1 h2).1 (htimes i h1 h2).2.1 v hv0 hv1 hst
  -- the tests of one width
  have hone := fun v (hv : v ∈ driftNode_widths W u) =>
    driftTest_width P g k hk ℰ hℰ h𝔟lt hu1 hγ hγu hY.ne' hV0 hL₀' j hlen
      (hN v (hw01 v hv).1 (hw01 v hv).2)
  refine ⟨?_, ?_, ?_⟩
  · exact MeasurableSet.iInter fun v => (hone v v.property).1
  · simp only [hT, Set.compl_iInter]
    have hr0 : 0 ≤ u ^ (-D) := Real.rpow_nonneg hu0.le _
    have hU := stb_jfb_iUnion (r := fun _ : driftNode_widths W u => u ^ (-D)) (fun _ => hr0)
      fun v => stb_jfb_le ?_ (hone v v.property).2
    · refine stb_jfb_le ?_ hU
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have h1 : u ^ (-D) * u = u ^ (-DS - 1) := by
        nth_rewrite 2 [← Real.rpow_one u]
        rw [← Real.rpow_add hu0, show -D + 1 = -DS - 1 by rw [hD]; ring]
      have h2 : u ^ (-DS - 1) ≤ u ^ (-DS) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
      refine (mul_le_mul_of_nonneg_right hwcard hr0).trans ?_
      rw [mul_comm, h1]
      exact h2
    · have hd := stb_rate_draw (l := l) g (DS := D) hγ hγu hu1
        (hu12.trans (le_self_pow₀ hu1 two_ne_zero)) huV hmesh' hAg2 hD0 (k j) (k (j + 1))
      have hp := hrprim ((l : ℝ) ^ 2) hV0.le (stb_l2_le hu0 hlB)
      have hch := hrchaos ((l : ℝ) ^ 2) g.mesh Ag huV hmesh0 hmesh' hAg3
      have hca : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := stb_card
      rw [hca] at hd ⊢
      linarith
  -- the drift on the tests
  intro ω hω hin v hv i hji hij hw
  have hvw := hwgrid v hv
  obtain ⟨hv0, hv1⟩ := hw01 v hvw
  have hω' := Set.mem_iInter.1 hω ⟨v, hvw⟩
  obtain ⟨hdraw, hprim, hchaos⟩ := hω'
  have hβ : ∀ r, (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j r).β =
      m.im ^ 2 * remVar γ (gridTime g r) := fun r => by
    simp only [stageRunDataE, baseData]
  have hβ0 : ∀ r, 0 < m.im ^ 2 * remVar γ (gridTime g r) := fun r =>
    mul_pos (pow_pos hY 2) (mul_pos hγ (Real.exp_pos _))
  -- the node condition holds before the node `i`
  have hok : ∀ r, k j ≤ r → r < i → driftNode_stop E u γ 𝔟 ρ CP CI Cb ϑ m g ℰ k v ω r := by
    intro r h1 h2
    have h3 : r < k (j + 1) := h2.trans_le hij
    have hI := hin r h1 h3.le
    have hsome : (stageRunE E u γ 𝔟 ρ m g ℰ k ω j r).isSome := by
      by_contra hno
      have hnone : stageRunE E u γ 𝔟 ρ m g ℰ k ω j r = none := by
        simpa using hno
      have hy := hI.2.2.2.2.2.1 0
      have hy0 : (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j r).y 0 = 0 := by
        simp only [stageRunDataE, hnone, Option.getD_none, baseData, RespData.y, Pi.zero_apply,
          zero_div, Complex.zero_im]
      rw [hy0, zero_sub, abs_neg, abs_one] at hy
      linarith
    have hwr : passiveWidth (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j r).β v ≤ u ^ (0.002 : ℝ) := by
      refine le_trans ?_ hw
      unfold passiveWidth
      rw [hβ, hβ]
      have h4 : m.im ^ 2 * remVar γ (gridTime g i) ≤ m.im ^ 2 * remVar γ (gridTime g r) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        unfold remVar
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (stb_time_mono g h2.le)))
          hγ.le
      have h5 := div_le_div_of_nonneg_left hv0 (hβ0 i) h4
      linarith
    rw [stageRunE_eq_root E u γ 𝔟 ρ m g ℰ k hk ω j r h1 h3] at hsome
    rw [stageRunDataE_eq_data E u γ 𝔟 ρ m g ℰ k hk ω j r h1 h3] at hI hwr
    exact ⟨hsome, hI, hwr⟩
  have hib : i ≤ k j + stageStop (driftNode_stop E u γ 𝔟 ρ CP CI Cb ϑ m g ℰ k v ω) k j := by
    rcases Nat.eq_or_lt_of_le hji with h | h
    · omega
    · have h1 := (stepTestProb_lt_stop_iff (driftNode_stop E u γ 𝔟 ρ CP CI Cb ϑ m g ℰ k v ω) k j
        (r := i - 1 - k j) (by omega)).2 fun r' hr' => hok _ (by omega) (by omega)
      omega
  have hbound := hrerr ((l : ℝ) ^ 2) g.mesh Ag huV hmesh0 hmesh' hAg4
  exact driftTest_integrated g ℰ k hk ω hji hij hjn hu1 hγ hγu hC₀' (huC.trans_le huV) hV1 rfl
    (by linarith)
    (hmesh'.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)))
    (mul_nonneg (by linarith) (Real.rpow_nonneg hV0.le _)) hv0 hCE (le_max_left _ _)
    (le_max_right _ _)
    ((sub_le_sub_right (stb_time_mono g hij) _).trans hlen)
    (fun r h1 h2 => hN v hv0 hv1 ω r h1 (h2.trans_le hij) (hok r h1 h2))
    (fun r h1 h2 => hdraw r h1 (h2.trans_le hib) (h2.trans_le (hij.trans hjn)))
    (fun k₁ k₂ h1 h2 h3 => hprim _ (List.mem_singleton_self _) k₁ k₂ h1 h2 (h3.trans hib))
    (fun k₁ k₂ h1 h2 h3 => hchaos _ (List.mem_singleton_self _) k₁ k₂ h1 h2 (h3.trans hib))
    hbound.1 hbound.2

end AndersonEdge
