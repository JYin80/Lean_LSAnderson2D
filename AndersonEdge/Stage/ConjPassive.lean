module

public import AndersonEdge.Stage.StageStart
public import AndersonEdge.Stage.ConjPassiveStage
public import Anderson2D.Stage.ConjPassive
public import AndersonEdge.Stage.StartEvent

/-!
# The passive conjugation along the warm stage at the edge (§18.2 [inw:12.2])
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

/-- The potentials `Z` at time `s` that carry a root state with the node and window conditions. -/
def conjPassiveProb_ok (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ : ℝ) (m : ℂ) (η Cp : ℝ)
    (di : RespData l) (φ : Site l → ℝ) (r v δ L₂ σ s : ℝ) : Set (Site l → ℝ) :=
  {Z | (Z, s) ∈ rootDomain' H0 E γ ∧
    ConjPassiveProb_Node m η Cp (conjPassiveProb_state H0 E 𝔪 γ m.im (Z, s)) ∧
    ConjPassiveProb_Link di (conjPassiveProb_state H0 E 𝔪 γ m.im (Z, s)) φ r v δ L₂ σ}

/-- The bound of one window of §18.2 [inw:12.2] along a path `X` of potentials at the times `s`,
for the base `H₀`, the window from the node `i` to the node `i₁`, the weight `e^{rφ}` and the shift
`v`: if the state at `i` exists with `ω_i ≥ L₃` and `‖ω_iT_{ω_i}‖ ≤ L_p`, then the field frozen at
`i` is at most `R` at every node of the window up to and including the first one that fails the
node conditions. -/
def ConjPassiveProb_Good (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ : ℝ) (m : ℂ)
    (η Cp Lp L₂ L₃ R σ δ : ℝ) (s : ℕ → ℝ) (i i₁ : ℕ) (φ : Site l → ℝ) (r v : ℝ)
    (X : ℕ → Site l → ℝ) : Prop :=
  let D := fun t => conjPassiveProb_state H0 E 𝔪 γ m.im (X t, s t)
  (X i, s i) ∈ rootDomain' H0 E γ → L₃ ≤ passiveWidth (D i).β v →
    OpLe (passiveWidth (D i).β v •
      conjPassiveCol_T (realL (D i)) φ r (passiveWidth (D i).β v)) Lp →
    ∀ t, i ≤ t → t ≤ i₁ →
      (∀ t', i ≤ t' → t' < t → X t' ∈
        conjPassiveProb_ok H0 E 𝔪 γ m η Cp (D i) φ r v δ L₂ σ (s t')) →
      OpLe (conjPassiveDil_Z (D i) (D t) φ r v) R

end

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
private theorem cpp_X_meas (g : GridNodes n) (γ : ℝ) {k j : ℕ} (hk : k ≤ j) :
    Measurable[gridPast j] fun ω : GridSpace (Site l) n Ωs => gridX g γ k ω := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hj : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hk) le_rfl))
    exact ((measurable_pi_apply x).comp hj).const_mul _
  · exact measurable_const

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The increment of the native path as a sum of scaled draws. -/
private theorem cpp_X_sum (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site l) n Ωs) (y : Site l)
    {a k : ℕ} (hak : a ≤ k) (hk : k ≤ n) : gridX g γ k ω y - gridX g γ a ω y =
      ∑ i ∈ Finset.Ico a k, Real.sqrt (g.stepVarN γ i) * drawAt ω i y := by
  induction k, hak using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ← ih (by omega)]
    have := congrFun (gridX_succ_sub g γ k (by omega) ω) y
    simp only [Pi.sub_apply] at this
    linarith

omit [NeZero l] in
private theorem cpp_opLe2_mono [NeZero l] {M : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (h : OpLe2 M s) : OpLe2 M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The increment of a function with a cap on a convex open set. -/
private theorem cpp_cap_incr {F : (Site l → ℝ) × ℝ → ℂ} {B : Set ((Site l → ℝ) × ℝ)}
    (hB : IsOpen B) (hBc : Convex ℝ B) {K : ℝ} (hF : branchStep_cap B F K) {p q}
    (hp : p ∈ B) (hq : q ∈ B) : ‖F q - F p‖ ≤ K * ‖q - p‖ := by
  refine hBc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun r hr => ?_) (fun r hr => ?_) hp hq
  · exact ((hF.2.1 r hr).contDiffAt (hB.mem_nhds hr)).differentiableAt (by norm_num)
  · have := hF.2.2 r hr 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at this

private theorem cpp_state_eq (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ Y : ℝ)
    (q : (Site l → ℝ) × ℝ) :
    conjPassiveProb_state H0 E 𝔪 γ Y q = baseData H0 E 𝔪 γ Y q (rootField' H0 E γ q) := by
  simp only [conjPassiveProb_state, baseBranch]

private theorem cpp_state_m (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ Y : ℝ)
    (q : (Site l → ℝ) × ℝ) : (conjPassiveProb_state H0 E 𝔪 γ Y q).m = 𝔪 / Y := by
  simp only [cpp_state_eq, baseData]

private theorem cpp_state_β (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ Y : ℝ)
    (q : (Site l → ℝ) × ℝ) :
    (conjPassiveProb_state H0 E 𝔪 γ Y q).β = Y ^ 2 * remVar γ q.2 := by
  simp only [cpp_state_eq, baseData]

private theorem cpp_state_ν (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ Y : ℝ)
    (q : (Site l → ℝ) × ℝ) :
    (conjPassiveProb_state H0 E 𝔪 γ Y q).ν = fun x => rootField' H0 E γ q x / (Y : ℂ) := by
  simp only [cpp_state_eq, baseData]

private theorem cpp_state_G (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ Y : ℝ)
    (q : (Site l → ℝ) × ℝ) :
    (conjPassiveProb_state H0 E 𝔪 γ Y q).G = ((Y⁻¹ : ℝ) : ℂ) • stateG' H0 E γ q := by
  simp only [cpp_state_eq, baseData, stateG']

private theorem cpp_lib_β (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ)
    (q : (Site l → ℝ) × ℝ) :
    (Anderson2D.Stage.conjPassiveProb_state H0 E γ Y q).β = Y ^ 2 * remVar γ q.2 := by
  simp only [Anderson2D.Stage.conjPassiveProb_state, Anderson2D.Stage.baseBranch,
    Anderson2D.Stage.baseData]

private theorem cpp_lib_ν (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ)
    (q : (Site l → ℝ) × ℝ) :
    (Anderson2D.Stage.conjPassiveProb_state H0 E γ Y q).ν =
      fun x => rootField' H0 E γ q x / (Y : ℂ) := by
  simp only [Anderson2D.Stage.conjPassiveProb_state, Anderson2D.Stage.baseBranch,
    Anderson2D.Stage.baseData]

private theorem cpp_lib_G (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ)
    (q : (Site l → ℝ) × ℝ) :
    (Anderson2D.Stage.conjPassiveProb_state H0 E γ Y q).G =
      ((Y⁻¹ : ℝ) : ℂ) • stateG' H0 E γ q := by
  simp only [Anderson2D.Stage.conjPassiveProb_state, Anderson2D.Stage.baseBranch,
    Anderson2D.Stage.baseData, stateG']

/-- The dilated passive field reads the resolvent of the second state only. -/
private theorem cpp_Z_congr {d d' : RespData l} (hG : d'.G = d.G) (di : RespData l)
    (φ : Site l → ℝ) (r v : ℝ) :
    conjPassiveDil_Z di d' φ r v = conjPassiveDil_Z di d φ r v := by
  simp only [conjPassiveDil_Z, conjPassiveDil_G, hG]

private theorem cpp_realL_congr {d d' : RespData l} (hβ : d'.β = d.β) (hν : d'.ν = d.ν)
    (hG : d'.G = d.G) : realL d' = realL d := by
  have e : d'.C = d.C := by
    unfold RespData.C RespData.y
    rw [hβ, hν, hG]
  unfold realL
  rw [e]

private theorem cpp_rootState_congr {d d' : RespData l} (h : RootState d) (hm : 0 < d'.m)
    (hβ : d'.β = d.β) (hν : d'.ν = d.ν) (hG : d'.G = d.G) : RootState d' := by
  obtain ⟨h1, -, H, E, h3, h4, h5⟩ := h
  exact ⟨by rw [hβ]; exact h1, hm, H, E, h3, by rw [hβ, hν]; exact h4,
    by rw [hG, hβ, hν]; exact h5⟩

/-- The state at the variance `γ` is the state of the library at the variance `1/𝔪`, at the
time shifted by `log(1/(𝔪γ))`, for the branch of roots read at the unshifted time. -/
private theorem cpp_state_shift {H0 : Matrix (Site l) (Site l) ℂ} {E 𝔪 γ Y : ℝ} (h𝔪 : 0 < 𝔪)
    (hγ : 0 < γ) (q : (Site l → ℝ) × ℝ) :
    Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) Y
      (fun q' => rootField' H0 E γ (q'.1, q'.2 - Real.log (1 / (𝔪 * γ))))
      (q.1, q.2 + Real.log (1 / (𝔪 * γ))) = conjPassiveProb_state H0 E 𝔪 γ Y q := by
  rw [cpp_state_eq, baseData_shift h𝔪 hγ]
  simp only [Anderson2D.Stage.baseBranch, add_sub_cancel_right, Prod.mk.eta]

private theorem cpp_side {𝔪 γ : ℝ} {l : ℕ} (h𝔪 : 0 ≤ 𝔪) (hγ𝔪 : γ * 𝔪 ≤ 1)
    (hl63 : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
  calc 𝔪 ^ 64 = 𝔪 * 𝔪 ^ 63 := by ring
    _ ≤ 𝔪 * (γ * (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hl63 h𝔪
    _ = (γ * 𝔪) * (l : ℝ) ^ 2 := by ring
    _ ≤ 1 * (l : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hγ𝔪 (sq_nonneg _)
    _ = _ := one_mul _

private theorem cpp_Q_scale (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ : ℝ) {Y : ℝ} (hY : 0 < Y)
    (q : (Site l → ℝ) × ℝ) :
    analyticQ (conjPassiveProb_state H0 E 𝔪 γ Y q).G (conjPassiveProb_state H0 E 𝔪 γ Y q).β =
      analyticQ (stateG' H0 E γ q) (remVar γ q.2) := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  rw [cpp_state_G, cpp_state_β]
  ext a b
  simp only [analyticQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

private theorem cpp_cap_congr {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {U W : Set E'} (hW : IsOpen W) (hWU : W ⊆ U)
    {f g : E' → F'} {T : ℝ} (hf : branchStep_cap U f T) (hfg : ∀ q ∈ W, f q = g q) :
    branchStep_cap W g T := by
  refine ⟨hf.1, (hf.2.1.mono hWU).congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hW.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q (hWU hq) j hj

/-- Entries at most `e` give the operator bound `l²e`. -/
private theorem cpp_op_entry {M : Matrix (Site l) (Site l) ℂ} {e : ℝ}
    (h : ∀ a b, ‖M a b‖ ≤ e) : OpNormLe M ((l : ℝ) ^ 2 * e) := by
  intro v
  have h1 : ∀ a, ‖(M *ᵥ v) a‖ ^ 2 ≤ e ^ 2 * ((l : ℝ) ^ 2 * ∑ b, ‖v b‖ ^ 2) := fun a => by
    have h2 : ‖(M *ᵥ v) a‖ ≤ e * ∑ b, ‖v b‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h a b) (norm_nonneg _)
    have h3 : (∑ b, ‖v b‖) ^ 2 ≤ (l : ℝ) ^ 2 * ∑ b, ‖v b‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Site l)))
        (f := fun b => ‖v b‖)
      rwa [Finset.card_univ, stb_card] at this
    calc ‖(M *ᵥ v) a‖ ^ 2 ≤ (e * ∑ b, ‖v b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = e ^ 2 * (∑ b, ‖v b‖) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  refine (Finset.sum_le_sum fun a _ => h1 a).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, stb_card]
  ring

/-- Near a state of the domain with `‖𝒬‖ ≤ 1/4` and field cap `V`, the root field is `C³` with
polynomial caps for `β`, `ν` and `G`. -/
private theorem cpp_branch {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A) {H0 : Matrix (Site l) (Site l) ℂ} {E γ V δ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hV : (l : ℝ) ^ 2 ≤ V)
    (hβV : (remVar γ p.2)⁻¹ ≤ V) (hp : p ∈ rootDomain' H0 E γ)
    (hQ : OpNormLe (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) (1 / 4))
    (hcap : FieldCap (stateData' H0 E γ p) V) (hδ0 : 0 < δ)
    (hδ : δ * (512 * ((Cd + 16) * V ^ (A + 2)) ^ 3) ≤ (3 / 4000) ^ 2 * V ^ (-36 : ℝ)) :
    BaseExpand_Prim H0 E γ (rootField' H0 E γ) {q | ‖q.1 - p.1‖ + |q.2 - p.2| < δ} V
      ((Cd + 16) * V ^ (A + 2)) := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hV
  have hV0 : 0 < V := by linarith
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) := by
    obtain ⟨ν, q, hν⟩ := id hp
    have e := (rootField_eq' hH hν hγ).2
    rw [e]; exact hν.1
  set T := (Cd + 16) * V ^ (A + 2) with hT
  have hT16 : 16 ≤ T := by
    have h1 : 1 ≤ V ^ (A + 2) := Real.one_le_rpow hV1 (by linarith)
    nlinarith
  have hT0 : 0 < T := by linarith
  set c : ℝ := 1 / (1000 * (4 / 3)) with hc
  have hcv : c = 3 / 4000 := by norm_num [hc]
  have hc0 : 0 < c := by rw [hcv]; norm_num
  set ρ := c * V ^ (-18 : ℝ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hV18 : V ^ (-18 : ℝ) ≤ V⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  have hVi : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV1
  have hρV : ρ ≤ V⁻¹ := by
    have h0 : 0 ≤ V ^ (-18 : ℝ) := by positivity
    calc ρ ≤ 1 * V ^ (-18 : ℝ) := mul_le_mul_of_nonneg_right (by rw [hcv]; norm_num) h0
      _ ≤ V⁻¹ := by linarith
  set R := c * V ^ (-18 : ℝ) * ρ with hR
  have hRe : R = (3 / 4000) ^ 2 * V ^ (-36 : ℝ) := by
    rw [hR, hρ, hcv]
    have : V ^ (-36 : ℝ) = V ^ (-18 : ℝ) * V ^ (-18 : ℝ) := by
      rw [← Real.rpow_add hV0]; norm_num
    rw [this]
    ring
  rw [← hRe] at hδ
  have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
  have hR0 : 0 < R := by positivity
  have hδR' : δ ≤ R := by nlinarith
  have hR1 : R ≤ 1 / 2 := by
    have h1 : V ^ (-36 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
    rw [hRe]
    nlinarith [Real.rpow_pos_of_pos hV0 (-36 : ℝ)]
  have hinv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => rootField' H0 E γ p) p) (4 / 3) := by
    obtain ⟨h1, h2⟩ := stp_invCap hQ
    exact (invBound_iff_opNormLe _ (4 / 3) (div_pos hβ (one_div_pos.2 hγ)) hroot.2.2).2 ⟨h1, h2⟩
  obtain ⟨hB, hpU, hνp, hst, -, hder⟩ := hbr l H0 E γ V ρ p (rootField' H0 E γ p) hH hγ hV hβV
    hroot hinv hcap hρ0 le_rfl
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < c * V ^ (-18 : ℝ) * ρ}
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ :=
    fun q => (baseStep H0 E γ ρ q (rootField' H0 E γ p)).getD 0
  obtain ⟨hP, -⟩ := be_prim hH hγ hV hβV hroot hcap hρV hCd hA hB
    (fun q hq => by
      have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < R := hq
      linarith [norm_nonneg (q.1 - p.1)])
    (fun q hq => (hst q hq).2) hder
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < δ} with hW
  have hWo : IsOpen W := (be_W p δ).1
  have hWU : W ⊆ U := fun q hq => lt_of_lt_of_le hq hδR'
  have hkey : ∀ q ∈ W, ν q = rootField' H0 E γ q := by
    intro q hq
    have hqU : q ∈ U := hWU hq
    have hobs : ∀ q', (fun q => analyticQ (Anderson2D.Stage.baseData H0 E γ 1 q (ν q)).G
        (Anderson2D.Stage.baseData H0 E γ 1 q (ν q)).β) q' = analyticQ (baseBranch_G H0 E γ ν q')
        (remVar γ q'.2) := fun q' => by
      simp [Anderson2D.Stage.baseData, baseBranch_G]
    have hent : ∀ a b, ‖(analyticQ (baseBranch_G H0 E γ ν q) (remVar γ q.2) -
        analyticQ (baseBranch_G H0 E γ ν p) (remVar γ p.2)) a b‖ ≤ 64 * T ^ 3 * δ := fun a b => by
      have h1 := cpp_cap_incr hP.isOpen (be_W p _).2.1 (be_obs_Q hP one_pos a b) hpU hqU
      have e1 := congrFun (congrFun (hobs q) a) b
      have e2 := congrFun (congrFun (hobs p) a) b
      simp only at e1 e2
      rw [e1, e2] at h1
      rw [Matrix.sub_apply]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (((be_W p 0).2.2 q).trans (le_of_lt hq)) (by positivity))
    have hD := cpp_op_entry hent
    have hGp : baseBranch_G H0 E γ ν p = stateG' H0 E γ p := by
      rw [baseBranch_G, hνp, stateG']
    rw [hGp] at hD
    have hsm : (l : ℝ) ^ 2 * (64 * T ^ 3 * δ) ≤ 1 / 4 := by
      have h1 : 64 * T ^ 3 * δ ≤ R / 8 := by linarith
      have h2 : R ≤ V⁻¹ := by
        calc R = ρ * (c * V ^ (-18 : ℝ)) := by rw [hR]
          _ ≤ V⁻¹ * 1 := mul_le_mul hρV (hρV.trans hVi) hρ0.le (by positivity)
          _ = V⁻¹ := mul_one _
      calc (l : ℝ) ^ 2 * (64 * T ^ 3 * δ) ≤ V * (V⁻¹ / 8) :=
            mul_le_mul hV (h1.trans (by linarith)) (by positivity) hV0.le
        _ ≤ 1 / 4 := by rw [← mul_div_assoc, mul_inv_cancel₀ hV0.ne']; norm_num
    have hgap : OpNormLe (analyticQ (baseBranch_G H0 E γ ν q) (remVar γ q.2)) (1 / 2) := by
      open scoped Matrix.Norms.L2Operator in
      rw [lateSmoothSteps_opNormLe_iff (by norm_num)] at hQ ⊢
      rw [lateSmoothSteps_opNormLe_iff (by positivity)] at hD
      have e : analyticQ (baseBranch_G H0 E γ ν q) (remVar γ q.2) =
          analyticQ (stateG' H0 E γ p) (remVar γ p.2) +
          (analyticQ (baseBranch_G H0 E γ ν q) (remVar γ q.2) -
            analyticQ (stateG' H0 E γ p) (remVar γ p.2)) := by abel
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    exact (rootField_eq' hH (q := 1 / 2) ⟨hP.root q hqU, by norm_num, by norm_num, hgap⟩ hγ).2.symm
  refine ⟨hWo, hP.one_le, hP.one_le_T, hP.sq_le, fun q hq => ?_, fun q hq => ?_,
    fun q hq => hP.beta_lo q (hWU hq), cpp_cap_congr hWo hWU hP.cap_beta fun _ _ => rfl,
    fun x => cpp_cap_congr hWo hWU (hP.cap_nu x) fun q hq => congrFun (hkey q hq) x,
    fun a b => cpp_cap_congr hWo hWU (hP.cap_G a b) fun q hq => ?_⟩
  · rw [← hkey q hq]; exact hP.root q (hWU hq)
  · rw [← hkey q hq]; exact hP.field q (hWU hq)
  · rw [baseBranch_G, baseBranch_G, hkey q hq]

/-- Powers absorb constants. -/
private theorem cpp_pow_abs (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ V : ℝ in atTop, C * V ^ a ≤ V ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop C,
    eventually_gt_atTop (0 : ℝ)] with V h1 hV
  calc C * V ^ a ≤ V ^ (b - a) * V ^ a := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = V ^ b := by rw [← Real.rpow_add hV]; congr 1; ring

/-- The passive field of a window is `C³` on a ball of polynomial radius around every state with
the node conditions, with polynomial caps. -/
private theorem cpp_field_ball {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A) (L₂ : ℝ) (hL₂ : 1 ≤ L₂) :
    ∀ᶠ V : ℝ in atTop, ∀ (l : ℕ) [NeZero l], V = (l : ℝ) ^ 2 →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (di : RespData l)
      (φ : Site l → ℝ) (r v δ : ℝ), RealSym H0 → 0 < γ → 0 < Y → Y ≤ V →
      (remVar γ p.2)⁻¹ ≤ V → p ∈ rootDomain' H0 E γ →
      OpNormLe (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) (1 / 4) →
      FieldCap (stateData' H0 E γ p) V →
      let d := Anderson2D.Stage.conjPassiveProb_state H0 E γ Y p
      V⁻¹ ≤ d.β → (∀ x, 1 / 2 ≤ d.y x) → 0 < di.β → di.β ≤ V →
      (∀ x, 0 < di.y x ∧ di.y x ≤ 3) → 0 ≤ v → v ≤ V ^ 4 → 0 ≤ δ → L₂ * δ ≤ 1 / 8 →
      (∀ x, |di.y x / d.y x - 1| ≤ δ) →
      OpLe (passiveWidth d.β v • conjPassiveCol_T (realL d) φ r (passiveWidth d.β v)) L₂ →
      ∃ B : Set ((Site l → ℝ) × ℝ), IsOpen B ∧ Convex ℝ B ∧
        (∀ q : (Site l → ℝ) × ℝ, ‖q.1 - p.1‖ ≤ V ^ (-conjPassiveProb_AF A) →
          |q.2 - p.2| ≤ V ^ (-conjPassiveProb_AF A) → q ∈ B) ∧
        ∀ u u', branchStep_cap B
          (fun q => dil (conjPassiveDil_Z di (Anderson2D.Stage.conjPassiveProb_state H0 E γ Y q) φ
              r v) u u')
          (V ^ (conjPassiveProb_AF A - 1)) := by
  filter_upwards [cpp_pow_abs (9 * (Cd + 16) ^ 2) (show 2 * A + 5 < 2 * A + 6 by linarith),
    cpp_pow_abs (8 * L₂) (show 1 < 2 * A + 6 by linarith),
    cpp_pow_abs (512 * (Cd + 16) ^ 3 / (3 / 4000) ^ 2)
      (show -(4 * A + 50) + 3 * (A + 2) < -36 by linarith),
    cpp_pow_abs 1536 (show 4 + 15 * (2 * A + 6) < conjPassiveProb_AF A - 1 by
      unfold conjPassiveProb_AF; linarith), eventually_ge_atTop (3 : ℝ)] with V e1 e2 e3 e4 hV3
  intro l _ hVl H0 E γ Y p di φ r v δ hH hγ hY hYV hβV hp hQ hcap d hβ hy hβi hβiV hyi hv hvV hδ hδL
    hyy hO
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  set T := (Cd + 16) * V ^ (A + 2) with hT
  set T₁ := V ^ (2 * A + 6) with hT₁
  set δB := V ^ (-(4 * A + 50)) with hδB
  have hT1 : 1 ≤ T := by
    have h1 : 1 ≤ V ^ (A + 2) := Real.one_le_rpow hV1 (by linarith)
    nlinarith
  have hδB0 : 0 < δB := by positivity
  have hT3 : ((Cd + 16) * V ^ (A + 2)) ^ 3 = (Cd + 16) ^ 3 * V ^ (3 * (A + 2)) := by
    rw [mul_pow, ← Real.rpow_natCast (V ^ (A + 2)), ← Real.rpow_mul hV0.le]
    congr 2; push_cast; ring
  have hT2 : T ^ 2 = (Cd + 16) ^ 2 * V ^ (2 * A + 4) := by
    rw [hT, mul_pow, ← Real.rpow_natCast (V ^ (A + 2)), ← Real.rpow_mul hV0.le]
    congr 2; push_cast; ring
  have hP := cpp_branch (δ := δB) hCd hA hbr hH hγ hVl.ge hβV hp hQ hcap hδB0 (by
    rw [hT3]
    have h : δB * (512 * ((Cd + 16) ^ 3 * V ^ (3 * (A + 2)))) = (3 / 4000) ^ 2 *
        (512 * (Cd + 16) ^ 3 / (3 / 4000) ^ 2 * V ^ (-(4 * A + 50) + 3 * (A + 2))) := by
      rw [Real.rpow_add hV0, ← hδB]; field_simp
    rw [h]
    exact mul_le_mul_of_nonneg_left e3 (by norm_num))
  set B : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < δB} with hB
  have hpB : p ∈ B := by change ‖p.1 - p.1‖ + |p.2 - p.2| < δB; simpa using hδB0
  have hdβ0 : 0 < d.β := lt_of_lt_of_le (by positivity) hβ
  have hωβ : passiveWidth di.β v * di.β = di.β + v := by
    rw [passiveWidth]; field_simp
  have hV4 : V ≤ V ^ 4 := le_self_pow₀ hV1 (by norm_num)
  have key := conjPassiveDil_caps (Q := 6 * V ^ 4) (Lb := 2 * V) (T₁ := T₁) (R := δB) hH hγ hY hP
    (be_W p δB).1 (be_W p δB).2.1 (le_refl B) hpB (fun x => (hyi x).1) hv φ r hδ hL₂ hδL hyy hO
    (fun x => by
      have h1 : V⁻¹ * (1 / 2) ≤ d.β * d.y x := mul_le_mul hβ (hy x) (by norm_num) hdβ0.le
      calc (1 : ℝ) = 2 * V * (V⁻¹ * (1 / 2)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity))
    (fun x z => by
      have hω : 0 ≤ passiveWidth di.β v := by
        rw [passiveWidth]; have : 0 ≤ v / di.β := by positivity
        linarith
      refine ⟨by positivity, ?_⟩
      have h1 : ∀ x, √(di.β * di.y x) ≤ √(di.β * 3) := fun x =>
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hyi x).2 hβi.le)
      calc _ ≤ passiveWidth di.β v * (√(di.β * 3) * √(di.β * 3)) := by
            gcongr
            · exact (hyi x).2
            · exact (hyi z).2
        _ = 3 * (passiveWidth di.β v * di.β) := by
            rw [Real.mul_self_sqrt (by positivity)]; ring
        _ ≤ _ := by rw [hωβ]; linarith)
    (Real.one_le_rpow hV1 (by linarith))
    (by
      refine le_trans ?_ e1
      calc Y * (1 + 8 * T ^ 2) ≤ V * (9 * T ^ 2) := by
            refine mul_le_mul hYV ?_ (by positivity) hV0.le
            nlinarith [one_le_pow₀ (n := 2) hT1]
        _ = _ := by
          rw [hT2, show 2 * A + 5 = 1 + (2 * A + 4) by ring, Real.rpow_add hV0 1, Real.rpow_one]
          ring)
    (by refine le_trans (le_of_eq ?_) e2; rw [Real.rpow_one]; ring)
    (fun q hq => ((be_W p 0).2.2 q).trans (le_of_lt hq))
    (by
      rw [hδB, hT₁, ← Real.rpow_natCast (V ^ (2 * A + 6)), ← Real.rpow_mul hV0.le,
        ← Real.rpow_add hV0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hV1 (by push_cast; linarith))
  refine ⟨B, (be_W p δB).1, (be_W p δB).2.1, fun q h1 h2 => ?_, fun u u' =>
    be_cap_mono (key u u') ?_⟩
  · have h3 : V ^ (-conjPassiveProb_AF A) ≤ V⁻¹ * δB := by
      rw [hδB, ← Real.rpow_neg_one, ← Real.rpow_add hV0]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by unfold conjPassiveProb_AF; linarith)
    have h4 : V⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hV3
    change ‖q.1 - p.1‖ + |q.2 - p.2| < δB
    nlinarith
  · refine le_trans (le_of_eq ?_) e4
    rw [hT₁, ← Real.rpow_natCast (V ^ (2 * A + 6)), ← Real.rpow_mul hV0.le, Real.rpow_add hV0]
    have : V ^ (4 : ℝ) = V ^ 4 := by exact_mod_cast Real.rpow_natCast V 4
    rw [this]
    push_cast
    rw [mul_comm (15 : ℝ)]
    ring

private theorem cpp_dom_root {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) := by
  obtain ⟨ν, q, hν⟩ := id hp
  rw [(rootField_eq' hH hν hγ).2]; exact hν.1

private theorem cpp_dom_state {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E 𝔪 γ Y : ℝ}
    (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hY : 0 < Y) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    RootState (conjPassiveProb_state H0 E 𝔪 γ Y p) ∧
      ∀ x, 0 < (conjPassiveProb_state H0 E 𝔪 γ Y p).y x := by
  have hr := cpp_dom_root hH hγ hp
  have h : RootState (Anderson2D.Stage.conjPassiveProb_state H0 E γ Y p) :=
    (conjPassiveDil_root (Y := Y) (ν := rootField' H0 E γ) (q := p) hH hγ hY hr).1
  refine ⟨cpp_rootState_congr h ?_ ?_ ?_ ?_, fun x => ?_⟩
  · rw [cpp_state_m]; positivity
  · rw [cpp_state_β, cpp_lib_β]
  · rw [cpp_state_ν, cpp_lib_ν]
  · rw [cpp_state_G, cpp_lib_G]
  · rw [RespData.y, cpp_state_ν]
    change 0 < (rootField' H0 E γ p x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hr.2.2 x) hY

/-- The sizes of the frame for large `𝔪`. -/
private theorem cpp_sizes (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ᶠ 𝔪 : ℝ in atTop, 2 ≤ 𝔪 ∧ 60 * Real.log 𝔪 ≤ 𝔪 ∧ ∀ γ : ℝ, 0 < γ → γ * 𝔪 ≤ 1 →
      ∀ l : ℕ, 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → ∀ Y s : ℝ, c₀ ≤ Y →
      Y ≤ C₀ * (2 + Real.log 𝔪) → 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
      Y ≤ 𝔪 ∧ (remVar γ s)⁻¹ ≤ (l : ℝ) ^ 2 ∧
        2 * ((l : ℝ) ^ 2)⁻¹ ≤ Y ^ 2 * remVar γ s ∧ Y ^ 2 * remVar γ s ≤ 𝔪 := by
  have hl : ∀ᶠ 𝔪 : ℝ in atTop, (60 + |C₀|) * Real.log 𝔪 ≤ 𝔪 / 2 := by
    have h1 := (Real.isLittleO_log_id_atTop).bound (c := (2 * (60 + |C₀|))⁻¹) (by positivity)
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with N hN hN1
    rw [Real.norm_of_nonneg (Real.log_nonneg hN1), id, Real.norm_of_nonneg (by linarith),
      inv_mul_eq_div, le_div_iff₀ (by positivity)] at hN
    linarith
  filter_upwards [hl, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (4 * |C₀|),
    eventually_ge_atTop (2 / c₀ ^ 2)] with 𝔪 h1 h2 h3 h4
  have h0 : 0 < 𝔪 := by linarith
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have hC := abs_nonneg C₀
  refine ⟨h2, by nlinarith, fun γ hγ hγ𝔪 l hl63 Y s hY1 hY2 hs0 hs1 => ?_⟩
  have hYm : Y ≤ 𝔪 := by
    have : C₀ * (2 + Real.log 𝔪) ≤ |C₀| * (2 + Real.log 𝔪) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    nlinarith
  have hexp : (𝔪 ^ 60)⁻¹ ≤ Real.exp (-s) := by
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.2 hs1).trans (le_of_eq ?_))
    rw [show (60 : ℝ) * Real.log 𝔪 = ((60 : ℕ) : ℝ) * Real.log 𝔪 by norm_num, Real.exp_natCast_mul,
      Real.exp_log h0]
  have hL : 0 < (l : ℝ) ^ 2 := pos_of_mul_pos_right
    (lt_of_lt_of_le (pow_pos h0 63) hl63) hγ.le
  have hr1 : 𝔪 ^ 3 * ((l : ℝ) ^ 2)⁻¹ ≤ remVar γ s := by
    calc 𝔪 ^ 3 * ((l : ℝ) ^ 2)⁻¹ = (𝔪 ^ 63 / (l : ℝ) ^ 2) * (𝔪 ^ 60)⁻¹ := by field_simp
      _ ≤ γ * (𝔪 ^ 60)⁻¹ :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).2 hl63) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp hγ.le
  have hr2 : remVar γ s ≤ γ :=
    mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (by linarith))
  have hr0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hY0 : 0 < Y := hc₀.trans_le hY1
  have h𝔪3 : 1 ≤ 𝔪 ^ 3 := one_le_pow₀ (by linarith)
  refine ⟨hYm, ?_, ?_, ?_⟩
  · have h5 : ((l : ℝ) ^ 2)⁻¹ ≤ remVar γ s :=
      (le_mul_of_one_le_left (by positivity) h𝔪3).trans hr1
    exact (inv_le_comm₀ hL hr0).1 h5
  · have h5 : 2 ≤ c₀ ^ 2 * 𝔪 ^ 3 := by
      rw [div_le_iff₀ (by positivity)] at h4
      have : 𝔪 ≤ 𝔪 ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith [sq_nonneg c₀]
    calc 2 * ((l : ℝ) ^ 2)⁻¹ ≤ c₀ ^ 2 * 𝔪 ^ 3 * ((l : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = c₀ ^ 2 * (𝔪 ^ 3 * ((l : ℝ) ^ 2)⁻¹) := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hc₀.le hY1 2) hr1 (by positivity) (by positivity)
  · have h6 : γ ≤ 1 / 𝔪 := (le_div_iff₀ h0).2 hγ𝔪
    calc _ ≤ 𝔪 ^ 2 * (1 / 𝔪) := mul_le_mul (pow_le_pow_left₀ hY0.le hYm 2) (hr2.trans h6) hr0.le
          (by positivity)
      _ = 𝔪 := by field_simp

/-- A lower bound on `𝔟` for large `𝔪`. -/
private theorem cpp_b_large (Ab 𝔟₀ : ℝ) (hAb : 1 ≤ Ab) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 𝔟₀ ≤ 𝔟 := by
  filter_upwards [eventually_ge_atTop (max 1 𝔟₀ ^ Ab)] with 𝔪 h 𝔟 h𝔟 h1
  exact (le_max_right _ _).trans ((Real.rpow_le_rpow_iff (by positivity) h𝔟.le
    (by linarith : (0 : ℝ) < Ab)).1 (h.trans h1))

/-- What a state with the node conditions gives: the hypotheses of the trace gate of §18.2
[inw:12.2], at the variance `1/𝔪` and the shifted time, and of the regularity of the field. -/
private theorem cpp_node_facts {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A) (c₀ C₀ Ab B₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) : ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 →
    0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E Cp s : ℝ) (Z : Site l → ℝ), RealSym H0 → 1 ≤ Cp →
      0 ≤ s → s ≤ 60 * Real.log 𝔪 → (Z, s) ∈ rootDomain' H0 E γ →
      let d := conjPassiveProb_state H0 E 𝔪 γ m.im (Z, s)
      ConjPassiveProb_Node m (𝔟 ^ (-(dExp / 12))) Cp d →
      (∃ U, BranchState' H0 E (1 / 𝔪) m.im (Ab * (2 * B₀ + 64)) (4 / 3) 𝔟
        (fun q => rootField' H0 E γ (q.1, q.2 - Real.log (1 / (𝔪 * γ)))) U
        (Z, s + Real.log (1 / (𝔪 * γ)))) ∧
      (∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4) ∧ PassiveDiagLine d (2 * Cp) ∧
      OpNormLe (analyticQ (stateG' H0 E γ (Z, s)) (remVar γ s)) (1 / 4) ∧
      FieldCap (stateData' H0 E γ (Z, s)) ((l : ℝ) ^ 2) := by
  filter_upwards [passDiagData_nodePt c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀, eventually_ge_atTop (2 : ℝ),
    cpp_b_large Ab 2 hAb] with 𝔪 hnode h2 hbl
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl63 hlB m hYlo hYhi hre H0 E Cp s Z hH hCp hs0 hs1 hdom d
    hN
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ' : 0 < 1 / 𝔪 := by positivity
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have h𝔟1 : 1 < 𝔟 := by linarith [hbl 𝔟 h𝔟0 h𝔪𝔟]
  obtain ⟨hν, hQ, hJ, hpass⟩ := hN
  have hroot := cpp_dom_root hH hγ hdom
  obtain ⟨hRS, hy0⟩ := cpp_dom_state (𝔪 := 𝔪) (Y := m.im) hH h𝔪0 hγ hY hdom
  have hline := passDiagNode_line_of_nat d hRS hpass
  have hQ' := hQ
  rw [cpp_Q_scale H0 E 𝔪 γ hY] at hQ'
  have hinv : InvBound d (4 / 3) := by
    obtain ⟨h1, h2⟩ := stp_invCap hQ
    exact (invBound_iff_opNormLe _ (4 / 3) (div_pos hRS.1 hRS.2.1) hy0).2 ⟨h1, h2⟩
  have hd : d = baseData H0 E 𝔪 γ m.im (Z, s) (rootField' H0 E γ (Z, s)) :=
    cpp_state_eq H0 E 𝔪 γ m.im (Z, s)
  have hPt := hnode γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre H0 E 19 (2 * Cp)
    (𝔟 ^ (-(dExp / 12))) s Z (rootField' H0 E γ (Z, s)) hH le_rfl hs0 hs1 hroot (hd ▸ hν)
    (hd ▸ hQ) (hd ▸ hJ) (Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by norm_num [dExp]))
    (by linarith) (hd ▸ hline)
  set τ := Real.log (1 / (𝔪 * γ)) with hτ
  have hrv : ∀ t, remVar γ t = remVar (1 / 𝔪) (t + τ) := fun t =>
    (remVar_shift h𝔪0 hγ hγ𝔪 t).2
  have hcap : FieldCap (stateData' H0 E γ (Z, s)) ((l : ℝ) ^ 2) := fun a => by
    have h := hPt.cap a
    have e : (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => rootField' H0 E γ (Z, s))
        (Z, s + τ)).ν = (stateData' H0 E γ (Z, s)).ν := by
      simp only [branchData', stateData']
    unfold RespData.y at h ⊢
    rw [e] at h
    exact h
  have hβV : (remVar γ s)⁻¹ ≤ (l : ℝ) ^ 2 := by
    rw [hrv]; exact hPt.beta_le
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    exact one_le_pow₀ this
  have hP := cpp_branch (δ := (3 / 4000) ^ 2 * ((l : ℝ) ^ 2) ^ (-36 : ℝ) /
      (512 * ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ^ 3)) hCd hA hbr hH hγ le_rfl (p := (Z, s))
      hβV hdom hQ' hcap (by positivity) (le_of_eq (div_mul_cancel₀ _ (by positivity)))
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - (Z, s).1‖ + |q.2 - (Z, s).2| <
    (3 / 4000) ^ 2 * ((l : ℝ) ^ 2) ^ (-36 : ℝ) /
      (512 * ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ^ 3)} with hW
  set F : (Site l → ℝ) × ℝ → (Site l → ℝ) × ℝ := fun q => (q.1, q.2 - τ) with hF
  have hFc : ContDiff ℝ 3 F := contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  refine ⟨⟨F ⁻¹' W, hH, hγ', hY, h𝔟1, ⟨hP.isOpen.preimage hFc.continuous, ?_, fun q hq => ?_⟩,
    ?_, ?_, ?_⟩, fun x => ?_, hline, hQ', hcap⟩
  · exact ((contDiffOn_pi.2 fun x => (hP.cap_nu x).2.1).comp
      hFc.contDiffOn (Set.mapsTo_preimage F W))
  · have h := hP.root (F q) hq
    have e : remVar γ (F q).2 = remVar (1 / 𝔪) q.2 := by
      rw [hrv]; simp only [hF, sub_add_cancel]
    rw [e] at h
    exact h
  · have e : F (Z, s + τ) = (Z, s) := by simp only [hF, add_sub_cancel_right]
    rw [Set.mem_preimage, e, hW]
    simp only [Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    positivity
  · rw [cpp_state_shift h𝔪0 hγ (Z, s)]
    exact hinv
  · rw [cpp_state_shift h𝔪0 hγ (Z, s), cpp_state_eq, baseData_shift h𝔪0 hγ]
    exact hPt.size
  · have h1 := (Complex.abs_im_le_norm _).trans (hν x)
    rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne'] at h1
    have h2 := abs_le.1 h1
    unfold RespData.y
    constructor <;> linarith

private theorem cpp_opLe_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : OpLe M s) : OpLe M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem cpp_cols_mono {K1 Cs σ σ' : ℝ} {w : Site l → ℝ}
    {Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hCs : 0 ≤ Cs) (hσ : σ ≤ σ')
    (h : PairCols K1 Cs σ w Z) : PairCols K1 Cs σ' w Z := by
  have h1 := mul_le_mul_of_nonneg_left hσ hCs
  exact ⟨h.1, fun v => (h.2.1 v).trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)),
    fun u => (h.2.2 u).trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))⟩

/-- The measurability in the potential of the root state at a fixed base and time. -/
private theorem cpp_state_meas {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (E 𝔪 Y : ℝ)
    {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    (Measurable fun Z : Site l → ℝ => (conjPassiveProb_state H0 E 𝔪 γ Y (Z, s)).G) ∧
      Measurable fun Z : Site l → ℝ => (conjPassiveProb_state H0 E 𝔪 γ Y (Z, s)).ν := by
  obtain ⟨-, h1, h2⟩ := rootField_smooth' (l := l) E γ hγ
  have hm : Measurable fun Z : Site l → ℝ =>
      ((⟨H0, hH⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((Z, s) : (Site l → ℝ) × ℝ)) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  simp only [cpp_state_G, cpp_state_ν]
  constructor
  · exact (h2.comp hm).const_smul (((Y⁻¹ : ℝ) : ℂ))
  · exact Measurable.of_eval fun x =>
      ((measurable_pi_apply x).comp (h1.comp hm)).div_const _

/-- Inverses of measurable complex matrices are measurable. -/
private theorem cpp_minv {α κ : Type*} [Fintype κ] [DecidableEq κ] {mα : MeasurableSpace α}
    {A : α → Matrix κ κ ℂ} (hA : Measurable A) : Measurable fun x => (A x)⁻¹ := by
  have e : (fun x => (A x)⁻¹) = fun x => ((A x).det)⁻¹ • (A x).adjugate := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  have h1 : Measurable fun x => ((A x).det)⁻¹ :=
    (continuous_id.matrix_det.measurable.comp hA).inv
  have h2 : Measurable fun x => (A x).adjugate :=
    (continuous_id.matrix_adjugate.measurable.comp hA)
  exact (continuous_fst.smul continuous_snd).measurable.comp (h1.prodMk h2)

/-- The passive field is a Borel function of the absorption of the window start and of the
resolvent. -/
private theorem cpp_Z_meas {α : Type*} {mα : MeasurableSpace α} {di d : α → RespData l} {β : ℝ}
    (hβ : ∀ a, (di a).β = β) (hdi : ∀ x, Measurable fun a => (di a).y x)
    (hG : Measurable fun a => (d a).G) (φ : Site l → ℝ) (r v : ℝ) :
    Measurable fun a => conjPassiveDil_Z (di a) (d a) φ r v := by
  have hG' : Measurable fun a => conjPassiveDil_G (d a) v (di a).y := by
    unfold conjPassiveDil_G
    refine cpp_minv (stp_meas_matrix.2 fun x z => ?_)
    simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    refine (stp_meas_matrix.1 (cpp_minv hG) x z).sub (Measurable.const_mul ?_ _)
    split_ifs
    · exact Complex.measurable_ofReal.comp (hdi x)
    · exact measurable_const
  refine stp_meas_matrix.2 fun x z => ?_
  simp only [conjPassiveDil_Z, conjPassiveDil_T, mul_diagonal, diagonal_mul, hβ]
  exact ((Complex.measurable_ofReal.comp (((((hdi x).const_mul β).sqrt).const_mul _).const_mul
    _)).mul (stp_meas_matrix.1 hG' x z)).mul (Complex.measurable_ofReal.comp
      ((((hdi z).const_mul β).sqrt).div_const _))

omit [NeZero l] in
private theorem cpp_dil_meas {α : Type*} {mα : MeasurableSpace α}
    {T : α → Matrix (Site l) (Site l) ℂ} (hT : Measurable T) : Measurable fun a => dil (T a) := by
  have h := stp_meas_matrix.1 hT
  refine measurable_pi_iff.2 fun u => measurable_pi_iff.2 fun u' => ?_
  rcases u with x | x <;> rcases u' with z | z
  · exact measurable_const
  · exact h x z
  · exact continuous_star.measurable.comp (h z x)
  · exact measurable_const

section

variable {α : Type*} {mα : MeasurableSpace α}

private theorem cpp_opLe_closed (t : ℝ) :
    IsClosed {M : Matrix (Site l) (Site l) ℂ | OpLe M t} := by
  have : {M : Matrix (Site l) (Site l) ℂ | OpLe M t} =
      ⋂ x, {M | ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
    ext M; simp [OpLe]
  rw [this]
  refine isClosed_iInter fun x => isClosed_le (continuous_finsetSum _ fun a _ => ?_)
    continuous_const
  exact ((continuous_apply a).comp (continuous_id.matrix_mulVec continuous_const)).norm.pow 2

/-- A family of inequalities that is continuous in a separable parameter is measurable. -/
private theorem cpp_forall_meas {X : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] {f g : α → X → ℝ} (hf : ∀ x, Measurable fun a => f a x)
    (hg : ∀ x, Measurable fun a => g a x) (hf' : ∀ a, Continuous (f a))
    (hg' : ∀ a, Continuous (g a)) : Measurable fun a => ∀ x, f a x ≤ g a x := by
  have e : (fun a => ∀ x, f a x ≤ g a x) = fun a => ∀ n : ℕ,
      f a (TopologicalSpace.denseSeq X n) ≤ g a (TopologicalSpace.denseSeq X n) := by
    funext a
    refine propext ⟨fun h n => h _, fun h x => ?_⟩
    exact isClosed_property (TopologicalSpace.denseRange_denseSeq X)
      (isClosed_le (hf' a) (hg' a)) h x
  rw [e]
  exact Measurable.forall fun n => measurableSet_setOfPred.1 (measurableSet_le (hf _) (hg _))

private theorem cpp_wNorm_cont (c : Site l → ℝ) : Continuous (wNorm 4 c) := by
  unfold wNorm
  refine (continuous_finsetSum _ fun a _ => ?_).rpow_const fun _ => Or.inr (by norm_num)
  exact continuous_const.mul ((continuous_apply a).norm.rpow_const fun _ => Or.inr (by norm_num))

private theorem cpp_wNorm_meas {c : α → Site l → ℝ} {x : α → Site l → ℂ}
    (hc : ∀ a, Measurable fun t => c t a) (hx : ∀ a, Measurable fun t => x t a) :
    Measurable fun t => wNorm 4 (c t) (x t) := by
  unfold wNorm
  refine (Finset.measurable_sum _ fun a _ => ?_).pow_const _
  exact ((hc a).pow_const _).mul ((hx a).norm.pow_const _)

variable {di d : α → RespData l} {mm β : ℝ}

private theorem cpp_y_meas (hν : Measurable fun a => (d a).ν) (x : Site l) :
    Measurable fun a => (d a).y x :=
  Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)

private theorem cpp_mass_meas (hm : ∀ a, (d a).m = mm) (hβ : ∀ a, (d a).β = β)
    (hν : Measurable fun a => (d a).ν) (x : Site l) : Measurable fun a => (d a).mass x := by
  simp only [RespData.mass, RespData.h, hm, hβ]
  exact ((cpp_y_meas hν x).pow_const 2).const_mul _

private theorem cpp_C_meas (hβ : ∀ a, (d a).β = β) (hG : Measurable fun a => (d a).G)
    (hν : Measurable fun a => (d a).ν) : Measurable fun a => (d a).C := by
  refine stp_meas_matrix.2 fun a b => ?_
  simp only [RespData.C, of_apply, hβ]
  exact ((((Complex.measurable_ofReal.comp (cpp_y_meas hν a).sqrt)).const_mul _).mul
    (stp_meas_matrix.1 hG a b)).mul (Complex.measurable_ofReal.comp (cpp_y_meas hν b).sqrt)

private theorem cpp_T_meas (hβ : ∀ a, (d a).β = β) (hG : Measurable fun a => (d a).G)
    (hν : Measurable fun a => (d a).ν) (φ : Site l → ℝ) (r w : ℝ) :
    Measurable fun a => conjPassiveCol_T (realL (d a)) φ r w := by
  have hC := stp_meas_matrix.1 (cpp_minv (cpp_C_meas hβ hG hν))
  have hI : Measurable fun a => Cw (realL (d a)) w := by
    unfold Cw
    refine cpp_minv (stp_meas_matrix.2 fun x z => ?_)
    simp only [Matrix.sub_apply, Matrix.map_apply, realL, of_apply]
    exact (Complex.measurable_ofReal.comp (Complex.measurable_re.comp (hC x z))).sub_const _
  refine stp_meas_matrix.2 fun x z => ?_
  simp only [conjPassiveCol_T, Wz, mul_diagonal, diagonal_mul]
  exact ((stp_meas_matrix.1 hI x z).const_mul _).mul_const _

private theorem cpp_opLe_meas {M : α → Matrix (Site l) (Site l) ℂ} (hM : Measurable M) (t : ℝ) :
    Measurable fun a => OpLe (M a) t :=
  measurableSet_setOfPred.1 (hM (cpp_opLe_closed t).measurableSet)

/-- The provisional bounds of the passive conjugation (§18.2 [inw:12.2]) are a Borel condition. -/
private theorem cpp_caps_meas (hm : ∀ a, (d a).m = mm) (hβ : ∀ a, (d a).β = β)
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν) (φ : Site l → ℝ)
    (r v L₂ κ σ : ℝ) : Measurable fun a => ConjPassiveDil_Caps (d a) φ r v L₂ κ σ := by
  have hT := cpp_T_meas hβ hG hν φ r (passiveWidth β v)
  have hTe := stp_meas_matrix.1 hT
  have hmass := cpp_mass_meas hm hβ hν
  set ω := passiveWidth β v with hω
  have e : (fun a => ConjPassiveDil_Caps (d a) φ r v L₂ κ σ) = fun a =>
      OpLe (ω • conjPassiveCol_T (realL (d a)) φ r ω) L₂ ∧
      (∀ x, ∑ z, ‖conjPassiveCol_T (realL (d a)) φ r ω z x‖ ^ 2 ≤ κ ^ 2 * (mm * (d a).mass x)) ∧
      (∀ u : Site l → ℂ, wNorm 4 (d a).mass (conjPassiveCol_T (realL (d a)) φ r ω *ᵥ u) ≤
        mm ^ (1 / 4 : ℝ) * σ / √ω * √(∑ x, ‖u x‖ ^ 2)) ∧
      ∀ x, wNorm 4 (d a).mass (fun z => conjPassiveCol_T (realL (d a)) φ r ω z x) ≤
        mm ^ (1 / 4 : ℝ) * σ * √(ω * mm * (d a).mass x) := by
    funext a
    simp only [ConjPassiveDil_Caps, hm a, hβ a, hω]
  rw [e]
  have h1 : Measurable fun a => OpLe (ω • conjPassiveCol_T (realL (d a)) φ r ω) L₂ :=
    cpp_opLe_meas (hT.const_smul ω) L₂
  have h2 : ∀ x, Measurable fun a => ∑ z, ‖conjPassiveCol_T (realL (d a)) φ r ω z x‖ ^ 2 :=
    fun x => Finset.measurable_sum _ fun z _ => (hTe z x).norm.pow_const 2
  have h3 : ∀ x, Measurable fun a => κ ^ 2 * (mm * (d a).mass x) :=
    fun x => ((hmass x).const_mul _).const_mul _
  have h4 : ∀ u : Site l → ℂ, Measurable fun a =>
      wNorm 4 (d a).mass (conjPassiveCol_T (realL (d a)) φ r ω *ᵥ u) := fun u => by
    refine cpp_wNorm_meas hmass fun z => ?_
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun b _ => (hTe z b).mul_const _
  have h5 : Continuous fun u : Site l → ℂ => mm ^ (1 / 4 : ℝ) * σ / √ω * √(∑ x, ‖u x‖ ^ 2) :=
    continuous_const.mul (Continuous.sqrt (continuous_finsetSum _ fun b _ =>
      (continuous_apply b).norm.pow 2))
  have h6 : ∀ x, Measurable fun a =>
      wNorm 4 (d a).mass (fun z => conjPassiveCol_T (realL (d a)) φ r ω z x) :=
    fun x => cpp_wNorm_meas hmass fun z => hTe z x
  have h7 : ∀ x, Measurable fun a => mm ^ (1 / 4 : ℝ) * σ * √(ω * mm * (d a).mass x) :=
    fun x => ((hmass x).const_mul _).sqrt.const_mul _
  have h8 := cpp_forall_meas
    (f := fun a (u : Site l → ℂ) =>
      wNorm 4 (d a).mass (conjPassiveCol_T (realL (d a)) φ r ω *ᵥ u))
    (g := fun _ u => mm ^ (1 / 4 : ℝ) * σ / √ω * √(∑ x, ‖u x‖ ^ 2)) h4
    (fun _ => measurable_const) (fun a =>
      (cpp_wNorm_cont (d a).mass).comp (continuous_const.matrix_mulVec continuous_id)) fun _ => h5
  exact h1.and ((Measurable.forall fun x => measurableSet_setOfPred.1 (measurableSet_le (h2 x)
    (h3 x))).and (h8.and (Measurable.forall fun x => measurableSet_setOfPred.1
      (measurableSet_le (h6 x) (h7 x)))))

/-- The node conditions of the passive tests are a Borel condition. -/
private theorem cpp_node_meas (hm : ∀ a, (d a).m = mm) (hβ : ∀ a, (d a).β = β)
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν) (m : ℂ) (η Cp : ℝ) :
    Measurable fun a => ConjPassiveProb_Node m η Cp (d a) := by
  have hC := cpp_C_meas hβ hG hν
  have hCe := stp_meas_matrix.1 hC
  have hmass := cpp_mass_meas hm hβ hν
  have hPC : ∀ w : ℝ, Measurable fun a => passiveC (d a).C w := fun w => by
    unfold passiveC
    refine cpp_minv (stp_meas_matrix.2 fun a b => ?_)
    simp only [Matrix.sub_apply, Matrix.smul_apply]
    exact (stp_meas_matrix.1 (cpp_minv hC) a b).sub_const _
  have hPN : ∀ (w : ℝ) (x : Site l), Measurable fun a => passiveN (d a).C w x x := fun w x => by
    simp only [passiveN, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
      smul_eq_mul]
    exact ((stp_meas_matrix.1 (hPC w) x x).sub
      (continuous_star.measurable.comp (stp_meas_matrix.1 (hPC w) x x))).const_mul _
  have hJ : ∀ a, ((d a).J 0 ≤ η * (d a).m) ↔ ∀ x, ∑ b, (d a).mass b * (d a).D x b ^ 2 ≤
      η * mm := fun a => by
    simp only [RespData.J, mul_zero, pow_zero, mul_one, hm]
    exact ciSup_le_iff (Set.finite_range _).bddAbove
  unfold ConjPassiveProb_Node
  simp only [hJ]
  refine Measurable.and (Measurable.forall fun x => measurableSet_setOfPred.1 (measurableSet_le
    (((measurable_pi_apply x).comp hν).sub_const _).norm measurable_const)) (Measurable.and
    (cpp_opLe_meas (stp_meas_matrix.2 fun x z => ?_) _) (Measurable.and
      (Measurable.forall fun x => measurableSet_setOfPred.1 (measurableSet_le
        (Finset.measurable_sum _ fun b _ => ?_) measurable_const))
      (Measurable.forall fun k => Measurable.imp measurable_const (Measurable.forall fun x =>
        measurableSet_setOfPred.1 (measurableSet_le ?_ measurable_const)))))
  · simp only [analyticQ, of_apply, hβ]
    exact ((stp_meas_matrix.1 hG x z).pow_const 2).const_mul _
  · simp only [RespData.D, hm]
    exact (hmass b).mul ((((hCe x b).norm.pow_const 2).div (((hmass x).const_mul _).mul
      (hmass b))).pow_const 2)
  · simp only [hm]
    exact (Complex.measurable_re.comp (hPN k x)).div ((hmass x).const_mul _)

/-- The window conditions are a Borel condition. -/
private theorem cpp_link_meas (hm : ∀ a, (d a).m = mm) (hβ : ∀ a, (d a).β = β)
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν)
    (hdi : ∀ x, Measurable fun a => (di a).y x) (φ : Site l → ℝ) (r v δ L₂ σ : ℝ) :
    Measurable fun a => ConjPassiveProb_Link (di a) (d a) φ r v δ L₂ σ := by
  have e : (fun a => ConjPassiveProb_Link (di a) (d a) φ r v δ L₂ σ) = fun a =>
      (∀ x, |(di a).y x / (d a).y x - 1| ≤ δ) ∧
        ConjPassiveDil_Caps (d a) φ (1 * r) v L₂ (1 / 4) σ ∧
        ConjPassiveDil_Caps (d a) φ (-1 * r) v L₂ (1 / 4) σ := by
    funext a
    refine propext (and_congr_right fun _ => ⟨fun h => ⟨h 1 (Or.inl rfl), h (-1) (Or.inr rfl)⟩, ?_⟩)
    rintro ⟨h1, h2⟩ e (rfl | rfl)
    exacts [h1, h2]
  rw [e]
  refine Measurable.and (Measurable.forall fun x => measurableSet_setOfPred.1 (measurableSet_le
    ?_ measurable_const)) ((cpp_caps_meas hm hβ hG hν φ _ v L₂ _ σ).and
      (cpp_caps_meas hm hβ hG hν φ _ v L₂ _ σ))
  exact continuous_abs.measurable.comp (((hdi x).div (cpp_y_meas hν x)).sub_const _)

end

private theorem cpp_w_low {a b y W : ℝ} (ha : 0 < a) (h : 2 * a ≤ b) (hy : 3 / 4 ≤ y)
    (hW : 1 ≤ W) : a ≤ W ^ 2 * (b * y ^ 2) := by
  have h1 : (1 : ℝ) / 2 ≤ y ^ 2 := by nlinarith
  have h2 : a ≤ b * y ^ 2 := by nlinarith
  have h3 : 1 ≤ W ^ 2 := one_le_pow₀ hW
  nlinarith

/-- The node conditions form a Borel set of potentials. -/
private theorem cpp_ok_meas {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E 𝔪 : ℝ) {γ : ℝ} (hγ : 0 < γ) (m : ℂ) (η Cp : ℝ) (di : RespData l) (φ : Site l → ℝ)
    (r v δ L₂ σ s : ℝ) :
    MeasurableSet (conjPassiveProb_ok H0 E 𝔪 γ m η Cp di φ r v δ L₂ σ s) := by
  obtain ⟨hG, hν⟩ := cpp_state_meas hH E 𝔪 m.im hγ s
  have h1 : Measurable fun Z : Site l → ℝ => (Z, s) ∈ rootDomain' H0 E γ :=
    measurableSet_setOfPred.1 (((rootField_smooth' (l := l) E γ hγ).1 H0 hH).1.preimage
      (Continuous.prodMk_left s)).measurableSet
  have h2 := cpp_node_meas (d := fun Z : Site l → ℝ => conjPassiveProb_state H0 E 𝔪 γ m.im (Z, s))
    (mm := 𝔪 / m.im) (β := m.im ^ 2 * remVar γ s) (fun _ => cpp_state_m _ _ _ _ _ _)
    (fun _ => cpp_state_β _ _ _ _ _ _) hG hν m η Cp
  have h3 := cpp_link_meas (d := fun Z : Site l → ℝ => conjPassiveProb_state H0 E 𝔪 γ m.im (Z, s))
    (di := fun _ => di) (mm := 𝔪 / m.im) (β := m.im ^ 2 * remVar γ s)
    (fun _ => cpp_state_m _ _ _ _ _ _) (fun _ => cpp_state_β _ _ _ _ _ _) hG hν
    (fun _ => measurable_const) φ r v δ L₂ σ
  exact measurableSet_setOfPred.2 (h1.and (h2.and h3))

/-- The trace gate of §18.2 [inw:12.2] for the states of the root field: the gate of the variance
`1/𝔪` at the shifted time, read at the variance `γ`. -/
private theorem cpp_gate (a Cp : ℝ) (ha : 0 < a) (hCp : 0 ≤ Cp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ Y 𝔟 : ℝ),
      0 < 𝔪 → 0 < γ → ∀ (Z : Site l → ℝ) (s : ℝ) (U : Set ((Site l → ℝ) × ℝ)),
      BranchState' H0 E (1 / 𝔪) Y a (4 / 3) 𝔟
        (fun q => rootField' H0 E γ (q.1, q.2 - Real.log (1 / (𝔪 * γ)))) U
        (Z, s + Real.log (1 / (𝔪 * γ))) →
      RootState (conjPassiveProb_state H0 E 𝔪 γ Y (Z, s)) →
      (∀ x, 3 / 4 ≤ (conjPassiveProb_state H0 E 𝔪 γ Y (Z, s)).y x ∧
        (conjPassiveProb_state H0 E 𝔪 γ Y (Z, s)).y x ≤ 5 / 4) →
      PassiveDiagLine (conjPassiveProb_state H0 E 𝔪 γ Y (Z, s)) Cp →
      ∀ (di : RespData l) (h δ v : ℝ) (φ : Site l → ℝ) (r L₂ σ : ℝ),
      ConjPassiveDil_Win di (conjPassiveProb_state H0 E 𝔪 γ Y (Z, s)) h δ → 0 ≤ v → 1 ≤ L₂ →
      L₂ * δ ≤ 1 / 8 → 0 ≤ σ →
      (∀ e : ℝ, e = 1 ∨ e = -1 →
        ConjPassiveDil_Caps (conjPassiveProb_state H0 E 𝔪 γ Y (Z, s)) φ (e * r) v L₂ (1 / 4) σ) →
      ∀ (Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
        (B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
        (J : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ),
      (Zf = fun q => dil (conjPassiveDil_Z di (conjPassiveProb_state H0 E 𝔪 γ Y q) φ r v)) →
      B = conjPassiveDil_B di (conjPassiveProb_state H0 E 𝔪 γ Y (Z, s)) v →
      J = conjPassiveDil_J di (conjPassiveProb_state H0 E 𝔪 γ Y (Z, s)) φ r v →
      (Zf (Z, s)).IsHermitian ∧
      (∀ j u u', noiseCoef γ (fun q => Zf q u u') (Z, s) j =
        (Zf (Z, s) * B j * Zf (Z, s)) u u') ∧
      (∀ u u', gen γ (fun q => Zf q u u') (Z, s) = (Zf (Z, s) * J * Zf (Z, s)) u u') ∧
      PairNoise (conjPassiveDil_w di v) ((4 / 3) ^ 2) B ∧
      PairCols 1 16 σ (conjPassiveDil_w di v) (Zf (Z, s)) ∧
      OpLe2 J (C * (1 / Real.sqrt (passiveWidth di.β v) + (1 + Real.log 𝔟) *
        Real.sqrt ((conjPassiveProb_state H0 E 𝔪 γ Y (Z, s)).J 0 /
          (conjPassiveProb_state H0 E 𝔪 γ Y (Z, s)).m))) := by
  obtain ⟨C, hC, hgate⟩ := conjPassiveDil_gate (4 / 3) a Cp (by norm_num) ha hCp
  refine ⟨C, hC, ?_⟩
  intro l _ H0 E 𝔪 γ Y 𝔟 h𝔪 hγ Z s U hBS hR hy hline di h δ v φ r L₂ σ hW hv hL₂ hδL hσ hcaps
    Zf B J hZ hB hJ
  set τ := Real.log (1 / (𝔪 * γ)) with hτ
  set ν' : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => rootField' H0 E γ (q.1, q.2 - τ) with hν'
  have e : ∀ q : (Site l → ℝ) × ℝ,
      Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) Y ν' (q.1, q.2 + τ) =
        conjPassiveProb_state H0 E 𝔪 γ Y q := fun q => cpp_state_shift h𝔪 hγ q
  have ep : Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) Y ν' (Z, s + τ) =
      conjPassiveProb_state H0 E 𝔪 γ Y (Z, s) := e (Z, s)
  have h1 := hgate l H0 E (1 / 𝔪) Y 𝔟 ν' U (Z, s + τ) hBS
  rw [ep] at h1
  have h2 := h1 hR (fun x => ⟨le_trans (by norm_num) (hy x).1, (hy x).2.trans (by norm_num)⟩)
    hline di h δ v φ r L₂ (1 / 4) σ hW hv hL₂ hδL (by norm_num) le_rfl hσ hcaps
  obtain ⟨-, g1, g2, g3, g4, g5, g6⟩ := h2
  set Zf' : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ := fun q =>
    dil (conjPassiveDil_Z di (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) Y ν' q) φ r v) with hZf'
  have hZq : ∀ q, Zf q = Zf' (q.1, q.2 + τ) := fun q => by
    simp only [hZ, hZf', e]
  have hZp : Zf (Z, s) = Zf' (Z, s + τ) := hZq (Z, s)
  have hF : ∀ u u', (fun q => Zf q u u') = fun q => Zf' (q.1, q.2 + τ) u u' := fun u u' =>
    funext fun q => by rw [hZq]
  have hsh := fun u u' => gen_shift h𝔪 hγ (fun q => Zf' q u u') Z s
  refine ⟨?_, fun j u u' => ?_, fun u u' => ?_, ?_, ?_, ?_⟩
  · rw [hZp]; exact g1
  · rw [hF, hZp, hB]
    exact ((hsh u u').2 j).trans (g2 j u u')
  · rw [hF, hZp, hJ]
    exact (hsh u u').1.trans (g3 u u')
  · rw [hB]; exact g4
  · rw [hZp]; exact g5
  · rw [hJ]; exact g6

/-- The window relation of §18.2 [inw:12.2] between two root states of one base. -/
private theorem cpp_win {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E 𝔪 γ Y : ℝ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hY : 0 < Y) {z Z : Site l → ℝ} {s s' δ : ℝ}
    (hz : (z, s) ∈ rootDomain' H0 E γ) (h0 : 0 ≤ s' - s) (h2 : s' - s ≤ 2) (hδ : 0 ≤ δ)
    (hδ8 : δ ≤ 1 / 8) (hL : ∀ x, |(conjPassiveProb_state H0 E 𝔪 γ Y (z, s)).y x /
      (conjPassiveProb_state H0 E 𝔪 γ Y (Z, s')).y x - 1| ≤ δ) :
    ConjPassiveDil_Win (conjPassiveProb_state H0 E 𝔪 γ Y (z, s))
      (conjPassiveProb_state H0 E 𝔪 γ Y (Z, s'))
      (s' - s) δ := by
  obtain ⟨hR, hy⟩ := cpp_dom_state (𝔪 := 𝔪) (Y := Y) hH h𝔪 hγ hY hz
  have e : Y ^ 2 * remVar γ s' = Y ^ 2 * remVar γ s * Real.exp (-(s' - s)) := by
    unfold remVar
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have hm : ∀ q, (conjPassiveProb_state H0 E 𝔪 γ Y q).m = 𝔪 / Y := fun q =>
    cpp_state_m _ _ _ _ _ _
  have hβ : ∀ q, (conjPassiveProb_state H0 E 𝔪 γ Y q).β = Y ^ 2 * remVar γ q.2 := fun q =>
    cpp_state_β _ _ _ _ _ _
  exact ⟨hR.1, hR.2.1, hy, by rw [hβ, hβ]; exact e, by rw [hm, hm], h0, h2, hδ, hδ8, hL⟩

set_option maxHeartbeats 1000000 in -- the window estimate of §18.2 is one declaration
/-- The passive conjugation bound (18.2) [eq:W22] for one window of length at most two, one weight
`e^{rφ}` and one shift `v`, at a fixed base `H₀` and a fixed state `z` at the start of the window.
If the start carries `‖ω_iT_{ω_i}‖ ≤ L_p` with `ω_i ≥ L₃`, then outside probability `2𝔟^{−D}` the
frozen field is at most `5L_pe^{2H₀}` at every node of the window up to and including the first one
that fails the node conditions. `H₀` and `C` come before `L_p`, `L₂`, `L₃`, which only have to
satisfy the insertion bound. The number of grid steps does not enter. -/
private theorem conjPassiveProb_window (c₀ C₀ Ab B₀ Cp : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) :
    ∃ H₀ C : ℝ, 0 < H₀ ∧ 0 < C ∧ ∀ Lp L₂ L₃ D : ℝ, 1 ≤ Lp → 1 ≤ L₂ → 0 < D →
    (∃ 𝔟₀ : ℝ, ∀ 𝔟 : ℝ, 𝔟₀ ≤ 𝔟 → ∀ ω ε : ℝ, L₃ ≤ ω → ε ≤ 𝔟 ^ (-(dExp / 12)) →
      C * (1 / Real.sqrt ω + (1 + Real.log (2 * 𝔟 ^ (1 : ℝ))) * Real.sqrt ε) ≤
        1 / (4 * Lp * Real.exp (2 * H₀))) →
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 →
    𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (Ag : ℝ),
      Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) (i i₁ : ℕ) (z : Site l → ℝ) (φ : Site l → ℝ)
      (r v δ : ℝ), RealSym H0 → i < i₁ → i₁ ≤ n → gridTime g i₁ ≤ 60 * Real.log 𝔪 →
      gridTime g i₁ - gridTime g i ≤ 2 → 0 ≤ v → v ≤ (l : ℝ) ^ 8 → 0 ≤ δ → δ ≤ 1 / 8 →
      L₂ * δ ≤ 1 / 8 → (z, gridTime g i) ∈ rootDomain' H0 E γ →
      let D' := fun Z s => conjPassiveProb_state H0 E 𝔪 γ m.im (Z, s)
      let di := D' z (gridTime g i)
      L₃ ≤ passiveWidth di.β v →
      OpLe (passiveWidth di.β v • conjPassiveCol_T (realL di) φ r (passiveWidth di.β v)) Lp →
      gridMeasure P {ω : GridSpace (Site l) n Ωs | ∃ t, i ≤ t ∧ t ≤ i₁ ∧
        (∀ t', i ≤ t' → t' < t → z + (gridX g γ t' ω - gridX g γ i ω) ∈
          conjPassiveProb_ok H0 E 𝔪 γ m (𝔟 ^ (-(dExp / 12))) Cp di φ r v δ L₂
            (conjPassiveProb_σ 𝔟) (gridTime g t')) ∧
        ¬ OpLe (conjPassiveDil_Z di (D' (z + (gridX g γ t ω - gridX g γ i ω))
          (gridTime g t)) φ r v) (5 * Lp * Real.exp (2 * H₀))} ≤
        ENNReal.ofReal (2 * 𝔟 ^ (-D)) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  have ha : 0 < Ab * (2 * B₀ + 64) := mul_pos (by linarith) (by linarith)
  obtain ⟨C, hC, hgate⟩ := cpp_gate (Ab * (2 * B₀ + 64)) (2 * Cp) ha (by linarith)
  obtain ⟨H₀, hH₀, hbar⟩ := conjPassiveProb_barrier 1 ((4 / 3) ^ 2) one_pos (by norm_num)
  refine ⟨H₀, C, hH₀, hC, fun Lp L₂ L₃ D hLp hL₂ hD hbud => ?_⟩
  obtain ⟨𝔟₀, hbud⟩ := hbud
  have hdE : 0 < dExp := by norm_num [dExp]
  have hdE1 : dExp ≤ 1 := by norm_num [dExp]
  set χ : ℝ := dExp / 10 ^ 8 / 2 with hχ
  have hχ0 : 0 < χ := by positivity
  have hχ1 : χ ≤ 1 := by
    have h1 : dExp / 10 ^ 8 ≤ dExp := div_le_self hdE.le (by norm_num)
    rw [hχ]; linarith
  set AF := conjPassiveProb_AF A with hAF
  have hAF0 : 0 ≤ AF := by rw [hAF, conjPassiveProb_AF]; linarith
  obtain ⟨M0, N0, hbar⟩ := hbar χ Lp 16 (2 * Ab * (B₀ + 1) + 1) D AF hχ0 (by linarith) hD hAF0
  obtain ⟨V0, hV0⟩ := eventually_atTop.1 (cpp_field_ball hCd hA hbr L₂ hL₂)
  have hσev : ∀ᶠ 𝔟 : ℝ in atTop, conjPassiveProb_σ 𝔟 ≤ 𝔟 ^ (-χ) :=
    cpp_pow_abs 2 (by rw [hχ]; linarith [show 0 < dExp / 10 ^ 8 by positivity])
  obtain ⟨𝔟₁, h𝔟₁⟩ := eventually_atTop.1 hσev
  refine ⟨2 * AF + 13, ?_⟩
  filter_upwards [cpp_node_facts hCd hA hbr c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀, cpp_sizes c₀ C₀ hc₀,
    cpp_b_large Ab (max (max 𝔟₀ 𝔟₁) (max M0 2)) hAb, eventually_ge_atTop (max N0 V0)]
    with 𝔪 hfacts hsz hbl hNV
  obtain ⟨h𝔪2, hlog𝔪, hsz⟩ := hsz
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl63 hlB m hYlo hYhi hre n Ωs _ P _ g Ag hAg hmesh H0 E i i₁ z φ
    r v δ hH hi hi₁ hsi hs2 hv hvV hδ hδ8 hδL hz D' di hω hstart
  have h𝔟l := hbl 𝔟 h𝔟0 h𝔪𝔟
  have hb0 : 𝔟₀ ≤ 𝔟 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔟l)
  have hb1 : 𝔟₁ ≤ 𝔟 := (le_max_right _ _).trans ((le_max_left _ _).trans h𝔟l)
  have hbM : M0 ≤ 𝔟 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔟l)
  have hb2 : 2 ≤ 𝔟 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔟l)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ1 : γ ≤ 1 := by nlinarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hl2 : 𝔪 ^ 64 ≤ V := cpp_side h𝔪0.le hγ𝔪 hl63
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl2
  have hV1 : 1 ≤ V := h𝔪1.trans h𝔪V
  have hVp : 0 < V := by linarith
  have h𝔟V : 𝔟 ≤ V := by
    refine h𝔟2.trans (le_trans ?_ hl2)
    have h1 : 2 * 𝔪 ≤ 𝔪 ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right h𝔪2 h𝔪0.le
    have h2 : 𝔪 ^ 2 ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    exact h1.trans h2
  have hti := stb_time_nonneg g i
  -- facts at a node of the window
  have htm : ∀ k, i ≤ k → k < i₁ → 0 ≤ gridTime g k ∧ gridTime g k ≤ 60 * Real.log 𝔪 ∧
      0 ≤ gridTime g k - gridTime g i ∧ gridTime g k - gridTime g i ≤ 2 := fun k h1 h2 => by
    have h3 := stb_time_mono g h1
    have h4 := stb_time_mono g h2.le
    exact ⟨stb_time_nonneg g k, h4.trans hsi, by linarith, by linarith⟩
  obtain ⟨hYm, -, hβi1, hβi2⟩ := hsz γ hγ hγ𝔪 l hl63 m.im (gridTime g i) hYlo hYhi hti
    (htm i le_rfl hi).2.1
  have hdiβ : di.β = m.im ^ 2 * remVar γ (gridTime g i) := cpp_state_β H0 E 𝔪 γ m.im _
  have hβi0 : 0 < di.β := by rw [hdiβ]; exact lt_of_lt_of_le (by positivity) hβi1
  obtain ⟨hRi, hyi0⟩ := cpp_dom_state (𝔪 := 𝔪) (Y := m.im) hH h𝔪0 hγ hY hz
  set OK : ℕ → Set (Site l → ℝ) := fun k => conjPassiveProb_ok H0 E 𝔪 γ m (𝔟 ^ (-(dExp / 12)))
    Cp di φ r v δ L₂ (conjPassiveProb_σ 𝔟) (gridTime g k) with hOK
  set Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ := fun q =>
    dil (conjPassiveDil_Z di (conjPassiveProb_state H0 E 𝔪 γ m.im q) φ r v) with hZf
  have hωi1 : 1 ≤ passiveWidth di.β v := by
    rw [passiveWidth]; have : 0 ≤ v / di.β := by positivity
    linarith
  have hyi3 : ∀ k, i ≤ k → k < i₁ → ∀ Z ∈ OK k, ∀ x, di.y x ≤ 3 := by
    intro k h1 h2 Z hZ x
    obtain ⟨hdom, hN, hL, -⟩ := hZ
    obtain ⟨h0, h3, -⟩ := htm k h1 h2
    obtain ⟨-, hy, -⟩ := hfacts γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre H0 E Cp _ Z hH
        hCp h0 h3
      hdom hN
    have h4 := (abs_le.1 (hL x)).2
    have h5 := hy x
    have h6 : di.y x / (conjPassiveProb_state H0 E 𝔪 γ m.im (Z, gridTime g k)).y x ≤ 9 / 8 := by
      linarith
    rw [div_le_iff₀ (by linarith)] at h6
    linarith
  have hstart2 : OpLe2 (Zf (z, gridTime g i)) Lp := by
    rw [hZf]
    refine (conjPassiveDil_dilLe (by linarith)).2 ?_
    change OpLe (conjPassiveDil_Z di di φ r v) Lp
    rw [conjPassiveDil_start di hRi φ r hv]
    exact hstart
  set Bf : (Site l → ℝ) × ℝ → Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ := fun q =>
    conjPassiveDil_B di (conjPassiveProb_state H0 E 𝔪 γ m.im q) v with hBf
  set Jf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ := fun q =>
    conjPassiveDil_J di (conjPassiveProb_state H0 E 𝔪 γ m.im q) φ r v with hJf
  have Hw : z ∈ OK i → ∀ y, 0 < conjPassiveDil_w di v y ∧ V⁻¹ ≤ conjPassiveDil_w di v y :=
    fun hzOK x => by
      obtain ⟨hdom, hN, -⟩ := hzOK
      obtain ⟨h0, h3, -⟩ := htm i le_rfl hi
      obtain ⟨-, hy, -⟩ := hfacts γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre H0 E Cp _ z hH
          hCp h0 h3
        hdom hN
      have hy1 : 3 / 4 ≤ di.y x := (hy x).1
      have e : conjPassiveDil_w di v x = passiveWidth di.β v ^ 2 * (di.β * di.y x ^ 2) := by
        have : di.m ≠ 0 := hRi.2.1.ne'
        rw [conjPassiveDil_w, RespData.mass, RespData.h]; field_simp
      have h6 : 2 * V⁻¹ ≤ di.β := by rw [hdiβ]; exact hβi1
      have h9 : V⁻¹ ≤ conjPassiveDil_w di v x := by
        rw [e]; exact cpp_w_low (inv_pos.2 hVp) h6 hy1 hωi1
      exact ⟨lt_of_lt_of_le (by positivity) h9, h9⟩
  have HOK : ∀ k, MeasurableSet (OK k) := fun k =>
    cpp_ok_meas hH E 𝔪 hγ m _ Cp di φ r v δ L₂ _ (gridTime g k)
  have Hball : ∀ k, i ≤ k → k < i₁ → ∀ Z ∈ OK k, ∃ B : Set ((Site l → ℝ) × ℝ), IsOpen B ∧
      Convex ℝ B ∧ (∀ q : (Site l → ℝ) × ℝ, ‖q.1 - Z‖ ≤ V ^ (-AF) →
        |q.2 - gridTime g k| ≤ V ^ (-AF) → q ∈ B) ∧
        ∀ u u', branchStep_cap B (fun q => Zf q u u') (V ^ (AF - 1)) :=
    fun k h1 h2 Z hZ => by
      have hy3 := hyi3 k h1 h2 Z hZ
      obtain ⟨hdom, hN, hL, hcaps⟩ := hZ
      obtain ⟨h0, h3, -⟩ := htm k h1 h2
      obtain ⟨-, hy, -, hQ, hcap⟩ := hfacts γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre
        H0 E Cp _ Z hH hCp h0 h3 hdom hN
      obtain ⟨-, hr1, hb1, hb2⟩ := hsz γ hγ hγ𝔪 l hl63 m.im (gridTime g k) hYlo hYhi h0 h3
      have hc := (hcaps 1 (Or.inl rfl)).1
      rw [one_mul] at hc
      set q₀ : (Site l → ℝ) × ℝ := (Z, gridTime g k) with hq₀
      set d := conjPassiveProb_state H0 E 𝔪 γ m.im q₀ with hd
      set d' := Anderson2D.Stage.conjPassiveProb_state H0 E γ m.im q₀ with hd'
      have eβ : d'.β = d.β := by rw [hd, hd', cpp_lib_β, cpp_state_β]
      have eν : d'.ν = d.ν := by rw [hd, hd', cpp_lib_ν, cpp_state_ν]
      have eG : d'.G = d.G := by rw [hd, hd', cpp_lib_G, cpp_state_G]
      have ey : ∀ x, d'.y x = d.y x := fun x => by
        unfold RespData.y
        rw [eν]
      have eT : realL d' = realL d := cpp_realL_congr eβ eν eG
      have hL' : ∀ x, |di.y x / d'.y x - 1| ≤ δ := fun x => by rw [ey]; exact hL x
      have hc' : OpLe (passiveWidth d'.β v • conjPassiveCol_T (realL d') φ r
          (passiveWidth d'.β v)) L₂ := by
        rw [eβ, eT]; exact hc
      have hdβ : d.β = m.im ^ 2 * remVar γ (gridTime g k) := by rw [hd, cpp_state_β]
      have hβlo : V⁻¹ ≤ d'.β := by
        rw [eβ, hdβ]
        have h6 : 0 ≤ V⁻¹ := by positivity
        linarith
      obtain ⟨B, g1, g2, g3, g4⟩ := hV0 V ((le_max_right _ _).trans (hNV.trans h𝔪V)) l rfl H0 E γ
        m.im q₀ di φ r v δ hH hγ hY (hYm.trans h𝔪V) hr1 hdom hQ hcap hβlo
        (fun x => by rw [ey]; linarith [(hy x).1]) hβi0 (by rw [hdiβ]; exact hβi2.trans h𝔪V)
        (fun x => ⟨hyi0 x, hy3 x⟩) hv (by
          refine hvV.trans (le_of_eq ?_)
          rw [hV, ← pow_mul]) hδ hδL hL' hc'
      refine ⟨B, g1, g2, g3, fun u u' => ?_⟩
      have e : (fun q => Zf q u u') = fun q =>
          dil (conjPassiveDil_Z di (Anderson2D.Stage.conjPassiveProb_state H0 E γ m.im q) φ r v)
            u u' := by
        funext q
        have eGq : (Anderson2D.Stage.conjPassiveProb_state H0 E γ m.im q).G =
            (conjPassiveProb_state H0 E 𝔪 γ m.im q).G := by rw [cpp_lib_G, cpp_state_G]
        simp only [hZf, cpp_Z_congr eGq]
      rw [e]
      exact g4 u u'
  have Hgate : ∀ k, i ≤ k → k < i₁ → ∀ Z ∈ OK k,
      let p' := (Z, gridTime g k)
      (Zf p').IsHermitian ∧
        (∀ j u u', noiseCoef γ (fun q => Zf q u u') p' j = (Zf p' * Bf p' j * Zf p') u u') ∧
        (∀ u u', gen γ (fun q => Zf q u u') p' = (Zf p' * Jf p' * Zf p') u u') ∧
        PairNoise (conjPassiveDil_w di v) ((4 / 3) ^ 2) (Bf p') ∧
        PairCols 1 16 (𝔟 ^ (-χ)) (conjPassiveDil_w di v) (Zf p') ∧
        OpLe2 (Jf p') (1 / (4 * Lp * Real.exp (2 * H₀))) :=
    fun k h1 h2 Z hZ => by
      obtain ⟨hdom, hN, hL, hcaps⟩ := hZ
      obtain ⟨h0, h3, h4, h5⟩ := htm k h1 h2
      obtain ⟨⟨U, hBS⟩, hy, hline, -, -⟩ := hfacts γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi
        hre H0 E Cp _ Z hH hCp h0 h3 hdom hN
      obtain ⟨hR, -⟩ := cpp_dom_state (𝔪 := 𝔪) (Y := m.im) hH h𝔪0 hγ hY hdom
      have hW := cpp_win (𝔪 := 𝔪) (Y := m.im) hH h𝔪0 hγ hY hz h4 h5 hδ hδ8 hL
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hgate l H0 E 𝔪 γ m.im 𝔟 h𝔪0 hγ Z (gridTime g k) U hBS hR
        hy hline di _ δ v φ r L₂ (conjPassiveProb_σ 𝔟) hW hv hL₂ hδL
        (by unfold conjPassiveProb_σ; positivity) hcaps Zf (Bf (Z, gridTime g k))
        (Jf (Z, gridTime g k)) hZf (by rw [hBf]) (by rw [hJf])
      have hσ' := h𝔟₁ 𝔟 hb1
      refine ⟨g1, g2, g3, g4, cpp_cols_mono (by norm_num) hσ' g5, cpp_opLe2_mono ?_ ?_ g6⟩
      · have : 0 ≤ Real.log 𝔟 := Real.log_nonneg (by linarith)
        positivity
      · refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right
          (?_ : 1 + Real.log 𝔟 ≤ 1 + Real.log (2 * 𝔟 ^ (1 : ℝ))) (Real.sqrt_nonneg _)) _) hC.le)
          (hbud 𝔟 hb0 _ _ hω ?_)
        · have := Real.log_le_log h𝔟0 (show 𝔟 ≤ 2 * 𝔟 ^ (1 : ℝ) by rw [Real.rpow_one]; linarith)
          linarith
        · exact (div_le_iff₀ hR.2.1).2 hN.2.2.1
  have hmain := hbar 𝔟 l γ n Ωs P g V (V ^ (AF - 1)) i i₁ z OK (conjPassiveDil_w di v) Zf
    Bf Jf
    hbM ((le_max_left _ _).trans (hNV.trans h𝔪V)) h𝔟V
    ((Real.rpow_le_rpow_of_exponent_le (by linarith) hχ1).trans (by rw [Real.rpow_one]; exact h𝔟V))
      hγ hγ1
    (by
      have h1 : (l : ℝ) ^ 2 ≤ 𝔟 ^ (2 * Ab * (B₀ + 1)) := by
        have h2 : (l : ℝ) ≤ 𝔟 ^ (Ab * (B₀ + 1)) := by
          refine hlB.trans ?_
          rw [Real.rpow_mul h𝔟0.le]
          exact Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by linarith)
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2).trans (le_of_eq ?_)
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le]
        congr 1; push_cast; ring
      rw [Real.rpow_add h𝔟0, Real.rpow_one, mul_comm]
      exact mul_le_mul h1 hb2 (by norm_num) (by positivity)) le_rfl
    (le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))) hi hi₁
    (hsi.trans (hlog𝔪.trans h𝔪V)) hs2
    Hw
    HOK
    (fun s => cpp_dil_meas (cpp_Z_meas (β := di.β) (fun _ => rfl) (fun _ => measurable_const)
      (cpp_state_meas hH E 𝔪 m.im hγ s).1 φ r v))
    hstart2
    (le_of_eq (by
      rw [← hV]; nth_rw 1 [← Real.rpow_one V]
      rw [← Real.rpow_add hVp]; congr 1; ring))
    Hball
    Hgate
  refine le_trans (measure_mono ?_) hmain
  rintro ω ⟨t, h1, h2, h3, h4⟩
  refine ⟨t, h1, h2, h3, fun h5 => h4 ?_⟩
  have he : 1 ≤ Real.exp (2 * H₀) := Real.one_le_exp (by linarith)
  refine cpp_opLe_mono (by positivity) ?_ ((conjPassiveDil_dilLe (by positivity)).1 h5)
  have h6 : 1 ≤ Lp * Real.exp (2 * H₀) := one_le_mul_of_one_le_of_one_le hLp he
  calc 4 * Lp * Real.exp (2 * H₀) + 1 ≤ 4 * Lp * Real.exp (2 * H₀) + Lp * Real.exp (2 * H₀) :=
        by gcongr
    _ = 5 * Lp * Real.exp (2 * H₀) := by ring

omit [∀ k, MeasurableSpace (Ωs k)] in
private theorem cpp_path_eq (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site l) n Ωs) {i i₁ t : ℕ}
    (h1 : i ≤ t) (h2 : t ≤ i₁) (h3 : i₁ ≤ n) (z : Site l → ℝ) :
    conjPassiveProb_path g γ i (i₁ - i) z (fun a => drawAt ω (i + a)) t =
      z + (gridX g γ t ω - gridX g γ i ω) := by
  funext y
  simp only [conjPassiveProb_path, Pi.add_apply, Pi.sub_apply]
  rw [cpp_X_sum g γ ω y h1 (h2.trans h3), Fin.sum_univ_eq_sum_range
    (fun a => if i + a < t then √(g.stepVarN γ (i + a)) * drawAt ω (i + a) y else 0),
    Finset.sum_Ico_eq_sum_range]
  congr 1
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_subset_range.2 (by omega)) (fun a ha => ?_)
    fun a ha => ?_
  · have := Finset.mem_sdiff.1 ha
    simp only [Finset.mem_range] at this
    exact ite_eq_right (by omega)
  · have := Finset.mem_range.1 ha
    exact (ite_eq_left (by omega)).symm

/-- Membership in the domain of the root field is a Borel condition on the base and the
potential. -/
private theorem cpp_dom_meas (E : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
      q.2 ∈ rootDomain' q.1.val E γ := by
  obtain ⟨-, h1, -⟩ := rootField_smooth' (l := l) E γ hγ
  have e : (fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
      q.2 ∈ rootDomain' q.1.val E γ) = fun q => ¬ rootField' q.1.val E γ q.2 = 0 := by
    funext q
    refine propext ⟨fun h h0 => ?_, fun h => ?_⟩
    · have h2 := (cpp_dom_root q.1.property hγ h).2.2 (0 : Site l)
      rw [h0] at h2
      simp at h2
    · by_contra h2
      refine h ?_
      unfold rootField'
      rw [dite_eq_right h2]
  rw [e]
  exact (measurableSet_setOfPred.1 (h1 (measurableSet_singleton 0))).not

/-- The states of the root field are Borel functions of the base and the potential. -/
private theorem cpp_state_meas' {α : Type*} {mα : MeasurableSpace α} (E 𝔪 Y : ℝ) {γ : ℝ}
    (hγ : 0 < γ) (s : ℝ) {H : α → {H : Matrix (Site l) (Site l) ℂ // RealSym H}}
    {Z : α → Site l → ℝ} (hH : Measurable H) (hZ : Measurable Z) :
    (Measurable fun a => (conjPassiveProb_state (H a).val E 𝔪 γ Y (Z a, s)).G) ∧
      (Measurable fun a => (conjPassiveProb_state (H a).val E 𝔪 γ Y (Z a, s)).ν) ∧
      Measurable fun a => (Z a, s) ∈ rootDomain' (H a).val E γ := by
  obtain ⟨-, h1, h2⟩ := rootField_smooth' (l := l) E γ hγ
  have hm : Measurable fun a => (H a, ((Z a, s) : (Site l → ℝ) × ℝ)) :=
    hH.prodMk (hZ.prodMk measurable_const)
  have g1 : Measurable fun a => stateG' (H a).val E γ (Z a, s) := by
    have h := h2.comp hm
    exact h
  have g2 : Measurable fun a => rootField' (H a).val E γ (Z a, s) := by
    have h := h1.comp hm
    exact h
  have g3 : Measurable fun a => (Z a, s) ∈ rootDomain' (H a).val E γ := by
    have h := (cpp_dom_meas E hγ).comp hm
    exact h
  have e1 : (fun a => (conjPassiveProb_state (H a).val E 𝔪 γ Y (Z a, s)).G) =
      fun a => ((Y⁻¹ : ℝ) : ℂ) • stateG' (H a).val E γ (Z a, s) :=
    funext fun a => cpp_state_G _ _ _ _ _ _
  have e2 : (fun a => (conjPassiveProb_state (H a).val E 𝔪 γ Y (Z a, s)).ν) =
      fun a x => rootField' (H a).val E γ (Z a, s) x / (Y : ℂ) :=
    funext fun a => cpp_state_ν _ _ _ _ _ _
  refine ⟨?_, ?_, g3⟩
  · rw [e1]; exact g1.const_smul (((Y⁻¹ : ℝ) : ℂ))
  · rw [e2]; exact Measurable.of_eval fun x => ((measurable_pi_apply x).comp g2).div_const _

/-- The bound of one window is a Borel condition on the base and the path. -/
private theorem cpp_good_meas {α : Type*} {mα : MeasurableSpace α} (E 𝔪 : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (m : ℂ) (η Cp Lp L₂ L₃ R σ δ : ℝ) (s : ℕ → ℝ) (i i₁ : ℕ) (φ : Site l → ℝ) (r v : ℝ)
    {H : α → {H : Matrix (Site l) (Site l) ℂ // RealSym H}} {X : α → ℕ → Site l → ℝ}
    (hH : Measurable H) (hX : ∀ t, i ≤ t → t ≤ i₁ → Measurable fun a => X a t) (hi : i ≤ i₁) :
    Measurable fun a =>
      ConjPassiveProb_Good (H a).val E 𝔪 γ m η Cp Lp L₂ L₃ R σ δ s i i₁ φ r v (X a) := by
  obtain ⟨hGi, hνi, hdi⟩ := cpp_state_meas' E 𝔪 m.im hγ (s i) hH (hX i le_rfl hi)
  have hyi : ∀ x, Measurable fun a =>
      (conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a i, s i)).y x := cpp_y_meas hνi
  have hT := cpp_T_meas (d := fun a => conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a i, s i))
    (β := m.im ^ 2 * remVar γ (s i)) (fun _ => cpp_state_β _ _ _ _ _ _) hGi hνi φ r
      (passiveWidth (m.im ^ 2 * remVar γ (s i)) v)
  have h1 : Measurable fun a => OpLe (passiveWidth (m.im ^ 2 * remVar γ (s i)) v •
      conjPassiveCol_T (realL (conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a i, s i))) φ r
        (passiveWidth (m.im ^ 2 * remVar γ (s i)) v)) Lp := by
    have h := hT.const_smul (passiveWidth (m.im ^ 2 * remVar γ (s i)) v)
    have h' := cpp_opLe_meas h Lp
    exact h'
  have h2 : ∀ t, i ≤ t → t ≤ i₁ → Measurable fun a => X a t ∈ conjPassiveProb_ok (H a).val E 𝔪 γ m
      η Cp
      (conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a i, s i)) φ r v δ L₂ σ (s t) := fun t ht ht'
          => by
    obtain ⟨hG, hν, hd⟩ := cpp_state_meas' E 𝔪 m.im hγ (s t) hH (hX t ht ht')
    have g2 := cpp_node_meas (d := fun a => conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a t, s t))
      (mm := 𝔪 / m.im) (β := m.im ^ 2 * remVar γ (s t)) (fun _ => cpp_state_m _ _ _ _ _ _)
      (fun _ => cpp_state_β _ _ _ _ _ _) hG hν m
        η Cp
    have g3 := cpp_link_meas (d := fun a => conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a t, s t))
      (di := fun a => conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a i, s i))
      (mm := 𝔪 / m.im) (β := m.im ^ 2 * remVar γ (s t)) (fun _ => cpp_state_m _ _ _ _ _ _)
      (fun _ => cpp_state_β _ _ _ _ _ _) hG hν
        hyi φ r v δ L₂ σ
    have h := hd.and (g2.and g3)
    exact h
  have h3 : ∀ t, i ≤ t → t ≤ i₁ → Measurable fun a => OpLe (conjPassiveDil_Z
      (conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a i, s i))
      (conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a t, s t)) φ r v) R := fun t ht ht' => by
    have h := cpp_Z_meas
      (di := fun a => conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a i, s i))
      (d := fun a => conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a t, s t))
      (β := m.im ^ 2 * remVar γ (s i)) (fun _ => cpp_state_β _ _ _ _ _ _) hyi
      (cpp_state_meas' E 𝔪 m.im hγ (s t) hH (hX t ht ht')).1 φ r v
    have h' := cpp_opLe_meas h R
    exact h'
  have imp : ∀ {p : Prop} {q : α → Prop}, (p → Measurable q) → Measurable fun a => p → q a :=
    fun {p q} h => by
      by_cases hp : p
      · simpa [hp] using h hp
      · simp [hp]
  have h4 : ∀ t, i ≤ t → t ≤ i₁ → Measurable fun a => ∀ t', i ≤ t' → t' < t → X a t' ∈
      conjPassiveProb_ok (H a).val E 𝔪 γ m η Cp (conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a
          i, s i))
        φ r v δ L₂ σ (s t') := fun t ht ht' => Measurable.forall fun t' =>
    imp fun g1 => imp fun g2 => h2 t' g1 (g2.le.trans ht')
  have h5 : Measurable fun a => ∀ t, i ≤ t → t ≤ i₁ → (∀ t', i ≤ t' → t' < t → X a t' ∈
      conjPassiveProb_ok (H a).val E 𝔪 γ m η Cp (conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a
          i, s i))
        φ r v δ L₂ σ (s t')) → OpLe (conjPassiveDil_Z
      (conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a i, s i))
      (conjPassiveProb_state (H a).val E 𝔪 γ m.im (X a t, s t)) φ r v) R :=
    Measurable.forall fun t => imp fun ht => imp fun ht' => (h4 t ht ht').imp (h3 t ht ht')
  have h6 : Measurable fun _ : α => L₃ ≤ passiveWidth (m.im ^ 2 * remVar γ (s i)) v :=
    measurable_const
  have h7 := hdi.imp (h6.imp (h1.imp h5))
  exact h7

/-- The bound of one window depends on the path at the nodes of the window only. -/
private theorem cpp_good_congr {H0 : Matrix (Site l) (Site l) ℂ} {E 𝔪 γ : ℝ} {m : ℂ}
    {η Cp Lp L₂ L₃ R σ δ : ℝ} {s : ℕ → ℝ} {i i₁ : ℕ} {φ : Site l → ℝ} {r v : ℝ}
    {X X' : ℕ → Site l → ℝ} (hi : i ≤ i₁) (h : ∀ t, i ≤ t → t ≤ i₁ → X t = X' t)
    (hG : ConjPassiveProb_Good H0 E 𝔪 γ m η Cp Lp L₂ L₃ R σ δ s i i₁ φ r v X) :
    ConjPassiveProb_Good H0 E 𝔪 γ m η Cp Lp L₂ L₃ R σ δ s i i₁ φ r v X' := by
  intro h1 h2 h3 t ht ht' h4
  have ei : X' i = X i := (h i le_rfl hi).symm
  have et : X' t = X t := (h t ht ht').symm
  simp only [ei, et] at h1 h2 h3 h4 ⊢
  refine hG h1 h2 h3 t ht ht' fun t' g1 g2 => ?_
  have := h4 t' g1 g2
  rwa [← h t' g1 (g2.le.trans ht')] at this

/-- A bound of the bad event of one window at every fixed base and start gives the bound given any
past event, for a base that is measurable for the past at the start of the window. -/
private theorem cpp_window_jfb (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (E 𝔪 : ℝ) {γ : ℝ} (hγ : 0 < γ) (m : ℂ) (η Cp Lp L₂ L₃ R σ δ : ℝ) {i i₁ k₀ : ℕ}
    (hki : k₀ ≤ i) (hi : i < i₁) (hi₁ : i₁ ≤ n) (φ : Site l → ℝ) (r v : ℝ)
    (H : GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H})
    (hH : Measurable[gridPast k₀] H) {ε : ℝ}
    (hb : ∀ (H0 : Matrix (Site l) (Site l) ℂ) (z : Site l → ℝ), RealSym H0 →
      gridMeasure P {ω : GridSpace (Site l) n Ωs | ¬ ConjPassiveProb_Good H0 E 𝔪 γ m η Cp Lp L₂
        L₃ R σ δ
        (gridTime g) i i₁ φ r v (fun t => z + (gridX g γ t ω - gridX g γ i ω))} ≤
        ENNReal.ofReal ε) :
    Return.JointFailureBound (gridMeasure P) (gridPast k₀)
      {ω : GridSpace (Site l) n Ωs | ¬ ConjPassiveProb_Good (H ω).val E 𝔪 γ m η Cp Lp L₂ L₃ R σ δ
        (gridTime g) i i₁ φ r v (fun t => gridX g γ t ω)} ε := by
  set β := {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ)
  set S : Set (β × (Fin (i₁ - i) → Site l → ℝ)) := {q | ¬ ConjPassiveProb_Good q.1.1.val E 𝔪 γ m η
      Cp Lp
    L₂ L₃ R σ δ (gridTime g) i i₁ φ r v (conjPassiveProb_path g γ i (i₁ - i) q.1.2 q.2)} with hS
  have hSm : MeasurableSet S := by
    refine measurableSet_setOfPred.2 (Measurable.not (cpp_good_meas E 𝔪 hγ m η Cp Lp L₂ L₃ R σ δ _
      i i₁
      φ r v (H := fun q : β × (Fin (i₁ - i) → Site l → ℝ) => q.1.1)
      (measurable_fst.comp measurable_fst) (fun t _ _ => Measurable.of_eval fun y => ?_) hi.le))
    have g1 : Measurable fun q : β × (Fin (i₁ - i) → Site l → ℝ) => q.1.2 y :=
      (measurable_pi_apply y).comp (measurable_snd.comp measurable_fst)
    have g2 : ∀ a : Fin (i₁ - i), Measurable fun q : β × (Fin (i₁ - i) → Site l → ℝ) => q.2 a y :=
      fun a => measurable_pi_iff.1 (measurable_pi_iff.1 measurable_snd a) y
    have g3 : ∀ t, Measurable fun q : β × (Fin (i₁ - i) → Site l → ℝ) => ∑ a : Fin (i₁ - i),
        if i + (a : ℕ) < t then √(g.stepVarN γ (i + a)) * q.2 a y else 0 := fun t =>
      Finset.measurable_sum _ fun a _ => by
        split_ifs
        · exact (g2 a).const_mul _
        · exact measurable_const
    exact g1.add (g3 _)
  have hY : Measurable[gridPast i] fun ω : GridSpace (Site l) n Ωs => ((H ω, gridX g γ i ω) : β) :=
    Measurable.prodMk (hH.mono (gridPast_mono hki) le_rfl) (cpp_X_meas g γ le_rfl)
  have hsec : ∀ y : β, (Measure.pi fun _ : Fin (i₁ - i) => stdGauss (Site l)) {w | (y, w) ∈ S} ≤
      ENNReal.ofReal ε := by
    intro y
    have h1 := param_condEvent P i (i₁ - i) (by omega) (fun _ : GridSpace (Site l) n Ωs => y)
      measurable_const S hSm Set.univ (@MeasurableSet.univ _ (gridPast i))
    have hprob : gridMeasure (ι := Site l) (Ωs := Ωs) P Set.univ = 1 := by
      have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
      have : IsProbabilityMeasure (gridMeasure (ι := Site l) (Ωs := Ωs) P) := by
        unfold gridMeasure; infer_instance
      exact measure_univ
    rw [Set.univ_inter, setLIntegral_const, hprob, mul_one] at h1
    rw [← h1]
    refine le_trans (measure_mono ?_) (hb y.1.val y.2 y.1.property)
    intro ω hω h2
    refine hω ?_
    exact cpp_good_congr hi.le (fun t ht ht' => (cpp_path_eq g γ ω ht ht' hi₁ y.2).symm) h2
  intro A hA
  have hA' : MeasurableSet[gridPast i] A := gridPast_mono hki A hA
  have h1 := param_condEvent P i (i₁ - i) (by omega) _ hY S hSm A hA'
  have e : {ω : GridSpace (Site l) n Ωs | ¬ ConjPassiveProb_Good (H ω).val E 𝔪 γ m η Cp Lp L₂ L₃ R
      σ δ
      (gridTime g) i i₁ φ r v (fun t => gridX g γ t ω)} =
      {ω | ((H ω, gridX g γ i ω), fun a : Fin (i₁ - i) => drawAt ω (i + a)) ∈ S} := by
    ext ω
    have h2 : ∀ t, i ≤ t → t ≤ i₁ → gridX g γ t ω =
        conjPassiveProb_path g γ i (i₁ - i) (gridX g γ i ω) (fun a => drawAt ω (i + a)) t :=
      fun t ht ht' => by
      rw [cpp_path_eq g γ ω ht ht' hi₁, add_sub_cancel]
    exact not_congr ⟨cpp_good_congr hi.le h2, cpp_good_congr hi.le fun t ht ht' =>
      (h2 t ht ht').symm⟩
  rw [e, h1]
  refine (lintegral_mono fun ω => hsec _).trans (le_of_eq ?_)
  rw [setLIntegral_const]

/-- The event of one window is measurable for the past at its last node. -/
private theorem cpp_window_past (g : GridNodes n) (E 𝔪 : ℝ) {γ : ℝ} (hγ : 0 < γ) (m : ℂ)
    (η Cp Lp L₂ L₃ R σ δ : ℝ) {i i₁ k₀ k₁ : ℕ} (hki : k₀ ≤ k₁) (hi : i ≤ i₁) (hi₁ : i₁ ≤ k₁)
    (φ : Site l → ℝ) (r v : ℝ)
    (H : GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H})
    (hH : Measurable[gridPast k₀] H) :
    MeasurableSet[gridPast k₁] {ω : GridSpace (Site l) n Ωs | ConjPassiveProb_Good (H ω).val
      E 𝔪 γ m η Cp
      Lp L₂ L₃ R σ δ (gridTime g) i i₁ φ r v (fun t => gridX g γ t ω)} :=
  (@measurableSet_setOfPred _ (gridPast k₁) _).2 (cpp_good_meas (mα := gridPast k₁) E 𝔪 hγ m η Cp Lp
    L₂ L₃ R σ δ _ i i₁ φ r v
    (hH.mono (gridPast_mono hki) le_rfl)
    (fun _ _ ht' => cpp_X_meas g γ (ht'.trans hi₁)) hi)

/-- The tests of the passive conjugation (§18.2 [inw:12.2]) for stage `j` of the process driven by
the corrections `ℰ`: every draw of the stage has size at most `v_i^{−1/12}`, and the bound of every
window holds for every index `(φ, r, v)` of the finite family `Idx` at its start node. The tests do
not involve the majorants `A`, `B`. -/
def conjPassiveProb_tests (E 𝔪 γ 𝔟 : ℝ) (m : ℂ) (Cp Lp L₂ L₃ R δ : ℝ) (g : GridNodes n) (k : ℕ → ℕ)
    (Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ))
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | (∀ i, k j ≤ i → i < k (j + 1) → i < n → ∀ y,
      |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) ∧
    ∀ a < conjPassiveProb_count g k j, ∀ p ∈ Idx (conjPassiveProb_win g k j a),
      ConjPassiveProb_Good (stageBaseE m.im ℰ ω (j + 1)) E 𝔪 γ m (𝔟 ^ (-(dExp / 12))) Cp Lp L₂
        L₃ R (conjPassiveProb_σ 𝔟) δ (gridTime g) (conjPassiveProb_win g k j a)
        (conjPassiveProb_win g k j (a + 1)) p.1 p.2.1 p.2.2 (fun t => gridX g γ t ω)}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The tests of stage `j` read the corrections at the joins `≤ j` only. -/
private theorem conjPassiveProb_causal (E 𝔪 γ 𝔟 : ℝ) (m : ℂ) (Cp Lp L₂ L₃ R δ : ℝ) (g : GridNodes n)
    (k : ℕ → ℕ) (Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ)) :
    TestCausalE (conjPassiveProb_tests (Ωs := Ωs) E 𝔪 γ 𝔟 m Cp Lp L₂ L₃ R δ g k Idx) := by
  intro ℰ ℰ' j ω h
  have e : stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ' ω (j + 1) := by
    unfold stageBaseE
    rw [Finset.sum_congr rfl fun j' hj' => h j' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj'))]
  simp only [conjPassiveProb_tests, Set.mem_ofPred_eq, e]

/-- The base of stage `j` is measurable for the past at the join `j`. -/
private theorem cpp_base_meas (Y : ℝ) {k : ℕ → ℕ} (hk : Monotone k)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} (hℰ : CorrAdapted k ℰ) (j : ℕ) :
    Measurable[gridPast (k j)] fun ω => (⟨stageBaseE Y ℰ ω (j + 1),
      passDiagTests_base_realSym Y ℰ hℰ.1 ω (j + 1)⟩ :
        {H : Matrix (Site l) (Site l) ℂ // RealSym H}) := by
  refine Measurable.subtype_mk ?_
  refine (stp_meas_matrix (mα := gridPast (k j))).2 fun x z => ?_
  have h1 : ∀ j' ∈ Finset.range (j + 1), Measurable[gridPast (k j)] fun ω => ℰ j' ω x z :=
    fun j' hj' => (measurable_pi_apply z).comp ((measurable_pi_apply x).comp ((hℰ.2 j').mono
      (gridPast_mono (hk (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')))) le_rfl))
  have h2 : Measurable[gridPast (k j)] fun ω => ∑ j' ∈ Finset.range (j + 1), ℰ j' ω x z :=
    Finset.measurable_sum _ h1
  have e : (fun ω => stageBaseE Y ℰ ω (j + 1) x z) = fun ω => hopping l x z +
      ((Y⁻¹ : ℝ) : ℂ) * ((∑ j' ∈ Finset.range (j + 1), ℰ j' ω x z : ℝ) : ℂ) := by
    funext ω
    simp only [stageBaseE, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.sum_apply]
  rw [e]
  have h3 : Measurable[gridPast (k j)] fun ω =>
      ((∑ j' ∈ Finset.range (j + 1), ℰ j' ω x z : ℝ) : ℂ) := Complex.measurable_ofReal.comp h2
  exact (h3.const_mul _).const_add _

/-- The tests are measurable for the past at the end of the stage. -/
private theorem conjPassiveProb_past (E 𝔪 : ℝ) {γ : ℝ} (hγ : 0 < γ) (𝔟 : ℝ) (m : ℂ) (Cp Lp L₂ L₃ R
    δ : ℝ)
    (g : GridNodes n) (k : ℕ → ℕ) (Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ)) (hk : Monotone k)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} (hℰ : CorrAdapted k ℰ) (j : ℕ)
    (hw : ∀ a < conjPassiveProb_count g k j, conjPassiveProb_win g k j a ≤
      conjPassiveProb_win g k j (a + 1) ∧ conjPassiveProb_win g k j (a + 1) ≤ k (j + 1)) :
    MeasurableSet[gridPast (k (j + 1))]
      (conjPassiveProb_tests E 𝔪 γ 𝔟 m Cp Lp L₂ L₃ R δ g k Idx ℰ j) := by
  have h1 : MeasurableSet[gridPast (k (j + 1))] {ω : GridSpace (Site l) n Ωs | ∀ i, k j ≤ i →
      i < k (j + 1) → i < n → ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun h =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun y => ?_
    exact measurableSet_le (continuous_abs.measurable.comp (stp_drawAt_meas h y)) measurable_const
  have h2 : MeasurableSet[gridPast (k (j + 1))] {ω : GridSpace (Site l) n Ωs |
      ∀ a < conjPassiveProb_count g k j, ∀ p ∈ Idx (conjPassiveProb_win g k j a),
        ConjPassiveProb_Good (stageBaseE m.im ℰ ω (j + 1)) E 𝔪 γ m (𝔟 ^ (-(dExp / 12))) Cp Lp L₂
          L₃ R (conjPassiveProb_σ 𝔟) δ (gridTime g) (conjPassiveProb_win g k j a)
          (conjPassiveProb_win g k j (a + 1)) p.1 p.2.1 p.2.2 (fun t => gridX g γ t ω)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun ha => ?_
    refine Finset.measurableSet_biInter _ fun p _ => ?_
    have h := cpp_window_past g E 𝔪 hγ m (𝔟 ^ (-(dExp / 12))) Cp Lp L₂ L₃ R (conjPassiveProb_σ 𝔟) δ
      (hk (Nat.le_succ j)) (hw a ha).1 (hw a ha).2 p.1 p.2.1 p.2.2 _ (cpp_base_meas m.im hk hℰ j)
    exact h
  exact h1.inter h2

/-- The draws of a stage exceed `v_i^{−1/12}` with small probability given any past event. -/
private theorem cpp_draws_jfb (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {𝔪 γ DS Ag : ℝ} (hγ : 0 < γ) (hγ𝔪 : γ * 𝔪 ≤ 1) (h𝔪 : 16 ≤ 𝔪) (hC : 24 *
        (Nat.factorial 12 * 2 ^ 12 : ℝ) ≤ 𝔪)
    (hV : 𝔪 ≤ (l : ℝ) ^ 2) (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag)) (hAg : 2 + DS ≤ Ag)
    (hDS : 0 ≤ DS) {k : ℕ → ℕ} (hk : StrictMono k) (j : ℕ) :
    Return.JointFailureBound (gridMeasure P) (gridPast (k j))
      {ω : GridSpace (Site l) n Ωs | ∀ i, k j ≤ i → i < k (j + 1) → i < n → ∀ y,
        |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))}ᶜ (𝔪 ^ (-DS) / 128) := by
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hkj := hk (Nat.lt_add_one j)
  set cz := oneCell (l := l) fun (_ : ℕ) (_ : GridSpace (Site l) n Ωs) =>
    (0 : Matrix (Site l) (Site l) ℝ) with hcz
  have hf := stb_stageFail (l := l) P 0 𝔪 γ 1 1 Complex.I g cz k hk
    (fun _ _ => measurable_const) (fun _ _ => measurable_const) (by simp) hγ h𝔪0 (fun _ _ => True)
    (fun i => @MeasurableSet.const _ (gridPast i) True) [] [] (by simp) (by simp) (tol := 1)
    (tolχ := 1) (θ := 1) (T := max 1 (gridTime g (k (j + 1)) - gridTime g (k j))) (K := 0)
    (M := γ * g.mesh) j one_pos one_pos one_pos (lt_max_of_lt_left one_pos) (le_max_right _ _)
    (fun i => stb_stepVar_mesh g hγ.le i) (by simp) (by simp) (by simp) (by simp)
  have hstop : stageStop (fun _ => True) k j = k (j + 1) - k j := by
    unfold stageStop
    rw [dite_eq_right (by simp)]
  refine stb_jfb_le ?_ (stb_jfb_mono ?_ hf)
  · simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    refine (stb_rate_draw (l := l) g hγ hγ𝔪 h𝔪1 (DS := DS + 1) (hC.trans (le_self_pow₀ h𝔪1 (by
        norm_num)))
      hV hmesh (by linarith) (by linarith) (k j) (k (j + 1))).trans ?_
    have h1 : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) / 𝔪 := by
      rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv]
    rw [h1, div_div]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg h𝔪0.le _) (by norm_num) (by linarith)
  · refine Set.compl_subset_compl.2 fun ω hω => ?_
    intro i h1 h2 h3 y
    refine hω.1 i h1 ?_ h3 y
    change i < k j + stageStop (fun _ => True) k j
    rw [hstop]; omega

set_option maxHeartbeats 1000000 in -- the test row of (18.2) is one declaration
/-- Row (18.2) [eq:W22] of §18.2 [inw:12.2], the test part: the tests of the passive conjugation
are causal in the corrections, measurable for the past at the end of the stage, and fail with
conditional probability at most `𝔪^{−D_*}/64` given the past at its start. `H₀` and `C` come first;
`L_p`, `L₂`, `L₃` have to satisfy the insertion bound of `conjPassiveStart_chain` with them. The
index family may be any deterministic one with at most `𝔪^{C_I}` members per node and shifts
`0 ≤ v ≤ l⁸`. -/
theorem conjPassiveProb_prob (c₀ C₀ Ab B₀ Cp : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) :
    ∃ H₀ C : ℝ, 0 < H₀ ∧ 0 < C ∧ ∀ Lp L₂ L₃ : ℝ, 1 ≤ Lp → 1 ≤ L₂ →
    (∃ 𝔟₀ : ℝ, ∀ 𝔟 : ℝ, 𝔟₀ ≤ 𝔟 → ∀ ω ε : ℝ, L₃ ≤ ω → ε ≤ 𝔟 ^ (-(dExp / 12)) →
      C * (1 / Real.sqrt ω + (1 + Real.log (2 * 𝔟 ^ (1 : ℝ))) * Real.sqrt ε) ≤
        1 / (4 * Lp * Real.exp (2 * H₀))) →
    ∀ L₀ DS CI : ℝ, 3 ≤ L₀ → 0 ≤ DS → 0 ≤ CI →
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (E ρ CJ Cc Ag δ : ℝ) (N : ℕ) (k : ℕ → ℕ) (Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ)),
      Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag →
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
      0 ≤ δ → δ ≤ 1 / 8 → L₂ * δ ≤ 1 / 8 → (∀ i, ((Idx i).card : ℝ) ≤ 𝔪 ^ CI) →
      (∀ i, ∀ p ∈ Idx i, 0 ≤ p.2.2 ∧ p.2.2 ≤ (l : ℝ) ^ 8) →
      StepTestsE (l := l) 𝔪 DS P k N (CorrHyp E 𝔪 γ 𝔟 ρ m g k N CJ Cc)
        (conjPassiveProb_tests E 𝔪 γ 𝔟 m Cp Lp L₂ L₃ (5 * Lp * Real.exp (2 * H₀)) δ g k Idx) := by
  obtain ⟨H₀, C, hH₀, hC, hwin⟩ := conjPassiveProb_window c₀ C₀ Ab B₀ Cp hc₀ hC₀ hAb hB₀ hCp
  refine ⟨H₀, C, hH₀, hC, fun Lp L₂ L₃ hLp hL₂ hbud L₀ DS CI hL₀ hDS hCI => ?_⟩
  obtain ⟨Ag₀, hwin⟩ := hwin Lp L₂ L₃ (Ab * (DS + CI + 2)) hLp hL₂ (by positivity) hbud
  refine ⟨max Ag₀ (2 + DS), ?_⟩
  filter_upwards [hwin, eventually_ge_atTop (24 * (Nat.factorial 12 * 2 ^ 12 : ℝ)),
    eventually_ge_atTop (128 * (4 * L₀ + 2))] with 𝔪 hwin hC12 h𝔪L
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl63 hlB m hYlo hYhi hre n Ωs _ P _ g E ρ CJ Cc Ag δ N k Idx hAg
    hmesh
    hdiv hδ hδ8 hδL hcard hIdx
  have h16 : 16 ≤ 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hk : StrictMono k := hdiv.1
  have h𝔪V : 𝔪 ≤ (l : ℝ) ^ 2 :=
    (le_self_pow₀ h𝔪1 (by norm_num)).trans (cpp_side h𝔪0.le hγ𝔪 hl63)
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans h𝔪V
  have hmesh10 : g.mesh ≤ 1 / 10 := by
    have h1 : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) := le_trans hmesh
      (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith [(le_max_right _ _).trans hAg]))
    rw [Real.rpow_neg_one] at h1
    refine h1.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hW : ∀ j < N, _ := fun j hj => conjPassiveProb_windows g k j hL₀ (hk (Nat.lt_add_one j))
    ((hk.monotone (Nat.succ_le_of_lt hj)).trans hdiv.2.1) (hdiv.2.2.2.2 j hj).1
    (hdiv.2.2.2.2 j hj).2 hmesh10
  refine ⟨conjPassiveProb_causal E 𝔪 γ 𝔟 m Cp Lp L₂ L₃ _ δ g k Idx, fun ℰ hℰ => ⟨fun j hj => ?_,
    fun j hj => ?_⟩⟩
  · obtain ⟨-, -, -, h1⟩ := hW j hj
    exact conjPassiveProb_past E 𝔪 hγ 𝔟 m Cp Lp L₂ L₃ _ δ g k Idx hk.monotone hℰ.1 j
      fun a ha => ⟨(h1 a ha).2.1.le, (h1 a ha).2.2.1⟩
  · obtain ⟨hq, -, -, h1⟩ := hW j hj
    set q := conjPassiveProb_count g k j with hqd
    set u := conjPassiveProb_win g k j with hu
    set H : GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H} := fun ω =>
      ⟨stageBaseE m.im ℰ ω (j + 1), passDiagTests_base_realSym m.im ℰ hℰ.1.1 ω (j + 1)⟩ with hH
    have hHm : Measurable[gridPast (k j)] H := cpp_base_meas m.im hk.monotone hℰ.1 j
    set ε : ℝ := 2 * 𝔟 ^ (-(Ab * (DS + CI + 2))) with hε
    have hε0 : 0 ≤ ε := by positivity
    have hend : gridTime g (k (j + 1)) ≤ 60 * Real.log 𝔪 := by
      rw [← hdiv.2.2.2.1]
      exact stb_time_mono g (hk.monotone (Nat.succ_le_of_lt hj))
    set Bad : (a : Fin q) → ↥(Idx (u a)) → Set (GridSpace (Site l) n Ωs) := fun a p =>
      {ω | ¬ ConjPassiveProb_Good (H ω).val E 𝔪 γ m (𝔟 ^ (-(dExp / 12))) Cp Lp L₂ L₃
        (5 * Lp * Real.exp (2 * H₀)) (conjPassiveProb_σ 𝔟) δ (gridTime g) (u a) (u (a + 1)) p.val.1
        p.val.2.1 p.val.2.2 (fun t => gridX g γ t ω)} with hBad
    have hB : ∀ (a : Fin q) (p : ↥(Idx (u a))),
        Return.JointFailureBound (gridMeasure P) (gridPast (k j)) (Bad a p) ε := by
      intro a p
      obtain ⟨g1, g2, g3, -, g5⟩ := h1 a a.isLt
      have hun : u (a + 1) ≤ n :=
        g3.trans ((hk.monotone (Nat.succ_le_of_lt hj)).trans hdiv.2.1)
      refine cpp_window_jfb P g E 𝔪 hγ m _ Cp Lp L₂ L₃ _ _ δ g1 g2 hun p.val.1 p.val.2.1 p.val.2.2
          H hHm
        fun H0 z hH0 => ?_
      by_cases hc : (z, gridTime g (u a)) ∈ rootDomain' H0 E γ ∧
        L₃ ≤ passiveWidth (conjPassiveProb_state H0 E 𝔪 γ m.im (z, gridTime g (u a))).β
          p.val.2.2 ∧
        OpLe (passiveWidth (conjPassiveProb_state H0 E 𝔪 γ m.im (z, gridTime g (u a))).β
          p.val.2.2 • conjPassiveCol_T
            (realL (conjPassiveProb_state H0 E 𝔪 γ m.im (z, gridTime g (u a)))) p.val.1 p.val.2.1
              (passiveWidth (conjPassiveProb_state H0 E 𝔪 γ m.im (z, gridTime g (u a))).β
                p.val.2.2)) Lp
      · obtain ⟨c1, c2, c3⟩ := hc
        obtain ⟨v0, v1⟩ := hIdx _ p.val p.property
        refine le_trans (measure_mono ?_) (hwin γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre
            n Ωs P g Ag
          ((le_max_left _ _).trans hAg) hmesh H0 E (u a) (u (a + 1)) z p.val.1 p.val.2.1 p.val.2.2 δ
          hH0 g2
          hun ((stb_time_mono g g3).trans hend) g5 v0 v1 hδ hδ8 hδL c1 c2 c3)
        intro ω hω
        by_contra h2
        refine hω fun _ _ _ t ht ht' h3 => ?_
        simp only [sub_self, add_zero] at h3 ⊢
        by_contra h4
        exact h2 ⟨t, ht, ht', h3, h4⟩
      · refine le_trans (le_of_eq ?_) (zero_le (a := ENNReal.ofReal ε))
        refine measure_mono_null (t := ∅) ?_ measure_empty
        intro ω hω
        refine (hω fun c1 c2 c3 => ?_).elim
        simp only [sub_self, add_zero] at c1 c2 c3
        exact (hc ⟨c1, c2, c3⟩).elim
    have hU := stb_jfb_iUnion (r := fun _ : Fin q => 𝔪 ^ CI * ε) (fun _ => by positivity) fun a =>
      stb_jfb_le (r' := 𝔪 ^ CI * ε) (by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
        exact mul_le_mul_of_nonneg_right (hcard _) hε0)
        (stb_jfb_iUnion (r := fun _ : ↥(Idx (u a)) => ε) (fun _ => hε0) (hB a))
    have hD := cpp_draws_jfb (l := l) P g hγ hγ𝔪 h16 hC12 h𝔪V hmesh ((le_max_right _ _).trans hAg)
        hDS hk j
    refine stb_jfb_le ?_ (stb_jfb_mono ?_ (stb_jfb_union (by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity) hD hU))
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have h2 : ε ≤ 2 * 𝔪 ^ (-(DS + CI + 2)) := by
        rw [hε, ← mul_neg, Real.rpow_mul h𝔟0.le]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪𝔟 (by linarith)) (by norm_num)
      have h3 : (q : ℝ) * (𝔪 ^ CI * ε) ≤ (4 * L₀ + 2) * (𝔪 ^ (-DS) * 𝔪 ^ (-(2 : ℝ))) := by
        calc (q : ℝ) * (𝔪 ^ CI * ε) ≤ (2 * L₀ + 1) * (𝔪 ^ CI * (2 * 𝔪 ^ (-(DS + CI + 2)))) := by
              gcongr
          _ = (4 * L₀ + 2) * (𝔪 ^ CI * 𝔪 ^ (-(DS + CI + 2))) := by ring
          _ = _ := by
            rw [← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0]
            congr 2; ring
      have h4 : (4 * L₀ + 2) * 𝔪 ^ (-(2 : ℝ)) ≤ 1 / 128 := by
        have h5 : 𝔪 ^ (-(2 : ℝ)) ≤ 𝔪⁻¹ := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
        calc _ ≤ (4 * L₀ + 2) * 𝔪⁻¹ := by gcongr
          _ ≤ 1 / 128 := by rw [← div_eq_mul_inv, div_le_div_iff₀ h𝔪0 (by norm_num)]; linarith
      have h6 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
      calc _ ≤ 𝔪 ^ (-DS) / 128 + 𝔪 ^ (-DS) * ((4 * L₀ + 2) * 𝔪 ^ (-(2 : ℝ))) := by
            refine add_le_add le_rfl (h3.trans (le_of_eq (by ring)))
        _ ≤ 𝔪 ^ (-DS) / 128 + 𝔪 ^ (-DS) * (1 / 128) := by gcongr
        _ = 𝔪 ^ (-DS) / 64 := by ring
    · intro ω hω
      by_contra hcon
      rw [Set.mem_union, not_or] at hcon
      refine hω ⟨not_not.1 hcon.1, fun a ha p hp => ?_⟩
      by_contra hbad
      exact hcon.2 (Set.mem_iUnion.2 ⟨⟨a, ha⟩, Set.mem_iUnion.2 ⟨⟨p, hp⟩, hbad⟩⟩)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The conclusion of the barrier of §18.2 [inw:12.2] on the tests: in the window `a` of stage `j`,
for an index `(φ, r, v)` of the family, if the start of the window has `ω_i ≥ L₃` and `‖ω_iT_{ω_i}‖
≤ L_p`, and the earlier nodes of the window meet the node conditions, then `‖ωT_ω‖ ≤ 8L_pe^{2H₀}` at
the node `t` with its own width `ω = 1 + v/β_t`. The node `t` itself only has to carry a root state
with `|y_i/y − 1| ≤ δ`. -/
private theorem conjPassiveProb_use {E 𝔪 γ 𝔟 Cp Lp L₂ L₃ H₀ δ : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪)
    (hγ : 0 < γ) (hm : 0 < m.im)
    (hLp : 0 ≤ Lp) (hδ : 0 ≤ δ) (hδ8 : δ ≤ 1 / 8) (hδL : 5 * Lp * Real.exp (2 * H₀) * δ ≤ 1 / 8)
    {g : GridNodes n} {k : ℕ → ℕ} {Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ)}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) {j : ℕ} {ω : GridSpace (Site l) n Ωs}
    (hω : ω ∈ conjPassiveProb_tests E 𝔪 γ 𝔟 m Cp Lp L₂ L₃ (5 * Lp * Real.exp (2 * H₀)) δ g k Idx ℰ
        j)
    {a : ℕ} (ha : a < conjPassiveProb_count g k j) {φ : Site l → ℝ} {r v : ℝ} (hv : 0 ≤ v)
    (hp : (φ, r, v) ∈ Idx (conjPassiveProb_win g k j a))
    (hlen : gridTime g (conjPassiveProb_win g k j (a + 1)) -
      gridTime g (conjPassiveProb_win g k j a) ≤ 2) {t : ℕ} (h1 : conjPassiveProb_win g k j a ≤ t)
    (h2 : t ≤ conjPassiveProb_win g k j (a + 1)) :
    let H0 := stageBaseE m.im ℰ ω (j + 1)
    let D := fun t => conjPassiveProb_state H0 E 𝔪 γ m.im (gridX g γ t ω, gridTime g t)
    let i := conjPassiveProb_win g k j a
    (gridX g γ i ω, gridTime g i) ∈ rootDomain' H0 E γ →
    L₃ ≤ passiveWidth (D i).β v →
    OpLe (passiveWidth (D i).β v •
      conjPassiveCol_T (realL (D i)) φ r (passiveWidth (D i).β v)) Lp →
    (∀ t', i ≤ t' → t' < t → gridX g γ t' ω ∈ conjPassiveProb_ok H0 E 𝔪 γ m
      (𝔟 ^ (-(dExp / 12))) Cp (D i) φ r v δ L₂ (conjPassiveProb_σ 𝔟) (gridTime g t')) →
    (gridX g γ t ω, gridTime g t) ∈ rootDomain' H0 E γ →
    (∀ x, |(D i).y x / (D t).y x - 1| ≤ δ) →
    OpLe (passiveWidth (D t).β v •
      conjPassiveCol_T (realL (D t)) φ r (passiveWidth (D t).β v))
      (8 * Lp * Real.exp (2 * H₀)) := by
  intro H0 D i hi hL hst hok ht hy
  have hH : RealSym H0 := passDiagTests_base_realSym m.im ℰ hs ω (j + 1)
  have hZ : OpLe (conjPassiveDil_Z (D i) (D t) φ r v) (5 * Lp * Real.exp (2 * H₀)) :=
    hω.2 a ha _ hp hi hL hst t h1 h2 hok
  have hW := cpp_win (𝔪 := 𝔪) (Y := m.im) hH h𝔪 hγ hm hi (sub_nonneg.2 (stb_time_mono g h1))
    (by linarith [stb_time_mono g h2]) hδ hδ8 hy
  have hd := (cpp_dom_state (𝔪 := 𝔪) (Y := m.im) hH h𝔪 hγ hm ht).1
  have h3 := conjPassiveDil_back hd hW hv φ r (by positivity) hδL hZ
  have h4 : 0 ≤ Lp * Real.exp (2 * H₀) := by positivity
  exact cpp_opLe_mono (by positivity) (by linarith) h3

/-! ### One stage along a path of potentials -/

omit [∀ k, MeasurableSpace (Ωs k)] in
private theorem cpp_path_state (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ : ℝ) (m : ℂ)
    (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (t : ℕ) :
    conjPassivePath_state H0 E 𝔪 γ m g ω t =
      conjPassiveProb_state H0 E 𝔪 γ m.im (gridX g γ t ω, gridTime g t) := by
  simp only [conjPassivePath_state]

/-- The states at the variance `γ` and the states of the library at the same variance have the same
real part of the inverse of `C` and the same `β`. -/
private theorem cpp_data_realL (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ Y : ℝ)
    (p : (Site l → ℝ) × ℝ) :
    realL (Anderson2D.Stage.baseData H0 E γ Y p (rootField' H0 E γ p)) =
        realL (conjPassiveProb_state H0 E 𝔪 γ Y p) ∧
      (Anderson2D.Stage.baseData H0 E γ Y p (rootField' H0 E γ p)).β =
        (conjPassiveProb_state H0 E 𝔪 γ Y p).β := by
  have e : Anderson2D.Stage.baseData H0 E γ Y p (rootField' H0 E γ p) =
      Anderson2D.Stage.conjPassiveProb_state H0 E γ Y p := by
    simp only [Anderson2D.Stage.conjPassiveProb_state, Anderson2D.Stage.baseBranch]
  have eβ : (Anderson2D.Stage.conjPassiveProb_state H0 E γ Y p).β =
      (conjPassiveProb_state H0 E 𝔪 γ Y p).β := by rw [cpp_lib_β, cpp_state_β]
  have eν : (Anderson2D.Stage.conjPassiveProb_state H0 E γ Y p).ν =
      (conjPassiveProb_state H0 E 𝔪 γ Y p).ν := by rw [cpp_lib_ν, cpp_state_ν]
  have eG : (Anderson2D.Stage.conjPassiveProb_state H0 E γ Y p).G =
      (conjPassiveProb_state H0 E 𝔪 γ Y p).G := by rw [cpp_lib_G, cpp_state_G]
  rw [e]
  exact ⟨cpp_realL_congr eβ eν eG, eβ⟩

private theorem cpq_passRate {𝔟 ag w w' : ℝ} (hag : 0 < ag) (hw : w ≤ w') :
    0 < passRate 𝔟 ag w ∧ passRate 𝔟 ag w ≤ ag ∧ passRate 𝔟 ag w' ≤ passRate 𝔟 ag w := by
  unfold passRate
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> linarith
  · split_ifs <;> linarith
  · split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hw.trans h1) h2
    · linarith
    · exact le_rfl

private theorem cpq_mono {d : RespData l} {φ : Site l → ℝ} {r v Q Q' : ℝ} (hQ : 0 ≤ Q)
    (hQQ : Q ≤ Q') (h : ConjPassivePath_Cap d φ r v Q) : ConjPassivePath_Cap d φ r v Q' :=
  fun σ hσ => conjPassiveCol_opLe_mono (h σ hσ) hQ hQQ

/-- The moving exponent of §18.2 [inw:12.2] at the time `t` of a stage is a multiple `θ` of the one
frozen at the time `i ≤ t`, `0 ≤ θ ≤ e^{−3b(t−i)/16}`, with the rates of the shift `v` at both
times. -/
private theorem cpq_own {d₀ d : RespData l} {ζm sF 𝔟 s₀ b ag i t v : ℝ} (hζ : 0 < ζm)
    (h𝔟 : 0 ≤ 𝔟) (hb : 0 < b) (hag : 0 < ag) (hit : i ≤ t) (hh0 : 0 ≤ d₀.h)
    (hh : d.h = d₀.h * Real.exp (-(t - i))) (hβ : 0 < d.β) (hββ : d.β ≤ d₀.β) (hv : 0 ≤ v) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.exp (-(3 * b * (t - i) / 16)) ∧
      ∀ F : Site l → ℝ, (∀ x, 0 ≤ F x) → ∀ (L : Matrix (Site l) (Site l) ℝ) (σ w : ℝ),
        conjPassiveCol_T L (conjPassiveCol_phi d b (capLen 𝔟 s₀ t) F)
          (σ * conjPassivePath_rate 𝔟 ag b (zetaRamp ζm sF t) d v) w =
        conjPassiveCol_T L (conjPassiveCol_phi d₀ b (capLen 𝔟 s₀ i) F)
          (θ * (σ * conjPassivePath_rate 𝔟 ag b (zetaRamp ζm sF i) d₀ v)) w := by
  obtain ⟨θ, h1, h2, h3⟩ := conjPassiveStart_ramp (d₀ := d₀) (d := d) (sF := sF) (s₀ := s₀) hζ h𝔟 hb
    hit hh0 hh
  have hθ0 : 0 < θ := (Real.exp_pos _).trans_le h1
  have hw : passiveWidth d₀.β v ≤ passiveWidth d.β v := by
    unfold passiveWidth
    have : v / d₀.β ≤ v / d.β := div_le_div_of_nonneg_left hv hβ hββ
    linarith
  obtain ⟨hp0, -, hp⟩ := cpq_passRate (𝔟 := 𝔟) hag hw
  obtain ⟨hp0', -, -⟩ := cpq_passRate (𝔟 := 𝔟) hag (le_refl (passiveWidth d.β v))
  set p := passRate 𝔟 ag (passiveWidth d₀.β v) with hpd
  set p' := passRate 𝔟 ag (passiveWidth d.β v) with hpd'
  refine ⟨θ * (p' / p), by positivity, ?_, fun F hF L σ w => ?_⟩
  · refine le_trans ?_ h2
    exact mul_le_of_le_one_right hθ0.le ((div_le_one hp0).2 hp)
  · have e1 : conjPassiveCol_T L (conjPassiveCol_phi d b (capLen 𝔟 s₀ t) F)
        (σ * conjPassivePath_rate 𝔟 ag b (zetaRamp ζm sF t) d v) w =
        conjPassiveCol_T L (fun x => zetaRamp ζm sF t ^ b *
          conjPassiveCol_phi d b (capLen 𝔟 s₀ t) F x) (σ * p') w := by
      rw [conjPassiveStart_T_scale]
      congr 1
      unfold conjPassivePath_rate
      rw [← hpd']
      ring
    have e2 : (fun x => zetaRamp ζm sF t ^ b * conjPassiveCol_phi d b (capLen 𝔟 s₀ t) F x) =
        fun x => (θ * zetaRamp ζm sF i ^ b) * conjPassiveCol_phi d₀ b (capLen 𝔟 s₀ i) F x := by
      funext x
      rw [h3 F hF x]
      ring
    rw [e1, e2, conjPassiveStart_T_scale]
    congr 1
    unfold conjPassivePath_rate
    rw [← hpd]
    field_simp

private theorem cpq_sign {σ : ℝ} (h : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases h with rfl | rfl <;> simp

private theorem cpq_sign_mul {σ σ' : ℝ} (h : σ = 1 ∨ σ = -1) (h' : σ' = 1 ∨ σ' = -1) :
    σ' * σ = 1 ∨ σ' * σ = -1 := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> norm_num

/-- `e² ≤ 8`. -/
private theorem cpq_exp_two : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [e]
  nlinarith [Real.exp_pos 1]

/-- What a node `t` of a stage carries (§18.2 [inw:12.2]): the potential is in the domain of the
root field, the field is within `δ₀` of `m/Y`, and the inputs of the step hold for the moving
exponent. -/
def ConjPassivePath_Pt (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) (Fam : Finset (Site l → ℝ)) (ζm b a₀ Cq Lq δ₀ sF : ℝ) (t : ℕ) :
    Prop :=
  let d := conjPassivePath_state H0 E 𝔪 γ m g ω t
  (gridX g γ t ω, gridTime g t) ∈ rootDomain' H0 E γ ∧
    (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ δ₀) ∧
    ∀ F ∈ Fam, ConjPassiveStart_Base d (conjPassivePath_phi 𝔟 b g d t F)
      (a₀ * zetaRamp ζm sF (gridTime g t) ^ b) 𝔟 Cq Lq 4 2

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The states of a path of potentials at two nodes `i ≤ t`: `β` and `h` decay by `e^{−(s_t−s_i)}`,
the mass scale is the same. -/
theorem conjPassivePath_beta (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) {i t : ℕ} (hit : i ≤ t) (hγ : 0 < γ)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) :
    let d₀ := conjPassivePath_state H0 E 𝔪 γ m g ω i
    let d := conjPassivePath_state H0 E 𝔪 γ m g ω t
    0 < d.β ∧ 0 < d₀.β ∧ 0 < d₀.h ∧ d.m = d₀.m ∧
      d.β = d₀.β * Real.exp (-(gridTime g t - gridTime g i)) ∧
      d.h = d₀.h * Real.exp (-(gridTime g t - gridTime g i)) ∧ d.β ≤ d₀.β := by
  dsimp only
  have hβ : ∀ s, (conjPassivePath_state H0 E 𝔪 γ m g ω s).β =
      m.im ^ 2 * γ * Real.exp (-gridTime g s) := fun s => by
    rw [cpp_path_state, cpp_state_β]
    unfold remVar
    ring
  have hm : ∀ s, (conjPassivePath_state H0 E 𝔪 γ m g ω s).m = 𝔪 / m.im := fun s => by
    rw [cpp_path_state, cpp_state_m]
  have hpos : ∀ s, 0 < (conjPassivePath_state H0 E 𝔪 γ m g ω s).β := fun s => by
    rw [hβ]; positivity
  have hm0 : 0 < (conjPassivePath_state H0 E 𝔪 γ m g ω i).m := by
    rw [hm]; positivity
  have e : (conjPassivePath_state H0 E 𝔪 γ m g ω t).β =
      (conjPassivePath_state H0 E 𝔪 γ m g ω i).β *
        Real.exp (-(gridTime g t - gridTime g i)) := by
    rw [hβ, hβ, mul_assoc _ (Real.exp _), ← Real.exp_add]
    ring_nf
  have hmm : (conjPassivePath_state H0 E 𝔪 γ m g ω t).m =
      (conjPassivePath_state H0 E 𝔪 γ m g ω i).m := by
    rw [hm, hm]
  refine ⟨hpos t, hpos i, div_pos (hpos i) hm0, hmm, e, ?_, ?_⟩
  · unfold RespData.h
    rw [e, hmm]
    ring
  · rw [e]
    refine mul_le_of_le_one_right (hpos i).le (Real.exp_le_one_iff.2 ?_)
    linarith [stb_time_mono g hit]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state at a node of the domain of the root field is a root state. -/
private theorem conjPassivePath_root {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E 𝔪 γ : ℝ} {m : ℂ} (hγ : 0 < γ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} {t : ℕ} (h : (gridX g γ t ω, gridTime g t) ∈ rootDomain' H0 E γ) :
    RootState (conjPassivePath_state H0 E 𝔪 γ m g ω t) := by
  rw [cpp_path_state]
  exact (cpp_dom_state (𝔪 := 𝔪) (Y := m.im) hH h𝔪 hγ hY h).1

section Window

variable {H₀ b a₀ Cq Lq Lp L₂ L₃ ag 𝔟 ζm δ₀ δ E 𝔪 γ Cp : ℝ} {m : ℂ} {g : GridNodes n}
  {k : ℕ → ℕ} {ω : GridSpace (Site l) n Ωs} {Fam : Finset (Site l → ℝ)}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
  {Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ)} {e₀ e₁ : ℤ} {J : ℕ}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The width at a later time of a window of length two is at most `8` times the width at its
start, and at least that width. -/
private theorem cpq_width (H0 : Matrix (Site l) (Site l) ℂ) (hγ : 0 < γ) (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im)
    {i t : ℕ} (hit : i ≤ t) (h2 : gridTime g t - gridTime g i ≤ 2) {v : ℝ} (hv : 0 ≤ v) :
    passiveWidth (conjPassivePath_state H0 E 𝔪 γ m g ω i).β v ≤
        passiveWidth (conjPassivePath_state H0 E 𝔪 γ m g ω t).β v ∧
      passiveWidth (conjPassivePath_state H0 E 𝔪 γ m g ω t).β v ≤
        8 * passiveWidth (conjPassivePath_state H0 E 𝔪 γ m g ω i).β v := by
  obtain ⟨h1, h3, -, -, h4, -, h5⟩ := conjPassivePath_beta H0 E 𝔪 γ m g ω hit hγ h𝔪 hY
  unfold passiveWidth
  refine ⟨?_, ?_⟩
  · have := div_le_div_of_nonneg_left hv h1 h5
    linarith
  · have h6 : v / (conjPassivePath_state H0 E 𝔪 γ m g ω t).β =
        v / (conjPassivePath_state H0 E 𝔪 γ m g ω i).β *
          Real.exp (gridTime g t - gridTime g i) := by
      rw [h4, Real.exp_neg]
      field_simp
    have h7 : Real.exp (gridTime g t - gridTime g i) ≤ 8 :=
      (Real.exp_le_exp.2 h2).trans cpq_exp_two
    have h8 : 0 ≤ v / (conjPassivePath_state H0 E 𝔪 γ m g ω i).β := div_nonneg hv h3.le
    rw [h6]
    nlinarith

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One window of the passive conjugation (§18.2 [inw:12.2]): from the caps `L_p` at its start for
every shift of the dyadic grid, the frozen caps `8L_pe^{2H₀}` at every node of the window, by
induction over the nodes. The induction runs over all shifts together, since a width above `𝔟^θ`
uses the tenfold rate at one smaller shift. -/
private theorem cpq_window (hC : ConjPassivePath_Const (l := l) H₀ b a₀ Cq Lq Lp L₂ L₃ ag 𝔟)
    (hγ : 0 < γ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 0 < 𝔟) (hb : 0 < b) (hb1 : b ≤ 1)
    (hζm : 0 < ζm) (hδ₀ : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1 / 32) (hδ₀δ : 4 * δ₀ ≤ δ) (hδ8 : δ ≤ 1 / 8)
    (hδL : 5 * Lp * Real.exp (2 * H₀) * δ ≤ 1 / 8) (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hFam : ∀ F ∈ Fam, LipOne F)
    (hω : ω ∈ conjPassiveProb_tests E 𝔪 γ 𝔟 m Cp Lp L₂ L₃ (5 * Lp * Real.exp (2 * H₀)) δ g k Idx ℰ
        J)
    {a : ℕ} (ha : a < conjPassiveProb_count g k J)
    (hkJ : k J ≤ conjPassiveProb_win g k J a)
    (hlen : gridTime g (conjPassiveProb_win g k J (a + 1)) -
      gridTime g (conjPassiveProb_win g k J a) ≤ 2) {i : ℕ}
    (hpt : ∀ t, k J ≤ t → t ≤ i → ConjPassivePath_Pt (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ 𝔟 m g ω Fam
      ζm b a₀ Cq Lq δ₀ (gridTime g (k J)) t)
    (hnode : ∀ t, k J ≤ t → t < i → ConjPassiveProb_Node m (𝔟 ^ (-(dExp / 12))) Cp
      (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω t))
    (he₀ : (2 : ℝ) ^ e₀ ≤ (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω
      (conjPassiveProb_win g k J a)).β / 2)
    (hidx : ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → e ≤ e₁ → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let u := conjPassiveProb_win g k J a
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω u
      (conjPassivePath_phi 𝔟 b g d u F, σ * conjPassivePath_rate 𝔟 ag b
        (zetaRamp ζm (gridTime g (k J)) (gridTime g u)) d ((2 : ℝ) ^ e), (2 : ℝ) ^ e) ∈ Idx u)
    (hstart : ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → e ≤ e₁ →
      let u := conjPassiveProb_win g k J a
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω u
      ConjPassivePath_Cap d (conjPassivePath_phi 𝔟 b g d u F) (conjPassivePath_rate 𝔟 ag b
        (zetaRamp ζm (gridTime g (k J)) (gridTime g u)) d ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) Lp) :
    ∀ t, conjPassiveProb_win g k J a ≤ t → t ≤ conjPassiveProb_win g k J (a + 1) → t ≤ i →
      ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → e ≤ e₁ →
      let u := conjPassiveProb_win g k J a
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω u
      L₃ ≤ passiveWidth d.β ((2 : ℝ) ^ e) →
      ConjPassivePath_Cap (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω t)
        (conjPassivePath_phi 𝔟 b g d u F) (conjPassivePath_rate 𝔟 ag b
          (zetaRamp ζm (gridTime g (k J)) (gridTime g u)) d ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e)
        (8 * Lp * Real.exp (2 * H₀)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro hut htu hti F hF e he he' u d hL₃ σ hσ
  set H0 := stageBaseE m.im ℰ ω (J + 1) with hH0
  have hH : RealSym H0 := passDiagTests_base_realSym m.im ℰ hs ω (J + 1)
  set ζ := zetaRamp ζm (gridTime g (k J)) (gridTime g u) with hζd
  have hζ0 : 0 < ζ := lt_min one_pos (mul_pos hζm (Real.exp_pos _))
  have hZ0 : 0 < ζ ^ b := Real.rpow_pos_of_pos hζ0 _
  have hv0 : (0 : ℝ) ≤ (2 : ℝ) ^ e := by positivity
  have hLp0 : 0 < Lp := by linarith [hC.Lp4]
  have hagr : |σ * conjPassivePath_rate 𝔟 ag b ζ d ((2 : ℝ) ^ e)| ≤ ag * ζ ^ b := by
    obtain ⟨h1, h2, -⟩ := cpq_passRate (𝔟 := 𝔟) hC.ag0 (le_refl (passiveWidth d.β ((2 : ℝ) ^ e)))
    rw [abs_mul, cpq_sign hσ, one_mul, conjPassivePath_rate, abs_of_pos (mul_pos h1 hZ0)]
    exact mul_le_mul_of_nonneg_right h2 hZ0.le
  have hui : u ≤ i := hut.trans hti
  have hroot : ∀ t', k J ≤ t' → t' ≤ i →
      RootState (conjPassivePath_state H0 E 𝔪 γ m g ω t') := fun t' h1 h2 =>
    conjPassivePath_root hH hγ h𝔪 hY (hpt t' h1 h2).1
  have hratio : ∀ t', u ≤ t' → t' ≤ t → ∀ x, |d.y x /
      (conjPassivePath_state H0 E 𝔪 γ m g ω t').y x - 1| ≤ δ := fun t' h1 h2 x => by
    obtain ⟨-, -, -, hm, hβ, -, -⟩ := conjPassivePath_beta H0 E 𝔪 γ m g ω h1 hγ h𝔪 hY
    have h3 := stb_time_mono g h1
    have h4 := stb_time_mono g (h2.trans htu)
    have hwin := (conjPassiveStart_win (hroot u hkJ hui) hY hβ hm (by linarith) (by linarith) hδ₀
      hδ₀1 (hpt u hkJ hui).2.1 (hpt t' (hkJ.trans h1) (h2.trans hti)).2.1).1
    exact (hwin.2.2.2.2.2.2.2.2.2 x).trans hδ₀δ
  refine conjPassiveProb_use h𝔪 hγ hY hLp0.le (by linarith) hδ8 hδL hs hω ha hv0
    (hidx F hF e he he' σ hσ) hlen hut htu (hpt u hkJ hui).1 hL₃ (hstart F hF e he he' σ hσ)
    (fun t' h1 h2 => ⟨(hpt t' (hkJ.trans h1) (by omega)).1, hnode t' (hkJ.trans h1) (by omega),
      hratio t' h1 h2.le, fun σ' hσ' => ?_⟩) (hpt t (hkJ.trans hut) hti).1 (hratio t hut le_rfl)
  -- the provisional bounds at an earlier node of the window
  have ht2 : gridTime g t' - gridTime g u ≤ 2 := by
    have := stb_time_mono g (h2.le.trans htu)
    linarith
  obtain ⟨-, -, hh0, -, -, hh, -⟩ := conjPassivePath_beta H0 E 𝔪 γ m g ω h1 hγ h𝔪 hY
  have hLip := hFam F hF
  have hbase : ConjPassiveStart_Base (conjPassivePath_state H0 E 𝔪 γ m g ω t')
      (conjPassivePath_phi 𝔟 b g d u F) (a₀ / Real.exp 1 * ζ ^ b) 𝔟 Cq Lq 4 2 :=
    conjPassiveStart_frozen hζm h𝔟.le hb hb1 (stb_time_mono g h1) (by linarith) hh0.le hh
      hC.a₀0.le hC.Lq0 hLip.1
      ((hpt t' (hkJ.trans h1) (by omega)).2.2 F hF)
  obtain ⟨hw1, hw2⟩ := cpq_width (E := E) (g := g) (ω := ω) H0 hγ h𝔪 hY h1 ht2 hv0
  refine hC.gate _ _ (ζ ^ b) _ _ hZ0 hbase hagr hv0 (hL₃.trans hw1) (fun σ'' hσ'' => ?_) ?_ σ' hσ'
  · have h3 := ih t' h2 h1 (h2.le.trans htu) (by omega) F hF e he he' hL₃ (σ'' * σ)
      (cpq_sign_mul hσ hσ'')
    rw [mul_assoc] at h3
    exact conjPassiveCol_opLe_mono h3 (by positivity) hC.cap
  · rcases le_or_gt (passiveWidth d.β ((2 : ℝ) ^ e)) (𝔟 ^ (1e-16 : ℝ)) with h3 | h3
    · exact Or.inl (hw2.trans (by linarith))
    · -- one smaller shift with a width near `𝔟^θ`
      right
      have hβ : 0 < d.β := (hroot u hkJ hui).1
      have hθ2 : 2 ≤ 𝔟 ^ (1e-16 : ℝ) := by linarith [hC.thr, hC.L31]
      set B := 𝔟 ^ (1e-16 : ℝ) with hB
      have hv1 : 0 < d.β * (B - 1) := mul_pos hβ (by linarith)
      obtain ⟨e', h4, h5⟩ := exists_mem_Ico_zpow hv1 (one_lt_two : (1 : ℝ) < 2)
      rw [zpow_add_one₀ two_ne_zero] at h5
      have hle : (2 : ℝ) ^ e' < (2 : ℝ) ^ e := by
        refine lt_of_le_of_lt h4 ?_
        unfold passiveWidth at h3
        rw [← lt_div_iff₀' hβ]
        linarith
      have hee : e' ≤ e := ((zpow_lt_zpow_iff_right₀ one_lt_two).1 hle).le
      have he0' : e₀ ≤ e' := by
        have h6 : (2 : ℝ) ^ e₀ < (2 : ℝ) ^ (e' + 1) := by
          rw [zpow_add_one₀ two_ne_zero]
          have : d.β / 2 ≤ d.β * (B - 1) := by nlinarith
          linarith [he₀]
        have := (zpow_lt_zpow_iff_right₀ one_lt_two).1 h6
        omega
      have hw3 : passiveWidth d.β ((2 : ℝ) ^ e') ≤ B := by
        unfold passiveWidth
        have : (2 : ℝ) ^ e' / d.β ≤ B - 1 := by
          rw [div_le_iff₀ hβ]
          linarith
        linarith
      have hw4 : B / 2 ≤ passiveWidth d.β ((2 : ℝ) ^ e') := by
        unfold passiveWidth
        have : (B - 1) / 2 ≤ (2 : ℝ) ^ e' / d.β := by
          rw [le_div_iff₀ hβ]
          linarith
        linarith
      obtain ⟨hw5, -⟩ := cpq_width (E := E) (g := g) (ω := ω) H0 hγ h𝔪 hY h1 ht2
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e')
      refine ⟨(2 : ℝ) ^ e', by positivity, hle.le, hw4.trans hw5, fun σ'' hσ'' => ?_⟩
      have h6 := ih t' h2 h1 (h2.le.trans htu) (by omega) F hF e' he0' (hee.trans he')
        (by linarith [hC.thr]) (σ'' * σ) (cpq_sign_mul hσ hσ'')
      have e1 : σ'' * (10 * (σ * conjPassivePath_rate 𝔟 ag b ζ d ((2 : ℝ) ^ e))) =
          σ'' * σ * conjPassivePath_rate 𝔟 ag b ζ d ((2 : ℝ) ^ e') := by
        unfold conjPassivePath_rate passRate
        rw [ite_eq_right (not_le.2 h3), ite_eq_left hw3]
        ring
      rw [e1]
      exact conjPassiveCol_opLe_mono h6 (by positivity) hC.cap

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One stage of the passive conjugation (18.2) [eq:W22] (§18.2), on the tests of the stage and the
increment test: if every node up to `i` carries its inputs, every earlier node the node conditions,
and the start of the stage the caps `L_p` at every dyadic shift from `2^{e₀}` on, then the caps `L₂`
hold at every node up to `i`, for the moving exponent and its rates, and at the end of the stage the
caps `L_p/2`. -/
private theorem conjPassivePath_stage (hC : ConjPassivePath_Const (l := l) H₀ b a₀ Cq Lq Lp L₂ L₃
    ag 𝔟)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (h𝔪0 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 0 < 𝔟) (hb : 0 < b) (hb1 : b ≤
        1) (hζm : 0 < ζm)
    (hδ₀ : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1 / 32) (hδ₀δ : 4 * δ₀ ≤ δ) (hδ8 : δ ≤ 1 / 8)
    (hδL : 5 * Lp * Real.exp (2 * H₀) * δ ≤ 1 / 8) (hδLp : 64 * Lp * δ₀ ≤ 1)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hFam : ∀ F ∈ Fam, LipOne F)
    (hω : ω ∈ conjPassiveProb_tests E 𝔪 γ 𝔟 m Cp Lp L₂ L₃ (5 * Lp * Real.exp (2 * H₀)) δ g k Idx ℰ
        J)
    (hincr : ω ∈ conjPassiveTail_incr (l := l) (Ωs := Ωs) γ g k J)
    (hw0 : conjPassiveProb_win g k J 0 = k J)
    (hwq : conjPassiveProb_win g k J (conjPassiveProb_count g k J) = k (J + 1))
    (hwin : ∀ a < conjPassiveProb_count g k J, k J ≤ conjPassiveProb_win g k J a ∧
      conjPassiveProb_win g k J a < conjPassiveProb_win g k J (a + 1) ∧
      conjPassiveProb_win g k J (a + 1) ≤ k (J + 1) ∧
      1 ≤ gridTime g (conjPassiveProb_win g k J (a + 1)) -
        gridTime g (conjPassiveProb_win g k J a) ∧
      gridTime g (conjPassiveProb_win g k J (a + 1)) - gridTime g (conjPassiveProb_win g k J a) ≤ 2)
    {i : ℕ} (hJi : k J ≤ i) (hiJ : i ≤ k (J + 1))
    (hlen : 1 ≤ gridTime g (k (J + 1)) - gridTime g (k J))
    (hpt : ∀ t, k J ≤ t → t ≤ i → ConjPassivePath_Pt (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ 𝔟 m g ω Fam
      ζm b a₀ Cq Lq δ₀ (gridTime g (k J)) t)
    (hnode : ∀ t, k J ≤ t → t < i → ConjPassiveProb_Node m (𝔟 ^ (-(dExp / 12))) Cp
      (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω t))
    (he₀ : ∀ t, k J ≤ t → t ≤ i → (2 : ℝ) ^ e₀ ≤
      (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω t).β / 2)
    (he₁ : ∀ e : ℤ, e₁ < e → 1 + 2 * (‖m‖ + m.im) ≤ (2 : ℝ) ^ e / (32 * Lp * m.im))
    (hidx : ∀ a < conjPassiveProb_count g k J, ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → e ≤ e₁ →
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let u := conjPassiveProb_win g k J a
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω u
      (conjPassivePath_phi 𝔟 b g d u F, σ * conjPassivePath_rate 𝔟 ag b
        (zetaRamp ζm (gridTime g (k J)) (gridTime g u)) d ((2 : ℝ) ^ e), (2 : ℝ) ^ e) ∈ Idx u)
    (hstart : ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e →
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω (k J)
      ConjPassivePath_Cap d (conjPassivePath_phi 𝔟 b g d (k J) F) (conjPassivePath_rate 𝔟 ag b
        (zetaRamp ζm (gridTime g (k J)) (gridTime g (k J))) d ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) Lp) :
    (∀ t, k J ≤ t → t ≤ i → ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e →
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω t
      ConjPassivePath_Cap d (conjPassivePath_phi 𝔟 b g d t F) (conjPassivePath_rate 𝔟 ag b
        (zetaRamp ζm (gridTime g (k J)) (gridTime g t)) d ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) L₂) ∧
    (i = k (J + 1) → ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e →
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω i
      ConjPassivePath_Cap d (conjPassivePath_phi 𝔟 b g d i F) (conjPassivePath_rate 𝔟 ag b
        (zetaRamp ζm (gridTime g (k J)) (gridTime g i)) d ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e)
          (Lp / 2)) := by
  set H0 := stageBaseE m.im ℰ ω (J + 1) with hH0
  have hH : RealSym H0 := passDiagTests_base_realSym m.im ℰ hs ω (J + 1)
  set q := conjPassiveProb_count g k J with hq
  set u := conjPassiveProb_win g k J with hu
  set D := conjPassivePath_state H0 E 𝔪 γ m g ω with hD
  set ζ : ℕ → ℝ := fun t => zetaRamp ζm (gridTime g (k J)) (gridTime g t) with hζ
  have hLp0 : 0 < Lp := by linarith [hC.Lp4]
  have hexp1 : 1 ≤ Real.exp (2 * H₀) := Real.one_le_exp (by linarith [hC.H0])
  have h8 : 8 * Lp ≤ 8 * Lp * Real.exp (2 * H₀) := le_mul_of_one_le_right (by positivity) hexp1
  have hL₂ : 8 * Lp ≤ L₂ := h8.trans hC.cap
  have hZ : ∀ t, 0 < ζ t ^ b := fun t =>
    Real.rpow_pos_of_pos (lt_min one_pos (mul_pos hζm (Real.exp_pos _))) _
  have hroot : ∀ t, k J ≤ t → t ≤ i → RootState (D t) := fun t h1 h2 =>
    conjPassivePath_root hH hγ h𝔪0 hY (hpt t h1 h2).1
  have hsym : ∀ t, k J ≤ t → t ≤ i → (realL (D t)).IsSymm := fun t h1 h2 =>
    (conjPassiveCol_lap _ (hroot t h1 h2)).1
  have hW0 : ∀ t, k J ≤ t → t ≤ i → ∀ e : ℤ, 1 ≤ passiveWidth (D t).β ((2 : ℝ) ^ e) :=
    fun t h1 h2 e => by
      unfold passiveWidth
      have : 0 < (2 : ℝ) ^ e / (D t).β := div_pos (by positivity) (hroot t h1 h2).1
      linarith
  -- the passage from a frozen to a moving exponent
  have hmove : ∀ s t, k J ≤ s → s ≤ t → t ≤ i → ∀ e : ℤ, ∃ θ : ℝ, 0 ≤ θ ∧
      θ ≤ Real.exp (-(3 * b * (gridTime g t - gridTime g s) / 16)) ∧
      ∀ F ∈ Fam, ∀ (L : Matrix (Site l) (Site l) ℝ) (σ w : ℝ),
        conjPassiveCol_T L (conjPassivePath_phi 𝔟 b g (D t) t F)
          (σ * conjPassivePath_rate 𝔟 ag b (ζ t) (D t) ((2 : ℝ) ^ e)) w =
        conjPassiveCol_T L (conjPassivePath_phi 𝔟 b g (D s) s F)
          (θ * (σ * conjPassivePath_rate 𝔟 ag b (ζ s) (D s) ((2 : ℝ) ^ e))) w := by
    intro s t h1 h2 h3 e
    obtain ⟨h4, h5, h6, -, -, h7, h9⟩ := conjPassivePath_beta H0 E 𝔪 γ m g ω h2 hγ h𝔪0 hY
    obtain ⟨θ, h10, h11, h12⟩ := cpq_own (𝔟 := 𝔟) (sF := gridTime g (k J))
      (s₀ := dExp * Real.log 𝔟) (ag := ag) hζm h𝔟.le hb hC.ag0 (stb_time_mono g h2) h6.le h7 h4 h9
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e)
    exact ⟨θ, h10, h11, fun F hF L σ w => h12 F (hFam F hF).1 L σ w⟩
  have hθ1 : ∀ s t, s ≤ t → Real.exp (-(3 * b * (gridTime g t - gridTime g s) / 16)) ≤ 1 :=
    fun s t h => Real.exp_le_one_iff.2 (by
      have := sub_nonneg.2 (stb_time_mono g h)
      have : 0 ≤ 3 * b * (gridTime g t - gridTime g s) := by positivity
      linarith)
  -- the frozen caps move to the moving exponent, and reset after unit time
  have hkeep : ∀ s t, k J ≤ s → s ≤ t → t ≤ i → ∀ F ∈ Fam, ∀ e : ℤ, ∀ Q : ℝ, 1 ≤ Q →
      ConjPassivePath_Cap (D t) (conjPassivePath_phi 𝔟 b g (D s) s F)
        (conjPassivePath_rate 𝔟 ag b (ζ s) (D s) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) Q →
      ConjPassivePath_Cap (D t) (conjPassivePath_phi 𝔟 b g (D t) t F)
        (conjPassivePath_rate 𝔟 ag b (ζ t) (D t) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) Q := by
    intro s t h1 h2 h3 F hF e Q hQ h σ hσ
    obtain ⟨θ, h4, h5, h6⟩ := hmove s t h1 h2 h3 e
    rw [h6 F hF]
    exact conjPassiveStart_rate_le (hsym t (h1.trans h2) h3)
      (by linarith [hW0 t (h1.trans h2) h3 e]) h4 (h5.trans (hθ1 s t h2)) hQ (h σ hσ)
  have hreset : ∀ s t, k J ≤ s → s ≤ t → t ≤ i → 1 ≤ gridTime g t - gridTime g s →
      ∀ F ∈ Fam, ∀ e : ℤ,
      ConjPassivePath_Cap (D t) (conjPassivePath_phi 𝔟 b g (D s) s F)
        (conjPassivePath_rate 𝔟 ag b (ζ s) (D s) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e)
        (8 * Lp * Real.exp (2 * H₀)) →
      ConjPassivePath_Cap (D t) (conjPassivePath_phi 𝔟 b g (D t) t F)
        (conjPassivePath_rate 𝔟 ag b (ζ t) (D t) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) (Lp / 2) := by
    intro s t h1 h2 h3 h1t F hF e h σ hσ
    obtain ⟨θ, h4, h5, h6⟩ := hmove s t h1 h2 h3 e
    rw [h6 F hF]
    refine hC.reset _ _ _ _ _ (hsym t (h1.trans h2) h3) (by linarith [hW0 t (h1.trans h2) h3 e])
      h4 (h5.trans (Real.exp_le_exp.2 ?_)) (h σ hσ)
    have : 3 * b * 1 ≤ 3 * b * (gridTime g t - gridTime g s) :=
      mul_le_mul_of_nonneg_left h1t (by positivity)
    linarith
  -- bounded widths
  have hbdd : ∀ t, k J ≤ t → t ≤ i → ∀ F ∈ Fam, ∀ e : ℤ,
      passiveWidth (D t).β ((2 : ℝ) ^ e) ≤ 8 * L₃ →
      ConjPassivePath_Cap (D t) (conjPassivePath_phi 𝔟 b g (D t) t F)
        (conjPassivePath_rate 𝔟 ag b (ζ t) (D t) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) 2 := by
    intro t h1 h2 F hF e hw σ hσ
    have h3 := (hpt t h1 h2).2.2 F hF
    have h4 : a₀ / Real.exp 1 * ζ t ^ b ≤ a₀ * ζ t ^ b :=
      mul_le_mul_of_nonneg_right (div_le_self hC.a₀0.le (Real.one_le_exp zero_le_one)) (hZ t).le
    obtain ⟨h5, h6, -⟩ := cpq_passRate (𝔟 := 𝔟) hC.ag0
      (le_refl (passiveWidth (D t).β ((2 : ℝ) ^ e)))
    refine hC.bdd _ _ (ζ t ^ b) _ _ (hZ t)
      (conjPassiveStart_mono h𝔟.le hC.Lq0 h3 h4 le_rfl le_rfl le_rfl le_rfl) (hW0 t h1 h2 e) hw ?_
    rw [abs_mul, cpq_sign hσ, one_mul, conjPassivePath_rate, abs_of_pos (mul_pos h5 (hZ t))]
    refine mul_le_mul_of_nonneg_right ?_ (hZ t).le
    linarith [hC.ag0]
  -- the largest shifts
  have htail : ∀ t, k J ≤ t → t ≤ i → ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → e₁ < e →
      ConjPassivePath_Cap (D t) (conjPassivePath_phi 𝔟 b g (D (k J)) (k J) F)
        (conjPassivePath_rate 𝔟 ag b (ζ (k J)) (D (k J)) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) (3 * Lp) := by
    intro t h1 h2 F hF e he he' σ hσ
    have hν0 := cpp_dom_root hH hγ (hpt (k J) le_rfl hJi).1
    have hν1 := cpp_dom_root hH hγ (hpt t h1 h2).1
    set ν0 := rootField' H0 E γ (gridX g γ (k J) ω, gridTime g (k J)) with hν0d
    set ν1 := rootField' H0 E γ (gridX g γ t ω, gridTime g t) with hν1d
    have hfield : ∀ s, k J ≤ s → s ≤ i → ∀ x,
        ‖rootField' H0 E γ (gridX g γ s ω, gridTime g s) x - m‖ ≤ δ₀ * m.im := fun s h3 h4 x => by
      have h5 := (hpt s h3 h4).2.1 x
      rw [cpp_path_state, cpp_state_ν] at h5
      rwa [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le,
        div_le_iff₀ hY] at h5
    have hf0 : ∀ x, ‖ν0 x - m‖ ≤ δ₀ * m.im := hfield (k J) le_rfl hJi
    have hf1 : ∀ x, ‖ν1 x - m‖ ≤ δ₀ * m.im := hfield t h1 h2
    have him : ∀ ν : Site l → ℂ, (∀ x, ‖ν x - m‖ ≤ δ₀ * m.im) → ∀ x,
        |(ν x).im - m.im| ≤ δ₀ * m.im := fun ν h x => by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (h x)
    have hsz : ∀ (ν : Site l → ℂ) (s : ℝ), 0 ≤ s → (∀ x, ‖ν x - m‖ ≤ δ₀ * m.im) → ∀ x,
        remVar γ s * ‖ν x‖ ≤ ‖m‖ + m.im := fun ν s hs0 h x => by
      have h3 : remVar γ s ≤ 1 := by
        unfold remVar
        have h4 := Real.exp_le_one_iff.2 (neg_nonpos.2 hs0)
        exact (mul_le_mul hγ1 h4 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
      have h4 : ‖ν x‖ ≤ ‖ν x - m‖ + ‖m‖ := by simpa using norm_add_le (ν x - m) m
      have h5 := h x
      have h6 : δ₀ * m.im ≤ m.im := mul_le_of_le_one_left hY.le (by linarith)
      calc remVar γ s * ‖ν x‖ ≤ 1 * ‖ν x‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ ≤ _ := by linarith
    have hhalf : ∀ x, m.im / 2 ≤ (ν0 x).im := fun x => by
      have h3 := (abs_le.1 (him ν0 hf0 x)).1
      nlinarith
    obtain ⟨eR0, eβ0⟩ := cpp_data_realL H0 E 𝔪 γ m.im (gridX g γ (k J) ω, gridTime g (k J))
    obtain ⟨eR1, eβ1⟩ := cpp_data_realL H0 E 𝔪 γ m.im (gridX g γ t ω, gridTime g t)
    rw [← cpp_path_state] at eR0 eβ0 eR1 eβ1
    have hcap0 : OpLe (passiveWidth (Anderson2D.Stage.baseData H0 E γ m.im
          (gridX g γ (k J) ω, gridTime g (k J)) ν0).β ((2 : ℝ) ^ e) •
        conjPassiveCol_T (realL (Anderson2D.Stage.baseData H0 E γ m.im
          (gridX g γ (k J) ω, gridTime g (k J)) ν0))
          (conjPassivePath_phi 𝔟 b g (D (k J)) (k J) F)
          (σ * conjPassivePath_rate 𝔟 ag b (ζ (k J)) (D (k J)) ((2 : ℝ) ^ e))
          (passiveWidth (Anderson2D.Stage.baseData H0 E γ m.im
            (gridX g γ (k J) ω, gridTime g (k J)) ν0).β ((2 : ℝ) ^ e))) Lp := by
      rw [hν0d, eR0, eβ0]
      exact hstart F hF e he σ hσ
    have key := conjPassiveTail_base (Y := m.im) (p := (gridX g γ (k J) ω, gridTime g (k J)))
      (p' := (gridX g γ t ω, gridTime g t)) hH hγ hY hν0 hν1 (stb_time_mono g h1)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e) (ε := 1 / (8 * Lp)) (by positivity)
      ((div_le_one (by positivity)).2 (by linarith [hC.Lp4])) hLp0.le (le_of_eq (by field_simp))
      (fun x => ?_) (fun x => ?_) _ _ hcap0
    · rw [hν1d, eR1, eβ1] at key
      exact key
    · have h3 := hincr t h1 (h2.trans hiJ) x
      have h4 := hsz ν0 _ (stb_time_nonneg g (k J)) hf0 x
      have h5 := hsz ν1 _ (stb_time_nonneg g t) hf1 x
      have h6 := he₁ e he'
      have h7 : (2 : ℝ) ^ e / (32 * Lp * m.im) =
          1 / (8 * Lp) / 2 * ((2 : ℝ) ^ e / m.im ^ 2 * (m.im / 2)) := by
        field_simp
        norm_num
      have h9 : 1 / (8 * Lp) / 2 * ((2 : ℝ) ^ e / m.im ^ 2 * (m.im / 2)) ≤
          1 / (8 * Lp) / 2 * ((2 : ℝ) ^ e / m.im ^ 2 * (ν0 x).im) := by
        have := hhalf x
        gcongr
      calc _ ≤ 1 + 2 * (‖m‖ + m.im) := by
            dsimp only
            linarith
        _ ≤ (2 : ℝ) ^ e / (32 * Lp * m.im) := h6
        _ = _ := h7
        _ ≤ _ := h9
    · have h3 := him ν0 hf0 x
      have h4 := him ν1 hf1 x
      have h5 : |(ν1 x).im - (ν0 x).im| ≤ 2 * δ₀ * m.im := by
        have e1 : (ν1 x).im - (ν0 x).im = ((ν1 x).im - m.im) - ((ν0 x).im - m.im) := by ring
        rw [e1]
        refine (abs_sub _ _).trans ?_
        linarith
      refine h5.trans ?_
      have h6 : 1 / (8 * Lp) / 2 * (m.im / 2) ≤ 1 / (8 * Lp) / 2 * (ν0 x).im :=
        mul_le_mul_of_nonneg_left (hhalf x) (by positivity)
      refine le_trans ?_ h6
      have h7 : 1 / (8 * Lp) / 2 * (m.im / 2) = m.im / (32 * Lp) := by
        field_simp
        norm_num
      rw [h7, le_div_iff₀ (by positivity)]
      nlinarith
  -- the starts of the windows
  have hwstart : ∀ a ≤ q, u a ≤ i → ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → e ≤ e₁ →
      ConjPassivePath_Cap (D (u a)) (conjPassivePath_phi 𝔟 b g (D (u a)) (u a) F)
        (conjPassivePath_rate 𝔟 ag b (ζ (u a)) (D (u a)) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) Lp ∧
      (0 < a → ConjPassivePath_Cap (D (u a)) (conjPassivePath_phi 𝔟 b g (D (u a)) (u a) F)
        (conjPassivePath_rate 𝔟 ag b (ζ (u a)) (D (u a)) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e)
          (Lp / 2)) := by
    intro a
    induction a with
    | zero =>
      intro _ _ F hF e he _
      refine ⟨?_, fun h => absurd h (lt_irrefl _)⟩
      rw [hw0]
      exact hstart F hF e he
    | succ a ih =>
      intro haq hai F hF e he he'
      obtain ⟨h1, h2, h3, h4, h5⟩ := hwin a (by omega)
      have h6 : u a ≤ i := h2.le.trans hai
      have hhalf : ConjPassivePath_Cap (D (u (a + 1)))
          (conjPassivePath_phi 𝔟 b g (D (u (a + 1))) (u (a + 1)) F)
          (conjPassivePath_rate 𝔟 ag b (ζ (u (a + 1))) (D (u (a + 1))) ((2 : ℝ) ^ e))
          ((2 : ℝ) ^ e) (Lp / 2) := by
        rcases le_or_gt L₃ (passiveWidth (D (u a)).β ((2 : ℝ) ^ e)) with h7 | h7
        · refine hreset (u a) (u (a + 1)) h1 h2.le hai h4 F hF e ?_
          exact cpq_window hC hγ h𝔪0 hY h𝔟 hb hb1 hζm hδ₀ hδ₀1 hδ₀δ hδ8 hδL hs hFam hω
            (by omega : a < q) h1 h5 hpt hnode (he₀ _ h1 h6) (hidx a (by omega))
            (fun F hF e he he' => (ih (by omega) h6 F hF e he he').1) (u (a + 1)) h2.le le_rfl hai
            F hF e he he' h7
        · refine cpq_mono (by norm_num) (by linarith [hC.Lp4])
            (hbdd (u (a + 1)) (h1.trans h2.le) hai F hF e ?_)
          obtain ⟨-, h8⟩ := cpq_width (E := E) (g := g) (ω := ω) H0 hγ h𝔪0 hY h2.le h5
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e)
          exact h8.trans (by linarith)
      exact ⟨cpq_mono (by positivity) (by linarith) hhalf, fun _ => hhalf⟩
  refine ⟨fun t h1 h2 F hF e he => ?_, fun hi F hF e he => ?_⟩
  · rcases le_or_gt e e₁ with he' | he'
    · -- the window of the node
      obtain ⟨a, haq, h3, h4⟩ : ∃ a < q, u a ≤ t ∧ t ≤ u (a + 1) := by
        have hq0 : 0 < q := by
          rcases Nat.eq_zero_or_pos q with h | h
          · exfalso
            rw [h, hw0] at hwq
            rw [← hwq] at hlen
            linarith
          · exact h
        by_contra hcon
        push Not at hcon
        have h5 : ∀ a ≤ q, u a ≤ t := by
          intro a
          induction a with
          | zero => intro _; rw [hw0]; exact h1
          | succ a ih => intro ha; exact (hcon a (by omega) (ih (by omega))).le
        have h6 := hcon (q - 1) (by omega) (h5 (q - 1) (by omega))
        rw [show q - 1 + 1 = q by omega, hwq] at h6
        omega
      obtain ⟨h5, h6, h7, h8', h9⟩ := hwin a haq
      have h10 : u a ≤ i := h3.trans h2
      rcases le_or_gt L₃ (passiveWidth (D (u a)).β ((2 : ℝ) ^ e)) with h11 | h11
      · refine cpq_mono (by positivity) hC.cap (hkeep (u a) t h5 h3 h2 F hF e _ (by linarith
          [hC.Lp4]) ?_)
        exact cpq_window hC hγ h𝔪0 hY h𝔟 hb hb1 hζm hδ₀ hδ₀1 hδ₀δ hδ8 hδL hs hFam hω haq h5 h9
          hpt hnode (he₀ _ h5 h10) (hidx a haq)
          (fun F hF e he he' => (hwstart a haq.le h10 F hF e he he').1) t h3 h4 h2 F hF e he he' h11
      · refine cpq_mono (by norm_num) (by linarith [hC.Lp4]) (hbdd t h1 h2 F hF e ?_)
        have h12 := stb_time_mono g h4
        obtain ⟨-, h13⟩ := cpq_width (E := E) (g := g) (ω := ω) H0 hγ h𝔪0 hY h3 (by linarith)
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e)
        exact h13.trans (by linarith)
    · exact cpq_mono (by positivity) (by linarith) (hkeep (k J) t le_rfl h1 h2 F hF e _
        (by linarith [hC.Lp4]) (htail t h1 h2 F hF e he he'))
  · rcases le_or_gt e e₁ with he' | he'
    · have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · exfalso
          rw [h, hw0] at hwq
          rw [← hwq] at hlen
          linarith
        · exact h
      have h1 := (hwstart q le_rfl (by rw [hwq, hi]) F hF e he he').2 hq0
      rw [hwq, ← hi] at h1
      exact h1
    · refine hreset (k J) i le_rfl hJi le_rfl (by rw [hi]; exact hlen) F hF e ?_
      exact cpq_mono (by positivity) (by linarith) (htail i hJi le_rfl F hF e he he')

end Window
end

/-! ### The scalar inputs of the stage induction -/

section

/-- `M ≤ 𝔟` for large `𝔪` when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem cpa_big (Ab M : ℝ) (hAb : 1 ≤ Ab) (hM : 0 < M) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → M ≤ 𝔟 := by
  filter_upwards [eventually_ge_atTop (M ^ Ab)] with 𝔪 h𝔪 𝔟 h𝔟 h𝔪𝔟
  exact (Real.rpow_le_rpow_iff hM.le h𝔟.le (by linarith : (0 : ℝ) < Ab)).1 (h𝔪.trans h𝔪𝔟)

/-- `2^{x log 𝔪} = 𝔪^{x log 2}`. -/
private theorem cpa_two_pow (x 𝔪 : ℝ) (h𝔪 : 0 < 𝔪) :
    (2 : ℝ) ^ (x * Real.log 𝔪) = 𝔪 ^ (x * Real.log 2) := by
  rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos h𝔪]
  exact congrArg Real.exp (by ring)

/-- The two dyadic depths of §18.2 [inw:12.2] for large `𝔪`: `e₀ = −⌈(4B₀ + 8) log 𝔪⌉` lies below
every `β` of the process and `e₁ = ⌈8 log 𝔪⌉` above the bound of the comparison of resolvents,
both of size `O(log 𝔪)`, and `2^{e₁} ≤ 𝔪⁸`. -/
private theorem cpa_exps (c₀ C₀ Lp B₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hLp : 0 < Lp)
    (hB₀ : 0 ≤ B₀) :
    ∀ᶠ 𝔪 : ℝ in atTop, 1 ≤ Real.log 𝔪 ∧ (2 : ℝ) ^ ⌈(4 * B₀ + 8) * Real.log 𝔪⌉₊ ≠ 0 ∧
      ((2 : ℝ) ^ ⌈(4 * B₀ + 8) * Real.log 𝔪⌉₊)⁻¹ ≤ c₀ ^ 2 * 𝔪 ^ (1 - 2 * B₀) / 2 ∧
      (⌈(4 * B₀ + 8) * Real.log 𝔪⌉₊ : ℝ) ≤ (4 * B₀ + 9) * Real.log 𝔪 ∧
      (⌈8 * Real.log 𝔪⌉₊ : ℝ) ≤ (4 * B₀ + 9) * Real.log 𝔪 ∧
      (2 : ℝ) ^ ⌈8 * Real.log 𝔪⌉₊ ≤ 𝔪 ^ 8 ∧
      ∀ Y : ℝ, 0 ≤ Y → Y ≤ C₀ * (2 + Real.log 𝔪) →
        32 * Lp * Y * (1 + 2 * (C₀ * (2 + Real.log 𝔪) + 2 * Y)) ≤
          (2 : ℝ) ^ (⌈8 * Real.log 𝔪⌉₊ + 1) := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hYm : ∀ᶠ 𝔪 : ℝ in atTop, C₀ * (2 + Real.log 𝔪) ≤ 𝔪 := by
    have h1 := (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (2 * C₀) by positivity))
    filter_upwards [h1, eventually_ge_atTop (4 * C₀), eventually_ge_atTop 1] with 𝔪 h1 h2 h3
    rw [Real.norm_of_nonneg (Real.log_nonneg h3), id, Real.norm_of_nonneg (by linarith)] at h1
    have h4 := mul_le_mul_of_nonneg_left h1 hC₀.le
    have h5 : C₀ * (1 / (2 * C₀) * 𝔪) = 𝔪 / 2 := by field_simp
    linarith
  filter_upwards [hYm, eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (2 / c₀ ^ 2),
    eventually_ge_atTop (112 * Lp), eventually_ge_atTop 2] with 𝔪 hY𝔪 he h2c hLp𝔪 h𝔪2
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hlog1 : 1 ≤ Real.log 𝔪 := by
    rw [Real.le_log_iff_exp_le h𝔪0]
    exact he
  have hlog0 : 0 ≤ Real.log 𝔪 := by linarith
  have hpow : ∀ x : ℝ, 0 ≤ x → 𝔪 ^ (x * Real.log 2) ≤ (2 : ℝ) ^ ⌈x * Real.log 𝔪⌉₊ ∧
      (2 : ℝ) ^ ⌈x * Real.log 𝔪⌉₊ ≤ 2 * 𝔪 ^ (x * Real.log 2) := by
    intro x hx
    have hx0 : 0 ≤ x * Real.log 𝔪 := mul_nonneg hx hlog0
    rw [← cpa_two_pow x 𝔪 h𝔪0, ← Real.rpow_natCast]
    constructor
    · exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
    · calc (2 : ℝ) ^ (⌈x * Real.log 𝔪⌉₊ : ℝ) ≤ 2 ^ (x * Real.log 𝔪 + 1) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.ceil_lt_add_one hx0).le
        _ = 2 * 2 ^ (x * Real.log 𝔪) := by rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]
  obtain ⟨hlo, -⟩ := hpow (4 * B₀ + 8) (by linarith)
  obtain ⟨h8lo, h8hi⟩ := hpow 8 (by norm_num)
  have hnat : ∀ k : ℕ, 𝔪 ^ (k : ℝ) = 𝔪 ^ k := fun k => Real.rpow_natCast 𝔪 k
  refine ⟨hlog1, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 𝔪 ^ (2 * B₀) ≤ 𝔪 ^ ((4 * B₀ + 8) * Real.log 2) := by
      refine Real.rpow_le_rpow_of_exponent_le h𝔪1 ?_
      have h0 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith
      have h3 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 4 * B₀ + 8 by linarith)
      linarith
    have h2 : 2 / c₀ ^ 2 * 𝔪 ^ (2 * B₀ - 1) ≤ 𝔪 ^ (2 * B₀) := by
      have h3 : 𝔪 ^ (2 * B₀) = 𝔪 * 𝔪 ^ (2 * B₀ - 1) := by
        nth_rewrite 2 [← Real.rpow_one 𝔪]
        rw [← Real.rpow_add h𝔪0]
        exact congrArg _ (by ring)
      rw [h3]
      exact mul_le_mul_of_nonneg_right h2c (by positivity)
    have h5 : 0 < 2 / c₀ ^ 2 * 𝔪 ^ (2 * B₀ - 1) := by positivity
    refine (inv_anti₀ h5 (h2.trans (h1.trans hlo))).trans (le_of_eq ?_)
    rw [show 1 - 2 * B₀ = -(2 * B₀ - 1) by ring, Real.rpow_neg h𝔪0.le]
    field_simp
  · have h1 := Nat.ceil_lt_add_one (show 0 ≤ (4 * B₀ + 8) * Real.log 𝔪 by positivity)
    have h2 : (4 * B₀ + 9) * Real.log 𝔪 = (4 * B₀ + 8) * Real.log 𝔪 + Real.log 𝔪 := by ring
    linarith
  · have h1 := Nat.ceil_lt_add_one (show 0 ≤ 8 * Real.log 𝔪 by positivity)
    have h2 : 9 * Real.log 𝔪 ≤ (4 * B₀ + 9) * Real.log 𝔪 :=
      mul_le_mul_of_nonneg_right (by linarith) hlog0
    linarith
  · refine h8hi.trans ?_
    have h1 : 𝔪 ^ (8 * Real.log 2) ≤ 𝔪 ^ ((6 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num; linarith)
    rw [hnat] at h1
    have h3 : 2 * 𝔪 ^ 6 ≤ 𝔪 ^ 8 := by
      have e : 𝔪 ^ 8 = 𝔪 ^ 2 * 𝔪 ^ 6 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  · intro Y hY0 hY
    have hYm' : Y ≤ 𝔪 := hY.trans hY𝔪
    have h1 : 𝔪 ^ ((5 : ℕ) : ℝ) ≤ 𝔪 ^ (8 * Real.log 2) :=
      Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num; linarith)
    rw [hnat] at h1
    have h3 : 32 * Lp * Y * (1 + 2 * (C₀ * (2 + Real.log 𝔪) + 2 * Y)) ≤ 224 * Lp * 𝔪 ^ 2 := by
      have h4 : 1 + 2 * (C₀ * (2 + Real.log 𝔪) + 2 * Y) ≤ 7 * 𝔪 := by linarith
      have h5 : 32 * Lp * Y ≤ 32 * Lp * 𝔪 := by gcongr
      have h0 : 0 ≤ C₀ * (2 + Real.log 𝔪) := mul_nonneg hC₀.le (by linarith)
      calc _ ≤ 32 * Lp * 𝔪 * (7 * 𝔪) := mul_le_mul h5 h4 (by linarith) (by positivity)
        _ = 224 * Lp * 𝔪 ^ 2 := by ring
    have h6 : 224 * Lp * 𝔪 ^ 2 ≤ 2 * 𝔪 ^ 5 := by
      have h7 : 112 * Lp ≤ 𝔪 ^ 3 := hLp𝔪.trans (le_self_pow₀ h𝔪1 (by norm_num))
      calc 224 * Lp * 𝔪 ^ 2 = 2 * (112 * Lp) * 𝔪 ^ 2 := by ring
        _ ≤ 2 * 𝔪 ^ 3 * 𝔪 ^ 2 := by gcongr
        _ = 2 * 𝔪 ^ 5 := by ring
    rw [pow_succ]
    linarith

/-- The lower bound of `β = Y²γe^{−s}` up to the time `60 log 𝔪`, from `𝔪^{63} ≤ γl²` and
`l ≤ 𝔪^{B₀+1}`. -/
private theorem cpa_depth {𝔪 γ c₀ B₀ Y s L : ℝ} (h𝔪 : 1 ≤ 𝔪) (hc₀ : 0 < c₀) (hγ : 0 < γ)
    (hL : 0 ≤ L) (hl63 : 𝔪 ^ 63 ≤ γ * L ^ 2) (hlB : L ≤ 𝔪 ^ (B₀ + 1)) (hY : c₀ ≤ Y)
    (hs : s ≤ 60 * Real.log 𝔪) : c₀ ^ 2 * 𝔪 ^ (1 - 2 * B₀) ≤ Y ^ 2 * remVar γ s := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hL2 : L ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
    refine (pow_le_pow_left₀ hL hlB 2).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    exact congrArg _ (by push_cast; ring)
  have h63 : 𝔪 ^ 63 = 𝔪 ^ (61 - 2 * B₀) * 𝔪 ^ (2 * B₀ + 2) := by
    rw [← Real.rpow_add h𝔪0, ← Real.rpow_natCast]
    exact congrArg _ (by push_cast; ring)
  have hγlo : 𝔪 ^ (61 - 2 * B₀) ≤ γ := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos h𝔪0 (2 * B₀ + 2))
    rw [← h63]
    exact hl63.trans (mul_le_mul_of_nonneg_left hL2 hγ.le)
  have hexp : 𝔪 ^ (-(60 : ℝ)) ≤ Real.exp (-s) := by
    rw [Real.rpow_def_of_pos h𝔪0]
    exact Real.exp_le_exp.2 (by linarith)
  have hsplit : 𝔪 ^ (1 - 2 * B₀) = 𝔪 ^ (61 - 2 * B₀) * 𝔪 ^ (-(60 : ℝ)) := by
    rw [← Real.rpow_add h𝔪0]
    exact congrArg _ (by ring)
  rw [remVar, hsplit]
  exact mul_le_mul (pow_le_pow_left₀ hc₀.le hY 2)
    (mul_le_mul hγlo hexp (Real.rpow_nonneg h𝔪0.le _) hγ.le) (by positivity) (sq_nonneg _)

/-- The ramp of §18.2 [inw:12.2] lies between `ζ₋` and `1` after its start. -/
private theorem cpa_ramp {ζm sF s : ℝ} (hζ : 0 < ζm) (hζ1 : ζm ≤ 1) (h : sF ≤ s) :
    ζm ≤ zetaRamp ζm sF s ∧ zetaRamp ζm sF s ≤ 1 :=
  ⟨le_min hζ1 (le_mul_of_one_le_right hζ.le (Real.one_le_exp (by linarith))), min_le_left _ _⟩

/-- A sign has absolute value one. -/
private theorem cpa_sign {σ : ℝ} (h : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases h with rfl | rfl <;> simp

/-- The grid rate of §18.2 [inw:12.2] is positive and at most `ã`. -/
private theorem cpa_passRate (𝔟 ag w : ℝ) (hag : 0 < ag) :
    0 < passRate 𝔟 ag w ∧ passRate 𝔟 ag w ≤ ag := by
  unfold passRate
  constructor <;> split_ifs <;> linarith

/-- The constants of the passive conjugation in the order of §18.2 [inw:12.2], with the start cap
`L_p` above a given bound `M`: `conjPassiveStart_chain` with `L_p = max(L₀, 4, M)`. -/
private theorem cpa_chain (H₀ b aac L₁ Cp τ δ C A M : ℝ) (hH₀ : 0 ≤ H₀) (hb : 0 < b)
    (haac : 0 < aac) (hL₁ : 0 < L₁) (hτ : 0 < τ) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ Lp L₂ L₃ ag ap : ℝ, M ≤ Lp ∧ 4 ≤ Lp ∧ 16 * L₁ < L₂ ∧ 8 * Lp * Real.exp (2 * H₀) < L₂ ∧
      1 ≤ L₃ ∧ 0 < ag ∧ ag ≤ 1 / 10 ∧ 10 * ag ≤ aac ∧ 0 < ap ∧ ap ≤ aac ∧ 10 * ap ≤ ag ∧
      (∀ (l : ℕ) [NeZero l] (M : Matrix (Site l) (Site l) ℝ) (φ : Site l → ℝ) (r w θ : ℝ),
        M.IsSymm → 0 < w → 0 ≤ θ → θ ≤ Real.exp (-(3 * b / 16)) →
        OpLe (w • conjPassiveCol_T M φ r w) (8 * Lp * Real.exp (2 * H₀)) →
        OpLe (w • conjPassiveCol_T M φ (θ * r) w) (Lp / 2)) ∧
      (∀ (l : ℕ) [NeZero l] (d : RespData l) (φ : Site l → ℝ) (Z 𝔟 w r : ℝ), 0 < Z →
        ConjPassiveStart_Base d φ (conjPassiveStart_a₀ aac τ δ b / Real.exp 1 * Z) 𝔟
          (2 * max 1 Cp) (2 * max 1 L₁) 4 2 →
        1 ≤ w → w ≤ 8 * L₃ → |r| ≤ 10 * ag * Z → OpLe (w • conjPassiveCol_T (realL d) φ r w) 2) ∧
      ∃ 𝔟₀ : ℝ, 1 ≤ 𝔟₀ ∧ ∀ 𝔟 : ℝ, 𝔟₀ ≤ 𝔟 →
        (∀ ω ε : ℝ, L₃ ≤ ω → ε ≤ 𝔟 ^ (-(dExp / 12)) →
          C * (1 / Real.sqrt ω + (1 + Real.log (2 * 𝔟 ^ A)) * Real.sqrt ε) ≤
            1 / (4 * Lp * Real.exp (2 * H₀))) ∧
        (∀ (l : ℕ) [NeZero l] (d : RespData l) (φ : Site l → ℝ) (Z r v : ℝ), 0 < Z →
          ConjPassiveStart_Base d φ (conjPassiveStart_a₀ aac τ δ b / Real.exp 1 * Z) 𝔟
            (2 * max 1 Cp) (2 * max 1 L₁) 4 2 →
          |r| ≤ ag * Z → 0 ≤ v → L₃ ≤ passiveWidth d.β v →
          (∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpLe (passiveWidth d.β v •
            conjPassiveCol_T (realL d) φ (σ * r) (passiveWidth d.β v)) L₂) →
          (passiveWidth d.β v ≤ 8 * 𝔟 ^ (1e-16 : ℝ) ∨ ∃ v' : ℝ, 0 ≤ v' ∧ v' ≤ v ∧
            𝔟 ^ (1e-16 : ℝ) / 2 ≤ passiveWidth d.β v' ∧ ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
              OpLe (passiveWidth d.β v' •
                conjPassiveCol_T (realL d) φ (σ * (10 * r)) (passiveWidth d.β v')) L₂) →
          ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
            ConjPassiveDil_Caps d φ (σ * r) v L₂ (1 / 4) (2 * 𝔟 ^ (-(dExp / 10 ^ 8)))) ∧
        ∀ (l : ℕ) [NeZero l] (d : RespData l), RootState d → ∀ (Fam : Set (Site l → ℝ))
          (𝔪 ζ R Cp4 P vlo vhi : ℝ), 0 < ζ → 2 ≤ Cp4 →
          (∀ F ∈ Fam, ConjPassiveStart_Base d (conjPassiveCol_phi d b R F)
            (conjPassiveStart_a₀ aac τ δ b * ζ ^ b) 𝔟 (2 * max 1 Cp) (2 * max 1 L₁) 4 2) →
          vlo ≤ d.β / 2 → 0 ≤ P → 2 * P + 2 ≤ 1 + vhi / d.β →
          (∀ F ∈ Fam, ∀ r : ℝ, |r| ≤ ag * ζ ^ b →
            OpLe (Wz (conjPassiveCol_phi d b R F) (r : ℂ) * d.C⁻¹ *
              Wz (conjPassiveCol_phi d b R F) (-(r : ℂ))) P) →
          (∀ v ∈ dyadGrid vlo vhi, 8 * L₃ < passiveWidth d.β v → ∀ F ∈ Fam, ∀ σ : ℝ,
            σ = 1 ∨ σ = -1 → OpLe (passiveWidth d.β v •
              conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F)
                (σ * (passRate 𝔟 ag (passiveWidth d.β v) * ζ ^ b)) (passiveWidth d.β v)) L₂) →
          PassConjLine d Fam 𝔪 𝔟 ap ζ b R Cp4 L₂ := by
  obtain ⟨L₀, hL₀1, hres⟩ := conjPassiveStart_reset H₀ b hH₀ hb
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℝ, Lp = max (max L₀ 4) M := ⟨_, rfl⟩
  have hLpM : M ≤ Lp := by rw [hLp]; exact le_max_right _ _
  have hLpL₀ : L₀ ≤ Lp := by rw [hLp]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hLp3 : 4 ≤ Lp := by rw [hLp]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hLp0 : 0 < Lp := by linarith
  have he2 : 0 < Real.exp (2 * H₀) := Real.exp_pos _
  obtain ⟨L₂, hL₂⟩ : ∃ L₂ : ℝ, L₂ = 16 * L₁ + 8 * Lp * Real.exp (2 * H₀) + 2 := ⟨_, rfl⟩
  have h8 : 0 < 8 * Lp * Real.exp (2 * H₀) := by positivity
  have hL₂2 : 2 ≤ L₂ := by rw [hL₂]; linarith
  have hL2 : (1 : ℝ) ≤ 2 * max 1 L₁ := by linarith [le_max_left 1 L₁]
  have hCp2 : (1 : ℝ) ≤ 2 * max 1 Cp := by linarith [le_max_left 1 Cp]
  obtain ⟨t₀, c, 𝔟₁, ht₀, hc, hc10, h𝔟₁, hgate⟩ :=
    conjPassiveStart_gate (2 * max 1 L₁) L₂ (2 * max 1 Cp) (by linarith) hL₂2 hCp2
  obtain ⟨L₃', 𝔟₂, hL₃', h𝔟₂, hbud⟩ := conjPassiveDil_budget C A
    (1 / (4 * Lp * Real.exp (2 * H₀))) hC (by positivity)
  obtain ⟨L₃, hL₃⟩ : ∃ L₃ : ℝ, L₃ = max L₃' t₀ := ⟨_, rfl⟩
  have hL₃1 : 1 ≤ L₃ := by rw [hL₃]; exact hL₃'.trans (le_max_left _ _)
  obtain ⟨c', hc', hc'1, hnear⟩ := conjPassiveStart_bounded (2 * max 1 L₁) (8 * L₃) (by linarith)
  obtain ⟨c₁, c₂, 𝔟₃, hc₁, hc₁1, hc₂, hc₂1, h𝔟₃, hline⟩ := conjPassiveStart_line (2 * max 1 L₁) L₂
    (2 * max 1 Cp) (8 * L₃) (by linarith) hL₂2 hCp2 (by linarith)
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = conjPassiveStart_a₀ aac τ δ b := ⟨_, rfl⟩
  have ha₀0 : 0 < a₀ := by rw [ha₀]; exact conjPassiveStart_a₀_pos haac hτ hδ
  have ha₀a : a₀ ≤ aac := by
    rw [ha₀, conjPassiveStart_a₀]
    linarith [min_le_left aac (τ * δ ^ b / (2 * (1 + τ)))]
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = min c (min (c' / 10) (c₁ / 10)) := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by
    rw [hc₀]
    exact lt_min hc (lt_min (by positivity) (by positivity))
  have hc₀1 : c₀ ≤ c := by rw [hc₀]; exact min_le_left _ _
  have hc₀2 : c₀ ≤ c' / 10 := by
    rw [hc₀]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hc₀3 : c₀ ≤ c₁ / 10 := by
    rw [hc₀]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ag, hag'⟩ : ∃ ag : ℝ, ag = min (c₀ * (a₀ / Real.exp 1)) (1 / 10) := ⟨_, rfl⟩
  have hag : ag ≤ c₀ * (a₀ / Real.exp 1) := by rw [hag']; exact min_le_left _ _
  have ha₀e : 0 < a₀ / Real.exp 1 := by positivity
  have ha₀e1 : a₀ / Real.exp 1 ≤ a₀ := div_le_self ha₀0.le he1
  have hag0 : 0 < ag := by rw [hag']; exact lt_min (by positivity) (by norm_num)
  have hag1 : 10 * ag ≤ c₁ * a₀ := by
    calc 10 * ag ≤ 10 * (c₁ / 10 * a₀) := by
          refine mul_le_mul_of_nonneg_left (hag.trans ?_) (by norm_num)
          gcongr
      _ = _ := by ring
  have hag2 : 10 * ag ≤ aac := by
    refine hag1.trans (le_trans ?_ ha₀a)
    exact mul_le_of_le_one_left ha₀0.le hc₁1
  have hap : 10 * (c₂ * ag / 10) ≤ ag := by
    have := mul_le_of_le_one_left hag0.le hc₂1
    linarith
  refine ⟨Lp, L₂, L₃, ag, c₂ * ag / 10, hLpM, hLp3, by rw [hL₂]; linarith, by rw [hL₂]; linarith,
    hL₃1, hag0, by rw [hag']; exact min_le_right _ _, hag2, by positivity, by linarith, hap,
    (hres Lp hLpL₀).2, ?_, max 𝔟₁ (max 𝔟₂ 𝔟₃), h𝔟₁.trans (le_max_left _ _), ?_⟩
  · intro l _ d φ Z 𝔟 w r hZ hbase hw hw8 hr
    rw [← ha₀] at hbase
    refine hnear l d φ _ 𝔟 _ 4 2 (by positivity) (by linarith) hbase w r hw hw8 (hr.trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hZ.le
    calc 10 * ag ≤ 10 * (c' / 10 * (a₀ / Real.exp 1)) := by
          refine mul_le_mul_of_nonneg_left (hag.trans ?_) (by norm_num)
          gcongr
      _ = _ := by ring
  · intro 𝔟 h𝔟
    have h1 : 𝔟₁ ≤ 𝔟 := (le_max_left _ _).trans h𝔟
    have h2 : 𝔟₂ ≤ 𝔟 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔟)
    have h3 : 𝔟₃ ≤ 𝔟 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔟)
    refine ⟨fun ω ε hω hε => hbud ω ε 𝔟 ((le_max_left _ _).trans (by rw [← hL₃]; exact hω)) h2 hε,
      ?_, ?_⟩
    · intro l _ d φ Z r v hZ hbase hr hv hω hcap hfar
      rw [← ha₀] at hbase
      refine hgate 𝔟 h1 l d φ _ r v (by positivity) hbase (hr.trans ?_) hv
        ((le_max_right _ _).trans (by rw [← hL₃]; exact hω)) hcap hfar
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hag.trans (mul_le_mul_of_nonneg_right hc₀1 ha₀e.le)) hZ.le
    · intro l _ d hd Fam 𝔪 ζ R Cp4 P vlo vhi hζ hCp4 hbase hvlo hP hvhi hinv hgrid
      rw [← ha₀] at hbase
      exact hline 𝔟 h3 l d hd Fam 𝔪 ζ b R a₀ ag Cp4 P vlo vhi hζ ha₀0 hag0 (by linarith) hCp4 hbase
        hvlo hP hvhi hinv hgrid

end

/-! ### The states of a stage and of a join -/

section

variable {l : ℕ} [NeZero l]

/-- The field after a join stays within the factor `1 ± 1/4` of the field before it, so
`1/2 ≤ y ≤ 2` after the join. -/
private theorem cpa_jump_y {d : RespData l} {M : Matrix (Site l) (Site l) ℝ} {t : ℝ}
    (h : JumpOk d M t) (ht : t ≤ 1 / 4) (hy : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4) (x : Site l) :
    1 / 2 ≤ (jumpState d M t).y x ∧ (jumpState d M t).y x ≤ 2 := by
  have hv := h.exists.choose_spec.1 x
  have e : (jumpState d M t).y x = d.y x + d.y x * (h.exists.choose x).im := by
    simp [jumpState, h, RespData.y, Complex.mul_im]
  have h1 := (Complex.abs_im_le_norm (h.exists.choose x)).trans hv
  rw [abs_le] at h1
  rw [e]
  obtain ⟨h2, h3⟩ := hy x
  constructor <;> nlinarith [h1.1, h1.2]

/-- The passive line of §18.2 [inw:12.2] at a state: the provisional bound of
`conjPassiveStart_chain`, with the bound `P` of `conjPassiveStage_inv` and the caps `L₂` at every
dyadic shift from `2^{e₀}` on. -/
private theorem cpa_line {n : ℕ} {g : GridNodes n} {t : ℕ} {𝔟 b a₀ ag ap Cq Lq L₂ L₃ 𝔪 C ζ : ℝ}
    {e₀ : ℤ} (Fam : Finset (Site l → ℝ))
    (hline : ∀ (d : RespData l), RootState d → ∀ (Fam : Set (Site l → ℝ))
      (𝔪 ζ R Cp4 P vlo vhi : ℝ), 0 < ζ → 2 ≤ Cp4 →
      (∀ F ∈ Fam, ConjPassiveStart_Base d (conjPassiveCol_phi d b R F) (a₀ * ζ ^ b) 𝔟 Cq Lq 4 2) →
      vlo ≤ d.β / 2 → 0 ≤ P → 2 * P + 2 ≤ 1 + vhi / d.β →
      (∀ F ∈ Fam, ∀ r : ℝ, |r| ≤ ag * ζ ^ b →
        OpLe (Wz (conjPassiveCol_phi d b R F) (r : ℂ) * d.C⁻¹ *
          Wz (conjPassiveCol_phi d b R F) (-(r : ℂ))) P) →
      (∀ v ∈ dyadGrid vlo vhi, 8 * L₃ < passiveWidth d.β v → ∀ F ∈ Fam, ∀ σ : ℝ,
        σ = 1 ∨ σ = -1 → OpLe (passiveWidth d.β v •
          conjPassiveCol_T (realL d) (conjPassiveCol_phi d b R F)
            (σ * (passRate 𝔟 ag (passiveWidth d.β v) * ζ ^ b)) (passiveWidth d.β v)) L₂) →
      PassConjLine d Fam 𝔪 𝔟 ap ζ b R Cp4 L₂)
    (hFam : ∀ F ∈ Fam, LipOne F) (hb : 0 < b) (hb1 : b ≤ 1) (hag : 0 < ag) (hC : 2 ≤ C)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (d : RespData l) (hd : RootState d)
    (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2)
    (hbase : ∀ F ∈ Fam, ConjPassiveStart_Base d (conjPassivePath_phi 𝔟 b g d t F) (a₀ * ζ ^ b) 𝔟
      Cq Lq 4 2)
    (he₀ : (2 : ℝ) ^ e₀ ≤ d.β / 2)
    (hcaps : ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → ConjPassivePath_Cap d (conjPassivePath_phi 𝔟 b g d t F)
      (conjPassivePath_rate 𝔟 ag b ζ d ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) L₂) :
    PassConjLine d (↑Fam) 𝔪 𝔟 ap ζ b (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g t)) C L₂ := by
  have hR : 1 ≤ capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g t) := le_max_left _ _
  obtain ⟨P, hP0, hP⟩ := conjPassiveStage_inv d hd (A := ag) hR hb hb1 hy
  have hZ1 : ζ ^ b ≤ 1 := Real.rpow_le_one hζ.le hζ1 hb.le
  have hβ : 0 < d.β := hd.1
  refine hline d hd (↑Fam) 𝔪 ζ _ C P ((2 : ℝ) ^ e₀) ((2 * P + 1) * d.β) hζ hC
    (fun F hF => hbase F hF) he₀ hP0 ?_ ?_ ?_
  · rw [mul_div_assoc, div_self hβ.ne']
    linarith
  · intro F hF r hr
    exact hP F (hFam F hF) r (hr.trans (mul_le_of_le_one_right hag.le hZ1))
  · rintro v ⟨e, rfl, hlo, -⟩ _ F hF σ hσ
    exact hcaps F hF e ((zpow_le_zpow_iff_right₀ one_lt_two).1 hlo) σ hσ

/-- The inputs at the next node of a stage (§18.2 [inw:12.2]): from the inputs at a node, the mesh
step to a close state and the passage to the moving exponent. -/
private theorem cpa_baseNext {n : ℕ} {g : GridNodes n} {d₀ d : RespData l} {i t : ℕ}
    {ζm sF 𝔟 b a Cp L η : ℝ} (hd : RootState d) (hζ : 0 < ζm) (h𝔟 : 0 ≤ 𝔟) (hb : 0 < b)
    (hit : i ≤ t) (hh0 : 0 ≤ d₀.h) (hh : d.h = d₀.h * Real.exp (-(gridTime g t - gridTime g i)))
    (ha : 0 ≤ a) (hL : 0 < L) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (100 * max 1 L))
    (hn : ConjPassiveStart_Near d₀ d η) {F : Site l → ℝ} (hF : ∀ x, 0 ≤ F x)
    (h : ConjPassiveStart_Base d₀ (conjPassivePath_phi 𝔟 b g d₀ i F)
      (a * zetaRamp ζm sF (gridTime g i) ^ b) 𝔟 Cp L 2 1) :
    ConjPassiveStart_Base d (conjPassivePath_phi 𝔟 b g d t F)
      (a * zetaRamp ζm sF (gridTime g t) ^ b) 𝔟 (2 * max 1 Cp) (2 * max 1 L) 4 2 :=
  conjPassiveStart_moving (s₀ := dExp * Real.log 𝔟) hζ h𝔟 hb (stb_time_mono g hit) hh0 hh ha
    (by positivity) hF
    (conjPassiveStart_mesh hd hη0 (le_max_left _ _) hη h𝔟 (by positivity) hn
      (conjPassiveStart_mono h𝔟 hL.le h le_rfl (le_max_right 1 Cp) (le_max_right 1 L) le_rfl
        le_rfl))

/-- The weight and the rate of two states with the same `β` and `𝔪`. -/
private theorem cpa_cap_scale {n : ℕ} {g : GridNodes n} {d d' : RespData l} (hm : d'.m = d.m)
    (hβ : d'.β = d.β) (𝔟 ag b ζ : ℝ) (t : ℕ) (F : Site l → ℝ) (v : ℝ) :
    conjPassivePath_phi 𝔟 b g d' t F = conjPassivePath_phi 𝔟 b g d t F ∧
      conjPassivePath_rate 𝔟 ag b ζ d' v = conjPassivePath_rate 𝔟 ag b ζ d v := by
  have hh := (state_scale_eq hm hβ).1
  refine ⟨?_, ?_⟩
  · unfold conjPassivePath_phi conjPassiveCol_phi
    rw [hh]
  · unfold conjPassivePath_rate
    rw [hβ]

/-- The caps of §18.2 [inw:12.2] across a join: from the cap `L_p − 1` before the join to the cap
`L_p` after it, at the rates of the ramp start. -/
private theorem cpa_join_caps {n : ℕ} {g : GridNodes n} {d d' : RespData l} (hd : RootState d)
    (hd' : RootState d') (hm : d'.m = d.m) (hβ : d'.β = d.β)
    {𝔟 Ab aEnd b ζm aac ag ap δ Lp A ξ v : ℝ} {t : ℕ} {F : Site l → ℝ} (hF : LipOne F)
    (hζm : 0 < ζm) (hAb : 1 ≤ Ab) (hE : 0 < aEnd) (hag : 0 < ag) (hagac : ag ≤ aac)
    (hLp : 2 ≤ Lp) (hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hv : 0 < v)
    (hgate : ζm ^ b * max (δ ^ b) (max aac ap) < aEnd * kwExp / (6400 * Ab))
    (hW : ∀ q : ℝ, 0 ≤ q → q ≤ aEnd * kwExp / (1600 * Ab) →
      JumpWeighted' d'.mass d d' ξ A q b (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g t)))
    (hcap : ConjPassivePath_Cap d (conjPassivePath_phi 𝔟 b g d t F)
      (conjPassivePath_rate 𝔟 ag b ζm d v) v (Lp - 1)) :
    ConjPassivePath_Cap d' (conjPassivePath_phi 𝔟 b g d' t F)
      (conjPassivePath_rate 𝔟 ag b ζm d' v) v Lp := by
  intro σ hσ
  obtain ⟨e1, e2⟩ := cpa_cap_scale (g := g) hm hβ 𝔟 ag b ζm t F v
  rw [e1, e2, hβ]
  have hβ0 : 0 < d.β := hd.1
  have hw1 : 1 ≤ passiveWidth d.β v := by
    unfold passiveWidth
    have : 0 < v / d.β := by positivity
    linarith
  obtain ⟨hp0, hp1⟩ := cpa_passRate 𝔟 ag (passiveWidth d.β v) hag
  have hZ : 0 ≤ ζm ^ b := Real.rpow_nonneg hζm.le _
  have hr : |σ * conjPassivePath_rate 𝔟 ag b ζm d v| ≤ aac * ζm ^ b := by
    rw [abs_mul, cpa_sign hσ, one_mul, conjPassivePath_rate,
      abs_of_nonneg (mul_nonneg hp0.le hZ)]
    exact mul_le_mul_of_nonneg_right (hp1.trans hagac) hZ
  have h4 := conjPassiveStart_join_cap hd hd' hξ (by linarith)
    (hW _ (abs_nonneg _) (conjPassiveStart_rate hζm hAb hE hgate hr)) hF hw1 (hcap σ hσ)
  exact conjPassiveCol_opLe_mono h4 (by linarith) (by linarith)

/-- At the end of a stage the cap `L_p/2` at the moving rate gives the cap `L_p − 1` at the rate of
the ramp start. -/
private theorem cpa_frozen_rate {d : RespData l} (hd : RootState d) {φ : Site l → ℝ}
    {𝔟 ag b ζm ζ Lp v : ℝ} (hζm : 0 < ζm) (hζ : ζm ≤ ζ) (hb : 0 < b) (hLp : 4 ≤ Lp) (hv : 0 < v)
    (h : ConjPassivePath_Cap d φ (conjPassivePath_rate 𝔟 ag b ζ d v) v (Lp / 2)) :
    ConjPassivePath_Cap d φ (conjPassivePath_rate 𝔟 ag b ζm d v) v (Lp - 1) := by
  intro σ hσ
  have hζ0 : 0 < ζ ^ b := Real.rpow_pos_of_pos (hζm.trans_le hζ) _
  have hθ1 : ζm ^ b / ζ ^ b ≤ 1 := (div_le_one hζ0).2 (Real.rpow_le_rpow hζm.le hζ hb.le)
  have e : σ * conjPassivePath_rate 𝔟 ag b ζm d v =
      (ζm ^ b / ζ ^ b) * (σ * conjPassivePath_rate 𝔟 ag b ζ d v) := by
    unfold conjPassivePath_rate
    field_simp
  rw [e]
  have hw0 : 0 < passiveWidth d.β v := by
    unfold passiveWidth
    have := hd.1
    positivity
  exact conjPassiveCol_opLe_mono (conjPassiveStart_rate_le (conjPassiveCol_lap _ hd).1 hw0
    (div_nonneg (Real.rpow_nonneg hζm.le _) hζ0.le) hθ1 (by linarith) (h σ hσ)) (by linarith)
    (by linarith)

/-- The start cap of the first stage, §18.2 [inw:12.2], from the conjugated passive bound of the
start event at the slope `𝔟^{−3d/4}√h`. -/
private theorem cpa_start_cap {n : ℕ} {g : GridNodes n} {d : RespData l} (hd : RootState d)
    {𝔟 Csp b ζm ag Lp v : ℝ} {t : ℕ} (h𝔟 : 1 < 𝔟) (hCsp : 0 < Csp)
    (hs : PassiveSlopeLine d (𝔟 ^ (-(3 / 4 * dExp)) * Real.sqrt d.h) Csp)
    (ht : gridTime g t = dExp * Real.log 𝔟) (hb : 0 < b) (hb1 : b ≤ 1) (hζm : 0 < ζm)
    (hζm1 : ζm ≤ 1) (hag : 0 < ag) (hag1 : ag ≤ 1 / 10) (hLp : 2 * Csp + 1 ≤ Lp) (hv : 0 < v)
    {F : Site l → ℝ} (hF : LipOne F) :
    ConjPassivePath_Cap d (conjPassivePath_phi 𝔟 b g d t F)
      (conjPassivePath_rate 𝔟 ag b ζm d v) v (Lp - 1) := by
  intro σ hσ
  have hβ0 : 0 < d.β := hd.1
  have hw1 : 1 ≤ passiveWidth d.β v := by
    unfold passiveWidth
    have : 0 < v / d.β := by positivity
    linarith
  obtain ⟨hp0, hp1⟩ := cpa_passRate 𝔟 ag (passiveWidth d.β v) hag
  have hZ : 0 ≤ ζm ^ b := Real.rpow_nonneg hζm.le _
  have hZ1 : ζm ^ b ≤ 1 := Real.rpow_le_one hζm.le hζm1 hb.le
  have hr : |σ * conjPassivePath_rate 𝔟 ag b ζm d v| ≤ 1 / 10 := by
    rw [abs_mul, cpa_sign hσ, one_mul, conjPassivePath_rate,
      abs_of_nonneg (mul_nonneg hp0.le hZ)]
    exact (mul_le_of_le_one_right hp0.le hZ1).trans (hp1.trans hag1)
  have h := conjPassiveStart_slope (s₀ := dExp * Real.log 𝔟) hd h𝔟 hCsp hs hb hb1 hF
    (r := σ * conjPassivePath_rate 𝔟 ag b ζm d v) (w := passiveWidth d.β v) (by linarith) hw1
  unfold conjPassivePath_phi
  rw [ht]
  refine conjPassiveCol_opLe_mono h (by positivity) ?_
  have hexp : Real.exp (2 * |σ * conjPassivePath_rate 𝔟 ag b ζm d v|) ≤ 2 := by
    refine (Real.exp_le_exp.2 (show _ ≤ (1 / 5 : ℝ) by linarith)).trans ?_
    refine (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
    norm_num
  have h2 := mul_le_mul_of_nonneg_left hexp hCsp.le
  linarith

end

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] n Ωs in
/-- The last join of a node of stage `J` is `J`. -/
private theorem cpa_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {J i : ℕ} (hi : k J ≤ i)
    (hi' : i < k (J + 1)) : lastJoin k i = J := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] Ωs in
/-- The frozen stage start of the state before join `J` is not after the join. -/
private theorem cpa_lastTime (g : GridNodes n) {k : ℕ → ℕ} (hk : StrictMono k) (J : ℕ) :
    gridTime g (k (lastJoin k (k J - 1))) ≤ gridTime g (k J) := by
  rcases J with _ | J
  · have h0 : lastJoin k (k 0 - 1) = 0 := by
      unfold lastJoin
      rw [Nat.findGreatest_eq_zero_iff]
      intro j hj hj' h
      have := hk hj
      omega
    rw [h0]
  · have h4 : k J < k (J + 1) := hk (Nat.lt_succ_self J)
    rw [cpa_lastJoin hk (show k J ≤ k (J + 1) - 1 by omega) (by omega)]
    exact stb_time_mono g h4.le

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The mass scale of a state of the `ℰ`-process is `𝔪/Y`. -/
private theorem cpa_mass (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).m = 𝔪 / m.im := by
  unfold stageDataE
  split_ifs <;> simp only [clData, baseData]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stopped bundle at a node `i ≥ k₀` gives the node condition of the tests with bounded
draws: a failed root search has `ν = 0`, against `‖ν − m/Y‖ ≤ Δ < 1`. -/
private theorem cpa_stop (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) (hY : 0 < m.im)
    {d₀ : RespData l} {cr Λ A B CP C Δ Cp : ℝ} (hΔ : Δ ≤ 1 / 4)
    (hd₀ : d₀ = clData E 𝔪 γ m.im (0, 0) (fun _ => m)) (hcr : cr = d₀.β / d₀.m)
    (hΛ : Λ = Real.log 𝔪)
    (hord : Ordinary (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) d₀ cr (gridTime g i) m 𝔟 Λ A B CP C Δ)
    (hP : PassiveDiagLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) Cp) :
    passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i := by
  subst hd₀ hcr hΛ
  have hm := cpa_mass E 𝔪 γ 𝔟 ρ m g ℰ k ω i
  rw [ordinary_split] at hord
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := hord
  refine ⟨?_, ⟨h1, h2, h3, h4, h5, h6.trans (h7.trans_eq (by rw [hm])), le_of_eq (by rw [hm]),
    h8, h9⟩, fun w hw x => hP w (by exact_mod_cast hw) x⟩
  cases hr : stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i with
  | some ν => simp only [Option.isSome_some]
  | none =>
    exfalso
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have hν : (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).ν x = 0 := by
      unfold stageDataE
      rw [ite_eq_right (not_lt.2 hi), hr]
      simp [baseData]
    have h := (h1 x).trans hΔ
    rw [hν, zero_sub, norm_neg] at h
    have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
    have h' := (Complex.abs_im_le_norm _).trans h
    rw [him, abs_one] at h'
    norm_num at h'

/-- The states at a join (§18 [sec:warm-widths]): positive states with `1/2 ≤ y` before and after
the join, `y ≤ 2` after it, and the same `𝔪` and `β`. -/
private theorem cpa_join_states (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (hγ : 0 < γ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (J : ℕ) {δ₀ : ℝ}
    (hδ₀ : δ₀ ≤ 1 / 32) (htS : tStar 𝔟 ≤ 1 / 4)
    (hν : ∀ x, ‖(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J).ν x - m / (m.im : ℂ)‖ ≤ δ₀ / 2)
    (hJok : JumpOk (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J) (ℰ J ω) (tStar 𝔟)) :
    RootState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J) ∧
      (∀ x, 1 / 2 ≤ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J).y x) ∧
      RootState (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)) ∧
      (∀ x, 1 / 2 ≤ (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)).y x ∧
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)).y x ≤ 2) ∧
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)).m = (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J).m ∧
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)).β = (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J).β := by
  obtain ⟨hroot, hy, hst⟩ := conjActiveStart_states E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪 hY h𝔟 J
    fun x => (hν x).trans (by linarith)
  obtain ⟨hroot', hjs, hm', hβ'⟩ := hst hJok
  refine ⟨hroot, hy, hroot', fun x => ?_, hm', hβ'⟩
  rw [hjs]
  refine cpa_jump_y hJok htS (fun x => ?_) x
  have h4 := abs_le.1 (rowNode_y hY hν x)
  constructor <;> linarith [h4.1, h4.2]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The inputs at every node of a stage up to `i`: at the nodes before `i` from the bundle, at `i`
by the mesh step from the node `i − 1` and the move of the exponent. -/
private theorem cpa_pts {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E 𝔪 γ 𝔟 : ℝ} {m : ℂ}
    (hγ : 0 < γ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 0 ≤ 𝔟) {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} {Fam : Finset (Site l → ℝ)} (hFam : ∀ F ∈ Fam, LipOne F)
    {ζm b a₀ Cp L δ₀ η : ℝ} (hζm : 0 < ζm) (hb : 0 < b) (ha₀ : 0 ≤ a₀) (hL : 0 < L)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / (100 * max 1 L)) {j i : ℕ} (hji : j < i)
    (hdom : ∀ t, j ≤ t → t ≤ i → (gridX g γ t ω, gridTime g t) ∈ rootDomain' H0 E γ)
    (hf : ∀ t, j ≤ t → t ≤ i → ∀ x,
      ‖(conjPassivePath_state H0 E 𝔪 γ m g ω t).ν x - m / (m.im : ℂ)‖ ≤ δ₀)
    (hbase : ∀ t, j ≤ t → t < i → ∀ F ∈ Fam,
      ConjPassiveStart_Base (conjPassivePath_state H0 E 𝔪 γ m g ω t)
        (conjPassivePath_phi 𝔟 b g (conjPassivePath_state H0 E 𝔪 γ m g ω t) t F)
        (a₀ * zetaRamp ζm (gridTime g j) (gridTime g t) ^ b) 𝔟 Cp L 2 1)
    (hnear : ConjPassiveStart_Near (conjPassivePath_state H0 E 𝔪 γ m g ω (i - 1))
      (conjPassivePath_state H0 E 𝔪 γ m g ω i) η) :
    ∀ t, j ≤ t → t ≤ i → ConjPassivePath_Pt H0 E 𝔪 γ 𝔟 m g ω Fam ζm b a₀ (2 * max 1 Cp)
      (2 * max 1 L) δ₀ (gridTime g j) t := by
  intro t h1 h2
  rcases h2.lt_or_eq with h3 | h3
  · exact ⟨hdom t h1 h2, hf t h1 h2, fun F hF =>
      conjPassiveStart_mono h𝔟 hL.le (hbase t h1 h3 F hF) le_rfl
        (by linarith [le_max_left 1 Cp, le_max_right 1 Cp])
        (by linarith [le_max_left 1 L, le_max_right 1 L]) (by norm_num)
        (by norm_num)⟩
  · refine ⟨hdom t h1 h2, hf t h1 h2, fun F hF => ?_⟩
    rw [← h3] at hnear
    obtain ⟨-, -, hh0, -, -, hh, -⟩ := conjPassivePath_beta H0 E 𝔪 γ m g ω (Nat.sub_le t 1) hγ
      h𝔪 hY
    exact cpa_baseNext (conjPassivePath_root hH hγ h𝔪 hY (hdom t h1 h2)) hζm h𝔟 hb
      (Nat.sub_le t 1) hh0.le hh ha₀ hL hη0 hη hnear (hFam F hF).1
      (hbase (t - 1) (by omega) (by omega) F hF)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The weights and rates of a stage are among the finitely many of its tests: they read the state
through `β` and `𝔪` only, so the states of the zero base at the zero potential carry them. -/
private theorem cpa_idx (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ : ℝ) (m : ℂ) {Fam : Finset (Site l → ℝ)}
    {e₀ e₁ : ℤ} {𝔟 ag b ζm : ℝ} {k : ℕ → ℕ} (hk : StrictMono k) {J u : ℕ} (h1 : k J ≤ u)
    (h2 : u < k (J + 1)) {F : Site l → ℝ} (hF : F ∈ Fam) {e : ℤ} (he : e₀ ≤ e) (he' : e ≤ e₁)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (conjPassivePath_phi 𝔟 b g (conjPassivePath_state H0 E 𝔪 γ m g ω u) u F,
      σ * conjPassivePath_rate 𝔟 ag b (zetaRamp ζm (gridTime g (k J)) (gridTime g u))
        (conjPassivePath_state H0 E 𝔪 γ m g ω u) ((2 : ℝ) ^ e), (2 : ℝ) ^ e) ∈
      conjPassiveProb_idx Fam e₀ e₁
        (fun F => conjPassivePath_phi 𝔟 b g
          (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E 𝔪 γ m.im (0, gridTime g u)) u F)
        (fun v => {(conjPassivePath_rate 𝔟 ag b
            (zetaRamp ζm (gridTime g (k (lastJoin k u))) (gridTime g u))
            (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E 𝔪 γ m.im (0, gridTime g u))
                v),
          -(conjPassivePath_rate 𝔟 ag b
            (zetaRamp ζm (gridTime g (k (lastJoin k u))) (gridTime g u))
            (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E 𝔪 γ m.im (0, gridTime g u))
            v)}) := by
  have hm : (conjPassivePath_state H0 E 𝔪 γ m g ω u).m =
      (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E 𝔪 γ m.im (0, gridTime g u)).m := by
    rw [cpp_path_state, cpp_state_m, cpp_state_m]
  have hβ : (conjPassivePath_state H0 E 𝔪 γ m g ω u).β =
      (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E 𝔪 γ m.im (0, gridTime g u)).β := by
    rw [cpp_path_state, cpp_state_β, cpp_state_β]
  obtain ⟨e1, e2⟩ := cpa_cap_scale (g := g) hm hβ 𝔟 ag b
    (zetaRamp ζm (gridTime g (k J)) (gridTime g u)) u F ((2 : ℝ) ^ e)
  rw [e1, e2, cpa_lastJoin hk h1 h2]
  refine conjPassiveProb_mem_idx.2 ⟨F, hF, e, he, he', σ * conjPassivePath_rate 𝔟 ag b
    (zetaRamp ζm (gridTime g (k J)) (gridTime g u))
    (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E 𝔪 γ m.im (0, gridTime g u))
    ((2 : ℝ) ^ e), ?_, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hσ with h | h
  · left
    rw [h, one_mul]
  · right
    rw [h, neg_one_mul]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One stage of the passive conjugation with the corrections `ℰ`: the caps `L₂` at the node `i`
and, at the end of the stage, the caps `L_p/2`; `conjPassivePath_stage` with the windows and the
finite index sets of the tests. -/
private theorem cpa_run {H₀ b a₀ Cq Lq Lp L₂ L₃ ag 𝔟 ζm δ₀ δ E 𝔪 γ Cp L₀ : ℝ} {m : ℂ}
    {g : GridNodes n} {k : ℕ → ℕ} {ω : GridSpace (Site l) n Ωs} {Fam : Finset (Site l → ℝ)}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ)} {e₀ e₁ : ℤ} {J i : ℕ}
    (hC : ConjPassivePath_Const (l := l) H₀ b a₀ Cq Lq Lp L₂ L₃ ag 𝔟)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (h𝔪0 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 0 < 𝔟) (hb : 0 < b)
    (hb1 : b ≤ 1) (hζm : 0 < ζm) (hδ₀ : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1 / 32) (hδ₀δ : 4 * δ₀ ≤ δ)
    (hδ8 : δ ≤ 1 / 8) (hδL : 5 * Lp * Real.exp (2 * H₀) * δ ≤ 1 / 8) (hδLp : 64 * Lp * δ₀ ≤ 1)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hFam : ∀ F ∈ Fam, LipOne F) (hk : StrictMono k)
    (hkn : k (J + 1) ≤ n) (hL₀ : 3 ≤ L₀)
    (hlen1 : L₀ ≤ gridTime g (k (J + 1)) - gridTime g (k J))
    (hlen2 : gridTime g (k (J + 1)) - gridTime g (k J) ≤ 2 * L₀) (hmesh : g.mesh ≤ 1 / 10)
    (hω : ω ∈ conjPassiveProb_tests E 𝔪 γ 𝔟 m Cp Lp L₂ L₃ (5 * Lp * Real.exp (2 * H₀)) δ g k Idx
      ℰ J)
    (hincr : ω ∈ conjPassiveTail_incr (l := l) (Ωs := Ωs) γ g k J)
    (hJi : k J ≤ i) (hiJ : i ≤ k (J + 1))
    (hpt : ∀ t, k J ≤ t → t ≤ i → ConjPassivePath_Pt (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ 𝔟 m g ω
      Fam ζm b a₀ Cq Lq δ₀ (gridTime g (k J)) t)
    (hnode : ∀ t, k J ≤ t → t < i → ConjPassiveProb_Node m (𝔟 ^ (-(dExp / 12))) Cp
      (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω t))
    (he₀ : ∀ t, k J ≤ t → t ≤ i → (2 : ℝ) ^ e₀ ≤
      (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω t).β / 2)
    (he₁ : ∀ e : ℤ, e₁ < e → 1 + 2 * (‖m‖ + m.im) ≤ (2 : ℝ) ^ e / (32 * Lp * m.im))
    (hIdx : ∀ u, Idx u = conjPassiveProb_idx Fam e₀ e₁
      (fun F => conjPassivePath_phi 𝔟 b g
        (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E 𝔪 γ m.im (0, gridTime g u)) u F)
      (fun v => {(conjPassivePath_rate 𝔟 ag b
          (zetaRamp ζm (gridTime g (k (lastJoin k u))) (gridTime g u))
          (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E 𝔪 γ m.im (0, gridTime g u)) v),
        -(conjPassivePath_rate 𝔟 ag b
          (zetaRamp ζm (gridTime g (k (lastJoin k u))) (gridTime g u))
          (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E 𝔪 γ m.im (0, gridTime g u))
          v)}))
    (hstart : ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e →
      ConjPassivePath_Cap
        (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω (k J))
        (conjPassivePath_phi 𝔟 b g
          (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω (k J)) (k J) F)
        (conjPassivePath_rate 𝔟 ag b (zetaRamp ζm (gridTime g (k J)) (gridTime g (k J)))
          (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω (k J)) ((2 : ℝ) ^ e))
        ((2 : ℝ) ^ e) Lp) :
    (∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e →
      ConjPassivePath_Cap (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω i)
        (conjPassivePath_phi 𝔟 b g
          (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω i) i F)
        (conjPassivePath_rate 𝔟 ag b (zetaRamp ζm (gridTime g (k J)) (gridTime g i))
          (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω i) ((2 : ℝ) ^ e))
        ((2 : ℝ) ^ e) L₂) ∧
    (i = k (J + 1) → ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e →
      ConjPassivePath_Cap (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω i)
        (conjPassivePath_phi 𝔟 b g
          (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω i) i F)
        (conjPassivePath_rate 𝔟 ag b (zetaRamp ζm (gridTime g (k J)) (gridTime g i))
          (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω i) ((2 : ℝ) ^ e))
        ((2 : ℝ) ^ e) (Lp / 2)) := by
  obtain ⟨-, hw0, hwq, hwin⟩ := conjPassiveProb_windows g k J hL₀ (hk (Nat.lt_succ_self J)) hkn
    hlen1 hlen2 hmesh
  have hidx : ∀ a < conjPassiveProb_count g k J, ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → e ≤ e₁ →
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let u := conjPassiveProb_win g k J a
      let d := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω u
      (conjPassivePath_phi 𝔟 b g d u F, σ * conjPassivePath_rate 𝔟 ag b
        (zetaRamp ζm (gridTime g (k J)) (gridTime g u)) d ((2 : ℝ) ^ e), (2 : ℝ) ^ e) ∈ Idx u := by
    intro a ha F hF e he he' σ hσ u d
    rw [hIdx u]
    exact cpa_idx g ω _ E 𝔪 γ m hk (hwin a ha).1
      (lt_of_lt_of_le (hwin a ha).2.1 (hwin a ha).2.2.1) hF he he' hσ
  obtain ⟨h1, h2⟩ := conjPassivePath_stage hC hγ hγ1 h𝔪0 hY h𝔟 hb hb1 hζm hδ₀ hδ₀1 hδ₀δ hδ8 hδL
    hδLp hs hFam hω hincr hw0 hwq hwin hJi hiJ (by linarith) hpt hnode he₀ he₁ hidx hstart
  exact ⟨fun F hF e he => h1 i hJi le_rfl F hF e he, h2⟩

end

section

set_option maxHeartbeats 1000000 in -- the stage induction of §18.2 [inw:12.2] is one declaration
/-- The warm stage, §18.2 [inw:12.2], second part: over every frame with the record `UnitFrame.OK`,
the passive conjugation bounds hold along a stage. -/
theorem conjPassive_holds : FrameGen L3c2Unit := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ _ _ _ hCsp hU
  obtain ⟨hBase, hRoot, -, -, hDelta, -, hSlope⟩ := hU
  intro t2 ht2 Ab hAb t4 _ Mo B₀ DS aρ CF Cc h5 τ b δ aac L₁ hτ hb hb1 hδ haac hL₁
  obtain ⟨hB31, hDS, haρ, hCF, -⟩ := h5
  have hB₀ : 0 ≤ B₀ := by linarith
  set Cp : ℝ := max 1 t2.Cpass with hCpd
  have hCp1 : 1 ≤ Cp := le_max_left _ _
  obtain ⟨H₀, Cg, hH₀, hCg, hprobF⟩ := conjPassiveProb_prob c₀ C₀ Ab B₀ Cp hc₀ hC₀ hAb hB₀ hCp1
  obtain ⟨Lp, L₂, L₃, ag, ap, hLpM, hLp4, hL₂16, hL₂8, hL₃1, hag0, hag1, hag10, hap0, hapac, -,
    hreset, hbdd, 𝔟c, h𝔟c, hchain⟩ :=
    cpa_chain H₀ b aac L₁ t2.Cpass τ δ Cg 1 (2 * Csp + 1) hH₀.le hb haac hL₁ hτ hδ hCg
  refine ⟨L₂, ap, hL₂16, hap0, hapac, ?_⟩
  rintro t6 ht6 rfl rfl rfl rfl rfl rfl rfl - hgate
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨2, 1, two_pos, one_pos, fun C ϑ h8 => ?_⟩⟩
  intro t8
  have hC : 2 ≤ C := h8.2.2.1
  have hC' : 0 < t8.C := show 0 < C by linarith
  have hϑ : 0 < t8.ϑ := h8.2.2.2.1
  obtain ⟨haS, haSE, -, -, -, -, -, hζm, hζm1, -, -, -, -, -, hL16, -⟩ := ht6
  have haE : 0 < t6.aEnd := haS.trans haSE
  have hL₀3 : 3 ≤ L₀ := by
    have h2 : (1 : ℝ) ≤ Real.log 16 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    linarith
  have hb1' : t6.bS ≤ 1 := hb1.le
  obtain ⟨a₀, ha₀d⟩ : ∃ a₀ : ℝ, a₀ = conjPassiveStart_a₀ t6.aac t6.τ t6.δR t6.bS := ⟨_, rfl⟩
  have ha₀ : 0 < a₀ := by rw [ha₀d]; exact conjPassiveStart_a₀_pos haac hτ hδ
  have ha₀ac : a₀ ≤ t6.aac := by
    have h1 := min_le_left t6.aac (t6.τ * t6.δR ^ t6.bS / (2 * (1 + t6.τ)))
    rw [ha₀d, conjPassiveStart_a₀]
    linarith
  have hexp1 : 1 ≤ Real.exp (2 * H₀) := Real.one_le_exp (by linarith)
  have hLpe : Lp ≤ Lp * Real.exp (2 * H₀) := le_mul_of_one_le_right (by linarith) hexp1
  have hL₂0 : 0 < t6.L₂ := by linarith
  obtain ⟨δt, hδtd⟩ : ∃ δt : ℝ, δt = 1 / (64 * t6.L₂) := ⟨_, rfl⟩
  obtain ⟨δ₀, hδ₀d⟩ : ∃ δ₀ : ℝ, δ₀ = δt / 4 := ⟨_, rfl⟩
  have hδt0 : 0 < δt := by rw [hδtd]; positivity
  have hδ₀0 : 0 < δ₀ := by rw [hδ₀d]; positivity
  have hδt8 : δt ≤ 1 / 8 := by
    rw [hδtd, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδ₀1 : δ₀ ≤ 1 / 32 := by rw [hδ₀d]; linarith
  have hL₂δ : t6.L₂ * δt ≤ 1 / 8 := by
    rw [hδtd, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδL : 5 * Lp * Real.exp (2 * H₀) * δt ≤ 1 / 8 := by
    rw [hδtd, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδLp : 64 * Lp * δ₀ ≤ 1 := by
    have h1 : 16 * Lp * δt ≤ 1 := by
      rw [hδtd, mul_one_div, div_le_one (by positivity)]
      linarith
    rw [hδ₀d]
    linarith
  obtain ⟨ηs, hηsd⟩ : ∃ ηs : ℝ, ηs = min (δ₀ / 2) (1 / (100 * max 1 t6.L₁)) := ⟨_, rfl⟩
  have hηs0 : 0 < ηs := by rw [hηsd]; exact lt_min (by positivity) (by positivity)
  have hηsδ : ηs ≤ δ₀ / 2 := by rw [hηsd]; exact min_le_left _ _
  have hηsL : ηs ≤ 1 / (100 * max 1 t6.L₁) := by rw [hηsd]; exact min_le_right _ _
  have hηs1 : ηs ≤ 1 := hηsδ.trans (by linarith)
  obtain ⟨𝔪B, hB⟩ := hBase Ab
  obtain ⟨𝔪R, hR⟩ := hRoot Ab
  obtain ⟨𝔪D, hD⟩ := hDelta t8 hϑ hC' (δ₀ / 2) (by positivity) Ab
  obtain ⟨𝔪S, hS⟩ := hSlope Ab
  obtain ⟨Ag₁, hstepF⟩ :=
    conjPassiveStage_step c₀ C₀ Ab B₀ Cp aρ ηs hc₀ hC₀ hAb hB₀ hCp1 haρ hηs0 hηs1
  obtain ⟨Ag₂, hprobE⟩ := hprobF Lp t6.L₂ L₃ (by linarith) (by linarith)
    ⟨𝔟c, fun 𝔟 h => (hchain 𝔟 h).1⟩ L₀ (DS + 1) ((B₀ + 1) * CF + 2) hL₀3 (by linarith)
    (by positivity)
  obtain ⟨𝔟j, -, hjoinB⟩ := conjPassiveStart_join
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (hstepF.and (hprobE.and
    ((conjPassiveTail_prob B₀ DS).and ((conjPassiveProb_card B₀ CF (4 * B₀ + 9) hCF.le).and
    ((cpa_exps c₀ C₀ Lp B₀ hc₀ hC₀ (by linarith) hB₀).and
    ((cpa_big Ab (max 2 (max 𝔟c 𝔟j)) hAb (lt_max_of_lt_left two_pos)).and
    ((conjPassiveStage_small Ab 1e-16 (1 / (2 * L₃)) (by linarith) (by norm_num)
      (by positivity)).and
    ((conjPassiveStage_small Ab (bcExp - 50 * kwExp) (1 / 4) (by linarith)
      (by norm_num [bcExp, kwExp]) (by norm_num)).and
    ((eventually_ge_atTop 𝔪B).and ((eventually_ge_atTop 𝔪R).and ((eventually_ge_atTop 𝔪D).and
    ((eventually_ge_atTop 𝔪S).and (eventually_ge_atTop (10 : ℝ))))))))))))))
  refine ⟨max Ag₁ (max Ag₂ 1), 𝔪₀, fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hstep, hprob, htail, hcard, ⟨hlog1, -, he₀b, hN₀, hN₁, h2N₁, he₁b⟩, hbig, hthr, htS, h1,
      h2,
    h3, h4, h𝔪10⟩ := h𝔪₀ 𝔪 h𝔪
  have hAg1 : Ag₁ ≤ max Ag₁ (max Ag₂ 1) := le_max_left _ _
  have hAg2 : Ag₂ ≤ max Ag₁ (max Ag₂ 1) := (le_max_left _ _).trans (le_max_right _ _)
  have hAg3 : (1 : ℝ) ≤ max Ag₁ (max Ag₂ 1) := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Ag, hAgd⟩ : ∃ Ag : ℝ, Ag = max Ag₁ (max Ag₂ 1) := ⟨_, rfl⟩
  rw [← hAgd] at hAg1 hAg2 hAg3 hfr
  obtain ⟨⟨hγ, hγ𝔪, h𝔟0, h𝔟2, h𝔪𝔟, -, hl63, hlB, -⟩, hmesh, hdiv⟩ :=
    hB B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h1 hfr
  obtain ⟨hYlo, hYhi, hre⟩ := hR B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h2 hfr
  obtain ⟨-, hΔ⟩ := hD B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h3 hfr
  have hslope := hS B₀ DS aρ CF t2 t6 t8 L₀ Ag 𝔪 γ 𝔟 l E m n Ωs g N k (↑Fam) ht2 h4 hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ1 : γ ≤ 1 := by nlinarith
  have h𝔟M := hbig 𝔟 h𝔟0 h𝔪𝔟
  have h𝔟2' : 2 ≤ 𝔟 := (le_max_left _ _).trans h𝔟M
  have h𝔟c' : 𝔟c ≤ 𝔟 := ((le_max_left _ _).trans (le_max_right _ _)).trans h𝔟M
  have h𝔟j' : 𝔟j ≤ 𝔟 := ((le_max_right _ _).trans (le_max_right _ _)).trans h𝔟M
  have h𝔟1 : (1 : ℝ) < 𝔟 := by linarith
  have hthr' : 2 * L₃ ≤ 𝔟 ^ (1e-16 : ℝ) := by
    have h := hthr 𝔟 h𝔟0 h𝔪𝔟
    rw [Real.rpow_neg h𝔟0.le, one_div] at h
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos h𝔟0 _) (by positivity)).1 h
  have htS' : tStar 𝔟 ≤ 1 / 4 := htS 𝔟 h𝔟0 h𝔪𝔟
  have hξ1 : 𝔟 ^ (-bjExp) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by norm_num [bjExp])
  have hξ0 : 0 ≤ 𝔟 ^ (-bjExp) := Real.rpow_nonneg h𝔟0.le _
  have hk : StrictMono k := hdiv.1
  have hkN : k N ≤ n := hdiv.2.1
  have hts : gridTime g (k 0) = dExp * Real.log 𝔟 := hdiv.2.2.1
  have hmono : ∀ {p q : ℕ}, p ≤ q → gridTime g p ≤ gridTime g q := fun h => stb_time_mono g h
  have hrr : ∀ s, zetaRamp t6.ζm s s = t6.ζm := fun s => by
    rw [zetaRamp, sub_self, zero_div, Real.exp_zero, mul_one, min_eq_right hζm1]
  have hl64 := cpp_side h𝔪0.le hγ𝔪 hl63
  have hl1 : 𝔪 ≤ (l : ℝ) := by
    have h32 : 𝔪 ^ 32 ≤ (l : ℝ) := by
      have e : (𝔪 ^ 32) ^ 2 = 𝔪 ^ 64 := by rw [← pow_mul]
      exact (sq_le_sq₀ (by positivity) (Nat.cast_nonneg l)).1 (e ▸ hl64)
    exact (le_self_pow₀ h𝔪1 (by norm_num)).trans h32
  have hmesh10 : g.mesh ≤ 1 / 10 := by
    have hl2 : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl64
    calc g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) := hmesh
      _ ≤ ((l : ℝ) ^ 2) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hAg3)
      _ ≤ 1 / 10 := by
          rw [Real.rpow_neg_one, one_div]
          exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨N₀, hN₀d⟩ : ∃ N₀ : ℕ, N₀ = ⌈(4 * B₀ + 8) * Real.log 𝔪⌉₊ := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁d⟩ : ∃ N₁ : ℕ, N₁ = ⌈8 * Real.log 𝔪⌉₊ := ⟨_, rfl⟩
  rw [← hN₀d] at he₀b hN₀
  rw [← hN₁d] at hN₁ h2N₁ he₁b
  obtain ⟨e₀, he₀d⟩ : ∃ e₀ : ℤ, e₀ = -(N₀ : ℤ) := ⟨_, rfl⟩
  obtain ⟨e₁, he₁d⟩ : ∃ e₁ : ℤ, e₁ = (N₁ : ℤ) := ⟨_, rfl⟩
  have hlow : ∀ s, s ≤ 60 * Real.log 𝔪 → (2 : ℝ) ^ e₀ ≤ m.im ^ 2 * remVar γ s / 2 := by
    intro s hs
    rw [he₀d, _root_.zpow_neg, zpow_natCast]
    have h5 := cpa_depth h𝔪1 hc₀ hγ (Nat.cast_nonneg l) hl63 hlB hYlo hs
    refine he₀b.trans ?_
    linarith
  obtain ⟨Idx, hIdx⟩ : ∃ Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ), Idx = fun u =>
      conjPassiveProb_idx Fam e₀ e₁
        (fun F => conjPassivePath_phi 𝔟 t6.bS g
          (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E 𝔪 γ m.im (0, gridTime g u)) u F)
        (fun v => {(conjPassivePath_rate 𝔟 ag t6.bS
            (zetaRamp t6.ζm (gridTime g (k (lastJoin k u))) (gridTime g u))
            (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E 𝔪 γ m.im (0, gridTime g u))
                v),
          -(conjPassivePath_rate 𝔟 ag t6.bS
            (zetaRamp t6.ζm (gridTime g (k (lastJoin k u))) (gridTime g u))
            (conjPassiveProb_state (0 : Matrix (Site l) (Site l) ℂ) E 𝔪 γ m.im (0, gridTime g u))
            v)}) := ⟨_, rfl⟩
  have hIdxcard : ∀ i, ((Idx i).card : ℝ) ≤ 𝔪 ^ ((B₀ + 1) * CF + 2) := fun i => by
    rw [hIdx]
    refine hcard l hlB Fam e₀ e₁ _ _ hFam.2.2 ?_ ?_ fun v => ?_
    · rw [he₀d]
      push_cast
      linarith
    · rw [he₁d]
      push_cast
      linarith
    · exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton]; norm_num)
  have hIdxshift : ∀ i, ∀ p ∈ Idx i, 0 ≤ p.2.2 ∧ p.2.2 ≤ (l : ℝ) ^ 8 := fun i p hp => by
    rw [hIdx] at hp
    obtain ⟨F, -, e, -, he, r, -, rfl⟩ := conjPassiveProb_mem_idx.1 hp
    refine ⟨by positivity, ?_⟩
    have h5 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ e₁ := zpow_le_zpow_right₀ one_le_two he
    rw [he₁d, zpow_natCast] at h5
    exact h5.trans (h2N₁.trans (pow_le_pow_left₀ h𝔪0.le hl1 8))
  refine ⟨fun ℰ j => conjPassiveProb_tests E 𝔪 γ 𝔟 m Cp Lp t6.L₂ L₃ (5 * Lp * Real.exp (2 * H₀))
    δt g k Idx ℰ j ∩ conjPassiveTail_incr (l := l) (Ωs := Ωs) γ g k j, ?_, ?_⟩
  · exact htail γ hγ hγ𝔪 l hlB n Ωs P g N k _ _ hk hkN (fun ℰ j ω hω => hω.1)
      (hprob γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre n Ωs P g E ρ 2 Cc Ag δt N k
        Idx hAg2 hmesh hdiv hδt0.le hδt8 hL₂δ hIdxcard hIdxshift)
  intro ℰ hℰ A B hAB c d₀ c₀' ω j hj hStart hT hJn
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  have hΔ4 : U.delta t8 𝔟 m.im ≤ 1 / 4 := hΔ.trans (by linarith)
  have hH : ∀ J, RealSym (stageBaseE m.im ℰ ω J) := fun J =>
    passDiagTests_base_realSym m.im ℰ hs ω J
  -- the nodes of a stage
  have hnodeAt : ∀ J, J ≤ j → ∀ t, k J ≤ t → t < k (J + 1) →
      ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k t))) (gridTime g (k (lastJoin k t)))
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω t) (gridTime g t) →
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω t =
          conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω t) ∧
        (gridX g γ t ω, gridTime g t) ∈ rootDomain' (stageBaseE m.im ℰ ω (J + 1)) E γ ∧
        ConjPassiveProb_Node m (𝔟 ^ (-(dExp / 12))) Cp
          (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω t) ∧
        stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω J (t + 1) =
          conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω (t + 1) ∧
        (gridX g γ (t + 1) ω, gridTime g (t + 1)) ∈
          rootDomain' (stageBaseE m.im ℰ ω (J + 1)) E γ ∧
        ConjPassiveStart_Near
          (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω t)
          (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω (t + 1)) ηs ∧
        (∀ x, ‖(conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω t).ν x -
          m / (m.im : ℂ)‖ ≤ δ₀ / 2) ∧
        (∀ x, ‖(conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω (t + 1)).ν x -
          m / (m.im : ℂ)‖ ≤ δ₀) ∧
        ∀ F ∈ Fam, ConjPassiveStart_Base
          (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω t)
          (conjPassivePath_phi 𝔟 t6.bS g
            (conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω t) t F)
          (a₀ * zetaRamp t6.ζm (gridTime g (k J)) (gridTime g t) ^ t6.bS) 𝔟 t2.Cpass t6.L₁ 2 1 := by
    intro J hJ t ht1 ht2 hbd
    rw [cpa_lastJoin hk ht1 ht2] at hbd
    obtain ⟨hord, -, -, hpass, -, -, hrow, hact, -⟩ := hbd
    have hJN : J < N := lt_of_le_of_lt hJ hj
    have hk1 : k (J + 1) ≤ k N := hk.monotone hJN
    have hstop := cpa_stop E 𝔪 γ 𝔟 ρ m g ℰ k ω ((hk.monotone (Nat.zero_le J)).trans ht1) hY hΔ4
      rfl rfl rfl hord fun w hw x => (hpass w hw x).trans (le_max_right 1 t2.Cpass)
    have htn : t < n := lt_of_lt_of_le ht2 (hk1.trans hkN)
    have ht60 : gridTime g (t + 1) ≤ 60 * Real.log 𝔪 := by
      rw [← hdiv.2.2.2.1]
      exact hmono (by omega : t + 1 ≤ k N)
    obtain ⟨e1, hdom, hN, e2, hdom', hnear, hfield⟩ := hstep γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB
      m hYlo hYhi hre n Ωs g E t2.CP C (U.delta t8 𝔟 m.im) Ag ℰ k hk hs hΔ4 hAg1 hmesh ω J t ht1
      ht2 htn ht60 hstop ((hT J hJ).1.1 t ht1 ht2 htn)
    have e3 := (stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω J t ht1 ht2).symm.trans e1
    rw [e3] at hrow hact hpass
    have hf : ∀ x, ‖(conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω t).ν x -
        m / (m.im : ℂ)‖ ≤ δ₀ / 2 := fun x => by
      have h6 := hord.1 x
      rw [e3] at h6
      exact h6.trans hΔ
    refine ⟨e3, hdom, hN, e2, hdom', hnear, hf, fun x => (hfield x).trans (by linarith [hf x]),
      fun F hF => ?_⟩
    rw [ha₀d]
    exact conjPassiveStart_base _ (conjPassivePath_root (hH (J + 1)) hγ h𝔪0 hY hdom) hδ
      (lt_min one_pos (mul_pos hζm (Real.exp_pos _))) hb hb1' hτ
      (lt_of_lt_of_le one_pos (le_max_left _ _)) hrow hact hpass (Finset.mem_coe.2 hF)
      (hFam.1 F hF)
  -- the caps at the start of stage `J`
  obtain ⟨SC, hSC⟩ : ∃ SC : ℕ → Prop, SC = fun J => ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e →
      ConjPassivePath_Cap (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J))
        (conjPassivePath_phi 𝔟 t6.bS g (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)) (k J) F)
        (conjPassivePath_rate 𝔟 ag t6.bS t6.ζm (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J))
          ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) Lp := ⟨_, rfl⟩
  -- one stage up to the node `i`
  have hrun : ∀ J, J ≤ j → ∀ i, k J < i → i ≤ k (J + 1) →
      (∀ t, k J ≤ t → t < i → ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k t))) (gridTime g (k (lastJoin k t)))
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω t) (gridTime g t)) → SC J →
      let D := conjPassivePath_state (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m g ω
      stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω J i = D i ∧ RootState (D i) ∧
        (∀ x, 1 / 2 ≤ (D i).y x ∧ (D i).y x ≤ 2) ∧ (2 : ℝ) ^ e₀ ≤ (D i).β / 2 ∧
        (∀ F ∈ Fam, ConjPassiveStart_Base (D i) (conjPassivePath_phi 𝔟 t6.bS g (D i) i F)
          (a₀ * zetaRamp t6.ζm (gridTime g (k J)) (gridTime g i) ^ t6.bS) 𝔟
          (2 * max 1 t2.Cpass) (2 * max 1 t6.L₁) 4 2) ∧
        (∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → ConjPassivePath_Cap (D i)
          (conjPassivePath_phi 𝔟 t6.bS g (D i) i F) (conjPassivePath_rate 𝔟 ag t6.bS
            (zetaRamp t6.ζm (gridTime g (k J)) (gridTime g i)) (D i) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e)
          t6.L₂) ∧
        (i = k (J + 1) → ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → ConjPassivePath_Cap (D i)
          (conjPassivePath_phi 𝔟 t6.bS g (D i) i F) (conjPassivePath_rate 𝔟 ag t6.bS
            (zetaRamp t6.ζm (gridTime g (k J)) (gridTime g i)) (D i) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e)
          (Lp / 2)) := by
    intro J hJ i hJi hiJ hprov hSJ D
    have hJN : J < N := lt_of_le_of_lt hJ hj
    have hk1 : k (J + 1) ≤ k N := hk.monotone hJN
    have htop : ∀ t, t ≤ k (J + 1) → gridTime g t ≤ 60 * Real.log 𝔪 := fun t ht => by
      rw [← hdiv.2.2.2.1]
      exact hmono (ht.trans hk1)
    have hfacts := fun t (ht1 : k J ≤ t) (ht2 : t < i) =>
      hnodeAt J hJ t ht1 (lt_of_lt_of_le ht2 hiJ) (hprov t ht1 ht2)
    obtain ⟨-, -, -, e2, hdom', hnear, -, hf', -⟩ := hfacts (i - 1) (by omega) (by omega)
    have ei : i - 1 + 1 = i := by omega
    rw [ei] at e2 hdom' hnear hf'
    have hdom : ∀ t, k J ≤ t → t ≤ i →
        (gridX g γ t ω, gridTime g t) ∈ rootDomain' (stageBaseE m.im ℰ ω (J + 1)) E γ := by
      intro t h5 h6
      rcases h6.lt_or_eq with h7 | h7
      · exact (hfacts t h5 h7).2.1
      · rw [h7]; exact hdom'
    have hfield : ∀ t, k J ≤ t → t ≤ i → ∀ x, ‖(D t).ν x - m / (m.im : ℂ)‖ ≤ δ₀ := by
      intro t h5 h6 x
      rcases h6.lt_or_eq with h7 | h7
      · exact ((hfacts t h5 h7).2.2.2.2.2.2.1 x).trans (by linarith)
      · rw [h7]; exact hf' x
    have hpt := cpa_pts (hH (J + 1)) hγ h𝔪0 hY h𝔟0.le hFam.1 hζm hb ha₀.le hL₁ hηs0.le hηsL hJi
      hdom hfield (fun t h5 h6 => (hfacts t h5 h6).2.2.2.2.2.2.2.2) hnear
    obtain ⟨e0, -⟩ := hfacts (k J) le_rfl hJi
    have hstart : ∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e → ConjPassivePath_Cap (D (k J))
        (conjPassivePath_phi 𝔟 t6.bS g (D (k J)) (k J) F)
        (conjPassivePath_rate 𝔟 ag t6.bS (zetaRamp t6.ζm (gridTime g (k J)) (gridTime g (k J)))
          (D (k J)) ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) Lp := by
      intro F hF e he
      rw [hrr, show D (k J) = stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J) from e0.symm]
      rw [hSC] at hSJ
      exact hSJ F hF e he
    have hConst : ConjPassivePath_Const (l := l) H₀ t6.bS a₀ (2 * max 1 t2.Cpass)
        (2 * max 1 t6.L₁) Lp t6.L₂ L₃ ag 𝔟 := by
      refine ⟨hLp4, hL₂8.le, hH₀.le, hL₃1, hag0, ha₀, by positivity, hthr',
        fun M φ r w θ => hreset l M φ r w θ, fun d φ Z w r => ?_, ?_⟩
      · rw [ha₀d]
        exact hbdd l d φ Z 𝔟 w r
      · rw [ha₀d]
        exact (hchain 𝔟 h𝔟c').2.1 l
    have hlenJ := hdiv.2.2.2.2 J hJN
    have he₁J : ∀ e : ℤ, e₁ < e → 1 + 2 * (‖m‖ + m.im) ≤ (2 : ℝ) ^ e / (32 * Lp * m.im) := by
      intro e he
      have h5 : (2 : ℝ) ^ (N₁ + 1) ≤ (2 : ℝ) ^ e := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ one_le_two (by rw [he₁d] at he; push_cast; omega)
      have h6 : ‖m‖ ≤ C₀ * (2 + Real.log 𝔪) + m.im := by
        have h7 := Complex.norm_le_abs_re_add_abs_im m
        rw [abs_of_pos hY] at h7
        linarith
      have h7 := he₁b m.im hY.le hYhi
      have h8 : (1 + 2 * (‖m‖ + m.im)) * (32 * Lp * m.im) ≤
          32 * Lp * m.im * (1 + 2 * (C₀ * (2 + Real.log 𝔪) + 2 * m.im)) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [le_div_iff₀ (by positivity)]
      linarith
    obtain ⟨hcaps, hend⟩ := cpa_run (Idx := Idx) (e₀ := e₀) (e₁ := e₁) hConst hγ hγ1 h𝔪0 hY h𝔟0
      hb hb1' hζm hδ₀0.le hδ₀1 (by rw [hδ₀d]; linarith) hδt8 hδL hδLp hs hFam.1 hk
      (hk1.trans hkN) hL₀3 hlenJ.1 hlenJ.2 hmesh10 (hT J hJ).1 (hT J hJ).2 hJi.le hiJ hpt
      (fun t h5 h6 => (hfacts t h5 h6).2.2.1)
      (fun t _ h6 => by
        rw [cpp_path_state, cpp_state_β]
        exact hlow _ (htop t (h6.trans hiJ)))
      he₁J (fun u => by rw [hIdx]) hstart
    have hpti := hpt i hJi.le le_rfl
    refine ⟨e2, conjPassivePath_root (hH (J + 1)) hγ h𝔪0 hY hpti.1,
      fun x => conjPassiveStage_y hY (by linarith) hpti.2.1 x, ?_, hpti.2.2, hcaps, hend⟩
    dsimp only [D]
    rw [cpp_path_state, cpp_state_β]
    exact hlow _ (htop i hiJ)
  -- the caps across the join `J`
  have hjoinCaps : ∀ J ≤ j + 1,
      (∀ x, ‖(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J).ν x - m / (m.im : ℂ)‖ ≤ δ₀ / 2) →
      (∀ F ∈ Fam, ∀ e : ℤ, e₀ ≤ e →
        ConjPassivePath_Cap (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J)
          (conjPassivePath_phi 𝔟 t6.bS g (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J) (k J) F)
          (conjPassivePath_rate 𝔟 ag t6.bS t6.ζm (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J)
            ((2 : ℝ) ^ e)) ((2 : ℝ) ^ e) (Lp - 1)) →
      SC J := by
    intro J hJ hν hcap
    rw [hSC]
    intro F hF e he
    obtain ⟨hroot, -, hroot', -, hm', hβ'⟩ := cpa_join_states E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪0
      hY h𝔟1 J hδ₀1 htS' hν (hJn J hJ).1
    obtain ⟨-, -, -, hJW⟩ := hJn J hJ
    exact cpa_join_caps hroot hroot' hm' hβ' (hFam.1 F hF) hζm hAb haE hag0 (by linarith)
      (by linarith) hξ0 hξ1 (by positivity) hgate (fun q h5 h6 => (hJW q h5 h6).2)
      (hcap F hF e he)
  -- the caps at the stage starts
  have hStarts : ∀ J ≤ j + 1,
      (∀ i', k 0 ≤ i' → i' < k J → ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k i'))) (gridTime g (k (lastJoin k i')))
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i') (gridTime g i')) →
      (∀ j' ≤ J, ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k (k j' - 1))))
        (gridTime g (k (lastJoin k (k j' - 1)))) (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j')
        (gridTime g (k j'))) → SC J := by
    intro J
    induction J with
    | zero =>
      intro hJ _ hpre
      have hν : ∀ x, ‖(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).ν x - m / (m.im : ℂ)‖ ≤ δ₀ / 2 :=
        fun x => ((hpre 0 le_rfl).1.1 x).trans hΔ
      obtain ⟨hroot, -⟩ := cpa_join_states E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪0 hY h𝔟1 0 hδ₀1 htS'
        hν (hJn 0 hJ).1
      refine hjoinCaps 0 hJ hν fun F hF e he => ?_
      have hroot0 := hroot.1
      exact cpa_start_cap hroot h𝔟1 hCsp (hslope ω hStart ℰ) hts hb hb1' hζm hζm1 hag0 hag1 hLpM
        (by positivity) (hFam.1 F hF)
    | succ J ih =>
      intro hJ hpr hpre
      have hJJ : k J < k (J + 1) := hk (Nat.lt_succ_self J)
      have hSJ := ih (by omega) (fun i' h5 h6 => hpr i' h5 (by omega))
        fun j' hj' => hpre j' (by omega)
      obtain ⟨e1, -, -, -, -, -, hend⟩ := hrun J (by omega) (k (J + 1)) hJJ le_rfl
        (fun t ht1 ht2 => hpr t ((hk.monotone (Nat.zero_le J)).trans ht1) ht2) hSJ
      rw [stageRunDataE_eq_pre] at e1
      have hν : ∀ x, ‖(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (J + 1)).ν x - m / (m.im : ℂ)‖ ≤ δ₀ / 2 :=
        fun x => ((hpre (J + 1) le_rfl).1.1 x).trans hΔ
      obtain ⟨hroot, -⟩ := cpa_join_states E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪0 hY h𝔟1 (J + 1) hδ₀1
        htS' hν (hJn (J + 1) hJ).1
      refine hjoinCaps (J + 1) hJ hν fun F hF e he => ?_
      have h5 := hend rfl F hF e he
      rw [← e1] at h5
      exact cpa_frozen_rate hroot hζm (cpa_ramp hζm hζm1 (hmono hJJ.le)).1 hb hLp4 (by positivity)
        h5
  -- the inputs of the step after the join `J`
  have hjoinBase : ∀ J ≤ j + 1, ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k (k J - 1))))
        (gridTime g (k (lastJoin k (k J - 1)))) (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J)
        (gridTime g (k J)) →
      ∀ F ∈ Fam, ConjPassiveStart_Base (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J))
        (conjPassivePath_phi 𝔟 t6.bS g (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)) (k J) F)
        (a₀ * t6.ζm ^ t6.bS) 𝔟 (2 * max 1 t2.Cpass) (2 * max 1 t6.L₁) 4 2 := by
    intro J hJ hbd F hF
    have hsF := cpa_lastTime g hk J
    obtain ⟨hord, -, -, hpass, -, -, hrow, hact, -⟩ := hbd
    have hν : ∀ x, ‖(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J).ν x - m / (m.im : ℂ)‖ ≤ δ₀ / 2 :=
      fun x => (hord.1 x).trans hΔ
    obtain ⟨hroot, hy, hroot', -, hm', hβ'⟩ := cpa_join_states E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪0
      hY h𝔟1 J hδ₀1 htS' hν (hJn J hJ).1
    obtain ⟨-, hJA, hJP, hJW⟩ := hJn J hJ
    obtain ⟨hζp, -⟩ := cpa_ramp (sF := gridTime g (k (lastJoin k (k J - 1)))) hζm hζm1 hsF
    have hbase := conjPassiveStart_base _ hroot hδ (hζm.trans_le hζp) hb hb1' hτ
      (lt_of_lt_of_le one_pos (le_max_left _ _)) hrow hact hpass (Finset.mem_coe.2 hF)
      (hFam.1 F hF)
    have hbase2 := conjPassiveStart_mono h𝔟0.le hL₁.le hbase
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hζm.le hζp hb.le)
        (conjPassiveStart_a₀_pos haac hτ hδ).le)
      (le_max_right 1 t2.Cpass) (le_max_right 1 t6.L₁) le_rfl le_rfl
    have hs0 : s₀ ≤ gridTime g (k J) := by
      have h5 := hmono (hk.monotone (Nat.zero_le J))
      rw [hts] at h5
      exact h5
    obtain ⟨hA1, hA2, -, hA4⟩ := hAB.2.1 _ hs0
    have hK : (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J).m = 𝔪 / m.im :=
      (conjActiveStart_pre_data E 𝔪 γ 𝔟 ρ m g ℰ k ω J).1
    have ha : a₀ = min t6.aac (t6.τ * t6.δR ^ t6.bS / (2 * (1 + t6.τ))) / 2 := by
      rw [ha₀d, conjPassiveStart_a₀]
    rw [← ha] at hbase2
    have hjn := hjoinB 𝔟 h𝔟j' l (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J)
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)) (A (gridTime g (k J))) t6.bS
      (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k J))) (a₀ * t6.ζm ^ t6.bS) (max 1 t2.Cpass)
      (max 1 t6.L₁) F hroot' hβ' hm' hy hb hb1' (lt_of_lt_of_le one_pos (le_max_left _ _))
      (le_max_left _ _) (le_max_left _ _) ((Real.rpow_nonneg h𝔟0.le _).trans hA1)
      (hA2.trans (hA4.trans (le_of_eq (by rw [hK])))) hJA hJP
      (fun q hq0 hq => (hJW q hq0 (conjPassiveStart_rate hζm hAb haE hgate
        (hq.trans (mul_le_mul_of_nonneg_right ha₀ac (Real.rpow_nonneg hζm.le _))))).2)
      (hFam.1 F hF) hbase2
    rwa [(cpa_cap_scale (g := g) hm' hβ' 𝔟 ag t6.bS t6.ζm (k J) F 0).1]
  refine ⟨fun i hi0 hij hprov hpre => ?_, fun j' hj'1 hj'j hprov hpre => ?_⟩
  · change PassConjLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (↑Fam) 𝔪 𝔟 t6.ap
      (zetaRamp t6.ζm (gridTime g (k (lastJoin k i))) (gridTime g i)) t6.bS
      (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g i)) C t6.L₂
    obtain ⟨J, hJi, hiJ⟩ := passDiagCompare_stageIdx k hk hi0
    have hJj : J ≤ j + 1 := hk.le_iff_le.1 (hJi.trans hij)
    rw [cpa_lastJoin hk hJi hiJ]
    have hSJ := hStarts J hJj (fun i' h5 h6 => hprov i' h5 (by omega))
      fun j' hj' => hpre j' ((hk.monotone hj').trans hJi)
    rcases hJi.eq_or_lt with h5 | h5
    · rw [← h5, hrr]
      have hbd := hpre J hJi
      have hν : ∀ x, ‖(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J).ν x - m / (m.im : ℂ)‖ ≤ δ₀ / 2 :=
        fun x => (hbd.1.1 x).trans hΔ
      obtain ⟨-, -, hroot', hy', -, hβ'⟩ := cpa_join_states E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪0
        hY h𝔟1 J hδ₀1 htS' hν (hJn J hJj).1
      have hJN : k J ≤ k N := hk.monotone (by omega)
      rw [hSC] at hSJ
      refine cpa_line Fam ((hchain 𝔟 h𝔟c').2.2 l) hFam.1 hb hb1' hag0 hC hζm hζm1 _ hroot' hy'
        (fun F hF => by rw [← ha₀d]; exact hjoinBase J hJj hbd F hF) (e₀ := e₀) ?_
        fun F hF e he σ hσ =>
          conjPassiveCol_opLe_mono (hSJ F hF e he σ hσ) (by linarith) (by linarith)
      rw [hβ', (conjActiveStart_pre_data E 𝔪 γ 𝔟 ρ m g ℰ k ω J).2]
      exact hlow _ (by rw [← hdiv.2.2.2.1]; exact hmono hJN)
    · have hJj' : J ≤ j := by
        by_contra h
        have h6 : J = j + 1 := by omega
        rw [h6] at h5
        omega
      obtain ⟨e1, hroot, hy, hβ, hbase, hcaps, -⟩ := hrun J hJj' i h5 hiJ.le
        (fun t ht1 ht2 => hprov t ((hk.monotone (Nat.zero_le J)).trans ht1) ht2) hSJ
      rw [stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω J i hJi hiJ] at e1
      rw [e1]
      obtain ⟨hζ, hζ1⟩ := cpa_ramp hζm hζm1 (hmono hJi)
      exact cpa_line Fam ((hchain 𝔟 h𝔟c').2.2 l) hFam.1 hb hb1' hag0 hC (hζm.trans_le hζ) hζ1 _
        hroot hy (fun F hF => by rw [← ha₀d]; exact hbase F hF) hβ hcaps
  · change PassConjLine (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j') (↑Fam) 𝔪 𝔟 t6.ap
      (zetaRamp t6.ζm (gridTime g (k (lastJoin k (k j' - 1)))) (gridTime g (k j'))) t6.bS
      (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k j'))) C t6.L₂
    obtain ⟨J, rfl⟩ : ∃ J, j' = J + 1 := ⟨j' - 1, by omega⟩
    have hJJ : k J < k (J + 1) := hk (Nat.lt_succ_self J)
    rw [cpa_lastJoin hk (show k J ≤ k (J + 1) - 1 by omega) (by omega)]
    have hSJ := hStarts J (by omega) (fun i' h5 h6 => hprov i' h5 (by omega))
      fun j'' hj'' => hpre j'' (by omega)
    obtain ⟨e1, hroot, hy, hβ, hbase, hcaps, -⟩ := hrun J (by omega) (k (J + 1)) hJJ le_rfl
      (fun t ht1 ht2 => hprov t ((hk.monotone (Nat.zero_le J)).trans ht1) ht2) hSJ
    rw [stageRunDataE_eq_pre] at e1
    rw [e1]
    obtain ⟨hζ, hζ1⟩ := cpa_ramp hζm hζm1 (hmono hJJ.le)
    exact cpa_line Fam ((hchain 𝔟 h𝔟c').2.2 l) hFam.1 hb hb1' hag0 hC (hζm.trans_le hζ) hζ1 _
      hroot hy (fun F hF => by rw [← ha₀d]; exact hbase F hF) hβ hcaps

end

end AndersonEdge
