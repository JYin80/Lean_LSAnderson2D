module

public import Anderson2D.Stage.Scalar
public import Anderson2D.Stage.ProcessE
public import Anderson2D.Stage.ScalarField

/-!
# The scalar step of a stage

The analytic line `‖Q‖ ≤ 𝔟^{−d/10⁴}` at every node of a stage and at the incoming state of the
next join, and the scalar step over per-join cell families with causal scalar tests.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The nodes, the path and the telescoping of a stage -/

/-- A vector is the sum of its parts in the ranges of `Π` and `Π₀`. -/
private theorem ss_split (f : Site l → ℝ) : constProj *ᵥ f + offConst *ᵥ f = f := by
  rw [← add_mulVec, offConst, add_sub_cancel, one_mulVec]

/-- The square of a real vector is nonnegative. -/
private theorem ss_sq_nonneg (w : Site l → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The form of a symmetric idempotent is the square of its range. -/
private theorem ss_proj_form {P : Matrix (Site l) (Site l) ℝ} (hT : Pᵀ = P) (hI : P * P = P)
    (f : Site l → ℝ) : f ⬝ᵥ (P *ᵥ f) = (P *ᵥ f) ⬝ᵥ (P *ᵥ f) := by
  calc f ⬝ᵥ (P *ᵥ f) = f ⬝ᵥ (P *ᵥ (P *ᵥ f)) := by rw [mulVec_mulVec, hI]
    _ = (f ᵥ* P) ⬝ᵥ (P *ᵥ f) := dotProduct_mulVec _ _ _
    _ = (P *ᵥ f) ⬝ᵥ (P *ᵥ f) := by rw [← mulVec_transpose, hT]

/-- A gap `cΠ₀ ≼ L` with `c > 0` makes `L + Π` invertible. -/
private theorem ss_gap_unit {L : Matrix (Site l) (Site l) ℝ} {c : ℝ} (hc : 0 < c)
    (h : LoewnerLe (c • offConst) L) : IsUnit (L + constProj).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  obtain ⟨hPP, hPT, -, -, hOO, hOT⟩ := stb_proj (l := l)
  have h1 : v ⬝ᵥ (L *ᵥ v) + v ⬝ᵥ (constProj *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← add_mulVec, hv, dotProduct_zero]
  have h2 := h v
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
  rw [ss_proj_form hPT hPP] at h1
  rw [ss_proj_form hOT hOO] at h2
  have h3 := ss_sq_nonneg (constProj *ᵥ v)
  have h4 := ss_sq_nonneg (offConst *ᵥ v)
  have h5 : c * ((offConst *ᵥ v) ⬝ᵥ (offConst *ᵥ v)) ≤ 0 := by linarith
  have h6 : (offConst *ᵥ v) ⬝ᵥ (offConst *ᵥ v) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h5 hc) h4
  have h7 : (constProj *ᵥ v) ⬝ᵥ (constProj *ᵥ v) = 0 := by
    have := mul_nonneg hc.le h4
    linarith
  rw [dotProduct_self_eq_zero] at h6 h7
  exact hv0 (by rw [← ss_split v, h6, h7, add_zero])

/-- The stopping index of a stage is at least `m` when the node condition holds at the first `m`
nodes of the stage. -/
private theorem ss_le_stop {OK : ℕ → Prop} {k : ℕ → ℕ} {j m : ℕ} (hm : m ≤ k (j + 1) - k j)
    (h : ∀ r < m, OK (k j + r)) : m ≤ stageStop OK k j := by
  classical
  unfold stageStop
  split_ifs with h'
  · rw [Nat.le_find_iff]
    exact fun r hr hc => hc.2 (h r hr)
  · exact hm

/-- `c₀ = β/𝔪` of the free reference is `Y³/𝔪²`. -/
private theorem ss_c0 {E 𝔪 : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) :
    (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m = m.im ^ 3 / 𝔪 ^ 2 := by
  simp only [clData, remVar, neg_zero, Real.exp_zero]
  field_simp

/-- Under the field line with `Δ ≤ 1/2`, `|y − 1| ≤ Δ`. -/
private theorem ss_y {m : ℂ} (hY : 0 < m.im) {d : RespData l} {Δ : ℝ}
    (h : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) (x : Site l) : |d.y x - 1| ≤ Δ := by
  have h2 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have h3 := Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))
  rw [Complex.sub_im, h2] at h3
  exact h3.trans (h x)

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state of the run of stage `r` is a positive solution at every successful node of the
stage, the incoming state of the next join included. -/
private theorem ss_rootState (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r i : ℕ) (hji : k r ≤ i)
    (hij : i ≤ k (r + 1)) (hsome : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) :
    RootState (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) := by
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hrs := stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY h𝔟 ω
  rcases hij.lt_or_eq with hlt | heq
  · rw [stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hlt] at hsome
    have hR : stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i =
        stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i := by rw [stageRoot_eq_E, hE]
    have h1 := hrs.2 i ((hk.monotone (Nat.zero_le r)).trans hji) (by rw [hR]; exact hsome)
    rwa [← stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i,
      ← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hlt] at h1
  · subst heq
    rw [stageRunE_eq_pre] at hsome
    have hP : stagePreRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω (r + 1) =
        stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1) := by rw [stagePreRoot_eq_E, hE]
    have h1 := hrs.1 (r + 1) (by rw [hP]; exact hsome)
    rwa [← stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω (r + 1),
      ← stageRunDataE_eq_pre E 𝔪 𝔟 ρ m g ℰ k ω r] at h1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root just after a successful jump is `Y` times the field of the continued state of
Proposition 9 [co:jump]. -/
private theorem ss_post (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r : ℕ)
    (hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome)
    (hjump : JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)) :
    stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r) = some (fun x => (m.im : ℂ) *
      (jumpState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)).ν x) := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hroot
  have e : stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r = stagePreOfE E 𝔪 m g ℰ k ω r (some ν) := by
    rw [stagePreE, hν]
  rw [e] at hjump ⊢
  rw [stageRunE, Nat.sub_self, baseRun, hν, stagePostE, Option.bind_some, ite_eq_left hjump]

/-- The continuation branch of a node with its step ball: `ν` is a `C³` branch of positive roots,
the base step from the root of the node returns it, and the primitive caps hold. -/
private theorem ss_branch {H0 : Matrix (Site l) (Site l) ℂ} {E γ V ρ : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ} (hRS : RealSym H0) (hγ : 0 < γ)
    (hV : (l : ℝ) ^ 2 ≤ V) (hβV : (remVar γ p.2)⁻¹ ≤ V)
    (hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀)
    (hinv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3))
    (hcap : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)) :
    let ν := stepTestBound_nu H0 E γ ρ ν₀
    let U := stepTestBound_U V ρ p
    IsBranch' H0 E γ ν U ∧ p ∈ U ∧ ν p = ν₀ ∧
      (∀ q ∈ U, baseStep H0 E γ ρ q ν₀ = some (ν q)) ∧
      ∃ T : ℝ, BaseExpand_Prim H0 E γ ν U V T := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  have H := hbr l H0 E γ V ρ p ν₀ hRS hγ hV hβV hroot hinv hcap hρ hρle
  intro ν U
  have hbranch : IsBranch' H0 E γ ν U := H.1
  have hpU : p ∈ U := H.2.1
  have hνp : ν p = ν₀ := H.2.2.1
  have hstep : ∀ q ∈ U, ∀ x, ‖ν q x - ν₀ x‖ ≤ ρ / 2 := fun q hq => (H.2.2.2.1 q hq).2
  have hder : ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ j ν q‖ ≤ Cd * V ^ A ∧
      ∀ a b : Site l, ‖iteratedFDeriv ℝ j
        (fun q' => (branchData' H0 (1 / γ) E γ ν q').G a b) q‖ ≤ Cd * V ^ A := H.2.2.2.2.2
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hV
  have hV0 : 0 < V := by linarith
  have hV18 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hρ1 : ρ ≤ 1 / 1000 := by
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρle
      _ ≤ 1 / (1000 * (4 / 3)) * 1 := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hρV : ρ ≤ V⁻¹ := by
    have h1 : V ^ (-18 : ℝ) ≤ V ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρle
      _ ≤ 1 * V ^ (-18 : ℝ) := by gcongr; norm_num
      _ ≤ V⁻¹ := by rw [one_mul]; exact h1
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := by
    intro q hq
    have h1 : 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
      calc 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / (1000 * (4 / 3)) * 1 * 1 := by
            gcongr
            linarith
        _ ≤ 1 / 2 := by norm_num
    have h2 : 0 ≤ ‖q.1 - p.1‖ := norm_nonneg _
    have h3 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ := hq
    linarith
  have hP := (be_prim (H0 := H0) (E := E) (γ := γ) (V := V) (ρ := ρ) (p := p) (ν₀ := ν₀)
    (ν := ν) (U := U) (Cd := Cd) (A := A)
    hRS hγ hV hβV hroot hcap hρV hCd hA hbranch hds hstep hder).1
  exact ⟨hbranch, hpU, hνp, fun q hq => (H.2.2.2.1 q hq).1, _, hP⟩

/-- The data of a node of the run of stage `r` at which the ordinary conditions hold: the branch
bundle of Proposition 7 [cl:out], the node step, the positive solution, the bounds
`‖Q‖ ≤ 1/4`, `|y − 1| ≤ Δ`, `J₀/𝔪 ≤ 𝔟^{−d/12}` and the gap of the Laplacian. -/
private theorem ss_bundle {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {m : ℂ}
    (h : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (r i : ℕ) (hji : k r ≤ i) (hij : i < k (r + 1)) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hord : stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) :
    let γ := 1 / 𝔪
    let H0 := stageBaseE m.im ℰ ω (r + 1)
    let ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0
    let p := (gridX g γ i ω, gridTime g i)
    let ν := stepTestBound_nu H0 E γ ρ ν₀
    let U := stepTestBound_U V ρ p
    let d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i
    BranchState' H0 E γ m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p ∧
      baseBranch H0 E γ m.im ν p = d ∧
      (∀ q ∈ U, baseStep H0 E γ ρ q ν₀ = some (ν q)) ∧
      (∃ T : ℝ, BaseExpand_Prim H0 E γ ν U V T) ∧
      RootState d ∧ OpNormLe (analyticQ d.G d.β) (1 / 4) ∧
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2) ∧ d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) ∧
      0 ≤ d.J 0 / d.m ∧ IsUnit (d.Lap + constProj).det := by
  intro γ H0 ν₀ p ν U d
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := by linarith [h.hY8]
  have hγ : 0 < γ := one_div_pos.2 h𝔪0
  have ht0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  obtain ⟨hβV, W, hW0, hW2, hgapW⟩ := h.hgap _ ht0 ht
  obtain ⟨hsome, hroot, hinv, hcap, hlap, hQ⟩ := stageRun_ordNode E 𝔪 𝔟 ρ CP Bs C ϑ V W m g
    ℰ k ω r i hs hk h𝔪0 hY h.h𝔟 hji hij h.hΔ h.hQ h.hcapV hW0 hW2 hgapW hord
  have hRS : RealSym H0 := by
    have hS : ((∑ j' ∈ Finset.range (r + 1), ℰ j' ω)ᵀ) =
        ∑ j' ∈ Finset.range (r + 1), ℰ j' ω := by
      rw [transpose_sum]
      exact Finset.sum_congr rfl fun j' _ => (hs j' ω).eq
    have hh : RealSym (hopping l) := Probe.realSym_hopping
    refine ⟨?_, fun x z => ?_⟩
    · refine hh.1.add (Matrix.IsHermitian.ext fun x z => ?_)
      have h1 := congrFun (congrFun hS x) z
      simp only [transpose_apply] at h1
      simp [Complex.conj_ofReal, h1]
    · simp [H0, stageBaseE, hh.2]
  obtain ⟨hbranch, hpU, hνp, hstep, hT⟩ := ss_branch (H0 := H0) (E := E) (γ := γ) (V := V)
    (ρ := ρ) (p := p) (ν₀ := ν₀) hRS hγ h.hlV hβV hroot hinv hcap h.hρ h.hρV
  have hbd : baseBranch H0 E γ m.im ν p = d := by
    change baseData H0 E γ m.im p (ν p) = baseData H0 E γ m.im p ν₀
    rw [show ν p = ν₀ from hνp]
  have hRSd : RootState d :=
    ss_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY h.h𝔟 r i hji hij.le hsome
  have hdE : d = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i :=
    stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hij
  have hO : scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m d (gridTime g i) := by
    rw [hdE]; exact hord.2
  have hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2 := fun x => by
    have := abs_le.1 ((ss_y hY hO.1 x).trans h.hΔ)
    constructor <;> linarith [this.1, this.2]
  have hPS : PolySize d 𝔪 (1 * (2 * B₀ + 64)) :=
    stb_poly d rfl rfl hy h.hY8 h.hYm ht0 ht h.h𝔪 h.hlB (by rw [Real.rpow_one])
      (by linarith [h.h𝔪]) h.hB₀
  have hyp : ∀ x, 0 < d.y x := fun x => by linarith [(hy x).1]
  have hh : 0 < d.h := div_pos hRSd.1 hRSd.2.1
  have hinvd : InvBound d (4 / 3) := (invBound_iff_opNormLe d (4 / 3) hh hyp).mpr (stp_invCap hQ)
  have hst : BranchState' H0 E γ m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p :=
    ⟨hRS, hγ, hY, by linarith [h.h𝔪], hbranch, hpU, by rw [hbd]; exact hinvd,
      by rw [hbd]; exact hPS⟩
  have hm0 : 0 < d.m := hRSd.2.1
  have hJ0 : 0 ≤ d.J 0 := by
    have hmass := (field_markov d hRSd).2.2.2.2.1
    exact Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hmass z).le (by simp)) (sq_nonneg _)
  have hε : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) := by
    rw [div_le_iff₀ hm0]
    have := hO.2.2.2.2.2.1.trans hO.2.2.2.2.2.2.1
    linarith
  have hV0 : 0 < V := lt_of_lt_of_le hY h.hYV
  have hunit : IsUnit (d.Lap + constProj).det := by
    refine ss_gap_unit (inv_pos.2 hV0) fun f => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact hlap f
  exact ⟨hst, hbd, hstep, hT, hRSd, hQ, hy, hε, div_nonneg hJ0 hm0.le, hunit⟩

/-- On the start event, the draw bounds of the tests and the joins, with the ordinary condition at
the nodes before `i'`: every run of a stage up to the stage of `i'` succeeds up to `i'`, and the
stopping index of each of these stages lies beyond `i'`. -/
private theorem ss_path {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {m : ℂ}
    (h : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (N j s i' : ℕ) (hjN : j < N) (hkN : k N ≤ n)
    (hsw : gridTime g (k N) = 60 * Real.log 𝔪)
    (hstart : (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome)
    (hdraw : ∀ r ≤ j, ∀ i, k r ≤ i →
      i < k r + stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r → i < n →
      ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)))
    (hjump : ∀ r ≤ j + 1, JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟))
    (hstep : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ)
    (hsj : s ≤ j + 1) (hlo : k s ≤ i') (hhi : i' ≤ k (s + 1)) (hlast : s = j + 1 → i' = k s)
    (hOrd : ∀ i, k 0 ≤ i → i < i' →
      scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    i' ≤ n ∧ (∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪) ∧ ∀ r ≤ s,
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤ stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r := by
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hi'j : i' ≤ k (j + 1) := by
    rcases hsj.lt_or_eq with h' | h'
    · exact hhi.trans (hk.monotone (by omega))
    · rw [hlast h', h']
  have hi'N : i' ≤ k N := hi'j.trans (hk.monotone (by omega))
  have htime : ∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪 := fun i hi =>
    hsw ▸ stb_time_mono g (hi.trans hi'N)
  refine ⟨hi'N.trans hkN, htime, ?_⟩
  -- one stage from the success at its first node
  have hstage : ∀ r ≤ s, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).isSome →
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤ stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r := by
    intro r hr h0
    have hkr : k r ≤ i' := (hk.monotone hr).trans hlo
    have hkr1 : k r < k (r + 1) := hk (Nat.lt_add_one r)
    have hOK : ∀ i, k r ≤ i → i < min (k (r + 1)) i' →
        (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome →
        stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i := by
      intro i hi hlt hsome
      refine ⟨?_, hOrd i ((hk.monotone (Nat.zero_le r)).trans hi) (by omega)⟩
      rwa [← stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω r i hi (by omega)]
    have key : ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
        ∀ i₁, k r ≤ i₁ → i₁ ≤ i → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i₁).isSome := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        intro _ i₁ h1 h2
        rw [le_antisymm h2 h1]
        exact h0
      | succ i hi ih =>
        intro hle i₁ h1 h2
        have ih' := ih (by omega)
        rcases h2.lt_or_eq with h2 | h2
        · exact ih' i₁ h1 (by omega)
        subst h2
        have hir : i < k (r + 1) := by omega
        have hii : i < i' := by omega
        have hrj : r ≤ j := by
          by_contra hrj
          have hrs : r = s := by omega
          have := hlast (by omega)
          rw [← hrs] at this
          omega
        have hord : ∀ i₂, k r ≤ i₂ → i₂ ≤ i → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i₂ :=
          fun i₂ h3 h4 => hOK i₂ h3 (by omega) (ih' i₂ h3 h4)
        have hstop : i + 1 - k r ≤
            stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r :=
          ss_le_stop (by omega) fun r' hr' => hord (k r + r') (by omega) (by omega)
        have hin : i < n := by omega
        have hd := hdraw r hrj i hi (by omega) hin
        have hb := ss_bundle h g ℰ k ω hs hk r i hi hir (htime i hii.le) (hord i hi le_rfl)
        obtain ⟨-, -, hbs, -⟩ := hb
        have hmem : (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ∈
            stepTestBound_U V ρ (gridX g (1 / 𝔪) i ω, gridTime g i) := by
          change ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            |gridTime g (i + 1) - gridTime g i| < _
          rw [abs_of_nonneg (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))]
          exact hstep i hin hd
        have h5 := hbs _ hmem
        obtain ⟨ν₀, hν₀⟩ := Option.isSome_iff_exists.1 (ih' i hi le_rfl)
        rw [hν₀, Option.getD_some] at h5
        rw [stageRunE_succ E 𝔪 𝔟 ρ m g ℰ k ω r i hi, hν₀, Option.bind_some, h5]
        rfl
    have hsome : ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
        (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome :=
      fun i hi hle => key i hi hle i hi le_rfl
    refine ⟨hsome, fun i hi hlt => hOK i hi hlt (hsome i hi hlt.le), ?_⟩
    refine ss_le_stop (by omega) fun r' hr' => ?_
    exact hOK (k r + r') (by omega) (by omega) (hsome _ (by omega) (by omega))
  -- the success at the first node of each stage
  have hfirst : ∀ r ≤ s, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).isSome := by
    intro r
    induction r with
    | zero =>
      intro _
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).isSome := hstart
      rw [ss_post E 𝔪 𝔟 ρ m g ℰ k ω 0 hroot (hjump 0 (by omega))]
      rfl
    | succ r ih =>
      intro hr
      have h1 := (hstage r (by omega) (ih (by omega))).1
      have h2 : k (r + 1) ≤ i' := (hk.monotone hr).trans hlo
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).isSome := by
        rw [← stageRunE_eq_pre]
        exact h1 _ (hk.monotone (Nat.le_succ r)) (le_min le_rfl h2)
      rw [ss_post E 𝔪 𝔟 ρ m g ℰ k ω (r + 1) hroot (hjump (r + 1) (by omega))]
      rfl
  exact fun r hr => hstage r hr (hfirst r hr)

end Run

/-- Telescoping along the run of stage `r` from its first node: the change of a tracked observable
is the drift plus the primitive plus the second-order sum of the stage tests of the `ℰ`-process,
up to `κ` times the elapsed time. -/
private theorem ss_tele : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs κ : ℝ} {m : ℂ}
      (_ : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    ∀ r e : ℕ, k r ≤ e → e ≤ k (r + 1) → e ≤ n →
      (∀ i ≤ e, gridTime g i ≤ 60 * Real.log 𝔪) →
      (∀ i, k r ≤ i → i < e → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) →
      (∀ i, k r ≤ i → i < e → ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
        (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * V ^ (-A₁) * ρ) →
      (∀ i, k r ≤ i → i < e → C₁ * V ^ A₁ *
        (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
        κ * (gridTime g (i + 1) - gridTime g i)) →
    ∀ X ∈ baseObs (l := l) 0, ∀ a b : Site l,
      ‖X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e) a b -
          X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) a b -
          scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e X a b -
          gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d)) ω (k r) e
            a b -
          scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e X a b‖ ≤
        κ * (gridTime g e - gridTime g (k r)) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, htele⟩ := stageRun_tele (4 / 3) (by norm_num) 0
  refine ⟨C₁, A₁, hC₁, hA₁, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs κ m h g ℰ k ω hs hk r e hre her hen htime hord
    hstep hrem X hX a b
  set γ := 1 / 𝔪 with hγdef
  set F := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d) with hFdef
  set w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ) with hwdef
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := by linarith [h.hY8]
  have hnode : ∀ i ∈ Finset.Ico (k r) e, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome ∧
      (remVar γ (gridTime g i))⁻¹ ≤ V ∧
      IsPositiveRoot (respHam' (stageBaseE m.im ℰ ω (r + 1)) (gridX g γ i ω)) E
        (remVar γ (gridTime g i)) ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) ∧
      InvBound (branchData' (stageBaseE m.im ℰ ω (r + 1)) (1 / γ) E γ
        (fun _ => (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)
        (gridX g γ i ω, gridTime g i)) (4 / 3) ∧
      FieldCap (branchData' (stageBaseE m.im ℰ ω (r + 1)) (1 / γ) E γ
        (fun _ => (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)
        (gridX g γ i ω, gridTime g i)) V ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
        f ⬝ᵥ ((baseData (stageBaseE m.im ℰ ω (r + 1)) E γ m.im (gridX g γ i ω, gridTime g i)
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)).Lap *ᵥ f)) ∧
      gridTime g i ≤ gridTime g (i + 1) ∧
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / C₁ * V ^ (-A₁) * ρ := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have ht := htime i hi2.le
    obtain ⟨hβV, W, hW0, hW2, hgapW⟩ := h.hgap _ (stb_time_nonneg g i) ht
    obtain ⟨hsome, hroot, hinv, hcap, hlap, -⟩ := stageRun_ordNode E 𝔪 𝔟 ρ CP Bs C ϑ V W m g
      ℰ k ω r i hs hk h𝔪0 hY h.h𝔟 hi1 (by omega) h.hΔ h.hQ h.hcapV hW0 hW2 hgapW (hord i hi1 hi2)
    exact ⟨hsome, hβV, hroot, hinv, hcap, hlap, stb_time_mono g (Nat.le_succ i), hstep i hi1 hi2⟩
  have H := htele l E 𝔪 𝔟 ρ V m g ℰ k ω r (k r) e hs le_rfl hre hen h𝔪0 hY h.hVγ h.hγV h.hVY
    h.hYV h.hlV h.hρ h.hρV hnode X hX a b
  have hfun : ∀ i ∈ Finset.Ico (k r) e, ∀ Z, baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E γ
      m.im ρ X ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i) = F i Z := by
    intro i hi Z
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    exact (stageObsFnE_eq_run E 𝔪 𝔟 ρ m g ℰ k hk ω r i hi1 (by omega) X Z).symm
  have hfun' : ∀ i ∈ Finset.Ico (k r) e, (fun Z => baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E
      γ m.im ρ X ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i)) = F i :=
    fun i hi => funext (hfun i hi)
  have hprim : gridPrimitive g γ (fun i Z => baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E
        γ m.im ρ X ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i)) ω (k r) e =
      gridPrimitive g γ F ω (k r) e := by
    unfold gridPrimitive
    exact Finset.sum_congr rfl fun i hi => by simp only [hfun i hi]
  have hchaos : (∑ i ∈ Finset.Ico (k r) e, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        (w i ⬝ᵥ (stageHess (fun Z => baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E γ m.im ρ X
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i)) (gridX g γ i ω) a b
            *ᵥ w i) -
          (stageHess (fun Z => baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E γ m.im ρ X
            ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i)) (gridX g γ i ω)
              a b).trace)) = scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e X a b :=
    Finset.sum_congr rfl fun i hi => by rw [hfun' i hi]
  have hdrift : (∑ i ∈ Finset.Ico (k r) e, ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
        genM γ (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E γ m.im ρ X
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)) (gridX g γ i ω, gridTime g i) a b) =
      scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e X a b := rfl
  dsimp only at H
  rw [hdrift, hprim, hchaos] at H
  refine H.trans ?_
  have hsum : ∑ i ∈ Finset.Ico (k r) e, (gridTime g (i + 1) - gridTime g i) =
      gridTime g e - gridTime g (k r) := stb_tele (fun i => gridTime g i) hre
  rw [← hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    hrem i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2

/-- In the window the numerical facts of the nodes hold with `V = (4/c_g + 1)l²`. -/
private theorem ss_env_ex (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (B₀ Ab aρ C ϑ : ℝ)
    (hB₀ : 0 ≤ B₀) (hAb : 1 ≤ Ab) (haρ : 19 ≤ aρ) (hC : 0 < C) (hϑ : 0 < ϑ) :
    ∃ 𝔪₁ : ℝ, 2048 ≤ 𝔪₁ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₁ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    scalarField_Env l E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) C ϑ cg Cg B₀ ((4 / cg + 1) * (l : ℝ) ^ 2) m ∧
      𝔪 ≤ (l : ℝ) ^ 2 ∧ 𝔟 ≤ (l : ℝ) ^ 2 ∧ 𝔪 ^ (1 / Ab) ≤ 𝔟 ∧
      min aE 1 * Real.log 𝔪 / 16 ≤ m.im := by
  obtain ⟨𝔪f, h𝔪f, hframe⟩ := stb_frame aE haE B₀ Ab aρ C ϑ hAb haρ hC hϑ
  obtain ⟨𝔪v, -, hV⟩ := scV_window aE cg Cg haE hcg
  obtain ⟨𝔪u, -, hU⟩ := refU_window aE cg Cg 0 haE hcg (by norm_num)
  obtain ⟨𝔪e, -, henv⟩ := stb_env aE haE
  refine ⟨max (max 𝔪f 𝔪v) (max 𝔪u 𝔪e), h𝔪f.trans ((le_max_left _ _).trans (le_max_left _ _)),
    ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB E hE m hm hgapR
  have h𝔪f' : 𝔪f ≤ 𝔪 := ((le_max_left _ _).trans (le_max_left _ _)).trans h𝔪
  have h𝔪2 : 2048 ≤ 𝔪 := h𝔪f.trans h𝔪f'
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32
  obtain ⟨h𝔟1, h𝔟low, hQ, hΔ, -, -, hY8, hYm, hl64, -⟩ :=
    hframe 𝔪 𝔟 h𝔪f' h𝔟0 h𝔪𝔟 l hl32 hlB E hE m hm
  have hY0 : 0 < m.im := by linarith
  obtain ⟨-, -, hYlog, -⟩ := henv 𝔪 (((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪) l
    hl4 E hE m hm
  have hv := hV 𝔪 (((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪) l hl32 E hE m hm hgapR
  obtain ⟨hU0le, hVs, hcapV, hVγ, hγV, hVY, hYV, hlV, hρV⟩ := hv
  have h13 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    calc 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      _ = 𝔪 := Real.rpow_one _
  have hfree : FreeGapHyp l 𝔪 E m cg Cg := hgapR 𝔪 h13 le_rfl m hm
  have hU1 : LoewnerLe offConst (stepTestBound_Uref (l := l) E 𝔪 m 0) :=
    (hU 𝔪 (((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪) l hl4 E hE m hm hfree 0 le_rfl
      (by simp)).1
  have h64 : 𝔪 ≤ 𝔪 ^ 64 := le_self_pow₀ h𝔪1 (by norm_num)
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 := h64.trans hl64
  have h𝔟L : 𝔟 ≤ (l : ℝ) ^ 2 := by
    have h2 : 2 * 𝔪 ≤ 𝔪 ^ 2 := by nlinarith
    have h3 : 𝔪 ^ 2 ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    linarith
  set V : ℝ := (4 / cg + 1) * (l : ℝ) ^ 2 with hVdef
  have hVpos : 0 < V := lt_of_lt_of_le h𝔪0 (h𝔪L.trans hlV)
  have hlcg : 0 ≤ 2 * (l : ℝ) ^ 2 / cg := by positivity
  have h2cg : 2 * (l : ℝ) ^ 2 / cg ≤ V := by
    have h1 : 2 * (l : ℝ) ^ 2 / cg ≤ 4 / cg * (l : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div]
      gcongr
      norm_num
    have h2 : 4 / cg * (l : ℝ) ^ 2 ≤ V := by
      rw [hVdef]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    exact h1.trans h2
  have hUV : LoewnerLe (stepTestBound_Uref (l := l) E 𝔪 m 0) (V • 1) := by
    intro f
    refine (hU0le f).trans ?_
    rw [smul_mulVec, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_right h2cg (ss_sq_nonneg f)
  have hc0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1) := fun s hs0 =>
    mul_nonneg (by positivity) (sub_nonneg.2 (Real.one_le_exp hs0))
  have hVs' : ∀ s : ℝ, 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
      2 * (2 * (l : ℝ) ^ 2 / cg + (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1)) ≤ V ∧
        (remVar (1 / 𝔪) s)⁻¹ ≤ V := by
    intro s hs0 hs
    have h1 := hVs s hs0 hs
    rwa [ss_c0 (l := l) (E := E) h𝔪0 hY0] at h1
  refine ⟨⟨h𝔪2, hY8, hYm, h𝔟1, hQ, hΔ, hcg, hm, hfree, hB₀, hlB, hcapV, hVγ, hγV, hVY, hYV, hlV,
    Real.rpow_pos_of_pos (lt_of_lt_of_le h𝔪0 h𝔪L) _, hρV aρ haρ, hU1, hUV,
    fun s hs0 hs => ?_, fun s hs0 hs => ?_⟩, h𝔪L, h𝔟L, h𝔟low, hYlog⟩
  · have h1 := (hVs' s hs0 hs).1
    linarith
  · obtain ⟨h1, h2⟩ := hVs' s hs0 hs
    refine ⟨h2, 2 * (l : ℝ) ^ 2 / cg + (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1), ?_, h1, ?_⟩
    · have h3 : 0 < 2 * (l : ℝ) ^ 2 / cg := by
        have : (0 : ℝ) < (l : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
        positivity
      linarith [hc0 s hs0]
    · have h4 := refL_gap (l := l) 𝔪 E m cg Cg (2 * (l : ℝ) ^ 2 / cg) s h𝔪0 hY0 hcg hm hfree
        (by
          have : (0 : ℝ) < (l : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
          positivity) hs0 hU0le
      rw [← ss_c0 (l := l) (E := E) h𝔪0 hY0]
      exact h4

/-- `K(1 + log 𝔟)²𝔟^{−d/100} ≤ 𝔟^{−d/200}` for large `𝔟`. -/
private theorem ss_small (K : ℝ) (hK : 0 ≤ K) : ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x →
    K * (1 + Real.log x) ^ 2 * x ^ (-(dExp / 100)) ≤ x ^ (-(dExp / 200)) := by
  obtain ⟨M, hM1, hM⟩ := stb_log_large (K0 := 1) (K1 := 1) (K2 := max 1 (Real.sqrt K))
    (e := dExp / 400) zero_le_one zero_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))
    (by norm_num [dExp])
  refine ⟨M, hM1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hM1.trans hx
  have hx0 : 0 < x := by linarith
  have h1 := hM x hx
  rw [one_mul] at h1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  set c : ℝ := max 1 (Real.sqrt K) with hc
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKc : K ≤ c ^ 2 := by
    calc K = Real.sqrt K ^ 2 := (Real.sq_sqrt hK).symm
      _ ≤ c ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have h2 : c * (1 + Real.log x) ≤ x ^ (dExp / 400) := by
    rw [le_div_iff₀ hc0] at h1
    linarith
  have h3 : K * (1 + Real.log x) ^ 2 ≤ x ^ (dExp / 200) := by
    have h4 : (c * (1 + Real.log x)) ^ 2 ≤ (x ^ (dExp / 400)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc0.le (by linarith)) h2 2
    have h5 : (x ^ (dExp / 400)) ^ 2 = x ^ (dExp / 200) := by
      rw [sq, ← Real.rpow_add hx0]
      ring_nf
    rw [h5, mul_pow] at h4
    exact (mul_le_mul_of_nonneg_right hKc (sq_nonneg _)).trans h4
  refine (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx0.le _)).trans_eq ?_
  rw [← Real.rpow_add hx0]
  congr 1
  ring

/-- The mesh bounds of a step with a good draw: `‖ΔZ‖ + Δs ≤ 2μ^{5/12}` and
`‖ΔZ‖³ + Δs^{3/2} ≤ 2μ^{1/4}Δs` for a mesh `≤ μ ≤ 1`. -/
private theorem ss_mesh {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (ω : GridSpace (Site l) n Ωs) (i : ℕ)
    (hi : i < n) (hd : ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) {μ : ℝ}
    (hμ : g.mesh ≤ μ) (hμ1 : μ ≤ 1) :
    ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) ≤
        2 * μ ^ (5 / 12 : ℝ) ∧
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ) ≤
        2 * μ ^ (1 / 4 : ℝ) * (gridTime g (i + 1) - gridTime g i) := by
  set τ := gridTime g (i + 1) - gridTime g i with hτ
  set v := g.stepVarN γ i with hv
  have hv0 : 0 < v := stb_stepVar_pos g hγ hi
  have hτ0 : 0 ≤ τ := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hvτ : v ≤ τ := by
    have h1 := (stb_stepVar g hγ.le i).2
    have h2 : remVar γ (gridTime g i) ≤ 1 := by
      unfold remVar
      have h3 : Real.exp (-gridTime g i) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g i))
      calc γ * Real.exp (-gridTime g i) ≤ 1 * 1 :=
            mul_le_mul hγ1 h3 (Real.exp_pos _).le zero_le_one
        _ = 1 := mul_one 1
    calc v ≤ remVar γ (gridTime g i) * τ := h1
      _ ≤ 1 * τ := mul_le_mul_of_nonneg_right h2 hτ0
      _ = τ := one_mul _
  have hτpos : 0 < τ := lt_of_lt_of_le hv0 hvτ
  have hτμ : τ ≤ μ := (stb_step_le_mesh g i).trans hμ
  have hτ1 : τ ≤ 1 := hτμ.trans hμ1
  have hZ : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤ τ ^ (5 / 12 : ℝ) := by
    have h1 : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤ v ^ (5 / 12 : ℝ) := by
      rw [gridX_succ_sub g γ i hi ω]
      refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hv0.le _)).2 fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (hd y) (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← hv, ← Real.rpow_add hv0]
      norm_num
    exact h1.trans (Real.rpow_le_rpow hv0.le hvτ (by norm_num))
  have hZ0 := norm_nonneg (gridX g γ (i + 1) ω - gridX g γ i ω)
  have h5 : τ ≤ τ ^ (5 / 12 : ℝ) := Real.self_le_rpow_of_le_one hτ0 hτ1 (by norm_num)
  have hμ5 : τ ^ (5 / 12 : ℝ) ≤ μ ^ (5 / 12 : ℝ) := Real.rpow_le_rpow hτ0 hτμ (by norm_num)
  refine ⟨by linarith, ?_⟩
  have h54 : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 ≤ τ ^ (5 / 4 : ℝ) := by
    refine (pow_le_pow_left₀ hZ0 hZ 3).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0]
    norm_num
  have h32 : τ ^ (3 / 2 : ℝ) ≤ τ ^ (5 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hτpos hτ1 (by norm_num)
  have h6 : τ ^ (5 / 4 : ℝ) = τ ^ (1 / 4 : ℝ) * τ := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add hτpos, Real.rpow_one]
  have h7 : τ ^ (1 / 4 : ℝ) * τ ≤ μ ^ (1 / 4 : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ0 hτμ (by norm_num)) hτ0
  linarith

/-- The three requirements on the mesh: with `P = L^{−(A₁+a_ρ+40)}` and `V = KL`, the step `2P`
lies in both correction balls and the Itô remainder is at most `L^{−3}` per unit time. -/
private theorem ss_powers {L K C₁ A₁ aρ : ℝ} (hL : 1 ≤ L) (hK : 0 < K) (hC₁ : 0 < C₁)
    (hA₁ : 0 ≤ A₁) (haρ : 19 ≤ aρ) (h1 : 8000 / 3 * K ^ 18 < L) (h2 : 2 * C₁ * K ^ A₁ < L) :
    2 * L ^ (-(A₁ + aρ + 40)) <
        1 / (1000 * (4 / 3)) * (K * L) ^ (-18 : ℝ) * L ^ (-aρ) ∧
      2 * L ^ (-(A₁ + aρ + 40)) < 1 / C₁ * (K * L) ^ (-A₁) * L ^ (-aρ) ∧
      C₁ * (K * L) ^ A₁ * (2 * L ^ (-(A₁ + aρ + 40))) ≤ L ^ (-(3 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ (-(A₁ + aρ + 40)) = L ^ (-A₁) * L ^ (-aρ) * L ^ (-(40 : ℝ)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    ring_nf
  have hle1 : ∀ e : ℝ, e ≤ -1 → L ^ e ≤ L⁻¹ := fun e he => by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL he
  have hKA : 0 < K ^ A₁ := Real.rpow_pos_of_pos hK _
  have hA : 0 < L ^ (-A₁) := Real.rpow_pos_of_pos hL0 _
  have hR : 0 < L ^ (-aρ) := Real.rpow_pos_of_pos hL0 _
  have h18 : 0 < L ^ (-(18 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hCK : 2 * C₁ * K ^ A₁ * L⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hL0]
    exact h2
  have hKm : (K * L) ^ (-18 : ℝ) = (K ^ 18)⁻¹ * L ^ (-(18 : ℝ)) := by
    rw [Real.mul_rpow hK.le hL0.le, Real.rpow_neg hK.le]
    norm_num
  have hKm' : (K * L) ^ (-A₁) = (K ^ A₁)⁻¹ * L ^ (-A₁) := by
    rw [Real.mul_rpow hK.le hL0.le, Real.rpow_neg hK.le]
  refine ⟨?_, ?_, ?_⟩
  · have h3 : 2 * (L ^ (-A₁) * L ^ (-(22 : ℝ))) < 3 / 4000 * (K ^ 18)⁻¹ := by
      have h4 : L ^ (-A₁) * L ^ (-(22 : ℝ)) ≤ L⁻¹ := by
        rw [← Real.rpow_add hL0]
        exact hle1 _ (by linarith)
      have h5 : 2 * L⁻¹ < 3 / 4000 * (K ^ 18)⁻¹ := by
        have h6 := inv_strictAnti₀ (by positivity) h1
        rw [mul_inv] at h6
        norm_num at h6 ⊢
        linarith
      linarith
    have h40 : L ^ (-(40 : ℝ)) = L ^ (-(18 : ℝ)) * L ^ (-(22 : ℝ)) := by
      rw [← Real.rpow_add hL0]
      norm_num
    have h7 := mul_lt_mul_of_pos_right h3 (mul_pos h18 hR)
    rw [hsplit, h40, hKm]
    calc 2 * (L ^ (-A₁) * L ^ (-aρ) * (L ^ (-(18 : ℝ)) * L ^ (-(22 : ℝ))))
        = 2 * (L ^ (-A₁) * L ^ (-(22 : ℝ))) * (L ^ (-(18 : ℝ)) * L ^ (-aρ)) := by ring
      _ < 3 / 4000 * (K ^ 18)⁻¹ * (L ^ (-(18 : ℝ)) * L ^ (-aρ)) := h7
      _ = 1 / (1000 * (4 / 3)) * ((K ^ 18)⁻¹ * L ^ (-(18 : ℝ))) * L ^ (-aρ) := by ring
  · have h3 : 2 * L ^ (-(40 : ℝ)) < 1 / C₁ * (K ^ A₁)⁻¹ := by
      have h4 : L ^ (-(40 : ℝ)) ≤ L⁻¹ := hle1 _ (by norm_num)
      have h5 : 2 * L⁻¹ < 1 / C₁ * (K ^ A₁)⁻¹ := by
        rw [one_div, ← mul_inv, ← one_div (C₁ * K ^ A₁), lt_div_iff₀ (mul_pos hC₁ hKA)]
        have e : 2 * L⁻¹ * (C₁ * K ^ A₁) = 2 * C₁ * K ^ A₁ * L⁻¹ := by ring
        rw [e]
        exact hCK
      linarith
    have h7 := mul_lt_mul_of_pos_right h3 (mul_pos hA hR)
    rw [hsplit, hKm']
    calc 2 * (L ^ (-A₁) * L ^ (-aρ) * L ^ (-(40 : ℝ)))
        = 2 * L ^ (-(40 : ℝ)) * (L ^ (-A₁) * L ^ (-aρ)) := by ring
      _ < 1 / C₁ * (K ^ A₁)⁻¹ * (L ^ (-A₁) * L ^ (-aρ)) := h7
      _ = 1 / C₁ * ((K ^ A₁)⁻¹ * L ^ (-A₁)) * L ^ (-aρ) := by ring
  · have e1 : (K * L) ^ A₁ * L ^ (-A₁) = K ^ A₁ := by
      rw [Real.mul_rpow hK.le hL0.le, mul_assoc, ← Real.rpow_add hL0, add_neg_cancel,
        Real.rpow_zero, mul_one]
    have e2 : L ^ (-aρ) * L ^ (-(40 : ℝ)) = L ^ (-aρ - 37) * L ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      ring_nf
    have h3 : L ^ (-aρ - 37) ≤ L⁻¹ := hle1 _ (by linarith)
    have h4 : 2 * C₁ * K ^ A₁ * L ^ (-aρ - 37) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h3 (by positivity)).trans hCK.le
    have h5 : 0 ≤ L ^ (-(3 : ℝ)) := Real.rpow_nonneg hL0.le _
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    rw [one_mul] at h6
    refine le_trans (le_of_eq ?_) h6
    rw [hsplit]
    calc C₁ * (K * L) ^ A₁ * (2 * (L ^ (-A₁) * L ^ (-aρ) * L ^ (-(40 : ℝ))))
        = 2 * C₁ * ((K * L) ^ A₁ * L ^ (-A₁)) * (L ^ (-aρ) * L ^ (-(40 : ℝ))) := by ring
      _ = 2 * C₁ * K ^ A₁ * L ^ (-aρ - 37) * L ^ (-(3 : ℝ)) := by rw [e1, e2]; ring

/-- The steps of a good draw on a mesh `≤ L^{−4(A₁+a_ρ+40)}`: the step lies in both
correction balls and the Itô remainder is at most `L^{−3}` per unit time. -/
private theorem ss_steps {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) {𝔪 L K C₁ A₁ aρ : ℝ} (h𝔪 : 1 ≤ 𝔪)
    (hL : 1 ≤ L) (hK : 0 < K) (hC₁ : 0 < C₁) (hA₁ : 0 ≤ A₁) (haρ : 19 ≤ aρ)
    (h1 : 8000 / 3 * K ^ 18 < L) (h2 : 2 * C₁ * K ^ A₁ < L)
    (hmesh : g.mesh ≤ L ^ (-(4 * (A₁ + aρ + 40)))) :
    ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
          1 / (1000 * (4 / 3)) * (K * L) ^ (-18 : ℝ) * L ^ (-aρ) ∧
        ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * (K * L) ^ (-A₁) * L ^ (-aρ) ∧
        C₁ * (K * L) ^ A₁ *
            (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
              (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
          L ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) := by
  intro i hi hd
  have hL0 : 0 < L := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hp1, hp2, hp3⟩ := ss_powers hL hK hC₁ hA₁ haρ h1 h2
  set μ : ℝ := L ^ (-(4 * (A₁ + aρ + 40))) with hμ
  have hμ1 : μ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have hμ5 : μ ^ (5 / 12 : ℝ) ≤ L ^ (-(A₁ + aρ + 40)) := by
    rw [hμ, ← Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hμ4 : μ ^ (1 / 4 : ℝ) = L ^ (-(A₁ + aρ + 40)) := by
    rw [hμ, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hγ1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪
  obtain ⟨h3, h4⟩ := ss_mesh g (1 / 𝔪) hγ hγ1 ω i hi hd hmesh hμ1
  rw [hμ4] at h4
  have h5 : ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
      (gridTime g (i + 1) - gridTime g i) ≤ 2 * L ^ (-(A₁ + aρ + 40)) :=
    h3.trans (by linarith)
  refine ⟨lt_of_le_of_lt h5 hp1, lt_of_le_of_lt h5 hp2, ?_⟩
  have hC0 : 0 ≤ C₁ * (K * L) ^ A₁ :=
    mul_nonneg hC₁.le (Real.rpow_nonneg (mul_nonneg hK.le hL0.le) _)
  refine (mul_le_mul_of_nonneg_left h4 hC0).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp3 (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))

/-- The powers of `𝔟` and of `l²` that bound the single errors are at most `𝔟^{−d/100}`. -/
private theorem ss_beta {𝔟 L : ℝ} (h𝔟 : 1 < 𝔟) (h𝔟L : 𝔟 ≤ L) :
    𝔟 ^ (-(dExp / 24)) ≤ 𝔟 ^ (-(dExp / 100)) ∧ tStar 𝔟 ≤ 𝔟 ^ (-(dExp / 100)) ∧
      0 ≤ tStar 𝔟 ∧ ∀ e : ℝ, e ≤ -1 → L ^ e ≤ 𝔟 ^ (-(dExp / 100)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hL1 : 1 ≤ L := h𝔟.le.trans h𝔟L
  refine ⟨Real.rpow_le_rpow_of_exponent_le h𝔟.le (by norm_num [dExp]), ?_, ?_, fun e he => ?_⟩
  · unfold tStar
    exact Real.rpow_le_rpow_of_exponent_le h𝔟.le (by norm_num [bcExp, kwExp, dExp])
  · unfold tStar
    exact Real.rpow_nonneg h𝔟0.le _
  · have h1 : L ^ e ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 he
    rw [Real.rpow_neg_one] at h1
    have h2 : L⁻¹ ≤ 𝔟⁻¹ := inv_anti₀ h𝔟0 h𝔟L
    have h3 : 𝔟⁻¹ ≤ 𝔟 ^ (-(dExp / 100)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟.le (by norm_num [dExp])
    exact h1.trans (h2.trans h3)

/-! ### The damped recursion of the analytic line -/

/-- The damped recursion of the analytic line (13.12) [cl:analytic] along a stage: from
`u_{i+1} ≤ (1 − Δ_i)u_i + Δ_iM` with `Δ_i = t_{i+1} − t_i ∈ [0, 1]`,
`u_e ≤ M + e^{−(t_e − t_a)} max(u_a − M, 0)`. -/
private theorem sq_damp (u t : ℕ → ℝ) (M : ℝ) (a e : ℕ)
    (h : ∀ i, a ≤ i → i < e → 0 ≤ t (i + 1) - t i ∧ t (i + 1) - t i ≤ 1 ∧
      u (i + 1) ≤ (1 - (t (i + 1) - t i)) * u i + (t (i + 1) - t i) * M) :
    ∀ e', a ≤ e' → e' ≤ e → u e' ≤ M + Real.exp (-(t e' - t a)) * max (u a - M) 0 := by
  intro e' he'
  induction e', he' using Nat.le_induction with
  | base =>
    intro _
    rw [sub_self, neg_zero, Real.exp_zero, one_mul]
    linarith [le_max_left (u a - M) 0]
  | succ e' he ih =>
    intro hle
    have ih := ih (by omega)
    obtain ⟨h0, h1, h2⟩ := h e' he (by omega)
    set Δ := t (e' + 1) - t e' with hΔ
    have hE0 : 0 ≤ Real.exp (-(t e' - t a)) * max (u a - M) 0 :=
      mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
    have hv : max (u e' - M) 0 ≤ Real.exp (-(t e' - t a)) * max (u a - M) 0 :=
      max_le (by linarith) hE0
    have hd : 1 - Δ ≤ Real.exp (-Δ) := by linarith [Real.add_one_le_exp (-Δ)]
    have h3 : (1 - Δ) * (u e' - M) ≤ (1 - Δ) * max (u e' - M) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    have h4 : (1 - Δ) * max (u e' - M) 0 ≤
        Real.exp (-Δ) * (Real.exp (-(t e' - t a)) * max (u a - M) 0) :=
      mul_le_mul hd hv (le_max_right _ _) (Real.exp_pos _).le
    have e2 : Real.exp (-(t (e' + 1) - t a)) =
        Real.exp (-Δ) * Real.exp (-(t e' - t a)) := by
      rw [← Real.exp_add]
      congr 1
      rw [hΔ]
      ring
    rw [e2, mul_assoc]
    nlinarith

/-! ### The jump of the analytic line at a join -/

/-- The weight of `CFieldOpLe 2` is positive, so its constant is nonnegative. -/
private theorem sq_cfield_nonneg {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : CFieldOpLe 2 c M t) : 0 ≤ t := by
  have h1 := h (fun _ => 1)
  have hS : 0 < ∑ x, c x * ‖(fun _ : Site l => (1 : ℂ)) x‖ ^ (2 : ℝ) :=
    Finset.sum_pos (fun x _ => by simpa using hc x) Finset.univ_nonempty
  have hf : 0 < cFieldNorm 2 c (fun _ => 1) := Real.rpow_pos_of_pos hS _
  have h0 : 0 ≤ cFieldNorm 2 c (M *ᵥ fun _ : Site l => (1 : ℂ)) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le
      (Real.rpow_nonneg (norm_nonneg _) _)) _
  by_contra hneg
  have := mul_neg_of_neg_of_pos (not_le.mp hneg) hf
  linarith

/-- The weight of `FieldOpLe 2` is positive, so its constant is nonnegative. -/
private theorem sq_field_nonneg {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M : Matrix (Site l) (Site l) ℝ} {t : ℝ} (h : FieldOpLe 2 c M t) : 0 ≤ t := by
  have h1 := h (fun _ => 1)
  have hS : 0 < ∑ x, c x * |(fun _ : Site l => (1 : ℝ)) x| ^ (2 : ℝ) :=
    Finset.sum_pos (fun x _ => by simpa using hc x) Finset.univ_nonempty
  have hf : 0 < fieldNorm 2 c (fun _ => 1) := Real.rpow_pos_of_pos hS _
  have h0 : 0 ≤ fieldNorm 2 c (M *ᵥ fun _ : Site l => (1 : ℝ)) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le
      (Real.rpow_nonneg (abs_nonneg _) _)) _
  by_contra hneg
  have := mul_neg_of_neg_of_pos (not_le.mp hneg) hf
  linarith

/-- The squared form of `cFieldNorm 2`. -/
private theorem sq_cfield_sq {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x) (f : Site l → ℂ) :
    cFieldNorm 2 c f ^ 2 = ∑ x, c x * ‖f x‖ ^ 2 := by
  have hS : 0 ≤ ∑ x, c x * ‖f x‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hc x) (Real.rpow_nonneg (norm_nonneg _) _)
  unfold cFieldNorm
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

section Norm

open scoped Matrix.Norms.L2Operator

/-- The jump of `Q` at a join (15.3) [co:active], line 2: if `y' = y(1 + w)` with `|w| ≤ t < 1`,
then `‖Q'‖ ≤ (1 + t)(1 − t)⁻¹(‖Q‖ + ξ)`, since `L²(c)` with `c = hy²` is `ℓ²` after the
diagonal `y`, and `diag(y)𝒬diag(y)⁻¹ = Q`. -/
private theorem sq_jumpQ (d d' : RespData l) (w : Site l → ℝ) {t ξ : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hy' : ∀ a, d'.y a = d.y a * (1 + w a)) (hw : ∀ a, |w a| ≤ t)
    (hJ : JumpActive d d' ξ) :
    ‖analyticQ d'.G d'.β‖ ≤ (1 + t) * (1 - t)⁻¹ * (‖analyticQ d.G d.β‖ + ξ) := by
  obtain ⟨-, ⟨t₁, t₂, ht12, hQ, hP⟩, -⟩ := hJ
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ x, 0 < d.mass x := fun x => mul_pos hh (pow_pos (hy x) 2)
  have ht₁ := sq_cfield_nonneg hc hQ
  have ht₂ := sq_field_nonneg hc hP
  have hr : ∀ a, 0 < 1 + w a := fun a => by linarith [(abs_le.1 (hw a)).1]
  set M := d'.Qd - d.Qd with hM
  set A : Matrix (Site l) (Site l) ℂ :=
    diagonal (fun a => ((d.y a : ℝ) : ℂ)) * M * diagonal (fun a => (((d.y a)⁻¹ : ℝ) : ℂ)) with hA
  -- `‖A‖ ≤ t₁`
  have hAle : ‖A‖ ≤ t₁ := by
    refine lateSmoothSteps_norm_le ht₁ fun v => ?_
    set f : Site l → ℂ := fun b => (((d.y b)⁻¹ : ℝ) : ℂ) * v b with hf
    have hAv : ∀ a, (A *ᵥ v) a = ((d.y a : ℝ) : ℂ) * (M *ᵥ f) a := by
      intro a
      simp only [hA, hf, mulVec, dotProduct, diagonal_mul, mul_diagonal, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have h1 := hQ f
    have h2 : cFieldNorm 2 d.mass (M *ᵥ f) ^ 2 ≤ (t₁ * cFieldNorm 2 d.mass f) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg
        (hc x).le (Real.rpow_nonneg (norm_nonneg _) _)) _) h1 2
    rw [mul_pow, sq_cfield_sq (fun x => (hc x).le), sq_cfield_sq (fun x => (hc x).le)] at h2
    have e1 : ∑ x, d.mass x * ‖(M *ᵥ f) x‖ ^ 2 = d.h * ∑ a, ‖(A *ᵥ v) a‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hAv, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, RespData.mass]
      ring
    have e2 : ∑ x, d.mass x * ‖f x‖ ^ 2 = d.h * ∑ a, ‖v a‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, RespData.mass]
      field_simp [(hy a).ne']
    rw [e1, e2] at h2
    have h3 : d.h * ∑ a, ‖(A *ᵥ v) a‖ ^ 2 ≤ d.h * (t₁ ^ 2 * ∑ a, ‖v a‖ ^ 2) := by linarith
    exact le_of_mul_le_mul_left h3 hh
  -- `Q' = diag(r)(Q + A)diag(r)⁻¹`
  have hQ' : analyticQ d'.G d'.β = diagonal (fun a => ((1 + w a : ℝ) : ℂ)) *
      (analyticQ d.G d.β + A) * diagonal (fun a => (((1 + w a)⁻¹ : ℝ) : ℂ)) := by
    ext a b
    have hya := (hy a).ne'
    have hyb := (hy b).ne'
    have hra := (hr a).ne'
    have hrb := (hr b).ne'
    simp only [hA, hM, analyticQ, RespData.Qd, diagonal_mul, mul_diagonal, Matrix.add_apply,
      Matrix.sub_apply, of_apply, hy']
    have cya : ((d.y a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hya
    have cyb : ((d.y b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hyb
    have cra : (1 + (w a : ℂ)) ≠ 0 := by exact_mod_cast hra
    have crb : (1 + (w b : ℂ)) ≠ 0 := by exact_mod_cast hrb
    push_cast
    field_simp
    ring
  have hD1 : ‖diagonal (fun a => ((1 + w a : ℝ) : ℂ))‖ ≤ 1 + t := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have := abs_le.1 (hw a)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hD2 : ‖diagonal (fun a => (((1 + w a)⁻¹ : ℝ) : ℂ))‖ ≤ (1 - t)⁻¹ := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (inv_nonneg.2 (by linarith))).2 fun a => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hr a))]
    exact inv_anti₀ (by linarith) (by linarith [(abs_le.1 (hw a)).1])
  have hsum : ‖analyticQ d.G d.β + A‖ ≤ ‖analyticQ d.G d.β‖ + ξ :=
    (norm_add_le _ _).trans (by linarith)
  rw [hQ']
  refine (norm_mul_le _ _).trans ?_
  have hn1 := norm_nonneg (analyticQ d.G d.β + A)
  have h1 : ‖diagonal (fun a => ((1 + w a : ℝ) : ℂ)) * (analyticQ d.G d.β + A)‖ ≤
      (1 + t) * (‖analyticQ d.G d.β‖ + ξ) :=
    (norm_mul_le _ _).trans (mul_le_mul hD1 hsum hn1 (by linarith))
  calc _ ≤ (1 + t) * (‖analyticQ d.G d.β‖ + ξ) * (1 - t)⁻¹ :=
        mul_le_mul h1 hD2 (norm_nonneg _) (mul_nonneg (by linarith)
          (by linarith [norm_nonneg (analyticQ d.G d.β)]))
    _ = _ := by ring

/-- The number of sites is `l²`. -/
private theorem sq_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Site, ZMod.card, sq]

/-- The analytic line along a stage (Proposition 8 [wa:prop], with (13.12) [cl:analytic]): with
the ordinary condition before the node `e` and the `Q` primitive and second-order tests of the
stage, `‖Q_e‖ ≤ e^{−(s_e − s_{k_r})}‖Q_{k_r}‖ + x² + R + 2N`, where `x = 𝔟^{−d/10⁴}`, `R` bounds
the drift error of (13.12) and `N = tol + l²(κ(s_e − s_{k_r}) + tol_χ)` bounds the noise. -/
private theorem sq_stage (B₀ : ℝ) (hB₀ : 0 ≤ B₀) :
    ∃ C₁ A₁ Cord CQ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 0 < Cord ∧ 0 < CQ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 𝔟 ρ C ϑ cg Cg V CP Bs κ β τ : ℝ} {m : ℂ}
      (_ : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    ∀ r e : ℕ, k r ≤ e → e ≤ k (r + 1) → e ≤ n →
      (∀ i ≤ e, gridTime g i ≤ 60 * Real.log 𝔪) →
      (∀ i, k r ≤ i → i < e → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) →
      e - k r ≤ stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r →
      StageTestOKE E 𝔪 𝔟 ρ m g ℰ k (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k) scObs'
        (scObs' ++ [kObs]) β τ ω r →
      (∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
        ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * V ^ (-A₁) * ρ ∧
          C₁ * V ^ A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
              (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
            κ * (gridTime g (i + 1) - gridTime g i)) →
      0 ≤ κ → 0 ≤ β → 0 ≤ τ →
      ‖analyticQ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e).G
          (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e).β‖ ≤
        Real.exp (-(gridTime g e - gridTime g (k r))) *
          ‖analyticQ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).G
            (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).β‖ +
        ((𝔟 ^ (-(dExp / 10000))) ^ 2 +
          CQ * ((Cord * (1 + Real.log l) + 2) * 𝔟 ^ (-(dExp / 24))) +
          2 * (β + (l : ℝ) ^ 2 * (κ * (gridTime g e - gridTime g (k r)) + τ))) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, htele⟩ := ss_tele
  obtain ⟨Cord, hCord, Hord⟩ := ord_basic
  obtain ⟨CQ, hCQ, HQ⟩ := cl_analytic' (4 / 3) (1 * (2 * B₀ + 64)) (by norm_num) (by linarith)
  refine ⟨C₁, A₁, Cord, CQ, hC₁, hA₁, hCord, hCQ, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ C ϑ cg Cg V CP Bs κ β τ m h g ℰ k ω hs hk r e hre her hen htime
    hord hstop htest hsteps hκ hβ hτ
  have h𝔟1 : 1 < 𝔟 := h.h𝔟
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hY0 : 0 < m.im := by linarith [h.hY8]
  set a := k r with ha
  set x : ℝ := 𝔟 ^ (-(dExp / 10000)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg h𝔟0.le _
  set T : ℝ := gridTime g e - gridTime g a with hT
  set Xq : RespData l → Matrix (Site l) (Site l) ℂ := fun d => analyticQ d.G d.β with hXq
  set Qf : ℕ → Matrix (Site l) (Site l) ℂ :=
    fun i => Xq (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) with hQf
  set Δt : ℕ → ℝ := fun i => gridTime g (i + 1) - gridTime g i with hΔt
  set Gm : ℕ → Matrix (Site l) (Site l) ℂ := fun i =>
    genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ Xq
      ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)) (gridX g (1 / 𝔪) i ω, gridTime g i) with hGm
  set Wv : ℕ → Matrix (Site l) (Site l) ℂ :=
    fun e' => Qf a + ∑ i ∈ Finset.Ico a e', ((Δt i : ℝ) : ℂ) • Gm i with hWv
  set Nv : ℕ → Matrix (Site l) (Site l) ℂ := fun e' => Qf e' - Wv e' with hNv
  set Rb : ℝ := CQ * ((Cord * (1 + Real.log l) + 2) * 𝔟 ^ (-(dExp / 24))) with hRb
  set Ns : ℝ := β + (l : ℝ) ^ 2 * (κ * T + τ) with hNs
  have hT0 : 0 ≤ T := sub_nonneg.2 (stb_time_mono g hre)
  have hlog : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have hRb0 : 0 ≤ Rb := mul_nonneg hCQ.le (mul_nonneg (by nlinarith)
    (Real.rpow_nonneg h𝔟0.le _))
  have hNs0 : 0 ≤ Ns := add_nonneg hβ (mul_nonneg (sq_nonneg _)
    (add_nonneg (mul_nonneg hκ hT0) hτ))
  have hin : ∀ i, a ≤ i → i < e → i < n := fun i _ hi => by omega
  have hdr : ∀ i, a ≤ i → i < e →
      ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) :=
    fun i hi hie => htest.1 i hi (by omega) (hin i hi hie)
  have hXmem : Xq ∈ baseObs (l := l) 0 := Or.inr (Or.inl rfl)
  have hmem1 : (fun (_ d : RespData l) => analyticQ d.G d.β) ∈ (scObs' : List _) := by
    simp [scObs', scObs]
  have hmem2 : (fun (_ d : RespData l) => analyticQ d.G d.β) ∈ (scObs' ++ [kObs] : List _) :=
    List.mem_append_left _ hmem1
  -- the noise of the stage
  have hWa : Wv a = Qf a := by simp [hWv]
  have hWent : ∀ e' a' b', Wv e' a' b' =
      Qf a a' b' + scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e' Xq a' b' := by
    intro e' a' b'
    simp only [hWv, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      scalarField_drift]
    rfl
  have hN : ∀ e', a ≤ e' → e' ≤ e → ‖Nv e'‖ ≤ Ns := by
    intro e' h1 h2
    have htel := htele l h g ℰ k ω hs hk r e' h1 (h2.trans her) (h2.trans hen)
      (fun i hi => htime i (hi.trans h2)) (fun i hi hie => hord i hi (by omega)) (κ := κ)
      (fun i hi hie => (hsteps i (hin i hi (by omega)) (hdr i hi (by omega))).1)
      (fun i hi hie => (hsteps i (hin i hi (by omega)) (hdr i hi (by omega))).2) Xq hXmem
    have hprim := htest.2.1 _ hmem1 a e' le_rfl h1 (by omega)
    set P := gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
      (fun _ d => Xq d)) ω a e' with hP
    have hPn : ‖P‖ ≤ β := by
      rw [← lateSmoothSteps_opNorm_eq]
      exact hprim
    have hTe : κ * (gridTime g e' - gridTime g a) ≤ κ * T :=
      mul_le_mul_of_nonneg_left (by linarith [stb_time_mono g h2]) hκ
    have hent : ∀ a' b', ‖(Nv e' - P) a' b'‖ ≤ κ * T + τ := by
      intro a' b'
      have hchaos : ‖scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e' Xq a' b'‖ ≤ τ :=
        htest.2.2 _ hmem2 a e' le_rfl h1 (by omega) a' b'
      have e1 : (Nv e' - P) a' b' = (Xq (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e') a' b' -
          Xq (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r a) a' b' -
          scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e' Xq a' b' - P a' b' -
          scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e' Xq a' b') +
          scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e' Xq a' b' := by
        simp only [hNv, Matrix.sub_apply, hWent]
        ring
      rw [e1]
      exact (norm_add_le _ _).trans (add_le_add ((htel a' b').trans hTe) hchaos)
    have hcard := lateSmoothSteps_norm_le_entries (by positivity) hent
    rw [sq_card] at hcard
    calc ‖Nv e'‖ = ‖P + (Nv e' - P)‖ := by rw [add_sub_cancel]
      _ ≤ ‖P‖ + ‖Nv e' - P‖ := norm_add_le _ _
      _ ≤ Ns := by rw [hNs]; linarith
  -- the drift at a node
  have hnode : ∀ i, a ≤ i → i < e → ‖Qf i‖ ≤ x ∧ ‖Gm i + Qf i‖ ≤ Rb + x ^ 2 := by
    intro i hi hie
    have hi1 : i < k (r + 1) := lt_of_lt_of_le hie her
    obtain ⟨hst, hbd, -, -, hRSd, hQ14, hy, hε, hε0, -⟩ :=
      ss_bundle h g ℰ k ω hs hk r i hi hi1 (htime i hie.le) (hord i hi hie)
    have hQx : ‖Qf i‖ ≤ x := by
      have h1 := (hord i hi hie).2.2.2.2.1
      rw [← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hi hi1] at h1
      exact lateSmoothSteps_norm_le hx0 h1
    have hv := (Hord l _ hRSd hQ14 (1 / 2) le_rfl (fun x => by
      constructor <;> linarith [(hy x).1, (hy x).2])).1
    have hG := (HQ l _ E (1 / 𝔪) m.im 𝔪 _ _ _ hst _ (Or.inl rfl)).1
    rw [hbd] at hG
    set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i with hd
    have hsq : Real.sqrt (d.J 0 / d.m) ≤ 𝔟 ^ (-(dExp / 24)) := by
      refine (Real.sqrt_le_sqrt hε).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟0.le]
      ring_nf
    have hε24 : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 24)) :=
      hε.trans (Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp]))
    have hsup : supNorm d.v ≤ Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24)) := by
      refine ciSup_le fun z => (hv z).trans ?_
      exact mul_le_mul_of_nonneg_left hsq (by nlinarith)
    have hR : CQ * (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m) ≤ Rb := by
      rw [hRb]
      refine mul_le_mul_of_nonneg_left ?_ hCQ.le
      nlinarith
    have hsv : 0 ≤ supNorm d.v := Real.iSup_nonneg fun z => norm_nonneg _
    have hGn : ‖Gm i - (-Qf i + Qf i * Qf i)‖ ≤ Rb :=
      (lateSmoothSteps_norm_le (mul_nonneg hCQ.le (by positivity)) hG).trans hR
    refine ⟨hQx, ?_⟩
    have e1 : Gm i + Qf i = (Gm i - (-Qf i + Qf i * Qf i)) + Qf i * Qf i := by abel
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add hGn ?_)
    refine (norm_mul_le _ _).trans ?_
    rw [sq]
    exact mul_le_mul hQx hQx (norm_nonneg _) hx0
  -- the damped recursion
  have hV1 : 1 ≤ V := by
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    exact (one_le_pow₀ hl1).trans h.hlV
  have hρ1 : ρ ≤ 1 := by
    have h1 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := h.hρV
      _ ≤ 1 / (1000 * (4 / 3)) * 1 := by gcongr
      _ ≤ 1 := by norm_num
  have hstep1 : ∀ i, a ≤ i → i < e → 0 ≤ Δt i ∧ Δt i ≤ 1 := by
    intro i hi hie
    have h0 : 0 ≤ Δt i := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
    refine ⟨h0, ?_⟩
    have h1 := (hsteps i (hin i hi hie) (hdr i hi hie)).1
    have h2 : 1 / C₁ * V ^ (-A₁) * ρ ≤ 1 := by
      have h3 : 1 / C₁ ≤ 1 := by rw [div_le_one (by linarith)]; exact hC₁
      have h4 : V ^ (-A₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
      have h5 : 0 ≤ V ^ (-A₁) := Real.rpow_nonneg (by linarith) _
      have h6 : 0 ≤ ρ := h.hρ.le
      calc 1 / C₁ * V ^ (-A₁) * ρ ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by ring
    have h7 := norm_nonneg (gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω)
    change gridTime g (i + 1) - gridTime g i ≤ 1
    linarith
  have hrec : ∀ i, a ≤ i → i < e → 0 ≤ gridTime g (i + 1) - gridTime g i ∧
      gridTime g (i + 1) - gridTime g i ≤ 1 ∧
      ‖Wv (i + 1)‖ ≤ (1 - (gridTime g (i + 1) - gridTime g i)) * ‖Wv i‖ +
        (gridTime g (i + 1) - gridTime g i) * (Rb + x ^ 2 + Ns) := by
    intro i hi hie
    obtain ⟨h0, h1⟩ := hstep1 i hi hie
    refine ⟨h0, h1, ?_⟩
    change ‖Wv (i + 1)‖ ≤ (1 - Δt i) * ‖Wv i‖ + Δt i * (Rb + x ^ 2 + Ns)
    obtain ⟨-, hF⟩ := hnode i hi hie
    have hNi := hN i hi hie.le
    have e1 : Wv (i + 1) = ((1 - Δt i : ℝ) : ℂ) • Wv i +
        ((Δt i : ℝ) : ℂ) • ((Gm i + Qf i) - Nv i) := by
      have e2 : Wv (i + 1) = Wv i + ((Δt i : ℝ) : ℂ) • Gm i := by
        simp only [hWv]
        rw [Finset.sum_Ico_succ_top hi, add_assoc]
      rw [e2, hNv]
      simp only [smul_sub, smul_add, sub_smul, one_smul, Complex.ofReal_sub, Complex.ofReal_one]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg h0]
    have h3 : ‖Gm i + Qf i - Nv i‖ ≤ Rb + x ^ 2 + Ns :=
      (norm_sub_le _ _).trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 h0
    linarith
  have hD := sq_damp (fun i => ‖Wv i‖) (fun i => gridTime g i) (Rb + x ^ 2 + Ns) a e hrec e
    hre le_rfl
  simp only [hWa] at hD
  have hM0 : 0 ≤ Rb + x ^ 2 + Ns := by positivity
  have hmax : max (‖Qf a‖ - (Rb + x ^ 2 + Ns)) 0 ≤ ‖Qf a‖ :=
    max_le (by linarith) (norm_nonneg _)
  have hD' := mul_le_mul_of_nonneg_left hmax (Real.exp_pos (-(gridTime g e - gridTime g a))).le
  have hNe := hN e hre le_rfl
  change ‖Qf e‖ ≤ Real.exp (-T) * ‖Qf a‖ + (x ^ 2 + Rb + 2 * Ns)
  calc ‖Qf e‖ = ‖Wv e + Nv e‖ := by rw [hNv, add_sub_cancel]
    _ ≤ ‖Wv e‖ + ‖Nv e‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end Norm

/-! ### The start, the joins and the arithmetic of the analytic line -/

/-- The jump of Proposition 9 [co:jump] multiplies `y` by `1 + w` with `|w| ≤ t`. -/
private theorem sq_jump_y (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) {t : ℝ}
    (h : JumpOk d ℰ t) : ∃ w : Site l → ℝ, (∀ x, |w x| ≤ t) ∧
      ∀ x, ((jumpState d ℰ t).ν x).im = d.y x * (1 + w x) := by
  refine ⟨fun x => (h.exists.choose x).im, fun x => (Complex.abs_im_le_norm _).trans
    (h.exists.choose_spec.1 x), fun x => ?_⟩
  unfold jumpState
  rw [dite_eq_left h]
  change (d.ν x + (d.y x : ℂ) * h.exists.choose x).im = _
  rw [Complex.add_im, Complex.im_ofReal_mul]
  change d.y x + _ = _
  ring

/-- The start event gives `‖Q‖ ≤ 𝔟^{−d/4000}` at the incoming state of the first join, from the
decomposition (13.5) [cl:smooth] of Proposition 7 [cl:out] at `s_{k₀} ≥ d log 𝔟/2`. -/
private theorem sq_start {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ Ca Cs Bc : ℝ} {jmax : ℕ} {m : ℂ} (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hk0 : k 0 ≤ n)
    (htime : (1e-10 : ℝ) * Real.log 𝔟 / 2 ≤ gridTime g (k 0))
    (hst : ω ∈ startEvent (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bc jmax m g (k 0)) :
    (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome ∧
      opNorm (analyticQ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).G (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).β) ≤
        𝔟 ^ (-((1e-10 : ℝ) / 4000)) := by
  have hmin : k 0 ≤ min (k 0) n := le_min le_rfl hk0
  have hst' : truncSpace (k 0) ω ∈
      ClGood' (l := l) (Ωs := truncΩ Ωs (k 0)) E 𝔪 𝔟 ρ Ca Cs Bc m (truncNodes g (k 0)) ∩
        startTests E 𝔪 𝔟 ρ jmax m (truncNodes g (k 0)) := hst
  have hroot0 := (hst'.1.1.1 (k 0) hmin).1
  rw [trunc_root E (1 / 𝔪) ρ m g (k 0) ω (k 0) hmin] at hroot0
  have hS := hst'.1.2.1 (k 0) hmin (by rw [trunc_time g (k 0) (k 0) hmin]; exact htime)
  dsimp only at hS
  rw [trunc_root E (1 / 𝔪) ρ m g (k 0) ω (k 0) hmin, trunc_X g (k 0) (1 / 𝔪) ω (k 0) hmin,
    trunc_time g (k 0) (k 0) hmin] at hS
  have hPre0 : stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0 =
      clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
        ((rootPath E (1 / 𝔪) ρ m g ω (k 0)).getD 0) := by
    have e : stageBaseE (l := l) m.im ℰ ω 0 = hopping l := by
      simp [stageBaseE]
    change baseData (stageBaseE m.im ℰ ω 0) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
      ((rootPath E (1 / 𝔪) ρ m g ω (k 0)).getD 0) = _
    rw [e]
    rfl
  refine ⟨hroot0, ?_⟩
  rw [hPre0]
  obtain ⟨_, _, _, -, -, -, -, -, -, he, hle⟩ := hS
  linarith

/-- `c ≤ 𝔟^e` for `𝔟 ≥ c^{1/e}`. -/
private theorem sq_pow_ge {c e 𝔟 : ℝ} (hc : 0 ≤ c) (he : 0 < e) (h : c ^ (1 / e) ≤ 𝔟) :
    c ≤ 𝔟 ^ e := by
  have h1 : (c ^ (1 / e)) ^ e ≤ 𝔟 ^ e := Real.rpow_le_rpow (Real.rpow_nonneg hc _) h he.le
  rwa [← Real.rpow_mul hc, one_div_mul_cancel he.ne', Real.rpow_one] at h1

/-- The arithmetic of the errors of the analytic line: the drift error of (13.12) and the noise of
a stage are at most `K(1 + log 𝔟)²𝔟^{−d/100}`. -/
private theorem sq_arith {CQ Cord B₀ Ab Lb β w a y z u : ℝ} (hCQ : 0 ≤ CQ) (hCord : 0 ≤ Cord)
    (hB₀ : 0 ≤ B₀) (hAb : 1 ≤ Ab) (hLb : 0 ≤ Lb) (ha0 : 0 ≤ a) (haL : a ≤ Ab * Lb)
    (hwL : w ≤ (B₀ + 1) * (Ab * Lb)) (hu0 : 0 ≤ u) (hu : u ≤ β)
    (hy : y ≤ β) (hz : z ≤ β) :
    CQ * ((Cord * (1 + w) + 2) * u) + 2 * (β + (y * (60 * a) + z)) ≤
      (CQ * Cord * (B₀ + 2) * Ab + 2 * CQ + 4 + 120 * Ab) * (1 + Lb) ^ 2 * β := by
  have hβ : 0 ≤ β := hu0.trans hu
  have hAb0 : 0 ≤ Ab := by linarith
  have h1L : 1 ≤ (1 + Lb) ^ 2 := by nlinarith
  have hL2 : Lb ≤ (1 + Lb) ^ 2 := by nlinarith
  have hw1 : 1 + w ≤ (B₀ + 2) * Ab * (1 + Lb) ^ 2 := by
    have h2 : (B₀ + 1) * (Ab * Lb) ≤ (B₀ + 2) * Ab * Lb := by nlinarith
    have h3 : (B₀ + 2) * Ab * Lb + 1 ≤ (B₀ + 2) * Ab * (1 + Lb) := by nlinarith
    have h4 : (B₀ + 2) * Ab * (1 + Lb) ≤ (B₀ + 2) * Ab * (1 + Lb) ^ 2 := by
      have : 1 + Lb ≤ (1 + Lb) ^ 2 := by nlinarith
      have h5 : 0 ≤ (B₀ + 2) * Ab := by positivity
      exact mul_le_mul_of_nonneg_left this h5
    linarith
  have hA : Cord * (1 + w) + 2 ≤ (Cord * (B₀ + 2) * Ab + 2) * (1 + Lb) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hw1 hCord
    nlinarith
  have h1 : CQ * ((Cord * (1 + w) + 2) * u) ≤
      CQ * ((Cord * (B₀ + 2) * Ab + 2) * (1 + Lb) ^ 2 * β) := by
    refine mul_le_mul_of_nonneg_left ?_ hCQ
    exact mul_le_mul hA hu hu0 (by positivity)
  have h2 : y * (60 * a) ≤ 60 * Ab * (1 + Lb) ^ 2 * β := by
    have h3 : 60 * a ≤ 60 * Ab * (1 + Lb) ^ 2 := by nlinarith
    calc y * (60 * a) ≤ β * (60 * Ab * (1 + Lb) ^ 2) := mul_le_mul hy h3 (by linarith) hβ
      _ = _ := by ring
  have h4 : 2 * (β + (y * (60 * a) + z)) ≤ (4 + 120 * Ab) * (1 + Lb) ^ 2 * β := by nlinarith
  nlinarith

section Join

open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The analytic line across the join `s`: with the join input (15.3) [co:active] and the fixed
point of (15.10) [co:wood] in the ball of radius `t_*`,
`‖Q(D_{k_s})‖ ≤ (1 + 3t_*)(‖Q(𝔇_s^-)‖ + ξ)`. -/
private theorem sq_join (E 𝔪 𝔟 ρ ξ Δ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hk : StrictMono k) (s : ℕ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (ht0 : 0 ≤ tStar 𝔟) (ht : tStar 𝔟 ≤ 1 / 3) (hΔ : Δ ≤ 1 / 2)
    (hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω s).isSome)
    (hjump : JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s) (ℰ s ω) (tStar 𝔟))
    (hact : JumpActive (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s) (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k s)) ξ)
    (hfield : ∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).ν x - m / (m.im : ℂ)‖ ≤ Δ) :
    ‖analyticQ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s (k s)).G
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s (k s)).β‖ ≤
      (1 + 3 * tStar 𝔟) * (‖analyticQ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).G
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).β‖ + ξ) := by
  set d := stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s with hd
  set d' := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s (k s) with hd'
  set t := tStar 𝔟 with htdef
  have hp := ss_post E 𝔪 𝔟 ρ m g ℰ k ω s hroot hjump
  obtain ⟨w, hw, hwy⟩ := sq_jump_y d (ℰ s ω) hjump
  have hy' : ∀ a, d'.y a = d.y a * (1 + w a) := by
    intro a
    have e1 : d'.ν a = (jumpState d (ℰ s ω) t).ν a := by
      simp only [hd', stageRunDataE, hp, Option.getD_some, baseData]
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast hY.ne')]
    change (d'.ν a).im = _
    rw [e1, hwy a]
  have hD : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k s) = d' :=
    (stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω s (k s) le_rfl (hk (Nat.lt_succ_self s))).symm
  rw [hD] at hact
  have hy : ∀ a, 0 < d.y a := fun a => by
    have := abs_le.1 ((ss_y hY hfield a).trans hΔ)
    linarith [this.1]
  have hm : 0 < d.m := by
    change 0 < 1 / (1 / 𝔪 * m.im)
    positivity
  have hβ : 0 < d.β := by
    change 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k s))
    unfold remVar
    positivity
  have h1 := sq_jumpQ d d' w ht0 (by linarith) hm hβ hy hy' hw hact
  have hfac : (1 + t) * (1 - t)⁻¹ ≤ 1 + 3 * t := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith
  have hξ : 0 ≤ ‖analyticQ d.G d.β‖ + ξ := by
    obtain ⟨-, ⟨t₁, t₂, ht12, hQ, hP⟩, -⟩ := hact
    have hc : ∀ x, 0 < d.mass x := fun x => mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)
    linarith [sq_cfield_nonneg hc hQ, sq_field_nonneg hc hP, norm_nonneg (analyticQ d.G d.β)]
  exact h1.trans (mul_le_mul_of_nonneg_right hfac hξ)

end Join

/-! ### The analytic line -/

open scoped Matrix.Norms.L2Operator in
/-- The analytic line `‖Q‖ ≤ 𝔟^{−d/10⁴}` of (14.2) [wa:ordinary] in the frame of the scalar path
piece. -/
theorem scQ_line (aE cg Cg : ℝ) : ScLineStmtE (@ScQLine) aE cg Cg := by
  intro haE hcg _ CP Bs _ _ B₀ DS Ab aρ hB₀ _ hAb haρ Ca Cs Bc _ _ _ jmax
  have hB₀0 : 0 ≤ B₀ := le_trans (by norm_num) hB₀
  obtain ⟨C₁, A₁, Cord, CQ, hC₁, hA₁, hCord, hCQ, hstage⟩ := sq_stage B₀ hB₀0
  refine ⟨1, 1, one_pos, one_pos, fun C ϑ hC hϑ _ L₀ hL₀ => ?_⟩
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hC
  obtain ⟨𝔪₁, -, henv⟩ := ss_env_ex aE cg Cg haE hcg B₀ Ab aρ C ϑ hB₀0 hAb haρ hCpos hϑ
  set K : ℝ := 4 / cg + 1 with hK
  have hK0 : 0 < K := by
    rw [hK]; linarith [div_pos (show (0 : ℝ) < 4 by norm_num) hcg]
  have hAb0 : 0 ≤ Ab := by linarith
  set KF : ℝ := CQ * Cord * (B₀ + 2) * Ab + 2 * CQ + 4 + 120 * Ab with hKF
  have hKF0 : 0 ≤ KF := by
    have h2 : 0 ≤ B₀ + 2 := by linarith
    have := hCQ.le
    have := hCord.le
    positivity
  obtain ⟨M, hM1, hM⟩ := ss_small KF hKF0
  set e₀ : ℝ := dExp / 200 - dExp / 10000 with he₀
  have he₀0 : 0 < e₀ := by norm_num [he₀, dExp]
  have hex : (0 : ℝ) < dExp / 10000 := by norm_num [dExp]
  set M' : ℝ := max M (max ((64 : ℝ) ^ (1 / e₀)) ((32 : ℝ) ^ (1 / (dExp / 10000)))) with hM'
  refine ⟨4 * (A₁ + aρ + 40),
    max 𝔪₁ (max (max (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁) + 1) (M' ^ Ab)), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 l _ _ hl32 hlB E hE m hm hgap n Ωs _ P _ g hmesh N k hk ℰ hs _
    ρ Δ s₀ K_ A B d₀ c₀ ξ Ord D Pre Join ω j hj hst hts hjn
  have h𝔪big : max (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁) + 1 ≤ 𝔪 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪M : M' ^ Ab ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  obtain ⟨h, h𝔪L, h𝔟L, h𝔟low, -⟩ :=
    henv 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) h𝔟 h𝔟2 h𝔪𝔟 l hl32 hlB E hE m hm hgap
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have hY0 : 0 < m.im := by linarith [h.hY8]
  have h𝔟1 : 1 < 𝔟 := h.h𝔟
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hL1 : 1 ≤ L := h𝔪1.trans h𝔪L
  have hL0 : 0 < L := by linarith
  have h1big : 8000 / 3 * K ^ 18 < L := by
    have := le_max_left (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁)
    linarith
  have h2big : 2 * C₁ * K ^ A₁ < L := by
    have := le_max_right (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁)
    linarith
  have hsteps := ss_steps g ω h𝔪1 hL1 hK0 (by linarith : 0 < C₁) hA₁ haρ h1big h2big hmesh
  -- the divisions and the start event
  have hsw : gridTime g (k N) = 60 * Real.log 𝔪 := hk.2.2.2.1
  have hk0n : k 0 ≤ n := (hk.1.monotone (Nat.zero_le N)).trans hk.2.1
  have hdraw : ∀ r ≤ j, ∀ i, k r ≤ i →
      i < k r + stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r → i < n →
      ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) :=
    fun r hr => (hts r hr).1.1
  have hjump : ∀ r ≤ j + 1, JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟) :=
    fun r hr => (hjn r hr).1
  have hstepB : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / (1000 * (4 / 3)) * (K * L) ^ (-18 : ℝ) * ρ :=
    fun i hi hd => (hsteps i hi hd).1
  have hstepT : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
          (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * (K * L) ^ (-A₁) * ρ ∧
        C₁ * (K * L) ^ A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
            (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
          L ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) :=
    fun i hi hd => (hsteps i hi hd).2
  -- the sizes of the errors
  set β : ℝ := 𝔟 ^ (-(dExp / 100)) with hβ
  obtain ⟨h24, -, -, hLβ⟩ := ss_beta h𝔟1 h𝔟L
  have hβ0 : 0 ≤ β := Real.rpow_nonneg h𝔟.le _
  have hκ0 : 0 ≤ L ^ (-(3 : ℝ)) := Real.rpow_nonneg hL0.le _
  have hτ0 : 0 ≤ L ^ (-(4 : ℝ)) := Real.rpow_nonneg hL0.le _
  have hlog𝔪 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hlogl : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have hMb : M' ≤ 𝔟 := by
    refine le_trans ?_ h𝔟low
    have hM'0 : 0 ≤ M' := le_trans (by linarith) (le_max_left _ _)
    have h2 : (M' ^ Ab) ^ (1 / Ab) = M' := by
      rw [← Real.rpow_mul hM'0, mul_one_div_cancel (by linarith), Real.rpow_one]
    rw [← h2]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hM'0 _) h𝔪M
      (div_nonneg zero_le_one (by linarith))
  have hM𝔟 : M ≤ 𝔟 := (le_max_left _ _).trans hMb
  have h64 : 64 ≤ 𝔟 ^ e₀ :=
    sq_pow_ge (by norm_num) he₀0 (((le_max_left _ _).trans (le_max_right _ _)).trans hMb)
  have h32 : 32 ≤ 𝔟 ^ (dExp / 10000) :=
    sq_pow_ge (by norm_num) hex (((le_max_right _ _).trans (le_max_right _ _)).trans hMb)
  set x : ℝ := 𝔟 ^ (-(dExp / 10000)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg h𝔟.le _
  have hx32 : x ≤ 1 / 32 := by
    rw [hx, Real.rpow_neg h𝔟.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h32
  have hxx : x ^ 2 ≤ x / 32 := by
    have := mul_le_mul_of_nonneg_left hx32 hx0
    rw [sq]
    linarith
  have h200 : 64 * 𝔟 ^ (-(dExp / 200)) ≤ x := by
    have e1 : 𝔟 ^ (-(dExp / 200)) = 𝔟 ^ (-e₀) * x := by
      rw [hx, ← Real.rpow_add h𝔟]
      congr 1
      rw [he₀]
      ring
    have e2 : 𝔟 ^ (-e₀) ≤ 1 / 64 := by
      rw [Real.rpow_neg h𝔟.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h64
    rw [e1]
    calc 64 * (𝔟 ^ (-e₀) * x) ≤ 64 * (1 / 64 * x) := by gcongr
      _ = x := by ring
  have htS : tStar 𝔟 ≤ 𝔟 ^ (-(dExp / 200)) := by
    unfold tStar
    exact Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [bcExp, kwExp, dExp])
  have hξb : ξ ≤ 𝔟 ^ (-(dExp / 200)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [bjExp, dExp])
  have htS0 : 0 ≤ tStar 𝔟 := Real.rpow_nonneg h𝔟.le _
  have hlogmb : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    rw [← Real.log_rpow h𝔟]
    exact Real.log_le_log h𝔪0 h𝔪𝔟
  have hlogl' : Real.log l ≤ (B₀ + 1) * (Ab * Real.log 𝔟) := by
    have h1 : Real.log l ≤ (B₀ + 1) * Real.log 𝔪 := by
      rw [← Real.log_rpow h𝔪0]
      refine Real.log_le_log ?_ hlB
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    exact h1.trans (mul_le_mul_of_nonneg_left hlogmb (by linarith))
  have hE1 : ∀ T : ℝ, 0 ≤ T → T ≤ 60 * Real.log 𝔪 →
      CQ * ((Cord * (1 + Real.log l) + 2) * 𝔟 ^ (-(dExp / 24))) +
        2 * (β + L * (L ^ (-(3 : ℝ)) * T + L ^ (-(4 : ℝ)))) ≤ x / 64 := by
    intro T hT0 hT
    have hL3 : L * L ^ (-(3 : ℝ)) = L ^ (-(2 : ℝ)) := by
      rw [show (-(2 : ℝ)) = 1 + (-(3 : ℝ)) by norm_num, Real.rpow_add hL0, Real.rpow_one]
    have hL4 : L * L ^ (-(4 : ℝ)) = L ^ (-(3 : ℝ)) := by
      rw [show (-(3 : ℝ)) = 1 + (-(4 : ℝ)) by norm_num, Real.rpow_add hL0, Real.rpow_one]
    have e : L * (L ^ (-(3 : ℝ)) * T + L ^ (-(4 : ℝ))) = L ^ (-(2 : ℝ)) * T + L ^ (-(3 : ℝ)) := by
      rw [mul_add, ← mul_assoc, hL3, hL4]
    have hT' : L ^ (-(2 : ℝ)) * T ≤ L ^ (-(2 : ℝ)) * (60 * Real.log 𝔪) :=
      mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg hL0.le _)
    have h1 := sq_arith (CQ := CQ) (Cord := Cord) (B₀ := B₀) (Ab := Ab) (Lb := Real.log 𝔟)
      (β := β) (w := Real.log l) (a := Real.log 𝔪) (y := L ^ (-(2 : ℝ)))
      (z := L ^ (-(3 : ℝ))) (u := 𝔟 ^ (-(dExp / 24))) hCQ.le hCord.le hB₀0 hAb
      (Real.log_nonneg h𝔟1.le) hlog𝔪 hlogmb hlogl' (Real.rpow_nonneg h𝔟.le _) h24
      (hLβ _ (by norm_num)) (hLβ _ (by norm_num))
    have h2 := hM 𝔟 hM𝔟
    rw [e]
    have h3 : L ^ (-(2 : ℝ)) * (60 * Real.log 𝔪) = L ^ (-(2 : ℝ)) * (60 * Real.log 𝔪) := rfl
    have h4 : (CQ * Cord * (B₀ + 2) * Ab + 2 * CQ + 4 + 120 * Ab) * (1 + Real.log 𝔟) ^ 2 * β ≤
        𝔟 ^ (-(dExp / 200)) := h2
    linarith
  -- the start
  have hstart : ‖analyticQ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).G
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).β‖ ≤ x / 32 := by
    have htime0 : (1e-10 : ℝ) * Real.log 𝔟 / 2 ≤ gridTime g (k 0) := by
      rw [hk.2.2.1]
      have h0 := Real.log_nonneg h𝔟1.le
      have e : dExp * Real.log 𝔟 = (1e-10 : ℝ) * Real.log 𝔟 := by rw [dExp]
      rw [e]
      have h1 := mul_nonneg (show (0 : ℝ) ≤ 1e-10 by norm_num) h0
      linarith
    have h1 := (sq_start g ℰ k ω hk0n htime0 hst).2
    rw [lateSmoothSteps_opNorm_eq] at h1
    have h2 : 𝔟 ^ (-((1e-10 : ℝ) / 4000)) ≤ x ^ 2 := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp])
    linarith
  have hroot0 : (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome := by
    have htime0 : (1e-10 : ℝ) * Real.log 𝔟 / 2 ≤ gridTime g (k 0) := by
      rw [hk.2.2.1]
      have h0 := Real.log_nonneg h𝔟1.le
      have e : dExp * Real.log 𝔟 = (1e-10 : ℝ) * Real.log 𝔟 := by rw [dExp]
      rw [e]
      have h1 := mul_nonneg (show (0 : ℝ) ≤ 1e-10 by norm_num) h0
      linarith
    exact (sq_start g ℰ k ω hk0n htime0 hst).1
  -- the incoming state of a later join
  have hPj : ∀ s, 1 ≤ s → s ≤ j + 1 →
      (∀ i, k 0 ≤ i → i < k s → scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) →
      (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω s).isSome ∧
        ‖analyticQ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).G (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).β‖ ≤
          27 / 64 * x := by
    intro s hs1 hsj hOrd
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    have hrj : r ≤ j := by omega
    have hkr : k r ≤ k (r + 1) := hk.1.monotone (Nat.le_succ r)
    obtain ⟨hi'n, htime, hpath⟩ := ss_path h g ℰ k ω hs hk.1 N j r (k (r + 1)) hj hk.2.1 hsw
      hroot0 hdraw hjump hstepB (by omega) hkr le_rfl (fun h' => by omega) hOrd
    obtain ⟨hsome, hOrdS, hstop⟩ := hpath r le_rfl
    rw [min_self] at hsome hOrdS hstop
    have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).isSome := by
      rw [← stageRunE_eq_pre]
      exact hsome _ hkr le_rfl
    refine ⟨hroot, ?_⟩
    have hQS := hstage l h g ℰ k ω hs hk.1 r (k (r + 1)) hkr le_rfl hi'n htime hOrdS hstop
      (hts r hrj).1 hstepT hκ0 hβ0 hτ0
    rw [stageRunDataE_eq_pre] at hQS
    have hQr : ‖analyticQ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).G
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).β‖ ≤ x := by
      have h1 := (hOrd (k r) (hk.1.monotone (Nat.zero_le r)) (hk.1 (Nat.lt_succ_self r))).2.2.2.1
      rw [← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk.1 ω r (k r) le_rfl
        (hk.1 (Nat.lt_succ_self r))] at h1
      exact lateSmoothSteps_norm_le hx0 h1
    have hlen : 1 ≤ gridTime g (k (r + 1)) - gridTime g (k r) :=
      hL₀.trans (hk.2.2.2.2 r (by omega)).1
    have hexp : Real.exp (-(gridTime g (k (r + 1)) - gridTime g (k r))) ≤ 0.3678794412 :=
      (Real.exp_le_exp.2 (by linarith)).trans Real.exp_neg_one_lt_d9.le
    have hT0 : 0 ≤ gridTime g (k (r + 1)) - gridTime g (k r) := by linarith
    have hT : gridTime g (k (r + 1)) - gridTime g (k r) ≤ 60 * Real.log 𝔪 := by
      linarith [htime (k (r + 1)) le_rfl, stb_time_nonneg g (k r)]
    have hE := hE1 _ hT0 hT
    have h5 := mul_le_mul hexp hQr (norm_nonneg _) (by norm_num)
    linarith
  -- the jump at a join
  have hJq : ∀ s ≤ j + 1, (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω s).isSome →
      scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s) (gridTime g (k s)) →
      ‖analyticQ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).G (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).β‖ ≤
        27 / 64 * x →
      ‖analyticQ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s (k s)).G
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s (k s)).β‖ ≤ x / 2 := by
    intro s hs hroot hO hp
    have hxt : tStar 𝔟 ≤ 1 / 2048 := by linarith
    have h1 := sq_join E 𝔪 𝔟 ρ ξ Δ m g ℰ k ω hk.1 s h𝔪0 hY0 htS0 (by linarith) h.hΔ hroot
      (hjn s hs).1 (hjn s hs).2.1 hO.1
    have h2 : ‖analyticQ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).G
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).β‖ + ξ ≤ 28 / 64 * x := by linarith
    have h3 : 1 + 3 * tStar 𝔟 ≤ 1 + 3 / 2048 := by linarith
    have h4 := mul_le_mul h3 h2 (by positivity) (by norm_num)
    linarith
  constructor
  · intro i hi hik hOrd hOrdP
    change OpNormLe (analyticQ (D ω i).G (D ω i).β) x
    rw [lateSmoothSteps_opNormLe_iff hx0]
    set s := Nat.findGreatest (fun s => k s ≤ i) (j + 1) with hsdef
    have hsj : s ≤ j + 1 := Nat.findGreatest_le _
    have hks : k s ≤ i := Nat.findGreatest_spec (P := fun s => k s ≤ i) (Nat.zero_le _) hi
    have hlt : i < k (s + 1) := by
      rcases hsj.lt_or_eq with h' | h'
      · by_contra hc
        exact Nat.findGreatest_is_greatest (P := fun s => k s ≤ i) (n := j + 1) (k := s + 1)
          (by omega) (by omega) (not_lt.1 hc)
      · rw [h']
        exact lt_of_le_of_lt hik (hk.1 (Nat.lt_succ_self _))
    have hlast : s = j + 1 → i = k s := fun h' => le_antisymm (h' ▸ hik) hks
    have hpre : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω s).isSome ∧
        ‖analyticQ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).G (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω s).β‖ ≤
          27 / 64 * x := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · rw [h0]
        exact ⟨hroot0, by linarith⟩
      · exact hPj s h0 hsj fun i' h1 h2 => hOrd i' h1 (lt_of_lt_of_le h2 hks)
    have hq := hJq s hsj hpre.1 (hOrdP s hks) hpre.2
    rw [show D ω i = stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i from
      (stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk.1 ω s i hks hlt).symm]
    rcases hks.eq_or_lt with heq | hlt'
    · rw [← heq]
      linarith
    · have hsj' : s ≤ j := by
        by_contra hc
        have := hlast (by omega)
        omega
      obtain ⟨hi'n, htime, hpath⟩ := ss_path h g ℰ k ω hs hk.1 N j s i hj hk.2.1 hsw hroot0
        hdraw hjump hstepB hsj hks hlt.le hlast hOrd
      obtain ⟨-, hOrdS, hstop⟩ := hpath s le_rfl
      rw [min_eq_right hlt.le] at hOrdS hstop
      have hQS := hstage l h g ℰ k ω hs hk.1 s i hks hlt.le hi'n htime hOrdS hstop
        (hts s hsj').1 hstepT hκ0 hβ0 hτ0
      have hT0 : 0 ≤ gridTime g i - gridTime g (k s) := sub_nonneg.2 (stb_time_mono g hks)
      have hT : gridTime g i - gridTime g (k s) ≤ 60 * Real.log 𝔪 := by
        linarith [htime i le_rfl, stb_time_nonneg g (k s)]
      have hE := hE1 _ hT0 hT
      have hexp : Real.exp (-(gridTime g i - gridTime g (k s))) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith)
      have h5 := mul_le_mul hexp hq (norm_nonneg _) zero_le_one
      linarith
  · intro j' hj1 hj' hOrd _
    change OpNormLe (analyticQ (Pre ω j').G (Pre ω j').β) x
    rw [lateSmoothSteps_opNormLe_iff hx0]
    have := (hPj j' hj1 hj' hOrd).2
    linarith

/-- The pathwise piece of the scalar step with the scalar tests that include `diag ν` holds for
every symmetric adapted correction sequence. -/
theorem scPathE'_holds (aE cg Cg : ℝ) : ScPathStmtE' aE cg Cg :=
  (scPathE'_iff aE cg Cg).2 (scLine_mono aE cg Cg
    (fun _ _ d d₀ c₀ s m 𝔟 Δ h => (scalarLines_split d d₀ c₀ s m 𝔟 Δ).2 h)
    (scLine_and aE cg Cg (scField_line aE cg Cg)
      (scLine_and aE cg Cg (scForm_line aE cg Cg) (scQ_line aE cg Cg))))

end Anderson2D.Stage
