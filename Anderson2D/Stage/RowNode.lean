module

public import Anderson2D.Stage.ScalarField
public import Anderson2D.Stage.StartClean
public import Anderson2D.Stage.RowTestsE
public import Anderson2D.Stage.RowClean

/-!
# The nodes of a stage for the row step

The node premises of a stage of the `ℰ`-process (§14.1, Proposition 8 [wa:prop]): the window
facts, the branch bundle and the path of the runs up to a node, the start of the first stage,
the telescoping of a tracked observable over one node, and the re-normalization of the column
moment of (14.2) [wa:ordinary] between two nodes.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]


/-- A vector is the sum of its parts in the ranges of `Π` and `Π₀`. -/
private theorem rowNode_split (f : Site l → ℝ) : constProj *ᵥ f + offConst *ᵥ f = f := by
  rw [← add_mulVec, offConst, add_sub_cancel, one_mulVec]

/-- The square of a real vector is nonnegative. -/
private theorem rowNode_sq_nonneg (w : Site l → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The form of a symmetric idempotent is the square of its range. -/
private theorem rowNode_proj_form {P : Matrix (Site l) (Site l) ℝ} (hT : Pᵀ = P) (hI : P * P = P)
    (f : Site l → ℝ) : f ⬝ᵥ (P *ᵥ f) = (P *ᵥ f) ⬝ᵥ (P *ᵥ f) := by
  calc f ⬝ᵥ (P *ᵥ f) = f ⬝ᵥ (P *ᵥ (P *ᵥ f)) := by rw [mulVec_mulVec, hI]
    _ = (f ᵥ* P) ⬝ᵥ (P *ᵥ f) := dotProduct_mulVec _ _ _
    _ = (P *ᵥ f) ⬝ᵥ (P *ᵥ f) := by rw [← mulVec_transpose, hT]

/-- A gap `cΠ₀ ≼ L` with `c > 0` makes `L + Π` invertible. -/
private theorem rowNode_gap_unit {L : Matrix (Site l) (Site l) ℝ} {c : ℝ} (hc : 0 < c)
    (h : LoewnerLe (c • offConst) L) : IsUnit (L + constProj).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  obtain ⟨hPP, hPT, -, -, hOO, hOT⟩ := stb_proj (l := l)
  have h1 : v ⬝ᵥ (L *ᵥ v) + v ⬝ᵥ (constProj *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← add_mulVec, hv, dotProduct_zero]
  have h2 := h v
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
  rw [rowNode_proj_form hPT hPP] at h1
  rw [rowNode_proj_form hOT hOO] at h2
  have h3 := rowNode_sq_nonneg (constProj *ᵥ v)
  have h4 := rowNode_sq_nonneg (offConst *ᵥ v)
  have h5 : c * ((offConst *ᵥ v) ⬝ᵥ (offConst *ᵥ v)) ≤ 0 := by linarith
  have h6 : (offConst *ᵥ v) ⬝ᵥ (offConst *ᵥ v) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h5 hc) h4
  have h7 : (constProj *ᵥ v) ⬝ᵥ (constProj *ᵥ v) = 0 := by
    have := mul_nonneg hc.le h4
    linarith
  rw [dotProduct_self_eq_zero] at h6 h7
  exact hv0 (by rw [← rowNode_split v, h6, h7, add_zero])


/-- An entry is bounded by the operator norm. -/
theorem rowNode_entry_le_opNorm (M : Matrix (Site l) (Site l) ℂ) (a b : Site l) :
    ‖M a b‖ ≤ opNorm M := by
  have h0 : 0 ≤ opNorm M := Real.sInf_nonneg fun t ht => ht.1
  have h := opNormLe_opNorm M (Pi.single b 1)
  have e1 : ∀ x, (M *ᵥ Pi.single b 1) x = M x b := fun x => by
    rw [mulVec_single_one]
    rfl
  have e2 : ∑ x, ‖(Pi.single b (1 : ℂ) : Site l → ℂ) x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro x _ hx
      simp [hx]
    · exact fun hb => absurd (Finset.mem_univ b) hb
  simp only [e1, e2, mul_one] at h
  have h1 : ‖M a b‖ ^ 2 ≤ (opNorm M) ^ 2 :=
    (Finset.single_le_sum (f := fun x => ‖M x b‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)).trans h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 h1

/-- The stopping index of a stage is at least `m` when the node condition holds at the first `m`
nodes of the stage. -/
private theorem rowNode_le_stop {OK : ℕ → Prop} {k : ℕ → ℕ} {j m : ℕ} (hm : m ≤ k (j + 1) - k j)
    (h : ∀ r < m, OK (k j + r)) : m ≤ stageStop OK k j := by
  classical
  unfold stageStop
  split_ifs with h'
  · rw [Nat.le_find_iff]
    exact fun r hr hc => hc.2 (h r hr)
  · exact hm

/-! ### The reference operators of (13.1) along the grid -/

/-- `c₀ = β/𝔪` of the free reference is `Y³/𝔪²`. -/
private theorem rowNode_c0 {E 𝔪 : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) :
    (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m = m.im ^ 3 / 𝔪 ^ 2 := by
  simp only [clData, remVar, neg_zero, Real.exp_zero]
  field_simp


/-- Under the field line with `Δ ≤ 1/2`, `|y − 1| ≤ Δ`. -/
theorem rowNode_y {m : ℂ} (hY : 0 < m.im) {d : RespData l} {Δ : ℝ}
    (h : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) (x : Site l) : |d.y x - 1| ≤ Δ := by
  have h2 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have h3 := Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))
  rw [Complex.sub_im, h2] at h3
  exact h3.trans (h x)

/-! ### A node of the run of a stage -/

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state of the run of stage `r` is a positive solution at every successful node of the
stage, the incoming state of the next join included. -/
theorem rowNode_rootState (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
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
theorem rowNode_post (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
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

/-- The jump changes the field by `yu` with `‖u‖_∞ ≤ t`. -/
theorem rowNode_jump_nu (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) {t : ℝ}
    (h : JumpOk d ℰ t) (x : Site l) : ‖(jumpState d ℰ t).ν x - d.ν x‖ ≤ |d.y x| * t := by
  unfold jumpState
  rw [dite_eq_left h]
  change ‖d.ν x + (d.y x : ℂ) * h.exists.choose x - d.ν x‖ ≤ _
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.exists.choose_spec.1 x) (abs_nonneg _)

/-- The continuation branch of a node with its step ball: `ν` is a `C³` branch of positive roots,
the base step from the root of the node returns it, and the primitive caps hold. -/
private theorem rowNode_branch {H0 : Matrix (Site l) (Site l) ℂ} {E γ V ρ : ℝ}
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
theorem rowNode_bundle {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {m : ℂ}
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
  obtain ⟨hbranch, hpU, hνp, hstep, hT⟩ := rowNode_branch (H0 := H0) (E := E) (γ := γ) (V := V)
    (ρ := ρ) (p := p) (ν₀ := ν₀) hRS hγ h.hlV hβV hroot hinv hcap h.hρ h.hρV
  have hbd : baseBranch H0 E γ m.im ν p = d := by
    change baseData H0 E γ m.im p (ν p) = baseData H0 E γ m.im p ν₀
    rw [show ν p = ν₀ from hνp]
  have hRSd : RootState d :=
    rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY h.h𝔟 r i hji hij.le hsome
  have hdE : d = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i :=
    stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hij
  have hO : scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m d (gridTime g i) := by
    rw [hdE]; exact hord.2
  have hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2 := fun x => by
    have := abs_le.1 ((rowNode_y hY hO.1 x).trans h.hΔ)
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
    refine rowNode_gap_unit (inv_pos.2 hV0) fun f => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact hlap f
  exact ⟨hst, hbd, hstep, hT, hRSd, hQ, hy, hε, div_nonneg hJ0 hm0.le, hunit⟩

/-! ### The path of the `ℰ`-process up to a node -/

/-- On the start event, the draw bounds of the tests and the joins, with the ordinary condition at
the nodes before `i'`: every run of a stage up to the stage of `i'` succeeds up to `i'`, and the
stopping index of each of these stages lies beyond `i'`. -/
private theorem rowNode_path {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {m : ℂ}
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
          rowNode_le_stop (by omega) fun r' hr' => hord (k r + r') (by omega) (by omega)
        have hin : i < n := by omega
        have hd := hdraw r hrj i hi (by omega) hin
        have hb := rowNode_bundle h g ℰ k ω hs hk r i hi hir (htime i hii.le) (hord i hi le_rfl)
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
    refine rowNode_le_stop (by omega) fun r' hr' => ?_
    exact hOK (k r + r') (by omega) (by omega) (hsome _ (by omega) (by omega))
  -- the success at the first node of each stage
  have hfirst : ∀ r ≤ s, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).isSome := by
    intro r
    induction r with
    | zero =>
      intro _
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).isSome := hstart
      rw [rowNode_post E 𝔪 𝔟 ρ m g ℰ k ω 0 hroot (hjump 0 (by omega))]
      rfl
    | succ r ih =>
      intro hr
      have h1 := (hstage r (by omega) (ih (by omega))).1
      have h2 : k (r + 1) ≤ i' := (hk.monotone hr).trans hlo
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).isSome := by
        rw [← stageRunE_eq_pre]
        exact h1 _ (hk.monotone (Nat.le_succ r)) (le_min le_rfl h2)
      rw [rowNode_post E 𝔪 𝔟 ρ m g ℰ k ω (r + 1) hroot (hjump (r + 1) (by omega))]
      rfl
  exact fun r hr => hstage r hr (hfirst r hr)

end Run

/-! ### The facts of the window and the smallness of the errors -/

/-- In the window the numerical facts of the nodes hold with `V = (4/c_g + 1)l²`. -/
theorem rowNode_env_ex (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (B₀ Ab aρ C ϑ : ℝ)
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
    exact mul_le_mul_of_nonneg_right h2cg (rowNode_sq_nonneg f)
  have hc0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1) := fun s hs0 =>
    mul_nonneg (by positivity) (sub_nonneg.2 (Real.one_le_exp hs0))
  have hVs' : ∀ s : ℝ, 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
      2 * (2 * (l : ℝ) ^ 2 / cg + (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1)) ≤ V ∧
        (remVar (1 / 𝔪) s)⁻¹ ≤ V := by
    intro s hs0 hs
    have h1 := hVs s hs0 hs
    rwa [rowNode_c0 (l := l) (E := E) h𝔪0 hY0] at h1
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
      rw [← rowNode_c0 (l := l) (E := E) h𝔪0 hY0]
      exact h4

/-- `K(1 + log 𝔟)²𝔟^{−d/100} ≤ 𝔟^{−d/200}` for large `𝔟`. -/
theorem rowNode_small (K : ℝ) (hK : 0 ≤ K) : ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x →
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
private theorem rowNode_mesh {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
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
private theorem rowNode_powers {L K C₁ A₁ aρ : ℝ} (hL : 1 ≤ L) (hK : 0 < K) (hC₁ : 0 < C₁)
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

/-- With stage lengths at least `1` there are at most `t_{k_j} − t_{k_0}` stages before stage
`j`. -/
theorem rowNode_stages {n N : ℕ} (g : GridNodes n) (k : ℕ → ℕ) {L₀ : ℝ} (hL₀ : 1 ≤ L₀)
    (h : ∀ j < N, L₀ ≤ gridTime g (k (j + 1)) - gridTime g (k j) ∧
      gridTime g (k (j + 1)) - gridTime g (k j) ≤ 2 * L₀) :
    ∀ j ≤ N, (j : ℝ) ≤ gridTime g (k j) - gridTime g (k 0) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := (h j (by omega)).1
    have h2 := ih (by omega)
    push_cast
    linarith

/-- The steps of a good draw on a mesh `≤ L^{−4(A₁+a_ρ+40)}`: the step lies in both
correction balls and the Itô remainder is at most `L^{−3}` per unit time. -/
theorem rowNode_steps {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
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
  obtain ⟨hp1, hp2, hp3⟩ := rowNode_powers hL hK hC₁ hA₁ haρ h1 h2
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
  obtain ⟨h3, h4⟩ := rowNode_mesh g (1 / 𝔪) hγ hγ1 ω i hi hd hmesh hμ1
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

/-- The start event gives, at the first node of the first stage, the root of Proposition 7
[cl:out], the field bound and the two form bounds with `δ₀ = C_sY^{−.15}` against
`offConstInv` of the reference. -/
theorem rowNode_start {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ Ca Cs Bc : ℝ} {jmax : ℕ} {m : ℂ} (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hk0 : k 0 ≤ n)
    (hst : ω ∈ startEvent (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bc jmax m g (k 0)) :
    (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome ∧
      (∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).ν x - m / (m.im : ℂ)‖ ≤
        Cs * m.im ^ (-(0.15 : ℝ))) ∧
      LoewnerLe ((1 - Cs * m.im ^ (-(0.15 : ℝ))) •
          offConstInv (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g (k 0))))
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Lap ∧
      LoewnerLe (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Lap
        ((1 + Cs * m.im ^ (-(0.15 : ℝ))) •
          offConstInv (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g (k 0)))) := by
  have hmin : k 0 ≤ min (k 0) n := le_min le_rfl hk0
  have hst' : truncSpace (k 0) ω ∈
      ClGood' (l := l) (Ωs := truncΩ Ωs (k 0)) E 𝔪 𝔟 ρ Ca Cs Bc m (truncNodes g (k 0)) ∩
        startTests E 𝔪 𝔟 ρ jmax m (truncNodes g (k 0)) := hst
  have hLG := hst'.1.1.1 (k 0) hmin
  obtain ⟨hroot0, hbound, -, -, hlo, hhi, -⟩ := hLG
  dsimp only at hbound hlo hhi
  rw [trunc_root E (1 / 𝔪) ρ m g (k 0) ω (k 0) hmin] at hroot0
  rw [trunc_root E (1 / 𝔪) ρ m g (k 0) ω (k 0) hmin, trunc_X g (k 0) (1 / 𝔪) ω (k 0) hmin,
    trunc_time g (k 0) (k 0) hmin] at hbound hlo hhi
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
  refine ⟨hroot0, fun x => ?_, ?_, ?_⟩
  · have hop : ∀ M : Matrix (Site l) (Site l) ℂ, 0 ≤ opNorm M := fun M => by
      unfold opNorm
      exact Real.sInf_nonneg fun t ht => ht.1
    rw [hPre0]
    refine le_trans ?_ (le_trans (le_add_of_nonneg_right (hop _)) hbound)
    exact le_ciSup (f := fun x => ‖(clData E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
      ((rootPath E (1 / 𝔪) ρ m g ω (k 0)).getD 0)).ν x - m / (m.im : ℂ)‖)
      (Finite.bddAbove_range _) x
  · rw [hPre0]
    exact hlo
  · rw [hPre0]
    exact hhi


/-- The powers of `𝔟` and of `l²` that bound the single errors are at most `𝔟^{−d/100}`. -/
theorem rowNode_beta {𝔟 L : ℝ} (h𝔟 : 1 < 𝔟) (h𝔟L : 𝔟 ≤ L) :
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

/-! ### The data of a prefix of the `ℰ`-process -/

/-- The constant `C₁` of the telescoping along a run (`stageRun_tele`) for the powers `𝒬^j1`,
`j ≤ J`. -/
def rowNode_C₁ (J : ℕ) : ℝ := (stageRun_tele (4 / 3) (by norm_num) J).choose

/-- The exponent `A₁` of the telescoping along a run (`stageRun_tele`) for the powers `𝒬^j1`,
`j ≤ J`. -/
def rowNode_A₁ (J : ℕ) : ℝ := (stageRun_tele (4 / 3) (by norm_num) J).choose_spec.choose

/-- `C₁ ≥ 1` and `A₁ ≥ 0`. -/
theorem rowNode_CA (J : ℕ) : 1 ≤ rowNode_C₁ J ∧ 0 ≤ rowNode_A₁ J :=
  ⟨(stageRun_tele (4 / 3) (by norm_num) J).choose_spec.choose_spec.1,
    (stageRun_tele (4 / 3) (by norm_num) J).choose_spec.choose_spec.2.1⟩

/-- The pathwise data of the `ℰ`-process up to the join `j + 1` used by the row step of §14.1
(Proposition 8 [wa:prop]): the window facts, the first join at `s₀ = d log 𝔟`, the row tests of
the stages `r ≤ j`, the jumps at the joins `r ≤ j + 1`, and the steps of the good draws. -/
structure rowNode_Run (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs C₁ A₁ : ℝ) (jstar : ℕ)
    (m : ℂ) (g : GridNodes n) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs) (N j : ℕ) : Prop where
  /-- The facts of the window. -/
  env : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m
  /-- The corrections are symmetric. -/
  symm : ∀ j ω, (ℰ j ω).IsSymm
  /-- The joins increase. -/
  mono : StrictMono k
  /-- The last stage of the prefix is a stage of the division. -/
  jN : j < N
  /-- The last join is a node of the grid. -/
  kN : k N ≤ n
  /-- The first join is at `s₀ = d log 𝔟`. -/
  s0 : gridTime g (k 0) = dExp * Real.log 𝔟
  /-- The last join is at `60 log 𝔪`. -/
  sw : gridTime g (k N) = 60 * Real.log 𝔪
  /-- The root exists at the first join. -/
  root0 : (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome
  /-- The row tests of the stages of the prefix. -/
  tests : ∀ r ≤ j, StageTestOKE E 𝔪 𝔟 ρ m g ℰ k (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k)
    (rowObs' 𝔪 Bs 𝔟 m jstar) (rowObs' 𝔪 Bs 𝔟 m jstar) (𝔟 ^ (-(dExp / 200)))
    (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω r
  /-- The jumps at the joins of the prefix. -/
  jump : ∀ r ≤ j + 1, JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)
  /-- The steps of the good draws lie in the correction ball. -/
  stepB : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
    ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
      1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ
  /-- The steps of the good draws lie in the ball of the expansion, and its remainder is at most
  `(l²)^{−3}` per unit time. -/
  stepT : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
    ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
        (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * V ^ (-A₁) * ρ ∧
      C₁ * V ^ A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
        ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i)
  /-- `𝔟 ≤ l²`. -/
  bL : 𝔟 ≤ (l : ℝ) ^ 2
  /-- The number of stages is at most `60 log 𝔪`. -/
  NT : (N : ℝ) ≤ 60 * Real.log 𝔪

section Prefix

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs C₁ A₁ : ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {N j : ℕ}

/-- The path of the prefix up to the node `i'` of stage `s`: under the ordinary condition at the
nodes before `i'`, every run of a stage `r ≤ s` succeeds up to `i'`, the ordinary condition holds
along it, and the stopping index of the stage lies beyond `i'`. -/
theorem rowNode_runPath
    (H : rowNode_Run l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs C₁ A₁ jstar m g ℰ k ω N j)
    (s i' : ℕ) (hsj : s ≤ j + 1) (hlo : k s ≤ i') (hhi : i' ≤ k (s + 1))
    (hlast : s = j + 1 → i' = k s)
    (hOrd : ∀ i, k 0 ≤ i → i < i' →
      scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    i' ≤ n ∧ (∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪) ∧ ∀ r ≤ s,
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤ stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r :=
  rowNode_path H.env g ℰ k ω H.symm H.mono N j s i' H.jN H.kN H.sw H.root0
    (fun r hr => (H.tests r hr).1) H.jump H.stepB hsj hlo hhi hlast hOrd

/-- One node of the run of stage `r` with the ordinary condition: the change of a tracked
observable `X` (powers `𝒬^j1`, `j ≤ J`, and the column moment) is the drift plus the primitive
plus the second-order term of the node, up to `(l²)^{−3}` times the step of time. -/
theorem rowNode_node {J : ℕ}
    (H : rowNode_Run l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs (rowNode_C₁ J) (rowNode_A₁ J) jstar m g ℰ k
      ω N j)
    (r i : ℕ) (hri : k r ≤ i) (hir : i < k (r + 1)) (hin : i < n)
    (ht : gridTime g i ≤ 60 * Real.log 𝔪) (hord : stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)))
    (X : RespData l → Matrix (Site l) (Site l) ℂ) (hX : X ∈ baseObs (l := l) J) (a b : Site l) :
    ‖X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1)) a b -
        X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) a b -
        ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
          genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ X
            ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)) (gridX g (1 / 𝔪) i ω, gridTime g i) a b -
        gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d)) ω i (i + 1)
          a b -
        ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
              (fun _ d => X d) i) (gridX g (1 / 𝔪) i ω) a b *ᵥ
              fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i)
              (gridX g (1 / 𝔪) i ω) a b).trace)‖ ≤
      ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) := by
  obtain ⟨-, -, htele⟩ := (stageRun_tele (4 / 3) (by norm_num) J).choose_spec.choose_spec
  have h := H.env
  set γ := 1 / 𝔪 with hγdef
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := by linarith [h.hY8]
  obtain ⟨hstep, hrem⟩ := H.stepT i hin hdraw
  have hnode : ∀ i₁ ∈ Finset.Ico i (i + 1), (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i₁).isSome ∧
      (remVar γ (gridTime g i₁))⁻¹ ≤ V ∧
      IsPositiveRoot (respHam' (stageBaseE m.im ℰ ω (r + 1)) (gridX g γ i₁ ω)) E
        (remVar γ (gridTime g i₁)) ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i₁).getD 0) ∧
      InvBound (branchData' (stageBaseE m.im ℰ ω (r + 1)) (1 / γ) E γ
        (fun _ => (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i₁).getD 0)
        (gridX g γ i₁ ω, gridTime g i₁)) (4 / 3) ∧
      FieldCap (branchData' (stageBaseE m.im ℰ ω (r + 1)) (1 / γ) E γ
        (fun _ => (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i₁).getD 0)
        (gridX g γ i₁ ω, gridTime g i₁)) V ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
        f ⬝ᵥ ((baseData (stageBaseE m.im ℰ ω (r + 1)) E γ m.im (gridX g γ i₁ ω, gridTime g i₁)
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i₁).getD 0)).Lap *ᵥ f)) ∧
      gridTime g i₁ ≤ gridTime g (i₁ + 1) ∧
      ‖gridX g γ (i₁ + 1) ω - gridX g γ i₁ ω‖ + (gridTime g (i₁ + 1) - gridTime g i₁) <
        1 / rowNode_C₁ J * V ^ (-rowNode_A₁ J) * ρ := by
    intro i₁ hi₁
    have e : i₁ = i := by simpa using hi₁
    subst e
    obtain ⟨hβV, W, hW0, hW2, hgapW⟩ := h.hgap _ (stb_time_nonneg g i₁) ht
    obtain ⟨hsome, hroot, hinv, hcap, hlap, -⟩ := stageRun_ordNode E 𝔪 𝔟 ρ CP Bs C ϑ V W m g
      ℰ k ω r i₁ H.symm H.mono h𝔪0 hY h.h𝔟 hri hir h.hΔ h.hQ h.hcapV hW0 hW2 hgapW hord
    exact ⟨hsome, hβV, hroot, hinv, hcap, hlap, stb_time_mono g (Nat.le_succ i₁), hstep⟩
  have HT := htele l E 𝔪 𝔟 ρ V m g ℰ k ω r i (i + 1) H.symm hri (Nat.le_succ i) hin h𝔪0 hY
    h.hVγ h.hγV h.hVY h.hYV h.hlV h.hρ h.hρV hnode X hX a b
  have hfun : ∀ Z, baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E γ m.im ρ X
      ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i) =
      stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i Z := fun Z =>
    (stageObsFnE_eq_run E 𝔪 𝔟 ρ m g ℰ k H.mono ω r i hri hir X Z).symm
  have hprim : gridPrimitive g γ (fun i₁ Z => baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E
        γ m.im ρ X ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i₁).getD 0) (Z, gridTime g i₁)) ω i (i + 1) =
      gridPrimitive g γ (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d)) ω i (i + 1) := by
    unfold gridPrimitive
    refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
    have e : i₁ = i := by simpa using hi₁
    subst e
    simp only [hfun]
  dsimp only at HT
  rw [hprim, Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton] at HT
  have hF : (fun Z => baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E γ m.im ρ X
      ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i)) =
      stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i := funext hfun
  rw [hF] at HT
  exact HT.trans hrem

end Prefix

end Anderson2D.Stage
