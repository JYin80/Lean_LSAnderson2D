module

public import AndersonEdge.Stage.ScalarNode
public import AndersonEdge.Stage.ScalarBracket
public import AndersonEdge.Stage.StepTest
public import Anderson2D.PathWarm.TwScalarTests

/-!
# The tests of the scalar lines of the warm stage (§17.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm
open scoped Topology

noncomputable section

namespace AndersonEdge

/-- The test of the form at stage `j` (§17.3): on every unit time window ending at `r` the primitive
of `𝒦 = 𝓛⁻¹` lies between `∓tol` times the reference `U_r`. -/
def InvTestOKE {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop) (L₀ tol : ℝ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : Prop :=
  let b := k j + stageStop (OK ω) k j
  let F := stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j kObs
  ∀ e : ℕ, 1 ≤ e → e ≤ ⌈2 * L₀⌉₊ →
    let r := min (gridTime g (k j) + e) (gridTime g (k (j + 1)))
    ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ b →
      (∀ i ∈ Finset.Ico k₁ k₂, r - 1 ≤ gridTime g i ∧ gridTime g i ≤ r) →
      LoewnerLe ((gridPrimitive g γ F ω k₁ k₂).map Complex.re)
        (tol • stepTestBound_Uref E 𝔪 γ m r) ∧
      LoewnerLe (-(tol • stepTestBound_Uref E 𝔪 γ m r))
        ((gridPrimitive g γ F ω k₁ k₂).map Complex.re)

section

variable {l : ℕ} [NeZero l]

/-- The scalar tests of stage `j` (§17.3): the draws, the primitives of `diag ν` and `Q` at
tolerance `𝔟^{−dExp/100}`, the second-order sums of `diag ν`, `Q`, `𝒦` at tolerance `l^{−8}`, and
the normalized inverse test of the form, all stopped by the node condition. -/
def twScalarTests_family (E 𝔪 γ 𝔟 ρ CP C Δ Cp L₀ : ℝ) (m : ℂ) {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (k : ℕ → ℕ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | StageTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k (passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k)
      twScalarTests_obs (twScalarTests_obs ++ [kObs]) (𝔟 ^ (-(dExp / 100)))
      (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j ∧
    InvTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k (passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k) L₀
      (𝔟 ^ (-(dExp / 100))) ω j}

/-! ### The free reference of §17.3 -/

/-- `T₀` of a root state is `c_xP_{xz}`, so `𝓛` is symmetric and vanishes on constants. -/
private theorem scalarTests_lap {d : RespData l} (hd : RootState d) :
    d.Lapᵀ = d.Lap ∧ d.Lap * constProj = 0 := by
  obtain ⟨-, hrow, hrev, -, hc, -⟩ := field_markov d hd
  have hT : ∀ x z, d.T0 x z = d.mass x * d.P x z := fun x z => by
    have h0 := hd.2.1.ne'
    have h1 := (hc x).ne'
    have h2 := (hc z).ne'
    simp only [RespData.T0, RespData.P, RespData.D]
    field_simp
  have hTs : ∀ x z, d.T0 z x = d.T0 x z := fun x z => by rw [hT, hT, hrev x z]
  have hTr : ∀ x, ∑ z, d.T0 x z = d.mass x := fun x => by
    simp only [hT, ← Finset.mul_sum, hrow, mul_one]
  refine ⟨?_, ?_⟩
  · ext x z
    by_cases h : x = z
    · rw [h, transpose_apply]
    · simp [RespData.Lap, hTs x z, h, Ne.symm h]
  · ext x z
    simp only [Matrix.mul_apply, constProj, of_apply, ← Finset.sum_mul, Matrix.zero_apply,
      RespData.Lap, Matrix.sub_apply, Finset.sum_sub_distrib, diagonal_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, hTr, sub_self, zero_mul]

/-- At a free root and `r ≥ 0` the reference `U_r` is symmetric, nonnegative, vanishes on
constants and is invertible off the constants. -/
private theorem scalarTests_Uref_facts {E 𝔪 γ : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hm : FreeRoot l E γ m) {r : ℝ} (hr : 0 ≤ r) :
    (stepTestBound_Uref (l := l) E 𝔪 γ m r)ᵀ = stepTestBound_Uref E 𝔪 γ m r ∧
      LoewnerLe 0 (stepTestBound_Uref (l := l) E 𝔪 γ m r) ∧
      stepTestBound_Uref (l := l) E 𝔪 γ m r * constProj = 0 ∧
      IsUnit (stepTestBound_Uref (l := l) E 𝔪 γ m r + constProj).det := by
  have hY : 0 < m.im := edgeDefs_root_im hγ hm
  have hRS : RootState (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)) :=
    edgeNode_rootState h𝔪 hγ hY _ _ (edgeDefs_margin_zero (cg := 1) h𝔪 hγ hγ1 hm)
  obtain ⟨hLT, hLP⟩ := scalarTests_lap hRS
  have hK0 := (edgeDefs_lap_zero (l := l) (E := E) h𝔪 hγ hγ1 hm).2.2
  have hc₀ : 0 < (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).β /
      (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).m := by
    rw [tw_scalar_c0 h𝔪 hγ hY]
    unfold symScale
    positivity
  set L := (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).Lap with hL
  have hK0' : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (offConstInv L *ᵥ f) := fun f => by
    have h := hK0 f
    rwa [zero_mulVec, dotProduct_zero] at h
  obtain ⟨hPP, hPT, hoP, hPo, hoo, hoT⟩ := stb_proj (l := l)
  have hdetL : IsUnit (L + constProj).det := by
    by_contra h
    have e : offConstInv L = -constProj := by
      rw [offConstInv, nonsing_inv_apply_not_isUnit _ h, zero_sub]
    have h1 := hK0' (fun _ => 1)
    have h2 : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
    rw [e, neg_mulVec, dotProduct_neg] at h1
    have h3 : (fun _ : Site l => (1 : ℝ)) ⬝ᵥ (constProj *ᵥ fun _ => 1) =
        Fintype.card (Site l) := by
      simp only [dotProduct, mulVec, constProj, of_apply, mul_one, one_mul, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      field_simp
    linarith
  obtain ⟨hKP, hLK, -, hKT⟩ := stb_K hLT hLP hdetL
  set t := ((clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).β /
    (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).m)⁻¹ * (Real.exp r - 1) with htdef
  have ht : 0 ≤ t := mul_nonneg (inv_nonneg.2 hc₀.le) (sub_nonneg.2 (Real.one_le_exp hr))
  have hU : stepTestBound_Uref (l := l) E 𝔪 γ m r = offConstInv L + t • offConst := by
    simp only [stepTestBound_Uref, refU, ← hL, ← htdef]
  have hform : ∀ f : Site l → ℝ, f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 γ m r *ᵥ f) =
      f ⬝ᵥ (offConstInv L *ᵥ f) + t * (f ⬝ᵥ (offConst *ᵥ f)) := fun f => by
    rw [hU, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hT : (stepTestBound_Uref (l := l) E 𝔪 γ m r)ᵀ = stepTestBound_Uref E 𝔪 γ m r := by
    rw [hU, transpose_add, transpose_smul, hKT, hoT]
  have hP : stepTestBound_Uref (l := l) E 𝔪 γ m r * constProj = 0 := by
    rw [hU, Matrix.add_mul, hKP, Matrix.smul_mul, hoP, smul_zero, add_zero]
  refine ⟨hT, fun f => ?_, hP, ?_⟩
  · rw [zero_mulVec, dotProduct_zero, hform]
    exact add_nonneg (hK0' f) (mul_nonneg ht (stb_off_form f).1)
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨g, hg, hg0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : g ⬝ᵥ ((stepTestBound_Uref (l := l) E 𝔪 γ m r + constProj) *ᵥ g) = 0 := by
    rw [hg0, dotProduct_zero]
  have h2 : g ⬝ᵥ (constProj *ᵥ g) = (constProj *ᵥ g) ⬝ᵥ (constProj *ᵥ g) := by
    have h := stb_dot_conj constProj 1 g
    rwa [hPT, Matrix.mul_one, hPP, one_mulVec] at h
  have h4 : 0 ≤ (constProj *ᵥ g) ⬝ᵥ (constProj *ᵥ g) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [add_mulVec, dotProduct_add, hform, h2] at h1
  have h5 := hK0' g
  have h6 := mul_nonneg ht (stb_off_form g).1
  have hPg : constProj *ᵥ g = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have hKg : g ⬝ᵥ (offConstInv L *ᵥ g) = 0 := by linarith
  have hpsd : (offConstInv L).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x => by rw [star_trivial]; exact hK0' x⟩
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hKT]
  have hKg0 : offConstInv L *ᵥ g = 0 :=
    (hpsd.dotProduct_mulVec_zero_iff (x := g)).1 (by rwa [star_trivial])
  have h7 : offConst *ᵥ g = 0 := by
    rw [← hLK, ← mulVec_mulVec, hKg0, mulVec_zero]
  refine hg ?_
  rw [offConst, sub_mulVec, one_mulVec, hPg, sub_zero] at h7
  exact h7

/-! ### The bracket at a node -/

/-- The bracket of the form (§17.3, (17.7) [eq:W7]) at a state of a branch: for `r ≥ s`,
`∑_y(𝒦N_y𝒦)U_r⁻¹(𝒦N_y𝒦) ≼ D(ε^{2/3}+ε+𝔪^{−1/2})U_r`, `𝒦 = 𝓛⁻¹`. -/
private theorem scalarTests_form {E 𝔪 γ D a : ℝ} {m : ℂ} (h𝔪 : 1 ≤ 𝔪) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hm : FreeRoot l E γ m)
    (hInv : ∀ (H0 : Matrix (Site l) (Site l) ℂ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (Z : Site l → ℝ) (s : ℝ), 0 ≤ s →
      let p : (Site l → ℝ) × ℝ := (Z, s + Real.log (1 / (𝔪 * γ)))
      BranchState' H0 E (1 / 𝔪) m.im a (4 / 3) 𝔪 ν U p →
      let d := Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p
      let d0 := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
      let c₀ := d0.β / d0.m
      let ε := d.J 0 / d.m
      let Kd := offConstInv d.Lap
      let Nr : Site l → Matrix (Site l) (Site l) ℝ := fun j =>
        (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p j).map Complex.re
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) →
      LoewnerLe ((1 / 2 : ℝ) • refU d0.Lap c₀ s) Kd → LoewnerLe Kd ((2 : ℝ) • refU d0.Lap c₀ s) →
      ∀ r : ℝ, s ≤ r → LoewnerLe (Kd * refL d0.Lap c₀ r * Kd) ((2 : ℝ) • Kd) →
        LoewnerLe (∑ j, (Kd * Nr j * Kd) * refL d0.Lap c₀ r * (Kd * Nr j * Kd))
          ((D * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) • refU d0.Lap c₀ r))
    {H0 : Matrix (Site l) (Site l) ℂ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {Z : Site l → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hst : BranchState' H0 E (1 / 𝔪) m.im a (4 / 3) 𝔪 ν U (Z, s + Real.log (1 / (𝔪 * γ))))
    {d : RespData l}
    (hbd : Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν (Z, s + Real.log (1 / (𝔪 * γ))) = d)
    (hy : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4)
    (hdet : IsUnit (d.Lap + constProj).det)
    (hK0 : LoewnerLe 0 (offConstInv d.Lap))
    (hKlo : LoewnerLe ((1 / 2 : ℝ) • stepTestBound_Uref E 𝔪 γ m s) (offConstInv d.Lap))
    (hKhi : LoewnerLe (offConstInv d.Lap) ((2 : ℝ) • stepTestBound_Uref E 𝔪 γ m s))
    {r : ℝ} (hr : s ≤ r) :
    let p : (Site l → ℝ) × ℝ := (Z, s + Real.log (1 / (𝔪 * γ)))
    let Kd := offConstInv d.Lap
    let Nr : Site l → Matrix (Site l) (Site l) ℝ := fun y =>
      (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p y).map Complex.re
    LoewnerLe (∑ y, (Kd * Nr y * Kd) * offConstInv (stepTestBound_Uref E 𝔪 γ m r) *
        (Kd * Nr y * Kd))
      ((D * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m + 𝔪 ^ (-(1 / 2 : ℝ)))) •
        stepTestBound_Uref E 𝔪 γ m r) := by
  intro p Kd Nr
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := edgeDefs_root_im hγ hm
  obtain ⟨hUT, -, hUP, hUdet⟩ :=
    scalarTests_Uref_facts (l := l) (E := E) h𝔪0 hγ hγ1 hm (hs.trans hr)
  have hRS : RealSym H0 := hst.1
  have hbranch : IsBranch' H0 E (1 / 𝔪) ν U := hst.2.2.2.2.1
  have hpU : (Z, s + Real.log (1 / (𝔪 * γ))) ∈ U := hst.2.2.2.2.2.1
  obtain ⟨hLT, hLP⟩ := stb_lap (Y := m.im) hRS (one_div_pos.2 h𝔪0) hY hbranch hpU
  rw [hbd] at hLT hLP
  obtain ⟨hKP, -, -, hKT⟩ := stb_K hLT hLP hdet
  have hK2r : LoewnerLe (offConstInv d.Lap) ((2 : ℝ) • stepTestBound_Uref E 𝔪 γ m r) := fun f => by
    have h1 := hKhi f
    have h2 := tw_scalar_U_mono (l := l) (E := E) h𝔪0 hγ hY hr f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have hsand := loewner_sandwich (by norm_num) hKT hUT hK0 hKP hUP hUdet hK2r
  have hI := hInv H0 ν U Z s hs hst
  dsimp only at hI
  rw [hbd] at hI
  have hy2 : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := fun x => by
    constructor <;> linarith [(hy x).1, (hy x).2]
  simp only [stepTestBound_Uref] at hKlo hKhi hsand ⊢
  exact hI hy2 hKlo hKhi r hr hsand

/-! ### The tests at a node -/

section Node

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

set_option maxHeartbeats 1000000 in
-- the field, the normalized inverse and their caps share the node context
/-- At a node before the stop, for the one-cell family of a symmetric `ℰ`: `diag ν` and `Q` have
the bracket `v_i∑_y‖∂_yF w‖² ≤ θΔs_i‖w‖²` and its adjoint form, `θ = 2C_θ𝔟^{−dExp/18}`;
`diag ν`, `Q`, `𝒦` are `C²` in the potential with Hessian entries at most
`128T³ + C_kV⁶K₁³(8V³)⁴`, `K₁ = 65600V²T⁶`, `T = (C_d + 16)V^{A+2}`, `V = l²`; and
`∂_y𝒦 = R_y` is real symmetric, vanishes on constants and has the normalized bracket of
§17.3, (17.7) [eq:W7]. -/
private theorem scalarTests_node {Cd A Can CW Ck D Cθ : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A) (hCan0 : 0 < Can)
    {E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V CP C Cp : ℝ} {m : ℂ} (h : Tw_ScalarEnv l E 𝔪 γ 𝔟 ρ Δ cg Cg B₀ V m)
    (hCan : stepTestBound_Analytic Can (1 * (2 * B₀ + 64)))
    (hCW : stepTestBound_Loc CW (1 * (2 * B₀ + 64)))
    (hCk : BaseExpand_Kcap l Ck) (hCk0 : 0 < Ck)
    (hInv : ∀ (H0 : Matrix (Site l) (Site l) ℂ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (Z : Site l → ℝ) (s : ℝ), 0 ≤ s →
      let p : (Site l → ℝ) × ℝ := (Z, s + Real.log (1 / (𝔪 * γ)))
      BranchState' H0 E (1 / 𝔪) m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p →
      let d := Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p
      let d0 := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
      let c₀ := d0.β / d0.m
      let ε := d.J 0 / d.m
      let Kd := offConstInv d.Lap
      let Nr : Site l → Matrix (Site l) (Site l) ℝ := fun j =>
        (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p j).map Complex.re
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) →
      LoewnerLe ((1 / 2 : ℝ) • refU d0.Lap c₀ s) Kd → LoewnerLe Kd ((2 : ℝ) • refU d0.Lap c₀ s) →
      ∀ r : ℝ, s ≤ r → LoewnerLe (Kd * refL d0.Lap c₀ r * Kd) ((2 : ℝ) • Kd) →
        LoewnerLe (∑ j, (Kd * Nr j * Kd) * refL d0.Lap c₀ r * (Kd * Nr j * Kd))
          ((D * (ε ^ (2 / 3 : ℝ) + ε + 𝔪 ^ (-(1 / 2 : ℝ)))) • refU d0.Lap c₀ r))
    (hD : 0 < D) (hCθ : Can ≤ Cθ ∧ 4 * CW ≤ Cθ ∧ 3 * D ≤ 2 * Cθ)
    (hCp : 1 ≤ Cp) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (j i : ℕ) (hji : k j ≤ i) (hij : i < k (j + 1)) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hord : passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i) :
    (∀ X ∈ twScalarTests_obs (l := l), ∀ w : Site l → ℂ,
      g.stepVarN γ i *
          ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i y *ᵥ w) p‖ ^ 2 ≤
        Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
          ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN γ i *
          ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
        Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
          ∑ p, ‖w p‖ ^ 2) ∧
    (∀ X ∈ twScalarTests_obs (l := l) ++ [kObs], ∀ a a' : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a a')
        (gridX g γ i ω) ∧
      ∀ y y' : Site l, ‖stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i)
          (gridX g γ i ω) a a' y y'‖ ≤
        128 * ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ^ 3 + Ck * ((l : ℝ) ^ 2) ^ 6 *
          (65600 * ((l : ℝ) ^ 2) ^ 2 * ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ^ 6) ^ 3 *
          (8 * ((l : ℝ) ^ 2) ^ 3) ^ 4) ∧
    ∃ R : Site l → Matrix (Site l) (Site l) ℝ,
      (∀ y, stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j kObs i y =
        (R y).map Complex.ofReal) ∧
      (∀ y, (R y)ᵀ = R y) ∧ (∀ y, R y * constProj = 0) ∧
      ∀ r, gridTime g i ≤ r → r ≤ gridTime g i + 1 → ∀ S W : Matrix (Site l) (Site l) ℝ,
        Sᵀ = S → Wᵀ = W → S * S = stepTestBound_Uref E 𝔪 γ m r → S * W = offConst →
        W * W = offConstInv (stepTestBound_Uref E 𝔪 γ m r) →
        LoewnerLe (g.stepVarN γ i • ∑ y, (W * R y * W) * (W * R y * W))
          ((Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i)) •
            offConst) := by
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hY := h.hY0
  have hγ := h.hγ
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le h𝔪1).trans h.hγ𝔪
  have hγ' : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hs0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  have hV𝔪 : 𝔪 ≤ (l : ℝ) ^ 2 := by
    refine (le_self_pow₀ h𝔪1 (show (63 : ℕ) ≠ 0 by norm_num)).trans (h.hside.trans ?_)
    exact mul_le_of_le_one_left (sq_nonneg _) hγ1
  obtain ⟨-, hPt, hst, hbd, -, hP, -, -, hy, hε1, hε0, -, hdetp, hent4, hK0, hKlo, hKhi⟩ :=
    AndersonEdge.tw_scalar_node hCd hA hbr h hCp g ℰ k ω hs hk j i hji hij ht hord
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  set H0 := stageBaseE m.im ℰ ω (j + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).getD 0 with hν₀
  set s := gridTime g i + Real.log (1 / (𝔪 * γ)) with hsdef
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, s) with hp
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set U := stepTestBound_U ((l : ℝ) ^ 2) ρ p with hU
  set d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i with hd
  set V₀ : ℝ := (l : ℝ) ^ 2 with hV₀
  set T := (Cd + 16) * V₀ ^ (A + 2) with hT
  have hobs : ∀ (O : RespData l → Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ),
      stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ e => O e) i Z =
        O (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν (Z, s)) := by
    intro O Z
    rw [stageObsFn_eq_E, hcorr,
      stageObsFnE_eq_run E 𝔪 γ 𝔟 ρ m g ℰ k hk ω j i hji hij O Z h𝔪0 hγ]
    simp only [Anderson2D.Stage.baseObsFn, Anderson2D.Stage.baseBranch, hν, stepTestBound_nu,
      ← hH0, ← hν₀, ← hsdef]
  have hRS : RealSym H0 := hPt.realSym
  have hbranch : IsBranch' H0 E (1 / 𝔪) ν U := hst.2.2.2.2.1
  have hpU : p ∈ U := hst.2.2.2.2.2.1
  have hT1 := hP.one_le_T
  have hV1 := hP.one_le
  have hVT : V₀ ≤ T := (le_self_pow₀ hV1 two_ne_zero).trans hP.sq_le
  have hy2 : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := fun x => by
    constructor <;> linarith [(hy x).1, (hy x).2]
  have hb18 : 0 ≤ 𝔟 ^ (-(dExp / 18)) := Real.rpow_nonneg h𝔟0.le _
  have hθ := tw_scalar_eps h.h𝔟 hε0 hε1
  have hε2 : d.J 0 / d.m ≤ 2 * 𝔟 ^ (-(dExp / 18)) := by
    have := Real.rpow_nonneg hε0 (2 / 3 : ℝ)
    linarith
  have hCθ0 : 0 ≤ Cθ := by linarith [hCθ.1]
  have hθ0 : 0 ≤ Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := by positivity
  have hβ : 0 < remVar (1 / 𝔪) s := mul_pos hγ' (Real.exp_pos _)
  have hsq : 0 < Real.sqrt (remVar (1 / 𝔪) s) := Real.sqrt_pos.2 hβ
  have hsqc : ((Real.sqrt (remVar (1 / 𝔪) s) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hsq.ne'
  have hrv : remVar γ (gridTime g i) = remVar (1 / 𝔪) s :=
    (remVar_shift h𝔪0 hγ h.hγ𝔪 (gridTime g i)).2
  have hv : 0 ≤ g.stepVarN γ i ∧
      g.stepVarN γ i ≤ remVar (1 / 𝔪) s * (gridTime g (i + 1) - gridTime g i) := by
    rw [← hrv]
    exact stb_stepVar g hγ.le i
  have hΔs : 0 ≤ gridTime g (i + 1) - gridTime g i :=
    sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hUo : IsOpen U := hbranch.1
  have hw0 : ∀ w : Site l → ℂ, 0 ≤ ∑ p, ‖w p‖ ^ 2 := fun w =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hHbig : 0 ≤ Ck * V₀ ^ 6 * (65600 * V₀ ^ 2 * T ^ 6) ^ 3 * (8 * V₀ ^ 3) ^ 4 := by
    have : 0 ≤ V₀ := by linarith
    positivity
  have hγY : 1 / 𝔪 * m.im ≤ V₀ ^ 2 := by
    have h1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; linarith
    have h2 : m.im ≤ V₀ := h.hYm.trans hV𝔪
    calc 1 / 𝔪 * m.im ≤ 1 * V₀ := mul_le_mul h1 h2 hY.le zero_le_one
      _ ≤ V₀ ^ 2 := by rw [one_mul]; exact le_self_pow₀ hV1 two_ne_zero
  -- a function of the state with caps is `C²` at the node with a bounded Hessian
  have hreg : ∀ (O : RespData l → Matrix (Site l) (Site l) ℂ) (a b : Site l)
      (G : (Site l → ℝ) × ℝ → ℂ) (W : Set ((Site l → ℝ) × ℝ)) (K : ℝ), IsOpen W → p ∈ W →
      ContDiffOn ℝ 3 G W → ‖iteratedFDeriv ℝ 2 G p‖ ≤ K →
      (∀ Z, O (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν (Z, s)) a b = G (Z, s)) →
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ e => O e) i Z a b)
          (gridX g γ i ω) ∧
        ∀ y y' : Site l, ‖stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ e => O e) i)
          (gridX g γ i ω) a b y y'‖ ≤ K := by
    intro O a b G W K hWo hpW hG hK hX
    have e : (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ e => O e) i Z a b) =
        fun Z => G (Z, s) := funext fun Z => by rw [hobs O Z, hX Z]
    refine ⟨?_, fun y y' => ?_⟩
    · rw [e]
      exact ((hG.contDiffAt (hWo.mem_nhds hpW)).comp (f := fun Z => (Z, s)) (gridX g γ i ω)
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
    · simp only [stageHess, of_apply, e]
      exact (stb_quad_le hWo hG hpW y y').trans hK
  -- the field
  set Xf : RespData l → RespData l → Matrix (Site l) (Site l) ℂ :=
    fun _ d => diagonal d.ν with hXf
  have hfield : ∀ a b Z, (diagonal (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν (Z, s)).ν) a b =
      if a = b then ν (Z, s) a * ((m.im⁻¹ : ℝ) : ℂ) else 0 := by
    intro a b Z
    simp only [diagonal_apply]
    split_ifs with hab
    · simp only [Anderson2D.Stage.baseBranch, Anderson2D.Stage.baseData]
      push_cast
      rw [div_eq_mul_inv]
    · rfl
  have hνy : ∀ a, (ν p a).im = m.im * d.y a := fun a => by
    rw [← hbd]
    simp only [Anderson2D.Stage.baseBranch, Anderson2D.Stage.baseData, RespData.y,
      Complex.div_ofReal_im]
    field_simp
  have hDf : ∀ y, stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j Xf i y =
      diagonal fun a => ((d.y a : ℝ) : ℂ) *
        (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p).u y a /
        ((Real.sqrt (remVar (1 / 𝔪) s) : ℝ) : ℂ) := by
    intro y
    ext a b
    simp only [stepTestBound_D, of_apply]
    have e : (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j Xf i Z a b) =
        fun Z => if a = b then ν (Z, s) a * ((m.im⁻¹ : ℝ) : ℂ) else 0 :=
      funext fun Z => by rw [hXf, hobs (fun e => diagonal e.ν) Z, hfield a b Z]
    rw [e]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, diagonal_apply_eq]
      have hdiff : DifferentiableAt ℝ (fun Z => ν (Z, s) a) (gridX g γ i ω) := by
        have h1 : DifferentiableAt ℝ (fun q => ν q a) p :=
          ((hP.cap_nu a).2.1.contDiffAt (hP.isOpen.mem_nhds hpU)).differentiableAt
            (by norm_num)
        exact h1.comp (f := fun Z => (Z, s)) (gridX g γ i ω)
          (differentiableAt_id.prodMk (differentiableAt_const _))
      rw [fderiv_mul_const hdiff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hco := (baseBranch_coeff hst y a).1
      simp only [noiseCoef] at hco
      have hD' : fderiv ℝ (fun Z => ν (Z, s) a) (gridX g γ i ω) (Pi.single y 1) =
          (((ν p a).im : ℝ) : ℂ) * (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p).u y a /
            ((Real.sqrt (remVar (1 / 𝔪) s) : ℝ) : ℂ) := by
        rw [eq_div_iff hsqc, mul_comm]
        exact hco
      rw [hD', hνy a]
      have hYc : (m.im : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
      push_cast
      field_simp
    · simp [hab]
  -- the normalized inverse at the node
  obtain ⟨hLT, hLP⟩ := stb_lap (Y := m.im) hRS hγ' hY hbranch hpU
  rw [← hbd] at hdetp hent4
  obtain ⟨W, hWo, hpW, hWU, -, hKc⟩ := stb_K_node hP hγ' hY hγY hpU hCk stb_card hdetp hent4
  have hnoiseK := fun y => stb_K_noise
    (F := fun q => (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν q).Lap)
    hγ' hWo hpW (fun a b => ((be_cap_lap hP hγ' hY hγY a b).2.1.mono hWU).of_le (by norm_num))
    (fun q hq => (stb_lap hRS hγ' hY hbranch (hWU hq)).1)
    (fun q hq => (stb_lap hRS hγ' hY hbranch (hWU hq)).2) hdetp y
  set Kd := offConstInv (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p).Lap with hKd
  set Nr : Site l → Matrix (Site l) (Site l) ℝ := fun y =>
    (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p y).map Complex.re with hNr
  set R : Site l → Matrix (Site l) (Site l) ℝ := fun y =>
    (-(Real.sqrt (remVar (1 / 𝔪) s))⁻¹) • (Kd * Nr y * Kd) with hR
  have hDK : ∀ y, stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j kObs i y =
      (R y).map Complex.ofReal := by
    intro y
    have h1 : noiseM (1 / 𝔪) (fun q => (offConstInv
          (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν q).Lap).map fun x => (x : ℂ)) p y =
        ((Real.sqrt (remVar (1 / 𝔪) s) : ℝ) : ℂ) •
          stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j kObs i y := by
      ext a b
      have e : (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j kObs i Z a b) =
          fun Z => ((offConstInv (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν (Z, s)).Lap).map
            fun x => (x : ℂ)) a b := funext fun Z => by
        rw [show (kObs : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) =
          fun _ e => (offConstInv e.Lap).map fun r => (r : ℂ) from rfl,
          hobs (fun e => (offConstInv e.Lap).map fun r => (r : ℂ)) Z]
      simp only [noiseM, noiseCoef, stepTestBound_D, of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [e]
    have h2 := (hnoiseK y).1
    rw [h1] at h2
    exact smul_right_injective _ hsqc h2
  refine ⟨?_, ?_, R, hDK, fun y => ?_, fun y => ?_, ?_⟩
  · -- the brackets of `diag ν` and `Q`
    intro X hX w
    simp only [twScalarTests_obs, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · change g.stepVarN γ i *
          ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j Xf i y *ᵥ w) p‖ ^ 2 ≤ _ ∧
        g.stepVarN γ i *
          ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j Xf i y)ᴴ *ᵥ w) p‖ ^ 2 ≤ _
      simp only [hDf, diagonal_conjTranspose]
      have hrow := hCW l H0 E (1 / 𝔪) m.im 𝔪 ν U p hst
      have hK : 4 * (CW * (d.J 0 / d.m)) ≤ Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := by
        rw [← mul_assoc]
        exact mul_le_mul hCθ.2.1 hε2 hε0 hCθ0
      have hDn : ∀ (D : Site l → Site l → ℂ), (∀ y a, ‖D y a‖ ^ 2 =
          d.y a ^ 2 * (‖(Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p).u y a‖ ^ 2 /
            remVar (1 / 𝔪) s)) →
          ∀ a, remVar (1 / 𝔪) s * ∑ y, ‖D y a‖ ^ 2 ≤ 4 * (CW * (d.J 0 / d.m)) := by
        intro D hDn a
        have h1 := hrow a
        rw [hbd] at h1
        simp only [hDn]
        rw [← Finset.mul_sum, ← Finset.sum_div, mul_left_comm, mul_div_cancel₀ _ hβ.ne']
        have h4 : d.y a ^ 2 ≤ 4 := by nlinarith [(hy2 a).1, (hy2 a).2]
        rw [hbd]
        exact mul_le_mul h4 h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      have hn1 : ∀ y a, ‖((d.y a : ℝ) : ℂ) *
          (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p).u y a /
          ((Real.sqrt (remVar (1 / 𝔪) s) : ℝ) : ℂ)‖ ^ 2 =
          d.y a ^ 2 * (‖(Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p).u y a‖ ^ 2 /
            remVar (1 / 𝔪) s) := by
        intro y a
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hsq.le,
          div_pow, Real.sq_sqrt hβ.le, mul_pow, Real.norm_eq_abs, sq_abs, mul_div_assoc]
      refine ⟨(stb_diagBracket _ hv.2 hΔs (hDn _ hn1) w).trans ?_,
        (stb_diagBracket _ hv.2 hΔs (hDn _ fun y a => (by
          rw [Pi.star_apply, norm_star, hn1])) w).trans ?_⟩ <;>
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hΔs) (hw0 w)
    · have hAn := hCan l H0 E (1 / 𝔪) m.im 𝔪 ν U p hst _ (Or.inl rfl)
      rw [hbd] at hAn
      have hnoise : ∀ y, noiseM (1 / 𝔪) (fun p' => analyticQ
          (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p').G
          (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν p').β) p y =
          ((Real.sqrt (remVar (1 / 𝔪) s) : ℝ) : ℂ) •
            stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
              (fun _ d => analyticQ d.G d.β) i y := by
        intro y
        ext a b
        have e : (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
              (fun _ d => analyticQ d.G d.β) i Z a b) =
            fun Z => analyticQ (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν (Z, s)).G
              (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im ν (Z, s)).β a b :=
          funext fun Z => by rw [hobs (fun e => analyticQ e.G e.β) Z]
        simp only [noiseM, noiseCoef, stepTestBound_D, of_apply, Matrix.smul_apply, smul_eq_mul]
        rw [e]
      have hCθ' : Can * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) ≤
          Cθ * (2 * 𝔟 ^ (-(dExp / 18))) :=
        mul_le_mul hCθ.1 hθ (add_nonneg (Real.rpow_nonneg hε0 _) hε0) hCθ0
      have hCθ1 : 0 ≤ Can * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) :=
        mul_nonneg hCan0.le (add_nonneg (Real.rpow_nonneg hε0 _) hε0)
      refine ⟨(stb_br _ hβ hv.2 hΔs hCθ1 ?_ w).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCθ' hΔs) (hw0 w)),
        (stb_br' _ hβ hv.2 hΔs hCθ1 ?_ w).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCθ' hΔs) (hw0 w))⟩
      · simp only [← hnoise]
        exact hAn.2.1
      · simp only [← hnoise]
        exact hAn.2.2
  · -- the regularity and the Hessians
    intro X hX a a'
    have hT3 : 0 ≤ 128 * T ^ 3 := by positivity
    simp only [twScalarTests_obs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · have hYi : ‖((m.im⁻¹ : ℝ) : ℂ)‖ ≤ 3 * V₀ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hY)]
        have h1 := (hP.field p hpU a).2
        rw [hνy a] at h1
        rw [inv_le_comm₀ hY (by positivity)]
        have h3 : (2 * V₀)⁻¹ = 1 / 2 * V₀⁻¹ := by rw [mul_inv]; norm_num
        have h6 : (3 * V₀)⁻¹ = 1 / 3 * V₀⁻¹ := by rw [mul_inv]; norm_num
        have h4 := (hy a).2
        have h5 : 0 < V₀⁻¹ := by positivity
        rw [h3] at h1
        rw [h6]
        nlinarith
      have hcap : branchStep_cap U (fun q => if a = a' then ν q a * ((m.im⁻¹ : ℝ) : ℂ) else 0)
          (24 * V₀ * T) := by
        by_cases hab : a = a'
        · simp only [hab, ite_true]
          exact be_cap_mono (be_cap_mul hP.isOpen (hP.cap_nu a') (be_cap_const (U := U) hYi))
            (le_of_eq (by ring))
        · simp only [hab, ite_false]
          exact be_cap_const (by rw [norm_zero]; positivity)
      refine hreg (fun e => diagonal e.ν) a a' _ U _ hUo hpU hcap.2.1
        ((hcap.2.2 p hpU 2 (by norm_num)).trans ?_) (hfield a a')
      have h1 : V₀ * T ≤ T * T := mul_le_mul_of_nonneg_right hVT (by linarith)
      have h2 : T * T ≤ T ^ 3 := by nlinarith
      linarith
    · have h1 := be_obs_Q hP hY a a'
      refine hreg (fun e => analyticQ e.G e.β) a a' _ U _ hUo hpU h1.2.1
        ((h1.2.2 p hpU 2 (by norm_num)).trans ?_) fun Z => rfl
      have : 0 ≤ T ^ 3 := by positivity
      linarith
    · refine hreg (fun e => (offConstInv e.Lap).map fun r => (r : ℂ)) a a' _ W _ hWo hpW
        (hKc a a').1 (((hKc a a').2 p hpW 2 (by simp)).trans ?_) fun Z => rfl
      linarith
  · simp only [hR, transpose_smul]
    exact congrArg _ (hnoiseK y).2.1
  · simp only [hR, Matrix.smul_mul]
    have h1 : Kd * Nr y * Kd * constProj = 0 := (hnoiseK y).2.2
    rw [h1, smul_zero]
  · -- the normalized bracket of `𝒦`
    intro r hr1 hr2 S W' hST hWT hSS hSW hWW
    have hM := scalarTests_form h𝔪1 hγ hγ1 h.hm hInv hs0 hst hbd hy (by rw [← hbd]; exact hdetp)
      hK0 hKlo hKhi (r := r) hr1
    dsimp only at hM
    have hm12 : 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 𝔟 ^ (-(dExp / 18)) := by
      calc 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 𝔪 ^ (2 * (-(dExp / 18))) :=
            Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num [dExp])
        _ = (𝔪 ^ (2 : ℝ)) ^ (-(dExp / 18)) := Real.rpow_mul h𝔪0.le _ _
        _ ≤ 𝔟 ^ (-(dExp / 18)) := Real.rpow_le_rpow_of_nonpos h𝔟0
            (by rw [Real.rpow_two]; exact h.h𝔟𝔪) (by norm_num [dExp])
    have hc : D * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m + 𝔪 ^ (-(1 / 2 : ℝ))) ≤
        Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := by
      calc D * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m + 𝔪 ^ (-(1 / 2 : ℝ))) ≤
          D * (3 * 𝔟 ^ (-(dExp / 18))) := mul_le_mul_of_nonneg_left (by linarith) hD.le
        _ = (3 * D) * 𝔟 ^ (-(dExp / 18)) := by ring
        _ ≤ (2 * Cθ) * 𝔟 ^ (-(dExp / 18)) := mul_le_mul_of_nonneg_right hCθ.2.2 hb18
        _ = Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := by ring
    rw [← hbd] at hM
    rw [← hbd] at hc
    exact stb_K_bracket (Kd := Kd) (Nr := Nr) (Ur := stepTestBound_Uref E 𝔪 γ m r) hβ hST hWT hSS
      hSW hWW hM hv.1 hv.2 hc hθ0

/-! ### The corrections enter the tests causally -/

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The last join of a node of stage `j` is `j`. -/
private theorem scalarTests_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base Hamiltonian at join `j` reads the corrections at joins `< j` only. -/
private theorem scalarTests_base_congr (Y : ℝ)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE Y ℰ ω j = stageBaseE Y ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => hE j' (Finset.mem_range.1 hj')]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root after the jump at join `j` reads the corrections at joins `≤ j` only. -/
private theorem scalarTests_post_congr (E 𝔪 γ 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ))
    (hE : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stagePostE E 𝔪 γ 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 γ 𝔟 m g ℰ' k ω j ν := by
  have hB := scalarTests_base_congr m.im ℰ ℰ' ω j fun j' hj' => hE j' hj'.le
  have hP : stagePreOfE E 𝔪 γ m g ℰ k ω j ν = stagePreOfE E 𝔪 γ m g ℰ' k ω j ν := by
    simp only [stagePreOfE, hB]
  unfold stagePostE
  rw [hP, hE j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root before join `j` reads the corrections at joins `< j` only. -/
private theorem scalarTests_preRoot_congr (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j = stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j := by
  induction j with
  | zero => simp only [stagePreRootE]
  | succ j ih =>
    have ih' := ih fun j' hj' => hE j' (by omega)
    simp only [stagePreRootE]
    rw [scalarTests_base_congr m.im ℰ ℰ' ω (j + 1) hE, ih',
      scalarTests_post_congr E 𝔪 γ 𝔟 m g ℰ ℰ' k ω j _ fun j' hj' => hE j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On stage `j` the node condition and the observables read the corrections at joins `≤ j`
only. -/
private theorem scalarTests_node_causal (E 𝔪 γ 𝔟 ρ CP C Δ Cp : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    ∀ i, k j ≤ i → i < k (j + 1) →
      (passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω i ↔
        passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ' k ω i) ∧
      ∀ X, stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j X i = stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j X i := by
  have hB := scalarTests_base_congr m.im ℰ ℰ' ω (j + 1) fun j' hj' => h j' (by omega)
  have hR := scalarTests_preRoot_congr E 𝔪 γ 𝔟 ρ m g ℰ ℰ' k ω j fun j' hj' => h j' hj'.le
  have hP : ∀ ν, stagePostE E 𝔪 γ 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 γ 𝔟 m g ℰ' k ω j ν :=
    fun ν => scalarTests_post_congr E 𝔪 γ 𝔟 m g ℰ ℰ' k ω j ν h
  intro i hi hi'
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
  have hlj := scalarTests_lastJoin hk hi hi'
  have hRoot : stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 γ 𝔟 ρ m g ℰ' k ω i := by
    simp only [stageRootE, hk0, ↓reduceIte, hlj, hR, hP, hB]
  have hData : stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = stageDataE E 𝔪 γ 𝔟 ρ m g ℰ' k ω i := by
    simp only [stageDataE, hk0, ↓reduceIte, hlj, hB, hRoot]
  refine ⟨by simp only [passDiagTests_stop, hRoot, hData], fun X => ?_⟩
  have hL : stageLocalE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i = stageLocalE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j i := by
    funext Z
    simp only [stageLocalE, hB, hRoot]
  funext Z
  simp only [stageObsFnE, hData, hL]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stage tests of stage `j` read the node condition and the observables only at the nodes
of the stage. -/
private theorem scalarTests_testCongr (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (OK OK' : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hOK : ∀ r, r < k (j + 1) - k j → (OK ω (k j + r) ↔ OK' ω (k j + r)))
    (hF : ∀ i, k j ≤ i → i < k (j + 1) → ∀ X,
      stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j X i = stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j X i) :
    StageTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k OK obs obsχ tol tolχ ω j ↔
      StageTestOKE E 𝔪 γ 𝔟 ρ m g ℰ' k OK' obs obsχ tol tolχ ω j := by
  have hτ := stepTestProb_stop_congr (OK := OK ω) (OK' := OK' ω) k j hOK
  have hb : k j + stageStop (OK ω) k j ≤ k (j + 1) := by
    have := stepTestProb_stop_le (OK ω) k j
    have := hk (Nat.lt_add_one j)
    omega
  have hprim : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j →
      gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j X) ω k₁ k₂ =
        gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j X) ω k₁ k₂ := by
    intro X k₁ k₂ h1 h2
    unfold gridPrimitive
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega) X]
  have hchaos : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j → ∀ a a',
      (∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j X i)
          (gridX g γ i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j X i) (gridX g γ i ω) a a').trace)) =
      ∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j X i)
          (gridX g γ i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j X i) (gridX g γ i ω) a a').trace) := by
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

/-- The inverse test of a stage reads the node condition and `𝒦` only at the nodes of the
stage. -/
private theorem scalarTests_invCongr (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (OK OK' : GridSpace (Site l) n Ωs → ℕ → Prop) (L₀ tol : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hOK : ∀ r, r < k (j + 1) - k j → (OK ω (k j + r) ↔ OK' ω (k j + r)))
    (hF : ∀ i, k j ≤ i → i < k (j + 1) →
      stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j kObs i = stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j kObs i) :
    InvTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k OK L₀ tol ω j ↔
      InvTestOKE E 𝔪 γ 𝔟 ρ m g ℰ' k OK' L₀ tol ω j := by
  have hτ := stepTestProb_stop_congr (OK := OK ω) (OK' := OK' ω) k j hOK
  have hb : k j + stageStop (OK ω) k j ≤ k (j + 1) := by
    have := stepTestProb_stop_le (OK ω) k j
    have := hk (Nat.lt_add_one j)
    omega
  have hprim : ∀ k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j →
      gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω j kObs) ω k₁ k₂ =
        gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ' k ω j kObs) ω k₁ k₂ := by
    intro k₁ k₂ h1 h2
    unfold gridPrimitive
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega)]
  unfold InvTestOKE
  dsimp only
  rw [← hτ]
  constructor
  · intro h e he1 he2 k₁ k₂ hk₁ hk₂ hk₃ hwin
    rw [← hprim k₁ k₂ hk₁ hk₃]
    exact h e he1 he2 k₁ k₂ hk₁ hk₂ hk₃ hwin
  · intro h e he1 he2 k₁ k₂ hk₁ hk₂ hk₃ hwin
    rw [hprim k₁ k₂ hk₁ hk₃]
    exact h e he1 he2 k₁ k₂ hk₁ hk₂ hk₃ hwin

/-- The scalar tests of stage `j` at a sample read the corrections at that sample at joins `≤ j`
only. -/
private theorem scalarTests_mem_congr (E 𝔪 γ 𝔟 ρ CP C Δ Cp L₀ : ℝ) (m : ℂ) (g : GridNodes n)
    {k : ℕ → ℕ} (hk : StrictMono k)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    ω ∈ twScalarTests_family E 𝔪 γ 𝔟 ρ CP C Δ Cp L₀ m g k ℰ j ↔
      ω ∈ twScalarTests_family E 𝔪 γ 𝔟 ρ CP C Δ Cp L₀ m g k ℰ' j := by
  have hN := scalarTests_node_causal E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ ℰ' k hk ω j h
  have hOK : ∀ r, r < k (j + 1) - k j →
      (passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ k ω (k j + r) ↔
        passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C Δ Cp m g ℰ' k ω (k j + r)) :=
    fun r hr => (hN (k j + r) (by omega) (by omega)).1
  exact and_congr
    (scalarTests_testCongr E 𝔪 γ 𝔟 ρ m g ℰ ℰ' k hk _ _ _ _ _ _ ω j hOK
      fun i hi hi' => (hN i hi hi').2)
    (scalarTests_invCongr E 𝔪 γ 𝔟 ρ m g ℰ ℰ' k hk _ _ L₀ _ ω j hOK
      fun i hi hi' => (hN i hi hi').2 kObs)

/-! ### Measurability of the inverse test -/

omit [NeZero l] in
/-- `{M : A ≼ M}` and `{M : M ≼ A}` are closed. -/
private theorem scalarTests_closed (A : Matrix (Site l) (Site l) ℝ) [NeZero l] :
    IsClosed {M : Matrix (Site l) (Site l) ℝ | LoewnerLe A M} ∧
      IsClosed {M : Matrix (Site l) (Site l) ℝ | LoewnerLe M A} := by
  have hc : ∀ f : Site l → ℝ, Continuous fun M : Matrix (Site l) (Site l) ℝ => f ⬝ᵥ (M *ᵥ f) :=
    fun f => continuous_const.dotProduct (Continuous.matrix_mulVec continuous_id continuous_const)
  have e1 : {M : Matrix (Site l) (Site l) ℝ | LoewnerLe A M} =
      ⋂ f : Site l → ℝ, {M | f ⬝ᵥ (A *ᵥ f) ≤ f ⬝ᵥ (M *ᵥ f)} := by
    ext M; simp [LoewnerLe]
  have e2 : {M : Matrix (Site l) (Site l) ℝ | LoewnerLe M A} =
      ⋂ f : Site l → ℝ, {M | f ⬝ᵥ (M *ᵥ f) ≤ f ⬝ᵥ (A *ᵥ f)} := by
    ext M; simp [LoewnerLe]
  rw [e1, e2]
  exact ⟨isClosed_iInter fun f => isClosed_le continuous_const (hc f),
    isClosed_iInter fun f => isClosed_le (hc f) continuous_const⟩

/-- The inverse test of stage `j` is measurable for the past at `k_{j+1}`, when the node condition
is adapted and `𝒦` is differentiable in the potential at the nodes before the stop. -/
private theorem scalarTests_invMeas (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop)
    (hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i}) (L₀ tol : ℝ) (j : ℕ)
    (hd : ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j kObs i Z a b)
        (gridX g γ i ω)) :
    MeasurableSet[gridPast (k (j + 1))]
      {ω | InvTestOKE E 𝔪 γ 𝔟 ρ m g (stageCorrE c) k OK L₀ tol ω j} := by
  have hkj : k j < k (j + 1) := hk (Nat.lt_add_one j)
  have : BorelSpace (Matrix (Site l) (Site l) ℝ) :=
    inferInstanceAs (BorelSpace (Site l → Site l → ℝ))
  set Q : ℕ → ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun k₁ k₂ ω =>
    ∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
      ∑ y, ((drawAt ω i y : ℝ) : ℂ) • stepTestBound_B E 𝔪 γ 𝔟 ρ m g c k OK j kObs i y ω with hQdef
  have hQ : ∀ ω k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j →
      gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g (stageCorrE c) k ω j kObs) ω k₁ k₂ =
        Q k₁ k₂ ω := by
    intro ω k₁ k₂ h1 h2
    rw [← stageObsFn_eq_E]
    unfold gridPrimitive
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have hc : k j ≤ i ∧ i < k j + stageStop (OK ω) k j := ⟨h1.trans hi1, by omega⟩
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    refine congrArg _ ?_
    ext a b
    simp only [stepTestBound_B, hc, and_self, ↓reduceIte, of_apply]
    exact (stepTestProb_dq_eq (hd ω i hc.1 hc.2 a b) _).symm
  have hstop : ∀ ω k₂, k j ≤ k₂ → (k₂ ≤ k j + stageStop (OK ω) k j ↔
      k₂ ≤ k (j + 1) ∧ ∀ i, k j ≤ i → i < k₂ → OK ω i) := by
    intro ω k₂ hk₂
    have hle := stepTestProb_stop_le (OK ω) k j
    constructor
    · intro h
      refine ⟨by omega, fun i h1 h2 => ?_⟩
      have := stepTestProb_stop_ok (OK ω) k j (r := i - k j) (by omega)
      rwa [Nat.add_sub_cancel' h1] at this
    · rintro ⟨h1, h2⟩
      by_contra hc
      have hlt : stageStop (OK ω) k j < k (j + 1) - k j := by omega
      exact stepTestProb_stop_fail (OK ω) k j hlt (h2 _ (Nat.le_add_right _ _) (by omega))
  have hiff : ∀ ω, InvTestOKE E 𝔪 γ 𝔟 ρ m g (stageCorrE c) k OK L₀ tol ω j ↔
      ∀ e : ℕ, 1 ≤ e → e ≤ ⌈2 * L₀⌉₊ → ∀ k₁ k₂ : ℕ, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ k (j + 1) →
        (∀ i, k j ≤ i → i < k₂ → OK ω i) →
        (∀ i ∈ Finset.Ico k₁ k₂,
          min (gridTime g (k j) + e) (gridTime g (k (j + 1))) - 1 ≤ gridTime g i ∧
            gridTime g i ≤ min (gridTime g (k j) + e) (gridTime g (k (j + 1)))) →
        LoewnerLe ((Q k₁ k₂ ω).map Complex.re) (tol • stepTestBound_Uref E 𝔪 γ m
            (min (gridTime g (k j) + e) (gridTime g (k (j + 1))))) ∧
          LoewnerLe (-(tol • stepTestBound_Uref E 𝔪 γ m
            (min (gridTime g (k j) + e) (gridTime g (k (j + 1))))))
            ((Q k₁ k₂ ω).map Complex.re) := by
    intro ω
    unfold InvTestOKE
    dsimp only
    constructor
    · intro H e he1 he2 k₁ k₂ h1 h2 h3 h4 hw
      have h5 := (hstop ω k₂ (h1.trans h2)).2 ⟨h3, h4⟩
      rw [← hQ ω k₁ k₂ h1 h5]
      exact H e he1 he2 k₁ k₂ h1 h2 h5 hw
    · intro H e he1 he2 k₁ k₂ h1 h2 h3 hw
      obtain ⟨h4, h5⟩ := (hstop ω k₂ (h1.trans h2)).1 h3
      rw [hQ ω k₁ k₂ h1 h3]
      exact H e he1 he2 k₁ k₂ h1 h2 h4 h5 hw
  have hQm : ∀ k₁ k₂, k₂ ≤ k (j + 1) →
      Measurable[gridPast (k (j + 1))] fun ω => (Q k₁ k₂ ω).map Complex.re := by
    intro k₁ k₂ h2
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
    have hB : ∀ i y, i < k (j + 1) → Measurable[gridPast (k (j + 1))]
        (stepTestBound_B E 𝔪 γ 𝔟 ρ m g c k OK j kObs i y) := fun i y hi =>
      (stb_B_meas E 𝔪 γ 𝔟 ρ m g c k OK j hk.monotone hΦ hV hY hOK stepTestProb_kObs_borel i
        y).mono (gridPast_mono hi.le) le_rfl
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    simp only [hQdef, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Complex.measurable_re.comp (Finset.measurable_sum _ fun i hi => ?_)
    have hik : i < k (j + 1) := lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 h2
    refine measurable_const.mul (Finset.measurable_sum _ fun y _ => ?_)
    exact (Complex.measurable_ofReal.comp (stp_drawAt_meas hik y)).mul
      (stp_meas_matrix.1 (hB i y hik) a b)
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
  simp only [hiff]
  rw [measurableSet_setOfPred]
  refine Measurable.forall fun e => ?_
  refine Measurable.imp measurable_const (Measurable.imp measurable_const ?_)
  refine Measurable.forall fun k₁ => Measurable.forall fun k₂ => ?_
  refine Measurable.imp measurable_const (Measurable.imp measurable_const ?_)
  by_cases h3 : k₂ ≤ k (j + 1)
  swap
  · simp only [h3, false_implies]
    exact measurable_const
  refine Measurable.imp measurable_const (Measurable.imp ?_ (Measurable.imp measurable_const ?_))
  · refine Measurable.forall fun i => Measurable.imp measurable_const ?_
    by_cases hi : i < k₂
    · have hik : i < k (j + 1) := lt_of_lt_of_le hi h3
      simp only [hi, true_implies]
      exact measurableSet_setOfPred.1 ((gridPast_mono hik.le) _ (hOK i))
    · simp only [hi, false_implies]
      exact measurable_const
  · refine Measurable.and ?_ ?_
    · exact measurableSet_setOfPred.1 (hQm k₁ k₂ h3 (scalarTests_closed _).2.measurableSet)
    · exact measurableSet_setOfPred.1 (hQm k₁ k₂ h3 (scalarTests_closed _).1.measurableSet)

/-! ### The failure bound of the inverse test -/

/-- The conditional failure probability of the inverse test of stage `j`, from the normalized
bracket of the form (§17.3, (17.7) [eq:W7]) at the nodes before the stop. -/
private theorem scalarTests_invFail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0) (hγ : 0 < γ)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop)
    (hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i})
    {L₀ tol θ T : ℝ} (j : ℕ) (htol : 0 < tol) (hθ : 0 < θ)
    (hT : 0 < T) (hTj : gridTime g (k (j + 1)) - gridTime g (k j) ≤ T)
    (hU : ∀ r, 0 ≤ r → (stepTestBound_Uref (l := l) E 𝔪 γ m r)ᵀ = stepTestBound_Uref E 𝔪 γ m r ∧
      LoewnerLe 0 (stepTestBound_Uref (l := l) E 𝔪 γ m r) ∧
      stepTestBound_Uref (l := l) E 𝔪 γ m r * constProj = 0 ∧
      IsUnit (stepTestBound_Uref (l := l) E 𝔪 γ m r + constProj).det)
    (hd : ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j kObs i Z a b)
        (gridX g γ i ω))
    (hR : ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j →
      ∃ R : Site l → Matrix (Site l) (Site l) ℝ,
        (∀ y, stepTestBound_D E 𝔪 γ 𝔟 ρ m g c k ω j kObs i y = (R y).map Complex.ofReal) ∧
        (∀ y, (R y)ᵀ = R y) ∧ (∀ y, R y * constProj = 0) ∧
        ∀ r, gridTime g i ≤ r → r ≤ gridTime g i + 1 → ∀ S W : Matrix (Site l) (Site l) ℝ,
          Sᵀ = S → Wᵀ = W → S * S = stepTestBound_Uref E 𝔪 γ m r → S * W = offConst →
          W * W = offConstInv (stepTestBound_Uref E 𝔪 γ m r) →
          LoewnerLe (g.stepVarN γ i • ∑ y, (W * R y * W) * (W * R y * W))
            ((θ * (gridTime g (i + 1) - gridTime g i)) • offConst)) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k j))
      {ω | InvTestOKE E 𝔪 γ 𝔟 ρ m g (stageCorrE c) k OK L₀ tol ω j}ᶜ
      (⌈2 * L₀⌉₊ * (2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * (θ * T))))) := by
  classical
  set τ : GridSpace (Site l) n Ωs → ℕ := fun ω => stageStop (OK ω) k j with hτdef
  have hτ : IsStopIdx (k j) τ := stb_stop_isStopIdx OK k j hOK
  have hkj : k j < k (j + 1) := hk (Nat.lt_add_one j)
  have hb : ∀ ω, k j + τ ω ≤ k (j + 1) := fun ω => by
    have := stepTestProb_stop_le (OK ω) k j
    simp only [hτdef]
    omega
  have hvn : ∀ i, n ≤ i → g.stepVarN γ i = 0 := fun i hi => by
    simp [GridNodes.stepVarN, not_lt.2 hi]
  have hθT : 0 < θ * T := mul_pos hθ hT
  set σ := Real.sqrt (θ * T) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 hθT
  have hσ2 : σ ^ 2 = θ * T := Real.sq_sqrt hθT.le
  -- the reference times of the windows and the square roots of the references
  set ι := Finset.Icc 1 ⌈2 * L₀⌉₊ with hι
  set rr : ι → ℝ := fun t => min (gridTime g (k j) + ((t : ℕ) : ℝ)) (gridTime g (k (j + 1)))
    with hrr
  have hrr0 : ∀ t, 0 ≤ rr t := fun t =>
    le_min (by have := stb_time_nonneg g (k j); positivity) (stb_time_nonneg g _)
  have hSW : ∀ t, ∃ S W : Matrix (Site l) (Site l) ℝ, Sᵀ = S ∧ Wᵀ = W ∧
      S * S = stepTestBound_Uref E 𝔪 γ m (rr t) ∧
      W * W = offConstInv (stepTestBound_Uref E 𝔪 γ m (rr t)) ∧ S * W = offConst ∧
      S * constProj = 0 ∧ W * constProj = 0 := fun t =>
    offConst_sqrt (hU _ (hrr0 t)).1 (hU _ (hrr0 t)).2.1 (hU _ (hrr0 t)).2.2.1 (hU _ (hrr0 t)).2.2.2
  choose S W hST hWT hSS hWW hSWo _ _ using hSW
  -- the windowed coefficients
  set B : ι → ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ :=
    fun t i y ω => if rr t - 1 ≤ gridTime g i ∧ gridTime g i ≤ rr t then
      (W t).map Complex.ofReal * stepTestBound_B E 𝔪 γ 𝔟 ρ m g c k OK j kObs i y ω *
        (W t).map Complex.ofReal else 0 with hBdef
  have hBmeas : ∀ t i y, Measurable[gridPast i] (B t i y) := by
    intro t i y
    simp only [hBdef]
    split_ifs
    · exact stp_mmul (stp_mmul measurable_const (stb_B_meas E 𝔪 γ 𝔟 ρ m g c k OK j hk.monotone hΦ
        hV hY hOK stepTestProb_kObs_borel i y)) measurable_const
    · exact measurable_const
  have hBD : ∀ ω i, k j ≤ i → i < k j + τ ω → ∀ y,
      stepTestBound_B E 𝔪 γ 𝔟 ρ m g c k OK j kObs i y ω =
        stepTestBound_D E 𝔪 γ 𝔟 ρ m g c k ω j kObs i y := by
    intro ω i h1 h2 y
    have hc : k j ≤ i ∧ i < k j + stageStop (OK ω) k j := ⟨h1, h2⟩
    simp only [stepTestBound_B, stepTestBound_D, hc, and_self, ↓reduceIte]
    ext a b
    simp only [of_apply]
    exact stepTestProb_dq_eq (hd ω i h1 h2 a b) _
  -- the bracket of a windowed coefficient at a node before the stop
  have hnode : ∀ t ω i, k j ≤ i → i < k j + τ ω → ∀ w : Site l → ℂ,
      g.stepVarN γ i * ∑ y, ∑ p, ‖(B t i y ω *ᵥ w) p‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN γ i * ∑ y, ∑ p, ‖((B t i y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 := by
    intro t ω i h1 h2 w
    have hΔ : 0 ≤ θ * (gridTime g (i + 1) - gridTime g i) :=
      mul_nonneg hθ.le (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))
    have hW0 : 0 ≤ θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 :=
      mul_nonneg hΔ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    by_cases hw : rr t - 1 ≤ gridTime g i ∧ gridTime g i ≤ rr t
    · obtain ⟨R, hDR, hRT, -, hbr⟩ := hR ω i h1 h2
      have hBe : ∀ y, B t i y ω = (W t * R y * W t).map Complex.ofReal := by
        intro y
        simp only [hBdef, hw, and_self, ↓reduceIte, hBD ω i h1 h2 y, hDR y, stb_ofReal_mul]
      have hsym : ∀ y, (W t * R y * W t)ᵀ = W t * R y * W t := fun y => by
        rw [transpose_mul, transpose_mul, hWT, hRT, Matrix.mul_assoc]
      have hbr' := hbr (rr t) hw.2 (by linarith [hw.1]) (S t) (W t) (hST t) (hWT t) (hSS t)
        (hSWo t) (hWW t)
      have h1' := stb_realBracket (fun y => W t * R y * W t) hsym hΔ hbr' w
      have hH : ∀ y, ((W t * R y * W t).map Complex.ofReal)ᴴ =
          (W t * R y * W t).map Complex.ofReal := fun y => by
        rw [stb_ofReal_conjT, hsym]
      simp only [hBe, hH]
      exact ⟨h1', h1'⟩
    · have hB0 : ∀ y, B t i y ω = 0 := fun y => by simp only [hBdef, hw, ↓reduceIte]
      simp only [hB0, conjTranspose_zero, zero_mulVec, Pi.zero_apply, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        mul_zero]
      exact ⟨hW0, hW0⟩
  have hPr : ∀ t : ι, Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k j))
      {ω | ∃ k₁ k₂ : ℕ, k j ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (k j + τ ω) n ∧
        tol ≤ opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B t i y ω)}
      (2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * σ ^ 2))) := by
    intro t
    have hcap : ∀ (ω : GridSpace (Site l) n Ωs) (w : Site l → ℂ),
        (∑ i ∈ Finset.Ico (k j) (min (k j + τ ω) n), g.stepVarN γ i *
          ∑ y, ∑ p, ‖(B t i y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2) ∧
        ∑ i ∈ Finset.Ico (k j) (min (k j + τ ω) n), g.stepVarN γ i *
          ∑ y, ∑ p, ‖((B t i y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
      intro ω w
      have hW0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hst := stb_sum_step g hkj.le ((min_le_left (k j + τ ω) n).trans (hb ω))
      have hfin : θ * (∑ i ∈ Finset.Ico (k j) (min (k j + τ ω) n),
          (gridTime g (i + 1) - gridTime g i)) * ∑ p, ‖w p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
        rw [hσ2]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hst.trans hTj) hθ.le) hW0
      have hmem : ∀ i ∈ Finset.Ico (k j) (min (k j + τ ω) n), k j ≤ i ∧ i < k j + τ ω :=
        fun i hi => ⟨(Finset.mem_Ico.1 hi).1, (Finset.mem_Ico.1 hi).2.trans_le (min_le_left _ _)⟩
      refine ⟨le_trans ?_ hfin, le_trans ?_ hfin⟩
      · refine le_trans (Finset.sum_le_sum (g := fun i =>
          θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2) fun i hi => ?_)
          (le_of_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum]))
        obtain ⟨h1, h2⟩ := hmem i hi
        exact (hnode t ω i h1 h2 w).1
      · refine le_trans (Finset.sum_le_sum (g := fun i =>
          θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2) fun i hi => ?_)
          (le_of_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum]))
        obtain ⟨h1, h2⟩ := hmem i hi
        exact (hnode t ω i h1 h2 w).2
    exact condPrim_test P g hγ hσ htol.le (k j) (B t) (hBmeas t) τ hτ (fun ω w => (hcap ω w).1)
      (fun ω w => (hcap ω w).2)
  -- the inclusion
  have hsub : {ω | InvTestOKE E 𝔪 γ 𝔟 ρ m g (stageCorrE c) k OK L₀ tol ω j}ᶜ ⊆
      ⋃ t : ι, {ω | ∃ k₁ k₂ : ℕ, k j ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (k j + τ ω) n ∧
        tol ≤ opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B t i y ω)} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    apply hω
    change InvTestOKE E 𝔪 γ 𝔟 ρ m g (stageCorrE c) k OK L₀ tol ω j
    unfold InvTestOKE
    dsimp only
    rw [← stageObsFn_eq_E]
    intro e he1 he2 k₁ k₂ h1 h2 h3 hwin
    set t : ι := ⟨e, Finset.mem_Icc.2 ⟨he1, he2⟩⟩ with ht
    have hwin' : ∀ i ∈ Finset.Ico k₁ k₂, rr t - 1 ≤ gridTime g i ∧ gridTime g i ≤ rr t := hwin
    change LoewnerLe _ (tol • stepTestBound_Uref E 𝔪 γ m (rr t)) ∧
      LoewnerLe (-(tol • stepTestBound_Uref E 𝔪 γ m (rr t))) _
    set F := stageObsFn E 𝔪 γ 𝔟 ρ m g c k ω j kObs with hF
    have hnode' : ∀ i ∈ Finset.Ico k₁ (min k₂ n), k j ≤ i ∧ i < k j + τ ω ∧
        (rr t - 1 ≤ gridTime g i ∧ gridTime g i ≤ rr t) := fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      exact ⟨h1.trans hi1, lt_of_lt_of_le (hi2.trans_le (min_le_left _ _)) h3,
        hwin' i (Finset.mem_Ico.2 ⟨hi1, hi2.trans_le (min_le_left _ _)⟩)⟩
    have e1 : gridPrimitive g γ F ω k₁ k₂ =
        ∑ i ∈ Finset.Ico k₁ (min k₂ n), ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • stepTestBound_D E 𝔪 γ 𝔟 ρ m g c k ω j kObs i y := by
      unfold gridPrimitive
      rw [stb_sum_trim (n := n) _ (fun i hi => by rw [hvn i hi]; simp) k₁ k₂]
      rfl
    have hPc : ∀ i ∈ Finset.Ico k₁ (min k₂ n), ∀ y,
        stepTestBound_D E 𝔪 γ 𝔟 ρ m g c k ω j kObs i y * constProj.map Complex.ofReal = 0 ∧
        constProj.map Complex.ofReal * stepTestBound_D E 𝔪 γ 𝔟 ρ m g c k ω j kObs i y = 0 := by
      intro i hi y
      obtain ⟨hi1, hi2, -⟩ := hnode' i hi
      obtain ⟨R, hDR, hRT, hRP, -⟩ := hR ω i hi1 hi2
      rw [hDR y, ← stb_ofReal_mul, ← stb_ofReal_mul, hRP y, stb_PX (hRT y) (hRP y)]
      simp
    have hPP : gridPrimitive g γ F ω k₁ k₂ * constProj.map Complex.ofReal = 0 := by
      rw [e1, Finset.sum_mul]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Matrix.smul_mul, Finset.sum_mul]
      rw [Finset.sum_eq_zero fun y _ => by rw [Matrix.smul_mul, (hPc i hi y).1, smul_zero]]
      rw [smul_zero]
    have hPP' : constProj.map Complex.ofReal * gridPrimitive g γ F ω k₁ k₂ = 0 := by
      rw [e1, Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Matrix.mul_smul, Finset.mul_sum]
      rw [Finset.sum_eq_zero fun y _ => by rw [Matrix.mul_smul, (hPc i hi y).2, smul_zero]]
      rw [smul_zero]
    have e2 : (W t).map Complex.ofReal * gridPrimitive g γ F ω k₁ k₂ * (W t).map Complex.ofReal =
        ∑ i ∈ Finset.Ico k₁ (min k₂ n), ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B t i y ω := by
      rw [e1, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, hi2, hiw⟩ := hnode' i hi
      rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
      rw [Matrix.mul_smul, Matrix.smul_mul]
      simp only [hBdef, hiw, and_self, ↓reduceIte, hBD ω i hi1 hi2 y]
    have hop : opNorm ((W t).map Complex.ofReal * gridPrimitive g γ F ω k₁ k₂ *
        (W t).map Complex.ofReal) ≤ tol := by
      rw [e2]
      by_cases h12 : k₁ ≤ min k₂ n
      · by_contra hc
        exact hnot t ⟨k₁, min k₂ n, h1, h12, min_le_min_right n h3, (not_le.1 hc).le⟩
      · rw [Finset.Ico_eq_empty_of_le (not_le.1 h12).le, Finset.sum_empty, stb_opNorm_zero]
        exact htol.le
    exact stb_conv (hST t) (hWT t) (hSS t) (hSWo t) hPP hPP' hop
  have hr1 : 0 ≤ 2 * (Fintype.card (Site l) : ℝ) * Real.exp (-tol ^ 2 / (8 * σ ^ 2)) := by
    positivity
  refine stb_jfb_le (le_of_eq ?_) (stb_jfb_mono hsub (stb_jfb_iUnion (fun _ => hr1) hPr))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hι, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, hσ2]

end Node

/-- The observables `diag ν`, `Q`, `𝒦` are Borel. -/
private theorem scalarTests_borel : ∀ X ∈ twScalarTests_obs (l := l) ++ [kObs],
    stepTestProb_ObsBorel X := by
  intro X hX
  simp only [twScalarTests_obs, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl
  · refine stepTestProb_obsBorel_local (X := fun d => diagonal d.ν) fun _ _ => ?_
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [diagonal_apply]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      exact (measurable_pi_apply b).comp measurable_snd
    · simp only [hab, ↓reduceIte]
      exact measurable_const
  · exact stepTestProb_scObs_borel _ (by simp [scObs])
  · exact stepTestProb_kObs_borel

set_option maxHeartbeats 1000000 in
-- the node bounds, both failure bounds and the rates share one context
/-- The scalar tests at a frame of the warm stage: causal in the corrections, measurable for the
past at the end of the stage, and failing with conditional probability at most `𝔪^{−D_*}/64`. -/
theorem twScalarTests_prob (c C Ab B₀ DS aρ ϑ Cp L₀ : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hDS : 0 ≤ DS) (haρ : 19 ≤ aρ) (hϑ : 0 < ϑ) (hCp : 1 ≤ Cp)
    (hL₀ : 0 < L₀) :
    ∃ Ag₀ 𝔪₀ : ℝ, ∀ (Ag 𝔪 γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
      Ag₀ ≤ Ag → 𝔪₀ ≤ 𝔪 → EdgeFrame c C Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k → ∀ CP C' Cc : ℝ,
      StepTestsE (l := l) 𝔪 DS P k N (CorrHyp E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N 2 Cc)
        fun ℰ j => twScalarTests_family E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C' (𝔟 ^ (-ϑ)) Cp L₀ m g k
          (stageCorrE (oneCell ℰ)) j := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  have hAb0 : 0 < Ab := by linarith
  have ha : 0 < 1 * (2 * B₀ + 64) := by linarith
  obtain ⟨Can, hCan0, hCan⟩ := stb_analytic_ex ha
  obtain ⟨CW, hCW0, hW⟩ := loc_facts (4 / 3) (1 * (2 * B₀ + 64)) (by norm_num) ha
  have hLoc : stepTestBound_Loc CW (1 * (2 * B₀ + 64)) := fun L _ H0 E γ Y 𝔟 ν U p hst =>
    (hW L H0 E γ Y 𝔟 ν U p hst).2.2.2.2.2.2.2.2.1
  obtain ⟨D, hD, hinv⟩ :=
    scalarBracket_inverse (4 / 3) (1 * (2 * B₀ + 64)) c C (B₀ + 1) (by norm_num) ha hc hC
  obtain ⟨u₀, hinv⟩ := hinv Ab B₀ le_rfl
  obtain ⟨Ck, hCk0, hCk⟩ := offConstInv_caps
  obtain ⟨𝔪e, henv⟩ := AndersonEdge.tw_scalar_env c C Ab B₀ aρ ϑ hc hC hAb hB₀ haρ hϑ
  set Cθ : ℝ := Can + 4 * CW + 3 * D / 2 with hCθdef
  have hCθ0 : 0 < Cθ := by positivity
  have hCθ : Can ≤ Cθ ∧ 4 * CW ≤ Cθ ∧ 3 * D ≤ 2 * Cθ := ⟨by linarith, by linarith, by linarith⟩
  have hdE : 0 < dExp := by norm_num [dExp]
  have hT : 0 < 2 * L₀ := by linarith
  have hDS1 : 0 ≤ DS + 1 := by linarith
  obtain ⟨𝔪p, h𝔪p, hlog⟩ := stb_log_large (K0 := Real.log (24 * (2 * L₀ + 4)))
    (K1 := 2 * B₀ + 2 + (DS + 1)) (K2 := 32 * Cθ * L₀) (e := dExp * 32 / 900 / Ab)
    (Real.log_nonneg (by nlinarith)) (by linarith) (by positivity) (by positivity)
  set C12 : ℝ := Nat.factorial 12 * 2 ^ 12 with hC12
  set CK : ℝ := 128 * (Cd + 16) ^ 3 + Ck * 65600 ^ 3 * (Cd + 16) ^ 18 * 8 ^ 4 with hCK
  have hCK0 : 0 < CK := by positivity
  refine ⟨36 * A + 133 + (DS + 1),
    max (max (max 𝔪e 𝔪p) (max (24 * C12) (384 * CK ^ 2))) u₀, ?_⟩
  intro Ag 𝔪 γ 𝔟 l _ E m n Ωs _ P _ g N k hAg h𝔪 hfr CP C' Cc
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨h𝔪e, h𝔪p'⟩, h𝔪D, h𝔪K⟩, h𝔪i⟩ := h𝔪
  obtain ⟨h, hb1, -, -⟩ := henv L₀ Ag 𝔪 γ 𝔟 l E m n g N k h𝔪e hfr
  obtain ⟨-, hE, hmesh', hdiv⟩ := hfr
  have h𝔪2 := h.h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hY := h.hY0
  have hγ := h.hγ
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le h𝔪1).trans h.hγ𝔪
  have hsq : ∀ x : ℝ, x ≤ 𝔪 → x ≤ 𝔪 ^ 2 := fun x hx => by nlinarith
  have hV𝔪 : 𝔪 ≤ (l : ℝ) ^ 2 := by
    refine (le_self_pow₀ h𝔪1 (show (63 : ℕ) ≠ 0 by norm_num)).trans (h.hside.trans ?_)
    exact mul_le_of_le_one_left (sq_nonneg _) hγ1
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans hV𝔪
  have hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(36 * A + 133 + (DS + 1))) :=
    le_trans hmesh' (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
  have hInv := hinv 𝔪 γ 𝔟 h𝔪i l E m hE
  have hst := fun j (hj : j < N) => stb_stage g hdiv hj h.h𝔟.le h𝔪1 h.hγ h.hside
  have hk := hdiv.1
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρdef
  refine ⟨fun ℰ ℰ' j ω hE' => ?_, fun ℰ hℰ => ?_⟩
  · exact scalarTests_mem_congr E 𝔪 γ 𝔟 ρ CP C' _ Cp L₀ m g hk _ _ ω j fun j' hj' => by
      unfold stageCorrE oneCell
      simp only [hE' j' hj']
  have hs := hℰ.1.1
  have hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => (oneCell ℰ).Φ j ω i) :=
    fun j _ => hℰ.1.2 j
  have hV' : ∀ j i, Measurable[gridPast (k j)] (fun ω => (oneCell ℰ).V j ω i) :=
    fun _ _ => measurable_const
  have h1c : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  simp only [h1c]
  set OK := passDiagTests_stop E 𝔪 γ 𝔟 ρ CP C' (𝔟 ^ (-ϑ)) Cp m g ℰ k with hOKdef
  have hEq : ∀ j, twScalarTests_family E 𝔪 γ 𝔟 ρ CP C' (𝔟 ^ (-ϑ)) Cp L₀ m g k ℰ j =
      {ω | StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k OK twScalarTests_obs
        (twScalarTests_obs ++ [kObs]) (𝔟 ^ (-(dExp / 100))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j} ∩
      {ω | InvTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k OK L₀ (𝔟 ^ (-(dExp / 100))) ω j} := by
    intro j
    ext ω
    simp only [twScalarTests_family, StageTestOK, StageTestOKE, stageObsFn_eq_E, h1c, ← hOKdef,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hsc : ∀ j < N, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → _ :=
    fun j hj ω i h1 h2 => by
      have hlt : i - k j < stageStop (OK ω) k j := by omega
      have hord := stepTestProb_stop_ok _ k j hlt
      rw [Nat.add_sub_cancel' h1] at hord
      have := stepTestProb_stop_le (OK ω) k j
      have := hk (Nat.lt_add_one j)
      have hij : i < k (j + 1) := by omega
      exact scalarTests_node hCd hA hbr hCan0 h hCan hLoc (hCk l) hCk0 hInv hD hCθ hCp g ℰ k ω hs
        hk j i h1 hij ((hst j hj).1 i h1 hij).2.1 hord
  have hreg : ∀ j, j < N → ∀ X ∈ twScalarTests_obs (l := l) ++ [kObs], ∀ ω i, k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g γ i ω) := fun j hj X hX ω i h1 h2 a b =>
    ((hsc j hj ω i h1 h2).2.1 X hX a b).1
  have hdiff : ∀ j, j < N → ∀ X ∈ twScalarTests_obs (l := l) ++ [kObs], ∀ ω i, k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g γ i ω) := fun j hj X hX ω i h1 h2 a b =>
    (hreg j hj X hX ω i h1 h2 a b).differentiableAt (by norm_num)
  have hKmem : kObs ∈ twScalarTests_obs (l := l) ++ [kObs] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hOKm : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i} := fun i =>
    passDiagTests_stop_measurable E 𝔪 γ 𝔟 ρ CP C' _ Cp m g ℰ k hk.monotone hℰ.1 i
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have hOK' : ∀ i < k (j + 1), MeasurableSet[gridPast (k (j + 1))] {ω | OK ω i} :=
      fun i hi => (gridPast_mono hi.le) _ (hOKm i)
    have h1 := stepTestProb_stageTestOK_measurable E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' OK
      twScalarTests_obs (twScalarTests_obs ++ [kObs]) (𝔟 ^ (-(dExp / 100)))
      (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) j hOK'
      (fun X hX => scalarTests_borel X (List.mem_append_left _ hX)) scalarTests_borel
      (fun X hX => hdiff j hj X (List.mem_append_left _ hX)) (hreg j hj)
    have h2 := scalarTests_invMeas E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' OK hOKm L₀
      (𝔟 ^ (-(dExp / 100))) j (hdiff j hj _ hKmem)
    rw [h1c] at h2
    rw [hEq j]
    exact h1.inter h2
  · have hb18 : 0 < 𝔟 ^ (-(dExp / 18)) := Real.rpow_pos_of_pos h𝔟0 _
    have hθ : 0 < Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := mul_pos hCθ0 (mul_pos two_pos hb18)
    have htol : 0 < 𝔟 ^ (-(dExp / 100)) := Real.rpow_pos_of_pos h𝔟0 _
    have hF1 := stb_stageFail P E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' hγ h𝔪0 OK hOKm
      twScalarTests_obs (twScalarTests_obs ++ [kObs])
      (fun X hX => scalarTests_borel X (List.mem_append_left _ hX)) scalarTests_borel
      (tol := 𝔟 ^ (-(dExp / 100))) (tolχ := ((l : ℝ) ^ 2) ^ (-(4 : ℝ)))
      (θ := Cθ * (2 * 𝔟 ^ (-(dExp / 18)))) (T := 2 * L₀)
      (K := CK * ((l : ℝ) ^ 2) ^ (18 * A + 60)) (M := γ * g.mesh) j
      htol (Real.rpow_pos_of_pos (by linarith) _) hθ hT (hst j hj).2
      (fun i => stb_stepVar_mesh g hγ.le i)
      (fun X hX => hdiff j hj X (List.mem_append_left _ hX)) (hreg j hj)
      (fun X hX ω i h1 h2 w => (hsc j hj ω i h1 h2).1 X hX w)
      (fun X hX ω i h1 h2 a a' y y' => (((hsc j hj ω i h1 h2).2.1 X hX a a').2 y y').trans
        (scTestBound_K_le hCd hA hV1))
    have hF2 := scalarTests_invFail P E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' hγ OK hOKm
      (L₀ := L₀) (tol := 𝔟 ^ (-(dExp / 100))) (θ := Cθ * (2 * 𝔟 ^ (-(dExp / 18))))
      (T := 2 * L₀) j htol hθ hT (hst j hj).2
      (fun r hr => scalarTests_Uref_facts h𝔪0 hγ hγ1 h.hm hr)
      (hdiff j hj _ hKmem) (fun ω i h1 h2 => (hsc j hj ω i h1 h2).2.2)
    rw [h1c] at hF2
    have hsub : (twScalarTests_family E 𝔪 γ 𝔟 ρ CP C' (𝔟 ^ (-ϑ)) Cp L₀ m g k ℰ j)ᶜ ⊆
        {ω | StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k OK twScalarTests_obs
          (twScalarTests_obs ++ [kObs]) (𝔟 ^ (-(dExp / 100)))
          (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}ᶜ ∪
        {ω | InvTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k OK L₀ (𝔟 ^ (-(dExp / 100))) ω j}ᶜ := by
      rw [hEq j, Set.compl_inter]
    have hm0 : 0 ≤ g.mesh := (stb_stepVar g zero_le_one 0).1.trans
      ((stb_stepVar_mesh g zero_le_one 0).trans (by rw [one_mul]))
    refine stb_jfb_mono hsub (stb_jfb_le ?_ (stb_jfb_union (by positivity) (by positivity) hF1 hF2))
    have hlen : ((twScalarTests_obs (l := l)).length : ℝ) = 2 := by simp [twScalarTests_obs]
    have hlenχ : ((twScalarTests_obs (l := l) ++ [kObs]).length : ℝ) = 3 := by
      simp [twScalarTests_obs]
    rw [hlen, hlenχ]
    have hDr := stb_rate_draw g hγ h.hγ𝔪 h𝔪1 (hsq _ h𝔪D) hV𝔪 hmesh (by linarith) hDS1 (k j)
      (k (j + 1))
    have hbe : 𝔪 ^ (dExp * 32 / 900 / Ab) ≤ 𝔟 ^ (dExp * 32 / 900) := by
      calc 𝔪 ^ (dExp * 32 / 900 / Ab) = (𝔪 ^ (1 / Ab)) ^ (dExp * 32 / 900) := by
            rw [← Real.rpow_mul h𝔪0.le]
            exact congrArg _ (by ring)
        _ ≤ 𝔟 ^ (dExp * 32 / 900) := Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) hb1
            (by positivity)
    have hPr := scTestBound_rate_prim (l := l) (Cθ := Cθ) (L₀ := L₀) (DS := DS + 1) h𝔪1 h𝔟0
      hCθ0 hL₀ (stb_l2_le h𝔪0 h.hlB)
      ((hlog 𝔪 h𝔪p').trans (div_le_div_of_nonneg_right hbe (by positivity)))
    have hCh := scTestBound_rate_chaos g (CK := CK) h𝔪1 hDS1 (hsq _ h𝔪K) hV𝔪 hmesh
    have hfin : 𝔪 ^ (-(DS + 1)) / 4 ≤ 𝔪 ^ (-DS) / 64 := by
      rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one]
      have h1 : 𝔪⁻¹ ≤ 1 / 16 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h2 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
      nlinarith
    refine le_trans ?_ hfin
    set X₁ := 2 * (Fintype.card (Site l) : ℝ) * Real.exp (-(𝔟 ^ (-(dExp / 100))) ^ 2 /
      (8 * (Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (2 * L₀)))) with hX₁
    set X₂ := (Fintype.card (Site l) : ℝ) ^ 2 * (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) *
      Fintype.card (Site l) ^ 2 * (CK * ((l : ℝ) ^ 2) ^ (18 * A + 60)) ^ 2) /
        (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2) with hX₂
    have hX₁0 : 0 ≤ X₁ := by positivity
    have hX₂0 : 0 ≤ X₂ := by positivity
    have hγ𝔪' : γ ≤ 1 / 𝔪 := (le_div_iff₀ h𝔪0).2 h.hγ𝔪
    have hchaos : (Fintype.card (Site l) : ℝ) ^ 2 * (8 * (γ * g.mesh * γ *
        Fintype.card (Site l) ^ 2 * (CK * ((l : ℝ) ^ 2) ^ (18 * A + 60)) ^ 2) /
          (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2) ≤ X₂ := by
      have hmono : γ * g.mesh * γ ≤ 1 / 𝔪 * g.mesh * (1 / 𝔪) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hγ𝔪' hm0) hγ𝔪' hγ.le
          (mul_nonneg (by positivity) hm0)
      rw [hX₂]
      gcongr
    have e : ((3 : ℝ) + ⌈2 * L₀⌉₊) * X₁ = 2 * X₁ + ⌈2 * L₀⌉₊ * X₁ + X₁ := by ring
    rw [e] at hPr
    linarith

end

end AndersonEdge
