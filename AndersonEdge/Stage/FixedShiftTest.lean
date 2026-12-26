module

public import AndersonEdge.Stage.StepTest
public import AndersonEdge.Stage.ProcessRoot
public import AndersonEdge.Stage.StartOrdinary
public import Anderson2D.Stage.FixedShiftLine
public import Anderson2D.Stage.FixedShiftScale

/-!
# The scalar tests of the fixed shifts and one step of the shifted resolvents (§18.3 [sec:mixture])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

/-- The depth `R = ⌈(2B₀ + 200) log u⌉` of the dyadic atoms of the tests of §18.3 [sec:mixture]; it
depends on `B₀`, because the levels go up to a power of `u` with exponent `B₀`. -/
def fixed_R (B₀ 𝔪 : ℝ) : ℕ := ⌈(2 * B₀ + 200) * Real.log 𝔪⌉₊

/-! ### The process at the variance `γ` is that of the size `γ⁻¹` with the mass `𝔪/Y` -/

section

variable {l : ℕ} [NeZero l]

/-- The jump does not read the mass of the state. -/
private theorem fs_mass_jump (a : ℝ) (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) (t : ℝ) :
    (JumpOk (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ t ↔ JumpOk d ℰ t) ∧
      (jumpState (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ t).ν = (jumpState d ℰ t).ν := by
  classical
  have hC : (⟨a, d.β, d.G, d.ν⟩ : RespData l).C = d.C := by
    ext x z
    simp only [RespData.C, RespData.y, Matrix.of_apply]
  have hL : realL (⟨a, d.β, d.G, d.ν⟩ : RespData l) = realL d := by
    unfold realL
    rw [hC]
  have hR : jumpRinv (⟨a, d.β, d.G, d.ν⟩ : RespData l) = jumpRinv d := by
    funext x
    simp only [jumpRinv, RespData.y]
  have hΦ : jumpPhi (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ = jumpPhi d ℰ := by
    simp only [jumpPhi, hR]
  have hW : jumpW (⟨a, d.β, d.G, d.ν⟩ : RespData l) = jumpW d := by
    funext x
    simp only [jumpW, RespData.y]
  have hOk : JumpOk (⟨a, d.β, d.G, d.ν⟩ : RespData l) ℰ t ↔ JumpOk d ℰ t := by
    simp only [JumpOk, hL, hΦ, hW]
  refine ⟨hOk, ?_⟩
  by_cases h : JumpOk d ℰ t
  · have h' := hOk.2 h
    have hu : h'.exists.choose = h.exists.choose := by
      have hs := h'.exists.choose_spec
      generalize h'.exists.choose = v at hs ⊢
      rw [hL, hΦ, hW] at hs
      exact h.unique hs h.exists.choose_spec
    unfold jumpState
    rw [dite_eq_left h', dite_eq_left h, hu, hL, hΦ, hR]
    simp only [RespData.y]
  · unfold jumpState
    rw [dite_eq_right (mt hOk.1 h), dite_eq_right h]

/-- The shifted resolvent reads only the resolvent. -/
private theorem fs_G_eq {d d' : RespData l} (hG : d'.G = d.G) (v : ℝ) :
    fixed_G d' v = fixed_G d v := by
  unfold fixed_G
  rw [hG]

/-- The rows `u(j)` and the drift `v` do not read the mass. -/
private theorem fs_uv_eq {d d' : RespData l} (hm : d.m ≠ 0) (hm' : d'.m ≠ 0) (hβ : d'.β = d.β)
    (hG : d'.G = d.G) (hν : d'.ν = d.ν) : d'.u = d.u ∧ d'.v = d.v := by
  have hmass : ∀ a, d'.m * d'.mass a = d.m * d.mass a := fun a => by
    simp only [RespData.mass, RespData.h, RespData.y, hβ, hν]
    field_simp
  have hZ : d'.Zdir = d.Zdir := by
    funext j x
    simp only [RespData.Zdir, hmass]
  have hC : d'.C = d.C := by
    ext a b
    simp only [RespData.C, RespData.y, Matrix.of_apply, hβ, hG, hν]
  have hQ : d'.Qd = d.Qd := by
    ext a b
    simp only [RespData.Qd, RespData.y, Matrix.of_apply, hβ, hG, hν]
  have hS : d'.S = d.S := by simp only [RespData.S, hQ]
  have hu : d'.u = d.u := by
    funext j
    simp only [RespData.u, hS, hQ, hZ]
  have hB : d'.B = d.B := by simp only [RespData.B, hC, hu, hZ]
  have hg : d'.gd = d.gd := by
    funext a
    simp only [RespData.gd, hC, hB, hmass]
  exact ⟨hu, by simp only [RespData.v, hS, hg]⟩

/-- The vectors `p_j` and the drift matrix of the shifted resolvent do not read the mass. -/
private theorem fs_pV_eq {d d' : RespData l} (hm : d.m ≠ 0) (hm' : d'.m ≠ 0) (hβ : d'.β = d.β)
    (hG : d'.G = d.G) (hν : d'.ν = d.ν) :
    fixed_p d' = fixed_p d ∧ ∀ t, fixed_V d' t = fixed_V d t := by
  obtain ⟨hu, hv⟩ := fs_uv_eq hm hm' hβ hG hν
  have hp : fixed_p d' = fixed_p d := by
    funext j x
    simp only [fixed_p, RespData.y, hβ, hν, hu]
  refine ⟨hp, fun t => ?_⟩
  simp only [fixed_V, RespData.y, hp, fs_G_eq hG, hβ, hν, hv]

/-- The moment `J(0)` is proportional to the mass. -/
private theorem fs_J_eq {d d' : RespData l} (hm : 0 < d.m) (hm' : 0 < d'.m) (hβ : d'.β = d.β)
    (hG : d'.G = d.G) (hν : d'.ν = d.ν) : d'.J 0 / d'.m = d.J 0 / d.m := by
  have hC : d'.C = d.C := by
    ext a b
    simp only [RespData.C, RespData.y, Matrix.of_apply, hβ, hG, hν]
  have hterm : ∀ (b N cx cz : ℝ), b ≠ 0 →
      cz / b * (N / (b * (cx / b) * (cz / b))) ^ 2 / b = cz * N ^ 2 / (cx * cz) ^ 2 := by
    intro b N cx cz hb
    rw [mul_div_cancel₀ cx hb]
    by_cases hz : cz = 0
    · simp [hz]
    by_cases hx : cx = 0
    · simp [hx]
    field_simp
  have key : ∀ e : RespData l, 0 < e.m → e.β = d.β → e.C = d.C → e.ν = d.ν → ∀ a b : Site l,
      e.mass b * e.rho a b ^ (2 * 0) * e.D a b ^ 2 * e.m⁻¹ =
        (d.β * d.y b ^ 2) * (‖d.C a b‖ ^ 2) ^ 2 /
          ((d.β * d.y a ^ 2) * (d.β * d.y b ^ 2)) ^ 2 := by
    intro e he heβ heC heν a b
    have hmass : ∀ x, e.mass x = d.β * d.y x ^ 2 / e.m := fun x => by
      simp only [RespData.mass, RespData.h, RespData.y, heβ, heν, div_mul_eq_mul_div]
    simp only [mul_zero, pow_zero, mul_one, RespData.D, heC, hmass, ← div_eq_mul_inv]
    exact hterm _ _ _ _ he.ne'
  have hsup : ∀ e : RespData l, 0 < e.m → e.β = d.β → e.C = d.C → e.ν = d.ν →
      e.J 0 / e.m = ⨆ a : Site l, ∑ b, (d.β * d.y b ^ 2) * (‖d.C a b‖ ^ 2) ^ 2 /
        ((d.β * d.y a ^ 2) * (d.β * d.y b ^ 2)) ^ 2 := by
    intro e he heβ heC heν
    unfold RespData.J
    rw [div_eq_mul_inv, Real.iSup_mul_of_nonneg (inv_nonneg.2 he.le)]
    refine iSup_congr fun a => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => key e he heβ heC heν a b
  rw [hsup d' hm' hβ hC hν, hsup d hm rfl rfl rfl]

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The corrected root at a join of the `ℰ`-process is that of the size `γ⁻¹`. -/
private theorem fs_postE (E 𝔪 γ 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ)) :
    stagePostE E 𝔪 γ 𝔟 m g ℰ k ω j ν = Anderson2D.Stage.stagePostE E γ⁻¹ 𝔟 m g ℰ k ω j ν := by
  classical
  unfold stagePostE Anderson2D.Stage.stagePostE
  refine congrArg (Option.bind ν) (funext fun _ => ?_)
  have e : stagePreOfE E 𝔪 γ m g ℰ k ω j ν =
      ⟨𝔪 / m.im, (Anderson2D.Stage.stagePreOfE E γ⁻¹ m g ℰ k ω j ν).β,
        (Anderson2D.Stage.stagePreOfE E γ⁻¹ m g ℰ k ω j ν).G,
        (Anderson2D.Stage.stagePreOfE E γ⁻¹ m g ℰ k ω j ν).ν⟩ := by
    simp only [stagePreOfE, baseData, Anderson2D.Stage.stagePreOfE, Anderson2D.Stage.baseData,
      one_div, inv_inv]
  rw [e]
  exact if_congr (fs_mass_jump _ _ _ _).1 (by rw [(fs_mass_jump _ _ _ _).2]) rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The roots at the joins are those of the size `γ⁻¹`. -/
private theorem fs_preRootE (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j =
      Anderson2D.Stage.stagePreRootE E γ⁻¹ 𝔟 ρ m g ℰ k ω j := by
  induction j with
  | zero => simp only [stagePreRootE, Anderson2D.Stage.stagePreRootE, one_div, inv_inv]
  | succ j ih =>
    simp only [stagePreRootE, Anderson2D.Stage.stagePreRootE, ih, fs_postE, one_div, inv_inv]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The roots at the nodes are those of the size `γ⁻¹`. -/
private theorem fs_rootE (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i = Anderson2D.Stage.stageRootE E γ⁻¹ 𝔟 ρ m g ℰ k ω i := by
  unfold stageRootE Anderson2D.Stage.stageRootE
  simp only [fs_preRootE, fs_postE, one_div, inv_inv]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The roots of the run of one stage are those of the size `γ⁻¹`. -/
private theorem fs_runE (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) :
    stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i = Anderson2D.Stage.stageRunE E γ⁻¹ 𝔟 ρ m g ℰ k ω j i := by
  simp only [stageRunE, Anderson2D.Stage.stageRunE, fs_preRootE, fs_postE, one_div, inv_inv]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The states of the run of one stage are those of the size `γ⁻¹`, up to the mass. -/
private theorem fs_runData (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hY : 0 < m.im) :
    (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).β =
        (Anderson2D.Stage.stageRunDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω j i).β ∧
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).G =
        (Anderson2D.Stage.stageRunDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω j i).G ∧
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).ν =
        (Anderson2D.Stage.stageRunDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω j i).ν ∧
      0 < (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).m ∧
      0 < (Anderson2D.Stage.stageRunDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω j i).m := by
  have e : (1 : ℝ) / γ⁻¹ = γ := by rw [one_div, inv_inv]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [stageRunDataE, Anderson2D.Stage.stageRunDataE, AndersonEdge.baseData,
      Anderson2D.Stage.baseData, e]
  · simp only [stageRunDataE, Anderson2D.Stage.stageRunDataE, AndersonEdge.baseData,
      Anderson2D.Stage.baseData, fs_runE, e]
  · simp only [stageRunDataE, Anderson2D.Stage.stageRunDataE, AndersonEdge.baseData,
      Anderson2D.Stage.baseData, fs_runE, e]
  · simp only [stageRunDataE, AndersonEdge.baseData]
    positivity
  · simp only [Anderson2D.Stage.stageRunDataE, Anderson2D.Stage.baseData, e]
    positivity

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The local resolvent of the run is that of the size `γ⁻¹`. -/
private theorem fs_localG (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (Z : Site l → ℝ) :
    (stageLocalE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i Z).G =
      (Anderson2D.Stage.stageLocalE E γ⁻¹ 𝔟 ρ m g ℰ k ω j i Z).G := by
  have e : (1 : ℝ) / γ⁻¹ = γ := by rw [one_div, inv_inv]
  simp only [stageLocalE, Anderson2D.Stage.stageLocalE, AndersonEdge.baseData,
    Anderson2D.Stage.baseData, fs_rootE, e]

end

/-! ### One step of the shifted resolvents -/

/-- §18.3 [sec:mixture]: `fixed_runStep` at the constants `fixed_C₁`, `fixed_A₁`, `fixed_CW` of one
step of the shifted resolvents. -/
theorem fixed_runStep_at (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E 𝔪 γ 𝔟 ρ V : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i : ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) (h1 : k r ≤ i) (h2 : i < k (r + 1)) (hV1 : V⁻¹ ≤ m.im) (hV2 : m.im ≤ V)
    (hlV : (l : ℝ) ^ 2 ≤ V) (hrem : (remVar γ (gridTime g i))⁻¹ ≤ V)
    (hfield : ‖m‖ + m.im + 2 / m.im ≤ V) (hρ : 0 < ρ)
    (hρV : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)) :
    let d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i
    let d' := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)
    let F : ℝ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ := fun v =>
      stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fixed_X v) i
    let w : Site l → ℂ := fun y => ((drawAt ω i y : ℝ) : ℂ)
    (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome → fixed_Good m d →
    (∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ fixed_CW * (d.J 0 / d.m)) ∧
    (∀ v, 0 ≤ v → ∀ a b : Site l, ContDiffAt ℝ 2 (fun Z => F v Z a b) (gridX g γ i ω) ∧
      (∀ y y', ‖stageHess (F v) (gridX g γ i ω) a b y y'‖ ≤ fixed_C₁ * V ^ fixed_A₁) ∧
      ∀ j, ((Real.sqrt (remVar γ (gridTime g i)) : ℝ) : ℂ) *
          fderiv ℝ (fun Z => F v Z a b) (gridX g γ i ω) (Pi.single j 1) =
        -(fixed_G d v * diagonal (fixed_p d j) * fixed_G d v) a b) ∧
    (i < n → ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / fixed_C₁ * V ^ (-fixed_A₁) * ρ →
      (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)).isSome ∧ (∀ x, ‖d'.ν x - d.ν x‖ ≤ ρ / m.im) ∧
      ∀ v, 0 ≤ v → ∀ a b : Site l, ‖fixed_G d' v a b - fixed_G d v a b‖ ≤ ρ ∧
        ‖fixed_G d' v a b - fixed_G d v a b -
          ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
            (fixed_G d v * fixed_V d v * fixed_G d v) a b -
          (((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) • ∑ y, w y •
            of fun a b => fderiv ℝ (fun Z => F v Z a b) (gridX g γ i ω) (Pi.single y 1)) a b -
          ((g.stepVarN γ i / 2 : ℝ) : ℂ) * (w ⬝ᵥ (stageHess (F v) (gridX g γ i ω) a b *ᵥ w) -
            (stageHess (F v) (gridX g γ i ω) a b).trace)‖ ≤
          fixed_C₁ * V ^ fixed_A₁ * (‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 +
            (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ))) := by
  intro d d' F w hsome hgood
  have e : (1 : ℝ) / γ⁻¹ = γ := by rw [one_div, inv_inv]
  have H := Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.2 l E γ⁻¹ 𝔟 ρ V
    m g ℰ k ω r i hs hk (inv_pos.2 hγ) hY h𝔟 h1 h2 hV1 hV2 hlV (by rw [e]; exact hrem) hfield hρ
    hρV
  simp only [e] at H
  obtain ⟨hβ, hG, hν, hm, hm'⟩ := fs_runData E 𝔪 γ 𝔟 ρ m g ℰ k ω r i h𝔪 hγ hY
  obtain ⟨hβ2, hG2, hν2, hm2, hm2'⟩ := fs_runData E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1) h𝔪 hγ hY
  have hQ : fixed_Good m (Anderson2D.Stage.stageRunDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω r i) := by
    refine ⟨?_, ?_⟩
    · rw [← hG, ← hβ]
      exact hgood.1
    · rw [← hν]
      exact hgood.2
  have hS : (Anderson2D.Stage.stageRunE E γ⁻¹ 𝔟 ρ m g ℰ k ω r i).isSome := by
    rw [← fs_runE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i]
    exact hsome
  obtain ⟨H1, H2, H3⟩ := H hS hQ
  have huv := fs_uv_eq hm'.ne' hm.ne' hβ hG hν
  have hpV := fs_pV_eq hm'.ne' hm.ne' hβ hG hν
  have hu : d.u = (Anderson2D.Stage.stageRunDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω r i).u := huv.1
  have hJ : d.J 0 / d.m = (Anderson2D.Stage.stageRunDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω r i).J 0 /
      (Anderson2D.Stage.stageRunDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω r i).m := fs_J_eq hm' hm hβ hG hν
  have hGd : ∀ v, fixed_G d v =
      fixed_G (Anderson2D.Stage.stageRunDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω r i) v := fs_G_eq hG
  have hGd' : ∀ v, fixed_G d' v =
      fixed_G (Anderson2D.Stage.stageRunDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω r (i + 1)) v := fs_G_eq hG2
  have hp : fixed_p d = fixed_p (Anderson2D.Stage.stageRunDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω r i) := hpV.1
  have hVd : ∀ v, fixed_V d v =
      fixed_V (Anderson2D.Stage.stageRunDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω r i) v := hpV.2
  have hF : ∀ v, F v =
      Anderson2D.Stage.stageObsFnE E γ⁻¹ 𝔟 ρ m g ℰ k ω r (fixed_X v) i := fun v => by
    funext Z
    simp only [F, stageObsFnE, Anderson2D.Stage.stageObsFnE, fixed_X]
    exact fs_G_eq (fs_localG E 𝔪 γ 𝔟 ρ m g ℰ k ω r i Z) v
  refine ⟨fun x => ?_, fun v hv a b => ?_, fun hin hstep => ?_⟩
  · rw [hu, hJ]
    exact H1 x
  · obtain ⟨h2a, h2b, h2c⟩ := H2 v hv a b
    rw [hF v]
    refine ⟨h2a, h2b, fun j => ?_⟩
    rw [hGd v, hp]
    exact h2c j
  · obtain ⟨h3a, h3b, h3c⟩ := H3 hin hstep
    refine ⟨?_, fun x => ?_, fun v hv a b => ?_⟩
    · rw [fs_runE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)]
      exact h3a
    · have hνd : d.ν = (Anderson2D.Stage.stageRunDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω r i).ν := hν
      have hνd' : d'.ν = (Anderson2D.Stage.stageRunDataE E γ⁻¹ 𝔟 ρ m g ℰ k ω r (i + 1)).ν := hν2
      rw [hνd, hνd']
      exact h3b x
    · rw [hF v, hGd v, hGd' v, hVd v]
      exact h3c v hv a b

/-! ### The tests of the fixed shifts -/

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
variable (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)

/-- The node condition of the stop of the tests: the root exists and the state is good. -/
def fixed_OK {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  (stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i).isSome ∧ fixed_Good m (stageData E 𝔪 γ 𝔟 ρ m g c k ω i)

/-- The coefficient of the scalar test of stage `r` for the shift `v` and the vectors `x, x'`: the
stopped derivative `⟨x, ∂_yG^v x'⟩`. -/
def fixed_q {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (r : ℕ) (v : ℝ)
    (x x' : Site l → ℝ) (i : ℕ) (y : Site l) (ω : GridSpace (Site l) n Ωs) : ℂ :=
  (fun a => (x a : ℂ)) ⬝ᵥ (stepTestBound_B E 𝔪 γ 𝔟 ρ m g c k (fixed_OK E 𝔪 γ 𝔟 ρ m g k c) r
    (fixed_X v) i y ω *ᵥ fun a => (x' a : ℂ))

/-- The scalar tests of stage `r`: for each shift, each dyadic level `τ` and each pair of averages
of atoms, the martingale of the pair is below `τ/128` while its bracket is at most `4Θ^{10}βτ⁴`. -/
def fixed_ST {κ : Type} (Θ : ℝ) (R : ℕ) (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (r : ℕ)
    (ω : GridSpace (Site l) n Ωs) (v : ℝ) (e : ℤ) : Prop :=
  let β := m.im ^ 2 * remVar γ (gridTime g (k r))
  let τ : ℝ := 2 ^ e
  Θ ^ 1000 * (β * τ ^ 2) ≤ 1 →
  ∀ u u' : Fin (fixed_m Θ β τ) → fixed_Lab R (Site l), ∀ k₂, k r ≤ k₂ → k₂ ≤ k (r + 1) →
    let q := fixed_q E 𝔪 γ 𝔟 ρ m g k c r v (fixed_avg u) (fixed_avg u')
    ∑ i ∈ Finset.Ico (k r) k₂, g.stepVarN γ i * ∑ y, ‖q i y ω‖ ^ 2 ≤
      4 * (Θ ^ 10 * (β * τ ^ 4)) →
    ‖∑ i ∈ Finset.Ico (k r) k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) *
      ∑ y, ((drawAt ω i y : ℝ) : ℂ) * q i y ω‖ < τ / 128

/-- The tests of the fixed shifts at stage `r`: bounded draws, small second-order sums, and the
scalar tests. -/
def fixed_T (Θ : ℝ) (R : ℕ) (tolχ : ℝ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (r : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ)) []
      ((fixed_vs l).map fixed_X) 1 tolχ ω r ∧
    ∀ v ∈ fixed_vs l, ∀ e ∈ Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2),
      fixed_ST E 𝔪 γ 𝔟 ρ m g k Θ R (oneCell ℰ) r ω v e}

/-- The tests read the corrections only at the joins up to their stage. -/
theorem fixed_causal (hk : StrictMono k) (Θ : ℝ) (R : ℕ) (tolχ : ℝ) :
    TestCausalE (fixed_T (l := l) (Ωs := Ωs) E 𝔪 γ 𝔟 ρ m g k Θ R tolχ) := by
  intro ℰ ℰ' j ω h
  have hcell : (oneCell ℰ).cell = (oneCell ℰ').cell := by simp only [oneCell]
  have h' : ∀ j' ≤ j, (oneCell ℰ).V j' ω = (oneCell ℰ').V j' ω ∧
      (oneCell ℰ).Φ j' ω = (oneCell ℰ').Φ j' ω := fun j' hj' =>
    ⟨by simp only [oneCell], by simp only [oneCell, h j' hj']⟩
  obtain ⟨-, hN⟩ := stepTestProb_node_causal E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') hcell k hk ω j
    h'
  have hF := fun i hi hi' => (stepTestProb_local_causal E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') hcell
    k hk ω j h' i hi hi').2
  have hOK : ∀ r, r < k (j + 1) - k j → (AndersonEdge.fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω
      (k j + r) ↔ AndersonEdge.fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ') ω (k j + r)) :=
    fun r hr => by
      obtain ⟨h1, h2⟩ := hN (k j + r) (by omega) (by omega)
      simp only [AndersonEdge.fixed_OK, h1, h2]
  have hST := stepTestProb_stageTestOK_congr E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') k hk _ _ []
    ((fixed_vs l).map fixed_X) 1 tolχ ω j hOK hF
  have hstop := stepTestProb_stop_congr k j hOK
  have hB : ∀ v i y, i < k (j + 1) →
      stepTestBound_B E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k
        (AndersonEdge.fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ)) j (fixed_X v) i y ω =
      stepTestBound_B E 𝔪 γ 𝔟 ρ m g (oneCell ℰ') k
        (AndersonEdge.fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ')) j (fixed_X v) i y ω := by
    intro v i y hi
    unfold AndersonEdge.stepTestBound_B
    rw [hstop]
    by_cases hc : k j ≤ i
    · rw [hF i hc hi]
    · simp only [hc, false_and, ↓reduceIte]
  have hq : ∀ v x x' i y, i < k (j + 1) →
      AndersonEdge.fixed_q E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) j v x x' i y ω =
        AndersonEdge.fixed_q E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ') j v x x' i y ω :=
    fun v x x' i y hi => by simp only [AndersonEdge.fixed_q, hB v i y hi]
  have key : ∀ v e, AndersonEdge.fixed_ST E 𝔪 γ 𝔟 ρ m g k Θ R (oneCell ℰ) j ω v e ↔
      AndersonEdge.fixed_ST E 𝔪 γ 𝔟 ρ m g k Θ R (oneCell ℰ') j ω v e := by
    intro v e
    unfold AndersonEdge.fixed_ST
    refine forall_congr' fun _ => forall_congr' fun u => forall_congr' fun u' =>
      forall_congr' fun k₂ => forall_congr' fun _ => forall_congr' fun h2 => ?_
    have e1 : ∀ i ∈ Finset.Ico (k j) k₂, i < k (j + 1) := fun i hi =>
      (Finset.mem_Ico.1 hi).2.trans_le h2
    have e2 : ∑ i ∈ Finset.Ico (k j) k₂, g.stepVarN γ i * ∑ y,
          ‖AndersonEdge.fixed_q E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) j v (fixed_avg u) (fixed_avg u')
            i y ω‖ ^ 2 =
        ∑ i ∈ Finset.Ico (k j) k₂, g.stepVarN γ i * ∑ y,
          ‖AndersonEdge.fixed_q E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ') j v (fixed_avg u) (fixed_avg u')
            i y ω‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi => by simp only [hq _ _ _ i _ (e1 i hi)]
    have e3 : ∑ i ∈ Finset.Ico (k j) k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) *
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) * AndersonEdge.fixed_q E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) j v
            (fixed_avg u) (fixed_avg u') i y ω =
        ∑ i ∈ Finset.Ico (k j) k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) *
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) * AndersonEdge.fixed_q E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ') j v
            (fixed_avg u) (fixed_avg u') i y ω :=
      Finset.sum_congr rfl fun i hi => by simp only [hq _ _ _ i _ (e1 i hi)]
    simp only
    rw [e2, e3]
  simp only [AndersonEdge.fixed_T, Set.mem_ofPred_eq, hST, key]

/-- The node condition of the tests is measurable for the past at its node. -/
theorem fixed_OK_meas {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ)
    (hk : Monotone k) (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (i : ℕ) :
    MeasurableSet[gridPast i] {ω | fixed_OK E 𝔪 γ 𝔟 ρ m g k c ω i} := by
  obtain ⟨hS, hG, hν⟩ := stageData_measurable E 𝔪 γ 𝔟 ρ m g c k hk hΦ hV i
  set β := m.im ^ 2 * remVar γ (gridTime g i) with hβ
  have hβe : ∀ ω, (stageData E 𝔪 γ 𝔟 ρ m g c k ω i).β = β := fun ω => by
    simp only [stageData]
    split_ifs <;> simp only [AndersonEdge.clData, AndersonEdge.baseData, hβ]
  have hcl : IsClosed {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
      OpNormLe (analyticQ q.1 β) (1 / 4) ∧ ∀ x, ‖q.2 x - m / (m.im : ℂ)‖ ≤ 1 / 2} := by
    have hQc : Continuous fun q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) => analyticQ q.1 β := by
      refine continuous_matrix fun a b => ?_
      simp only [analyticQ, of_apply]
      exact continuous_const.mul ((continuous_fst.matrix_elem a b).pow 2)
    refine IsClosed.and ?_ ?_
    · have e : {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
          OpNormLe (analyticQ q.1 β) (1 / 4)} =
          ⋂ x : Site l → ℂ, {q | ∑ a, ‖(analyticQ q.1 β *ᵥ x) a‖ ^ 2 ≤
            (1 / 4) ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
        ext q; simp [OpNormLe]
      change IsClosed {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
        OpNormLe (analyticQ q.1 β) (1 / 4)}
      rw [e]
      refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
      have h1 : Continuous fun q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) =>
        analyticQ q.1 β *ᵥ x := Continuous.matrix_mulVec hQc continuous_const
      fun_prop
    · have e : {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
          ∀ x, ‖q.2 x - m / (m.im : ℂ)‖ ≤ 1 / 2} =
          ⋂ x, {q | ‖q.2 x - m / (m.im : ℂ)‖ ≤ 1 / 2} := by
        ext q; simp
      change IsClosed {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
          ∀ x, ‖q.2 x - m / (m.im : ℂ)‖ ≤ 1 / 2}
      rw [e]
      exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
  have e : {ω : GridSpace (Site l) n Ωs | AndersonEdge.fixed_OK E 𝔪 γ 𝔟 ρ m g k c ω i} =
      {ω | (stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i).isSome = true} ∩
        (fun ω => ((stageData E 𝔪 γ 𝔟 ρ m g c k ω i).G, (stageData E 𝔪 γ 𝔟 ρ m g c k ω i).ν)) ⁻¹'
          {q | OpNormLe (analyticQ q.1 β) (1 / 4) ∧ ∀ x, ‖q.2 x - m / (m.im : ℂ)‖ ≤ 1 / 2} := by
    ext ω
    simp only [AndersonEdge.fixed_OK, fixed_Good, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage, hβe]
  rw [e]
  exact (hS (measurableSet_singleton true)).inter ((hG.prodMk hν) hcl.measurableSet)

end

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
variable (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
variable {E 𝔪 γ 𝔟 ρ m g k}

/-- The coefficients of the scalar tests are adapted. -/
private theorem fs_q_meas {κ : Type} {c : StageCorr l (GridSpace (Site l) n Ωs) κ}
    (hk : Monotone k) (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0) (r : ℕ) (v : ℝ)
    (x x' : Site l → ℝ) (i : ℕ) (y : Site l) :
    Measurable[gridPast i] (AndersonEdge.fixed_q E 𝔪 γ 𝔟 ρ m g k c r v x x' i y) := by
  have hB := stb_B_meas E 𝔪 γ 𝔟 ρ m g c k (AndersonEdge.fixed_OK E 𝔪 γ 𝔟 ρ m g k c) r hk hΦ hV
    hY (fun i => AndersonEdge.fixed_OK_meas E 𝔪 γ 𝔟 ρ m g k c hk hΦ hV i) (fixed_borel v) i y
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
  unfold AndersonEdge.fixed_q
  simp only [dotProduct, mulVec]
  exact Finset.measurable_sum _ fun a _ => measurable_const.mul
    (Finset.measurable_sum _ fun b _ => (stp_meas_matrix.1 hB a b).mul_const _)

/-- The tests of stage `r` are measurable for the past at the end of the stage. -/
theorem fixed_T_meas (hk : StrictMono k) (hY : m.im ≠ 0) {Θ : ℝ} {R : ℕ} {tolχ : ℝ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hℰ : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (r : ℕ)
    (hreg : ∀ X ∈ (fixed_vs l).map fixed_X, ∀ ω i, k r ≤ i →
      i < k r + stageStop (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r X i Z a b)
        (gridX g γ i ω)) :
    MeasurableSet[gridPast (k (r + 1))] (fixed_T E 𝔪 γ 𝔟 ρ m g k Θ R tolχ ℰ r) := by
  have hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).Φ j ω i := fun j _ => hℰ j
  have hV : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).V j ω i := fun _ _ =>
    measurable_const
  have hOK := fun i =>
    AndersonEdge.fixed_OK_meas E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) hk.monotone hΦ hV i
  have h1 := stepTestProb_stageTestOK_measurable E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV hY
    (AndersonEdge.fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ)) [] ((fixed_vs l).map fixed_X) 1 tolχ r
    (fun i hi => gridPast_mono hi.le _ (hOK i)) (by simp)
    (fun X hX => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hX
      exact fixed_borel v) (by simp) hreg
  have hqm := fun v x x' i (hi : i < k (r + 1)) y =>
    (fs_q_meas (E := E) (𝔪 := 𝔪) (γ := γ) (𝔟 := 𝔟) (ρ := ρ) (g := g) hk.monotone hΦ hV hY r v
      x x' i y).mono (gridPast_mono hi.le) le_rfl
  have hdm := fun i (hi : i < k (r + 1)) (y : Site l) => stp_drawAt_meas (Ωs := Ωs) hi y
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (r + 1))
  have hset : ∀ L : List ℝ, {ω : GridSpace (Site l) n Ωs | ∀ v ∈ L,
      ∀ e ∈ Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2),
        AndersonEdge.fixed_ST E 𝔪 γ 𝔟 ρ m g k Θ R (oneCell ℰ) r ω v e} = ⋂ v ∈ {v | v ∈ L},
      {ω | ∀ e ∈ Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2),
        AndersonEdge.fixed_ST E 𝔪 γ 𝔟 ρ m g k Θ R (oneCell ℰ) r ω v e} := fun L => by
    ext ω; simp
  have hT := h1.inter (s₂ := {ω : GridSpace (Site l) n Ωs | ∀ v ∈ fixed_vs l,
      ∀ e ∈ Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2),
        AndersonEdge.fixed_ST E 𝔪 γ 𝔟 ρ m g k Θ R (oneCell ℰ) r ω v e}) ?_
  · exact hT
  rw [hset]
  refine MeasurableSet.biInter (List.finite_toSet _).countable fun v _ => ?_
  refine measurableSet_setOfPred.2
    (Measurable.forall fun e => Measurable.imp measurable_const ?_)
  unfold AndersonEdge.fixed_ST
  refine Measurable.imp measurable_const (Measurable.forall fun u => Measurable.forall fun u' =>
    Measurable.forall fun k₂ => ?_)
  by_cases h2 : k₂ ≤ k (r + 1)
  · have e1 : ∀ i ∈ Finset.Ico (k r) k₂, i < k (r + 1) := fun i hi =>
      (Finset.mem_Ico.1 hi).2.trans_le h2
    refine Measurable.imp measurable_const (Measurable.imp measurable_const (Measurable.imp
      (measurableSet_setOfPred.1 (measurableSet_le ?_ measurable_const))
      (measurableSet_setOfPred.1 (measurableSet_lt ?_ measurable_const))))
    · exact Finset.measurable_sum _ fun i hi => measurable_const.mul
        (Finset.measurable_sum _ fun y _ => (hqm _ _ _ i (e1 i hi) y).norm.pow_const 2)
    · exact (Finset.measurable_sum _ fun i hi => measurable_const.mul
        (Finset.measurable_sum _ fun y _ => (Complex.measurable_ofReal.comp
          (hdm i (e1 i hi) y)).mul (hqm _ _ _ i (e1 i hi) y))).norm
  · simp only [h2, false_implies, implies_true]
    exact measurable_const

/-- The failure bound of the tests of stage `r`. -/
theorem fixed_T_fail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (hk : StrictMono k) (hY : 0 < m.im) (hγ : 0 < γ) (h𝔪 : 0 < 𝔪) {Θ : ℝ} (hΘ : 0 < Θ) {R : ℕ}
        {tolχ : ℝ}
    (hχ : 0 < tolχ) {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hℰ : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (r : ℕ) {K M κ₀ : ℝ}
    (hM : ∀ i, g.stepVarN γ i ≤ M) (hκ₀ : 0 ≤ κ₀)
    (hβ : 0 < m.im ^ 2 * remVar γ (gridTime g (k r)))
    (hreg : ∀ X ∈ (fixed_vs l).map fixed_X, ∀ ω i, k r ≤ i →
      i < k r + stageStop (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r X i Z a b)
        (gridX g γ i ω))
    (hhess : ∀ X ∈ (fixed_vs l).map fixed_X, ∀ ω i, k r ≤ i →
      i < k r + stageStop (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b y y' : Site l,
      ‖stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r X i) (gridX g γ i ω) a b y y'‖ ≤
        K)
    (hunion : let β := m.im ^ 2 * remVar γ (gridTime g (k r))
      ∀ e : ℤ, Θ ^ 1000 * (β * ((2 : ℝ) ^ e) ^ 2) ≤ 1 →
        (Fintype.card (fixed_Lab R (Site l)) : ℝ) ^ (2 * fixed_m Θ β (2 ^ e)) *
          (4 * Real.exp (-(1 / (524288 * (Θ ^ 10 * (β * ((2 : ℝ) ^ e) ^ 2)))))) ≤ κ₀) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k r))
      (fixed_T E 𝔪 γ 𝔟 ρ m g k Θ R tolχ ℰ r)ᶜ
      (2 * Fintype.card (Site l) * (∑ i ∈ Finset.Ico (k r) (min (k (r + 1)) n),
          Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2)) +
        (2 * (l : ℝ) ^ 2 + 2) * (Fintype.card (Site l) ^ 2 *
          (8 * (M * γ * Fintype.card (Site l) ^ 2 * K ^ 2) / tolχ ^ 2)) +
        (2 * (l : ℝ) ^ 2 + 2) * ((2 * (l : ℝ) ^ 2 + 1) * κ₀)) := by
  classical
  have hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).Φ j ω i := fun j _ => hℰ j
  have hV : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).V j ω i := fun _ _ =>
    measurable_const
  have hOK := fun i =>
    AndersonEdge.fixed_OK_meas E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) hk.monotone hΦ hV i
  set OK := AndersonEdge.fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) with hOKd
  set β := m.im ^ 2 * remVar γ (gridTime g (k r)) with hβd
  set I := Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2) with hI
  have hIc : I.card = 2 * l ^ 2 + 1 := by
    rw [hI, Int.card_Icc]
    have e : (l : ℤ) ^ 2 + 1 - -(l : ℤ) ^ 2 = ((2 * l ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, Int.toNat_natCast]
  have hlen : (fixed_vs l).length = 2 * l ^ 2 + 2 := by
    simp only [fixed_vs, List.length_cons, List.length_map, Finset.length_toList]
    rw [← hI, hIc]
  -- draws and second-order sums
  have h1 := stb_stageFail P E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV hY.ne' hγ h𝔪 OK hOK []
    ((fixed_vs l).map fixed_X) (by simp)
    (fun X hX => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hX
      exact fixed_borel v) (tol := 1) (tolχ := tolχ) (θ := 1)
    (T := |gridTime g (k (r + 1)) - gridTime g (k r)| + 1) (K := K) (M := M) r one_pos hχ one_pos
    (by positivity) (by linarith [le_abs_self (gridTime g (k (r + 1)) - gridTime g (k r))]) hM
    (by simp) hreg (by simp) hhess
  simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero, List.length_map, hlen] at h1
  -- one scalar test
  set x := ∑ i ∈ Finset.range n, g.stepVarN γ i ^ (-(1 / 12 : ℝ)) with hx
  let S : ℝ → ℤ → Set (GridSpace (Site l) n Ωs) := fun v e =>
    {ω | StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k OK [] ((fixed_vs l).map fixed_X) 1 tolχ
      ω r ∧ ¬ AndersonEdge.fixed_ST E 𝔪 γ 𝔟 ρ m g k Θ R (oneCell ℰ) r ω v e}
  have h2 : ∀ v e, Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k r))
      (S v e) κ₀ := by
    intro v e
    set τ : ℝ := 2 ^ e with hτd
    have hτ : 0 < τ := by positivity
    by_cases hcond : Θ ^ 1000 * (β * τ ^ 2) ≤ 1
    swap
    · refine stb_jfb_mono (A := S v e) (B := ∅) ?_ ?_
      · rintro ω ⟨-, h⟩
        exact absurd (fun h' => absurd h' hcond) h
      · intro A _
        simp
    set N := fixed_m Θ β τ with hN
    set σ := Real.sqrt (4 * (Θ ^ 10 * (β * τ ^ 4))) with hσd
    have hσ2 : σ ^ 2 = 4 * (Θ ^ 10 * (β * τ ^ 4)) := Real.sq_sqrt (by positivity)
    have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
    have hone : ∀ uu : (Fin N → fixed_Lab R (Site l)) × (Fin N → fixed_Lab R (Site l)),
        Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k r)) _ _ := fun uu =>
      fixed_scalar_fail P g (γ := γ) (σ := σ) (t := τ / 256) (x := x) hγ hσ
        (by positivity) (hk.monotone (Nat.le_succ r))
        (fun i y ω => AndersonEdge.fixed_q E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r v (fixed_avg uu.1)
          (fixed_avg uu.2) i y ω)
        (fun i _ y => fs_q_meas hk.monotone hΦ hV hY.ne' r v _ _ i y)
    have hU := stb_jfb_iUnion (fun _ => by positivity) hone
    refine stb_jfb_le ?_ (stb_jfb_mono ?_ hU)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
      refine le_trans (le_of_eq ?_) (hunion e hcond)
      rw [Fintype.card_fun, Fintype.card_fin, hσ2, two_mul (fixed_m _ _ _), pow_add]
      push_cast
      have e1 : -(τ / 256) ^ 2 / (2 * (4 * (Θ ^ 10 * (β * τ ^ 4)))) =
          -(1 / (524288 * (Θ ^ 10 * (β * τ ^ 2)))) := by
        field_simp
        norm_num
      rw [e1]
    · rintro ω ⟨hst, h⟩
      unfold AndersonEdge.fixed_ST at h
      simp only at h
      push Not at h
      obtain ⟨-, u, u', k₂, hk1, hk2, hbr, hbig⟩ := h
      refine Set.mem_iUnion.2 ⟨(u, u'), ?_⟩
      refine ⟨fun i hi1 hi2 => ?_, k₂, hk1, hk2, ?_, ?_⟩
      · by_cases his : i < k r + stageStop (OK ω) k r
        · right
          intro y
          have hin : ∀ i ∈ Finset.range n, 0 ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ)) :=
            fun i _ => Real.rpow_nonneg (stb_stepVar g hγ.le i).1 _
          rcases Nat.lt_or_ge i n with hn | hn
          · exact (hst.1 i hi1 his hn y).trans
              (Finset.single_le_sum hin (Finset.mem_range.2 hn))
          · have : drawAt ω i y = 0 := by
              unfold drawAt
              simp [Nat.not_lt.2 hn]
            rw [this, abs_zero]
            exact Finset.sum_nonneg hin
        · left
          intro y
          have : ¬ (k r ≤ i ∧ i < k r + stageStop (OK ω) k r) := fun h => his h.2
          simp only [AndersonEdge.fixed_q, AndersonEdge.stepTestBound_B, ← hOKd, this,
            ↓reduceIte, zero_mulVec, dotProduct_zero]
      · rw [hσ2]; exact hbr
      · refine le_trans (le_of_eq ?_) hbig
        ring
  -- the union over the shifts and the levels
  have hU := stb_jfb_iUnion (ι := Fin (fixed_vs l).length × I)
    (A := fun z => S ((fixed_vs l).get z.1) z.2) (fun _ => hκ₀) (fun z => h2 _ _)
  have hcard : ∑ _z : Fin (fixed_vs l).length × I, κ₀ =
      (2 * (l : ℝ) ^ 2 + 2) * ((2 * (l : ℝ) ^ 2 + 1) * κ₀) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hlen,
      Fintype.card_coe, hIc, nsmul_eq_mul]
    push_cast
    ring
  rw [hcard] at hU
  have hK0 : 0 ≤ M := (stb_stepVar g hγ.le 0).1.trans (hM 0)
  refine stb_jfb_le (le_of_eq ?_) (stb_jfb_mono ?_ (stb_jfb_union ?_ (by positivity) h1 hU))
  · push_cast
    ring
  · intro ω hω
    by_cases hst : StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k OK []
        ((fixed_vs l).map fixed_X) 1 tolχ ω r
    · right
      have h : ¬ ∀ v ∈ fixed_vs l, ∀ e ∈ I,
          AndersonEdge.fixed_ST E 𝔪 γ 𝔟 ρ m g k Θ R (oneCell ℰ) r ω v e := fun h => hω ⟨hst, h⟩
      push Not at h
      obtain ⟨v, hv, e, he, hn⟩ := h
      obtain ⟨z, hz⟩ := List.get_of_mem hv
      refine Set.mem_iUnion.2 ⟨(z, ⟨e, he⟩), hst, ?_⟩
      rw [hz]
      exact hn
    · exact Or.inl hst
  · have : 0 ≤ ∑ i ∈ Finset.Ico (k r) (min (k (r + 1)) n),
        Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    positivity

end

/-! ### The scales and the step hypothesis -/

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The scales of the fixed-shift argument on the stages `k_0 < ⋯ < k_N`, with the constants
`C_p, C_P` of the diagonal and smoothing bounds: `Θ` dominates all constants and logarithms, `W`
the polynomial quantities, `ϖ` is the rate of the remainders of one step. -/
structure fixed_Env (𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ) (N l : ℕ)
    (L₀ Θ W ϖ tolχ Cp CP vlo vhi : ℝ) (R : ℕ) : Prop where
  /-- The joins increase. -/
  hk : StrictMono k
  /-- The last join is a node. -/
  hN : k N ≤ n
  /-- The disorder parameter is at least one. -/
  h𝔪 : 1 ≤ 𝔪
  /-- The variance is positive. -/
  hγ : 0 < γ
  /-- The variance is at most the inverse size. -/
  hγ𝔪 : γ * 𝔪 ≤ 1
  /-- The base scale exceeds one. -/
  h𝔟 : 1 < 𝔟
  /-- The step radius is positive. -/
  hρ : 0 < ρ
  /-- The stages are long. -/
  hL₀ : 1 ≤ L₀
  /-- The stages have length at most `2L₀`. -/
  len : ∀ r < N, L₀ ≤ gridTime g (k (r + 1)) - gridTime g (k r) ∧
    gridTime g (k (r + 1)) - gridTime g (k r) ≤ 2 * L₀
  /-- The diagonal constant is at least one. -/
  hCp : 1 ≤ Cp
  /-- The smoothing constant is nonnegative. -/
  hCP : 0 ≤ CP
  /-- `Θ` dominates the constants. -/
  big : 10 ^ 6 * (Real.exp (2 * L₀) * (Cp * ((1 + CP) * (1 + fixed_CW)))) ≤ Θ
  /-- `Θ` dominates the height `Y`. -/
  hYΘ : m.im ≤ Θ
  /-- `Θ` dominates `1/Y`. -/
  hYΘ' : 1 ≤ Θ * m.im
  /-- `W` dominates `1/Y`. -/
  hVY : W⁻¹ ≤ m.im
  /-- `W` dominates `Y`. -/
  hYV : m.im ≤ W
  /-- `W` dominates the volume. -/
  hlV : (l : ℝ) ^ 2 ≤ W
  /-- `W` dominates the inverse remaining variance. -/
  hβV : ∀ i ≤ k N, (remVar γ (gridTime g i))⁻¹ ≤ W
  /-- `W` dominates the field. -/
  hVm : ‖m‖ + m.im + 2 / m.im ≤ W
  /-- The step radius is small. -/
  hρW : ρ ≤ 1 / (1000 * (4 / 3)) * W ^ (-18 : ℝ)
  /-- The rates are nonnegative. -/
  hϖ : 0 ≤ ϖ ∧ 0 ≤ tolχ
  /-- The errors of one stage are small. -/
  err : (tolχ + ϖ * Θ) * (l : ℝ) ^ 2 ≤ (Θ ^ 2)⁻¹ ∧
    ((tolχ + ϖ * Θ) * (l : ℝ) ^ 2) ^ 2 * (Θ ^ 2 + vhi) ≤ (Θ ^ 2)⁻¹ ∧
    ρ * (l : ℝ) ^ 2 ≤ (Θ ^ 2)⁻¹
  /-- The range of the shifts. -/
  hv : 0 < vlo ∧ 0 < vhi
  /-- The number of dyadic shifts is at most `Θ`, up to a constant. -/
  dyad : ∃ q : ℕ, vhi < vlo * 2 ^ (q + 1) ∧ 1024 * (q : ℝ) ≤ Θ ∧ 2048 * Θ ≤ vhi
  /-- The dyadic shifts are tested. -/
  grid : ∀ v ∈ dyadGrid vlo vhi, v ∈ fixed_vs l
  /-- The levels are tested, with enough atoms. -/
  lev : ∀ r < N, ∀ e : ℤ, 1 ≤ 64 * Θ * (2 : ℝ) ^ e →
    Θ ^ 1000 * (m.im ^ 2 * remVar γ (gridTime g (k r)) * ((2 : ℝ) ^ e) ^ 2) ≤ 1 →
    e ∈ Finset.Icc (-((l : ℤ) ^ 2)) ((l : ℤ) ^ 2) ∧
    2 * fixed_δ Θ (m.im ^ 2 * remVar γ (gridTime g (k r))) (2 ^ e) ^
      (-(1 / 3) : ℝ) ≤ 2 ^ R

/-- The step hypothesis of a good draw: the step lies in the step ball and its remainder is at most
`ϖ` per unit time. -/
def fixed_Stp (γ ρ W ϖ : ℝ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
    ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) <
      1 / fixed_C₁ * W ^ (-fixed_A₁) * ρ ∧
    fixed_C₁ * W ^ fixed_A₁ * (‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 +
      (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤ ϖ * (gridTime g (i + 1) - gridTime g i)

end

/-! ### The numerical record over a frame -/

/-- `n⁴ ≤ 2ⁿ` for `n ≥ 16`. -/
private theorem fs_pow4 (n : ℕ) (hn : 16 ≤ n) : n ^ 4 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by
      have h2 : 16 * (n + 1) ≤ 17 * n := by omega
      have h3 := Nat.pow_le_pow_left h2 4
      rw [mul_pow, mul_pow] at h3
      have h4 : 17 ^ 4 ≤ 2 * 16 ^ 4 := by norm_num
      have h5 := Nat.mul_le_mul_right (n ^ 4) h4
      have h6 : 16 ^ 4 * (n + 1) ^ 4 ≤ 16 ^ 4 * (2 * n ^ 4) := by linarith
      exact Nat.le_of_mul_le_mul_left h6 (by norm_num)
    rw [pow_succ 2 n]
    omega

/-- A dyadic number at most `(l²)⁴` has exponent at most `l²`. -/
private theorem fs_zpow {l : ℕ} (hl : 16 ≤ l) {e : ℤ} (h : (2 : ℝ) ^ e ≤ ((l : ℝ) ^ 2) ^ 4) :
    e ≤ (l : ℤ) ^ 2 := by
  by_contra hc
  have h1 : ((l ^ 2 : ℕ) : ℤ) < e := by push_cast; omega
  have h2 : (2 : ℝ) ^ ((l ^ 2 : ℕ) : ℤ) < 2 ^ e := zpow_lt_zpow_right₀ one_lt_two h1
  rw [zpow_natCast] at h2
  have h3 : ((l ^ 2) ^ 4 : ℕ) ≤ 2 ^ (l ^ 2) := fs_pow4 _ (by nlinarith)
  have h4 : ((l : ℝ) ^ 2) ^ 4 ≤ 2 ^ (l ^ 2) := by exact_mod_cast h3
  linarith

/-- `2^{⌈cΛ⌉} ≥ u^a` when `a ≤ c/2`. -/
private theorem fs_two_rpow {𝔪 c a : ℝ} (h𝔪 : 1 ≤ 𝔪) (hc : 0 ≤ c) (ha : a ≤ c / 2) :
    𝔪 ^ a ≤ 2 ^ ⌈c * Real.log 𝔪⌉₊ := by
  have h0 : 0 < 𝔪 := by linarith
  have hl := Real.log_nonneg h𝔪
  have h1 := Nat.le_ceil (c * Real.log 𝔪)
  have h2 := Real.log_two_gt_d9
  have h3 : a * Real.log 𝔪 ≤ c / 2 * Real.log 𝔪 := mul_le_mul_of_nonneg_right ha hl
  have h4 : 0 ≤ c * Real.log 𝔪 := mul_nonneg hc hl
  have h5 : (0 : ℝ) ≤ ⌈c * Real.log 𝔪⌉₊ := Nat.cast_nonneg _
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos h0 _) (by positivity), Real.log_rpow h0,
    Real.log_pow]
  nlinarith

/-- The side bounds of the frame in the form used below: `u^{64} ≤ l²`. -/
private theorem fs_side {l : ℕ} {𝔪 γ : ℝ} (h𝔪 : 2 ≤ 𝔪) (hγ𝔪 : γ * 𝔪 ≤ 1)
    (hl : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 ∧ 16 ≤ l := by
  have h0 : 0 < 𝔪 := by linarith
  have h64 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 64 = 𝔪 * 𝔪 ^ 63 := by ring
      _ ≤ 𝔪 * (γ * (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hl h0.le
      _ = (γ * 𝔪) * (l : ℝ) ^ 2 := by ring
      _ ≤ 1 * (l : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hγ𝔪 (sq_nonneg _)
      _ = _ := one_mul _
  refine ⟨h64, ?_⟩
  by_contra hc
  have h1 : (l : ℝ) ≤ 15 := by exact_mod_cast (show l ≤ 15 by omega)
  have h2 : (l : ℝ) ^ 2 ≤ 15 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  have h3 : (2 : ℝ) ^ 64 ≤ 𝔪 ^ 64 := pow_le_pow_left₀ (by norm_num) h𝔪 64
  have h4 : (15 : ℝ) ^ 2 < 2 ^ 64 := by norm_num
  linarith

/-- The remaining variance on `[0, 60 log u]`. -/
private theorem fs_rem {𝔪 γ s : ℝ} (h𝔪 : 1 ≤ 𝔪) (hγ : 0 < γ) (hs : s ≤ 60 * Real.log 𝔪) :
    (remVar γ s)⁻¹ ≤ 𝔪 ^ 60 / γ := by
  have h0 : 0 < 𝔪 := by linarith
  have he : Real.exp s ≤ 𝔪 ^ 60 := by
    refine (Real.exp_le_exp.2 hs).trans_eq ?_
    rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h0]
  have e : (remVar γ s)⁻¹ = Real.exp s / γ := by
    simp only [remVar, Real.exp_neg]; field_simp
  rw [e]
  exact div_le_div_of_nonneg_right he hγ.le

section

variable {l n : ℕ}

/-- The least shift `β_{s_w}/2`. -/
def fixed_lo (m : ℂ) (𝔪 γ : ℝ) : ℝ := m.im ^ 2 * remVar γ (60 * Real.log 𝔪) / 2

set_option maxHeartbeats 400000 in -- the numerical record is one declaration
/-- The numerical record of the fixed-shift argument over a frame, at `W = l²`,
`ϖ = tol = (l²)^{−3}`, the highest shift `𝔪^{199}/γ` and the depth `fixed_R B₀ 𝔪`. -/
theorem fixed_env {c₀ C₀ L₀ aρ Cp CP K B₀ 𝔪 γ 𝔟 Θ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hL₀ : 1 ≤ L₀)
    (haρ : 19 ≤ aρ) (hCp : 1 ≤ Cp) (hCP : 0 ≤ CP) (h : fixed_Size K 𝔪 𝔟 Θ)
    (hK1 : 10 ^ 6 * (Real.exp (2 * L₀) * (Cp * ((1 + CP) * (1 + fixed_CW)))) ≤ K)
    (hK2 : 2 * C₀ ≤ K) (hK3 : 1 / c₀ ≤ K) (hK4 : 10 ^ 6 ≤ K)
    (hK5 : 1024 * (8 * B₀ + 281) ≤ K) (hB₀ : 0 ≤ B₀) (hγ : 0 < γ) (hγ𝔪 : γ * 𝔪 ≤ 1)
    (hl : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) (hl' : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) {m : ℂ} (hYlo : c₀ ≤ m.im)
        (hYhi : m.im ≤ C₀ * (2 + Real.log 𝔪))
    (hre : |m.re| ≤ C₀ * (2 + Real.log 𝔪)) {g : GridNodes n} {N : ℕ} {k : ℕ → ℕ} {s₀ : ℝ}
    (hdiv : IsStageDiv g L₀ s₀ (60 * Real.log 𝔪) N k) :
    fixed_Env 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N l L₀ Θ ((l : ℝ) ^ 2) (fixed_ϖ l) (fixed_ϖ l) Cp
        CP
      (fixed_lo m 𝔪 γ) (𝔪 ^ (199 : ℝ) / γ) (fixed_R B₀ 𝔪) := by
  obtain ⟨hL64, hl16⟩ := fs_side h.h2 hγ𝔪 hl
  set L : ℝ := (l : ℝ) ^ 2 with hLd
  have h𝔪2 := h.h2
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hK0 : 0 < K := by linarith
  have hKΘ : K ≤ Θ := (le_add_of_nonneg_right (by positivity)).trans h.log
  have hΘ0 : 0 < Θ := by linarith
  have hΘ1 : 1 ≤ Θ := by linarith
  have hΘ𝔪 := h.le
  have h𝔪L : 𝔪 ≤ L := (le_self_pow₀ h𝔪1 (by norm_num)).trans hL64
  have hp : ∀ q : ℕ, q ≤ 64 → 𝔪 ^ q ≤ L := fun q hq => (pow_le_pow_right₀ h𝔪1 hq).trans hL64
  have hL1 : 1 ≤ L := h𝔪1.trans h𝔪L
  have hL0 : 0 < L := by linarith
  have hγ1 : γ ≤ 1 := le_trans (le_mul_of_one_le_right hγ.le h𝔪1) hγ𝔪
  have h63 : 𝔪 ^ 63 / γ ≤ L := by rw [div_le_iff₀ hγ, mul_comm]; exact hl
  have hCΛ : C₀ * (2 + Real.log 𝔪) ≤ Θ := by
    have h1 : C₀ * (2 + Real.log 𝔪) ≤ K / 2 * (2 + Real.log 𝔪) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 := mul_nonneg hK0.le hΛ
    have h3 := h.log
    nlinarith
  have hYΘ : m.im ≤ Θ := hYhi.trans hCΛ
  have hYi : 1 / m.im ≤ K := (one_div_le_one_div_of_le hc₀ hYlo).trans hK3
  have hYi𝔪 : (m.im)⁻¹ ≤ 𝔪 := by rw [← one_div]; exact hYi.trans h.h𝔪
  have hϖ0 : 0 < fixed_ϖ l := Real.rpow_pos_of_pos hL0 _
  have hϖe : fixed_ϖ l = (L ^ 3)⁻¹ := by
    rw [fixed_ϖ, Real.rpow_neg hL0.le, ← Real.rpow_natCast]; norm_num
  have hrv : ∀ s, 0 < remVar γ s := fun s => mul_pos hγ (Real.exp_pos _)
  have hγi : γ⁻¹ ≤ 𝔪 ^ (2 * B₀ - 61 : ℝ) := by
    have h1 : L ≤ 𝔪 ^ (2 * B₀ + 2 : ℝ) := by
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg l) hl' 2
      rw [← Real.rpow_natCast (𝔪 ^ (B₀ + 1)) 2, ← Real.rpow_mul h𝔪0.le] at h2
      refine h2.trans_eq (congrArg _ ?_)
      push_cast
      ring
    have h3 : γ⁻¹ ≤ L / 𝔪 ^ 63 := by
      rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ hγ]
      exact hl
    refine h3.trans ((div_le_div_of_nonneg_right h1 (by positivity)).trans_eq ?_)
    rw [← Real.rpow_natCast 𝔪 63, ← Real.rpow_sub h𝔪0]
    exact congrArg _ (by push_cast; ring)
  have hvlo : γ / (2 * 𝔪 ^ 62) ≤ fixed_lo m 𝔪 γ := by
    have h1 := fs_rem h𝔪1 hγ (le_refl (60 * Real.log 𝔪))
    have h2 := hrv (60 * Real.log 𝔪)
    have h6 : γ / 𝔪 ^ 60 ≤ remVar γ (60 * Real.log 𝔪) := by
      have h7 := inv_anti₀ (inv_pos.2 h2) h1
      rwa [inv_inv, inv_div] at h7
    have h3 : 𝔪⁻¹ ≤ m.im := by rw [inv_le_comm₀ h𝔪0 hY]; exact hYi𝔪
    have h4 : (𝔪⁻¹) ^ 2 ≤ m.im ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    calc γ / (2 * 𝔪 ^ 62) = (𝔪⁻¹) ^ 2 * (γ / 𝔪 ^ 60) / 2 := by
          field_simp
      _ ≤ m.im ^ 2 * remVar γ (60 * Real.log 𝔪) / 2 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul h4 h6 (by positivity) (sq_nonneg _)) two_pos.le
      _ = fixed_lo m 𝔪 γ := rfl
  have h199 : 𝔪 ^ (199 : ℝ) = 𝔪 ^ 199 := by
    rw [← Real.rpow_natCast]; norm_num
  have hlo0 : 0 < fixed_lo m 𝔪 γ := (by positivity : (0 : ℝ) < γ / (2 * 𝔪 ^ 62)).trans_le hvlo
  have hγl : 𝔪 ^ (61 - 2 * B₀ : ℝ) ≤ γ := by
    have h1 := inv_anti₀ (inv_pos.2 hγ) hγi
    rw [inv_inv, ← Real.rpow_neg h𝔪0.le] at h1
    refine le_trans (le_of_eq (congrArg _ ?_)) h1
    ring
  have hdyad : ∃ q : ℕ, 𝔪 ^ (199 : ℝ) / γ < fixed_lo m 𝔪 γ * 2 ^ (q + 1) ∧
      1024 * (q : ℝ) ≤ Θ ∧ 2048 * Θ ≤ 𝔪 ^ (199 : ℝ) / γ := by
    refine ⟨⌈(8 * B₀ + 280) * Real.log 𝔪⌉₊, ?_, ?_, ?_⟩
    · have h1 := fs_two_rpow (𝔪 := 𝔪) (c := 8 * B₀ + 280) (a := 4 * B₀ + 140) h𝔪1
        (by linarith) (by linarith)
      have h2 : 𝔪 ^ (-(2 * B₀ + 1) : ℝ) / 2 ≤ fixed_lo m 𝔪 γ := by
        refine le_trans ?_ hvlo
        have h3 : 𝔪 ^ (-(2 * B₀ + 1) : ℝ) = 𝔪 ^ (61 - 2 * B₀ : ℝ) / 𝔪 ^ 62 := by
          rw [← Real.rpow_natCast 𝔪 62, ← Real.rpow_sub h𝔪0]
          exact congrArg _ (by push_cast; ring)
        rw [h3, div_div, mul_comm (𝔪 ^ 62) 2]
        exact div_le_div_of_nonneg_right hγl (by positivity)
      have h4 : 𝔪 ^ (199 : ℝ) / γ ≤ 𝔪 ^ (2 * B₀ + 138 : ℝ) := by
        rw [div_eq_mul_inv]
        refine (mul_le_mul_of_nonneg_left hγi (by positivity)).trans_eq ?_
        rw [← Real.rpow_add h𝔪0]
        exact congrArg _ (by ring)
      have h5 : 𝔪 ^ (2 * B₀ + 138 : ℝ) < 𝔪 ^ (2 * B₀ + 139 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      have h6 : 𝔪 ^ (2 * B₀ + 139 : ℝ) ≤
          𝔪 ^ (-(2 * B₀ + 1) : ℝ) / 2 * (2 ^ ⌈(8 * B₀ + 280) * Real.log 𝔪⌉₊ * 2) := by
        have h7 : 𝔪 ^ (2 * B₀ + 139 : ℝ) =
            𝔪 ^ (-(2 * B₀ + 1) : ℝ) * 𝔪 ^ (4 * B₀ + 140 : ℝ) := by
          rw [← Real.rpow_add h𝔪0]
          exact congrArg _ (by ring)
        rw [h7, show ∀ a b : ℝ, a / 2 * (b * 2) = a * b from fun a b => by ring]
        exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h𝔪0.le _)
      calc 𝔪 ^ (199 : ℝ) / γ ≤ 𝔪 ^ (2 * B₀ + 138 : ℝ) := h4
        _ < 𝔪 ^ (2 * B₀ + 139 : ℝ) := h5
        _ ≤ 𝔪 ^ (-(2 * B₀ + 1) : ℝ) / 2 * (2 ^ ⌈(8 * B₀ + 280) * Real.log 𝔪⌉₊ * 2) := h6
        _ ≤ fixed_lo m 𝔪 γ * 2 ^ (⌈(8 * B₀ + 280) * Real.log 𝔪⌉₊ + 1) := by
          rw [pow_succ (2 : ℝ)]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
    · have h1 := (Nat.ceil_lt_add_one
        (mul_nonneg (by linarith : (0 : ℝ) ≤ 8 * B₀ + 280) hΛ)).le
      have h2 := h.log
      have h3 := mul_le_mul_of_nonneg_right hK5 (by linarith : 0 ≤ 1 + Real.log 𝔪)
      nlinarith
    · rw [h199, le_div_iff₀ hγ]
      calc 2048 * Θ * γ ≤ 2048 * Θ * 1 := mul_le_mul_of_nonneg_left hγ1 (by positivity)
        _ ≤ 2 ^ 11 * 𝔪 := by linarith
        _ ≤ 𝔪 ^ 11 * 𝔪 := by gcongr
        _ = 𝔪 ^ 12 := by ring
        _ ≤ 𝔪 ^ 199 := pow_le_pow_right₀ h𝔪1 (by norm_num)
  have h62 : 𝔪 ^ 62 / γ ≤ L := by
    refine le_trans ?_ h63
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ h𝔪1 (by norm_num)) hγ.le
  have h62' : 𝔪 ^ 62 / γ ≤ L / 𝔪 := by
    rw [le_div_iff₀ h𝔪0, div_mul_eq_mul_div, ← pow_succ]
    exact h63
  have hgrid : ∀ v ∈ dyadGrid (fixed_lo m 𝔪 γ) (𝔪 ^ (199 : ℝ) / γ), v ∈ fixed_vs l := by
    rintro v ⟨e, rfl, h1, h2⟩
    refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, ?_, rfl⟩)
    rw [Finset.mem_toList, Finset.mem_Icc]
    constructor
    · have h3 : (2 : ℝ) ^ (-e) ≤ ((l : ℝ) ^ 2) ^ 4 := by
        rw [_root_.zpow_neg]
        have h4 : ((2 : ℝ) ^ e)⁻¹ ≤ 2 * (𝔪 ^ 62 / γ) := by
          have h5 := inv_anti₀ (by positivity) (hvlo.trans h1)
          rw [inv_div] at h5
          rwa [mul_div_assoc] at h5
        have h6 : 2 * (𝔪 ^ 62 / γ) ≤ L := by
          refine (mul_le_mul_of_nonneg_left h62' two_pos.le).trans ?_
          rw [mul_div_assoc', div_le_iff₀ h𝔪0, mul_comm L]
          exact mul_le_mul_of_nonneg_right h𝔪2 hL0.le
        exact h4.trans (h6.trans (le_self_pow₀ hL1 (by norm_num)))
      have := fs_zpow hl16 h3
      omega
    · refine fs_zpow hl16 (h2.trans ?_)
      rw [h199]
      calc 𝔪 ^ 199 / γ = 𝔪 ^ 136 * (𝔪 ^ 63 / γ) := by ring
        _ ≤ 𝔪 ^ (64 * 3) * L :=
            mul_le_mul (pow_le_pow_right₀ h𝔪1 (by norm_num)) h63 (by positivity) (by positivity)
        _ = (𝔪 ^ 64) ^ 3 * L := by rw [pow_mul]
        _ ≤ L ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hL64 3) hL0.le
        _ = L ^ 4 := by ring
  have hNt : ∀ i ≤ k N, gridTime g i ≤ 60 * Real.log 𝔪 := fun i hi =>
    (stb_time_mono g hi).trans_eq hdiv.2.2.2.1
  have hβinv : ∀ i ≤ k N, (m.im ^ 2 * remVar γ (gridTime g i))⁻¹ ≤ 𝔪 ^ 62 / γ := by
    intro i hi
    rw [mul_inv, ← inv_pow]
    calc (m.im)⁻¹ ^ 2 * (remVar γ (gridTime g i))⁻¹ ≤ 𝔪 ^ 2 * (𝔪 ^ 60 / γ) := by
          have h1 := fs_rem h𝔪1 hγ (hNt i hi)
          have h2 := (hrv (gridTime g i)).le
          exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 hY.le) hYi𝔪 2) h1
            (inv_nonneg.2 h2) (sq_nonneg _)
      _ = 𝔪 ^ 62 / γ := by ring
  have hβinv2 : ∀ i ≤ k N, (m.im ^ 2 * remVar γ (gridTime g i))⁻¹ ≤ 𝔪 ^ (2 * B₀ + 1 : ℝ) := by
    intro i hi
    refine (hβinv i hi).trans ?_
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left hγi (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast 𝔪 62, ← Real.rpow_add h𝔪0]
    exact congrArg _ (by push_cast; ring)
  refine ⟨hdiv.1, hdiv.2.1, h𝔪1, hγ, hγ𝔪, h.h𝔟, Real.rpow_pos_of_pos hL0 _, hL₀, hdiv.2.2.2.2,
    hCp, hCP, hK1.trans hKΘ, hYΘ, ?_, ?_, hYΘ.trans (hΘ𝔪.trans h𝔪L), le_rfl, ?_, ?_, ?_,
    ⟨hϖ0.le, hϖ0.le⟩, ⟨?_, ?_, ?_⟩, ⟨hlo0, by positivity⟩, hdyad, hgrid, ?_⟩
  · calc (1 : ℝ) = 1 / m.im * m.im := by field_simp
      _ ≤ Θ * m.im := by gcongr; exact hYi.trans hKΘ
  · rw [inv_le_comm₀ hL0 hY]; exact hYi𝔪.trans h𝔪L
  · intro i hi
    refine (fs_rem h𝔪1 hγ (hNt i hi)).trans (le_trans ?_ h63)
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ h𝔪1 (by norm_num)) hγ.le
  · have h1 := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY] at h1
    have h2 : 2 / m.im ≤ 2 * 𝔪 := by
      rw [div_eq_mul_inv]; gcongr
    have h3 : |m.re| ≤ Θ := hre.trans hCΛ
    have h4 : 5 * 𝔪 ≤ 𝔪 ^ 4 := by
      have : (2 : ℝ) ^ 3 ≤ 𝔪 ^ 3 := pow_le_pow_left₀ (by norm_num) h𝔪2 3
      nlinarith
    refine le_trans ?_ (h4.trans (hp 4 (by norm_num)))
    linarith
  · have h1 : L ^ (-aρ) ≤ L ^ (-(19 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    refine h1.trans ?_
    have e : L ^ (-(19 : ℝ)) = L⁻¹ * L ^ (-18 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hL0]; norm_num
    rw [e]
    have h2 : L⁻¹ ≤ 1 / (1000 * (4 / 3)) := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [h.h𝔪])
    have := Real.rpow_nonneg hL0.le (-18 : ℝ)
    gcongr
  · have h1 : Θ ^ 3 * 2 ≤ L := by
      calc Θ ^ 3 * 2 ≤ 𝔪 ^ 3 * 𝔪 := by gcongr
        _ = 𝔪 ^ 4 := by ring
        _ ≤ L := hp 4 (by norm_num)
    rw [hϖe, ← one_div (Θ ^ 2), le_div_iff₀ (by positivity)]
    calc ((L ^ 3)⁻¹ + (L ^ 3)⁻¹ * Θ) * L * Θ ^ 2 ≤ ((L ^ 3)⁻¹ * Θ + (L ^ 3)⁻¹ * Θ) * L * Θ ^ 2 := by
          gcongr; exact le_mul_of_one_le_right (by positivity) hΘ1
      _ = Θ ^ 3 * 2 / L ^ 2 := by field_simp; ring
      _ ≤ L / L ^ 2 := by gcongr
      _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  · rw [hϖe, ← one_div (Θ ^ 2), le_div_iff₀ (by positivity)]
    set W : ℝ := 𝔪 ^ (199 : ℝ) / γ with hW
    have hW136 : W ≤ 𝔪 ^ 136 * L := by
      rw [hW, h199]
      calc 𝔪 ^ 199 / γ = 𝔪 ^ 136 * (𝔪 ^ 63 / γ) := by ring
        _ ≤ 𝔪 ^ 136 * L := mul_le_mul_of_nonneg_left h63 (by positivity)
    have hW0 : 0 ≤ W := by rw [hW]; positivity
    have h1 : Θ ^ 4 * (4 * (Θ ^ 2 + W)) ≤ L ^ 4 := by
      have h4 : Θ ^ 2 ≤ 𝔪 ^ 136 * L := by
        calc Θ ^ 2 ≤ 𝔪 ^ 2 := pow_le_pow_left₀ hΘ0.le hΘ𝔪 2
          _ ≤ 𝔪 ^ 136 := pow_le_pow_right₀ h𝔪1 (by norm_num)
          _ ≤ 𝔪 ^ 136 * L := le_mul_of_one_le_right (by positivity) hL1
      have h8 : 8 ≤ 𝔪 ^ 3 := by
        have : (2 : ℝ) ^ 3 ≤ 𝔪 ^ 3 := pow_le_pow_left₀ (by norm_num) h𝔪2 3
        linarith
      calc Θ ^ 4 * (4 * (Θ ^ 2 + W)) ≤ 𝔪 ^ 4 * (4 * (𝔪 ^ 136 * L + 𝔪 ^ 136 * L)) := by
            gcongr
        _ = 8 * (𝔪 ^ 140 * L) := by ring
        _ ≤ 𝔪 ^ 3 * (𝔪 ^ 140 * L) := mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = 𝔪 ^ 143 * L := by ring
        _ ≤ 𝔪 ^ (64 * 3) * L := mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ h𝔪1 (by norm_num)) hL0.le
        _ = (𝔪 ^ 64) ^ 3 * L := by rw [pow_mul]
        _ ≤ L ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hL64 3) hL0.le
        _ = L ^ 4 := by ring
    calc (((L ^ 3)⁻¹ + (L ^ 3)⁻¹ * Θ) * L) ^ 2 * (Θ ^ 2 + W) * Θ ^ 2 ≤
          (((L ^ 3)⁻¹ * Θ + (L ^ 3)⁻¹ * Θ) * L) ^ 2 * (Θ ^ 2 + W) * Θ ^ 2 := by
          gcongr; exact le_mul_of_one_le_right (by positivity) hΘ1
      _ = Θ ^ 4 * (4 * (Θ ^ 2 + W)) / L ^ 4 := by field_simp; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  · rw [← one_div (Θ ^ 2), le_div_iff₀ (by positivity)]
    have h1 : L ^ (-aρ) ≤ (L ^ 3)⁻¹ := by
      rw [← hϖe, fixed_ϖ]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : Θ ^ 2 ≤ L := (pow_le_pow_left₀ hΘ0.le hΘ𝔪 2).trans (hp 2 (by norm_num))
    calc L ^ (-aρ) * L * Θ ^ 2 ≤ (L ^ 3)⁻¹ * L * L := by gcongr
      _ = 1 / L := by field_simp
      _ ≤ 1 := by rw [div_le_one hL0]; exact hL1
  · intro r hr e he1 he2
    have hrN : k r ≤ k N := hdiv.1.monotone hr.le
    set β := m.im ^ 2 * remVar γ (gridTime g (k r)) with hβ
    have hβ0 : 0 < β := mul_pos (pow_pos hY 2) (hrv _)
    have h2e : (0 : ℝ) < 2 ^ e := by positivity
    have hlow : ((2 : ℝ) ^ e)⁻¹ ≤ 𝔪 ^ 7 := by
      rw [inv_le_iff_one_le_mul₀ h2e]
      refine he1.trans ?_
      have : 64 * Θ ≤ 𝔪 ^ 7 := by
        calc 64 * Θ ≤ 2 ^ 6 * 𝔪 := by linarith
          _ ≤ 𝔪 ^ 6 * 𝔪 := by gcongr
          _ = 𝔪 ^ 7 := by ring
      gcongr
    refine ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
    · have h3 : (2 : ℝ) ^ (-e) ≤ ((l : ℝ) ^ 2) ^ 4 := by
        rw [_root_.zpow_neg]
        exact hlow.trans ((hp 7 (by norm_num)).trans (le_self_pow₀ hL1 (by norm_num)))
      have := fs_zpow hl16 h3
      omega
    · refine fs_zpow hl16 ?_
      by_contra hc
      have h3 : L ^ 4 < 2 ^ e := not_le.1 hc
      have h4 : β * ((2 : ℝ) ^ e) ^ 2 ≤ 1 := by
        refine le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hΘ1)) he2
      have h5 : ((2 : ℝ) ^ e) ^ 2 ≤ L := by
        refine le_trans ?_ ((hβinv _ hrN).trans h62)
        rw [le_inv_comm₀ (by positivity) hβ0, ← one_div, le_div_iff₀ (by positivity)]
        exact h4
      have h6 : L ≤ L ^ 4 := le_self_pow₀ hL1 (by norm_num)
      have h7 : (1 : ℝ) ≤ 2 ^ e := (one_le_pow₀ hL1).trans h3.le
      exact absurd h3 (not_lt.2 ((le_self_pow₀ h7 two_ne_zero).trans (h5.trans h6)))
    · have hx0 : 0 < 2 ^ e * β / Θ ^ 20 := by positivity
      have h3 : fixed_δ Θ β (2 ^ e) ^ (-(1 / 3) : ℝ) ≤ 𝔪 ^ (B₀ + 14 : ℝ) := by
        unfold fixed_δ
        rw [← Real.rpow_mul hx0.le, show (3 / 2 : ℝ) * (-(1 / 3)) = -(1 / 2) by norm_num,
          Real.rpow_neg hx0.le, ← Real.inv_rpow hx0.le, ← Real.sqrt_eq_rpow]
        refine Real.sqrt_le_iff.2 ⟨Real.rpow_nonneg h𝔪0.le _, ?_⟩
        rw [inv_div, div_eq_mul_inv, mul_inv]
        have h4 : (𝔪 ^ (B₀ + 14 : ℝ)) ^ 2 = 𝔪 ^ 20 * (𝔪 ^ 7 * 𝔪 ^ (2 * B₀ + 1 : ℝ)) := by
          rw [← Real.rpow_natCast (𝔪 ^ (B₀ + 14 : ℝ)) 2, ← Real.rpow_mul h𝔪0.le,
            ← Real.rpow_natCast 𝔪 20, ← Real.rpow_natCast 𝔪 7, ← Real.rpow_add h𝔪0,
            ← Real.rpow_add h𝔪0]
          exact congrArg _ (by push_cast; ring)
        rw [h4]
        exact mul_le_mul (pow_le_pow_left₀ hΘ0.le hΘ𝔪 20)
          (mul_le_mul hlow (hβinv2 _ hrN) (inv_nonneg.2 hβ0.le) (by positivity))
          (by positivity) (by positivity)
      have h4 := fs_two_rpow (𝔪 := 𝔪) (c := 2 * B₀ + 200) (a := B₀ + 15) h𝔪1 (by linarith)
        (by linarith)
      refine le_trans ?_ h4
      calc 2 * fixed_δ Θ β (2 ^ e) ^ (-(1 / 3) : ℝ) ≤ 𝔪 * 𝔪 ^ (B₀ + 14 : ℝ) :=
            mul_le_mul h𝔪2 h3 (Real.rpow_nonneg (Real.rpow_nonneg hx0.le _) _) h𝔪0.le
        _ = 𝔪 ^ (B₀ + 15 : ℝ) := by
            rw [show (B₀ + 15 : ℝ) = 1 + (B₀ + 14) by ring, Real.rpow_add h𝔪0 1, Real.rpow_one]

end

section

variable {l n : ℕ}
variable [NeZero l]

/-- On a good draw every step of the grid lies in the step ball and has a small remainder. -/
theorem fixed_stp {aρ 𝔪 γ : ℝ} (h𝔪 : 1 ≤ 𝔪) (hγ : 0 < γ) (hγ𝔪 : γ * 𝔪 ≤ 1) (haρ : 19 ≤ aρ)
    (hl0 : 4000 ≤ (l : ℝ) ^ 2)
    (hl : 2 * fixed_C₁ < (l : ℝ) ^ 2) {g : GridNodes n}
    (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (fixed_A₁ + aρ + 40))))
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (ω : GridSpace (Site l) n Ωs) {i : ℕ}
    (hi : i < n) : fixed_Stp γ (((l : ℝ) ^ 2) ^ (-aρ)) ((l : ℝ) ^ 2) (fixed_ϖ l) g ω i := by
  have hC1 : 1 ≤ fixed_C₁ := Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.1
  have hA1 : 18 ≤ fixed_A₁ :=
    Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.2.1
  have h1 := rowNode_steps g ω (𝔪 := 𝔪) (γ := γ) (L := (l : ℝ) ^ 2) (K := 1) (C₁ := fixed_C₁)
    (A₁ := fixed_A₁) (aρ := aρ) h𝔪 hγ hγ𝔪 (by linarith) one_pos (by linarith) (by linarith) haρ
    (by rw [one_pow]; linarith) (by rw [Real.one_rpow]; linarith) hmesh i hi
  rw [one_mul] at h1
  exact fun hd => ⟨(h1 hd).2.1, (h1 hd).2.2⟩

end

end AndersonEdge
