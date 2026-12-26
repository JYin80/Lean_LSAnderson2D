module

public import AndersonEdge.Stage.ProcessRoot
public import AndersonEdge.Stage.UnitFrame
public import Anderson2D.Stage.PairTestsStart
public import Anderson2D.Stage.PairTestsSum
public import AndersonEdge.Stage.StartOrdinary

/-!
# The pair functional at a stage start and the moment bounds of the bundle (§18.3 [sec:mixture])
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

/-- `ν = diag G` at a positive solution. -/
private theorem ps_diag {d : RespData l} (hd : RootState d) (x : Site l) : d.G x x = d.ν x := by
  obtain ⟨-, -, H, E, -, hν, hG⟩ := hd
  rw [hG, hν.2.1 x]

omit [NeZero l] in
/-- The analytic matrix does not change with the scale of the height. -/
private theorem ps_Q_scale {Y : ℝ} (hY : Y ≠ 0) (G : Matrix (Site l) (Site l) ℂ) (β : ℝ) :
    analyticQ (((Y⁻¹ : ℝ) : ℂ) • G) (Y ^ 2 * β) = analyticQ G β := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  simp only [analyticQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- The inverse of the resolvent of a base state is the scaled pencil. -/
private theorem ps_base_inv {H0 : Matrix (Site l) (Site l) ℂ} {E 𝔪 γ Y : ℝ} (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (h : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) :
    (baseData H0 E 𝔪 γ Y p ν).G⁻¹ =
      (Y : ℂ) • fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  refine inv_eq_left_inv ?_
  change (Y : ℂ) • fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν *
    (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)⁻¹) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, mul_nonsing_inv _ h.1, smul_smul, Complex.ofReal_inv,
    mul_inv_cancel₀ hY0, one_smul]

/-- The normalized resolvent of a base state does not depend on the normalization of the mass. -/
private theorem ps_base_G (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ Y : ℝ)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (Anderson2D.Stage.baseData H0 E γ Y p ν).G = (baseData H0 E 𝔪 γ Y p ν).G := by
  simp only [Anderson2D.Stage.baseData, baseData]

/-- A base state that is a root state stays one with the mass `1/(γY)`. -/
private theorem ps_base_root {H0 : Matrix (Site l) (Site l) ℂ} {E 𝔪 γ Y : ℝ} (hγ : 0 < γ)
    (hY : 0 < Y) {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (h : RootState (baseData H0 E 𝔪 γ Y p ν)) :
    RootState (Anderson2D.Stage.baseData H0 E γ Y p ν) := by
  obtain ⟨hβ, -, h⟩ := h
  exact ⟨hβ, one_div_pos.2 (mul_pos hγ hY), h⟩

/-- §18.3 [sec:mixture]: the three fourth moments of a state of the stopped bundle for `s ≥ 30Λ`,
at the length factor `1`: `∫D² ≤ Q`, `∫(δ_{l'}ρ)^{4l'}D² ≤ Q` for `100 ≤ l' ≤ fourthMax`, and the
fourth row of (18.1) [eq:W19] with the current ramp. -/
theorem pair_bundle_moments {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8} {c : Ctx} {Δ : ℝ}
    {Fam : Set (Site l → ℝ)} {Mo : ℕ} {d₀ : RespData l} {c₀ : ℝ} {m : ℂ} {dF : RespData l} {sF : ℝ}
    {d : RespData l} {s Q : ℝ} (hB : ProvBundleF t2 t4 t6 t8 c Δ Fam Mo d₀ c₀ m dF sF d s)
    (hs : c.j30 ≤ s) (hcap : capLen c.𝔟 c.s₀ s = 1) (hBQ : c.B s ≤ Q)
    (hB4 : rowB4 c.𝔪 c.j30 s ≤ Q) :
    (∀ x, ∑ z, d.mass z * d.D x z ^ 2 ≤ Q) ∧
      (∀ l' : ℕ, 100 ≤ l' → l' ≤ fourthMax t4 Mo → ∀ x,
        ∑ z, d.mass z * (t4.δl l' * d.rho x z) ^ (4 * l') * d.D x z ^ 2 ≤ Q) ∧
      ∀ x, ∑ z, d.mass z * rowWt t6.δR (zetaRamp t6.ζm sF s) t6.bS t6.τ (rDist d 1 x z) ^ 4 *
        d.D x z ^ 2 ≤ Q := by
  obtain ⟨hO, -, -, -, -, -, hrow, -, -, hfour, -⟩ := hB
  obtain ⟨-, -, -, -, -, hJ, -⟩ := hO
  refine ⟨fun x => ?_, fun l' hl' hl'M x => ?_, fun x => ?_⟩
  · refine le_trans ?_ (hJ.trans hBQ)
    have h1 := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove x
    unfold RespData.J
    refine le_trans (le_of_eq ?_) h1
    simp only [mul_zero, pow_zero, mul_one]
  · exact ((hfour hs) l' hl' hl'M x).trans (by rw [one_mul]; exact hB4)
  · have h1 := hrow.2.2 hs x
    rw [hcap, one_mul] at h1
    exact h1.trans hB4

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The states on the two sides of the join `r`: positive solutions with the same `𝔪` and `β`, and
the field after the join is that of the jump. -/
theorem pair_join_run {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hγ : 0 < γ)
        (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r : ℕ)
    (hy : ∀ x, |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y x - 1| ≤ 1 / 1000)
    (hok : JumpOk (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)) :
    RootState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) ∧
      RootState (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) ∧
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)).m = (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).m ∧
      (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)).β = (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).β ∧
      ∀ x, (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)).ν x =
        (jumpState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)).ν x := by
  obtain ⟨hsome, hroot⟩ := fixed_pre_root (E := E) (𝔪 := 𝔪) (γ := γ) (𝔟 := 𝔟) (ρ := ρ) (m := m)
    (g := g) (ω := ω) hs hk hγ h𝔪 hY h𝔟 r hy
  have hpost := rowNode_post E 𝔪 γ 𝔟 ρ m g ℰ k ω r hsome hok
  have hrun : (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).isSome :=
    Option.isSome_iff_exists.2 ⟨_, hpost⟩
  have e := stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl (hk (Nat.lt_add_one r))
  have hpre : stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r =
      baseData (stageBaseE m.im ℰ ω r) E 𝔪 γ m.im (gridX g γ (k r) ω, gridTime g (k r))
        ((stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).getD 0) := by
    simp only [stagePreE, stagePreOfE]
  have hroot' := rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪 hY h𝔟 r (k r) le_rfl
    (hk.monotone (Nat.le_succ r)) hrun
  rw [← e]
  refine ⟨hroot, hroot', ?_, ?_, fun x => ?_⟩
  · rw [hpre]
    simp only [stageRunDataE, baseData]
  · rw [hpre]
    simp only [stageRunDataE, baseData]
  · have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
    simp only [stageRunDataE, hpost, baseData, Option.getD_some]
    field_simp

/-- §18.3 [sec:mixture], one grid step of the run of stage `r`, including the step to the state
before the join `r + 1`: from a node with a root at which `‖𝒬‖ ≤ 1/4` and `|ν − m/Y| ≤ 1/2`, a
short step gives a root, and the pencil and the width change by at most a power of the sizes times
the length of the step. -/
theorem pair_run_near : ∃ C₁ A₁ C₂ A₂ : ℝ, 1 ≤ C₁ ∧ 18 ≤ A₁ ∧ 1 ≤ C₂ ∧ 0 ≤ A₂ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 γ 𝔟 ρ V : ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (r i : ℕ),
    (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k → 0 < 𝔪 → 0 < m.im → 1 < 𝔟 → k r ≤ i →
    i < k (r + 1) → V⁻¹ ≤ m.im → m.im ≤ V → (l : ℝ) ^ 2 ≤ V → 0 < γ → γ ≤ V →
    (remVar γ (gridTime g i))⁻¹ ≤ V → ‖m‖ + m.im + 2 / m.im ≤ V → 0 < ρ →
    ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) →
    (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome →
    fixed_Good m (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) →
    ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) <
      1 / C₁ * V ^ (-A₁) * ρ →
    (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)).isSome ∧
      Pair_Near (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
          (i + 1))
        (C₂ * V ^ A₂ * (‖gridX g γ (i + 1) ω - gridX g γ i ω‖ +
          (gridTime g (i + 1) - gridTime g i))) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hnode⟩ := fixed_node (4 / 3) (by norm_num)
  have hC1 : 1 ≤ C₁ := by linarith
  refine ⟨C₁, A₁, 8 * C₁, A₁ + 4, hC1, hA₁, by linarith, by linarith, ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 ρ V m g ℰ k ω r i hs hk h𝔪 hY h𝔟 hri hir hVY hYV hlV hγ hγV hβV hVm
    hρ hρle hsome hgood hball
  set H0 := stageBaseE m.im ℰ ω (r + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i) with hp
  have hdd : stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i = baseData H0 E 𝔪 γ m.im p ν₀ := by
    simp only [stageRunDataE, ← hH0, ← hν₀, ← hp]
  have hRS : RealSym H0 := passDiagTests_base_realSym m.im ℰ hs ω (r + 1)
  have hRd : RootState (baseData H0 E 𝔪 γ m.im p ν₀) := by
    rw [← hdd]
    exact rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪 hY h𝔟 r i hri hir.le hsome
  have hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ :=
    passDiagData_posRoot hY _ _ (ps_base_root hγ hY hRd)
  rw [hdd] at hgood ⊢
  have hQ' := hgood.1
  set P := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀ with hP
  have hQP : OpNormLe (analyticQ P⁻¹ (remVar γ p.2)) (1 / 4) := by
    rw [← ps_Q_scale hY.ne']
    exact hQ'
  obtain ⟨hdet, hop⟩ := stp_invCap hQP
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hinv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3) := by
    refine (invBound_iff_opNormLe ⟨1 / γ, remVar γ p.2, P⁻¹, ν₀⟩ (4 / 3) ?_ ?_).mpr ⟨hdet, hop⟩
    · simp only [RespData.h]
      positivity
    · exact fun x => hroot.2.2 x
  have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hν3 : ∀ x, ‖ν₀ x - m‖ ≤ m.im / 2 := fun x => by
    have h1 := hgood.2 x
    rw [show (baseData H0 E 𝔪 γ m.im p ν₀).ν x = ν₀ x / (m.im : ℂ) by simp only [baseData],
      show ν₀ x / (m.im : ℂ) - m / (m.im : ℂ) = (ν₀ x - m) / (m.im : ℂ) by ring, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY, div_le_iff₀ hY] at h1
    linarith
  have hν4 : ∀ x, ‖ν₀ x‖ ≤ ‖m‖ + m.im / 2 := fun x => by
    have := norm_sub_norm_le (ν₀ x) m
    linarith [hν3 x]
  have h2Y : 0 < 2 / m.im := by positivity
  have hcap : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V := by
    intro x
    change ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V
    have h4 : m.im / 2 ≤ (ν₀ x).im := by
      have := Complex.abs_im_le_norm (ν₀ x - m)
      rw [Complex.sub_im] at this
      have := (abs_le.1 (this.trans (hν3 x))).1
      linarith
    have h5 : 1 / (ν₀ x).im ≤ 2 / m.im := by
      rw [div_le_div_iff₀ (by linarith) hY]
      linarith
    linarith [hν4 x]
  obtain ⟨-, hνp, hpW, hWo, hWc, hstep, hexp⟩ := hnode l H0 E γ m.im V ρ p ν₀ hRS hγ
    hY hVY hYV hlV hβV hroot hinv hcap hρ hρle
  set t := ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) with ht
  have hs0 : 0 ≤ gridTime g (i + 1) - gridTime g i := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hX0 := norm_nonneg (gridX g γ (i + 1) ω - gridX g γ i ω)
  have ht0 : 0 ≤ t := by linarith
  set p' : (Site l → ℝ) × ℝ := (gridX g γ (i + 1) ω, gridTime g (i + 1)) with hp'
  have hp'W : p' ∈ fixed_ball (1 / C₁ * V ^ (-A₁) * ρ) p := by
    simp only [fixed_ball, Set.mem_ofPred_eq, hp, hp']
    rw [abs_of_nonneg hs0]
    exact hball
  obtain ⟨hs1, -⟩ := hstep p' hp'W
  have hrun : stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i = some ν₀ := by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsome
    rw [hν₀, hu, Option.getD_some]
  set ν₁ := fixed_nu H0 E γ ρ ν₀ p' with hν₁
  have hrun' : stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1) = some ν₁ := by
    rw [stageRunE_succ E 𝔪 γ 𝔟 ρ m g ℰ k ω r i hri, hrun, Option.bind_some]
    exact hs1
  have hd' : stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1) = baseData H0 E 𝔪 γ m.im p' ν₁ := by
    simp only [stageRunDataE, ← hH0, ← hp', hrun', Option.getD_some]
  have hsome' : (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)).isSome :=
    Option.isSome_iff_exists.2 ⟨_, hrun'⟩
  have hRd' : RootState (baseData H0 E 𝔪 γ m.im p' ν₁) := by
    rw [← hd']
    exact rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪 hY h𝔟 r (i + 1) (by omega) hir
      hsome'
  have hroot' : IsPositiveRoot (respHam' H0 p'.1) E (remVar γ p'.2) ν₁ :=
    passDiagData_posRoot hY _ _ (ps_base_root hγ hY hRd')
  refine ⟨hsome', ?_⟩
  rw [hd']
  set d := baseData H0 E 𝔪 γ m.im p ν₀ with hd
  set d' := baseData H0 E 𝔪 γ m.im p' ν₁ with hdd'
  -- the sizes
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ (by exact_mod_cast hl1)).trans hlV
  have hV0 : 0 < V := by linarith
  set L := C₁ * V ^ A₁ with hL
  have hVA : 1 ≤ V ^ A₁ := Real.one_le_rpow hV1 (by linarith)
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le hC1 hVA
  have hρ1 : ρ ≤ 1 := by
    exact hρle.trans ((mul_le_mul (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos hV1
      (by norm_num)) (Real.rpow_nonneg hV0.le _) zero_le_one).trans_eq (one_mul 1))
  have hLt : L * t ≤ 1 := by
    have h1 : L * t ≤ L * (1 / C₁ * V ^ (-A₁) * ρ) :=
      mul_le_mul_of_nonneg_left hball.le (by linarith)
    have h2 : L * (1 / C₁ * V ^ (-A₁) * ρ) = ρ := by
      rw [hL, Real.rpow_neg hV0.le]
      have : V ^ A₁ ≠ 0 := by positivity
      field_simp
    linarith
  have ht1 : t ≤ 1 := le_trans (le_mul_of_one_le_left ht0 hL1) hLt
  -- the change of the resolvent
  have hG : ∀ a b, ‖d'.G a b - d.G a b‖ ≤ L * t := by
    intro a b
    obtain ⟨⟨-, hcd, hbd⟩, -⟩ := hexp 0 le_rfl a b
    have h1 := hWc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun q => baseObsFn H0 E γ m.im ρ (fun d => fixed_G d 0) ν₀ q a b) (C := L)
      (fun q hq => ((hcd.contDiffAt (hWo.mem_nhds hq)).differentiableAt (by norm_num)))
      (fun q hq => by rw [← norm_iteratedFDeriv_one]; exact hbd q hq 1 (by norm_num)) hpW hp'W
    have e1 : baseObsFn H0 E γ m.im ρ (fun d => fixed_G d 0) ν₀ p' = d'.G := by
      change fixed_G (Anderson2D.Stage.baseData H0 E γ m.im p' ν₁) 0 = _
      rw [fixed_G_zero (ps_base_root hγ hY hRd')]
      exact ps_base_G H0 E 𝔪 γ m.im p' ν₁
    have e2 : baseObsFn H0 E γ m.im ρ (fun d => fixed_G d 0) ν₀ p = d.G := by
      change fixed_G (Anderson2D.Stage.baseData H0 E γ m.im p (fixed_nu H0 E γ ρ ν₀ p)) 0 = _
      rw [hνp, fixed_G_zero (ps_base_root hγ hY hRd)]
      exact ps_base_G H0 E 𝔪 γ m.im p ν₀
    simp only [e1, e2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤ _
      linarith
    · change ‖gridTime g (i + 1) - gridTime g i‖ ≤ _
      rw [Real.norm_of_nonneg hs0]; linarith
  have hdν : ∀ x, ‖ν₁ x - ν₀ x‖ ≤ V * (L * t) := fun x => by
    have h1 := hG x x
    rw [ps_diag hRd, ps_diag hRd'] at h1
    rw [show d'.ν x = ν₁ x / (m.im : ℂ) by simp only [hdd', baseData],
      show d.ν x = ν₀ x / (m.im : ℂ) by simp only [hd, baseData]] at h1
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY] at h1
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hYV (mul_nonneg (by linarith) ht0)
  -- the width
  set β := remVar γ p.2 with hβd
  set β' := remVar γ p'.2 with hβd'
  have hβ' : β = Real.exp (gridTime g (i + 1) - gridTime g i) * β' := by
    simp only [hβd, hβd', remVar, hp, hp']
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have hβ'0 : 0 < β' := mul_pos hγ (Real.exp_pos _)
  have hββ : β' ≤ β := by
    rw [hβ']; exact le_mul_of_one_le_left hβ'0.le (Real.one_le_exp hs0)
  have hβV' : β ≤ V := by
    refine le_trans ?_ hγV
    simp only [hβd, remVar]
    exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2
      (by linarith [stb_time_nonneg g i]))
  have hexp2 : Real.exp (gridTime g (i + 1) - gridTime g i) ≤ 1 + 2 * t := by
    have h1 : gridTime g (i + 1) - gridTime g i ≤ t := by linarith
    have h2 := Real.abs_exp_sub_one_le (x := gridTime g (i + 1) - gridTime g i)
      (by rw [abs_of_nonneg hs0]; linarith)
    rw [abs_of_nonneg hs0] at h2
    linarith [(abs_le.1 h2).2]
  have hη : 8 * C₁ * V ^ (A₁ + 4) * t = 8 * V ^ 4 * (L * t) := by
    rw [Real.rpow_add hV0, hL]
    norm_num
    ring
  have hLt0 : 0 ≤ L * t := mul_nonneg (by linarith) ht0
  have htL : t ≤ L * t := le_mul_of_one_le_left ht0 hL1
  have hV4 : ∀ j : ℕ, j ≤ 4 → V ^ j ≤ V ^ 4 := fun j hj => pow_le_pow_right₀ hV1 hj
  have hV41 : 1 ≤ V ^ 4 := one_le_pow₀ hV1
  have eβ : d.β = m.im ^ 2 * β := by simp only [hd, baseData, hβd]
  have eβ' : d'.β = m.im ^ 2 * β' := by simp only [hdd', baseData, hβd']
  rw [hη]
  refine ⟨hRd, hRd', ?_, ?_, ?_, fun x => (m.im : ℂ) * (((gridX g γ (i + 1) ω x -
    gridX g γ i ω x : ℝ) : ℂ) - ((β' : ℂ) * ν₁ x - (β : ℂ) * ν₀ x)), ?_, fun x => ?_⟩
  · simp only [hd, hdd', baseData]
  · rw [eβ, eβ']
    exact mul_le_mul_of_nonneg_left hββ (sq_nonneg _)
  · rw [eβ, eβ', hβ']
    have h1 : 1 + 2 * t ≤ 1 + 8 * V ^ 4 * (L * t) := by nlinarith
    have h2 : 0 ≤ m.im ^ 2 * β' := by positivity
    calc _ = Real.exp (gridTime g (i + 1) - gridTime g i) * (m.im ^ 2 * β') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hexp2.trans h1) h2
  · rw [hd, hdd', ps_base_inv hY hroot, ps_base_inv hY hroot', ← hβd, ← hβd']
    ext a b
    simp only [fieldPencil, respHam', hp, hp', Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hab
    · subst hab; push_cast; ring
    · ring
  · have h1 : ‖((gridX g γ (i + 1) ω x - gridX g γ i ω x : ℝ) : ℂ)‖ ≤ t := by
      rw [Complex.norm_real]
      have := norm_le_pi_norm (gridX g γ (i + 1) ω - gridX g γ i ω) x
      rw [Pi.sub_apply] at this
      linarith
    have h2 : ‖(β' : ℂ) * ν₁ x - (β : ℂ) * ν₀ x‖ ≤ V * (V * (L * t)) + V * (2 * t) * V := by
      have e1 : (β' : ℂ) * ν₁ x - (β : ℂ) * ν₀ x =
          (β' : ℂ) * (ν₁ x - ν₀ x) + ((β' - β : ℝ) : ℂ) * ν₀ x := by push_cast; ring
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ'0.le]
        exact mul_le_mul (hββ.trans hβV') (hdν x) (norm_nonneg _) hV0.le
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 hββ)]
        refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
        · have h3 : β - β' ≤ 2 * t * β' := by
            have := mul_le_mul_of_nonneg_right hexp2 hβ'0.le
            linarith
          refine h3.trans ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hββ.trans hβV') (by linarith)
        · linarith [hν4 x]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
    calc _ ≤ V * (t + (V * (V * (L * t)) + V * (2 * t) * V)) :=
          mul_le_mul hYV ((norm_sub_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _) hV0.le
      _ = V ^ 1 * t + V ^ 3 * (L * t) + 2 * V ^ 3 * t := by ring
      _ ≤ V ^ 4 * (L * t) + V ^ 4 * (L * t) + 2 * V ^ 4 * (L * t) := by
          have := hV4 1 (by norm_num)
          have := hV4 3 (by norm_num)
          gcongr
      _ ≤ _ := by nlinarith

end

section

variable {l : ℕ} [NeZero l]

/-- The field and the inverse at a state of the stopped bundle: `|y − 1| ≤ 1/4`,
`‖𝒮‖_{L²(c)} ≤ 4/3` and the node condition of the grid step. -/
theorem pair_bundle_state {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8} {c : Ctx} {Δ : ℝ}
    {Fam : Set (Site l → ℝ)} {Mo : ℕ} {d₀ : RespData l} {c₀ : ℝ} {m : ℂ} {dF : RespData l} {sF : ℝ}
    {d : RespData l} {s : ℝ} (hB : ProvBundleF t2 t4 t6 t8 c Δ Fam Mo d₀ c₀ m dF sF d s)
    (hd : RootState d) (hm : 0 < m.im) (hΔ : Δ ≤ 1 / 4) (hb0 : 0 < c.𝔟)
    (hq : c.𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4) :
    (∀ x, |d.y x - 1| ≤ 1 / 4) ∧ InvBound d (4 / 3) ∧ fixed_Good m d := by
  obtain ⟨hO, -⟩ := hB
  obtain ⟨hν, -, -, hQ, -⟩ := hO
  have hh : 0 < d.h := div_pos hd.1 hd.2.1
  have hQ4 : OpNormLe (analyticQ d.G d.β) (1 / 4) := fun v =>
    (hQ v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.rpow_nonneg hb0.le _) hq 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine ⟨fun x => ?_, (invBound_iff_opNormLe d (4 / 3) hh (pair_ward d hd).1).mpr
    (stp_invCap hQ4), hQ4, fun x => (hν x).trans (hΔ.trans (by norm_num))⟩
  have h1 := (Complex.abs_im_le_norm _).trans ((hν x).trans hΔ)
  rw [Complex.sub_im, Complex.div_ofReal_im, div_self hm.ne'] at h1
  exact h1

/-- §18.3 [sec:mixture]: the moments `∫H₁^pD²` of the **polynomial** weight at a state of the
stopped bundle, at the length factor `1`: at most `2^{p+1}δ_{l'}^{−pk}Q` for an order `l'` of the
fourth tests with `pk ≤ 4l'`. The constant does not depend on the parameters of the exponential
weight. -/
theorem pair_bundle_moment_poly {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8} {c : Ctx}
    {Δ : ℝ} {Fam : Set (Site l → ℝ)} {Mo : ℕ} {d₀ : RespData l} {c₀ : ℝ} {m : ℂ} {dF : RespData l}
    {sF : ℝ} {d : RespData l} {s δ b Q : ℝ} {p k l' : ℕ}
    (hB : ProvBundleF t2 t4 t6 t8 c Δ Fam Mo d₀ c₀ m dF sF d s) (hl' : 100 ≤ l')
    (hl'M : l' ≤ fourthMax t4 Mo) (hk : p * k ≤ 4 * l') (hδl : 0 < t4.δl l') (hδl1 : t4.δl l' ≤ 1)
    (hb : 0 < b) (hd : RootState d) (hs : c.j30 ≤ s) (hcap : capLen c.𝔟 c.s₀ s = 1)
    (hBQ : c.B s ≤ Q) (hB4 : rowB4 c.𝔪 c.j30 s ≤ Q) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (x : Site l) :
    ∑ z, d.mass z * pair_H δ 0 b k (d.rho x z) ^ p * d.D x z ^ 2 ≤
      2 ^ (p + 1) / t4.δl l' ^ (p * k) * Q := by
  obtain ⟨m1, m2, -⟩ := pair_bundle_moments hB hs hcap hBQ hB4
  have hc := (pair_ward d hd).2.1
  set dl := t4.δl l'
  have key : ∀ r : ℝ, 0 ≤ r →
      pair_H δ 0 b k r ^ p ≤ 2 ^ p / dl ^ (p * k) * (1 + (dl * r) ^ (4 * l')) := by
    intro r hr
    have e : pair_H δ 0 b k r = 1 + (δ * r) ^ k := by
      simp only [pair_H, pair_W_zero hb.ne', pairWeightP]
    have hy0 : 0 ≤ dl * r := by positivity
    have h1 : dl ^ k * (1 + (δ * r) ^ k) ≤ 2 * max 1 (dl * r) ^ k := by
      have h2 : dl ^ k ≤ max 1 (dl * r) ^ k :=
        pow_le_pow_left₀ hδl.le (hδl1.trans (le_max_left _ _)) k
      have h3 : dl ^ k * (δ * r) ^ k ≤ max 1 (dl * r) ^ k := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (le_max_right 1 (dl * r))) k
        calc dl * (δ * r) = δ * (dl * r) := by ring
          _ ≤ 1 * (dl * r) := by gcongr
          _ = _ := one_mul _
      linarith
    have h4 := pow_le_pow_left₀ (by positivity) h1 p
    have h5 : (max 1 (dl * r) ^ k) ^ p ≤ 1 + (dl * r) ^ (4 * l') := by
      rw [← pow_mul, mul_comm k p]
      rcases le_total (dl * r) 1 with h | h
      · rw [max_eq_left h, one_pow]
        have : 0 ≤ (dl * r) ^ (4 * l') := by positivity
        linarith
      · rw [max_eq_right h]
        have := pow_le_pow_right₀ h hk
        linarith
    rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc _ = (dl ^ k * (1 + (δ * r) ^ k)) ^ p := by
          rw [mul_pow (dl ^ k), ← pow_mul, mul_comm k p]; ring
      _ ≤ (2 * max 1 (dl * r) ^ k) ^ p := h4
      _ = 2 ^ p * (max 1 (dl * r) ^ k) ^ p := mul_pow _ _ _
      _ ≤ _ := by gcongr
  calc _ ≤ ∑ z, 2 ^ p / dl ^ (p * k) * (d.mass z * d.D x z ^ 2 +
        d.mass z * (dl * d.rho x z) ^ (4 * l') * d.D x z ^ 2) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have := mul_le_mul_of_nonneg_left (key _ (pair_rho_nonneg d x z))
          (mul_nonneg (hc z).le (sq_nonneg (d.D x z)))
        linarith
    _ ≤ 2 ^ p / dl ^ (p * k) * (Q + Q) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        have := m1 x
        have := m2 l' hl' hl'M x
        gcongr
    _ = _ := by rw [pow_succ]; ring

/-- §18.3 [sec:mixture]: the moments `∫H₁^pD²` of the exponential weight at a state of the stopped
bundle, at the length factor `1`, for `pk < 4l'` and `δ₁` small after the parameters of the row
weight of (18.1) [eq:W19]. The constants `δ_*` and `C` depend only on `p, k, l'`, the row-weight
parameters `δ, τ, b` and `δ_{l'}`. -/
theorem pair_bundle_moment_exp {δR τ b dl : ℝ} {p k l' : ℕ} (hl' : 100 ≤ l')
    (hk : p * k < 4 * l') (hδR : 0 < δR) (hδl : 0 < dl) (hδl1 : dl ≤ 1)
    (hb : 0 < b) (hτ : 0 < τ) :
    ∃ δs C : ℝ, 0 < δs ∧ 0 < C ∧ ∀ (l : ℕ) [NeZero l] (t2 : Tier2) (t4 : Tier4) (t6 : Tier6)
      (t8 : Tier8) (c : Ctx)
      (Δ : ℝ) (Fam : Set (Site l → ℝ)) (Mo : ℕ) (d₀ : RespData l) (c₀ : ℝ) (m : ℂ)
      (dF : RespData l) (sF : ℝ) (d : RespData l) (s δ ζ Q : ℝ),
      t6.δR = δR → t6.τ = τ → t6.bS = b → t4.δl l' = dl →
      ProvBundleF t2 t4 t6 t8 c Δ Fam Mo d₀ c₀ m dF sF d s → l' ≤ fourthMax t4 Mo →
      RootState d → c.j30 ≤ s → capLen c.𝔟 c.s₀ s = 1 → c.B s ≤ Q → rowB4 c.𝔪 c.j30 s ≤ Q →
      0 ≤ δ → δ ≤ δs → 0 ≤ ζ → ζ ≤ zetaRamp t6.ζm sF s →
      ∀ x, ∑ z, d.mass z * pair_H δ ζ t6.bS k (d.rho x z) ^ p * d.D x z ^ 2 ≤ C * Q := by
  obtain ⟨δs, C, hδs, hC, h⟩ := pair_moment (p := p) (k := k) (N := 4 * l') hk hδR hδl hδl1 hb hτ
  refine ⟨δs, C, hδs, hC, ?_⟩
  intro l _ t2 t4 t6 t8 c Δ Fam Mo d₀ c₀ m dF sF d s δ ζ Q e1 e2 e3 e4 hB hl'M hd hs hcap hBQ hB4
    hδ hδs' hζ hζ' x
  subst e1 e2 e3 e4
  obtain ⟨m1, m2, m3⟩ := pair_bundle_moments hB hs hcap hBQ hB4
  exact h l d x δ ζ _ Q (fun z => ((pair_ward d hd).2.1 z).le) hδ hδs' hζ hζ' (m1 x)
    (m2 l' hl' hl'M x) (m3 x)

end

end AndersonEdge
