module

public import Anderson2D.Regrade.Params
public import Anderson2D.Regrade.CentralExport
public import Anderson2D.Regrade.PathExport
public import Anderson2D.Free.GapCentral
public import Anderson2D.PathWarm.TrSetsProb
public import Anderson2D.PathWarm.TwWarmClosed
public import Anderson2D.Stage.PropClosed

/-!
# The estimates in two bases for the consumers

The central and the transition statements of §24 at the base `D = M^{10⁻⁴}`, for the use in
§§25–28.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace Anderson2D.Regrade

/-- §24 in the central range of (24.1) [rg:ranges], through the last correction, on a comparison
square of side `M^{32} ≤ l ≤ M^{C_L}` at variance `γ = M⁻¹ + η_f`: Propositions 7, 8 and 9 in base
`D` with failure probability `M^{−D_*}` on every fresh proposal, and the late lines. -/
def RgCentral : Prop :=
  ∃ cg Ca Bc Bs CP : ℝ, 0 < cg ∧ 0 < Ca ∧ 0 < Bc ∧ 0 < Bs ∧ 0 < CP ∧
  ∃ (Cm Cv : ℕ → ℝ) (Cx : ℝ),
  ∀ (Mo : ℕ) (CL DS aρ CF Cc : ℝ), 32 ≤ CL → 0 < DS → 19 ≤ aρ → 0 < CF → 0 < Cc →
  ∃ aS aEnd bS L₀s : ℝ, 0 < aS ∧ aS < aEnd ∧ 0 < bS ∧ bS < 1 ∧ 0 < L₀s ∧
  ∀ L₀ : ℝ, L₀s ≤ L₀ →
  ∃ (Cs : ℝ) (jmax : ℕ) (C ϑ Ag M₀ : ℝ), 0 < Cs ∧ 0 < C ∧ 0 < ϑ ∧
  ∀ M η : ℝ, M₀ ≤ M → 0 ≤ η → η ≤ M⁻¹ →
  ∀ (l : ℕ) [NeZero l], Even l → M ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ M ^ CL →
  ∀ u : ℝ, |u| ≤ 3 * baseD M ^ (-(0.003 : ℝ)) → ∀ m : ℂ, FreeRoot l u (M⁻¹ + η) m →
  ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  g.MeshCond ((l : ℝ) ^ 2) Ag →
  IsStageDiv g L₀ (dExp * Real.log (baseD M)) (60 * Real.log (massM M η)) N k →
  ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
  CentralRun cg Ca Bc Bs CP Cx Cm Cv Mo aρ Cc aS aEnd bS Cs jmax C ϑ (massM M η) (baseD M) l u m
    P g N k Fam (M ^ (-DS)) (M ^ (-DS))

/-- §24 in the transition range of (24.1) [rg:ranges]: Propositions 15, 16 and 17 in base `D` on
one run, with failure probability `M^{−D_*}` on every fresh proposal, and the late lines. -/
def RgTransition (κ Cc : ℝ) : Prop :=
  ∃ Bs CP Ca ϑ₁ cg : ℝ, 0 < Bs ∧ 0 < CP ∧ 0 < Ca ∧ 0 < ϑ₁ ∧ 0 < cg ∧
  ∀ Mo : ℕ, ∃ (Cm Cv : ℕ → ℝ) (Cx : ℝ),
  ∀ CL DS aρ CF : ℝ, 32 ≤ CL → 0 < DS → 19 ≤ aρ → 0 < CF →
  ∃ aS bS L₀s : ℝ, 0 < aS ∧ 0 < bS ∧ bS < 1 ∧ 0 < L₀s ∧ ∀ L₀ : ℝ, L₀s ≤ L₀ →
  ∃ (jmax : ℕ) (ϑ C C₁ Csp Ag M₀ : ℝ), 0 < ϑ ∧ 0 < C₁ ∧ 0 < Csp ∧
  ∀ M η : ℝ, M₀ ≤ M → 0 ≤ η → η ≤ M⁻¹ →
  ∀ (l : ℕ) [NeZero l], Even l → M ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ M ^ CL →
  ∀ u : ℝ, baseD M ^ (-(0.003 : ℝ)) / 2 ≤ |u| → |u| ≤ 4 - κ / 2 →
  ∀ m : ℂ, FreeRoot l u (M⁻¹ + η) m →
  ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  g.MeshCond ((l : ℝ) ^ 2) Ag →
  IsStageDiv g L₀ (dExp * Real.log (baseD M)) (60 * Real.log (massM M η)) N k →
  ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
  let 𝔪 := massM M η
  let 𝔟 := baseD M
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  ∀ κc : Type, ∃ (Start : Set (GridSpace (Site l) n Ωs))
    (Tests : StageCorr' l (GridSpace (Site l) n Ωs) κc → ℕ → Set (GridSpace (Site l) n Ωs)),
    Start ⊆ twStart' u 𝔪 𝔟 cg ρ Ca ϑ₁ aS bS Csp jmax m g (Fam : Set (Site l → ℝ)) (k 0) ∩
      startPot 𝔪 g (k 0) ∧ TestCausal' Tests ∧
  ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κc,
  (∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i) →
  (∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) →
  (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' u 𝔪 𝔟 ρ m g c k ω j)) →
  (∀ j ω, j ≤ N → CellGeom (stagePre' u 𝔪 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
  WarmConcl P k N Start (Tests c) (M ^ (-DS)) (M ^ (-DS))
    (fun j ω => TwPrefix' u 𝔪 𝔟 ρ Bs CP C (𝔟 ^ (-ϑ)) aS bS m g c k (Fam : Set (Site l → ℝ)) Mo Cm
        j ω ∧ TwLate u 𝔪 𝔟 ρ Cx m g c k j ω ∧
      (∀ i, k 0 ≤ i → i ≤ k j → TrSets (stageData' u 𝔪 𝔟 ρ m g c k ω i) 𝔪 C₁) ∧
      ∀ j' ≤ j, TrSets (stagePre' u 𝔪 𝔟 ρ m g c k ω j') 𝔪 C₁)
    (fun ω => SpatialEnd (stageData' u 𝔪 𝔟 ρ m g c k ω (k N)) aS bS 1 C ∧
      ∀ v' : ℕ, v' ≤ Mo → TerminalEnd (stageData' u 𝔪 𝔟 ρ m g c k ω (k N)) v' (Cv v'))

variable {l : ℕ} [NeZero l]

/-! ### Parameters -/

/-- The central window of (24.1) [rg:ranges] lies in `|u| ≤ 𝔪^{−a_E}` at `a_E = 2.9·10⁻⁷`. -/
private theorem central_window {M η u : ℝ} (hM : (3 : ℝ) ^ (1e8 : ℝ) ≤ M) (h0 : 0 ≤ η)
    (h1 : η ≤ M⁻¹) (hu : |u| ≤ 3 * baseD M ^ (-(0.003 : ℝ))) :
    |u| ≤ massM M η ^ (-(2.9e-7 : ℝ)) := by
  have hM1 : 1 ≤ M := (Real.one_le_rpow (by norm_num) (by norm_num)).trans hM
  have hM0 : 0 < M := one_pos.trans_le hM1
  obtain ⟨h2, h3⟩ := massM_bounds hM1 h0 h1
  have hm0 : 0 < massM M η := (half_pos hM0).trans_le h2
  have h4 : (3 : ℝ) ≤ M ^ (1e-8 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hM (show (0 : ℝ) ≤ 1e-8 by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at this
    norm_num at this ⊢
    exact this
  calc |u| ≤ 3 * baseD M ^ (-(0.003 : ℝ)) := hu
    _ ≤ M ^ (1e-8 : ℝ) * baseD M ^ (-(0.003 : ℝ)) := by
        gcongr; exact Real.rpow_nonneg (Real.rpow_nonneg hM0.le _) _
    _ = M ^ (-(2.9e-7 : ℝ)) := by
        rw [baseD, ← Real.rpow_mul hM0.le, ← Real.rpow_add hM0]; norm_num
    _ ≤ massM M η ^ (-(2.9e-7 : ℝ)) := Real.rpow_le_rpow_of_nonpos hm0 h3 (by norm_num)

/-- The side: `M^{32} ≤ l ≤ M^{C_L}` gives `𝔪^{32} ≤ l ≤ 𝔪^{C_L+1}`. -/
private theorem side_frame {M η CL : ℝ} {l : ℕ} (hCL : 0 ≤ CL) (hM1 : 1 ≤ M)
    (hM : (2 : ℝ) ^ (CL + 1) ≤ M) (h0 : 0 ≤ η) (h1 : η ≤ M⁻¹) (hl : M ^ 32 ≤ (l : ℝ))
    (hl' : (l : ℝ) ≤ M ^ CL) :
    massM M η ^ 32 ≤ (l : ℝ) ∧ (l : ℝ) ≤ massM M η ^ (CL + 1) := by
  obtain ⟨h2, h3⟩ := massM_bounds hM1 h0 h1
  have hm0 : 0 < massM M η := by linarith
  refine ⟨(pow_le_pow_left₀ hm0.le h3 32).trans hl, hl'.trans ?_⟩
  have h4 : (2 : ℝ) ^ CL ≤ massM M η := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one] at hM; linarith
  calc M ^ CL ≤ (2 * massM M η) ^ CL := Real.rpow_le_rpow (by linarith) (by linarith) hCL
    _ = 2 ^ CL * massM M η ^ CL := Real.mul_rpow (by norm_num) hm0.le
    _ ≤ massM M η * massM M η ^ CL := by gcongr
    _ = massM M η ^ (CL + 1) := by rw [Real.rpow_add hm0, Real.rpow_one]; ring

/-- The failure exponent: `c·𝔪^{−(D_*+1)} ≤ M^{−D_*}` once `M ≥ c·2^{D_*+1}`. -/
private theorem failure_frame {M η DS c : ℝ} (hM1 : 1 ≤ M) (hDS : 0 < DS) (hc : 0 ≤ c)
    (hM : c * (2 : ℝ) ^ (DS + 1) ≤ M) (h0 : 0 ≤ η) (h1 : η ≤ M⁻¹) :
    c * massM M η ^ (-(DS + 1)) ≤ M ^ (-DS) := by
  obtain ⟨h2, h3⟩ := massM_bounds hM1 h0 h1
  have hM0 : 0 < M := by linarith
  have h4 : massM M η ^ (-(DS + 1)) ≤ (M / 2) ^ (-(DS + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)
  have h5 : (M / 2) ^ (-(DS + 1)) = 2 ^ (DS + 1) * (M ^ (-DS) * M⁻¹) := by
    rw [Real.div_rpow hM0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show -(DS + 1) = -DS + -1 by ring, Real.rpow_add hM0, Real.rpow_neg_one]
    field_simp
  calc c * massM M η ^ (-(DS + 1)) ≤ c * (2 ^ (DS + 1) * (M ^ (-DS) * M⁻¹)) := by
        rw [← h5]; gcongr
    _ = (c * 2 ^ (DS + 1)) * M⁻¹ * M ^ (-DS) := by ring
    _ ≤ M * M⁻¹ * M ^ (-DS) := by gcongr
    _ = M ^ (-DS) := by rw [mul_inv_cancel₀ hM0.ne', one_mul]

/-! ### Two runs on one frame -/

/-- The histories reached through the intersected tests are the ones reached through both. -/
private theorem reached_inter {Ω : Type*} (S₁ S₂ : Set Ω) (T₁ T₂ : ℕ → Set Ω) (j : ℕ) :
    stageReached (S₁ ∩ S₂) (fun j => T₁ j ∩ T₂ j) j =
      stageReached S₁ T₁ j ∩ stageReached S₂ T₂ j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [stageReached, ih]; ext ω; simp only [Set.mem_inter_iff]; tauto

/-- Two conclusions `WarmConcl` on the same frame hold together on the intersected tests: the
start and rejection probabilities add. -/
private theorem warmConcl_and {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {P : ∀ k, Measure (Ωs k)} [∀ k, IsProbabilityMeasure (P k)] {k : ℕ → ℕ} {N : ℕ}
    {S₁ S₂ : Set (GridSpace (Site l) n Ωs)} {T₁ T₂ : ℕ → Set (GridSpace (Site l) n Ωs)}
    {r₁ r₂ p₁ p₂ : ℝ} {R₁ R₂ : ℕ → GridSpace (Site l) n Ωs → Prop}
    {L₁ L₂ : GridSpace (Site l) n Ωs → Prop} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h₁ : WarmConcl P k N S₁ T₁ r₁ p₁ R₁ L₁) (h₂ : WarmConcl P k N S₂ T₂ r₂ p₂ R₂ L₂) :
    WarmConcl P k N (S₁ ∩ S₂) (fun j => T₁ j ∩ T₂ j) (r₁ + r₂) (p₁ + p₂)
      (fun j ω => R₁ j ω ∧ R₂ j ω) (fun ω => L₁ ω ∧ L₂ ω) := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h₂
  refine ⟨?_, a2.inter b2, fun j => (a3 j).inter (b3 j), fun j hj E hE => ?_, fun j hj ω hω => ?_,
    fun ω hω => ?_⟩
  · have m1 : MeasurableSet S₁ := gridPast_le _ _ a2
    have m2 : MeasurableSet S₂ := gridPast_le _ _ b2
    have h1 := measureReal_union_add_inter (μ := gridMeasure (ι := Site l) P) (s := S₁) m2
    have h2 : (gridMeasure (ι := Site l) P).real (S₁ ∪ S₂) ≤ 1 := measureReal_le_one
    linarith
  · have hsub : E ∩ stageRej (S₁ ∩ S₂) (fun j => T₁ j ∩ T₂ j) j ⊆
        (E ∩ stageRej S₁ T₁ j) ∪ (E ∩ stageRej S₂ T₂ j) := by
      rintro ω ⟨hE, hω, hn⟩
      rw [reached_inter] at hω
      by_cases h : ω ∈ T₁ j
      · exact Or.inr ⟨hE, hω.2, fun h' => hn ⟨h, h'⟩⟩
      · exact Or.inl ⟨hE, hω.1, h⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [ENNReal.ofReal_add hr₁ hr₂, add_mul]
    exact add_le_add (a4 j hj E hE) (b4 j hj E hE)
  · rw [reached_inter] at hω
    exact ⟨a5 j hj ω hω.1, b5 j hj ω hω.2⟩
  · rw [reached_inter] at hω
    exact ⟨a6 ω hω.1, b6 ω hω.2⟩

/-- `WarmConcl` with larger probabilities and weaker lines. -/
private theorem warmConcl_mono {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {P : ∀ k, Measure (Ωs k)} [∀ k, IsProbabilityMeasure (P k)] {k : ℕ → ℕ} {N : ℕ}
    {S : Set (GridSpace (Site l) n Ωs)} {T : ℕ → Set (GridSpace (Site l) n Ωs)}
    {r r' p p' : ℝ} {R R' : ℕ → GridSpace (Site l) n Ωs → Prop}
    {L L' : GridSpace (Site l) n Ωs → Prop} (hr : r ≤ r') (hp : p ≤ p')
    (hR : ∀ j ω, R j ω → R' j ω) (hL : ∀ ω, L ω → L' ω) (h : WarmConcl P k N S T r p R L) :
    WarmConcl P k N S T r' p' R' L' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  exact ⟨by linarith, a2, a3, fun j hj E hE => (a4 j hj E hE).trans (by gcongr),
    fun j hj ω hω => hR j ω (a5 j hj ω hω), fun ω hω => hL ω (a6 ω hω)⟩

/-! ### The frames at `𝔟 = D` -/

/-- The premises `StageFrame` at `𝔪 = (M⁻¹ + η_f)⁻¹`, `𝔟 = D`, `A_b = 10⁴`, `B₀ = C_L`,
`a_E = 2.9·10⁻⁷` for all large `M`; the threshold depends on `C_L` and the gap constants only. -/
private theorem central_frame {cg Cg 𝔪g CL : ℝ} (hCL : 32 ≤ CL)
    (hgap : ∀ 𝔪 : ℝ, 𝔪g ≤ 𝔪 → ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 4 ≤ (L : ℝ) →
      ∀ E : ℝ, |E| ≤ 𝔪 ^ (-(2.9e-7 : ℝ)) → FreeGapRange L 𝔪 E cg Cg) (𝔪₀ : ℝ) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M η : ℝ, M₀ ≤ M → 0 ≤ η → η ≤ M⁻¹ → 𝔪₀ ≤ massM M η ∧
    ∀ (l : ℕ) [NeZero l], Even l → M ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ M ^ CL →
    ∀ u : ℝ, |u| ≤ 3 * baseD M ^ (-(0.003 : ℝ)) → ∀ m : ℂ, FreeRoot l u (M⁻¹ + η) m →
    ∀ (n : ℕ) (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ) (L₀ Ag : ℝ), g.MeshCond ((l : ℝ) ^ 2) Ag →
    IsStageDiv g L₀ (dExp * Real.log (baseD M)) (60 * Real.log (massM M η)) N k →
    StageFrame 2.9e-7 cg Cg 1e4 CL L₀ Ag (massM M η) (baseD M) l u m g N k := by
  obtain ⟨M₀, m1, m2, m3, m4, m5⟩ : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ 2 * 𝔪₀ ≤ M₀ ∧ 2 * 𝔪g ≤ M₀ ∧
      (3 : ℝ) ^ (1e8 : ℝ) ≤ M₀ ∧ (2 : ℝ) ^ (CL + 1) ≤ M₀ :=
    ⟨max 1 (max (2 * 𝔪₀) (max (2 * 𝔪g) (max (3 ^ (1e8 : ℝ)) (2 ^ (CL + 1))))),
      by simp only [le_max_iff, le_refl, true_or, or_true, and_true]⟩
  refine ⟨M₀, m1, fun M η hM h0 hη => ?_⟩
  have m4' := m4.trans hM
  clear m4
  have hM1 : 1 ≤ M := m1.trans hM
  have b1 := (massM_bounds hM1 h0 hη).1
  obtain ⟨b3, b4, b5⟩ := base_frame hM1 h0 hη
  refine ⟨by clear m4'; linarith, fun l _ q1 q2 q3 u q4 m q5 n g N k L₀ Ag q6 q7 => ?_⟩
  have b8 := central_window m4' h0 hη q4
  clear m4'
  obtain ⟨b6, b7⟩ := side_frame (by linarith) hM1 (m5.trans hM) h0 hη q2 q3
  have e2 : 𝔪g ≤ massM M η := by linarith
  have e3 : 1 ≤ M / 2 := by
    have : (2 : ℝ) ^ (1 : ℝ) ≤ 2 ^ (CL + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_one] at this
    linarith [m5.trans hM]
  rw [← inv_massM] at q5
  exact ⟨b3, b4, b5, q1, b6, b7, b8, q5, hgap _ e2 l q1
    ((pow_le_pow_right₀ (e3.trans b1) (by norm_num)).trans b6) u b8, q6, q7⟩

/-- `c·𝔪^{−(D_*+1)} ≤ M^{−D_*}` for `c ≤ 3` and all large `M`. -/
private theorem failure_large {DS : ℝ} (hDS : 0 < DS) : ∃ M₀ : ℝ, ∀ M η : ℝ,
    M₀ ≤ M → 1 ≤ M → 0 ≤ η → η ≤ M⁻¹ →
    ∀ c : ℝ, 0 ≤ c → c ≤ 3 → c * massM M η ^ (-(DS + 1)) ≤ M ^ (-DS) :=
  ⟨3 * 2 ^ (DS + 1), fun M η hM hM1 h0 hη c hc hc3 =>
    failure_frame hM1 hDS hc ((mul_le_mul_of_nonneg_right hc3
      (Real.rpow_nonneg (by norm_num) _)).trans hM) h0 hη⟩

/-- A mesh condition with a larger exponent implies one with a smaller exponent. -/
private theorem meshCond_mono {n l : ℕ} [NeZero l] {g : GridNodes n} {A A' : ℝ} (h : A ≤ A')
    (hg : g.MeshCond ((l : ℝ) ^ 2) A') : g.MeshCond ((l : ℝ) ^ 2) A := by
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  exact hg.trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ h1) (neg_le_neg h))

/-! ### The consumer statements -/

/-- The central statement from the free gap and Proposition 8 with the late lines. -/
theorem rg_central (h : ∀ aE cg Cg : ℝ, 0 < aE → 0 < cg → 0 < Cg → StagePropG aE cg Cg) :
    RgCentral := by
  obtain ⟨cg, Cg, 𝔪g, hcg, hCg, hgap⟩ := freeGapRange_of 2.9e-7 (by norm_num)
  obtain ⟨Ca, Bc, Bs, CP, h1, h2, h3, h4, h⟩ := h 2.9e-7 cg Cg (by norm_num) hcg hCg
  obtain ⟨Cm, Cv, Cx, h⟩ := h 1e4 (by norm_num)
  refine ⟨cg, Ca, Bc, Bs, CP, hcg, h1, h2, h3, h4, Cm, Cv, Cx, fun Mo CL DS aρ CF Cc a1 a2 a3 a4
    a5 => ?_⟩
  obtain ⟨aS, aEnd, bS, L₀s, g1, g2, g3, g4, g5, h⟩ :=
    h Mo CL (DS + 1) aρ CF Cc ⟨by linarith, by linarith, a3, a4, a5⟩
  refine ⟨aS, aEnd, bS, L₀s, g1, g2, g3, g4, g5, fun L₀ hL₀ => ?_⟩
  obtain ⟨Cs, jmax, C, ϑ, Ag, 𝔪₀, f1, f2, f3, h⟩ := h L₀ hL₀
  obtain ⟨M₁, hM₁, hfr⟩ := central_frame a1 hgap 𝔪₀
  obtain ⟨M₂, hf⟩ := failure_large a2
  refine ⟨Cs, jmax, C, ϑ, Ag, max M₁ M₂, f1, f2, f3, fun M η hM h0 hη l _ q1 q2 q3 u q4 m q5 n Ωs
    _ P _ g N k q6 q7 Fam q8 => ?_⟩
  obtain ⟨e1, hfr⟩ := hfr M η ((le_max_left _ _).trans hM) h0 hη
  have hf := hf M η ((le_max_right _ _).trans hM) (hM₁.trans ((le_max_left _ _).trans hM)) h0 hη
  exact centralRun_mono (hf 2 (by norm_num) (by norm_num))
    (by simpa using hf 1 (by norm_num) (by norm_num))
    (h (massM M η) (baseD M) e1 l u m n Ωs P g N k (hfr l q1 q2 q3 u q4 m q5 n g N k L₀ Ag q6 q7)
      Fam q8)

/-- The transition statement from Proposition 16 with the late lines and Proposition 17 [tr:rank].
-/
theorem rg_transition (κ Cc : ℝ) (h : TwWarmStmtG κ Cc) (h' : TrSetsStmtP κ Cc) :
    RgTransition κ Cc := by
  obtain ⟨Bs, CP, Ca, ϑ₁, cg, h1, h2, h3, h4, h5, h⟩ := h
  obtain ⟨Bs', CP', Ca', ϑ₁', cg', -, -, -, -, -, h'⟩ := h'
  refine ⟨Bs, CP, Ca, ϑ₁, cg, h1, h2, h3, h4, h5, fun Mo => ?_⟩
  obtain ⟨Cm, Cv, Cx, h⟩ := h 1e4 (by norm_num) Mo
  obtain ⟨Cm', Cv', h'⟩ := h' 1e4 (by norm_num) Mo
  refine ⟨Cm, Cv, Cx, fun CL DS aρ CF a1 a2 a3 a4 => ?_⟩
  obtain ⟨aS, bS, L₀s, g1, g2, g3, g4, h⟩ := h CL (DS + 1) aρ CF a1 (by linarith) a3 a4
  obtain ⟨aS', bS', L₀s', -, -, -, -, h'⟩ := h' CL (DS + 1) aρ CF a1 (by linarith) a3 a4
  refine ⟨aS, bS, max L₀s L₀s', g1, g2, g3, lt_max_of_lt_left g4, fun L₀ hL₀ => ?_⟩
  obtain ⟨jmax, ϑ, C, Csp, Ag, 𝔪₀, f1, f2, h⟩ := h L₀ ((le_max_left _ _).trans hL₀)
  obtain ⟨jmax', ϑ', C', C₁, Csp', Ag', 𝔪₀', -, f3, -, h'⟩ := h' L₀ ((le_max_right _ _).trans hL₀)
  obtain ⟨M₀, m1, m2, m3, m5, m6⟩ : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ 2 * 𝔪₀ ≤ M₀ ∧ 2 * 𝔪₀' ≤ M₀ ∧
      (2 : ℝ) ^ (CL + 1) ≤ M₀ ∧ 3 * (2 : ℝ) ^ (DS + 1) ≤ M₀ :=
    ⟨max 1 (max (2 * 𝔪₀) (max (2 * 𝔪₀') (max (2 ^ (CL + 1)) (3 * 2 ^ (DS + 1))))),
      by simp only [le_max_iff, le_refl, true_or, or_true, and_true]⟩
  refine ⟨jmax, ϑ, C, C₁, Csp, max Ag Ag', M₀, f1, f3, f2, fun M η hM h0 hη l _ q1 q2 q3 u q4 q4' m
    q5 n Ωs _ P _ g N k q6 q7 Fam q8 => ?_⟩
  intro 𝔪 𝔟 ρ κc
  have hM1 : 1 ≤ M := m1.trans hM
  obtain ⟨b1, b2⟩ := massM_bounds hM1 h0 hη
  obtain ⟨b3, b4, b5⟩ := base_frame hM1 h0 hη
  obtain ⟨b6, b7⟩ := side_frame (by linarith) hM1 (m5.trans hM) h0 hη q2 q3
  have e1 : 𝔪₀ ≤ massM M η := by linarith
  have e2 : 𝔪₀' ≤ massM M η := by linarith
  rw [← inv_massM] at q5
  obtain ⟨q8a, q8b, q8c⟩ := q8
  obtain ⟨T, hT, hc⟩ := h (massM M η) (baseD M) e1 b3 b4 b5 l q1 b6 b7 u ⟨q4, q4'⟩ m q5 n Ωs P g
    (meshCond_mono (le_max_left _ _) q6) Fam q8a q8b q8c N k q7 κc
  obtain ⟨T', hT', hc'⟩ := h' (massM M η) (baseD M) e2 b3 b4 b5 l q1 b6 b7 u ⟨q4, q4'⟩ m q5 n Ωs P
    g (meshCond_mono (le_max_right _ _) q6) Fam q8a q8b q8c N k q7 κc
  have hp : 0 ≤ massM M η ^ (-(DS + 1)) := Real.rpow_nonneg (by linarith) _
  have hf := failure_frame hM1 a2 (by norm_num) (m6.trans hM) h0 hη
  refine ⟨_, fun c j => T c j ∩ T' c j, Set.inter_subset_left, fun c c' j ω hcc => ?_,
    fun c c1 c2 c3 c4 => warmConcl_mono ?_ ?_ (fun j ω hj => ?_) (fun ω hω => hω.1)
      (warmConcl_and hp (by linarith) (hc c c1 c2 c3 c4) (hc' c c1 c2 c3 c4))⟩
  · exact and_congr (hT c c' j ω hcc) (hT' c c' j ω hcc)
  · linarith
  · linarith
  · exact ⟨hj.1.1, hj.1.2, hj.2.2.1, hj.2.2.2⟩

/-- The two consumer statements from the step units and Proposition 17 [tr:rank]. -/
theorem rg_consumer (κ Cc : ℝ) (hκ : 0 < κ ∧ κ < 4) (hCc : 0 < Cc) (hU : Asm.Units)
    (hTr : TrSetsStmtP κ Cc) : RgCentral ∧ RgTransition κ Cc :=
  ⟨rg_central fun aE cg Cg h1 h2 h3 => rg_central_export aE cg Cg h1 h2 h3 hU,
    rg_transition κ Cc (rg_path_export κ hκ Cc hCc hU) hTr⟩

/-- The central and the transition statements of §24, without hypotheses. -/
theorem rg_consumer_holds (κ Cc : ℝ) (hκ : 0 < κ ∧ κ < 4) (hCc : 0 < Cc) :
    RgCentral ∧ RgTransition κ Cc :=
  rg_consumer κ Cc hκ hCc prop_units (tr_sets_red κ hκ Cc (tw_warm κ hκ Cc))

end Anderson2D.Regrade
