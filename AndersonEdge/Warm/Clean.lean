module

public import AndersonEdge.Warm.CleanPrim
public import AndersonEdge.Warm.PassRun
public import AndersonEdge.Warm.CleanMix
public import AndersonEdge.Warm.CleanSpatial
public import AndersonEdge.Warm.FreeFourth

/-!
# The clean evolution at the edge (§§17.3–18.2)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### Auxiliary statements -/

/-- The bounds of two sets add in their union. -/
private theorem clean_union {α : Type*} [MeasurableSpace α] {μ : Measure α} {S T : Set α} {a b : ℝ}
    (hS : μ.real S ≤ a) (hT : μ.real T ≤ b) : μ.real (S ∪ T) ≤ a + b :=
  (measureReal_union_le S T).trans (add_le_add hS hT)

/-- A set `G` whose complement lies in a set of probability at most `t` has probability at least
`1 − t`; neither set needs to be measurable. -/
private theorem clean_compl {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {G S : Set α} {t : ℝ} (hS : μ.real S ≤ t)
    (h : ∀ ω, ω ∉ S → ω ∈ G) : 1 - t ≤ μ.real G := by
  have h1 : S ∪ G = Set.univ := Set.eq_univ_of_forall fun ω => by
    by_cases hω : ω ∈ S
    · exact Or.inl hω
    · exact Or.inr (h ω hω)
  have h2 := measureReal_union_le (μ := μ) S G
  rw [h1, probReal_univ] at h2
  linarith

/-- `log 𝔟 > 0` for `1 < u ≤ 𝔟^{A_b}`, `A_b ≥ 1`. -/
private theorem clean_log_pos {Ab u 𝔟 : ℝ} (hAb : 1 ≤ Ab) (hu : 1 < u) (h𝔟 : 0 < 𝔟)
    (h : u ≤ 𝔟 ^ Ab) : 0 < Real.log 𝔟 := by
  have h1 : 0 < Real.log (𝔟 ^ Ab) := Real.log_pos (hu.trans_le h)
  rw [Real.log_rpow h𝔟] at h1
  exact pos_of_mul_pos_right h1 (by linarith)

/-- The last node of a grid is at the last time. -/
private theorem clean_last {n : ℕ} (g : GridNodes n) : gridTime g n = g.time (Fin.last n) := by
  unfold gridTime
  exact congrArg g.time (Fin.ext (by simp))

/-- The mesh condition is monotone in the exponent. -/
private theorem clean_mesh {L n : ℕ} [NeZero L] {g : GridNodes n} {a b : ℝ} (hab : a ≤ b)
    (h : g.MeshCond ((L : ℝ) ^ 2) b) : g.MeshCond ((L : ℝ) ^ 2) a :=
  le_trans h (Real.rpow_le_rpow_of_exponent_le tsEvent_V1 (neg_le_neg hab))

/-- `SmoothSplit` is monotone in the bound `t` of `e + ‖Q‖`. -/
private theorem clean_smooth_mono {l : ℕ} [NeZero l] {d : RespData l} {C₀ t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (h : SmoothSplit d C₀ t₁) : SmoothSplit d C₀ t₂ := by
  obtain ⟨T, R, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨T, R, e, h1, h2, h3, h4, h5, h6, h7, h8.trans ht⟩

/-- Where the positive solution continues, the data of the run is a root state. -/
private theorem clean_rootState {L n : ℕ} [NeZero L] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {E u γ ρ : ℝ} {m : ℂ} (hu : 0 < u) (hγ : 0 < γ) (hm : 0 < m.im)
    (g : GridNodes n) (ω : GridSpace (Site L) n Ωs) (k : ℕ)
    (h : (rootPath E γ ρ m g ω k).isSome) : RootState (edgeDk E u γ ρ m g ω k) := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 h
  have hroot := typicalImproveSteps_rootPath_root E γ ρ m g ω k hν
  have hreal : RealSym (hopping L) := ⟨hopping_isHermitian, fun x z => by
    simp only [hopping, Matrix.of_apply]
    split_ifs <;> simp⟩
  obtain ⟨hβ, -, H, E', hH, hr, hG⟩ :=
    passDiagNode_baseRoot hreal hγ hm (gridX g γ k ω, gridTime g k) ν hroot
  unfold edgeDk
  rw [hν, Option.getD_some]
  exact ⟨hβ, div_pos hu hm, H, E', hH, hr, hG⟩

/-! ### The clean event -/

/-- The clean evolution of §§17.3–18.2: under the free data of §17.2, on a grid ending at
`s₀ = dExp log 𝔟`, the clean event has probability at least `1 − u^{−D_*}` for every `D_*`. -/
theorem edge_good (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ Ca ϑ : ℝ, 0 < Ca ∧ 0 < ϑ ∧ ∀ Ab B₀ DS aρ aS bS CF : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS →
    19 ≤ aρ → 0 < aS → 0 < bS → bS ≤ 1 → 0 < CF → ∀ jmax : ℕ,
    ∃ Csp Ag u₀ : ℝ, 0 < Csp ∧ ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    ∀ Fam : Finset (Site L → ℝ), FamOK Fam CF →
    1 - u ^ (-DS) ≤ (gridMeasure P).real (EdgeGood (Ωs := Ωs) E u γ 𝔟 c
      (((L : ℝ) ^ 2) ^ (-aρ)) Ca ϑ aS bS Csp jmax m g (Fam : Set (Site L → ℝ))) := by
  obtain ⟨Cc, hCc, hcomp⟩ := edge_compare c C hc hC
  obtain ⟨Ct, hCt, hsm⟩ := edgeSmooth_prob c C hc hC
  obtain ⟨Cp', hCp', hpass⟩ := edge_passive c C hc hC
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = max 1 Cp' := ⟨_, rfl⟩
  obtain ⟨Cw, hCw, hwid⟩ := edge_width c C Cp hc hC (hCp ▸ le_max_left _ _)
  obtain ⟨Ca, hCa⟩ : ∃ Ca : ℝ, Ca = max (max Cc Ct) (max Cp Cw) := ⟨_, rfl⟩
  have hCac : Cc ≤ Ca := hCa ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hCat : Ct ≤ Ca := hCa ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hCap : Cp ≤ Ca := hCa ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hCaw : Cw ≤ Ca := hCa ▸ (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Ca, 1 / 4, hCc.trans_le hCac, by norm_num, ?_⟩
  intro Ab B₀ DS aρ aS bS CF hAb hB₀ hDS haρ haS hbS hbS' _ jmax
  have hD1 : 0 < DS + 1 := by linarith
  obtain ⟨Csp, hCsp, hspa⟩ := edge_spatial c C aS bS hc hC haS hbS hbS'
  obtain ⟨u₉, hspa⟩ := hspa Ab B₀ hAb hB₀
  obtain ⟨u₁₀, hwid⟩ := hwid Ab B₀ (1 / 4) hAb hB₀ le_rfl
  obtain ⟨A₁, u₁, hcomp⟩ := hcomp Ab B₀ (DS + 1) aρ hAb hB₀ hD1 haρ
  obtain ⟨A₂, u₂, hsm⟩ := hsm Ab B₀ (DS + 1) aρ hAb hB₀ hD1 haρ
  obtain ⟨A₃, u₃, hprim⟩ := edgePrim_prob c C hc hC Ab B₀ (DS + 1) aρ hAb hB₀ hD1 haρ
  obtain ⟨A₄, u₄, hstart⟩ := edgeStart_prob c C hc hC Ab B₀ (DS + 1) aρ hAb hB₀ hD1 haρ jmax
  obtain ⟨A₅, u₅, htest⟩ := edgeCleanTests_prob c C hc hC Ab B₀ (DS + 1) aρ hAb hB₀ hD1 haρ jmax
  obtain ⟨A₆, u₆, hrow⟩ := edge_row c C hc hC Ab B₀ (DS + 1) aρ hAb hB₀ hD1 haρ
  obtain ⟨A₇, u₇, hpass⟩ := hpass Ab B₀ (DS + 1) aρ hAb hB₀ hD1 haρ
  obtain ⟨A₈, u₈, hpot⟩ := edgePot_event c C hc hC Ab B₀ (DS + 1) hAb hB₀ hD1
  obtain ⟨Ag, hAg⟩ : ∃ Ag : ℝ, Ag = max (max (max A₁ A₂) (max A₃ A₄))
    (max (max A₅ A₆) (max A₇ A₈)) := ⟨_, rfl⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℝ, u₀ = max (max (max (max u₁ u₂) (max u₃ u₄))
    (max (max u₅ u₆) (max u₇ u₈))) (max 8 (max u₉ u₁₀)) := ⟨_, rfl⟩
  refine ⟨Csp, Ag, u₀, hCsp, ?_⟩
  intro u γ 𝔟 hu L _ E m hE n Ωs _ P _ g hlast hmesh Fam hFam
  have hAg' := hAg.symm.le
  simp only [max_le_iff] at hAg'
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := hAg'
  rw [hu₀] at hu
  simp only [max_le_iff] at hu
  obtain ⟨⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, b7, b8⟩, hu8, b9, b10⟩ := hu
  have hu0 : 0 < u := by linarith
  have hlog := clean_log_pos hAb (by linarith : 1 < u) hE.base.2.2.1 hE.base.2.2.2.2.1
  have hs₀ : 0 < dExp * Real.log 𝔟 := mul_pos (by unfold dExp; norm_num) hlog
  have hsn : gridTime g n = dExp * Real.log 𝔟 := (clean_last g).trans hlast
  have : IsProbabilityMeasure (stdGauss (Site L)) := by
    unfold stdGauss
    infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure
    infer_instance
  have hunion := clean_union (hcomp u γ 𝔟 b1 L E m hE n Ωs P g hlast (clean_mesh a1 hmesh) Ca hCac)
    (clean_union (hsm u γ 𝔟 b2 L E m hE n Ωs P g hlast (clean_mesh a2 hmesh) Ca hCat)
    (clean_union (hprim u γ 𝔟 b3 L E m hE n Ωs P g hlast (clean_mesh a3 hmesh))
    (clean_union (hstart u γ 𝔟 b4 L E m hE n Ωs P g hlast (clean_mesh a4 hmesh))
    (clean_union (htest u γ 𝔟 b5 L E m hE n Ωs P g hlast (clean_mesh a5 hmesh))
    (clean_union (hrow u γ 𝔟 b6 L E m hE n Ωs P g hlast (clean_mesh a6 hmesh))
    (clean_union (hpass u γ 𝔟 b7 L E m hE n Ωs P g hlast (clean_mesh a7 hmesh) Cp
      (hCp ▸ le_max_right _ _))
      (hpot u γ 𝔟 b8 L E m hE n Ωs P g hlast (clean_mesh a8 hmesh))))))))
  have hsum : u ^ (-(DS + 1)) + (u ^ (-(DS + 1)) + (u ^ (-(DS + 1)) + (u ^ (-(DS + 1)) +
      (u ^ (-(DS + 1)) + (u ^ (-(DS + 1)) + (u ^ (-(DS + 1)) + u ^ (-(DS + 1)))))))) ≤
      u ^ (-DS) := by
    have h1 : u ^ (-DS) = u ^ (-(DS + 1)) * u := by
      nth_rewrite 3 [← Real.rpow_one u]
      rw [← Real.rpow_add hu0]
      congr 1
      ring
    have h2 := mul_le_mul_of_nonneg_left hu8 (Real.rpow_nonneg hu0.le (-(DS + 1)))
    linarith
  refine clean_compl (hunion.trans hsum) fun ω hω => ?_
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not] at hω
  obtain ⟨⟨hstop, hflow⟩, h2, h3, h4, h5, h6, h7, h8⟩ := hω
  have hlt := not_le.1 hstop
  have hnode := (edgeStop_lt_iff E u γ 𝔟 c _ m g ω n le_rfl).1 hlt
  have hrows := h6 hlt
  have hrow1 : ∀ k : ℕ, k ≤ n → ∀ x,
      ‖((edgeDk E u γ (((L : ℝ) ^ 2) ^ (-aρ)) m g ω k).Qd *ᵥ fun _ => 1) x‖ ≤
        u ^ (-(0.3 : ℝ)) := fun k hk x => by
    have h := hrows k hk 1 le_rfl x
    rwa [pow_one] at h
  have hpd := h7 hlt hrow1
  have hPD : ∀ k : ℕ, k ≤ n →
      PassiveDiagLine (edgeDk E u γ (((L : ℝ) ^ 2) ^ (-aρ)) m g ω k) Ca :=
    fun k hk w hw x => (hpd k hk w hw x).trans hCap
  obtain ⟨⟨-, hmar⟩, hJ⟩ := hnode n le_rfl
  refine ⟨⟨h4 hlt, h5 hlt⟩,
    fun k hk => ⟨(hnode k hk).1.1, hflow k hk, hrows k hk, hPD k hk, h8 k hk⟩,
    h2 hlt, h3 hlt, ?_, ?_⟩
  · exact hwid u γ 𝔟 b10 L E m hE (gridX g γ n ω, gridTime g n) _ (hsn ▸ hs₀.le) hsn.le hmar hJ
      (hpd n le_rfl) (hrow1 n le_rfl) Ca hCaw
  · exact hspa u γ 𝔟 b9 L E m hE (gridX g γ n ω, gridTime g n) _ (hsn ▸ hs₀.le) hsn.le hmar
      (h8 n le_rfl) _ (fun F hF => hFam.1 F (Finset.mem_coe.1 hF)) Csp le_rfl

/-- The clean evolution of §§17.2–18.2 for the parameters of §17.1 with `E = 4 − d`: the free root
exists, the free data holds, and the clean event has probability at least `1 − u^{−D_*}`, uniformly
in `M`, `T`, `d`, `𝔟` and the even side `l`. -/
theorem edge_clean (B B₀ : ℝ) (hB : 0 < B) (hB₀ : 40 < B₀) :
    ∃ d₀ c C Ca ϑ : ℝ, 0 < d₀ ∧ 0 < c ∧ 0 < C ∧ 0 < Ca ∧ 0 < ϑ ∧
    ∀ Ab DS aρ aS bS CF : ℝ, 1 ≤ Ab → 0 < DS → 19 ≤ aρ → 0 < aS → 0 < bS → bS ≤ 1 → 0 < CF →
    ∀ jmax : ℕ, ∃ Csp Ag : ℝ, 0 < Csp ∧ ∀ᶠ u : ℝ in atTop,
    ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (L : ℕ) [NeZero L], Even L →
    u ^ 63 ≤ edgeVar M T * (L : ℝ) ^ 2 → (L : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
    ∃ m : ℂ, 1 / 8 ≤ m.im ∧ m.im ≤ 1 / 2 ∧
      EdgeClean Ab B₀ c C u (edgeVar M T) 𝔟 L (4 - d) m ∧
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    ∀ Fam : Finset (Site L → ℝ), FamOK Fam CF →
    1 - u ^ (-DS) ≤ (gridMeasure P).real (EdgeGood (Ωs := Ωs) (4 - d) u (edgeVar M T) 𝔟 c
      (((L : ℝ) ^ 2) ^ (-aρ)) Ca ϑ aS bS Csp jmax m g (Fam : Set (Site L → ℝ))) := by
  obtain ⟨d₀, c, C, hd₀, hc, hC, hrec⟩ := edgeFree_record B B₀ hB hB₀
  obtain ⟨Ca, ϑ, hCa, hϑ, hgood⟩ := edge_good c C hc hC
  refine ⟨d₀, c, C, Ca, ϑ, hd₀, hc, hC, hCa, hϑ, ?_⟩
  intro Ab DS aρ aS bS CF hAb hDS haρ haS hbS hbS' hCF jmax
  obtain ⟨Csp, Ag, u₀, hCsp, hgood⟩ :=
    hgood Ab B₀ DS aρ aS bS CF hAb hB₀ hDS haρ haS hbS hbS' hCF jmax
  refine ⟨Csp, Ag, hCsp, ?_⟩
  filter_upwards [hrec, eventually_ge_atTop u₀] with u hu hu₀
  intro M T d hP L _ heven hlow hup 𝔟 h𝔟 h𝔟u hub
  obtain ⟨m, hm1, hm2, -, hclean⟩ := hu M T d hP L heven hlow hup
  have hE := hclean Ab 𝔟 h𝔟 h𝔟u hub
  exact ⟨m, hm1, hm2, hE, hgood u (edgeVar M T) 𝔟 hu₀ L (4 - d) m hE⟩

/-- The state at `s₀` on the clean event, in the form in which the stages after the clean one start
(§18.3): the comparison of §17.3, `‖Q‖ ≤ 𝔟^{−dExp/4}`, the smoothing (17.8) [eq:W8] with the weaker
coefficient `𝔟^{−dExp/10000}`, the widths (17.6) [eq:W6] and the spatial bounds of §18.2. -/
theorem edgeGood_end (c C Ab B₀ aρ Ca : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) (hCa : 0 < Ca) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 →
    ∀ (ϑ aS bS Csp : ℝ) (jmax : ℕ) (Fam : Set (Site L → ℝ)),
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    ∀ ω ∈ EdgeGood (Ωs := Ωs) E u γ 𝔟 c ρ Ca ϑ aS bS Csp jmax m g Fam,
      let d := edgeDk E u γ ρ m g ω n
      EdgeCleanAt E u γ 𝔟 ρ Ca m g ω n ∧ RootState d ∧
        opNorm (analyticQ d.G d.β) ≤ 𝔟 ^ (-(dExp / 4)) ∧
        SmoothSplit d Ca (𝔟 ^ (-(dExp / 10000))) ∧ TsWidth d u 𝔟 Ca ϑ ∧
        SpatialFirst d Fam aS bS (𝔟 ^ dExp) Csp := by
  obtain ⟨u₁, hQ⟩ := edgeSmooth_Q c C Ab B₀ Ca hc hC hAb hCa
  refine ⟨max 2 u₁, fun u γ 𝔟 hu L _ E m hE n Ωs _ g hlast ϑ aS bS Csp jmax Fam => ?_⟩
  intro ρ ω hω d
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  have hlog := clean_log_pos hAb (by linarith : 1 < u) hE.base.2.2.1 hE.base.2.2.2.2.1
  have hdp : (0 : ℝ) < dExp := by unfold dExp; norm_num
  have hs₀ : 0 < dExp * Real.log 𝔟 := mul_pos hdp hlog
  have h𝔟1 : 1 ≤ 𝔟 := ((Real.log_pos_iff hE.base.2.2.1.le).1 hlog).le
  have hsn : gridTime g n = dExp * Real.log 𝔟 := (clean_last g).trans hlast
  have hhalf : dExp * Real.log 𝔟 / 2 ≤ gridTime g n := by rw [hsn]; linarith
  obtain ⟨-, hnode, hsmooth, -, hwidth, hspatial⟩ := hω
  have hat := hnode n le_rfl
  refine ⟨hat, clean_rootState (by linarith) hE.base.1 (hc.trans_le hE.free.im_ge) g ω n hat.1,
    hQ u γ 𝔟 ((le_max_right _ _).trans hu) L E m hE _ _ _ hhalf hat.2.1,
    clean_smooth_mono ?_ (hsmooth n le_rfl hhalf), hwidth, hspatial⟩
  exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by linarith)

end AndersonEdge
