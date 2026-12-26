module

public import AndersonEdge.Stage.WarmRun

/-!
# The constants and the path of the warm stage (§§17.3–18.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The start event of the path: the start event of the frame, the increment test `startPot`, and
the fixed-shift ratios at most `1/2` against `A(s₀)²` at the state before the first join, which
reads no correction. -/
def warmStartSet (U : UnitFrame) (Ab B₀ DS aρ CF : ℝ) (t2 : Tier2) (t6 : Tier6) (t8 : Tier8)
    (𝔪 γ 𝔟 : ℝ)
    (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (k : ℕ → ℕ) (Fam : Set (Site l → ℝ)) (c : Ctx) :
    Set (GridSpace (Site l) n Ωs) :=
  U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 γ 𝔟 l E m n Ωs g (k 0) Fam ∩ startPot 𝔪 γ g (k 0) ∩
    {ω | FixedRatioLine (stagePreE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (fun _ _ => 0) k ω 0)
      (stagePreE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (fun _ _ => 0) k ω 0) 𝔟 (c.A c.s₀ ^ 2) (1 / 2)
      c.vlo c.vhi}

/-- The eleven step units of §18 [sec:warm-widths] at one choice of the tiers, as they enter
Proposition 19 [pr:warm]. -/
structure WarmUnitTails (U : UnitFrame) (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4)
    (t6 : Tier6) (Cgp : ℝ) : Prop where
  /-- §18.1 [sub:closure-1], the passive diagonals. -/
  u2a : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ t2 _ _ _ _ _ _ _ _ d _ => PassiveDiagLine d t2.Cpass)
    (fun _ _ _ t2 _ _ _ _ _ _ _ _ d _ => PassiveDiagLine d t2.Cpass)
  /-- §18.3 [sec:mixture], the fixed shifts. -/
  u2b : UnitTailMF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ t2 _ _ _ c _ _ dF sF d s => MixedLines d c.𝔟 (c.A s) t2.CP ∧
      FixedRatioLine dF d c.𝔟 (c.A sF ^ 2) 1 c.vlo c.vhi)
    (fun _ _ _ t2 _ _ _ c _ _ dF sF d s => MixedLines d c.𝔟 (c.A s) t2.CP ∧
      FixedRatioLine dF d c.𝔟 (c.A sF ^ 2) 1 c.vlo c.vhi)
  /-- §18.2 [inw:12.2], the displacement. -/
  u3a : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ t4 _ _ c _ _ _ _ d s => DisplLine d (capLen c.𝔟 c.s₀ s) t4.K₀ t4.n₀ 1)
    (fun _ _ _ _ t4 _ _ c _ _ _ _ d s => DisplLine d (capLen c.𝔟 c.s₀ s) t4.K₀ t4.n₀ (1 / 5))
  /-- §18.2 [inw:12.2], (18.1) [eq:W19], the row tests. -/
  u3b : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 _ c _ _ _ sF d s => RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR
      (zetaRamp t6.ζm sF s) t6.bS t6.τ c.j30 s 1)
    (fun _ _ _ _ _ t6 _ c _ _ _ sF d s => RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR
      (zetaRamp t6.ζm sF s) t6.bS t6.τ c.j30 s 1)
  /-- §18.2 [inw:12.2], the active conjugation. -/
  u3c1 : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => ActiveConjLine d Fam c.𝔟 t6.aac (zetaRamp t6.ζm sF s)
      t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₁)
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => ActiveConjLine d Fam c.𝔟 t6.aac (zetaRamp t6.ζm sF s)
      t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₁)
  /-- §18.2 [inw:12.2], the passive conjugation. -/
  u3c2 : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => PassConjLine d Fam c.𝔪 c.𝔟 t6.ap
      (zetaRamp t6.ζm sF s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₂)
    (fun _ _ _ _ _ t6 t8 c Fam _ _ sF d s => PassConjLine d Fam c.𝔪 c.𝔟 t6.ap
      (zetaRamp t6.ζm sF s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₂)
  /-- §18.2 [inw:12.2], the restart. -/
  u3d : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ t6 _ c _ _ _ sF d s => sF = s → c.s₀ < s →
      RowLine d c.𝔪 c.side c.DS (capLen c.𝔟 c.s₀ s) t6.δR (zetaRamp t6.ζm sF s) t6.bS t6.τ
        c.j30 s (1 / 4))
    (fun _ _ _ _ _ t6 t8 c Fam _ _ _ d s =>
      SpatialFirst d Fam t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s) t8.C)
  /-- §17.4 [sub:warm-4], the fourth moments. -/
  u4a : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ t4 _ _ c _ Mo _ _ d s =>
      (c.j30 ≤ s → FourthLine d t4.δl (fourthMax t4 Mo) (rowB4 c.𝔪 c.j30 s) 1) ∧
      (c.j31 ≤ s → ∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ t4.Cm m'))
    (fun _ _ _ _ t4 _ _ c _ Mo _ _ d s =>
      (c.j30 ≤ s → FourthLine d t4.δl (fourthMax t4 Mo) (rowB4 c.𝔪 c.j30 s) (1 / 4)) ∧
      (c.j31 ≤ s → ∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ t4.Cm m'))
  /-- §18.3 [sec:mixture], the pair tests. -/
  u4b1 : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ t4 t6 _ c _ Mo _ sF d s => c.j31 ≤ s →
      PairLine d (pairWeightE t6.δE (zetaRamp t6.ζm sF s) t6.bS t6.kE)
        (pairCap t6.BE c.K sF c.j31 s) ∧
      ∀ v : ℕ, v ≤ Mo →
        PairLine d (pairWeightP (t4.δ₁ v) (t4.kP v)) (pairCap (t4.B0' v) c.K sF c.j31 s))
    (fun _ _ _ _ t4 t6 _ c _ Mo _ sF d s => c.j31 ≤ s →
      PairLine d (pairWeightE t6.δE (zetaRamp t6.ζm sF s) t6.bS t6.kE)
        (pairCap t6.BE c.K sF c.j31 s) ∧
      ∀ v : ℕ, v ≤ Mo →
        PairLine d (pairWeightP (t4.δ₁ v) (t4.kP v)) (pairCap (t4.B0' v) c.K sF c.j31 s))
  /-- §18.3 [sec:mixture], the terminal lines. -/
  u4b2 : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ t4 t6 t8 c _ Mo _ _ d s => 60 * c.Λ ≤ s →
      SpatialEnd d t6.aS t6.bS 1 t8.C ∧ ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (t4.Cv v'))
    (fun _ _ _ _ t4 t6 t8 c _ Mo _ _ d s => 60 * c.Λ ≤ s →
      SpatialEnd d t6.aS t6.bS 1 t8.C ∧ ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (t4.Cv v'))
  /-- The inputs of the join estimate of §18.2 [inw:12.2]. -/
  u4c : UnitTailPot U Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
    (fun _ l _ _ _ t6 t8 c Fam _ _ _ d s =>
      SpatialFirst d Fam t6.aEnd t6.bS (capLen c.𝔟 c.s₀ s) t8.C →
      let d₀ := clData (l := l) c.E c.𝔪 c.γ c.Y (0, 0) (fun _ => c.mf)
      JumpHyp d d₀ (d₀.β / d₀.m) s c.𝔪 c.𝔟 (c.A s) (c.B s) t8.C t6.aEnd t6.bS
        (capLen c.𝔟 c.s₀ s) ∧ LocalPoinc d Cgp)

/-- The constants of the step units in the order of Proposition 19 [pr:warm], for one frame with the
record `UnitFrame.OK`. After `C_g`: `C_pass ≥ C_a` and a lower bound of `C_P`; after `A_b`: the tier
of tier 4 with `C_{m'} = B_* + 1 + 2δ_l^{−4l}`; after `M_o, B₀, D_*, a_ρ, C_F, C_c`: the tier of
step 6 with the common rate `a_*` below the rate of the bridge and the rates of §18.3 [sec:mixture],
`L₁ ≥ 2` and `L₂ > 32`. At these tiers the eleven units hold together, so that the hypotheses of
`warmRun_path` on the constants and on the units are compatible. -/
theorem warmRun_units_choice (h : Units) {U : UnitFrame} {c₀ C₀ cf Cf cg Csp : ℝ} (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (hcf : 0 < cf) (hCf : 0 < Cf) (hcg : 0 < cg) (hCsp : 0 < Csp)
    (hU : U.OK c₀ C₀ cf Cf cg Csp) :
    ∃ Cgp : ℝ, 0 < Cgp ∧ ∀ Ca : ℝ, 0 < Ca → ∃ Cpass CPb : ℝ, Ca ≤ Cpass ∧ 0 < CPb ∧
    ∀ t2 : Tier2, t2.OK → t2.Ca = Ca → t2.Cpass = Cpass → CPb ≤ t2.CP →
    ∀ Ab : ℝ, 1 ≤ Ab → ∃ t4 : Tier4, t4.OK ∧
      (∀ m' : ℕ, t4.Cm m' = t2.Bs + 1 +
        2 * t4.δl (max 100 ((m' + 1) / 2)) ^ (-(4 * max 100 ((m' + 1) / 2) : ℤ))) ∧
    ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∃ t6 : Tier6, t6.OK ∧
      t6.aS ≤ bridgeRate t6.τ t6.bS t6.δR t6.ap t6.ζm ∧ t6.aS ≤ t6.δE ^ t6.bS ∧
      t6.aS ≤ t6.aEnd * kwExp / (1600 * Ab) ∧ 2 ≤ t6.L₁ ∧ 32 < t6.L₂ ∧
      WarmUnitTails U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 Cgp := by
  have hk : (0 : ℝ) < kwExp := by norm_num [kwExp]
  obtain ⟨Cgp, hCgp, u4c⟩ := h.u4c U _ _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hCsp hU
  refine ⟨Cgp, hCgp, fun Ca hCa => ?_⟩
  obtain ⟨Cpass, hCpass, u2a⟩ := h.u2a U _ _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hCsp hU Ca hCa
  obtain ⟨CPb, hCPb, u2b⟩ := h.u2b U _ _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hCsp hU
  refine ⟨Cpass, CPb, hCpass, hCPb, fun t2 h2 e1 e2 h2P Ab hAb => ?_⟩
  obtain ⟨n₀, K₀, hn₀, hK₀, u3a⟩ := h.u3a U _ _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hCsp hU t2 h2 Ab hAb
  obtain ⟨δl, Cm, hδl, hCm, u4a⟩ :=
    h.u4a U _ _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hCsp hU t2 h2 Ab hAb K₀ hK₀
  obtain ⟨kP, δ₁, B0', hv⟩ :=
    h.u4b1 U _ _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hCsp hU t2 h2 Ab hAb K₀ Cm δl hK₀ hδl
  obtain ⟨Cv, -, u4b2⟩ :=
    h.u4b2 U _ _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hCsp hU t2 h2 Ab hAb K₀ Cm kP δ₁ B0' hK₀
  have h4 : Tier4.OK ⟨Cm, Cv, n₀, K₀, δl, kP, δ₁, B0'⟩ :=
    ⟨hn₀, hK₀, hδl, fun v => ⟨(hv v).1, (hv v).2.1, (hv v).2.2.1, (hv v).2.2.2.1⟩⟩
  refine ⟨⟨Cm, Cv, n₀, K₀, δl, kP, δ₁, B0'⟩, h4, hCm, fun Mo B₀ DS aρ CF Cc h5 => ?_⟩
  obtain ⟨τ, b, δ, hτ, hb, hb1, hδ, -, -, u3b⟩ :=
    h.u3b U _ _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hCsp hU t2 h2 Ab hAb _ h4 Mo B₀ DS aρ CF Cc h5
  obtain ⟨aac, L₁, haac, hL₁, u3c1⟩ :=
    h.u3c1 U _ _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hCsp hU t2 h2 Ab hAb _ h4 Mo B₀ DS aρ CF Cc h5
      τ b δ hτ hb hb1 hδ
  obtain ⟨L₂, ap, hL₂, hap, -, u3c2⟩ :=
    h.u3c2 U _ _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hCsp hU t2 h2 Ab hAb _ h4 Mo B₀ DS aρ CF Cc h5
      τ b δ aac L₁ hτ hb hb1 hδ haac (by linarith)
  obtain ⟨aEnd, ζm, ad, L₀s, haE, hζ, hζ1, hζτ, hζa, had, hadE, hLs, hLs', u3d⟩ :=
    h.u3d U _ _ _ _ _ _ hc₀ hC₀ hcf hCf hcg hCsp hU t2 h2 Ab hAb _ h4 Mo B₀ DS aρ CF Cc h5
      τ b δ aac ap hτ hb hb1 hδ haac hap
  obtain ⟨kE, δE, BE, hkE, hδE, -, hBE, u4b1⟩ :=
    (hv 0).2.2.2.2 _ h4 rfl rfl rfl rfl rfl rfl Mo B₀ DS aρ CF Cc h5 τ b δ aac ap aEnd hb hb1 haE
  obtain ⟨aS, haS⟩ : ∃ aS : ℝ, aS = min (min ad (δE ^ b))
      (min (aEnd * kwExp / (1600 * Ab)) (bridgeRate τ b δ ap ζm)) := ⟨_, rfl⟩
  have haS0 : 0 < aS := by
    have h1 : 0 < δE ^ b := Real.rpow_pos_of_pos hδE _
    have h2 : 0 < ζm ^ b := Real.rpow_pos_of_pos hζ _
    have h3 : 0 < (δ * ζm) ^ b := Real.rpow_pos_of_pos (mul_pos hδ hζ) _
    rw [haS]
    exact lt_min (lt_min had h1) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hs1 : aS ≤ ad := haS.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : aS ≤ δE ^ b := haS.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : aS ≤ aEnd * kwExp / (1600 * Ab) :=
    haS.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs4 : aS ≤ bridgeRate τ b δ ap ζm :=
    haS.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hLs0 : 0 < L₀s := by
    have : 0 < Real.log 16 := Real.log_pos (by norm_num)
    linarith
  have h6 : Tier6.OK ⟨aS, aEnd, b, L₀s, τ, δ, ζm, aac, ap, L₁, L₂, kE, δE, BE⟩ :=
    ⟨haS0, hs1.trans_lt hadE, hb, hb1, hLs0, hτ, hδ, hζ, hζ1, haac, hap, by linarith,
      by linarith, hLs, hLs', hkE, hδE, hBE⟩
  exact ⟨_, h6, hs4, hs2, hs3, hL₁, by linarith,
    { u2a := u2a t2 h2 e1 e2 Ab hAb _ h4 Mo B₀ DS aρ CF Cc h5 _ h6
      u2b := u2b t2 h2 h2P Ab hAb _ h4 Mo B₀ DS aρ CF Cc h5 _ h6
      u3a := u3a _ h4 rfl rfl Mo B₀ DS aρ CF Cc h5 _ h6
      u3b := u3b _ h6 rfl rfl rfl hζτ hζa
      u3c1 := u3c1 _ h6 rfl rfl rfl rfl rfl hζτ hζa
      u3c2 := u3c2 _ h6 rfl rfl rfl rfl rfl rfl rfl hζτ hζa
      u3d := u3d _ h6 rfl rfl rfl rfl rfl rfl rfl hs1 rfl
      u4a := u4a _ h4 rfl rfl rfl Mo B₀ DS aρ CF Cc h5 _ h6
      u4b1 := u4b1 _ h6 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      u4b2 := u4b2 _ h4 rfl rfl rfl rfl rfl rfl Mo B₀ DS aρ CF Cc h5 _ h6 hs2 hs3
      u4c := u4c t2 h2 Ab hAb _ h4 Mo B₀ DS aρ CF Cc h5 _ h6 }⟩

/-- One pathwise piece with its tests, on the start event `warmStartSet`, for the allowances `caps`:
the tests have the property `Q` and the piece holds for all corrections with `CorrHyp`. -/
def WarmPathBody (U : UnitFrame) (caps : CapsFn) (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2)
    (t4 : Tier4) (t6 : Tier6)
    (r : ℝ → ℝ) (LineN LineJ : ℝ → LineFn) : BodyFn :=
  fun _ Cs jmax C ϑ 𝔪 γ 𝔟 l _ E m n Ωs _ P _ g N k Fam =>
    let t8 : Tier8 := ⟨Cs, jmax, C, ϑ⟩
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let c := warmCtx DS 𝔪 γ 𝔟 l E m g N k (caps t2.Bs 𝔪 𝔟 m.im)
    ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
        Set (GridSpace (Site l) n Ωs),
    prop_Tests (r 𝔪) P k N (CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc) T ∧
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc ℰ →
    StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N
      (warmStartSet U Ab B₀ DS aρ CF t2 t6 t8 𝔪 γ 𝔟 l E m n Ωs g k ↑Fam c) (T ℰ)
      (JoinOK 𝔟 Ab t6.aEnd t6.bS c.A c.s₀) (WarmProv t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) ↑Fam Mo)
      (LineN (U.delta t8 𝔟 m.im) l t2 t4 t6 t8 c ↑Fam Mo)
      (LineJ (U.delta t8 𝔟 m.im) l t2 t4 t6 t8 c ↑Fam Mo)

/-- A pathwise piece passes to a smaller start event, smaller tests and weaker lines. -/
private theorem warmPathAux_stepPath_mono {n : ℕ} {Ωs : Fin (n + 1) → Type}
    {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ} {N : ℕ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {Start Start' : Set (GridSpace (Site l) n Ωs)} {T T' : ℕ → Set (GridSpace (Site l) n Ωs)}
    {Jn : RespData l → RespData l → Matrix (Site l) (Site l) ℝ → ℝ → Prop}
    {Prov LineN LineJ LineN' LineJ' : RespData l → ℝ → RespData l → ℝ → Prop}
    (hS : Start' ⊆ Start) (hT : ∀ j, T' j ⊆ T j)
    (hN : ∀ dF sF d s, LineN dF sF d s → LineN' dF sF d s)
    (hJ : ∀ dF sF d s, LineJ dF sF d s → LineJ' dF sF d s)
    (h : StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N Start T Jn Prov LineN LineJ) :
    StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N Start' T' Jn Prov LineN' LineJ' := by
  intro ω j hj hω ht hjn
  obtain ⟨h1, h2⟩ := h ω j hj (hS hω) (fun j' hj' => hT j' (ht j' hj')) hjn
  exact ⟨fun i hi hi' hp hq => hN _ _ _ _ (h1 i hi hi' hp hq),
    fun j' hj' hj'' hp hq => hJ _ _ _ _ (h2 j' hj' hj'' hp hq)⟩

/-- Two pathwise pieces with the same premises give the conjunction of their lines. -/
private theorem warmPathAux_stepPath_and {n : ℕ} {Ωs : Fin (n + 1) → Type}
    {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ} {N : ℕ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {Start : Set (GridSpace (Site l) n Ωs)} {T : ℕ → Set (GridSpace (Site l) n Ωs)}
    {Jn : RespData l → RespData l → Matrix (Site l) (Site l) ℝ → ℝ → Prop}
    {Prov LineN LineJ LineN' LineJ' : RespData l → ℝ → RespData l → ℝ → Prop}
    (h : StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N Start T Jn Prov LineN LineJ)
    (h' : StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N Start T Jn Prov LineN' LineJ') :
    StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N Start T Jn Prov
      (fun dF sF d s => LineN dF sF d s ∧ LineN' dF sF d s)
      (fun dF sF d s => LineJ dF sF d s ∧ LineJ' dF sF d s) := by
  intro ω j hj hω ht hjn
  obtain ⟨h1, h2⟩ := h ω j hj hω ht hjn
  obtain ⟨h1', h2'⟩ := h' ω j hj hω ht hjn
  exact ⟨fun i hi hi' hp hq => ⟨h1 i hi hi' hp hq, h1' i hi hi' hp hq⟩,
    fun j' hj' hj'' hp hq => ⟨h2 j' hj' hj'' hp hq, h2' j' hj' hj'' hp hq⟩⟩

/-- The scale `𝔪` is above any given value past the threshold, which may depend on `L₀`. -/
private theorem warmPathAux_large (U : UnitFrame) (Ab B₀ CF L₀s : ℝ) (M : ℝ → ℝ) :
    AsmTail U Ab B₀ CF L₀s (fun L₀ _ _ _ _ 𝔪 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => M L₀ ≤ 𝔪) :=
  ⟨0, fun L₀ _ _ _ _ _ => ⟨1, 1, one_pos, one_pos, fun _ _ _ => ⟨0, M L₀,
    fun _ _ _ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h⟩⟩⟩

/-- Two pathwise pieces for the allowances `caps`, on the intersection of their tests and at the sum
of the rates. -/
private theorem warmPathAux_and {U : UnitFrame} {caps : CapsFn} {Ab B₀ DS aρ CF Cc : ℝ} {Mo : ℕ}
    {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} (hU : U.MeshMono) {r r' : ℝ → ℝ}
    (hr : ∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ r 𝔪) (hr' : ∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ r' 𝔪)
    {LineN LineJ LineN' LineJ' : ℝ → LineFn}
    (h : AsmTail U Ab B₀ CF t6.L₀s
      (WarmPathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 r LineN LineJ))
    (h' : AsmTail U Ab B₀ CF t6.L₀s
      (WarmPathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 r' LineN' LineJ')) :
    AsmTail U Ab B₀ CF t6.L₀s
      (WarmPathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 (fun 𝔪 => r 𝔪 + r' 𝔪)
        (fun Δ l _ t2 t4 t6 t8 c Fam Mo dF sF d s =>
          LineN Δ l t2 t4 t6 t8 c Fam Mo dF sF d s ∧ LineN' Δ l t2 t4 t6 t8 c Fam Mo dF sF d s)
        (fun Δ l _ t2 t4 t6 t8 c Fam Mo dF sF d s =>
          LineJ Δ l t2 t4 t6 t8 c Fam Mo dF sF d s ∧
            LineJ' Δ l t2 t4 t6 t8 c Fam Mo dF sF d s)) := by
  refine AsmTail.weaken (AsmTail.and hU (warmPathAux_large U Ab B₀ CF t6.L₀s fun _ => 1)
    (AsmTail.and hU h h')) ?_
  rintro L₀ Cs jmax C ϑ 𝔪 γ 𝔟 l _ E m n Ωs _ P _ g N k Fam ⟨h1, ⟨T, hT, hp⟩, T', hT', hp'⟩
  refine ⟨_, hT.inter (hr 𝔪 h1) (hr' 𝔪 h1) hT', fun ℰ hℰ => warmPathAux_stepPath_and ?_ ?_⟩
  · exact warmPathAux_stepPath_mono (le_refl _) (fun _ => Set.inter_subset_left)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (hp ℰ hℰ)
  · exact warmPathAux_stepPath_mono (le_refl _) (fun _ => Set.inter_subset_right)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (hp' ℰ hℰ)

/-- A line of the frame of the warm stage, with the premise `TwJoin` at the joins, as a pathwise
piece on `warmStartSet` with the join outputs `JoinOK`. -/
private theorem warmPathAux_ofTail {c C ϑ₁ : ℝ} {CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ}
    {Ab B₀ DS aρ CF Cc : ℝ} {Mo : ℕ} {t2 : Tier2} {t4 : Tier4} {t6 : Tier6}
    (hq : 0 ≤ t6.aEnd * kwExp / (1600 * Ab)) {LineN LineJ : ℝ → LineFn}
    (h : EdgeTail c C ϑ₁ CspF Ab B₀ DS aρ CF Cc Mo t2 t4 t6 LineN LineJ) :
    AsmTail (edgeUnitFrame c C ϑ₁ CspF) Ab B₀ CF t6.L₀s
      (WarmPathBody (edgeUnitFrame c C ϑ₁ CspF) edgeCaps Ab B₀ DS aρ CF Cc Mo t2 t4 t6
        (fun 𝔪 => 𝔪 ^ (-DS) / 64) LineN LineJ) := by
  obtain ⟨j, h⟩ := h
  refine ⟨j, fun L₀ hL Cs jmax hCs hj => ?_⟩
  obtain ⟨C₀, ϑ₀, hC₀, hϑ₀, h⟩ := h L₀ hL Cs jmax hCs hj
  refine ⟨C₀, ϑ₀, hC₀, hϑ₀, fun C' ϑ ht8 => ?_⟩
  obtain ⟨Ag, 𝔪₀, h⟩ := h C' ϑ ht8
  refine ⟨Ag, 𝔪₀, fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hFam => ?_⟩
  obtain ⟨T, hT, h⟩ := h 𝔪 γ 𝔟 h𝔪 l E m n Ωs P g N k hf Fam hFam
  refine ⟨T, prop_tests_of_step hT, fun ℰ hℰ => ?_⟩
  intro ω i hi hω ht hjn
  exact h ℰ hℰ ω i hi hω.1.1 ht fun j' hj' => twWarmPath_join hq (hjn j' hj')

/-- The scalar, smoothing and row lines of §§17.3–17.4 as one pathwise piece with the join outputs
`JoinOK`: for `B₀ > 40`, then `C_P` above a constant of `B₀`, then `B_*` above a constant of `C_P`,
with tests of rate `(3/64)u^{−D_*}`. -/
theorem warmPieces_tail {c C ϑ₁ : ℝ} {CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ}
    (hsc : EdgeScLine c C ϑ₁ CspF) (hsm : EdgeSmLine c C ϑ₁ CspF) (hrow : EdgeRowLine c C ϑ₁ CspF)
    {B₀ : ℝ} (hB₀ : 40 < B₀) :
    ∃ CP₁ : ℝ, 0 < CP₁ ∧ ∀ CP : ℝ, CP₁ ≤ CP → ∃ B₁ : ℝ, 0 < B₁ ∧
    ∀ (Ab DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6), 1 ≤ Ab →
      Step5 B₀ DS aρ CF Cc → t2.OK → t4.OK → t6.OK → t2.CP = CP → B₁ ≤ t2.Bs →
      AsmTail (edgeUnitFrame c C ϑ₁ CspF) Ab B₀ CF t6.L₀s
        (WarmPathBody (edgeUnitFrame c C ϑ₁ CspF) edgeCaps Ab B₀ DS aρ CF Cc Mo t2 t4 t6
          (fun 𝔪 => 𝔪 ^ (-DS) / 64 + (𝔪 ^ (-DS) / 64 + 𝔪 ^ (-DS) / 64))
          (fun Δ _ _ t2 _ _ t8 c _ _ dF sF d s => WarmPieceLine t2 t8 c Δ dF sF d s)
          (fun Δ _ _ t2 _ _ t8 c _ _ dF sF d s => WarmPieceLine t2 t8 c Δ dF sF d s)) := by
  obtain ⟨CP₁, hCP₁, hsm⟩ := hsm B₀ hB₀
  refine ⟨CP₁, hCP₁, fun CP hCP => ?_⟩
  obtain ⟨B₁, hB₁, hrow⟩ := hrow CP (hCP₁.trans_le hCP)
  refine ⟨B₁, hB₁, fun Ab DS aρ CF Cc Mo t2 t4 t6 hAb h5 h2 h4 h6 hCP' hBs => ?_⟩
  have hU := edgeUnitFrame_mesh c C ϑ₁ CspF
  have hq : 0 ≤ t6.aEnd * kwExp / (1600 * Ab) :=
    div_nonneg (mul_nonneg (h6.1.trans h6.2.1).le (by norm_num [kwExp])) (by linarith)
  have hr : ∀ 𝔪 : ℝ, 1 ≤ 𝔪 → 0 ≤ 𝔪 ^ (-DS) / 64 := fun 𝔪 h1 =>
    div_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num)
  have p1 := warmPathAux_ofTail hq (hsc t2 h2 Ab hAb t4 h4 Mo B₀ DS aρ CF Cc h5 t6 h6)
  have p2 := warmPathAux_ofTail hq
    (hsm t2 h2 (hCP.trans_eq hCP'.symm) Ab hAb t4 h4 Mo DS aρ CF Cc h5 t6 h6)
  have p3 := warmPathAux_ofTail hq
    (hrow t2 h2 hCP' hBs Ab hAb t4 h4 Mo B₀ DS aρ CF Cc h5 t6 h6)
  exact warmPathAux_and hU hr (fun 𝔪 h1 => add_nonneg (hr 𝔪 h1) (hr 𝔪 h1)) p1
    (warmPathAux_and hU hr hr p2 p3)

variable {U : UnitFrame} {caps : CapsFn} {Ab B₀ DS aρ CF Cc : ℝ} {Mo : ℕ} {t2 : Tier2} {t4 : Tier4}
  {t6 : Tier6}

/-- Two pathwise pieces for the allowances `caps` give the conjunction of their lines on the
intersection of the tests, at the sum of the rates. -/
theorem warmRun_body_and (hU : U.MeshMono) {r r' : ℝ → ℝ} (hr : ∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ r 𝔪)
    (hr' : ∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ r' 𝔪) {LineN LineJ LineN' LineJ' : ℝ → LineFn}
    (h : AsmTail U Ab B₀ CF t6.L₀s
      (WarmPathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 r LineN LineJ))
    (h' : AsmTail U Ab B₀ CF t6.L₀s
      (WarmPathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 r' LineN' LineJ')) :
    AsmTail U Ab B₀ CF t6.L₀s
      (WarmPathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 (fun 𝔪 => r 𝔪 + r' 𝔪)
        (fun Δ l _ t2 t4 t6 t8 c Fam Mo dF sF d s =>
          LineN Δ l t2 t4 t6 t8 c Fam Mo dF sF d s ∧ LineN' Δ l t2 t4 t6 t8 c Fam Mo dF sF d s)
        (fun Δ l _ t2 t4 t6 t8 c Fam Mo dF sF d s =>
          LineJ Δ l t2 t4 t6 t8 c Fam Mo dF sF d s ∧
            LineJ' Δ l t2 t4 t6 t8 c Fam Mo dF sF d s)) := by
  exact warmPathAux_and hU hr hr' h h'

/-- The state before join `0` reads no correction. -/
private theorem warmPathAux_preE_zero {n : ℕ} {Ωs : Fin (n + 1) → Type} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ)
    (g : GridNodes n) (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs) :
    stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0 = stagePreE E 𝔪 γ 𝔟 ρ m g ℰ' k ω 0 := by
  have h : ∀ ℱ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
      stageBaseE m.im ℱ ω 0 = hopping l := fun ℱ => by simp [stageBaseE]
  simp only [stagePreE, stagePreOfE, stagePreRootE, h]

/-- A step unit with the start margins as a pathwise piece for the allowances `caps`. -/
private theorem warmPathAux_of_unitMF {LineN LineJ : ℝ → LineFn} (hU : U.MeshMono)
    (hcap : AsmTail U Ab B₀ CF t6.L₀s (WarmCapsBody caps t2))
    (h : UnitTailMF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 LineN LineJ) :
    AsmTail U Ab B₀ CF t6.L₀s (WarmPathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6
      (fun 𝔪 => 𝔪 ^ (-DS) / 64) LineN LineJ) := by
  refine AsmTail.weaken (AsmTail.and hU hcap h) ?_
  rintro L₀ Cs jmax C ϑ 𝔪 γ 𝔟 l _ E m n Ωs _ P _ g N k Fam ⟨⟨h1, h2⟩, T, hT, h3⟩
  refine ⟨T, prop_tests_of_step hT, fun ℰ hℰ => stepPathE_mono ?_ (h3 ℰ hℰ _ _ h1 h2)⟩
  rintro ω ⟨⟨hω, -⟩, hω'⟩
  refine ⟨hω, ?_⟩
  have e := warmPathAux_preE_zero E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ (fun _ _ => 0) k ω
  simp only [Set.mem_ofPred_eq] at hω' ⊢
  rw [e]
  exact hω'

/-- A step unit as a pathwise piece for the allowances `caps`. -/
private theorem warmPathAux_of_unitF {LineN LineJ : ℝ → LineFn} (hU : U.MeshMono)
    (hcap : AsmTail U Ab B₀ CF t6.L₀s (WarmCapsBody caps t2))
    (h : UnitTailF U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 LineN LineJ) :
    AsmTail U Ab B₀ CF t6.L₀s (WarmPathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6
      (fun 𝔪 => 𝔪 ^ (-DS) / 64) LineN LineJ) :=
  warmPathAux_of_unitMF hU hcap (unitTailMF_of_F h)

/-- A step unit on `startPot` as a pathwise piece for the allowances `caps`. -/
private theorem warmPathAux_of_unitPot {LineN LineJ : ℝ → LineFn} (hU : U.MeshMono)
    (hcap : AsmTail U Ab B₀ CF t6.L₀s (WarmCapsBody caps t2))
    (h : UnitTailPot U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 LineN LineJ) :
    AsmTail U Ab B₀ CF t6.L₀s (WarmPathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6
      (fun 𝔪 => 𝔪 ^ (-DS) / 64) LineN LineJ) := by
  refine AsmTail.weaken (AsmTail.and hU hcap h) ?_
  rintro L₀ Cs jmax C ϑ 𝔪 γ 𝔟 l _ E m n Ωs _ P _ g N k Fam ⟨⟨h1, -⟩, T, hT, h3⟩
  exact ⟨T, prop_tests_of_step hT, fun ℰ hℰ =>
    stepPathE_mono Set.inter_subset_left (h3 ℰ hℰ _ _ h1)⟩

/-- The eleven step units together: one pathwise piece with the lines `WarmUnitLine` at the nodes
and the incoming states and `WarmInLine` at the incoming states, with tests of rate
`(11/64)𝔪^{−D_*}`. The premise of L4-c, the spatial line at the rate `a_end`, is the join line of
the restart, §18.2 [inw:12.2], at the same state. -/
theorem warmRun_units_body (hU : U.MeshMono)
    (hcap : AsmTail U Ab B₀ CF t6.L₀s (WarmCapsBody caps t2))
    (h4 : t4.OK) {Cgp : ℝ} (h : WarmUnitTails U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 Cgp) :
    AsmTail U Ab B₀ CF t6.L₀s
      (WarmPathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 (fun 𝔪 => 11 * (𝔪 ^ (-DS) / 64))
        (fun _ _ _ t2 t4 t6 t8 c Fam Mo dF sF d s => WarmUnitLine t2 t4 t6 t8 c Fam Mo dF sF d s)
        (fun _ _ _ t2 t4 t6 t8 c Fam Mo dF sF d s => WarmUnitLine t2 t4 t6 t8 c Fam Mo dF sF d s ∧
          WarmInLine t6 t8 c Cgp Fam d s)) := by
  have h0 : ∀ 𝔪 : ℝ, 1 ≤ 𝔪 → 0 ≤ 𝔪 ^ (-DS) / 64 := fun 𝔪 h1 =>
    div_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num)
  have ha : ∀ {r r' : ℝ → ℝ}, (∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ r 𝔪) → (∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ r' 𝔪) →
      ∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ r 𝔪 + r' 𝔪 := fun h h' 𝔪 h1 => add_nonneg (h 𝔪 h1) (h' 𝔪 h1)
  have b1 := warmRun_body_and hU h0 h0 (warmPathAux_of_unitF hU hcap h.u4b2)
    (warmPathAux_of_unitPot hU hcap h.u4c)
  have b2 := warmRun_body_and hU h0 (ha h0 h0) (warmPathAux_of_unitF hU hcap h.u4b1) b1
  have b3 := warmRun_body_and hU h0 (ha h0 (ha h0 h0)) (warmPathAux_of_unitF hU hcap h.u4a) b2
  have b4 := warmRun_body_and hU h0 (ha h0 (ha h0 (ha h0 h0)))
    (warmPathAux_of_unitF hU hcap h.u3d) b3
  have b5 := warmRun_body_and hU h0 (ha h0 (ha h0 (ha h0 (ha h0 h0))))
    (warmPathAux_of_unitF hU hcap h.u3c2) b4
  have b6 := warmRun_body_and hU h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 h0)))))
    (warmPathAux_of_unitF hU hcap h.u3c1) b5
  have b7 := warmRun_body_and hU h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 h0))))))
    (warmPathAux_of_unitF hU hcap h.u3b) b6
  have b8 := warmRun_body_and hU h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 h0)))))))
    (warmPathAux_of_unitF hU hcap h.u3a) b7
  have b9 := warmRun_body_and hU h0
    (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 h0))))))))
    (warmPathAux_of_unitMF hU hcap h.u2b) b8
  have b10 := warmRun_body_and hU h0
    (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 (ha h0 h0)))))))))
    (warmPathAux_of_unitF hU hcap h.u2a) b9
  refine AsmTail.weaken (AsmTail.and hU
    (warmPathAux_large U Ab B₀ CF t6.L₀s fun _ => 1) b10) ?_
  rintro L₀ Cs jmax C ϑ 𝔪 γ 𝔟 l _ E m n Ωs _ P _ g N k Fam ⟨h1, T, hT, hp⟩
  refine ⟨T, hT.mono (le_of_eq ?_), fun ℰ hℰ => warmPathAux_stepPath_mono (le_refl _)
    (fun _ => le_refl _) (fun dF sF d s h => ?_) (fun dF sF d s h => ?_) (hp ℰ hℰ)⟩
  · dsimp only
    ring
  · obtain ⟨p1, ⟨p2, p3⟩, p4, p5, p6, p7, -, ⟨p8, -⟩, p9, p10, -⟩ := h
    exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
  · obtain ⟨p1, ⟨p2, p3⟩, p4, p5, p6, p7, p11, ⟨p8, -⟩, p9, p10, p12⟩ := h
    have h𝔪 : (0 : ℝ) ≤ 𝔪 := by linarith
    refine ⟨⟨p1, p2, p3, fun j hj hj' x => (p4 j hj hj' x).trans ?_, p5, p6, p7,
      fun h30 l' hl hl' x => (p8 h30 l' hl hl' x).trans ?_, p9, p10⟩, p11, p12 p11⟩
    · have h2 : 0 ≤ (j : ℝ) ^ 2 * t4.K₀ := mul_nonneg (sq_nonneg _) h4.2.1.le
      nlinarith
    · exact mul_le_mul_of_nonneg_right (by norm_num)
        (zero_le_one.trans (fourth_one_le_rowB4 h𝔪 _ _))

/-- The body of the path of Proposition 19 [pr:warm]: tests of rate `r(𝔪)` such that, for all
corrections with `CorrHyp`, every history of the start event with the bundle before the first join,
the output of join `0` and the join estimate of §18.2 [inw:12.2] at the later joins, has
`WarmHistory` up to every join `J ≤ N` whose earlier stages pass the tests. -/
def WarmHistoryBody (U : UnitFrame) (caps : CapsFn) (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2)
    (t4 : Tier4) (t6 : Tier6) (Cgp : ℝ) (r : ℝ → ℝ) : BodyFn :=
  fun _ Cs jmax C ϑ 𝔪 γ 𝔟 l _ E m n Ωs _ P _ g N k Fam =>
    let t8 : Tier8 := ⟨Cs, jmax, C, ϑ⟩
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let c := warmCtx DS 𝔪 γ 𝔟 l E m g N k (caps t2.Bs 𝔪 𝔟 m.im)
    ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
        Set (GridSpace (Site l) n Ωs),
    prop_Tests (r 𝔪) P k N (CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc) T ∧
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc ℰ →
    ∀ ω ∈ warmStartSet U Ab B₀ DS aρ CF t2 t6 t8 𝔪 γ 𝔟 l E m n Ωs g k ↑Fam c,
    let D := fun i => stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i
    let Pre := fun j => stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω j
    WarmProv t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) ↑Fam Mo (D (k 0)) c.s₀ (Pre 0) c.s₀ →
    JoinOK 𝔟 Ab t6.aEnd t6.bS c.A c.s₀ (Pre 0) (D (k 0)) (ℰ 0 ω) c.s₀ →
    (∀ j, 1 ≤ j → j ≤ N → (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω j).isSome →
      WarmInLine t6 t8 c Cgp ↑Fam (Pre j) (gridTime g (k j)) →
      JoinOK 𝔟 Ab t6.aEnd t6.bS c.A c.s₀ (Pre j) (D (k j)) (ℰ j ω) (gridTime g (k j))) →
    ∀ J ≤ N, (∀ j < J, ω ∈ T ℰ j) →
      WarmHistory Ab t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) Cgp ↑Fam Mo ρ g k ℰ ω J

/-- The deterministic relations of the path at large `𝔪` over a frame with the records `BaseOK`,
`RootOK` and `DeltaOK`: `WarmScale`, `1 < 𝔟`, and the first join at `s₀` (§17.1 [sub:warm-1]). -/
private theorem warmPathAux_scale_tail (hAb : 1 ≤ Ab) (hU : U.MeshMono) (hB : U.BaseOK)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hR : U.RootOK c₀ C₀) (hD : U.DeltaOK)
    (hcap : AsmTail U Ab B₀ CF t6.L₀s (WarmCapsBody caps t2))
    (h2 : t2.OK) (h4 : t4.OK) (h6 : t6.OK)
    (hrate : t6.aS ≤ bridgeRate t6.τ t6.bS t6.δR t6.ap t6.ζm)
    (hcm : ∀ m' : ℕ, t4.Cm m' = t2.Bs + 1 +
      2 * t4.δl (max 100 ((m' + 1) / 2)) ^ (-(4 * max 100 ((m' + 1) / 2) : ℤ))) :
    AsmTail U Ab B₀ CF t6.L₀s (fun _ Cs jmax C ϑ 𝔪 γ 𝔟 l _ E m _ _ _ _ _ g N k _ =>
      WarmScale t2 t4 t6 ⟨Cs, jmax, C, ϑ⟩ (warmCtx DS 𝔪 γ 𝔟 l E m g N k (caps t2.Bs 𝔪 𝔟 m.im))
        (U.delta ⟨Cs, jmax, C, ϑ⟩ 𝔟 m.im) ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) ∧
      1 < 𝔟 ∧ StrictMono k ∧ gridTime g (k 0) = dExp * Real.log 𝔟) := by
  obtain ⟨m1, hB⟩ := hB Ab
  obtain ⟨m2, hR⟩ := hR Ab
  have hframe : AsmTail U Ab B₀ CF t6.L₀s
      (fun L₀ Cs jmax C ϑ 𝔪 γ 𝔟 l _ _ m _ _ _ _ _ g N k _ =>
        bridgeConst t2.Bs t6.τ t6.L₂ ≤ C ∧ 𝔟 ≤ 2 * 𝔪 ∧ 0 < 𝔟 ∧ 𝔪 ≤ 𝔟 ^ Ab ∧ c₀ ≤ m.im ∧
        U.delta ⟨Cs, jmax, C, ϑ⟩ 𝔟 m.im ≤ 1 / 2 ∧
        IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k ∧ 0 < γ) := by
    refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨max 1 (bridgeConst t2.Bs t6.τ t6.L₂), 1,
      lt_max_of_lt_left one_pos, one_pos, fun C ϑ hok => ?_⟩⟩
    obtain ⟨-, -, hC, hϑ, -⟩ := hok
    obtain ⟨m3, hD⟩ := hD ⟨Cs, jmax, C, ϑ⟩ hϑ (one_pos.trans_le (le_of_max_le_left hC)) (1 / 2)
      (by norm_num) Ab
    refine ⟨0, max m1 (max m2 m3), fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _ => ?_⟩
    simp only [max_le_iff] at h𝔪
    obtain ⟨⟨b0, -, b1, b2, b3, -⟩, -, b9⟩ := hB _ _ _ 𝔪 γ 𝔟 l E m n g N k h𝔪.1 hf
    exact ⟨le_of_max_le_right hC, b2, b1, b3, (hR _ _ _ 𝔪 γ 𝔟 l E m n g N k h𝔪.2.1 hf).1,
      (hD _ _ _ 𝔪 γ 𝔟 l E m n g N k h𝔪.2.2 hf).2, b9, b0⟩
  refine AsmTail.weaken (AsmTail.and hU (AsmTail.and hU hframe hcap)
    (warmPathAux_large U Ab B₀ CF t6.L₀s fun L₀ => max 2 (Real.exp (3 * L₀)))) ?_
  rintro L₀ Cs jmax C ϑ 𝔪 γ 𝔟 l _ E m n Ωs _ P _ g N k Fam
    ⟨⟨⟨f1, f2, f3, f4, f5, f6, f7, f8⟩, hcap, -⟩, hM⟩
  obtain ⟨hM2, hMe⟩ := max_le_iff.1 hM
  have h𝔪 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hΛ : 3 * L₀ ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪).2 hMe
  have hl2 : Real.log 2 ≤ Real.log 𝔪 := Real.log_le_log (by norm_num) hM2
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h𝔟 : 1 < 𝔟 := by
    by_contra h
    have := Real.rpow_le_one f3.le (not_lt.1 h) (by linarith : 0 ≤ Ab)
    linarith
  have hb : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    have := Real.log_le_log f3 f2
    rw [Real.log_mul (by norm_num) h𝔪.ne'] at this
    linarith
  have hstart := terminal_firstStart f7 (x := 30 * Real.log 𝔪)
    (by norm_num [dExp]; linarith) (by linarith)
  have hj : firstStart g k N (30 * Real.log 𝔪) + 0.01 * Real.log 𝔪 ≤ 31 * Real.log 𝔪 := by
    linarith
  exact ⟨⟨h2, h4, h6, hrate, f1, hcm, h𝔪1, f8, hc₀.trans_le f5, by linarith, hcap, hj⟩,
    h𝔟, f7.1, f7.2.2.1⟩

/-- The path of Proposition 19 [pr:warm] over a frame `U` and allowances `caps` (the induction over
the stages): the eleven step units and the scalar, smoothing and row pieces, with the relations of
the constants, give `WarmHistoryBody`, with tests of rate `r(𝔪) + (11/64)𝔪^{−D_*}`. -/
theorem warmRun_path (hAb : 1 ≤ Ab) (hU : U.MeshMono) (hB : U.BaseOK) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hR : U.RootOK c₀ C₀) (hD : U.DeltaOK)
    (hcap : AsmTail U Ab B₀ CF t6.L₀s (WarmCapsBody caps t2))
    (h2 : t2.OK) (h4 : t4.OK) (h6 : t6.OK)
    (hrate : t6.aS ≤ bridgeRate t6.τ t6.bS t6.δR t6.ap t6.ζm)
    (hcm : ∀ m' : ℕ, t4.Cm m' = t2.Bs + 1 +
      2 * t4.δl (max 100 ((m' + 1) / 2)) ^ (-(4 * max 100 ((m' + 1) / 2) : ℤ)))
    {Cgp : ℝ} (hunits : WarmUnitTails U Ab B₀ DS aρ CF Cc Mo t2 t4 t6 Cgp) {r : ℝ → ℝ}
    (hr : ∀ 𝔪, 1 ≤ 𝔪 → 0 ≤ r 𝔪)
    (hpieces : AsmTail U Ab B₀ CF t6.L₀s
      (WarmPathBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 r
        (fun Δ _ _ t2 _ _ t8 c _ _ dF sF d s => WarmPieceLine t2 t8 c Δ dF sF d s)
        (fun Δ _ _ t2 _ _ t8 c _ _ dF sF d s => WarmPieceLine t2 t8 c Δ dF sF d s))) :
    AsmTail U Ab B₀ CF t6.L₀s (WarmHistoryBody U caps Ab B₀ DS aρ CF Cc Mo t2 t4 t6 Cgp
      (fun 𝔪 => r 𝔪 + 11 * (𝔪 ^ (-DS) / 64))) := by
  have h0 : ∀ 𝔪 : ℝ, 1 ≤ 𝔪 → 0 ≤ 11 * (𝔪 ^ (-DS) / 64) := fun 𝔪 h1 =>
    mul_nonneg (by norm_num) (div_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num))
  refine AsmTail.weaken (AsmTail.and hU
    (warmPathAux_scale_tail (DS := DS) hAb hU hB hc₀ hR hD hcap h2 h4 h6 hrate hcm)
    (warmRun_body_and hU hr h0 hpieces (warmRun_units_body hU hcap h4 hunits))) ?_
  rintro L₀ Cs jmax C ϑ 𝔪 γ 𝔟 l _ E m n Ωs _ P _ g N k Fam ⟨⟨hS, h𝔟, hk, ht⟩, T, hT, hp⟩
  refine ⟨T, hT, fun ℰ hℰ ω hω hbP hbJ hjoin J hJ htest => ?_⟩
  refine warmRun_path_realization hS h𝔟 hk ht (CJ := 2) (Cc := Cc) hT.1
    (fun ℰ hℰ => warmPathAux_stepPath_mono (le_refl _) (fun _ => le_refl _) (fun _ _ _ _ h => h.2)
      (fun _ _ _ _ h => h.2) (hp ℰ hℰ))
    (fun ℰ hℰ => warmPathAux_stepPath_mono (le_refl _) (fun _ => le_refl _) (fun _ _ _ _ h => h.1)
      (fun _ _ _ _ h => h.1) (hp ℰ hℰ)) hℰ hω ?_ ?_ hjoin hJ htest
  · rw [ht]
    exact hbP
  · rw [ht]
    exact hbJ

end AndersonEdge
