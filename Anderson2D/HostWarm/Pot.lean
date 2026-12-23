module

public import Anderson2D.HostWarm.Assembly
public import Anderson2D.Regrade.CentralCausal

/-!
# The potential of the assigned draws

The statements and theorems of the warm host with the bound of the assigned potential.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder
open Anderson2D.Growth (LowC11)

namespace Anderson2D.Assign

/-- The new end property reads the past only. -/
theorem PastProp.primWp {l n : ℕ} [NeZero l] {F : Fr n} {Mt : HistProp l n} (h : PastProp F Mt)
    (hk : StrictMono F.k) {Z Yo δ CP am ap : ℝ} {w : ℂ} {Mo : ℕ} {Cb Cv : ℕ → ℝ} :
    PastProp F (PrimWp F Mt Z Yo w δ CP Mo Cb Cv am ap) := by
  intro κ a b H hW
  refine ⟨h κ a b H hW.1, fun e => ⟨(hist_past hk H).2.2 Yo ▸ (hW.2 e).1, fun x => ?_⟩⟩
  have h1 : gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf b.G) x =
      gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf a.G) x := by
    unfold gridX
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · simp only [ptOf, H.G i hi]
    · rfl
  rw [h1]
  exact (hW.2 e).2 x

/-- **The new output**: on the event of the assignment the assigned potential at `s_w` is at most
`(1 + N)𝔪^{−.4}`, for every mask. -/
def PotOK {n L k np : ℕ} [NeZero L] [NeZero np] {κ I : Type} {Ωs : Fin (n + 1) → Type} (F : Fr n)
    (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I)
    (Aw : Set (GridSpace (Site L) n Ωs)) : Prop :=
  ∀ ω ∈ Aw, ∀ mk x, |gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf ((As mk).G ω)) x| ≤
    (1 + F.N) * F.𝔪 ^ (-(0.4 : ℝ))

/-- The bound on the primary squares is the bound on the host. -/
theorem potOK_of_prim {n L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type}
    {Ωs : Fin (n + 1) → Type} (F : Fr n) (hk : 4 ≤ k) {Hact : ℝ} {la : I → Tl k}
    {As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I}
    {Aw : Set (GridSpace (Site L) n Ωs)} (hA : ∀ mk, IsAsg F Hact mk la natD (As mk))
    (h : ∀ ω ∈ Aw, ∀ mk a y, |gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf ((As mk).hp ω a).G) y| ≤
      (1 + F.N) * F.𝔪 ^ (-(0.4 : ℝ))) : PotOK F As Aw := by
  intro ω hω mk x
  obtain ⟨a, ha⟩ : ∃ a : Tl k, Host.inWindow L k (ix a) x := by
    have h1 := fun t : ZMod L => (Host.tileOf_spec (by omega : 1 ≤ k) t).1
    have h0 : torusDist x x = 0 := by simp [torusDist, cyclicDist]
    exact ⟨(⟨_, h1 x.1⟩, ⟨_, h1 x.2⟩), Host.window_depth hk (r := 0) (ρ := 0) ⟨x, rfl, rfl, h0.le⟩
      (Nat.zero_le _) x h0.le⟩
  have h1 := h ω hω mk a (Host.primEmb L k np (ix a) x)
  have e : gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf ((As mk).hp ω a).G)
      (Host.primEmb L k np (ix a) x) =
      gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf ((As mk).G ω)) x := by
    unfold gridX
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ptOf, Asg.hp, (hA mk).draws ω a i x ha]
  rwa [e] at h1

/-- `WarmStmt` with `PotOK`. -/
def WarmStmt' (win : ℝ → ℝ → Prop)
    (Adm : ℝ → ℝ → ∀ (l : ℕ) [NeZero l] (kk : ℕ), (Fin kk → Site l) → Prop)
    (Hact pr pu bmax : ℝ → ℝ → ℝ) (Mo : ℕ) (CP d₁ am ap : ℝ) (Cb Cv : ℕ → ℝ) : Prop :=
  ∃ C27 C' : ℝ, 0 < C27 ∧ 1 ≤ C' ∧ ∀ B₀ aρ acap : ℝ, 4000 < B₀ → 19 ≤ aρ →
  ∀ Hr : ℝ → ℝ, RejOK Hr → ∀ δ : ℝ, 0 < δ → ∃ (δ' L₀s : ℝ), 0 < δ' ∧ δ' ≤ δ ∧ ∀ L₀ : ℝ,
    L₀s ≤ L₀ →
  ∃ Ag M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ (n : ℕ) (F : Fr n) (L k np : ℕ) [NeZero L] [NeZero np]
    [NeZero k], k = Host.tileCount L (Host.tileTarget M B₀) → 4 ≤ k →
    np = 6 * Host.tileLen L k → F.At win aρ B₀ L₀ Ag M np → ∀ (Yo : ℝ) (w : ℂ), F.Near Yo w →
  ∀ (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)], SeedRich F Ωs P →
  ∀ (I : Type) [Fintype I] (la : I → Tl k) (lev : I → ℕ) (kk : I → ℕ)
    (pS : ∀ i, Fin (kk i) → Site L),
    (∀ i s, Host.NearTile L k (ix (la i)) (Host.tileLen L k / 4) (pS i s)) →
    (∀ i, (kk i : ℝ) ≤ M) →
    (∀ i, Adm F.𝔪 F.𝔟 np (kk i) fun s => Host.primEmb L k np (ix (la i)) (pS i s)) →
  ∃ (W : HistProp np n) (Wx : I → HistProp np n)
    (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) (Site L ⊕ Site np) I)
    (Aw : Set (GridSpace (Site L) n Ωs)),
    PotOK F As Aw ∧ AsgOut F (Hact M F.𝔟) (Hr M) la lev W Wx P As Aw ∧
    WarmOut F (Hact M F.𝔟) (pr M F.𝔟) (pu M F.𝔟)
      (bmax M F.𝔟) acap M Yo δ' CP C27 C' d₁ w Mo Cb Cv am ap
      la kk pS As Aw

/-- The characteristic lists at the warm endpoint, on potentials with `PotOK`. -/
def HostLists' (Mo : ℕ) (CP am ap : ℝ) (Cb Cv : ℕ → ℝ) : Prop :=
  ∃ C27 C' : ℝ, 0 < C27 ∧ 1 ≤ C' ∧ ∀ B₀ aρ acap D₁ cl : ℝ, 4000 < B₀ → 19 ≤ aρ → 0 < D₁ → 0 < cl →
  ∀ δ : ℝ, 0 < δ →
  ∃ L₀s : ℝ, ∀ L₀ : ℝ, L₀s ≤ L₀ → ∃ Ag M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
  ∀ (n : ℕ) (F : Fr n) (L k np : ℕ) [NeZero L] [NeZero np] [NeZero k],
    k = Host.tileCount L (Host.tileTarget M B₀) → 4 ≤ k → np = 6 * Host.tileLen L k →
    F.At winC aρ B₀ L₀ Ag M np → ∀ (Yo : ℝ) (w : ℂ), F.Near Yo w →
  ∀ (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)], SeedRich F Ωs P →
  ∀ (J : Type) [Fintype J] (nn hh H : J → ℕ) (U : J → ℝ), (Fintype.card J : ℝ) ≤ M →
    (∀ r, LevOK cl M F.𝔪 F.𝔟 (nn r) (hh r) (H r) (U r)) →
  ∃ (I : Type) (_ : Fintype I) (la : I → Tl k) (lev kk : I → ℕ) (pS : ∀ i, Fin (kk i) → Site L)
    (W : HistProp np n) (Wx : I → HistProp np n) (δ' : ℝ)
    (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) (Site L ⊕ Site np) I)
    (Aw : Set (GridSpace (Site L) n Ωs)),
    δ' ≤ δ ∧ PotOK F As Aw ∧ AsgOut F 0 (2 ^ 19 * (2 * D₁ + 34) * Real.log M) la lev W Wx P As Aw ∧
    WarmOut F 0 (F.𝔟 ^ (0.000016 : ℝ)) (F.𝔟 ^ (0.000016 : ℝ)) (M ^ 2) acap M Yo δ' CP C27 C'
      (1 - 1 / 300) w Mo Cb Cv am ap la kk pS As Aw ∧
  ∀ mk : Finset (Tl k), ∃ ν : GridSpace (Site L) n Ωs → Site L → ℂ,
    (∀ ω ∈ Aw, IsPositiveRoot ((As mk).host Yo F ω) 0 (F.bo Yo) (ν ω)) ∧
    ∀ r, ∃ Elig : List (ℤ × ℤ) → Set (GridSpace (Site L) n Ωs),
      (∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)), IsListFrom root (nn r) (hh r) (H r) D →
        ∃ a : Tl k, (∀ s, Host.NearTile L k (ix a) (Host.tileLen L k / 4) (listSite L D s)) ∧
          Elig D = {ω | (As mk).Bu F natD 0 mk ω a ≤ U r}) ∧
      WarmLists (F.k F.N)
        (fun ω => Host.resp (F.Ko Yo) (F.bo Yo) ((As mk).host Yo F ω) (ν ω)) C' Yo (nn r) (hh r)
        (H r) Aw Elig

set_option maxRecDepth 4000 in
/-- **Assembly of the warm host, §§27 and 28**. From the two inputs `PrimAt`, `AuxAt`,
the frame and the two prices: the constants of the passive bound and of the sources precede `B₀`;
then the rejection exponent and `a_cap`; then the stage length, the mesh and `M₀`; then `M`, the
frame and the host. The assigned event has probability `1`, for every side of the host. -/
theorem warm_out' (win : ℝ → ℝ → Prop) (Mt : MtTy)
    (Adm : ℝ → ℝ → ∀ (l : ℕ) [NeZero l] (kk : ℕ), (Fin kk → Site l) → Prop)
    (Hact pr pu bmax ex : ℝ → ℝ → ℝ) (Cc : ℝ) (hCc : 0 < Cc) (hcells : Cells Cc) (Mo : ℕ)
      (cY Cν CP Cw d₁ am ap : ℝ) (Cb Cv : ℕ → ℝ)
    (hMo : 60 ≤ Mo) (hcY : 0 < cY) (hCν : 1 ≤ Cν) (hCP : 0 < CP) (hCw : 1 ≤ Cw)
    (ha : 0 < am ∧ am ≤ ap) (hF : WinOK win cY Cν)
    (hMt : ∀ (Cc : ℝ) (θ : ℝ × ℝ) (n : ℕ) (F : Fr n) (l : ℕ) [NeZero l], StrictMono F.k →
      PastProp F (Mt Cc θ F l)) (hpr : PriceAt win Mt Hact pr bmax ex)
    (hpu : FreeAt win Mt pu)
    (hP : PrimAt' win Mt Cc Mo CP Cb Cv am ap) (hA : AuxAt win Mt Cc Adm Cw d₁) :
    ∃ C27 C' : ℝ, 0 < C27 ∧ 1 ≤ C' ∧ ∀ B₀ aρ acap : ℝ, 4000 < B₀ → 19 ≤ aρ →
    ∀ Hr : ℝ → ℝ, RejOK Hr → ∀ δ : ℝ, 0 < δ → ∃ (δ' L₀s : ℝ), 0 < δ' ∧ δ' ≤ δ ∧ ∀ L₀ : ℝ,
      L₀s ≤ L₀ →
    ∃ Ag M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ (n : ℕ) (F : Fr n) (L k np : ℕ) [NeZero L] [NeZero np]
      [NeZero k], k = Host.tileCount L (Host.tileTarget M B₀) → 4 ≤ k →
      np = 6 * Host.tileLen L k → F.At win aρ B₀ L₀ Ag M np → ∀ (Yo : ℝ) (w : ℂ), F.Near Yo w →
    ∀ (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)], SeedRich F Ωs P →
    ∀ (I : Type) [Fintype I] (la : I → Tl k) (lev : I → ℕ) (kk : I → ℕ)
      (pS : ∀ i, Fin (kk i) → Site L),
      (∀ i s, Host.NearTile L k (ix (la i)) (Host.tileLen L k / 4) (pS i s)) →
      (∀ i, (kk i : ℝ) ≤ M) →
      (∀ i, Adm F.𝔪 F.𝔟 np (kk i) fun s => Host.primEmb L k np (ix (la i)) (pS i s)) →
    ∃ (W : HistProp np n) (Wx : I → HistProp np n)
      (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) (Site L ⊕ Site np) I)
      (Aw : Set (GridSpace (Site L) n Ωs)),
      PotOK F As Aw ∧ AsgOut F (Hact M F.𝔟) (Hr M) la lev W Wx P As Aw ∧
      WarmOut F (Hact M F.𝔟) (pr M F.𝔟) (pu M F.𝔟)
        (bmax M F.𝔟) acap M Yo δ' CP C27 C' d₁ w Mo Cb Cv am ap
        la kk pS As Aw := by
  classical
  obtain ⟨C27, δl, hC27, hδl, hlow⟩ := host_lowC11 CP hCP
  obtain ⟨C', δs, hC', hδs, hhost⟩ := host_source Cw Cν Cb Cv hCw hCν
  refine ⟨C27, C', hC27, hC', fun B₀ aρ acap hB₀ haρ Hr hHr δ hδ => ?_⟩
  obtain ⟨DS, MH, hDS, hHr⟩ := hHr
  obtain ⟨Mr, -, hroot⟩ := Host.host_root B₀ hB₀ (1 / 2) ⟨by norm_num, le_rfl⟩
  obtain ⟨Ml, -, hlow⟩ := hlow B₀ (Cν + 1) Mo Cb Cv am ap hB₀ hMo ha.1 ha.2
  obtain ⟨Mh, -, hhost⟩ := hhost B₀ cY CP hB₀ hcY
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = min (min δ δl) (min δs (1 / 16)) := ⟨_, rfl⟩
  have hd0 : 0 < δ' := by
    rw [hδ']
    exact lt_min (lt_min hδ hδl) (lt_min hδs (by norm_num))
  have hd1 : δ' ≤ δ := by rw [hδ']; exact (min_le_left _ _).trans (min_le_left _ _)
  have hd2 : δ' ≤ δl := by rw [hδ']; exact (min_le_left _ _).trans (min_le_right _ _)
  have hd3 : δ' ≤ δs := by rw [hδ']; exact (min_le_right _ _).trans (min_le_left _ _)
  have hd4 : δ' ≤ 1 / 16 := by rw [hδ']; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨L1, hP⟩ := hP aρ B₀ DS δ' haρ hB₀ hDS hd0
  obtain ⟨L2, hA⟩ := hA aρ B₀ δ' haρ hB₀ hd0
  refine ⟨δ', max 1 (max L1 L2), hd0, hd1, fun L₀ hL₀ => ?_⟩
  simp only [max_le_iff] at hL₀
  obtain ⟨l1, l2, l3⟩ := hL₀
  obtain ⟨θ₁, A1, M1, h11, h12, hP⟩ := hP L₀ l2
  obtain ⟨θ₂, A2, M2, h21, h22, hA⟩ := hA L₀ l3
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ × ℝ, θ = (max θ₁.1 θ₂.1, min θ₁.2 θ₂.2) := ⟨_, rfl⟩
  have t1 : 0 < θ.1 := by rw [hθ]; exact lt_max_of_lt_left h11
  have t2 : 0 < θ.2 := by rw [hθ]; exact lt_min h12 h22
  obtain ⟨MF, -, hF⟩ := hF aρ B₀ L₀ Cc l1
  obtain ⟨Mp, hpr⟩ := hpr Cc aρ B₀ L₀ θ hCc l1 t1 t2
  obtain ⟨Mu, hpu⟩ := hpu Cc aρ B₀ L₀ θ hCc l1 t1 t2
  obtain ⟨Me, hres⟩ := residuals_of_price cY acap hcY
  refine ⟨max A1 A2,
    max (max (max 2 MH) (max Mr Ml)) (max (max Mh (max M1 M2)) (max MF (max (max Mp Mu) Me))),
    fun M hM n F L k np _ _ _ hk hk4 hnp hAt Yo w hN Ωs _ P _ hS I _ la lev kk pS hn hkM hadm => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨⟨⟨m2', mH⟩, mr, ml⟩, ⟨mh, m1, m2⟩, mF, ⟨mp, mu⟩, me⟩ := hM
  have m0' : (1 : ℝ) < M := by linarith
  have m0 : (1 : ℝ) ≤ M := m0'.le
  obtain ⟨fOK, fj, fY, fYM, fν, fN, fNM, fo⟩ := hF M mF _ F np hAt
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7⟩ := fo Yo w hN
  have hM0 : 0 < M := by linarith
  obtain ⟨g𝔪, -, -, gcY, gk, gkN, -, -⟩ := id fOK
  obtain ⟨a1, a2, -, -, -, -, -, -, a9, -, -, -, a13⟩ := id hAt
  -- tiles
  have hT1 : 1 ≤ Host.tileTarget M B₀ := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hM0 _)
  obtain ⟨b1, b2, hkL, -⟩ := Host.tileLen_bounds hT1 hk hk4
  have hB : M ^ (101 : ℕ) ≤ (Host.tileLen L k : ℝ) := by
    have h1 : M ^ (101 : ℕ) ≤ M ^ B₀ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le m0 (by push_cast; linarith)
    exact h1.trans ((Nat.le_ceil _).trans (by exact_mod_cast b1))
  have h2k : 2 * k ≤ L := by
    have h2 : 2 ≤ Host.tileLen L k := by
      have h3 : (2 : ℝ) ≤ Host.tileLen L k := m2'.trans ((le_self_pow₀ m0 (by norm_num)).trans hB)
      exact_mod_cast h3
    calc 2 * k = k * 2 := Nat.mul_comm _ _
      _ ≤ k * Host.tileLen L k := Nat.mul_le_mul_left k h2
      _ ≤ L := b2
  -- the cells of the joins
  have hc : ∀ j : ℕ, ∃ (cH : Site L → Site L ⊕ Site np) (cP : Tl k → Site np → Site L ⊕ Site np),
      CellMatch L k np cH cP ∧ (j ≤ F.N →
        (∀ x z, cH x = cH z → (torusDist x z : ℝ) ≤ Cc / Real.sqrt (F.bet j / F.K)) ∧
        ∀ (a : Tl k) (d : RespData np), d.h = F.bet j / F.K → CellGeom d (cP a) Cc) := by
    intro j
    by_cases hj : j ≤ F.N
    · obtain ⟨-, g1, g2, g3, -⟩ := fj j hj
      have g4 : 1 / Real.sqrt (F.bet j / F.K) ≤ Host.tileLen L k :=
        g3.trans ((pow_le_pow_right₀ m0 (by norm_num)).trans hB)
      obtain ⟨cH, cP, c1, c2, c3⟩ := hcells L k np hk4 h2k hnp _ g1 g2 g4
      exact ⟨cH, cP, c1, fun _ => ⟨c2, c3⟩⟩
    · have h1 : (1 : ℝ) / Real.sqrt 1 ≤ Host.tileLen L k := by
        rw [Real.sqrt_one, div_one]
        exact (one_le_pow₀ m0).trans hB
      obtain ⟨cH, cP, c1, -, -⟩ := hcells L k np hk4 h2k hnp 1 one_pos le_rfl h1
      exact ⟨cH, cP, c1, fun h => absurd h hj⟩
  choose cH cP hc1 hc2 using hc
  -- the two inputs
  have r1 := hP θ (by rw [hθ]; exact le_max_left _ _) t2 (by rw [hθ]; exact min_le_left _ _)
    _ (le_max_left _ _) M m1 n F np hAt Yo w hN
  have r2 := fun i => hA θ (by rw [hθ]; exact le_max_right _ _) t2
    (by rw [hθ]; exact min_le_right _ _) _ (le_max_right _ _) M m2 n F np hAt (kk i) _ (hadm i)
  obtain ⟨p1, p2, p3, hpr⟩ := hpr M mp _ F L k np hk4 hkL hnp hAt
  obtain ⟨p4, hpu⟩ := hpu M mu _ F L k np hk4 hkL hnp hAt
  obtain ⟨hH1, hH2⟩ := hHr M mH
  obtain ⟨As, Aw, hO, hcell⟩ := assign_all (κ := Site L ⊕ Site np) hk4 hkL hnp F fOK P hS cH cP
    hc1 Cc (fun j hj a h => (hc2 j hj).2 a _ (pre_h F h j)) la lev _ _ (Hact M F.𝔟) (Hr M) p1 hH2
    ((hMt Cc θ n F np gk).primWp gk)
    (fun i => (hMt Cc θ n F np gk).auxEnd gk)
    (r1.mono hH1 fun _ _ _ h => h) r2
  have hPr : ∀ ω ∈ Aw, ∀ mk, Price F (pr M F.𝔟) (bmax M F.𝔟) (ex M F.𝔟) (As mk) ω ∧
      BlockOK M F (As mk) ω := fun ω hω mk =>
    hpr _ _ _ mk la natD (As mk) (hO.is mk) ω (fun a => ((hO.comp ω hω mk).1 a).1)
      fun i => ((hO.comp ω hω mk).2.1 i).1
  have hZ : (1 : ℝ) ≤ M ^ 100 := one_le_pow₀ m0
  have hZt : M ^ 100 < (Host.tileLen L k : ℝ) := by
    have h1 : M ^ (101 : ℕ) = M ^ (100 : ℕ) * M := pow_succ M 100
    rw [h1] at hB
    have h2 : (0 : ℝ) < M ^ (100 : ℕ) := pow_pos hM0 _
    nlinarith
  have hW : ∀ ω ∈ Aw, ∀ mk, HostWarm L k np (M ^ 100) (F.Ko Yo) (F.bo Yo) w δ' CP Mo Cb Cv am ap
      ((As mk).host Yo F ω) ((As mk).prim Yo F ω) := fun ω hω mk =>
    hostWarm_of_prim hk4 hkL hnp F (hO.is mk) ω hZ hZt fun a =>
      (((hO.comp ω hω mk).1 a).2 rfl).1
  have hpot : PotOK F As Aw := potOK_of_prim F hk4 hO.is fun ω hω mk a =>
    (((hO.comp ω hω mk).1 a).2 rfl).2
  have hβ100 : (F.bo Yo)⁻¹ ≤ M ^ 100 := o5.trans (pow_le_pow_right₀ m0 (by norm_num))
  have hsig : ∀ j ≤ F.N, 0 < F.sig j := fun j hj => (fj j hj).1
  refine ⟨_, _, As, Aw, hpot, hO, hW, ?_, ?_, ?_⟩
  · intro ω hω mk hb
    obtain ⟨q1, q2, q3, -, -⟩ := hW ω hω mk
    refine hres M me F fOK a1 a2 fYM fNM hsig L k np hk4 hkL hnp _ _ _
      _ _ _ _ _ Yo mk la natD (As mk) (hO.is mk) p1 (by linarith) p3 p4 hN.2.1 ω (hPr ω hω mk).1
      (hpu _ _ _ _ mk la natD (As mk) (hO.is mk) ω fun a => ((hO.comp ω hω mk).1 a).1) hb q2 q3 ?_
      (hPr ω hω mk).2
    intro j hj x z hxz
    rw [(hcell mk j).1] at hxz
    exact ((hc2 j hj).1 x z hxz).trans (fj j hj).2.2.2.2
  · intro ω hω mk j hj a ha x hx hr
    have hK : 0 < F.K := div_pos (lt_of_lt_of_le one_pos g𝔪) (hcY.trans_le gcY)
    have hbet : 0 < F.bet j := by
      have h1 := mul_pos (fj j hj).2.1 hK
      rwa [div_mul_cancel₀ _ hK.ne'] at h1
    exact resid_site F (by linarith) (hO.is mk) ω (hPr ω hω mk).1 hj (hsig j hj)
      (mul_nonneg (Real.rpow_nonneg hK.le _) hbet.le) ha hx hr
  · intro mk
    have hr : ∀ ω ∈ Aw, ∃ ν : Site L → ℂ, IsPositiveRoot ((As mk).host Yo F ω) 0 (F.bo Yo) ν ∧
        ∀ x, ‖ν x - w‖ ≤ 1 / 2 := by
      intro ω hω
      obtain ⟨u1, u2, u3, u4, u5⟩ := hW ω hω mk
      choose q1 q2 q3 νp q4 q5 q6 using u4
      have hδm : δ' ≤ min (1 / 2 / 4 : ℝ) (1 / 16) := le_min (hd4.trans (by norm_num)) hd4
      obtain ⟨ν, v1, v2, -⟩ := hroot M mr L k hk hk4 np hnp (F.bo Yo) o4 hβ100 w hN.1 _
        ((As mk).prim Yo F ω) νp u1 u2 u3 (fun a => ⟨q1 a, q2 a, q3 a⟩) u5 fun a =>
          ⟨q4 a, fun x => (q5 a x).trans hδm, fun v => (q6 a).1 v |>.trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0.le hδm 2)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
      exact ⟨ν, v1, v2⟩
    obtain ⟨ν, hν, hν'⟩ := host_root F gk gkN P hO Yo (F.bo Yo) o4 w hN.1 mk hr
    refine ⟨ν, hν, fun ω hω => ⟨(hν' ω hω).1, (hν' ω hω).2, ?_⟩, fun i => ?_⟩
    · exact hlow M ml L k np hk hk4 hnp _ _ δ' w o0 o2 o3 o4 o5 o6 o7 hN.1 hd2 _ _
        (hW ω hω mk) _ (hν' ω hω).1 (hν' ω hω).2
    · obtain ⟨q, hq, hq'⟩ := hhost M mh F fOK a1 a2 fY a13.2.2.2.1 fν
        L k np hk hk4 hnp a9 gk gkN _ _ Ωs P _ _ Yo δ' w Mo
        am ap la lev _ _ kk pS (fun i => d₁ * kk i) As Aw hd3 (by omega) hN hn hkM hO hW mk ν hν
        (fun ω hω => hν' ω hω) i
      refine ⟨q, hq, fun ω hω hb => warmEnd_mono (hq' ω hω) ?_⟩
      have h1 := rank_of_price hk4 hkL hnp F fOK hsig p1 p2 p3 o1 (hO.is mk) ω
        (hPr ω hω mk).1 i hb
      linarith

/-- The warm host in the central range with `PotOK`. -/
theorem prop19' (Mo : ℕ) (hMo : 60 ≤ Mo) (CP am ap : ℝ) (Cb Cv : ℕ → ℝ) (hCP : 0 < CP)
    (ha : 0 < am ∧ am ≤ ap) (hP : ∀ Cc : ℝ, 0 < Cc → PrimAt' winC MtC Cc Mo CP Cb Cv am ap)
    (hA : ∀ Cc : ℝ, 0 < Cc → ∃ Cw : ℝ, 1 ≤ Cw ∧ AuxAt winC MtC Cc AdmList Cw (1 - 1 / 300))
    (bmax : ℝ → ℝ → ℝ) :
    WarmStmt' winC AdmList (fun _ _ => 0) (fun _ 𝔟 => 𝔟 ^ (0.000016 : ℝ))
      (fun _ 𝔟 => 𝔟 ^ (0.000016 : ℝ)) bmax Mo CP (1 - 1 / 300) am ap Cb Cv := by
  obtain ⟨cY, Cν, h1, h2, hF⟩ := winOK_central
  obtain ⟨Cc, hCc, hcells⟩ := cells_exist
  obtain ⟨Cw, hCw, hA⟩ := hA Cc hCc
  exact warm_out' winC MtC AdmList _ _ _ bmax _ Cc hCc hcells Mo cY Cν CP Cw _ am ap Cb Cv hMo h1
    h2 hCP hCw ha hF mtC_past (price_central bmax)
    (price_free winC MtC cY Cν h1 hF mtC_met) (hP Cc hCc) hA

set_option maxHeartbeats 1000000 in
-- One elaboration builds the family of all lists and checks every premise for it.
/-- **The host statement of §27 gives `WarmLists`**. -/
theorem host_warmLists' (Mo : ℕ) (CP am ap : ℝ) (Cb Cv : ℕ → ℝ)
    (h : WarmStmt' winC AdmList (fun _ _ => 0) (fun _ 𝔟 => 𝔟 ^ (0.000016 : ℝ))
      (fun _ 𝔟 => 𝔟 ^ (0.000016 : ℝ)) (fun M _ => M ^ 2) Mo CP
      (1 - 1 / 300) am ap Cb Cv) :
    HostLists' Mo CP am ap Cb Cv := by
  classical
  obtain ⟨cY, Cν, -, -, hW⟩ := winOK_central
  obtain ⟨C27, C', hC27, hC', h⟩ := h
  refine ⟨C27, C', hC27, hC', fun B₀ aρ acap D₁ cl hB₀ haρ hD₁ hcl δ hδ => ?_⟩
  obtain ⟨δ', L1, -, hδ', h⟩ := h B₀ aρ acap hB₀ haρ _ (rejOK_C D₁ hD₁) δ hδ
  refine ⟨max 1 L1, fun L₀ hL₀ => ?_⟩
  obtain ⟨l1, l2⟩ := max_le_iff.1 hL₀
  obtain ⟨Ag, M1, h⟩ := h L₀ l2
  obtain ⟨M2, -, hW⟩ := hW aρ B₀ L₀ 1 l1
  obtain ⟨C, M3, hC, hcnt⟩ := list_count B₀ (2 ^ 19 * (2 * D₁ + 34)) cl (by linarith) hcl
  obtain ⟨M4, -, hloss⟩ := list_loss (max 45 C) (1 / 600) (by positivity) (by norm_num)
  obtain ⟨M5, hM5⟩ : ∃ M5 : ℝ, ∀ M : ℝ, M5 ≤ M → 4 * (C * Real.log M) + 4 ≤ M := by
    have h1 := (Real.isLittleO_log_id_atTop.bound
      (show (0 : ℝ) < 1 / (8 * C) by positivity))
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 h1
    refine ⟨max a 8, fun M hM => ?_⟩
    obtain ⟨h2, h3⟩ := max_le_iff.1 hM
    have h4 := ha M h2
    rw [id, Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg (by linarith)]
      at h4
    have h5 : 4 * (C * Real.log M) ≤ 4 * (C * (1 / (8 * C) * M)) := by gcongr
    have h6 : 4 * (C * (1 / (8 * C) * M)) = M / 2 := by field_simp; norm_num
    linarith
  refine ⟨Ag, max M1 (max M2 (max M3 (max M4 (max M5 100))))
    , fun M hM n F L k np _ _ _ hk hk4 hnp hAt Yo w hN Ωs _ P _ hSe J _ nn hh H U hJ hlev => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hM
  have hM0 : 0 < M := by linarith
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hΛM : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hM0).trans (by linarith)
  obtain ⟨⟨h𝔪, h𝔟, -, -, hkm, hkN, -, -⟩, -, -, -, -, hNΛ, -, -⟩ := hW M m2 Ag F np hAt
  obtain ⟨a1, a2, a3, -, a5, -, -, -, a9, -⟩ := id hAt
  have hN₀ : 1 ≤ Host.tileTarget M B₀ := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hM0 _)
  obtain ⟨t1, -, hkL, -⟩ := Host.tileLen_bounds hN₀ hk hk4
  have ht : 100 * M ^ 2 ≤ (Host.tileLen L k : ℝ) := by
    calc 100 * M ^ 2 ≤ M * M ^ 2 := by gcongr
      _ = M ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ M ^ B₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (Host.tileTarget M B₀ : ℝ) := Nat.le_ceil _
      _ ≤ _ := by exact_mod_cast t1
  -- the levels
  have hnnH : ∀ r, ((nn r * H r : ℕ) : ℝ) ≤ M := fun r => by
    refine (hlev r).2.1.2.2.2.trans (le_trans ?_ a1)
    exact mul_le_of_le_one_right (by linarith)
      (Real.rpow_le_one_of_one_le_of_nonpos h𝔟 (by norm_num))
  have hH1 : ∀ r, 1 ≤ H r := fun r => by
    have := (Real.one_le_rpow h𝔟 (by norm_num : (0 : ℝ) ≤ 0.0013)).trans (hlev r).2.1.2.1
    exact_mod_cast this
  have hnn1 : ∀ r, 1 ≤ nn r := fun r => (hlev r).2.1.1
  have hnM : ∀ r, (nn r : ℝ) ≤ M := fun r => le_trans
    (by exact_mod_cast Nat.le_mul_of_pos_right _ (hH1 r)) (hnnH r)
  have hh1 : ∀ r, (hh r : ℝ) ≤ H r * Real.log M := fun r => (hlev r).2.1.2.2.1.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) a1) (Nat.cast_nonneg _))
  have hnh : ∀ r, ((nn r * hh r : ℕ) : ℝ) ≤ M ^ 2 := fun r => by
    have e1 := hnnH r
    push_cast at e1 ⊢
    calc (nn r : ℝ) * hh r ≤ nn r * (H r * Real.log M) := by gcongr; exact hh1 r
      _ = (nn r * H r) * Real.log M := by ring
      _ ≤ M * M := by gcongr
      _ = M ^ 2 := by ring
  have hhM : ∀ r, (hh r : ℝ) ≤ M ^ 2 := fun r => le_trans
    (by exact_mod_cast Nat.le_mul_of_pos_left _ (hnn1 r)) (hnh r)
  have hs : ∀ r, 100 * (nn r * hh r) ≤ Host.tileLen L k := fun r => by
    have : ((100 * (nn r * hh r) : ℕ) : ℝ) ≤ Host.tileLen L k := by
      have := hnh r
      push_cast at this ⊢
      linarith
    exact_mod_cast this
  have hcount := fun (r : J) (a : Tl k) => hcnt M m3 L k np hk4 hkL hnp a9 (nn r) (hh r) (H r) F.N
    (Fintype.card J) _ (hlev r).1 (hhM r) hJ hNΛ le_rfl a
  -- the family: level, tile of the root, site list
  let I : Type := Σ x : J × Tl k, tileLists L k x.2 (nn x.1) (hh x.1) (H x.1)
  have : ∀ x : J × Tl k, Finite (tileLists L k x.2 (nn x.1) (hh x.1) (H x.1)) := fun x =>
    (hcount x.1 x.2).1
  have : Finite I := inferInstanceAs (Finite (Σ x : J × Tl k, _))
  have : Fintype I := Fintype.ofFinite I
  let la : I → Tl k := fun i => i.1.2
  let lev : I → ℕ := fun i => Fintype.equivFin J i.1.1
  let kk : I → ℕ := fun i => i.2.val.length
  let pS : ∀ i, Fin (kk i) → Site L := fun i s => i.2.val.get s
  have hdat : ∀ i : I, ∃ (root : ℤ × ℤ) (D : List (ℤ × ℤ)),
      IsListFrom root (nn i.1.1) (hh i.1.1) (H i.1.1) D ∧ InTile L k (la i) (toSite L root) ∧
      ∃ e : D.length = kk i, ∀ s, pS i (Fin.cast e s) = listSite L D s := by
    rintro ⟨⟨r, a⟩, S, root, D, hD, ha, rfl⟩
    refine ⟨root, D, hD, ha, (List.length_map _).symm, fun s => ?_⟩
    simp only [pS, listSite, List.get_eq_getElem, Fin.val_cast, List.getElem_map]
  have hkk : ∀ i : I, (kk i : ℝ) ≤ ((nn i.1.1 * H i.1.1 : ℕ) : ℝ) ∧
      ((nn i.1.1 * H i.1.1 : ℕ) : ℝ) ≤ 45 * kk i := fun i => by
    obtain ⟨root, D, hD, -, e, -⟩ := hdat i
    rw [← e]
    exact ⟨by exact_mod_cast hD.length_le, by exact_mod_cast hD.length_ge⟩
  have hnear : ∀ i s, Host.NearTile L k (ix (la i)) (Host.tileLen L k / 4) (pS i s) := fun i s => by
    obtain ⟨root, D, hD, ha, e, he⟩ := hdat i
    have := near_of_root hk4 hkL (la i) root _ _ _ D (hH1 _) hD (hs _) ha (Fin.cast e.symm s)
    rw [← he] at this
    exact this
  have hAdm : ∀ i, AdmList F.𝔪 F.𝔟 np (kk i) fun s => Host.primEmb L k np (ix (la i)) (pS i s) :=
    fun i => by
    obtain ⟨root, D, hD, ha, e, he⟩ := hdat i
    obtain ⟨root', D', hD', e', he'⟩ := list_on_square hk4 hkL hnp (la i) root _ _ _ D hD (hs _)
      fun s => he s ▸ hnear i (Fin.cast e s)
    have h7 := (hlev i.1.1).2.1
    refine ⟨root', nn i.1.1, hh i.1.1, H i.1.1, D', hD', ⟨h7.1, h7.2.1, h7.2.2.1,
      (hkk i).1.trans h7.2.2.2⟩, e'.symm.trans e, fun s => ?_⟩
    have := he' (Fin.cast e'.symm s)
    rw [← he] at this
    exact this
  obtain ⟨W, Wx, As, Aw, hpot, hA, hO⟩ := h M m1 n F L k np hk hk4 hnp hAt
    Yo w hN Ωs P hSe I la lev kk pS hnear (fun i => (hkk i).1.trans (hnnH _)) hAdm
  refine ⟨I, inferInstance, la, lev, kk, pS, W, Wx, δ', As, Aw, hδ', hpot, hA, hO, fun mk => ?_⟩
  -- the charge of the auxiliary squares
  have hF : ∀ r, ∀ ω ∈ Aw, ∀ i : I, i.1.1 = r →
      (As mk).Fx F la ω i ≤ C * nn r * Real.log M := by
    rintro r ω hω i rfl
    have h1 := (hA.comp ω hω mk).2.2 i
    have c1 : Nat.card {i' // la i' = la i ∧ lev i' = lev i} ≤
        (tileLists L k (la i) (nn i.1.1) (hh i.1.1) (H i.1.1)).ncard := by
      have key : ∀ i' : {i' // la i' = la i ∧ lev i' = lev i}, i'.val.1 = i.1 := fun i' =>
        Prod.ext ((Fintype.equivFin J).injective (Fin.ext i'.property.2)) i'.property.1
      have aux : ∀ x y : J × Tl k, x = y → ∀ S ∈ tileLists L k x.2 (nn x.1) (hh x.1) (H x.1),
          S ∈ tileLists L k y.2 (nn y.1) (hh y.1) (H y.1) := by
        rintro x _ rfl S hS; exact hS
      let f : {i' // la i' = la i ∧ lev i' = lev i} →
          tileLists L k (la i) (nn i.1.1) (hh i.1.1) (H i.1.1) := fun i' =>
        ⟨i'.val.2.val, aux _ _ (key i') _ i'.val.2.property⟩
      have hf : Function.Injective f := by
        intro i₁ i₂ h12
        have h9 : i₁.val.1 = i₂.val.1 := (key i₁).trans (key i₂).symm
        have h8 : i₁.val.2.val = i₂.val.2.val := congrArg Subtype.val h12
        obtain ⟨⟨x, S⟩, hx⟩ := i₁
        obtain ⟨⟨y, T⟩, hy⟩ := i₂
        obtain rfl : x = y := h9
        obtain rfl : S = T := Subtype.ext h8
        rfl
      exact Nat.card_le_card_of_injective f hf
    have c2 : (Nat.card (Set.range fun i' : {i' // la i' = la i} => lev i') : ℝ) ≤
        Fintype.card J := by
      have : (Set.range fun i' : {i' // la i' = la i} => lev i') ⊆
          Set.range fun j : Fin (Fintype.card J) => (j : ℕ) := by
        rintro _ ⟨i', rfl⟩
        exact ⟨_, rfl⟩
      have h3 := Nat.card_mono (Set.finite_range _) this
      rw [Nat.card_range_of_injective Fin.val_injective, Nat.card_fin] at h3
      exact_mod_cast h3
    have c3 : 0 < Nat.card (Set.range fun i' : {i' // la i' = la i} => lev i') := by
      have : Nonempty (Set.range fun i' : {i' // la i' = la i} => lev i') := ⟨⟨_, ⟨⟨i, rfl⟩, rfl⟩⟩⟩
      exact Nat.card_pos
    have h2 := (hcount i.1.1 (la i)).2 _ c1
    have h4 : Real.log (Nat.card (Set.range fun i' : {i' // la i' = la i} => lev i')) ≤
        Real.log (Fintype.card J) := Real.log_le_log (by exact_mod_cast c3) c2
    linarith
  have hUM : ∀ r, 4 * U r + 4 * (C * nn r * Real.log M) ≤ M ^ 2 := fun r => by
    have e1 : U r ≤ M := by
      refine (hlev r).2.2.trans ?_
      have := hnnH r
      have e2 : F.𝔟 ^ (-(0.00006 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔟 (by norm_num)
      calc F.𝔟 ^ (-(0.00006 : ℝ)) * ((nn r * H r : ℕ) : ℝ) ≤ 1 * M := by gcongr
        _ = M := one_mul _
    have e3 : 4 * (C * nn r * Real.log M) ≤ M * (4 * (C * Real.log M)) := by
      have : nn r * (4 * (C * Real.log M)) ≤ M * (4 * (C * Real.log M)) :=
        mul_le_mul_of_nonneg_right (hnM r) (by positivity)
      linarith
    have e4 := mul_le_mul_of_nonneg_left (hM5 M m5) hM0.le
    nlinarith
  have hd : ∀ r (i : I), i.1.1 = r → (1 - 1 / 200) * (kk i : ℝ) ≤ (1 - 1 / 300) * kk i -
      2 * (F.𝔟 ^ (0.000016 : ℝ) * (3 * U r + 4 * (C * nn r * Real.log M))) := by
    rintro r i rfl
    have h7 := hlev i.1.1
    have h8 := hkk i
    have h9 := hloss M F.𝔟 m4 a3 (by linarith) (kk i) (nn i.1.1) (U i.1.1)
      (C * nn i.1.1 * Real.log M) (Nat.cast_nonneg _) ?_ ?_ ?_
    · linarith
    · calc (nn i.1.1 : ℝ) * F.𝔟 ^ (0.0013 : ℝ) ≤ nn i.1.1 * H i.1.1 := by
            gcongr; exact h7.2.1.2.1
        _ ≤ 45 * kk i := by have := h8.2; push_cast at this; exact this
        _ ≤ max 45 C * kk i := by gcongr; exact le_max_left _ _
    · refine h7.2.2.trans ?_
      have h10 : 0 ≤ F.𝔟 ^ (-(0.00006 : ℝ)) := Real.rpow_nonneg a3.le _
      calc F.𝔟 ^ (-(0.00006 : ℝ)) * ((nn i.1.1 * H i.1.1 : ℕ) : ℝ)
          ≤ F.𝔟 ^ (-(0.00006 : ℝ)) * (45 * kk i) := by gcongr; exact h8.2
        _ = 45 * (F.𝔟 ^ (-(0.00006 : ℝ)) * kk i) := by ring
        _ ≤ max 45 C * (F.𝔟 ^ (-(0.00006 : ℝ)) * kk i) := by gcongr; exact le_max_left _ _
    · gcongr
      exact le_max_right _ _
  have hcov : ∀ r (root : ℤ × ℤ) (D : List (ℤ × ℤ)), IsListFrom root (nn r) (hh r) (H r) D →
      ∃ i : I, i.1.1 = r ∧ ∃ e : D.length = kk i, ∀ s, pS i (Fin.cast e s) = listSite L D s := by
    intro r root D hD
    obtain ⟨t2, -⟩ := Host.tileOf_spec (L := L) (k := k) (by omega) (toSite L root).1
    obtain ⟨t3, -⟩ := Host.tileOf_spec (L := L) (k := k) (by omega) (toSite L root).2
    refine ⟨⟨(r, (⟨_, t2⟩, ⟨_, t3⟩)), D.map (toSite L), root, D, hD, ⟨rfl, rfl⟩, rfl⟩, rfl,
      (List.length_map _).symm, fun s => ?_⟩
    simp only [pS, listSite, List.get_eq_getElem, Fin.val_cast, List.getElem_map]
  obtain ⟨ν, hν, hE⟩ := warmLists_out F hkm hkN P hA hO (Real.rpow_nonneg a3.le _) mk
    (fun r i => i.1.1 = r) nn hh H U (fun r => C * nn r * Real.log M) hF hUM hd hcov
  refine ⟨ν, hν, fun r => ?_⟩
  obtain ⟨Elig, e1, e2⟩ := hE r
  refine ⟨Elig, fun root D hD => ?_, e2⟩
  obtain ⟨i, -, h2, e, h3⟩ := e1 root D hD
  exact ⟨la i, fun s => h3 s ▸ hnear i _, h2⟩

/-- The auxiliary run of the lists: the terminal interval, the propagation of sources and the first
proposal of §16.3 are theorems. -/
private theorem pot_list_run : ListRun :=
  list_run (fun cg Cg hcg hCg => first_proposal 2.9e-7 cg Cg (by norm_num) hcg hCg free_source)
    (source_run source_pair stage_estimate) (term_run stage_dir)

/-- The lists of `HostLists'` exist, for every order `Mo ≥ 60`. -/
theorem host_lists' : ∃ (CP am ap : ℝ) (Cb Cv : ℕ → ℝ), 0 < CP ∧ 0 < am ∧ am ≤ ap ∧
    ∀ Mo : ℕ, 60 ≤ Mo → HostLists' Mo CP am ap Cb Cv := by
  obtain ⟨CP, am, ap, Cb, Cv, h1, h2, h3, hP⟩ := cen_run'
  exact ⟨CP, am, ap, Cb, Cv, h1, h2, h3, fun Mo hMo => host_warmLists' Mo CP am ap Cb Cv
    (prop19' Mo hMo CP am ap Cb Cv h1 ⟨h2, h3⟩ (hP Mo) pot_list_run fun M _ => M ^ 2)⟩

end Anderson2D.Assign

end

end
