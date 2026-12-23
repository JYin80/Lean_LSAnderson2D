module

public import Anderson2D.Assign.Moment
public import Anderson2D.Assign.Run
public import Anderson2D.HostWarm.Host
public import Anderson2D.HostWarm.Low
public import Anderson2D.HostWarm.Resid
public import Anderson2D.HostWarm.Stmts
public import Anderson2D.HostWarm.Transfer
public import Anderson2D.ListTests.Geometry
public import Anderson2D.WarmEnd.TermRun

/-!
# The warm host in the central range

The assignment, the residuals, the host root and the sources of the lists on one
host of any side.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder
open Anderson2D.Growth (LowC11)

noncomputable section

namespace Anderson2D.Assign

set_option maxRecDepth 4000 in
/-- **Assembly of Propositions 19 and 20 [low:M:warm]**. From the two inputs `PrimAt`, `AuxAt`,
the frame and the two prices: the constants of the passive bound and of the sources precede `B₀`;
then the rejection exponent and `a_cap`; then the stage length, the mesh and `M₀`; then `M`, the
frame and the host. The assigned event has probability `1`, for every side of the host. -/
theorem warm_out (win : ℝ → ℝ → Prop) (Mt : MtTy)
    (Adm : ℝ → ℝ → ∀ (l : ℕ) [NeZero l] (kk : ℕ), (Fin kk → Site l) → Prop)
    (Hact pr pu bmax ex : ℝ → ℝ → ℝ) (Cc : ℝ) (hCc : 0 < Cc) (hcells : Cells Cc) (Mo : ℕ)
      (cY Cν CP Cw d₁ am ap : ℝ) (Cb Cv : ℕ → ℝ)
    (hMo : 60 ≤ Mo) (hcY : 0 < cY) (hCν : 1 ≤ Cν) (hCP : 0 < CP) (hCw : 1 ≤ Cw)
    (ha : 0 < am ∧ am ≤ ap) (hF : WinOK win cY Cν)
    (hMt : ∀ (Cc : ℝ) (θ : ℝ × ℝ) (n : ℕ) (F : Fr n) (l : ℕ) [NeZero l], StrictMono F.k →
      PastProp F (Mt Cc θ F l)) (hpr : PriceAt win Mt Hact pr bmax ex)
    (hpu : FreeAt win Mt pu)
    (hP : PrimAt win Mt Cc Mo CP Cb Cv am ap) (hA : AuxAt win Mt Cc Adm Cw d₁) :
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
      AsgOut F (Hact M F.𝔟) (Hr M) la lev W Wx P As Aw ∧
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
    ((hMt Cc θ n F np gk).primW gk)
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
    hostWarm_of_prim hk4 hkL hnp F (hO.is mk) ω hZ hZt fun a => ((hO.comp ω hω mk).1 a).2 rfl
  have hβ100 : (F.bo Yo)⁻¹ ≤ M ^ 100 := o5.trans (pow_le_pow_right₀ m0 (by norm_num))
  have hsig : ∀ j ≤ F.N, 0 < F.sig j := fun j hj => (fj j hj).1
  refine ⟨_, _, As, Aw, hO, hW, ?_, ?_, ?_⟩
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

end Anderson2D.Assign
