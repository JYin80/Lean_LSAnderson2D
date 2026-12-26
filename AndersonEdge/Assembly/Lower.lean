module

public import AndersonEdge.Assembly.Frame
public import AndersonEdge.Assembly.Terminal

/-!
# Proposition 15

§43.5 [sub:joint-5]: (L) [eq:lower] from the path, one step of the schedule, (43.2) [eq:L45] and
the last leg. The records of all stages, the native events and the tree bound are summed once.
-/

@[expose] public section

open MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The two conditions of (31.10) [eq:R10] on the rate of the moment (32.4) [eq:L9] hold for large
`u`. -/
theorem forest_rate_large : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
    2 * walkConst ^ 2 * Real.exp (-(actFloor u / 128 / 4)) ≤ 1 ∧
      2 * (lastLevel : ℝ) * Real.exp (-(actFloor u / 128 / 4)) ≤ 1 := by
  have h1 : Filter.Tendsto (fun u : ℝ => actFloor u / 128 / 4) Filter.atTop Filter.atTop := by
    unfold actFloor scaleD
    exact (((tendsto_rpow_atTop (by norm_num)).comp (tendsto_rpow_atTop
      (by norm_num))).atTop_div_const (by norm_num)).atTop_div_const (by norm_num)
  have h2 : ∀ C : ℝ, ∀ᶠ u : ℝ in Filter.atTop, C * Real.exp (-(actFloor u / 128 / 4)) ≤ 1 := by
    intro C
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    rw [mul_zero] at h3
    exact (h3.eventually_lt_const one_pos).mono fun u hu => hu.le
  exact Filter.eventually_atTop.1 ((h2 _).and (h2 _))

/-- The event of the forest on the path has a small complement: (31.10) [eq:R10] at the power
`A₀ + 10`, charged once for the whole path. The components are those that are incoming on the guard
with the native events `𝒩`. -/
theorem forest_compl {κ a ε N0 AF D b A₀ η : ℝ} {𝒞 : SiteFam} {K : StageConst} {H : HostPar}
    {l kt n : ℕ}
    [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (Q : AsmPath l kt n Ωs) (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (ha : 0 < a) (hb : 0 < b)
    (hA : 0 ≤ A₀) (hT : 0 ≤ H.T) (hP : ForestPremise A₀ a K H b η Q)
    (hrow : ForestRows (schedLevels H.u Q.τ) lastLevel a b (actFloor H.u))
    (h1 : 2 * walkConst ^ 2 * Real.exp (-(actFloor H.u / 128 / 4)) ≤ 1)
    (h2 : 2 * (lastLevel : ℝ) * Real.exp (-(actFloor H.u / 128 / 4)) ≤ 1) :
    ∃ 𝒩, Q.NatEvents H A₀ 𝒩 ∧ gridMeasure Q.P (Q.Forest K H 𝒩 a b (forestRate A₀))ᶜ ≤
      ENNReal.ofReal (Real.exp (-((A₀ + 5) * H.T))) := by
  obtain ⟨𝒩, h𝒩, ℱ, -, hL⟩ := hP
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) Q.P) := by
    unfold gridMeasure stdGauss; infer_instance
  obtain ⟨-, hds, hidx, hcard, -⟩ := hQ.tiles
  refine ⟨𝒩, h𝒩, (measure_mono ?_).trans ((forestBounds_law hrow hds.symm hidx ha hb hL
    (A := A₀ + 10) (T := H.T) (by linarith) hT hcard h1 h2).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))))⟩
  intro ω hω
  by_contra hc
  refine hω fun r S hr hrl hinc => ?_
  by_contra hB
  exact hc ⟨r, S, hr, hrl, hinc, hB⟩

/-- **(L) [eq:lower] on one path**: the sum over the nodes, the passage to the native law, and the
measurability of the good set. -/
theorem lower_of_path {κ a ε N0 AF D b A₀ Cm η : ℝ} {𝒞 : SiteFam} {K : StageConst} {H : HostPar}
    {l kt n : ℕ}
    [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (Q : AsmPath l kt n Ωs) (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (ha : 0 < a) (hb : 0 < b)
    (hA : 0 ≤ A₀) (hu : 0 < H.u) (hT : 5 ≤ H.T) (hM : 0 < H.M)
    (hstart : gridMeasure Q.P {ω | Q.Rec K H 0 ω}ᶜ ≤
      ENNReal.ofReal (Real.exp (-((A₀ + 5) * H.T))))
    (hnode : NodeBound A₀ a K H b η Q) (hrem : ForestPremise A₀ a K H b η Q)
    (hlast : LastBound A₀ Cm K H b η Q)
    (hrow : ForestRows (schedLevels H.u Q.τ) lastLevel a b (actFloor H.u))
    (h1 : 2 * walkConst ^ 2 * Real.exp (-(actFloor H.u / 128 / 4)) ≤ 1)
    (h2 : 2 * (lastLevel : ℝ) * Real.exp (-(actFloor H.u / 128 / 4)) ≤ 1) :
    noiseLaw l {V | ¬ LowerGood H.M H.u (4 - H.d) (termVar H.M H.T) Cm (Real.exp (η * H.T)) V} ≤
      ENNReal.ofReal (Real.exp (-(A₀ * H.T))) := by
  have hT0 : 0 < H.T := by linarith
  obtain ⟨hmeas, hlaw⟩ := last_node_law Q hu hT0 hM hQ
  have hβ : 0 < termVar H.M H.T := by
    have : 1 < Real.exp H.T := Real.one_lt_exp_iff.2 hT0
    unfold termVar
    have : 0 < Real.exp H.T - 1 := by linarith
    positivity
  have hset : MeasurableSet {V : Site l → ℝ |
      ¬ LowerGood H.M H.u (4 - H.d) (termVar H.M H.T) Cm (Real.exp (η * H.T)) V} :=
    (lowerGood_closed hM hβ hu.le).measurableSet.compl
  rw [← hlaw, Measure.map_apply hmeas hset]
  obtain ⟨St, hSt, hstep⟩ := hnode
  have h0 : gridMeasure Q.P (Q.Reach K H 0)ᶜ ≤
      ENNReal.ofReal (Real.exp (-((A₀ + 5) * H.T))) := by
    have hsub : {ω | Q.Rec K H 0 ω} ⊆ Q.Reach K H 0 := by
      intro ω hω j hj
      rw [Nat.le_zero.1 hj]
      exact hω
    exact (measure_mono (Set.compl_subset_compl.2 hsub)).trans hstart
  obtain ⟨𝒩, h𝒩, hF⟩ := forest_compl Q hQ ha hb hA hT0.le hrem hrow h1 h2
  have h := joint_union (gridMeasure Q.P) (Q.Reach K H) St (Q.Forest K H 𝒩 a b (forestRate A₀))
    (⋂ r, 𝒩 r) _ (lastLevel + 1) h0 hSt hF h𝒩.fail
    (fun m hm => hstep 𝒩 h𝒩 m (Nat.lt_succ_iff.1 hm)) hlast
  have e : lastLevel + 1 = 10 ^ 8 + 502 := by norm_num [lastLevel, numOrd, numLate]
  rw [e] at h
  exact h.trans (joint_budget hT)

/-- **Proposition 15 [pr:lower]** from the four statements of the frame. -/
theorem lower_of_frame (hPath : PathStmt) (hNode : NodeStmt) (hRem : RemovalStmt)
    (hLast : LastStmt) : LowerStmt := by
  intro A₀ J hA hJ
  obtain ⟨a, κ, Cb₀, CG₀, 𝒞, w, c, Ckw, ha, hκ, h𝒞, hw, hc, hPath⟩ := hPath A₀ J hA hJ
  -- the power of the legs and the order rule
  obtain ⟨D₁, up, hall⟩ := (((hNode A₀ J).and (hRem A₀ J)).and (hLast A₀ J)) hA hJ
  obtain ⟨D, hD0, hD1⟩ : ∃ D : ℝ, 0 < D ∧ D₁ ≤ D :=
    ⟨max 1 D₁, one_pos.trans_le (le_max_left _ _), le_max_right _ _⟩
  -- the first leg, `C_G`, the rule of the ceilings, the other legs
  obtain ⟨O₀, hO₀, hlegs⟩ := legs_of_rule up (lastLevel + 1) (11 + 2 * J) D (by linarith) hD0 c
    hc.ok hc.gap Ckw
  obtain ⟨CG₁, hall⟩ := hall D up hD1 (fun _ => le_rfl) a κ 𝒞 w ha hκ h𝒞 hw c O₀ hc hO₀
  obtain ⟨R, hall⟩ := hall (max CG₀ CG₁) (le_max_right _ _)
  obtain ⟨y, hy0, hyO, hyC, hy⟩ := hlegs R
  have hfit : CoresOk up R J D y := by
    intro t ht
    obtain ⟨x, hxy, hxok, hxn, hxe⟩ := hy t ht
    have hx0 : (x 0).c = c := by rw [hxy 0]; exact hy0
    exact ⟨x, ⟨by rw [hx0]; exact hc, hxok, hxn⟩, hxy, hxe⟩
  obtain ⟨⟨hN, hRm⟩, Cm, hCm, hLs⟩ := hall R (LegRule.Le.refl R) y hy0 hyO hfit
  have hall := (hN.and hRm).and hLs
  obtain ⟨q₁, hq₁, hPath⟩ := hPath (y 0).k
  -- the constants after the legs
  obtain ⟨θ, hθ, hall⟩ := hall
  obtain ⟨Cb₁, hall⟩ := hall θ hθ le_rfl
  obtain ⟨tol, htol, hall⟩ := hall (max Cb₀ Cb₁) (le_max_right _ _)
  -- the empirical errors
  obtain ⟨x, hx⟩ := hfit (min tol q₁) (lt_min htol hq₁)
  have hx0 : (x 0).c = c := by rw [hx.2.1 0]; exact hy0
  have hxk : (x 0).k = (y 0).k := by rw [hx.2.1 0]
  have hxC : (x 0).Ck = Ckw (y 0).k := by rw [hx.2.1 0]; exact hyC
  have hxp := hx.1.2.1 0 (Nat.zero_le _)
  have hxe : (x 0).e ≤ q₁ := by
    have h1 := (hx.2.2 0 (Nat.zero_le _)).trans (min_le_right _ _)
    linarith [hxp.pos.2.2.2]
  obtain ⟨𝒲, hW, hall⟩ := hall x (hx.mono (min_le_left _ _))
  obtain ⟨cV, CL₁, C4₁, hcV, hPath⟩ := hPath (x 0).e hxp.emp.1 hxe 𝒲 hW
  obtain ⟨CL₂, C4₂, g, hall⟩ := hall 𝒲 hW
    ⟨fun _ _ => subset_rfl, fun _ _ _ _ => subset_rfl⟩ cV hcV
  let C4 : ℕ → ℝ := fun m => Nat.rec (max C4₁ C4₂) (fun _ t => g t) m
  obtain ⟨b, hb, hall⟩ := hall (max CL₁ CL₂) C4 (le_max_right _ _) (le_max_right _ _)
    fun m => le_rfl
  obtain ⟨ε, hε, hall⟩ := hall b hb le_rfl
  obtain ⟨c₀, hc₀, hall⟩ := hall ε hε le_rfl
  obtain ⟨c₁, hc₁, hPath⟩ := hPath (stageOf w x (max CG₀ CG₁) θ (max Cb₀ Cb₁) 𝒲 cV (max CL₁ CL₂)
    C4) hx0 hxk hxC rfl rfl rfl rfl (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
    (le_max_left _ _) ε D hε hD0
  -- `c_*`, the grid, the rate, the thresholds
  refine ⟨min c₀ c₁, lt_min hc₀ hc₁, fun cs hcs hcs' => ⟨Cm, hCm, fun η hη => ?_⟩⟩
  obtain ⟨AF, hall⟩ := hall cs hcs (hcs'.trans (min_le_left _ _))
  obtain ⟨N0, hall⟩ := hall AF le_rfl
  obtain ⟨η₁, u₁, hη₁, hall⟩ := hall N0 le_rfl η hη
  obtain ⟨η₂, u₂, hη₂, hPath⟩ := hPath cs hcs (hcs'.trans (min_le_right _ _)) N0 AF
  obtain ⟨u₃, hu₃⟩ := schedule_forest ha hb
  obtain ⟨u₄, hu₄⟩ := forest_rate_large
  refine ⟨min (1 / 2) (min η₁ η₂), max (max u₁ u₂) (max (max u₃ u₄) (5 / cs)),
    lt_min (by norm_num) (lt_min hη₁ hη₂), min_le_left _ _, fun u T M d N _ hu hH => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨g₁, g₂⟩, ⟨g₃, g₄⟩, g₅⟩ := hu
  have hle₁ : min (1 / 2) (min η₁ η₂) ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₂ : min (1 / 2) (min η₁ η₂) ≤ η₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hu0 : 0 < u := (by positivity : 0 < 5 / cs).trans_le g₅
  have hT : 5 ≤ T := by
    rw [hH.time]; rwa [div_le_iff₀ hcs, mul_comm] at g₅
  have hM : 0 < M := one_pos.trans hH.mass_gt
  obtain ⟨kt, n, _, Ωs, _, Q, hQ, hstart⟩ := hPath ⟨u, T, M, d⟩ N g₂
    { hH with gap_le := hH.gap_le.trans hle₂, side := hH.side.trans hle₂ }
  obtain ⟨⟨hn, hr⟩, hl⟩ := hall ⟨u, T, M, d⟩ N kt n Ωs Q g₁
    { hH with gap_le := hH.gap_le.trans hle₁, side := hH.side.trans hle₁ } hQ
  obtain ⟨-, -, htimes, -⟩ := hQ.times
  exact lower_of_path Q hQ ha hb (by linarith) hu0 hT hM hstart hn hr hl
    (hu₃ u g₃ Q.τ htimes) (hu₄ u g₄).1 (hu₄ u g₄).2

end AndersonEdge
