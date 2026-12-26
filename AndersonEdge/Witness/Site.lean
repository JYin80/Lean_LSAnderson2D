module

public import AndersonEdge.Witness.Algebra
public import AndersonEdge.Witness.Rows
public import AndersonEdge.Witness.Anchor
public import AndersonEdge.Witness.Lists
public import AndersonEdge.Assembly.Late
public import AndersonEdge.Witness.Border
public import AndersonEdge.Witness.Column
public import AndersonEdge.Witness.SitePath

/-!
# The transfer of a late failure on the path

§41 [sec:witness] on the path: the event of a failed test with the forcing at one site, the gate of
the transfer, whose conclusion is the row `SiteRow` of the frame at `k = dm(k_*)`, `α = σ(1 + √σ)`
and `R = R_s`, and the demand on the sections of §39 [sec:determinant].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return AndersonEdge.Lower AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The width `α = σ(1 + √σ)` of the uniform shifts of (39.3) [eq:D10]. -/
def lateDev (u : ℝ) : ℝ := varDev u * (1 + √(varDev u))

/-- The part `S` fails a test at the late level `r` with the forcing at the site `q.2`, §41
[sec:witness]: for the type `true` the imaginary part of the restored diagonal at `q.2` is too
small, for the type `false` an entry of the restored column of `q.2` is too large. -/
def lateFail (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (r : ℕ)
    (S : Finset (TileIndex kt kt)) (q : Bool × Site l) : Set (GridSpace (Site l) n Ωs) :=
  {ω | let d := Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω
    let Δ := tilePt (Q.R 1 ω) S
    let τ := K.θ * levelSlope H.u r
    let near := fun z : Site l => ∃ s ∈ tileReg Q.Fa S, (torusDist z s : ℝ) ≤
      10 * Real.exp (3 * Q.τ r) * Real.exp (-(2 * Real.log H.h) / 2)
    near q.2 ∧ if q.1 = true then (gB d Δ q.2 q.2).im < Real.exp (-(2 * τ * Q.τ r))
      else ∃ z, near z ∧ Real.exp (5 * τ * Q.τ r) < ‖gB d Δ z q.2‖}

/-- A failure of either type at `q.2` is a failure at the column `q.2`, the input of (41.1)
[eq:D16]. -/
theorem failAt_of_late {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {r : ℕ}
    {S : Finset (TileIndex kt kt)} {q : Bool × Site l} {ω : GridSpace (Site l) n Ωs}
    (h : ω ∈ lateFail Q K H r S q) :
    failAt (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω) (tilePt (Q.R 1 ω) S)
      (tileReg Q.Fa S) (K.θ * levelSlope H.u r) (Q.τ r) (-(2 * Real.log H.h)) q.2 := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  split_ifs at h2 with hq
  · exact Or.inl h2
  · exact Or.inr h2

/-- The unmarked tiles of `S` have the charge `uD^{−1.2}` in total, (31.11) [eq:R11]: the tiles that
an ordinary level left outstanding after a failure. -/
def AsmPath.fewLost (Q : AsmPath l kt n Ωs) (H : HostPar) (S : Finset (TileIndex kt kt)) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | lostCharge (schedLevels H.u Q.τ) Q.ds (Q.B ω) numOrd S ≤
    H.u * scaleD H.u ^ (-(12 / 10) : ℝ)}

/-- The event that §41 [sec:witness] reads for one type and one site `q` of the forcing: the path
has reached the level with its estimates through the left limit, the part `S` is tested and fails at
`q`, it has the number and the charges for which §36 [sec:centers] chooses the sites, and its
unmarked tiles have the small charge of (31.11) [eq:R11]. All of it is known at the late node. -/
def lateBase (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (r : ℕ)
    (S : Finset (TileIndex kt kt)) (q : Bool × Site l) : Set (GridSpace (Site l) n Ωs) :=
  Q.Reach K H r ∩ {ω | Q.LeftRec K H r ω} ∩ {ω | Q.Tested K H r S ω} ∩ lateFail Q K H r S q ∩
    {ω | (S.card : ℝ) ≤ H.u ∧ ∑ a ∈ S, Q.B ω a ≤ H.u ^ (1.004 : ℝ) ∧
      (∀ a ∈ S, 0 < Q.B ω a) ∧ ω ∈ Q.fewLost H S}

/-- **The transfer on the path**, §41 [sec:witness], for squares of the lattice power `B`: one
static event for each late level, known at its node, of at most half a unit together; `k = dm(k_*)`
between `k₀` and `k_*`; at every late level `R_s ≥ R₀` and `kR_s ≥ u^{3/2}`; and every event on
which the part `S` fails with one type and one site `q` of the forcing, whose sections have the
border of §39 [sec:determinant] for this site, has the row `SiteRow` for every scalar `|g| ≤ u^C`,
`C = C(A₀)`, §40 [sec:det]. -/
def TransferClaim (B : ℝ) (C : ℝ → ℝ) (ε R₀ : ℝ) (k₀ : ℕ) : PathClaim :=
    @fun A₀ _ K H _ _ l kt n _ _ Ωs _ Q =>
  ∃ Sa : ℕ → Set (GridSpace (Site l) n Ωs),
    (∀ r, numOrd < r → r ≤ lastLevel → MeasurableSet[gridPast (Q.nd (r + 1))] (Sa r)) ∧
    gridMeasure Q.P {ω | ∀ r, numOrd < r → r ≤ lastLevel → ω ∈ Sa r}ᶜ ≤ failUnit A₀ H / 2 ∧
    k₀ ≤ Q.dm (listCut H.u) ∧ Q.dm (listCut H.u) ≤ listCut H.u ∧
    ∀ r, numOrd < r → r ≤ lastLevel → R₀ ≤ testRate H.u K.θ (r - numOrd) ∧
      H.u ^ (3 / 2 : ℝ) ≤ Q.dm (listCut H.u) * testRate H.u K.θ (r - numOrd) ∧
      ∀ (S : Finset (TileIndex kt kt)) (q : Bool × Site l) (E : Set (GridSpace (Site l) n Ωs))
        (Z : Sections (GridSpace (Site l) n Ωs)), E ⊆ lateBase Q K H r S q ∩ Sa r →
        SecBorder Q B H r S q.2 E Z → ∀ g : ℝ, |g| ≤ H.u ^ C A₀ →
          SiteRow Q K H g r S E Z (Q.dm (listCut H.u)) ε (lateDev H.u)
            (testRate H.u K.θ (r - numOrd))

/-- The parameters of a host for a smaller tolerance are those for a larger one. -/
private lemma site_host_mono {c J η η' u T M d : ℝ} {N : ℕ} (h : HostParams c J η u T M d N)
    (hη : η ≤ η') : HostParams c J η' u T M d N :=
  { h with gap_le := h.gap_le.trans hη, side := h.side.trans hη }

/-- **The static events of the transfer**, §41.1 [inw:35.1] and §41.2 [inw:35.2]: for small `c_*`
there are events, known at the late nodes and failing together with probability at most half a unit,
on which the operator tests hold, the charts of side `N` are good, the native potential has the form
bound `u^{κ'}h²`, and the choice of §36 [sec:centers] is good. -/
private theorem site_static_event : ∃ B₁ d₀ Ca ε₁ : ℝ, 1 ≤ B₁ ∧ 0 < d₀ ∧ 0 < Ca ∧ 0 < ε₁ ∧
    ∀ B : ℝ, B₁ ≤ B →
    ∀ κ A₀ J κ' : ℝ, 0 ≤ A₀ → 1 ≤ J → 3 ≤ κ' → ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ cs : ℝ, 0 < cs →
    cs ≤ c₀ → J * cs ≤ 1 ∧ ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ (K : StageConst) (H : HostPar) (l kt n N : ℕ)
    [NeZero l] [NeZero kt] [NeZero N] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (Q : AsmPath l kt n Ωs) (𝒞 : SiteFam) (a ε N0 AF D : ℝ), u₀ ≤ H.u → 0 < ε → ε ≤ ε₁ →
    HostParams cs J (1 / 2) H.u H.T H.M H.d l → H.d ≤ d₀ → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D →
    N ≤ l → 160 * ((listCut H.u : ℝ) + 3) ≤ annH H.u H.M * N →
    annH H.u H.M * N ≤ 320 * ((listCut H.u : ℝ) + 3) →
    ∃ Sa : ℕ → Set (GridSpace (Site l) n Ωs),
      (∀ r, numOrd < r → r ≤ lastLevel → MeasurableSet[gridPast (Q.nd (r + 1))] (Sa r)) ∧
      gridMeasure Q.P {ω | ∀ r, numOrd < r → r ≤ lastLevel → ω ∈ Sa r}ᶜ ≤ failUnit A₀ H / 2 ∧
      ∀ r, numOrd < r → r ≤ lastLevel → ∀ ω ∈ Sa r, ω ∈ extTests Q B H r ∧
        ChartsGood N Ca H.u H.M H.d Finset.univ
          (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω) ∧
        PotForm (H.u ^ κ' * H.h ^ 2) (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω) ∧
        ∀ S : Finset (TileIndex kt kt), (S.card : ℝ) ≤ H.u →
          ∑ a ∈ S, Q.B ω a ≤ H.u ^ (1.004 : ℝ) → (∀ a ∈ S, 0 < Q.B ω a) → Q.Good H κ 𝒞 S ω := by
  classical
  obtain ⟨B₁, HB⟩ := extTests_fail
  obtain ⟨d₀, Ca, c, hd₀, hCa, hc, ε₁, u₁, hε₁, H₁⟩ := late_charts_good
  refine ⟨max B₁ 1, d₀, Ca, ε₁, le_max_right _ _, hd₀, hCa, hε₁, fun B hB κ A₀ J κ' hA hJ hκ' => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 11 + 2 * J + (A₀ + 6) := ⟨_, rfl⟩
  have hq0 : 0 < q := by linarith
  refine ⟨min (1 / (4 * (11 + 2 * J))) (min (c / q) 1), by positivity,
    (min_le_right _ _).trans (min_le_right _ _), fun cs hcs hcs' => ?_⟩
  have g1 := hcs'.trans (min_le_left _ _)
  have g2 := (hcs'.trans (min_le_right _ _)).trans (min_le_left _ _)
  have g3 := (hcs'.trans (min_le_right _ _)).trans (min_le_right _ _)
  rw [le_div_iff₀ (by linarith)] at g1
  rw [le_div_iff₀ hq0] at g2
  have hJcs : (11 + 2 * J) * cs ≤ 1 / 2 := by nlinarith
  have hJcs' : J * cs ≤ 1 := by nlinarith
  refine ⟨hJcs', ?_⟩
  obtain ⟨u₂, hu₂, H₂⟩ := HB B ((le_max_left _ _).trans hB) κ (A₀ + 6) hJ hcs hJcs
  obtain ⟨u₃, H₃⟩ := natEvent_prob κ' (A₀ + 6) hκ' (by linarith)
  obtain ⟨u₄, H₄⟩ := volumeRows_eventually (c := cs) (J := J) (η := 1 / 2) hcs hJ
    (by linarith [Real.pi_gt_three]) (by norm_num) le_rfl
  obtain ⟨u₅, -, H₅⟩ := late_after
  refine ⟨max (max u₁ u₂) (max (max u₃ u₄) (max u₅ (10 / cs))),
    hu₂.trans ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  intro K H l kt n N _ _ _ Ωs _ Q 𝒞 a ε N0 AF D hu hε hε' hH hd hQ hNl hN1 hN2
  simp only [max_le_iff] at hu
  obtain ⟨⟨v1, v2⟩, ⟨v3, v4⟩, v5, v6⟩ := hu
  have hu2 : 2 ≤ H.u := hu₂.trans v2
  have hu0 : 0 < H.u := by linarith
  have hT : H.T = cs * H.u := hH.time
  have hT10 : 10 ≤ H.T := by rw [hT]; rw [div_le_iff₀ hcs] at v6; linarith
  have hTu : H.T ≤ H.u := by rw [hT]; exact mul_le_of_le_one_left hu0.le g3
  obtain ⟨n1, n2, n3, n4⟩ := site_nodes hQ
  obtain ⟨Ng, x, hg⟩ := id hQ.grid
  obtain ⟨St, hSt⟩ := hQ.centers
  have hnum : 1 ≤ numOrd := by unfold numOrd; omega
  -- the events
  let Ec : ℕ → Set (GridSpace (Site l) n Ωs) := fun r => {ω | ChartsGood N Ca H.u H.M H.d
    Finset.univ (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω)}
  let En : ℕ → Set (GridSpace (Site l) n Ωs) := fun r => {ω | LocalGood H.h (H.u ^ κ') 0 (H.u ^ κ')
    (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω)}
  refine ⟨fun r => extTests Q B H r ∩ Ec r ∩ En r ∩ St, fun r hr hr' => ?_, ?_, fun r hr hr' ω hω =>
    ⟨hω.1.1.1, hω.1.1.2, hω.1.2.full, hSt.good ω hω.2⟩⟩
  · obtain ⟨m1, m2, -⟩ := n4 r (by omega) hr'
    refine (((extTests_meas Q B H m1).inter ?_).inter (natEvent_node _ _ _ _ _ _ m1)).inter
      (gridPast_mono m2 _ hSt.event)
    have h1 := chartsGood_closed (l := l) (N := N) (dd := H.d) hCa hu0
      (by linarith [hH.mass_gt] : 0 < H.M) Finset.univ
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 1))
    exact (Measurable.of_eval fun v => PathPoint.nativeX_meas Q.g (1 / H.u) m1 v) h1.measurableSet
  -- the charts at one level
  have hsite : (Finset.univ : Finset (Site l)).card = l ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hvol : (l : ℝ) ^ 2 ≤ Real.exp ((11 + 2 * J) * H.T) := by
    have h2 := (H₄ H.u H.T H.M H.d l v4 hH).volume_le
    rw [← Real.log_le_iff_le_exp (pow_pos hl0 2)]
    linarith only [h2]
  have hEG : EdgeGrid H.u H.T H.M H.d H.h :=
    ⟨hH.mass_gt.le, hH.gap_nonneg, hH.size, by rw [HostPar.h]⟩
  have hNS : NatScale ε₁ l H.u H.h (4 - H.d) H.T :=
    { base := hg.scale.base
      large := (one_div_le_one_div_of_le hε hε').trans hg.scale.large
      log_small := hg.scale.log_small.trans (mul_le_mul_of_nonneg_right hε' (by linarith))
      clock := hg.scale.clock.trans (mul_le_mul_of_nonneg_right hε' hu0.le)
      side := hg.scale.side }
  have hcharts : ∀ r, numOrd < r → r ≤ lastLevel → gridMeasure Q.P (Ec r)ᶜ ≤
      ENNReal.ofReal (Real.exp (-((A₀ + 6) * H.T))) := by
    intro r hr hr'
    obtain ⟨m1, m2, m3, m4, m5⟩ := n4 r (by omega) hr'
    have ht1 : 1 ≤ Q.τ r := by
      have h2 := H₅ H.u v5 Q.τ hQ.times.2.2.1 r hr
      have h3 : 0 ≤ insertTime H.u := Real.rpow_nonneg hu0.le _
      linarith
    have h1 := H₁ l n N Ωs Q.P H.u H.T H.M H.d H.h (Q.τ r) Q.g Q.n₀ (Q.nd (r + 1)) Finset.univ v1
      hNS hEG hd (by linarith) hTu m1 m3 n2 m4 ht1 m5 hN1 hN2 hNl
    refine h1.trans ?_
    rw [hsite, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    calc (l : ℝ) ^ 2 * Real.exp (-(c * H.u))
        ≤ Real.exp ((11 + 2 * J) * H.T) * Real.exp (-(c * H.u)) :=
          mul_le_mul_of_nonneg_right hvol (Real.exp_pos _).le
      _ = Real.exp ((11 + 2 * J) * H.T + -(c * H.u)) := (Real.exp_add _ _).symm
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have h2 := mul_le_mul_of_nonneg_right g2 hu0.le
          have h3 : q * H.T = cs * q * H.u := by rw [hT]; ring
          rw [hq] at h2 h3
          linarith
  have hnat : gridMeasure Q.P
      (natEvent Q.g (1 / H.u) H.h κ' H.u Q.n₀ : Set (GridSpace (Site l) n Ωs))ᶜ ≤
      ENNReal.ofReal (Real.exp (-((A₀ + 6) * H.T))) := by
    refine (H₃ l H.u H.h (4 - H.d) v3 hg.scale.base (site_side hQ hTu) n Q.g Q.n₀ Ωs Q.P n3
      n1).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have := mul_le_mul_of_nonneg_left hTu (show 0 ≤ A₀ + 6 by linarith)
    linarith
  have hext := H₂ K H l kt n Ωs Q 𝒞 A₀ a ε N0 AF D v2 hH hQ
  -- the union
  have hsub : {ω | ∀ r, numOrd < r → r ≤ lastLevel → ω ∈ extTests Q B H r ∩ Ec r ∩ En r ∩ St}ᶜ ⊆
      {ω | ∀ r, numOrd < r → r ≤ lastLevel → ω ∈ extTests Q B H r}ᶜ ∪
        (natEvent Q.g (1 / H.u) H.h κ' H.u Q.n₀)ᶜ ∪ Stᶜ ∪
          ⋃ r ∈ Finset.Ioc numOrd lastLevel, (Ec r)ᶜ := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_iUnion, not_exists,
      Finset.mem_Ioc] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    refine hω fun r hr hr' => ⟨⟨⟨h1 r hr hr', h4 r ⟨hr, hr'⟩⟩, ?_⟩, h3⟩
    obtain ⟨m1, -, m3, -⟩ := n4 r (by omega) hr'
    exact h2 _ m1 m3
  have hcard : (Finset.Ioc numOrd lastLevel).card = 500 := by
    rw [Nat.card_Ioc, lastLevel, Nat.add_sub_cancel_left, numLate]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ENNReal, x₀ = ENNReal.ofReal (Real.exp (-((A₀ + 6) * H.T))) := ⟨_, rfl⟩
  have hcent := hSt.fail
  rw [← hx₀] at hnat hext hcent hcharts
  have hun : gridMeasure Q.P (⋃ r ∈ Finset.Ioc numOrd lastLevel, (Ec r)ᶜ) ≤ 500 * x₀ := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun r hr =>
      hcharts r (Finset.mem_Ioc.1 hr).1 (Finset.mem_Ioc.1 hr).2).trans (le_of_eq ?_))
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add hext hnat)) hcent)) hun).trans ?_))
  have h1 : x₀ + x₀ + x₀ + 500 * x₀ = 503 * x₀ := by ring
  have h2 : (503 : ENNReal) = ENNReal.ofReal 503 := by simp
  have h3 : failUnit A₀ H / 2 = ENNReal.ofReal (Real.exp (-((A₀ + 5) * H.T)) / 2) := by
    unfold failUnit
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [h1, h2, hx₀, h3, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 1006 * Real.exp (-((A₀ + 6) * H.T)) ≤ Real.exp (-((A₀ + 5) * H.T)) := by
    have h5 : (1006 : ℝ) ≤ Real.exp H.T := by
      have h6 : (1006 : ℝ) ≤ Real.exp 1 ^ 10 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 10)
      refine h6.trans ?_
      rw [← Real.exp_natCast_mul]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    calc 1006 * Real.exp (-((A₀ + 6) * H.T)) ≤ Real.exp H.T * Real.exp (-((A₀ + 6) * H.T)) :=
          mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  linarith

/-- **The gate of the transfer**, §41 [sec:witness]: for every lattice power `B ≥ B₁` of the
squares, every power `C` of the scalar and every `ε > 0`, `R₀` and `k₀`. -/
theorem transfer_gate : ∃ B₁ : ℝ, ∀ B : ℝ, B₁ ≤ B → ∀ (C : ℝ → ℝ) {ε : ℝ}, 0 < ε →
    ∀ (R₀ : ℝ) (k₀ : ℕ), GateStmt (TransferClaim B C ε R₀ k₀) := by
  obtain ⟨B₁, d₀, Ca, ε₁, hB₁, hd₀, hCa, hε₁, HS⟩ := site_static_event
  refine ⟨B₁, fun B hB C ε hε R₀ k₀ A₀ J hA hJ => ⟨0, fun _ => 0, fun D up _ _ a κ 𝒞 w ha hκ h𝒞 hw
    c₀ O₀ hc hO => ⟨0, fun CG _ => ⟨⟨fun _ _ _ _ => 0, fun _ _ _ _ _ _ _ => 0⟩,
      fun R _ y _ _ _ => ?_⟩⟩⟩⟩
  refine ⟨1 / 4, by norm_num, fun θ hθ hθ' => ⟨0, fun Cb _ => ⟨1, one_pos, fun x _ =>
    ⟨lateRule (2 * κ + 1) 𝒞, lateRule_ok h𝒞 hκ le_rfl, fun 𝒲 _ hsub cV hcV => ⟨0, 0, id,
      fun CL C4 hCL _ _ => ⟨1, one_pos, fun b _ _ => ⟨ε₁, hε₁, fun ε' hε' hε1 => ?_⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨cs₀, hcs₀, hcs₀', HS⟩ := HS B hB κ A₀ J 3 (by linarith) hJ le_rfl
  refine ⟨cs₀, hcs₀, fun cs hcs hcs' => ⟨0, fun AF _ => ⟨0, fun N0 _ η _ => ?_⟩⟩⟩
  obtain ⟨hJcs, u₁, -, HS⟩ := HS cs hcs hcs'
  -- the constants of the path
  obtain ⟨G₀, h1, h2, h3⟩ : ∃ G₀ : ℝ, CL * ((lastLevel : ℝ) + 2) ≤ G₀ ∧ |Cb| ≤ G₀ ∧
      ∀ m ≤ lastLevel, |(x m).O.C| ≤ G₀ ∧ |(x m).CD| ≤ G₀ := by
    obtain ⟨q, hq⟩ : ∃ q, q = ∑ m ∈ Finset.range (lastLevel + 1), (|(x m).O.C| + |(x m).CD|) :=
      ⟨_, rfl⟩
    have hq0 : 0 ≤ q := by rw [hq]; exact Finset.sum_nonneg fun m _ => by positivity
    have h4 := abs_nonneg Cb
    have h5 : 0 ≤ CL * ((lastLevel : ℝ) + 2) := by positivity
    refine ⟨CL * ((lastLevel : ℝ) + 2) + |Cb| + q, by linarith, by linarith, fun m hm => ?_⟩
    have h6 : |(x m).O.C| + |(x m).CD| ≤ q := by
      rw [hq]
      exact Finset.single_le_sum (f := fun m => |(x m).O.C| + |(x m).CD|)
        (fun m _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    exact ⟨by linarith [abs_nonneg (x m).CD], by linarith [abs_nonneg (x m).O.C]⟩
  obtain ⟨u₂, -, HL⟩ := site_level hCa (hB₁.trans hB) hκ (C A₀) R₀ G₀ k₀ hθ hθ' hε hcs
    (hcs'.trans hcs₀') hJ hJcs hcV
  obtain ⟨u₃, -, HN⟩ := site_list_ok one_pos one_pos hcs
  obtain ⟨u₄, HV⟩ := volumeRows_eventually (c := cs) (J := J) (η := 1 / 80000) hcs hJ
    (by linarith [Real.pi_gt_three]) (by norm_num) (by norm_num)
  refine ⟨min (1 / 80000) d₀, max (max u₁ u₂) (max u₃ u₄), lt_min (by norm_num) hd₀, ?_⟩
  intro H l kt n _ _ Ωs _ Q hu hH hQ
  simp only [max_le_iff] at hu
  obtain ⟨⟨v1, v2⟩, v3, v4⟩ := hu
  have hH1 := site_host_mono hH (min_le_left _ _)
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  obtain ⟨N, hN0, hNl, hN1, hN2, -⟩ := HN v3 hH1 le_rfl (HV H.u H.T H.M H.d l v4 hH1).half hl
  have : NeZero N := ⟨hN0.ne'⟩
  obtain ⟨Sa, s1, s2, s3⟩ := HS _ H l kt n N Ωs Q 𝒞 a ε' N0 AF D v1 hε' hε1
    (site_host_mono hH1 (by norm_num)) (hH.gap_le.trans (min_le_right _ _)) hQ hNl hN1 hN2
  have hlev := HL v2 rfl rfl hCL h1 h2 h3 (hsub.1 H l) hH1 hQ hNl hN1 hN2
  obtain ⟨-, -, hk, hk', -⟩ := hlev 1 le_rfl (by unfold numLate; norm_num)
  refine ⟨Sa, s1, s2, hk, hk', fun r hr hr' => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = numOrd + s := ⟨r - numOrd, by omega⟩
  have hs : 1 ≤ s := by omega
  have hs' : s ≤ numLate := by unfold lastLevel at hr'; omega
  obtain ⟨l1, l2, -, -, l5⟩ := hlev s hs hs'
  rw [Nat.add_sub_cancel_left]
  refine ⟨l1, l2, fun S q E Z hE hZ g hg => l5 S q.2 E Z (fun ω hω => ?_) hZ g hg⟩
  obtain ⟨⟨⟨⟨⟨-, e1⟩, e2⟩, e3⟩, e4, e5, e6, e7⟩, e8⟩ := hE hω
  obtain ⟨t1, t2, t3, t4⟩ := s3 _ hr hr' ω e8
  exact ⟨e1, e2, failAt_of_late e3, ⟨e4, e5, t4 S e4 e5 e6, e7⟩, t1, t2, t3⟩

/-- **The demand on §39 [sec:determinant]**, for squares of the lattice power `B`: for every
scalar of
size `u^C` and every family `Sa` of static events known at the late nodes, a static event of at most
half a unit and, at every late level and part, at most `e^u` events, each with one type and one site
`q` of the forcing. They cover the event of a failed test without the failure of (38.2) [eq:D11]; on
each of them `S` fails at `q`, `Sa` holds and (38.2) does not fail; and each has the density
comparison (39.3) [eq:D10] at `α = σ(1 + √σ)`, `R = R_s` and the border of §41 for the site `q`. -/
def SecDemand (B : ℝ) (C : ℝ → ℝ) : PathClaim := @fun A₀ a K H b _ l kt n _ _ Ωs _ Q =>
  ∀ g : ℝ, |g| ≤ H.u ^ C A₀ → ∀ Sa : ℕ → Set (GridSpace (Site l) n Ωs),
    (∀ r, numOrd < r → r ≤ lastLevel → MeasurableSet[gridPast (Q.nd (r + 1))] (Sa r)) →
    ∃ St : Set (GridSpace (Site l) n Ωs), gridMeasure Q.P Stᶜ ≤ failUnit A₀ H / 2 ∧
    ∀ 𝒩, Q.NatEvents H A₀ 𝒩 → ∀ r, numOrd < r → r ≤ lastLevel → ∀ S : Finset (TileIndex kt kt),
      ∃ (N : ℕ) (q : Fin N → Bool × Site l) (E : Fin N → Set (GridSpace (Site l) n Ωs))
        (Z : Fin N → Sections (GridSpace (Site l) n Ωs)), (N : ℝ) ≤ Real.exp H.u ∧
        lateEvent A₀ a K H b Q 𝒩 (St ∩ {ω | ∀ r, numOrd < r → r ≤ lastLevel → ω ∈ Sa r}) r S \
          growthFail Q K H g r ⊆ ⋃ i, E i ∧
        ∀ i, E i ⊆ (lateBase Q K H r S (q i) ∩ Sa r) \ growthFail Q K H g r ∧
          DensityRow (gridMeasure Q.P) (E i) (Z i) (lateDev H.u) (testRate H.u K.θ (r - numOrd)) ∧
          SecBorder Q B H r S (q i).2 (E i) (Z i)

end AndersonEdge
