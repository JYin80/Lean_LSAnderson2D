module

public import AndersonEdge.Growth.Sum
public import AndersonEdge.Growth.Unions
public import AndersonEdge.Lower.Augment

/-!
# Centered exterior products

Lemma 26 [lem:volume]: on the successful estimates of the evolution, (38.1) [eq:L28] at the sites of
every surviving candidate and (38.2) [eq:D11] at its late test, for every retained set of labels,
every order and all complex shifts, with one real scalar; and the budget read in §40. -/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp
  Anderson2D.TwoGauss

noncomputable section

namespace AndersonEdge

/-- The conclusion of Lemma 26 [lem:volume] for one candidate at the test at the end of the interval
`K' − 1`. -/
structure VolumeGood {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (Cs u : ℝ) (V : Evo l n Ωs) (Y : GrowthCand l n Ωs) (K' : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop where
  /-- (38.1) [eq:L28] at every node of the intervals, for the sites of the enlargement. -/
  entry : ∀ k < K', ∀ j, V.a k ≤ j → j ≤ V.b k → ∀ y ∈ Y.nbhd ω, ∀ z ∈ Y.nbhd ω,
    SiteBound Cs u ((V.L (V.lg k)).t j - V.X) (V.dp ω 0) ((V.L (V.lg k)).dat ω j) y z
  /-- (38.2) [eq:D11] for every retained set `f` of `N'` labels, every order at most `k ≤ min(N',
  u)` and all shifts, with the scalar of the candidate and `𝓗 = u²D^{−0.3}`. -/
  budget : ∀ (N' : ℕ) (f : Fin N' ↪ Fin Y.N) (k : ℕ), k ≤ N' → (k : ℝ) ≤ u →
    Lower.CenteredBudget k ((V.dm ω (K' - 1)).G.submatrix (Y.x (K' - 1) ω ∘ f)
      (Y.x (K' - 1) ω ∘ f)) (Y.w ω ∘ f) Y.g (Lower.volCost u)

/-! ### Tools for the restriction of the hypotheses -/

section Tools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The size of a leg is positive. -/
private theorem volume_size_pos {c : LegLow} {ε N0 AF D : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF D) : 0 < L.uSize := by
  unfold Leg.uSize; exact one_div_pos.2 h.grid.1

/-- The hypotheses on a leg are kept at a larger smallness and a smaller threshold. -/
private theorem volume_adm_mono {c : LegLow} {ε ε' N0 N0' AF D : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF D) (hε : ε ≤ ε') (hN : N0' ≤ N0) : L.Adm c ε' N0' AF D := by
  have hp : 0 ≤ L.p := by linarith [h.one_le_p]
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.grid
  exact { h with
    grid := ⟨a1, a2, a3, hN.trans a4, a5⟩
    p_small := h.p_small.trans (mul_le_mul_of_nonneg_right hε (volume_size_pos h).le)
    log_small := h.log_small.trans (mul_le_mul_of_nonneg_right hε hp)
    bi_small := ⟨h.bi_small.1, h.bi_small.2.trans (mul_le_mul_of_nonneg_right hε hp)⟩
    bs_small := ⟨h.bs_small.1, h.bs_small.2.trans (mul_le_mul_of_nonneg_right hε hp)⟩
    ei_small := ⟨h.ei_small.1, h.ei_small.2.trans hε⟩ }

/-- The hypotheses on an evolution are kept at a larger smallness and a smaller threshold. -/
private theorem volume_evo_mono {Q : EvoPar} {V : Evo l n Ωs} {ε ε' N0 N0' AF D cst u : ℝ}
    (h : V.Ok Q ε N0 AF D cst u) (hε : ε ≤ ε') (hN : N0' ≤ N0) : V.Ok Q ε' N0' AF D cst u :=
  { h with adm := fun k hk => ⟨volume_adm_mono (h.adm k hk).1 hε hN, (h.adm k hk).2⟩ }

/-- The measure of a set covered by two sets of small measure. -/
private theorem volume_prob_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S S₁ S₂ : Set Ω}
    {a b c : ℝ} (h : S ⊆ S₁ ∪ S₂) (h1 : μ S₁ ≤ ENNReal.ofReal a) (h2 : μ S₂ ≤ ENNReal.ofReal b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b ≤ c) : μ S ≤ ENNReal.ofReal c :=
  (measure_mono h).trans <| (measure_union_le _ _).trans <| (add_le_add h1 h2).trans <| by
    rw [← ENNReal.ofReal_add ha hb]; exact ENNReal.ofReal_le_ofReal hc

/-- The counts of the covers for fewer intervals. -/
private theorem volume_counts_restrict {CA T u : ℝ} {jT K K' : ℕ} {o m : ℕ → ℝ}
    (h : CoverCounts CA T u jT K o m) (hK : K' ≤ K) : CoverCounts CA T u jT K' o m :=
  ⟨h.nonneg, fun k a b c => h.early k a (b.trans_le hK) c, fun k a b => h.late k (a.trans_le hK) b⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The jumps at two sites for fewer intervals. -/
private theorem volume_jumps_restrict {V : Evo l n Ωs} {B₀ u : ℝ} {ω : GridSpace (Site l) n Ωs}
    {k k' : ℕ} {x z : Site l} (h : V.SiteJumps B₀ u ω k x z) (hk : k' ≤ k) :
    V.SiteJumps B₀ u ω k' x z :=
  ⟨h.logy, h.entry, fun i hi => h.jump_y i (hi.trans_le hk),
    fun i hi => h.jump_G i (hi.trans_le hk)⟩

end Tools

/-- **Lemma 26 [lem:volume]**: except on an event of probability at most `e^{−(A₀+2)T}`, `T = c_*u`,
(38.1) [eq:L28] and (38.2) [eq:D11] hold for every candidate of a family of at most `e^{C_FT}`, at
every test that it survives. The ratio `R`, the constant `C₀`, `C_*`, `ε` and the bound of `c_*`
come after the constants of the evolution; then `c_*` and `C_A`; then the size, the grid and the
host. The number of labels, the retained set, the order and the shifts come last. -/
theorem volume_growth (Q : EvoPar) (hQ : Q.Ok) (A₀ CF C₁ B₀ : ℝ) (hA : 0 < A₀) (hF : 0 ≤ CF)
    (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B₀) : ∃ R C₀ Cs ε cmax : ℝ, 2 ≤ R ∧ 61 * R ≤ C₀ ∧ 0 < Cs ∧ 0 < ε ∧
    0 < cmax ∧ ∀ cst CA : ℝ, 0 < cst → cst ≤ cmax → 0 ≤ CA → ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ Dt : ℝ, A₀ + 5 ≤ Dt → ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (V : Evo l n Ωs) (u : ℝ)
        (τ : ℕ → ℝ) (jI jT : ℕ) (ι : Type) [Fintype ι] (Y : ι → GrowthCand l n Ωs), u₀ ≤ u →
        V.Ok Q ε N0 AF Dt cst u → Lower.RoundedTimes u τ → ObsTimes u C₀ R τ jI jT V.o →
        V.K ≤ obsLast jT → (Fintype.card ι : ℝ) ≤ Real.exp (CF * (cst * u)) →
        (∀ i, (Y i).Ok V C₁ u ∧ CoverCounts CA (cst * u) u jT V.K V.o fun k => (Y i).m k) →
      gridMeasure P ((V.L 0).A ∩ {ω | ∃ i K', 1 ≤ K' ∧ K' ≤ V.K ∧ (Y i).Path V Q B₀ u jI K' ω ∧
          ¬ VolumeGood Cs u V (Y i) K' ω}) ≤
        ENNReal.ofReal (Real.exp (-((A₀ + 2) * (cst * u)))) := by
  obtain ⟨Cs, ε₁, hCs, hε₁, H1⟩ := evo_entries Q hQ (A₀ + 3) B₀ (by linarith) hB
  obtain ⟨c₁, hc₁, Pr, a₀, ha₀, ha₁, H2⟩ := cand_fail Q hQ C₁ B₀ Cs hC₁ hCs.le
  obtain ⟨R₀, C₂, hR₀, H2⟩ := H2 a₀ ha₀ le_rfl
  obtain ⟨R, hR⟩ : ∃ R, R = R₀ := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = max C₂ (61 * R) := ⟨_, rfl⟩
  have hR2 : 2 ≤ R := hR ▸ hR₀
  have hC61 : 61 * R ≤ C₀ := hC₀ ▸ le_max_right _ _
  obtain ⟨b, C, ε₂, hb, hC, hε₂, H2⟩ := H2 R C₀ hR.ge (hC₀ ▸ le_max_left _ _) hC61
  have hS : 0 < CF + A₀ + 3 := by linarith
  refine ⟨R, C₀, Cs, min ε₁ ε₂, min 1 (b / (2 * (CF + A₀ + 3))), hR2, hC61, hCs, lt_min hε₁ hε₂,
    lt_min one_pos (by positivity), fun cst CA hcst hmax hCA => ?_⟩
  have hs : (CF + A₀ + 3) * cst ≤ b / 2 := by
    have := hmax.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨u₁, -, H2⟩ := H2 cst hcst
  obtain ⟨u₂, -, H3⟩ := cand_chain Q C₁ B₀ c₁ a₀ Cs C₀ R (by positivity) ⟨ha₀.le, ha₁⟩ hCs.le hR2
    hC61
  obtain ⟨u₃, -, H4⟩ := growth_total C₀ R CA (Cs + 3) hR2 hC61 hCA (by linarith)
  obtain ⟨u₄, -, H5⟩ := union_numbers CF A₀ b C hb hC hF hA cst hcst hs
  refine ⟨max 1 (max u₁ (max u₂ (max u₃ (max u₄ (1 / cst))))), le_max_left _ _, fun Dt hDt => ?_⟩
  obtain ⟨F1, H1⟩ := H1 Dt (by linarith)
  obtain ⟨F2, H2⟩ := H2 Dt (by linarith)
  refine ⟨max F1 F2, fun AF hAF => ?_⟩
  obtain ⟨N1, H1⟩ := H1 AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, H2⟩ := H2 AF ((le_max_right _ _).trans hAF)
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ V u τ jI jT ι _ Y hu hV hτ ho hK hcard hY
  simp only [max_le_iff] at hu
  obtain ⟨hu0, hu1, hu2, hu3, hu4, hu5⟩ := hu
  have hV1 := volume_evo_mono hV (min_le_left ε₁ ε₂) (le_max_left N1 N2)
  have hV2 := volume_evo_mono hV (min_le_right ε₁ ε₂) (le_max_right N1 N2)
  have hT : 1 ≤ cst * u := by rwa [div_le_iff₀' hcst] at hu5
  have hTu : cst * u ≤ u := by
    have := hmax.trans (min_le_left _ _); nlinarith
  have h60 : 60 * Real.log u ≤ V.o 0 := ho.warm.1
  have P1 := H1 l n Ωs P V cst u hV1 h60
  have P2 := cand_union (gridMeasure P) (fun i => {ω | ∃ K', 1 ≤ K' ∧ K' ≤ V.K ∧
      (Y i).Path V Q B₀ u jI K' ω ∧
      (∀ i', ∀ j ≤ V.b 0, SiteBound Cs u ((V.L (V.lg 0)).t j - V.X) (V.dp ω 0)
        ((V.L (V.lg 0)).dat ω j) ((Y i).x 0 ω i') ((Y i).x 0 ω i')) ∧
      ¬ (Y i).Good V c₁ a₀ Pr u jI K' ω}) (δ := C * (1 + u) ^ 3 * Real.exp (-(b * u)))
      (by positivity) hcard
      fun i => H2 l n Ωs P V (Y i) u τ jI jT hu1 hV2 (hY i).1 hτ ho hK
  refine volume_prob_two ?_ P1 (P2.trans (ENNReal.ofReal_le_ofReal (H5 u hu4))) (by positivity)
    (by positivity) ?_
  · rintro ω ⟨hω, i, K', h1, h2, hp, hbad⟩
    by_contra hno
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, not_or, not_and, not_exists,
      not_not] at hno
    obtain ⟨hn1, hn2⟩ := hno
    have hent : ∀ k < K', ∀ j, V.a k ≤ j → j ≤ V.b k → ∀ y ∈ (Y i).nbhd ω, ∀ z ∈ (Y i).nbhd ω,
        SiteBound Cs u ((V.L (V.lg k)).t j - V.X) (V.dp ω 0) ((V.L (V.lg k)).dat ω j) y z :=
      fun k hk j hj hj' y hy z hz => hn1 hω k (hk.trans_le h2)
        (fun i hi => hp.run i (hi.trans_lt hk)) y z
        (volume_jumps_restrict (hp.site y hy z hz) (by omega)) j hj hj'
    have h0K : 0 < V.K := hV.first.1
    have hsite := fun k (hk : k < K') =>
      ((hY i).1.sites k (hk.trans_le h2) ω (hp.alive k hk)).2
    have hg := hn2 i K' h1 h2 hp fun i' j hj =>
      hent 0 h1 j (by rw [hV.first.2.2]; exact Nat.zero_le _) hj _ (hsite 0 h1 i') _ (hsite 0 h1 i')
    have hch := H3 l n Ωs V (Y i) _ _ AF Dt cst u τ jI jT K' Pr ω hu2 hV (hY i).1 hτ ho hK h1 h2
      hp hg fun k hk a b => by
        have ht := (hV.interval k (hk.trans_le h2)).2.2.2.2
        have := hent k hk (V.b k) (hV.interval k (hk.trans_le h2)).2.1 le_rfl _ (hsite k hk a) _
          (hsite k hk b)
        rwa [ht, add_sub_cancel_right] at this
    have hlog : 0 ≤ Real.log u := Real.log_nonneg hu0
    have hnum := H4 u (cst * u) hu3 (by positivity) hTu τ jI jT K' V.o (fun k => (Y i).m k)
      (fun k => 2 * (u * (Y i).m k)) (fun k => (Cs + 3) * (1 + Real.log u + √(V.o (k + 1)))) hτ ho
      (h2.trans hK) (volume_counts_restrict (hY i).2 h2) fun k _ _ =>
        ⟨by positivity, le_rfl, by positivity, le_rfl⟩
    refine hbad ⟨hent, fun N' f k hk hku => ?_⟩
    refine chain_budget hch (C := (V.dm ω (K' - 1)).G.submatrix ((Y i).x (K' - 1) ω)
      ((Y i).x (K' - 1) ω)) rfl ?_ f hk hku
    rw [Finset.sum_Ico_eq_sum_range] at hnum
    refine le_of_eq_of_le ?_ hnum
    simp only [Nat.add_comm 1, Nat.add_assoc]
  · have : Real.exp (-((A₀ + 3) * (cst * u))) + Real.exp (-((A₀ + 3) * (cst * u))) =
        2 * Real.exp (-(cst * u)) * Real.exp (-((A₀ + 2) * (cst * u))) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    rw [this]
    have h2 : 2 * Real.exp (-(cst * u)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (cst * u)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h2

end AndersonEdge
