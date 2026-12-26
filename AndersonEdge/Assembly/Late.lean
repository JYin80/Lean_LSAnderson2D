module

public import AndersonEdge.Assembly.Gates

/-!
# A late test

§§36 to 41 and 43.3 [sub:joint-3] as the frame reads them: the selected sites and their weights, the
bound (38.2) [eq:D11], the density comparison (39.3) [eq:D10], the transfer at a failed test, and
the probability of (40.2) [eq:D13]. The last one, the family of components and the number of rounds
give the statement on late tests of one step of the schedule. -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- (38.2) [eq:D11] fails at the late level `r`: for a tested part `S` and a set of its labels, at
the end of the leg and before the change there, the bound with `𝓗 = u²D^{−0.3}` and the scalar `g`
is not true for the entries of the resolvent on the selected sites. -/
def growthFail (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (g : ℝ) (r : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | ∃ (S : Finset (TileIndex kt kt)) (n' : ℕ) (f : Fin n' ↪ Fin (Q.Y.num S)),
    Q.Tested K H r S ω ∧ ¬ CenteredBudget (listCut H.u) (Matrix.of fun i j =>
        (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω).G (Q.Y.site S ω (f i))
          (Q.Y.site S ω (f j)))
      (fun i => Q.Y.wt S ω (f i)) g (volCost H.u)}

/-- **(38.2) [eq:D11] on the path**, §38 [sec:growth]: for the labels of §36 there is one real
scalar for the path, chosen before the native events and the round, for which the bound holds at the
end of every late leg. The constant `C` of the scalar is a function of the power `A₀` and comes
before all other constants. -/
def GrowthClaim (C : ℝ → ℝ) : PathClaim := @fun A₀ a K H b _ l _ n _ _ Ωs _ Q =>
  ∃ (St : Set (GridSpace (Site l) n Ωs)) (g : ℝ), gridMeasure Q.P Stᶜ ≤ failUnit A₀ H ∧
    |g| ≤ H.u ^ C A₀ ∧ ∀ 𝒩, Q.NatEvents H A₀ 𝒩 → ∀ r, numOrd < r → r ≤ lastLevel →
      gridMeasure Q.P (Q.Reach K H r ∩ {ω | Q.LeftRec K H r ω} ∩ St ∩ (⋂ r, 𝒩 r) ∩
        Q.Forest K H 𝒩 a b (forestRate A₀) ∩ growthFail Q K H g r) ≤ failUnit A₀ H

/-- The sections of an event `E` by the anchored coordinates of §39 [sec:determinant]: `n₀ ω₀`
retained
sites through the realization `ω₀`, and the two real shifts `X^{(1)}, X^{(2)}` of the point `ω` of
the section relative to `ω₀`. -/
structure Sections (Ω : Type) where
  /-- The number of retained sites. -/
  num : Ω → ℕ
  /-- The section through a realization. -/
  sec : Ω → Set Ω
  /-- The two shifts. -/
  shift : ∀ ω₀, Ω → (Fin (num ω₀) → ℝ) × (Fin (num ω₀) → ℝ)

/-- **(39.3) [eq:D10]**: the probability of a retained event is at most twice the largest
probability of a necessary condition on its sections, under the law of the shifts, uniformly in the
anchor. The necessary condition `N` may depend on the anchor. -/
def DensityRow {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (E : Set Ω) (Z : Sections Ω)
    (a R : ℝ) : Prop :=
  ∀ N : ∀ ω₀, Set ((Fin (Z.num ω₀) → ℝ) × (Fin (Z.num ω₀) → ℝ)),
    (∀ ω₀ ∈ E, ∀ ω ∈ E ∩ Z.sec ω₀, Z.shift ω₀ ω ∈ N ω₀) →
      μ E ≤ 2 * ⨆ ω₀ ∈ E, centeredLaw (Z.num ω₀) a R (N ω₀)

/-- **§41 [sec:witness]**: on every section the transferred vector of a failed test satisfies
the conditions of (40.2) [eq:D13] for one matrix, one list of sites and one diagonal that depend on
the anchor only, and these satisfy the hypotheses of §40. -/
def TransferRow {Ω : Type} (E : Set Ω) (Z : Sections Ω) (k : ℕ) (ε a R : ℝ) : Prop :=
  ∀ ω₀ ∈ E, ∃ (r₀ m : ℕ) (Cp : Matrix (Fin (Z.num ω₀ + r₀)) (Fin (Z.num ω₀ + r₀)) ℂ)
    (Bp : Matrix (Fin m) (Fin (Z.num ω₀ + r₀)) ℂ) (𝒟 : Finset (Finset (Fin (Z.num ω₀))))
    (U : Finset (Fin (Z.num ω₀)) → Matrix (Fin (Z.num ω₀)) (Fin k) ℂ) (d : Fin (Z.num ω₀) → ℝ)
    (σ : ℝ) (w : Fin (Z.num ω₀) → ℝ) (g H ℓ : ℝ), DetHyp ε R Cp Bp 𝒟 U d σ a w g H ℓ ∧
      ∀ ω ∈ E ∩ Z.sec ω₀, Z.shift ω₀ ω ∈ centeredWitness R Cp Bp 𝒟 d

/-- (40.2) [eq:D13] with the density comparison and the transfer: the event has probability at most
`2e^{−ckR}`. -/
theorem section_bound {c ε R₀ : ℝ} {k₀ : ℕ}
    (hD : ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, k₀ ≤ k → ∀ (n r₀ m : ℕ)
      (Cp : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ) (Bp : Matrix (Fin m) (Fin (n + r₀)) ℂ)
      (𝒟 : Finset (Finset (Fin n))) (U : Finset (Fin n) → Matrix (Fin n) (Fin k) ℂ)
      (d : Fin n → ℝ) (σ a : ℝ) (w : Fin n → ℝ) (g H ℓ : ℝ), DetHyp ε R Cp Bp 𝒟 U d σ a w g H ℓ →
      centeredLaw n a R (centeredWitness R Cp Bp 𝒟 d) ≤ ENNReal.ofReal (Real.exp (-(c * k * R))))
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω} {Z : Sections Ω} {k : ℕ} {a R : ℝ}
    (hR : R₀ ≤ R) (hk : k₀ ≤ k) (h1 : DensityRow μ E Z a R) (h2 : TransferRow E Z k ε a R) :
    μ E ≤ 2 * ENNReal.ofReal (Real.exp (-(c * k * R))) := by
  classical
  choose r₀ m Cp Bp 𝒟 U d σ w g H ℓ hyp hmem using h2
  refine (h1 (fun ω₀ => if h : ω₀ ∈ E then centeredWitness R (Cp ω₀ h) (Bp ω₀ h) (𝒟 ω₀ h) (d ω₀ h)
    else ∅) fun ω₀ h0 ω hω => ?_).trans (mul_le_mul' le_rfl (iSup₂_le fun ω₀ h0 => ?_))
  · simp only [dite_eq_left h0]
    exact hmem ω₀ h0 ω hω
  · simp only [dite_eq_left h0]
    exact hD R hR k hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hyp ω₀ h0)

/-- **§41 [sec:witness] at the selected sites**: the transfer with the data of §40 on `n₀` of
the labels of §36, where the hypotheses of §40 are asked only when (38.2) [eq:D11] holds at the
anchor for these labels. The matrix on the varied sites is the resolvent at the selected sites. -/
def SiteRow (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (g : ℝ) (r : ℕ)
    (S : Finset (TileIndex kt kt)) (E : Set (GridSpace (Site l) n Ωs))
    (Z : Sections (GridSpace (Site l) n Ωs)) (k : ℕ) (ε a R : ℝ) : Prop :=
  ∀ ω₀ ∈ E, ∃ (r₀ m : ℕ) (Cp : Matrix (Fin (Z.num ω₀ + r₀)) (Fin (Z.num ω₀ + r₀)) ℂ)
    (Bp : Matrix (Fin m) (Fin (Z.num ω₀ + r₀)) ℂ) (𝒟 : Finset (Finset (Fin (Z.num ω₀))))
    (U : Finset (Fin (Z.num ω₀)) → Matrix (Fin (Z.num ω₀)) (Fin k) ℂ) (d : Fin (Z.num ω₀) → ℝ)
    (σ ℓ : ℝ) (f : Fin (Z.num ω₀) ↪ Fin (Q.Y.num S)),
      coreC Cp = (Matrix.of fun i j =>
        (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω₀ (r - 1)) ω₀).G (Q.Y.site S ω₀ (f i))
          (Q.Y.site S ω₀ (f j))) ∧
      (CenteredBudget k (coreC Cp) (fun i => Q.Y.wt S ω₀ (f i)) g (volCost H.u) →
        DetHyp ε R Cp Bp 𝒟 U d σ a (fun i => Q.Y.wt S ω₀ (f i)) g (volCost H.u) ℓ) ∧
      ∀ ω ∈ E ∩ Z.sec ω₀, Z.shift ω₀ ω ∈ centeredWitness R Cp Bp 𝒟 d

/-- The event of one component at a late round: the stage before is reached, the estimates hold
through the left limit, the static event, the native events and the bounds of the forest hold, and
the part `S` is tested and fails. -/
def lateEvent (A₀ a : ℝ) (K : StageConst) (H : HostPar) (b : ℝ) (Q : AsmPath l kt n Ωs)
    (𝒩 : ℕ → Set (GridSpace (Site l) n Ωs)) (St : Set (GridSpace (Site l) n Ωs)) (r : ℕ)
    (S : Finset (TileIndex kt kt)) : Set (GridSpace (Site l) n Ωs) :=
  Q.Reach K H r ∩ {ω | Q.LeftRec K H r ω} ∩ St ∩ (⋂ r, 𝒩 r) ∩
    Q.Forest K H 𝒩 a b (forestRate A₀) ∩ {ω | Q.Tested K H r S ω ∧ ω ∈ Q.Fail K H r S}

/-- **§§39 and 41 on the path at the selected sites**: for every scalar of the size `u^C`, every
component and every late round the event of a failed test, without the failure of (38.2) [eq:D11],
is contained in at most `e^u` retained events, each with sections that satisfy the density
comparison and the transfer, with `kR ≥ u^{3/2}` and `k` at most the order of (38.2). The events
count the discrete data of §39: the type of the omission and the omitted site. -/
def SiteClaim (C : ℝ → ℝ) (ε R₀ : ℝ) (k₀ : ℕ) : PathClaim := @fun A₀ a K H b _ l kt n _ _ Ωs _ Q =>
  ∀ g : ℝ, |g| ≤ H.u ^ C A₀ → ∃ St : Set (GridSpace (Site l) n Ωs),
    gridMeasure Q.P Stᶜ ≤ failUnit A₀ H ∧ ∀ 𝒩, Q.NatEvents H A₀ 𝒩 →
    ∀ r, numOrd < r → r ≤ lastLevel → ∀ S : Finset (TileIndex kt kt),
      ∃ (N : ℕ) (E : Fin N → Set (GridSpace (Site l) n Ωs))
        (Z : Fin N → Sections (GridSpace (Site l) n Ωs)) (k : ℕ) (α R : ℝ),
        (N : ℝ) ≤ Real.exp H.u ∧
        lateEvent A₀ a K H b Q 𝒩 St r S \ growthFail Q K H g r ⊆ ⋃ i, E i ∧
        k₀ ≤ k ∧ k ≤ listCut H.u ∧ R₀ ≤ R ∧ H.u ^ (3 / 2 : ℝ) ≤ k * R ∧
        ∀ i, E i ⊆ {ω | Q.Tested K H r S ω} \ growthFail Q K H g r ∧
          DensityRow (gridMeasure Q.P) (E i) (Z i) α R ∧ SiteRow Q K H g r S (E i) (Z i) k ε α R

/-- **The events of the failed tests on the path**: outside one static event and, at every late
round, one more event of one unit, the event of a failed test is contained in at most `e^u` retained
events with the density comparison (39.3) [eq:D10] and the transfer with all hypotheses of §40. -/
def SectionClaim (ε R₀ : ℝ) (k₀ : ℕ) : PathClaim := @fun A₀ a K H b _ l kt n _ _ Ωs _ Q =>
  ∃ St : Set (GridSpace (Site l) n Ωs), gridMeasure Q.P Stᶜ ≤ 2 * failUnit A₀ H ∧
    ∀ 𝒩, Q.NatEvents H A₀ 𝒩 → ∀ r, numOrd < r → r ≤ lastLevel →
    ∃ X : Set (GridSpace (Site l) n Ωs), gridMeasure Q.P (Q.Reach K H r ∩
        {ω | Q.LeftRec K H r ω} ∩ St ∩ (⋂ r, 𝒩 r) ∩ Q.Forest K H 𝒩 a b (forestRate A₀) ∩ X) ≤
          failUnit A₀ H ∧
      ∀ S : Finset (TileIndex kt kt),
      ∃ (N : ℕ) (E : Fin N → Set (GridSpace (Site l) n Ωs))
        (Z : Fin N → Sections (GridSpace (Site l) n Ωs)) (k : ℕ) (α R : ℝ),
        (N : ℝ) ≤ Real.exp H.u ∧ lateEvent A₀ a K H b Q 𝒩 St r S \ X ⊆ ⋃ i, E i ∧
        k₀ ≤ k ∧ R₀ ≤ R ∧ H.u ^ (3 / 2 : ℝ) ≤ k * R ∧
        ∀ i, DensityRow (gridMeasure Q.P) (E i) (Z i) α R ∧ TransferRow (E i) (Z i) k ε α R

/-- **§38 is read by §§39 to 41**: (38.2) [eq:D11] at the anchor is the hypothesis on the budget of
§40, at the order `k ≤ uD^{−0.05}` of the lists and for the labels that the section keeps. -/
theorem sections_of_sites {C : ℝ → ℝ} {ε R₀ : ℝ} {k₀ : ℕ} (hG : GateStmt (GrowthClaim C))
    (hS : GateStmt (SiteClaim C ε R₀ k₀)) : GateStmt (SectionClaim ε R₀ k₀) := by
  refine (hG.and hS).imp fun A₀ a _ _ κ _ _ b _ =>
    ⟨0, fun K H η l kt n _ _ Ωs _ Q ε' N0 AF D _ _ _ _ h => ?_⟩
  obtain ⟨⟨St, g, hSt, hg, hG⟩, hS⟩ := h
  obtain ⟨St', hSt', hS⟩ := hS g hg
  refine ⟨St ∩ St', ?_, fun 𝒩 h𝒩 r hr hr' => ⟨growthFail Q K H g r, ?_, fun S => ?_⟩⟩
  · rw [Set.compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add hSt hSt').trans (two_mul _).ge)
  · refine (measure_mono ?_).trans (hG 𝒩 h𝒩 r hr hr')
    rintro ω ⟨⟨⟨⟨h1, h2, -⟩, h3⟩, h4⟩, h5⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  · obtain ⟨N, E, Z, k, α, R, h1, h2, h3, h4, h5, h6, h7⟩ := hS 𝒩 h𝒩 r hr hr' S
    refine ⟨N, E, Z, k, α, R, h1, ?_, h3, h5, h6, fun i => ⟨(h7 i).2.1, fun ω₀ hω₀ => ?_⟩⟩
    · rintro ω ⟨⟨⟨⟨⟨h8, -, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
      exact h2 ⟨⟨⟨⟨⟨h8, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
    · obtain ⟨r₀, m, Cp, Bp, 𝒟, U, d, σ, ℓ, f, h8, h9, h10⟩ := (h7 i).2.2 ω₀ hω₀
      obtain ⟨h11, h12⟩ := (h7 i).1 hω₀
      refine ⟨r₀, m, Cp, Bp, 𝒟, U, d, σ, _, g, _, ℓ, h9 fun D₀ hD₀ j hj => ?_, h10⟩
      have h13 : CenteredBudget (listCut H.u) (coreC Cp) (fun i => Q.Y.wt S ω₀ (f i)) g
          (volCost H.u) := by
        rw [h8]
        by_contra h
        exact h12 ⟨S, _, f, h11, h⟩
      exact h13 D₀ hD₀ j (hj.trans h4)

open Classical in
/-- The components of a finite set are not empty. -/
theorem partsIn_nonempty {α : Type*} [Fintype α] {G : SimpleGraph α} {A P : Finset α}
    (h : P ∈ partsIn G A) : P.Nonempty := by
  unfold partsIn at h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
  refine ⟨x, ?_⟩
  unfold partOf
  exact Finset.mem_filter.2 ⟨hx, ⟨hx, hx, SimpleGraph.Reachable.refl _⟩⟩

/-- The power `u^{3/2}` absorbs every multiple of `u`. -/
theorem late_absorb {c : ℝ} (hc : 0 < c) (B : ℝ) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    B * u ≤ c * u ^ (3 / 2 : ℝ) := by
  have h1 : Filter.Tendsto (fun u : ℝ => c * u ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop hc
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 (h1.eventually_ge_atTop B)
  refine ⟨max u₀ 1, le_max_right _ _, fun u hu => ?_⟩
  have h2 : 0 < u := one_pos.trans_le ((le_max_right _ _).trans hu)
  have h3 : u ^ (3 / 2 : ℝ) = u ^ (1 / 2 : ℝ) * u := by
    rw [← Real.rpow_add_one h2.ne']; norm_num
  rw [h3, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu₀ u ((le_max_left _ _).trans hu)) h2.le

/-- **The late tests of one step of the schedule** from §§39 to 41: the union over the components of
the family of (31.10) [eq:R10] and over the retained events costs `e^{C_FT + u}`: one unit for the
exceptional event of the round and two for the sum. -/
theorem late_of_sections {c ε R₀ : ℝ} {k₀ : ℕ} (hc : 0 < c)
    (hD : ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, k₀ ≤ k → ∀ (n r₀ m : ℕ)
      (Cp : Matrix (Fin (n + r₀)) (Fin (n + r₀)) ℂ) (Bp : Matrix (Fin m) (Fin (n + r₀)) ℂ)
      (𝒟 : Finset (Finset (Fin n))) (U : Finset (Fin n) → Matrix (Fin n) (Fin k) ℂ)
      (d : Fin n → ℝ) (σ a : ℝ) (w : Fin n → ℝ) (g H ℓ : ℝ), DetHyp ε R Cp Bp 𝒟 U d σ a w g H ℓ →
      centeredLaw n a R (centeredWitness R Cp Bp 𝒟 d) ≤ ENNReal.ofReal (Real.exp (-(c * k * R))))
    (h : GateStmt (SectionClaim ε R₀ k₀)) : GateStmt LateClaim := by
  classical
  refine h.imp fun A₀ a hA ha κ hκ _ b hb => ?_
  obtain ⟨CF, hCF, hfam⟩ := family_card (forestRate A₀) (by unfold forestRate; linarith)
  obtain ⟨u₀, hu₀, habs⟩ := late_absorb hc (CF + 1 + (A₀ + 5))
  refine ⟨u₀, fun K H η l kt n _ _ Ωs _ Q ε' N0 AF D hu hT hTu hQ hS => ?_⟩
  obtain ⟨St, hSt, hS⟩ := hS
  refine ⟨St, hSt, fun 𝒩 h𝒩 r hr hr' => ?_⟩
  have hu1 : 1 ≤ H.u := hu₀.trans hu
  obtain ⟨X, hX, hS⟩ := hS 𝒩 h𝒩 r hr hr'
  obtain ⟨-, -, -, hcard, -⟩ := hQ.tiles
  -- one component
  have hone : ∀ S, gridMeasure Q.P (lateEvent A₀ a K H b Q 𝒩 St r S \ X) ≤
      ENNReal.ofReal (2 * Real.exp (H.u - c * H.u ^ (3 / 2 : ℝ))) := by
    intro S
    obtain ⟨N, E, Z, k, α, R, hN, hsub, hk, hR, hkR, hE⟩ := hS S
    calc gridMeasure Q.P (lateEvent A₀ a K H b Q 𝒩 St r S \ X)
        ≤ gridMeasure Q.P (⋃ i, E i) := measure_mono hsub
      _ ≤ ∑ i, gridMeasure Q.P (E i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin N, 2 * ENNReal.ofReal (Real.exp (-(c * k * R))) :=
          Finset.sum_le_sum fun i _ => section_bound hD hR hk (hE i).1 (hE i).2
      _ = ENNReal.ofReal (N * (2 * Real.exp (-(c * k * R)))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
            ENNReal.ofReal_mul (by norm_num)]
          norm_num
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : Real.exp (-(c * k * R)) ≤ Real.exp (-(c * H.u ^ (3 / 2 : ℝ))) :=
            Real.exp_le_exp.2 (by nlinarith)
          calc (N : ℝ) * (2 * Real.exp (-(c * k * R)))
              ≤ Real.exp H.u * (2 * Real.exp (-(c * H.u ^ (3 / 2 : ℝ)))) := by gcongr
            _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  -- the family of components
  let 𝒮 : Set (Finset (TileIndex kt kt)) :=
    {S | S.Nonempty ∧ treeCost S ≤ forestRate A₀ * H.T / 4}
  have hfin : 𝒮.Finite := Set.toFinite _
  set B := Q.Reach K H r ∩ {ω | Q.LeftRec K H r ω} ∩ St ∩ (⋂ r, 𝒩 r) ∩
    Q.Forest K H 𝒩 a b (forestRate A₀) with hB
  have hsub : B ∩ {ω | ¬ Q.LateRec K H r ω} ⊆
      (B ∩ X) ∪ ⋃ S ∈ hfin.toFinset, lateEvent A₀ a K H b Q 𝒩 St r S \ X := by
    rintro ω ⟨h1, h4⟩
    by_cases hx : ω ∈ X
    · exact Or.inl ⟨h1, hx⟩
    have h4' : ¬ ∀ S, Q.Tested K H r S ω → ω ∉ Q.Fail K H r S := h4
    push Not at h4'
    obtain ⟨S, hS1, hS2⟩ := h4'
    refine Or.inr (Set.mem_iUnion₂.2 ⟨S, hfin.mem_toFinset.2 ⟨?_, ?_⟩, ⟨h1, hS1, hS2⟩, hx⟩)
    · exact partsIn_nonempty hS1.1
    · refine (h1.2 r S (by omega) hr' ⟨?_, fun m _ hm =>
        ⟨fun j hj => h1.1.1.1.1 j (by omega), Set.mem_iInter.1 h1.1.2 m⟩⟩).tree
      have h5 := hS1.1
      rw [Q.out_eq_alive] at h5
      exact h5
  have hnum : (hfin.toFinset.card : ℝ) ≤ Real.exp (CF * H.T) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hfam kt kt H.T hT hcard
  have hsum : gridMeasure Q.P (⋃ S ∈ hfin.toFinset, lateEvent A₀ a K H b Q 𝒩 St r S \ X) ≤
      2 * failUnit A₀ H := by
    calc _ ≤ ∑ S ∈ hfin.toFinset, gridMeasure Q.P (lateEvent A₀ a K H b Q 𝒩 St r S \ X) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _S ∈ hfin.toFinset, ENNReal.ofReal (2 * Real.exp (H.u - c * H.u ^ (3 / 2 : ℝ))) :=
          Finset.sum_le_sum fun S _ => hone S
      _ = ENNReal.ofReal (hfin.toFinset.card * (2 * Real.exp (H.u - c * H.u ^ (3 / 2 : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (2 * Real.exp (-((A₀ + 5) * H.T))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := habs H.u hu
          have h2 : CF * H.T + (H.u - c * H.u ^ (3 / 2 : ℝ)) ≤ -((A₀ + 5) * H.T) := by
            nlinarith [mul_le_mul_of_nonneg_left hTu hCF,
              mul_le_mul_of_nonneg_left hTu (by linarith : (0 : ℝ) ≤ A₀ + 5)]
          calc (hfin.toFinset.card : ℝ) * (2 * Real.exp (H.u - c * H.u ^ (3 / 2 : ℝ)))
              ≤ Real.exp (CF * H.T) * (2 * Real.exp (H.u - c * H.u ^ (3 / 2 : ℝ))) := by gcongr
            _ = 2 * Real.exp (CF * H.T + (H.u - c * H.u ^ (3 / 2 : ℝ))) := by
                rw [Real.exp_add]; ring
            _ ≤ _ := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), failUnit]; norm_num
  calc _ ≤ gridMeasure Q.P (B ∩ X) + gridMeasure Q.P
          (⋃ S ∈ hfin.toFinset, lateEvent A₀ a K H b Q 𝒩 St r S \ X) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ failUnit A₀ H + 2 * failUnit A₀ H := add_le_add hX hsum
    _ = 3 * failUnit A₀ H := by ring

end AndersonEdge
