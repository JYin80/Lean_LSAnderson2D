module

public import AndersonEdge.Assembly.Frame
public import AndersonEdge.Lower.CenteredWitness
public import AndersonEdge.Removal.Masked

/-!
# The gates of the lower and the upper bound

One statement for each gate, in the form in which §43 [sec:joint] and §59.3 read it, and one step of
the schedule from the gates.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- A statement on the paths of one power `A₀` and one rate `a` of the charges. -/
abbrev PathClaim : Type 1 :=
  ∀ (_A₀ _a : ℝ) (_K : StageConst) (_H : HostPar) (_b _η : ℝ) {l kt n : ℕ} [NeZero l] [NeZero kt]
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)], AsmPath l kt n Ωs → Prop

/-- The full prefix of a gate on the path: the constants up to the legs in the order of `LegsFrame`,
then the constants of `AfterLegs`. -/
def GateStmt (S : PathClaim) : Prop :=
  ∀ A₀ J : ℝ, LegsFrame A₀ J fun a κ 𝒞 w D up R CG y =>
    AfterLegs A₀ J κ 𝒞 w a D up R CG y fun _ => S A₀ a

/-- Two gates hold with common constants. -/
theorem GateStmt.and {S S' : PathClaim} (h : GateStmt S) (h' : GateStmt S') :
    GateStmt (@fun A₀ a K H b η _ _ _ _ _ _ _ Q => S A₀ a K H b η Q ∧ S' A₀ a K H b η Q) :=
  fun A₀ J => ((h A₀ J).and (h' A₀ J)).imp fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.1.and h.2

/-- A statement after the legs implies another one if the implication holds on every path on a host
with `c_* ≤ 1` and `u` large; the threshold may depend on the legs and on the rate `b`. -/
theorem AfterLegs.imp {A₀ J κ a D CG : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {y : ℕ → LegCore}
    {S S' : ∀ (_x : ℕ → LegPar) (_K : StageConst) (_H : HostPar) (_b _η : ℝ) {l kt n : ℕ} [NeZero
      l] [NeZero kt]
      {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)], AsmPath l kt n Ωs → Prop}
    (h : AfterLegs A₀ J κ 𝒞 w a D up R CG y S)
    (hS : ∀ x : ℕ → LegPar, LegsFit up R J D y 1 x → ∀ b : ℝ, 0 < b → ∃ u₁ : ℝ, ∀ (θ Cb : ℝ)
      (𝒲 : ListRule) (cV CL : ℝ) (C4 : ℕ → ℝ)
      (H : HostPar) (η cs : ℝ) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (ε N0 AF : ℝ), u₁ ≤ H.u → 1 ≤ H.T →
      H.T ≤ H.u → 0 < cs → HostParams cs J 1 H.u H.T H.M H.d l →
      Q.Ok (stageOf w x CG θ Cb 𝒲 cV CL C4) H A₀ κ 𝒞 a ε N0 AF D →
      S x (stageOf w x CG θ Cb 𝒲 cV CL C4) H b η Q →
      S' x (stageOf w x CG θ Cb 𝒲 cV CL C4) H b η Q) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y S' := by
  obtain ⟨p₂, q₂, h⟩ := h
  refine ⟨p₂, q₂, fun θ h2 h3 => ?_⟩
  obtain ⟨p₃, h⟩ := h θ h2 h3
  refine ⟨p₃, fun Cb h4 => ?_⟩
  obtain ⟨t₀, s₀, h⟩ := h Cb h4
  refine ⟨min t₀ 1, lt_min s₀ one_pos, fun x hx => ?_⟩
  obtain ⟨𝒲₀, w₀, h⟩ := h x (hx.mono (min_le_left _ _))
  refine ⟨𝒲₀, w₀, fun 𝒲 w₁ w₂ cV hcV => ?_⟩
  obtain ⟨p₄, r₄, g, h⟩ := h 𝒲 w₁ w₂ cV hcV
  refine ⟨p₄, r₄, g, fun CL C4 h5 h6 h7 => ?_⟩
  obtain ⟨p₅, q₅, h⟩ := h CL C4 h5 h6 h7
  refine ⟨p₅, q₅, fun b h8 h9 => ?_⟩
  obtain ⟨u₁, hu₁⟩ := hS x (hx.mono (min_le_right _ _)) b h8
  obtain ⟨p₆, q₆, h⟩ := h b h8 h9
  refine ⟨p₆, q₆, fun ε h10 h11 => ?_⟩
  obtain ⟨c₀, q₈, h⟩ := h ε h10 h11
  refine ⟨min c₀ 1, lt_min q₈ one_pos, fun cs h14 h15 => ?_⟩
  obtain ⟨r₆, h⟩ := h cs h14 (h15.trans (min_le_left _ _))
  refine ⟨r₆, fun AF h12 => ?_⟩
  obtain ⟨p₇, h⟩ := h AF h12
  refine ⟨p₇, fun N0 h13 η hη => ?_⟩
  obtain ⟨p₉, r₉, q₉, h⟩ := h N0 h13 η hη
  refine ⟨min p₉ 1, max r₉ (max u₁ (1 / cs)), lt_min q₉ one_pos,
    fun H l kt n _ _ Ωs _ Q hu hH hQ => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨g₁, g₂, g₃⟩ := hu
  have h16 : 0 < H.u := (one_div_pos.2 h14).trans_le g₃
  have h17 : 1 ≤ H.T := by
    rw [hH.time]; rwa [div_le_iff₀ h14, mul_comm] at g₃
  have h18 : H.T ≤ H.u := by
    rw [hH.time]
    exact mul_le_of_le_one_left h16.le (h15.trans (min_le_right _ _))
  exact hu₁ θ Cb 𝒲 cV CL C4 H η cs l kt n Ωs Q ε N0 AF g₂ h17 h18 h14
    { hH with gap_le := hH.gap_le.trans (min_le_right _ _),
              side := hH.side.trans (min_le_right _ _) } hQ
    (h H l kt n Ωs Q g₁ { hH with gap_le := hH.gap_le.trans (min_le_left _ _),
                                  side := hH.side.trans (min_le_left _ _) } hQ)

/-- A gate implies another one if the implication holds on every path with `T ≤ u` and `u` large. -/
theorem GateStmt.imp {S S' : PathClaim} (h : GateStmt S)
    (hS : ∀ A₀ a : ℝ, 10 ≤ A₀ → 0 < a → ∀ κ > (0 : ℝ), ∀ 𝒞 : SiteFam, ∀ b > (0 : ℝ), ∃ u₁ : ℝ,
      ∀ (K : StageConst) (H : HostPar) (η : ℝ) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n +
        1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (ε N0 AF D : ℝ), u₁ ≤ H.u → 1 ≤ H.T →
      H.T ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → S A₀ a K H b η Q → S' A₀ a K H b η Q) :
    GateStmt S' := by
  intro A₀ J
  refine (h A₀ J).imp fun hA a κ 𝒞 w D up R CG y ha hκ h => h.imp ?_
  intro x _ b hb
  obtain ⟨u₁, hu₁⟩ := hS A₀ a hA ha κ hκ 𝒞 b hb
  exact ⟨u₁, fun θ Cb 𝒲 cV CL C4 H η cs l kt n _ _ Ωs _ Q ε N0 AF h1 h2 h3 _ _ h4 =>
    hu₁ _ H η l kt n Ωs Q ε N0 AF D h1 h2 h3 h4⟩

section Claims

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The unit of failure `e^{−(A₀+5)T}` of the frame. -/
def failUnit (A₀ : ℝ) (H : HostPar) : ENNReal := ENNReal.ofReal (Real.exp (-((A₀ + 5) * H.T)))

/-- The estimates of the leg from the stage `m` at its end, before the change there, hold on the
path: §34.1 [sub:response-1] between two nodes. -/
def LegClaim : PathClaim := @fun A₀ _ K H _ _ _ _ _ _ _ _ _ Q =>
  ∀ m ≤ lastLevel, gridMeasure Q.P (Q.Reach K H m ∩ {ω | ¬ Q.LeftState K H m ω}) ≤ failUnit A₀ H

/-- **The change at `i`**, §35 [sec:compress]: from the left limit at `i` to the start of the next
leg. -/
def ChangeClaim : PathClaim := @fun A₀ _ K H _ _ _ _ _ _ _ _ _ Q =>
  gridMeasure Q.P (Q.Reach K H 0 ∩ {ω | Q.LeftState K H 0 ω ∧ ¬ Q.StartRec K H 1 ω}) ≤
    3 * failUnit A₀ H

/-- **The restoration at a level**, §42 [sec:restoration], with (37.6) [eq:L27]: when the tested
parts have passed, the state after the return of all removed parts starts the next leg. The gap is
`1/32` before the change and `1/16` after it, the logarithm of the entries is `C(1 + θa_nT_n)`. -/
def RestoreClaim : PathClaim := @fun A₀ a K H b _ _ _ _ _ _ _ _ Q =>
  ∀ 𝒩, Q.NatEvents H A₀ 𝒩 → ∀ m, 1 ≤ m → m ≤ lastLevel → gridMeasure Q.P (Q.Reach K H m ∩
    {ω | Q.LeftRec K H m ω ∧ (numOrd < m → Q.LateRec K H m ω) ∧ ¬ Q.StartRec K H (m + 1) ω} ∩
      (⋂ r, 𝒩 r) ∩ Q.Forest K H 𝒩 a b (forestRate A₀)) ≤ 3 * failUnit A₀ H

/-- **(43.1) [eq:L43] through one node**, §43.2 [sub:joint-2], for the lists that are protected at
the stage: on the leg up to its left limit, one unit, and through the change at its end for the
lists that stay protected, two units. -/
def ListClaim : PathClaim := @fun A₀ _ K H _ _ _ _ _ _ _ _ _ Q =>
  ∀ m ≤ lastLevel,
    gridMeasure Q.P (Q.Reach K H m ∩ {ω | Q.LeftState K H m ω ∧ ¬ Q.LeftLists K H m ω}) ≤
        failUnit A₀ H ∧
      gridMeasure Q.P (Q.Reach K H m ∩ {ω | Q.LeftRec K H m ω ∧ (numOrd < m → Q.LateRec K H m ω) ∧
        Q.StartRec K H (m + 1) ω ∧ ¬ Q.ListRec K H (m + 1) ω}) ≤ 2 * failUnit A₀ H

/-- **A late test**, §§36 to 41 and 43.4 [sub:joint-4]: outside one static event no tested part
fails at a late round. The estimates at the test are those through the left limit, for the operator
with all parts that are still outstanding. -/
def LateClaim : PathClaim := @fun A₀ a K H b _ _ _ _ _ _ _ _ Q =>
  ∃ St : Set (GridSpace (Site _) _ _), gridMeasure Q.P Stᶜ ≤ 2 * failUnit A₀ H ∧
    ∀ 𝒩, Q.NatEvents H A₀ 𝒩 → ∀ r, numOrd < r → r ≤ lastLevel → gridMeasure Q.P (Q.Reach K H r ∩
      {ω | Q.LeftRec K H r ω} ∩ St ∩ (⋂ r, 𝒩 r) ∩ Q.Forest K H 𝒩 a b (forestRate A₀) ∩
        {ω | ¬ Q.LateRec K H r ω}) ≤ 3 * failUnit A₀ H

/-- One step of the schedule on a path, from the leg, the change, the restoration, the lists and the
late tests: `1 + 3 + (1 + 2) + 3 = 10` units. -/
theorem node_of_claims {A₀ a : ℝ} {K : StageConst} {H : HostPar} {b η : ℝ} (Q : AsmPath l kt n Ωs)
    (hG : LegClaim A₀ a K H b η Q) (hC : ChangeClaim A₀ a K H b η Q)
    (hR : RestoreClaim A₀ a K H b η Q) (hL : ListClaim A₀ a K H b η Q)
    (hT : LateClaim A₀ a K H b η Q) : NodeBound A₀ a K H b η Q := by
  obtain ⟨St, hSt, hT⟩ := hT
  refine ⟨St, hSt, fun 𝒩 h𝒩 m hm => ?_⟩
  set F := Q.Forest K H 𝒩 a b (forestRate A₀) with hF
  set W := ⋂ r, 𝒩 r with hW
  obtain ⟨hL1, hL2⟩ := hL m hm
  -- the classes of failures
  have key : ∀ X Z : Set (GridSpace (Site l) n Ωs), gridMeasure Q.P X ≤ 3 * failUnit A₀ H →
      gridMeasure Q.P Z ≤ 3 * failUnit A₀ H →
      Q.Reach K H m ∩ (Q.Reach K H (m + 1))ᶜ ∩ St ∩ W ∩ F ⊆
        (Q.Reach K H m ∩ {ω | ¬ Q.LeftState K H m ω}) ∪
        (Q.Reach K H m ∩ {ω | Q.LeftState K H m ω ∧ ¬ Q.LeftLists K H m ω}) ∪
        (Q.Reach K H m ∩ {ω | Q.LeftRec K H m ω ∧ (numOrd < m → Q.LateRec K H m ω) ∧
          Q.StartRec K H (m + 1) ω ∧ ¬ Q.ListRec K H (m + 1) ω}) ∪ X ∪ Z →
      gridMeasure Q.P (Q.Reach K H m ∩ (Q.Reach K H (m + 1))ᶜ ∩ St ∩ W ∩ F) ≤
        ENNReal.ofReal (10 * Real.exp (-((A₀ + 5) * H.T))) := by
    intro X Z hX hZ hsub
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _
      _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add (hG m hm) hL1)) hL2)) hX)) hZ).trans (le_of_eq ?_)))
    rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 10 = 10 by simp]
    change _ = 10 * failUnit A₀ H
    ring
  have hrec : ∀ ω, ω ∈ Q.Reach K H m → ω ∉ Q.Reach K H (m + 1) → ¬ Q.Rec K H (m + 1) ω := by
    intro ω h1 h2 h3
    refine h2 fun j hj => ?_
    rcases Nat.lt_or_ge j (m + 1) with h | h
    · exact h1 j (Nat.lt_succ_iff.1 h)
    · rwa [le_antisymm hj h]
  -- the record of the next stage from its parts
  have hmk : ∀ ω, Q.LeftRec K H m ω → (numOrd < m → Q.LateRec K H m ω) → Q.StartRec K H (m + 1) ω →
      Q.ListRec K H (m + 1) ω → Q.Rec K H (m + 1) ω := fun ω h1 h2 h3 h4 =>
    ⟨fun r hr => by rwa [← Nat.succ_injective hr], h3, h4,
      fun r hr hr' => by rw [← Nat.succ_injective hr] at hr' ⊢; exact h2 hr',
      fun h => absurd h (Nat.succ_ne_zero m)⟩
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    refine key _ ∅ hC (by simp) ?_
    rintro ω ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩
    by_cases h3 : Q.LeftState K H 0 ω
    · by_cases h4 : Q.LeftLists K H 0 ω
      · by_cases h5 : Q.StartRec K H (0 + 1) ω
        · have hno : numOrd < 0 → Q.LateRec K H 0 ω := fun h => absurd h (Nat.not_lt_zero _)
          exact Or.inl (Or.inl (Or.inr ⟨h1, ⟨h3, h4⟩, hno, h5, fun h6 =>
            hrec ω h1 h2 (hmk ω ⟨h3, h4⟩ hno h5 h6)⟩))
        · exact Or.inl (Or.inr ⟨h1, h3, h5⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h3, h4⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, h3⟩)))
  · have hZ : gridMeasure Q.P ({ω | numOrd < m} ∩ (Q.Reach K H m ∩ {ω | Q.LeftRec K H m ω} ∩ St ∩ W
      ∩
        F ∩ {ω | ¬ Q.LateRec K H m ω})) ≤ 3 * failUnit A₀ H := by
      by_cases hmo : numOrd < m
      · exact (measure_mono Set.inter_subset_right).trans (hT 𝒩 h𝒩 m hmo hm)
      · simp [hmo]
    refine key _ _ (hR 𝒩 h𝒩 m h0 hm) hZ ?_
    rintro ω ⟨⟨⟨⟨h1, h2⟩, h7⟩, h8⟩, h9⟩
    by_cases h3 : Q.LeftState K H m ω
    · by_cases h4 : Q.LeftLists K H m ω
      · by_cases h6 : numOrd < m → Q.LateRec K H m ω
        · by_cases h5 : Q.StartRec K H (m + 1) ω
          · exact Or.inl (Or.inl (Or.inr ⟨h1, ⟨h3, h4⟩, h6, h5, fun h10 =>
              hrec ω h1 h2 (hmk ω ⟨h3, h4⟩ h6 h5 h10)⟩))
          · exact Or.inl (Or.inr ⟨⟨⟨h1, ⟨h3, h4⟩, h6, h5⟩, h8⟩, h9⟩)
        · push Not at h6
          exact Or.inr ⟨h6.1, ⟨⟨⟨⟨h1, ⟨h3, h4⟩⟩, h7⟩, h8⟩, h9⟩, h6.2⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h3, h4⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, h3⟩)))

end Claims

/-- One step of the schedule from the five gates on the path. -/
theorem node_of_gates (hG : GateStmt LegClaim) (hC : GateStmt ChangeClaim)
    (hR : GateStmt RestoreClaim) (hL : GateStmt ListClaim) (hT : GateStmt LateClaim) : NodeStmt :=
  (hG.and ((hC.and hR).and (hL.and hT))).imp fun _ _ _ _ _ _ _ _ _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ Q
    _ _ _ _ _ _ _ _ h => node_of_claims Q h.1 h.2.1.1 h.2.1.2 h.2.2.1 h.2.2.2⟩

end AndersonEdge
