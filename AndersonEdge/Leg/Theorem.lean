module

public import AndersonEdge.Leg.Record
public import AndersonEdge.Leg.Clock
public import AndersonEdge.Leg.Entries
public import AndersonEdge.Leg.Gap
public import AndersonEdge.Leg.HighRows
public import AndersonEdge.Leg.LowRows
public import AndersonEdge.Leg.Rects
public import AndersonEdge.Leg.Smooth
public import AndersonEdge.Leg.Spatial
public import Anderson2D.Flow.CommOps

/-!
# Continuation on one interval

Proposition 17 [pr:continuation]: the common stop has no contact before the end of the interval, and
the conclusions on the root, the gap, the empirical error, the form, the moments, the mixed norms
and the entries. One statement for all sites and for a set of labels.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

/-- The constants of the conclusions of Proposition 17 [pr:continuation] that depend only on the low
data. -/
structure LegOut where
  /-- The lower constant of the form comparison. -/
  bf : ℝ
  /-- The upper constant of the form comparison. -/
  Bf : ℝ
  /-- The lower bound of the cell masses. -/
  mlo : ℝ
  /-- The upper bound of the cell masses. -/
  mhi : ℝ
  /-- The bounds of the low moments. -/
  K : ℕ → ℝ
  /-- The constant of (15.3) [eq:F36]. -/
  C : ℝ

/-- The ranges of the output constants of Proposition 17 [pr:continuation]. -/
structure LegOut.Holds (O : LegOut) : Prop where
  /-- `0 < b ≤ B`. -/
  form : 0 < O.bf ∧ O.bf ≤ O.Bf
  /-- `0 < m₋ ≤ m₊`. -/
  cells : 0 < O.mlo ∧ O.mlo ≤ O.mhi
  /-- The constant of (15.3) [eq:F36] is positive. -/
  entry : 0 < O.C

/-- The conclusions of Proposition 17 [pr:continuation] at the relative index `j`: `O` has the low
output constants, `k, C_h` are the high order and constant, `C_D` the constant of the errors. -/
structure LegGood {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (c : LegLow) (O : LegOut) (q : ℝ) (k : ℕ) (Ch CD : ℝ)
    (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop where
  /-- The run is alive. -/
  alive : (L.st ω j).1 = true
  /-- There is a positive root with a strict gap. -/
  root : L.pt ω j ∈ rootDomain' (L.H0 ω) L.E L.γ
  /-- `‖Q_s‖ ≤ q`. -/
  gap : OpNormLe (analyticQ (L.dat ω j).G (L.dat ω j).β) q
  /-- (15.7) [eq:analytic-short]. -/
  gap_short : OpNormLe (analyticQ (L.dat ω j).G (L.dat ω j).β)
    (Real.exp (-L.el j) * c.qin + (1 - Real.exp (-L.el j)) * q ^ 2 +
      CD * Real.sqrt (L.p / L.uSize))
  /-- The empirical error is at most `e_i + C_D√(p/u)`. -/
  emp : EmpErr (L.dat ω j) L.m₀ c.ρ₀ (L.ei + CD * Real.sqrt (L.p / L.uSize))
  /-- The form comparison on every partition with sides in `[ℓ/4, 4ℓ]`. -/
  form : ∀ Gr : Spatial.CellGrid l, Gr.Comparable (1 / 4) 4 (ellOf (L.dat ω j)) →
    FormBounds (L.dat ω j) Gr O.bf O.Bf
  /-- The cell masses on every partition with sides in `[ℓ/4, 4ℓ]`. -/
  cells : ∀ Gr : Spatial.CellGrid l, Gr.Comparable (1 / 4) 4 (ellOf (L.dat ω j)) → ∀ I,
    O.mlo ≤ Gr.cellMass (L.dat ω j).mass I ∧ Gr.cellMass (L.dat ω j).mass I ≤ O.mhi
  /-- The low moments. -/
  moments : ∀ i ∈ c.low, (L.dat ω j).J i ≤ O.K i
  /-- (15.1) [eq:F35] on every partition with sides in `[ℓ/4, 4ℓ]`. -/
  high : ∀ Gr : Spatial.CellGrid l, Gr.Comparable (1 / 4) 4 (ellOf (L.dat ω j)) →
    EntranceHigh (L.dat ω j) k Ch Gr
  /-- The global norm from `4/3` to `4`. -/
  global : GlobalNorm (L.dat ω j) Ch
  /-- (15.3) [eq:F36]. -/
  entry : ∀ x z, Real.log (2 + (‖(L.dat ω j).G x z‖ + 1 / (L.dat ω j).y x)) ≤
    O.C * (1 + L.bi + L.bs) + CD * L.dev j
  /-- (15.6) [eq:F1] with the tolerance `C_D√(p/u)`, against every earlier node. -/
  pair : ∀ i ≤ j, MassPair (L.dat ω i) (L.dat ω j) (L.t i) (L.t j) (CD * Real.sqrt (L.p / L.uSize))
  /-- The change of `log y` from the entrance. -/
  logy : ∀ x, |Real.log ((L.dat ω j).y x) - Real.log ((L.dat ω 0).y x)| ≤ CD * L.dev j

/-! ### Failure events -/

/-- `16 e^{−3p} ≤ 1` for `p ≥ 1`, in the form used for a union of failures of power `D + 3`. -/
private theorem legThm_budget {p D : ℝ} (hp : 1 ≤ p) :
    16 * Real.exp (-((D + 3) * p)) ≤ Real.exp (-(D * p)) := by
  have h1 : (16 : ℝ) ≤ Real.exp (3 * p) := by
    have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (16 : ℝ) ≤ Real.exp 3 := by
      have h4 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      rw [h4]
      calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 3
    exact h3.trans (Real.exp_le_exp.2 (by linarith))
  have e : Real.exp (-(D * p)) = Real.exp (3 * p) * Real.exp (-((D + 3) * p)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- At most sixteen conditional failures of power `D + 3` give the power `D` for an event that
they cover on `A`. -/
private theorem legThm_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p D : ℝ}
    {A bad : Set Ω} (I : List (Set Ω)) (hI : I.length ≤ 16) (hp : 1 ≤ p)
    (h : ∀ B ∈ I, CondFailP μ p A B (D + 3)) (hcov : ∀ ω ∈ A, (∀ B ∈ I, ω ∉ B) → ω ∉ bad) :
    CondFailP μ p A bad D := by
  have hsum : ∀ I : List (Set Ω), (∀ B ∈ I, CondFailP μ p A B (D + 3)) →
      μ (A ∩ {ω | ∃ B ∈ I, ω ∈ B}) ≤
        (I.length : ENNReal) * (ENNReal.ofReal (Real.exp (-((D + 3) * p))) * μ A) := by
    intro I
    induction I with
    | nil => intro _; simp
    | cons B I ih =>
      intro h
      have hsub : A ∩ {ω | ∃ B' ∈ B :: I, ω ∈ B'} ⊆ A ∩ B ∪ A ∩ {ω | ∃ B' ∈ I, ω ∈ B'} := by
        rintro ω ⟨hA, B', hB', hω⟩
        rcases List.mem_cons.1 hB' with rfl | hB'
        · exact Or.inl ⟨hA, hω⟩
        · exact Or.inr ⟨hA, B', hB', hω⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      have h1 := h B (List.mem_cons_self ..)
      have h2 := ih fun B' hB' => h B' (List.mem_cons_of_mem _ hB')
      rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact add_le_add h2 h1
  have hsub : A ∩ bad ⊆ A ∩ {ω | ∃ B ∈ I, ω ∈ B} := by
    rintro ω ⟨hA, hb⟩
    refine ⟨hA, ?_⟩
    by_contra hno
    exact hcov ω hA (fun B hB hω => hno ⟨B, hB, hω⟩) hb
  unfold CondFailP
  refine (measure_mono hsub).trans ((hsum I h).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  calc (I.length : ENNReal) * ENNReal.ofReal (Real.exp (-((D + 3) * p)))
      ≤ (16 : ENNReal) * ENNReal.ofReal (Real.exp (-((D + 3) * p))) :=
        mul_le_mul_left (by exact_mod_cast hI) _
    _ = ENNReal.ofReal (16 * Real.exp (-((D + 3) * p))) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (legThm_budget hp)

/-- One more event in a list of conditional failures. -/
private theorem legThm_cons {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p D : ℝ}
    {A B : Set Ω} {I : List (Set Ω)} (h : CondFailP μ p A B D)
    (hI : ∀ B ∈ I, CondFailP μ p A B D) : ∀ B' ∈ B :: I, CondFailP μ p A B' D :=
  List.forall_mem_cons.2 ⟨h, hI⟩

/-! ### Small sizes -/

/-- A property of the sizes `ε, A_F, N₀` holds for every small `ε`, every large `A_F` and then every
large `N₀`. This is the order in which the sizes of Proposition 17 [pr:continuation] are chosen. -/
def theorem_small (Φ : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ ε' N0' : ℝ, 0 < ε' → ε' ≤ ε →
    N0 ≤ N0' → Φ ε' AF N0'

/-- Two properties of small sizes hold together. -/
private theorem legThm_and {Φ Ψ : ℝ → ℝ → ℝ → Prop} (h : theorem_small Φ) (h' : theorem_small Ψ) :
    theorem_small fun ε AF N0 => Φ ε AF N0 ∧ Ψ ε AF N0 := by
  obtain ⟨ε₁, h1, A₁, H⟩ := h
  obtain ⟨ε₂, h2, A₂, H'⟩ := h'
  refine ⟨min ε₁ ε₂, lt_min h1 h2, max A₁ A₂, fun AF hAF => ?_⟩
  obtain ⟨N₁, H⟩ := H AF ((le_max_left _ _).trans hAF)
  obtain ⟨N₂, H'⟩ := H' AF ((le_max_right _ _).trans hAF)
  exact ⟨max N₁ N₂, fun ε N0 h0 hε hN =>
    ⟨H ε N0 h0 (hε.trans (min_le_left _ _)) ((le_max_left _ _).trans hN),
      H' ε N0 h0 (hε.trans (min_le_right _ _)) ((le_max_right _ _).trans hN)⟩⟩

/-- The sizes themselves: `ε ≤ ε₀` and `A_F ≥ a₀`. -/
private theorem legThm_sizes {ε₀ : ℝ} (h : 0 < ε₀) (a₀ : ℝ) :
    theorem_small fun ε AF _ => 0 < ε ∧ ε ≤ ε₀ ∧ a₀ ≤ AF :=
  ⟨ε₀, h, a₀, fun _ hAF => ⟨0, fun _ _ h0 hε _ => ⟨h0, hε, hAF⟩⟩⟩

section Leg

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The sizes of an interval at `ε, N₀` give the sizes at a larger `ε` and a smaller `N₀`. -/
private theorem legThm_adm_mono {c : LegLow} {ε ε' N0 N0' AF D : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF D) (hε : ε ≤ ε') (hN : N0' ≤ N0) : L.Adm c ε' N0' AF D := by
  have hu : 0 ≤ L.uSize := (one_div_pos.2 h.grid.1).le
  have hp : 0 ≤ L.p := zero_le_one.trans h.one_le_p
  have hεp := mul_le_mul_of_nonneg_right hε hp
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h.grid
  exact { h with
    grid := ⟨g1, g2, g3, hN.trans g4, g5, g6, g7, g8, g9⟩
    p_small := h.p_small.trans (mul_le_mul_of_nonneg_right hε hu)
    log_small := h.log_small.trans hεp
    bi_small := ⟨h.bi_small.1, h.bi_small.2.trans hεp⟩
    bs_small := ⟨h.bs_small.1, h.bs_small.2.trans hεp⟩
    ei_small := ⟨h.ei_small.1, h.ei_small.2.trans hε⟩ }

/-- The sizes of an interval do not depend on the failure power `D ≤ A_F + 2`. -/
private theorem legThm_adm_power {c : LegLow} {ε N0 AF D D' : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF D) (hD : D ≤ AF + 2) (hD' : D' ≤ AF + 2) : L.Adm c ε N0 AF D' :=
  { h with grid := chain_sizes h.grid h.grid.2.2.2.1 hD D' hD' }

end Leg

/-- An estimate along the interval holds for all small sizes. -/
private theorem legThm_fails {c : LegLow} {gp : GuardPar} {η D : ℝ}
    {extra : ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (_ : Leg l n Ωs) (_ : GridSpace (Site l) n Ωs → ℕ), Prop}
    {bad : ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (_ : Leg l n Ωs) (_ : GridSpace (Site l) n Ωs) (_ : ℕ), Prop}
    (h : LegFails c gp η D extra bad) :
    theorem_small fun ε AF N0 => ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (L : Leg l n Ωs) (τ : GridSpace (Site l) n Ωs → ℕ), LegRun c gp η ε N0 AF D L τ →
      extra l n Ωs L τ → CondFailP (gridMeasure P) L.p L.A
        (L.Hev ∩ {ω | ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ bad l n Ωs L ω j}) D := by
  obtain ⟨ε₁, h1, A₁, H⟩ := h
  refine ⟨ε₁, h1, A₁, fun AF hAF => ?_⟩
  obtain ⟨N₁, H⟩ := H AF hAF
  exact ⟨N₁, fun ε N0 _ hε hN l _ n Ωs _ P _ L τ hrun hex =>
    H l n Ωs P L τ { hrun with adm := legThm_adm_mono hrun.adm hε hN } hex⟩

/-! ### One state of the run -/

section State

variable {l : ℕ} [NeZero l]

/-- The facts of a state at a point of the root domain: positive masses, `h > 0`, the rows of `P`
sum to one, `D ≥ 0` is symmetric, the field is the diagonal of `G`. -/
private theorem legThm_state {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ s : ℝ} (hγ : 0 < γ) {Z : Site l → ℝ} (hp : (Z, s) ∈ rootDomain' H0 E γ) :
    (∀ a, 0 < (stateData' H0 E γ (Z, s)).mass a) ∧ 0 < (stateData' H0 E γ (Z, s)).h ∧
      (∀ a, ∑ b, (stateData' H0 E γ (Z, s)).P a b = 1) ∧
      (∀ a b, 0 ≤ (stateData' H0 E γ (Z, s)).D a b) ∧
      (∀ a b, (stateData' H0 E γ (Z, s)).D a b = (stateData' H0 E γ (Z, s)).D b a) ∧
      ∀ a, (stateData' H0 E γ (Z, s)).ν a = (stateData' H0 E γ (Z, s)).G a a := by
  obtain ⟨hherm, hreal, hm, hβ, hν, hG⟩ := commOps_root hH hγ hp
  obtain ⟨ν, q, hq⟩ := hp
  have hroot := (rootField_eq' (p := (Z, s)) hH hq hγ).2
  set d := stateData' H0 E γ (Z, s) with hd
  have hgap : AnalyticGap (analyticQ d.G d.β) q := by
    have h1 := hq.2.2.2
    rw [← hroot] at h1
    exact h1
  obtain ⟨hCT, -, -, -, -, hsum, hmass, -⟩ :=
    resp_markov hherm hreal d hm hβ hν hG ⟨hq.2.1, hq.2.2.1⟩ hgap
  refine ⟨fun a => (hmass a).1, div_pos hβ hm, hsum, fun a b => ?_, fun a b => ?_, fun a => ?_⟩
  · exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos hm (hmass a).1) (hmass b).1).le
  · have e : d.C a b = d.C b a := by
      rw [← Matrix.transpose_apply d.C b a, hCT]
    simp only [RespData.D]
    rw [e]
    ring
  · rw [hG]
    exact hν.2.1 a

/-- The bound `L(s)Λ_s` of the local tests is nonnegative at nonnegative masses. -/
private theorem legThm_bound_nonneg (S : LegStop) (hl : 0 < S.lam) (hA : 1 ≤ S.Amp) (s : ℝ)
    {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (x : Site l → ℂ) :
    0 ≤ S.sc.Lfun s * S.sc.Lam c s x := by
  have h1 : S.sc.lamOp = S.lam := by simp only [LegStop.sc]
  have h2 : S.sc.A s = S.Amp := by simp only [LegStop.sc]
  exact continuationTheoremSteps_LL_nonneg S.sc (by rw [h1]; exact hl.le) s
    (by rw [h2]; linarith) hc x

/-- The local tests carry over to a stop with the same `k, δ, A` whose bound dominates. -/
private theorem legThm_tests_of {fam : Finset (Finset (Site l))} {S S' : LegStop} {d : RespData l}
    {s C₀ θ θ' : ℝ} (hk : S'.k = S.k) (hδ : S'.δ = S.δ)
    (hb : ∀ x, θ * S.sc.Lfun s * S.sc.Lam d.mass s x ≤ θ' * S'.sc.Lfun s * S'.sc.Lam d.mass s x)
    (h : LocalTestsOn fam S.sc d s C₀ θ) : LocalTestsOn fam S'.sc d s C₀ θ' := by
  have h1 : S'.sc.orders = S.sc.orders := by simp only [LegStop.sc, hk]
  have h2 : ∀ m, S'.sc.dw m s = S.sc.dw m s := fun m => by simp only [LegStop.sc, hδ]
  intro R hR hd x hx M hM
  obtain ⟨a, b⟩ := h R hR hd x hx M hM
  refine ⟨a.trans (hb x), fun m hm => ?_⟩
  rw [h2 m]
  exact (b m (h1 ▸ hm)).trans (hb x)

/-- Half of the bound of the local tests is at most the bound. -/
private theorem legThm_tests_raise {fam : Finset (Finset (Site l))} {S : LegStop} {d : RespData l}
    {s C₀ : ℝ} (hl : 0 < S.lam) (hA : 1 ≤ S.Amp) (hc : ∀ a, 0 ≤ d.mass a)
    (h : LocalTestsOn fam S.sc d s C₀ (1 / 2)) : LocalTestsOn fam S.sc d s C₀ 1 :=
  legThm_tests_of (S' := S) rfl rfl (fun x => by
    have := legThm_bound_nonneg S hl hA s hc x
    rw [mul_assoc, mul_assoc]
    linarith) h

/-- The full tests with the factor `λ_op` are half of the tests with the factor `2λ_op`. -/
private theorem legThm_tests_double {fam : Finset (Finset (Site l))} {S S' : LegStop}
    {d : RespData l} {s C₀ : ℝ} (hk : S'.k = S.k) (hδ : S'.δ = S.δ) (hA : S'.Amp = S.Amp)
    (hl : S'.lam = 2 * S.lam) (h : LocalTestsOn fam S.sc d s C₀ 1) :
    LocalTestsOn fam S'.sc d s C₀ (1 / 2) :=
  legThm_tests_of hk hδ (fun x => by
    have h1 : S'.sc.Lfun s = 2 * S.sc.Lfun s := by
      simp only [Schedule.Lfun, LegStop.sc, hA, hl]
      ring
    have h2 : S'.sc.Lam d.mass s x = S.sc.Lam d.mass s x := by
      simp only [Schedule.Lam, LegStop.sc, hA]
    rw [h1, h2]
    exact le_of_eq (by ring)) h

end State

/-! ### The constants of the stop -/

/-- The facts on the constants of the common stop that do not depend on the failure power, §15.5
[sub:continuation-5], last paragraph: the relations with the guard, the weighted Markov bound with
the constants `η₁, η₂`, the improvement of the global norm, the entrance with the constant `C_in`,
and the estimates along the interval. `C_sh(i)` is the constant of the shells at the order `i`. -/
structure Theorem_Stop (c : LegLow) (Ck : ℝ) (S : LegStop) (η₁ η₂ Cin : ℝ) (Csh : ℕ → ℝ) :
    Prop where
  /-- The ranges of the constants. -/
  ok : S.Ok c.low
  /-- The incoming gap is below the guard. -/
  gap : c.qin < S.gp.q
  /-- `H_0 ≤ J`, `36m₊ ≤ K_V`, and `K₄₀` is at least the bound of `I₄₀` from `K_V, H_60`. -/
  caps : S.Hc 0 ≤ S.gp.J ∧ 36 * S.mhi ≤ S.gp.KV ∧
    2 ^ 40 + 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) * Real.sqrt (S.gp.KV * S.Hc 60) ≤ S.gp.K40
  /-- `0 < C_sh(i)`, and the constant of the stop is at least `C_sh(i)` on the list. -/
  csh : (∀ i, 0 < Csh i) ∧ ∀ i ∈ c.low, Csh i ≤ S.Csh
  /-- The high moment at the entrance: `δ^{4k}J ≤ 10⁻¹²` if `J ≤ C_k`. -/
  high_start : ∀ J : ℝ, J ≤ Ck → S.δ ^ (4 * S.k) * J ≤ 10 ^ (-12 : ℤ)
  /-- The weighted Markov bound from the shells at the order `2k` and the tail bounds. -/
  eta : ∀ (l : ℕ) [NeZero l] (d : RespData l) (s : ℝ), (∀ a, 0 < d.mass a) →
    (∀ a, ∑ b, d.P a b = 1) → (∀ a b, d.D a b = d.D b a) →
    Shell d (Csh (2 * S.k)) (2 * S.k) (4 / S.δ ^ (4 * S.k)) →
    (∀ w ∈ S.W, FarCut d w (S.Rst w)) → EtaBound S.sc d s (fun _ => η₁) ∧
      EtaBound S.sc d s fun _ => η₂
  /-- The local tests improve the global bound `A²` to `A²/2`. -/
  half : ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (cut : Finset ℕ) (G : Spatial.CellGrid l), RealSym H0 → 0 < γ →
    p ∈ rootDomain' H0 E γ → G.Comparable (1 / 2) 2 (ellOf (stateData' H0 E γ p)) →
    (∀ I, cellSet G I ∈ cutRects (l := l) cut) →
    LocalTestsOn (cutRects cut) S.sc (stateData' H0 E γ p) p.2 S.C₀ 1 →
    GlobalNorm (stateData' H0 E γ p) (S.Amp ^ 2) →
    GlobalNorm (stateData' H0 E γ p) (S.Amp ^ 2 / 2)
  /-- The consequences of (15.1) [eq:F35] at the entrance. -/
  start : ∀ (l : ℕ) [NeZero l] (d : RespData l) (s : ℝ) (cut : Finset ℕ)
    (G G' : Spatial.CellGrid l), 0 < d.h → (∀ a, 0 < d.mass a) →
    G.Comparable c.κm c.κp (ellOf d) → G'.Comparable (1 / 2) 2 (ellOf d) →
    EntranceHigh d S.k Ck G → InitCells S.sc d s G' Cin ∧ GlobalNorm d (S.Amp ^ 2) ∧
      LocalTestsOn (cutRects cut) S.sc d s S.C₀ (1 / 2)
  /-- The cell masses. -/
  cells : ∀ D : ℝ, 0 < D → LegFails c S.gp S.η₀ D (fun _ _ _ _ _ _ _ => True)
    fun l _ _ _ _ L ω j => ¬ ∀ Gr : Spatial.CellGrid l,
      Gr.Comparable (1 / 4) 4 (ellOf (L.dat ω j)) → ∀ I,
        S.mlo ≤ Gr.cellMass (L.dat ω j).mass I ∧ Gr.cellMass (L.dat ω j).mass I ≤ S.mhi
  /-- The shells at every order. -/
  shell : ∀ D : ℝ, 0 < D → LegFails c S.gp S.η₀ D (fun _ _ _ _ _ _ _ => True)
    fun _ _ _ _ _ L ω j =>
      ¬ ∀ (i : ℕ) (K : ℝ), 0 < K → (L.dat ω j).J i ≤ K → Shell (L.dat ω j) (Csh i) i K
  /-- The compactness and the tail bounds at the accuracies of the stop. -/
  compact : ∀ D : ℝ, 0 < D → LegFails c S.gp S.η₀ D (fun _ _ _ _ _ _ _ => True)
    fun _ _ _ _ _ L ω j =>
      j ≤ L.nT ∧ ¬ ∀ w ∈ S.W, Compact (L.dat ω j) (L.Gs j) (1 / 24) S.Cε w (S.Rst w)
  /-- The low rows. -/
  low : ∀ D : ℝ, 0 < D → LegFails c S.gp S.η₀ D (fun _ _ _ _ _ L τ => L.Before c S τ)
    fun _ _ _ _ _ L ω j => ∃ i ∈ c.low, 3 / 4 * S.Hc i < (L.dat ω j).J i
  /-- The high rows. -/
  high : ∀ D : ℝ, 0 < D → LegFails c S.gp S.η₀ D
    (fun _ _ _ _ _ L τ => L.Before c S τ ∧ L.Cmp {2 * S.k} τ ∧
      ∀ ω ∈ L.A, S.δ ^ (4 * S.k) * (L.dat ω 0).J (2 * S.k) ≤ 10 ^ (-12 : ℤ))
    fun _ _ _ _ _ L ω j => L.EtaBefore S η₂ ω j ∧
      3 < S.δ ^ (4 * S.k) * (L.dat ω j).J (2 * S.k)
  /-- The local tests on the admitted rectangles. -/
  rects : ∀ D : ℝ, 0 < D → LegFails c S.gp S.η₀ D
    (fun _ _ _ _ _ L τ => L.Before c S τ ∧ ∀ ω ∈ L.A,
      S.δ ^ (4 * S.k) * (L.dat ω 0).J (2 * S.k) ≤ 10 ^ (-12 : ℤ) ∧
        InitCells S.sc (L.dat ω 0) (L.t 0) (L.Gs 0) Cin)
    fun _ _ _ _ _ L ω j => (L.EtaBefore S η₁ ω j ∧ (L.st ω j).2 ∈ L.guard ω (L.k₀ + j) ∧
        (L.dat ω j).J 60 ≤ S.Hc 60 ∧ S.δ ^ (4 * S.k) * (L.dat ω j).J (2 * S.k) ≤ 4 ∧
        ∀ i' ≤ j, ∀ i ≤ i', L.t i' - L.t i ≤ S.D₁ →
          WindowComp S.sc (L.dat ω i) (L.dat ω i') (L.t i) (L.t i')) ∧
      ¬ LocalTestsOn (cutRects L.cut) S.sc (L.dat ω j) (L.t j) S.C₀ (1 / 2)

/-- `δ^{4k}J ≤ 10⁻¹²` for `J ≤ C_k` and `δ ≤ 10⁻¹³/max(1, C_k)`, `δ ≤ 1`. -/
private theorem legThm_delta {δ Ck J : ℝ} {k : ℕ} (hδ : 0 < δ) (h1 : δ ≤ 1) (hk : 1 ≤ k)
    (h : δ ≤ 10 ^ (-13 : ℤ) / max 1 Ck) (hJ : J ≤ Ck) :
    δ ^ (4 * k) * J ≤ 10 ^ (-12 : ℤ) := by
  have hm : 0 < max 1 Ck := lt_max_of_lt_left one_pos
  have h2 : δ ^ (4 * k) ≤ δ := pow_le_of_le_one hδ.le h1 (by omega)
  calc δ ^ (4 * k) * J ≤ δ ^ (4 * k) * max 1 Ck :=
        mul_le_mul_of_nonneg_left (hJ.trans (le_max_right _ _)) (pow_nonneg hδ.le _)
    _ ≤ δ * max 1 Ck := mul_le_mul_of_nonneg_right h2 hm.le
    _ ≤ 10 ^ (-13 : ℤ) := (le_div_iff₀ hm).1 h
    _ ≤ _ := by norm_num

/-- The improved constant of the global norm at `ε₀ = 1/64` is at most `1/2` if
`λ_op ≤ 1/(4C(1 + Z))`. -/
private theorem legThm_half {C Z lam : ℝ} (hC : 0 < C) (hZ : 0 ≤ Z)
    (h : lam ≤ 1 / (4 * C * (1 + Z))) :
    (1 / 64 : ℝ) ^ (1 / 3 : ℝ) + C * lam * (1 + Z) ≤ 1 / 2 := by
  have h1 : (1 / 64 : ℝ) ^ (1 / 3 : ℝ) = 1 / 4 := by
    rw [show (1 / 64 : ℝ) = (1 / 4) ^ ((3 : ℕ) : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : 0 < 4 * C * (1 + Z) := by positivity
  have h3 := (le_div_iff₀ h2).1 h
  rw [h1]
  nlinarith

/-- §15.5 [sub:continuation-5], last paragraph: the order of the choices of the constants of the
stop. The ceilings of the low moments come first, then the high order `k`, then, from the high
input `C_k`, the accuracies, `δ`, `λ_op`, `D₁` and the amplitude. -/
private theorem legThm_stop (c : LegLow) (hc : c.Ok) (q : ℝ) (hq : c.qin < q ∧ q < 1) :
    ∃ Klow : ℕ → ℝ, ∀ kmin : ℕ, ∃ k : ℕ, kmin ≤ k ∧ 600 ≤ k ∧ (∀ j ∈ c.low, j < k) ∧ ∀ Ck : ℝ,
    ∃ (S : LegStop) (η₁ η₂ Cin : ℝ) (Csh : ℕ → ℝ), S.gp.q = q ∧ S.k = k ∧
      (∀ j ∈ c.low, S.Hc j ≤ Klow j) ∧ Theorem_Stop c Ck S η₁ η₂ Cin Csh := by
  have hq0 : 0 < q := hc.gap.1.trans_lt hq.1
  have hη : (0 : ℝ) < 1 / 8 ∧ (1 / 8 : ℝ) ≤ 1 / 8 := ⟨by norm_num, le_rfl⟩
  obtain ⟨mlo, mhi, hmlo, hmhi, hcells⟩ := leg_cells c hc
  obtain ⟨Csh, hCsh, hshell⟩ := leg_shell c hc
  obtain ⟨Cε, Rst, hCε, hRst, hcompact⟩ := leg_compact c hc
  obtain ⟨Cs, hCs0, hCs⟩ : ∃ Cs : ℝ, 0 < Cs ∧ ∀ i ∈ c.low, Csh i ≤ Cs :=
    ⟨∑ i ∈ c.low, Csh i, Finset.sum_pos (fun i _ => hCsh i) ⟨0, hc.orders.1⟩,
      fun i hi => Finset.single_le_sum (fun i _ => (hCsh i).le) hi⟩
  obtain ⟨Hc, Wl, hHc, hWl, hlow⟩ := leg_low_rows c hc Cs Cε Rst ⟨hCs0, hCε, hRst⟩
  obtain ⟨J, hJ1, hJ⟩ : ∃ J : ℝ, 1 ≤ J ∧ Hc 0 ≤ J := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨KV, hKV1, hKV⟩ : ∃ KV : ℝ, 1 ≤ KV ∧ 36 * mhi ≤ KV :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K40, hK40⟩ : ∃ K40 : ℝ,
    2 ^ 40 + 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) * Real.sqrt (KV * Hc 60) ≤ K40 := ⟨_, le_rfl⟩
  obtain ⟨k₀, hk₀, hrects⟩ := leg_rects c hc q J (Hc 60) KV K40 (KV * 6 ^ 2) 6 ⟨hq0, hq.2⟩ hJ1
    (by linarith) le_rfl (by norm_num)
  refine ⟨Hc, fun kmin => ⟨max kmin (max k₀ (c.low.sup id + 1)), le_max_left _ _,
    hk₀.trans ((le_max_left _ _).trans (le_max_right _ _)), fun j hj => ?_, fun Ck => ?_⟩⟩
  · have h1 : j ≤ c.low.sup id := Finset.le_sup (f := id) hj
    have h2 : c.low.sup id + 1 ≤ max kmin (max k₀ (c.low.sup id + 1)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    omega
  have hkk₀ : k₀ ≤ max kmin (max k₀ (c.low.sup id + 1)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hkl : ∀ j ∈ c.low, j < max kmin (max k₀ (c.low.sup id + 1)) := fun j hj => by
    have h1 : j ≤ c.low.sup id := Finset.le_sup (f := id) hj
    have h2 : c.low.sup id + 1 ≤ max kmin (max k₀ (c.low.sup id + 1)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    omega
  generalize max kmin (max k₀ (c.low.sup id + 1)) = k at hkk₀ hkl ⊢
  have hk : 600 ≤ k := hk₀.trans hkk₀
  obtain ⟨η₁, hη₁, hrects⟩ := hrects k hkk₀
  obtain ⟨η₂, hη₂, hhigh⟩ := leg_high_rows c hc q J (Hc 60) KV K40 ⟨hq0, hq.2⟩ hJ1 k hk
  obtain ⟨w, hw, heta⟩ := high_eta k (by omega) hη₁ (hCsh (2 * k))
  obtain ⟨δ₀, hδ₀, heta⟩ := heta (Rst w)
  obtain ⟨w', hw', heta'⟩ := high_eta k (by omega) hη₂ (hCsh (2 * k))
  obtain ⟨δ₁, hδ₁, heta'⟩ := heta' (Rst w')
  obtain ⟨δ, hδ, hδ1, hδδ, hδδ', hδC⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ δ₀ ∧
      δ ≤ δ₁ ∧ δ ≤ 10 ^ (-13 : ℤ) / max 1 Ck :=
    ⟨min (min 1 δ₀) (min δ₁ (10 ^ (-13 : ℤ) / max 1 Ck)),
      lt_min (lt_min one_pos hδ₀)
        (lt_min hδ₁ (div_pos (by norm_num) (lt_max_of_lt_left one_pos))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨Cg, hCg, hglob⟩ := smooth_global δ k hk hδ
  have hZ : (0 : ℝ) ≤ (1 / 64 : ℝ) ^ (-dExp / 3) := Real.rpow_nonneg (by norm_num) _
  obtain ⟨lam, hl0, hl1, hl⟩ : ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      lam ≤ 1 / (4 * Cg * (1 + (1 / 64 : ℝ) ^ (-dExp / 3))) :=
    ⟨min 1 (1 / (4 * Cg * (1 + (1 / 64 : ℝ) ^ (-dExp / 3)))),
      lt_min one_pos (one_div_pos.2 (by positivity)), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨D₁, A₁, hD₁, hrects⟩ := hrects δ lam hδ hl0 hl1
  obtain ⟨A₂, hhigh⟩ := hhigh δ lam hδ hl0 hl1
  obtain ⟨A₃, hlow⟩ := hlow q J KV K40 δ lam k hq0 hq.2 hJ1 hk hδ hl0 hl1
  obtain ⟨Cin, As, -, hstart⟩ := smooth_start c.κm c.κp 6 hc.part k hk δ lam Ck hδ hl0
  obtain ⟨Ai, hrects⟩ := hrects Cin
  obtain ⟨Amp, a0, a1, a2, a3, a4, a5⟩ : ∃ Amp : ℝ, 1 ≤ Amp ∧ A₁ ≤ Amp ∧ A₂ ≤ Amp ∧ A₃ ≤ Amp ∧
      As ≤ Amp ∧ Ai ≤ Amp :=
    ⟨max 1 (max A₁ (max A₂ (max A₃ (max As Ai)))), by simp, by simp, by simp, by simp, by simp,
      by simp⟩
  obtain ⟨S, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ : ∃ S : LegStop,
      S.gp = ⟨q, J, Amp, KV, K40⟩ ∧ S.k = k ∧ S.δ = δ ∧ S.lam = lam ∧ S.Amp = Amp ∧ S.C₀ = 6 ∧
        S.η₀ = 1 / 8 ∧ S.D₁ = D₁ ∧ S.mlo = mlo ∧ S.mhi = mhi ∧ S.Hc = Hc ∧ S.Csh = Cs ∧
        S.Cε = Cε ∧ S.Rst = Rst ∧ S.W = insert w (insert w' Wl) :=
    ⟨⟨⟨q, J, Amp, KV, K40⟩, k, δ, lam, Amp, 6, 1 / 8, D₁, mlo, mhi, Hc, Cs, Cε, Rst,
      insert w (insert w' Wl)⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
  subst e2 e3 e4 e5 e8 e9 e10 e11 e12 e13 e14
  have g1 : S.gp.q = q := by rw [e1]
  have g2 : S.gp.J = J := by rw [e1]
  have g3 : S.gp.Ac = S.Amp := by rw [e1]
  have g4 : S.gp.KV = KV := by rw [e1]
  have g5 : S.gp.K40 = K40 := by rw [e1]
  have hgp : 0 < S.gp.q ∧ S.gp.q < 1 ∧ 1 ≤ S.gp.J ∧ 1 ≤ S.gp.Ac := by
    rw [g1, g2, g3]
    exact ⟨hq0, hq.2, hJ1, a0⟩
  have hη' : 0 < S.η₀ ∧ S.η₀ ≤ 1 / 8 := by
    rw [e7]
    exact hη
  have hW : ∀ v ∈ S.W, 0 < v := by
    rw [e15]
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hw
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hw'
      · exact hWl v hv
  have hok : S.Ok c.low :=
    { guard := hgp
      order := ⟨hk, hkl⟩
      weight := ⟨hδ, hl0, hl1⟩
      amp := ⟨a0, g3.symm⟩
      diam := by rw [e6]; norm_num
      window := ⟨hη'.1, hη'.2, hD₁⟩
      cells := ⟨hmlo, hmhi⟩
      ceil := fun j hj => (hHc j hj).1
      tails := ⟨hCs0, hCε, hRst, hW⟩ }
  have hwW : w ∈ S.W := by
    rw [e15]
    exact Finset.mem_insert_self _ _
  have hwW' : w' ∈ S.W := by
    rw [e15]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hWl' : Wl ⊆ S.W := by
    rw [e15]
    exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have egp : S.gp = ⟨q, J, S.Amp, KV, K40⟩ := e1
  refine ⟨S, η₁, η₂, Cin, Csh, g1, rfl, fun _ _ => le_rfl, ?_⟩
  exact
    { ok := hok
      gap := by rw [g1]; exact hq.1
      caps := by rw [g2, g4, g5]; exact ⟨hJ, hKV, hK40⟩
      csh := ⟨hCsh, hCs⟩
      high_start := fun J' hJ' => legThm_delta hδ hδ1 (by omega) hδC hJ'
      eta := fun l _ d s hm hP hD hsh hfar =>
        ⟨heta S rfl hδ hδδ l d s hm hP hD hsh (hfar w hwW),
          heta' S rfl hδ hδδ' l d s hm hP hD hsh (hfar w' hwW')⟩
      half := fun l _ H0 E γ p cut G hH hγ hp hG hR hT hN => by
        have h1 := hglob l H0 E γ p S cut G S.C₀ (1 / 64) hH hγ hp rfl rfl hl0 a0 hok.diam.le
          (by norm_num) (by norm_num) hG hR hT hN
        have h2 := legThm_half hCg hZ hl
        have hm := (legThm_state hH hγ (Z := p.1) (s := p.2) hp).1
        refine continuationTheoremSteps_globalNorm_mono h1 ?_ fun a => (hm a).le
        nlinarith [sq_nonneg S.Amp]
      start := fun l _ d s cut G G' hh hm hG hG' hE => by
        rw [e6]
        exact hstart l S d s cut G G' rfl rfl rfl a4 hh hm hG hG' hE
      cells := fun D hD => hcells S.gp hgp S.η₀ D hη' hD
      shell := fun D hD => hshell S.gp hgp S.η₀ D hη' hD
      compact := fun D hD => hcompact S.gp hgp S.η₀ D S.W hη' hD hW
      low := fun D hD => hlow S hok egp ⟨rfl, rfl, rfl⟩ a3 ⟨rfl, rfl, rfl, rfl, hWl'⟩ D hD
      high := fun D hD => hhigh S hok egp ⟨rfl, rfl, rfl⟩ a2 le_rfl D hD
      rects := fun D hD => by
        have h1 := hrects S hok egp ⟨rfl, rfl, rfl⟩ ⟨e6, rfl, le_rfl⟩ ⟨a1, a5⟩ D hD
        rw [← e6] at h1
        exact h1 }

/-! ### The tests at one node -/

section Node

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {L : Leg l n Ωs} {c : LegLow} {ε N0 AF D : ℝ}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The times of the nodes are nonnegative. -/
private theorem legThm_time_nonneg (L : Leg l n Ωs) (j : ℕ) : 0 ≤ L.t j := by
  have h1 := L.g.strictMono.monotone (Fin.zero_le ⟨min (L.k₀ + j) n, by omega⟩)
  rwa [L.g.time_zero] at h1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The comparison with labels for a list of orders gives it for a smaller list. -/
private theorem legThm_cmp_mono {L : Leg l n Ωs} {O O' : Finset ℕ}
    {τ : GridSpace (Site l) n Ωs → ℕ} (hO : O ⊆ O') (h : L.Cmp O' τ) : L.Cmp O τ :=
  fun ω hω j hj ha hr =>
    have h1 := h ω hω j hj ha hr
    ⟨h1.logy, fun i hi => h1.row i (hO hi), h1.entry⟩

/-- The facts of the state at a node with a root, and its size `ℓ = ue^{t/2}`. -/
private theorem legThm_node_state (hadm : L.Adm c ε N0 AF D) {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (hr : L.pt ω j ∈ rootDomain' (L.H0 ω) L.E L.γ) :
    (∀ a, 0 < (L.dat ω j).mass a) ∧ 0 < (L.dat ω j).h ∧
      (∀ a, ∑ b, (L.dat ω j).P a b = 1) ∧ (∀ a b, 0 ≤ (L.dat ω j).D a b) ∧
      (∀ a b, (L.dat ω j).D a b = (L.dat ω j).D b a) ∧
      (∀ a, (L.dat ω j).ν a = (L.dat ω j).G a a) ∧
      ellOf (L.dat ω j) = Spatial.ellAt L.uSize (L.t j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := legThm_state (hadm.base.2 ω) hadm.grid.1 hr
  exact ⟨h1, h2, h3, h4, h5, h6, Spatial.empiricalLineRun_ellOf (L.H0 ω) L.E hadm.grid.1 (L.pt ω j)⟩

/-- `p/u ≤ ε`, hence `√(p/u) ≤ √ε`. -/
private theorem legThm_ratio (hadm : L.Adm c ε N0 AF D) :
    Real.sqrt (L.p / L.uSize) ≤ Real.sqrt ε :=
  Real.sqrt_le_sqrt ((div_le_iff₀ (one_div_pos.2 hadm.grid.1)).2 hadm.p_small)

/-- `4 ≤ L` if `ε ≤ 1/4`. -/
private theorem legThm_side (hadm : L.Adm c ε N0 AF D) (h0 : 0 < ε) (hε : ε ≤ 1 / 4) :
    (4 : ℝ) ≤ l := by
  obtain ⟨h1, -, h2⟩ := Leg.sizes h0 L hadm
  have h3 : (4 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ h0]
    linarith
  exact h3.trans (h1.trans ((h2 0 0 le_rfl (Nat.zero_le _)).2.2.2.1.trans
    (h2 0 0 le_rfl (Nat.zero_le _)).2.2.2.2))

omit [NeZero l] in
/-- `e^{p/2} ≤ L²` for `p ≤ 1 + log L²` and `L ≥ 4`. -/
private theorem legThm_cap {p : ℝ} (hp : p ≤ pVol l) (hl : (4 : ℝ) ≤ l) :
    Real.exp (p / 2) ≤ (l : ℝ) ^ 2 := by
  have hl0 : (0 : ℝ) < l := by linarith
  have h1 : p / 2 ≤ 1 + Real.log l := by
    unfold pVol at hp
    rw [Real.log_pow] at hp
    push_cast at hp
    linarith
  calc Real.exp (p / 2) ≤ Real.exp (1 + Real.log l) := Real.exp_le_exp.2 h1
    _ = Real.exp 1 * l := by rw [Real.exp_add, Real.exp_log hl0]
    _ ≤ 4 * l := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) hl0.le
    _ ≤ _ := by nlinarith

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The run stays alive after a node inside the guard if the draw is at most the truncation. -/
private theorem legThm_alive {ω : GridSpace (Site l) n Ωs} {m : ℕ} (h : (L.st ω m).1 = true)
    (hg : (L.st ω m).2 ∈ L.guard ω (L.k₀ + m)) (hx : ∀ y, |drawAt ω (L.k₀ + m) y| ≤ L.x) :
    (L.st ω (m + 1)).1 = true := by
  have h1 : frozenSeq L.g L.γ (L.guard ω) L.x L.k₀ L.z₀ ω (m + 1) =
      (true, (L.st ω m).2 + Real.sqrt (L.g.stepVarN L.γ (L.k₀ + m)) • drawAt ω (L.k₀ + m)) :=
    ite_eq_left ⟨h, hg, hx⟩
  unfold Run.st
  rw [h1]

variable {S : LegStop} {Ck η₁ η₂ Cin : ℝ} {Csh : ℕ → ℝ}

/-- §15.5 [sub:continuation-5]: every test of the common stop holds at the node `j` if it holds
before `j` and the estimates along the interval hold up to `j`. The hypothesis `hstep` is the
bound of the change of the global norm in one step of the grid. -/
private theorem legThm_node (hc : c.Ok) (H : Theorem_Stop c Ck S η₁ η₂ Cin Csh)
    (hadm : L.Adm c ε N0 AF D)
    (h0 : 0 < ε) (hε : ε ≤ 1 / 4) (hlow : L.Low c) (hhigh : L.High S.k Ck) (hgp : L.gp = S.gp)
    {ω : GridSpace (Site l) n Ωs} (hA : ω ∈ L.A) {j : ℕ} (hj : j ≤ L.nT)
    (hbef : ∀ i < j, L.NodeOK c S ω i) (halive : (L.st ω j).1 = true)
    (hroot : ∀ i ≤ j, L.pt ω i ∈ rootDomain' (L.H0 ω) L.E L.γ)
    (hgap : OpNormLe (analyticQ (L.dat ω j).G (L.dat ω j).β) S.gp.q)
    (hcap : ∀ x z, ‖(L.dat ω j).G x z‖ + 1 / (L.dat ω j).y x ≤ Real.exp (L.p / 2))
    (hcell : ∀ Gr : Spatial.CellGrid l, Gr.Comparable (1 / 4) 4 (ellOf (L.dat ω j)) → ∀ I,
      S.mlo ≤ Gr.cellMass (L.dat ω j).mass I ∧ Gr.cellMass (L.dat ω j).mass I ≤ S.mhi)
    (hpair : ∀ i ≤ j, MassPair (L.dat ω i) (L.dat ω j) (L.t i) (L.t j) S.η₀)
    (hwin : ∀ i' ≤ j, ∀ i ≤ i', L.t i' - L.t i ≤ S.D₁ → ∀ x,
      1 / 2 ≤ (L.dat ω i').y x / (L.dat ω i).y x ∧ (L.dat ω i').y x / (L.dat ω i).y x ≤ 2)
    (hshell : ∀ i' ≤ j, ∀ (i : ℕ) (K : ℝ), 0 < K → (L.dat ω i').J i ≤ K →
      Shell (L.dat ω i') (Csh i) i K)
    (hcomp : ∀ w ∈ S.W, Compact (L.dat ω j) (L.Gs j) (1 / 24) S.Cε w (S.Rst w))
    (hlowr : ∀ i ∈ c.low, (L.dat ω j).J i ≤ 3 / 4 * S.Hc i)
    (hhighr : L.EtaBefore S η₂ ω j → S.δ ^ (4 * S.k) * (L.dat ω j).J (2 * S.k) ≤ 3)
    (hstep : ∀ m, j = m + 1 → GlobalNorm (L.dat ω m) (S.Amp ^ 2 / 2) →
      GlobalNorm (L.dat ω (m + 1)) (S.Amp ^ 2))
    (hrect : L.EtaBefore S η₁ ω j → (L.st ω j).2 ∈ L.guard ω (L.k₀ + j) →
      (L.dat ω j).J 60 ≤ S.Hc 60 → S.δ ^ (4 * S.k) * (L.dat ω j).J (2 * S.k) ≤ 4 →
      (∀ i' ≤ j, ∀ i ≤ i', L.t i' - L.t i ≤ S.D₁ →
        WindowComp S.sc (L.dat ω i) (L.dat ω i') (L.t i) (L.t i')) →
      LocalTestsOn (cutRects L.cut) S.sc (L.dat ω j) (L.t j) S.C₀ (1 / 2)) :
    L.NodeOK c S ω j := by
  have hok := H.ok
  obtain ⟨hAmp, hAc⟩ := hok.amp
  have hl0 := hok.weight.2.1
  have hδ := hok.weight.1
  have hδk : 0 < S.δ ^ (4 * S.k) := pow_pos hδ _
  have hHc : ∀ i ∈ c.low, 0 < S.Hc i := fun i hi => by linarith [hok.ceil i hi]
  obtain ⟨h0low, h60low, -⟩ := hc.orders
  obtain ⟨hm, hh, hP, hD0, hDs, hν, hell⟩ := legThm_node_state hadm (hroot j le_rfl)
  have hsz := (Leg.sizes h0 L hadm).2.2 j j le_rfl hj
  have hside := legThm_side hadm h0 hε
  have hu4 : (4 : ℝ) ≤ L.uSize := by
    refine le_trans ?_ (Leg.sizes h0 L hadm).1
    rw [le_div_iff₀ h0]
    linarith
  have hcmp : (L.Gs j).Comparable (1 / 2) 2 (ellOf (L.dat ω j)) := by
    rw [hell]
    exact hadm.cells j hj
  have hell1 : 1 ≤ ellOf (L.dat ω j) := by
    rw [hell]
    linarith [hsz.2.2.2.1]
  -- the weighted Markov bounds before the node
  have heta : L.EtaBefore S η₁ ω j ∧ L.EtaBefore S η₂ ω j := by
    have h : ∀ i < j, EtaBound S.sc (L.dat ω i) (L.t i) (fun _ => η₁) ∧
        EtaBound S.sc (L.dat ω i) (L.t i) fun _ => η₂ := by
      intro i hi
      obtain ⟨hm', -, hP', -, hDs', -, -⟩ := legThm_node_state hadm (hroot i hi.le)
      have h1 := (hbef i hi).matrix.1 S.k (Finset.mem_singleton_self _)
      refine H.eta l _ _ hm' hP' hDs' (hshell i hi.le _ _ (by positivity) ?_)
        fun w hw => ((hbef i hi).compact w hw).2
      rw [le_div_iff₀ hδk, mul_comm]
      exact h1
    exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
  have hJ3 := hhighr heta.2
  -- the global norm at the node
  have hglob : GlobalNorm (L.dat ω j) (S.Amp ^ 2) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hG : L.part.Comparable c.κm c.κp (ellOf (L.dat ω 0)) := hlow.part_cmp ω hA
      exact (H.start l (L.dat ω 0) (L.t 0) L.cut L.part (L.Gs 0) hh hm hG hcmp (hhigh ω hA)).2.1
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hmj : m < m + 1 := Nat.lt_succ_self m
      have hN := hbef m hmj
      obtain ⟨-, -, -, -, -, -, hell'⟩ := legThm_node_state hadm (hroot m hmj.le)
      refine hstep m rfl (H.half l (L.H0 ω) L.E L.γ (L.pt ω m) L.cut (L.Gs m) (hadm.base.2 ω)
        hadm.grid.1 (hroot m hmj.le) ?_ (hadm.rects m (by omega)) hN.rect
        fun M hM x => (hN.matrix.2 M hM).1 x)
      have h1 := hadm.cells m (by omega)
      rw [← hell'] at h1
      exact h1
  -- the guard at the node
  have hcellj := hcell (L.Gs j) (i9_comp_mono (L.Gs j) (by linarith) (by norm_num) (by norm_num)
    hcmp)
  have hmc : MassCap (L.dat ω j) S.gp.KV := by
    refine continuationTheoremSteps_massCap_mono (massCap_of_cells (1 / 2) 2 S.mhi
      ⟨by norm_num, by norm_num⟩ (hok.cells.1.le.trans hok.cells.2) l (L.dat ω j) (L.Gs j) hm hh
      hell1 hcmp fun I => (hcellj I).2) ?_
    refine le_trans (le_of_eq ?_) H.caps.2.1
    norm_num
  have h60 : (L.dat ω j).J 60 ≤ S.Hc 60 := by
    linarith [hlowr 60 h60low, hHc 60 h60low]
  have hguard : (L.st ω j).2 ∈ L.guard ω (L.k₀ + j) := by
    unfold Run.guard
    rw [hgp]
    refine ⟨hroot j le_rfl, ⟨hgap, ?_, fun x => ?_, ?_, hmc, ?_⟩, fun a => ?_⟩
    · have h1 : (L.dat ω j).J 0 ≤ S.gp.J := by
        linarith [hlowr 0 h0low, hHc 0 h0low, H.caps.1]
      exact h1
    · rw [← hAc]
      exact hglob _ (Set.mem_insert _ _) x
    · exact (highClosure_I40 (L.dat ω j) S.gp.KV (S.Hc 60) hm hD0 hP hmc h60).trans H.caps.2.2
    · have h1 : 1 / (L.dat ω j).h = ellOf (L.dat ω j) ^ 2 := by
        unfold ellOf
        rw [div_pow, Real.sq_sqrt hh.le, one_pow]
      have h2 : 1 / (L.dat ω j).h ≤ (l : ℝ) ^ 2 := by
        rw [h1]
        refine pow_le_pow_left₀ (by linarith) ?_ 2
        rw [hell]
        exact hsz.2.2.2.2
      exact h2
    · have h1 : ‖(L.dat ω j).ν a‖ + 1 / (L.dat ω j).y a ≤ (l : ℝ) ^ 2 := by
        rw [hν a]
        exact (hcap a a).trans (legThm_cap hadm.p_le hside)
      exact h1
  have hwinc : ∀ i' ≤ j, ∀ i ≤ i', L.t i' - L.t i ≤ S.D₁ →
      WindowComp S.sc (L.dat ω i) (L.dat ω i') (L.t i) (L.t i') := by
    intro i' hi' i hi ht
    refine ⟨?_, hwin i' hi' i hi ht⟩
    have e : ∀ s, S.sc.A s = S.Amp := fun s => by simp only [LegStop.sc]
    rw [e, e]
    linarith
  have hhalf := hrect heta.1 hguard h60 (by linarith) hwinc
  exact
    { alive := halive
      guard := hguard
      ceil := fun i hi => by linarith [hlowr i hi, hHc i hi]
      matrix := smooth_matrix S (L.dat ω j) (L.t j) S.C₀ (1 / 2) L.cut (L.Gs j) (by norm_num)
        hok.diam.le hl0 hAmp hh hcmp (hadm.rects j hj) hhalf (by linarith) hglob
      rect := legThm_tests_raise hl0 hAmp (fun a => (hm a).le) hhalf
      cap := fun x z => (hcap x z).trans (Real.exp_le_exp.2 (by linarith [hadm.one_le_p]))
      cells := hcellj
      pair := hpair
      window := hwinc j le_rfl
      shell := fun i hi => i9_shell_mono (hshell j le_rfl i (S.Hc i) (hHc i hi)
        (by linarith [hlowr i hi, hHc i hi])) (H.csh.1 i).le (H.csh.2 i hi) (hHc i hi).le
        fun a => (hm a).le
      compact := hcomp }

end Node

/-! ### One step of the grid -/

/-- The state after an alive step has a root, for large `A_F` and `N₀`. -/
private theorem legThm_root (gp : GuardPar) (hq : 0 < gp.q ∧ gp.q < 1) (c : LegLow) :
    theorem_small fun ε AF N0 => ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (D : ℝ), L.gp = gp → L.Adm c ε N0 AF D →
      ∀ ω j, (L.st ω (j + 1)).1 = true → L.pt ω (j + 1) ∈ rootDomain' (L.H0 ω) L.E L.γ := by
  obtain ⟨A₀, H⟩ := flow_rootAlong gp hq.2 hq.1.le c.aH
  refine ⟨1, one_pos, A₀, fun AF hAF => ?_⟩
  obtain ⟨N₀, H⟩ := H AF hAF
  refine ⟨N₀, fun ε N0 _ _ hN l _ n Ωs _ L D hgp hadm ω j ha => ?_⟩
  have h1 := legThm_adm_mono hadm le_rfl hN
  exact (H l n Ωs L.toRun L.Ng D ω j h1.grid h1.energy hgp (h1.norm ω) (legThm_time_nonneg L 0)
    h1.time ha).1

/-- An alive step moves the global norm from `A²/2` to at most `A²`, for large `A_F` and `N₀`. -/
private theorem legThm_step (gp : GuardPar) (hq : 0 < gp.q ∧ gp.q < 1) (c : LegLow) {A : ℝ}
    (hA : 1 ≤ A) :
    theorem_small fun ε AF N0 => ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (D : ℝ), L.gp = gp → L.Adm c ε N0 AF D →
      ∀ ω j, (L.st ω (j + 1)).1 = true → L.pt ω (j + 1) ∈ rootDomain' (L.H0 ω) L.E L.γ →
        GlobalNorm (L.dat ω j) (A ^ 2 / 2) → GlobalNorm (L.dat ω (j + 1)) (A ^ 2) := by
  obtain ⟨A₀, H⟩ := highClosure_overshoot gp.q ⟨hq.1.le, hq.2⟩ c.aH (A ^ 2)
  refine ⟨1 / 4, by norm_num, A₀, fun AF hAF => ?_⟩
  obtain ⟨N₀, H⟩ := H AF hAF
  refine ⟨N₀, fun ε N0 h0 hε hN l _ n Ωs _ L D hgp hadm ω j ha hr hG => ?_⟩
  have h1 := legThm_adm_mono hadm le_rfl hN
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have h2 := H l n Ωs L.toRun L.Ng D ω j (A ^ 2 / 2) h1.grid h1.energy (by rw [hgp]) (h1.norm ω)
    (legThm_time_nonneg L 0) h1.time ha (by linarith) (by linarith) hG
  have hNg : (4 : ℝ) ≤ L.Ng := by
    have h3 := legThm_side hadm h0 hε
    have h4 := hadm.grid.2.2.2.2.1
    nlinarith
  have h5 : L.Ng ^ (-(9 / 2 : ℝ)) ≤ 1 / 4 := by
    calc L.Ng ^ (-(9 / 2 : ℝ)) ≤ L.Ng ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 1 / L.Ng := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hNg
  exact continuationTheoremSteps_globalNorm_mono h2 (by linarith)
    fun a => ((legThm_node_state hadm hr).1 a).le

/-- No draw exceeds the truncation, except with conditional probability `e^{−Dp}`. -/
private theorem legThm_draws (c : LegLow) {D : ℝ} (hD : 0 < D) :
    theorem_small fun ε AF N0 => ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (L : Leg l n Ωs), L.Adm c ε N0 AF D → CondFailP (gridMeasure P) L.p L.A
        {ω | ∃ k, L.k₀ ≤ k ∧ k < n ∧ ∃ y, L.x < |drawAt ω k y|} D := by
  obtain ⟨N₀, H⟩ := clock_truncation hD
  refine ⟨1, one_pos, 0, fun AF _ => ⟨N₀, fun ε N0 _ _ hN l _ n Ωs _ P _ L hadm => ?_⟩⟩
  have h1 := legThm_adm_mono hadm le_rfl hN
  exact H l n Ωs P L.g L.γ L.Ng L.x AF L.p L.k₀ L.A h1.grid h1.p_le h1.meas_A

section Before

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {L : Leg l n Ωs} {c : LegLow} {S : LegStop}

/-- The common stop satisfies the hypotheses of the estimates along the interval. -/
private theorem legThm_run {ε N0 AF D : ℝ} {O : Finset ℕ} (hadm : L.Adm c ε N0 AF D)
    (hlow : L.Low c) (hgp : L.gp = S.gp) (hO : c.low ⊆ O) (hcmp : L.Cmp O (L.tau c S)) :
    LegRun c S.gp S.η₀ ε N0 AF D L (L.tau c S) := by
  obtain ⟨h1, h2, h3, -⟩ := Leg.tau_stop L S hadm
  exact
    { adm := hadm
      low := hlow
      gp_eq := hgp
      stop := h1
      le_nT := h2
      alive := fun ω j hj => ⟨(h3 ω j hj).alive, (h3 ω j hj).guard⟩
      pair := fun ω j hj => (h3 ω j hj).pair
      cmp := legThm_cmp_mono hO hcmp }

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Outside a failure event of an estimate, the estimate holds at every alive node up to `τ`. -/
private theorem legThm_out {τ : GridSpace (Site l) n Ωs → ℕ} {bad : GridSpace (Site l) n Ωs → ℕ →
    Prop} {ω : GridSpace (Site l) n Ωs} (hH : ω ∈ L.Hev)
    (h : ω ∉ L.Hev ∩ {ω | ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ bad ω j}) :
    ∀ j ≤ τ ω, (L.st ω j).1 = true → ¬ bad ω j :=
  fun j hj ha hb => h ⟨hH, j, hj, ha, hb⟩

end Before

/-! ### The conclusions at one node -/

section Good

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {L : Leg l n Ωs} {c : LegLow} {ε N0 AF D : ℝ} {S : LegStop}

/-- The high bounds from the tests of the stop: (15.1) [eq:F35] on every partition with sides in
`[ℓ/4, 4ℓ]` and the global norm, with any constant above `4δ^{−4k}`, `A²` and the constant `C` of
the weighted bound on the cells at the factor `2λ_op`. -/
private theorem legThm_high (hadm : L.Adm c ε N0 AF D) (hok : S.Ok c.low)
    (hgp : L.gp = S.gp) {C Ch : ℝ}
    (hC : ∀ (l : ℕ) [NeZero l] (S' : LegStop) (d : RespData l) (s : ℝ)
      (cut : Finset ℕ) (G G' : Spatial.CellGrid l), S'.k = S.k → S'.δ = S.δ →
      S'.lam = 2 * S.lam → 1 ≤ S'.Amp → S'.Amp ≤ S.Amp → 0 < d.h → (∀ a, 0 < d.mass a) →
      G.Comparable (1 / 2) 2 (ellOf d) → (∀ I, cellSet G I ∈ cutRects (l := l) cut) →
      G'.Comparable (1 / 4) 4 (ellOf d) → MassCap d S.gp.KV →
      LocalTestsOn (cutRects cut) S'.sc d s S.C₀ (1 / 2) → CellWeighted d S.k C G')
    (h1 : 4 / S.δ ^ (4 * S.k) ≤ Ch) (h2 : S.Amp ^ 2 ≤ Ch) (h3 : C ≤ Ch)
    {ω : GridSpace (Site l) n Ωs} {j : ℕ} (hj : j ≤ L.nT) (hN : L.NodeOK c S ω j) :
    (∀ Gr : Spatial.CellGrid l, Gr.Comparable (1 / 4) 4 (ellOf (L.dat ω j)) →
      EntranceHigh (L.dat ω j) S.k Ch Gr) ∧ GlobalNorm (L.dat ω j) Ch := by
  have hg := hN.guard
  unfold Run.guard at hg
  rw [hgp] at hg
  obtain ⟨hroot, ⟨-, -, -, -, hmc, -⟩, -⟩ := hg
  obtain ⟨hm, hh, -, -, -, -, hell⟩ := legThm_node_state (j := j) hadm hroot
  have hcmp : (L.Gs j).Comparable (1 / 2) 2 (ellOf (L.dat ω j)) := by
    rw [hell]
    exact hadm.cells j hj
  obtain ⟨S', e1, e2, e3, e4⟩ : ∃ S' : LegStop, S'.k = S.k ∧ S'.δ = S.δ ∧ S'.Amp = S.Amp ∧
      S'.lam = 2 * S.lam := ⟨{ S with lam := 2 * S.lam }, rfl, rfl, rfl, rfl⟩
  refine ⟨fun Gr hGr => ⟨?_, ?_⟩, ?_⟩
  · refine le_trans ?_ h1
    rw [le_div_iff₀ (pow_pos hok.weight.1 _), mul_comm]
    exact hN.matrix.1 S.k (Finset.mem_singleton_self _)
  · exact continuationTheoremSteps_cellWeighted_mono (hC l S' (L.dat ω j) (L.t j) L.cut (L.Gs j)
      Gr e1 e2 e4 (e3 ▸ hok.amp.1) e3.le hh hm hcmp (hadm.rects j hj) hGr hmc
      (legThm_tests_double e1 e2 e3 e4 hN.rect)) h3 fun a => (hm a).le
  · exact continuationTheoremSteps_globalNorm_mono (fun M hM x => (hN.matrix.2 M hM).1 x) h2
      fun a => (hm a).le

/-- The deviation is nonnegative at a node of the interval. -/
private theorem legThm_dev_nonneg (hadm : L.Adm c ε N0 AF D) (h0 : 0 < ε) {j : ℕ}
    (hj : j ≤ L.nT) : 0 ≤ L.dev j := by
  have h1 := ((Leg.sizes h0 L hadm).2.2 j j le_rfl hj).1
  unfold Leg.dev
  exact add_nonneg (Real.sqrt_nonneg _) (div_nonneg (by linarith) (Real.sqrt_nonneg _))

end Good

/-- §15.5 [sub:continuation-5], last step: the common stop has no contact. The high order depends on
the low data and the guard `q`, the constants of the stop on the high input, and only the size
threshold on the failure power. -/
theorem leg_no_contact (c : LegLow) (hc : c.Ok) (q : ℝ) (hq : c.qin < q ∧ q < 1) :
    ∃ Klow : ℕ → ℝ, ∀ kmin : ℕ, ∃ k : ℕ, kmin ≤ k ∧ 600 ≤ k ∧ (∀ j ∈ c.low, j < k) ∧ ∀ Ck : ℝ,
    ∃ S : LegStop, S.gp.q = q ∧ S.k = k ∧ S.Ok c.low ∧ (∀ j ∈ c.low, S.Hc j ≤ Klow j) ∧
    ∀ D : ℝ, 0 < D → ∃ ε : ℝ, 0 < ε ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs),
        L.gp = S.gp → L.Adm c ε N0 AF D → L.Low c → L.High k Ck →
        L.Cmp (insert (2 * k) c.low) (L.tau c S) →
        CondFailP (gridMeasure P) L.p L.A
          (L.Hev ∩ {ω | ∃ j ≤ L.nT, ¬ L.NodeOK c S ω j}) D := by
  obtain ⟨Klow, H⟩ := legThm_stop c hc q hq
  refine ⟨Klow, fun kmin => ?_⟩
  obtain ⟨k, hk, hk6, hkl, H⟩ := H kmin
  refine ⟨k, hk, hk6, hkl, fun Ck => ?_⟩
  obtain ⟨S, η₁, η₂, Cin, Csh, hSq, rfl, hSH, H⟩ := H Ck
  refine ⟨S, hSq, rfl, H.ok, hSH, fun D hD => ?_⟩
  have hD3 : 0 < D + 3 := by linarith
  have hgq : 0 < S.gp.q ∧ S.gp.q < 1 := ⟨H.ok.guard.1, H.ok.guard.2.1⟩
  have hη := H.ok.window
  -- the estimates with their constants
  obtain ⟨Cg, hCg, Fgap⟩ := leg_gap c hc S.gp H.ok.guard H.gap S.η₀ (D + 3) ⟨hη.1, hη.2.1⟩ hD3
  obtain ⟨Cp, hCp, Fpair⟩ := leg_pair c hc S.gp H.ok.guard S.η₀ (D + 3) hD3
  have Fcap := leg_caps c hc S.gp H.ok.guard S.η₀ (D + 3) hD3
  have Fwin := leg_window c hc S.gp H.ok.guard S.η₀ (D + 3) S.D₁ hD3
  -- the smallness of `ε`
  obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m : ℝ, 0 < m ∧
      m ≤ min (S.gp.q - c.qin) (S.gp.q * (1 - S.gp.q)) ∧ m ≤ S.η₀ :=
    ⟨min (min (S.gp.q - c.qin) (S.gp.q * (1 - S.gp.q))) S.η₀,
      lt_min (lt_min (by linarith [H.gap]) (mul_pos hgq.1 (by linarith [hgq.2]))) hη.1,
      min_le_left _ _, min_le_right _ _⟩
  have hC0 : 0 < Cg + Cp := by linarith
  have hε₀ : 0 < min (1 / 4) ((m / (2 * (Cg + Cp))) ^ 2) := by positivity
  obtain ⟨ε, hε, AF0, T⟩ := legThm_and (legThm_sizes hε₀ (D + 1))
    (legThm_and (legThm_root S.gp hgq c) (legThm_and (legThm_step S.gp hgq c H.ok.amp.1)
    (legThm_and (legThm_draws c hD3) (legThm_and (legThm_fails Fgap) (legThm_and
    (legThm_fails Fpair) (legThm_and (legThm_fails Fcap) (legThm_and (legThm_fails Fwin)
    (legThm_and (legThm_fails (H.cells _ hD3)) (legThm_and (legThm_fails (H.shell _ hD3))
    (legThm_and (legThm_fails (H.compact _ hD3)) (legThm_and (legThm_fails (H.low _ hD3))
    (legThm_and (legThm_fails (H.high _ hD3)) (legThm_fails (H.rects _ hD3))))))))))))))
  refine ⟨ε, hε, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, T⟩ := T AF hAF
  refine ⟨N0, fun l _ n Ωs _ P _ L hgp hadm hlow hhigh hcmp => ?_⟩
  obtain ⟨⟨-, hεs, hAFD⟩, Troot, Tstep, Tdraw, Tgap, Tpair, Tcap, Twin, Tcell, Tshell, Tcomp, Tlow,
    Thigh, Trect⟩ := T ε N0 hε le_rfl le_rfl
  have hε4 : ε ≤ 1 / 4 := hεs.trans (min_le_left _ _)
  have hadm3 : L.Adm c ε N0 AF (D + 3) := legThm_adm_power hadm (by linarith) (by linarith)
  have hrun := legThm_run hadm3 hlow hgp (Finset.subset_insert _ _) hcmp
  have hcmpk : L.Cmp {2 * S.k} (L.tau c S) :=
    legThm_cmp_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) hcmp
  obtain ⟨-, hτ, hbef, hend⟩ := Leg.tau_stop L S hadm3
  -- the data at the entrance
  have hJstart : ∀ ω ∈ L.A, S.δ ^ (4 * S.k) * (L.dat ω 0).J (2 * S.k) ≤ 10 ^ (-12 : ℤ) :=
    fun ω hω => H.high_start _ (hhigh ω hω).1
  have hinit : ∀ ω ∈ L.A, InitCells S.sc (L.dat ω 0) (L.t 0) (L.Gs 0) Cin := by
    intro ω hω
    obtain ⟨hm, hh, -, -, -, -, hell⟩ := legThm_node_state (j := 0) hadm3 (hlow.root ω hω)
    refine (H.start l (L.dat ω 0) (L.t 0) L.cut L.part (L.Gs 0) hh hm (hlow.part_cmp ω hω) ?_
      (hhigh ω hω)).1
    rw [hell]
    exact hadm3.cells 0 (Nat.zero_le _)
  -- the errors are below the tolerances
  have hsq : (Cg + Cp) * Real.sqrt (L.p / L.uSize) < m := by
    have h1 : Real.sqrt ε ≤ m / (2 * (Cg + Cp)) :=
      Real.sqrt_le_iff.2 ⟨by positivity, hεs.trans (min_le_right _ _)⟩
    have h2 := mul_le_mul_of_nonneg_left ((legThm_ratio hadm).trans h1) hC0.le
    have h3 : (Cg + Cp) * (m / (2 * (Cg + Cp))) = m / 2 := by
      field_simp
    linarith
  have hr0 := Real.sqrt_nonneg (L.p / L.uSize)
  have hgerr : Cg * Real.sqrt (L.p / L.uSize) < m := by nlinarith
  have hperr : Cp * Real.sqrt (L.p / L.uSize) < m := by nlinarith
  -- the union of the eleven failures
  have hU := legThm_cons (Tdraw l n Ωs P L hadm3) <|
    legThm_cons (Tgap l n Ωs P L _ hrun trivial) <|
    legThm_cons (Tpair l n Ωs P L _ hrun trivial) <|
    legThm_cons (Tcap l n Ωs P L _ hrun trivial) <|
    legThm_cons (Twin l n Ωs P L _ hrun trivial) <|
    legThm_cons (Tcell l n Ωs P L _ hrun trivial) <|
    legThm_cons (Tshell l n Ωs P L _ hrun trivial) <|
    legThm_cons (Tcomp l n Ωs P L _ hrun trivial) <|
    legThm_cons (Tlow l n Ωs P L _ hrun hbef) <|
    legThm_cons (Thigh l n Ωs P L _ hrun ⟨hbef, hcmpk, hJstart⟩) <|
    legThm_cons (Trect l n Ωs P L _ hrun ⟨hbef, fun ω hω => ⟨hJstart ω hω, hinit ω hω⟩⟩) <|
    List.forall_mem_nil _
  refine legThm_union _ (by simp) hadm.one_le_p hU ?_
  intro ω hωA hout hbad
  obtain ⟨hωH, j₀, hj₀, hj₀bad⟩ := hbad
  simp only [List.forall_mem_cons] at hout
  obtain ⟨O1, O2, O3, O4, O5, O6, O7, O8, O9, O10, O11, -⟩ := hout
  replace O2 := legThm_out hωH O2
  replace O3 := legThm_out hωH O3
  replace O4 := legThm_out hωH O4
  replace O5 := legThm_out hωH O5
  replace O6 := legThm_out hωH O6
  replace O7 := legThm_out hωH O7
  replace O8 := legThm_out hωH O8
  replace O9 := legThm_out hωH O9
  replace O10 := legThm_out hωH O10
  replace O11 := legThm_out hωH O11
  have hNT := hadm.nodes
  -- the run is alive and has a root up to the stop
  have halive : ∀ i ≤ L.tau c S ω, (L.st ω i).1 = true := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Run.st, frozenSeq]
    · obtain ⟨m', rfl⟩ : ∃ m', i = m' + 1 := ⟨i - 1, by omega⟩
      have hN := hbef ω m' (by omega)
      refine legThm_alive hN.alive hN.guard fun y => ?_
      by_contra hy
      have := hτ ω
      exact O1 ⟨L.k₀ + m', by omega, by omega, y, not_le.1 hy⟩
  have hroot : ∀ i ≤ L.tau c S ω, L.pt ω i ∈ rootDomain' (L.H0 ω) L.E L.γ := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hlow.root ω hωA
    · obtain ⟨m', rfl⟩ : ∃ m', i = m' + 1 := ⟨i - 1, by omega⟩
      exact Troot l n Ωs L _ hgp hadm3 ω m' (halive _ hi)
  -- every test holds at the stop
  have hnode : L.NodeOK c S ω (L.tau c S ω) := by
    have hgapj := not_not.1 (O2 _ le_rfl (halive _ le_rfl))
    have hel := (Leg.sizes hε L hadm).2.2 _ _ le_rfl (hτ ω)
    have hexp : Real.exp (-L.el (L.tau c S ω)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hel.1])
    refine legThm_node hc H hadm3 hε hε4 hlow hhigh hgp hωA (hτ ω) (hbef ω) (halive _ le_rfl)
      hroot ?_ ?_ (not_not.1 (O6 _ le_rfl (halive _ le_rfl))) ?_ ?_
      (fun i hi => not_not.1 (O7 i hi (halive i hi))) ?_ ?_ ?_ ?_ ?_
    · refine continuationTheoremSteps_opNorm_mono hgapj ?_ (gap_strict hc.gap.1
        ⟨H.gap, hgq.2⟩ hel.1 (hgerr.trans_le hm1)).le
      have h1 := mul_nonneg (Real.exp_pos (-L.el (L.tau c S ω))).le hc.gap.1
      have h2 := mul_nonneg (sub_nonneg.2 hexp) (sq_nonneg S.gp.q)
      have h3 := mul_nonneg hCg.le hr0
      linarith
    · intro x z
      by_contra h
      exact O4 _ le_rfl (halive _ le_rfl) ⟨x, z, not_le.1 h⟩
    · intro i hi
      refine continuationTheoremSteps_massPair_mono
        (not_not.1 (O3 _ le_rfl (halive _ le_rfl)) i hi) (hperr.le.trans hm2) ?_
      have h1 := ((Leg.sizes hε L hadm).2.2 i _ hi (hτ ω)).2.1
      unfold Leg.el at h1
      linarith
    · intro i' hi' i hi ht x
      by_contra h
      exact O5 i' hi' (halive i' hi') ⟨i, hi, ht, x, h⟩
    · by_contra h
      exact O8 _ le_rfl (halive _ le_rfl) ⟨hτ ω, h⟩
    · intro i hi
      by_contra h
      exact O9 _ le_rfl (halive _ le_rfl) ⟨i, hi, not_le.1 h⟩
    · intro he
      by_contra h
      exact O10 _ le_rfl (halive _ le_rfl) ⟨he, not_le.1 h⟩
    · intro m' hm' hG
      have h1 : m' + 1 ≤ L.tau c S ω := hm'.ge
      exact Tstep l n Ωs L _ hgp hadm3 ω m' (halive _ h1) (hroot _ h1) hG
    · intro a1 a2 a3 a4 a5
      by_contra h
      exact O11 _ le_rfl (halive _ le_rfl) ⟨⟨a1, a2, a3, a4, a5⟩, h⟩
  have hτn := hend ω hnode
  refine hj₀bad ?_
  rcases Nat.lt_or_ge j₀ (L.tau c S ω) with h | h
  · exact hbef ω j₀ h
  · have h1 : j₀ = L.tau c S ω := by omega
    rw [h1]
    exact hnode

/-- Proposition 17 [pr:continuation], for all sites and for labels. The low output constants depend
on the low data and the guard `q ∈ (q_i, 1)`; the high order `k` is at least any requested one; the
stop and the high output depend on `C_k`; `C_D` and the smallness `ε` of `p/u`, `log u/p`, `b_i/p`,
`b_*/p`, `e_i` depend also on the failure power. On `𝓗` all conclusions, and the tests
`Leg.NodeOK` of the same stop, hold at every node up to the end, except with conditional probability
`e^{−Dp}`. -/
theorem leg_continuation (c : LegLow) (hc : c.Ok) (q : ℝ) (hq : c.qin < q ∧ q < 1) :
    ∃ O : LegOut, O.Holds ∧ ∀ kmin : ℕ, ∃ k : ℕ, kmin ≤ k ∧ 600 ≤ k ∧ (∀ j ∈ c.low, j < k) ∧
    ∀ Ck : ℝ, ∃ (S : LegStop) (Ch : ℝ), S.gp.q = q ∧ S.k = k ∧ S.Ok c.low ∧
    ∀ D : ℝ, 0 < D → ∃ CD ε : ℝ, 0 < CD ∧ 0 < ε ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs),
        L.gp = S.gp → L.Adm c ε N0 AF D → L.Low c → L.High k Ck →
        L.Cmp (insert (2 * k) c.low) (L.tau c S) →
        CondFailP (gridMeasure P) L.p L.A
          (L.Hev ∩ {ω | ∃ j ≤ L.nT, ¬ (LegGood c O q k Ch CD L ω j ∧ L.NodeOK c S ω j)}) D := by
  obtain ⟨bf, Bf, hbf, hBf, Hform⟩ := leg_form c hc
  obtain ⟨mlo, mhi, hmlo, hmhi, Hcells⟩ := leg_cells c hc
  obtain ⟨C, hC, Hent⟩ := leg_entries c hc
  obtain ⟨Klow, H⟩ := leg_no_contact c hc q hq
  refine ⟨⟨bf, Bf, mlo, mhi, Klow, C⟩, ⟨⟨hbf, hBf⟩, ⟨hmlo, hmhi⟩, hC⟩, fun kmin => ?_⟩
  obtain ⟨k, hk, hk6, hkl, H⟩ := H kmin
  refine ⟨k, hk, hk6, hkl, fun Ck => ?_⟩
  obtain ⟨S, rfl, rfl, hok, hK, H⟩ := H Ck
  obtain ⟨Cc, -, Hc⟩ := smooth_cells (1 / 4) 4 S.gp.KV S.C₀ ⟨by norm_num, by norm_num⟩
    hok.diam.le S.k S.δ (2 * S.lam) S.Amp hok.weight.1
  obtain ⟨Ch, hCh1, hCh2, hCh3⟩ : ∃ Ch : ℝ, 4 / S.δ ^ (4 * S.k) ≤ Ch ∧ S.Amp ^ 2 ≤ Ch ∧ Cc ≤ Ch :=
    ⟨max (4 / S.δ ^ (4 * S.k)) (max (S.Amp ^ 2) Cc), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨S, Ch, rfl, rfl, hok, fun D hD => ?_⟩
  have hD3 : 0 < D + 3 := by linarith
  have hη : 0 < S.η₀ ∧ S.η₀ ≤ 1 / 8 := ⟨hok.window.1, hok.window.2.1⟩
  obtain ⟨ε₁, hε₁, A₁, Hcon⟩ := H (D + 3) hD3
  -- the estimates with their constants
  obtain ⟨C1, hC1, F1⟩ := leg_gap c hc S.gp hok.guard hq.1 S.η₀ (D + 3) hη hD3
  obtain ⟨C2, hC2, F2⟩ := leg_empirical c hc S.gp hok.guard S.η₀ (D + 3) hη hD3
  obtain ⟨C3, hC3, F3⟩ := Hent S.gp hok.guard S.η₀ (D + 3) hD3
  obtain ⟨C4, hC4, F4⟩ := leg_pair c hc S.gp hok.guard S.η₀ (D + 3) hD3
  obtain ⟨C5, hC5, F5⟩ := leg_logy c hc S.gp hok.guard S.η₀ (D + 3) hD3
  have F6 := Hform S.gp hok.guard S.η₀ (D + 3) hη hD3
  have F7 := Hcells S.gp hok.guard S.η₀ (D + 3) hη hD3
  obtain ⟨CD, hCD, g1, g2, g3, g4, g5⟩ : ∃ CD : ℝ, 0 < CD ∧ C1 ≤ CD ∧ C2 ≤ CD ∧ C3 ≤ CD ∧
      C4 ≤ CD ∧ C5 ≤ CD :=
    ⟨C1 + C2 + C3 + C4 + C5, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  obtain ⟨ε₂, hε₂, A₂, T⟩ := legThm_and (legThm_sizes (ε₀ := 1) one_pos (D + 1))
    (legThm_and (legThm_fails F1) (legThm_and (legThm_fails F2) (legThm_and (legThm_fails F3)
    (legThm_and (legThm_fails F4) (legThm_and (legThm_fails F5) (legThm_and (legThm_fails F6)
    (legThm_fails F7)))))))
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  refine ⟨CD, min ε₁ ε₂, hCD, hε, max A₁ A₂, fun AF hAF => ?_⟩
  obtain ⟨N₁, Hcon⟩ := Hcon AF ((le_max_left _ _).trans hAF)
  obtain ⟨N₂, T⟩ := T AF ((le_max_right _ _).trans hAF)
  refine ⟨max N₁ N₂, fun l _ n Ωs _ P _ L hgp hadm hlow hhigh hcmp => ?_⟩
  obtain ⟨⟨-, -, hAFD⟩, T1, T2, T3, T4, T5, T6, T7⟩ := T (min ε₁ ε₂) (max N₁ N₂) hε
    (min_le_right _ _) (le_max_right _ _)
  have hadm3 : L.Adm c (min ε₁ ε₂) (max N₁ N₂) AF (D + 3) :=
    legThm_adm_power hadm (by linarith) (by linarith)
  have hrun := legThm_run hadm3 hlow hgp (Finset.subset_insert _ _) hcmp
  obtain ⟨-, hτ, -, hend⟩ := Leg.tau_stop L S hadm3
  -- the union of the eight failures
  have hU := legThm_cons (Hcon l n Ωs P L hgp (legThm_adm_mono hadm3 (min_le_left _ _)
      (le_max_left _ _)) hlow hhigh hcmp) <|
    legThm_cons (T1 l n Ωs P L _ hrun trivial) <|
    legThm_cons (T2 l n Ωs P L _ hrun trivial) <|
    legThm_cons (T3 l n Ωs P L _ hrun trivial) <|
    legThm_cons (T4 l n Ωs P L _ hrun trivial) <|
    legThm_cons (T5 l n Ωs P L _ hrun trivial) <|
    legThm_cons (T6 l n Ωs P L _ hrun trivial) <|
    legThm_cons (T7 l n Ωs P L _ hrun trivial) <|
    List.forall_mem_nil _
  refine legThm_union _ (by simp) hadm.one_le_p hU ?_
  intro ω hωA hout hbad
  obtain ⟨hωH, j, hj, hjbad⟩ := hbad
  simp only [List.forall_mem_cons] at hout
  obtain ⟨O0, O1, O2, O3, O4, O5, O6, O7, -⟩ := hout
  have hnode : ∀ i ≤ L.nT, L.NodeOK c S ω i := fun i hi => by
    by_contra h
    exact O0 ⟨hωH, i, hi, h⟩
  have hτn : L.tau c S ω = L.nT := hend ω (hnode _ (hτ ω))
  have hjτ : j ≤ L.tau c S ω := hτn ▸ hj
  have hN := hnode j hj
  have ha := hN.alive
  replace O1 := not_not.1 (legThm_out hωH O1 j hjτ ha)
  replace O2 := not_not.1 (legThm_out hωH O2 j hjτ ha)
  replace O3 := legThm_out hωH O3 j hjτ ha
  replace O4 := not_not.1 (legThm_out hωH O4 j hjτ ha)
  replace O5 := legThm_out hωH O5 j hjτ ha
  replace O6 := not_not.1 (legThm_out hωH O6 j hjτ ha)
  replace O7 := not_not.1 (legThm_out hωH O7 j hjτ ha)
  have hg := hN.guard
  unfold Run.guard at hg
  rw [hgp] at hg
  obtain ⟨hroot, ⟨hgap, -⟩, -⟩ := hg
  have hel := (Leg.sizes hε L hadm).2.2 j j le_rfl hj
  have hexp : Real.exp (-L.el j) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hel.1])
  have hr0 := Real.sqrt_nonneg (L.p / L.uSize)
  have hdev := legThm_dev_nonneg hadm hε hj
  obtain ⟨hhi, hgl⟩ := legThm_high hadm hok hgp
    (fun l _ S' d s cut G G' => Hc l S' d s cut G G') hCh1 hCh2 hCh3 hj hN
  refine hjbad ⟨?_, hN⟩
  exact
    { alive := ha
      root := hroot
      gap := hgap
      gap_short := by
        have h1 := mul_nonneg (Real.exp_pos (-L.el j)).le hc.gap.1
        have h2 := mul_nonneg (sub_nonneg.2 hexp) (sq_nonneg S.gp.q)
        have h3 := mul_nonneg hC1.le hr0
        have h4 := mul_le_mul_of_nonneg_right g1 hr0
        exact continuationTheoremSteps_opNorm_mono O1 (by linarith) (by linarith)
      emp := i9_empErr_mono O2 (by linarith [mul_le_mul_of_nonneg_right g2 hr0])
      form := O6
      cells := O7
      moments := fun i hi => (hN.ceil i hi).trans (hK i hi)
      high := hhi
      global := hgl
      entry := fun x z => by
        have h1 := mul_le_mul_of_nonneg_right g3 hdev
        have h2 := not_lt.1 fun h => O3 ⟨x, z, h⟩
        exact h2.trans (by linarith)
      pair := fun i hi => by
        have h1 := (((Leg.sizes hε L hadm).2.2 i j hi hj).2).1
        unfold Leg.el at h1
        exact continuationTheoremSteps_massPair_mono (O4 i hi)
          (mul_le_mul_of_nonneg_right g4 hr0) (by linarith)
      logy := fun x => by
        have h1 := mul_le_mul_of_nonneg_right g5 hdev
        have h2 := not_lt.1 fun h => O5 ⟨x, h⟩
        exact h2.trans h1 }

end AndersonEdge
