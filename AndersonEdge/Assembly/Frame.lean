module

public import AndersonEdge.Assembly.Endpoints
public import AndersonEdge.Assembly.Path
public import AndersonEdge.Assembly.Rules
public import AndersonEdge.Assembly.Telescope
public import AndersonEdge.Lower.ForestLaw

/-!
# The frame of the proof of Proposition 15

§43 [sec:joint]: the path on a host, one step of the schedule, the last leg and the passage to the
native law, each with its prefix of constants, and (L) [eq:lower] from them.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The constants of the records from the constants of the legs and the constants that are chosen
after them, in the order of §43.1 [sub:joint-1]. Before the change at the end of a leg the low data
are those of its output with the gap `1/32`. -/
def stageOf (w : WarmConst) (x : ℕ → LegPar) (CG θ Cb : ℝ) (𝒲 : ListRule) (cV CL : ℝ) (C4 : ℕ → ℝ) :
    StageConst where
  c m := (x m).c
  k m := (x m).k
  Ck m := (x m).Ck
  cl m := nextLow (x m).c (x m).O (1 / 32)
  Chl m := (x m).Ch
  el m := (x m).e + (x m).eM
  Cl m := (x m).O.C
  CD m := (x m).CD
  CG := CG
  θ := θ
  Cb := Cb
  e m := (x m).e
  rule := 𝒲
  cV := cV
  CL := CL
  C4 := C4
  w := w

/-- The rule `𝒲` contains the lists and the tests of `𝒲₀`. -/
def ListRule.Sub (𝒲₀ 𝒲 : ListRule) : Prop :=
  (∀ H l, 𝒲₀.fam H l ⊆ 𝒲.fam H l) ∧ ∀ H τ l c, 𝒲₀.bad H τ l c ⊆ 𝒲.bad H τ l c

/-- The lists and the tests of two rules. -/
def ListRule.union (𝒲 𝒲' : ListRule) : ListRule :=
  ⟨𝒲.κ + 𝒲'.κ, fun H l => 𝒲.fam H l ∪ 𝒲'.fam H l, fun H τ l c => 𝒲.bad H τ l c ∪ 𝒲'.bad H τ l c⟩

/-- The union contains both rules. -/
theorem ListRule.sub_union (𝒲 𝒲' : ListRule) :
    𝒲.Sub (𝒲.union 𝒲') ∧ 𝒲'.Sub (𝒲.union 𝒲') :=
  ⟨⟨fun _ _ => Set.subset_union_left, fun _ _ _ _ => Set.subset_union_left⟩,
    fun _ _ => Set.subset_union_right, fun _ _ _ _ => Set.subset_union_right⟩

/-- The inclusion of rules of lists is transitive, §43.2 [sub:joint-2]. -/
theorem ListRule.Sub.trans {𝒲₁ 𝒲₂ 𝒲₃ : ListRule} (h : 𝒲₁.Sub 𝒲₂) (h' : 𝒲₂.Sub 𝒲₃) : 𝒲₁.Sub 𝒲₃ :=
  ⟨fun H l => (h.1 H l).trans (h'.1 H l), fun H τ l c => (h.2 H τ l c).trans (h'.2 H τ l c)⟩

/-- A list with better constants. -/
theorem primaryList_mono {l : ℕ} [NeZero l] {k : ℕ} {h u c c' C C' : ℝ}
    {S : Matrix (Site l) (Fin k) ℝ} (hS : PrimaryList h u c C S) (hc : c' ≤ c) (hC : C ≤ C')
    (hu : 0 ≤ u) : PrimaryList h u c' C' S := by
  obtain ⟨h1, h2, z, h3, h4⟩ := hS
  refine ⟨h1, h2, z, h3, fun i j => ⟨?_, (h4 i j).2.trans (by gcongr)⟩⟩
  refine le_trans ?_ (h4 i j).1
  have := mul_le_mul_of_nonneg_right hc (abs_nonneg (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)))
  linarith

/-- The union of two admissible rules is admissible: at the length `k ≥ 1` the number of lists is at
most `e^{κ(1+ρ)k log u} + e^{κ'(1+ρ)k log u}`, and the failures of the tests add. -/
theorem ListRule.Ok.union {𝒲 𝒲' : ListRule} (h : 𝒲.Ok) (h' : 𝒲'.Ok) : (𝒲.union 𝒲').Ok := by
  obtain ⟨hκ, u₁, h⟩ := h
  obtain ⟨hκ', u₂, h'⟩ := h'
  refine ⟨by change 1 ≤ 𝒲.κ + 𝒲'.κ; linarith, max (Real.exp 1) (max u₁ u₂), fun H l _ hu => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨hu0, hu1, hu2⟩ := hu
  have hup : 0 < H.u := (Real.exp_pos 1).trans_le hu0
  have hlog : 1 ≤ Real.log H.u := (Real.le_log_iff_exp_le hup).2 hu0
  have hD : 0 < scaleD H.u ^ (-(4 / 100) : ℝ) := by
    unfold scaleD; exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hup _) _
  have h1 := h H l hu1
  have h2 := h' H l hu2
  refine ⟨?_, ?_, fun ρ hρ x₀ k => ?_, fun τ hτ hfine c => ?_⟩
  · rintro s (hs | hs)
    · refine ⟨(h1.len s hs).1, (h1.len s hs).2.trans ?_⟩
      change _ ≤ (𝒲.κ + 𝒲'.κ) * H.u * _
      gcongr; linarith
    · refine ⟨(h2.len s hs).1, (h2.len s hs).2.trans ?_⟩
      change _ ≤ (𝒲.κ + 𝒲'.κ) * H.u * _
      gcongr; linarith
  · rintro s (hs | hs)
    · exact primaryList_mono (h1.cols s hs) (inv_anti₀ (by linarith)
        (by change 𝒲.κ ≤ 𝒲.κ + 𝒲'.κ; linarith)) (by change 𝒲.κ ≤ 𝒲.κ + 𝒲'.κ; linarith) hup.le
    · exact primaryList_mono (h2.cols s hs) (inv_anti₀ (by linarith)
        (by change 𝒲'.κ ≤ 𝒲.κ + 𝒲'.κ; linarith)) (by change 𝒲'.κ ≤ 𝒲.κ + 𝒲'.κ; linarith) hup.le
  · have e : {s ∈ (𝒲.union 𝒲').fam H l | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} =
        {s ∈ 𝒲.fam H l | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} ∪
          {s ∈ 𝒲'.fam H l | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} := by
      ext s
      change (s ∈ 𝒲.fam H l ∨ s ∈ 𝒲'.fam H l) ∧ _ ↔ _ ∨ _
      simp only [Set.mem_ofPred_eq]
      tauto
    obtain ⟨f1, c1⟩ := h1.count ρ hρ x₀ k
    obtain ⟨f2, c2⟩ := h2.count ρ hρ x₀ k
    rw [e]
    refine ⟨f1.union f2, ?_⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have e1 : {s ∈ 𝒲.fam H l | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} = ∅ :=
        Set.eq_empty_of_forall_notMem fun s hs => by
          have := (h1.len s hs.1).1
          have := hs.2.1
          omega
      have e2 : {s ∈ 𝒲'.fam H l | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} = ∅ :=
        Set.eq_empty_of_forall_notMem fun s hs => by
          have := (h2.len s hs.1).1
          have := hs.2.1
          omega
      rw [e1, e2, Set.union_empty, Set.ncard_empty, Nat.cast_zero]
      exact (Real.exp_pos _).le
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hn : (({s ∈ 𝒲.fam H l | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} ∪
          {s ∈ 𝒲'.fam H l | s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀}).ncard : ℝ) ≤
            Real.exp (𝒲.κ * (1 + ρ) * k * Real.log H.u) +
              Real.exp (𝒲'.κ * (1 + ρ) * k * Real.log H.u) :=
        (by exact_mod_cast Set.ncard_union_le _ _ : (_ : ℝ) ≤ _).trans (add_le_add c1 c2)
      refine hn.trans ?_
      have hz : 1 ≤ (1 + ρ) * k * Real.log H.u := by
        have : 1 ≤ (1 + ρ) * k := by nlinarith
        nlinarith
      obtain ⟨z, hzd⟩ : ∃ z, z = (1 + ρ) * k * Real.log H.u := ⟨_, rfl⟩
      rw [← hzd] at hz
      have g1 : 𝒲.κ * (1 + ρ) * k * Real.log H.u = 𝒲.κ * z := by rw [hzd]; ring
      have g2 : 𝒲'.κ * (1 + ρ) * k * Real.log H.u = 𝒲'.κ * z := by rw [hzd]; ring
      have g3 : (𝒲.union 𝒲').κ * (1 + ρ) * k * Real.log H.u = 𝒲.κ * z + 𝒲'.κ * z := by
        change (𝒲.κ + 𝒲'.κ) * (1 + ρ) * k * Real.log H.u = _; rw [hzd]; ring
      rw [g1, g2, g3, Real.exp_add]
      have k1 : 2 ≤ Real.exp (𝒲.κ * z) := by nlinarith [Real.add_one_le_exp (𝒲.κ * z)]
      have k2 : 2 ≤ Real.exp (𝒲'.κ * z) := by nlinarith [Real.add_one_le_exp (𝒲'.κ * z)]
      nlinarith [mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 k2)]
  · obtain ⟨m1, p1, r1⟩ := h1.tests τ hτ hfine c
    obtain ⟨m2, p2, r2⟩ := h2.tests τ hτ hfine c
    refine ⟨m1.union m2, (measure_union_le _ _).trans ((add_le_add p1 p2).trans (le_of_eq ?_)),
      fun X X' hX => or_congr (r1 X X' hX) (r2 X X' hX)⟩
    rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) (Real.exp_pos _).le)
      (mul_nonneg (by linarith) (Real.exp_pos _).le), ← add_mul]
    rfl

/-- The low data at `s_w` from which the schedule starts: admissible, with the gap `1/16`, with the
low orders for `lastLevel` returns, and with `C_lab` and `a_H` at least one: then the sites, the cut
points and the norm of the operators of the path are in the ranges of a leg. -/
structure LegLow.First (c : LegLow) : Prop where
  /-- The low data are admissible. -/
  ok : c.Ok
  /-- The gap at the start. -/
  gap : c.qin ≤ 1 / 16
  /-- The low orders. -/
  low : c.low = lowOrders lastLevel
  /-- The constants of the labels and of the crude norm. -/
  room : 1 ≤ c.Clab ∧ 1 ≤ c.aH

/-- The legs of the schedule from `s_w` to `T`: `10⁸ + 503` legs with the order rule `up`, the rule
`R` of the ceilings after a return, the failure power `D` and `C_J = 11 + 2J_ref`. -/
def LegsOk (up : ℕ → ℕ) (R : LegRule) (J D : ℝ) (x : ℕ → LegPar) : Prop :=
  (x 0).c.First ∧ (∀ m ≤ lastLevel + 1, (x m).Ok (11 + 2 * J) D) ∧
    ∀ m < lastLevel + 1, (x m).Step up R m (x (m + 1))

/-- The legs `x` have the constants `y` before the errors, and all their empirical errors are at
most `t`. -/
def LegsFit (up : ℕ → ℕ) (R : LegRule) (J D : ℝ) (y : ℕ → LegCore) (t : ℝ) (x : ℕ → LegPar) :
    Prop :=
  LegsOk up R J D x ∧ (∀ m, (x m).toLegCore = y m) ∧
    ∀ m ≤ lastLevel + 1, (x m).e + 2 * (x m).eM ≤ t

/-- The constants of the legs before the errors: for every bound of the empirical errors there are
legs with these constants. So a constant that depends on `y` only may be followed by a bound of the
errors, §43.1 [sub:joint-1]. -/
def CoresOk (up : ℕ → ℕ) (R : LegRule) (J D : ℝ) (y : ℕ → LegCore) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ x : ℕ → LegPar, LegsFit up R J D y t x

/-- At every stage the low orders are those for the returns that remain, §43.1 [sub:joint-1]. -/
theorem LegsOk.lists {up : ℕ → ℕ} {R : LegRule} {J D : ℝ} {x : ℕ → LegPar}
    (hx : LegsOk up R J D x) :
    ∀ m ≤ lastLevel + 1, (x m).c.low = lowOrders (returnsLeft m) := by
  intro m
  induction m with
  | zero => exact fun _ => by rw [returnsLeft_ends.1]; exact hx.1.low
  | succ m ih =>
    intro hm
    rw [(hx.2.2 m (by omega)).low]
    exact R.next_low _ (ih (by omega))

/-- Every leg of the schedule has `C_lab, a_H ≥ 1`: the first constant is kept, and the second one
grows by one at every change. -/
theorem LegsOk.room {up : ℕ → ℕ} {R : LegRule} {J D : ℝ} {x : ℕ → LegPar}
    (hx : LegsOk up R J D x) : ∀ m ≤ lastLevel + 1, 1 ≤ (x m).c.Clab ∧ 1 ≤ (x m).c.aH := by
  intro m
  induction m with
  | zero => exact fun _ => hx.1.room
  | succ m ih =>
    intro hm
    obtain ⟨h3, h4⟩ := ih (by omega)
    obtain ⟨h5, h6⟩ := R.next_room m (x m).c (x m).O
    rw [(hx.2.2 m (by omega)).low, h5, h6]
    exact ⟨h3, by linarith⟩

/-- The constant `Γ` of the forest at the power `A₀ + 10`, (31.9) [eq:R9]. -/
def forestRate (A₀ : ℝ) : ℝ := 4 * (A₀ + 10 + 20)

/-- **The path on a host and its start at `s_w`.** First the low data at `s_w`, the powers, the rate
of the charges, the sites at which the columns of the lists may be placed and the constants of the
estimates at `s_w`, then the high order, then the empirical error below a bound, then the rule of
the protected lists and of the tests of the sites, then the constant of the frames and the
thresholds of the constants of the lists, then the smallness of the sizes, then `c_*`, then the
grid, then `u`; the path is constructed last. -/
def PathStmt : Prop :=
  ∀ A₀ J : ℝ, 10 ≤ A₀ → 1 ≤ J → ∃ (a κ Cb₀ CG₀ : ℝ) (𝒞 : SiteFam)
    (w : WarmConst) (c : LegLow) (Ckw : ℕ → ℝ), 0 < a ∧ 0 < κ ∧ 𝒞.Ok κ ∧ w.Ok κ ∧ c.First ∧
    ∀ k : ℕ, ∃ q₁ : ℝ, 0 < q₁ ∧ ∀ e₀ : ℝ, 0 < e₀ → e₀ ≤ q₁ →
    ∀ 𝒲 : ListRule, 𝒲.Ok →
    ∃ cV CL₀ C4₀ : ℝ, 0 < cV ∧ ∀ K : StageConst, K.c 0 = c → K.k 0 = k → K.Ck 0 = Ckw k →
    K.e 0 = e₀ → K.w = w → K.rule = 𝒲 → K.cV = cV → Cb₀ ≤ K.Cb → CG₀ ≤ K.CG → CL₀ ≤ K.CL →
    C4₀ ≤ K.C4 0 →
    ∀ ε D : ℝ, 0 < ε → 0 < D → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ cs : ℝ, 0 < cs → cs ≤ c₀ → ∀ N0 AF : ℝ,
    ∃ η₁ u₀ : ℝ, 0 < η₁ ∧ ∀ (H : HostPar) (l : ℕ) [NeZero l], u₀ ≤ H.u →
    HostParams cs J η₁ H.u H.T H.M H.d l →
    ∃ (kt n : ℕ) (_ : NeZero kt) (Ωs : Fin (n + 1) → Type) (_ : ∀ k, MeasurableSpace (Ωs k))
      (Q : AsmPath l kt n Ωs), Q.Ok K H A₀ κ 𝒞 a ε N0 AF D ∧
      gridMeasure Q.P {ω | Q.Rec K H 0 ω}ᶜ ≤ ENNReal.ofReal (Real.exp (-((A₀ + 5) * H.T)))

/-- The constants after the orders of the legs in the order of steps 3 and 4 of §43.1 [sub:joint-1],
for a statement `S` on a path and its legs: `θ`, the constant of the entries, a bound of the
empirical errors, the legs `x` with errors below it, the rule of the protected lists and of the
tests, which contains the lists and the tests `𝒲₀` that the statement asks for, the constants of the
lists with the rule `g` for the ceilings along the stages, the rate `b` of (43.2) [eq:L45], the
smallness `ε` of the sizes, `c_*`, the grid, the rate `η` of `o(T)`, and the thresholds in `d` and
`u`. The host and the path are the last. The constant `C_G` and the rule `R` of the ceilings are
older than the constants `y` of the legs. -/
def AfterLegs (A₀ J κ : ℝ) (𝒞 : SiteFam) (w : WarmConst) (a D : ℝ) (up : ℕ → ℕ) (R : LegRule)
    (CG : ℝ) (y : ℕ → LegCore)
    (S : ∀ (_x : ℕ → LegPar) (_K : StageConst) (_H : HostPar) (_b _η : ℝ) {l kt n : ℕ} [NeZero l]
      [NeZero kt] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)], AsmPath l kt n Ωs →
        Prop) : Prop :=
  ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    ∃ Cb₀ : ℝ, ∀ Cb : ℝ, Cb₀ ≤ Cb → ∃ tol : ℝ, 0 < tol ∧ ∀ x : ℕ → LegPar,
    LegsFit up R J D y tol x → ∃ 𝒲₀ : ListRule, 𝒲₀.Ok ∧ ∀ 𝒲 : ListRule, 𝒲.Ok →
    𝒲₀.Sub 𝒲 → ∀ cV : ℝ, 0 < cV → ∃ (CL₀ C4₀ : ℝ) (g : ℝ → ℝ), ∀ (CL : ℝ) (C4 : ℕ → ℝ),
    CL₀ ≤ CL → C4₀ ≤ C4 0 → (∀ m, g (C4 m) ≤ C4 (m + 1)) → ∃ b₀ : ℝ, 0 < b₀ ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ cs : ℝ, 0 < cs → cs ≤ c₀ → ∃ AF₀ : ℝ, ∀ AF : ℝ, AF₀ ≤ AF →
    ∃ N₀ : ℝ, ∀ N0 : ℝ, N₀ ≤ N0 → ∀ η : ℝ, 0 < η → ∃ η₁ u₀ : ℝ, 0 < η₁ ∧
    ∀ (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs), u₀ ≤ H.u →
      HostParams cs J η₁ H.u H.T H.M H.d l →
      Q.Ok (stageOf w x CG θ Cb 𝒲 cV CL C4) H A₀ κ 𝒞 a ε N0 AF D →
      S x (stageOf w x CG θ Cb 𝒲 cV CL C4) H b η Q

/-- **The constants up to the legs**, steps 1 and 2 of §43.1 [sub:joint-1], for a statement `T` on
them: the failure power `D` of the legs and the order rule `up`; the powers of the path; the low
data at `s_w` and the output `O₀` of the first leg; the constant `C_G` of (34.4) [eq:L17], which
reads nothing of a later leg; the rule `R` of the ceilings after a return, which reads `C_G`; and
the constants `y` of all legs before the errors. A threshold is chosen for each of `D`, `up`, `C_G`
and `R`, and every larger value is allowed. -/
def LegsFrame (A₀ J : ℝ) (T : ∀ (_a _κ : ℝ) (_𝒞 : SiteFam) (_w : WarmConst) (_D : ℝ)
    (_up : ℕ → ℕ) (_R : LegRule) (_CG : ℝ) (_y : ℕ → LegCore), Prop) : Prop :=
  10 ≤ A₀ → 1 ≤ J → ∃ (D₀ : ℝ) (up₀ : ℕ → ℕ), ∀ (D : ℝ) (up : ℕ → ℕ), D₀ ≤ D →
    (∀ k, up₀ k ≤ up k) → ∀ (a κ : ℝ) (𝒞 : SiteFam) (w : WarmConst), 0 < a → 0 < κ →
    𝒞.Ok κ → w.Ok κ → ∀ (c₀ : LegLow) (O₀ : LegOut), c₀.First → O₀.Holds →
    ∃ CG₀ : ℝ, ∀ CG : ℝ, CG₀ ≤ CG → ∃ R₀ : LegRule, ∀ R : LegRule, R₀.Le R →
    ∀ y : ℕ → LegCore, (y 0).c = c₀ → (y 0).O = O₀ → CoresOk up R J D y → T a κ 𝒞 w D up R CG y

/-- Two statements hold with common constants up to the legs. -/
theorem LegsFrame.and {A₀ J : ℝ} {T T' : ∀ (_a _κ : ℝ) (_𝒞 : SiteFam) (_w : WarmConst) (_D : ℝ)
    (_up : ℕ → ℕ) (_R : LegRule) (_CG : ℝ) (_y : ℕ → LegCore), Prop}
    (h : LegsFrame A₀ J T) (h' : LegsFrame A₀ J T') :
    LegsFrame A₀ J fun a κ 𝒞 w D up R CG y =>
      T a κ 𝒞 w D up R CG y ∧ T' a κ 𝒞 w D up R CG y := by
  intro hA hJ
  obtain ⟨D₁, up₁, h⟩ := h hA hJ
  obtain ⟨D₂, up₂, h'⟩ := h' hA hJ
  refine ⟨max D₁ D₂, fun k => max (up₁ k) (up₂ k), fun D up hD hup a κ 𝒞 w ha hκ h𝒞 hw c₀ O₀ hc
    hO => ?_⟩
  obtain ⟨g₁, h⟩ := h D up ((le_max_left _ _).trans hD) (fun k => (le_max_left _ _).trans (hup k))
    a κ 𝒞 w ha hκ h𝒞 hw c₀ O₀ hc hO
  obtain ⟨g₂, h'⟩ := h' D up ((le_max_right _ _).trans hD)
    (fun k => (le_max_right _ _).trans (hup k)) a κ 𝒞 w ha hκ h𝒞 hw c₀ O₀ hc hO
  refine ⟨max g₁ g₂, fun CG hCG => ?_⟩
  obtain ⟨R₁, h⟩ := h CG ((le_max_left _ _).trans hCG)
  obtain ⟨R₂, h'⟩ := h' CG ((le_max_right _ _).trans hCG)
  exact ⟨R₁.max R₂, fun R hR y hc hO hy => ⟨h R ((R₁.le_max R₂).1.trans hR) y hc hO hy,
    h' R ((R₁.le_max R₂).2.trans hR) y hc hO hy⟩⟩

/-- A statement up to the legs implies another one, with the same thresholds. -/
theorem LegsFrame.imp {A₀ J : ℝ} {T T' : ∀ (_a _κ : ℝ) (_𝒞 : SiteFam) (_w : WarmConst) (_D : ℝ)
    (_up : ℕ → ℕ) (_R : LegRule) (_CG : ℝ) (_y : ℕ → LegCore), Prop} (h : LegsFrame A₀ J T)
    (hT : 10 ≤ A₀ → ∀ (a κ : ℝ) (𝒞 : SiteFam) (w : WarmConst) (D : ℝ) (up : ℕ → ℕ) (R : LegRule)
      (CG : ℝ) (y : ℕ → LegCore), 0 < a → 0 < κ → T a κ 𝒞 w D up R CG y →
        T' a κ 𝒞 w D up R CG y) : LegsFrame A₀ J T' := by
  intro hA hJ
  obtain ⟨D₀, up₀, h⟩ := h hA hJ
  refine ⟨D₀, up₀, fun D up hD hup a κ 𝒞 w ha hκ h𝒞 hw c₀ O₀ hc hO => ?_⟩
  obtain ⟨CG₀, h⟩ := h D up hD hup a κ 𝒞 w ha hκ h𝒞 hw c₀ O₀ hc hO
  refine ⟨CG₀, fun CG hCG => ?_⟩
  obtain ⟨R₀, h⟩ := h CG hCG
  exact ⟨R₀, fun R hR y hyc hyO hy => hT hA a κ 𝒞 w D up R CG y ha hκ (h R hR y hyc hyO hy)⟩

/-- The conclusion for one node of the schedule: a static event `St`, and for every family `𝒩` of
native events and every stage `m` the joint probability that the path has reached the stage `m`, the
record of the stage `m + 1` fails, and the static event, the native events and the event of the
forest hold. The factor `10` counts the classes of failures of a node. The guard of (43.2)
[eq:L45], with the same `𝒩`, defines the event of the forest. -/
def NodeBound (A₀ a : ℝ) (K : StageConst) (H : HostPar) (b _η : ℝ) {l kt n : ℕ} [NeZero l]
    [NeZero kt] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (Q : AsmPath l kt n Ωs) : Prop :=
  ∃ St : Set (GridSpace (Site l) n Ωs),
    gridMeasure Q.P Stᶜ ≤ 2 * ENNReal.ofReal (Real.exp (-((A₀ + 5) * H.T))) ∧
    ∀ 𝒩, Q.NatEvents H A₀ 𝒩 → ∀ m ≤ lastLevel,
      gridMeasure Q.P (Q.Reach K H m ∩ (Q.Reach K H (m + 1))ᶜ ∩ St ∩ (⋂ r, 𝒩 r) ∩
        Q.Forest K H 𝒩 a b (forestRate A₀)) ≤
      ENNReal.ofReal (10 * Real.exp (-((A₀ + 5) * H.T)))

/-- The conclusion for the ordinary levels: one family of native events, and the premises of §31.3
on the law of the path, with (43.2) [eq:L45] as the joint bound; the guard of the level `n` is the
record of the stage `n + 1`, with the estimates through the left limit, and the native event. -/
def ForestPremise (A₀ a : ℝ) (K : StageConst) (H : HostPar) (b _η : ℝ) {l kt n : ℕ} [NeZero l]
    [NeZero kt] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (Q : AsmPath l kt n Ωs) : Prop :=
  ∃ 𝒩, Q.NatEvents H A₀ 𝒩 ∧
    ∃ ℱ : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace (Site l) n Ωs)),
      (∀ r ≤ lastLevel, ℱ r = gridPast (Q.nd (r + 1))) ∧
      ForestLaw (gridMeasure Q.P) ℱ (schedLevels H.u Q.τ) Q.ds Q.B (Q.Fail K H) (Q.guard K H 𝒩) a b
        (actFloor H.u) (actFloor H.u / 128)

/-- The conclusion for the leg from `t₅₀₀` to `T`: the terminal native potential, in the unit of
the model, satisfies the four conclusions of (L) [eq:lower]. -/
def LastBound (A₀ Cm : ℝ) (K : StageConst) (H : HostPar) (_b η : ℝ) {l kt n : ℕ} [NeZero l]
    [NeZero kt] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (Q : AsmPath l kt n Ωs) : Prop :=
  gridMeasure Q.P (Q.Reach K H (lastLevel + 1) ∩ {ω | ¬ LowerGood H.M H.u (4 - H.d)
      (termVar H.M H.T) Cm (Real.exp (η * H.T)) fun x => √H.M * (nodePt Q.g H.u Q.n₀ n ω).1 x}) ≤
    ENNReal.ofReal (Real.exp (-((A₀ + 5) * H.T)))

/-- **One step of the schedule**, §43.4 [sub:joint-4]: the constants up to the legs, then those of
`AfterLegs`. The statement is one for all stages. -/
def NodeStmt : Prop :=
  ∀ A₀ J : ℝ, LegsFrame A₀ J fun a κ 𝒞 w D up R CG y =>
    AfterLegs A₀ J κ 𝒞 w a D up R CG y fun _ => NodeBound A₀ a

/-- **The estimate (43.2) [eq:L45] at every ordinary level**, with the same constants. -/
def RemovalStmt : Prop :=
  ∀ A₀ J : ℝ, LegsFrame A₀ J fun a κ 𝒞 w D up R CG y =>
    AfterLegs A₀ J κ 𝒞 w a D up R CG y fun _ => ForestPremise A₀ a

/-- **The leg from `t₅₀₀` to `T`**, §43.5 [sub:joint-5]. The moment constant reads the constants
of the legs before the errors only; it comes before `θ`, `c_*` and `η`. -/
def LastStmt : Prop :=
  ∀ A₀ J : ℝ, LegsFrame A₀ J fun a κ 𝒞 w D up R CG y => ∃ Cm : ℝ, 0 < Cm ∧
    AfterLegs A₀ J κ 𝒞 w a D up R CG y fun _ => LastBound A₀ Cm

/-- Legs with small errors fit to every larger bound. -/
theorem LegsFit.mono {up : ℕ → ℕ} {R : LegRule} {J D t t' : ℝ} {y : ℕ → LegCore}
    {x : ℕ → LegPar} (h : LegsFit up R J D y t x) (ht : t ≤ t') : LegsFit up R J D y t' x :=
  ⟨h.1, h.2.1, fun m hm => (h.2.2 m hm).trans ht⟩

/-- Two statements after the legs hold with common constants: every constant is chosen beyond the
two thresholds, in the same order. -/
theorem AfterLegs.and {A₀ J κ a D CG : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {y : ℕ → LegCore}
    {S S' : ∀ (_x : ℕ → LegPar) (_K : StageConst) (_H : HostPar) (_b _η : ℝ) {l kt n : ℕ} [NeZero l]
      [NeZero kt] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)], AsmPath l kt n Ωs → Prop}
    (h : AfterLegs A₀ J κ 𝒞 w a D up R CG y S) (h' : AfterLegs A₀ J κ 𝒞 w a D up R CG y S') :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y (@fun x K H b η _ _ _ _ _ _ _ Q =>
      S x K H b η Q ∧ S' x K H b η Q) := by
  obtain ⟨p₂, q₂, h⟩ := h
  obtain ⟨p₂', q₂', h'⟩ := h'
  refine ⟨min p₂ p₂', lt_min q₂ q₂', fun θ hθ hθ' => ?_⟩
  obtain ⟨p₃, h⟩ := h θ hθ (hθ'.trans (min_le_left _ _))
  obtain ⟨p₃', h'⟩ := h' θ hθ (hθ'.trans (min_le_right _ _))
  refine ⟨max p₃ p₃', fun Cb hCb => ?_⟩
  obtain ⟨t₁, s₁, h⟩ := h Cb ((le_max_left _ _).trans hCb)
  obtain ⟨t₂, s₂, h'⟩ := h' Cb ((le_max_right _ _).trans hCb)
  refine ⟨min t₁ t₂, lt_min s₁ s₂, fun x hx => ?_⟩
  obtain ⟨𝒲₁, w₁, h⟩ := h x (hx.mono (min_le_left _ _))
  obtain ⟨𝒲₂, w₂, h'⟩ := h' x (hx.mono (min_le_right _ _))
  refine ⟨𝒲₁.union 𝒲₂, w₁.union w₂, fun 𝒲 hW hW' cV hcV => ?_⟩
  obtain ⟨p₄, r₄, g, h⟩ := h 𝒲 hW ((𝒲₁.sub_union 𝒲₂).1.trans hW') cV hcV
  obtain ⟨p₄', r₄', g', h'⟩ := h' 𝒲 hW ((𝒲₁.sub_union 𝒲₂).2.trans hW') cV hcV
  refine ⟨max p₄ p₄', max r₄ r₄', fun t => max (g t) (g' t), fun CL C4 h1 h2 h3 => ?_⟩
  obtain ⟨p₅, q₅, h⟩ := h CL C4 ((le_max_left _ _).trans h1) ((le_max_left _ _).trans h2)
    fun m => (le_max_left _ _).trans (h3 m)
  obtain ⟨p₅', q₅', h'⟩ := h' CL C4 ((le_max_right _ _).trans h1) ((le_max_right _ _).trans h2)
    fun m => (le_max_right _ _).trans (h3 m)
  refine ⟨min p₅ p₅', lt_min q₅ q₅', fun b hb hb' => ?_⟩
  obtain ⟨p₆, q₆, h⟩ := h b hb (hb'.trans (min_le_left _ _))
  obtain ⟨p₆', q₆', h'⟩ := h' b hb (hb'.trans (min_le_right _ _))
  refine ⟨min p₆ p₆', lt_min q₆ q₆', fun ε hε hε' => ?_⟩
  obtain ⟨p₈, q₈, h⟩ := h ε hε (hε'.trans (min_le_left _ _))
  obtain ⟨p₈', q₈', h'⟩ := h' ε hε (hε'.trans (min_le_right _ _))
  refine ⟨min p₈ p₈', lt_min q₈ q₈', fun cs hcs hcs' => ?_⟩
  obtain ⟨r₆, h⟩ := h cs hcs (hcs'.trans (min_le_left _ _))
  obtain ⟨r₆', h'⟩ := h' cs hcs (hcs'.trans (min_le_right _ _))
  refine ⟨max r₆ r₆', fun AF hAF => ?_⟩
  obtain ⟨p₇, h⟩ := h AF ((le_max_left _ _).trans hAF)
  obtain ⟨p₇', h'⟩ := h' AF ((le_max_right _ _).trans hAF)
  refine ⟨max p₇ p₇', fun N0 hN0 η hη => ?_⟩
  obtain ⟨p₉, r₉, q₉, h⟩ := h N0 ((le_max_left _ _).trans hN0) η hη
  obtain ⟨p₉', r₉', q₉', h'⟩ := h' N0 ((le_max_right _ _).trans hN0) η hη
  refine ⟨min p₉ p₉', max r₉ r₉', lt_min q₉ q₉', fun H l kt n _ _ Ωs _ Q hu hH hQ => ?_⟩
  exact ⟨h H l kt n Ωs Q ((le_max_left _ _).trans hu)
      { hH with gap_le := hH.gap_le.trans (min_le_left _ _),
                side := hH.side.trans (min_le_left _ _) } hQ,
    h' H l kt n Ωs Q ((le_max_right _ _).trans hu)
      { hH with gap_le := hH.gap_le.trans (min_le_right _ _),
                side := hH.side.trans (min_le_right _ _) } hQ⟩

end AndersonEdge
