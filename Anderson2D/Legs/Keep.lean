module

public import Anderson2D.Legs.PathEst
public import Anderson2D.Return.Locality
public import Anderson2D.Fourier.Torus

/-!
# A kept space along the legs

(25.3) [low:A:3]: the kept bound of a real space along all legs and across remote jumps.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif

noncomputable section

namespace Anderson2D.RLists

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The length in nodes of leg `i`. -/
def legLen (R : LegRun l n Ωs) (i : ℕ) : ℕ := R.ret (i + 1) - R.ret i

/-- The time of the end of leg `i`. -/
def legEnd (R : LegRun l n Ωs) (i : ℕ) : ℝ := gridTime (R.leg 0).g (R.ret (i + 1))

/-- (10.24) on leg `i`: at every node of the leg floor `e^{−εT_i/2}` and coefficient `H`, and at
its end `T_i^−` coefficient `2H/5`. -/
def LegKept {md : ℕ} (R : LegRun l n Ωs) (S : Matrix (Site l) (Fin md) ℝ) (H ε : ℝ) (i : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  (∀ j ≤ legLen R i, KeptBound ((R.leg i).dat ω j) S (Real.exp (-(ε * legEnd R i / 2))) H) ∧
    KeptBound ((R.leg i).dat ω (legLen R i)) S (Real.exp (-(ε * legEnd R i / 2))) (2 * H / 5)

/-- (10.22) on the columns of `S` across the return after leg `i`: the conclusion of
`transfer_locality` for supports at distance at least `e^{8T_i}` from the accepted supports. -/
def JumpClose {md : ℕ} (R : LegRun l n Ωs) (S : Matrix (Site l) (Fin md) ℝ) (δ : ℝ) (i : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  let d := (R.leg i).dat ω (legLen R i)
  let ds := (R.leg (i + 1)).dat ω 0
  let e := Real.exp (-(δ * Real.exp (legEnd R i)))
  ∀ θ : Fin md → ℝ, |Rq ds (colVec S θ) - Rq d (colVec S θ)| ≤ e * l2sq (colVec S θ) ∧
    |Fq ds (colVec S θ) ^ (1 / 4 : ℝ) - Fq d (colVec S θ) ^ (1 / 4 : ℝ)| ≤
      e * Real.sqrt (l2sq (colVec S θ))

/-! ### One leg -/

/-- The kept bounds are monotone in the floor and in the coefficient. -/
private theorem keep_mono {md : ℕ} {d : RespData l} {S : Matrix (Site l) (Fin md) ℝ}
    {lo lo' H H' : ℝ} (h1 : lo' ≤ lo) (h2 : H ≤ H') (h : KeptBound d S lo H) :
    KeptBound d S lo' H' := fun θ =>
  ⟨(mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (h θ).1,
    (h θ).2.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))⟩

/-- Grid times increase. -/
private theorem keep_time_mono (g : GridNodes n) : Monotone (gridTime g) := fun _ _ h =>
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right _ h))

/-- Grid times are nonnegative. -/
private theorem keep_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  have h : gridTime g 0 = 0 := by
    rw [← g.time_zero]
    unfold gridTime
    congr 1
  exact h ▸ keep_time_mono g (Nat.zero_le k)

/-- The masses of a state of the guard are positive. -/
private theorem keep_mass_pos {r : Run l n Ωs} (hB : r.BaseOK) (hγ : 0 < r.γ)
    {ω : GridSpace (Site l) n Ωs} {j : ℕ} (hg : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) (a : Site l) :
    0 < (r.dat ω j).mass a := by
  obtain ⟨hm, hβ, hν, -, -⟩ := dynGenR_state (r.H0 ω) r.E r.γ (r.st ω j).2 (r.t j) (hB.2 ω) hγ hg.1
  exact mul_pos (div_pos hβ hm) (pow_pos (hν.2.2 a) 2)

/-- (10.3)–(10.5) on leg `i` up to its last node, from the start bound with floor `b'` and
coefficient `H/2`: outside probability `C(1 + T_i)exp(Cm − cK)` given the past of `ret i`, a leg
that is alive to its end is kept. -/
private theorem keep_leg {ε H Ce ce : ℝ} (hε : 0 < ε)
    (R : LegRun l n Ωs) (hR : R.OK) (μ : Measure (GridSpace (Site l) n Ωs)) {i : ℕ}
    (hγ : (R.leg i).γ = (R.leg 0).γ) (τ : GridSpace (Site l) n Ωs → ℕ)
    (hstop : (R.leg i).IsStop τ) (halive : (R.leg i).AliveBefore τ)
    {md : ℕ} (S : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin md) ℝ)
    (h : ∀ τ' : GridSpace (Site l) n Ωs → ℕ, (R.leg i).IsStop τ' → (R.leg i).AliveBefore τ' →
      ∀ (b : ℝ) (A : Set (GridSpace (Site l) n Ωs)), 0 < b →
      (∀ ω ∈ A, KeptBound ((R.leg i).dat ω 0) (S ω) b (H / 2)) →
      ∀ g : ℝ, 0 ≤ g → (∀ ω j, j < τ' ω → (R.leg i).t j - (R.leg i).t 0 ≤ g) →
      JointFailureBound μ (gridPast (R.leg i).k₀)
        (A ∩ {ω | ∃ j < τ' ω, let a := (R.leg i).t j - (R.leg i).t 0
          ¬ (KeptBound ((R.leg i).dat ω j) (S ω) (b / 2 * Real.exp (-(ε / 8 * a))) H ∧
            (1 ≤ a → KeptBound ((R.leg i).dat ω j) (S ω) (b / 2 * Real.exp (-(ε / 8 * a)))
              (2 * H / 5)))})
        (Ce * (1 + g) * Real.exp (Ce * md - ce / (R.leg i).γ)))
    (hlong : gridTime (R.leg 0).g (R.ret i) + 1 ≤ legEnd R i)
    {b' : ℝ} (hb' : 0 < b')
    (hfloor : Real.exp (-(ε * legEnd R i / 2)) ≤ b' / 2 * Real.exp (-(ε / 8 * legEnd R i)))
    (B : Set (GridSpace (Site l) n Ωs))
    (hB : ∀ ω ∈ B, KeptBound ((R.leg i).dat ω 0) (S ω) b' (H / 2)) :
    JointFailureBound μ (gridPast (R.ret i))
      (B ∩ {ω | legLen R i < τ ω ∧ ¬ LegKept R (S ω) H ε i ω})
      (Ce * (1 + legEnd R i) * Real.exp (Ce * md - ce / (R.leg 0).γ)) := by
  obtain ⟨hret, hk0, hcom, -⟩ := hR
  have hk := hk0 i
  have hle : R.ret i ≤ R.ret (i + 1) := hret.monotone (Nat.le_succ i)
  have htj : ∀ j, (R.leg i).t j = gridTime (R.leg 0).g (R.ret i + j) := fun j => by
    rw [Run.t, hk, (hcom i).2.2.2.1]
  have hs0 := keep_time_nonneg (R.leg 0).g (R.ret i)
  have hrel : ∀ j ≤ legLen R i, (R.leg i).t j - (R.leg i).t 0 ≤ legEnd R i := fun j hj => by
    have h1 : gridTime (R.leg 0).g (R.ret i + j) ≤ legEnd R i :=
      keep_time_mono _ (by unfold legLen at hj; omega)
    rw [htj, htj, add_zero]
    linarith
  have hT0 : 0 ≤ legEnd R i := by linarith
  have hstop' : (R.leg i).IsStop fun ω => min (τ ω) (legLen R i + 1) := by
    refine ⟨fun j => ?_, fun ω => (Nat.add_le_add_left (min_le_left _ _) _).trans (hstop.2 ω)⟩
    by_cases hj : legLen R i + 1 ≤ j
    · have e : {ω | min (τ ω) (legLen R i + 1) ≤ j} = Set.univ :=
        Set.eq_univ_of_forall fun ω => (min_le_right _ _).trans hj
      rw [e]
      exact @MeasurableSet.univ _ (gridPast ((R.leg i).k₀ + j))
    · have e : {ω | min (τ ω) (legLen R i + 1) ≤ j} = {ω | τ ω ≤ j} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        omega
      rw [e]
      exact hstop.1 j
  have key := h _ hstop' (fun ω j hj => halive ω j (hj.trans_le (min_le_left _ _))) b' B hb' hB
    (legEnd R i) hT0 (fun ω j hj => hrel j (by have := hj.trans_le (min_le_right _ _); omega))
  rw [hk, hγ] at key
  intro E hE
  refine (measure_mono (Set.inter_subset_inter_right _ ?_)).trans (key E hE)
  rintro ω ⟨hωB, hlen, hbad⟩
  refine ⟨hωB, ?_⟩
  by_contra hnot
  have hcon : ∀ j < min (τ ω) (legLen R i + 1),
      KeptBound ((R.leg i).dat ω j) (S ω)
        (b' / 2 * Real.exp (-(ε / 8 * ((R.leg i).t j - (R.leg i).t 0)))) H ∧
      (1 ≤ (R.leg i).t j - (R.leg i).t 0 → KeptBound ((R.leg i).dat ω j) (S ω)
        (b' / 2 * Real.exp (-(ε / 8 * ((R.leg i).t j - (R.leg i).t 0)))) (2 * H / 5)) :=
    fun j hj => not_not.1 fun hc => hnot ⟨j, hj, hc⟩
  -- the floor of the leg
  have hfl : ∀ j ≤ legLen R i, Real.exp (-(ε * legEnd R i / 2)) ≤
      b' / 2 * Real.exp (-(ε / 8 * ((R.leg i).t j - (R.leg i).t 0))) := fun j hj =>
    hfloor.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left (hrel j hj) (by positivity)))) (by positivity))
  refine hbad ⟨fun j hj => ?_, ?_⟩
  · exact keep_mono (hfl j hj) le_rfl (hcon j (lt_min (hj.trans_lt hlen) (by omega))).1
  · refine keep_mono (hfl _ le_rfl) le_rfl
      ((hcon _ (lt_min hlen (Nat.lt_succ_self _))).2 ?_)
    rw [htj, htj, add_zero, show R.ret i + legLen R i = R.ret (i + 1) by unfold legLen; omega]
    change 1 ≤ legEnd R i - _
    linarith

/-! ### The legs -/

/-- **O3.** (25.3) [low:A:3] along the ordinary legs and across the remote jumps, for one real
space of any dimension fixed at the start and any accepted subcollections: one `H₀` for all legs;
given the past at the start of leg `i`, the kept bounds fail on leg `i` for the first time with
probability at most `C(1 + T_i)exp(Cm − cK)`. -/
def LegKeepStmt : Prop :=
  ∀ gp : GuardPar, 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac →
  ∀ aH D : ℝ, 0 < D → ∃ H₀ : ℝ, 1 ≤ H₀ ∧
  ∀ ε δ H : ℝ, 0 < ε → ε < 1 / 40 → 0 < δ → H₀ ≤ H →
  ∃ Ce ce γ₀ T₀ : ℝ, 1 ≤ Ce ∧ 0 < ce ∧ 0 < γ₀ ∧ 1 ≤ T₀ ∧
  ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
  ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (R : LegRun l n Ωs) (Ng : ℝ)
    (τs : ℕ → GridSpace (Site l) n Ωs → ℕ),
  R.OK → (∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) → (R.leg 0).γ ≤ γ₀ →
  T₀ ≤ legEnd R 0 → gridTime (R.leg 0).g (R.ret 0) + 1 ≤ legEnd R 0 →
  ∀ J : ℕ, (∀ i ≤ J, (R.leg i).IsStop (τs i) ∧ (R.leg i).AliveBefore (τs i)) →
  (∀ i < J, 10 * legEnd R i ≤ legEnd R (i + 1)) →
  ∀ (md : ℕ) (S : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin md) ℝ) (b : ℝ)
    (A : Set (GridSpace (Site l) n Ωs)), Measurable[gridPast (R.ret 0)] S →
  Real.exp (-(ε * legEnd R 0 / 4)) ≤ b →
  (∀ ω ∈ A, KeptBound ((R.leg 0).dat ω 0) (S ω) b (H / 2)) →
  ∀ i ≤ J, JointFailureBound (gridMeasure P) (gridPast (R.ret i))
    (A ∩ {ω | (∀ i' ≤ i, legLen R i' < τs i' ω) ∧ (∀ i' < i, JumpClose R (S ω) δ i' ω) ∧
      (∀ i' < i, LegKept R (S ω) H ε i' ω) ∧ ¬ LegKept R (S ω) H ε i ω})
    (Ce * (1 + legEnd R i) * Real.exp (Ce * md - ce / (R.leg 0).γ))

/-- (25.3) [low:A:3] for a real space along the legs. -/
theorem leg_keep (_h : PathEstStmt) : LegKeepStmt := by
  intro gp hgp aH D hD
  obtain ⟨H₀, hH₀, h⟩ := _h gp hgp aH D hD
  refine ⟨H₀, hH₀, fun ε δ H hε hε1 hδ hH => ?_⟩
  obtain ⟨Ce, ce, γ₀, hCe, hce, hγ₀, AF0, h⟩ := h (ε / 8) H (by positivity) (by linarith) hH
  obtain ⟨Tj, hTj⟩ := keptSpace_jump H ε δ (hH₀.trans hH) hε hδ
  refine ⟨Ce, ce, γ₀, max 1 (max (8 * Real.log 2 / ε) Tj), hCe, hce, hγ₀, le_max_left _ _, AF0,
    fun AF hAF => ?_⟩
  obtain ⟨N0, h⟩ := h AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ R Ng τs hR hRH hγ hT₀ hlong0 J hstop hratio md S b A hS hb hstart i hi
  have hT1 : ∀ i ≤ J, max 1 (max (8 * Real.log 2 / ε) Tj) ≤ legEnd R i := by
    intro i
    induction i with
    | zero => exact fun _ => hT₀
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hratio i (by omega)
      have h3 := (le_max_left _ _).trans h1
      linarith
  have hlog : ∀ i ≤ J, 8 * Real.log 2 ≤ ε * legEnd R i := fun i hi => by
    have h1 := ((le_max_left _ _).trans (le_max_right _ _)).trans (hT1 i hi)
    rw [div_le_iff₀ hε] at h1
    linarith
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have hγi : ∀ i, (R.leg i).γ = (R.leg 0).γ := fun i => (hR.2.2.1 i).2.1
  have hγpos : ∀ i, 0 < (R.leg i).γ := fun i => (hRH i).2.2.2.2.1.1
  have hSi : ∀ i, Measurable[gridPast (R.leg i).k₀] S := fun i => by
    rw [hR.2.1 i]
    exact hS.mono (gridPast_mono (hR.1.monotone (Nat.zero_le i))) le_rfl
  have hleg := fun i (hi : i ≤ J) => fun {b' : ℝ} => keep_leg (b' := b') hε R hR
    (gridMeasure P) (hγi i) (τs i) (hstop i hi).1 (hstop i hi).2 S
    fun τ' hτ' hτ'' b B hb hB g hg hlen =>
      h l n Ωs P (R.leg i) Ng τ' (hRH i) (by rw [hγi]; exact hγ) hτ' hτ'' md S b B (hSi i)
        hb hB g hg hlen
  rcases i with _ | i
  · -- the first leg
    have hb0 : 0 < b := (Real.exp_pos _).trans_le hb
    have key := hleg 0 hi hlong0 hb0 (by
      have h1 := hlog 0 hi
      calc Real.exp (-(ε * legEnd R 0 / 2))
          ≤ Real.exp (-(ε * legEnd R 0 / 4)) * Real.exp (-Real.log 2) *
              Real.exp (-(ε / 8 * legEnd R 0)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith)
        _ ≤ _ := by
            rw [← hhalf]
            gcongr
            linarith) A hstart
    intro E hE
    refine (measure_mono (Set.inter_subset_inter_right _ ?_)).trans (key E hE)
    rintro ω ⟨hωA, h1, -, -, h4⟩
    exact ⟨hωA, h1 0 le_rfl, h4⟩
  · -- a later leg: the jump after leg `i`
    have hi' : i ≤ J := by omega
    have hr := hratio i (by omega)
    have h1i := (le_max_left _ _).trans (hT1 i hi')
    have hlong : gridTime (R.leg 0).g (R.ret (i + 1)) + 1 ≤ legEnd R (i + 1) := by
      change legEnd R i + 1 ≤ _
      linarith
    have key := hleg (i + 1) hi hlong (Real.exp_pos (-(ε * legEnd R i))) (by
      have h1 := hlog i hi'
      have h2 := mul_le_mul_of_nonneg_left hr hε.le
      have h3 := Real.log_nonneg one_le_two
      rw [div_eq_mul_one_div (Real.exp _), hhalf, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith))
      (A ∩ {ω | (∀ i' ≤ i + 1, legLen R i' < τs i' ω) ∧
        (∀ i' < i + 1, JumpClose R (S ω) δ i' ω) ∧ ∀ i' < i + 1, LegKept R (S ω) H ε i' ω}) (by
      rintro ω ⟨-, h1, h2, h3⟩
      have ha := ((hstop i hi').2 ω _ (h1 i (Nat.le_succ i))).2
      have hb := ((hstop (i + 1) hi).2 ω 0 ((Nat.zero_le _).trans_lt (h1 (i + 1) le_rfl))).2
      exact hTj (legEnd R i) (((le_max_right _ _).trans (le_max_right _ _)).trans (hT1 i hi')) l
        _ _ (S ω) (keep_mass_pos (hRH i).2.1 (hγpos i) ha)
        (keep_mass_pos (hRH (i + 1)).2.1 (hγpos (i + 1)) hb)
        (fun θ => (h2 i (Nat.lt_succ_self i) θ).1) (fun θ => (h2 i (Nat.lt_succ_self i) θ).2)
        (h3 i (Nat.lt_succ_self i)).2)
    intro E hE
    refine (measure_mono (Set.inter_subset_inter_right _ ?_)).trans (key E hE)
    rintro ω ⟨hωA, h1, h2, h3, h4⟩
    exact ⟨⟨hωA, h1, h2, h3⟩, h1 _ le_rfl, h4⟩

end Anderson2D.RLists
