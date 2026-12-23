module

public import Anderson2D.Unif.Envelope
public import Anderson2D.Unif.RestartSitePairs
public import Anderson2D.Return.JointSteps
public import Anderson2D.Sharp.ScheduleRows
public import Anderson2D.Unif.Uniform

/-!
# The entries at the last time

(25.9) [low:A:9] and the scales of §§25.5, 25.6 at the last time.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe
open Anderson2D.Unif Anderson2D.Sharp

noncomputable section

namespace Anderson2D.RLists

/-- The entry bound (10.26) at level `i` with `Im ν > 0` gives `max(|ν|, 1/y) ≤ e^i`, `i ≥ 0` and
the envelope at level `i + c` with offset `c(1 + log 2)`, `c ≥ 0`. -/
private theorem lastEntry_cap {l : ℕ} [NeZero l] {d : RespData l} {i c : ℝ} (hc : 0 ≤ c)
    (hy : ∀ x, 0 < d.y x) (h : LogCapLe d i) :
    (∀ x, max ‖d.ν x‖ (1 / d.y x) ≤ Real.exp i) ∧
      EnvLe d (i + c) (c * (1 + Real.log 2)) := by
  have hsum : ∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp i := fun x =>
    (le_max_left _ _).trans ((le_max_right _ _).trans (h x x x))
  have h2 : (2 : ℝ) ≤ Real.exp i := (le_max_left _ _).trans (h 0 0 0)
  have hi : 0 ≤ i := by
    by_contra hcon
    have := Real.exp_lt_one_iff.2 (not_le.1 hcon)
    linarith
  have hν : ∀ x, ‖d.ν x‖ ≤ Real.exp i := fun x => by
    have : 0 ≤ 1 / d.y x := (one_div_pos.2 (hy x)).le
    linarith [hsum x]
  have hinv : ∀ x, 1 / d.y x ≤ Real.exp i := fun x => by
    linarith [hsum x, norm_nonneg (d.ν x)]
  refine ⟨fun x => max_le (hν x) (hinv x), fun x => ?_⟩
  have hmono : Real.exp i ≤ Real.exp (i + c) := Real.exp_le_exp.2 (by linarith)
  have hlog : 0 ≤ c * (1 + Real.log 2) :=
    mul_nonneg hc (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)])
  have hmono' : Real.exp i ≤ Real.exp (i + c + c * (1 + Real.log 2)) :=
    Real.exp_le_exp.2 (by linarith)
  refine ⟨max_le ?_ ((hinv x).trans hmono), max_le ((hν x).trans hmono') ?_⟩
  · exact ((Complex.im_le_norm _).trans (hν x)).trans hmono
  · exact Real.one_le_exp (by linarith)

/-- The field of a run inside its guard has positive imaginary part. -/
private theorem lastEntry_im_pos {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hg : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) (a : Site l) : 0 < (r.dat ω j).y a := by
  simp only [Run.guard, respGuardSet', Set.mem_ofPred_eq] at hg
  have h : ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ := hg.1
  have e : rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) = h.choose := by
    unfold rootField'
    exact dite_eq_left_of_eq_true (eq_true h)
  obtain ⟨q, hq⟩ := h.choose_spec
  change 0 < (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) a).im
  rw [e]
  exact hq.1.2.2 a

/-- The failure of the envelope at a node is an event of the past at that node. -/
private theorem lastEntry_env_meas {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j : ℕ) (t c : ℝ) :
    MeasurableSet[gridPast (r.k₀ + j)] {ω | ¬ EnvLe (r.dat ω j) t c} := by
  have hν := uniform_datν_meas r gp aH Ng N0 AF D h j
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
  refine MeasurableSet.compl (s := {ω | EnvLe (r.dat ω j) t c}) ?_
  unfold EnvLe
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun x => ?_
  have hx : Measurable fun ω => (r.dat ω j).ν x := (measurable_pi_apply x).comp hν
  have hy : Measurable fun ω => (r.dat ω j).y x := Complex.measurable_im.comp hx
  exact (measurableSet_le (hy.max (measurable_const.div hy)) measurable_const).inter
    (measurableSet_le (hx.norm.max measurable_const) measurable_const)

/-- **O6.** (25.9) [low:A:9]: from a restart at `i' ≥ log 𝔪` with the entry bound `i'`, the
logarithms of entries, field and reciprocal imaginary part stay below `35(1 + i') + C(√(1+a) + a√γ
+ log(2+a))` on the reached nodes; the envelope is proved from `restart_envelope` and is not a
premise. -/
theorem last_entry (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D : ℝ) (hD : 0 < D) (K0 K60 K120 κm κp : ℝ) (hκ : 0 < κm) (hκ' : κm ≤ κp)
    (sc : Schedule) (δ Amin : ℝ) (hsc : sc.Valid δ Amin) (hk : 264 < sc.k) (Ck : ℝ) :
    ∃ C cvol : ℝ, 0 < C ∧ 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' : ℕ) (i' : ℝ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)),
      RunHyps r gp aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ → r.AliveBefore τ →
      Real.log (1 / r.γ) ≤ i' → MeasurableSet[gridPast (r.k₀ + j')] A →
      (∀ ω ∈ A, j' < τ ω ∧ LogCapLe (r.dat ω j') i') →
      (∀ ω j, j' ≤ j → j < τ ω → (Gs j).Comparable κm κp (ellOf (r.dat ω j)) ∧
        (r.dat ω j).J 0 ≤ K0 ∧ (r.dat ω j).J 60 ≤ K60 ∧ (r.dat ω j).J 120 ≤ K120 ∧
        (r.dat ω j).J (2 * sc.k) ≤ Ck ∧ MatrixBounds sc (r.dat ω j) (r.t j) (Gs j)) →
      JointFailureBound (gridMeasure P) (gridPast (r.k₀ + j'))
        (A ∩ {ω | ∃ j, j' ≤ j ∧ j < τ ω ∧ ¬ LogCapLe (r.dat ω j)
          (35 * (1 + i') + C * (Real.sqrt (1 + (r.t j - r.t j')) +
            (r.t j - r.t j') * Real.sqrt r.γ + Real.log (2 + (r.t j - r.t j'))))})
        (2 * ((l : ℝ) ^ 2) ^ (-D)) := by
  obtain ⟨CX, hCX, cv1, hcv1, AF1, H1⟩ := restart_envelope gp hgp aH D hD
  obtain ⟨C, hC, cv2, hcv2, AF2, H2⟩ := restart_sitePairs gp hgp aH D CX hD hCX K0 K60 K120
    κm κp hκ hκ' sc δ Amin hsc hk Ck
  refine ⟨C, min cv1 cv2, hC, lt_min hcv1 hcv2, max AF1 AF2, fun AF hAF => ?_⟩
  obtain ⟨N1, H1⟩ := H1 AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, H2⟩ := H2 AF ((le_max_right _ _).trans hAF)
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ j' i' Gs A hR hvol hτ halive hlogi hA hstart hnode E hE
  classical
  have hγ : 0 < r.γ := hR.2.2.2.2.1.1
  have hR' : ∀ N, N ≤ max N1 N2 → RunHyps r gp aH Ng N AF D := fun N hN => by
    obtain ⟨h1, h2, h3, h4, ⟨g1, g2, g3, g4, g5⟩, h6, h7⟩ := hR
    exact ⟨h1, h2, h3, h4, ⟨g1, g2, g3, hN.trans g4, g5⟩, h6, h7⟩
  have hvol1 : pVol l ≤ cv1 / r.γ :=
    hvol.trans (div_le_div_of_nonneg_right (min_le_left _ _) hγ.le)
  have hvol2 : pVol l ≤ cv2 / r.γ :=
    hvol.trans (div_le_div_of_nonneg_right (min_le_right _ _) hγ.le)
  -- the envelope at node `j`, and the stop at its first failure
  set Env : GridSpace (Site l) n Ωs → ℕ → Prop := fun ω j =>
    EnvLe (r.dat ω j) (i' + CX * (Real.sqrt (1 + (r.t j - r.t j')) +
      (r.t j - r.t j') * Real.sqrt r.γ)) (CX * (1 + Real.log (2 + (r.t j - r.t j'))))
    with hEnv
  set S : GridSpace (Site l) n Ωs → Set ℕ := fun ω =>
    insert (τ ω) {j | j' ≤ j ∧ j < τ ω ∧ ¬ Env ω j} with hS
  set τ' : GridSpace (Site l) n Ωs → ℕ := fun ω => sInf (S ω) with hτ'
  have hle : ∀ ω, τ' ω ≤ τ ω := fun ω => Nat.sInf_le (Set.mem_insert _ _)
  have hmem : ∀ ω, τ' ω ∈ S ω := fun ω => Nat.sInf_mem ⟨τ ω, Set.mem_insert _ _⟩
  have hgood : ∀ ω j, j' ≤ j → j < τ' ω → Env ω j := by
    intro ω j hj hjτ
    by_contra hbad
    have : τ' ω ≤ j := Nat.sInf_le
      (Set.mem_insert_of_mem _ ⟨hj, hjτ.trans_le (hle ω), hbad⟩)
    omega
  have hiff : ∀ ω m, τ' ω ≤ m ↔
      τ ω ≤ m ∨ ∃ j, j ≤ m ∧ j' ≤ j ∧ j < τ ω ∧ ¬ Env ω j := by
    intro ω m
    constructor
    · intro h
      rcases hmem ω with h1 | h1
      · exact Or.inl (h1 ▸ h)
      · exact Or.inr ⟨τ' ω, h, h1⟩
    · rintro (h | ⟨j, hjm, h1⟩)
      · exact (hle ω).trans h
      · have : τ' ω ≤ j := Nat.sInf_le (Set.mem_insert_of_mem _ h1)
        exact this.trans hjm
  have hstop' : r.IsStop τ' := by
    refine ⟨fun m => ?_, fun ω => (Nat.add_le_add_left (hle ω) _).trans (hτ.2 ω)⟩
    have hset : {ω | τ' ω ≤ m} = {ω | τ ω ≤ m} ∪
        ⋃ j, ⋃ _ : j ≤ m, ⋃ _ : j' ≤ j, {ω | τ ω ≤ j}ᶜ ∩ {ω | ¬ Env ω j} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_compl_iff, not_le, exists_prop]
      exact hiff ω m
    rw [hset]
    refine (hτ.1 m).union (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj =>
      MeasurableSet.iUnion fun _ => ?_)
    have hmono : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + j) ≤ gridPast (r.k₀ + m) :=
      gridPast_mono (Nat.add_le_add_left hj _)
    exact hmono _ ((hτ.1 j).compl.inter (lastEntry_env_meas r gp aH Ng _ AF D hR j _ _))
  have halive' : r.AliveBefore τ' := fun ω j hj => halive ω j (hj.trans_le (hle ω))
  -- the restart node
  have hstart' : ∀ ω ∈ A, j' < τ ω ∧ (∀ x, max ‖(r.dat ω j').ν x‖ (1 / (r.dat ω j').y x) ≤
      Real.exp i') ∧ Env ω j' := by
    intro ω hω
    obtain ⟨hj, hcap⟩ := hstart ω hω
    have h := lastEntry_cap hCX.le (lastEntry_im_pos r ω j' (halive ω j' hj).2) hcap
    refine ⟨hj, h.1, ?_⟩
    have e1 : i' + CX * (Real.sqrt (1 + (r.t j' - r.t j')) +
        (r.t j' - r.t j') * Real.sqrt r.γ) = i' + CX := by
      rw [sub_self, add_zero, zero_mul, add_zero, Real.sqrt_one, mul_one]
    have e2 : CX * (1 + Real.log (2 + (r.t j' - r.t j'))) = CX * (1 + Real.log 2) := by
      rw [sub_self, add_zero]
    simp only [hEnv]
    rw [e1, e2]
    exact h.2
  have hstart'' : ∀ ω ∈ A ∩ E, j' < τ' ω ∧ LogCapLe (r.dat ω j') i' := by
    intro ω hω
    obtain ⟨hj, -, henv⟩ := hstart' ω hω.1
    refine ⟨?_, (hstart ω hω.1).2⟩
    rcases hmem ω with h1 | h1
    · omega
    · obtain ⟨h2, -, h3⟩ := h1
      refine lt_of_le_of_ne h2 fun heq => h3 ?_
      rw [← heq]
      exact henv
  have hcap := H2 l n Ωs P r Ng τ' j' i' Gs (A ∩ E) (hR' N2 (le_max_right _ _)) hvol2 hstop'
    halive' hlogi (hA.inter hE) hstart'' (fun ω j hj hjτ => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hnode ω j hj (hjτ.trans_le (hle ω))
      exact ⟨h1, h2, h3, h4, h5, h6, hgood ω j hj hjτ⟩)
  have henv := H1 l n Ωs P r Ng τ j' i' (A ∩ E) (hR' N1 (le_max_left _ _)) hvol1 hτ halive
    (hA.inter hE) (fun ω hω => ⟨(hstart' ω hω.1).1, (hstart' ω hω.1).2.1⟩)
  unfold CondFail at hcap henv
  set v : ℝ := ((l : ℝ) ^ 2) ^ (-D) with hv
  have hv0 : 0 ≤ v := Real.rpow_nonneg (sq_nonneg _) _
  have hAE : gridMeasure P (A ∩ E) ≤ gridMeasure P E := measure_mono Set.inter_subset_right
  rw [two_mul, ENNReal.ofReal_add hv0 hv0, add_mul]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
    (henv.trans (mul_le_mul_right hAE _)) (hcap.trans (mul_le_mul_right hAE _))))
  rintro ω ⟨hωE, hωA, j, hj, hjτ, hfail⟩
  by_cases h : ∃ j, j' ≤ j ∧ j < τ ω ∧ ¬ Env ω j
  · exact Or.inl ⟨⟨hωA, hωE⟩, h⟩
  · have e : τ' ω = τ ω := by
      rcases hmem ω with h1 | h1
      · exact h1
      · exact absurd ⟨τ' ω, h1⟩ h
    exact Or.inr ⟨⟨hωA, hωE⟩, j, hj, e ▸ hjτ, hfail⟩

/-- Any constant times a power of `log M` times `M^a` is eventually at most `M^b`, `a < b`. -/
private theorem lastEntry_eventually (C : ℝ) (n : ℕ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ M in Filter.atTop, C * Real.log M ^ n * M ^ a ≤ M ^ b := by
  have hC : 0 < |C| + 1 := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) (sub_pos.2 hab)).bound (inv_pos.2 hC)
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with M hM h1
  have hM0 : 0 < M := by linarith
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg h1
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hΛ n),
    Real.norm_of_nonneg (Real.rpow_nonneg hM0.le _), inv_mul_eq_div, le_div_iff₀ hC] at hM
  have h2 : C * Real.log M ^ n ≤ M ^ (b - a) := by
    refine le_trans ?_ hM
    rw [mul_comm (Real.log M ^ n)]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (pow_nonneg hΛ n)
  refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hM0.le a)).trans_eq ?_
  rw [← Real.rpow_add hM0, sub_add_cancel]

/-- The scales of §25.5 and §25.6 at the last time, for `K ≥ M/(2B(1 + Λ))`: the entry bound
(25.9) [low:A:9] and the terminal loss are `o(R/Λ)`, and the loss per dimension of O5 at `x =
MD^{−.00025}` is `o(1)` against `λ = MD^{−.00022}`, whose failure exponent dominates `p + n_*Λ +
k_*`. -/
theorem cen_last_rows {C₁ R B c₃ δ : ℝ} (hC₁ : 1 < C₁) (hR : 1 < R) (hB : 1 ≤ B) (hc : 0 < c₃)
    (hδ : 0 < δ) : ∀ᶠ M in Filter.atTop, ∀ K : ℝ, M / (2 * B * (1 + Real.log M)) ≤ K →
      let T := lastTime M
      let TJ := levelTime C₁ R M (cenJ C₁ R M)
      let Λ := Real.log M
      B * (1 + TJ + Λ + Real.sqrt (1 + T) + T / Real.sqrt K) ≤ δ * cenR c₃ M / Λ ∧
      B * (Λ + TJ + Real.sqrt T + T * Real.sqrt ((lastLen M + 1) / K)) ≤ δ * cenR c₃ M / Λ ∧
      B * (Λ + TJ + Real.sqrt (1 + T) + T / Real.sqrt K + T * lastLen M / K) +
          M * dPow M (-(25 / 100000)) ≤ δ * (M * dPow M (-(22 / 100000))) ∧
      ∀ p : ℝ, p ≤ 129 * M → B * (p + (1 + lastCount M) * Λ + lastLen M) ≤
        δ * ((M * dPow M (-(25 / 100000))) ^ 2 * K / T) := by
  have hB0 : 0 < B := by linarith
  have hR0 : 0 < R := by linarith
  set η : ℝ := δ * c₃ / (5000 * B) with hη
  set η' : ℝ := δ / (6 * B) with hη'
  have hη0 : 0 < η := by positivity
  have hη'0 : 0 < η' := by positivity
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    cen_schedule_eventually (ε := 1) one_pos (show (0 : ℝ) < C₁ by linarith) hR,
    lastEntry_eventually (4 * B / η) 2 (a := 18 / 10 ^ 9) (b := 1 / 2) (by norm_num),
    lastEntry_eventually (R / η) 1 (a := 0) (b := 118 / 10 ^ 9) (by norm_num),
    lastEntry_eventually (8 * B / η) 2 (a := 0) (b := 2 / 10 ^ 9) (by norm_num),
    lastEntry_eventually (6 / δ) 0 (a := 0) (b := 3 / 10 ^ 9) (by norm_num),
    lastEntry_eventually (4 * B / η') 1 (a := 22 / 10 ^ 9) (b := 1 / 2) (by norm_num),
    lastEntry_eventually (R / η') 0 (a := 0) (b := 114 / 10 ^ 9) (by norm_num),
    lastEntry_eventually (4 * B / η') 1 (a := 0) (b := 8 / 10 ^ 9) (by norm_num),
    lastEntry_eventually (532 * B ^ 2 / δ) 1 (a := 40 / 10 ^ 9) (b := 1) (by norm_num),
    lastEntry_eventually 1 1 (a := 0) (b := 155 / 10 ^ 9) (by norm_num)]
    with M hM4 hΛ1 hsch h1 h2 h3 h4 h5 h6 h7 h8 h9 K hK
  intro T TJ Λ
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hΛ : 1 ≤ Λ := hΛ1
  have hΛ0 : 0 < Λ := by linarith
  -- the unit `u = D^{.00001}` and `s = √M`
  set u : ℝ := M ^ ((1 : ℝ) / 10 ^ 9) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hM0 _
  have hpow : ∀ k : ℕ, M ^ ((k : ℝ) / 10 ^ 9) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_mul_natCast hM0.le]
    congr 1
    ring
  have hd : ∀ (k : ℕ) (x : ℝ), x = -((k : ℝ) / 100000) → dPow M x = (u ^ k)⁻¹ := by
    intro k x hx
    rw [← hpow k, ← Real.rpow_neg hM0.le]
    unfold dPow Transmission.transD
    rw [← Real.rpow_mul hM0.le, hx]
    congr 1
    ring
  set s : ℝ := Real.sqrt M with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = M := Real.mul_self_sqrt hM0.le
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hM1
  have hs2 : 2 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hsr : M ^ ((1 : ℝ) / 2) = s := (Real.sqrt_eq_rpow M).symm
  rw [show (18 : ℝ) / 10 ^ 9 = ((18 : ℕ) : ℝ) / 10 ^ 9 by norm_num, hpow, hsr] at h1
  rw [show (118 : ℝ) / 10 ^ 9 = ((118 : ℕ) : ℝ) / 10 ^ 9 by norm_num, hpow, Real.rpow_zero,
    mul_one, pow_one] at h2
  rw [show (2 : ℝ) / 10 ^ 9 = ((2 : ℕ) : ℝ) / 10 ^ 9 by norm_num, hpow, Real.rpow_zero,
    mul_one] at h3
  rw [show (3 : ℝ) / 10 ^ 9 = ((3 : ℕ) : ℝ) / 10 ^ 9 by norm_num, hpow, Real.rpow_zero,
    mul_one, pow_zero, mul_one] at h4
  rw [show (22 : ℝ) / 10 ^ 9 = ((22 : ℕ) : ℝ) / 10 ^ 9 by norm_num, hpow, hsr, pow_one] at h5
  rw [show (114 : ℝ) / 10 ^ 9 = ((114 : ℕ) : ℝ) / 10 ^ 9 by norm_num, hpow, Real.rpow_zero,
    mul_one, pow_zero, mul_one] at h6
  rw [show (8 : ℝ) / 10 ^ 9 = ((8 : ℕ) : ℝ) / 10 ^ 9 by norm_num, hpow, Real.rpow_zero,
    mul_one, pow_one] at h7
  rw [show (40 : ℝ) / 10 ^ 9 = ((40 : ℕ) : ℝ) / 10 ^ 9 by norm_num, hpow, Real.rpow_one,
    pow_one] at h8
  rw [show (155 : ℝ) / 10 ^ 9 = ((155 : ℕ) : ℝ) / 10 ^ 9 by norm_num, hpow, Real.rpow_zero,
    mul_one, pow_one, one_mul] at h9
  change 4 * B / η * Λ ^ 2 * u ^ 18 ≤ s at h1
  change R / η * Λ ≤ u ^ 118 at h2
  change 8 * B / η * Λ ^ 2 ≤ u ^ 2 at h3
  change 4 * B / η' * Λ * u ^ 22 ≤ s at h5
  change 4 * B / η' * Λ ≤ u ^ 8 at h7
  change 532 * B ^ 2 / δ * Λ * u ^ 40 ≤ M at h8
  change Λ ≤ u ^ 155 at h9
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hη0] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hη0] at h2 h3
  rw [div_le_iff₀ hδ] at h4
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hη'0] at h5
  rw [div_le_iff₀ hη'0] at h6
  rw [div_mul_eq_mul_div, div_le_iff₀ hη'0] at h7
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hδ] at h8
  -- the times and the list lengths
  have hT : T = M / u ^ 10 := by
    change M * dPow M (-(1 / 10000)) = _
    rw [hd 10 _ (by norm_num), div_eq_mul_inv]
  have hT0 : 0 < T := by rw [hT]; positivity
  have hu1 : 1 ≤ u := Real.one_le_rpow hM1 (by norm_num)
  have hTM : T ≤ M := by
    rw [hT]
    exact div_le_self hM0.le (one_le_pow₀ hu1)
  have hTJ : TJ ≤ R * M / u ^ 136 := by
    obtain ⟨-, -, -, -, h, -⟩ := hsch
    change TJ / T < R * dPow M (-(126 / 100000)) at h
    rw [hd 126 _ (by norm_num), div_lt_iff₀ hT0, hT] at h
    refine h.le.trans_eq ?_
    rw [show (136 : ℕ) = 126 + 10 by norm_num, pow_add]
    field_simp
  have hn : (lastCount M : ℝ) ≤ 2 * M / u ^ 155 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := hsch
    rwa [hd 155 _ (by norm_num), ← div_eq_mul_inv] at h
  have hk : (lastLen M : ℝ) ≤ M / u ^ 20 := by
    have e : M * dPow M (-(2 / 10000)) = M / u ^ 20 := by
      rw [hd 20 _ (by norm_num), div_eq_mul_inv]
    have h0 : 0 ≤ M / u ^ 20 := by positivity
    have hfl : (lastCount M : ℝ) ≤ M / u ^ 20 / listBlock M := by
      unfold lastCount
      rw [e]
      exact Nat.floor_le (div_nonneg h0 (Nat.cast_nonneg _))
    unfold lastLen
    push_cast
    refine (mul_le_mul_of_nonneg_right hfl (Nat.cast_nonneg _)).trans ?_
    by_cases hH : (listBlock M : ℝ) = 0
    · rw [hH, mul_zero]
      exact h0
    · rw [div_mul_cancel₀ _ hH]
  have hk0 : (0 : ℝ) ≤ lastLen M := Nat.cast_nonneg _
  have hu20 : u ^ 20 ≤ M := by
    rw [← hpow 20]
    conv_rhs => rw [← Real.rpow_one M]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  -- the lower bound on `K`
  have hKlow : M / (4 * B * Λ) ≤ K := by
    refine le_trans (div_le_div_of_nonneg_left hM0.le
      (mul_pos (by positivity) (by linarith : (0 : ℝ) < 1 + Λ)) ?_) hK
    change 2 * B * (1 + Λ) ≤ 4 * B * Λ
    calc 2 * B * (1 + Λ) ≤ 2 * B * (Λ + Λ) :=
          mul_le_mul_of_nonneg_left (add_le_add hΛ le_rfl) (by linarith only [hB0])
      _ = 4 * B * Λ := by ring
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hKlow
  have hKM : M ≤ K * (4 * B * Λ) := (div_le_iff₀ (by positivity)).1 hKlow
  have hBΛ : 1 ≤ B * Λ := one_le_mul_of_one_le_of_one_le hB hΛ
  -- the common bound `X = 4BΛ√M` of the terms of size `√M`
  set X : ℝ := 4 * B * Λ * s with hX
  have hsX : s * 4 ≤ X := by
    calc s * 4 = 4 * 1 * s := by ring
      _ ≤ 4 * (B * Λ) * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBΛ (by norm_num)) hs0
      _ = X := by rw [hX]; ring
  have hX1 : 1 ≤ X := by linarith only [hsX, hs1]
  have hXΛ : Λ ≤ X := by
    have h4B : 1 ≤ 4 * B * s :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hB) hs1
    calc Λ = Λ * 1 := (mul_one _).symm
      _ ≤ Λ * (4 * B * s) := mul_le_mul_of_nonneg_left h4B hΛ0.le
      _ = X := by rw [hX]; ring
  have hXsqT : Real.sqrt (1 + T) ≤ X := by
    refine le_trans ?_ hsX
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    rw [mul_pow, Real.sq_sqrt hM0.le]
    linarith only [hTM, hM1]
  have hXT : Real.sqrt T ≤ X := le_trans (Real.sqrt_le_sqrt (by linarith)) hXsqT
  have hXK : T / Real.sqrt K ≤ X := by
    have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hK0
    have hsKsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK0.le
    have h4BΛ : 1 ≤ 4 * B * Λ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hB) hΛ
    have hsle : s ≤ 4 * B * Λ * Real.sqrt K := by
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      have : K * (4 * B * Λ) ≤ K * (4 * B * Λ) * (4 * B * Λ) :=
        le_mul_of_one_le_right (by positivity) h4BΛ
      calc M ≤ K * (4 * B * Λ) * (4 * B * Λ) := hKM.trans this
        _ = (4 * B * Λ * Real.sqrt K) ^ 2 := by rw [mul_pow, Real.sq_sqrt hK0.le]; ring
    rw [div_le_iff₀ hsK]
    calc T ≤ s * s := by rw [hss]; exact hTM
      _ ≤ s * (4 * B * Λ * Real.sqrt K) := mul_le_mul_of_nonneg_left hsle hs0
      _ = X * Real.sqrt K := by rw [hX]; ring
  -- the rows against `R/Λ`
  have hcen : cenR c₃ M = c₃ * M / (1000 * u ^ 18) := by
    change c₃ * dPow M (-(8 / 100000)) * T / 1000 = _
    rw [hd 8 _ (by norm_num), hT, show (18 : ℕ) = 8 + 10 by norm_num, pow_add]
    field_simp
  set G : ℝ := M / (u ^ 18 * Λ) with hG
  have hrhs : δ * cenR c₃ M / Λ = B * (5 * (η * G)) := by
    rw [hcen, hG, hη]
    field_simp
    ring
  have hXG : X ≤ η * G := by
    rw [hG, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right h1 hs0
    calc X * (u ^ 18 * Λ) = 4 * B * Λ ^ 2 * u ^ 18 * s := by rw [hX]; ring
      _ ≤ s * η * s := h
      _ = η * M := by rw [← hss]; ring
  have hTJG : TJ ≤ η * G := by
    refine hTJ.trans ?_
    rw [hG, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
      show (136 : ℕ) = 118 + 18 by norm_num, pow_add]
    have h := mul_le_mul_of_nonneg_right h2 (show 0 ≤ M * u ^ 18 by positivity)
    calc R * M * (u ^ 18 * Λ) = R * Λ * (M * u ^ 18) := by ring
      _ ≤ u ^ 118 * η * (M * u ^ 18) := h
      _ = η * M * (u ^ 118 * u ^ 18) := by ring
  have hkK : T * Real.sqrt ((lastLen M + 1) / K) ≤ η * G := by
    have hone : 1 ≤ M / u ^ 20 := (one_le_div (by positivity)).2 hu20
    have hq : (lastLen M + 1) / K ≤ (8 * B * Λ / u ^ 10) ^ 2 := by
      rw [div_le_iff₀ hK0]
      have e : M / u ^ 20 ≤ K * (4 * B * Λ) / u ^ 20 :=
        div_le_div_of_nonneg_right hKM (by positivity)
      have h8 : 8 * B * Λ ≤ (8 * B * Λ) ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_left (by positivity)
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hB) hΛ)
      calc (lastLen M : ℝ) + 1 ≤ 2 * (K * (4 * B * Λ) / u ^ 20) := by
            linarith only [hk, hone, e]
        _ = 8 * B * Λ / u ^ 20 * K := by ring
        _ ≤ (8 * B * Λ) ^ 2 / u ^ 20 * K := by gcongr
        _ = (8 * B * Λ / u ^ 10) ^ 2 * K := by rw [div_pow, ← pow_mul]
    have hsq : Real.sqrt ((lastLen M + 1) / K) ≤ 8 * B * Λ / u ^ 10 :=
      (Real.sqrt_le_left (by positivity)).2 hq
    refine (mul_le_mul_of_nonneg_left hsq hT0.le).trans ?_
    rw [hT, hG, div_mul_div_comm, ← pow_add, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right h3 (show 0 ≤ M * u ^ 18 by positivity)
    calc M * (8 * B * Λ) * (u ^ 18 * Λ) = 8 * B * Λ ^ 2 * (M * u ^ 18) := by ring
      _ ≤ u ^ 2 * η * (M * u ^ 18) := h
      _ = η * M * u ^ (10 + 10) := by
        rw [show (10 : ℕ) + 10 = 2 + 18 by norm_num, pow_add u 2 18]
        ring
  -- the loss per dimension against `λ`
  set L : ℝ := M / u ^ 22 with hL
  have hX' : X ≤ η' * L := by
    rw [hL, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right h5 hs0
    calc X * u ^ 22 = 4 * B * Λ * u ^ 22 * s := by rw [hX]; ring
      _ ≤ s * η' * s := h
      _ = η' * M := by rw [← hss]; ring
  have hTJL : TJ ≤ η' * L := by
    refine hTJ.trans ?_
    rw [hL, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
      show (136 : ℕ) = 114 + 22 by norm_num, pow_add]
    have h := mul_le_mul_of_nonneg_right h6 (show 0 ≤ M * u ^ 22 by positivity)
    calc R * M * u ^ 22 = R * (M * u ^ 22) := by ring
      _ ≤ u ^ 114 * η' * (M * u ^ 22) := h
      _ = η' * M * (u ^ 114 * u ^ 22) := by ring
  have hTk : T * lastLen M / K ≤ η' * L := by
    have h4' : 4 * B * Λ * M / u ^ 30 ≤ η' * L := by
      rw [hL, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
        show (30 : ℕ) = 8 + 22 by norm_num, pow_add]
      have h := mul_le_mul_of_nonneg_right h7 (show 0 ≤ M * u ^ 22 by positivity)
      calc 4 * B * Λ * M * u ^ 22 = 4 * B * Λ * (M * u ^ 22) := by ring
        _ ≤ u ^ 8 * η' * (M * u ^ 22) := h
        _ = η' * M * (u ^ 8 * u ^ 22) := by ring
    refine le_trans ?_ h4'
    rw [div_le_iff₀ hK0]
    calc T * lastLen M ≤ M / u ^ 10 * (M / u ^ 20) := by
          rw [hT]
          exact mul_le_mul_of_nonneg_left hk (by positivity)
      _ = M / u ^ 30 * M := by
          rw [show (30 : ℕ) = 10 + 20 by norm_num, pow_add]
          ring
      _ ≤ M / u ^ 30 * (K * (4 * B * Λ)) := mul_le_mul_of_nonneg_left hKM (by positivity)
      _ = 4 * B * Λ * M / u ^ 30 * K := by ring
  have h25 : M * dPow M (-(25 / 100000)) = M / u ^ 25 := by
    rw [hd 25 _ (by norm_num), div_eq_mul_inv]
  have h22 : M * dPow M (-(22 / 100000)) = L := by
    rw [hd 22 _ (by norm_num), hL, div_eq_mul_inv]
  have hx : M / u ^ 25 ≤ δ / 6 * L := by
    rw [hL, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity),
      show (25 : ℕ) = 3 + 22 by norm_num, pow_add]
    have h := mul_le_mul_of_nonneg_right h4 (show 0 ≤ M * u ^ 22 by positivity)
    calc M * (6 * u ^ 22) = 6 * (M * u ^ 22) := by ring
      _ ≤ u ^ 3 * δ * (M * u ^ 22) := h
      _ = δ * M * (u ^ 3 * u ^ 22) := by ring
  have hηG : 0 ≤ η * G := le_trans (le_trans zero_le_one hX1) hXG
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrhs]
    refine mul_le_mul_of_nonneg_left ?_ hB0.le
    linarith only [hX1, hXΛ, hXsqT, hXK, hXG, hTJG]
  · rw [hrhs]
    refine mul_le_mul_of_nonneg_left ?_ hB0.le
    linarith only [hXΛ, hXT, hXG, hTJG, hkK, hηG]
  · have hsum : Λ + TJ + Real.sqrt (1 + T) + T / Real.sqrt K + T * lastLen M / K ≤
        5 * (η' * L) := by linarith only [hXΛ, hXsqT, hXK, hX', hTJL, hTk]
    have e : B * (5 * (η' * L)) + δ / 6 * L = δ * L := by
      rw [hη']
      field_simp
      ring
    rw [h25, h22, ← e]
    exact add_le_add (mul_le_mul_of_nonneg_left hsum hB0.le) hx
  · intro p hp
    have hkM : (lastLen M : ℝ) ≤ M :=
      hk.trans (div_le_self hM0.le (one_le_pow₀ hu1))
    have hΛM : Λ ≤ M := Real.log_le_self hM0.le
    have hnΛ : (lastCount M : ℝ) * Λ ≤ 2 * M := by
      refine (mul_le_mul hn h9 hΛ0.le (by positivity)).trans_eq ?_
      rw [div_mul_cancel₀ _ (by positivity)]
    have hsum : p + (1 + lastCount M) * Λ + lastLen M ≤ 133 * M := by
      rw [add_mul, one_mul]
      linarith only [hp, hΛM, hnΛ, hkM]
    refine (mul_le_mul_of_nonneg_left hsum hB0.le).trans ?_
    have e : δ * ((M * dPow M (-(25 / 100000))) ^ 2 * K / T) = δ * M * K / u ^ 40 := by
      rw [h25, hT, show (25 : ℕ) = 20 + 5 by norm_num, show (40 : ℕ) = 30 + 10 by norm_num,
        pow_add u 20 5, pow_add u 30 10]
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have h : 532 * B ^ 2 * Λ * u ^ 40 ≤ K * (4 * B * Λ) * δ :=
      h8.trans (mul_le_mul_of_nonneg_right hKM hδ.le)
    have h' : 133 * B * u ^ 40 ≤ δ * K := by
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 4 * B * Λ by positivity)
      calc 133 * B * u ^ 40 * (4 * B * Λ) = 532 * B ^ 2 * Λ * u ^ 40 := by ring
        _ ≤ K * (4 * B * Λ) * δ := h
        _ = δ * K * (4 * B * Λ) := by ring
    calc B * (133 * M) * u ^ 40 = M * (133 * B * u ^ 40) := by ring
      _ ≤ M * (δ * K) := mul_le_mul_of_nonneg_left h' hM0.le
      _ = δ * M * K := by ring

end Anderson2D.RLists
