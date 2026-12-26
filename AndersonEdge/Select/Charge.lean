module

public import AndersonEdge.Select.Assign
public import AndersonEdge.Select.Numbers

/-!
# The joint cost

(32.4) [eq:L9]: the charges `B_A` of the supertiles, their floor, the exponential moment for every
deterministic set of supertiles, and the maximum.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign

noncomputable section

namespace AndersonEdge

variable {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] {Ωs : Fin (n + 1) → Type}
  [∀ i, MeasurableSpace (Ωs i)] {κ : Type}

/-- The charge of the fine tile `a` over all stages, §32.4 [sub:admission-5]. -/
def tileSel (F : Fr n) (Hact : ℝ) (R : Reg L k np n (GridSpace (Site L) n Ωs) κ)
    (ω : GridSpace (Site L) n Ωs) (a : Tl k) : ℝ :=
  ∑ j ∈ Finset.range (F.N + 1), posPart Hact (tcost L k (R.dv F natD ω j) a)

/-- The charge `B_A = ∑_{j, a ⊂ A} b⁺` of the supertile `A` of the division into `q` intervals,
§32.4 [sub:admission-5]; it is the same for all masks. -/
def superSel (F : Fr n) (Hact : ℝ) (q : ℕ) (R : Reg L k np n (GridSpace (Site L) n Ωs) κ)
    (ω : GridSpace (Site L) n Ωs) (A : Tl q) : ℝ :=
  open Classical in ∑ a ∈ Finset.univ.filter (InSuper k q A), tileSel F Hact R ω a

/-- A finite sum of terms that are `0` or above `H ≥ 0` is `0` or above `H`. -/
private theorem charge_sum_floor {α : Type*} (s : Finset α) (f : α → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ i ∈ s, f i = 0 ∨ H < f i) : ∑ i ∈ s, f i = 0 ∨ H < ∑ i ∈ s, f i := by
  have h0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => (h i hi).elim (fun e => e.ge) fun e => hH.trans e.le
  by_cases hz : ∀ i ∈ s, f i = 0
  · exact Or.inl (Finset.sum_eq_zero hz)
  · push Not at hz
    obtain ⟨i, hi, hne⟩ := hz
    exact Or.inr (((h i hi).resolve_left hne).trans_le (Finset.single_le_sum h0 hi))

/-- A charge is `0` or above `H_act`, §32.4 [sub:admission-5], and the cost of every tile of the
supertile at every stage is at most `max(H_act, B_A)`. -/
theorem super_floor {F : Fr n} {Hact : ℝ} (hH : 0 ≤ Hact) {q : ℕ}
    (R : Reg L k np n (GridSpace (Site L) n Ωs) κ) (ω : GridSpace (Site L) n Ωs) (A : Tl q) :
    0 ≤ superSel F Hact q R ω A ∧
      (superSel F Hact q R ω A = 0 ∨ Hact < superSel F Hact q R ω A) ∧
      ∀ a : Tl k, InSuper k q A a → tileSel F Hact R ω a ≤ superSel F Hact q R ω A ∧
        ∀ j ≤ F.N, posPart Hact (tcost L k (R.dv F natD ω j) a) ≤ tileSel F Hact R ω a ∧
          tcost L k (R.dv F natD ω j) a ≤ max Hact (superSel F Hact q R ω A) := by
  classical
  have hb : ∀ j a, 0 ≤ tcost L k (R.dv F natD ω j) a := fun j a => by
    unfold tcost
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : ∀ j a, 0 ≤ posPart Hact (tcost L k (R.dv F natD ω j) a) := fun j a =>
    (posPart_floor hH (hb j a)).1
  have ht : ∀ a, 0 ≤ tileSel F Hact R ω a := fun a => Finset.sum_nonneg fun j _ => hp j a
  refine ⟨Finset.sum_nonneg fun a _ => ht a,
    charge_sum_floor _ _ hH fun a _ =>
      charge_sum_floor _ _ hH fun j _ => (posPart_floor hH (hb j a)).2.2, fun a ha => ?_⟩
  have h1 : tileSel F Hact R ω a ≤ superSel F Hact q R ω A :=
    Finset.single_le_sum (fun a _ => ht a) (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)
  refine ⟨h1, fun j hj => ?_⟩
  have h2 : posPart Hact (tcost L k (R.dv F natD ω j) a) ≤ tileSel F Hact R ω a :=
    Finset.single_le_sum (f := fun j => posPart Hact (tcost L k (R.dv F natD ω j) a))
      (fun j _ => hp j a) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  refine ⟨h2, ?_⟩
  by_cases h : Hact < tcost L k (R.dv F natD ω j) a
  · have e : posPart Hact (tcost L k (R.dv F natD ω j) a) = tcost L k (R.dv F natD ω j) a :=
      ite_eq_left h
    exact le_max_of_le_right (e.ge.trans (h2.trans h1))
  · exact le_max_of_le_left (not_lt.1 h)

/-- The displacements and the charges are functions of the past of `s_w`. -/
theorem super_meas {F : Fr n} (hF : StrictMono F.k) {Hact : ℝ} {q : ℕ}
    {R : Reg L k np n (GridSpace (Site L) n Ωs) κ}
    (hG : ∀ i : Fin n, (i : ℕ) < F.k F.N → Measurable[gridPast (F.k F.N)] fun ω => R.G ω i) :
    (∀ j ≤ F.N, Measurable[gridPast (F.k F.N)] fun ω => R.dv F natD ω j) ∧
      (∀ a, Measurable[gridPast (F.k F.N)] fun ω => tileSel F Hact R ω a) ∧
      ∀ A : Tl q, Measurable[gridPast (F.k F.N)] fun ω => superSel F Hact q R ω A := by
  have hnat : ∀ i : Fin n, (i : ℕ) < F.k F.N →
      Measurable[gridPast (F.k F.N)] fun ω : GridSpace (Site L) n Ωs => natD ω i := fun i hi =>
    Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl))
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (F.k F.N)
  -- an endpoint up to the node `k_N` reads only draws of the past
  have hend : ∀ G : GridSpace (Site L) n Ωs → Fin n → Site L → ℝ,
      (∀ i : Fin n, (i : ℕ) < F.k F.N → Measurable fun ω => G ω i) →
      ∀ j ≤ F.N, Measurable fun ω => F.stEnd j (G ω) := by
    intro G hG' j hj
    obtain ⟨G', e⟩ : ∃ G' : GridSpace (Site L) n Ωs → Fin n → Site L → ℝ,
        G' = fun ω (i : Fin n) => if (i : ℕ) < F.k F.N then G ω i else 0 := ⟨_, rfl⟩
    have hm' : Measurable G' := by
      rw [e]
      refine Measurable.of_eval fun i => ?_
      by_cases hi : (i : ℕ) < F.k F.N
      · simp only [hi, ite_true]
        exact hG' i hi
      · simp only [hi, ite_false]
        exact measurable_const
    have e1 : (fun ω => F.stEnd j (G ω)) = fun ω => F.stEnd j (G' ω) := by
      funext ω x
      refine run_stEnd_congr F j fun i _ hi => ?_
      have hi' : (i : ℕ) < F.k F.N := hi.trans_le (hF.monotone hj)
      simp only [e, hi', ite_true]
    rw [e1]
    exact (run_stEnd_meas F j).comp hm'
  have hdv : ∀ j ≤ F.N, Measurable fun ω => R.dv F natD ω j := fun j hj =>
    (hend natD hnat j hj).sub (hend R.G hG j hj)
  have hpos : Measurable (posPart Hact) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const
  have htile : ∀ a, Measurable fun ω => tileSel F Hact R ω a := fun a =>
    Finset.measurable_sum _ fun j hj => hpos.comp
      ((run_tcost_meas a).comp (hdv j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))))
  exact ⟨hdv, htile, fun A => Finset.measurable_sum _ fun a _ => htile a⟩

/-- (32.4) [eq:L9] from the conditional moments of the positions, by one witness position for every
supertile, for at most `Ns` positions in a supertile and the bound `ε` of one position. -/
theorem super_moment {F : Fr n} {Hact : ℝ} (hH : 0 ≤ Hact) {q : ℕ}
    {R : Reg L k np n (GridSpace (Site L) n Ωs) κ} (P : ∀ i, Measure (Ωs i))
    [∀ i, IsProbabilityMeasure (P i)] (hF : StrictMono F.k)
    (hG : ∀ i : Fin n, (i : ℕ) < F.k F.N → Measurable[gridPast (F.k F.N)] fun ω => R.G ω i)
    (hA : ∀ a : Tl k, ∃! A : Tl q, InSuper k q A a) {m Ns : ℕ}
    (hm : ∀ A : Tl q, Nat.card {a : Tl k // InSuper k q A a} ≤ m) (hNs : Ns = m * (F.N + 1))
    {ε : ℝ} (hε : 0 ≤ ε) (e : Fin ((F.N + 1) * (k * k)) ≃ Fin (F.N + 1) × Tl k)
    (h : PosMoment (gridMeasure P)
      (fun i ω => posPart Hact (tcost L k (R.dv F natD ω (e i).1) (e i).2)) ε) {D₁ u : ℝ}
    (hu : Ns * ε * (1 + ε) ^ Ns ≤ u ^ (-D₁)) :
    TileMoment (gridMeasure P) (superSel F Hact q R) D₁ u := by
  classical
  have hprob := run_grid_prob (ι := Site L) P
  choose sp hsp hsp2 using hA
  have hiff : ∀ a A, sp a = A ↔ InSuper k q A a := fun a A =>
    ⟨fun h => h ▸ hsp a, fun h => (hsp2 a A h).symm⟩
  refine tile_moment (gridMeasure P) hε h (fun i => sp (e i).2) (fun A => ?_) _
    (fun ω A => (super_floor hH R ω A).1)
    (fun A => ((super_meas hF hG).2.2 A).mono (gridPast_le _) le_rfl) (fun ω A => ?_) hu
  · rw [hNs, ← Finset.card_map e.toEmbedding]
    have : (Finset.univ.filter fun i => sp (e i).2 = A).map e.toEmbedding =
        Finset.univ ×ˢ Finset.univ.filter fun a => InSuper k q A a := by
      ext ⟨j, a⟩
      simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply, Finset.mem_product]
      exact hiff a A
    rw [this, Finset.card_product, mul_comm m]
    have h1 := hm A
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    simpa using Nat.mul_le_mul_left (F.N + 1) h1
  · refine le_of_eq ?_
    have e1 : ∑ i ∈ Finset.univ.filter (fun i => sp (e i).2 = A),
        posPart Hact (tcost L k (R.dv F natD ω (e i).1) (e i).2) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin (F.N + 1) × Tl k => InSuper k q A p.2),
          posPart Hact (tcost L k (R.dv F natD ω p.1) p.2) := by
      refine Finset.sum_equiv e (fun i => ?_) fun i _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hiff _ A
    rw [e1, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    unfold superSel tileSel
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h1
    · exact Finset.sum_range fun j => posPart Hact (tcost L k (R.dv F natD ω j) a)
    · simp

/-- (32.4) [eq:L9] as the paper states it, at the rate `1/64` with the bound `e^{−H_act|S|/128}`,
for any nonnegative charges with the moment at the rate `1/16`. -/
theorem moment_rate {Ω σ : Type} [MeasurableSpace Ω] {μ : Measure Ω} {BA : Ω → σ → ℝ} {Hact u : ℝ}
    (hu : 1 < u) (h : TileMoment μ BA (Hact / (128 * Real.log u)) u) (S : Finset σ) :
    ∫⁻ ω in {ω | ∀ A ∈ S, 0 < BA ω A}, ENNReal.ofReal (Real.exp (1 / 64 * ∑ A ∈ S, BA ω A)) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(Hact / 128 * S.card))) := by
  have hl := Real.log_pos hu
  have e : (u ^ (-(Hact / (128 * Real.log u)))) ^ S.card =
      Real.exp (-(Hact / 128 * S.card)) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hu), ← Real.exp_natCast_mul]
    refine congrArg Real.exp ?_
    field_simp
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans
    ((h.2.2 S).trans_eq (congrArg ENNReal.ofReal e))
  have := Finset.sum_nonneg fun A (_ : A ∈ S) => h.1 ω A
  linarith

/-- The maximum of the charges, before (32.5) [eq:L10]: with at most `e^{12T}` supertiles, `T =
c_*u` and `c_* < a_cap/(128(A₀ + 20))`, every charge is at most `a_capu` outside an event of
probability `e^{−(A₀+2)T}`. -/
theorem super_max {Ω σ : Type} [MeasurableSpace Ω] [Fintype σ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {BA : Ω → σ → ℝ} {D₁ u A₀ acap cs : ℝ} (hD : 0 < D₁) (hu : 1 ≤ u)
    (hA : 0 < A₀) (hcap : 0 < acap) (hcs : 0 < cs ∧ cs < acap / (128 * (A₀ + 20)))
    (hT : 1 ≤ cs * u) (h : TileMoment μ BA D₁ u)
    (hσ : (Fintype.card σ : ℝ) ≤ Real.exp (12 * (cs * u))) :
    μ {ω | ∃ A, acap * u < BA ω A} ≤ ENNReal.ofReal (Real.exp (-((A₀ + 2) * (cs * u)))) := by
  have h1 := charge_max hD hu (show 0 < A₀ + 1 by linarith) hT h hσ
  rw [show A₀ + 1 + 1 = A₀ + 2 by ring] at h1
  refine (measure_mono fun ω => ?_).trans h1
  rintro ⟨A, hA'⟩
  exact ⟨A, ((sel_max A₀ acap hA hcap).1 cs u hcs.1 hcs.2 (zero_lt_one.trans_le hu)).trans_lt hA'⟩

end AndersonEdge
