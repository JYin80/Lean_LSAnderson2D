module

public import AndersonEdge.Select.Choice
public import AndersonEdge.Glue.Assign
public import Anderson2D.Assign.RunMom

/-!
# The cost of one position

§32.4 [sub:admission-5]: the cost of a tile at a stage has a conditional exponential moment, and
above the threshold `H_act` this moment is exponentially small in `H_act`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign

noncomputable section

namespace AndersonEdge

variable {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k]

/-- The individual charge `b⁺ = b·1(b > H_act)` of §32.4 [sub:admission-5]. -/
def posPart (Hact b : ℝ) : ℝ := if Hact < b then b else 0

/-- The charge of the tile `a` at the stage `j` in a state of the assignment, §32.4
[sub:admission-5]. -/
def stCost (F : Fr n) (Hact : ℝ) (z : SelSt L k np n F.N) (j : ℕ) (a : Tl k) : ℝ :=
  posPart Hact (tcost L k (F.stEnd j (run_gD F z)) a)

/-- A charge is `0` or above the threshold. -/
theorem posPart_floor {Hact b : ℝ} (hH : 0 ≤ Hact) (hb : 0 ≤ b) : 0 ≤ posPart Hact b ∧
    posPart Hact b ≤ b ∧ (posPart Hact b = 0 ∨ Hact < posPart Hact b) := by
  unfold posPart
  split_ifs with h
  · exact ⟨hH.trans h.le, le_rfl, Or.inr h⟩
  · exact ⟨le_rfl, hb, Or.inl rfl⟩

/-- The square of a standardized endpoint is at most the sum of the squares of the draws of its
stage, §32.4 [sub:admission-5]. -/
private theorem cost_stEnd_sq {ι : Type} (F : Fr n) (hp : 1 ≤ F.𝔪) (j : ℕ) (G : Fin n → ι → ℝ)
    (x : ι) : F.stEnd j G x ^ 2 ≤
      ∑ i : Fin n, if F.lo j ≤ i ∧ (i : ℕ) < F.k j then G i x ^ 2 else 0 := by
  let c : Fin n → ℝ := fun i => if F.lo j ≤ i ∧ (i : ℕ) < F.k j then
    Real.sqrt (F.g.stepVar (1 / F.𝔪) i) else 0
  let d : Fin n → ℝ := fun i => if F.lo j ≤ i ∧ (i : ℕ) < F.k j then G i x else 0
  have h1 : (∑ i : Fin n, if F.lo j ≤ i ∧ (i : ℕ) < F.k j then
      Real.sqrt (F.g.stepVar (1 / F.𝔪) i) * G i x else 0) = ∑ i, c i * d i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : F.lo j ≤ i ∧ (i : ℕ) < F.k j <;> simp [c, d, h]
  have h2 : ∑ i, d i ^ 2 =
      ∑ i : Fin n, if F.lo j ≤ i ∧ (i : ℕ) < F.k j then G i x ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : F.lo j ≤ i ∧ (i : ℕ) < F.k j <;> simp [d, h]
  have h3 : ∑ i, c i ^ 2 = F.var j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : F.lo j ≤ i ∧ (i : ℕ) < F.k j
    · simp only [c, h, and_self, ite_true]
      exact Real.sq_sqrt (run_step_pos F hp i).le
    · simp [c, h]
  have h0 : 0 ≤ ∑ i, d i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold Fr.stEnd
  rw [← h2, h1]
  rcases le_or_gt (F.var j) 0 with hv | hv
  · rw [Real.sqrt_eq_zero_of_nonpos hv, div_zero]
    simpa using h0
  · rw [div_pow, Real.sq_sqrt hv.le, div_le_iff₀ hv, mul_comm, ← h3]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The cost of a tile at a stage is at most the square of the displacement of its position: the
standardized endpoint is a unit vector in the draws of the stage. -/
theorem stCost_le (hk : 4 ≤ k) {F : Fr n} (hF : StrictMono F.k) (hp : 1 ≤ F.𝔪)
    (z : SelSt L k np n F.N) (j : Fin (F.N + 1)) (a : Tl k) :
    tcost L k (F.stEnd j (run_gD F z)) a ≤ ∑ q, (z (j, Sum.inl (Sum.inl a))).2 q ^ 2 := by
  classical
  unfold tcost
  have h1 : ∀ x ∈ Finset.univ.filter (InTile L k a), F.stEnd j (run_gD F z) x ^ 2 ≤
      ∑ i : Fin n, (z (j, Sum.inl (Sum.inl a))).2 (i, Sum.inl x) ^ 2 := by
    intro x hx
    refine (cost_stEnd_sq F hp j _ x).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs with h
    · simp only [run_gD, run_stg_eq hF j h.1 h.2, run_tile_eq hk (Finset.mem_filter.1 hx).2]
      exact le_rfl
    · exact sq_nonneg _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_sum_type]
  refine (Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _).trans ?_
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => sq_nonneg _)

omit [NeZero np] in
/-- The charge of a tile at a stage depends only on the value of the state at its position. -/
private theorem cost_congr (hk : 4 ≤ k) {F : Fr n} (hF : StrictMono F.k) (Hact : ℝ)
    {z z' : SelSt L k np n F.N} (j : Fin (F.N + 1)) {a : Tl k}
    (h : z (j, Sum.inl (Sum.inl a)) = z' (j, Sum.inl (Sum.inl a))) :
    stCost F Hact z j a = stCost F Hact z' j a := by
  classical
  have h1 : tcost L k (F.stEnd j (run_gD F z)) a = tcost L k (F.stEnd j (run_gD F z')) a := by
    unfold tcost
    refine Finset.sum_congr rfl fun x hx => ?_
    have h2 : F.stEnd j (run_gD F z) x = F.stEnd j (run_gD F z') x :=
      run_stEnd_congr F j fun i hi1 hi2 => by
        simp only [run_gD, run_stg_eq hF j hi1 hi2, run_tile_eq hk (Finset.mem_filter.1 hx).2, h]
    rw [h2]
  unfold stCost
  rw [h1]

omit [NeZero np] in
/-- The charge is a measurable function of the state. -/
private theorem cost_meas (F : Fr n) (Hact : ℝ) (j : ℕ) (a : Tl k) :
    Measurable fun z : SelSt L k np n F.N => stCost F Hact z j a := by
  have h1 : Measurable fun z : SelSt L k np n F.N => tcost L k (F.stEnd j (run_gD F z)) a :=
    (run_tcost_meas a).comp ((run_stEnd_meas F j).comp (run_gD_meas F))
  exact Measurable.ite (measurableSet_lt measurable_const h1) h1 measurable_const

/-- The two bounds of the moment of one position, §32.4 [sub:admission-5]: a charge `c ≤ E` that
is positive only on `A` and only above `H_act`, with `∫e^{E/8} ≤ C₀` and `η(A) ≤ r`. -/
private theorem cost_moment {X : Type*} [MeasurableSpace X] {η : Measure X} {E c : X → ℝ}
    {A : Set X} (hE : Measurable E) (hA : MeasurableSet A) (hc : Measurable c) {Ha r C₀ : ℝ}
    (hr : 0 ≤ r) (hC₀ : 0 ≤ C₀) (hcE : ∀ x, c x ≤ E x) (hcA : ∀ x, 0 < c x → x ∈ A)
    (hcH : ∀ x, 0 < c x → Ha < c x)
    (h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (E x / 8)) ∂η ≤ ENNReal.ofReal C₀)
    (h2 : η A ≤ ENNReal.ofReal r) :
    ∫⁻ x in {x | 0 < c x}, ENNReal.ofReal (Real.exp (1 / 16 * c x)) ∂η ≤
      ENNReal.ofReal (min (Real.sqrt (C₀ * r)) (C₀ * Real.exp (-Ha / 16))) := by
  have hS : MeasurableSet {x | 0 < c x} := measurableSet_lt measurable_const hc
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (E x / 16)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hE.div_const 16))
  rw [← lintegral_indicator hS]
  rcases le_total (Real.sqrt (C₀ * r)) (C₀ * Real.exp (-Ha / 16)) with hmin | hmin
  · rw [min_eq_left hmin]
    have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq η Real.HolderConjugate.two_two
      hm.aemeasurable
      (measurable_const (a := (1 : ENNReal)) |>.indicator hA).aemeasurable
    refine le_trans (lintegral_mono fun x => ?_) (h3.trans ?_)
    · by_cases hx : 0 < c x
      · rw [Set.indicator_of_mem (show x ∈ {x | 0 < c x} from hx)]
        simp only [Pi.mul_apply, Set.indicator_of_mem (hcA x hx), mul_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by have := hcE x; linarith))
      · rw [Set.indicator_of_notMem (show x ∉ {x | 0 < c x} from hx)]
        exact zero_le
    · have a1 : ∀ x, ENNReal.ofReal (Real.exp (E x / 16)) ^ (2 : ℝ) =
          ENNReal.ofReal (Real.exp (E x / 8)) := fun x => by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
        have e : E x / 16 * 2 = E x / 8 := by ring
        rw [e]
      have a2 : ∀ x, A.indicator (fun _ => (1 : ENNReal)) x ^ (2 : ℝ) =
          A.indicator (fun _ => (1 : ENNReal)) x := fun x => by
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx]
      simp only [a1, a2]
      rw [lintegral_indicator_const hA, one_mul, Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₀ hr) (by norm_num),
        ENNReal.ofReal_mul hC₀, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      gcongr
  · rw [min_eq_right hmin, ENNReal.ofReal_mul hC₀, mul_comm]
    refine le_trans ?_ (mul_le_mul_right h1 _)
    have hm8 : Measurable fun x => ENNReal.ofReal (Real.exp (E x / 8)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hE.div_const 8))
    rw [← lintegral_const_mul _ hm8]
    refine lintegral_mono fun x => ?_
    by_cases hx : 0 < c x
    · rw [Set.indicator_of_mem (show x ∈ {x | 0 < c x} from hx),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have := hcE x
      have := hcH x hx
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ {x | 0 < c x} from hx)]
      exact zero_le

/-- The conditional moment of one position, §32.4 [sub:admission-5], over its own variable: with
probability of a displacement at most `p₀` and the moment at the rate `1/8`, the moment of the
charge at the rate `1/16` on positive charge is at most
`min(√(C₀p₀), C₀e^{−H_act/16})`. -/
theorem sel_position (hk : 4 ≤ k) {F : Fr n} (hF : StrictMono F.k) (hp : 1 ≤ F.𝔪) {p₀ Hact : ℝ}
    (hp₀ : 0 ≤ p₀) (hH : 0 ≤ Hact) {B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N)}
    {Z : SelIn L k np n F.N → SelSt L k np n F.N} (hZ : SelRun F p₀ B Z) (j : Fin (F.N + 1))
    (a : Tl k) (x : SelIn L k np n F.N) : open Classical in
    let c : Run_X L np n → ℝ := fun ξ =>
      stCost F Hact (Z (Function.update x (j, Sum.inl (Sum.inl a)) ξ)) j a
    ∫⁻ ξ in {ξ | 0 < c ξ}, ENNReal.ofReal (Real.exp (1 / 16 * c ξ)) ∂run_eta L np n ≤
      ENNReal.ofReal (min (Real.sqrt (Host.costConst (1 / 2) * p₀))
        (Host.costConst (1 / 2) * Real.exp (-Hact / 16))) := by
  classical
  intro c
  have hC0 : 0 ≤ Host.costConst (1 / 2) := by
    unfold Host.costConst
    positivity
  let s : Fin (F.N + 1) × Run_Pos k Empty := (j, Sum.inl (Sum.inl a))
  have hZm : Measurable Z := Measurable.of_eval fun s' =>
    (hZ.adapted s').mono (iSup₂_le fun s'' _ => (measurable_pi_apply s'').comap_le) le_rfl
  have hup : Measurable fun ξ : Run_X L np n => Z (Function.update x s ξ) :=
    hZm.comp (measurable_update x)
  have hv : Measurable fun ξ : Run_X L np n => (Z (Function.update x s ξ) s).2 :=
    measurable_snd.comp ((measurable_pi_apply s).comp hup)
  have hc : Measurable c := (cost_meas F Hact j a).comp hup
  have h0 : ∀ z : SelSt L k np n F.N, 0 ≤ tcost L k (F.stEnd j (run_gD F z)) a := fun z => by
    unfold tcost
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcE : ∀ ξ, c ξ ≤ ∑ q, (Z (Function.update x s ξ) s).2 q ^ 2 := fun ξ =>
    (posPart_floor hH (h0 _)).2.1.trans (stCost_le hk hF hp _ j a)
  refine cost_moment (E := fun ξ => ∑ q, (Z (Function.update x s ξ) s).2 q ^ 2)
    (A := {ξ | (Z (Function.update x s ξ) s).2 ≠ 0})
    (Finset.measurable_sum _ fun q _ => ((measurable_pi_apply q).comp hv).pow_const 2)
    (hv (measurableSet_singleton 0)).compl hc hp₀ hC0 hcE (fun ξ hξ h => ?_)
    (fun ξ hξ => ?_) (hZ.mom s x) (hZ.rej s x)
  · refine hξ.not_ge ((hcE ξ).trans_eq (Finset.sum_eq_zero fun q _ => ?_))
    rw [h]
    simp
  · rcases (posPart_floor hH (h0 (Z (Function.update x s ξ)))).2.2 with h | h
    · exact absurd h hξ.ne'
    · exact h

/-- The positions of a finite set listed along an injective rank. -/
private theorem cost_order {α : Type*} [Fintype α] (rr : α → ℕ) (hrr : Function.Injective rr)
    {m : ℕ} (hm : Fintype.card α = m) : ∃ e : Fin m ≃ α, StrictMono fun i => rr (e i) := by
  let := LinearOrder.lift' rr hrr
  let e := Fintype.orderIsoFinOfCardEq α hm
  exact ⟨e.toEquiv, fun i i' h => e.strictMono h⟩

/-- The conditional moments of all positions along their order, §32.4 [sub:admission-5], on any
space that carries the variables of the positions. The past of a position is generated by the
variables of smaller rank, so no independence of accepted proposals is used. -/
theorem sel_posMoment (hk : 4 ≤ k) {F : Fr n} (hF : StrictMono F.k) (hp : 1 ≤ F.𝔪) {H Hact : ℝ}
    (hH : 0 ≤ Hact) {B : Fin (F.N + 1) → Tl k → Set (SelSt L k np n F.N)}
    {Z : SelIn L k np n F.N → SelSt L k np n F.N}
    (hZ : SelRun F (9 * Real.exp (-H / 2 ^ 19)) B Z) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {ξ : Ω → SelIn L k np n F.N}
    (hξ : MeasurePreserving ξ μ (run_law L k np n Empty F.N)) :
    ∃ e : Fin ((F.N + 1) * (k * k)) ≃ Fin (F.N + 1) × Tl k,
      PosMoment μ (fun i ω => stCost F Hact (Z (ξ ω)) (e i).1 (e i).2) (epsM H Hact) := by
  classical
  have := run_std_prob (Run_Ix L np n)
  let ps : Fin (F.N + 1) × Tl k → Fin (F.N + 1) × Run_Pos k Empty := fun r =>
    (r.1, Sum.inl (Sum.inl r.2))
  let rr : Fin (F.N + 1) × Tl k → ℕ := fun r => run_rk (ps r)
  have hrr : Function.Injective rr := fun r r' h => by
    have h1 := Prod.ext_iff.1 (run_rk_inj h)
    exact Prod.ext h1.1 (Sum.inl.inj (Sum.inl.inj h1.2))
  obtain ⟨e, he⟩ := cost_order rr hrr (m := (F.N + 1) * (k * k)) (by simp)
  let 𝒢 : ℕ → MeasurableSpace (SelIn L k np n F.N) := fun t =>
    ⨆ s', ⨆ (_ : run_rk s' < t), MeasurableSpace.comap (fun x => x s') inferInstance
  have h𝒢 : Monotone 𝒢 := fun t t' h => iSup₂_le fun s' hs' =>
    le_iSup₂_of_le s' (hs'.trans_le h) le_rfl
  have h𝒢' : ∀ t, 𝒢 t ≤ MeasurableSpace.pi := fun t =>
    iSup₂_le fun s' _ => (measurable_pi_apply s').comap_le
  let ℱ : ℕ → MeasurableSpace Ω := fun i =>
    if h : i < (F.N + 1) * (k * k) then (𝒢 (rr (e ⟨i, h⟩))).comap ξ else inferInstance
  have hle : ∀ i, ℱ i ≤ ‹MeasurableSpace Ω› := by
    intro i
    simp only [ℱ]
    split_ifs
    · exact (MeasurableSpace.comap_mono (h𝒢' _)).trans hξ.measurable.comap_le
    · exact le_rfl
  let c : Fin (F.N + 1) → Tl k → SelIn L k np n F.N → ℝ := fun j a x => stCost F Hact (Z x) j a
  -- the charge of a position reads the value of the position
  have hcm : ∀ t j a, rr (j, a) < t → Measurable[𝒢 t] (c j a) := by
    intro t j a ht
    have h1 : Measurable[𝒢 t] fun x => Z x (ps (j, a)) := by
      refine (hZ.adapted (ps (j, a))).mono (iSup₂_le fun s' hs' => ?_) le_rfl
      exact le_iSup₂_of_le s' (hs'.trans_lt ht) le_rfl
    let up : Run_Z L np n → SelSt L k np n F.N := fun v _ => v
    have h2 : Measurable up := Measurable.of_eval fun _ => measurable_id
    have h3 : c j a = fun x => stCost F Hact (up (Z x (ps (j, a)))) j a :=
      funext fun x => cost_congr hk hF Hact j (by simp only [up, ps])
    rw [h3]
    exact ((cost_meas F Hact j a).comp h2).comp h1
  have h0 : ∀ i x, 0 ≤ c (e i).1 (e i).2 x := fun i x => by
    refine (posPart_floor hH ?_).1
    unfold tcost
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨e, ℱ, fun i ω => c (e i).1 (e i).2 (ξ ω), fun i i' h => ?_, hle, fun i => ?_,
    fun i ω => ⟨h0 i _, le_rfl⟩, fun i E hE => ?_⟩
  · by_cases h1 : i' < (F.N + 1) * (k * k)
    · simp only [ℱ, dite_eq_left h1, dite_eq_left (h.trans_lt h1)]
      exact MeasurableSpace.comap_mono (h𝒢 (he.monotone
        (show (⟨i, h.trans_lt h1⟩ : Fin ((F.N + 1) * (k * k))) ≤ ⟨i', h1⟩ from h)))
    · refine (hle i).trans (le_of_eq ?_)
      simp only [ℱ, dite_eq_right h1]
  · by_cases h1 : (i : ℕ) + 1 < (F.N + 1) * (k * k)
    · have h2 := hcm (rr (e ⟨i + 1, h1⟩)) (e i).1 (e i).2
        (he (show i < ⟨i + 1, h1⟩ from Nat.lt_succ_self _))
      have h3 : ℱ (i + 1) = (𝒢 (rr (e ⟨i + 1, h1⟩))).comap ξ := dite_eq_left h1
      rw [h3]
      exact h2.comp (comap_measurable ξ)
    · have h3 : ℱ (i + 1) = ‹MeasurableSpace Ω› := dite_eq_right h1
      rw [h3]
      exact ((hcm _ (e i).1 (e i).2 (Nat.lt_succ_self _)).mono (h𝒢' _) le_rfl).comp hξ.measurable
  · have h3 : ℱ i = (𝒢 (rr (e i))).comap ξ := dite_eq_left i.isLt
    rw [h3] at hE
    obtain ⟨E', hE', rfl⟩ := hE
    have hcg : Measurable (c (e i).1 (e i).2) :=
      (hcm _ (e i).1 (e i).2 (Nat.lt_succ_self _)).mono (h𝒢' _) le_rfl
    have hpos : MeasurableSet {x | 0 < c (e i).1 (e i).2 x} :=
      measurableSet_lt measurable_const hcg
    have hg : Measurable ({x | 0 < c (e i).1 (e i).2 x}.indicator fun x =>
        ENNReal.ofReal (Real.exp (1 / 16 * c (e i).1 (e i).2 x))) :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hcg.const_mul _))).indicator hpos
    -- the moment over the own variable of the position
    have hone : ∀ x : SelIn L k np n F.N,
        ∫⁻ ζ, {x | 0 < c (e i).1 (e i).2 x}.indicator
          (fun x => ENNReal.ofReal (Real.exp (1 / 16 * c (e i).1 (e i).2 x)))
          (Function.update x (ps (e i)) ζ) ∂run_eta L np n ≤
            ENNReal.ofReal (epsM H Hact) := fun x => by
      have h4 : ∫⁻ ζ in {ζ : Run_X L np n |
            0 < c (e i).1 (e i).2 (Function.update x (ps (e i)) ζ)},
          ENNReal.ofReal (Real.exp (1 / 16 * c (e i).1 (e i).2 (Function.update x (ps (e i)) ζ)))
            ∂run_eta L np n ≤
          ENNReal.ofReal (min (Real.sqrt (Host.costConst (1 / 2) * (9 * Real.exp (-H / 2 ^ 19))))
            (Host.costConst (1 / 2) * Real.exp (-Hact / 16))) :=
        sel_position hk hF hp (by positivity) hH hZ (e i).1 (e i).2 x
      have h5 : Measurable fun ζ : Run_X L np n => Function.update x (ps (e i)) ζ :=
        measurable_update x
      have h6 : MeasurableSet {ζ : Run_X L np n |
          0 < c (e i).1 (e i).2 (Function.update x (ps (e i)) ζ)} := h5 hpos
      rw [← lintegral_indicator h6] at h4
      refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
      unfold epsM
      refine le_mul_of_one_le_left (le_min (Real.sqrt_nonneg _) ?_) (by norm_num)
      unfold Host.costConst
      positivity
    have h7 := run_proc_mom (run_eta L np n) (ps (e i)) (fun s' => run_rk s' < rr (e i))
      (lt_irrefl _) hE' hg (ENNReal.ofReal (epsM H Hact)) hone
    rw [← hξ.measure_preimage (h𝒢' _ _ hE').nullMeasurableSet] at h7
    refine le_trans (le_of_eq ?_) h7
    rw [← hξ.setLIntegral_comp_preimage (h𝒢' _ _ hE') hg, Set.inter_comm]
    exact (setLIntegral_indicator (hξ.measurable hpos) _).symm

end AndersonEdge
