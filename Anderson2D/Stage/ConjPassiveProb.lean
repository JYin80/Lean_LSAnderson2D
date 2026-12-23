module

public import Anderson2D.Stage.ConjPassiveDil
public import Anderson2D.Stage.PassDiagTests
public import Anderson2D.Stage.StartTests
public import Anderson2D.Warm.Barrier
public import Anderson2D.Grid.Refine

/-!
# Failure probability of the passive conjugation tests

The tests of the passive conjugation of §14.6 of Proposition 8 [wa:prop], (14.16) [wa:tworates],
(14.17) [wa:pass4], for a stage of the process driven by corrections.

* A window of length at most two of a stage, cut out of the grid (`conjPassiveProb_windows`).
* The trace estimate (14.14) [wa:trace] on a grid with any number of steps
  (`conjPassiveProb_barrier`): the barrier is applied on nodes at a polynomial distance, and the
  field moves little between them.
* The bound of one window at a fixed base, weight and shift (`conjPassiveProb_window`).
* The tests of a stage: causal in the corrections, measurable for the past at the end of the stage,
  and failing with conditional probability at most `𝔪^{−D_*}/64` (`conjPassiveProb_prob`). They do
  not involve the majorants `A`, `B`.
* The index family of weights, rates and shifts and its count (`conjPassiveProb_card`).
* The bound of `ωT_ω` at a node that the tests give (`conjPassiveProb_use`).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-! ### Nodes at equal distances on a fine grid -/

section Nodes

variable {n : ℕ}

/-- The nodes that divide the time between the nodes `a` and `b` into `q` nearly equal parts: the
first node from `a` on at time at least `s_a + i(s_b − s_a)/q`. -/
def conjPassiveProb_node (g : GridNodes n) (a b q i : ℕ) : ℕ :=
  sInf {m | a ≤ m ∧ gridTime g a + i * ((gridTime g b - gridTime g a) / q) ≤ gridTime g m}

private theorem cpp_time_lt (g : GridNodes n) {a b : ℕ} (h : a < b) (hb : b ≤ n) :
    gridTime g a < gridTime g b := by
  simp only [gridTime]
  refine g.strictMono (Fin.mk_lt_mk.2 ?_)
  omega

private theorem cpp_mesh_nonneg (g : GridNodes n) : 0 ≤ g.mesh :=
  Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le

/-- The nodes `u_0 = a < u_1 < ⋯ < u_q = b` of `conjPassiveProb_node`: each of the `q` parts has
the length `(s_b − s_a)/q` up to the mesh. -/
theorem conjPassiveProb_nodes (g : GridNodes n) {a b q : ℕ} (hab : a < b) (hb : b ≤ n)
    (hq : 0 < q) (hm : g.mesh < (gridTime g b - gridTime g a) / q) :
    let u := conjPassiveProb_node g a b q
    u 0 = a ∧ u q = b ∧ (∀ i < q, u i < u (i + 1)) ∧
      ∀ i < q, (gridTime g b - gridTime g a) / q - g.mesh ≤
        gridTime g (u (i + 1)) - gridTime g (u i) ∧
        gridTime g (u (i + 1)) - gridTime g (u i) ≤ (gridTime g b - gridTime g a) / q + g.mesh := by
  intro u
  set p := (gridTime g b - gridTime g a) / q with hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hm0 := cpp_mesh_nonneg g
  have hqp : (q : ℝ) * p = gridTime g b - gridTime g a := by rw [hp]; field_simp
  have hne : ∀ i ≤ q, ({m | a ≤ m ∧ gridTime g a + i * p ≤ gridTime g m} : Set ℕ).Nonempty :=
    fun i hi => ⟨b, hab.le, by
      have h1 : (i : ℝ) * p ≤ q * p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by linarith)
      linarith⟩
  have hmem : ∀ i ≤ q, a ≤ u i ∧ gridTime g a + i * p ≤ gridTime g (u i) := fun i hi =>
    Nat.sInf_mem (hne i hi)
  have hup : ∀ i ≤ q, gridTime g (u i) ≤ gridTime g a + i * p + g.mesh := fun i hi => by
    have hip : 0 ≤ (i : ℝ) * p := by
      have : 0 ≤ p := by linarith
      positivity
    rcases Nat.eq_or_lt_of_le (hmem i hi).1 with h | h
    · rw [← h]; linarith
    · have h1 : ¬ (a ≤ u i - 1 ∧ gridTime g a + i * p ≤ gridTime g (u i - 1)) :=
        Nat.notMem_of_lt_sInf (s := {m | a ≤ m ∧ gridTime g a + i * p ≤ gridTime g m})
          (by change u i - 1 < u i; omega)
      have h2 : gridTime g (u i - 1) < gridTime g a + i * p := by
        by_contra h3
        exact h1 ⟨by omega, not_lt.1 h3⟩
      have h3 := stb_step_le_mesh g (u i - 1)
      rw [show u i - 1 + 1 = u i by omega] at h3
      linarith
  refine ⟨?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · refine le_antisymm (Nat.sInf_le ⟨le_rfl, by simp⟩) (hmem 0 (Nat.zero_le _)).1
  · refine le_antisymm (Nat.sInf_le ⟨hab.le, by linarith⟩) ?_
    by_contra h
    have h1 := cpp_time_lt g (not_le.1 h) hb
    have h2 := (hmem q le_rfl).2
    linarith
  · by_contra h
    have h1 := stb_time_mono g (not_lt.1 h)
    have h2 := (hmem (i + 1) hi).2
    have h3 := hup i hi.le
    push_cast at h2
    linarith
  · have h1 := hmem i hi.le
    have h2 := hmem (i + 1) hi
    have h3 := hup i hi.le
    have h4 := hup (i + 1) hi
    push_cast at h2 h4
    constructor <;> linarith [h1.2, h2.2]

private theorem cpp_mono {u : ℕ → ℕ} {q : ℕ} (h : ∀ i < q, u i < u (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ q) : u i ≤ u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega)).le

/-- A node after `u_0` and up to `u_q` lies in one of the parts. -/
private theorem cpp_block {u : ℕ → ℕ} {q m : ℕ} (h0 : u 0 < m) (hq : m ≤ u q) :
    ∃ a < q, u a < m ∧ m ≤ u (a + 1) := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h : m ≤ u q
    · obtain ⟨a, ha, h1⟩ := ih h
      exact ⟨a, by omega, h1⟩
    · exact ⟨q, by omega, by omega, hq⟩

end Nodes

/-! ### The path and its fluctuations -/

section Path

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
private theorem cpp_X_meas (g : GridNodes n) (γ : ℝ) {k j : ℕ} (hk : k ≤ j) :
    Measurable[gridPast j] fun ω : GridSpace (Site l) n Ωs => gridX g γ k ω := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hj : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hk) le_rfl))
    exact ((measurable_pi_apply x).comp hj).const_mul _
  · exact measurable_const

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The increment of the native path as a sum of scaled draws. -/
private theorem cpp_X_sum (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site l) n Ωs) (y : Site l)
    {a k : ℕ} (hak : a ≤ k) (hk : k ≤ n) : gridX g γ k ω y - gridX g γ a ω y =
      ∑ i ∈ Finset.Ico a k, Real.sqrt (g.stepVarN γ i) * drawAt ω i y := by
  induction k, hak using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ← ih (by omega)]
    have := congrFun (gridX_succ_sub g γ k (by omega) ω) y
    simp only [Pi.sub_apply] at this
    linarith

/-- One coordinate of the native path between two nodes: the Gaussian maximal bound with the total
variance, free of the number of steps. -/
private theorem cpp_fluct_one (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {a b : ℕ} (hab : a < b) (hb : b ≤ n) {x : ℝ}
    (hx : 0 ≤ x) (y : Site l) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    gridMeasure (ι := Site l) P {ω | ∃ k, a ≤ k ∧ k ≤ b ∧
      x * Real.sqrt (∑ i ∈ Finset.Ico a b, g.stepVarN γ i) ≤
        s * (gridX g γ k ω y - gridX g γ a ω y)} ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / 2)) := by
  classical
  set V := ∑ i ∈ Finset.Ico a b, g.stepVarN γ i with hV
  have hv0 : ∀ i, 0 ≤ g.stepVarN γ i := fun i => (stb_stepVar g hγ.le i).1
  have hV0 : 0 < V := Finset.sum_pos (fun i hi => stb_stepVar_pos g hγ
    (lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 hb)) ⟨a, Finset.mem_Ico.2 ⟨le_rfl, hab⟩⟩
  have hσ := Real.sqrt_pos.2 hV0
  set c : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ := fun j _ z =>
    if a ≤ j ∧ j < b ∧ z = y then s else 0 with hc
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have key := grid_scalar_maximal (ι := Site l) P g hγ c (fun j => measurable_const)
    (fun _ _ _ => 1) (fun _ => measurable_const) (fun _ _ _ => Or.inr rfl) (fun _ _ _ => rfl)
    (σ := Real.sqrt V) (r := x * Real.sqrt V) hσ (by positivity) (fun ω => ?_)
  · refine le_trans (measure_mono ?_) (key.trans (le_of_eq ?_))
    · rintro ω ⟨k, hak, hkb, h⟩
      refine ⟨k, hkb.trans hb, h.trans (le_of_eq ?_)⟩
      rw [cpp_X_sum g γ ω y hak (hkb.trans hb), Finset.mul_sum, Finset.range_eq_Ico]
      refine Finset.sum_subset_zero_on_sdiff (Finset.Ico_subset_Ico_left (Nat.zero_le a))
        (fun j hj => ?_) fun j hj => ?_
      · have h1 : ¬ a ≤ j := fun h2 => (Finset.mem_sdiff.1 hj).2
          (Finset.mem_Ico.2 ⟨h2, (Finset.mem_Ico.1 (Finset.mem_sdiff.1 hj).1).2⟩)
        simp [hc, h1]
      · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
        have h3 : ∑ z, c j ω z * drawAt ω j z = s * drawAt ω j y := by
          rw [Finset.sum_eq_single y (fun z _ hz => by simp [hc, hz]) (by simp)]
          simp [hc, h1, h2.trans_le hkb]
        rw [h3]; ring
    · congr 2
      rw [mul_pow, Real.sq_sqrt hV0.le]
      field_simp
  · rw [Real.sq_sqrt hV0.le, hV, ← Finset.sum_subset (Finset.range_eq_Ico n ▸
      Finset.Ico_subset_Ico (Nat.zero_le a) hb : Finset.Ico a b ⊆ Finset.range n)]
    · refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
      rw [Finset.sum_eq_single y (fun z _ hz => by simp [hc, hz]) (by simp)]
      simp [hc, h1, h2, hs2]
    · intro j _ hj
      have h1 : ¬ (a ≤ j ∧ j < b) := fun h => hj (Finset.mem_Ico.2 h)
      have h2 : ∀ z, c j ω z = 0 := fun z => by
        simp only [hc]
        exact ite_eq_right fun h => h1 ⟨h.1, h.2.1⟩
      simp [h2]

/-- The native path between the nodes `a < b` stays within `x√V`, `V` its total variance, outside
probability `2l²e^{−x²/2}`; the bound does not depend on the number of steps. -/
theorem conjPassiveProb_fluct (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {a b : ℕ} (hab : a < b) (hb : b ≤ n) {x : ℝ}
    (hx : 0 ≤ x) :
    gridMeasure (ι := Site l) P {ω | ∃ k, a ≤ k ∧ k ≤ b ∧ ∃ y,
      x * Real.sqrt (∑ i ∈ Finset.Ico a b, g.stepVarN γ i) <
        |gridX g γ k ω y - gridX g γ a ω y|} ≤
      ENNReal.ofReal (2 * (l : ℝ) ^ 2 * Real.exp (-x ^ 2 / 2)) := by
  set V := ∑ i ∈ Finset.Ico a b, g.stepVarN γ i
  have hsub : {ω : GridSpace (Site l) n Ωs | ∃ k, a ≤ k ∧ k ≤ b ∧ ∃ y, x * Real.sqrt V <
        |gridX g γ k ω y - gridX g γ a ω y|} ⊆ ⋃ p : Site l × Bool, {ω | ∃ k, a ≤ k ∧ k ≤ b ∧
      x * Real.sqrt V ≤ (if p.2 then 1 else -1 : ℝ) *
        (gridX g γ k ω p.1 - gridX g γ a ω p.1)} := by
    rintro ω ⟨k, h1, h2, y, h3⟩
    rcases lt_abs.1 h3 with h | h
    · exact Set.mem_iUnion.2 ⟨(y, true), k, h1, h2, by simpa using h.le⟩
    · refine Set.mem_iUnion.2 ⟨(y, false), k, h1, h2, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun p _ => cpp_fluct_one P g hγ hab hb hx p.1 _
      (by cases p.2 <;> simp)).trans (le_of_eq ?_)))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  rw [stb_card]
  ring

end Path

/-! ### The trace barrier on an arbitrarily fine grid -/

section Coarse

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

private theorem cpp_nodes_eta (g : GridNodes n) {a b : ℕ} (hab : a < b) (hb : b ≤ n) {η : ℝ}
    (hη : 0 < η) (hm : 2 * g.mesh ≤ η) :
    ∃ (q : ℕ) (u : ℕ → ℕ), 0 < q ∧ (q : ℝ) ≤ (gridTime g b - gridTime g a) / η + 1 ∧ u 0 = a ∧
      u q = b ∧ (∀ i < q, u i < u (i + 1)) ∧
      ∀ i < q, gridTime g (u (i + 1)) - gridTime g (u i) ≤ 3 * η := by
  have hT := cpp_time_lt g hab hb
  set T := gridTime g b - gridTime g a with hTd
  have hT0 : 0 < T := by rw [hTd]; linarith
  have hm0 := cpp_mesh_nonneg g
  by_cases h : T < η
  · refine ⟨1, fun i => if i = 0 then a else b, one_pos, ?_, by simp, by simp, ?_, ?_⟩
    · have : 0 ≤ T / η := by positivity
      push_cast; linarith
    · intro i hi
      obtain rfl : i = 0 := by omega
      simpa using hab
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp only [zero_add, one_ne_zero, ↓reduceIte]
      rw [← hTd]; linarith
  · have h1 : 1 ≤ T / η := by rw [le_div_iff₀ hη]; linarith
    set q := ⌊T / η⌋₊ with hq
    have hq1 : 1 ≤ q := Nat.le_floor (by exact_mod_cast h1)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hqle : (q : ℝ) ≤ T / η := Nat.floor_le (by positivity)
    have hqlt : T / η < q + 1 := Nat.lt_floor_add_one _
    have hp1 : η ≤ T / q := by
      rw [le_div_iff₀ hq0]; rw [le_div_iff₀ hη] at hqle; linarith
    have hp2 : T / q ≤ 2 * η := by
      rw [div_le_iff₀ hq0]; rw [div_lt_iff₀ hη] at hqlt
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      nlinarith
    obtain ⟨h2, h3, h4, h5⟩ := conjPassiveProb_nodes g hab hb hq1 (by rw [← hTd]; linarith)
    exact ⟨q, _, hq1, by linarith, h2, h3, h4, fun i hi => (h5 i hi).2.trans
      (by rw [← hTd]; linarith)⟩

/-- The grid formed by the nodes `U_0 = 0 < U_1 < ⋯ < U_q` of a grid. -/
def conjPassiveProb_coarse (g : GridNodes n) (U : ℕ → ℕ) (q : ℕ) (h0 : U 0 = 0)
    (hU : ∀ i < q, U i < U (i + 1)) (hq : U q ≤ n) : GridNodes q where
  time := fun k => gridTime g (U k)
  time_zero := by
    simp only [Fin.val_zero, h0, gridTime, Nat.zero_min]
    exact g.time_zero
  strictMono := by
    refine Fin.strictMono_iff_lt_succ.2 fun k => ?_
    refine cpp_time_lt g (hU k k.2) ?_
    exact (cpp_mono hU (Nat.succ_le_of_lt k.2) le_rfl).trans hq

private theorem cpp_coarse_time (g : GridNodes n) (U : ℕ → ℕ) (q : ℕ) (h0 : U 0 = 0)
    (hU : ∀ i < q, U i < U (i + 1)) (hq : U q ≤ n) {k : ℕ} (hk : k ≤ q) :
    gridTime (conjPassiveProb_coarse g U q h0 hU hq) k = gridTime g (U k) := by
  simp only [gridTime, conjPassiveProb_coarse, min_eq_left hk]

private theorem cpp_coarse_law (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (U : ℕ → ℕ) (q : ℕ) (h0 : U 0 = 0)
    (hU : ∀ i < q, U i < U (i + 1)) (hq : U q ≤ n) {γ : ℝ} (hγ : 0 < γ)
    (G : Set (Fin (q + 1) → Site l → ℝ)) (hG : MeasurableSet G) :
    gridMeasure (ι := Site l) P {ω | (fun k : Fin (q + 1) => gridX g γ (U k) ω) ∈ G} =
      gridMeasure (ι := Site l) (Ωs := fun _ : Fin (q + 1) => Unit) (fun _ => Measure.dirac ())
        {ω | (fun k : Fin (q + 1) => gridX (conjPassiveProb_coarse g U q h0 hU hq) γ k ω) ∈ G} := by
  have hUn : ∀ k : Fin (q + 1), U k < n + 1 := fun k =>
    Nat.lt_succ_of_le ((cpp_mono hU (Nat.lt_succ_iff.1 k.2) le_rfl).trans hq)
  have key := gridX_refine (ι := Site l) (Ωs := fun _ : Fin (q + 1) => Unit)
    (fun _ => Measure.dirac ()) P (conjPassiveProb_coarse g U q h0 hU hq) g (fun k => ⟨U k, hUn k⟩)
    ⟨Fin.strictMono_iff_lt_succ.2 fun k => Fin.mk_lt_mk.2 (hU k k.2), fun k => by
      simp only [conjPassiveProb_coarse, gridTime]
      congr 1
      ext
      exact (min_eq_left (Nat.lt_succ_iff.1 (hUn k))).symm⟩ hγ
  have hm1 : Measurable fun (ω : GridSpace (Site l) n Ωs) (k : Fin (q + 1)) =>
      gridX g γ (U k) ω := Measurable.of_eval fun k =>
    (cpp_X_meas g γ (le_refl (U k))).mono (gridPast_le _) le_rfl
  have hm2 : Measurable fun (ω : GridSpace (Site l) q (fun _ => Unit)) (k : Fin (q + 1)) =>
      gridX (conjPassiveProb_coarse g U q h0 hU hq) γ k ω := Measurable.of_eval fun k =>
    (cpp_X_meas _ γ (le_refl (k : ℕ))).mono (gridPast_le _) le_rfl
  have h := congrArg (fun μ => μ G) key
  rw [Measure.map_apply hm1 hG, Measure.map_apply hm2 hG] at h
  exact h

omit [NeZero l] in
private theorem cpp_opLe2_mono [NeZero l] {M : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ}
    {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (h : OpLe2 M s) : OpLe2 M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem cpp_opLe2_closed (t : ℝ) :
    IsClosed {M : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ | OpLe2 M t} := by
  have : {M : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ | OpLe2 M t} =
      ⋂ x, {M | ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
    ext M; simp [OpLe2]
  rw [this]
  refine isClosed_iInter fun x => isClosed_le (continuous_finsetSum _ fun a _ => ?_)
    continuous_const
  exact ((continuous_apply a).comp (continuous_id.matrix_mulVec continuous_const)).norm.pow 2

/-- A perturbation with entries at most `ε` changes the operator bound by `2l²ε`. -/
private theorem cpp_opLe2_add {M M' : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (h : OpLe2 M t) (hM : ∀ a b, ‖M' a b - M a b‖ ≤ ε) :
    OpLe2 M' (t + 2 * (l : ℝ) ^ 2 * ε) := by
  intro x
  set S := ∑ a, ‖x a‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcard : (Fintype.card (Site l ⊕ Site l) : ℝ) = 2 * (l : ℝ) ^ 2 := by
    rw [Fintype.card_sum]; push_cast; rw [stb_card]; ring
  have hd : ∀ a, ‖((M' - M) *ᵥ x) a‖ ^ 2 ≤ ε ^ 2 * (2 * (l : ℝ) ^ 2) * S := fun a => by
    have h1 : ‖((M' - M) *ᵥ x) a‖ ≤ ∑ b, ε * ‖x b‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM a b) (norm_nonneg _)
    have h2 : (∑ b, ε * ‖x b‖) ^ 2 ≤ (∑ _b : Site l ⊕ Site l, ε ^ 2) * S :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at h2
    calc _ ≤ (∑ b, ε * ‖x b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2.trans (le_of_eq (by ring))
  have hD : √(∑ a, ‖((M' - M) *ᵥ x) a‖ ^ 2) ≤ 2 * (l : ℝ) ^ 2 * ε * √S := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ ∑ _a : Site l ⊕ Site l, ε ^ 2 * (2 * (l : ℝ) ^ 2) * S :=
          Finset.sum_le_sum fun a _ => hd a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_pow, Real.sq_sqrt hS0]
        ring
  have hA : √(∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * √S := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hS0]; exact h x
  have htri : √(∑ a, ‖(M' *ᵥ x) a‖ ^ 2) ≤
      √(∑ a, ‖(M *ᵥ x) a‖ ^ 2) + √(∑ a, ‖((M' - M) *ᵥ x) a‖ ^ 2) := by
    have := norm_add_le (WithLp.toLp 2 (M *ᵥ x)) (WithLp.toLp 2 ((M' - M) *ᵥ x))
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.sub_mulVec]
  have h3 : √(∑ a, ‖(M' *ᵥ x) a‖ ^ 2) ≤ (t + 2 * (l : ℝ) ^ 2 * ε) * √S := by linarith
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
    Real.sq_sqrt hS0] at h4

/-- The increment of a function with a cap on a convex open set. -/
private theorem cpp_cap_incr {F : (Site l → ℝ) × ℝ → ℂ} {B : Set ((Site l → ℝ) × ℝ)}
    (hB : IsOpen B) (hBc : Convex ℝ B) {K : ℝ} (hF : branchStep_cap B F K) {p q}
    (hp : p ∈ B) (hq : q ∈ B) : ‖F q - F p‖ ≤ K * ‖q - p‖ := by
  refine hBc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun r hr => ?_) (fun r hr => ?_) hp hq
  · exact ((hF.2.1 r hr).contDiffAt (hB.mem_nhds hr)).differentiableAt (by norm_num)
  · have := hF.2.2 r hr 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at this

end Coarse

section Barrier

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The coarse event: before the first contact the path is in the guards and has capped steps, and
at the contact the bound `R` fails. -/
def conjPassiveProb_G (q0 q N : ℕ) (hN : q0 + q = N) (z : Site l → ℝ) (OK : ℕ → Set (Site l → ℝ))
    (F : ℕ → Set (Site l → ℝ)) (b : ℕ → ℝ) : Set (Fin (N + 1) → Site l → ℝ) :=
  {Y | ∃ t : Fin (q + 1), (∀ j : Fin q, (j : ℕ) < t →
      z + (Y ⟨q0 + j, by omega⟩ - Y ⟨q0, by omega⟩) ∈ OK (q0 + j) ∧
      ∀ y, |Y ⟨q0 + j + 1, by omega⟩ y - Y ⟨q0 + j, by omega⟩ y| ≤ b (q0 + j)) ∧
    z + (Y ⟨q0 + t, by omega⟩ - Y ⟨q0, by omega⟩) ∉ F (q0 + t)}

private theorem cpp_G_meas (q0 q N : ℕ) (hN : q0 + q = N) (z : Site l → ℝ)
    (OK F : ℕ → Set (Site l → ℝ)) (b : ℕ → ℝ) (hOK : ∀ k, q0 ≤ k → k < N → MeasurableSet (OK k))
    (hF : ∀ k, q0 ≤ k → k ≤ N → MeasurableSet (F k)) :
    MeasurableSet (conjPassiveProb_G q0 q N hN z OK F b) := by
  have hY : ∀ a : Fin (N + 1), Measurable fun Y : Fin (N + 1) → Site l → ℝ => Y a :=
    fun a => measurable_pi_apply a
  have hZ : ∀ a a' : Fin (N + 1), Measurable fun Y : Fin (N + 1) → Site l → ℝ =>
      z + (Y a - Y a') := fun a a' => ((hY a).sub (hY a')).const_add z
  unfold conjPassiveProb_G
  refine measurableSet_setOfPred.2 (Measurable.exists fun t => Measurable.and
    (Measurable.forall fun j => Measurable.imp measurable_const (Measurable.and ?_ ?_)) ?_)
  · exact measurableSet_setOfPred.1 (hZ _ _ (hOK _ (by omega) (by omega)))
  · refine Measurable.forall fun y => measurableSet_setOfPred.1 (measurableSet_le ?_
      measurable_const)
    exact continuous_abs.measurable.comp (((measurable_pi_apply y).comp (hY _)).sub
      ((measurable_pi_apply y).comp (hY _)))
  · exact (measurableSet_setOfPred.1 (hZ _ _ (hF _ (by omega) (by omega)))).not

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On the coarse event the frozen process agrees with the shifted native path up to the contact,
and is active before it. -/
private theorem cpp_frozen (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (OK : ℕ → Set (Site l → ℝ))
    (x : ℝ) (q0 : ℕ) (z : Site l → ℝ) (ω : GridSpace (Site l) n Ωs) (t : ℕ) (ht : q0 + t ≤ n)
    (h : ∀ j < t, z + (gridX g γ (q0 + j) ω - gridX g γ q0 ω) ∈ OK (q0 + j) ∧
      ∀ y, |gridX g γ (q0 + j + 1) ω y - gridX g γ (q0 + j) ω y| ≤
        x * √(g.stepVarN γ (q0 + j))) :
    frozenSeq g γ OK x q0 (fun _ => z) ω t =
      (true, z + (gridX g γ (q0 + t) ω - gridX g γ q0 ω)) := by
  classical
  induction t with
  | zero => simp [frozenSeq]
  | succ t ih =>
    have e := ih (by omega) fun j hj => h j (by omega)
    obtain ⟨h1, h2⟩ := h t (by omega)
    have hs := gridX_succ_sub g γ (q0 + t) (by omega) ω
    have hv := Real.sqrt_pos.2 (stb_stepVar_pos g hγ (i := q0 + t) (by omega))
    have hd : ∀ y, |drawAt ω (q0 + t) y| ≤ x := fun y => by
      have h3 := h2 y
      have h4 := congrFun hs y
      simp only [Pi.sub_apply] at h4
      rw [h4] at h3
      have h5 : |√(g.stepVarN γ (q0 + t)) * drawAt ω (q0 + t) y| ≤
          √(g.stepVarN γ (q0 + t)) * x := by
        refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq (mul_comm _ _)))
        simp
      rw [abs_mul, abs_of_pos hv] at h5
      exact le_of_mul_le_mul_left h5 hv
    have e2 : frozenSeq g γ OK x q0 (fun _ => z) ω (t + 1) =
        if (frozenSeq g γ OK x q0 (fun _ => z) ω t).1 = true ∧
          (frozenSeq g γ OK x q0 (fun _ => z) ω t).2 ∈ OK (q0 + t) ∧
          ∀ y, |drawAt ω (q0 + t) y| ≤ x then
        (true, (frozenSeq g γ OK x q0 (fun _ => z) ω t).2 +
          √(g.stepVarN γ (q0 + t)) • drawAt ω (q0 + t))
        else (false, (frozenSeq g γ OK x q0 (fun _ => z) ω t).2) := rfl
    rw [e2, e, ite_eq_left ⟨rfl, h1, hd⟩]
    refine Prod.ext rfl ?_
    funext y
    have h4 := congrFun hs y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h4 ⊢
    rw [← add_assoc q0 t 1]
    linarith

set_option maxHeartbeats 1000000 in
/-- (14.14) [wa:trace] for the native path of one window, started from a fixed state `z` at the node
`i` and run to the node `i₁`: when the hypotheses of (14.14) hold at every state in the node
conditions `OK` (the regularity on a ball of radius `N_g^{−A_F}`), then outside probability
`2M^{−D}` the field is at most `4L₁e^{2H₀} + 1` at every node up to and including the first one that
fails the node conditions. The mesh is only bounded from above, and the number of steps does not
enter. -/
theorem conjPassiveProb_barrier (K1 Cq : ℝ) (hK1 : 0 < K1) (hCq : 0 < Cq) :
    ∃ H0 : ℝ, 0 < H0 ∧ ∀ (χ L1 Cs Cdim D AF : ℝ), 0 < χ → 0 < L1 → 0 < D → 0 ≤ AF →
    ∃ M0 N0 : ℝ, ∀ (M : ℝ) (l : ℕ) [NeZero l] (γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (Ng K : ℝ) (i i₁ : ℕ) (z : Site l → ℝ) (OK : ℕ → Set (Site l → ℝ))
      (w : Site l → ℝ)
      (Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
      (Bf : (Site l → ℝ) × ℝ → Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
      (Jf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ),
      M0 ≤ M → N0 ≤ Ng → M ≤ Ng → M ^ χ ≤ Ng → 0 < γ → γ ≤ 1 → 2 * (l : ℝ) ^ 2 ≤ M ^ Cdim →
      (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng (2 * AF + 13) → i < i₁ → i₁ ≤ n → gridTime g i₁ ≤ Ng →
      gridTime g i₁ - gridTime g i ≤ 2 → (z ∈ OK i → ∀ y, 0 < w y ∧ Ng⁻¹ ≤ w y) →
      (∀ k, MeasurableSet (OK k)) → (∀ s, Measurable fun Z => Zf (Z, s)) →
      OpLe2 (Zf (z, gridTime g i)) L1 → (l : ℝ) ^ 2 * K ≤ Ng ^ AF →
      (∀ m, i ≤ m → m < i₁ → ∀ Z ∈ OK m, ∃ B : Set ((Site l → ℝ) × ℝ), IsOpen B ∧ Convex ℝ B ∧
        (∀ q : (Site l → ℝ) × ℝ, ‖q.1 - Z‖ ≤ Ng ^ (-AF) → |q.2 - gridTime g m| ≤ Ng ^ (-AF) →
          q ∈ B) ∧ ∀ v v', branchStep_cap B (fun q => Zf q v v') K) →
      (∀ m, i ≤ m → m < i₁ → ∀ Z ∈ OK m,
        let p' := (Z, gridTime g m)
        (Zf p').IsHermitian ∧
          (∀ i v v', noiseCoef γ (fun q => Zf q v v') p' i = (Zf p' * Bf p' i * Zf p') v v') ∧
          (∀ v v', gen γ (fun q => Zf q v v') p' = (Zf p' * Jf p' * Zf p') v v') ∧
          PairNoise w Cq (Bf p') ∧ PairCols K1 Cs (M ^ (-χ)) w (Zf p') ∧
          OpLe2 (Jf p') (1 / (4 * L1 * Real.exp (2 * H0)))) →
      gridMeasure P {ω | ∃ t, i ≤ t ∧ t ≤ i₁ ∧
          (∀ t', i ≤ t' → t' < t → z + (gridX g γ t' ω - gridX g γ i ω) ∈ OK t') ∧
          ¬ OpLe2 (Zf (z + (gridX g γ t ω - gridX g γ i ω), gridTime g t))
            (4 * L1 * Real.exp (2 * H0) + 1)} ≤ ENNReal.ofReal (2 * M ^ (-D)) := by
  classical
  obtain ⟨H0, hH0, hW⟩ := warm_barrier K1 Cq hK1 hCq
  refine ⟨H0, hH0, fun χ L1 Cs Cdim D AF hχ hL1 hD hAF => ?_⟩
  obtain ⟨M0, hM0⟩ := hW χ L1 Cs Cdim D AF hχ hL1 hD hAF
  -- the size of the scale `N_g`
  have hlogev : ∀ᶠ Ng : ℝ in atTop, (6 * AF + 2 * D + 60) * Real.log Ng ≤ Ng := by
    have h1 := (Real.isLittleO_log_id_atTop).bound (c := (6 * AF + 2 * D + 60)⁻¹) (by positivity)
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with N hN hN1
    rw [Real.norm_of_nonneg (Real.log_nonneg hN1), id, Real.norm_of_nonneg (by linarith),
      inv_mul_eq_div, le_div_iff₀ (by positivity)] at hN
    linarith
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hlogev.and (eventually_ge_atTop (100 : ℝ)))
  refine ⟨max 1 M0, N0, ?_⟩
  intro M l _ γ n Ωs _ P _ g Ng K i i₁ z OK w Zf Bf Jf hM hN hMN hMχ hγ hγ1 hdim hlN hmesh hi hi₁
    hsN hs2 hw hOK hZm hstart hK hball hgate
  obtain ⟨hNlog, hN100⟩ := hN0 Ng hN
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hNg0 : 0 < Ng := by linarith
  have hlogN : 0 < Real.log Ng := Real.log_pos (by linarith)
  have hR0 : 0 < 4 * L1 * Real.exp (2 * H0) := by positivity
  -- the event is empty unless the start is a state of the node conditions
  by_cases hz : z ∈ OK i
  swap
  · refine le_trans (le_of_eq ?_) (zero_le (a := ENNReal.ofReal (2 * M ^ (-D))))
    refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro ω ⟨t, ht1, ht2, ht3, ht4⟩
    rcases Nat.eq_or_lt_of_le ht1 with h | h
    · subst h
      refine (ht4 ?_).elim
      rw [sub_self, add_zero]
      refine cpp_opLe2_mono hL1.le ?_ hstart
      have := Real.one_le_exp (x := 2 * H0) (by positivity)
      nlinarith
    · have := ht3 i le_rfl h
      rw [sub_self, add_zero] at this
      exact (hz this).elim
  have hK0 : 0 ≤ K := by
    obtain ⟨B, -, -, -, hB⟩ := hball i le_rfl hi z hz
    exact (hB (Sum.inl 0) (Sum.inl 0)).1
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    nlinarith
  have hKN : K ≤ Ng ^ AF := le_trans (by nlinarith) hK
  -- the coarse step
  set η : ℝ := Ng ^ (-(2 * AF + 12)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hNg0 _
  have hmη : 2 * g.mesh ≤ η := by
    have h1 : g.mesh ≤ Ng ^ (-(2 * AF + 13)) := hmesh
    have h2 : Ng ^ (-(2 * AF + 13)) = η * Ng⁻¹ := by
      rw [hη, ← Real.rpow_neg_one, ← Real.rpow_add hNg0]; congr 1; ring
    rw [h2] at h1
    have h3 : Ng⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hNg0 (by norm_num)]; norm_num; linarith
    nlinarith
  obtain ⟨q, u, hq, hqle, hu0, huq, hu, hulen⟩ := cpp_nodes_eta g hi hi₁ hη0 hmη
  obtain ⟨q0, u0, hq0le, hu00, hu0q, hu0i, hu0len⟩ : ∃ (q0 : ℕ) (u0 : ℕ → ℕ),
      (q0 : ℝ) ≤ gridTime g i / η + 1 ∧ u0 0 = 0 ∧ u0 q0 = i ∧ (∀ j < q0, u0 j < u0 (j + 1)) ∧
      ∀ j < q0, gridTime g (u0 (j + 1)) - gridTime g (u0 j) ≤ 3 * η := by
    have ht0 : gridTime g 0 = 0 := by
      simp only [gridTime, Nat.zero_min]; exact g.time_zero
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      exact ⟨0, fun _ => 0, by rw [ht0]; norm_num, rfl, rfl, by simp, by simp⟩
    · obtain ⟨q0, u0, -, h1, h2, h3, h4, h5⟩ := cpp_nodes_eta g h (hi.le.trans hi₁) hη0 hmη
      exact ⟨q0, u0, by rwa [ht0, sub_zero] at h1, h2, h3, h4, h5⟩
  set N := q0 + q with hNdef
  set U : ℕ → ℕ := fun k => if k < q0 then u0 k else u (k - q0) with hU
  have hUge : ∀ j, U (q0 + j) = u j := fun j => by simp [hU]
  have hUq0 : U q0 = i := by have := hUge 0; rwa [add_zero, hu0] at this
  have hUlt : ∀ j ≤ q0, U j = u0 j := fun j hj => by
    rcases Nat.eq_or_lt_of_le hj with h | h
    · subst h; rw [hUq0, hu0q]
    · simp [hU, h]
  have hU0 : U 0 = 0 := by rw [hUlt 0 (Nat.zero_le _), hu00]
  have hUN : U N = i₁ := by rw [hNdef, hUge, huq]
  have hUs : ∀ k < N, U k < U (k + 1) ∧ gridTime g (U (k + 1)) - gridTime g (U k) ≤ 3 * η := by
    intro k hk
    by_cases h : k < q0
    · rw [hUlt k h.le, hUlt (k + 1) h]; exact ⟨hu0i k h, hu0len k h⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [add_assoc, hUge, hUge]
      exact ⟨hu j (by omega), hulen j (by omega)⟩
  have hUi := fun k hk => (hUs k hk).1
  have hUn : U N ≤ n := hUN ▸ hi₁
  set g' := conjPassiveProb_coarse g U N hU0 hUi hUn with hg'
  have ht' : ∀ k ≤ N, gridTime g' k = gridTime g (U k) := fun k hk =>
    cpp_coarse_time g U N hU0 hUi hUn hk
  have hUw : ∀ j ≤ q, i ≤ U (q0 + j) := fun j hj => by
    rw [hUge, ← hu0]; exact cpp_mono hu (Nat.zero_le j) hj
  have hUw1 : ∀ j < q, U (q0 + j) < i₁ := fun j hj => by
    rw [hUge, ← huq]; exact (hu j hj).trans_le (cpp_mono hu hj le_rfl)
  have hNpos : 0 < N := by omega
  -- sizes
  have hηinv : η⁻¹ = Ng ^ (2 * AF + 12) := by rw [hη, Real.rpow_neg hNg0.le, inv_inv]
  have hNsize : (N : ℝ) ≤ Ng ^ (2 * AF + 14) := by
    have h1 : (N : ℝ) ≤ gridTime g i₁ / η + 2 := by
      rw [hNdef]; push_cast
      have : gridTime g i₁ / η = gridTime g i / η + (gridTime g i₁ - gridTime g i) / η := by ring
      linarith
    have h2 : gridTime g i₁ / η ≤ Ng ^ (2 * AF + 13) := by
      rw [div_eq_mul_inv, hηinv]
      calc _ ≤ Ng * Ng ^ (2 * AF + 12) := mul_le_mul_of_nonneg_right hsN (by positivity)
        _ = _ := by
          rw [show 2 * AF + 13 = 1 + (2 * AF + 12) by ring, Real.rpow_add hNg0 1, Real.rpow_one]
    have h3 : (1 : ℝ) ≤ Ng ^ (2 * AF + 13) := Real.one_le_rpow (by linarith) (by linarith)
    have h4 : Ng ^ (2 * AF + 14) = Ng ^ (2 * AF + 13) * Ng := by
      rw [show 2 * AF + 14 = 2 * AF + 13 + 1 by ring, Real.rpow_add hNg0, Real.rpow_one]
    rw [h4]; nlinarith
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := stb_card
  set Sx : ℝ := 2 * Real.log (2 * N * (Fintype.card (Site l) : ℝ)) +
    2 * (AF + 4 + D + 2) * Real.log Ng with hSx
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hNc : (1 : ℝ) ≤ 2 * N * (Fintype.card (Site l) : ℝ) := by rw [hcard]; nlinarith
  have hlogNc : 0 ≤ Real.log (2 * N * (Fintype.card (Site l) : ℝ)) := Real.log_nonneg hNc
  have hSx0 : 0 ≤ Sx := by positivity
  have hSxN : Sx ≤ Ng := by
    have h1 : Real.log (2 * N * (Fintype.card (Site l) : ℝ)) ≤ (2 * AF + 16) * Real.log Ng := by
      rw [← Real.log_rpow hNg0]
      refine Real.log_le_log (by linarith) ?_
      rw [hcard, show 2 * AF + 16 = 1 + (2 * AF + 14) + 1 by ring, Real.rpow_add hNg0,
        Real.rpow_add hNg0, Real.rpow_one]
      exact mul_le_mul (mul_le_mul (by linarith) hNsize (by linarith) hNg0.le) hlN (by linarith)
        (by positivity)
    rw [hSx]
    calc _ ≤ 2 * ((2 * AF + 16) * Real.log Ng) + 2 * (AF + 4 + D + 2) * Real.log Ng := by gcongr
      _ = (6 * AF + 2 * D + 44) * Real.log Ng := by ring
      _ ≤ (6 * AF + 2 * D + 60) * Real.log Ng :=
        mul_le_mul_of_nonneg_right (by linarith) hlogN.le
      _ ≤ Ng := hNlog
  set x : ℝ := max 1 √Sx with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx2 : x ^ 2 ≤ Ng := by
    rcases max_cases 1 √Sx with h | h
    · rw [hx, h.1]; linarith
    · rw [hx, h.1, Real.sq_sqrt hSx0]; exact hSxN
  have hxS : Sx ≤ x ^ 2 := by
    rw [← Real.sq_sqrt hSx0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have hxtr : truncCap (Fintype.card (Site l)) N Ng (AF + 4) ≤ x := by
    refine le_trans (Real.sqrt_le_sqrt ?_) (le_max_right _ _)
    rw [hSx]; nlinarith
  have hexp : Real.exp (-x ^ 2 / 2) ≤ (2 * N * (l : ℝ) ^ 2)⁻¹ * Ng ^ (-D) := by
    have h1 : Real.exp (-x ^ 2 / 2) ≤ Real.exp (-(Sx / 2)) := Real.exp_le_exp.2 (by linarith)
    refine h1.trans ?_
    have h2 : -(Sx / 2) = -Real.log (2 * N * (Fintype.card (Site l) : ℝ)) +
        Real.log Ng * (-(AF + 6 + D)) := by rw [hSx]; ring
    rw [h2, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith), ← Real.rpow_def_of_pos hNg0,
      hcard]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      (by positivity)
  -- the radii
  have hη3 : 3 * η ≤ Ng ^ (-(2 * AF + 11)) := by
    have : Ng ^ (-(2 * AF + 11)) = η * Ng := by
      rw [hη, show -(2 * AF + 11) = -(2 * AF + 12) + 1 by ring, Real.rpow_add hNg0, Real.rpow_one]
    rw [this]; nlinarith
  set ρ : ℝ := x * √(3 * η) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρle : ρ ≤ Ng ^ (-AF) * Ng ^ (-(5 : ℝ)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hρ, mul_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ Ng * Ng ^ (-(2 * AF + 11)) := mul_le_mul hx2 hη3 (by positivity) hNg0.le
      _ = (Ng ^ (-AF) * Ng ^ (-(5 : ℝ))) ^ 2 := by
        rw [← Real.rpow_add hNg0, ← Real.rpow_natCast, ← Real.rpow_mul hNg0.le]
        nth_rw 1 [← Real.rpow_one Ng]
        rw [← Real.rpow_add hNg0]
        congr 1; push_cast; ring
  have hN5 : Ng ^ (-(5 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hρAF : ρ ≤ Ng ^ (-AF) := hρle.trans (mul_le_of_le_one_right (by positivity) hN5)
  have h3ρ : 3 * η ≤ ρ := by
    have h1 : 3 * η ≤ 1 := hη3.trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
    have h2 : 3 * η ≤ √(3 * η) := by
      refine Real.le_sqrt_of_sq_le ?_; nlinarith
    rw [hρ]; nlinarith [Real.sqrt_nonneg (3 * η)]
  -- the coarse node conditions
  set OK' : ℕ → Set (Site l → ℝ) := fun k => if q0 ≤ k ∧ k < N then OK (U k) else ∅ with hOK'
  have hOK'm : ∀ k, MeasurableSet (OK' k) := fun k => by
    simp only [hOK']; split_ifs
    · exact hOK _
    · exact MeasurableSet.empty
  have hOK'e : ∀ k, q0 ≤ k → k < N → OK' k = OK (U k) := fun k h1 h2 => ite_eq_left ⟨h1, h2⟩
  have hstep' : ∀ k < N, 0 ≤ gridTime g' (k + 1) - gridTime g' k ∧
      gridTime g' (k + 1) - gridTime g' k ≤ 3 * η := fun k hk => by
    rw [ht' _ hk, ht' _ hk.le]
    exact ⟨sub_nonneg.2 (stb_time_mono g (hUi k hk).le), (hUs k hk).2⟩
  have hvar' : ∀ k, g'.stepVarN γ k ≤ 3 * η := fun k => by
    by_cases hk : k < N
    · refine (stb_stepVar g' hγ.le k).2.trans ?_
      have h1 : remVar γ (gridTime g' k) ≤ 1 := by
        unfold remVar
        have := Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g' k))
        have := Real.exp_pos (-gridTime g' k)
        nlinarith
      have h2 := hstep' k hk
      have h0 : 0 ≤ remVar γ (gridTime g' k) := mul_nonneg hγ.le (Real.exp_pos _).le
      nlinarith
    · unfold GridNodes.stepVarN
      rw [dite_eq_right hk]; positivity
  have hmesh' : g'.MeshCond Ng (2 * AF + 10) := by
    unfold GridNodes.MeshCond GridNodes.mesh
    have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
    refine ciSup_le fun k => ?_
    have h1 : g'.time k.succ - g'.time k.castSucc = gridTime g' (k + 1) - gridTime g' k := by
      rw [ht' _ k.2, ht' _ k.2.le]; rfl
    rw [h1]
    exact ((hstep' k k.2).2.trans hη3).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  -- the stop
  set kf : ℕ → ℕ := fun r => if r = 0 then q0 else N with hkf
  set act : GridSpace (Site l) N (fun _ => Unit) → ℕ → Prop := fun ω m => q0 ≤ m →
    frozenActive g' γ OK' x q0 (fun _ => z) (m - q0) ω with hact
  set τ : GridSpace (Site l) N (fun _ => Unit) → ℕ := fun ω => stageStop (act ω) kf 0 with hτ
  have hτs : ∀ j, MeasurableSet[gridPast (q0 + j)] {ω | τ ω ≤ j} := by
    have := stb_stop_isStopIdx (Ωs := fun _ : Fin (N + 1) => Unit) act kf 0 fun m => by
      by_cases h : q0 ≤ m
      · have h1 := (frozenSeq_adapted g' γ OK' hOK'm x q0
          (fun _ : GridSpace (Site l) N (fun _ => Unit) => z) measurable_const (m - q0)).2
        rw [Nat.add_sub_cancel' h] at h1
        have e : {ω | act ω m} = {ω | frozenActive g' γ OK' x q0 (fun _ => z) (m - q0) ω} := by
          ext ω; simp [hact, h]
        rw [e]; exact h1
      · have e : {ω | act ω m} = Set.univ := by ext ω; simp [hact, h]
        rw [e]; exact @MeasurableSet.univ _ (gridPast m)
    exact this
  have hτle : ∀ ω, q0 + τ ω ≤ N := fun ω => by
    have := stepTestProb_stop_le (act ω) kf 0
    simp only [hkf, zero_add, one_ne_zero, ↓reduceIte] at this
    change τ ω ≤ N - q0 at this
    omega
  have hτact : ∀ ω, ∀ j < τ ω, frozenActive g' γ OK' x q0 (fun _ => z) j ω := fun ω j hj => by
    have := stepTestProb_stop_ok (act ω) kf 0 hj
    simp only [hkf, ↓reduceIte, hact] at this
    have := this (by omega)
    rwa [Nat.add_sub_cancel_left] at this
  -- the regularity at the coarse nodes
  have hBall : ∀ k, ∀ Z ∈ OK' k, q0 ≤ k ∧ k < N ∧ ∃ B : Set ((Site l → ℝ) × ℝ), IsOpen B ∧
      Convex ℝ B ∧ (∀ q : (Site l → ℝ) × ℝ, ‖q.1 - Z‖ ≤ Ng ^ (-AF) →
        |q.2 - gridTime g' k| ≤ Ng ^ (-AF) → q ∈ B) ∧
        ∀ v v', branchStep_cap B (fun q => Zf q v v') K := fun k Z hZ => by
    by_cases h : q0 ≤ k ∧ k < N
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.1
      rw [hOK'e _ h.1 h.2] at hZ
      obtain h1 := hball _ (hUw j (by omega)) (hUw1 j (by omega)) Z hZ
      rw [← ht' _ h.2.le] at h1
      exact ⟨h.1, h.2, h1⟩
    · simp [hOK', h] at hZ
  have hAF0 : 0 ≤ Ng ^ (-AF) := by positivity
  have hcapN : ∀ {f : (Site l → ℝ) → ℝ} {Z r}, Grid.DerivCap f Z r K →
      Grid.DerivCap f Z r (Ng ^ AF) :=
    fun h Z' hZ' => ⟨(h Z' hZ').1, fun i hi => ((h Z' hZ').2 i hi).trans hKN⟩
  set R : ℝ := 4 * L1 * Real.exp (2 * H0) with hR
  have hRt : ∀ j ≤ q, gridTime g' (q0 + j) - gridTime g' q0 ≤ 2 := fun j hj => by
    rw [ht' _ (by omega), ht' _ (by omega), hUq0]
    have := stb_time_mono g (show U (q0 + j) ≤ i₁ from
      hUN ▸ cpp_mono hUi (by omega) le_rfl)
    linarith
  have hRle : ∀ j ≤ q, 4 * L1 * Real.exp (H0 * (gridTime g' (q0 + j) - gridTime g' q0)) ≤ R :=
    fun j hj => by
      have := hRt j hj
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      nlinarith
  have hbar := hM0 M l γ N (fun _ => Unit) (fun _ => Measure.dirac ()) g' Ng x q0 (fun _ => z) OK' w
    Zf Bf Jf τ Set.univ ((le_max_right _ _).trans hM) hMN hMχ hγ hγ1 hdim hlN hmesh' hx1 hxtr hx2
    (hRt q le_rfl) (hw hz) measurable_const hOK'm hτs hτle (@MeasurableSet.univ _ (gridPast q0))
    (fun ω _ => by rw [ht' q0 (by omega), hUq0]; exact hstart)
    (fun ω _ v v' => by
      obtain ⟨-, -, B, hB, hBc, hBs, hBcap⟩ := hBall q0 z (by
        rw [hOK'e q0 le_rfl (by omega), hUq0]; exact hz)
      have := (conjPassiveDil_slices hB hBc (hBcap v v')).1 z (gridTime g' q0) 0 (fun Z' hZ' => by
        have : Z' = z := by simpa using hZ'
        subst this
        exact hBs _ (by simpa using hAF0) (by simpa using hAF0))
      exact ⟨hcapN this.1, hcapN this.2⟩)
    (fun k Z hZ v v' => by
      obtain ⟨h1, h2, B, hB, hBc, hBs, hBcap⟩ := hBall k Z hZ
      have hs := hstep' k h2
      have := (conjPassiveDil_slices hB hBc (hBcap v v')).1 Z (gridTime g' (k + 1))
        (√(g'.stepVarN γ k) * x) (fun Z' hZ' => by
          refine hBs _ ?_ ?_
          · rw [← dist_eq_norm]
            refine (Metric.mem_closedBall.1 hZ').trans (le_trans ?_ hρAF)
            rw [hρ, mul_comm]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hvar' k)) (by linarith)
          · simp only
            rw [abs_of_nonneg hs.1]; linarith)
      exact ⟨hcapN this.1, hcapN this.2⟩)
    (fun k Z hZ v v' => by
      obtain ⟨h1, h2, B, hB, hBc, hBs, hBcap⟩ := hBall k Z hZ
      have hs := hstep' k h2
      have := (conjPassiveDil_slices hB hBc (hBcap v v')).2 Z (gridTime g' k) (gridTime g' (k + 1))
        (by linarith) (hBs _ (by simpa using hAF0) (by simpa using hAF0))
        (hBs _ (by simpa using hAF0) (by simp only; rw [abs_of_nonneg hs.1]; linarith))
      rw [hcard] at this
      exact ⟨this.1.trans (mul_le_mul_of_nonneg_right hKN (sq_nonneg _)),
        this.2.1.trans (mul_le_mul_of_nonneg_right hK hs.1),
        this.2.2.trans (mul_le_mul_of_nonneg_right hK hs.1)⟩)
    (fun ω _ j hj _ => by
      obtain ⟨ha1, ha2⟩ := hτact ω j hj
      have hjN : q0 + j < N := by have := hτle ω; omega
      have ha3 := ha2
      rw [hOK'e _ (by omega) hjN] at ha3
      have hjq : j < q := by omega
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hgate _ (hUw j hjq.le) (hUw1 j hjq) _ ha3
      rw [← ht' _ hjN.le] at h1 h2 h3 h4 h5 h6
      refine ⟨ha1, ha2, h1, h2, h3, h4, h5, cpp_opLe2_mono (by positivity) ?_ h6⟩
      exact one_div_le_one_div_of_le (by positivity) (hRle j hjq.le))
  -- the coarse event
  set FF : ℕ → Set (Site l → ℝ) := fun k => {Z | OpLe2 (Zf (Z, gridTime g (U k))) R} with hFF
  have hFFm : ∀ k, MeasurableSet (FF k) := fun k => hZm _ (cpp_opLe2_closed R).measurableSet
  set G := conjPassiveProb_G q0 q N rfl z OK' FF (fun k => x * √(g'.stepVarN γ k)) with hG
  have hGm : MeasurableSet G := cpp_G_meas _ _ _ _ _ _ _ _ (fun k _ _ => hOK'm k)
    fun k _ _ => hFFm k
  have hcoarse : gridMeasure (ι := Site l) P
      {ω | (fun k : Fin (N + 1) => gridX g γ (U k) ω) ∈ G} ≤ ENNReal.ofReal (M ^ (-D)) := by
    rw [cpp_coarse_law P g U N hU0 hUi hUn hγ G hGm, ← hg']
    have hprob : gridMeasure (ι := Site l) (Ωs := fun _ : Fin (N + 1) => Unit)
        (fun _ => Measure.dirac ()) Set.univ ≤ 1 := by
      have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
      have : IsProbabilityMeasure (gridMeasure (ι := Site l) (Ωs := fun _ : Fin (N + 1) => Unit)
        (fun _ => Measure.dirac ())) := by unfold gridMeasure; infer_instance
      exact prob_le_one
    refine le_trans (measure_mono ?_) (hbar.trans (mul_le_of_le_one_right (zero_le) hprob))
    rintro ω ⟨t, ht1, ht2⟩
    have htq : (t : ℕ) ≤ q := Nat.lt_succ_iff.1 t.2
    have hfr : ∀ j ≤ (t : ℕ), frozenSeq g' γ OK' x q0 (fun _ => z) ω j =
        (true, z + (gridX g' γ (q0 + j) ω - gridX g' γ q0 ω)) := fun j hj =>
      cpp_frozen g' hγ OK' x q0 z ω j (by omega) fun j' hj' =>
        ht1 ⟨j', by omega⟩ (show j' < (t : ℕ) by omega)
    refine ⟨trivial, t, ?_, ?_⟩
    · by_contra hlt
      have hlt' : τ ω < t := not_le.1 hlt
      have hfail := stepTestProb_stop_fail (act ω) kf 0 (by
        change τ ω < _
        simp only [hkf, zero_add, one_ne_zero, ↓reduceIte]
        omega)
      refine hfail fun _ => ?_
      change frozenActive g' γ OK' x q0 (fun _ => z) (q0 + τ ω - q0) ω
      rw [Nat.add_sub_cancel_left]
      have h1 := hfr (τ ω) hlt'.le
      refine ⟨by rw [h1], ?_⟩
      rw [h1]
      exact (ht1 ⟨τ ω, by omega⟩ hlt').1
    · rw [hfr t le_rfl, ht' _ (by omega)]
      intro hc
      refine ht2 ?_
      change OpLe2 _ R
      refine cpp_opLe2_mono (by positivity) (hRle t htq) ?_
      rw [ht' (q0 + t) (by omega)]
      exact hc
  -- the fluctuation event
  set Fl : Fin N → Set (GridSpace (Site l) n Ωs) := fun a => {ω | ∃ k, U a ≤ k ∧ k ≤ U (a + 1) ∧
    ∃ y, x * √(∑ i ∈ Finset.Ico (U a) (U (a + 1)), g.stepVarN γ i) <
      |gridX g γ k ω y - gridX g γ (U a) ω y|} with hFl
  have hvarU : ∀ a < N, ∑ i ∈ Finset.Ico (U a) (U (a + 1)), g.stepVarN γ i = g'.stepVarN γ a := by
    intro a ha
    have h := stb_tele (fun i => -remVar γ (gridTime g i)) (hUi a ha).le
    have e2 : ∑ i ∈ Finset.Ico (U a) (U (a + 1)), g.stepVarN γ i =
        ∑ i ∈ Finset.Ico (U a) (U (a + 1)),
          (-remVar γ (gridTime g (i + 1)) - -remVar γ (gridTime g i)) :=
      Finset.sum_congr rfl fun i _ => by rw [stb_stepVar_eq]; ring
    rw [e2, h, stb_stepVar_eq, ht' _ ha, ht' _ ha.le]; ring
  have hfluct : gridMeasure (ι := Site l) P (⋃ a, Fl a) ≤ ENNReal.ofReal (M ^ (-D)) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun (a : Fin N) _ =>
      conjPassiveProb_fluct P g hγ (hUi a a.2) ((cpp_mono hUi a.2 le_rfl).trans hUn)
        (by linarith : 0 ≤ x)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (N : ℝ) * (2 * (l : ℝ) ^ 2 * Real.exp (-x ^ 2 / 2)) ≤
        (N : ℝ) * (2 * (l : ℝ) ^ 2 * ((2 * N * (l : ℝ) ^ 2)⁻¹ * Ng ^ (-D))) := by gcongr
      _ = Ng ^ (-D) := by
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
        field_simp
      _ ≤ M ^ (-D) := by
        rw [Real.rpow_neg hNg0.le, Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow (by linarith) hMN hD.le)
  -- the fine event
  refine le_trans (measure_mono (t := {ω | (fun k : Fin (N + 1) => gridX g γ (U k) ω) ∈ G} ∪
    ⋃ a, Fl a) ?_) ((measure_union_le _ _).trans ((add_le_add hcoarse hfluct).trans
      (le_of_eq (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring))))
  rintro ω ⟨t, ht1, ht2, ht3, ht4⟩
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hnG, hnF⟩ := hcon
  have hflc : ∀ a < N, ∀ k, U a ≤ k → k ≤ U (a + 1) → ∀ y,
      |gridX g γ k ω y - gridX g γ (U a) ω y| ≤ x * √(g'.stepVarN γ a) := by
    intro a ha k h1 h2 y
    by_contra h
    refine hnF (Set.mem_iUnion.2 ⟨⟨a, ha⟩, k, h1, h2, y, ?_⟩)
    rw [hvarU a ha]; exact not_le.1 h
  -- the coarse bound at a coarse node up to the contact
  have hco : ∀ s ≤ q, U (q0 + s) ≤ t →
      OpLe2 (Zf (z + (gridX g γ (U (q0 + s)) ω - gridX g γ i ω), gridTime g (U (q0 + s)))) R := by
    intro s hs hst
    by_contra h
    refine hnG ⟨⟨s, by omega⟩, fun j hj => ⟨?_, ?_⟩, ?_⟩
    · have hj' : (j : ℕ) < s := hj
      rw [hOK'e _ (by omega) (by omega)]
      simp only [hUq0]
      refine ht3 _ (hUw j (by omega)) (lt_of_lt_of_le ?_ hst)
      exact (hUi (q0 + j) (by omega)).trans_le (cpp_mono hUi (by omega) (by omega))
    · exact fun y => hflc (q0 + j) (by omega) _ (hUi _ (by omega)).le le_rfl y
    · simp only [hUq0]; exact h
  rcases Nat.eq_or_lt_of_le ht1 with h | h
  · have h1 := hco 0 (Nat.zero_le _) (by rw [add_zero, hUq0]; exact ht1)
    rw [add_zero, hUq0, h] at h1
    subst h
    exact ht4 (cpp_opLe2_mono hR0.le (by linarith) h1)
  · obtain ⟨a, ha, ha1, ha2⟩ := cpp_block (u := u) (q := q) (m := t) (by rw [hu0]; exact h)
      (by rw [huq]; exact ht2)
    rw [← hUge] at ha1 ha2
    have h1 := hco a ha.le ha1.le
    have hZOK := ht3 _ (hUw a ha.le) ha1
    obtain ⟨B, hB, hBc, hBs, hBcap⟩ := hball _ (hUw a ha.le) (hUw1 a ha) _ hZOK
    have hst := hUs (q0 + a) (by omega)
    have htm := stb_time_mono g ha1.le
    have htm2 := stb_time_mono g ha2
    have hd1 : ‖z + (gridX g γ t ω - gridX g γ i ω) -
        (z + (gridX g γ (U (q0 + a)) ω - gridX g γ i ω))‖ ≤ ρ := by
      refine (pi_norm_le_iff_of_nonneg hρ0).2 fun y => ?_
      have h2 := hflc (q0 + a) (by omega) t ha1.le ha2 y
      rw [Real.norm_eq_abs]
      refine le_trans (le_of_eq ?_) (h2.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hvar' _)) (by linarith)))
      congr 1
      simp only [Pi.sub_apply, Pi.add_apply]; ring
    have hd2 : |gridTime g t - gridTime g (U (q0 + a))| ≤ ρ := by
      rw [abs_of_nonneg (by linarith)]
      have : gridTime g (U (q0 + a + 1)) = gridTime g (U (q0 + (a + 1))) := by rw [add_assoc]
      linarith [hst.2]
    refine ht4 (cpp_opLe2_mono (by positivity) ?_ (cpp_opLe2_add (ε := K * ρ) hR0.le
      (by positivity) h1
      fun v v' => (cpp_cap_incr hB hBc (hBcap v v')
        (hBs _ (by simpa using hAF0) (by simpa using hAF0))
        (hBs (_, _) (hd1.trans hρAF) (hd2.trans hρAF))).trans
          (mul_le_mul_of_nonneg_left (max_le hd1 hd2) hK0)))
    have h5 : 2 * (l : ℝ) ^ 2 * (K * ρ) ≤ 1 := by
      calc 2 * (l : ℝ) ^ 2 * (K * ρ) = 2 * (((l : ℝ) ^ 2 * K) * ρ) := by ring
        _ ≤ 2 * (Ng ^ AF * (Ng ^ (-AF) * Ng ^ (-(5 : ℝ)))) := by gcongr
        _ = 2 * Ng ^ (-(5 : ℝ)) := by
          rw [← mul_assoc (Ng ^ AF), ← Real.rpow_add hNg0]; simp
        _ ≤ 2 * Ng ^ (-(1 : ℝ)) := by
          gcongr
          · linarith
          · norm_num
        _ ≤ 1 := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hNg0]; linarith
    linarith

end Barrier

/-! ### The states of the root field -/

section State

variable {l : ℕ} [NeZero l]

/-- The rescaled state (11.1) of the root field of `H₀ + diag Z` at `q = (Z, s)`. -/
def conjPassiveProb_state (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ)
    (q : (Site l → ℝ) × ℝ) : RespData l :=
  baseBranch H0 E γ Y (rootField' H0 E γ) q

private theorem cpp_Q_scale (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) {Y : ℝ} (hY : 0 < Y)
    (q : (Site l → ℝ) × ℝ) :
    analyticQ (conjPassiveProb_state H0 E γ Y q).G (conjPassiveProb_state H0 E γ Y q).β =
      analyticQ (stateG' H0 E γ q) (remVar γ q.2) := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  ext a b
  simp only [analyticQ, conjPassiveProb_state, baseBranch, baseData, stateG', Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

private theorem cpp_cap_congr {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {U W : Set E'} (hW : IsOpen W) (hWU : W ⊆ U)
    {f g : E' → F'} {T : ℝ} (hf : branchStep_cap U f T) (hfg : ∀ q ∈ W, f q = g q) :
    branchStep_cap W g T := by
  refine ⟨hf.1, (hf.2.1.mono hWU).congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hW.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q (hWU hq) j hj

/-- Entries at most `e` give the operator bound `l²e`. -/
private theorem cpp_op_entry {M : Matrix (Site l) (Site l) ℂ} {e : ℝ}
    (h : ∀ a b, ‖M a b‖ ≤ e) : OpNormLe M ((l : ℝ) ^ 2 * e) := by
  intro v
  have h1 : ∀ a, ‖(M *ᵥ v) a‖ ^ 2 ≤ e ^ 2 * ((l : ℝ) ^ 2 * ∑ b, ‖v b‖ ^ 2) := fun a => by
    have h2 : ‖(M *ᵥ v) a‖ ≤ e * ∑ b, ‖v b‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h a b) (norm_nonneg _)
    have h3 : (∑ b, ‖v b‖) ^ 2 ≤ (l : ℝ) ^ 2 * ∑ b, ‖v b‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Site l)))
        (f := fun b => ‖v b‖)
      rwa [Finset.card_univ, stb_card] at this
    calc ‖(M *ᵥ v) a‖ ^ 2 ≤ (e * ∑ b, ‖v b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = e ^ 2 * (∑ b, ‖v b‖) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  refine (Finset.sum_le_sum fun a _ => h1 a).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, stb_card]
  ring

/-- Near a state of the domain with `‖𝒬‖ ≤ 1/4` and field cap `V`, the root field is `C³` with
polynomial caps for `β`, `ν` and `G`. -/
private theorem cpp_branch {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A) {H0 : Matrix (Site l) (Site l) ℂ} {E γ V δ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hV : (l : ℝ) ^ 2 ≤ V)
    (hβV : (remVar γ p.2)⁻¹ ≤ V) (hp : p ∈ rootDomain' H0 E γ)
    (hQ : OpNormLe (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) (1 / 4))
    (hcap : FieldCap (stateData' H0 E γ p) V) (hδ0 : 0 < δ)
    (hδ : δ * (512 * ((Cd + 16) * V ^ (A + 2)) ^ 3) ≤ (3 / 4000) ^ 2 * V ^ (-36 : ℝ)) :
    BaseExpand_Prim H0 E γ (rootField' H0 E γ) {q | ‖q.1 - p.1‖ + |q.2 - p.2| < δ} V
      ((Cd + 16) * V ^ (A + 2)) := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hV
  have hV0 : 0 < V := by linarith
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) := by
    obtain ⟨ν, q, hν⟩ := id hp
    have e := (rootField_eq' hH hν hγ).2
    rw [e]; exact hν.1
  set T := (Cd + 16) * V ^ (A + 2) with hT
  have hT16 : 16 ≤ T := by
    have h1 : 1 ≤ V ^ (A + 2) := Real.one_le_rpow hV1 (by linarith)
    nlinarith
  have hT0 : 0 < T := by linarith
  set c : ℝ := 1 / (1000 * (4 / 3)) with hc
  have hcv : c = 3 / 4000 := by norm_num [hc]
  have hc0 : 0 < c := by rw [hcv]; norm_num
  set ρ := c * V ^ (-18 : ℝ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hV18 : V ^ (-18 : ℝ) ≤ V⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  have hVi : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV1
  have hρV : ρ ≤ V⁻¹ := by
    have h0 : 0 ≤ V ^ (-18 : ℝ) := by positivity
    calc ρ ≤ 1 * V ^ (-18 : ℝ) := mul_le_mul_of_nonneg_right (by rw [hcv]; norm_num) h0
      _ ≤ V⁻¹ := by linarith
  set R := c * V ^ (-18 : ℝ) * ρ with hR
  have hRe : R = (3 / 4000) ^ 2 * V ^ (-36 : ℝ) := by
    rw [hR, hρ, hcv]
    have : V ^ (-36 : ℝ) = V ^ (-18 : ℝ) * V ^ (-18 : ℝ) := by
      rw [← Real.rpow_add hV0]; norm_num
    rw [this]
    ring
  rw [← hRe] at hδ
  have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
  have hR0 : 0 < R := by positivity
  have hδR' : δ ≤ R := by nlinarith
  have hR1 : R ≤ 1 / 2 := by
    have h1 : V ^ (-36 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
    rw [hRe]
    nlinarith [Real.rpow_pos_of_pos hV0 (-36 : ℝ)]
  have hinv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => rootField' H0 E γ p) p) (4 / 3) := by
    obtain ⟨h1, h2⟩ := stp_invCap hQ
    exact (invBound_iff_opNormLe _ (4 / 3) (div_pos hβ (one_div_pos.2 hγ)) hroot.2.2).2 ⟨h1, h2⟩
  obtain ⟨hB, hpU, hνp, hst, -, hder⟩ := hbr l H0 E γ V ρ p (rootField' H0 E γ p) hH hγ hV hβV
    hroot hinv hcap hρ0 le_rfl
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < c * V ^ (-18 : ℝ) * ρ}
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ :=
    fun q => (baseStep H0 E γ ρ q (rootField' H0 E γ p)).getD 0
  obtain ⟨hP, -⟩ := be_prim hH hγ hV hβV hroot hcap hρV hCd hA hB
    (fun q hq => by
      have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < R := hq
      linarith [norm_nonneg (q.1 - p.1)])
    (fun q hq => (hst q hq).2) hder
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < δ} with hW
  have hWo : IsOpen W := (be_W p δ).1
  have hWU : W ⊆ U := fun q hq => lt_of_lt_of_le hq hδR'
  have hkey : ∀ q ∈ W, ν q = rootField' H0 E γ q := by
    intro q hq
    have hqU : q ∈ U := hWU hq
    have hobs : ∀ q', (fun q => analyticQ (baseData H0 E γ 1 q (ν q)).G
        (baseData H0 E γ 1 q (ν q)).β) q' = analyticQ (baseBranch_G H0 E γ ν q')
        (remVar γ q'.2) := fun q' => by
      simp [baseData, baseBranch_G]
    have hent : ∀ a b, ‖(analyticQ (baseBranch_G H0 E γ ν q) (remVar γ q.2) -
        analyticQ (baseBranch_G H0 E γ ν p) (remVar γ p.2)) a b‖ ≤ 64 * T ^ 3 * δ := fun a b => by
      have h1 := cpp_cap_incr hP.isOpen (be_W p _).2.1 (be_obs_Q hP one_pos a b) hpU hqU
      have e1 := congrFun (congrFun (hobs q) a) b
      have e2 := congrFun (congrFun (hobs p) a) b
      simp only at e1 e2
      rw [e1, e2] at h1
      rw [Matrix.sub_apply]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (((be_W p 0).2.2 q).trans (le_of_lt hq)) (by positivity))
    have hD := cpp_op_entry hent
    have hGp : baseBranch_G H0 E γ ν p = stateG' H0 E γ p := by
      rw [baseBranch_G, hνp, stateG']
    rw [hGp] at hD
    have hsm : (l : ℝ) ^ 2 * (64 * T ^ 3 * δ) ≤ 1 / 4 := by
      have h1 : 64 * T ^ 3 * δ ≤ R / 8 := by linarith
      have h2 : R ≤ V⁻¹ := by
        calc R = ρ * (c * V ^ (-18 : ℝ)) := by rw [hR]
          _ ≤ V⁻¹ * 1 := mul_le_mul hρV (hρV.trans hVi) hρ0.le (by positivity)
          _ = V⁻¹ := mul_one _
      calc (l : ℝ) ^ 2 * (64 * T ^ 3 * δ) ≤ V * (V⁻¹ / 8) :=
            mul_le_mul hV (h1.trans (by linarith)) (by positivity) hV0.le
        _ ≤ 1 / 4 := by rw [← mul_div_assoc, mul_inv_cancel₀ hV0.ne']; norm_num
    have hgap : OpNormLe (analyticQ (baseBranch_G H0 E γ ν q) (remVar γ q.2)) (1 / 2) := by
      open scoped Matrix.Norms.L2Operator in
      rw [lateSmoothSteps_opNormLe_iff (by norm_num)] at hQ ⊢
      rw [lateSmoothSteps_opNormLe_iff (by positivity)] at hD
      have e : analyticQ (baseBranch_G H0 E γ ν q) (remVar γ q.2) =
          analyticQ (stateG' H0 E γ p) (remVar γ p.2) +
          (analyticQ (baseBranch_G H0 E γ ν q) (remVar γ q.2) -
            analyticQ (stateG' H0 E γ p) (remVar γ p.2)) := by abel
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    exact (rootField_eq' hH (q := 1 / 2) ⟨hP.root q hqU, by norm_num, by norm_num, hgap⟩ hγ).2.symm
  refine ⟨hWo, hP.one_le, hP.one_le_T, hP.sq_le, fun q hq => ?_, fun q hq => ?_,
    fun q hq => hP.beta_lo q (hWU hq), cpp_cap_congr hWo hWU hP.cap_beta fun _ _ => rfl,
    fun x => cpp_cap_congr hWo hWU (hP.cap_nu x) fun q hq => congrFun (hkey q hq) x,
    fun a b => cpp_cap_congr hWo hWU (hP.cap_G a b) fun q hq => ?_⟩
  · rw [← hkey q hq]; exact hP.root q (hWU hq)
  · rw [← hkey q hq]; exact hP.field q (hWU hq)
  · rw [baseBranch_G, baseBranch_G, hkey q hq]

/-- Powers absorb constants. -/
private theorem cpp_pow_abs (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ V : ℝ in atTop, C * V ^ a ≤ V ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop C,
    eventually_gt_atTop (0 : ℝ)] with V h1 hV
  calc C * V ^ a ≤ V ^ (b - a) * V ^ a := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = V ^ b := by rw [← Real.rpow_add hV]; congr 1; ring

/-- The exponent of the regularity constants of the passive field. -/
def conjPassiveProb_AF (A : ℝ) : ℝ := 30 * A + 96

/-- The passive field of a window is `C³` on a ball of polynomial radius around every state with
the node conditions, with polynomial caps. -/
private theorem cpp_field_ball {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A) (L₂ : ℝ) (hL₂ : 1 ≤ L₂) :
    ∀ᶠ V : ℝ in atTop, ∀ (l : ℕ) [NeZero l], V = (l : ℝ) ^ 2 →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (di : RespData l)
      (φ : Site l → ℝ) (r v δ : ℝ), RealSym H0 → 0 < γ → 0 < Y → Y ≤ V →
      (remVar γ p.2)⁻¹ ≤ V → p ∈ rootDomain' H0 E γ →
      OpNormLe (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) (1 / 4) →
      FieldCap (stateData' H0 E γ p) V →
      let d := conjPassiveProb_state H0 E γ Y p
      V⁻¹ ≤ d.β → (∀ x, 1 / 2 ≤ d.y x) → 0 < di.β → di.β ≤ V →
      (∀ x, 0 < di.y x ∧ di.y x ≤ 3) → 0 ≤ v → v ≤ V ^ 4 → 0 ≤ δ → L₂ * δ ≤ 1 / 8 →
      (∀ x, |di.y x / d.y x - 1| ≤ δ) →
      OpLe (passiveWidth d.β v • conjPassiveCol_T (realL d) φ r (passiveWidth d.β v)) L₂ →
      ∃ B : Set ((Site l → ℝ) × ℝ), IsOpen B ∧ Convex ℝ B ∧
        (∀ q : (Site l → ℝ) × ℝ, ‖q.1 - p.1‖ ≤ V ^ (-conjPassiveProb_AF A) →
          |q.2 - p.2| ≤ V ^ (-conjPassiveProb_AF A) → q ∈ B) ∧
        ∀ u u', branchStep_cap B
          (fun q => dil (conjPassiveDil_Z di (conjPassiveProb_state H0 E γ Y q) φ r v) u u')
          (V ^ (conjPassiveProb_AF A - 1)) := by
  filter_upwards [cpp_pow_abs (9 * (Cd + 16) ^ 2) (show 2 * A + 5 < 2 * A + 6 by linarith),
    cpp_pow_abs (8 * L₂) (show 1 < 2 * A + 6 by linarith),
    cpp_pow_abs (512 * (Cd + 16) ^ 3 / (3 / 4000) ^ 2)
      (show -(4 * A + 50) + 3 * (A + 2) < -36 by linarith),
    cpp_pow_abs 1536 (show 4 + 15 * (2 * A + 6) < conjPassiveProb_AF A - 1 by
      unfold conjPassiveProb_AF; linarith), eventually_ge_atTop (3 : ℝ)] with V e1 e2 e3 e4 hV3
  intro l _ hVl H0 E γ Y p di φ r v δ hH hγ hY hYV hβV hp hQ hcap d hβ hy hβi hβiV hyi hv hvV hδ hδL
    hyy hO
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  set T := (Cd + 16) * V ^ (A + 2) with hT
  set T₁ := V ^ (2 * A + 6) with hT₁
  set δB := V ^ (-(4 * A + 50)) with hδB
  have hT1 : 1 ≤ T := by
    have h1 : 1 ≤ V ^ (A + 2) := Real.one_le_rpow hV1 (by linarith)
    nlinarith
  have hδB0 : 0 < δB := by positivity
  have hT3 : ((Cd + 16) * V ^ (A + 2)) ^ 3 = (Cd + 16) ^ 3 * V ^ (3 * (A + 2)) := by
    rw [mul_pow, ← Real.rpow_natCast (V ^ (A + 2)), ← Real.rpow_mul hV0.le]
    congr 2; push_cast; ring
  have hT2 : T ^ 2 = (Cd + 16) ^ 2 * V ^ (2 * A + 4) := by
    rw [hT, mul_pow, ← Real.rpow_natCast (V ^ (A + 2)), ← Real.rpow_mul hV0.le]
    congr 2; push_cast; ring
  have hP := cpp_branch (δ := δB) hCd hA hbr hH hγ hVl.ge hβV hp hQ hcap hδB0 (by
    rw [hT3]
    have h : δB * (512 * ((Cd + 16) ^ 3 * V ^ (3 * (A + 2)))) = (3 / 4000) ^ 2 *
        (512 * (Cd + 16) ^ 3 / (3 / 4000) ^ 2 * V ^ (-(4 * A + 50) + 3 * (A + 2))) := by
      rw [Real.rpow_add hV0, ← hδB]; field_simp
    rw [h]
    exact mul_le_mul_of_nonneg_left e3 (by norm_num))
  set B : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < δB} with hB
  have hpB : p ∈ B := by change ‖p.1 - p.1‖ + |p.2 - p.2| < δB; simpa using hδB0
  have hdβ0 : 0 < d.β := lt_of_lt_of_le (by positivity) hβ
  have hωβ : passiveWidth di.β v * di.β = di.β + v := by
    rw [passiveWidth]; field_simp
  have hV4 : V ≤ V ^ 4 := le_self_pow₀ hV1 (by norm_num)
  have key := conjPassiveDil_caps (Q := 6 * V ^ 4) (Lb := 2 * V) (T₁ := T₁) (R := δB) hH hγ hY hP
    (be_W p δB).1 (be_W p δB).2.1 (le_refl B) hpB (fun x => (hyi x).1) hv φ r hδ hL₂ hδL hyy hO
    (fun x => by
      have h1 : V⁻¹ * (1 / 2) ≤ d.β * d.y x := mul_le_mul hβ (hy x) (by norm_num) hdβ0.le
      calc (1 : ℝ) = 2 * V * (V⁻¹ * (1 / 2)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity))
    (fun x z => by
      have hω : 0 ≤ passiveWidth di.β v := by
        rw [passiveWidth]; have : 0 ≤ v / di.β := by positivity
        linarith
      refine ⟨by positivity, ?_⟩
      have h1 : ∀ x, √(di.β * di.y x) ≤ √(di.β * 3) := fun x =>
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hyi x).2 hβi.le)
      calc _ ≤ passiveWidth di.β v * (√(di.β * 3) * √(di.β * 3)) := by
            gcongr
            · exact (hyi x).2
            · exact (hyi z).2
        _ = 3 * (passiveWidth di.β v * di.β) := by
            rw [Real.mul_self_sqrt (by positivity)]; ring
        _ ≤ _ := by rw [hωβ]; linarith)
    (Real.one_le_rpow hV1 (by linarith))
    (by
      refine le_trans ?_ e1
      calc Y * (1 + 8 * T ^ 2) ≤ V * (9 * T ^ 2) := by
            refine mul_le_mul hYV ?_ (by positivity) hV0.le
            nlinarith [one_le_pow₀ (n := 2) hT1]
        _ = _ := by
          rw [hT2, show 2 * A + 5 = 1 + (2 * A + 4) by ring, Real.rpow_add hV0 1, Real.rpow_one]
          ring)
    (by refine le_trans (le_of_eq ?_) e2; rw [Real.rpow_one]; ring)
    (fun q hq => ((be_W p 0).2.2 q).trans (le_of_lt hq))
    (by
      rw [hδB, hT₁, ← Real.rpow_natCast (V ^ (2 * A + 6)), ← Real.rpow_mul hV0.le,
        ← Real.rpow_add hV0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hV1 (by push_cast; linarith))
  refine ⟨B, (be_W p δB).1, (be_W p δB).2.1, fun q h1 h2 => ?_, fun u u' =>
    be_cap_mono (key u u') ?_⟩
  · have h3 : V ^ (-conjPassiveProb_AF A) ≤ V⁻¹ * δB := by
      rw [hδB, ← Real.rpow_neg_one, ← Real.rpow_add hV0]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by unfold conjPassiveProb_AF; linarith)
    have h4 : V⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hV3
    change ‖q.1 - p.1‖ + |q.2 - p.2| < δB
    nlinarith
  · refine le_trans (le_of_eq ?_) e4
    rw [hT₁, ← Real.rpow_natCast (V ^ (2 * A + 6)), ← Real.rpow_mul hV0.le, Real.rpow_add hV0]
    have : V ^ (4 : ℝ) = V ^ 4 := by exact_mod_cast Real.rpow_natCast V 4
    rw [this]
    push_cast
    rw [mul_comm (15 : ℝ)]
    ring

end State

/-! ### The node conditions of the passive tests -/

section Node

variable {l : ℕ} [NeZero l]

/-- The node conditions of the passive tests on one state, from (14.2) [wa:ordinary]: the field is
within `1/4` of `m/Y`, `‖𝒬‖ ≤ 1/4`, `J₀ ≤ η𝔪`, and `p_{k,x} ≤ C_p` at the integer widths. -/
def ConjPassiveProb_Node (m : ℂ) (η Cp : ℝ) (d : RespData l) : Prop :=
  (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ 1 / 4) ∧ OpNormLe (analyticQ d.G d.β) (1 / 4) ∧
    d.J 0 ≤ η * d.m ∧ ∀ k : ℕ, 1 ≤ k → ∀ x, (passiveN d.C k x x).re / (d.m * d.mass x) ≤ Cp

/-- The conditions of §14.6 that link a state to the start `d_i` of its window: `|y_i/y − 1| ≤ δ`
and the provisional bounds of (14.16) [wa:tworates] and (14.17) [wa:pass4] in both signs. -/
def ConjPassiveProb_Link (di d : RespData l) (φ : Site l → ℝ) (r v δ L₂ σ : ℝ) : Prop :=
  (∀ x, |di.y x / d.y x - 1| ≤ δ) ∧
    ∀ e : ℝ, e = 1 ∨ e = -1 → ConjPassiveDil_Caps d φ (e * r) v L₂ (1 / 4) σ

/-- The potentials `Z` at time `s` that carry a root state with the node and window conditions. -/
def conjPassiveProb_ok (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (m : ℂ) (η Cp : ℝ)
    (di : RespData l) (φ : Site l → ℝ) (r v δ L₂ σ s : ℝ) : Set (Site l → ℝ) :=
  {Z | (Z, s) ∈ rootDomain' H0 E γ ∧
    ConjPassiveProb_Node m η Cp (conjPassiveProb_state H0 E γ m.im (Z, s)) ∧
    ConjPassiveProb_Link di (conjPassiveProb_state H0 E γ m.im (Z, s)) φ r v δ L₂ σ}

private theorem cpp_dom_root {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) := by
  obtain ⟨ν, q, hν⟩ := id hp
  rw [(rootField_eq' hH hν hγ).2]; exact hν.1

private theorem cpp_dom_state {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y : ℝ}
    (hγ : 0 < γ) (hY : 0 < Y) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    RootState (conjPassiveProb_state H0 E γ Y p) ∧
      ∀ x, 0 < (conjPassiveProb_state H0 E γ Y p).y x := by
  have hr := cpp_dom_root hH hγ hp
  refine ⟨(conjPassiveDil_root hH hγ hY hr).1, fun x => ?_⟩
  change 0 < (rootField' H0 E γ p x / (Y : ℂ)).im
  rw [Complex.div_ofReal_im]
  exact div_pos (hr.2.2 x) hY

/-- The sizes of the frame for large `𝔪`. -/
private theorem cpp_sizes (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) :
    ∀ᶠ 𝔪 : ℝ in atTop, 2 ≤ 𝔪 ∧ 60 * Real.log 𝔪 ≤ 𝔪 ∧ ∀ Y s : ℝ, c₀ ≤ Y →
      Y ≤ C₀ * (2 + Real.log 𝔪) → 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
      Y ≤ 𝔪 ∧ (remVar (1 / 𝔪) s)⁻¹ ≤ 𝔪 ^ 64 ∧
        2 * (𝔪 ^ 64)⁻¹ ≤ Y ^ 2 * remVar (1 / 𝔪) s ∧ Y ^ 2 * remVar (1 / 𝔪) s ≤ 𝔪 := by
  have hl : ∀ᶠ 𝔪 : ℝ in atTop, (60 + |C₀|) * Real.log 𝔪 ≤ 𝔪 / 2 := by
    have h1 := (Real.isLittleO_log_id_atTop).bound (c := (2 * (60 + |C₀|))⁻¹) (by positivity)
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with N hN hN1
    rw [Real.norm_of_nonneg (Real.log_nonneg hN1), id, Real.norm_of_nonneg (by linarith),
      inv_mul_eq_div, le_div_iff₀ (by positivity)] at hN
    linarith
  filter_upwards [hl, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (4 * |C₀|),
    eventually_ge_atTop (2 / c₀ ^ 2)] with 𝔪 h1 h2 h3 h4
  have h0 : 0 < 𝔪 := by linarith
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have hC := abs_nonneg C₀
  refine ⟨h2, by nlinarith, fun Y s hY1 hY2 hs0 hs1 => ?_⟩
  have hYm : Y ≤ 𝔪 := by
    have : C₀ * (2 + Real.log 𝔪) ≤ |C₀| * (2 + Real.log 𝔪) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    nlinarith
  have hexp : (𝔪 ^ 60)⁻¹ ≤ Real.exp (-s) := by
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.2 hs1).trans (le_of_eq ?_))
    rw [show (60 : ℝ) * Real.log 𝔪 = ((60 : ℕ) : ℝ) * Real.log 𝔪 by norm_num, Real.exp_natCast_mul,
      Real.exp_log h0]
  have hr1 : (𝔪 ^ 61)⁻¹ ≤ remVar (1 / 𝔪) s := by
    calc (𝔪 ^ 61)⁻¹ = 1 / 𝔪 * (𝔪 ^ 60)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hr2 : remVar (1 / 𝔪) s ≤ 1 / 𝔪 := by
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    exact mul_le_of_le_one_right (by positivity) this
  have hr0 : 0 < remVar (1 / 𝔪) s := lt_of_lt_of_le (by positivity) hr1
  have hY0 : 0 < Y := hc₀.trans_le hY1
  refine ⟨hYm, ?_, ?_, ?_⟩
  · have h6 : (remVar (1 / 𝔪) s)⁻¹ ≤ 𝔪 ^ 61 := (inv_le_comm₀ (by positivity) hr0).1 hr1
    exact h6.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  · have h5 : 2 ≤ c₀ ^ 2 * 𝔪 ^ 3 := by
      rw [div_le_iff₀ (by positivity)] at h4
      have : 𝔪 ≤ 𝔪 ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith [sq_nonneg c₀]
    calc 2 * (𝔪 ^ 64)⁻¹ ≤ c₀ ^ 2 * 𝔪 ^ 3 * (𝔪 ^ 64)⁻¹ :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = c₀ ^ 2 * (𝔪 ^ 61)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hc₀.le hY1 2) hr1 (by positivity) (by positivity)
  · calc _ ≤ 𝔪 ^ 2 * (1 / 𝔪) := mul_le_mul (pow_le_pow_left₀ hY0.le hYm 2) hr2 hr0.le
          (by positivity)
      _ = 𝔪 := by field_simp

/-- A lower bound on `𝔟` for large `𝔪`. -/
private theorem cpp_b_large (Ab 𝔟₀ : ℝ) (hAb : 1 ≤ Ab) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 𝔟₀ ≤ 𝔟 := by
  filter_upwards [eventually_ge_atTop (max 1 𝔟₀ ^ Ab)] with 𝔪 h 𝔟 h𝔟 h1
  exact (le_max_right _ _).trans ((Real.rpow_le_rpow_iff (by positivity) h𝔟.le
    (by linarith : (0 : ℝ) < Ab)).1 (h.trans h1))

/-- What a state with the node conditions gives: the hypotheses of the gate of (14.14) [wa:trace]
and of the regularity of the field. -/
private theorem cpp_node_facts {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A) (c₀ C₀ Ab B₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) : ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E Cp s : ℝ) (Z : Site l → ℝ), RealSym H0 → 1 ≤ Cp →
      0 ≤ s → s ≤ 60 * Real.log 𝔪 → (Z, s) ∈ rootDomain' H0 E (1 / 𝔪) →
      let d := conjPassiveProb_state H0 E (1 / 𝔪) m.im (Z, s)
      ConjPassiveProb_Node m (𝔟 ^ (-(dExp / 12))) Cp d →
      (∃ U, BranchState' H0 E (1 / 𝔪) m.im (Ab * (2 * B₀ + 64)) (4 / 3) 𝔟
        (rootField' H0 E (1 / 𝔪)) U (Z, s)) ∧
      (∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4) ∧ PassiveDiagLine d (2 * Cp) ∧
      OpNormLe (analyticQ (stateG' H0 E (1 / 𝔪) (Z, s)) (remVar (1 / 𝔪) s)) (1 / 4) ∧
      FieldCap (stateData' H0 E (1 / 𝔪) (Z, s)) ((l : ℝ) ^ 2) := by
  filter_upwards [passDiagData_nodePt c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀, eventually_ge_atTop (2 : ℝ),
    cpp_b_large Ab 2 hAb] with 𝔪 hnode h2 hbl
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre H0 E Cp s Z hH hCp hs0 hs1 hdom d hN
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have h𝔟1 : 1 < 𝔟 := by linarith [hbl 𝔟 h𝔟0 h𝔪𝔟]
  obtain ⟨hν, hQ, hJ, hpass⟩ := hN
  have hroot := cpp_dom_root hH hγ hdom
  obtain ⟨hRS, hy0⟩ := cpp_dom_state hH hγ hY hdom
  have hline := passDiagNode_line_of_nat d hRS hpass
  have hQ' := hQ
  rw [cpp_Q_scale H0 E (1 / 𝔪) hY] at hQ'
  have hPt := hnode 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre H0 E 19 (2 * Cp)
    (𝔟 ^ (-(dExp / 12))) s Z (rootField' H0 E (1 / 𝔪) (Z, s)) hH le_rfl hs0 hs1 hroot hν hQ hJ
    (Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by norm_num [dExp])) (by linarith) hline
  have hcap : FieldCap (stateData' H0 E (1 / 𝔪) (Z, s)) ((l : ℝ) ^ 2) := hPt.cap
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    exact one_le_pow₀ this
  have hP := cpp_branch (δ := (3 / 4000) ^ 2 * ((l : ℝ) ^ 2) ^ (-36 : ℝ) /
      (512 * ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ^ 3)) hCd hA hbr hH hγ le_rfl hPt.beta_le
      hdom hQ'
    hcap (by positivity) (le_of_eq (div_mul_cancel₀ _ (by positivity)))
  refine ⟨⟨_, hH, hγ, hY, h𝔟1, ⟨hP.isOpen, contDiffOn_pi.2 fun x => (hP.cap_nu x).2.1, hP.root⟩,
    ?_, ?_, hPt.size⟩, fun x => ?_, hline, hQ', hcap⟩
  · simp only [Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    positivity
  · obtain ⟨h1, h2⟩ := stp_invCap hQ
    refine (invBound_iff_opNormLe _ (4 / 3) (div_pos hRS.1 hRS.2.1) hy0).2 ⟨h1, h2⟩
  · have h1 := (Complex.abs_im_le_norm _).trans (hν x)
    rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne'] at h1
    have h2 := abs_le.1 h1
    change 3 / 4 ≤ (d.ν x).im ∧ (d.ν x).im ≤ 5 / 4
    constructor <;> linarith

end Node

/-! ### One window -/

section Window

variable {l : ℕ} [NeZero l]

private theorem cpp_opLe_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : OpLe M s) : OpLe M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem cpp_cols_mono {K1 Cs σ σ' : ℝ} {w : Site l → ℝ}
    {Z : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ} (hCs : 0 ≤ Cs) (hσ : σ ≤ σ')
    (h : PairCols K1 Cs σ w Z) : PairCols K1 Cs σ' w Z := by
  have h1 := mul_le_mul_of_nonneg_left hσ hCs
  exact ⟨h.1, fun v => (h.2.1 v).trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)),
    fun u => (h.2.2 u).trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))⟩

/-- The small factor of (14.17) [wa:pass4]: `2𝔟^{−d/10⁸}`. -/
def conjPassiveProb_σ (𝔟 : ℝ) : ℝ := 2 * 𝔟 ^ (-(dExp / 10 ^ 8))

/-- The measurability in the potential of the root state at a fixed base and time. -/
private theorem cpp_state_meas {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (E Y : ℝ)
    {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    (Measurable fun Z : Site l → ℝ => (conjPassiveProb_state H0 E γ Y (Z, s)).G) ∧
      Measurable fun Z : Site l → ℝ => (conjPassiveProb_state H0 E γ Y (Z, s)).ν := by
  obtain ⟨-, h1, h2⟩ := rootField_smooth' (l := l) E γ hγ
  have hm : Measurable fun Z : Site l → ℝ =>
      ((⟨H0, hH⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((Z, s) : (Site l → ℝ) × ℝ)) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  constructor
  · exact (h2.comp hm).const_smul (((Y⁻¹ : ℝ) : ℂ))
  · exact Measurable.of_eval fun x =>
      ((measurable_pi_apply x).comp (h1.comp hm)).div_const _

/-- Inverses of measurable complex matrices are measurable. -/
private theorem cpp_minv {α κ : Type*} [Fintype κ] [DecidableEq κ] {mα : MeasurableSpace α}
    {A : α → Matrix κ κ ℂ} (hA : Measurable A) : Measurable fun x => (A x)⁻¹ := by
  have e : (fun x => (A x)⁻¹) = fun x => ((A x).det)⁻¹ • (A x).adjugate := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  have h1 : Measurable fun x => ((A x).det)⁻¹ :=
    (continuous_id.matrix_det.measurable.comp hA).inv
  have h2 : Measurable fun x => (A x).adjugate :=
    (continuous_id.matrix_adjugate.measurable.comp hA)
  exact (continuous_fst.smul continuous_snd).measurable.comp (h1.prodMk h2)

/-- The passive field is a Borel function of the absorption of the window start and of the
resolvent. -/
private theorem cpp_Z_meas {α : Type*} {mα : MeasurableSpace α} {di d : α → RespData l} {β : ℝ}
    (hβ : ∀ a, (di a).β = β) (hdi : ∀ x, Measurable fun a => (di a).y x)
    (hG : Measurable fun a => (d a).G) (φ : Site l → ℝ) (r v : ℝ) :
    Measurable fun a => conjPassiveDil_Z (di a) (d a) φ r v := by
  have hG' : Measurable fun a => conjPassiveDil_G (d a) v (di a).y := by
    unfold conjPassiveDil_G
    refine cpp_minv (stp_meas_matrix.2 fun x z => ?_)
    simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    refine (stp_meas_matrix.1 (cpp_minv hG) x z).sub (Measurable.const_mul ?_ _)
    split_ifs
    · exact Complex.measurable_ofReal.comp (hdi x)
    · exact measurable_const
  refine stp_meas_matrix.2 fun x z => ?_
  simp only [conjPassiveDil_Z, conjPassiveDil_T, mul_diagonal, diagonal_mul, hβ]
  exact ((Complex.measurable_ofReal.comp (((((hdi x).const_mul β).sqrt).const_mul _).const_mul
    _)).mul (stp_meas_matrix.1 hG' x z)).mul (Complex.measurable_ofReal.comp
      ((((hdi z).const_mul β).sqrt).div_const _))

omit [NeZero l] in
private theorem cpp_dil_meas {α : Type*} {mα : MeasurableSpace α}
    {T : α → Matrix (Site l) (Site l) ℂ} (hT : Measurable T) : Measurable fun a => dil (T a) := by
  have h := stp_meas_matrix.1 hT
  refine measurable_pi_iff.2 fun u => measurable_pi_iff.2 fun u' => ?_
  rcases u with x | x <;> rcases u' with z | z
  · exact measurable_const
  · exact h x z
  · exact continuous_star.measurable.comp (h z x)
  · exact measurable_const

end Window

/-! ### Measurability of the node and window conditions -/

section Meas

variable {l : ℕ} [NeZero l] {α : Type*} {mα : MeasurableSpace α}

private theorem cpp_opLe_closed (t : ℝ) :
    IsClosed {M : Matrix (Site l) (Site l) ℂ | OpLe M t} := by
  have : {M : Matrix (Site l) (Site l) ℂ | OpLe M t} =
      ⋂ x, {M | ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
    ext M; simp [OpLe]
  rw [this]
  refine isClosed_iInter fun x => isClosed_le (continuous_finsetSum _ fun a _ => ?_)
    continuous_const
  exact ((continuous_apply a).comp (continuous_id.matrix_mulVec continuous_const)).norm.pow 2

/-- A family of inequalities that is continuous in a separable parameter is measurable. -/
private theorem cpp_forall_meas {X : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] {f g : α → X → ℝ} (hf : ∀ x, Measurable fun a => f a x)
    (hg : ∀ x, Measurable fun a => g a x) (hf' : ∀ a, Continuous (f a))
    (hg' : ∀ a, Continuous (g a)) : Measurable fun a => ∀ x, f a x ≤ g a x := by
  have e : (fun a => ∀ x, f a x ≤ g a x) = fun a => ∀ n : ℕ,
      f a (TopologicalSpace.denseSeq X n) ≤ g a (TopologicalSpace.denseSeq X n) := by
    funext a
    refine propext ⟨fun h n => h _, fun h x => ?_⟩
    exact isClosed_property (TopologicalSpace.denseRange_denseSeq X)
      (isClosed_le (hf' a) (hg' a)) h x
  rw [e]
  exact Measurable.forall fun n => measurableSet_setOfPred.1 (measurableSet_le (hf _) (hg _))

private theorem cpp_wNorm_cont (c : Site l → ℝ) : Continuous (wNorm 4 c) := by
  unfold wNorm
  refine (continuous_finsetSum _ fun a _ => ?_).rpow_const fun _ => Or.inr (by norm_num)
  exact continuous_const.mul ((continuous_apply a).norm.rpow_const fun _ => Or.inr (by norm_num))

private theorem cpp_wNorm_meas {c : α → Site l → ℝ} {x : α → Site l → ℂ}
    (hc : ∀ a, Measurable fun t => c t a) (hx : ∀ a, Measurable fun t => x t a) :
    Measurable fun t => wNorm 4 (c t) (x t) := by
  unfold wNorm
  refine (Finset.measurable_sum _ fun a _ => ?_).pow_const _
  exact ((hc a).pow_const _).mul ((hx a).norm.pow_const _)

variable {di d : α → RespData l} {mm β : ℝ}

private theorem cpp_y_meas (hν : Measurable fun a => (d a).ν) (x : Site l) :
    Measurable fun a => (d a).y x :=
  Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)

private theorem cpp_mass_meas (hm : ∀ a, (d a).m = mm) (hβ : ∀ a, (d a).β = β)
    (hν : Measurable fun a => (d a).ν) (x : Site l) : Measurable fun a => (d a).mass x := by
  simp only [RespData.mass, RespData.h, hm, hβ]
  exact ((cpp_y_meas hν x).pow_const 2).const_mul _

private theorem cpp_C_meas (hβ : ∀ a, (d a).β = β) (hG : Measurable fun a => (d a).G)
    (hν : Measurable fun a => (d a).ν) : Measurable fun a => (d a).C := by
  refine stp_meas_matrix.2 fun a b => ?_
  simp only [RespData.C, of_apply, hβ]
  exact ((((Complex.measurable_ofReal.comp (cpp_y_meas hν a).sqrt)).const_mul _).mul
    (stp_meas_matrix.1 hG a b)).mul (Complex.measurable_ofReal.comp (cpp_y_meas hν b).sqrt)

private theorem cpp_T_meas (hβ : ∀ a, (d a).β = β) (hG : Measurable fun a => (d a).G)
    (hν : Measurable fun a => (d a).ν) (φ : Site l → ℝ) (r w : ℝ) :
    Measurable fun a => conjPassiveCol_T (realL (d a)) φ r w := by
  have hC := stp_meas_matrix.1 (cpp_minv (cpp_C_meas hβ hG hν))
  have hI : Measurable fun a => Cw (realL (d a)) w := by
    unfold Cw
    refine cpp_minv (stp_meas_matrix.2 fun x z => ?_)
    simp only [Matrix.sub_apply, Matrix.map_apply, realL, of_apply]
    exact (Complex.measurable_ofReal.comp (Complex.measurable_re.comp (hC x z))).sub_const _
  refine stp_meas_matrix.2 fun x z => ?_
  simp only [conjPassiveCol_T, Wz, mul_diagonal, diagonal_mul]
  exact ((stp_meas_matrix.1 hI x z).const_mul _).mul_const _

private theorem cpp_opLe_meas {M : α → Matrix (Site l) (Site l) ℂ} (hM : Measurable M) (t : ℝ) :
    Measurable fun a => OpLe (M a) t :=
  measurableSet_setOfPred.1 (hM (cpp_opLe_closed t).measurableSet)

/-- The provisional bounds (14.16) [wa:tworates], (14.17) [wa:pass4] are a Borel condition. -/
private theorem cpp_caps_meas (hm : ∀ a, (d a).m = mm) (hβ : ∀ a, (d a).β = β)
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν) (φ : Site l → ℝ)
    (r v L₂ κ σ : ℝ) : Measurable fun a => ConjPassiveDil_Caps (d a) φ r v L₂ κ σ := by
  have hT := cpp_T_meas hβ hG hν φ r (passiveWidth β v)
  have hTe := stp_meas_matrix.1 hT
  have hmass := cpp_mass_meas hm hβ hν
  set ω := passiveWidth β v with hω
  have e : (fun a => ConjPassiveDil_Caps (d a) φ r v L₂ κ σ) = fun a =>
      OpLe (ω • conjPassiveCol_T (realL (d a)) φ r ω) L₂ ∧
      (∀ x, ∑ z, ‖conjPassiveCol_T (realL (d a)) φ r ω z x‖ ^ 2 ≤ κ ^ 2 * (mm * (d a).mass x)) ∧
      (∀ u : Site l → ℂ, wNorm 4 (d a).mass (conjPassiveCol_T (realL (d a)) φ r ω *ᵥ u) ≤
        mm ^ (1 / 4 : ℝ) * σ / √ω * √(∑ x, ‖u x‖ ^ 2)) ∧
      ∀ x, wNorm 4 (d a).mass (fun z => conjPassiveCol_T (realL (d a)) φ r ω z x) ≤
        mm ^ (1 / 4 : ℝ) * σ * √(ω * mm * (d a).mass x) := by
    funext a
    simp only [ConjPassiveDil_Caps, hm a, hβ a, hω]
  rw [e]
  have h1 : Measurable fun a => OpLe (ω • conjPassiveCol_T (realL (d a)) φ r ω) L₂ :=
    cpp_opLe_meas (hT.const_smul ω) L₂
  have h2 : ∀ x, Measurable fun a => ∑ z, ‖conjPassiveCol_T (realL (d a)) φ r ω z x‖ ^ 2 :=
    fun x => Finset.measurable_sum _ fun z _ => (hTe z x).norm.pow_const 2
  have h3 : ∀ x, Measurable fun a => κ ^ 2 * (mm * (d a).mass x) :=
    fun x => ((hmass x).const_mul _).const_mul _
  have h4 : ∀ u : Site l → ℂ, Measurable fun a =>
      wNorm 4 (d a).mass (conjPassiveCol_T (realL (d a)) φ r ω *ᵥ u) := fun u => by
    refine cpp_wNorm_meas hmass fun z => ?_
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun b _ => (hTe z b).mul_const _
  have h5 : Continuous fun u : Site l → ℂ => mm ^ (1 / 4 : ℝ) * σ / √ω * √(∑ x, ‖u x‖ ^ 2) :=
    continuous_const.mul (Continuous.sqrt (continuous_finsetSum _ fun b _ =>
      (continuous_apply b).norm.pow 2))
  have h6 : ∀ x, Measurable fun a =>
      wNorm 4 (d a).mass (fun z => conjPassiveCol_T (realL (d a)) φ r ω z x) :=
    fun x => cpp_wNorm_meas hmass fun z => hTe z x
  have h7 : ∀ x, Measurable fun a => mm ^ (1 / 4 : ℝ) * σ * √(ω * mm * (d a).mass x) :=
    fun x => ((hmass x).const_mul _).sqrt.const_mul _
  have h8 := cpp_forall_meas
    (f := fun a (u : Site l → ℂ) =>
      wNorm 4 (d a).mass (conjPassiveCol_T (realL (d a)) φ r ω *ᵥ u))
    (g := fun _ u => mm ^ (1 / 4 : ℝ) * σ / √ω * √(∑ x, ‖u x‖ ^ 2)) h4
    (fun _ => measurable_const) (fun a =>
      (cpp_wNorm_cont (d a).mass).comp (continuous_const.matrix_mulVec continuous_id)) fun _ => h5
  exact h1.and ((Measurable.forall fun x => measurableSet_setOfPred.1 (measurableSet_le (h2 x)
    (h3 x))).and (h8.and (Measurable.forall fun x => measurableSet_setOfPred.1
      (measurableSet_le (h6 x) (h7 x)))))

/-- The node conditions of the passive tests are a Borel condition. -/
private theorem cpp_node_meas (hm : ∀ a, (d a).m = mm) (hβ : ∀ a, (d a).β = β)
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν) (m : ℂ) (η Cp : ℝ) :
    Measurable fun a => ConjPassiveProb_Node m η Cp (d a) := by
  have hC := cpp_C_meas hβ hG hν
  have hCe := stp_meas_matrix.1 hC
  have hmass := cpp_mass_meas hm hβ hν
  have hPC : ∀ w : ℝ, Measurable fun a => passiveC (d a).C w := fun w => by
    unfold passiveC
    refine cpp_minv (stp_meas_matrix.2 fun a b => ?_)
    simp only [Matrix.sub_apply, Matrix.smul_apply]
    exact (stp_meas_matrix.1 (cpp_minv hC) a b).sub_const _
  have hPN : ∀ (w : ℝ) (x : Site l), Measurable fun a => passiveN (d a).C w x x := fun w x => by
    simp only [passiveN, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
      smul_eq_mul]
    exact ((stp_meas_matrix.1 (hPC w) x x).sub
      (continuous_star.measurable.comp (stp_meas_matrix.1 (hPC w) x x))).const_mul _
  have hJ : ∀ a, ((d a).J 0 ≤ η * (d a).m) ↔ ∀ x, ∑ b, (d a).mass b * (d a).D x b ^ 2 ≤
      η * mm := fun a => by
    simp only [RespData.J, mul_zero, pow_zero, mul_one, hm]
    exact ciSup_le_iff (Set.finite_range _).bddAbove
  unfold ConjPassiveProb_Node
  simp only [hJ]
  refine Measurable.and (Measurable.forall fun x => measurableSet_setOfPred.1 (measurableSet_le
    (((measurable_pi_apply x).comp hν).sub_const _).norm measurable_const)) (Measurable.and
    (cpp_opLe_meas (stp_meas_matrix.2 fun x z => ?_) _) (Measurable.and
      (Measurable.forall fun x => measurableSet_setOfPred.1 (measurableSet_le
        (Finset.measurable_sum _ fun b _ => ?_) measurable_const))
      (Measurable.forall fun k => Measurable.imp measurable_const (Measurable.forall fun x =>
        measurableSet_setOfPred.1 (measurableSet_le ?_ measurable_const)))))
  · simp only [analyticQ, of_apply, hβ]
    exact ((stp_meas_matrix.1 hG x z).pow_const 2).const_mul _
  · simp only [RespData.D, hm]
    exact (hmass b).mul ((((hCe x b).norm.pow_const 2).div (((hmass x).const_mul _).mul
      (hmass b))).pow_const 2)
  · simp only [hm]
    exact (Complex.measurable_re.comp (hPN k x)).div ((hmass x).const_mul _)

/-- The window conditions are a Borel condition. -/
private theorem cpp_link_meas (hm : ∀ a, (d a).m = mm) (hβ : ∀ a, (d a).β = β)
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν)
    (hdi : ∀ x, Measurable fun a => (di a).y x) (φ : Site l → ℝ) (r v δ L₂ σ : ℝ) :
    Measurable fun a => ConjPassiveProb_Link (di a) (d a) φ r v δ L₂ σ := by
  have e : (fun a => ConjPassiveProb_Link (di a) (d a) φ r v δ L₂ σ) = fun a =>
      (∀ x, |(di a).y x / (d a).y x - 1| ≤ δ) ∧
        ConjPassiveDil_Caps (d a) φ (1 * r) v L₂ (1 / 4) σ ∧
        ConjPassiveDil_Caps (d a) φ (-1 * r) v L₂ (1 / 4) σ := by
    funext a
    refine propext (and_congr_right fun _ => ⟨fun h => ⟨h 1 (Or.inl rfl), h (-1) (Or.inr rfl)⟩, ?_⟩)
    rintro ⟨h1, h2⟩ e (rfl | rfl)
    exacts [h1, h2]
  rw [e]
  refine Measurable.and (Measurable.forall fun x => measurableSet_setOfPred.1 (measurableSet_le
    ?_ measurable_const)) ((cpp_caps_meas hm hβ hG hν φ _ v L₂ _ σ).and
      (cpp_caps_meas hm hβ hG hν φ _ v L₂ _ σ))
  exact continuous_abs.measurable.comp (((hdi x).div (cpp_y_meas hν x)).sub_const _)

end Meas

/-! ### The failure probability of one window -/

section Prob

private theorem cpp_w_low {a b y W : ℝ} (ha : 0 < a) (h : 2 * a ≤ b) (hy : 3 / 4 ≤ y)
    (hW : 1 ≤ W) : a ≤ W ^ 2 * (b * y ^ 2) := by
  have h1 : (1 : ℝ) / 2 ≤ y ^ 2 := by nlinarith
  have h2 : a ≤ b * y ^ 2 := by nlinarith
  have h3 : 1 ≤ W ^ 2 := one_le_pow₀ hW
  nlinarith

/-- The node conditions form a Borel set of potentials. -/
private theorem cpp_ok_meas {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E : ℝ) {γ : ℝ} (hγ : 0 < γ) (m : ℂ) (η Cp : ℝ) (di : RespData l) (φ : Site l → ℝ)
    (r v δ L₂ σ s : ℝ) :
    MeasurableSet (conjPassiveProb_ok H0 E γ m η Cp di φ r v δ L₂ σ s) := by
  obtain ⟨hG, hν⟩ := cpp_state_meas hH E m.im hγ s
  have h1 : Measurable fun Z : Site l → ℝ => (Z, s) ∈ rootDomain' H0 E γ :=
    measurableSet_setOfPred.1 (((rootField_smooth' (l := l) E γ hγ).1 H0 hH).1.preimage
      (Continuous.prodMk_left s)).measurableSet
  have h2 := cpp_node_meas (d := fun Z : Site l → ℝ => conjPassiveProb_state H0 E γ m.im (Z, s))
    (mm := 1 / (γ * m.im)) (β := m.im ^ 2 * remVar γ s) (fun _ => rfl) (fun _ => rfl) hG hν m η Cp
  have h3 := cpp_link_meas (d := fun Z : Site l → ℝ => conjPassiveProb_state H0 E γ m.im (Z, s))
    (di := fun _ => di) (mm := 1 / (γ * m.im)) (β := m.im ^ 2 * remVar γ s) (fun _ => rfl)
    (fun _ => rfl) hG hν (fun _ => measurable_const) φ r v δ L₂ σ
  exact measurableSet_setOfPred.2 (h1.and (h2.and h3))

/-- The gate of (14.14) [wa:trace] (§14.6) for the states of the root field. -/
private theorem cpp_gate (a Cp : ℝ) (ha : 0 < a) (hCp : 0 ≤ Cp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y 𝔟 : ℝ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ),
      BranchState' H0 E γ Y a (4 / 3) 𝔟 (rootField' H0 E γ) U p →
      RootState (conjPassiveProb_state H0 E γ Y p) →
      (∀ x, 3 / 4 ≤ (conjPassiveProb_state H0 E γ Y p).y x ∧
        (conjPassiveProb_state H0 E γ Y p).y x ≤ 5 / 4) →
      PassiveDiagLine (conjPassiveProb_state H0 E γ Y p) Cp →
      ∀ (di : RespData l) (h δ v : ℝ) (φ : Site l → ℝ) (r L₂ σ : ℝ),
      ConjPassiveDil_Win di (conjPassiveProb_state H0 E γ Y p) h δ → 0 ≤ v → 1 ≤ L₂ →
      L₂ * δ ≤ 1 / 8 → 0 ≤ σ →
      (∀ e : ℝ, e = 1 ∨ e = -1 →
        ConjPassiveDil_Caps (conjPassiveProb_state H0 E γ Y p) φ (e * r) v L₂ (1 / 4) σ) →
      ∀ (Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
        (B : Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ)
        (J : Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ),
      (Zf = fun q => dil (conjPassiveDil_Z di (conjPassiveProb_state H0 E γ Y q) φ r v)) →
      B = conjPassiveDil_B di (conjPassiveProb_state H0 E γ Y p) v →
      J = conjPassiveDil_J di (conjPassiveProb_state H0 E γ Y p) φ r v →
      (Zf p).IsHermitian ∧
      (∀ j u u', noiseCoef γ (fun q => Zf q u u') p j = (Zf p * B j * Zf p) u u') ∧
      (∀ u u', gen γ (fun q => Zf q u u') p = (Zf p * J * Zf p) u u') ∧
      PairNoise (conjPassiveDil_w di v) ((4 / 3) ^ 2) B ∧
      PairCols 1 16 σ (conjPassiveDil_w di v) (Zf p) ∧
      OpLe2 J (C * (1 / Real.sqrt (passiveWidth di.β v) + (1 + Real.log 𝔟) *
        Real.sqrt ((conjPassiveProb_state H0 E γ Y p).J 0 /
          (conjPassiveProb_state H0 E γ Y p).m))) := by
  obtain ⟨C, hC, hgate⟩ := conjPassiveDil_gate (4 / 3) a Cp (by norm_num) ha hCp
  refine ⟨C, hC, ?_⟩
  intro l _ H0 E γ Y 𝔟 U p hBS hR hy hline di h δ v φ r L₂ σ hW hv hL₂ hδL hσ hcaps Zf B J hZ hB hJ
  subst hZ hB hJ
  exact (hgate l H0 E γ Y 𝔟 (rootField' H0 E γ) U p hBS hR
    (fun x => ⟨le_trans (by norm_num) (hy x).1, (hy x).2.trans (by norm_num)⟩) hline di h δ v φ r L₂
    (1 / 4) σ hW hv hL₂ hδL (by norm_num) le_rfl hσ hcaps).2

/-- The window relation of §14.6 between two root states of one base. -/
private theorem cpp_win {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {z Z : Site l → ℝ} {s s' δ : ℝ}
    (hz : (z, s) ∈ rootDomain' H0 E γ) (h0 : 0 ≤ s' - s) (h2 : s' - s ≤ 2) (hδ : 0 ≤ δ)
    (hδ8 : δ ≤ 1 / 8) (hL : ∀ x, |(conjPassiveProb_state H0 E γ Y (z, s)).y x /
      (conjPassiveProb_state H0 E γ Y (Z, s')).y x - 1| ≤ δ) :
    ConjPassiveDil_Win (conjPassiveProb_state H0 E γ Y (z, s))
      (conjPassiveProb_state H0 E γ Y (Z, s'))
      (s' - s) δ := by
  obtain ⟨hR, hy⟩ := cpp_dom_state (Y := Y) hH hγ hY hz
  have e : Y ^ 2 * remVar γ s' = Y ^ 2 * remVar γ s * Real.exp (-(s' - s)) := by
    unfold remVar
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have hm : ∀ q, (conjPassiveProb_state H0 E γ Y q).m = 1 / (γ * Y) := fun _ => rfl
  have hβ : ∀ q, (conjPassiveProb_state H0 E γ Y q).β = Y ^ 2 * remVar γ q.2 := fun _ => rfl
  exact ⟨hR.1, hR.2.1, hy, by rw [hβ, hβ]; exact e, by rw [hm, hm], h0, h2, hδ, hδ8, hL⟩

set_option maxHeartbeats 1000000 in
/-- (14.16) [wa:tworates], §14.6, for one window of length at most two, one weight `e^{rφ}` and one
shift `v`, at a fixed base `H₀` and a fixed state `z` at the start of the window. If the start
carries `‖ω_iT_{ω_i}‖ ≤ L_p` with `ω_i ≥ L₃`, then outside probability `2𝔟^{−D}` the frozen field is
at most `5L_pe^{2H₀}` at every node of the window up to and including the first one that fails the
node conditions. `H₀` and `C` come before `L_p`, `L₂`, `L₃`, which only have to satisfy the
insertion bound. The number of grid steps does not enter. -/
theorem conjPassiveProb_window (c₀ C₀ Ab B₀ Cp : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) :
    ∃ H₀ C : ℝ, 0 < H₀ ∧ 0 < C ∧ ∀ Lp L₂ L₃ D : ℝ, 1 ≤ Lp → 1 ≤ L₂ → 0 < D →
    (∃ 𝔟₀ : ℝ, ∀ 𝔟 : ℝ, 𝔟₀ ≤ 𝔟 → ∀ ω ε : ℝ, L₃ ≤ ω → ε ≤ 𝔟 ^ (-(dExp / 12)) →
      C * (1 / Real.sqrt ω + (1 + Real.log (2 * 𝔟 ^ (1 : ℝ))) * Real.sqrt ε) ≤
        1 / (4 * Lp * Real.exp (2 * H₀))) →
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (Ag : ℝ),
      Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) (i i₁ : ℕ) (z : Site l → ℝ) (φ : Site l → ℝ)
      (r v δ : ℝ), RealSym H0 → i < i₁ → i₁ ≤ n → gridTime g i₁ ≤ 60 * Real.log 𝔪 →
      gridTime g i₁ - gridTime g i ≤ 2 → 0 ≤ v → v ≤ (l : ℝ) ^ 8 → 0 ≤ δ → δ ≤ 1 / 8 →
      L₂ * δ ≤ 1 / 8 → (z, gridTime g i) ∈ rootDomain' H0 E (1 / 𝔪) →
      let D' := fun Z s => conjPassiveProb_state H0 E (1 / 𝔪) m.im (Z, s)
      let di := D' z (gridTime g i)
      L₃ ≤ passiveWidth di.β v →
      OpLe (passiveWidth di.β v • conjPassiveCol_T (realL di) φ r (passiveWidth di.β v)) Lp →
      gridMeasure P {ω : GridSpace (Site l) n Ωs | ∃ t, i ≤ t ∧ t ≤ i₁ ∧
        (∀ t', i ≤ t' → t' < t → z + (gridX g (1 / 𝔪) t' ω - gridX g (1 / 𝔪) i ω) ∈
          conjPassiveProb_ok H0 E (1 / 𝔪) m (𝔟 ^ (-(dExp / 12))) Cp di φ r v δ L₂
            (conjPassiveProb_σ 𝔟) (gridTime g t')) ∧
        ¬ OpLe (conjPassiveDil_Z di (D' (z + (gridX g (1 / 𝔪) t ω - gridX g (1 / 𝔪) i ω))
          (gridTime g t)) φ r v) (5 * Lp * Real.exp (2 * H₀))} ≤
        ENNReal.ofReal (2 * 𝔟 ^ (-D)) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  have ha : 0 < Ab * (2 * B₀ + 64) := mul_pos (by linarith) (by linarith)
  obtain ⟨C, hC, hgate⟩ := cpp_gate (Ab * (2 * B₀ + 64)) (2 * Cp) ha (by linarith)
  obtain ⟨H₀, hH₀, hbar⟩ := conjPassiveProb_barrier 1 ((4 / 3) ^ 2) one_pos (by norm_num)
  refine ⟨H₀, C, hH₀, hC, fun Lp L₂ L₃ D hLp hL₂ hD hbud => ?_⟩
  obtain ⟨𝔟₀, hbud⟩ := hbud
  have hdE : 0 < dExp := by norm_num [dExp]
  have hdE1 : dExp ≤ 1 := by norm_num [dExp]
  set χ : ℝ := dExp / 10 ^ 8 / 2 with hχ
  have hχ0 : 0 < χ := by positivity
  have hχ1 : χ ≤ 1 := by
    have h1 : dExp / 10 ^ 8 ≤ dExp := div_le_self hdE.le (by norm_num)
    rw [hχ]; linarith
  set AF := conjPassiveProb_AF A with hAF
  have hAF0 : 0 ≤ AF := by rw [hAF, conjPassiveProb_AF]; linarith
  obtain ⟨M0, N0, hbar⟩ := hbar χ Lp 16 (2 * Ab * (B₀ + 1) + 1) D AF hχ0 (by linarith) hD hAF0
  obtain ⟨V0, hV0⟩ := eventually_atTop.1 (cpp_field_ball hCd hA hbr L₂ hL₂)
  have hσev : ∀ᶠ 𝔟 : ℝ in atTop, conjPassiveProb_σ 𝔟 ≤ 𝔟 ^ (-χ) :=
    cpp_pow_abs 2 (by rw [hχ]; linarith [show 0 < dExp / 10 ^ 8 by positivity])
  obtain ⟨𝔟₁, h𝔟₁⟩ := eventually_atTop.1 hσev
  refine ⟨2 * AF + 13, ?_⟩
  filter_upwards [cpp_node_facts hCd hA hbr c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀, cpp_sizes c₀ C₀ hc₀,
    cpp_b_large Ab (max (max 𝔟₀ 𝔟₁) (max M0 2)) hAb, eventually_ge_atTop (max N0 V0)]
    with 𝔪 hfacts hsz hbl hNV
  obtain ⟨h𝔪2, hlog𝔪, hsz⟩ := hsz
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs _ P _ g Ag hAg hmesh H0 E i i₁ z φ r v δ hH
    hi hi₁ hsi hs2 hv hvV hδ hδ8 hδL hz D' di hω hstart
  have h𝔟l := hbl 𝔟 h𝔟0 h𝔪𝔟
  have hb0 : 𝔟₀ ≤ 𝔟 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔟l)
  have hb1 : 𝔟₁ ≤ 𝔟 := (le_max_right _ _).trans ((le_max_left _ _).trans h𝔟l)
  have hbM : M0 ≤ 𝔟 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔟l)
  have hb2 : 2 ≤ 𝔟 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔟l)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪1
  have hY : 0 < m.im := hc₀.trans_le hYlo
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hl2 : 𝔪 ^ 64 ≤ V := by
    have := pow_le_pow_left₀ (by positivity) hl32 2
    rwa [← pow_mul] at this
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl2
  have hV1 : 1 ≤ V := h𝔪1.trans h𝔪V
  have hVp : 0 < V := by linarith
  have h𝔟V : 𝔟 ≤ V := by
    refine h𝔟2.trans (le_trans ?_ hl2)
    have h1 : 2 * 𝔪 ≤ 𝔪 ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right h𝔪2 h𝔪0.le
    have h2 : 𝔪 ^ 2 ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    exact h1.trans h2
  have hti := stb_time_nonneg g i
  -- facts at a node of the window
  have htm : ∀ k, i ≤ k → k < i₁ → 0 ≤ gridTime g k ∧ gridTime g k ≤ 60 * Real.log 𝔪 ∧
      0 ≤ gridTime g k - gridTime g i ∧ gridTime g k - gridTime g i ≤ 2 := fun k h1 h2 => by
    have h3 := stb_time_mono g h1
    have h4 := stb_time_mono g h2.le
    exact ⟨stb_time_nonneg g k, h4.trans hsi, by linarith, by linarith⟩
  obtain ⟨hYm, -, hβi1, hβi2⟩ := hsz m.im (gridTime g i) hYlo hYhi hti (htm i le_rfl hi).2.1
  have hdiβ : di.β = m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) := rfl
  have hβi0 : 0 < di.β := by rw [hdiβ]; exact lt_of_lt_of_le (by positivity) hβi1
  obtain ⟨hRi, hyi0⟩ := cpp_dom_state (Y := m.im) hH hγ hY hz
  set OK : ℕ → Set (Site l → ℝ) := fun k => conjPassiveProb_ok H0 E (1 / 𝔪) m (𝔟 ^ (-(dExp / 12)))
    Cp di φ r v δ L₂ (conjPassiveProb_σ 𝔟) (gridTime g k) with hOK
  set Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ := fun q =>
    dil (conjPassiveDil_Z di (conjPassiveProb_state H0 E (1 / 𝔪) m.im q) φ r v) with hZf
  have hωi1 : 1 ≤ passiveWidth di.β v := by
    rw [passiveWidth]; have : 0 ≤ v / di.β := by positivity
    linarith
  have hyi3 : ∀ k, i ≤ k → k < i₁ → ∀ Z ∈ OK k, ∀ x, di.y x ≤ 3 := by
    intro k h1 h2 Z hZ x
    obtain ⟨hdom, hN, hL, -⟩ := hZ
    obtain ⟨h0, h3, -⟩ := htm k h1 h2
    obtain ⟨-, hy, -⟩ := hfacts 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre H0 E Cp _ Z hH hCp h0 h3
      hdom hN
    have h4 := (abs_le.1 (hL x)).2
    have h5 := hy x
    have h6 : di.y x / (conjPassiveProb_state H0 E (1 / 𝔪) m.im (Z, gridTime g k)).y x ≤ 9 / 8 := by
      linarith
    rw [div_le_iff₀ (by linarith)] at h6
    linarith
  have hstart2 : OpLe2 (Zf (z, gridTime g i)) Lp := by
    rw [hZf]
    refine (conjPassiveDil_dilLe (by linarith)).2 ?_
    change OpLe (conjPassiveDil_Z di di φ r v) Lp
    rw [conjPassiveDil_start di hRi φ r hv]
    exact hstart
  set Bf : (Site l → ℝ) × ℝ → Site l → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ := fun q =>
    conjPassiveDil_B di (conjPassiveProb_state H0 E (1 / 𝔪) m.im q) v with hBf
  set Jf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ := fun q =>
    conjPassiveDil_J di (conjPassiveProb_state H0 E (1 / 𝔪) m.im q) φ r v with hJf
  have Hw : z ∈ OK i → ∀ y, 0 < conjPassiveDil_w di v y ∧ V⁻¹ ≤ conjPassiveDil_w di v y :=
    fun hzOK x => by
      obtain ⟨hdom, hN, -⟩ := hzOK
      obtain ⟨h0, h3, -⟩ := htm i le_rfl hi
      obtain ⟨-, hy, -⟩ := hfacts 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre H0 E Cp _ z hH hCp h0 h3
        hdom hN
      have hy1 : 3 / 4 ≤ di.y x := (hy x).1
      have e : conjPassiveDil_w di v x = passiveWidth di.β v ^ 2 * (di.β * di.y x ^ 2) := by
        have : di.m ≠ 0 := hRi.2.1.ne'
        rw [conjPassiveDil_w, RespData.mass, RespData.h]; field_simp
      have h5 : V⁻¹ ≤ (𝔪 ^ 64)⁻¹ := inv_anti₀ (by positivity) hl2
      have h6 : 2 * V⁻¹ ≤ di.β :=
        (mul_le_mul_of_nonneg_left h5 (by norm_num)).trans hβi1
      have h9 : V⁻¹ ≤ conjPassiveDil_w di v x := by
        rw [e]; exact cpp_w_low (inv_pos.2 hVp) h6 hy1 hωi1
      exact ⟨lt_of_lt_of_le (by positivity) h9, h9⟩
  have HOK : ∀ k, MeasurableSet (OK k) := fun k =>
    cpp_ok_meas hH E hγ m _ Cp di φ r v δ L₂ _ (gridTime g k)
  have Hball : ∀ k, i ≤ k → k < i₁ → ∀ Z ∈ OK k, ∃ B : Set ((Site l → ℝ) × ℝ), IsOpen B ∧
      Convex ℝ B ∧ (∀ q : (Site l → ℝ) × ℝ, ‖q.1 - Z‖ ≤ V ^ (-AF) →
        |q.2 - gridTime g k| ≤ V ^ (-AF) → q ∈ B) ∧
        ∀ u u', branchStep_cap B (fun q => Zf q u u') (V ^ (AF - 1)) :=
    fun k h1 h2 Z hZ => by
      have hy3 := hyi3 k h1 h2 Z hZ
      obtain ⟨hdom, hN, hL, hcaps⟩ := hZ
      obtain ⟨h0, h3, -⟩ := htm k h1 h2
      obtain ⟨-, hy, -, hQ, hcap⟩ := hfacts 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre H0 E Cp _ Z hH
        hCp h0 h3 hdom hN
      obtain ⟨-, hr1, hb1, hb2⟩ := hsz m.im (gridTime g k) hYlo hYhi h0 h3
      have hc := (hcaps 1 (Or.inl rfl)).1
      rw [one_mul] at hc
      refine hV0 V ((le_max_right _ _).trans (hNV.trans h𝔪V)) l rfl H0 E (1 / 𝔪) m.im
        (Z, gridTime g k) di φ r v δ hH hγ hY (hYm.trans h𝔪V) (hr1.trans hl2) hdom hQ hcap ?_
        (fun x => by linarith [(hy x).1]) hβi0 (by rw [hdiβ]; exact hβi2.trans h𝔪V)
        (fun x => ⟨hyi0 x, hy3 x⟩) hv ?_ hδ hδL hL hc
      · refine le_trans ?_ hb1
        have h5 : V⁻¹ ≤ (𝔪 ^ 64)⁻¹ := inv_anti₀ (by positivity) hl2
        refine h5.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
      · refine hvV.trans (le_of_eq ?_)
        rw [hV, ← pow_mul]
  have Hgate : ∀ k, i ≤ k → k < i₁ → ∀ Z ∈ OK k,
      let p' := (Z, gridTime g k)
      (Zf p').IsHermitian ∧
        (∀ j u u', noiseCoef (1 / 𝔪) (fun q => Zf q u u') p' j = (Zf p' * Bf p' j * Zf p') u u') ∧
        (∀ u u', gen (1 / 𝔪) (fun q => Zf q u u') p' = (Zf p' * Jf p' * Zf p') u u') ∧
        PairNoise (conjPassiveDil_w di v) ((4 / 3) ^ 2) (Bf p') ∧
        PairCols 1 16 (𝔟 ^ (-χ)) (conjPassiveDil_w di v) (Zf p') ∧
        OpLe2 (Jf p') (1 / (4 * Lp * Real.exp (2 * H₀))) :=
    fun k h1 h2 Z hZ => by
      obtain ⟨hdom, hN, hL, hcaps⟩ := hZ
      obtain ⟨h0, h3, h4, h5⟩ := htm k h1 h2
      obtain ⟨⟨U, hBS⟩, hy, hline, -, -⟩ := hfacts 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre
        H0 E Cp _ Z
        hH hCp h0 h3 hdom hN
      obtain ⟨hR, -⟩ := cpp_dom_state (Y := m.im) hH hγ hY hdom
      have hW := cpp_win (Y := m.im) hH hγ hY hz h4 h5 hδ hδ8 hL
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hgate l H0 E (1 / 𝔪) m.im 𝔟 U (Z, gridTime g k) hBS hR hy
        hline di _ δ v φ r L₂ (conjPassiveProb_σ 𝔟) hW hv hL₂ hδL
        (by unfold conjPassiveProb_σ; positivity) hcaps Zf (Bf (Z, gridTime g k))
        (Jf (Z, gridTime g k)) rfl rfl rfl
      have hσ' := h𝔟₁ 𝔟 hb1
      refine ⟨g1, g2, g3, g4, cpp_cols_mono (by norm_num) hσ' g5, cpp_opLe2_mono ?_ ?_ g6⟩
      · have : 0 ≤ Real.log 𝔟 := Real.log_nonneg (by linarith)
        positivity
      · refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right
          (?_ : 1 + Real.log 𝔟 ≤ 1 + Real.log (2 * 𝔟 ^ (1 : ℝ))) (Real.sqrt_nonneg _)) _) hC.le)
          (hbud 𝔟 hb0 _ _ hω ?_)
        · have := Real.log_le_log h𝔟0 (show 𝔟 ≤ 2 * 𝔟 ^ (1 : ℝ) by rw [Real.rpow_one]; linarith)
          linarith
        · exact (div_le_iff₀ hR.2.1).2 hN.2.2.1
  have hmain := hbar 𝔟 l (1 / 𝔪) n Ωs P g V (V ^ (AF - 1)) i i₁ z OK (conjPassiveDil_w di v) Zf
    Bf Jf
    hbM ((le_max_left _ _).trans (hNV.trans h𝔪V)) h𝔟V
    ((Real.rpow_le_rpow_of_exponent_le (by linarith) hχ1).trans (by rw [Real.rpow_one]; exact h𝔟V))
      hγ hγ1
    (by
      have h1 : (l : ℝ) ^ 2 ≤ 𝔟 ^ (2 * Ab * (B₀ + 1)) := by
        have h2 : (l : ℝ) ≤ 𝔟 ^ (Ab * (B₀ + 1)) := by
          refine hlB.trans ?_
          rw [Real.rpow_mul h𝔟0.le]
          exact Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by linarith)
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2).trans (le_of_eq ?_)
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le]
        congr 1; push_cast; ring
      rw [Real.rpow_add h𝔟0, Real.rpow_one, mul_comm]
      exact mul_le_mul h1 hb2 (by norm_num) (by positivity)) le_rfl
    (le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))) hi hi₁
    (hsi.trans (hlog𝔪.trans h𝔪V)) hs2
    Hw
    HOK
    (fun s => cpp_dil_meas (cpp_Z_meas (β := di.β) (fun _ => rfl) (fun _ => measurable_const)
      (cpp_state_meas hH E m.im hγ s).1 φ r v))
    hstart2
    (le_of_eq (by
      rw [← hV]; nth_rw 1 [← Real.rpow_one V]
      rw [← Real.rpow_add hVp]; congr 1; ring))
    Hball
    Hgate
  refine le_trans (measure_mono ?_) hmain
  rintro ω ⟨t, h1, h2, h3, h4⟩
  refine ⟨t, h1, h2, h3, fun h5 => h4 ?_⟩
  have he : 1 ≤ Real.exp (2 * H₀) := Real.one_le_exp (by linarith)
  refine cpp_opLe_mono (by positivity) ?_ ((conjPassiveDil_dilLe (by positivity)).1 h5)
  have h6 : 1 ≤ Lp * Real.exp (2 * H₀) := one_le_mul_of_one_le_of_one_le hLp he
  calc 4 * Lp * Real.exp (2 * H₀) + 1 ≤ 4 * Lp * Real.exp (2 * H₀) + Lp * Real.exp (2 * H₀) :=
        by gcongr
    _ = 5 * Lp * Real.exp (2 * H₀) := by ring

end Prob

/-! ### The event of one window -/

section Event

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The bound of one window of §14.6 along a path `X` of potentials at the times `s`, for the base
`H₀`, the window from the node `i` to the node `i₁`, the weight `e^{rφ}` and the shift `v`: if the
state at `i` exists with `ω_i ≥ L₃` and `‖ω_iT_{ω_i}‖ ≤ L_p`, then the field frozen at `i` is at
most `R` at every node of the window up to and including the first one that fails the node
conditions. -/
def ConjPassiveProb_Good (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (m : ℂ)
    (η Cp Lp L₂ L₃ R σ δ : ℝ) (s : ℕ → ℝ) (i i₁ : ℕ) (φ : Site l → ℝ) (r v : ℝ)
    (X : ℕ → Site l → ℝ) : Prop :=
  let D := fun t => conjPassiveProb_state H0 E γ m.im (X t, s t)
  (X i, s i) ∈ rootDomain' H0 E γ → L₃ ≤ passiveWidth (D i).β v →
    OpLe (passiveWidth (D i).β v •
      conjPassiveCol_T (realL (D i)) φ r (passiveWidth (D i).β v)) Lp →
    ∀ t, i ≤ t → t ≤ i₁ →
      (∀ t', i ≤ t' → t' < t → X t' ∈ conjPassiveProb_ok H0 E γ m η Cp (D i) φ r v δ L₂ σ (s t')) →
      OpLe (conjPassiveDil_Z (D i) (D t) φ r v) R

/-- The path from `z` at the node `i` driven by the draws `w` of the next `q` steps. -/
def conjPassiveProb_path (g : GridNodes n) (γ : ℝ) (i q : ℕ) (z : Site l → ℝ)
    (w : Fin q → Site l → ℝ) (t : ℕ) : Site l → ℝ :=
  fun y => z y + ∑ a : Fin q, if i + a < t then √(g.stepVarN γ (i + a)) * w a y else 0

omit [∀ k, MeasurableSpace (Ωs k)] in
private theorem cpp_path_eq (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site l) n Ωs) {i i₁ t : ℕ}
    (h1 : i ≤ t) (h2 : t ≤ i₁) (h3 : i₁ ≤ n) (z : Site l → ℝ) :
    conjPassiveProb_path g γ i (i₁ - i) z (fun a => drawAt ω (i + a)) t =
      z + (gridX g γ t ω - gridX g γ i ω) := by
  funext y
  simp only [conjPassiveProb_path, Pi.add_apply, Pi.sub_apply]
  rw [cpp_X_sum g γ ω y h1 (h2.trans h3), Fin.sum_univ_eq_sum_range
    (fun a => if i + a < t then √(g.stepVarN γ (i + a)) * drawAt ω (i + a) y else 0),
    Finset.sum_Ico_eq_sum_range]
  congr 1
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_subset_range.2 (by omega)) (fun a ha => ?_)
    fun a ha => ?_
  · have := Finset.mem_sdiff.1 ha
    simp only [Finset.mem_range] at this
    exact ite_eq_right (by omega)
  · have := Finset.mem_range.1 ha
    exact (ite_eq_left (by omega)).symm

/-- Membership in the domain of the root field is a Borel condition on the base and the
potential. -/
private theorem cpp_dom_meas (E : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
      q.2 ∈ rootDomain' q.1.1 E γ := by
  obtain ⟨-, h1, -⟩ := rootField_smooth' (l := l) E γ hγ
  have e : (fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
      q.2 ∈ rootDomain' q.1.1 E γ) = fun q => ¬ rootField' q.1.1 E γ q.2 = 0 := by
    funext q
    refine propext ⟨fun h h0 => ?_, fun h => ?_⟩
    · have h2 := (cpp_dom_root q.1.2 hγ h).2.2 (0 : Site l)
      rw [h0] at h2
      simp at h2
    · by_contra h2
      refine h ?_
      unfold rootField'
      rw [dite_eq_right h2]
  rw [e]
  exact (measurableSet_setOfPred.1 (h1 (measurableSet_singleton 0))).not

/-- The states of the root field are Borel functions of the base and the potential. -/
private theorem cpp_state_meas' {α : Type*} {mα : MeasurableSpace α} (E Y : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (s : ℝ) {H : α → {H : Matrix (Site l) (Site l) ℂ // RealSym H}} {Z : α → Site l → ℝ}
    (hH : Measurable H) (hZ : Measurable Z) :
    (Measurable fun a => (conjPassiveProb_state (H a).1 E γ Y (Z a, s)).G) ∧
      (Measurable fun a => (conjPassiveProb_state (H a).1 E γ Y (Z a, s)).ν) ∧
      Measurable fun a => (Z a, s) ∈ rootDomain' (H a).1 E γ := by
  obtain ⟨-, h1, h2⟩ := rootField_smooth' (l := l) E γ hγ
  have hm : Measurable fun a => (H a, ((Z a, s) : (Site l → ℝ) × ℝ)) :=
    hH.prodMk (hZ.prodMk measurable_const)
  have g1 : Measurable fun a => stateG' (H a).1 E γ (Z a, s) := by
    have h := h2.comp hm
    exact h
  have g2 : Measurable fun a => rootField' (H a).1 E γ (Z a, s) := by
    have h := h1.comp hm
    exact h
  have g3 : Measurable fun a => (Z a, s) ∈ rootDomain' (H a).1 E γ := by
    have h := (cpp_dom_meas E hγ).comp hm
    exact h
  have e1 : (fun a => (conjPassiveProb_state (H a).1 E γ Y (Z a, s)).G) =
      fun a => ((Y⁻¹ : ℝ) : ℂ) • stateG' (H a).1 E γ (Z a, s) := rfl
  have e2 : (fun a => (conjPassiveProb_state (H a).1 E γ Y (Z a, s)).ν) =
      fun a x => rootField' (H a).1 E γ (Z a, s) x / (Y : ℂ) := rfl
  refine ⟨?_, ?_, g3⟩
  · rw [e1]; exact g1.const_smul (((Y⁻¹ : ℝ) : ℂ))
  · rw [e2]; exact Measurable.of_eval fun x => ((measurable_pi_apply x).comp g2).div_const _

/-- The bound of one window is a Borel condition on the base and the path. -/
private theorem cpp_good_meas {α : Type*} {mα : MeasurableSpace α} (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (m : ℂ) (η Cp Lp L₂ L₃ R σ δ : ℝ) (s : ℕ → ℝ) (i i₁ : ℕ) (φ : Site l → ℝ) (r v : ℝ)
    {H : α → {H : Matrix (Site l) (Site l) ℂ // RealSym H}} {X : α → ℕ → Site l → ℝ}
    (hH : Measurable H) (hX : ∀ t, i ≤ t → t ≤ i₁ → Measurable fun a => X a t) (hi : i ≤ i₁) :
    Measurable fun a =>
      ConjPassiveProb_Good (H a).1 E γ m η Cp Lp L₂ L₃ R σ δ s i i₁ φ r v (X a) := by
  obtain ⟨hGi, hνi, hdi⟩ := cpp_state_meas' E m.im hγ (s i) hH (hX i le_rfl hi)
  have hyi : ∀ x, Measurable fun a =>
      (conjPassiveProb_state (H a).1 E γ m.im (X a i, s i)).y x := cpp_y_meas hνi
  have hT := cpp_T_meas (d := fun a => conjPassiveProb_state (H a).1 E γ m.im (X a i, s i))
    (β := m.im ^ 2 * remVar γ (s i)) (fun _ => rfl) hGi hνi φ r
      (passiveWidth (m.im ^ 2 * remVar γ (s i)) v)
  have h1 : Measurable fun a => OpLe (passiveWidth (m.im ^ 2 * remVar γ (s i)) v •
      conjPassiveCol_T (realL (conjPassiveProb_state (H a).1 E γ m.im (X a i, s i))) φ r
        (passiveWidth (m.im ^ 2 * remVar γ (s i)) v)) Lp := by
    have h := hT.const_smul (passiveWidth (m.im ^ 2 * remVar γ (s i)) v)
    have h' := cpp_opLe_meas h Lp
    exact h'
  have h2 : ∀ t, i ≤ t → t ≤ i₁ → Measurable fun a => X a t ∈ conjPassiveProb_ok (H a).1 E γ m η Cp
      (conjPassiveProb_state (H a).1 E γ m.im (X a i, s i)) φ r v δ L₂ σ (s t) := fun t ht ht' => by
    obtain ⟨hG, hν, hd⟩ := cpp_state_meas' E m.im hγ (s t) hH (hX t ht ht')
    have g2 := cpp_node_meas (d := fun a => conjPassiveProb_state (H a).1 E γ m.im (X a t, s t))
      (mm := 1 / (γ * m.im)) (β := m.im ^ 2 * remVar γ (s t)) (fun _ => rfl) (fun _ => rfl) hG hν m
        η Cp
    have g3 := cpp_link_meas (d := fun a => conjPassiveProb_state (H a).1 E γ m.im (X a t, s t))
      (di := fun a => conjPassiveProb_state (H a).1 E γ m.im (X a i, s i))
      (mm := 1 / (γ * m.im)) (β := m.im ^ 2 * remVar γ (s t)) (fun _ => rfl) (fun _ => rfl) hG hν
        hyi φ r v δ L₂ σ
    have h := hd.and (g2.and g3)
    exact h
  have h3 : ∀ t, i ≤ t → t ≤ i₁ → Measurable fun a => OpLe (conjPassiveDil_Z
      (conjPassiveProb_state (H a).1 E γ m.im (X a i, s i))
      (conjPassiveProb_state (H a).1 E γ m.im (X a t, s t)) φ r v) R := fun t ht ht' => by
    have h := cpp_Z_meas
      (di := fun a => conjPassiveProb_state (H a).1 E γ m.im (X a i, s i))
      (d := fun a => conjPassiveProb_state (H a).1 E γ m.im (X a t, s t))
      (β := m.im ^ 2 * remVar γ (s i)) (fun _ => rfl) hyi
      (cpp_state_meas' E m.im hγ (s t) hH (hX t ht ht')).1 φ r v
    have h' := cpp_opLe_meas h R
    exact h'
  have imp : ∀ {p : Prop} {q : α → Prop}, (p → Measurable q) → Measurable fun a => p → q a :=
    fun {p q} h => by
      by_cases hp : p
      · simpa [hp] using h hp
      · simp [hp]
  have h4 : ∀ t, i ≤ t → t ≤ i₁ → Measurable fun a => ∀ t', i ≤ t' → t' < t → X a t' ∈
      conjPassiveProb_ok (H a).1 E γ m η Cp (conjPassiveProb_state (H a).1 E γ m.im (X a i, s i))
        φ r v δ L₂ σ (s t') := fun t ht ht' => Measurable.forall fun t' =>
    imp fun g1 => imp fun g2 => h2 t' g1 (g2.le.trans ht')
  have h5 : Measurable fun a => ∀ t, i ≤ t → t ≤ i₁ → (∀ t', i ≤ t' → t' < t → X a t' ∈
      conjPassiveProb_ok (H a).1 E γ m η Cp (conjPassiveProb_state (H a).1 E γ m.im (X a i, s i))
        φ r v δ L₂ σ (s t')) → OpLe (conjPassiveDil_Z
      (conjPassiveProb_state (H a).1 E γ m.im (X a i, s i))
      (conjPassiveProb_state (H a).1 E γ m.im (X a t, s t)) φ r v) R :=
    Measurable.forall fun t => imp fun ht => imp fun ht' => (h4 t ht ht').imp (h3 t ht ht')
  have h6 : Measurable fun _ : α => L₃ ≤ passiveWidth (m.im ^ 2 * remVar γ (s i)) v :=
    measurable_const
  have h7 := hdi.imp (h6.imp (h1.imp h5))
  exact h7

/-- The bound of one window depends on the path at the nodes of the window only. -/
private theorem cpp_good_congr {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {m : ℂ}
    {η Cp Lp L₂ L₃ R σ δ : ℝ} {s : ℕ → ℝ} {i i₁ : ℕ} {φ : Site l → ℝ} {r v : ℝ}
    {X X' : ℕ → Site l → ℝ} (hi : i ≤ i₁) (h : ∀ t, i ≤ t → t ≤ i₁ → X t = X' t)
    (hG : ConjPassiveProb_Good H0 E γ m η Cp Lp L₂ L₃ R σ δ s i i₁ φ r v X) :
    ConjPassiveProb_Good H0 E γ m η Cp Lp L₂ L₃ R σ δ s i i₁ φ r v X' := by
  intro h1 h2 h3 t ht ht' h4
  have ei : X' i = X i := (h i le_rfl hi).symm
  have et : X' t = X t := (h t ht ht').symm
  simp only [ei, et] at h1 h2 h3 h4 ⊢
  refine hG h1 h2 h3 t ht ht' fun t' g1 g2 => ?_
  have := h4 t' g1 g2
  rwa [← h t' g1 (g2.le.trans ht')] at this

/-- A bound of the bad event of one window at every fixed base and start gives the bound given any
past event, for a base that is measurable for the past at the start of the window. -/
private theorem cpp_window_jfb (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (E : ℝ) {γ : ℝ} (hγ : 0 < γ) (m : ℂ) (η Cp Lp L₂ L₃ R σ δ : ℝ) {i i₁ k₀ : ℕ}
    (hki : k₀ ≤ i) (hi : i < i₁) (hi₁ : i₁ ≤ n) (φ : Site l → ℝ) (r v : ℝ)
    (H : GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H})
    (hH : Measurable[gridPast k₀] H) {ε : ℝ}
    (hb : ∀ (H0 : Matrix (Site l) (Site l) ℂ) (z : Site l → ℝ), RealSym H0 →
      gridMeasure P {ω : GridSpace (Site l) n Ωs | ¬ ConjPassiveProb_Good H0 E γ m η Cp Lp L₂
        L₃ R σ δ
        (gridTime g) i i₁ φ r v (fun t => z + (gridX g γ t ω - gridX g γ i ω))} ≤
        ENNReal.ofReal ε) :
    Return.JointFailureBound (gridMeasure P) (gridPast k₀)
      {ω : GridSpace (Site l) n Ωs | ¬ ConjPassiveProb_Good (H ω).1 E γ m η Cp Lp L₂ L₃ R σ δ
        (gridTime g) i i₁ φ r v (fun t => gridX g γ t ω)} ε := by
  set β := {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ)
  set S : Set (β × (Fin (i₁ - i) → Site l → ℝ)) := {q | ¬ ConjPassiveProb_Good q.1.1.1 E γ m η Cp Lp
    L₂ L₃ R σ δ (gridTime g) i i₁ φ r v (conjPassiveProb_path g γ i (i₁ - i) q.1.2 q.2)} with hS
  have hSm : MeasurableSet S := by
    refine measurableSet_setOfPred.2 (Measurable.not (cpp_good_meas E hγ m η Cp Lp L₂ L₃ R σ δ _
      i i₁
      φ r v (H := fun q : β × (Fin (i₁ - i) → Site l → ℝ) => q.1.1)
      (measurable_fst.comp measurable_fst) (fun t _ _ => Measurable.of_eval fun y => ?_) hi.le))
    have g1 : Measurable fun q : β × (Fin (i₁ - i) → Site l → ℝ) => q.1.2 y :=
      (measurable_pi_apply y).comp (measurable_snd.comp measurable_fst)
    have g2 : ∀ a : Fin (i₁ - i), Measurable fun q : β × (Fin (i₁ - i) → Site l → ℝ) => q.2 a y :=
      fun a => measurable_pi_iff.1 (measurable_pi_iff.1 measurable_snd a) y
    have g3 : ∀ t, Measurable fun q : β × (Fin (i₁ - i) → Site l → ℝ) => ∑ a : Fin (i₁ - i),
        if i + (a : ℕ) < t then √(g.stepVarN γ (i + a)) * q.2 a y else 0 := fun t =>
      Finset.measurable_sum _ fun a _ => by
        split_ifs
        · exact (g2 a).const_mul _
        · exact measurable_const
    exact g1.add (g3 _)
  have hY : Measurable[gridPast i] fun ω : GridSpace (Site l) n Ωs => ((H ω, gridX g γ i ω) : β) :=
    Measurable.prodMk (hH.mono (gridPast_mono hki) le_rfl) (cpp_X_meas g γ le_rfl)
  have hsec : ∀ y : β, (Measure.pi fun _ : Fin (i₁ - i) => stdGauss (Site l)) {w | (y, w) ∈ S} ≤
      ENNReal.ofReal ε := by
    intro y
    have h1 := param_condEvent P i (i₁ - i) (by omega) (fun _ : GridSpace (Site l) n Ωs => y)
      measurable_const S hSm Set.univ (@MeasurableSet.univ _ (gridPast i))
    have hprob : gridMeasure (ι := Site l) (Ωs := Ωs) P Set.univ = 1 := by
      have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
      have : IsProbabilityMeasure (gridMeasure (ι := Site l) (Ωs := Ωs) P) := by
        unfold gridMeasure; infer_instance
      exact measure_univ
    rw [Set.univ_inter, setLIntegral_const, hprob, mul_one] at h1
    rw [← h1]
    refine le_trans (measure_mono ?_) (hb y.1.1 y.2 y.1.2)
    intro ω hω h2
    refine hω ?_
    exact cpp_good_congr hi.le (fun t ht ht' => (cpp_path_eq g γ ω ht ht' hi₁ y.2).symm) h2
  intro A hA
  have hA' : MeasurableSet[gridPast i] A := gridPast_mono hki A hA
  have h1 := param_condEvent P i (i₁ - i) (by omega) _ hY S hSm A hA'
  have e : {ω : GridSpace (Site l) n Ωs | ¬ ConjPassiveProb_Good (H ω).1 E γ m η Cp Lp L₂ L₃ R σ δ
      (gridTime g) i i₁ φ r v (fun t => gridX g γ t ω)} =
      {ω | ((H ω, gridX g γ i ω), fun a : Fin (i₁ - i) => drawAt ω (i + a)) ∈ S} := by
    ext ω
    have h2 : ∀ t, i ≤ t → t ≤ i₁ → gridX g γ t ω =
        conjPassiveProb_path g γ i (i₁ - i) (gridX g γ i ω) (fun a => drawAt ω (i + a)) t :=
      fun t ht ht' => by
      rw [cpp_path_eq g γ ω ht ht' hi₁, add_sub_cancel]
    exact not_congr ⟨cpp_good_congr hi.le h2, cpp_good_congr hi.le fun t ht ht' =>
      (h2 t ht ht').symm⟩
  rw [e, h1]
  refine (lintegral_mono fun ω => hsec _).trans (le_of_eq ?_)
  rw [setLIntegral_const]

/-- The event of one window is measurable for the past at its last node. -/
private theorem cpp_window_past (g : GridNodes n) (E : ℝ) {γ : ℝ} (hγ : 0 < γ) (m : ℂ)
    (η Cp Lp L₂ L₃ R σ δ : ℝ) {i i₁ k₀ k₁ : ℕ} (hki : k₀ ≤ k₁) (hi : i ≤ i₁) (hi₁ : i₁ ≤ k₁)
    (φ : Site l → ℝ) (r v : ℝ)
    (H : GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H})
    (hH : Measurable[gridPast k₀] H) :
    MeasurableSet[gridPast k₁] {ω : GridSpace (Site l) n Ωs | ConjPassiveProb_Good (H ω).1
      E γ m η Cp
      Lp L₂ L₃ R σ δ (gridTime g) i i₁ φ r v (fun t => gridX g γ t ω)} :=
  (@measurableSet_setOfPred _ (gridPast k₁) _).2 (cpp_good_meas (mα := gridPast k₁) E hγ m η Cp Lp
    L₂ L₃ R σ δ _ i i₁ φ r v
    (hH.mono (gridPast_mono hki) le_rfl)
    (fun _ _ ht' => cpp_X_meas g γ (ht'.trans hi₁)) hi)

end Event

/-! ### The tests of a stage -/

section Tests

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The number of windows of stage `j` (§14.6). -/
def conjPassiveProb_count (g : GridNodes n) (k : ℕ → ℕ) (j : ℕ) : ℕ :=
  ⌈(gridTime g (k (j + 1)) - gridTime g (k j)) / 1.9⌉₊

/-- The end nodes of the windows of stage `j` (§14.6). -/
def conjPassiveProb_win (g : GridNodes n) (k : ℕ → ℕ) (j a : ℕ) : ℕ :=
  conjPassiveProb_node g (k j) (k (j + 1)) (conjPassiveProb_count g k j) a

/-- The windows of a stage of length `T ∈ [L₀, 2L₀]`, `L₀ ≥ 3`: they run from `k_j` to `k_{j+1}`,
each has length in `[1, 2]`, and there are at most `2L₀ + 1` of them. -/
theorem conjPassiveProb_windows (g : GridNodes n) (k : ℕ → ℕ) (j : ℕ) {L₀ : ℝ} (hL₀ : 3 ≤ L₀)
    (hk : k j < k (j + 1)) (hn : k (j + 1) ≤ n)
    (h1 : L₀ ≤ gridTime g (k (j + 1)) - gridTime g (k j))
    (h2 : gridTime g (k (j + 1)) - gridTime g (k j) ≤ 2 * L₀) (hm : g.mesh ≤ 1 / 10) :
    let u := conjPassiveProb_win g k j
    let q := conjPassiveProb_count g k j
    (q : ℝ) ≤ 2 * L₀ + 1 ∧ u 0 = k j ∧ u q = k (j + 1) ∧
      ∀ a < q, k j ≤ u a ∧ u a < u (a + 1) ∧ u (a + 1) ≤ k (j + 1) ∧
        1 ≤ gridTime g (u (a + 1)) - gridTime g (u a) ∧
        gridTime g (u (a + 1)) - gridTime g (u a) ≤ 2 := by
  intro u q
  set T := gridTime g (k (j + 1)) - gridTime g (k j) with hT
  have hT0 : 0 < T := by linarith
  have hq1 : T / 1.9 ≤ q := Nat.le_ceil _
  have hq2 : (q : ℝ) < T / 1.9 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq1
  have hp1 : T / q ≤ 1.9 := by
    rw [div_le_iff₀ hq0]; rw [div_le_iff₀ (by norm_num)] at hq1; linarith
  have hp2 : 1.1 ≤ T / q := by
    rw [le_div_iff₀ hq0]
    have : T / 1.9 = 10 / 19 * T := by ring
    linarith
  obtain ⟨e0, eq, einc, elen⟩ := conjPassiveProb_nodes g hk hn (Nat.cast_pos.1 hq0)
    (by rw [← hT]; linarith)
  refine ⟨?_, e0, eq, fun a ha => ?_⟩
  · have : T / 1.9 = 10 / 19 * T := by ring
    linarith
  · have hl := elen a ha
    rw [← hT] at hl
    refine ⟨?_, einc a ha, ?_, ?_, ?_⟩
    · exact e0.symm.le.trans (cpp_mono einc (Nat.zero_le a) ha.le)
    · exact (cpp_mono einc (Nat.succ_le_of_lt ha) le_rfl).trans eq.le
    · have := hl.1
      change _ ≤ gridTime g (u (a + 1)) - gridTime g (u a) at this
      linarith
    · have := hl.2
      change gridTime g (u (a + 1)) - gridTime g (u a) ≤ _ at this
      linarith

/-- The tests of the passive conjugation (§14.6) for stage `j` of the process driven by the
corrections `ℰ`: every draw of the stage has size at most `v_i^{−1/12}`, and the bound of every
window holds for every index `(φ, r, v)` of the finite family `Idx` at its start node. The tests do
not involve the majorants `A`, `B`. -/
def conjPassiveProb_tests (E 𝔪 𝔟 : ℝ) (m : ℂ) (Cp Lp L₂ L₃ R δ : ℝ) (g : GridNodes n) (k : ℕ → ℕ)
    (Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ))
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | (∀ i, k j ≤ i → i < k (j + 1) → i < n → ∀ y,
      |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) ∧
    ∀ a < conjPassiveProb_count g k j, ∀ p ∈ Idx (conjPassiveProb_win g k j a),
      ConjPassiveProb_Good (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m (𝔟 ^ (-(dExp / 12))) Cp Lp L₂
        L₃ R (conjPassiveProb_σ 𝔟) δ (gridTime g) (conjPassiveProb_win g k j a)
        (conjPassiveProb_win g k j (a + 1)) p.1 p.2.1 p.2.2 (fun t => gridX g (1 / 𝔪) t ω)}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The tests of stage `j` read the corrections at the joins `≤ j` only. -/
theorem conjPassiveProb_causal (E 𝔪 𝔟 : ℝ) (m : ℂ) (Cp Lp L₂ L₃ R δ : ℝ) (g : GridNodes n)
    (k : ℕ → ℕ) (Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ)) :
    TestCausalE (conjPassiveProb_tests (Ωs := Ωs) E 𝔪 𝔟 m Cp Lp L₂ L₃ R δ g k Idx) := by
  intro ℰ ℰ' j ω h
  have e : stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ' ω (j + 1) := by
    unfold stageBaseE
    rw [Finset.sum_congr rfl fun j' hj' => h j' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj'))]
  simp only [conjPassiveProb_tests, Set.mem_ofPred_eq, e]

/-- The base of stage `j` is measurable for the past at the join `j`. -/
private theorem cpp_base_meas (Y : ℝ) {k : ℕ → ℕ} (hk : Monotone k)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} (hℰ : CorrAdapted k ℰ) (j : ℕ) :
    Measurable[gridPast (k j)] fun ω => (⟨stageBaseE Y ℰ ω (j + 1),
      passDiagTests_base_realSym Y ℰ hℰ.1 ω (j + 1)⟩ :
        {H : Matrix (Site l) (Site l) ℂ // RealSym H}) := by
  refine Measurable.subtype_mk ?_
  refine (stp_meas_matrix (mα := gridPast (k j))).2 fun x z => ?_
  have h1 : ∀ j' ∈ Finset.range (j + 1), Measurable[gridPast (k j)] fun ω => ℰ j' ω x z :=
    fun j' hj' => (measurable_pi_apply z).comp ((measurable_pi_apply x).comp ((hℰ.2 j').mono
      (gridPast_mono (hk (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')))) le_rfl))
  have h2 : Measurable[gridPast (k j)] fun ω => ∑ j' ∈ Finset.range (j + 1), ℰ j' ω x z :=
    Finset.measurable_sum _ h1
  have e : (fun ω => stageBaseE Y ℰ ω (j + 1) x z) = fun ω => hopping l x z +
      ((Y⁻¹ : ℝ) : ℂ) * ((∑ j' ∈ Finset.range (j + 1), ℰ j' ω x z : ℝ) : ℂ) := by
    funext ω
    simp only [stageBaseE, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.sum_apply]
  rw [e]
  have h3 : Measurable[gridPast (k j)] fun ω =>
      ((∑ j' ∈ Finset.range (j + 1), ℰ j' ω x z : ℝ) : ℂ) := Complex.measurable_ofReal.comp h2
  exact (h3.const_mul _).const_add _

/-- The tests are measurable for the past at the end of the stage. -/
theorem conjPassiveProb_past (E : ℝ) {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) (𝔟 : ℝ) (m : ℂ) (Cp Lp L₂ L₃ R δ : ℝ)
    (g : GridNodes n) (k : ℕ → ℕ) (Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ)) (hk : Monotone k)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} (hℰ : CorrAdapted k ℰ) (j : ℕ)
    (hw : ∀ a < conjPassiveProb_count g k j, conjPassiveProb_win g k j a ≤
      conjPassiveProb_win g k j (a + 1) ∧ conjPassiveProb_win g k j (a + 1) ≤ k (j + 1)) :
    MeasurableSet[gridPast (k (j + 1))]
      (conjPassiveProb_tests E 𝔪 𝔟 m Cp Lp L₂ L₃ R δ g k Idx ℰ j) := by
  have hγ : 0 < 1 / 𝔪 := by positivity
  have h1 : MeasurableSet[gridPast (k (j + 1))] {ω : GridSpace (Site l) n Ωs | ∀ i, k j ≤ i →
      i < k (j + 1) → i < n → ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun h =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun y => ?_
    exact measurableSet_le (continuous_abs.measurable.comp (stp_drawAt_meas h y)) measurable_const
  have h2 : MeasurableSet[gridPast (k (j + 1))] {ω : GridSpace (Site l) n Ωs |
      ∀ a < conjPassiveProb_count g k j, ∀ p ∈ Idx (conjPassiveProb_win g k j a),
        ConjPassiveProb_Good (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m (𝔟 ^ (-(dExp / 12))) Cp Lp L₂
          L₃ R (conjPassiveProb_σ 𝔟) δ (gridTime g) (conjPassiveProb_win g k j a)
          (conjPassiveProb_win g k j (a + 1)) p.1 p.2.1 p.2.2 (fun t => gridX g (1 / 𝔪) t ω)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun ha => ?_
    refine Finset.measurableSet_biInter _ fun p _ => ?_
    have h := cpp_window_past g E hγ m (𝔟 ^ (-(dExp / 12))) Cp Lp L₂ L₃ R (conjPassiveProb_σ 𝔟) δ
      (hk (Nat.le_succ j)) (hw a ha).1 (hw a ha).2 p.1 p.2.1 p.2.2 _ (cpp_base_meas m.im hk hℰ j)
    exact h
  exact h1.inter h2

/-- The draws of a stage exceed `v_i^{−1/12}` with small probability given any past event. -/
private theorem cpp_draws_jfb (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {𝔪 DS Ag : ℝ} (h𝔪 : 16 ≤ 𝔪) (hC : 24 * (Nat.factorial 12 * 2 ^ 12 : ℝ) ≤ 𝔪)
    (hV : 𝔪 ≤ (l : ℝ) ^ 2) (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag)) (hAg : 2 + DS ≤ Ag)
    (hDS : 0 ≤ DS) {k : ℕ → ℕ} (hk : StrictMono k) (j : ℕ) :
    Return.JointFailureBound (gridMeasure P) (gridPast (k j))
      {ω : GridSpace (Site l) n Ωs | ∀ i, k j ≤ i → i < k (j + 1) → i < n → ∀ y,
        |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))}ᶜ (𝔪 ^ (-DS) / 128) := by
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hkj := hk (Nat.lt_add_one j)
  set cz := oneCell (l := l) fun (_ : ℕ) (_ : GridSpace (Site l) n Ωs) =>
    (0 : Matrix (Site l) (Site l) ℝ) with hcz
  have hf := stb_stageFail (l := l) P 0 𝔪 1 1 Complex.I g cz k hk
    (fun _ _ => measurable_const) (fun _ _ => measurable_const) (by simp) h𝔪0 (fun _ _ => True)
    (fun i => @MeasurableSet.const _ (gridPast i) True) [] [] (by simp) (by simp) (tol := 1)
    (tolχ := 1) (θ := 1) (T := max 1 (gridTime g (k (j + 1)) - gridTime g (k j))) (K := 0)
    (M := 1 / 𝔪 * g.mesh) j one_pos one_pos one_pos (lt_max_of_lt_left one_pos) (le_max_right _ _)
    (fun i => stb_stepVar_mesh g (by positivity) i) (by simp) (by simp) (by simp) (by simp)
  have hstop : stageStop (fun _ => True) k j = k (j + 1) - k j := by
    unfold stageStop
    rw [dite_eq_right (by simp)]
  refine stb_jfb_le ?_ (stb_jfb_mono ?_ hf)
  · simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    refine (stb_rate_draw (l := l) g h𝔪1 (DS := DS + 1) (hC.trans (le_self_pow₀ h𝔪1 (by norm_num)))
      hV hmesh (by linarith) (by linarith) (k j) (k (j + 1))).trans ?_
    have h1 : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) / 𝔪 := by
      rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv]
    rw [h1, div_div]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg h𝔪0.le _) (by norm_num) (by linarith)
  · refine Set.compl_subset_compl.2 fun ω hω => ?_
    intro i h1 h2 h3 y
    refine hω.1 i h1 ?_ h3 y
    change i < k j + stageStop (fun _ => True) k j
    rw [hstop]; omega

set_option maxHeartbeats 1000000 in
/-- Row (14.16) [wa:tworates] of §14.6, the test part: the tests of the passive conjugation are
causal in the corrections, measurable for the past at the end of the stage, and fail with
conditional probability at most `𝔪^{−D_*}/64` given the past at its start. `H₀` and `C` come first;
`L_p`, `L₂`, `L₃` have to satisfy the insertion bound of `conjPassiveStart_chain` with them. The
index family may be any deterministic one with at most `𝔪^{C_I}` members per node and shifts
`0 ≤ v ≤ l⁸`. -/
theorem conjPassiveProb_prob (c₀ C₀ Ab B₀ Cp : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) :
    ∃ H₀ C : ℝ, 0 < H₀ ∧ 0 < C ∧ ∀ Lp L₂ L₃ : ℝ, 1 ≤ Lp → 1 ≤ L₂ →
    (∃ 𝔟₀ : ℝ, ∀ 𝔟 : ℝ, 𝔟₀ ≤ 𝔟 → ∀ ω ε : ℝ, L₃ ≤ ω → ε ≤ 𝔟 ^ (-(dExp / 12)) →
      C * (1 / Real.sqrt ω + (1 + Real.log (2 * 𝔟 ^ (1 : ℝ))) * Real.sqrt ε) ≤
        1 / (4 * Lp * Real.exp (2 * H₀))) →
    ∀ L₀ DS CI : ℝ, 3 ≤ L₀ → 0 ≤ DS → 0 ≤ CI →
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (E ρ CJ Cc Ag δ : ℝ) (N : ℕ) (k : ℕ → ℕ) (Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ)),
      Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag →
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
      0 ≤ δ → δ ≤ 1 / 8 → L₂ * δ ≤ 1 / 8 → (∀ i, ((Idx i).card : ℝ) ≤ 𝔪 ^ CI) →
      (∀ i, ∀ p ∈ Idx i, 0 ≤ p.2.2 ∧ p.2.2 ≤ (l : ℝ) ^ 8) →
      StepTestsE (l := l) 𝔪 DS P k N (CorrHyp E 𝔪 𝔟 ρ m g k N CJ Cc)
        (conjPassiveProb_tests E 𝔪 𝔟 m Cp Lp L₂ L₃ (5 * Lp * Real.exp (2 * H₀)) δ g k Idx) := by
  obtain ⟨H₀, C, hH₀, hC, hwin⟩ := conjPassiveProb_window c₀ C₀ Ab B₀ Cp hc₀ hC₀ hAb hB₀ hCp
  refine ⟨H₀, C, hH₀, hC, fun Lp L₂ L₃ hLp hL₂ hbud L₀ DS CI hL₀ hDS hCI => ?_⟩
  obtain ⟨Ag₀, hwin⟩ := hwin Lp L₂ L₃ (Ab * (DS + CI + 2)) hLp hL₂ (by positivity) hbud
  refine ⟨max Ag₀ (2 + DS), ?_⟩
  filter_upwards [hwin, eventually_ge_atTop (24 * (Nat.factorial 12 * 2 ^ 12 : ℝ)),
    eventually_ge_atTop (128 * (4 * L₀ + 2))] with 𝔪 hwin hC12 h𝔪L
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs _ P _ g E ρ CJ Cc Ag δ N k Idx hAg hmesh
    hdiv hδ hδ8 hδL hcard hIdx
  have h16 : 16 ≤ 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hk : StrictMono k := hdiv.1
  have h𝔪V : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl32
    exact h1.trans (le_self_pow₀ (h𝔪1.trans h1) (by norm_num))
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans h𝔪V
  have hmesh10 : g.mesh ≤ 1 / 10 := by
    have h1 : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) := le_trans hmesh
      (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith [(le_max_right _ _).trans hAg]))
    rw [Real.rpow_neg_one] at h1
    refine h1.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hW : ∀ j < N, _ := fun j hj => conjPassiveProb_windows g k j hL₀ (hk (Nat.lt_add_one j))
    ((hk.monotone (Nat.succ_le_of_lt hj)).trans hdiv.2.1) (hdiv.2.2.2.2 j hj).1
    (hdiv.2.2.2.2 j hj).2 hmesh10
  refine ⟨conjPassiveProb_causal E 𝔪 𝔟 m Cp Lp L₂ L₃ _ δ g k Idx, fun ℰ hℰ => ⟨fun j hj => ?_,
    fun j hj => ?_⟩⟩
  · obtain ⟨-, -, -, h1⟩ := hW j hj
    exact conjPassiveProb_past E h𝔪0 𝔟 m Cp Lp L₂ L₃ _ δ g k Idx hk.monotone hℰ.1 j
      fun a ha => ⟨(h1 a ha).2.1.le, (h1 a ha).2.2.1⟩
  · obtain ⟨hq, -, -, h1⟩ := hW j hj
    set q := conjPassiveProb_count g k j with hqd
    set u := conjPassiveProb_win g k j with hu
    set H : GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H} := fun ω =>
      ⟨stageBaseE m.im ℰ ω (j + 1), passDiagTests_base_realSym m.im ℰ hℰ.1.1 ω (j + 1)⟩ with hH
    have hHm : Measurable[gridPast (k j)] H := cpp_base_meas m.im hk.monotone hℰ.1 j
    set ε : ℝ := 2 * 𝔟 ^ (-(Ab * (DS + CI + 2))) with hε
    have hε0 : 0 ≤ ε := by positivity
    have hend : gridTime g (k (j + 1)) ≤ 60 * Real.log 𝔪 := by
      rw [← hdiv.2.2.2.1]
      exact stb_time_mono g (hk.monotone (Nat.succ_le_of_lt hj))
    set Bad : (a : Fin q) → ↥(Idx (u a)) → Set (GridSpace (Site l) n Ωs) := fun a p =>
      {ω | ¬ ConjPassiveProb_Good (H ω).1 E (1 / 𝔪) m (𝔟 ^ (-(dExp / 12))) Cp Lp L₂ L₃
        (5 * Lp * Real.exp (2 * H₀)) (conjPassiveProb_σ 𝔟) δ (gridTime g) (u a) (u (a + 1)) p.1.1
        p.1.2.1 p.1.2.2 (fun t => gridX g (1 / 𝔪) t ω)} with hBad
    have hB : ∀ (a : Fin q) (p : ↥(Idx (u a))),
        Return.JointFailureBound (gridMeasure P) (gridPast (k j)) (Bad a p) ε := by
      intro a p
      obtain ⟨g1, g2, g3, -, g5⟩ := h1 a a.2
      have hun : u (a + 1) ≤ n :=
        g3.trans ((hk.monotone (Nat.succ_le_of_lt hj)).trans hdiv.2.1)
      refine cpp_window_jfb P g E hγ m _ Cp Lp L₂ L₃ _ _ δ g1 g2 hun p.1.1 p.1.2.1 p.1.2.2 H hHm
        fun H0 z hH0 => ?_
      by_cases hc : (z, gridTime g (u a)) ∈ rootDomain' H0 E (1 / 𝔪) ∧
        L₃ ≤ passiveWidth (conjPassiveProb_state H0 E (1 / 𝔪) m.im (z, gridTime g (u a))).β
          p.1.2.2 ∧
        OpLe (passiveWidth (conjPassiveProb_state H0 E (1 / 𝔪) m.im (z, gridTime g (u a))).β
          p.1.2.2 • conjPassiveCol_T
            (realL (conjPassiveProb_state H0 E (1 / 𝔪) m.im (z, gridTime g (u a)))) p.1.1 p.1.2.1
              (passiveWidth (conjPassiveProb_state H0 E (1 / 𝔪) m.im (z, gridTime g (u a))).β
                p.1.2.2)) Lp
      · obtain ⟨c1, c2, c3⟩ := hc
        obtain ⟨v0, v1⟩ := hIdx _ p.1 p.2
        refine le_trans (measure_mono ?_) (hwin 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs P g Ag
          ((le_max_left _ _).trans hAg) hmesh H0 E (u a) (u (a + 1)) z p.1.1 p.1.2.1 p.1.2.2 δ
          hH0 g2
          hun ((stb_time_mono g g3).trans hend) g5 v0 v1 hδ hδ8 hδL c1 c2 c3)
        intro ω hω
        by_contra h2
        refine hω fun _ _ _ t ht ht' h3 => ?_
        simp only [sub_self, add_zero] at h3 ⊢
        by_contra h4
        exact h2 ⟨t, ht, ht', h3, h4⟩
      · refine le_trans (le_of_eq ?_) (zero_le (a := ENNReal.ofReal ε))
        refine measure_mono_null (t := ∅) ?_ measure_empty
        intro ω hω
        refine (hω fun c1 c2 c3 => ?_).elim
        simp only [sub_self, add_zero] at c1 c2 c3
        exact (hc ⟨c1, c2, c3⟩).elim
    have hU := stb_jfb_iUnion (r := fun _ : Fin q => 𝔪 ^ CI * ε) (fun _ => by positivity) fun a =>
      stb_jfb_le (r' := 𝔪 ^ CI * ε) (by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
        exact mul_le_mul_of_nonneg_right (hcard _) hε0)
        (stb_jfb_iUnion (r := fun _ : ↥(Idx (u a)) => ε) (fun _ => hε0) (hB a))
    have hD := cpp_draws_jfb (l := l) P g h16 hC12 h𝔪V hmesh ((le_max_right _ _).trans hAg) hDS hk j
    refine stb_jfb_le ?_ (stb_jfb_mono ?_ (stb_jfb_union (by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity) hD hU))
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have h2 : ε ≤ 2 * 𝔪 ^ (-(DS + CI + 2)) := by
        rw [hε, ← mul_neg, Real.rpow_mul h𝔟0.le]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪𝔟 (by linarith)) (by norm_num)
      have h3 : (q : ℝ) * (𝔪 ^ CI * ε) ≤ (4 * L₀ + 2) * (𝔪 ^ (-DS) * 𝔪 ^ (-(2 : ℝ))) := by
        calc (q : ℝ) * (𝔪 ^ CI * ε) ≤ (2 * L₀ + 1) * (𝔪 ^ CI * (2 * 𝔪 ^ (-(DS + CI + 2)))) := by
              gcongr
          _ = (4 * L₀ + 2) * (𝔪 ^ CI * 𝔪 ^ (-(DS + CI + 2))) := by ring
          _ = _ := by
            rw [← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0]
            congr 2; ring
      have h4 : (4 * L₀ + 2) * 𝔪 ^ (-(2 : ℝ)) ≤ 1 / 128 := by
        have h5 : 𝔪 ^ (-(2 : ℝ)) ≤ 𝔪⁻¹ := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
        calc _ ≤ (4 * L₀ + 2) * 𝔪⁻¹ := by gcongr
          _ ≤ 1 / 128 := by rw [← div_eq_mul_inv, div_le_div_iff₀ h𝔪0 (by norm_num)]; linarith
      have h6 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
      calc _ ≤ 𝔪 ^ (-DS) / 128 + 𝔪 ^ (-DS) * ((4 * L₀ + 2) * 𝔪 ^ (-(2 : ℝ))) := by
            refine add_le_add le_rfl (h3.trans (le_of_eq (by ring)))
        _ ≤ 𝔪 ^ (-DS) / 128 + 𝔪 ^ (-DS) * (1 / 128) := by gcongr
        _ = 𝔪 ^ (-DS) / 64 := by ring
    · intro ω hω
      by_contra hcon
      rw [Set.mem_union, not_or] at hcon
      refine hω ⟨not_not.1 hcon.1, fun a ha p hp => ?_⟩
      by_contra hbad
      exact hcon.2 (Set.mem_iUnion.2 ⟨⟨a, ha⟩, Set.mem_iUnion.2 ⟨⟨p, hp⟩, hbad⟩⟩)

end Tests

/-! ### The index family -/

section Index

variable {l : ℕ} [NeZero l]

/-- The index family of §14.6 at a node: the exponents `Φ F` for `F` in the family of
(14.3) [wa:spatial], the dyadic shifts `v = 2^e`, `e₀ ≤ e ≤ e₁`, and the finite set `R v` of signed
rates at the shift `v`. -/
def conjPassiveProb_idx (Fam : Finset (Site l → ℝ)) (e₀ e₁ : ℤ) (Φ : (Site l → ℝ) → Site l → ℝ)
    (R : ℝ → Finset ℝ) : Finset ((Site l → ℝ) × ℝ × ℝ) :=
  open Classical in
  (Fam ×ˢ Finset.Icc e₀ e₁).biUnion fun q =>
    (R ((2 : ℝ) ^ q.2)).image fun r => (Φ q.1, r, (2 : ℝ) ^ q.2)

/-- The members of the index family. -/
theorem conjPassiveProb_mem_idx {Fam : Finset (Site l → ℝ)} {e₀ e₁ : ℤ}
    {Φ : (Site l → ℝ) → Site l → ℝ} {R : ℝ → Finset ℝ} {p : (Site l → ℝ) × ℝ × ℝ} :
    p ∈ conjPassiveProb_idx Fam e₀ e₁ Φ R ↔ ∃ F ∈ Fam, ∃ e : ℤ, e₀ ≤ e ∧ e ≤ e₁ ∧
      ∃ r ∈ R ((2 : ℝ) ^ e), p = (Φ F, r, (2 : ℝ) ^ e) := by
  classical
  simp only [conjPassiveProb_idx, Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨F, e, ⟨h1, h2, h3⟩, r, h4, rfl⟩
    exact ⟨F, h1, e, h2, h3, r, h4, rfl⟩
  · rintro ⟨F, h1, e, h2, h3, r, h4, rfl⟩
    exact ⟨F, e, ⟨h1, h2, h3⟩, r, h4, rfl⟩

/-- The count of the index family (§14.6): with at most `l^{C_F}` functions, `l ≤ 𝔪^{B₀+1}`,
dyadic exponents of size at most `C_e log 𝔪` and at most four rates per shift, the family has at
most `𝔪^{(B₀+1)C_F+2}` members for large `𝔪`. -/
theorem conjPassiveProb_card (B₀ CF Ce : ℝ) (hCF : 0 ≤ CF) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ (l : ℕ) [NeZero l], (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (Fam : Finset (Site l → ℝ)) (e₀ e₁ : ℤ) (Φ : (Site l → ℝ) → Site l → ℝ) (R : ℝ → Finset ℝ),
      (Fam.card : ℝ) ≤ (l : ℝ) ^ CF → -(Ce * Real.log 𝔪) ≤ e₀ → (e₁ : ℝ) ≤ Ce * Real.log 𝔪 →
      (∀ v, (R v).card ≤ 4) →
      ((conjPassiveProb_idx Fam e₀ e₁ Φ R).card : ℝ) ≤ 𝔪 ^ ((B₀ + 1) * CF + 2) := by
  have h1 := (Real.isLittleO_log_id_atTop).bound (c := (2 * |Ce| + 1)⁻¹) (by positivity)
  filter_upwards [h1, eventually_ge_atTop (8 : ℝ)] with 𝔪 h1 h8
  intro l _ hl Fam e₀ e₁ Φ R hF he₀ he₁ hR
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hlog, id, Real.norm_of_nonneg h𝔪0.le, inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at h1
  have hCe : Ce * Real.log 𝔪 ≤ |Ce| * Real.log 𝔪 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hlog
  have hI : ((Finset.Icc e₀ e₁).card : ℝ) ≤ 2 * 𝔪 := by
    rw [Int.card_Icc]
    have h2 : (((e₁ + 1 - e₀).toNat : ℕ) : ℝ) = max ((e₁ : ℝ) + 1 - e₀) 0 := by
      have h3 : (((e₁ + 1 - e₀).toNat : ℕ) : ℝ) = (((e₁ + 1 - e₀).toNat : ℤ) : ℝ) := by norm_cast
      rw [h3, Int.toNat_eq_max]; push_cast; rfl
    rw [h2]
    refine max_le ?_ (by linarith)
    nlinarith
  have hc : ((conjPassiveProb_idx Fam e₀ e₁ Φ R).card : ℝ) ≤
      (Fam.card : ℝ) * (Finset.Icc e₀ e₁).card * 4 := by
    have h2 : (conjPassiveProb_idx Fam e₀ e₁ Φ R).card ≤ (Fam ×ˢ Finset.Icc e₀ e₁).card * 4 := by
      unfold conjPassiveProb_idx
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 4 fun q _ =>
        Finset.card_image_le.trans (hR _)).trans (le_of_eq ?_))
      rw [smul_eq_mul]
    rw [Finset.card_product] at h2
    exact_mod_cast h2
  have hF' : (Fam.card : ℝ) ≤ 𝔪 ^ ((B₀ + 1) * CF) := by
    rw [Real.rpow_mul h𝔪0.le]
    exact hF.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hl hCF)
  have h0 : 0 ≤ 𝔪 ^ ((B₀ + 1) * CF) := Real.rpow_nonneg h𝔪0.le _
  calc _ ≤ 𝔪 ^ ((B₀ + 1) * CF) * (2 * 𝔪) * 4 := hc.trans (by gcongr)
    _ = 𝔪 ^ ((B₀ + 1) * CF) * (8 * 𝔪) := by ring
    _ ≤ 𝔪 ^ ((B₀ + 1) * CF) * (𝔪 * 𝔪) := by gcongr
    _ = _ := by
      rw [Real.rpow_add h𝔪0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]

end Index

/-! ### Use of the tests at a node -/

section Use

variable {l : ℕ} [NeZero l]

/-- A positive root of `H₀ + diag Z` with `‖𝒬‖ ≤ q < 1` is the value of the root field, and its
rescaled state (11.1) is `conjPassiveProb_state`. -/
theorem conjPassiveProb_root {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y q : ℝ}
    (hγ : 0 < γ) (hY : 0 < Y) {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hν : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hQ : OpNormLe (analyticQ (baseData H0 E γ Y p ν).G (baseData H0 E γ Y p ν).β) q) :
    p ∈ rootDomain' H0 E γ ∧ baseData H0 E γ Y p ν = conjPassiveProb_state H0 E γ Y p := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have e : analyticQ (baseData H0 E γ Y p ν).G (baseData H0 E γ Y p ν).β =
      analyticQ (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)⁻¹ (remVar γ p.2) := by
    ext a b
    simp only [analyticQ, baseData, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  rw [e] at hQ
  obtain ⟨h1, h2⟩ := rootField_eq' (p := p) hH ⟨hν, hq0, hq1, hQ⟩ hγ
  refine ⟨h1, ?_⟩
  unfold conjPassiveProb_state baseBranch
  rw [h2]

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The conclusion of the barrier of §14.6 on the tests: in the window `a` of stage `j`, for an
index `(φ, r, v)` of the family, if the start of the window has `ω_i ≥ L₃` and
`‖ω_iT_{ω_i}‖ ≤ L_p`, and the earlier nodes of the window meet the node conditions, then
`‖ωT_ω‖ ≤ 8L_pe^{2H₀}` at the node `t` with its own width `ω = 1 + v/β_t`. The node `t` itself only
has to carry a root state with `|y_i/y − 1| ≤ δ`. -/
theorem conjPassiveProb_use {E 𝔪 𝔟 Cp Lp L₂ L₃ H₀ δ : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hm : 0 < m.im)
    (hLp : 0 ≤ Lp) (hδ : 0 ≤ δ) (hδ8 : δ ≤ 1 / 8) (hδL : 5 * Lp * Real.exp (2 * H₀) * δ ≤ 1 / 8)
    {g : GridNodes n} {k : ℕ → ℕ} {Idx : ℕ → Finset ((Site l → ℝ) × ℝ × ℝ)}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) {j : ℕ} {ω : GridSpace (Site l) n Ωs}
    (hω : ω ∈ conjPassiveProb_tests E 𝔪 𝔟 m Cp Lp L₂ L₃ (5 * Lp * Real.exp (2 * H₀)) δ g k Idx ℰ j)
    {a : ℕ} (ha : a < conjPassiveProb_count g k j) {φ : Site l → ℝ} {r v : ℝ} (hv : 0 ≤ v)
    (hp : (φ, r, v) ∈ Idx (conjPassiveProb_win g k j a))
    (hlen : gridTime g (conjPassiveProb_win g k j (a + 1)) -
      gridTime g (conjPassiveProb_win g k j a) ≤ 2) {t : ℕ} (h1 : conjPassiveProb_win g k j a ≤ t)
    (h2 : t ≤ conjPassiveProb_win g k j (a + 1)) :
    let H0 := stageBaseE m.im ℰ ω (j + 1)
    let D := fun t => conjPassiveProb_state H0 E (1 / 𝔪) m.im (gridX g (1 / 𝔪) t ω, gridTime g t)
    let i := conjPassiveProb_win g k j a
    (gridX g (1 / 𝔪) i ω, gridTime g i) ∈ rootDomain' H0 E (1 / 𝔪) →
    L₃ ≤ passiveWidth (D i).β v →
    OpLe (passiveWidth (D i).β v •
      conjPassiveCol_T (realL (D i)) φ r (passiveWidth (D i).β v)) Lp →
    (∀ t', i ≤ t' → t' < t → gridX g (1 / 𝔪) t' ω ∈ conjPassiveProb_ok H0 E (1 / 𝔪) m
      (𝔟 ^ (-(dExp / 12))) Cp (D i) φ r v δ L₂ (conjPassiveProb_σ 𝔟) (gridTime g t')) →
    (gridX g (1 / 𝔪) t ω, gridTime g t) ∈ rootDomain' H0 E (1 / 𝔪) →
    (∀ x, |(D i).y x / (D t).y x - 1| ≤ δ) →
    OpLe (passiveWidth (D t).β v •
      conjPassiveCol_T (realL (D t)) φ r (passiveWidth (D t).β v))
      (8 * Lp * Real.exp (2 * H₀)) := by
  intro H0 D i hi hL hst hok ht hy
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hH : RealSym H0 := passDiagTests_base_realSym m.im ℰ hs ω (j + 1)
  have hZ : OpLe (conjPassiveDil_Z (D i) (D t) φ r v) (5 * Lp * Real.exp (2 * H₀)) :=
    hω.2 a ha _ hp hi hL hst t h1 h2 hok
  have hW := cpp_win (Y := m.im) hH hγ hm hi (sub_nonneg.2 (stb_time_mono g h1))
    (by linarith [stb_time_mono g h2]) hδ hδ8 hy
  have hd := (cpp_dom_state (Y := m.im) hH hγ hm ht).1
  have h3 := conjPassiveDil_back hd hW hv φ r (by positivity) hδL hZ
  have h4 : 0 ≤ Lp * Real.exp (2 * H₀) := by positivity
  exact cpp_opLe_mono (by positivity) (by linarith) h3

end Use

end Anderson2D.Stage
