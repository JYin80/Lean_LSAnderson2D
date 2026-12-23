module

public import Anderson2D.Profiles.ClipGen
public import Anderson2D.Profiles.ClipVar
public import Anderson2D.Profiles.ClipTransfer

/-!
# The clipped entropy on weak links, (43.22)

Integrating the generator of the clipped entropy over the clock grid of the experiment bounds the
integrated weak-link sum `𝒲_ϑ` with a constant independent of `ϑ`, (43.22).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### Row facts of `W`, `α`, `P` and the clipped entries -/

section RowFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `W_{ik} ≥ 0`. -/
private theorem cwk_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW; positivity

/-- `α_j ≥ 0`. -/
private theorem cwk_alpha_nonneg (S : Matrix ι ι ℂ) (j : ι) : 0 ≤ scatAlpha S j :=
  Finset.sum_nonneg fun k _ => cwk_W_nonneg S j k

/-- `P_{jk} ≥ 0`. -/
private theorem cwk_P_nonneg (S : Matrix ι ι ℂ) (j k : ι) : 0 ≤ scatP S j k :=
  div_nonneg (cwk_W_nonneg S j k) (cwk_alpha_nonneg S j)

/-- `W_{jk} ≤ α_j`. -/
private theorem cwk_W_le_alpha (S : Matrix ι ι ℂ) (j k : ι) : scatW S j k ≤ scatAlpha S j :=
  Finset.single_le_sum (f := fun k => scatW S j k) (fun k _ => cwk_W_nonneg S j k)
    (Finset.mem_univ k)

/-- `Σ_k P_{jk} ≤ 1`. -/
private theorem cwk_sum_P_le (S : Matrix ι ι ℂ) (j : ι) : ∑ k, scatP S j k ≤ 1 := by
  unfold scatP; rw [← Finset.sum_div, show (∑ k, scatW S j k) = scatAlpha S j from rfl]
  rcases (cwk_alpha_nonneg S j).eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · rw [div_self h.ne']

end RowFacts

/-! ### Bounds at a unitary state -/

section UnitBounds

variable {N : ℕ} [NeZero N]

/-- The number of sites is `N²`. -/
private theorem cwk_card : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]; push_cast; ring

/-- `Σ_i c = N² c` over the sites. -/
private theorem cwk_sum_const (c : ℝ) : ∑ _i : Site N, c = (N : ℝ) ^ 2 * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cwk_card]

/-- `W_{ik} ≤ 4` at a unitary state. -/
private theorem cwk_W_le_four {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i k : Site N) : scatW S i k ≤ 4 := by
  have h1 : ‖S i k‖ ≤ 1 := entry_norm_bound_of_unitary hS i k
  have h2 : ‖(1 : Matrix (Site N) (Site N) ℂ) i k‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have h3 : ‖(S - 1) i k‖ ≤ 2 := by
    rw [Matrix.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith)
  unfold scatW
  have h0 := norm_nonneg ((S - 1) i k)
  nlinarith

/-- `α_j ≤ 4N²` at a unitary state. -/
private theorem cwk_alpha_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (j : Site N) : scatAlpha S j ≤ 4 * (N : ℝ) ^ 2 := by
  calc scatAlpha S j ≤ ∑ _k : Site N, (4 : ℝ) := Finset.sum_le_sum fun k _ => cwk_W_le_four hS j k
    _ = 4 * (N : ℝ) ^ 2 := by rw [cwk_sum_const]; ring

/-- `r_{ik}² ≤ N²`. -/
private theorem cwk_r_sq_le (i k : Site N) : ‖siteVec N i - siteVec N k‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
  rw [siteVec_dist_sq]; refine (chordSq_le_diam i k).trans ?_
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi2 : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (N : ℝ)]

/-- `d(S) = Σ_{ik} W_{ik} r_{ik}²`. -/
private theorem cwk_transEnergy_eq (S : Matrix (Site N) (Site N) ℂ) :
    transEnergy S = ∑ i, ∑ k, scatW S i k * ‖siteVec N i - siteVec N k‖ ^ 2 := by
  unfold transEnergy scatW
  simp only [siteVec_dist_sq]

/-- `0 ≤ d(S)`. -/
private theorem cwk_transEnergy_nonneg (S : Matrix (Site N) (Site N) ℂ) : 0 ≤ transEnergy S := by
  rw [cwk_transEnergy_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (cwk_W_nonneg S i k) (sq_nonneg _)

/-- `d(S) ≤ 4N⁶` at a unitary state. -/
private theorem cwk_transEnergy_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) : transEnergy S ≤ 4 * (N : ℝ) ^ 6 := by
  rw [cwk_transEnergy_eq]
  calc _ ≤ ∑ _i : Site N, ∑ _k : Site N, 4 * (N : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul (cwk_W_le_four hS i k) (cwk_r_sq_le i k) (sq_nonneg _) (by norm_num)
    _ = 4 * (N : ℝ) ^ 6 := by simp only [cwk_sum_const]; ring

/-- `0 ≤ d(v)` for `v ≥ 0`. -/
private theorem cwk_wEnergy_nonneg (S : Matrix (Site N) (Site N) ℂ) {v : Site N → Site N → ℝ}
    (hv : ∀ i k, 0 ≤ v i k) : 0 ≤ wEnergy S v :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg (cwk_W_nonneg S i k) (hv i k)

/-- `d(v) ≤ 4N⁴ v_*` at a unitary state for `0 ≤ v ≤ v_*`. -/
private theorem cwk_wEnergy_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {v : Site N → Site N → ℝ} {vm : ℝ} (hv : ∀ i k, 0 ≤ v i k) (hvm : ∀ i k, v i k ≤ vm) :
    wEnergy S v ≤ 4 * (N : ℝ) ^ 4 * vm := by
  have hvm0 : 0 ≤ vm := (hv 0 0).trans (hvm 0 0)
  calc wEnergy S v ≤ ∑ _i : Site N, ∑ _k : Site N, 4 * vm :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul (cwk_W_le_four hS i k) (hvm i k) (hv i k) (by norm_num)
    _ = 4 * (N : ℝ) ^ 4 * vm := by simp only [cwk_sum_const]; ring

/-- `d(v') ≤ κ d(v)` when `v' ≤ κ v`. -/
private theorem cwk_wEnergy_mono (S : Matrix (Site N) (Site N) ℂ) {v v' : Site N → Site N → ℝ}
    {κ : ℝ} (h : ∀ i k, v' i k ≤ κ * v i k) : wEnergy S v' ≤ κ * wEnergy S v := by
  unfold wEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := mul_le_mul_of_nonneg_left (h i k) (cwk_W_nonneg S i k)
  linarith

end UnitBounds

section Weights

variable {β : ℝ} {ψ : ℝ → ℝ}

/-- `0 ≤ u(r) ≤ r²` for a log-Lipschitz profile. -/
private theorem cwk_profU_bounds (hψ : IsLogLip β ψ) (c r : ℝ) :
    0 ≤ profU ψ c r ∧ profU ψ c r ≤ r ^ 2 := by
  unfold profU
  split_ifs
  · exact ⟨mul_nonneg (sq_nonneg _) (hψ.pos _).le,
      mul_le_of_le_one_right (sq_nonneg r) (hψ.le_one _)⟩
  · exact ⟨le_rfl, sq_nonneg r⟩

/-- `ψ(u) ≤ ψ(v) e^{β|u − v|}`. -/
private theorem cwk_psi_le (hψ : IsLogLip β ψ) (u v : ℝ) : ψ u ≤ ψ v * Real.exp (β * |u - v|) := by
  have h := (abs_le.mp (hψ.lip u v)).2
  calc ψ u = Real.exp (Real.log (ψ u)) := (Real.exp_log (hψ.pos u)).symm
    _ ≤ Real.exp (Real.log (ψ v) + β * |u - v|) := Real.exp_le_exp.mpr (by linarith)
    _ = ψ v * Real.exp (β * |u - v|) := by rw [Real.exp_add, Real.exp_log (hψ.pos v)]

end Weights

/-! ### Measurability of the link objects in the entries -/

section Meas

variable {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α]
  {X : α → Matrix (Site N) (Site N) ℂ} {Y : α → Site N → Site N → ℝ}

omit [NeZero N] in
/-- `a ↦ W_{ik}(X a)` is measurable. -/
private theorem cwk_mW (hX : ∀ i k, Measurable fun a => X a i k) (i k : Site N) :
    Measurable fun a => scatW (X a) i k := by
  simp only [scatW, Matrix.sub_apply]
  exact ((hX i k).sub measurable_const).norm.pow_const 2

/-- `a ↦ α_j(X a)` is measurable. -/
private theorem cwk_mAlpha (hX : ∀ i k, Measurable fun a => X a i k) (j : Site N) :
    Measurable fun a => scatAlpha (X a) j :=
  Finset.measurable_sum _ fun k _ => cwk_mW hX j k

/-- `a ↦ P_{jk}(X a)` is measurable. -/
private theorem cwk_mP (hX : ∀ i k, Measurable fun a => X a i k) (j k : Site N) :
    Measurable fun a => scatP (X a) j k :=
  (cwk_mW hX j k).div (cwk_mAlpha hX j)

/-- `a ↦ q_{ik}(X a)` is measurable. -/
private theorem cwk_mQ (hX : ∀ i k, Measurable fun a => X a i k) (i k : Site N) :
    Measurable fun a => wQ (scatW (X a)) i k := by
  unfold wQ wAlpha
  exact (cwk_mW hX i k).div ((Finset.measurable_sum _ fun k _ => cwk_mW hX i k).mul
    (Finset.measurable_sum _ fun j _ => cwk_mW hX k j))

/-- `a ↦ d(X a, Y a)` is measurable. -/
private theorem cwk_mWEnergy (hX : ∀ i k, Measurable fun a => X a i k)
    (hY : ∀ i k, Measurable fun a => Y a i k) : Measurable fun a => wEnergy (X a) (Y a) :=
  Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
    (cwk_mW hX i k).mul (hY i k)

/-- `a ↦ d(X a)` is measurable. -/
private theorem cwk_mTrans (hX : ∀ i k, Measurable fun a => X a i k) :
    Measurable fun a => transEnergy (X a) := by
  simp only [cwk_transEnergy_eq]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
    (cwk_mW hX i k).mul measurable_const

end Meas

/-! ### Measurability on the clock space -/

section ClockMeas

variable {ι : Type*} [Fintype ι] {n m : ℕ}

omit [Fintype ι] in
/-- The seed of node `k` is measurable. -/
private theorem cwk_seed_meas (k : ℕ) : Measurable fun c : ClockSpace ι n m => clockSeedAt c k := by
  unfold clockSeedAt; by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [dite_eq_right hk]
    exact measurable_const

omit [Fintype ι] in
/-- The coin of copy `a` on step `i` is measurable. -/
private theorem cwk_coin_meas (i : ℕ) (a : Fin m) :
    Measurable fun c : ClockSpace ι n m => clockCoin c i a :=
  (measurable_pi_apply a).comp (measurable_fst.comp (cwk_seed_meas (i + 1)))

omit [Fintype ι] in
/-- Membership in the rung set at node `k` is measurable. -/
private theorem cwk_memRung_meas (k : ℕ) (a : Fin m) :
    MeasurableSet {c : ClockSpace ι n m | a ∈ clockRung c k} := by
  have h : {c : ClockSpace ι n m | a ∈ clockRung c k} =
      ⋃ i, ⋃ (_ : i < k), (fun c : ClockSpace ι n m => clockCoin c i a) ⁻¹' {true} := by
    ext c
    simp [clockRung]
  rw [h]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    cwk_coin_meas i a (measurableSet_singleton true)

omit [Fintype ι] in
/-- The event `{A_k = A}` is measurable. -/
private theorem cwk_rung_meas (k : ℕ) (A : Finset (Fin m)) :
    MeasurableSet {c : ClockSpace ι n m | clockRung c k = A} := by
  have h : {c : ClockSpace ι n m | clockRung c k = A} =
      ⋂ a, {c : ClockSpace ι n m | a ∈ clockRung c k ↔ a ∈ A} := by
    ext c
    simp [Finset.ext_iff]
  rw [h]
  refine MeasurableSet.iInter fun a => ?_
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using cwk_memRung_meas k a
  · simpa only [ha, iff_false, Set.compl_ofPred] using (cwk_memRung_meas k a).compl

omit [Fintype ι] in
/-- The shift of copy `a` at node `j` is the shift drawn at its closure step. -/
private theorem cwk_Y_eq (c : ClockSpace ι n m) (j : ℕ) (a : Fin m) :
    clockY c j a = ∑ i ∈ Finset.range j,
      if clockCoin c i a = true ∧ a ∉ clockRung c i then (clockSeedAt c (i + 1)).2 a else 0 := by
  induction j with
  | zero => simp [clockY, clockRung]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsucc : a ∈ clockRung c (j + 1) ↔ a ∈ clockRung c j ∨ clockCoin c j a = true := by
      simp only [clockRung, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · rintro ⟨i, hi, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hc⟩
        · exact Or.inr hc
      · rintro (⟨i, hi, hc⟩ | hc)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hc⟩
        · exact ⟨j, Nat.lt_succ_self j, hc⟩
    by_cases h : a ∈ clockRung c j
    · rw [ite_eq_right fun hc => hc.2 h, add_zero]
      unfold clockY; rw [ite_eq_left h, ite_eq_left (hsucc.2 (Or.inl h))]
    · have hzero : clockY c j a = 0 := ite_eq_right h
      rw [hzero, zero_add]; unfold clockY; by_cases hc : clockCoin c j a = true
      · rw [ite_eq_left (show _ ∧ _ from ⟨hc, h⟩), ite_eq_left (hsucc.2 (Or.inr hc))]
        have hex : ∃ i, clockCoin c i a = true := ⟨j, hc⟩
        have hfind : Nat.find hex = j := by
          refine (Nat.find_eq_iff hex).2 ⟨hc, fun i hi hci => h ?_⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, hci⟩
        unfold clockShift; rw [dite_eq_left hex, hfind]
      · have hterm : ¬(clockCoin c j a = true ∧ a ∉ clockRung c j) := fun h' => hc h'.1
        have hmem : a ∉ clockRung c (j + 1) := fun h' => (hsucc.1 h').elim h hc
        rw [ite_eq_right hterm, ite_eq_right hmem]

omit [Fintype ι] in
/-- The shifts at node `j` are measurable. -/
private theorem cwk_Y_meas (j : ℕ) : Measurable fun c : ClockSpace ι n m => clockY c j := by
  refine Measurable.of_eval fun a => ?_; simp_rw [cwk_Y_eq]
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
  · exact (cwk_coin_meas i a (measurableSet_singleton true)).inter (cwk_memRung_meas i a).compl
  · exact (measurable_pi_apply a).comp (measurable_snd.comp (cwk_seed_meas (i + 1)))

omit [Fintype ι] in
/-- A state function, jointly measurable in a parameter and the shifts for every closed set,
is measurable at node `k` jointly with the parameter. -/
private theorem cwk_node_meas {β : Type*} [MeasurableSpace β]
    {H : β → Finset (Fin m) → (Fin m → ℝ) → ℝ}
    (hH : ∀ A, Measurable fun p : β × (Fin m → ℝ) => H p.1 A p.2) (k : ℕ) :
    Measurable fun p : β × ClockSpace ι n m => H p.1 (clockRung p.2 k) (clockY p.2 k) := by
  have hsum : (fun p : β × ClockSpace ι n m => H p.1 (clockRung p.2 k) (clockY p.2 k)) =
      fun p => ∑ A : Finset (Fin m), if clockRung p.2 k = A then H p.1 A (clockY p.2 k) else 0 := by
    funext p
    rw [Finset.sum_ite_eq Finset.univ (clockRung p.2 k) fun A => H p.1 A (clockY p.2 k),
      ite_eq_left (Finset.mem_univ _)]
  rw [hsum]
  refine Finset.measurable_sum _ fun A _ => Measurable.ite ?_
    ((hH A).comp (measurable_fst.prodMk ((cwk_Y_meas k).comp measurable_snd))) measurable_const
  exact measurable_snd (cwk_rung_meas k A)

omit [Fintype ι] in
/-- A state function measurable in the shifts for every closed set is measurable at node `k`. -/
private theorem cwk_node_meas' {H : Finset (Fin m) → (Fin m → ℝ) → ℝ} (hH : ∀ A, Measurable (H A))
    (k : ℕ) : Measurable fun c : ClockSpace ι n m => H (clockRung c k) (clockY c k) := by
  have h := cwk_node_meas (β := Unit) (H := fun _ A y => H A y) (ι := ι) (n := n)
    (fun A => (hH A).comp measurable_snd) k
  exact h.comp ((measurable_const (a := ())).prodMk measurable_id)

/-- The generator of a parametrized state function is jointly measurable. -/
private theorem cwk_gen_meas {β : Type*} [MeasurableSpace β] (ν : Fin m → Measure ℝ)
    [∀ a, SFinite (ν a)] {F : β → Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ}
    (hF : ∀ A s, Measurable fun p : β × (Fin m → ℝ) => F p.1 A p.2 s) (A : Finset (Fin m))
    (s : ℝ) : Measurable fun p : β × (Fin m → ℝ) => clockGen ν (F p.1) A p.2 s := by
  unfold clockGen
  refine Finset.measurable_sum _ fun a _ => ?_
  have hj : Measurable fun q : (β × (Fin m → ℝ)) × ℝ =>
      F q.1.1 (insert a A) (Function.update q.1.2 a q.2) s - F q.1.1 A q.1.2 s :=
    ((hF (insert a A) s).comp (measurable_fst.fst.prodMk
      (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd)))).sub
      ((hF A s).comp measurable_fst)
  exact (StronglyMeasurable.integral_prod_right (ν := ν a)
    (f := fun (p : β × (Fin m → ℝ)) (z : ℝ) =>
      F p.1 (insert a A) (Function.update p.2 a z) s - F p.1 A p.2 s)
    hj.stronglyMeasurable).measurable

/-- The squared-jump rate of a parametrized state function is jointly measurable. -/
private theorem cwk_sq_meas {β : Type*} [MeasurableSpace β] (ν : Fin m → Measure ℝ)
    [∀ a, SFinite (ν a)] {F : β → Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ}
    (hF : ∀ A s, Measurable fun p : β × (Fin m → ℝ) => F p.1 A p.2 s) (A : Finset (Fin m))
    (s : ℝ) : Measurable fun p : β × (Fin m → ℝ) => clockSqRate ν (F p.1) A p.2 s := by
  unfold clockSqRate
  refine Finset.measurable_sum _ fun a _ => ?_
  have hj : Measurable fun q : (β × (Fin m → ℝ)) × ℝ =>
      (F q.1.1 (insert a A) (Function.update q.1.2 a q.2) s - F q.1.1 A q.1.2 s) ^ 2 :=
    (((hF (insert a A) s).comp (measurable_fst.fst.prodMk
      (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd)))).sub
      ((hF A s).comp measurable_fst)).pow_const 2
  exact (StronglyMeasurable.integral_prod_right (ν := ν a)
    (f := fun (p : β × (Fin m → ℝ)) (z : ℝ) =>
      (F p.1 (insert a A) (Function.update p.2 a z) s - F p.1 A p.2 s) ^ 2)
    hj.stronglyMeasurable).measurable

/-- The generator of a state function measurable in the shifts is measurable. -/
private theorem cwk_gen_meas₀ (ν : Fin m → Measure ℝ) [∀ a, SFinite (ν a)]
    {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} (hF : ∀ A s, Measurable fun y => F A y s)
    (A : Finset (Fin m)) (s : ℝ) : Measurable fun y => clockGen ν F A y s := by
  unfold clockGen
  refine Finset.measurable_sum _ fun a _ => ?_
  have hj : Measurable fun q : (Fin m → ℝ) × ℝ =>
      F (insert a A) (Function.update q.1 a q.2) s - F A q.1 s :=
    ((hF (insert a A) s).comp measurable_update').sub ((hF A s).comp measurable_fst)
  exact (StronglyMeasurable.integral_prod_right (ν := ν a)
    (f := fun (y : Fin m → ℝ) (z : ℝ) => F (insert a A) (Function.update y a z) s - F A y s)
    hj.stronglyMeasurable).measurable

/-- The squared-jump rate of a state function measurable in the shifts is measurable. -/
private theorem cwk_sq_meas₀ (ν : Fin m → Measure ℝ) [∀ a, SFinite (ν a)]
    {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} (hF : ∀ A s, Measurable fun y => F A y s)
    (A : Finset (Fin m)) (s : ℝ) : Measurable fun y => clockSqRate ν F A y s := by
  unfold clockSqRate
  refine Finset.measurable_sum _ fun a _ => ?_
  have hj : Measurable fun q : (Fin m → ℝ) × ℝ =>
      (F (insert a A) (Function.update q.1 a q.2) s - F A q.1 s) ^ 2 :=
    (((hF (insert a A) s).comp measurable_update').sub ((hF A s).comp measurable_fst)).pow_const 2
  exact (StronglyMeasurable.integral_prod_right (ν := ν a)
    (f := fun (y : Fin m → ℝ) (z : ℝ) => (F (insert a A) (Function.update y a z) s - F A y s) ^ 2)
    hj.stronglyMeasurable).measurable

end ClockMeas

/-! ### Elementary estimates -/

section Elementary

/-- `√x √y ≤ (t x + y/t)/2` for `x, y ≥ 0`, `t > 0`. -/
private theorem cwk_amgm {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    Real.sqrt x * Real.sqrt y ≤ (t * x + y / t) / 2 := by
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy
  have h : 0 ≤ (t * Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
  have key : 2 * t * (Real.sqrt x * Real.sqrt y) ≤ t ^ 2 * x + y := by nlinarith
  have e : (t * x + y / t) / 2 = (t ^ 2 * x + y) / (2 * t) := by field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

/-- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
private theorem cwk_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- If `X ≤ (t a + b/t)/2` for all `t > 0`, then `X ≤ √a √b`. -/
private theorem cwk_sqrt_of_amgm {X a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → X ≤ (t * a + b / t) / 2) : X ≤ Real.sqrt a * Real.sqrt b := by
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    rw [Real.sqrt_zero, zero_mul]; by_contra hX; push Not at hX
    have h1 := h ((b + 1) / X) (by positivity)
    rw [mul_zero, zero_add, div_div_eq_mul_div] at h1
    have h2 : b * X / (b + 1) < 2 * X := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    rw [Real.sqrt_zero, mul_zero]; by_contra hX; push Not at hX
    have h1 := h (X / (a + 1)) (by positivity)
    rw [zero_div, add_zero] at h1
    have h2 : X / (a + 1) * a < 2 * X := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hsa := Real.sqrt_pos.2 ha0
  have hsb := Real.sqrt_pos.2 hb0
  have h1 := h (Real.sqrt b / Real.sqrt a) (div_pos hsb hsa)
  have e : (Real.sqrt b / Real.sqrt a * a + b / (Real.sqrt b / Real.sqrt a)) / 2 =
      Real.sqrt a * Real.sqrt b := by
    have e1 : a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha).symm
    have e2 : b = Real.sqrt b ^ 2 := (Real.sq_sqrt hb).symm
    rw [e1, e2]
    field_simp
    rw [Real.sqrt_sq hsa.le, Real.sqrt_sq hsb.le]
    ring
  linarith

/-- `∫ √f ≤ √(μ(Ω)) √(∫ f)` for `f ≥ 0` integrable on a finite measure. -/
private theorem cwk_int_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) {c : ℝ} (hc : μ.real Set.univ ≤ c) : ∫ x,
    Real.sqrt (f x) ∂μ ≤ Real.sqrt (∫ x, f x ∂μ) * Real.sqrt c := by
  have hc0 : 0 ≤ c := le_trans measureReal_nonneg hc
  have hsi : Integrable (fun x => Real.sqrt (f x)) μ := by
    refine Integrable.mono' ((hf.add (integrable_const 1)).div_const 2)
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := cwk_amgm (hf0 x) zero_le_one one_pos
    rw [Real.sqrt_one, mul_one, one_mul, div_one] at this; simpa using this
  refine cwk_sqrt_of_amgm (integral_nonneg hf0) hc0 fun t ht => ?_
  have hpt : ∀ x, Real.sqrt (f x) ≤ (t * f x + 1 / t) / 2 := fun x => by
    have := cwk_amgm (hf0 x) zero_le_one ht; rwa [Real.sqrt_one, mul_one] at this
  calc ∫ x, Real.sqrt (f x) ∂μ ≤ ∫ x, (t * f x + 1 / t) / 2 ∂μ :=
        integral_mono hsi (((hf.const_mul t).add (integrable_const _)).div_const 2) hpt
    _ = (t * ∫ x, f x ∂μ + μ.real Set.univ * (1 / t)) / 2 := by
        rw [integral_div, integral_add (hf.const_mul t) (integrable_const _), integral_const_mul,
          integral_const, smul_eq_mul]
    _ ≤ (t * ∫ x, f x ∂μ + c / t) / 2 := by
        have : μ.real Set.univ * (1 / t) ≤ c / t := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hc ht.le
        linarith

/-- `√((D + ε)(E + ε')) ≤ √(D E) + √(ε B + ε' B + ε ε')` when `D, E ≤ B`. -/
private theorem cwk_sqrt_shift {D E ε ε' B : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hε' : 0 ≤ ε') (hDB : D ≤ B) (hEB : E ≤ B) :
    Real.sqrt ((D + ε) * (E + ε')) ≤ Real.sqrt (D * E) + Real.sqrt (ε * B + ε' * B + ε * ε') := by
  have h1 : (D + ε) * (E + ε') ≤ D * E + (ε * B + ε' * B + ε * ε') := by nlinarith
  calc Real.sqrt ((D + ε) * (E + ε')) ≤ Real.sqrt (D * E + (ε * B + ε' * B + ε * ε')) :=
        Real.sqrt_le_sqrt h1
    _ ≤ _ := cwk_sqrt_add_le (by positivity) (by nlinarith)

/-- `n K e^{−c n} ≤ ε` for all large `n`. -/
private theorem cwk_exp_small {c K ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (n : ℝ) * K * Real.exp (-(c * n)) ≤ ε := by
  refine ⟨⌈2 * K / (c ^ 2 * ε)⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : (⌈2 * K / (c ^ 2 * ε)⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have hceil := Nat.le_ceil (2 * K / (c ^ 2 * ε))
  have hexp : (c * n) ^ 2 / 2 ≤ Real.exp (c * n) := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ c * n)
    nlinarith [sq_nonneg (c * n)]
  have hpos : 0 < Real.exp (c * n) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
  have h2 : 2 * K / (c ^ 2 * ε) ≤ n := by linarith
  rw [div_le_iff₀ (by positivity)] at h2
  nlinarith [mul_le_mul_of_nonneg_left hexp hε.le]

end Elementary

/-! ### The compensated jump sum on the clock grid -/

section ClockSum

variable {ι : Type*} [Fintype ι] {n m : ℕ}

/-- `|𝓛F| ≤ m · 2‖F‖`. -/
private theorem cwk_gen_abs (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb : ℝ} (hFb : ∀ A y s, |F A y s| ≤ Fb)
    (A : Finset (Fin m)) (y : Fin m → ℝ) (s : ℝ) : |clockGen ν F A y s| ≤ m * (2 * Fb) := by
  have hFb0 : 0 ≤ Fb := (abs_nonneg _).trans (hFb ∅ 0 0)
  unfold clockGen
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a ∈ Aᶜ, |∫ z, (F (insert a A) (Function.update y a z) s - F A y s) ∂ν a| ≤
        ∑ _a ∈ Aᶜ, 2 * Fb := Finset.sum_le_sum fun a _ => by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_of_norm_le_const (C := 2 * Fb) (ae_of_all _ fun z => ?_)).trans
            (by rw [probReal_univ, mul_one])
          rw [Real.norm_eq_abs]; have h1 := hFb (insert a A) (Function.update y a z) s
          have h2 := hFb A y s; rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
    _ ≤ m * (2 * Fb) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- `|ΓF| ≤ m (2‖F‖)²`. -/
private theorem cwk_sq_abs (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb : ℝ} (hFb : ∀ A y s, |F A y s| ≤ Fb)
    (A : Finset (Fin m)) (y : Fin m → ℝ) (s : ℝ) : |clockSqRate ν F A y s| ≤ m * (2 * Fb) ^ 2 := by
  unfold clockSqRate
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a ∈ Aᶜ, |∫ z, (F (insert a A) (Function.update y a z) s - F A y s) ^ 2 ∂ν a| ≤
        ∑ _a ∈ Aᶜ, (2 * Fb) ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_of_norm_le_const (C := (2 * Fb) ^ 2)
            (ae_of_all _ fun z => ?_)).trans (by rw [probReal_univ, mul_one])
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 := hFb (insert a A) (Function.update y a z) s; have h2 := hFb A y s
          have h3 : |F (insert a A) (Function.update y a z) s - F A y s| ≤ 2 * Fb := by
            rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
          calc (F (insert a A) (Function.update y a z) s - F A y s) ^ 2 =
              |F (insert a A) (Function.update y a z) s - F A y s| ^ 2 := (sq_abs _).symm
            _ ≤ (2 * Fb) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ ≤ m * (2 * Fb) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- The sum `R` over `k < J` of the jump parts minus `h_k 𝓛F(A_k, y_k, s_{k+1})` has
`𝖤R² ≤ 2 Σ_k (𝖤 h_k ΓF + 6m²‖F‖²h_k²) + 2 (Σ_k 3m²‖F‖h_k²)²`. -/
private theorem cwk_clock_R (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb : ℝ}
    (hFm : ∀ A s, Measurable fun y => F A y s) (hFb : ∀ A y s, |F A y s| ≤ Fb) (J : ℕ) : ∫ c,
    (∑ k ∈ Finset.range J, (clockJump g F k c - clockStep g k * clockGen ν F (clockRung c k)
    (clockY c k) (clockTime g (k + 1)))) ^ 2 ∂(clockMeasure (ι := ι) g ν) ≤ 2 *
    (∑ k ∈ Finset.range J, ((∫ c, clockStep g k * clockSqRate ν F (clockRung c k) (clockY c k)
    (clockTime g (k + 1)) ∂(clockMeasure (ι := ι) g ν)) + 6 * m ^ 2 * Fb ^ 2 * clockStep g k ^ 2)) +
    2 * (∑ k ∈ Finset.range J, 3 * m ^ 2 * Fb * clockStep g k ^ 2) ^ 2 := by
  set μ := clockMeasure (ι := ι) g ν with hμ
  have hFb0 : 0 ≤ Fb := (abs_nonneg _).trans (hFb ∅ 0 0)
  -- measurability of the node quantities
  have hjm : ∀ k, Measurable (clockJump (ι := ι) g F k) := fun k => by
    have h1 := cwk_node_meas' (ι := ι) (n := n) (H := fun A y => F A y (clockTime g (k + 1)))
      (fun A => hFm A _) (k + 1)
    have h2 := cwk_node_meas' (ι := ι) (n := n) (H := fun A y => F A y (clockTime g (k + 1)))
      (fun A => hFm A _) k
    change Measurable fun c => F (clockRung c (k + 1)) (clockY c (k + 1)) (clockTime g (k + 1)) -
      F (clockRung c k) (clockY c k) (clockTime g (k + 1))
    exact h1.sub h2
  have hgm : ∀ (k : ℕ) (s : ℝ), Measurable fun c : ClockSpace ι n m =>
      clockGen ν F (clockRung c k) (clockY c k) s := fun k s => by
    exact cwk_node_meas' (H := fun A y => clockGen ν F A y s)
      (fun A => cwk_gen_meas₀ ν hFm A s) k
  have hsm : ∀ (k : ℕ) (s : ℝ), Measurable fun c : ClockSpace ι n m =>
      clockSqRate ν F (clockRung c k) (clockY c k) s := fun k s => by
    exact cwk_node_meas' (H := fun A y => clockSqRate ν F A y s)
      (fun A => cwk_sq_meas₀ ν hFm A s) k
  -- bounds
  have hjb : ∀ k c, |clockJump (ι := ι) g F k c| ≤ 2 * Fb := fun k c => by
    unfold clockJump; have h1 := hFb (clockRung c (k + 1)) (clockY c (k + 1)) (clockTime g (k + 1))
    have h2 := hFb (clockRung c k) (clockY c k) (clockTime g (k + 1)); rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hgb := cwk_gen_abs ν hFb
  have hsb := cwk_sq_abs ν hFb
  -- integrability
  have hjL2 : ∀ k, MemLp (clockJump (ι := ι) g F k) 2 μ := fun k =>
    MemLp.of_bound (hjm k).aestronglyMeasurable (2 * Fb)
      (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hjb k c)
  have hji : ∀ k, Integrable (clockJump (ι := ι) g F k) μ := fun k =>
    (hjL2 k).integrable one_le_two
  have hgi : ∀ k s, Integrable (fun c : ClockSpace ι n m =>
      clockGen ν F (clockRung c k) (clockY c k) s) μ := fun k s =>
    Integrable.of_bound (hgm k s).aestronglyMeasurable (m * (2 * Fb))
      (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hgb _ _ _)
  have hsi : ∀ k s, Integrable (fun c : ClockSpace ι n m =>
      clockSqRate ν F (clockRung c k) (clockY c k) s) μ := fun k s =>
    Integrable.of_bound (hsm k s).aestronglyMeasurable (m * (2 * Fb) ^ 2)
      (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hsb _ _ _)
  set D : ℕ → ClockSpace ι n m → ℝ := fun k c =>
    clockJump g F k c - μ[clockJump g F k | clockPast ι n m k] c with hD
  set E : ℕ → ClockSpace ι n m → ℝ := fun k c =>
    μ[clockJump g F k | clockPast ι n m k] c - clockStep g k *
      clockGen ν F (clockRung c k) (clockY c k) (clockTime g (k + 1)) with hE
  have hDL2 : ∀ k, MemLp (D k) 2 μ := fun k => (hjL2 k).sub ((hjL2 k).condExp one_le_two)
  have hSL2 : MemLp (fun c => ∑ k ∈ Finset.range J, D k c) 2 μ := by
    have := memLp_finsetSum' (Finset.range J) fun k _ => hDL2 k
    refine this.ae_eq (ae_of_all _ fun c => ?_); simp [Finset.sum_apply]
  have hEi : ∀ k, Integrable (E k) μ := fun k =>
    integrable_condExp.sub ((hgi k _).const_mul _)
  have he : ∀ c, ∑ k ∈ Finset.range J, (clockJump g F k c - clockStep g k *
      clockGen ν F (clockRung c k) (clockY c k) (clockTime g (k + 1))) =
      (∑ k ∈ Finset.range J, D k c) + ∑ k ∈ Finset.range J, E k c := fun c => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hD, hE]
    ring
  set B := ∑ k ∈ Finset.range J, 3 * m ^ 2 * Fb * clockStep g k ^ 2 with hB
  have hEae : ∀ᵐ c ∂μ, |∑ k ∈ Finset.range J, E k c| ≤ B := by
    have h := ae_all_iff.2 fun k : ℕ => clock_step_mean (ι := ι) g ν hFm hFb k
    filter_upwards [h] with c hc
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hc k)
  have hRm : Measurable fun c => ∑ k ∈ Finset.range J, (clockJump g F k c - clockStep g k *
      clockGen ν F (clockRung c k) (clockY c k) (clockTime g (k + 1))) :=
    Finset.measurable_sum _ fun k _ => (hjm k).sub (measurable_const.mul (hgm k _))
  have hRb : ∀ c, |∑ k ∈ Finset.range J, (clockJump g F k c - clockStep g k *
      clockGen ν F (clockRung c k) (clockY c k) (clockTime g (k + 1)))| ≤
      ∑ k ∈ Finset.range J, (2 * Fb + |clockStep g k| * (m * (2 * Fb))) := fun c =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
      refine (abs_sub _ _).trans (add_le_add (hjb k c) ?_); rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hgb _ _ _) (abs_nonneg _))
  have hR2i : Integrable (fun c => (∑ k ∈ Finset.range J, (clockJump g F k c - clockStep g k *
      clockGen ν F (clockRung c k) (clockY c k) (clockTime g (k + 1)))) ^ 2) μ := by
    refine Integrable.of_bound (hRm.pow_const 2).aestronglyMeasurable
      ((∑ k ∈ Finset.range J, (2 * Fb + |clockStep g k| * (m * (2 * Fb)))) ^ 2)
      (ae_of_all _ fun c => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hRb c) 2
  -- the martingale part
  have hM : ∫ c, (∑ k ∈ Finset.range J, D k c) ^ 2 ∂μ ≤
      ∑ k ∈ Finset.range J, ∫ c, clockJump g F k c ^ 2 ∂μ := by
    have hdoob := clock_doob (ι := ι) g ν hFm hFb J
    have hiso := clock_isometry_jump (ι := ι) g ν hFm hFb J
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hiso
    filter_upwards [hdoob] with c hc
    rw [hc]
    simp only [hD]
    ring
  have hjsq : ∀ k, ∫ c, clockJump g F k c ^ 2 ∂μ ≤
      ∫ c, clockStep g k * clockSqRate ν F (clockRung c k) (clockY c k) (clockTime g (k + 1)) ∂μ +
        6 * m ^ 2 * Fb ^ 2 * clockStep g k ^ 2 := fun k => by
    have h := clock_step_sq (ι := ι) g ν hFm hFb k
    rw [← integral_condExp (gridPast_le k)]
    have hci : Integrable (μ[fun c => clockJump g F k c ^ 2 | clockPast ι n m k]) μ :=
      integrable_condExp
    calc ∫ c, (μ[fun c => clockJump g F k c ^ 2 | clockPast ι n m k]) c ∂μ ≤
          ∫ c, (clockStep g k * clockSqRate ν F (clockRung c k) (clockY c k)
            (clockTime g (k + 1)) + 6 * m ^ 2 * Fb ^ 2 * clockStep g k ^ 2) ∂μ := by
          refine integral_mono_ae hci (((hsi k _).const_mul _).add (integrable_const _)) ?_
          filter_upwards [h] with c hc
          have := (abs_le.1 hc).2
          linarith
      _ = _ := by
          rw [integral_add ((hsi k _).const_mul _) (integrable_const _), integral_const,
            probReal_univ, one_smul]
  calc _ ≤ ∫ c, (2 * (∑ k ∈ Finset.range J, D k c) ^ 2 + 2 * B ^ 2) ∂μ := by
        refine integral_mono_ae hR2i ((hSL2.integrable_sq.const_mul 2).add (integrable_const _)) ?_
        filter_upwards [hEae] with c hc; rw [he c]
        have h1 : (∑ k ∈ Finset.range J, E k c) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
        nlinarith [sq_nonneg ((∑ k ∈ Finset.range J, D k c) - ∑ k ∈ Finset.range J, E k c)]
    _ = 2 * ∫ c, (∑ k ∈ Finset.range J, D k c) ^ 2 ∂μ + 2 * B ^ 2 := by
        rw [integral_add (hSL2.integrable_sq.const_mul 2) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ _ := by
        have := hM.trans (Finset.sum_le_sum fun k _ => hjsq k); linarith

end ClockSum

/-! ### The experiment: measurability, the feeding terms and the count event -/

section Exp

variable (e : Experiment)

/-- `z ↦ μ(z)` is measurable. -/
private theorem cwk_mCloseMean (ν : Measure ℝ) [SFinite ν] (β : ℝ) :
    Measurable fun z : ℂ => closeMean ν β z := by
  unfold closeMean
  refine Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const) measurable_const ?_
  have h : Measurable fun q : ℂ × ℝ => closeGamma q.1 (closePhase β q.2) := by
    unfold closeGamma closePhase; fun_prop
  exact (StronglyMeasurable.integral_prod_right (ν := ν)
    (f := fun (z : ℂ) (y : ℝ) => closeGamma z (closePhase β y)) h.stronglyMeasurable).measurable

/-- The angular mean at site `i` is measurable in the sample and the shifts. -/
private theorem cwk_mCopyMean [SFinite e.shift] (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.copyMean p.1 A p.2 i := by
  unfold Experiment.copyMean
  split_ifs
  · refine (cwk_mCloseMean _ _).comp (measurable_const.add (measurable_const.mul ?_))
    simp only [Matrix.sub_apply]; exact (e.state_measurable A i i).sub measurable_const
  · exact measurable_const

/-- The entries of the state are measurable in a parameter that maps measurably to the sample
and the shifts. -/
private theorem cwk_mState {α : Type*} [MeasurableSpace α] (A : Finset (Fin e.m))
    {f : α → e.Sample × (Fin e.m → ℝ)} (hf : Measurable f) (i k : Site e.N) :
    Measurable fun a => e.state (f a).1 A (f a).2 i k :=
  (e.state_measurable A i k).comp hf

/-- `𝒥` is measurable in the sample and the shifts. -/
private theorem cwk_mFeed [SFinite e.shift] (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.feedJ p.1 A p.2 := by
  unfold Experiment.feedJ siteEnergy
  refine Finset.measurable_sum _ fun i _ => (measurable_const.mul
    (cwk_mCopyMean e A i).norm).mul ?_
  exact Finset.measurable_sum _ fun j _ =>
    (cwk_mW (cwk_mState e A measurable_id) i j).mul measurable_const

/-- A state function, jointly measurable in a parameter, the sample and the shifts for every
closed set, is measurable at node `k` of the grid jointly with the parameter. -/
private theorem cwk_grid_meas {n : ℕ} {β : Type*} [MeasurableSpace β]
    {H : β → e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hH : ∀ A, Measurable fun p : (β × e.Sample) × (Fin e.m → ℝ) => H p.1.1 p.1.2 A p.2) (k : ℕ) :
    Measurable fun p : β × e.GridΩ n => H p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) := by
  have h := cwk_node_meas (ι := Fin 1) (n := n) (β := β × e.Sample)
    (H := fun q A y => H q.1 q.2 A y) hH k
  exact h.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

/-- `‖μ_i‖ ≤ C` at every state with nonnegative strengths, from the bound of the angular mean
at the copy scale. -/
private theorem cwk_copyMean_le (hτ0 : 0 ≤ e.τ) {Cμ : ℝ} (hCμ : 0 ≤ Cμ)
    (hang : ∀ z : ℂ, ‖z‖ < 1 → ‖closeMean e.shift (copyBeta e.τ e.ncp) z‖ ≤ Cμ)
    {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) (i : Site e.N) : ‖e.copyMean w A y i‖ ≤ Cμ := by
  unfold Experiment.copyMean
  split_ifs with hn
  · set p := copyP e.τ (e.closed A) i
    have hβ0 : 0 ≤ copyBeta e.τ e.ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
    have hn1 : (1 : ℝ) ≤ openCount (e.closed A) i := Nat.one_le_cast.2 hn
    have hp0 : 0 ≤ p := div_nonneg hβ0 (by unfold copyT; positivity)
    have hp1 : p ≤ 1 := by
      change copyBeta e.τ e.ncp / copyT e.τ (e.closed A) i ≤ 1; unfold copyT
      rcases hβ0.eq_or_lt with h | h
      · rw [← h, zero_div]; exact zero_le_one
      · rw [div_le_one (by nlinarith)]; nlinarith
    have hS := entry_norm_bound_of_unitary (e.state_unitary hτ0 hτ1 hw A y).1 i i
    have hb : ‖1 + (p : ℂ) * (e.state w A y - 1) i i‖ ≤ 1 := by
      have e1 : 1 + (p : ℂ) * (e.state w A y - 1) i i =
          ((1 - p : ℝ) : ℂ) + (p : ℂ) * e.state w A y i i := by
        rw [Matrix.sub_apply, Matrix.one_apply_eq]; push_cast; ring
      rw [e1]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_nonneg hp0]
      nlinarith
    by_cases h1 : ‖1 + (p : ℂ) * (e.state w A y - 1) i i‖ = 1
    · simp only [closeMean, h1, ↓reduceIte, norm_zero]; exact hCμ
    · exact hang _ (lt_of_le_of_ne hb h1)
  · rw [norm_zero]; exact hCμ

end Exp

/-! ### Grid times, the box and the count event -/

section Grid

variable {n : ℕ}

/-- Node times are monotone. -/
private theorem cwk_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
  have h : ∀ i, clockTime g i = g.time ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
    intro i; unfold clockTime; split_ifs with hi
    · exact congrArg g.time (Fin.ext (min_eq_left hi).symm)
    · exact congrArg g.time (Fin.ext (min_eq_right (not_le.1 hi).le).symm)
  intro i j hij; rw [h, h]; exact g.strictMono.monotone (min_le_min hij le_rfl)

/-- `s_0 = 0`. -/
private theorem cwk_time_zero (g : GridNodes n) : clockTime g 0 = 0 := by
  simpa [clockTime] using g.time_zero

/-- `s_j ≥ 0`. -/
private theorem cwk_time_nonneg (g : GridNodes n) (j : ℕ) : 0 ≤ clockTime g j :=
  (cwk_time_zero g).symm.le.trans (cwk_time_mono g j.zero_le)

/-- `h_j ≥ 0`. -/
private theorem cwk_step_nonneg (g : GridNodes n) (j : ℕ) : 0 ≤ clockStep g j :=
  sub_nonneg.2 (cwk_time_mono g j.le_succ)

/-- `Σ_{k<j} h_k = s_j`. -/
private theorem cwk_step_sum (g : GridNodes n) (j : ℕ) :
    ∑ k ∈ Finset.range j, clockStep g k = clockTime g j := by
  have := Finset.sum_range_sub (clockTime g) j
  rw [cwk_time_zero, sub_zero] at this
  exact this

/-- `Σ_{k<j} h_k² ≤ s_j h₀` when every step before `j` is at most `h₀`. -/
private theorem cwk_step_sq_sum (g : GridNodes n) {j : ℕ} {h₀ : ℝ}
    (hh : ∀ k < j, clockStep g k ≤ h₀)
    : ∑ k ∈ Finset.range j, clockStep g k ^ 2 ≤ clockTime g j * h₀ := by
  rw [← cwk_step_sum g j, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (hh k (Finset.mem_range.1 hk)) (cwk_step_nonneg g k)

end Grid

/-- The box `[0, N)²` has finite measure. -/
private theorem cwk_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

/-- The box `[0, N)²` has area `N²`. -/
private theorem cwk_box_vol (N : ℕ) : volume.real (torusBox N) = (N : ℝ) ^ 2 := by
  rw [torusBox, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    sub_zero, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.toReal_ofReal (by positivity)]
  ring

section Count

variable (e : Experiment)

/-- There are `n_cp` labels at each site. -/
private theorem cwk_labs_card (x : Site e.N) : (entropyLink_Labs e x).card = e.ncp := by
  simp [entropyLink_Labs]

/-- `n_x` is the number of labels at `x` outside the clock set. -/
private theorem cwk_openCount_eq (A : Finset (Fin e.m)) (x : Site e.N) :
    openCount (e.closed A) x = (entropyLink_Labs e x \ A).card := by
  unfold openCount
  have : entropyLink_Labs e x \ A =
      (Finset.univ.filter fun k : Fin e.ncp => (x, k) ∉ e.closed A).map
      ⟨fun k : Fin e.ncp => e.lab (x, k), fun k k' h => by
        have := e.lab.injective h
        simpa using this⟩ := by
    ext a
    simp only [entropyLink_Labs, Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_filter, Experiment.closed]
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      exact ⟨k, fun ⟨a', ha', he⟩ => hk (by rw [← e.lab.apply_symm_apply a', he] at ha'; exact ha'),
        rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, fun h => hk ⟨_, h, e.lab.symm_apply_apply _⟩⟩
  rw [this, Finset.card_map]

/-- The count event is measurable. -/
private theorem cwk_good_meas {n : ℕ} (T : ℝ) : MeasurableSet (entropyLink_Good e (n := n) T) := by
  have h : entropyLink_Good e (n := n) T = ⋂ x : Site e.N,
      ⋃ A ∈ (Finset.univ.filter fun A : Finset (Fin e.m) =>
      (e.ncp : ℝ) * Real.exp (-T) / 2 < ((entropyLink_Labs e x \ A).card : ℝ)),
      {c : ClockSpace (Fin 1) n e.m | clockRung c n = A} := by
    ext c
    simp [entropyLink_Good]
  rw [h]
  exact MeasurableSet.iInter fun x => Finset.measurableSet_biUnion _ fun A _ => cwk_rung_meas n A

/-- Every site keeps more than `n_cp e^{−T}/2` open copies at every node `k ≤ n` of the count
event. -/
private theorem cwk_good_count {n : ℕ} {T : ℝ} {c : ClockSpace (Fin 1) n e.m}
    (hc : c ∈ entropyLink_Good e T) {k : ℕ} (hk : k ≤ n) (x : Site e.N) :
    (e.ncp : ℝ) * Real.exp (-T) / 2 < openCount (e.closed (clockRung c k)) x := by
  rw [cwk_openCount_eq]
  refine (hc x).trans_le ?_
  exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff le_rfl (clockRung_mono c hk))

/-- `P(Gᶜ) ≤ V e^{−n_cp e^{−T}/8}` at a grid ending at `T`. -/
private theorem cwk_good_compl {n : ℕ} (g : GridNodes n) (hν : IsProbabilityMeasure e.shift) {T : ℝ}
    (hT : clockTime g n = T) : (clockMeasure (ι := Fin 1) g fun _ => e.shift).real
    (entropyLink_Good e T)ᶜ ≤ (e.N : ℝ) ^ 2 * Real.exp (-((e.ncp : ℝ) * Real.exp (-T) / 8)) := by
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have hsub : (entropyLink_Good e (n := n) T)ᶜ ⊆ ⋃ x : Site e.N,
      {c : ClockSpace (Fin 1) n e.m | ((entropyLink_Labs e x \ clockRung c n).card : ℝ) ≤
        (entropyLink_Labs e x).card * Real.exp (-clockTime g n) / 2} := by
    intro c hc
    simp only [entropyLink_Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hc
    obtain ⟨x, hx⟩ := hc
    exact Set.mem_iUnion.2 ⟨x, by rw [Set.mem_ofPred_eq, cwk_labs_card, hT]; exact hx⟩
  rw [measureReal_def]
  have h1 := measure_mono (μ := clockMeasure (ι := Fin 1) g fun _ => e.shift) hsub
  have h2 := measure_iUnion_fintype_le (clockMeasure (ι := Fin 1) g fun _ => e.shift)
    fun x : Site e.N => {c : ClockSpace (Fin 1) n e.m |
        ((entropyLink_Labs e x \ clockRung c n).card : ℝ) ≤
        (entropyLink_Labs e x).card * Real.exp (-clockTime g n) / 2}
  have h3 : ∀ x : Site e.N, (clockMeasure (ι := Fin 1) g fun _ => e.shift)
      {c : ClockSpace (Fin 1) n e.m | ((entropyLink_Labs e x \ clockRung c n).card : ℝ) ≤
        (entropyLink_Labs e x).card * Real.exp (-clockTime g n) / 2} ≤
      ENNReal.ofReal (Real.exp (-((e.ncp : ℝ) * Real.exp (-T) / 8))) := fun x => by
    have := clock_count_tail (ι := Fin 1) g (fun _ => e.shift) (entropyLink_Labs e x) n
    simp only [cwk_labs_card, hT] at this ⊢
    exact this
  have h4 := (h1.trans h2).trans (Finset.sum_le_sum fun x _ => h3 x)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
  have h5 : ((Fintype.card (Site e.N) : ENNReal) *
      ENNReal.ofReal (Real.exp (-((e.ncp : ℝ) * Real.exp (-T) / 8)))) =
      ENNReal.ofReal ((e.N : ℝ) ^ 2 * Real.exp (-((e.ncp : ℝ) * Real.exp (-T) / 8))) := by
    rw [ENNReal.ofReal_mul (by positivity), ← cwk_card (N := e.N), ENNReal.ofReal_natCast]
  rw [h5] at h4
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h4


end Count

/-! ### Integration on the centre box and the grid sample -/

section Integ

/-- The clock law is a probability measure. -/
private theorem cwk_clock_prob (e : Experiment) (hν : IsProbabilityMeasure e.shift) {n : ℕ}
    (gr : GridNodes n) : IsProbabilityMeasure (entropyLink_Clock e hν gr) := by
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  exact clockMeasure_isProb (ι := Fin 1) gr fun _ => e.shift

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {n : ℕ} (gr : GridNodes n)

/-- The grid law is the product of the exposed law and the clock law. -/
private theorem cwk_gridLaw_eq : e.gridLaw hν gr = e.law.prod (entropyLink_Clock e hν gr) := rfl

/-- The exposed law is finite. -/
private theorem cwk_law_fin (hmass : e.law Set.univ ≤ 1) : IsFiniteMeasure e.law :=
  ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩

/-- The exposed law is s-finite. -/
private theorem cwk_law_sfin (hmass : e.law Set.univ ≤ 1) : SFinite e.law := by
  have := cwk_law_fin e hmass; have : SigmaFinite e.law := IsFiniteMeasure.toSigmaFinite _
  exact instSFiniteOfSigmaFinite

/-- The exposed law has mass at most one. -/
private theorem cwk_law_real (hmass : e.law Set.univ ≤ 1) : e.law.real Set.univ ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass)

/-- The grid law is finite. -/
private theorem cwk_grid_fin (hmass : e.law Set.univ ≤ 1) : IsFiniteMeasure (e.gridLaw hν gr) := by
  have := cwk_law_fin e hmass; have := cwk_clock_prob e hν gr; rw [cwk_gridLaw_eq]; infer_instance

/-- The grid law is s-finite. -/
private theorem cwk_grid_sfin (hmass : e.law Set.univ ≤ 1) : SFinite (e.gridLaw hν gr) := by
  have := cwk_grid_fin e hν gr hmass
  have : SigmaFinite (e.gridLaw hν gr) := IsFiniteMeasure.toSigmaFinite _
  exact instSFiniteOfSigmaFinite

/-- The joint law is finite. -/
private theorem cwk_μ_fin (hmass : e.law Set.univ ≤ 1) :
    IsFiniteMeasure (entropyLink_Joint e hν gr) := by
  have := cwk_grid_fin e hν gr hmass
  have := cwk_grid_sfin e hν gr hmass
  have := cwk_box_finite e.N
  infer_instance

/-- The grid law has mass at most one. -/
private theorem cwk_grid_real (hmass : e.law Set.univ ≤ 1) :
    (e.gridLaw hν gr).real Set.univ ≤ 1 := by
  have := cwk_clock_prob e hν gr
  rw [cwk_gridLaw_eq, ← Set.univ_prod_univ, measureReal_prod_prod,
    probReal_univ (μ := entropyLink_Clock e hν gr), mul_one]
  exact cwk_law_real e hmass

/-- The joint law has mass at most `N²`. -/
private theorem cwk_μ_real (hmass : e.law Set.univ ≤ 1) :
    (entropyLink_Joint e hν gr).real Set.univ ≤ (e.N : ℝ) ^ 2 := by
  have := cwk_grid_fin e hν gr hmass
  have := cwk_grid_sfin e hν gr hmass
  rw [← Set.univ_prod_univ, measureReal_prod_prod, measureReal_restrict_apply_univ, cwk_box_vol]
  have h := cwk_grid_real e hν gr hmass
  have h0 : 0 ≤ (e.gridLaw hν gr).real Set.univ := measureReal_nonneg
  nlinarith [sq_nonneg (e.N : ℝ)]

/-- Exposed strengths are nonnegative almost surely. -/
private theorem cwk_ae_law : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := by
  filter_upwards [e.law_marks] with w hw x; rcases hw x with h | h <;> rw [h]; unfold markProb
  exact (Real.exp_pos _).le

/-- Strengths are nonnegative almost surely on the grid. -/
private theorem cwk_ae_grid : ∀ᵐ ω ∂e.gridLaw hν gr, ∀ x, 0 ≤ ω.1.2 x := by
  have := cwk_clock_prob e hν gr; rw [cwk_gridLaw_eq]
  exact Measure.quasiMeasurePreserving_fst.ae (cwk_ae_law e)

/-- Strengths are nonnegative almost surely on the joint law. -/
private theorem cwk_ae_μ (hmass : e.law Set.univ ≤ 1) :
    ∀ᵐ p ∂entropyLink_Joint e hν gr, ∀ x, 0 ≤ p.2.1.2 x := by
  have := cwk_grid_fin e hν gr hmass
  have := cwk_grid_sfin e hν gr hmass
  exact Measure.quasiMeasurePreserving_snd.ae (cwk_ae_grid e hν gr)

/-- A measurable function bounded at nonnegative strengths is integrable on the grid law. -/
private theorem cwk_intG (hmass : e.law Set.univ ≤ 1) {f : e.GridΩ n → ℝ} (hf : Measurable f)
    {B : ℝ}
    (hb : ∀ ω : e.GridΩ n, (∀ x, 0 ≤ ω.1.2 x) → |f ω| ≤ B) : Integrable f (e.gridLaw hν gr) := by
  have := cwk_grid_fin e hν gr hmass
  have := cwk_grid_sfin e hν gr hmass
  refine Integrable.of_bound hf.aestronglyMeasurable B ?_
  filter_upwards [cwk_ae_grid e hν gr] with ω hω
  rw [Real.norm_eq_abs]; exact hb ω hω

/-- A measurable function bounded at nonnegative strengths is integrable on the joint law. -/
private theorem cwk_intP (hmass : e.law Set.univ ≤ 1) {f : (ℝ × ℝ) × e.GridΩ n → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ p : (ℝ × ℝ) × e.GridΩ n, (∀ x, 0 ≤ p.2.1.2 x) → |f p| ≤ B) :
    Integrable f (entropyLink_Joint e hν gr) := by
  have := cwk_μ_fin e hν gr hmass
  refine Integrable.of_bound hf.aestronglyMeasurable B ?_
  filter_upwards [cwk_ae_μ e hν gr hmass] with p hp
  rw [Real.norm_eq_abs]; exact hb p hp

/-- Comparison of joint integrals through the centre integrals at each grid sample. -/
private theorem cwk_mono_y (hmass : e.law Set.univ ≤ 1) {f g : (ℝ × ℝ) × e.GridΩ n → ℝ}
    (hf : Integrable f (entropyLink_Joint e hν gr)) (hg : Integrable g (entropyLink_Joint e hν gr))
    (h : ∀ ω : e.GridΩ n, (∀ x, 0 ≤ ω.1.2 x) → Integrable (fun y => f (y, ω))
    (volume.restrict (torusBox e.N)) → Integrable (fun y => g (y, ω))
    (volume.restrict (torusBox e.N)) → ∫ y in torusBox e.N, f (y, ω) ≤ ∫ y in torusBox e.N, g
    (y, ω)) : ∫ p, f p ∂entropyLink_Joint e hν gr ≤ ∫ p, g p ∂entropyLink_Joint e hν gr := by
  have := cwk_grid_fin e hν gr hmass
  have := cwk_grid_sfin e hν gr hmass
  have := cwk_box_finite e.N
  rw [integral_prod_symm f hf, integral_prod_symm g hg]
  refine integral_mono_ae hf.integral_prod_right hg.integral_prod_right ?_
  filter_upwards [cwk_ae_grid e hν gr, hf.prod_left_ae, hg.prod_left_ae] with ω hω h1 h2
  exact h ω hω h1 h2

/-- Comparison of joint integrals through the clock integrals at each centre and sample. -/
private theorem cwk_mono_c (hmass : e.law Set.univ ≤ 1) {f g : (ℝ × ℝ) × e.GridΩ n → ℝ}
    (hf : Integrable f (entropyLink_Joint e hν gr)) (hg : Integrable g (entropyLink_Joint e hν gr))
    (h : ∀ (y : ℝ × ℝ) (w : e.Sample), (∀ x, 0 ≤ w.2 x) → Integrable (fun ω => f (y, ω))
    (e.gridLaw hν gr) → Integrable (fun ω => g (y, ω)) (e.gridLaw hν gr) → ∫ c, f (y, (w, c))
    ∂entropyLink_Clock e hν gr ≤ ∫ c, g (y, (w, c)) ∂entropyLink_Clock e hν gr) : ∫ p, f p
    ∂entropyLink_Joint e hν gr ≤ ∫ p, g p ∂entropyLink_Joint e hν gr := by
  have := cwk_grid_fin e hν gr hmass
  have := cwk_grid_sfin e hν gr hmass
  have := cwk_box_finite e.N
  have := cwk_law_fin e hmass
  have := cwk_clock_prob e hν gr
  rw [integral_prod f hf, integral_prod g hg]
  refine integral_mono_ae hf.integral_prod_left hg.integral_prod_left ?_
  filter_upwards [hf.prod_right_ae, hg.prod_right_ae] with y hfy hgy
  rw [cwk_gridLaw_eq] at hfy hgy ⊢
  rw [integral_prod _ hfy, integral_prod _ hgy]
  refine integral_mono_ae hfy.integral_prod_left hgy.integral_prod_left ?_
  filter_upwards [cwk_ae_law e] with w hw
  exact h y w hw (by rw [cwk_gridLaw_eq]; exact hfy) (by rw [cwk_gridLaw_eq]; exact hgy)

/-- The joint integral of a function of the grid sample alone. -/
private theorem cwk_int_snd (hmass : e.law Set.univ ≤ 1) (f : e.GridΩ n → ℝ) :
    ∫ p, f p.2 ∂entropyLink_Joint e hν gr = (e.N : ℝ) ^ 2 * ∫ ω, f ω ∂e.gridLaw hν gr := by
  have := cwk_grid_sfin e hν gr hmass
  rw [integral_fun_snd, measureReal_restrict_apply_univ, cwk_box_vol, smul_eq_mul]

/-- The grid integral of a function of the exposed sample alone. -/
private theorem cwk_int_fst (hmass : e.law Set.univ ≤ 1) (f : e.Sample → ℝ) :
    ∫ ω, f ω.1 ∂e.gridLaw hν gr = ∫ w, f w ∂e.law := by
  have := cwk_law_sfin e hmass
  have := cwk_clock_prob e hν gr
  rw [cwk_gridLaw_eq, integral_fun_fst, probReal_univ, one_smul]

/-- The centre average as a joint integral. -/
private theorem cwk_cAvg_eq (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ n))
    (H : ℝ × ℝ → e.GridΩ n → ℝ) (hi : Integrable
    (fun p : (ℝ × ℝ) × e.GridΩ n => (𝒜 p.1).indicator (H p.1) p.2) (entropyLink_Joint e hν gr)) :
    e.cAvg hν gr 𝒜 H = ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, (𝒜 p.1).indicator (H p.1) p.2 ∂entropyLink_Joint e
    hν gr := by
  have := cwk_grid_sfin e hν gr hmass
  unfold Experiment.cAvg
  rw [integral_prod _ hi]

end Integ

section Joint

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- A state function at node `k` is measurable on the grid sample. -/
private theorem cwk_gmeas {H : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hH : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => H p.1 A p.2) (k : ℕ) :
    Measurable fun ω : e.GridΩ ng => H ω.1 (clockRung ω.2 k) (clockY ω.2 k) := by
  have h := cwk_grid_meas e (n := ng) (β := Unit) (H := fun _ w A y => H w A y)
    (fun A => (hH A).comp (measurable_fst.snd.prodMk measurable_snd)) k
  exact h.comp ((measurable_const (a := ())).prodMk measurable_id)

/-- A bounded state function at node `k` is integrable on the grid law. -/
private theorem cwk_gint (hmass : e.law Set.univ ≤ 1)
    {H : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hH : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => H p.1 A p.2) {B : ℝ}
    (hB : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |H w A y| ≤ B) (k : ℕ) : Integrable
    (fun ω : e.GridΩ ng => H ω.1 (clockRung ω.2 k) (clockY ω.2 k)) (e.gridLaw hν gr) :=
  cwk_intG e hν gr hmass (cwk_gmeas e hH k) fun ω hω => hB ω.1 hω _ _

/-- The transport energy at node `k` is integrable on the grid law. -/
private theorem cwk_dint (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (k : ℕ) :
    Integrable (fun ω : e.GridΩ ng => transEnergy (e.nodeS ω k)) (e.gridLaw hν gr) :=
  cwk_gint e hν gr hmass (H := fun w A y => transEnergy (e.state w A y))
    (fun A => cwk_mTrans (cwk_mState e A (f := fun p : e.Sample × (Fin e.m → ℝ) => p)
      measurable_id)) (B := 4 * (e.N : ℝ) ^ 6) (fun w hw A y => by
        rw [abs_of_nonneg (cwk_transEnergy_nonneg _)]
        exact cwk_transEnergy_le (e.state_unitary hτ0 hτ1 hw A y).1) k

/-- `𝒥` at node `k` is integrable on the grid law when `0 ≤ 𝒥 ≤ C_a d`. -/
private theorem cwk_Jint (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {Ca : ℝ}
    (hJb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, 0 ≤ e.feedJ w A y ∧ e.feedJ w A y ≤ Ca *
    transEnergy (e.state w A y)) (k : ℕ) : Integrable
    (fun ω : e.GridΩ ng => e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k)) (e.gridLaw hν gr) := by
  have := hν
  refine cwk_gint e hν gr hmass (H := fun w A y => e.feedJ w A y) (fun A => cwk_mFeed e A)
    (B := |Ca| * (4 * (e.N : ℝ) ^ 6)) (fun w hw A y => ?_) k
  have h := hJb w hw A y
  rw [abs_of_nonneg h.1]
  exact h.2.trans (mul_le_mul (le_abs_self Ca)
    (cwk_transEnergy_le (e.state_unitary hτ0 hτ1 hw A y).1) (cwk_transEnergy_nonneg _)
    (abs_nonneg _))

/-- `0 ≤ 𝖤(1 − 1_G) ≤ V e^{−n_cp e^{−T}/8}` at a grid ending at `T`. -/
private theorem cwk_bad (hmass : e.law Set.univ ≤ 1) {T : ℝ} (hT : clockTime gr ng = T) : 0 ≤ ∫ ω,
    (1 - (entropyLink_Good e (n := ng) T).indicator (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2)
    ∂e.gridLaw hν gr ∧ ∫ ω, (1 - (entropyLink_Good e (n := ng) T).indicator
    (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) ∂e.gridLaw hν gr ≤ (e.N : ℝ) ^ 2 * Real.exp
    (-((e.ncp : ℝ) * Real.exp (-T) / 8)) := by
  have := cwk_law_sfin e hmass
  have := cwk_clock_prob e hν gr
  have h1 : (fun ω : e.GridΩ ng => 1 - (entropyLink_Good e (n := ng) T).indicator
      (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) =
      fun ω => (entropyLink_Good e (n := ng) T)ᶜ.indicator
        (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2 := by
    funext ω
    by_cases h : ω.2 ∈ entropyLink_Good e (n := ng) T
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.2 h)]
      simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h)]
      simp
  rw [h1, cwk_gridLaw_eq, integral_fun_snd, integral_indicator_one ((cwk_good_meas e T).compl),
    smul_eq_mul]
  have h2 := cwk_good_compl e gr hν hT
  have h3 := cwk_law_real e hmass
  have h4 : 0 ≤ e.law.real Set.univ := measureReal_nonneg
  have h5 : 0 ≤ (entropyLink_Clock e hν gr).real (entropyLink_Good e (n := ng) T)ᶜ :=
    measureReal_nonneg
  refine ⟨mul_nonneg h4 h5, ?_⟩
  calc _ ≤ 1 * (entropyLink_Clock e hν gr).real (entropyLink_Good e (n := ng) T)ᶜ :=
        mul_le_mul_of_nonneg_right h3 h5
    _ ≤ _ := by rw [one_mul]; exact h2

/-- The entries of the state are measurable in the centre, the sample and the shifts. -/
private theorem cwk_stm (A : Finset (Fin e.m)) (i k : Site e.N) :
    Measurable fun q : ((ℝ × ℝ) × e.Sample) × (Fin e.m → ℝ) => e.state q.1.2 A q.2 i k :=
  cwk_mState e A (f := fun q : ((ℝ × ℝ) × e.Sample) × (Fin e.m → ℝ) => (q.1.2, q.2))
    (measurable_fst.snd.prodMk measurable_snd) i k

/-- `1 − 1_G` is integrable on the grid law. -/
private theorem cwk_bint (hmass : e.law Set.univ ≤ 1) (T : ℝ) :
    Integrable (fun ω : e.GridΩ ng => 1 - (entropyLink_Good e (n := ng) T).indicator
      (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) (e.gridLaw hν gr) := by
  refine cwk_intG e hν gr hmass (measurable_const.sub
    ((measurable_const.indicator (cwk_good_meas e T)).comp measurable_snd)) (B := 1)
    fun ω _ => ?_
  by_cases h : ω.2 ∈ entropyLink_Good e (n := ng) T
  · rw [Set.indicator_of_mem h]; simp
  · rw [Set.indicator_of_notMem h]; simp

end Joint

section Final

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- `m = V n_cp`. -/
private theorem cwk_m_eq : (e.m : ℝ) = (e.N : ℝ) ^ 2 * e.ncp := by
  change ((Fintype.card (Site e.N × Fin e.ncp) : ℕ) : ℝ) = _
  rw [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [cwk_card]

/-- For a state function `0 ≤ H ≤ VB`: `0 ≤ Σ_k h_k V⁻¹𝖤H_k ≤ B s_j`, `0 ≤ ∫₀^{s_j} V⁻¹𝖤H`,
and the two differ by at most `2 n_cp V B s_j h₀`. -/
private theorem cwk_bridge (hmass : e.law Set.univ ≤ 1)
    {H : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hH : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => H p.1 A p.2) {B h₀ : ℝ}
    (h0 : ∀ w A y, 0 ≤ H w A y)
    (hB : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, H w A y ≤ (e.N : ℝ) ^ 2 * B) {j : ℕ}
    (hj : j ≤ ng) (hh : ∀ k < j, clockStep gr k ≤ h₀) :
    0 ≤ ∑ k ∈ Finset.range j, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
      ∫ ω, H ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr) ∧
    ∑ k ∈ Finset.range j, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
      ∫ ω, H ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr) ≤ B * clockTime gr j ∧
    0 ≤ ∫ s in (0 : ℝ)..clockTime gr j, ((e.N : ℝ) ^ 2)⁻¹ * e.mean H s ∧
    |(∑ k ∈ Finset.range j, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
      ∫ ω, H ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr)) -
      ∫ s in (0 : ℝ)..clockTime gr j, ((e.N : ℝ) ^ 2)⁻¹ * e.mean H s| ≤
      2 * e.ncp * (e.N : ℝ) ^ 2 * B * clockTime gr j * h₀ := by
  have := cwk_grid_fin e hν gr hmass
  have hV : 0 ≤ ((e.N : ℝ) ^ 2)⁻¹ := by positivity
  have hN : (0 : ℝ) < (e.N : ℝ) ^ 2 :=
    pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) 2
  have hB0 : 0 ≤ (e.N : ℝ) ^ 2 * B := (h0 (0, 0) ∅ 0).trans (hB (0, 0) (fun _ => le_rfl) ∅ 0)
  have hGb : ∀ᵐ w ∂e.law, ∀ A y, |H w A y| ≤ (e.N : ℝ) ^ 2 * B := by
    filter_upwards [cwk_ae_law e] with w hw A y; rw [abs_of_nonneg (h0 w A y)]; exact hB w hw A y
  have hI : ∀ k, 0 ≤ ∫ ω, H ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr ∧
      ∫ ω, H ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr ≤ (e.N : ℝ) ^ 2 * B :=
    fun k => by
    refine ⟨integral_nonneg fun ω => h0 _ _ _, ?_⟩
    refine (integral_mono_ae (cwk_gint e hν gr hmass hH (fun w hw A y => by
      rw [abs_of_nonneg (h0 w A y)]; exact hB w hw A y) k)
      (integrable_const ((e.N : ℝ) ^ 2 * B)) ?_).trans ?_
    · filter_upwards [cwk_ae_grid e hν gr] with ω hω using hB _ hω _ _
    · rw [integral_const, smul_eq_mul]
      exact mul_le_of_le_one_left hB0 (cwk_grid_real e hν gr hmass)
  have hS := fun k => mul_nonneg (cwk_step_nonneg gr k) (mul_nonneg hV (hI k).1)
  refine ⟨Finset.sum_nonneg fun k _ => hS k, ?_, ?_, ?_⟩
  · rw [← cwk_step_sum gr j, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_; rw [mul_comm B]
    refine mul_le_mul_of_nonneg_left ?_ (cwk_step_nonneg gr k)
    rw [inv_mul_le_iff₀ hN]; exact (hI k).2
  · refine intervalIntegral.integral_nonneg (cwk_time_nonneg gr j) fun s hs => mul_nonneg hV
      (integral_nonneg fun w => Finset.sum_nonneg fun A _ => mul_nonneg ?_
        (integral_nonneg fun y => h0 _ _ _))
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.1])
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (Real.exp_pos _).le _)
  · have := hν
    have hr := e.riemann_mean hmass gr hH hGb hB0 j hj hh
    have hn := fun k => e.node_mean hmass hν gr hH hGb k
    simp only [hn, intervalIntegral.integral_const_mul]
    rw [show (∑ k ∈ Finset.range j, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
        e.mean H (clockTime gr k))) - ((e.N : ℝ) ^ 2)⁻¹ * ∫ s in (0 : ℝ)..clockTime gr j,
        e.mean H s = ((e.N : ℝ) ^ 2)⁻¹ * ((∑ k ∈ Finset.range j, clockStep gr k *
        e.mean H (clockTime gr k)) - ∫ s in (0 : ℝ)..clockTime gr j, e.mean H s) by
      rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring,
      abs_mul, abs_of_nonneg hV]
    refine (mul_le_mul_of_nonneg_left hr hV).trans_eq ?_; rw [cwk_m_eq]; field_simp

end Final

/-! ### The kernels `λ_R`, `P_n`, `G_{n,y}` and the sphere test -/

section Kernel

private theorem cwk_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem cwk_box_sub (N : ℕ) :
    torusBox N ⊆ Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ) :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

private theorem cwk_cpt (N : ℕ) : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
  isCompact_Icc.prod isCompact_Icc

private theorem cwk_box_fin (N : ℕ) : volume (torusBox N) < ⊤ :=
  lt_of_le_of_lt (measure_mono (cwk_box_sub N)) (cwk_cpt N).measure_lt_top

private theorem cwk_intOn_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (hA : μ A < ⊤) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    IntegrableOn f A μ := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

/-- A bounded measurable function times a continuous one is integrable on the box. -/
private theorem cwk_int1 (N : ℕ) {ψ u : ℝ × ℝ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hu : Continuous u) :
    IntegrableOn (fun x => ψ x * u x) (torusBox N) :=
  IntegrableOn.mul_continuousOn_of_subset (cwk_intOn_bdd (cwk_box_fin N) hψ hB) hu.continuousOn
    (cwk_box_meas N) (cwk_cpt N) (cwk_box_sub N)

private theorem cwk_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hF : IntegrableOn (Function.uncurry F) (torusBox N ×ˢ torusBox N)) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hF

private theorem cwk_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)

private theorem cwk_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have := cwk_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / s ^ 2 := by positivity
  positivity

private theorem cwk_lam_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => sphereLam N s (f x) (g x) := by
  have h := (cwk_lam_cont N hs).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem cwk_param (N : ℕ) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → ℝ × ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y in torusBox N, f x y := by
  have hae : torusBox N =ᵐ[volume] (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) := by
    rw [torusBox, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc
  have h : (fun x => ∫ y in torusBox N, f x y) =
      fun x => ∫ y in Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ), f x y := by
    funext x
    exact setIntegral_congr_set hae
  rw [h]
  exact continuous_parametric_integral_of_continuous hf (cwk_cpt N)

private theorem cwk_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact cwk_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine cwk_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 :=
      cwk_lam_cont' N (by positivity) (X := ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        (f := fun q => q.1.1) (g := fun q => q.2) (by fun_prop) (by fun_prop)
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have hq : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2) := by fun_prop
      have := ih.comp hq
      simpa only [Function.comp_def] using this
    exact h1.mul h2

private theorem cwk_kerP_cont1 (N n : ℕ) (x : ℝ × ℝ) : Continuous fun z => kerP N n z x :=
  (cwk_kerP_cont N n).comp (continuous_id.prodMk continuous_const)

private theorem cwk_kerP_nonneg (N : ℕ) [NeZero N] (n : ℕ) (x z : ℝ × ℝ) :
    0 ≤ kerP N n x z := by
  induction n generalizing x z with
  | zero => exact (sphereLam_pos N one_pos x z).le
  | succ n ih =>
    change 0 ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
    exact setIntegral_nonneg (cwk_box_meas N) fun y _ =>
      mul_nonneg (sphereLam_pos N (by positivity) x y).le (ih y z)

/-- `P_n` has mass one in its first variable. -/
private theorem cwk_kerP_left (N : ℕ) [NeZero N] (n : ℕ) (z : ℝ × ℝ) :
    ∫ x in torusBox N, kerP N n x z = 1 := by
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [cwk_swap N (F := fun x y => sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)]
    · simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
      exact ih z
    · have hc : Continuous (Function.uncurry fun x y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z) :=
        (cwk_lam_cont N hR).mul ((cwk_kerP_cont1 N n z).comp continuous_snd)
      exact (hc.continuousOn.integrableOn_compact ((cwk_cpt N).prod (cwk_cpt N))).mono_set
        (Set.prod_mono (cwk_box_sub N) (cwk_box_sub N))


variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
private theorem cwk_g_abs (hg : TorusDensity N C₀ L g) (x : ℝ × ℝ) : |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

omit [NeZero N] in
private theorem cwk_G_meas (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g p.1 p.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    have hF : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        g (q.1.1 - q.2) * kerP N n q.2 q.1.2 :=
      (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
        ((cwk_kerP_cont N n).measurable.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `0 ≤ G_{n,y}(x) ≤ ‖g‖_∞`. -/
private theorem cwk_G_bound (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    0 ≤ gKer N n g y x ∧ gKer N n g y x ≤ C₀ / L ^ 2 := by
  cases n with
  | zero => exact ⟨hg.nonneg _, hg.le _⟩
  | succ n =>
    change 0 ≤ ∫ z in torusBox N, g (y - z) * kerP N n z x ∧
      ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
    refine ⟨setIntegral_nonneg (cwk_box_meas N) fun z _ =>
      mul_nonneg (hg.nonneg _) (cwk_kerP_nonneg N n z x), ?_⟩
    have hPi : IntegrableOn (fun z => kerP N n z x) (torusBox N) :=
      ((cwk_kerP_cont1 N n x).continuousOn.integrableOn_compact (cwk_cpt N)).mono_set
        (cwk_box_sub N)
    calc ∫ z in torusBox N, g (y - z) * kerP N n z x
        ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
          refine setIntegral_mono_on (cwk_int1 N (hg.meas.comp
            (measurable_const.sub measurable_id)) (fun z => cwk_g_abs hg _)
            (cwk_kerP_cont1 N n x)) (Integrable.const_mul hPi _) (cwk_box_meas N) fun z _ =>
            mul_le_mul_of_nonneg_right (hg.le _) (cwk_kerP_nonneg N n z x)
      _ = C₀ / L ^ 2 := by rw [integral_const_mul, cwk_kerP_left, mul_one]

private theorem cwk_G_abs (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    |gKer N n g y x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (cwk_G_bound hg n y x).1]; exact (cwk_G_bound hg n y x).2

private theorem cwk_G_int (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) : IntegrableOn (fun x => gKer N n g y x * u x) (torusBox N) :=
  cwk_int1 N (ψ := fun x => gKer N n g y x)
    ((cwk_G_meas hg n).comp (measurable_const.prodMk measurable_id))
    (fun x => cwk_G_abs hg n y x) hu

private theorem cwk_test_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := cwk_chordVec_cont N
  have h2 : Continuous fun x => fun k : Fin 5 =>
      if h : (k : ℕ) < 4 then 2 * (WithLp.ofLp (R⁻¹ • (siteVec N i - chordVec N x))) ⟨k, h⟩
      else 1 - ‖R⁻¹ • (siteVec N i - chordVec N x)‖ ^ 2 := by
    refine continuous_pi fun k => ?_
    by_cases hk : (k : ℕ) < 4
    · simp only [hk, dite_true]
      fun_prop
    · simp only [hk, dite_false]
      fun_prop
  have h1 : Continuous fun x =>
      sphereC N R / (1 + ‖R⁻¹ • (siteVec N i - chordVec N x)‖ ^ 2) :=
    continuous_const.div (by fun_prop) fun x => by positivity
  exact h1.smul ((PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp h2)

end Kernel

/-- `g = λ_{L₀} ∗ π` of §43.3.1 is a torus density with `‖g‖_∞ ≤ 64 L₀⁻²` for `0 < L₀ ≤ N`. -/
private theorem cwk_clipG_density (N : ℕ) [NeZero N] {L₀ : ℝ} (hL : 0 < L₀) (hLN : L₀ ≤ N)
    {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] : TorusDensity N 64 L₀ (clipG N L₀ π) := by
  have hd := stageG_density N hL hLN
  have hbd : ∀ z, ‖stageG N L₀ z‖ ≤ 64 / L₀ ^ 2 := fun z => by
    rw [Real.norm_of_nonneg (hd.nonneg z)]; exact hd.le z
  have hmz : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => stageG N L₀ (p.1 - p.2) :=
    hd.meas.comp (measurable_fst.sub measurable_snd)
  have hint : ∀ z, Integrable (fun a => stageG N L₀ (z - a)) π := fun z =>
    Integrable.of_bound (hd.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (64 / L₀ ^ 2) (ae_of_all _ fun a => hbd _)
  refine ⟨?_, fun z => ?_, fun z => ?_, fun z => ?_, ?_⟩
  · unfold clipG
    exact (hmz.stronglyMeasurable.integral_prod_right' (ν := π)).measurable
  · exact integral_nonneg fun a => hd.nonneg _
  · unfold clipG
    calc ∫ a, stageG N L₀ (z - a) ∂π ≤ ∫ _a, 64 / L₀ ^ 2 ∂π :=
          integral_mono (hint z) (integrable_const _) fun a => hd.le _
      _ = 64 / L₀ ^ 2 := by simp
  · unfold clipG
    constructor
    · refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only
      rw [show z + ((N : ℝ), 0) - a = z - a + ((N : ℝ), 0) by abel]
      exact (hd.periodic _).1
    · refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only
      rw [show z + (0, (N : ℝ)) - a = z - a + (0, (N : ℝ)) by abel]
      exact (hd.periodic _).2
  · unfold clipG
    have := cwk_box_finite N
    have hI : Integrable (Function.uncurry fun z a => stageG N L₀ (z - a))
        ((volume.restrict (torusBox N)).prod π) :=
      Integrable.of_bound hmz.aestronglyMeasurable (64 / L₀ ^ 2)
        (ae_of_all _ fun p => hbd _)
    rw [integral_integral_swap hI]
    simp_rw [← sphereLam_eq_stageG]
    simp [sphereLam_integral N hL]

/-- The centre kernel `G` of (43.29) is a spread kernel at scale `2^m` with constant `15`. -/
private theorem cwk_spread {N m : ℕ} [NeZero N] {L₀ : ℝ} {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] (hmL : (2 : ℝ) ^ m ≤ L₀) (hLN : L₀ ≤ N) :
    IsSpreadKernel N 15 (2 ^ m) fun y i => gKer N (m + 1) (clipG N L₀ π) y (siteEmb i) :=
  isSpreadKernel_gKer (hmL.trans hLN)
    (cwk_clipG_density N (lt_of_lt_of_le (by positivity) hmL) hLN)

/-! ### Measurability of the clipped objects in the entries and the centre -/

section ClipMeas

variable {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α] {X : α → Matrix (Site N) (Site N) ℂ}

/-- `a ↦ ℱ(X a, v a)` is measurable. -/
private theorem cwk_mClipF (hX : ∀ i k, Measurable fun a => X a i k)
    {v : α → Site N → Site N → ℝ} (hv : ∀ i k, Measurable fun a => v a i k) (ϑ : ℝ) :
    Measurable fun a => clipF (X a) (v a) ϑ := by
  unfold clipF entropyHL clipEntry clipLam rowU
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
  refine ((cwk_mW hX i k).mul (hv i k)).mul (Real.measurable_log.comp ?_)
  refine measurable_const.add (Measurable.div_const ?_ _)
  exact (Finset.measurable_sum _ fun l _ => (cwk_mP hX i l).mul measurable_const).add
    ((cwk_mQ hX i k).div (measurable_const.add (cwk_mQ hX i k)))

omit [NeZero N] in
/-- `y ↦ v_{ik}(y)` of §43.3.2 is measurable. -/
private theorem cwk_mClipV {ψ b : ℝ → ℝ} {G : ℝ × ℝ → Site N → ℝ}
    (hG : ∀ i, Measurable fun y => G y i) (L₀ s : ℝ) (i k : Site N) :
    Measurable fun y => clipV ψ b G L₀ s y i k := by
  unfold clipV
  split_ifs
  · exact (hG i).mul measurable_const
  · exact measurable_const

/-- `a ↦ Z'_{ψ,≥}(Y a, X a)` is measurable. -/
private theorem cwk_mClipZ {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    {Y : α → ℝ × ℝ} (hY : Measurable Y) (hX : ∀ i k, Measurable fun a => X a i k) (m : ℕ)
    (ψ : ℝ → ℝ) (bs rs : ℝ) : Measurable fun a => clipZ N m g (Y a) (X a) ψ bs rs := by
  have hX' : ∀ i k, Measurable fun p : α × (ℝ × ℝ) => X p.1 i k := fun i k =>
    (hX i k).comp measurable_fst
  have hT : ∀ k, Measurable fun p : α × (ℝ × ℝ) => sphereTest N (2 ^ m) p.2 k := fun k =>
    (cwk_test_cont N _ k).measurable.comp measurable_snd
  have hΦ : Measurable fun p : α × (ℝ × ℝ) => gKer N m g (Y p.1) p.2 *
      ∑ j ∈ Finset.univ.filter
        (fun j => rs ^ 2 ≤ rowEn (scatW (X p.1)) (siteVec N) j / scatAlpha (X p.1) j),
        (∑ i, scatP (X p.1) j i * profPsi ψ bs ‖siteVec N i - siteVec N j‖) *
          rowZ (scatW (X p.1)) (sphereTest N (2 ^ m) p.2) j := by
    refine ((cwk_G_meas hg m).comp ((hY.comp measurable_fst).prodMk measurable_snd)).mul ?_
    simp_rw [Finset.sum_filter]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ ?_ measurable_const
    · refine measurableSet_le measurable_const (Measurable.div ?_ (cwk_mAlpha hX' j))
      exact Finset.measurable_sum _ fun k _ => (cwk_mW hX' j k).mul measurable_const
    · refine (Finset.measurable_sum _ fun i _ => (cwk_mP hX' j i).mul measurable_const).mul ?_
      unfold rowZ rowCent wAlpha
      refine Measurable.div ?_ (Finset.measurable_sum _ fun k _ => cwk_mW hX' j k)
      exact (Finset.measurable_sum _ fun k _ => (cwk_mW hX' j k).smul
        ((hT k).sub (hT j))).norm.pow_const 2
  unfold clipZ testAt
  exact (hΦ.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

/-- `a ↦` the spatial error of §43.3.2 at `(X a, Y a)` is measurable. -/
private theorem cwk_mClipErr {ψ b : ℝ → ℝ} {G : ℝ × ℝ → Site N → ℝ}
    (hG : ∀ i, Measurable fun y => G y i) {Y : α → ℝ × ℝ} (hY : Measurable Y)
    (hX : ∀ i k, Measurable fun a => X a i k) (L₀ s Δ : ℝ) :
    Measurable fun a => clipErr (X a) ψ b G L₀ s Δ (Y a) := by
  have hGY : ∀ i, Measurable fun a => G (Y a) i := fun i => (hG i).comp hY
  have hV : ∀ i k, Measurable fun a => clipV ψ b G L₀ s (Y a) i k := fun i k =>
    (cwk_mClipV hG L₀ s i k).comp hY
  have hab : ∀ {f : α → ℝ}, Measurable f → Measurable fun a => |f a| := fun hf =>
    continuous_abs.measurable.comp hf
  unfold clipErr
  dsimp only
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · refine measurable_const.mul (Finset.measurable_sum _ fun j _ => (hGY j).mul ?_)
    exact Finset.measurable_sum _ fun k _ => (cwk_mW hX j k).mul measurable_const
  · refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun k _ => ((cwk_mW hX i j).mul (cwk_mP hX j k)).mul ?_
    refine Measurable.add (Measurable.add (Measurable.add ?_ ?_) ?_) ?_
    · exact hab ((hV i k).sub ((hGY j).mul measurable_const))
    · exact hab ((hV i j).sub ((hGY j).mul measurable_const))
    · exact hab ((hV j k).sub ((hGY j).mul measurable_const))
    · exact (hab ((hGY i).sub (hGY j))).mul measurable_const
  · refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    refine ((cwk_mW hX i j).mul (hab ((hGY i).sub (hGY j)))).mul (Measurable.add ?_ ?_)
    · exact Finset.measurable_sum _ fun k _ => (cwk_mP hX i k).mul measurable_const
    · exact Finset.measurable_sum _ fun k _ => (cwk_mP hX j k).mul measurable_const

end ClipMeas

/-! ### Bounds at a unitary state with a bounded centre kernel -/

section Bounds

variable {N : ℕ} [NeZero N]

/-- `P_{jk} ≤ 1`. -/
private theorem cwk_P_le_one (S : Matrix (Site N) (Site N) ℂ) (j k : Site N) : scatP S j k ≤ 1 :=
  div_le_one_of_le₀ (cwk_W_le_alpha S j k) (cwk_alpha_nonneg S j)

/-- `|(S − 1)_{ik}| ≤ 2` at a unitary state. -/
private theorem cwk_sub_one_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i k : Site N) : ‖(S - 1) i k‖ ≤ 2 := by
  have h1 : ‖S i k‖ ≤ 1 := entry_norm_bound_of_unitary hS i k
  have h2 : ‖(1 : Matrix (Site N) (Site N) ℂ) i k‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [Matrix.sub_apply]
  exact (norm_sub_le _ _).trans (by linarith)

/-- A sum over the sites of terms at most `B` is at most `N² B`. -/
private theorem cwk_sum_le {f : Site N → ℝ} {B : ℝ} (h : ∀ i, f i ≤ B) :
    ∑ i, f i ≤ (N : ℝ) ^ 2 * B :=
  (Finset.sum_le_sum fun i _ => h i).trans_eq (cwk_sum_const B)

/-- `0 ≤ u_s(r_{ik}) ≤ N²`. -/
private theorem cwk_u_le {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (c : ℝ) (i k : Site N) :
    0 ≤ profU ψ c ‖siteVec N i - siteVec N k‖ ∧
      profU ψ c ‖siteVec N i - siteVec N k‖ ≤ (N : ℝ) ^ 2 :=
  ⟨(cwk_profU_bounds hψ c _).1, (cwk_profU_bounds hψ c _).2.trans (cwk_r_sq_le i k)⟩

/-- `0 ≤ g_i u_s(r_{ik}) ≤ 15 N²` for `0 ≤ g ≤ 15`. -/
private theorem cwk_one_le {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b : ℝ → ℝ)
    {G : ℝ × ℝ → Site N → ℝ} (hG0 : ∀ y i, 0 ≤ G y i) (hG1 : ∀ y i, G y i ≤ 15) (s : ℝ)
    (y : ℝ × ℝ) (i k : Site N) :
    0 ≤ oneWeight ψ b G s y i k ∧ oneWeight ψ b G s y i k ≤ 15 * (N : ℝ) ^ 2 := by
  have hu := cwk_u_le hψ (b s) i k
  unfold oneWeight
  exact ⟨mul_nonneg (hG0 y i) hu.1, mul_le_mul (hG1 y i) hu.2 hu.1 (by norm_num)⟩

/-- `0 ≤ v_{ik} ≤ 15 N²` for `0 ≤ g ≤ 15`. -/
private theorem cwk_v_le {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b : ℝ → ℝ)
    {G : ℝ × ℝ → Site N → ℝ} (hG0 : ∀ y i, 0 ≤ G y i) (hG1 : ∀ y i, G y i ≤ 15) (L₀ s : ℝ)
    (y : ℝ × ℝ) (i k : Site N) :
    0 ≤ clipV ψ b G L₀ s y i k ∧ clipV ψ b G L₀ s y i k ≤ 15 * (N : ℝ) ^ 2 := by
  have h := cwk_one_le hψ b hG0 hG1 s y i k
  unfold oneWeight at h
  unfold clipV
  split_ifs
  · exact h
  · exact ⟨le_rfl, by positivity⟩

/-- `|ℱ| ≤ 3ℓ · 4N⁴ · 15N²` at a unitary state for `0 ≤ g ≤ 15`. -/
private theorem cwk_F_le {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b : ℝ → ℝ)
    {G : ℝ × ℝ → Site N → ℝ} (hG0 : ∀ y i, 0 ≤ G y i) (hG1 : ∀ y i, G y i ≤ 15) {ϑ : ℝ}
    (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (L₀ s : ℝ) (y : ℝ × ℝ) :
    |clipF S (clipV ψ b G L₀ s y) ϑ| ≤
      3 * Real.log ϑ⁻¹ * (4 * (N : ℝ) ^ 4 * (15 * (N : ℝ) ^ 2)) := by
  have hb := clipF_bounds S hϑ hϑe hψ b G hG0 L₀ s s y
  have hℓ : 0 ≤ Real.log ϑ⁻¹ := Real.log_nonneg (by
    rw [one_le_inv₀ hϑ]; exact hϑe.trans (Real.exp_le_one_iff.2 (by norm_num)))
  rw [abs_of_nonneg hb.1]
  refine hb.2.1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact cwk_wEnergy_le hS (fun i k => (cwk_one_le hψ b hG0 hG1 s y i k).1)
    fun i k => (cwk_one_le hψ b hG0 hG1 s y i k).2

/-- The spatial error of §43.3.2 is at most `60ΔN⁶ + 480N⁸` at a unitary state for
`0 ≤ g ≤ 15`. -/
private theorem cwk_err_le {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b : ℝ → ℝ)
    {G : ℝ × ℝ → Site N → ℝ} (hG0 : ∀ y i, 0 ≤ G y i) (hG1 : ∀ y i, G y i ≤ 15)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (L₀ s : ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (y : ℝ × ℝ) :
    clipErr S ψ b G L₀ s Δ y ≤ Δ * (60 * ((N : ℝ) ^ 2) ^ 3) + 480 * ((N : ℝ) ^ 2) ^ 4 := by
  have hW := cwk_W_nonneg S
  have hW4 := cwk_W_le_four hS
  have hP := cwk_P_nonneg S
  have hP1 := cwk_P_le_one S
  have hu := fun i k : Site N => cwk_u_le hψ (b s) i k
  have hv := cwk_v_le hψ b hG0 hG1 L₀ s y
  have hd : ∀ i k j, |clipV ψ b G L₀ s y i k - G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖|
      ≤ 15 * ((N : ℝ) ^ 2) := fun i k j => by
    have h1 := hv i k; have h2 := mul_le_mul (hG1 y j) (hu i k).2 (hu i k).1 (by norm_num)
    have h3 := mul_nonneg (hG0 y j) (hu i k).1
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have hg : ∀ i j, |G y i - G y j| ≤ 15 := fun i j => by
    have := hG0 y i; have := hG0 y j; have := hG1 y i; have := hG1 y j
    rw [abs_le]; constructor <;> linarith
  have hrow : ∀ j, rowEn (scatW S) (siteVec N) j ≤ ((N : ℝ) ^ 2) * (4 * ((N : ℝ) ^ 2)) := fun j =>
    cwk_sum_le (B := 4 * ((N : ℝ) ^ 2)) fun k => by
      rw [norm_sub_rev]
      exact mul_le_mul (hW4 j k) (cwk_r_sq_le k j) (sq_nonneg _) (by norm_num)
  have hE : ∀ i, ∑ k, scatP S i k * profU ψ (b s) ‖siteVec N i - siteVec N k‖ ≤
      ((N : ℝ) ^ 2) * ((N : ℝ) ^ 2) := fun i =>
    cwk_sum_le (B := (N : ℝ) ^ 2) fun k => by
      have := mul_le_mul (hP1 i k) (hu i k).2 (hu i k).1 zero_le_one; linarith
  have hE0 : ∀ i, 0 ≤ ∑ k, scatP S i k * profU ψ (b s) ‖siteVec N i - siteVec N k‖ := fun i =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hP i k) (hu i k).1
  unfold clipErr
  dsimp only
  have t1 : Δ * ∑ j, G y j * rowEn (scatW S) (siteVec N) j ≤ Δ * (60 * ((N : ℝ) ^ 2) ^ 3) := by
    refine mul_le_mul_of_nonneg_left
      ((cwk_sum_le (B := 15 * (((N : ℝ) ^ 2) * (4 * ((N : ℝ) ^ 2)))) fun j => ?_).trans_eq
      (by ring)) hΔ
    exact mul_le_mul (hG1 y j) (hrow j)
      (Finset.sum_nonneg fun k _ => mul_nonneg (hW j k) (sq_nonneg _)) (by norm_num)
  have t2 : ∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k *
      (|clipV ψ b G L₀ s y i k - G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖| +
        |clipV ψ b G L₀ s y i j - G y j * profU ψ (b s) ‖siteVec N i - siteVec N j‖| +
        |clipV ψ b G L₀ s y j k - G y j * profU ψ (b s) ‖siteVec N j - siteVec N k‖| +
        |G y i - G y j| * (profU ψ (b s) ‖siteVec N i - siteVec N j‖ +
          profU ψ (b s) ‖siteVec N j - siteVec N k‖ + profU ψ (b s) ‖siteVec N i - siteVec N k‖))
      ≤ 360 * ((N : ℝ) ^ 2) ^ 4 := by
    refine (cwk_sum_le (B := ((N : ℝ) ^ 2) * (((N : ℝ) ^ 2) * (360 * ((N : ℝ) ^ 2)))) fun j =>
      cwk_sum_le (B := ((N : ℝ) ^ 2) * (360 * ((N : ℝ) ^ 2))) fun i =>
      cwk_sum_le (B := 360 * ((N : ℝ) ^ 2)) fun k => ?_).trans_eq (by ring)
    have hb : |clipV ψ b G L₀ s y i k - G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖| +
        |clipV ψ b G L₀ s y i j - G y j * profU ψ (b s) ‖siteVec N i - siteVec N j‖| +
        |clipV ψ b G L₀ s y j k - G y j * profU ψ (b s) ‖siteVec N j - siteVec N k‖| +
        |G y i - G y j| * (profU ψ (b s) ‖siteVec N i - siteVec N j‖ +
          profU ψ (b s) ‖siteVec N j - siteVec N k‖ + profU ψ (b s) ‖siteVec N i - siteVec N k‖)
        ≤ 90 * ((N : ℝ) ^ 2) := by
      have := mul_le_mul (hg i j) (add_le_add (add_le_add (hu i j).2 (hu j k).2) (hu i k).2)
        (add_nonneg (add_nonneg (hu i j).1 (hu j k).1) (hu i k).1) (by norm_num)
      linarith [hd i k j, hd i j j, hd j k j]
    have hb0 : 0 ≤ |clipV ψ b G L₀ s y i k - G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖| +
        |clipV ψ b G L₀ s y i j - G y j * profU ψ (b s) ‖siteVec N i - siteVec N j‖| +
        |clipV ψ b G L₀ s y j k - G y j * profU ψ (b s) ‖siteVec N j - siteVec N k‖| +
        |G y i - G y j| * (profU ψ (b s) ‖siteVec N i - siteVec N j‖ +
          profU ψ (b s) ‖siteVec N j - siteVec N k‖ + profU ψ (b s) ‖siteVec N i - siteVec N k‖) :=
      add_nonneg (by positivity) (mul_nonneg (abs_nonneg _)
        (add_nonneg (add_nonneg (hu i j).1 (hu j k).1) (hu i k).1))
    have := mul_le_mul (mul_le_mul (hW4 i j) (hP1 j k) (hP j k) (by norm_num)) hb hb0
      (by norm_num)
    linarith
  have t3 : ∑ i, ∑ j, scatW S i j * |G y i - G y j| *
      ((∑ k, scatP S i k * profU ψ (b s) ‖siteVec N i - siteVec N k‖) +
        ∑ k, scatP S j k * profU ψ (b s) ‖siteVec N j - siteVec N k‖) ≤
          120 * ((N : ℝ) ^ 2) ^ 4 := by
    refine (cwk_sum_le (B := ((N : ℝ) ^ 2) * (120 * (((N : ℝ) ^ 2) * ((N : ℝ) ^ 2)))) fun i =>
      cwk_sum_le (B := 120 * (((N : ℝ) ^ 2) * ((N : ℝ) ^ 2))) fun j => ?_).trans_eq (by ring)
    have := mul_le_mul (mul_le_mul (hW4 i j) (hg i j) (abs_nonneg _) (by norm_num))
      (add_le_add (hE i) (hE j)) (add_nonneg (hE0 i) (hE0 j)) (by norm_num)
    linarith
  linarith

end Bounds

/-! ### The clipped entropy along the grid and the martingale term -/

/-- The clipped entropy `ℱ` of (43.28) with the weights `v` of §43.3.2 at the centre `y`, at the
state `(A, y')` of the sample `w` and the time `t`. -/
def clipWeak_F (e : Experiment) (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site e.N → ℝ) (L₀ ϑ : ℝ)
    (w : e.Sample) (y : ℝ × ℝ) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) (t : ℝ) : ℝ :=
  clipF (e.state w A y') (clipV ψ b G L₀ t y) ϑ

/-- The compensated jump sum of §43.3.8 up to node `j`: the jumps of `ℱ` minus `h_k` times its
generator at `s_{k+1}`. -/
def clipWeak_R (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (ψ b : ℝ → ℝ)
    (G : ℝ × ℝ → Site e.N → ℝ) (L₀ ϑ : ℝ) (j : ℕ) (y : ℝ × ℝ) (ω : e.GridΩ ng) : ℝ :=
  ∑ k ∈ Finset.range j, (clockJump gr (clipWeak_F e ψ b G L₀ ϑ ω.1 y) k ω.2 -
    clockStep gr k * clockGen (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ ω.1 y)
      (clockRung ω.2 k) (clockY ω.2 k) (clockTime gr (k + 1)))

section Mart

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)
  (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site e.N → ℝ) (L₀ ϑ : ℝ)

/-- The clipped entropy is measurable in the centre, the sample and the shifts. -/
private theorem cwk_Fm (hG : ∀ i, Measurable fun y => G y i) (A : Finset (Fin e.m)) (s : ℝ) :
    Measurable fun p : ((ℝ × ℝ) × e.Sample) × (Fin e.m → ℝ) =>
      clipWeak_F e ψ b G L₀ ϑ p.1.2 p.1.1 A p.2 s :=
  cwk_mClipF (cwk_stm e A) (fun i k => (cwk_mClipV hG L₀ s i k).comp measurable_fst.fst) ϑ

/-- The clipped entropy is measurable in the centre and the shifts at a fixed sample. -/
private theorem cwk_F_meas (w : e.Sample) (A : Finset (Fin e.m)) (s : ℝ)
    (hG : ∀ i, Measurable fun y => G y i) :
    Measurable fun p : (ℝ × ℝ) × (Fin e.m → ℝ) => clipWeak_F e ψ b G L₀ ϑ w p.1 A p.2 s := by
  have hX : ∀ i k, Measurable fun p : (ℝ × ℝ) × (Fin e.m → ℝ) => e.state w A p.2 i k :=
    fun i k => cwk_mState e A (f := fun p : (ℝ × ℝ) × (Fin e.m → ℝ) => (w, p.2))
      (measurable_const.prodMk measurable_snd) i k
  exact cwk_mClipF hX (fun i k => (cwk_mClipV hG L₀ s i k).comp measurable_fst) ϑ

include hν in
/-- The generator of the clock state function at node `k` is measurable on the joint space. -/
private theorem cwk_genJ (hG : ∀ i, Measurable fun y => G y i) (k : ℕ) (s : ℝ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => clockGen (fun _ => e.shift)
      (clipWeak_F e ψ b G L₀ ϑ p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k) s := by
  have : ∀ _ : Fin e.m, SFinite e.shift := fun _ => by have := hν; infer_instance
  exact cwk_grid_meas e (β := ℝ × ℝ)
    (H := fun y w A y' => clockGen (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ w y) A y' s)
    (fun A => cwk_gen_meas (β := (ℝ × ℝ) × e.Sample) (fun _ => e.shift)
      (F := fun q => clipWeak_F e ψ b G L₀ ϑ q.2 q.1)
      (fun A s => cwk_Fm e ψ b G L₀ ϑ hG A s) A s) k

include hν in
/-- The squared-jump rate of the clock state function at node `k` is measurable on the joint
space. -/
private theorem cwk_sqJ (hG : ∀ i, Measurable fun y => G y i) (k : ℕ) (s : ℝ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => clockSqRate (fun _ => e.shift)
      (clipWeak_F e ψ b G L₀ ϑ p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k) s := by
  have : ∀ _ : Fin e.m, SFinite e.shift := fun _ => by have := hν; infer_instance
  exact cwk_grid_meas e (β := ℝ × ℝ)
    (H := fun y w A y' => clockSqRate (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ w y) A y' s)
    (fun A => cwk_sq_meas (β := (ℝ × ℝ) × e.Sample) (fun _ => e.shift)
      (F := fun q => clipWeak_F e ψ b G L₀ ϑ q.2 q.1)
      (fun A s => cwk_Fm e ψ b G L₀ ϑ hG A s) A s) k

include hν in
/-- `R` is measurable on the joint space. -/
private theorem cwk_Rm (hG : ∀ i, Measurable fun y => G y i) (j : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => clipWeak_R e gr ψ b G L₀ ϑ j p.1 p.2 := by
  have hF : ∀ k s, Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      clipWeak_F e ψ b G L₀ ϑ p.2.1 p.1 (clockRung p.2.2 k) (clockY p.2.2 k) s := fun k s =>
    cwk_grid_meas e (β := ℝ × ℝ) (H := fun y w A y' => clipWeak_F e ψ b G L₀ ϑ w y A y' s)
      (fun A => cwk_Fm e ψ b G L₀ ϑ hG A s) k
  unfold clipWeak_R clockJump
  exact Finset.measurable_sum _ fun k _ =>
    ((hF (k + 1) _).sub (hF k _)).sub (measurable_const.mul (cwk_genJ e hν ψ b G L₀ ϑ hG k _))

include hν in
/-- `|R| ≤ Σ_k (2F_b + h_k m 2F_b)` at nonnegative strengths. -/
private theorem cwk_Rb {Fb : ℝ}
    (hFb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y A y' s, |clipWeak_F e ψ b G L₀ ϑ w y A y' s| ≤
    Fb) (j : ℕ) (y : ℝ × ℝ) (ω : e.GridΩ ng) (hw : ∀ x, 0 ≤ ω.1.2 x) : |clipWeak_R e gr ψ b G L₀ ϑ
    j y ω| ≤ ∑ k ∈ Finset.range j, (2 * Fb + clockStep gr k * (e.m * (2 * Fb))) := by
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  unfold clipWeak_R
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · unfold clockJump
    have h1 := hFb ω.1 hw y (clockRung ω.2 (k + 1)) (clockY ω.2 (k + 1)) (clockTime gr (k + 1))
    have h2 := hFb ω.1 hw y (clockRung ω.2 k) (clockY ω.2 k) (clockTime gr (k + 1))
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  · rw [abs_mul, abs_of_nonneg (cwk_step_nonneg gr k)]
    exact mul_le_mul_of_nonneg_left (cwk_gen_abs (fun _ => e.shift) (hFb ω.1 hw y) _ _ _)
      (cwk_step_nonneg gr k)

/-- The martingale term: `V⁻¹ ∫|R| ≤ √(2C_v d̄ + 2m(2F_b)² s_j P̄ + c)` with
`c = 2Σ_k 6m²F_b²h_k² + 2(Σ_k 3m²F_b h_k²)²`, by Jensen, the clock `L²` bound and the
averaged variance bound (43.31) on the count event. -/
private theorem cwk_mart (hmass : e.law Set.univ ≤ 1) (hG : ∀ i, Measurable fun y => G y i)
    {Fb Cv T : ℝ} {j₀ : ℕ} (hCv : 0 ≤ Cv) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hFb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y A y' s, |clipWeak_F e ψ b G L₀ ϑ w y A y' s| ≤
    Fb) (hvar : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ω.2 ∈ entropyLink_Good e T → ∀ k < j₀, ∫ y in
    torusBox e.N, clockSqRate (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ ω.1 y)
    (clockRung ω.2 k) (clockY ω.2 k) (clockTime gr (k + 1)) ≤ Cv * transEnergy (e.nodeS ω k)) :
    ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, |clipWeak_R e gr ψ b G L₀ ϑ j₀ p.1 p.2| ∂entropyLink_Joint e hν gr
    ≤ Real.sqrt (2 * Cv * (∑ k ∈ Finset.range j₀, clockStep gr k *
    (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr)) + 2 *
    ((e.m : ℝ) * (2 * Fb) ^ 2) * clockTime gr j₀ * ∫ ω,
    (1 - (entropyLink_Good e (n := ng) T).indicator (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2)
    ∂e.gridLaw hν gr + (2 * (∑ k ∈ Finset.range j₀, 6 * (e.m : ℝ) ^ 2 * Fb ^ 2 * clockStep gr k ^ 2)
    + 2 * (∑ k ∈ Finset.range j₀, 3 * (e.m : ℝ) ^ 2 * Fb * clockStep gr k ^ 2) ^ 2)) := by
  have hP : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have := cwk_μ_fin e hν gr hmass
  have := cwk_grid_fin e hν gr hmass
  have := cwk_grid_sfin e hν gr hmass
  have := cwk_clock_prob e hν gr
  have := cwk_box_finite e.N
  have hV0 : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have hFb0 : 0 ≤ Fb := (abs_nonneg _).trans (hFb (0, 0) (fun _ => le_rfl) 0 ∅ 0 0)
  set c₄ : ℝ := 2 * (∑ k ∈ Finset.range j₀, 6 * (e.m : ℝ) ^ 2 * Fb ^ 2 * clockStep gr k ^ 2) +
    2 * (∑ k ∈ Finset.range j₀, 3 * (e.m : ℝ) ^ 2 * Fb * clockStep gr k ^ 2) ^ 2 with hc₄
  have hc₄0 : 0 ≤ c₄ := by positivity
  set Pb := ∫ ω, (1 - (entropyLink_Good e (n := ng) T).indicator
    (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) ∂e.gridLaw hν gr with hPb
  have hRm := cwk_Rm e hν gr ψ b G L₀ ϑ hG j₀
  have hRb := cwk_Rb e hν gr ψ b G L₀ ϑ hFb j₀
  have hR2 : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
      clipWeak_R e gr ψ b G L₀ ϑ j₀ p.1 p.2 ^ 2) (entropyLink_Joint e hν gr) :=
    cwk_intP e hν gr hmass (hRm.pow_const 2) fun p hp => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hRb p.1 p.2 hp) 2
  have hΓm := fun k => cwk_sqJ e hν (ng := ng) ψ b G L₀ ϑ hG k (clockTime gr (k + 1))
  have hΓb : ∀ (k : ℕ) (p : (ℝ × ℝ) × e.GridΩ ng), (∀ x, 0 ≤ p.2.1.2 x) →
      |clockSqRate (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ p.2.1 p.1) (clockRung p.2.2 k)
        (clockY p.2.2 k) (clockTime gr (k + 1))| ≤ (e.m : ℝ) * (2 * Fb) ^ 2 :=
    fun k p hp => cwk_sq_abs (fun _ => e.shift) (hFb p.2.1 hp p.1) _ _ _
  have hΓi : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => clockSqRate (fun _ => e.shift)
      (clipWeak_F e ψ b G L₀ ϑ p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k)
        (clockTime gr (k + 1))) (entropyLink_Joint e hν gr) :=
    fun k => cwk_intP e hν gr hmass (hΓm k) (hΓb k)
  have hg₁ : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => 2 * (∑ k ∈ Finset.range j₀,
      clockStep gr k * clockSqRate (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ p.2.1 p.1)
        (clockRung p.2.2 k) (clockY p.2.2 k) (clockTime gr (k + 1))) + c₄)
      (entropyLink_Joint e hν gr) :=
    ((integrable_finsetSum _ fun k _ => (hΓi k).const_mul _).const_mul 2).add (integrable_const _)
  -- the clock `L²` bound at each centre and sample
  have h1 : ∫ p, clipWeak_R e gr ψ b G L₀ ϑ j₀ p.1 p.2 ^ 2 ∂entropyLink_Joint e hν gr ≤
      ∫ p, (2 * (∑ k ∈ Finset.range j₀, clockStep gr k * clockSqRate (fun _ => e.shift)
        (clipWeak_F e ψ b G L₀ ϑ p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k)
          (clockTime gr (k + 1))) + c₄) ∂entropyLink_Joint e hν gr := by
    refine cwk_mono_c e hν gr hmass hR2 hg₁ fun y w hw _ _ => ?_
    have hFm : ∀ A s, Measurable fun y' : Fin e.m → ℝ => clipWeak_F e ψ b G L₀ ϑ w y A y' s :=
      fun A s => by
        have h := (cwk_F_meas e ψ b G L₀ ϑ w A s hG).comp
          ((measurable_const (a := y)).prodMk (measurable_id (α := Fin e.m → ℝ)))
        exact h
    have hc := cwk_clock_R (ι := Fin 1) gr (fun _ => e.shift)
      (F := clipWeak_F e ψ b G L₀ ϑ w y) hFm (hFb w hw y) j₀
    have hΓc : ∀ k, Integrable (fun c : ClockSpace (Fin 1) ng e.m => clockSqRate
        (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ w y) (clockRung c k) (clockY c k)
          (clockTime gr (k + 1))) (entropyLink_Clock e hν gr) := fun k =>
      Integrable.of_bound ((hΓm k).comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable ((e.m : ℝ) * (2 * Fb) ^ 2)
        (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hΓb k (y, (w, c)) hw)
    have e1 : ∫ c, (2 * (∑ k ∈ Finset.range j₀, clockStep gr k *
        clockSqRate (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ w y) (clockRung c k)
          (clockY c k) (clockTime gr (k + 1))) + c₄) ∂entropyLink_Clock e hν gr =
        2 * ∑ k ∈ Finset.range j₀, clockStep gr k * ∫ c, clockSqRate (fun _ => e.shift)
          (clipWeak_F e ψ b G L₀ ϑ w y) (clockRung c k) (clockY c k)
            (clockTime gr (k + 1)) ∂entropyLink_Clock e hν gr + c₄ := by
      rw [integral_add ((integrable_finsetSum _ fun k _ => (hΓc k).const_mul _).const_mul 2)
        (integrable_const _), integral_const_mul,
        integral_finsetSum _ fun k _ => (hΓc k).const_mul _, integral_const, probReal_univ,
        one_smul]
      simp only [integral_const_mul]
    refine le_trans hc (le_trans (le_of_eq ?_) (le_of_eq e1.symm))
    rw [hc₄]
    simp only [integral_const_mul, Finset.sum_add_distrib, mul_add]
    ring
  have h2 : ∫ p, (2 * (∑ k ∈ Finset.range j₀, clockStep gr k * clockSqRate (fun _ => e.shift)
        (clipWeak_F e ψ b G L₀ ϑ p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k)
          (clockTime gr (k + 1))) + c₄) ∂entropyLink_Joint e hν gr =
      2 * ∑ k ∈ Finset.range j₀, clockStep gr k * ∫ p, clockSqRate (fun _ => e.shift)
        (clipWeak_F e ψ b G L₀ ϑ p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k)
          (clockTime gr (k + 1)) ∂entropyLink_Joint e hν gr +
        (entropyLink_Joint e hν gr).real Set.univ * c₄ := by
    rw [integral_add ((integrable_finsetSum _ fun k _ => (hΓi k).const_mul _).const_mul 2)
      (integrable_const _), integral_const_mul,
      integral_finsetSum _ fun k _ => (hΓi k).const_mul _, integral_const, smul_eq_mul]
    simp only [integral_const_mul]
  -- the squared-jump rate on the count event and off it
  have hbi := cwk_bint e hν gr hmass (ng := ng) T
  have h3 : ∀ k < j₀, ∫ p, clockSqRate (fun _ => e.shift)
      (clipWeak_F e ψ b G L₀ ϑ p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k)
        (clockTime gr (k + 1)) ∂entropyLink_Joint e hν gr ≤
      Cv * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr +
        (e.N : ℝ) ^ 2 * ((e.m : ℝ) * (2 * Fb) ^ 2) * Pb := by
    intro k hk
    have hdi := cwk_dint e hν gr hmass hτ0 hτ1 k
    have hφi : Integrable (fun ω : e.GridΩ ng => Cv * transEnergy (e.nodeS ω k) +
        (1 - (entropyLink_Good e (n := ng) T).indicator (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) *
          ((e.N : ℝ) ^ 2 * ((e.m : ℝ) * (2 * Fb) ^ 2))) (e.gridLaw hν gr) :=
      (hdi.const_mul Cv).add (hbi.mul_const _)
    have hφμ := (hφi.comp_snd (volume.restrict (torusBox e.N))).const_mul ((e.N : ℝ) ^ 2)⁻¹
    calc _ ≤ ∫ p : (ℝ × ℝ) × e.GridΩ ng, ((e.N : ℝ) ^ 2)⁻¹ * (Cv * transEnergy (e.nodeS p.2 k) +
          (1 - (entropyLink_Good e (n := ng) T).indicator (1 : ClockSpace (Fin 1) ng e.m → ℝ)
            p.2.2) * ((e.N : ℝ) ^ 2 * ((e.m : ℝ) * (2 * Fb) ^ 2))) ∂entropyLink_Joint e hν gr := by
          refine cwk_mono_y e hν gr hmass (hΓi k) hφμ fun ω hω hi _ => ?_
          dsimp only
          rw [setIntegral_const, cwk_box_vol, smul_eq_mul, mul_inv_cancel_left₀ hV0.ne']
          have hd0 := mul_nonneg hCv (cwk_transEnergy_nonneg (e.nodeS ω k))
          by_cases hc : ω.2 ∈ entropyLink_Good e (n := ng) T
          · rw [Set.indicator_of_mem hc, Pi.one_apply, sub_self, zero_mul, add_zero]
            exact hvar ω hω hc k hk
          · rw [Set.indicator_of_notMem hc, sub_zero, one_mul]
            calc _ ≤ ∫ _ in torusBox e.N, (e.m : ℝ) * (2 * Fb) ^ 2 :=
                  integral_mono hi (integrable_const _) fun y => (le_abs_self _).trans
                    (hΓb k (y, ω) hω)
              _ = (e.N : ℝ) ^ 2 * ((e.m : ℝ) * (2 * Fb) ^ 2) := by
                  rw [setIntegral_const, cwk_box_vol, smul_eq_mul]
              _ ≤ _ := by linarith
      _ = _ := by
          rw [integral_const_mul, cwk_int_snd e hν gr hmass
            (fun ω : e.GridΩ ng => Cv * transEnergy (e.nodeS ω k) +
              (1 - (entropyLink_Good e (n := ng) T).indicator
                (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) *
                ((e.N : ℝ) ^ 2 * ((e.m : ℝ) * (2 * Fb) ^ 2))),
            inv_mul_cancel_left₀ hV0.ne', integral_add (hdi.const_mul Cv) (hbi.mul_const _),
            integral_const_mul, integral_mul_const, hPb]
          ring
  -- the bound `∫R² ≤ V X`
  have hR2le : ∫ p, clipWeak_R e gr ψ b G L₀ ϑ j₀ p.1 p.2 ^ 2 ∂entropyLink_Joint e hν gr ≤
      (e.N : ℝ) ^ 2 * (2 * Cv * (∑ k ∈ Finset.range j₀, clockStep gr k *
          (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr)) +
        2 * ((e.m : ℝ) * (2 * Fb) ^ 2) * clockTime gr j₀ * Pb + c₄) := by
    have hs : ∑ k ∈ Finset.range j₀, clockStep gr k * ∫ p, clockSqRate (fun _ => e.shift)
        (clipWeak_F e ψ b G L₀ ϑ p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k)
          (clockTime gr (k + 1)) ∂entropyLink_Joint e hν gr ≤
        ∑ k ∈ Finset.range j₀, clockStep gr k * (Cv * ∫ ω, transEnergy (e.nodeS ω k)
          ∂e.gridLaw hν gr + (e.N : ℝ) ^ 2 * ((e.m : ℝ) * (2 * Fb) ^ 2) * Pb) :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h3 k (Finset.mem_range.1 hk))
        (cwk_step_nonneg gr k)
    have he : ∑ k ∈ Finset.range j₀, clockStep gr k * (Cv * ∫ ω, transEnergy (e.nodeS ω k)
          ∂e.gridLaw hν gr + (e.N : ℝ) ^ 2 * ((e.m : ℝ) * (2 * Fb) ^ 2) * Pb) =
        (e.N : ℝ) ^ 2 * (Cv * (∑ k ∈ Finset.range j₀, clockStep gr k *
          (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr)) +
          ((e.m : ℝ) * (2 * Fb) ^ 2) * clockTime gr j₀ * Pb) := by
      rw [← cwk_step_sum gr j₀]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hN' : (e.N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
      field_simp
    have hμr := cwk_μ_real e hν gr hmass
    have := mul_le_mul_of_nonneg_right hμr hc₄0
    rw [h2] at h1
    nlinarith
  -- Jensen
  have hJ := cwk_int_sqrt_le (μ := entropyLink_Joint e hν gr)
    (f := fun p => clipWeak_R e gr ψ b G L₀ ϑ j₀ p.1 p.2 ^ 2) (fun p => sq_nonneg _) hR2
    (cwk_μ_real e hν gr hmass)
  have habs : (fun p : (ℝ × ℝ) × e.GridΩ ng => Real.sqrt
      (clipWeak_R e gr ψ b G L₀ ϑ j₀ p.1 p.2 ^ 2)) =
      fun p => |clipWeak_R e gr ψ b G L₀ ϑ j₀ p.1 p.2| :=
    funext fun p => Real.sqrt_sq_eq_abs _
  rw [habs] at hJ
  set X := 2 * Cv * (∑ k ∈ Finset.range j₀, clockStep gr k *
    (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr)) +
    2 * ((e.m : ℝ) * (2 * Fb) ^ 2) * clockTime gr j₀ * Pb + c₄ with hX
  have hs1 : Real.sqrt (∫ p, clipWeak_R e gr ψ b G L₀ ϑ j₀ p.1 p.2 ^ 2
      ∂entropyLink_Joint e hν gr) ≤ Real.sqrt ((e.N : ℝ) ^ 2) * Real.sqrt X := by
    rw [← Real.sqrt_mul hV0.le]; exact Real.sqrt_le_sqrt hR2le
  have hsV := Real.mul_self_sqrt hV0.le
  have hsV0 := Real.sqrt_nonneg ((e.N : ℝ) ^ 2)
  calc ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, |clipWeak_R e gr ψ b G L₀ ϑ j₀ p.1 p.2|
        ∂entropyLink_Joint e hν gr ≤ ((e.N : ℝ) ^ 2)⁻¹ * (Real.sqrt ((e.N : ℝ) ^ 2) *
          Real.sqrt X * Real.sqrt ((e.N : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (hJ.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hs1 hsV0
    _ = Real.sqrt X := by
        have : ((e.N : ℝ) ^ 2)⁻¹ * (Real.sqrt ((e.N : ℝ) ^ 2) * Real.sqrt X *
            Real.sqrt ((e.N : ℝ) ^ 2)) = ((e.N : ℝ) ^ 2)⁻¹ * (Real.sqrt ((e.N : ℝ) ^ 2) *
            Real.sqrt ((e.N : ℝ) ^ 2)) * Real.sqrt X := by ring
        rw [this, hsV, inv_mul_cancel₀ hV0.ne', one_mul]

end Mart

/-! ### The feed terms of (43.29) and the replacement of `ω_j g_j` by `g_j` -/

/-- The feed term `M_o = Σ_{ik} w_{ik} |U₀_{ik}|²` of (43.29) at the state `(A, y')` of the
sample `w` and the centre `y`, with `U₀ = (S − 1) diag(ω_j μ_j) (S − 1)` and
`w_{ik} = g_i u_s(r_{ik})`. -/
def clipWeak_Mo (e : Experiment) (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site e.N → ℝ) (s : ℝ)
    (w : e.Sample) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) (y : ℝ × ℝ) : ℝ :=
  ∑ i, ∑ k, oneWeight ψ b G s y i k *
    ‖((e.state w A y' - 1) * Matrix.diagonal (fun j => (copyOmega e.τ (e.closed A) j : ℂ) *
      e.copyMean w A y' j) * (e.state w A y' - 1)) i k‖ ^ 2

/-- The feed term `J_o` of (43.29) at the state `(A, y')` of the sample `w` and the centre `y`. -/
def clipWeak_Jo (e : Experiment) (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site e.N → ℝ) (s : ℝ)
    (w : e.Sample) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) (y : ℝ × ℝ) : ℝ :=
  ∑ j, copyOmega e.τ (e.closed A) j * ‖e.copyMean w A y' j‖ *
    ((∑ k, scatW (e.state w A y') j k * oneWeight ψ b G s y j k) +
      scatAlpha (e.state w A y') j * ∑ i, ∑ k, scatP (e.state w A y') j i *
        scatP (e.state w A y') j k * oneWeight ψ b G s y i k)

/-- The weight `Σ_j (1 − ω_j) g_j Σ_i W_{ji} r_{ij}²`, which bounds the gap between `𝒲_ϑ` of
(43.37) at the strengths `g_j` and `ω_j g_j`, at the state `(A, y')` of the sample `w` and the
centre `y`. -/
def clipWeak_dif (e : Experiment) (G : ℝ × ℝ → Site e.N → ℝ) (w : e.Sample)
    (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) (y : ℝ × ℝ) : ℝ :=
  ∑ j, (1 - copyOmega e.τ (e.closed A) j) * G y j *
    ∑ i, scatW (e.state w A y') j i * ‖siteVec e.N i - siteVec e.N j‖ ^ 2

section FeedMeas

variable {N : ℕ} [NeZero N]

/-- The entry `U₀_{ik} = Σ_j (S − 1)_{ij} ω_j μ_j (S − 1)_{jk}`. -/
private theorem cwk_U_apply (S : Matrix (Site N) (Site N) ℂ) (d : Site N → ℂ)
    (i k : Site N) :
    ((S - 1) * Matrix.diagonal d * (S - 1)) i k = ∑ j, (S - 1) i j * d j * (S - 1) j k := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- The sum `Σ_{ik} g_i u(r_{ik}) |((X − 1) diag(ω_j μ_j) (X − 1))_{ik}|²` is measurable in a
parameter when the centre, the entries and the means are. -/
private theorem cwk_mMo' {α : Type*} [MeasurableSpace α] {X : α → Matrix (Site N) (Site N) ℂ}
    (hX : ∀ i k, Measurable fun a => X a i k) {μ : α → Site N → ℂ}
    (hμ : ∀ j, Measurable fun a => μ a j) {Y : α → ℝ × ℝ} (hY : Measurable Y)
    {G : ℝ × ℝ → Site N → ℝ} (hG : ∀ i, Measurable fun y => G y i) (ψ b : ℝ → ℝ) (s : ℝ)
    (ω : Site N → ℝ) : Measurable fun a => ∑ i, ∑ k, oneWeight ψ b G s (Y a) i k *
      ‖((X a - 1) * Matrix.diagonal (fun j => (ω j : ℂ) * μ a j) * (X a - 1)) i k‖ ^ 2 := by
  simp only [cwk_U_apply, Matrix.sub_apply]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
  refine (((hG i).comp hY).mul measurable_const).mul (Measurable.pow_const ?_ 2)
  refine (Finset.measurable_sum _ fun j _ => ?_).norm
  exact (((hX i j).sub measurable_const).mul (measurable_const.mul (hμ j))).mul
    ((hX j k).sub measurable_const)

/-- The sum `Σ_j ω_j |μ_j| (Σ_k W_{jk} w_{jk} + α_j Σ_{ik} P_{ji} P_{jk} w_{ik})` with
`w_{ik} = g_i u(r_{ik})` is measurable in a parameter when the centre, the entries and the means
are. -/
private theorem cwk_mJo' {α : Type*} [MeasurableSpace α] {X : α → Matrix (Site N) (Site N) ℂ}
    (hX : ∀ i k, Measurable fun a => X a i k) {μ : α → Site N → ℂ}
    (hμ : ∀ j, Measurable fun a => μ a j) {Y : α → ℝ × ℝ} (hY : Measurable Y)
    {G : ℝ × ℝ → Site N → ℝ} (hG : ∀ i, Measurable fun y => G y i) (ψ b : ℝ → ℝ) (s : ℝ)
    (ω : Site N → ℝ) : Measurable fun a => ∑ j, ω j * ‖μ a j‖ *
      ((∑ k, scatW (X a) j k * oneWeight ψ b G s (Y a) j k) +
        scatAlpha (X a) j * ∑ i, ∑ k, scatP (X a) j i * scatP (X a) j k *
          oneWeight ψ b G s (Y a) i k) := by
  have hw : ∀ i k, Measurable fun a => oneWeight ψ b G s (Y a) i k := fun i k =>
    ((hG i).comp hY).mul measurable_const
  refine Finset.measurable_sum _ fun j _ => (measurable_const.mul (hμ j).norm).mul ?_
  exact (Finset.measurable_sum _ fun k _ => (cwk_mW hX j k).mul (hw j k)).add
    ((cwk_mAlpha hX j).mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      ((cwk_mP hX j i).mul (cwk_mP hX j k)).mul (hw i k)))

end FeedMeas

section Feed

variable (e : Experiment)

/-- `0 ≤ ω_j ≤ 1` for `0 ≤ τ ≤ 1`. -/
private theorem cwk_omega_le (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m))
    (j : Site e.N) : 0 ≤ copyOmega e.τ (e.closed A) j ∧ copyOmega e.τ (e.closed A) j ≤ 1 := by
  have hβ : 0 ≤ copyBeta e.τ e.ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hn : (0 : ℝ) ≤ (openCount (e.closed A) j : ℝ) := Nat.cast_nonneg _
  unfold copyOmega copyP copyT
  refine ⟨mul_nonneg hn (div_nonneg hβ (by positivity)), ?_⟩
  rcases (add_nonneg hτ0 (mul_nonneg hβ hn)).eq_or_lt with h | h
  · rw [← h, div_zero, mul_zero]
    exact zero_le_one
  · rw [mul_div_assoc', div_le_one h]
    nlinarith

variable {ψ b : ℝ → ℝ} {G : ℝ × ℝ → Site e.N → ℝ}

/-- `M_o` is measurable in the centre, the sample and the shifts. -/
private theorem cwk_mMo [SFinite e.shift] (hG : ∀ i, Measurable fun y => G y i) (s : ℝ)
    (A : Finset (Fin e.m)) : Measurable fun q : ((ℝ × ℝ) × e.Sample) × (Fin e.m → ℝ) =>
      clipWeak_Mo e ψ b G s q.1.2 A q.2 q.1.1 :=
  cwk_mMo' (cwk_stm e A) (fun j => (cwk_mCopyMean e A j).comp
    (measurable_fst.snd.prodMk measurable_snd)) measurable_fst.fst hG ψ b s _

/-- `J_o` is measurable in the centre, the sample and the shifts. -/
private theorem cwk_mJo [SFinite e.shift] (hG : ∀ i, Measurable fun y => G y i) (s : ℝ)
    (A : Finset (Fin e.m)) : Measurable fun q : ((ℝ × ℝ) × e.Sample) × (Fin e.m → ℝ) =>
      clipWeak_Jo e ψ b G s q.1.2 A q.2 q.1.1 :=
  cwk_mJo' (cwk_stm e A) (fun j => (cwk_mCopyMean e A j).comp
    (measurable_fst.snd.prodMk measurable_snd)) measurable_fst.fst hG ψ b s _

/-- The lost weight is measurable in the centre, the sample and the shifts. -/
private theorem cwk_mDif (hG : ∀ i, Measurable fun y => G y i) (A : Finset (Fin e.m)) :
    Measurable fun q : ((ℝ × ℝ) × e.Sample) × (Fin e.m → ℝ) =>
      clipWeak_dif e G q.1.2 A q.2 q.1.1 := by
  have hX := cwk_stm e A
  unfold clipWeak_dif
  exact Finset.measurable_sum _ fun j _ => (measurable_const.mul
    ((hG j).comp measurable_fst.fst)).mul
    (Finset.measurable_sum _ fun i _ => (cwk_mW hX j i).mul measurable_const)

variable {β : ℝ} (hψ : IsLogLip β ψ) (hG0 : ∀ y i, 0 ≤ G y i) (hG1 : ∀ y i, G y i ≤ 15)
include hψ hG0 hG1

/-- `0 ≤ M_o ≤ 240 C_μ² N¹⁰` at nonnegative strengths for `0 ≤ g ≤ 15` and `|μ_j| ≤ C_μ`. -/
private theorem cwk_Mo_le (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {Cμ : ℝ} {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ)
    (hμ : ∀ j, ‖e.copyMean w A y' j‖ ≤ Cμ) (s : ℝ) (y : ℝ × ℝ) :
    0 ≤ clipWeak_Mo e ψ b G s w A y' y ∧
      clipWeak_Mo e ψ b G s w A y' y ≤ 240 * Cμ ^ 2 * ((e.N : ℝ) ^ 2) ^ 5 := by
  have hS := (e.state_unitary hτ0 hτ1 hw A y').1
  have ho := fun i k => cwk_one_le hψ b hG0 hG1 s y i k
  have hU : ∀ i k, ‖((e.state w A y' - 1) * Matrix.diagonal (fun j =>
      (copyOmega e.τ (e.closed A) j : ℂ) * e.copyMean w A y' j) * (e.state w A y' - 1)) i k‖ ≤
      (e.N : ℝ) ^ 2 * (4 * Cμ) := fun i k => by
    rw [cwk_U_apply]
    refine (norm_sum_le _ _).trans (cwk_sum_le fun j => ?_)
    have hω := cwk_omega_le e hτ0 hτ1 A j
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hω.1]
    have h1 := cwk_sub_one_le hS i j; have h2 := cwk_sub_one_le hS j k
    have h3 : copyOmega e.τ (e.closed A) j * ‖e.copyMean w A y' j‖ ≤ Cμ := by
      nlinarith [norm_nonneg (e.copyMean w A y' j), hμ j]
    have h4 := mul_nonneg hω.1 (norm_nonneg (e.copyMean w A y' j))
    have := mul_le_mul (mul_le_mul h1 h3 h4 zero_le_two) h2 (norm_nonneg _) (by linarith)
    linarith
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (ho i k).1 (sq_nonneg _), ?_⟩
  refine (cwk_sum_le (B := (e.N : ℝ) ^ 2 * (15 * (e.N : ℝ) ^ 2 * ((e.N : ℝ) ^ 2 * (4 * Cμ)) ^ 2))
    fun i => cwk_sum_le (B := 15 * (e.N : ℝ) ^ 2 * ((e.N : ℝ) ^ 2 * (4 * Cμ)) ^ 2)
      fun k => ?_).trans (le_of_eq (by ring))
  exact mul_le_mul (ho i k).2 (pow_le_pow_left₀ (norm_nonneg _) (hU i k) 2) (sq_nonneg _)
    (by positivity)

/-- `0 ≤ J_o ≤ 120 C_μ N¹⁰` at nonnegative strengths for `0 ≤ g ≤ 15` and `|μ_j| ≤ C_μ`. -/
private theorem cwk_Jo_le (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {Cμ : ℝ} {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ)
    (hμ : ∀ j, ‖e.copyMean w A y' j‖ ≤ Cμ) (s : ℝ) (y : ℝ × ℝ) :
    0 ≤ clipWeak_Jo e ψ b G s w A y' y ∧
      clipWeak_Jo e ψ b G s w A y' y ≤ 120 * Cμ * ((e.N : ℝ) ^ 2) ^ 5 := by
  have hS := (e.state_unitary hτ0 hτ1 hw A y').1
  set S := e.state w A y'
  have ho := fun i k => cwk_one_le hψ b hG0 hG1 s y i k
  have hW := cwk_W_nonneg S
  have hP := cwk_P_nonneg S
  have hb : ∀ j, 0 ≤ (∑ k, scatW S j k * oneWeight ψ b G s y j k) +
      scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * oneWeight ψ b G s y i k ∧
      (∑ k, scatW S j k * oneWeight ψ b G s y j k) +
      scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * oneWeight ψ b G s y i k ≤
      (e.N : ℝ) ^ 2 * (4 * (15 * (e.N : ℝ) ^ 2)) +
        4 * (e.N : ℝ) ^ 2 * ((e.N : ℝ) ^ 2 * ((e.N : ℝ) ^ 2 * (15 * (e.N : ℝ) ^ 2))) := fun j => by
    have h1 : ∑ k, scatW S j k * oneWeight ψ b G s y j k ≤
        (e.N : ℝ) ^ 2 * (4 * (15 * (e.N : ℝ) ^ 2)) :=
      cwk_sum_le fun k => mul_le_mul (cwk_W_le_four hS j k) (ho j k).2 (ho j k).1 (by norm_num)
    have h2 : ∑ i, ∑ k, scatP S j i * scatP S j k * oneWeight ψ b G s y i k ≤
        (e.N : ℝ) ^ 2 * ((e.N : ℝ) ^ 2 * (15 * (e.N : ℝ) ^ 2)) :=
      cwk_sum_le fun i => cwk_sum_le fun k => by
        have := mul_le_mul (mul_le_mul (cwk_P_le_one S j i) (cwk_P_le_one S j k) (hP j k)
          zero_le_one) (ho i k).2 (ho i k).1 (by norm_num)
        linarith
    have h20 : 0 ≤ ∑ i, ∑ k, scatP S j i * scatP S j k * oneWeight ψ b G s y i k :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (hP j i) (hP j k)) (ho i k).1
    have h10 : 0 ≤ ∑ k, scatW S j k * oneWeight ψ b G s y j k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hW j k) (ho j k).1
    have h3 := mul_le_mul (cwk_alpha_le hS j) h2 h20 (by positivity)
    exact ⟨add_nonneg h10 (mul_nonneg (cwk_alpha_nonneg S j) h20), by linarith⟩
  have hCμ : 0 ≤ Cμ := (norm_nonneg _).trans (hμ 0)
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (cwk_omega_le e hτ0 hτ1 A j).1
    (norm_nonneg _)) (hb j).1, ?_⟩
  refine (cwk_sum_le (B := Cμ * ((e.N : ℝ) ^ 2 * (4 * (15 * (e.N : ℝ) ^ 2)) +
    4 * (e.N : ℝ) ^ 2 * ((e.N : ℝ) ^ 2 * ((e.N : ℝ) ^ 2 * (15 * (e.N : ℝ) ^ 2)))))
      fun j => ?_).trans
    ?_
  · have hω := cwk_omega_le e hτ0 hτ1 A j
    have h3 : copyOmega e.τ (e.closed A) j * ‖e.copyMean w A y' j‖ ≤ Cμ := by
      nlinarith [norm_nonneg (e.copyMean w A y' j), hμ j]
    exact mul_le_mul h3 (hb j).2 (hb j).1 hCμ
  · have hN1 : (1 : ℝ) ≤ (e.N : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne e.N)
    have hN : (1 : ℝ) ≤ (e.N : ℝ) ^ 2 := one_le_pow₀ hN1
    have h4 : ((e.N : ℝ) ^ 2) ^ 4 ≤ ((e.N : ℝ) ^ 2) ^ 5 := pow_le_pow_right₀ hN (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 60 * Cμ)]

omit hψ in
/-- `0 ≤` the lost weight `≤ 60 N⁶` at nonnegative strengths for `0 ≤ g ≤ 15`. -/
private theorem cwk_dif_le (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) (y : ℝ × ℝ) :
    0 ≤ clipWeak_dif e G w A y' y ∧ clipWeak_dif e G w A y' y ≤ 60 * ((e.N : ℝ) ^ 2) ^ 3 := by
  have hS := (e.state_unitary hτ0 hτ1 hw A y').1
  have hr : ∀ j, 0 ≤ ∑ i, scatW (e.state w A y') j i * ‖siteVec e.N i - siteVec e.N j‖ ^ 2 ∧
      ∑ i, scatW (e.state w A y') j i * ‖siteVec e.N i - siteVec e.N j‖ ^ 2 ≤
        (e.N : ℝ) ^ 2 * (4 * (e.N : ℝ) ^ 2) := fun j =>
    ⟨Finset.sum_nonneg fun i _ => mul_nonneg (cwk_W_nonneg _ j i) (sq_nonneg _),
      cwk_sum_le fun i => mul_le_mul (cwk_W_le_four hS j i) (cwk_r_sq_le i j) (sq_nonneg _)
        (by norm_num)⟩
  have hω := cwk_omega_le e hτ0 hτ1 A
  unfold clipWeak_dif
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (by linarith [(hω j).2])
    (hG0 y j)) (hr j).1, (cwk_sum_le (B := 15 * ((e.N : ℝ) ^ 2 * (4 * (e.N : ℝ) ^ 2)))
      fun j => ?_).trans (le_of_eq (by ring))⟩
  have h1 : (1 - copyOmega e.τ (e.closed A) j) * G y j ≤ 15 := by
    nlinarith [(hω j).1, (hω j).2, hG0 y j, hG1 y j]
  exact mul_le_mul h1 (hr j).2 (hr j).1 (by norm_num)

end Feed

/-! ### Changing the profile time within one step -/

section Shift

variable {N : ℕ} [NeZero N] {β : ℝ} {ψ : ℝ → ℝ}

/-- `ψ(u − c) ≤ 2 ψ(u − c')` when `e^{β|c - c'|} ≤ 2`. -/
private theorem cwk_psi_two (hψ : IsLogLip β ψ) {c c' : ℝ} (h : Real.exp (β * |c - c'|) ≤ 2)
    (u : ℝ) : ψ (u - c) ≤ 2 * ψ (u - c') := by
  have h1 := cwk_psi_le hψ (u - c) (u - c')
  rw [show u - c - (u - c') = c' - c by ring, abs_sub_comm] at h1
  nlinarith [hψ.pos (u - c')]

/-- `u_c(r) ≤ 2 u_{c'}(r)` when `e^{β|c - c'|} ≤ 2`. -/
private theorem cwk_profU_two (hψ : IsLogLip β ψ) {c c' : ℝ} (h : Real.exp (β * |c - c'|) ≤ 2)
    (r : ℝ) : profU ψ c r ≤ 2 * profU ψ c' r := by
  unfold profU
  split_ifs
  · have := cwk_psi_two hψ h (Real.logb 2 r); nlinarith [sq_nonneg r]
  · simp

/-- `ψ_c(r) ≤ 2 ψ_{c'}(r)` when `e^{β|c - c'|} ≤ 2`. -/
private theorem cwk_profPsi_two (hψ : IsLogLip β ψ) {c c' : ℝ}
    (h : Real.exp (β * |c - c'|) ≤ 2) (r : ℝ) : profPsi ψ c r ≤ 2 * profPsi ψ c' r := by
  unfold profPsi
  split_ifs
  · exact cwk_psi_two hψ h (Real.logb 2 r)
  · simp

/-- `𝒲_ϑ` of (43.37) with the weights `g_j` and the profile `u_c` is at most twice `𝒲_ϑ` with the
weights `ω_j g_j` and the profile `u_{c'}` plus twice the lost weight
`Σ_j (1 − ω_j) g_j Σ_i W_{ji} r_{ij}²`, for `ω_j ≤ 1` and `e^{β|c - c'|} ≤ 2`. -/
private theorem cwk_weak_split (S : Matrix (Site N) (Site N) ℂ) {g ω : Site N → ℝ}
    (hg : ∀ j, 0 ≤ g j) (hω : ∀ j, ω j ≤ 1) (R : Site N → ℝ) (hψ : IsLogLip β ψ) {c c' : ℝ}
    (h : Real.exp (β * |c - c'|) ≤ 2) (a cl C₀ ϑ : ℝ) :
    clipWeak S g R ψ c a cl C₀ ϑ ≤ 2 * clipWeak S (fun j => ω j * g j) R ψ c' a cl C₀ ϑ +
      2 * ∑ j, (1 - ω j) * g j * ∑ i, scatW S j i * ‖siteVec N i - siteVec N j‖ ^ 2 := by
  unfold clipWeak
  calc _ ≤ ∑ j, ∑ i, (2 * (if a ≤ rowQR (scatW S) (R j) j ∧
        cl * R j ≤ ‖siteVec N i - siteVec N j‖ ∧ ‖siteVec N i - siteVec N j‖ ≤ C₀ * R j ∧
        rowQR (scatW S) (R j) i ≤ ϑ ∧ wH (scatW S) i j ≤ ϑ then
        ω j * g j * scatW S j i * profU ψ c' ‖siteVec N i - siteVec N j‖ else 0) +
        2 * ((1 - ω j) * g j * (scatW S j i * ‖siteVec N i - siteVec N j‖ ^ 2))) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by
          have hu := cwk_profU_two hψ h ‖siteVec N i - siteVec N j‖
          have hu0 := cwk_profU_bounds hψ c' ‖siteVec N i - siteVec N j‖
          have hW := cwk_W_nonneg S j i
          have h1 : 0 ≤ (1 - ω j) * g j := mul_nonneg (by linarith [hω j]) (hg j)
          split_ifs
          · have h2 := mul_le_mul_of_nonneg_left hu (mul_nonneg (hg j) hW)
            have h3 := mul_le_mul_of_nonneg_left hu0.2 (mul_nonneg h1 hW)
            nlinarith
          · have := mul_nonneg h1 (mul_nonneg hW (sq_nonneg ‖siteVec N i - siteVec N j‖))
            linarith
    _ = _ := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Integrability on the box of `G_{m,y}` times the sum defining `Z'_{ψ,≥}`. -/
private theorem cwk_Z_int {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (m : ℕ)
    (y : ℝ × ℝ) (S : Matrix (Site N) (Site N) ℂ) (ψ : ℝ → ℝ) (c rs : ℝ) :
    IntegrableOn (fun x => gKer N m g y x * ∑ j ∈ Finset.univ.filter
      (fun j => rs ^ 2 ≤ rowEn (scatW S) (siteVec N) j / scatAlpha S j),
      (∑ i, scatP S j i * profPsi ψ c ‖siteVec N i - siteVec N j‖) *
        rowZ (scatW S) (sphereTest N (2 ^ m) x) j) (torusBox N) := by
  have hc : ∀ j, Continuous fun x => rowZ (scatW S) (sphereTest N (2 ^ m) x) j := fun j => by
    have h : ∀ k, Continuous fun x => scatW S j k •
        (sphereTest N (2 ^ m) x k - sphereTest N (2 ^ m) x j) := fun k =>
      ((cwk_test_cont N _ k).sub (cwk_test_cont N _ j)).const_smul (scatW S j k)
    exact ((continuous_finsetSum _ fun k _ => h k).norm.pow 2).div_const _
  exact cwk_G_int hg m y (continuous_finsetSum _ fun j _ => continuous_const.mul (hc j))

/-- `Z'_{ψ,≥}` at the profile `c` is at most twice its value at `c'` when `e^{β|c - c'|} ≤ 2`. -/
private theorem cwk_Z_two {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (m : ℕ)
    (y : ℝ × ℝ) (S : Matrix (Site N) (Site N) ℂ) (hψ : IsLogLip β ψ) {c c' : ℝ}
    (h : Real.exp (β * |c - c'|) ≤ 2) (rs : ℝ) :
    clipZ N m g y S ψ c rs ≤ 2 * clipZ N m g y S ψ c' rs := by
  simp only [clipZ, testAt]
  rw [← integral_const_mul]
  refine setIntegral_mono_on (cwk_Z_int hg m y S ψ c rs)
    ((cwk_Z_int hg m y S ψ c' rs).const_mul 2) (cwk_box_meas N) fun x _ => ?_
  have hG0 := (cwk_G_bound hg m y x).1
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hG0
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hZ0 : 0 ≤ rowZ (scatW S) (sphereTest N (2 ^ m) x) j :=
    div_nonneg (sq_nonneg _) (cwk_alpha_nonneg S j)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hZ0
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := cwk_profPsi_two hψ h ‖siteVec N i - siteVec N j‖
  nlinarith [cwk_P_nonneg S j i]

/-- `Z_j = |D_j|²/α_j ≤ 4c²α_j` when all `|f_k| ≤ c`. -/
private theorem cwk_rowZ_le (S : Matrix (Site N) (Site N) ℂ) {f : Site N → EuclideanSpace ℝ (Fin 5)}
    {c : ℝ} (hf : ∀ k, ‖f k‖ ≤ c) (j : Site N) :
    rowZ (scatW S) f j ≤ 4 * c ^ 2 * scatAlpha S j := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hf j)
  have hα := cwk_alpha_nonneg S j
  have hD : ‖rowCent (scatW S) f j‖ ≤ 2 * c * scatAlpha S j := by
    unfold rowCent
    refine (norm_sum_le _ _).trans ?_
    rw [scatAlpha, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cwk_W_nonneg S j k)]
    have := (norm_sub_le (f k) (f j)).trans (add_le_add (hf k) (hf j))
    nlinarith [cwk_W_nonneg S j k]
  unfold rowZ
  change ‖rowCent (scatW S) f j‖ ^ 2 / scatAlpha S j ≤ _
  rcases hα.eq_or_lt with h0 | h0
  · rw [← h0, div_zero, mul_zero]
  · rw [div_le_iff₀ h0]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hD 2]

/-- `0 ≤ Z'_{ψ,≥} ≤ C₀L⁻² · 64 c_R² N⁶` at a unitary state. -/
private theorem cwk_Z_le {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (m : ℕ)
    (y : ℝ × ℝ) {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hψ : IsLogLip β ψ) (c rs : ℝ) :
    0 ≤ clipZ N m g y S ψ c rs ∧ clipZ N m g y S ψ c rs ≤
      C₀ / L ^ 2 * ((N : ℝ) ^ 2 * (16 * sphereC N (2 ^ m) ^ 2 * (N : ℝ) ^ 2)) * (N : ℝ) ^ 2 := by
  have hT : ∀ x k, ‖sphereTest N (2 ^ m) x k‖ ≤ |sphereC N (2 ^ m)| := fun x k => by
    unfold sphereTest; rw [sphere_norm_stereo]
  have hP1 : ∀ j, 0 ≤ ∑ i, scatP S j i * profPsi ψ c ‖siteVec N i - siteVec N j‖ ∧
      ∑ i, scatP S j i * profPsi ψ c ‖siteVec N i - siteVec N j‖ ≤ 1 := fun j => by
    have hp : ∀ i, 0 ≤ profPsi ψ c ‖siteVec N i - siteVec N j‖ ∧
        profPsi ψ c ‖siteVec N i - siteVec N j‖ ≤ 1 := fun i => by
      unfold profPsi; split_ifs
      · exact ⟨(hψ.pos _).le, hψ.le_one _⟩
      · exact ⟨le_rfl, zero_le_one⟩
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (cwk_P_nonneg S j i) (hp i).1, ?_⟩
    calc _ ≤ ∑ i, scatP S j i := Finset.sum_le_sum fun i _ =>
          mul_le_of_le_one_right (cwk_P_nonneg S j i) (hp i).2
      _ ≤ 1 := cwk_sum_P_le S j
  set Φ : ℝ × ℝ → ℝ := fun x => ∑ j ∈ Finset.univ.filter
      (fun j => rs ^ 2 ≤ rowEn (scatW S) (siteVec N) j / scatAlpha S j),
      (∑ i, scatP S j i * profPsi ψ c ‖siteVec N i - siteVec N j‖) *
        rowZ (scatW S) (sphereTest N (2 ^ m) x) j with hΦ
  have hZ0 : ∀ x j, 0 ≤ rowZ (scatW S) (sphereTest N (2 ^ m) x) j := fun x j =>
    div_nonneg (sq_nonneg _) (cwk_alpha_nonneg S j)
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hP1 j).1 (hZ0 x j)
  have hΦ1 : ∀ x, Φ x ≤ (N : ℝ) ^ 2 * (16 * sphereC N (2 ^ m) ^ 2 * (N : ℝ) ^ 2) := fun x => by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => mul_nonneg (hP1 j).1 (hZ0 x j)).trans (cwk_sum_le fun j => ?_)
    have h1 := cwk_rowZ_le S (hT x) j
    rw [sq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_left (cwk_alpha_le hS j)
      (by positivity : (0 : ℝ) ≤ 4 * sphereC N (2 ^ m) ^ 2)
    have h3 := mul_le_mul (hP1 j).2 (h1.trans h2) (hZ0 x j) zero_le_one
    linarith
  have hG := cwk_G_bound hg m y
  have hC0 : 0 ≤ C₀ / L ^ 2 := (hG 0).1.trans (hG 0).2
  have hfin := cwk_box_finite N
  simp only [clipZ, testAt]
  change 0 ≤ ∫ x in torusBox N, gKer N m g y x * Φ x ∧
    ∫ x in torusBox N, gKer N m g y x * Φ x ≤ _
  refine ⟨setIntegral_nonneg (cwk_box_meas N) fun x _ => mul_nonneg (hG x).1 (hΦ0 x), ?_⟩
  calc ∫ x in torusBox N, gKer N m g y x * Φ x ≤
        ∫ _x in torusBox N,
          C₀ / L ^ 2 * ((N : ℝ) ^ 2 * (16 * sphereC N (2 ^ m) ^ 2 * (N : ℝ) ^ 2)) :=
        setIntegral_mono_on (cwk_Z_int hg m y S ψ c rs) (integrable_const _) (cwk_box_meas N)
          fun x _ => mul_le_mul (hG x).2 (hΦ1 x) (hΦ0 x) hC0
    _ = _ := by rw [setIntegral_const, cwk_box_vol, smul_eq_mul, mul_comm]

end Shift

/-! ### The count event, the telescoping identity and the majorant of the grid integral -/

/-- On the count event, `1 − ω_j ≤ 4e^{−T}` at every node `k ≤ n` for `τ ≤ e^{−2T}`. -/
private theorem cwk_omega_good (e : Experiment) {n : ℕ} {T : ℝ} (hT : 2 ≤ T) (hτ0 : 0 < e.τ)
    (hτe : e.τ ≤ Real.exp (-(2 * T))) (hncp : 0 < e.ncp) {c : ClockSpace (Fin 1) n e.m}
    (hc : c ∈ entropyLink_Good e T) {k : ℕ} (hk : k ≤ n) (j : Site e.N) :
    1 - copyOmega e.τ (e.closed (clockRung c k)) j ≤ 4 * Real.exp (-T) := by
  have hn := cwk_good_count e hc hk j
  set n' : ℝ := (openCount (e.closed (clockRung c k)) j : ℝ) with hn'
  have hncp' : (0 : ℝ) < e.ncp := by exact_mod_cast hncp
  have hE : Real.exp (-(2 * T)) = Real.exp (-T) * Real.exp (-T) := by
    rw [← Real.exp_add]; ring_nf
  have hET : Real.exp (-T) ≤ 1 / 4 := by
    have h1 : Real.exp (-T) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (2 : ℝ)
      nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos 1,
        show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    linarith
  have hE0 := Real.exp_pos (-T)
  have hτ1 : e.τ ≤ 1 / 16 := by nlinarith
  have hβ : copyBeta e.τ e.ncp * e.ncp = 1 - e.τ := by
    unfold copyBeta; field_simp
  have hβ0 : 0 ≤ copyBeta e.τ e.ncp := div_nonneg (by linarith) hncp'.le
  have hβn : (1 - e.τ) * Real.exp (-T) / 2 < copyBeta e.τ e.ncp * n' := by
    have := mul_lt_mul_of_pos_left hn (show 0 < copyBeta e.τ e.ncp by
      unfold copyBeta; exact div_pos (by linarith) hncp')
    nlinarith
  have ht : 0 < e.τ + copyBeta e.τ e.ncp * n' := by nlinarith
  unfold copyOmega copyP copyT
  rw [← hn']
  rw [show 1 - n' * (copyBeta e.τ e.ncp / (e.τ + copyBeta e.τ e.ncp * n')) =
    e.τ / (e.τ + copyBeta e.τ e.ncp * n') by
      rw [eq_div_iff ht.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ ht.ne']; ring,
    div_le_iff₀ ht]
  nlinarith

/-- `−Σ_{k<j} h_k 𝓛F_k ≤ F(A_0, y_0, s_0) + Σ_{k<j} |F(A_k, y_k, s_{k+1}) − F(A_k, y_k, s_k)|`
`+ |R_j|` for `F ≥ 0`, with `R_j` the compensated jump sum. -/
private theorem cwk_path {ι : Type*} {n m : ℕ} (g : GridNodes n)
    (ν : Fin m → Measure ℝ) {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ}
    (hF : ∀ A y s, 0 ≤ F A y s) (j : ℕ) (c : ClockSpace ι n m) :
    -(∑ k ∈ Finset.range j, clockStep g k * clockGen ν F (clockRung c k) (clockY c k)
      (clockTime g (k + 1))) ≤ F (clockRung c 0) (clockY c 0) (clockTime g 0) +
      (∑ k ∈ Finset.range j, |clockDrift g F k c|) +
      |∑ k ∈ Finset.range j, (clockJump g F k c - clockStep g k * clockGen ν F (clockRung c k)
        (clockY c k) (clockTime g (k + 1)))| := by
  have htel : ∑ k ∈ Finset.range j, (clockJump g F k c + clockDrift g F k c) =
      F (clockRung c j) (clockY c j) (clockTime g j) -
        F (clockRung c 0) (clockY c 0) (clockTime g 0) := by
    rw [← Finset.sum_range_sub (fun k => F (clockRung c k) (clockY c k) (clockTime g k)) j]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold clockJump clockDrift; ring
  rw [Finset.sum_add_distrib] at htel
  rw [Finset.sum_sub_distrib]
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range j) => le_abs_self (clockDrift g F k c)
  have h2 := le_abs_self ((∑ k ∈ Finset.range j, clockJump g F k c) - ∑ k ∈ Finset.range j,
    clockStep g k * clockGen ν F (clockRung c k) (clockY c k) (clockTime g (k + 1)))
  have h3 := hF (clockRung c j) (clockY c j) (clockTime g j)
  linarith

section Major

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- The grid integral of a nonnegative family is at most `V⁻¹ ∫ Σ_k h_k M_k` for jointly integrable
majorants `M_k` of `1_{𝒜_y} H_k` at nonnegative strengths. -/
private theorem cwk_cInt_le (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    {H : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ} (hH0 : ∀ k y ω, 0 ≤ H k y ω) {j : ℕ}
    {M : ℕ → (ℝ × ℝ) × e.GridΩ ng → ℝ}
    (hMi : ∀ k < j, Integrable (M k) (entropyLink_Joint e hν gr))
    (hHM : ∀ k < j, ∀ (y : ℝ × ℝ) (ω : e.GridΩ ng), (∀ x, 0 ≤ ω.1.2 x) →
      (𝒜 y).indicator (H k y) ω ≤ M k (y, ω)) :
    e.cInt hν gr 𝒜 H j ≤
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, ∑ k ∈ Finset.range j, clockStep gr k * M k p
        ∂entropyLink_Joint e hν gr := by
  have := cwk_grid_sfin e hν gr hmass
  have := cwk_grid_fin e hν gr hmass
  have := cwk_box_finite e.N
  unfold Experiment.cInt
  rw [integral_finsetSum _ fun k hk => (hMi k (Finset.mem_range.1 hk)).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [integral_const_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (cwk_step_nonneg gr k)
  unfold Experiment.cAvg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [integral_prod _ (hMi k hk')]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => integral_nonneg fun ω =>
    Set.indicator_nonneg (fun ω _ => hH0 k y ω) ω) (hMi k hk').integral_prod_left ?_
  filter_upwards [(hMi k hk').prod_right_ae] with y hy
  refine integral_mono_of_nonneg (ae_of_all _ fun ω =>
    Set.indicator_nonneg (fun ω _ => hH0 k y ω) ω) hy ?_
  filter_upwards [cwk_ae_grid e hν gr] with ω hω using hHM k hk' y ω hω

end Major

/-! ### Centre integrals at a fixed state -/

section CentreInt

variable {N : ℕ} [NeZero N] {CG L : ℝ} {G : ℝ × ℝ → Site N → ℝ}

omit [NeZero N] in
/-- `y ↦ g_i(y)` is integrable on the box for a spread kernel. -/
private theorem cwk_Gint (hG : IsSpreadKernel N CG L G) (i : Site N) :
    Integrable (fun y => G y i) (volume.restrict (torusBox N)) := by
  have := cwk_box_finite N
  refine Integrable.of_bound (hG.meas i).aestronglyMeasurable (CG / L ^ 2)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (hG.nonneg y i)]; exact hG.le y i

/-- `∫_y d(S, g u_s) dy = Σ_{ik} W_{ik} u_s(r_{ik})` for a spread kernel. -/
private theorem cwk_intY_one (hG : IsSpreadKernel N CG L G) (S : Matrix (Site N) (Site N) ℂ)
    (ψ b : ℝ → ℝ) (s : ℝ) :
    Integrable (fun y => wEnergy S (oneWeight ψ b G s y)) (volume.restrict (torusBox N)) ∧
      ∫ y in torusBox N, wEnergy S (oneWeight ψ b G s y) =
        ∑ i, ∑ k, scatW S i k * profU ψ (b s) ‖siteVec N i - siteVec N k‖ := by
  have hi : ∀ i k, Integrable (fun y => scatW S i k * oneWeight ψ b G s y i k)
      (volume.restrict (torusBox N)) := fun i k =>
    ((cwk_Gint hG i).mul_const _).const_mul _
  unfold wEnergy
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => hi i k]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold oneWeight
  rw [integral_const_mul, integral_mul_const, hG.mass i, one_mul]

/-- `∫_y d(S, g u_s) dy ≤ d(S)` for a spread kernel and a log-Lipschitz profile. -/
private theorem cwk_intY_le (hG : IsSpreadKernel N CG L G) (S : Matrix (Site N) (Site N) ℂ)
    {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b : ℝ → ℝ) (s : ℝ) :
    ∫ y in torusBox N, wEnergy S (oneWeight ψ b G s y) ≤ transEnergy S := by
  rw [(cwk_intY_one hG S ψ b s).2, cwk_transEnergy_eq]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (cwk_profU_bounds hψ _ _).2 (cwk_W_nonneg S i k)

/-- `∫_y ℱ(S, v_y) dy ≤ 3ℓ Σ_{ik} W_{ik} u_s(r_{ik})` at a unitary state for a spread kernel
with `g ≤ 15`. -/
private theorem cwk_intY_F (hG : IsSpreadKernel N CG L G) (hG1 : ∀ y i, G y i ≤ 15)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) {β : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsLogLip β ψ) (b : ℝ → ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) (L₀ s : ℝ) :
    ∫ y in torusBox N, clipF S (clipV ψ b G L₀ s y) ϑ ≤
      3 * Real.log ϑ⁻¹ * ∑ i, ∑ k, scatW S i k * profU ψ (b s) ‖siteVec N i - siteVec N k‖ := by
  have := cwk_box_finite N
  have hX : ∀ i k, Measurable fun _ : ℝ × ℝ => S i k := fun _ _ => measurable_const
  have hm := cwk_mClipF (X := fun _ : ℝ × ℝ => S) hX
    (fun i k => cwk_mClipV (ψ := ψ) (b := b) hG.meas L₀ s i k) ϑ
  have hI : Integrable (fun y => clipF S (clipV ψ b G L₀ s y) ϑ) (volume.restrict (torusBox N)) :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact cwk_F_le hψ b hG.nonneg hG1 hϑ hϑe hS L₀ s y)
  have h1 := cwk_intY_one hG S ψ b s
  rw [← h1.2, ← integral_const_mul]
  exact integral_mono hI (h1.1.const_mul _) fun y =>
    (clipF_bounds S hϑ hϑe hψ b G hG.nonneg L₀ s s y).2.1

end CentreInt

/-- `∫_y` of the lost weight is `Σ_j (1 − ω_j) Σ_i W_{ji} r_{ij}²` for a spread kernel. -/
private theorem cwk_intY_dif (e : Experiment) {CG L : ℝ} {G : ℝ × ℝ → Site e.N → ℝ}
    (hG : IsSpreadKernel e.N CG L G) (w : e.Sample) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) :
    Integrable (fun y => clipWeak_dif e G w A y' y) (volume.restrict (torusBox e.N)) ∧
      ∫ y in torusBox e.N, clipWeak_dif e G w A y' y = ∑ j, (1 - copyOmega e.τ (e.closed A) j) *
        ∑ i, scatW (e.state w A y') j i * ‖siteVec e.N i - siteVec e.N j‖ ^ 2 := by
  have hi : ∀ j, Integrable (fun y => (1 - copyOmega e.τ (e.closed A) j) * G y j *
      ∑ i, scatW (e.state w A y') j i * ‖siteVec e.N i - siteVec e.N j‖ ^ 2)
      (volume.restrict (torusBox e.N)) := fun j =>
    ((cwk_Gint hG j).const_mul _).mul_const _
  unfold clipWeak_dif
  refine ⟨integrable_finsetSum _ fun j _ => hi j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hi j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, integral_const_mul, hG.mass j, mul_one]

section Joint2

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- `∫ f ≤ ∫ B` on the joint law when `∫_y f(y, ω) dy ≤ B(ω)` at nonnegative strengths. -/
private theorem cwk_joint_le (hmass : e.law Set.univ ≤ 1) {f : (ℝ × ℝ) × e.GridΩ ng → ℝ}
    (hf : Integrable f (entropyLink_Joint e hν gr)) {B : e.GridΩ ng → ℝ}
    (hB : Integrable B (e.gridLaw hν gr))
    (h : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∫ y in torusBox e.N, f (y, ω) ≤ B ω) :
    ∫ p, f p ∂entropyLink_Joint e hν gr ≤ ∫ ω, B ω ∂e.gridLaw hν gr := by
  have hV0 : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have := cwk_box_finite e.N
  have := cwk_grid_fin e hν gr hmass
  have := cwk_grid_sfin e hν gr hmass
  have hg : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => ((e.N : ℝ) ^ 2)⁻¹ * B p.2)
      (entropyLink_Joint e hν gr) :=
    (hB.comp_snd (volume.restrict (torusBox e.N))).const_mul _
  refine (cwk_mono_y e hν gr hmass hf hg fun ω hω _ _ => ?_).trans_eq ?_
  · dsimp only
    rw [setIntegral_const, cwk_box_vol, smul_eq_mul, mul_inv_cancel_left₀ hV0.ne']
    exact h ω hω
  · rw [cwk_int_snd e hν gr hmass (fun ω => ((e.N : ℝ) ^ 2)⁻¹ * B ω), integral_const_mul,
      mul_inv_cancel_left₀ hV0.ne']

/-- `⟨⟨c H⟩⟩ = c ⟨⟨H⟩⟩`. -/
private theorem cwk_cInt_smul (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (H : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ)
    (c : ℝ) (j : ℕ) :
    e.cInt hν gr 𝒜 (fun k y ω => c * H k y ω) j = c * e.cInt hν gr 𝒜 H j := by
  unfold Experiment.cInt Experiment.cAvg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ y ω, (𝒜 y).indicator (fun ω => c * H k y ω) ω = c * (𝒜 y).indicator (H k y) ω :=
    fun y ω => by
      by_cases hm : ω ∈ 𝒜 y
      · simp [Set.indicator_of_mem hm]
      · simp [Set.indicator_of_notMem hm]
  simp only [h, integral_const_mul]
  ring

end Joint2

/-! ### The pointwise bound at one node -/

/-- `𝒲_ϑ ≥ 0` for nonnegative weights. -/
private theorem cwk_weak_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
    {g : Site N → ℝ} (hg : ∀ j, 0 ≤ g j) (R : Site N → ℝ) {β : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsLogLip β ψ) (c a cl C₀ ϑ : ℝ) : 0 ≤ clipWeak S g R ψ c a cl C₀ ϑ := by
  unfold clipWeak
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (hg j) (cwk_W_nonneg S j i)) (cwk_profU_bounds hψ _ _).1
  · exact le_rfl

/-- `D_w` at the profile `c` is at most twice `D_w` at `c'` when `e^{β|b(s) − b(s')|} ≤ 2`. -/
private theorem cwk_Dw_two {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {β : ℝ}
    {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b : ℝ → ℝ) {G : ℝ × ℝ → Site N → ℝ}
    (hG0 : ∀ y i, 0 ≤ G y i) {s s' : ℝ} (h : Real.exp (β * |b s - b s'|) ≤ 2) (y : ℝ × ℝ) :
    wEnergy S (oneWeight ψ b G s y) ≤ 2 * wEnergy S (oneWeight ψ b G s' y) :=
  cwk_wEnergy_mono S fun i k => by
    unfold oneWeight
    have := mul_le_mul_of_nonneg_left (cwk_profU_two hψ h ‖siteVec N i - siteVec N k‖) (hG0 y i)
    linarith

/-- The generator bound of (43.29) and the transfer (43.37) combine, after the ω-replacement and
the change of profile time, into the node bound of §43.3.8. -/
private theorem cwk_point {gen Tri W' Wk dif D1 Dk Z1 Zk Er Mo Jo ε ℓ β ct Ca Ct Cg : ℝ}
    (hgen : gen ≤ Tri + Cg * D1 + Cg * ℓ * (Er + √(D1 * Mo) + Jo) + ε)
    (htr : Tri ≤ -(ct * ℓ * W') + Ca * (1 + β * ℓ) * D1 + Ct * ℓ * (√(D1 * Z1) + Er))
    (hW : Wk ≤ 2 * W' + 2 * dif) (hD : D1 ≤ 2 * Dk) (hZ : Z1 ≤ 2 * Zk) (hD1 : 0 ≤ D1)
    (hZ1 : 0 ≤ Z1) (hMo : 0 ≤ Mo) (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β) (hct : 0 ≤ ct) (hCa : 0 ≤ Ca)
    (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg) :
    ct * ℓ * Wk ≤ 2 * -gen + 4 * (Cg + Ca) * (1 + β * ℓ) * Dk + 4 * Ct * ℓ * √(Dk * Zk) +
      2 * (Cg + Ct) * ℓ * Er + 4 * Cg * ℓ * √(Dk * Mo) + 2 * Cg * ℓ * Jo + 2 * ε +
      2 * ct * ℓ * dif := by
  have hDk : 0 ≤ Dk := by linarith
  have h1 : √(D1 * Z1) ≤ 2 * √(Dk * Zk) := by
    calc √(D1 * Z1) ≤ √(4 * (Dk * Zk)) :=
          Real.sqrt_le_sqrt (by nlinarith [mul_le_mul hD hZ hZ1 (by linarith)])
      _ = 2 * √(Dk * Zk) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have h2 : √(D1 * Mo) ≤ 2 * √(Dk * Mo) := by
    calc √(D1 * Mo) ≤ √(4 * (Dk * Mo)) :=
          Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_right hD hMo, mul_nonneg hDk hMo])
      _ = 2 * √(Dk * Mo) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hβℓ : 0 ≤ β * ℓ := mul_nonneg hβ hℓ
  have h3 : Cg * D1 + Ca * (1 + β * ℓ) * D1 ≤ 2 * (Cg + Ca) * (1 + β * ℓ) * Dk := by
    have := mul_le_mul_of_nonneg_left hD (mul_nonneg (add_nonneg hCg hCa)
      (by linarith : (0 : ℝ) ≤ 1 + β * ℓ))
    nlinarith [mul_nonneg (mul_nonneg hCg hβℓ) hD1]
  have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCt hℓ)
  have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hCg hℓ)
  have h6 := mul_le_mul_of_nonneg_left hW (mul_nonneg hct hℓ)
  nlinarith

section Stage

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)
variable {ψ b : ℝ → ℝ} {G : ℝ × ℝ → Site e.N → ℝ}

/-- `D_w` at node `k` is jointly measurable. -/
private theorem cwk_jD (hG : ∀ i, Measurable fun y => G y i) (s : ℝ) (k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => wEnergy (e.nodeS p.2 k) (oneWeight ψ b G s p.1) :=
  cwk_grid_meas e (H := fun y w A y' => wEnergy (e.state w A y') (oneWeight ψ b G s y))
    (fun A => cwk_mWEnergy (cwk_stm e A) fun i _ =>
      ((hG i).comp measurable_fst.fst).mul measurable_const) k

/-- `Z'_{ψ,≥}` at node `k` is jointly measurable. -/
private theorem cwk_jZ {C L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C L g) (m : ℕ)
    (c r : ℝ) (k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => clipZ e.N m g p.1 (e.nodeS p.2 k) ψ c r :=
  cwk_grid_meas e (H := fun y w A y' => clipZ e.N m g y (e.state w A y') ψ c r)
    (fun A => cwk_mClipZ hg measurable_fst.fst (cwk_stm e A) m ψ c r) k

/-- `E_sp` at node `k` is jointly measurable. -/
private theorem cwk_jE (hG : ∀ i, Measurable fun y => G y i) (L₀ s Δ : ℝ) (k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => clipErr (e.nodeS p.2 k) ψ b G L₀ s Δ p.1 :=
  cwk_grid_meas e (H := fun y w A y' => clipErr (e.state w A y') ψ b G L₀ s Δ y)
    (fun A => cwk_mClipErr hG measurable_fst.fst (cwk_stm e A) L₀ s Δ) k

include hν in
/-- `M_o` at node `k` is jointly measurable. -/
private theorem cwk_jMo (hG : ∀ i, Measurable fun y => G y i) (s : ℝ) (k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      clipWeak_Mo e ψ b G s p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) p.1 :=
  cwk_grid_meas e (H := fun y w A y' => clipWeak_Mo e ψ b G s w A y' y)
    (fun A => cwk_mMo e hG s A) k

include hν in
/-- `J_o` at node `k` is jointly measurable. -/
private theorem cwk_jJo (hG : ∀ i, Measurable fun y => G y i) (s : ℝ) (k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      clipWeak_Jo e ψ b G s p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) p.1 :=
  cwk_grid_meas e (H := fun y w A y' => clipWeak_Jo e ψ b G s w A y' y)
    (fun A => cwk_mJo e hG s A) k

/-- The lost weight at node `k` is jointly measurable. -/
private theorem cwk_jDf (hG : ∀ i, Measurable fun y => G y i) (k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      clipWeak_dif e G p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) p.1 :=
  cwk_grid_meas e (H := fun y w A y' => clipWeak_dif e G w A y' y)
    (fun A => cwk_mDif e hG A) k

/-- `ℱ` at node `k` is jointly measurable. -/
private theorem cwk_jF (hG : ∀ i, Measurable fun y => G y i) (L₀ ϑ s : ℝ) (k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      clipWeak_F e ψ b G L₀ ϑ p.2.1 p.1 (clockRung p.2.2 k) (clockY p.2.2 k) s :=
  cwk_grid_meas e (H := fun y w A y' => clipWeak_F e ψ b G L₀ ϑ w y A y' s)
    (fun A => cwk_Fm e ψ b G L₀ ϑ hG A s) k

end Stage

/-- `E_sp ≥ 0` for `Δ ≥ 0` and nonnegative weights. -/
private theorem cwk_err_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {β : ℝ}
    {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b : ℝ → ℝ) {G : ℝ × ℝ → Site N → ℝ}
    (hG0 : ∀ y i, 0 ≤ G y i) (L₀ s : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (y : ℝ × ℝ) :
    0 ≤ clipErr S ψ b G L₀ s Δ y := by
  have hW := cwk_W_nonneg S
  have hP := cwk_P_nonneg S
  have hu := fun r : ℝ => (cwk_profU_bounds hψ (b s) r).1
  unfold clipErr
  dsimp only
  refine add_nonneg (add_nonneg (mul_nonneg hΔ (Finset.sum_nonneg fun j _ => mul_nonneg (hG0 y j)
    (Finset.sum_nonneg fun k _ => mul_nonneg (hW j k) (sq_nonneg _)))) (Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hW i j)
    (hP j k)) (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (mul_nonneg (abs_nonneg _) (add_nonneg (add_nonneg (hu _) (hu _)) (hu _))))))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg
    (mul_nonneg (hW i j) (abs_nonneg _)) (add_nonneg
      (Finset.sum_nonneg fun k _ => mul_nonneg (hP i k) (hu _))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hP j k) (hu _))))

/-- `√(xy) ≤ x + y` for `x, y ≥ 0`. -/
private theorem cwk_sqrt_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x * y) ≤ x + y := by
  have h := cwk_amgm hx hy one_pos
  rw [one_mul, div_one, ← Real.sqrt_mul hx] at h
  linarith

/-- `κ √(xy) ≤ κt/2 · x + κ/(2t) · y` for `κ, x, y ≥ 0` and `t > 0`. -/
private theorem cwk_amgm' {κ x y t : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    κ * √(x * y) ≤ κ * t / 2 * x + κ / (2 * t) * y := by
  have h := cwk_amgm hx hy ht
  rw [← Real.sqrt_mul hx] at h
  have h2 := mul_le_mul_of_nonneg_left h hκ
  have h3 : κ * ((t * x + y / t) / 2) = κ * t / 2 * x + κ / (2 * t) * y := by
    field_simp
  linarith

/-- If `X ≤ κ(t a + b/t)/2` for all `t > 0`, then `X ≤ κ √a √b`. -/
private theorem cwk_sqrt_of_amgm' {X κ a b : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → X ≤ κ * t / 2 * a + κ / (2 * t) * b) : X ≤ κ * (√a * √b) := by
  have h1 := cwk_sqrt_of_amgm (X := X) (mul_nonneg hκ ha) (mul_nonneg hκ hb) fun t ht => by
    refine (h t ht).trans_eq ?_
    field_simp
  rw [Real.sqrt_mul hκ, Real.sqrt_mul hκ] at h1
  have := Real.mul_self_sqrt hκ
  calc X ≤ √κ * √a * (√κ * √b) := h1
    _ = √κ * √κ * (√a * √b) := by ring
    _ = κ * (√a * √b) := by rw [this]

/-- Linearity of the integral for six scaled terms, a constant and one more scaled term. -/
private theorem cwk_int8 {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f₁ f₂ f₃ f₄ f₅ f₆ f₈ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) (h₆ : Integrable f₆ μ)
    (h₈ : Integrable f₈ μ) (c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ) :
    ∫ x, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x + c₆ * f₆ x + c₇ +
      c₈ * f₈ x) ∂μ = c₁ * ∫ x, f₁ x ∂μ + c₂ * ∫ x, f₂ x ∂μ + c₃ * ∫ x, f₃ x ∂μ +
      c₄ * ∫ x, f₄ x ∂μ + c₅ * ∫ x, f₅ x ∂μ + c₆ * ∫ x, f₆ x ∂μ + c₇ * μ.real Set.univ +
      c₈ * ∫ x, f₈ x ∂μ := by
  have i1 := h₁.const_mul c₁
  have i2 := h₂.const_mul c₂
  have i3 := h₃.const_mul c₃
  have i4 := h₄.const_mul c₄
  have i5 := h₅.const_mul c₅
  have i6 := h₆.const_mul c₆
  have i7 := integrable_const (μ := μ) c₇
  have i8 := h₈.const_mul c₈
  rw [integral_add (f := fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x +
      c₆ * f₆ x + c₇) ((((((i1.add i2).add i3).add i4).add i5).add i6).add i7) i8,
    integral_add (f := fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x +
      c₆ * f₆ x) (((((i1.add i2).add i3).add i4).add i5).add i6) i7,
    integral_add (f := fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x)
      ((((i1.add i2).add i3).add i4).add i5) i6,
    integral_add (f := fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x)
      (((i1.add i2).add i3).add i4) i5,
    integral_add (f := fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) ((i1.add i2).add i3) i4,
    integral_add (f := fun x => c₁ * f₁ x + c₂ * f₂ x) (i1.add i2) i3, integral_add i1 i2,
    integral_const, smul_eq_mul, mul_comm (μ.real Set.univ)]
  simp only [integral_const_mul]

section Stage2

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- The indicator of the event `𝒜` times an integrable function is integrable. -/
private theorem cwk_ind_int' {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    {H : ℝ × ℝ → e.GridΩ ng → ℝ}
    (hi : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => H p.1 p.2) (entropyLink_Joint e hν gr)) :
    Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => (𝒜 p.1).indicator (H p.1) p.2)
      (entropyLink_Joint e hν gr) := by
  have h : (fun p : (ℝ × ℝ) × e.GridΩ ng => (𝒜 p.1).indicator (H p.1) p.2) =
      {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator fun p => H p.1 p.2 := by
    funext p
    by_cases hp : p.2 ∈ 𝒜 p.1
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem
        (show p ∈ {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} from hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem
        (show p ∉ {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} from hp)]
  rw [h]
  exact hi.indicator h𝒜

/-- A jointly measurable function bounded at nonnegative strengths is integrable in the centre. -/
private theorem cwk_yint {f : (ℝ × ℝ) × e.GridΩ ng → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ p : (ℝ × ℝ) × e.GridΩ ng, (∀ x, 0 ≤ p.2.1.2 x) → |f p| ≤ B) (ω : e.GridΩ ng)
    (hω : ∀ x, 0 ≤ ω.1.2 x) : Integrable (fun y => f (y, ω)) (volume.restrict (torusBox e.N)) := by
  have := cwk_box_finite e.N
  exact Integrable.of_bound (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    B (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb (y, ω) hω)

end Stage2

section Stage3

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)
variable {ψ b : ℝ → ℝ} {G : ℝ × ℝ → Site e.N → ℝ}

set_option maxHeartbeats 1000000 in
-- the nine node terms are integrated one by one on the joint law
/-- The integration of §43.3.8 [step:FF8] on the grid for abstract node terms: a node bound
`c W ≤ −2𝓛F + R_k`, the pathwise identity and the centre integrals of the node terms give the
bound on the grid integral of `W`. -/
private theorem cwk_integrate (hmass : e.law Set.univ ≤ 1) {j₀ : ℕ}
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    {W D Z E M Jo F Gn Dr : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ} {P0 R : ℝ × ℝ → e.GridΩ ng → ℝ}
    {TE FJ : ℕ → e.GridΩ ng → ℝ} {Bd B0 : e.GridΩ ng → ℝ}
    {c κ₀ κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ ε Ce Cg cF cB : ℝ} (hc : 0 ≤ c) (hκ₂ : 0 ≤ κ₂)
    (hκ₃ : 0 ≤ κ₃) (hκ₄ : 0 ≤ κ₄) (hκ₅ : 0 ≤ κ₅) (hκ₆ : 0 ≤ κ₆) (hε : 0 ≤ ε) (hCg : 0 ≤ Cg)
    (iD : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => D k p.1 p.2) (entropyLink_Joint e hν gr))
    (iZ : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => Z k p.1 p.2) (entropyLink_Joint e hν gr))
    (iE : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => E k p.1 p.2) (entropyLink_Joint e hν gr))
    (iM : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => M k p.1 p.2) (entropyLink_Joint e hν gr))
    (iJ : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => Jo k p.1 p.2)
      (entropyLink_Joint e hν gr))
    (iF : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => F k p.1 p.2) (entropyLink_Joint e hν gr))
    (iG : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => Gn k p.1 p.2)
      (entropyLink_Joint e hν gr))
    (iS1 : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => √(D k p.1 p.2 * Z k p.1 p.2))
      (entropyLink_Joint e hν gr))
    (iS2 : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => √(D k p.1 p.2 * M k p.1 p.2))
      (entropyLink_Joint e hν gr))
    (iP0 : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => P0 p.1 p.2) (entropyLink_Joint e hν gr))
    (iR : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => |R p.1 p.2|) (entropyLink_Joint e hν gr))
    (iTE : ∀ k, Integrable (TE k) (e.gridLaw hν gr))
    (iFJ : ∀ k, Integrable (FJ k) (e.gridLaw hν gr))
    (iBd : Integrable Bd (e.gridLaw hν gr)) (iB0 : Integrable B0 (e.gridLaw hν gr))
    (hW0 : ∀ k y ω, 0 ≤ W k y ω) (hD0 : ∀ k y ω, 0 ≤ D k y ω)
    (hZ0 : ∀ k y (ω : e.GridΩ ng), (∀ x, 0 ≤ ω.1.2 x) → 0 ≤ Z k y ω)
    (hE0 : ∀ k y (ω : e.GridΩ ng), (∀ x, 0 ≤ ω.1.2 x) → 0 ≤ E k y ω)
    (hM0 : ∀ k y (ω : e.GridΩ ng), (∀ x, 0 ≤ ω.1.2 x) → 0 ≤ M k y ω)
    (hJ0 : ∀ k y (ω : e.GridΩ ng), (∀ x, 0 ≤ ω.1.2 x) → 0 ≤ Jo k y ω)
    (hF0 : ∀ k y (ω : e.GridΩ ng), (∀ x, 0 ≤ ω.1.2 x) → 0 ≤ F k y ω)
    (hP0 : ∀ y ω, 0 ≤ P0 y ω)
    (hTE0 : ∀ k (ω : e.GridΩ ng), (∀ x, 0 ≤ ω.1.2 x) → 0 ≤ TE k ω)
    (hFJ0 : ∀ k (ω : e.GridΩ ng), (∀ x, 0 ≤ ω.1.2 x) → 0 ≤ FJ k ω)
    (hpt : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀, ∀ y : ℝ × ℝ,
      c * W k y ω ≤ 2 * -Gn k y ω + κ₁ * D k y ω + κ₂ * √(D k y ω * Z k y ω) + κ₃ * E k y ω +
        κ₄ * √(D k y ω * M k y ω) + κ₅ * Jo k y ω + ε + κ₆ * F k y ω)
    (hpath : ∀ y (ω : e.GridΩ ng), (∀ x, 0 ≤ ω.1.2 x) →
      -(∑ k ∈ Finset.range j₀, clockStep gr k * Gn k y ω) ≤
        P0 y ω + (∑ k ∈ Finset.range j₀, |Dr k y ω|) + |R y ω|)
    (hdr : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀, ∀ y,
      2 * |Dr k y ω| ≤ clockStep gr k * (κ₀ * D k y ω))
    (hiE : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀,
      ∫ y in torusBox e.N, E k y ω ≤ Ce * TE k ω)
    (hiD : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀, ∫ y in torusBox e.N, D k y ω ≤ TE k ω)
    (hiM : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀,
      ∫ y in torusBox e.N, M k y ω ≤ Cg * FJ k ω)
    (hiJ : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀,
      ∫ y in torusBox e.N, Jo k y ω ≤ Cg * FJ k ω)
    (hiF : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀,
      ∫ y in torusBox e.N, F k y ω ≤ cF * TE k ω + cB * Bd ω)
    (hiP : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∫ y in torusBox e.N, P0 y ω ≤ B0 ω) :
    c * e.cInt hν gr 𝒜 W j₀ ≤ (κ₁ + κ₀) * e.cInt hν gr 𝒜 D j₀ +
      κ₂ * (√(e.cInt hν gr 𝒜 D j₀) * √(e.cInt hν gr 𝒜 Z j₀)) +
      2 * (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, B0 ω ∂e.gridLaw hν gr) +
      (κ₃ * Ce + κ₆ * cF) * (∑ k ∈ Finset.range j₀, clockStep gr k *
        (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, TE k ω ∂e.gridLaw hν gr)) +
      κ₄ * (√(∑ k ∈ Finset.range j₀, clockStep gr k *
        (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, TE k ω ∂e.gridLaw hν gr)) *
        √(Cg * ∑ k ∈ Finset.range j₀, clockStep gr k *
          (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, FJ k ω ∂e.gridLaw hν gr))) +
      κ₅ * Cg * (∑ k ∈ Finset.range j₀, clockStep gr k *
        (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, FJ k ω ∂e.gridLaw hν gr)) +
      ε * clockTime gr j₀ + κ₆ * cB * ((e.N : ℝ) ^ 2)⁻¹ * (∫ ω, Bd ω ∂e.gridLaw hν gr) *
        clockTime gr j₀ +
      2 * (((e.N : ℝ) ^ 2)⁻¹ * ∫ p, |R p.1 p.2| ∂entropyLink_Joint e hν gr) := by
  have := cwk_μ_fin e hν gr hmass
  have := cwk_grid_fin e hν gr hmass
  have := cwk_grid_sfin e hν gr hmass
  have := cwk_box_finite e.N
  have hV0 : (0 : ℝ) < (e.N : ℝ) ^ 2 :=
    pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) 2
  have hVi : (0 : ℝ) ≤ ((e.N : ℝ) ^ 2)⁻¹ := inv_nonneg.2 hV0.le
  set J := entropyLink_Joint e hν gr with hJ
  set RHS : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ := fun k y ω =>
    2 * -Gn k y ω + κ₁ * D k y ω + κ₂ * √(D k y ω * Z k y ω) + κ₃ * E k y ω +
      κ₄ * √(D k y ω * M k y ω) + κ₅ * Jo k y ω + ε + κ₆ * F k y ω with hRHS
  have iRHS : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => RHS k p.1 p.2) J := fun k =>
    ((((((((iG k).neg.const_mul 2).add ((iD k).const_mul κ₁)).add ((iS1 k).const_mul κ₂)).add
      ((iE k).const_mul κ₃)).add ((iS2 k).const_mul κ₄)).add ((iJ k).const_mul κ₅)).add
      (integrable_const ε)).add ((iF k).const_mul κ₆)
  have iMk : ∀ k < j₀, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
      (𝒜 p.1).indicator (RHS k p.1) p.2) J := fun k _ => cwk_ind_int' e hν gr h𝒜 (iRHS k)
  have hA : c * e.cInt hν gr 𝒜 W j₀ ≤ ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, ∑ k ∈ Finset.range j₀,
      clockStep gr k * (𝒜 p.1).indicator (RHS k p.1) p.2 ∂J := by
    rw [← cwk_cInt_smul e hν gr 𝒜 W c j₀]
    refine cwk_cInt_le e hν gr hmass 𝒜 (H := fun k y ω => c * W k y ω)
      (M := fun k p => (𝒜 p.1).indicator (RHS k p.1) p.2)
      (fun k y ω => mul_nonneg hc (hW0 k y ω)) iMk ?_
    intro k hk y ω hω
    by_cases h : ω ∈ 𝒜 y
    · simp only [Set.indicator_of_mem h]; exact hpt ω hω k hk y
    · simp only [Set.indicator_of_notMem h, le_refl]
  set DN := ∑ k ∈ Finset.range j₀, clockStep gr k *
    (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, TE k ω ∂e.gridLaw hν gr) with hDN
  set EN := ∑ k ∈ Finset.range j₀, clockStep gr k *
    (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, FJ k ω ∂e.gridLaw hν gr) with hEN
  set MR := ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, |R p.1 p.2| ∂J with hMR
  set IB := ((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, B0 ω ∂e.gridLaw hν gr with hIB
  have hI0 : ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, P0 p.1 p.2 ∂J ≤ IB :=
    mul_le_mul_of_nonneg_left (cwk_joint_le e hν gr hmass iP0 iB0 hiP) hVi
  have key : ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ → c * e.cInt hν gr 𝒜 W j₀ ≤
      (κ₁ + κ₀ + κ₂ * t₁ / 2) * e.cInt hν gr 𝒜 D j₀ + κ₂ / (2 * t₁) * e.cInt hν gr 𝒜 Z j₀ +
        2 * IB + (κ₃ * Ce + κ₄ * t₂ / 2 + κ₆ * cF) * DN + (κ₄ / (2 * t₂) * Cg + κ₅ * Cg) * EN +
        ε * clockTime gr j₀ + κ₆ * cB * ((e.N : ℝ) ^ 2)⁻¹ * (∫ ω, Bd ω ∂e.gridLaw hν gr) *
          clockTime gr j₀ + 2 * MR := by
    intro t₁ t₂ ht₁ ht₂
    set Y : ℕ → (ℝ × ℝ) × e.GridΩ ng → ℝ := fun k p =>
      (κ₁ + κ₀ + κ₂ * t₁ / 2) * (𝒜 p.1).indicator (D k p.1) p.2 +
        κ₂ / (2 * t₁) * (𝒜 p.1).indicator (Z k p.1) p.2 + κ₃ * E k p.1 p.2 +
        κ₄ * t₂ / 2 * D k p.1 p.2 + κ₄ / (2 * t₂) * M k p.1 p.2 + κ₅ * Jo k p.1 p.2 + ε +
        κ₆ * F k p.1 p.2 with hY
    have iA : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => (𝒜 p.1).indicator (D k p.1) p.2)
        J := fun k => cwk_ind_int' e hν gr h𝒜 (H := D k) (iD k)
    have iB : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => (𝒜 p.1).indicator (Z k p.1) p.2)
        J := fun k => cwk_ind_int' e hν gr h𝒜 (H := Z k) (iZ k)
    have iY : ∀ k, Integrable (Y k) J := fun k =>
      ((((((((iA k).const_mul _).add ((iB k).const_mul _)).add ((iE k).const_mul _)).add
        ((iD k).const_mul _)).add ((iM k).const_mul _)).add ((iJ k).const_mul _)).add
        (integrable_const ε)).add ((iF k).const_mul _)
    have hpw : ∀ p : (ℝ × ℝ) × e.GridΩ ng, (∀ x, 0 ≤ p.2.1.2 x) →
        ∑ k ∈ Finset.range j₀, clockStep gr k * (𝒜 p.1).indicator (RHS k p.1) p.2 ≤
          2 * P0 p.1 p.2 + 2 * |R p.1 p.2| + ∑ k ∈ Finset.range j₀, clockStep gr k * Y k p := by
      rintro ⟨y, ω⟩ hω
      dsimp only at hω ⊢
      by_cases h : ω ∈ 𝒜 y
      · have hk : ∀ k ∈ Finset.range j₀, clockStep gr k * (𝒜 y).indicator (RHS k y) ω ≤
            -(2 * (clockStep gr k * Gn k y ω)) + clockStep gr k * Y k (y, ω) -
              2 * |Dr k y ω| := fun k hk' => by
          have hk := Finset.mem_range.1 hk'
          have hs := cwk_step_nonneg gr k
          have a1 := cwk_amgm' hκ₂ (hD0 k y ω) (hZ0 k y ω hω) ht₁
          have a2 := cwk_amgm' hκ₄ (hD0 k y ω) (hM0 k y ω hω) ht₂
          have hin : κ₁ * D k y ω + κ₂ * √(D k y ω * Z k y ω) + κ₃ * E k y ω +
              κ₄ * √(D k y ω * M k y ω) + κ₅ * Jo k y ω + ε + κ₆ * F k y ω + κ₀ * D k y ω ≤
              (κ₁ + κ₀ + κ₂ * t₁ / 2) * D k y ω + κ₂ / (2 * t₁) * Z k y ω +
                κ₃ * E k y ω + κ₄ * t₂ / 2 * D k y ω + κ₄ / (2 * t₂) * M k y ω +
                κ₅ * Jo k y ω + ε + κ₆ * F k y ω := by linarith
          have hmul := mul_le_mul_of_nonneg_left hin hs
          have hd := hdr ω hω k hk y
          have hY' : Y k (y, ω) = (κ₁ + κ₀ + κ₂ * t₁ / 2) * D k y ω +
              κ₂ / (2 * t₁) * Z k y ω + κ₃ * E k y ω + κ₄ * t₂ / 2 * D k y ω +
              κ₄ / (2 * t₂) * M k y ω + κ₅ * Jo k y ω + ε + κ₆ * F k y ω := by
            simp only [hY, Set.indicator_of_mem h]
          rw [Set.indicator_of_mem h, hY']
          change clockStep gr k * (2 * -Gn k y ω + κ₁ * D k y ω + κ₂ * √(D k y ω * Z k y ω) +
            κ₃ * E k y ω + κ₄ * √(D k y ω * M k y ω) + κ₅ * Jo k y ω + ε +
            κ₆ * F k y ω) ≤ _
          linarith
        have hs := Finset.sum_le_sum hk
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum] at hs
        linarith [hpath y ω hω]
      · have hk : ∀ k ∈ Finset.range j₀, clockStep gr k * (𝒜 y).indicator (RHS k y) ω ≤
            clockStep gr k * Y k (y, ω) := fun k _ => by
          rw [Set.indicator_of_notMem h, mul_zero]
          refine mul_nonneg (cwk_step_nonneg gr k) ?_
          simp only [hY, Set.indicator_of_notMem h, mul_zero, zero_add]
          have := mul_nonneg hκ₃ (hE0 k y ω hω)
          have := mul_nonneg (by positivity : (0 : ℝ) ≤ κ₄ * t₂ / 2) (hD0 k y ω)
          have := mul_nonneg (by positivity : (0 : ℝ) ≤ κ₄ / (2 * t₂)) (hM0 k y ω hω)
          have := mul_nonneg hκ₅ (hJ0 k y ω hω)
          have := mul_nonneg hκ₆ (hF0 k y ω hω)
          linarith
        have hs := Finset.sum_le_sum hk
        linarith [abs_nonneg (R y ω), hP0 y ω]
    have hC : ∫ p, ∑ k ∈ Finset.range j₀, clockStep gr k * (𝒜 p.1).indicator (RHS k p.1) p.2 ∂J ≤
        ∫ p, (2 * P0 p.1 p.2 + 2 * |R p.1 p.2| +
          ∑ k ∈ Finset.range j₀, clockStep gr k * Y k p) ∂J :=
      integral_mono_ae (integrable_finsetSum _ fun k hk =>
          (iMk k (Finset.mem_range.1 hk)).const_mul (clockStep gr k))
        (((iP0.const_mul 2).add (iR.const_mul 2)).add
          (integrable_finsetSum _ fun k _ => (iY k).const_mul (clockStep gr k)))
        (by filter_upwards [cwk_ae_μ e hν gr hmass] with p hp using hpw p hp)
    have hMaj : ∫ p, (2 * P0 p.1 p.2 + 2 * |R p.1 p.2| +
          ∑ k ∈ Finset.range j₀, clockStep gr k * Y k p) ∂J =
        2 * ∫ p, P0 p.1 p.2 ∂J + 2 * ∫ p, |R p.1 p.2| ∂J +
          ∑ k ∈ Finset.range j₀, clockStep gr k * ∫ p, Y k p ∂J := by
      rw [integral_add (f := fun p => 2 * P0 p.1 p.2 + 2 * |R p.1 p.2|)
          ((iP0.const_mul 2).add (iR.const_mul 2))
          (integrable_finsetSum _ fun k _ => (iY k).const_mul (clockStep gr k)),
        integral_add (iP0.const_mul 2) (iR.const_mul 2), integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun k _ => (iY k).const_mul (clockStep gr k)]
      simp only [integral_const_mul]
    have hFk : ∀ k < j₀, ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, Y k p ∂J ≤
        (κ₁ + κ₀ + κ₂ * t₁ / 2) * e.cAvg hν gr 𝒜 (D k) + κ₂ / (2 * t₁) * e.cAvg hν gr 𝒜 (Z k) +
          (κ₃ * Ce + κ₄ * t₂ / 2 + κ₆ * cF) * (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, TE k ω ∂e.gridLaw hν gr) +
          (κ₄ / (2 * t₂) * Cg + κ₅ * Cg) * (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, FJ k ω ∂e.gridLaw hν gr) +
          ε + κ₆ * cB * ((e.N : ℝ) ^ 2)⁻¹ * (∫ ω, Bd ω ∂e.gridLaw hν gr) := by
      intro k hk
      have hYi : ∫ p, Y k p ∂J =
          (κ₁ + κ₀ + κ₂ * t₁ / 2) * ∫ p, (𝒜 p.1).indicator (D k p.1) p.2 ∂J +
            κ₂ / (2 * t₁) * ∫ p, (𝒜 p.1).indicator (Z k p.1) p.2 ∂J +
            κ₃ * ∫ p, E k p.1 p.2 ∂J + κ₄ * t₂ / 2 * ∫ p, D k p.1 p.2 ∂J +
            κ₄ / (2 * t₂) * ∫ p, M k p.1 p.2 ∂J + κ₅ * ∫ p, Jo k p.1 p.2 ∂J +
            ε * J.real Set.univ + κ₆ * ∫ p, F k p.1 p.2 ∂J :=
        cwk_int8 (iA k) (iB k) (iE k) (iD k) (iM k) (iJ k) (iF k) _ _ _ _ _ _ _ _
      have eA := cwk_cAvg_eq e hν gr hmass 𝒜 (D k) (iA k)
      have eB := cwk_cAvg_eq e hν gr hmass 𝒜 (Z k) (iB k)
      have hE' := cwk_joint_le e hν gr hmass (iE k) ((iTE k).const_mul Ce)
        fun ω hω => hiE ω hω k hk
      have hD' := cwk_joint_le e hν gr hmass (iD k) (iTE k) fun ω hω => hiD ω hω k hk
      have hM' := cwk_joint_le e hν gr hmass (iM k) ((iFJ k).const_mul Cg)
        fun ω hω => hiM ω hω k hk
      have hJ' := cwk_joint_le e hν gr hmass (iJ k) ((iFJ k).const_mul Cg)
        fun ω hω => hiJ ω hω k hk
      have iTB : Integrable (fun ω => cF * TE k ω + cB * Bd ω) (e.gridLaw hν gr) :=
        ((iTE k).const_mul cF).add (iBd.const_mul cB)
      have hF' := cwk_joint_le e hν gr hmass (iF k) iTB fun ω hω => hiF ω hω k hk
      rw [integral_add ((iTE k).const_mul _) (iBd.const_mul _), integral_const_mul,
        integral_const_mul] at hF'
      rw [integral_const_mul] at hE' hM' hJ'
      have hR := cwk_μ_real e hν gr hmass
      rw [hYi]
      have f1 := congrArg (fun x => (κ₁ + κ₀ + κ₂ * t₁ / 2) * x) eA
      have f2 := congrArg (fun x => κ₂ / (2 * t₁) * x) eB
      have f3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE' hVi) hκ₃
      have f4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD' hVi)
        (by positivity : (0 : ℝ) ≤ κ₄ * t₂ / 2)
      have f5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM' hVi)
        (by positivity : (0 : ℝ) ≤ κ₄ / (2 * t₂))
      have f6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ' hVi) hκ₅
      have f7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hVi) hε
      rw [inv_mul_cancel₀ hV0.ne'] at f7
      have f8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF' hVi) hκ₆
      linarith
    have hsum := Finset.sum_le_sum fun k (hk : k ∈ Finset.range j₀) =>
      mul_le_mul_of_nonneg_left (hFk k (Finset.mem_range.1 hk)) (cwk_step_nonneg gr k)
    have hS : ∑ k ∈ Finset.range j₀, clockStep gr k *
        ((κ₁ + κ₀ + κ₂ * t₁ / 2) * e.cAvg hν gr 𝒜 (D k) + κ₂ / (2 * t₁) * e.cAvg hν gr 𝒜 (Z k) +
          (κ₃ * Ce + κ₄ * t₂ / 2 + κ₆ * cF) * (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, TE k ω ∂e.gridLaw hν gr) +
          (κ₄ / (2 * t₂) * Cg + κ₅ * Cg) * (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, FJ k ω ∂e.gridLaw hν gr) +
          ε + κ₆ * cB * ((e.N : ℝ) ^ 2)⁻¹ * (∫ ω, Bd ω ∂e.gridLaw hν gr)) =
        (κ₁ + κ₀ + κ₂ * t₁ / 2) * e.cInt hν gr 𝒜 D j₀ + κ₂ / (2 * t₁) * e.cInt hν gr 𝒜 Z j₀ +
          (κ₃ * Ce + κ₄ * t₂ / 2 + κ₆ * cF) * DN + (κ₄ / (2 * t₂) * Cg + κ₅ * Cg) * EN +
          ε * clockTime gr j₀ + κ₆ * cB * ((e.N : ℝ) ^ 2)⁻¹ * (∫ ω, Bd ω ∂e.gridLaw hν gr) *
            clockTime gr j₀ := by
      rw [hDN, hEN, Experiment.cInt, Experiment.cInt, ← cwk_step_sum gr j₀]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hdist : ((e.N : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.range j₀, clockStep gr k * ∫ p, Y k p ∂J =
        ∑ k ∈ Finset.range j₀, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ * ∫ p, Y k p ∂J) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hC' := mul_le_mul_of_nonneg_left (hC.trans_eq hMaj) hVi
    rw [mul_add, mul_add, hdist] at hC'
    have : ((e.N : ℝ) ^ 2)⁻¹ * (2 * ∫ p, P0 p.1 p.2 ∂J) =
        2 * (((e.N : ℝ) ^ 2)⁻¹ * ∫ p, P0 p.1 p.2 ∂J) := by ring
    have : ((e.N : ℝ) ^ 2)⁻¹ * (2 * ∫ p, |R p.1 p.2| ∂J) = 2 * MR := by
      rw [hMR]; ring
    linarith
  have hcI0 : ∀ H : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ, (∀ k y (ω : e.GridΩ ng), (∀ x, 0 ≤ ω.1.2 x) →
      0 ≤ H k y ω) → 0 ≤ e.cInt hν gr 𝒜 H j₀ := fun H hH =>
    Finset.sum_nonneg fun k _ => mul_nonneg (cwk_step_nonneg gr k) (mul_nonneg hVi
      (integral_nonneg fun y => integral_nonneg_of_ae (by
        filter_upwards [cwk_ae_grid e hν gr] with ω hω
        by_cases h : ω ∈ 𝒜 y
        · rw [Set.indicator_of_mem h]; exact hH k y ω hω
        · rw [Set.indicator_of_notMem h]; exact le_rfl)))
  have hbD := hcI0 D fun k y ω _ => hD0 k y ω
  have hbZ := hcI0 Z hZ0
  have hDN0 : 0 ≤ DN := Finset.sum_nonneg fun k _ => mul_nonneg (cwk_step_nonneg gr k)
    (mul_nonneg hVi (integral_nonneg_of_ae (by
      filter_upwards [cwk_ae_grid e hν gr] with ω hω using hTE0 k ω hω)))
  have hEN0 : 0 ≤ Cg * EN := mul_nonneg hCg (Finset.sum_nonneg fun k _ =>
    mul_nonneg (cwk_step_nonneg gr k) (mul_nonneg hVi (integral_nonneg_of_ae (by
      filter_upwards [cwk_ae_grid e hν gr] with ω hω using hFJ0 k ω hω))))
  have h1 : ∀ t₂ : ℝ, 0 < t₂ → c * e.cInt hν gr 𝒜 W j₀ -
      ((κ₁ + κ₀) * e.cInt hν gr 𝒜 D j₀ + 2 * IB + (κ₃ * Ce + κ₆ * cF) * DN + κ₅ * Cg * EN +
        ε * clockTime gr j₀ + κ₆ * cB * ((e.N : ℝ) ^ 2)⁻¹ * (∫ ω, Bd ω ∂e.gridLaw hν gr) *
          clockTime gr j₀ + 2 * MR) -
      (κ₄ * t₂ / 2 * DN + κ₄ / (2 * t₂) * (Cg * EN)) ≤
      κ₂ * (√(e.cInt hν gr 𝒜 D j₀) * √(e.cInt hν gr 𝒜 Z j₀)) := fun t₂ ht₂ =>
    cwk_sqrt_of_amgm' hκ₂ hbD hbZ fun t₁ ht₁ => by
      have := key t₁ t₂ ht₁ ht₂
      have e1 : (κ₄ / (2 * t₂) * Cg + κ₅ * Cg) * EN =
          κ₄ / (2 * t₂) * (Cg * EN) + κ₅ * Cg * EN := by ring
      linarith
  have h2 := cwk_sqrt_of_amgm' (X := c * e.cInt hν gr 𝒜 W j₀ -
      ((κ₁ + κ₀) * e.cInt hν gr 𝒜 D j₀ + 2 * IB + (κ₃ * Ce + κ₆ * cF) * DN + κ₅ * Cg * EN +
        ε * clockTime gr j₀ + κ₆ * cB * ((e.N : ℝ) ^ 2)⁻¹ * (∫ ω, Bd ω ∂e.gridLaw hν gr) *
          clockTime gr j₀ + 2 * MR) -
      κ₂ * (√(e.cInt hν gr 𝒜 D j₀) * √(e.cInt hν gr 𝒜 Z j₀))) hκ₄ hDN0 hEN0
    fun t₂ ht₂ => by linarith [h1 t₂ ht₂]
  linarith

set_option maxHeartbeats 1000000 in
-- the nine node terms of §43.3.8 are integrated one by one on the joint law
/-- §43.3.8 [step:FF8] on the grid: the node bound, integrated over the centre, the sample and
the clocks together with the pathwise identity for the clipped entropy. -/
private theorem cwk_stage (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hncp : 0 < e.ncp) {m : ℕ} {Cd Ld : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N Cd Ld g)
    {L : ℝ} (hG : IsSpreadKernel e.N 15 L G) (hG1 : ∀ y i, G y i ≤ 15) {β ν : ℝ}
    {rs : ℝ → ℝ} (hψ : IsLogLip β ψ) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hϑe : ϑ ≤ Real.exp (-1)) (L₀ : ℝ) {Δ' : ℝ} (hΔ' : 0 ≤ Δ') {j₀ : ℕ}
    (Rad : ℕ → ℝ × ℝ → e.GridΩ ng → Site e.N → ℝ) (a cl C₀ : ℝ) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    {ct κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ ε Ce Cg Cμ T : ℝ} (hct : 0 < ct) (hκ₂ : 0 ≤ κ₂)
    (hκ₃ : 0 ≤ κ₃) (hκ₄ : 0 ≤ κ₄) (hκ₅ : 0 ≤ κ₅) (hκ₆ : 0 ≤ κ₆) (hε : 0 ≤ ε) (hCg : 0 ≤ Cg)
    (hdr : ∀ k < j₀, Real.exp (β * |b (clockTime gr (k + 1)) - b (clockTime gr k)|) - 1 ≤
      2 * β * ν * clockStep gr k)
    (hμ : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y' j, ‖e.copyMean w A y' j‖ ≤ Cμ)
    (hJb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y',
      0 ≤ e.feedJ w A y' ∧ e.feedJ w A y' ≤ Cμ * transEnergy (e.state w A y'))
    (hpt : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀, ∀ y : ℝ × ℝ,
      ct * Real.log ϑ⁻¹ * clipWeak (e.nodeS ω k) (G y) (Rad k y ω) ψ (b (clockTime gr k)) a cl
        C₀ ϑ ≤
        2 * -clockGen (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ ω.1 y) (clockRung ω.2 k)
          (clockY ω.2 k) (clockTime gr (k + 1)) +
        κ₁ * wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y) +
        κ₂ * √(wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y) *
          clipZ e.N m g y (e.nodeS ω k) ψ (b (clockTime gr k)) (rs (clockTime gr k))) +
        κ₃ * clipErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) Δ' y +
        κ₄ * √(wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y) *
          clipWeak_Mo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k) (clockY ω.2 k) y) +
        κ₅ * clipWeak_Jo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k) (clockY ω.2 k) y +
        ε + κ₆ * clipWeak_dif e G ω.1 (clockRung ω.2 k) (clockY ω.2 k) y)
    (hE : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀, ∫ y in torusBox e.N,
      clipErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) Δ' y ≤
        Ce * transEnergy (e.nodeS ω k))
    (hMJ : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀, ∫ y in torusBox e.N,
      (clipWeak_Mo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k) (clockY ω.2 k) y +
        clipWeak_Jo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k) (clockY ω.2 k) y) ≤
      Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k))
    (hgood : ∀ ω : e.GridΩ ng, ω.2 ∈ entropyLink_Good e T → ∀ k < j₀, ∀ j,
      1 - copyOmega e.τ (e.closed (clockRung ω.2 k)) j ≤ 4 * Real.exp (-T)) :
    ct * Real.log ϑ⁻¹ * e.cInt hν gr 𝒜 (fun k y ω =>
        clipWeak (e.nodeS ω k) (G y) (Rad k y ω) ψ (b (clockTime gr k)) a cl C₀ ϑ) j₀ ≤
      (κ₁ + 12 * β * ν * Real.log ϑ⁻¹) * e.cInt hν gr 𝒜 (fun k y ω =>
          wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y)) j₀ +
        κ₂ * (√(e.cInt hν gr 𝒜 (fun k y ω =>
          wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y)) j₀) *
          √(e.cInt hν gr 𝒜 (fun k y ω => clipZ e.N m g y (e.nodeS ω k) ψ (b (clockTime gr k))
            (rs (clockTime gr k))) j₀)) +
        6 * Real.log ϑ⁻¹ * e.initB ψ b +
        (κ₃ * Ce + 4 * κ₆ * Real.exp (-T)) * (∑ k ∈ Finset.range j₀, clockStep gr k *
          (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr)) +
        κ₄ * (√(∑ k ∈ Finset.range j₀, clockStep gr k *
          (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr)) *
          √(Cg * ∑ k ∈ Finset.range j₀, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
            ∫ ω, e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr))) +
        κ₅ * Cg * (∑ k ∈ Finset.range j₀, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
            ∫ ω, e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr)) +
        ε * clockTime gr j₀ +
        4 * κ₆ * (e.N : ℝ) ^ 6 * ((e.N : ℝ) ^ 2)⁻¹ *
          (∫ ω, (1 - (entropyLink_Good e (n := ng) T).indicator
          (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) ∂e.gridLaw hν gr) * clockTime gr j₀ +
        2 * (((e.N : ℝ) ^ 2)⁻¹ * ∫ p, |clipWeak_R e gr ψ b G L₀ ϑ j₀ p.1 p.2|
          ∂entropyLink_Joint e hν gr) := by
  have hP : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have := cwk_μ_fin e hν gr hmass
  have := cwk_grid_fin e hν gr hmass
  have := cwk_grid_sfin e hν gr hmass
  have := cwk_box_finite e.N
  have hℓ1 : 1 ≤ Real.log ϑ⁻¹ := by
    rw [Real.log_inv]; have := Real.log_le_log hϑ hϑe; rw [Real.log_exp] at this; linarith
  have hV0 : (0 : ℝ) < (e.N : ℝ) ^ 2 :=
    pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) 2
  have hU : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k,
      e.nodeS ω k ∈ unitaryGroup (Site e.N) ℂ := fun ω hω k => (e.state_unitary hτ0 hτ1 hω _ _).1
  have hGm := hG.meas
  have hG0 := hG.nonneg
  obtain ⟨Fb, hF⟩ : ∃ Fb : ℝ, ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y A y' s,
      |clipWeak_F e ψ b G L₀ ϑ w y A y' s| ≤ Fb :=
    ⟨_, fun w hw y A y' s =>
      cwk_F_le hψ b hG0 hG1 hϑ hϑe (e.state_unitary hτ0 hτ1 hw A y').1 L₀ s y⟩
  have hF0 : ∀ w y A y' s, 0 ≤ clipWeak_F e ψ b G L₀ ϑ w y A y' s := fun w y A y' s =>
    (clipF_bounds _ hϑ hϑe hψ b G hG0 L₀ s s y).1
  set ℓ := Real.log ϑ⁻¹ with hℓ
  set J := entropyLink_Joint e hν gr with hJ
  set WW : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ := fun k y ω =>
    clipWeak (e.nodeS ω k) (G y) (Rad k y ω) ψ (b (clockTime gr k)) a cl C₀ ϑ with hWW
  set DD : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ := fun k y ω =>
    wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y) with hDD
  set ZZ : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ := fun k y ω =>
    clipZ e.N m g y (e.nodeS ω k) ψ (b (clockTime gr k)) (rs (clockTime gr k)) with hZZ
  set EE : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ := fun k y ω =>
    clipErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) Δ' y with hEE
  set MM : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ := fun k y ω =>
    clipWeak_Mo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k) (clockY ω.2 k) y with hMM
  set JJ : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ := fun k y ω =>
    clipWeak_Jo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k) (clockY ω.2 k) y with hJJ
  set FF : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ := fun k y ω =>
    clipWeak_dif e G ω.1 (clockRung ω.2 k) (clockY ω.2 k) y with hFF
  set GN : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ := fun k y ω =>
    clockGen (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ ω.1 y) (clockRung ω.2 k) (clockY ω.2 k)
      (clockTime gr (k + 1)) with hGN
  set P0 : ℝ × ℝ → e.GridΩ ng → ℝ := fun y ω =>
    clipWeak_F e ψ b G L₀ ϑ ω.1 y (clockRung ω.2 0) (clockY ω.2 0) (clockTime gr 0) with hP0
  set RHS : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ := fun k y ω =>
    2 * -GN k y ω + κ₁ * DD k y ω + κ₂ * √(DD k y ω * ZZ k y ω) + κ₃ * EE k y ω +
      κ₄ * √(DD k y ω * MM k y ω) + κ₅ * JJ k y ω + ε + κ₆ * FF k y ω with hRHS
  -- bounds at nonnegative strengths
  have bD0 : ∀ k y ω, 0 ≤ DD k y ω := fun k y ω =>
    cwk_wEnergy_nonneg _ fun i k' => (cwk_one_le hψ b hG0 hG1 _ y i k').1
  obtain ⟨BD, bD⟩ : ∃ B : ℝ, ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k y,
      0 ≤ DD k y ω ∧ DD k y ω ≤ B :=
    ⟨_, fun ω hω k y => ⟨bD0 k y ω, cwk_wEnergy_le (hU ω hω k)
      (fun i k' => (cwk_one_le hψ b hG0 hG1 _ y i k').1)
      (fun i k' => (cwk_one_le hψ b hG0 hG1 _ y i k').2)⟩⟩
  obtain ⟨BZ, bZ⟩ : ∃ B : ℝ, ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k y,
      0 ≤ ZZ k y ω ∧ ZZ k y ω ≤ B :=
    ⟨_, fun ω hω k y => cwk_Z_le hg m y (hU ω hω k) hψ _ _⟩
  have bE0 : ∀ k y ω, 0 ≤ EE k y ω := fun k y ω => cwk_err_nonneg _ hψ b hG0 L₀ _ hΔ' y
  obtain ⟨BE, bE⟩ : ∃ B : ℝ, ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k y,
      0 ≤ EE k y ω ∧ EE k y ω ≤ B :=
    ⟨_, fun ω hω k y => ⟨bE0 k y ω, cwk_err_le hψ b hG0 hG1 (hU ω hω k) L₀ _ hΔ' y⟩⟩
  obtain ⟨BM, bM⟩ : ∃ B : ℝ, ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k y,
      0 ≤ MM k y ω ∧ MM k y ω ≤ B :=
    ⟨_, fun ω hω k y => cwk_Mo_le e hψ hG0 hG1 hτ0 hτ1 hω _ _ (hμ ω.1 hω _ _) _ y⟩
  obtain ⟨BJ, bJ⟩ : ∃ B : ℝ, ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k y,
      0 ≤ JJ k y ω ∧ JJ k y ω ≤ B :=
    ⟨_, fun ω hω k y => cwk_Jo_le e hψ hG0 hG1 hτ0 hτ1 hω _ _ (hμ ω.1 hω _ _) _ y⟩
  obtain ⟨BF, bF⟩ : ∃ B : ℝ, ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k y,
      0 ≤ FF k y ω ∧ FF k y ω ≤ B :=
    ⟨_, fun ω hω k y => cwk_dif_le e hG0 hG1 hτ0 hτ1 hω _ _ y⟩
  have bG : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k y, |GN k y ω| ≤ e.m * (2 * Fb) :=
    fun ω hω k y => cwk_gen_abs (fun _ => e.shift) (fun A y' s => hF ω.1 hω y A y' s) _ _ _
  -- integrability on the joint law
  have hint : ∀ {f : (ℝ × ℝ) × e.GridΩ ng → ℝ}, Measurable f → ∀ {B : ℝ},
      (∀ p : (ℝ × ℝ) × e.GridΩ ng, (∀ x, 0 ≤ p.2.1.2 x) → 0 ≤ f p ∧ f p ≤ B) → Integrable f J :=
    fun hf B hb => cwk_intP e hν gr hmass hf (B := B) fun p hp => by
      rw [abs_of_nonneg (hb p hp).1]; exact (hb p hp).2
  have mD : ∀ k, Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => DD k p.1 p.2 := fun k =>
    cwk_jD e hGm (clockTime gr k) k
  have mZ : ∀ k, Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => ZZ k p.1 p.2 := fun k =>
    cwk_jZ e hg m _ _ k
  have mE : ∀ k, Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => EE k p.1 p.2 := fun k =>
    cwk_jE e hGm L₀ _ Δ' k
  have mM : ∀ k, Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => MM k p.1 p.2 := fun k =>
    cwk_jMo e hν hGm _ k
  have mJ : ∀ k, Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => JJ k p.1 p.2 := fun k =>
    cwk_jJo e hν hGm _ k
  have mF : ∀ k, Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => FF k p.1 p.2 := fun k =>
    cwk_jDf e hGm k
  have iD : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => DD k p.1 p.2) J := fun k =>
    hint (mD k) fun p hp => bD p.2 hp k p.1
  have iZ : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => ZZ k p.1 p.2) J := fun k =>
    hint (mZ k) fun p hp => bZ p.2 hp k p.1
  have iE : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => EE k p.1 p.2) J := fun k =>
    hint (mE k) fun p hp => bE p.2 hp k p.1
  have iM : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => MM k p.1 p.2) J := fun k =>
    hint (mM k) fun p hp => bM p.2 hp k p.1
  have iJ : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => JJ k p.1 p.2) J := fun k =>
    hint (mJ k) fun p hp => bJ p.2 hp k p.1
  have iF : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => FF k p.1 p.2) J := fun k =>
    hint (mF k) fun p hp => bF p.2 hp k p.1
  have iG : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => GN k p.1 p.2) J := fun k =>
    cwk_intP e hν gr hmass (cwk_genJ e hν (ng := ng) ψ b G L₀ ϑ hGm k _) fun p hp => bG p.2 hp k p.1
  have iS1 : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => √(DD k p.1 p.2 * ZZ k p.1 p.2)) J :=
    fun k => hint ((mD k).mul (mZ k)).sqrt (B := BD + BZ) fun p hp =>
      ⟨Real.sqrt_nonneg _, (cwk_sqrt_le_add (bD p.2 hp k p.1).1 (bZ p.2 hp k p.1).1).trans
        (add_le_add (bD p.2 hp k p.1).2 (bZ p.2 hp k p.1).2)⟩
  have iS2 : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => √(DD k p.1 p.2 * MM k p.1 p.2)) J :=
    fun k => hint ((mD k).mul (mM k)).sqrt (B := BD + BM) fun p hp =>
      ⟨Real.sqrt_nonneg _, (cwk_sqrt_le_add (bD p.2 hp k p.1).1 (bM p.2 hp k p.1).1).trans
        (add_le_add (bD p.2 hp k p.1).2 (bM p.2 hp k p.1).2)⟩
  have iRHS : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => RHS k p.1 p.2) J := fun k =>
    ((((((((iG k).neg.const_mul 2).add ((iD k).const_mul κ₁)).add ((iS1 k).const_mul κ₂)).add
      ((iE k).const_mul κ₃)).add ((iS2 k).const_mul κ₄)).add ((iJ k).const_mul κ₅)).add
      (integrable_const ε)).add ((iF k).const_mul κ₆)
  have iP0 : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => P0 p.1 p.2) J :=
    cwk_intP e hν gr hmass (cwk_jF e hGm L₀ ϑ (clockTime gr 0) 0) fun p hp => hF p.2.1 hp _ _ _ _
  have iR : Integrable
      (fun p : (ℝ × ℝ) × e.GridΩ ng => |clipWeak_R e gr ψ b G L₀ ϑ j₀ p.1 p.2|) J :=
    (cwk_intP e hν gr hmass (cwk_Rm e hν gr ψ b G L₀ ϑ hGm j₀) fun p hp =>
      cwk_Rb e hν gr ψ b G L₀ ϑ hF j₀ p.1 p.2 hp).abs
  have hVi : (0 : ℝ) ≤ ((e.N : ℝ) ^ 2)⁻¹ := inv_nonneg.2 hV0.le
  have iB0 : Integrable (fun ω : e.GridΩ ng => 3 * ℓ * ∑ i, ∑ k, scatW (e.nodeS ω 0) i k *
      profU ψ (b 0) ‖siteVec e.N i - siteVec e.N k‖) (e.gridLaw hν gr) :=
    (cwk_gint e hν gr hmass (H := fun w A y' => ∑ i, ∑ k, scatW (e.state w A y') i k *
      profU ψ (b 0) ‖siteVec e.N i - siteVec e.N k‖) (fun A => Finset.measurable_sum _
        fun i _ => Finset.measurable_sum _ fun k _ => (cwk_mW (cwk_mState e A
          (f := fun p : e.Sample × (Fin e.m → ℝ) => p) measurable_id) i k).mul measurable_const)
      (B := 4 * (e.N : ℝ) ^ 4 * (e.N : ℝ) ^ 2) (fun w hw A y' => by
        have h0 := cwk_wEnergy_nonneg (e.state w A y')
          (v := fun i k => profU ψ (b 0) ‖siteVec e.N i - siteVec e.N k‖)
          fun i k => (cwk_u_le hψ _ i k).1
        have h1 := cwk_wEnergy_le (e.state_unitary hτ0 hτ1 hw A y').1
          (v := fun i k => profU ψ (b 0) ‖siteVec e.N i - siteVec e.N k‖)
          (fun i k => (cwk_u_le hψ _ i k).1) (fun i k => (cwk_u_le hψ _ i k).2)
        exact (abs_of_nonneg h0).trans_le h1) 0).const_mul (3 * ℓ)
  have hB0 : ((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, 3 * ℓ * ∑ i, ∑ k, scatW (e.nodeS ω 0) i k *
      profU ψ (b 0) ‖siteVec e.N i - siteVec e.N k‖ ∂e.gridLaw hν gr = 3 * ℓ * e.initB ψ b := by
    rw [integral_const_mul]
    simp only [Experiment.nodeS_zero e hncp]
    rw [cwk_int_fst e hν gr hmass (fun w => ∑ i, ∑ k, scatW (e.initial w) i k *
      profU ψ (b 0) ‖siteVec e.N i - siteVec e.N k‖), Experiment.initB]
    ring
  have yM : ∀ k, ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) →
      Integrable (fun y => MM k y ω) (volume.restrict (torusBox e.N)) := fun k ω hω =>
    cwk_yint e (mM k) (B := BM) (fun p hp => by
      rw [abs_of_nonneg (bM p.2 hp k p.1).1]; exact (bM p.2 hp k p.1).2) ω hω
  have yJ : ∀ k, ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) →
      Integrable (fun y => JJ k y ω) (volume.restrict (torusBox e.N)) := fun k ω hω =>
    cwk_yint e (mJ k) (B := BJ) (fun p hp => by
      rw [abs_of_nonneg (bJ p.2 hp k p.1).1]; exact (bJ p.2 hp k p.1).2) ω hω
  have hdrift : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀, ∀ y,
      2 * |clockDrift gr (clipWeak_F e ψ b G L₀ ϑ ω.1 y) k ω.2| ≤
        clockStep gr k * (12 * β * ν * ℓ * DD k y ω) := fun ω _ k hk y => by
    have h3 : |clockDrift gr (clipWeak_F e ψ b G L₀ ϑ ω.1 y) k ω.2| ≤
        (Real.exp (β * |b (clockTime gr (k + 1)) - b (clockTime gr k)|) - 1) *
          (3 * ℓ * DD k y ω) :=
      (clipF_bounds (e.nodeS ω k) hϑ hϑe hψ b G hG0 L₀ (clockTime gr k)
        (clockTime gr (k + 1)) y).2.2
    have h2 := mul_le_mul_of_nonneg_right (hdr k hk)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * ℓ) (bD0 k y ω))
    linarith
  have hiF : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀,
      ∫ y in torusBox e.N, FF k y ω ≤ 4 * Real.exp (-T) * transEnergy (e.nodeS ω k) +
        4 * (e.N : ℝ) ^ 6 * (1 - (entropyLink_Good e (n := ng) T).indicator
          (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) := fun ω hω k hk => by
    have hX : ∀ j, 0 ≤ ∑ i, scatW (e.nodeS ω k) j i * ‖siteVec e.N i - siteVec e.N j‖ ^ 2 :=
      fun j => Finset.sum_nonneg fun i _ => mul_nonneg (cwk_W_nonneg _ j i) (sq_nonneg _)
    have hTE : transEnergy (e.nodeS ω k) = ∑ j, ∑ i, scatW (e.nodeS ω k) j i *
        ‖siteVec e.N i - siteVec e.N j‖ ^ 2 := by
      rw [cwk_transEnergy_eq]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        rw [norm_sub_rev]
    have hT0 := cwk_transEnergy_nonneg (e.nodeS ω k)
    have hT1 := cwk_transEnergy_le (hU ω hω k)
    have hexp := Real.exp_pos (-T)
    refine ((cwk_intY_dif e hG ω.1 (clockRung ω.2 k) (clockY ω.2 k)).2).trans_le ?_
    by_cases hgd : ω.2 ∈ entropyLink_Good e (n := ng) T
    · rw [Set.indicator_of_mem hgd, Pi.one_apply, sub_self, mul_zero, add_zero, hTE,
        Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hgood ω hgd k hk j) (hX j)
    · rw [Set.indicator_of_notMem hgd, sub_zero, mul_one]
      have h1 : ∑ j, (1 - copyOmega e.τ (e.closed (clockRung ω.2 k)) j) *
          ∑ i, scatW (e.nodeS ω k) j i * ‖siteVec e.N i - siteVec e.N j‖ ^ 2 ≤
          transEnergy (e.nodeS ω k) := by
        rw [hTE]
        exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (hX j)
          (by linarith [(cwk_omega_le e hτ0 hτ1 (clockRung ω.2 k) j).1])
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hexp.le) hT0
      exact h1.trans (by linarith)
  have := cwk_integrate e hν gr hmass 𝒜 h𝒜 (W := WW) (D := DD) (Z := ZZ) (E := EE) (M := MM)
    (Jo := JJ) (F := FF) (Gn := GN)
    (Dr := fun k y ω => clockDrift gr (clipWeak_F e ψ b G L₀ ϑ ω.1 y) k ω.2) (P0 := P0)
    (R := fun y ω => clipWeak_R e gr ψ b G L₀ ϑ j₀ y ω)
    (TE := fun k ω => transEnergy (e.nodeS ω k))
    (FJ := fun k ω => e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k))
    (Bd := fun ω => 1 - (entropyLink_Good e (n := ng) T).indicator
      (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2)
    (B0 := fun ω => 3 * ℓ * ∑ i, ∑ k, scatW (e.nodeS ω 0) i k *
      profU ψ (b 0) ‖siteVec e.N i - siteVec e.N k‖)
    (c := ct * ℓ) (κ₀ := 12 * β * ν * ℓ) (κ₁ := κ₁) (cF := 4 * Real.exp (-T))
    (cB := 4 * (e.N : ℝ) ^ 6) (mul_nonneg hct.le (by linarith)) hκ₂ hκ₃ hκ₄ hκ₅ hκ₆ hε hCg
    iD iZ iE iM iJ iF iG iS1 iS2 iP0 iR
    (fun k => cwk_dint e hν gr hmass hτ0 hτ1 k) (fun k => cwk_Jint e hν gr hmass hτ0 hτ1 hJb k)
    (cwk_bint e hν gr hmass T) iB0
    (fun k y ω => cwk_weak_nonneg _ (fun j => hG0 y j) _ hψ _ _ _ _ _) bD0
    (fun k y ω hω => (bZ ω hω k y).1) (fun k y ω hω => (bE ω hω k y).1)
    (fun k y ω hω => (bM ω hω k y).1) (fun k y ω hω => (bJ ω hω k y).1)
    (fun k y ω hω => (bF ω hω k y).1) (fun y ω => hF0 _ _ _ _ _)
    (fun k ω _ => cwk_transEnergy_nonneg _) (fun k ω hω => (hJb ω.1 hω _ _).1) hpt
    (fun y ω _ => cwk_path gr (fun _ => e.shift) (hF0 ω.1 y) j₀ ω.2) hdrift
    (fun ω hω k hk => hE ω hω k hk)
    (fun ω _ k _ => cwk_intY_le hG (e.nodeS ω k) hψ b (clockTime gr k))
    (fun ω hω k hk => (integral_mono (yM k ω hω) ((yM k ω hω).add (yJ k ω hω)) fun y =>
      le_add_of_nonneg_right (bJ ω hω k y).1).trans (hMJ ω hω k hk))
    (fun ω hω k hk => (integral_mono (yJ k ω hω) ((yM k ω hω).add (yJ k ω hω)) fun y =>
      le_add_of_nonneg_left (bM ω hω k y).1).trans (hMJ ω hω k hk)) hiF
    (fun ω hω => (cwk_intY_F hG hG1 (hU ω hω 0) hψ b hϑ hϑe L₀ (clockTime gr 0)).trans_eq
      (by rw [cwk_time_zero gr]))
  rw [hB0] at this
  linarith

end Stage3

section Node

variable (e : Experiment) {ψ b : ℝ → ℝ} {G : ℝ × ℝ → Site e.N → ℝ}

/-- The node bound of §43.3.8 [step:FF8]: the generator bound (43.29) [eq:FF9] and the transfer
(43.37) [eq:FF19] at the profile time `s_{k+1}`, after the ω-replacement and the change of the
profile time to `s_k`. -/
private theorem cwk_node (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (hψ : IsLogLip β ψ) {L : ℝ} (hG : IsSpreadKernel e.N 15 L G) {m : ℕ} {Cd Ld : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N Cd Ld g) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hϑe : ϑ ≤ Real.exp (-1)) (L₀ Δ' : ℝ) (rs : ℝ → ℝ) {ng : ℕ} (gr : GridNodes ng)
    (R : Site e.N → ℝ) (a cl C₀ : ℝ) {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ ω.1.2 x) (k : ℕ)
    (y : ℝ × ℝ) (hexp : Real.exp (β * |b (clockTime gr (k + 1)) - b (clockTime gr k)|) ≤ 2)
    {Tri ct Ca Ct Cg ε : ℝ} (hct : 0 ≤ ct) (hCa : 0 ≤ Ca) (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (hgen : clockGen (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ ω.1 y) (clockRung ω.2 k)
        (clockY ω.2 k) (clockTime gr (k + 1)) ≤
      Tri + Cg * wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr (k + 1)) y) +
      Cg * Real.log ϑ⁻¹ * (clipErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) Δ' y +
        √(wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr (k + 1)) y) *
          clipWeak_Mo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k) (clockY ω.2 k) y) +
        clipWeak_Jo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k) (clockY ω.2 k) y) + ε)
    (htr : Tri ≤ -(ct * Real.log ϑ⁻¹ * clipWeak (e.nodeS ω k)
        (fun j => copyOmega e.τ (e.closed (clockRung ω.2 k)) j * G y j) R ψ
        (b (clockTime gr (k + 1))) a cl C₀ ϑ) +
      Ca * (1 + β * Real.log ϑ⁻¹) *
        wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr (k + 1)) y) +
      Ct * Real.log ϑ⁻¹ * (√(wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr (k + 1)) y) *
          clipZ e.N m g y (e.nodeS ω k) ψ (b (clockTime gr (k + 1))) (rs (clockTime gr k))) +
        clipErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) Δ' y)) :
    ct * Real.log ϑ⁻¹ * clipWeak (e.nodeS ω k) (G y) R ψ (b (clockTime gr k)) a cl C₀ ϑ ≤
      2 * -clockGen (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ ω.1 y) (clockRung ω.2 k)
          (clockY ω.2 k) (clockTime gr (k + 1)) +
        4 * (Cg + Ca) * (1 + β * Real.log ϑ⁻¹) *
          wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y) +
        4 * Ct * Real.log ϑ⁻¹ * √(wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y) *
          clipZ e.N m g y (e.nodeS ω k) ψ (b (clockTime gr k)) (rs (clockTime gr k))) +
        2 * (Cg + Ct) * Real.log ϑ⁻¹ *
          clipErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) Δ' y +
        4 * Cg * Real.log ϑ⁻¹ * √(wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y) *
          clipWeak_Mo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k) (clockY ω.2 k) y) +
        2 * Cg * Real.log ϑ⁻¹ *
          clipWeak_Jo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k) (clockY ω.2 k) y +
        2 * ε +
        2 * ct * Real.log ϑ⁻¹ * clipWeak_dif e G ω.1 (clockRung ω.2 k) (clockY ω.2 k) y := by
  have hℓ : 0 ≤ Real.log ϑ⁻¹ := by
    rw [Real.log_inv]; have := Real.log_le_log hϑ hϑe; rw [Real.log_exp] at this; linarith
  have hexp' : Real.exp (β * |b (clockTime gr k) - b (clockTime gr (k + 1))|) ≤ 2 := by
    rwa [abs_sub_comm]
  have hMo : 0 ≤ clipWeak_Mo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k)
      (clockY ω.2 k) y := by
    unfold clipWeak_Mo oneWeight
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k' _ => mul_nonneg
      (mul_nonneg (hG.nonneg y i) (cwk_profU_bounds hψ _ _).1) (sq_nonneg _)
  exact cwk_point hgen htr
    (cwk_weak_split (e.nodeS ω k) (fun j => hG.nonneg y j)
      (fun j => (cwk_omega_le e hτ0 hτ1 _ j).2) R hψ hexp' a cl C₀ ϑ)
    (cwk_Dw_two _ hψ b hG.nonneg hexp y) (cwk_Z_two hg m y _ hψ hexp _)
    (cwk_wEnergy_nonneg _ fun i k' => mul_nonneg (hG.nonneg y i) (cwk_profU_bounds hψ _ _).1)
    (cwk_Z_le hg m y (e.state_unitary hτ0 hτ1 hω _ _).1 hψ _ _).1 hMo hℓ hβ hct hCa hCt hCg

end Node

/-- The step condition on the grid from `|b'| ≤ ν`, `β ≤ log 2/2` and `ν h₀ ≤ 1`:
`e^{β|b(s_{k+1}) − b(s_k)|} ≤ 1 + 2βνh_k ≤ 2`. -/
private theorem cwk_step_exp {n : ℕ} (gr : GridNodes n) {b : ℝ → ℝ} {β ν h₀ : ℝ} {j : ℕ}
    (hβ : 0 < β) (hβ2 : β ≤ Real.log 2 / 2) (hν0 : 0 ≤ ν) (hb : LipschitzWith ν.toNNReal b)
    (hh : ∀ k < j, clockStep gr k ≤ h₀) (hνh₀ : ν * h₀ ≤ 1) :
    ∀ k < j, Real.exp (β * |b (clockTime gr (k + 1)) - b (clockTime gr k)|) ≤
      1 + 2 * β * ν * clockStep gr k ∧ 1 + 2 * β * ν * clockStep gr k ≤ 2 := fun k hk => by
  have hl : |b (clockTime gr (k + 1)) - b (clockTime gr k)| ≤ ν * clockStep gr k := by
    have := hb.dist_le_mul (clockTime gr (k + 1)) (clockTime gr k)
    rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hν0,
      abs_of_nonneg (sub_nonneg.2 (cwk_time_mono gr k.le_succ))] at this
  have hs := cwk_step_nonneg gr k
  have hνh := (mul_le_mul_of_nonneg_left (hh k hk) hν0).trans hνh₀
  have h2 := Real.log_two_lt_d9; norm_num at h2
  have hy0 : 0 ≤ β * (ν * clockStep gr k) := mul_nonneg hβ.le (mul_nonneg hν0 hs)
  have hx : β * (ν * clockStep gr k) ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_left hνh hβ.le]
  have he1 := Real.abs_exp_sub_one_le (x := β * (ν * clockStep gr k))
    (by rw [abs_of_nonneg hy0]; linarith)
  rw [abs_of_nonneg hy0] at he1
  have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hl hβ.le)
  constructor <;> nlinarith [le_abs_self (Real.exp (β * (ν * clockStep gr k)) - 1)]

/-- The small terms of §43.3.8 [step:FF8]: the martingale bound reduced to
`√(2C_v) ϑ⁻² √(Δ𝒟) + ε`, and the bad-event term below `ε`, under the conditions on `h₀, n_cp`. -/
private theorem cwk_small {N n Fb T t₀ h₀ Bad ex ε Cv Cμ ϑi Δ dn 𝒟 S2 D₀ MR : ℝ} (hN : 0 < N)
    (hn : 1 ≤ n) (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hh0 : 0 ≤ h₀) (hh1 : h₀ ≤ 1)
    (hBad : Bad ≤ N ^ 2 * ex) (hex : 0 ≤ ex) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hCv : 0 ≤ Cv)
    (hCμ : 0 ≤ Cμ) (hΔ0 : 0 ≤ Δ) (hΔ2 : Δ ≤ 2) (h𝒟 : 0 ≤ 𝒟)
    (hd : dn - 𝒟 ≤ 2 * n * N ^ 2 * (4 * N ^ 4) * t₀ * h₀) (hS20 : 0 ≤ S2) (hS2 : S2 ≤ T * h₀)
    (hD₀ : D₀ = 8 * (N ^ 2 * n) * N ^ 4 * T * (1 + Cμ) * (1 + 4 * Cv * ϑi ^ 4) +
      12 * (N ^ 2 * n) ^ 2 * Fb ^ 2 * T + 18 * (N ^ 2 * n) ^ 4 * Fb ^ 2 * T ^ 2)
    (hDh : D₀ * h₀ ≤ ε ^ 2 / 3)
    (hK : n * (8 * N ^ 6 * T + 2 * (N ^ 2) ^ 2 * (2 * Fb) ^ 2 * T) * ex ≤ ε ^ 2 / 3)
    (hMR : MR ≤ √(2 * (Cv * ϑi ^ 4 * Δ) * dn + 2 * (N ^ 2 * n * (2 * Fb) ^ 2) * t₀ * Bad +
      (2 * (6 * (N ^ 2 * n) ^ 2 * Fb ^ 2 * S2) + 2 * (3 * (N ^ 2 * n) ^ 2 * Fb * S2) ^ 2))) :
    MR ≤ √(2 * Cv) * ϑi ^ 2 * √(Δ * 𝒟) + ε ∧ 8 * (N ^ 6 * (N ^ 2)⁻¹ * Bad * t₀) ≤ ε := by
  have hT : 0 ≤ T := ht₀.trans ht₀T
  have hε2 : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_left hε0.le hε1
  have hΘ : 0 ≤ ϑi ^ 4 := by positivity
  have hP : 0 ≤ Cv * ϑi ^ 4 := mul_nonneg hCv hΘ
  have hX0 : 0 ≤ n * N ^ 6 * T * h₀ := by have : (0 : ℝ) ≤ n := by linarith
                                          positivity
  have hx1 := mul_le_mul_of_nonneg_left hd (mul_nonneg hP hΔ0)
  have hx2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht₀T (by positivity :
    (0 : ℝ) ≤ n * N ^ 6 * h₀)) (mul_nonneg hP hΔ0)
  have hx3 := mul_le_mul_of_nonneg_right hΔ2 (mul_nonneg hP hX0)
  have hs1 := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ (N ^ 2 * n) ^ 2 * Fb ^ 2)
  have hs2 : S2 ^ 2 ≤ T ^ 2 * h₀ := by
    have := pow_le_pow_left₀ hS20 hS2 2
    have := mul_le_mul_of_nonneg_left hh1 (by positivity : 0 ≤ T ^ 2 * h₀)
    nlinarith only [this, pow_le_pow_left₀ hS20 hS2 2]
  have hs3 := mul_le_mul_of_nonneg_left hs2 (by positivity : (0 : ℝ) ≤ (N ^ 2 * n) ^ 4 * Fb ^ 2)
  have hb1 := mul_le_mul_of_nonneg_left hBad (by positivity : (0 : ℝ) ≤ N ^ 2 * n * Fb ^ 2 * t₀)
  have hb2 := mul_le_mul_of_nonneg_left ht₀T (by positivity : (0 : ℝ) ≤ N ^ 4 * n * Fb ^ 2 * ex)
  have hd1 : 0 ≤ 8 * N ^ 6 * n * T * h₀ * (1 + Cμ + 4 * Cμ * (Cv * ϑi ^ 4)) := by
    have : (0 : ℝ) ≤ n := by linarith
    positivity
  have hk1 : 0 ≤ n * (8 * N ^ 6 * T) * ex := by
    have : (0 : ℝ) ≤ n := by linarith
    positivity
  have hin : 2 * (Cv * ϑi ^ 4 * Δ) * dn + 2 * (N ^ 2 * n * (2 * Fb) ^ 2) * t₀ * Bad +
      (2 * (6 * (N ^ 2 * n) ^ 2 * Fb ^ 2 * S2) + 2 * (3 * (N ^ 2 * n) ^ 2 * Fb * S2) ^ 2) ≤
      2 * Cv * ϑi ^ 4 * Δ * 𝒟 + ε ^ 2 := by
    rw [hD₀] at hDh
    linarith only [hx1, hx2, hx3, hs1, hs3, hb1, hb2, hd1, hk1, hDh, hK, sq_nonneg ε]
  have he : √(2 * Cv * ϑi ^ 4 * Δ * 𝒟) = √(2 * Cv) * ϑi ^ 2 * √(Δ * 𝒟) := by
    rw [show 2 * Cv * ϑi ^ 4 * Δ * 𝒟 = 2 * Cv * ((ϑi ^ 2) ^ 2 * (Δ * 𝒟)) by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 * Cv by positivity), Real.sqrt_mul (sq_nonneg (ϑi ^ 2)),
      Real.sqrt_sq (sq_nonneg ϑi)]
    ring
  refine ⟨hMR.trans ((Real.sqrt_le_sqrt hin).trans ((cwk_sqrt_add_le (by positivity)
    (sq_nonneg ε)).trans ?_)), ?_⟩
  · rw [he, Real.sqrt_sq hε0.le]
  · have hN2 : N ^ 6 * (N ^ 2)⁻¹ = N ^ 4 := by field_simp
    rw [hN2]
    have h1 := mul_le_mul_of_nonneg_left hBad (by positivity : (0 : ℝ) ≤ N ^ 4 * t₀)
    have h2 := mul_le_mul_of_nonneg_left ht₀T (by positivity : (0 : ℝ) ≤ N ^ 6 * ex)
    have h3 := mul_le_mul_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ 8 * N ^ 6 * T * ex)
    have h4 : 0 ≤ n * (2 * (N ^ 2) ^ 2 * (2 * Fb) ^ 2 * T) * ex := by
      have : (0 : ℝ) ≤ n := by linarith
      positivity
    linarith only [h1, h2, h3, h4, hK, hε2, sq_nonneg ε]

/-- The closing arithmetic of §43.3.8 [step:FF8]: the integrated node bound, divided by `c ℓ`,
with the clock sums replaced by the time integrals `𝒟, ℰ` and the small terms absorbed into `η`. -/
private theorem cwk_close {ct ℓ C η ε W brD brZ iB dn en 𝒟 ℰ t₀ T MR Δ eT β ν Cg Ca Ct Ce Cμ Cv
    ϑi N6 Vi Bad : ℝ} (hct : 0 < ct) (hℓ : 1 ≤ ℓ) (hβ : 0 ≤ β) (hν : 0 ≤ ν) (hCg : 0 ≤ Cg)
    (hCa : 0 ≤ Ca) (hCt : 0 ≤ Ct) (hCe : 0 ≤ Ce) (hΔ0 : 0 ≤ Δ) (hΔ2 : Δ ≤ 2)
    (heT0 : 0 ≤ eT) (heT1 : eT ≤ 1) (hT : 0 < T) (ht₀T : t₀ ≤ T) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hC1 : 4 * (Cg + Ca) + 12 ≤ ct * C) (hC2 : 4 * Ct ≤ ct * C) (hC3 : 6 ≤ ct * C)
    (hC4 : 8 * (Cg + Ct) * Ce + 8 * ct ≤ ct * C)
    (hC5 : 4 * Cg * √Cg + 2 * Cg * Cg * √Cμ ≤ ct * C) (hC6 : 2 * √(2 * Cv) ≤ ct * C)
    (hεη : (8 * (Cg + Ct) * Ce + 8 * ct + (4 * Cg * √Cg + 2 * Cg * Cg * √Cμ) + 2 * ct + 2) * ε ≤
      ct * η)
    (hbrD : 0 ≤ brD) (hiB : 0 ≤ iB) (hdn0 : 0 ≤ dn)
    (h𝒟 : 0 ≤ 𝒟) (hdn : dn ≤ 𝒟 + ε ^ 2 / 3) (hsq : √(dn * en) ≤ √(𝒟 * ℰ) + ε)
    (hen : en ≤ √Cμ * √(dn * en))
    (hMR : MR ≤ √(2 * Cv) * ϑi ^ 2 * √(Δ * 𝒟) + ε) (hbad : 8 * (N6 * Vi * Bad * t₀) ≤ ε)
    (hS : ct * ℓ * W ≤ (4 * (Cg + Ca) * (1 + β * ℓ) + 12 * β * ν * ℓ) * brD +
      4 * Ct * ℓ * (√brD * √brZ) + 6 * ℓ * iB +
      (2 * (Cg + Ct) * ℓ * (Ce * (2 * Δ)) + 4 * (2 * ct * ℓ) * eT) * dn +
      4 * Cg * ℓ * (√dn * √(Cg * en)) + 2 * Cg * ℓ * Cg * en + 2 * (ct * ε / (2 * T)) * t₀ +
      4 * (2 * ct * ℓ) * N6 * Vi * Bad * t₀ + 2 * MR) :
    W ≤ C * ((ℓ⁻¹ + β * (1 + ν)) * brD + √(brD * brZ) + iB + (Δ + eT) * 𝒟 + √(𝒟 * ℰ) +
      ϑi ^ 2 * √(Δ * 𝒟)) + η := by
  have hℓ0 : 0 < ℓ := by linarith
  have hq := Real.sqrt_nonneg
  have hCc : 0 ≤ ct * C := by linarith
  have hctℓ : 0 < ct * ℓ := mul_pos hct hℓ0
  have hε2 : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_left hε0.le hε1
  refine le_of_mul_le_mul_left (hS.trans ?_) hctℓ
  have e1 : ct * ℓ * (C * ((ℓ⁻¹ + β * (1 + ν)) * brD + √(brD * brZ) + iB + (Δ + eT) * 𝒟 +
      √(𝒟 * ℰ) + ϑi ^ 2 * √(Δ * 𝒟)) + η) =
      ct * C * ((1 + β * ℓ) * brD) + ct * C * (β * ν * ℓ * brD) + ℓ * (ct * C) * (√brD * √brZ) +
        ℓ * (ct * C) * iB + ℓ * (ct * C) * ((Δ + eT) * 𝒟) + ℓ * (ct * C) * √(𝒟 * ℰ) +
        ℓ * (ct * C) * (ϑi ^ 2 * √(Δ * 𝒟)) + ℓ * (ct * η) := by
    rw [Real.sqrt_mul hbrD]; field_simp; ring
  rw [e1]
  have hb1 : 0 ≤ (1 + β * ℓ) * brD := mul_nonneg (by positivity) hbrD
  have hb2 : 0 ≤ β * ν * ℓ * brD := by positivity
  have t1 := mul_le_mul_of_nonneg_right hC1 hb1
  have t1' := mul_le_mul_of_nonneg_right hC1 hb2
  have t1'' : 0 ≤ (4 * (Cg + Ca)) * (β * ν * ℓ * brD) := by positivity
  have t2 := mul_le_mul_of_nonneg_left hC2 (mul_nonneg hℓ0.le (mul_nonneg (hq brD) (hq brZ)))
  have t3 := mul_le_mul_of_nonneg_left hC3 (mul_nonneg hℓ0.le hiB)
  -- the energy term
  have hK40 : 0 ≤ 8 * (Cg + Ct) * Ce + 8 * ct := by positivity
  have ha0 : 0 ≤ 4 * (Cg + Ct) * Ce * Δ + 8 * ct * eT := by positivity
  have ha : 4 * (Cg + Ct) * Ce * Δ + 8 * ct * eT ≤ (8 * (Cg + Ct) * Ce + 8 * ct) * (Δ + eT) := by
    have := mul_nonneg (mul_nonneg (add_nonneg hCg hCt) hCe) hΔ0
    have := mul_nonneg (mul_nonneg (add_nonneg hCg hCt) hCe) heT0
    have := mul_nonneg hct.le hΔ0
    linarith
  have ha3 : 4 * (Cg + Ct) * Ce * Δ + 8 * ct * eT ≤ 3 * (8 * (Cg + Ct) * Ce + 8 * ct) :=
    ha.trans ((mul_le_mul_of_nonneg_left (show Δ + eT ≤ 3 by linarith) hK40).trans_eq
      (mul_comm _ _))
  have t4 : (2 * (Cg + Ct) * ℓ * (Ce * (2 * Δ)) + 4 * (2 * ct * ℓ) * eT) * dn ≤
      ℓ * (ct * C) * ((Δ + eT) * 𝒟) + ℓ * (8 * (Cg + Ct) * Ce + 8 * ct) * ε := by
    have h1 := mul_le_mul_of_nonneg_left hdn (mul_nonneg hℓ0.le ha0)
    have h2 := mul_le_mul_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_right hC4
      (add_nonneg hΔ0 heT0))) (mul_nonneg hℓ0.le h𝒟)
    have h3 := mul_le_mul_of_nonneg_right ha3 (mul_nonneg hℓ0.le (sq_nonneg ε))
    have h4 := mul_le_mul_of_nonneg_left hε2 (mul_nonneg hℓ0.le hK40)
    have e2 : (2 * (Cg + Ct) * ℓ * (Ce * (2 * Δ)) + 4 * (2 * ct * ℓ) * eT) * dn =
      ℓ * (4 * (Cg + Ct) * Ce * Δ + 8 * ct * eT) * dn := by ring
    rw [e2]; linarith
  -- the square-root terms
  have hK50 : 0 ≤ 4 * Cg * √Cg + 2 * Cg * Cg * √Cμ := by positivity
  have t5 : 4 * Cg * ℓ * (√dn * √(Cg * en)) + 2 * Cg * ℓ * Cg * en ≤
      ℓ * (ct * C) * √(𝒟 * ℰ) + ℓ * (4 * Cg * √Cg + 2 * Cg * Cg * √Cμ) * ε := by
    have e3 : 4 * Cg * ℓ * (√dn * √(Cg * en)) = ℓ * (4 * Cg * √Cg) * √(dn * en) := by
      rw [Real.sqrt_mul hCg, Real.sqrt_mul hdn0]; ring
    have h1 := mul_le_mul_of_nonneg_left hen (by positivity : 0 ≤ 2 * Cg * ℓ * Cg)
    have h2 := mul_le_mul_of_nonneg_left hsq (mul_nonneg hℓ0.le hK50)
    have h3 := mul_le_mul_of_nonneg_right hC5 (mul_nonneg hℓ0.le (hq (𝒟 * ℰ)))
    rw [e3]; linarith
  have t6 : 2 * (ct * ε / (2 * T)) * t₀ ≤ ℓ * (ct * ε) := by
    rw [show 2 * (ct * ε / (2 * T)) * t₀ = ct * ε * (t₀ / T) by field_simp]
    have : t₀ / T ≤ 1 := (div_le_one hT).2 ht₀T
    have h1 := mul_le_mul_of_nonneg_left this (mul_pos hct hε0).le
    have h2 := mul_le_mul_of_nonneg_right hℓ (mul_pos hct hε0).le
    linarith
  have t7 : 4 * (2 * ct * ℓ) * N6 * Vi * Bad * t₀ ≤ ℓ * (ct * ε) := by
    have := mul_le_mul_of_nonneg_left hbad (mul_nonneg hct.le hℓ0.le)
    linarith
  have t8 : 2 * MR ≤ ℓ * (ct * C) * (ϑi ^ 2 * √(Δ * 𝒟)) + ℓ * 2 * ε := by
    have h1 := mul_le_mul_of_nonneg_right hC6 (by positivity : 0 ≤ ϑi ^ 2 * √(Δ * 𝒟))
    have h2 := mul_le_mul_of_nonneg_right hℓ (by positivity : 0 ≤ ct * C * (ϑi ^ 2 * √(Δ * 𝒟)))
    have h3 := mul_le_mul_of_nonneg_right hℓ hε0.le
    linarith
  have t9 := mul_le_mul_of_nonneg_left hεη hℓ0.le
  linarith

/-- The generator of the clipped entropy at time `t` is the generator at time `0` of the entropy
with the profile frozen at `t`. -/
private theorem cwk_gen_eq (e : Experiment) (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site e.N → ℝ)
    (L₀ ϑ : ℝ) (w : e.Sample) (y : ℝ × ℝ) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) (t : ℝ) :
    clockGen (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ w y) A y' t =
      clockGen (fun _ => e.shift)
        (fun A' y'' _ => clipF (e.state w A' y'') (clipV ψ b G L₀ t y) ϑ) A y' 0 := rfl

/-- The squared-jump rate of the clipped entropy at time `t` is the rate at time `0` of the
entropy with the profile frozen at `t`. -/
private theorem cwk_sq_eq (e : Experiment) (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site e.N → ℝ)
    (L₀ ϑ : ℝ) (w : e.Sample) (y : ℝ × ℝ) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) (t : ℝ) :
    clockSqRate (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ w y) A y' t =
      clockSqRate (fun _ => e.shift)
        (fun A' y'' _ => clipF (e.state w A' y'') (clipV ψ b G L₀ t y) ϑ) A y' 0 := rfl

section Finish

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)
variable {ψ b : ℝ → ℝ}

/-- `⟨⟨H⟩⟩ ≥ 0` for `H ≥ 0` at nonnegative marks. -/
private theorem cwk_cInt_nonneg (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (j : ℕ)
    {H : ℕ → ℝ × ℝ → e.GridΩ ng → ℝ}
    (hH : ∀ k y (ω : e.GridΩ ng), (∀ x, 0 ≤ ω.1.2 x) → 0 ≤ H k y ω) :
    0 ≤ e.cInt hν gr 𝒜 H j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (cwk_step_nonneg gr k) (mul_nonneg
    (inv_nonneg.2 (sq_nonneg _)) (integral_nonneg fun y => integral_nonneg_of_ae (by
      filter_upwards [cwk_ae_grid e hν gr] with ω hω
      by_cases h : ω ∈ 𝒜 y
      · rw [Set.indicator_of_mem h]; exact hH k y ω hω
      · rw [Set.indicator_of_notMem h]; exact le_rfl)))

/-- (43.22) [eq:FF2] for a fixed experiment from the node bounds of §43.3.8 [step:FF8]: the
generator bound (43.29) [eq:FF9], the transfer (43.37) [eq:FF19], the error integral, the
averaged variance (43.31) and the parameter conditions on `ε, h₀, n_cp`. -/
private theorem cwk_finish (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1)
    {T : ℝ} (hT : 2 ≤ T) (hτe : e.τ ≤ Real.exp (-(2 * T))) (hncp : 0 < e.ncp) {m : ℕ}
    {Cd Ld : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N Cd Ld g) {L : ℝ}
    {G : ℝ × ℝ → Site e.N → ℝ} (hG : IsSpreadKernel e.N 15 L G) (hG1 : ∀ y i, G y i ≤ 15)
    {β ν : ℝ} (hβ : 0 < β) (hν0 : 0 ≤ ν) (hψ : IsLogLip β ψ) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hϑe : ϑ ≤ Real.exp (-1)) (L₀ : ℝ) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ2 : Δ ≤ 2) {h₀ : ℝ}
    (hh₀0 : 0 ≤ h₀) (hh₀1 : h₀ ≤ 1) {j₀ : ℕ} (hj₀ : j₀ ≤ ng) (hfit : GridFits gr h₀ T)
    (rs : ℝ → ℝ) (Rad : ℕ → ℝ × ℝ → e.GridΩ ng → Site e.N → ℝ) (a cl C₀ : ℝ)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    {ct Ca Ct Cg Ce Cv Cμ C ε η Fb D₀ B : ℝ} (hct : 0 < ct) (hCa : 0 ≤ Ca) (hCt : 0 ≤ Ct)
    (hCg : 0 ≤ Cg) (hCe : 0 ≤ Ce) (hCv : 0 ≤ Cv) (hCμ : 0 ≤ Cμ)
    (hC1 : 4 * (Cg + Ca) + 12 ≤ ct * C) (hC2 : 4 * Ct ≤ ct * C) (hC3 : 6 ≤ ct * C)
    (hC4 : 8 * (Cg + Ct) * Ce + 8 * ct ≤ ct * C)
    (hC5 : 4 * Cg * √Cg + 2 * Cg * Cg * √Cμ ≤ ct * C) (hC6 : 2 * √(2 * Cv) ≤ ct * C)
    (hεη : (8 * (Cg + Ct) * Ce + 8 * ct + (4 * Cg * √Cg + 2 * Cg * Cg * √Cμ) + 2 * ct + 2) * ε ≤
      ct * η) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hFb : Fb = 3 * Real.log ϑ⁻¹ * (4 * (e.N : ℝ) ^ 4 * (15 * (e.N : ℝ) ^ 2)))
    (hD₀ : D₀ = 8 * ((e.N : ℝ) ^ 2 * e.ncp) * (e.N : ℝ) ^ 4 * T * (1 + Cμ) *
      (1 + 4 * Cv * ϑ⁻¹ ^ 4) + 12 * ((e.N : ℝ) ^ 2 * e.ncp) ^ 2 * Fb ^ 2 * T +
      18 * ((e.N : ℝ) ^ 2 * e.ncp) ^ 4 * Fb ^ 2 * T ^ 2)
    (hB : B = 4 * (e.N : ℝ) ^ 4 * T * (1 + Cμ) + 1)
    (hDh : D₀ * h₀ * (2 * B + 1) ≤ ε ^ 2 / 3)
    (hn : (e.ncp : ℝ) * (8 * (e.N : ℝ) ^ 6 * T + 2 * ((e.N : ℝ) ^ 2) ^ 2 * (2 * Fb) ^ 2 * T) *
      Real.exp (-(Real.exp (-T) / 8 * e.ncp)) ≤ ε ^ 2 / 3)
    (hst : ∀ k < j₀, Real.exp (β * |b (clockTime gr (k + 1)) - b (clockTime gr k)|) ≤
      1 + 2 * β * ν * clockStep gr k ∧ 1 + 2 * β * ν * clockStep gr k ≤ 2)
    (hμ : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y' j, ‖e.copyMean w A y' j‖ ≤ Cμ)
    (hJb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y',
      0 ≤ e.feedJ w A y' ∧ e.feedJ w A y' ≤ Cμ * transEnergy (e.state w A y'))
    (Tri : e.GridΩ ng → ℕ → ℝ × ℝ → ℝ)
    (hgen : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀, ∀ y : ℝ × ℝ,
      clockGen (fun _ => e.shift) (clipWeak_F e ψ b G L₀ ϑ ω.1 y) (clockRung ω.2 k)
        (clockY ω.2 k) (clockTime gr (k + 1)) ≤
      Tri ω k y + Cg * wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr (k + 1)) y) +
      Cg * Real.log ϑ⁻¹ * (clipErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) (2 * Δ) y +
        √(wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr (k + 1)) y) *
          clipWeak_Mo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k) (clockY ω.2 k) y) +
        clipWeak_Jo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k) (clockY ω.2 k) y) +
      ct * ε / (2 * T))
    (htr : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀, ∀ y : ℝ × ℝ,
      Tri ω k y ≤ -(ct * Real.log ϑ⁻¹ * clipWeak (e.nodeS ω k)
        (fun j => copyOmega e.τ (e.closed (clockRung ω.2 k)) j * G y j) (Rad k y ω) ψ
        (b (clockTime gr (k + 1))) a cl C₀ ϑ) +
      Ca * (1 + β * Real.log ϑ⁻¹) *
        wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr (k + 1)) y) +
      Ct * Real.log ϑ⁻¹ * (√(wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr (k + 1)) y) *
          clipZ e.N m g y (e.nodeS ω k) ψ (b (clockTime gr (k + 1))) (rs (clockTime gr k))) +
        clipErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) (2 * Δ) y))
    (hMJ : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀, ∫ y in torusBox e.N,
      (clipWeak_Mo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k) (clockY ω.2 k) y +
        clipWeak_Jo e ψ b G (clockTime gr (k + 1)) ω.1 (clockRung ω.2 k) (clockY ω.2 k) y) ≤
      Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k))
    (herr : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀, ∫ y in torusBox e.N,
      clipErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) (2 * Δ) y ≤
        Ce * (2 * Δ) * transEnergy (e.nodeS ω k))
    (hvar : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀,
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ y in torusBox e.N, clockSqRate (fun _ => e.shift)
        (clipWeak_F e ψ b G L₀ ϑ ω.1 y) (clockRung ω.2 k) (clockY ω.2 k) (clockTime gr (k + 1)) ≤
      Cv * ϑ⁻¹ ^ 4 * Δ * (((e.N : ℝ) ^ 2)⁻¹ * transEnergy (e.nodeS ω k))) :
    let t₀ := clockTime gr j₀
    let ℓ := Real.log ϑ⁻¹
    let 𝒟 := ∫ s in (0 : ℝ)..t₀, e.energy s
    let ℰ := ∫ s in (0 : ℝ)..t₀, ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s
    let brD := e.cInt hν gr 𝒜 (fun k y ω =>
      wEnergy (e.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y)) j₀
    let brZ := e.cInt hν gr 𝒜 (fun k y ω =>
      clipZ e.N m g y (e.nodeS ω k) ψ (b (clockTime gr k)) (rs (clockTime gr k))) j₀
    e.cInt hν gr 𝒜 (fun k y ω =>
        clipWeak (e.nodeS ω k) (G y) (Rad k y ω) ψ (b (clockTime gr k)) a cl C₀ ϑ) j₀ ≤
      C * ((ℓ⁻¹ + β * (1 + ν)) * brD + Real.sqrt (brD * brZ) + e.initB ψ b +
        (Δ + Real.exp (-T)) * 𝒟 + Real.sqrt (𝒟 * ℰ) + ϑ⁻¹ ^ 2 * Real.sqrt (Δ * 𝒟)) + η := by
  intro t₀ ℓ 𝒟 ℰ brD brZ
  have hℓ1 : 1 ≤ Real.log ϑ⁻¹ := by
    rw [Real.log_inv]; have := Real.log_le_log hϑ hϑe; rw [Real.log_exp] at this; linarith
  have hℓ0 : 0 ≤ Real.log ϑ⁻¹ := by linarith
  have hN0 : (0 : ℝ) < e.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hV0 : (0 : ℝ) < (e.N : ℝ) ^ 2 := pow_pos hN0 2
  have hn0 : (1 : ℝ) ≤ e.ncp := by exact_mod_cast hncp
  have hh : ∀ k < j₀, clockStep gr k ≤ h₀ := fun k hk => hfit.1 k (by omega)
  have hU := fun (w : e.Sample) (hw : ∀ x, 0 ≤ w.2 x) A y =>
    (e.state_unitary hτ0.le hτ1 hw A y).1
  have ht₀T : clockTime gr j₀ ≤ T := hfit.2 ▸ cwk_time_mono gr hj₀
  have ht₀ := cwk_time_nonneg gr j₀
  have hpt := fun (ω : e.GridΩ ng) (hω : ∀ x, 0 ≤ ω.1.2 x) k (hk : k < j₀) y =>
    cwk_node e hτ0.le hτ1 hβ.le hψ hG hg hϑ hϑe L₀ (2 * Δ) rs gr (Rad k y ω) a cl C₀ hω k y
      ((hst k hk).1.trans (hst k hk).2) hct.le hCa hCt hCg (hgen ω hω k hk y) (htr ω hω k hk y)
  have hS := cwk_stage e hν gr hmass hτ0.le hτ1 hncp hg hG hG1 hψ (ν := ν) hϑ hϑe L₀
    (Δ' := 2 * Δ) (by positivity) Rad a cl C₀ 𝒜 h𝒜 (T := T) hct (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) hCg
    (fun k hk => by linarith [(hst k hk).1]) hμ hJb hpt herr hMJ
    (fun ω hc k hk j => cwk_omega_good e hT hτ0 hτe hncp hc (by omega) j)
  have hFb' : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y A y' s,
      |clipWeak_F e ψ b G L₀ ϑ w y A y' s| ≤ Fb := fun w hw y A y' s =>
    (cwk_F_le hψ b hG.nonneg hG1 hϑ hϑe (hU w hw A y') L₀ s y).trans_eq hFb.symm
  have hMR := cwk_mart e hν gr ψ b G L₀ ϑ hmass hG.meas (Fb := Fb) (Cv := Cv * ϑ⁻¹ ^ 4 * Δ)
    (T := T) (j₀ := j₀) (by positivity) hτ0.le hτ1 hFb'
    (fun ω hω _ k hk => le_of_mul_le_mul_left ((hvar ω hω k hk).trans_eq (by ring))
      (inv_pos.2 hV0))
  have hbad := cwk_bad e hν gr hmass hfit.2
  have hbT := cwk_bridge e hν gr hmass (H := fun w A y => transEnergy (e.state w A y))
    (B := 4 * (e.N : ℝ) ^ 4) (fun A => cwk_mTrans (cwk_mState e A
      (f := fun p : e.Sample × (Fin e.m → ℝ) => p) measurable_id))
    (fun _ _ _ => cwk_transEnergy_nonneg _)
    (fun w hw A y => (cwk_transEnergy_le (hU w hw A y)).trans_eq (by ring)) hj₀ hh
  have hJ0 : ∀ w A y, 0 ≤ e.feedJ w A y := fun w A y => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (cwk_omega_le e hτ0.le hτ1 A i).1 (norm_nonneg _))
      (Finset.sum_nonneg fun j _ => mul_nonneg (cwk_W_nonneg _ _ _)
        (by rw [← siteVec_dist_sq]; positivity))
  have hbJ := cwk_bridge e hν gr hmass (H := e.feedJ) (B := Cμ * (4 * (e.N : ℝ) ^ 4))
    (fun A => cwk_mFeed e A) hJ0 (fun w hw A y => (hJb w hw A y).2.trans
      ((mul_le_mul_of_nonneg_left (cwk_transEnergy_le (hU w hw A y)) hCμ).trans_eq (by ring)))
    hj₀ hh
  simp only [show ∀ (ω : e.GridΩ ng) k, e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k) =
    e.nodeS ω k from fun _ _ => rfl] at hbT
  have hen : ∑ k ∈ Finset.range j₀, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
      ∫ ω, e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr) ≤
      Cμ * ∑ k ∈ Finset.range j₀, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
        ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := integral_mono_ae (cwk_Jint e hν gr hmass hτ0.le hτ1 hJb k)
      ((cwk_dint e hν gr hmass hτ0.le hτ1 k).const_mul Cμ)
      (by filter_upwards [cwk_ae_grid e hν gr] with ω hω using (hJb ω.1 hω _ _).2)
    rw [integral_const_mul] at h
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (inv_nonneg.2
      (sq_nonneg (e.N : ℝ)))) (cwk_step_nonneg gr k)
    linarith only [this]
  have hbrD : 0 ≤ brD := cwk_cInt_nonneg e hν gr 𝒜 j₀ fun k y ω _ =>
    cwk_wEnergy_nonneg _ fun i k' => mul_nonneg (hG.nonneg y i) (cwk_profU_bounds hψ _ _).1
  have hiB : 0 ≤ e.initB ψ b := mul_nonneg (inv_nonneg.2 (sq_nonneg _))
    (integral_nonneg fun w => cwk_wEnergy_nonneg _ fun i k => (cwk_profU_bounds hψ _ _).1)
  have hS2 := (cwk_step_sq_sum gr hh).trans (mul_le_mul_of_nonneg_right ht₀T hh₀0)
  simp only [cwk_m_eq e, ← Finset.mul_sum] at hMR
  rw [show (e.ncp : ℝ) * Real.exp (-T) / 8 = Real.exp (-T) / 8 * e.ncp by ring] at hbad
  set dn := ∑ k ∈ Finset.range j₀, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
    ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr) with hdn_def
  set en := ∑ k ∈ Finset.range j₀, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
    ∫ ω, e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr) with hen_def
  set 𝒟' := ∫ s in (0 : ℝ)..clockTime gr j₀, ((e.N : ℝ) ^ 2)⁻¹ *
    e.mean (fun w A y => transEnergy (e.state w A y)) s with h𝒟'
  set ℰ' := ∫ s in (0 : ℝ)..clockTime gr j₀, ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s with hℰ'
  set MR := ((e.N : ℝ) ^ 2)⁻¹ *
    ∫ p, |clipWeak_R e gr ψ b G L₀ ϑ j₀ p.1 p.2| ∂entropyLink_Joint e hν gr with hMR_def
  set S2 := ∑ k ∈ Finset.range j₀, clockStep gr k ^ 2 with hS2_def
  set Bad := ∫ ω, (1 - (entropyLink_Good e (n := ng) T).indicator
    (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) ∂e.gridLaw hν gr with hBad
  obtain ⟨hdn0, hdnB, h𝒟0, hd𝒟⟩ := hbT
  obtain ⟨hen0, -, hℰ0, heℰ⟩ := hbJ
  rw [abs_le] at hd𝒟 heℰ
  have hu0 : 0 ≤ D₀ * h₀ := mul_nonneg (by rw [hD₀]; positivity) hh₀0
  have hB1 : 1 ≤ B := by rw [hB]; exact le_add_of_nonneg_left (by positivity)
  have hε2 : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_left hε0.le hε1
  have hu1 : D₀ * h₀ ≤ ε ^ 2 / 3 := by nlinarith only [hDh, hu0, hB1]
  have hDt : 8 * (e.N : ℝ) ^ 6 * e.ncp * (1 + Cμ) * clockTime gr j₀ * h₀ ≤ D₀ * h₀ := by
    have hq : 1 ≤ 1 + 4 * Cv * ϑ⁻¹ ^ 4 := le_add_of_nonneg_right (by positivity)
    have h1 := mul_le_mul_of_nonneg_left ht₀T
      (by positivity : (0 : ℝ) ≤ 8 * (e.N : ℝ) ^ 6 * e.ncp * (1 + Cμ) * h₀)
    have h2 := mul_le_mul_of_nonneg_left hq
      (by positivity : (0 : ℝ) ≤ 8 * (e.N : ℝ) ^ 6 * e.ncp * (1 + Cμ) * T * h₀)
    have h3 : (0 : ℝ) ≤ (12 * ((e.N : ℝ) ^ 2 * e.ncp) ^ 2 * Fb ^ 2 * T +
      18 * ((e.N : ℝ) ^ 2 * e.ncp) ^ 4 * Fb ^ 2 * T ^ 2) * h₀ := by positivity
    rw [hD₀]; linarith only [h1, h2, h3]
  have hNT : 0 ≤ 8 * (e.N : ℝ) ^ 6 * e.ncp * clockTime gr j₀ * h₀ := by positivity
  have hdu : dn ≤ 𝒟' + D₀ * h₀ ∧ 𝒟' ≤ dn + D₀ * h₀ ∧ en ≤ ℰ' + D₀ * h₀ ∧
      ℰ' ≤ en + D₀ * h₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith only [mul_nonneg hNT hCμ, hDt, hd𝒟.1, hd𝒟.2, heℰ.1, heℰ.2]
  have h4T := mul_le_mul_of_nonneg_left ht₀T (by positivity : (0 : ℝ) ≤ 4 * (e.N : ℝ) ^ 4)
  have hp3 : (0 : ℝ) ≤ 4 * (e.N : ℝ) ^ 4 * T * Cμ := by positivity
  have hε13 : ε ^ 2 / 3 ≤ 1 := by linarith
  have h𝒟B : 𝒟' ≤ B := by rw [hB]; linarith only [hdu.2.1, hdnB, h4T, hp3, hu1, hε13]
  have hℰB : ℰ' ≤ B := by
    rw [hB]
    linarith only [hdu.2.2.2, hen, mul_le_mul_of_nonneg_left (hdnB.trans h4T) hCμ, hu1, hε13,
      (by positivity : (0 : ℝ) ≤ 4 * (e.N : ℝ) ^ 4 * T)]
  have hsq : √(dn * en) ≤ √(𝒟' * ℰ') + ε := by
    refine (Real.sqrt_le_sqrt (mul_le_mul hdu.1 hdu.2.2.1 hen0
      (by linarith only [h𝒟0, hu0]))).trans
      ((cwk_sqrt_shift h𝒟0 hℰ0 hu0 hu0 h𝒟B hℰB).trans (add_le_add le_rfl ?_))
    rw [Real.sqrt_le_left hε0.le]
    have hu2 : D₀ * h₀ * (D₀ * h₀) ≤ D₀ * h₀ :=
      mul_le_of_le_one_left hu0 (hu1.trans hε13)
    nlinarith only [hu2, hDh, hε2]
  have hen' : en ≤ √Cμ * √(dn * en) := by
    rw [← Real.sqrt_mul hCμ, Real.le_sqrt hen0 (mul_nonneg hCμ (mul_nonneg hdn0 hen0))]
    nlinarith only [mul_le_mul_of_nonneg_right hen hen0]
  have hsm := cwk_small hN0 hn0 ht₀ ht₀T hh₀0 hh₀1 hbad.2 (Real.exp_pos _).le hε0 hε1 hCv hCμ
    hΔ0 hΔ2 h𝒟0 hd𝒟.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hS2 hD₀
    hu1 hn hMR
  have hdn3 : dn ≤ 𝒟' + ε ^ 2 / 3 := by linarith only [hdu.1, hu1]
  exact cwk_close hct hℓ1 hβ.le hν0 hCg hCa hCt hCe hΔ0 hΔ2 (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by linarith)) (by linarith) ht₀T hε0 hε1 hC1 hC2 hC3 hC4 hC5 hC6 hεη
    hbrD hiB hdn0 h𝒟0 hdn3 hsq hen' hsm.1 hsm.2 hS

end Finish

/-- (43.22) on the clock grid of the experiment: for `g = λ_{L₀} ∗ π`,
`g_i = (g ∗ P_m)(y − i)`, the test `X'_{m,y}`, the length weight `w = r²ψ_s(r)`, any positive
radii `R_j` (functions of the node, the centre and the sample) and jointly measurable events,
the integrated weak-link sum `𝒲_ϑ` is bounded with a constant independent of `ϑ`; the copy
count and the mesh are uniform in `m, L₀, π, β, b, ψ, r_*`, the prefix, the radii and the events. -/
theorem clip_weak {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (a cl C₀ : ℝ) (ha : 0 < a)
    (hcl : 0 < cl) (hcC : cl < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Experiment), e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 →
    ∀ T ν ϑ : ℝ, 2 ≤ T → 0 ≤ ν → 0 < ϑ → ϑ ≤ Real.exp (-1) → 0 < e.τ →
      e.τ ≤ Real.exp (-(2 * T)) →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ (j₀ : ℕ), j₀ ≤ ng →
      ∀ (m : ℕ) (L₀ : ℝ) (π : Measure (ℝ × ℝ)), IsProbabilityMeasure π → (2 : ℝ) ^ m ≤ L₀ →
        L₀ ≤ e'.N →
      ∀ (β : ℝ) (b ψ rs : ℝ → ℝ), 0 < β → β ≤ Real.log 2 / 4 → IsLogLip β ψ →
        LipschitzWith ν.toNNReal b → (∀ s, 0 < rs s) →
      ∀ (Rad : ℕ → ℝ × ℝ → e'.GridΩ ng → Site e'.N → ℝ), (∀ k y ω i, 0 < Rad k y ω i) →
      ∀ (𝒜 : ℝ × ℝ → Set (e'.GridΩ ng)),
        MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
        let t₀ := clockTime gr j₀
        let g := clipG e'.N L₀ π
        let G : ℝ × ℝ → Site e'.N → ℝ := fun y i => gKer e'.N (m + 1) g y (siteEmb i)
        let ℓ := Real.log ϑ⁻¹
        let Δ := clipDelta ψ b rs (2 ^ m) t₀
        let 𝒟 := ∫ s in (0 : ℝ)..t₀, e'.energy s
        let ℰ := ∫ s in (0 : ℝ)..t₀, ((e'.N : ℝ) ^ 2)⁻¹ * e'.mean e'.feedJ s
        let brD := e'.cInt hν gr 𝒜 (fun k y ω =>
          wEnergy (e'.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y)) j₀
        let brZ := e'.cInt hν gr 𝒜 (fun k y ω =>
          clipZ e'.N m g y (e'.nodeS ω k) ψ (b (clockTime gr k)) (rs (clockTime gr k))) j₀
        e'.cInt hν gr 𝒜 (fun k y ω =>
            clipWeak (e'.nodeS ω k) (G y) (Rad k y ω) ψ (b (clockTime gr k)) a cl C₀ ϑ) j₀ ≤
          C * ((ℓ⁻¹ + β * (1 + ν)) * brD + Real.sqrt (brD * brZ) + e'.initB ψ b +
            (Δ + Real.exp (-T)) * 𝒟 + Real.sqrt (𝒟 * ℰ) + ϑ⁻¹ ^ 2 * Real.sqrt (Δ * 𝒟)) + η := by
  obtain ⟨c₁, Cg, hc₁, hCg, hgen⟩ := clip_gen hχ
  obtain ⟨c₂, Cv, hc₂, hCv, hvar⟩ := clip_var hχ
  obtain ⟨Ct, Ca, ct, hCt, hCa, hct, htr⟩ := clip_transfer a C₀ ha (hcl.trans hcC)
  obtain ⟨Ce, hCe, herr⟩ := clipErr_int
  obtain ⟨c₃, Cμ, hc₃, hCμ, hang⟩ := angular_moments hχ
  have hq := Real.sqrt_nonneg
  have hK5 : 0 ≤ 4 * Cg * √Cg + 2 * Cg * Cg * √Cμ := by positivity
  have hK6 : 0 ≤ 2 * √(2 * Cv) := by positivity
  have hK4 : 0 ≤ 8 * (Cg + Ct) * Ce + 8 * ct := by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (4 * (Cg + Ca) + 12 + 4 * Ct + 6 + (8 * (Cg + Ct) * Ce + 8 * ct) +
      (4 * Cg * √Cg + 2 * Cg * Cg * √Cμ) + 2 * √(2 * Cv)) / ct := ⟨_, rfl⟩
  have hcC : ct * C = 4 * (Cg + Ca) + 12 + 4 * Ct + 6 + (8 * (Cg + Ct) * Ce + 8 * ct) +
      (4 * Cg * √Cg + 2 * Cg * Cg * √Cμ) + 2 * √(2 * Cv) := by
    rw [hC, mul_div_cancel₀ _ hct.ne']
  have hC1 : 4 * (Cg + Ca) + 12 ≤ ct * C := by rw [hcC]; linarith [hCt.le]
  have hC2 : 4 * Ct ≤ ct * C := by rw [hcC]; linarith [hCg.le, hCa.le]
  have hC3 : (6 : ℝ) ≤ ct * C := by rw [hcC]; linarith [hCg.le, hCa.le, hCt.le]
  have hC4 : 8 * (Cg + Ct) * Ce + 8 * ct ≤ ct * C := by rw [hcC]; linarith [hCg.le, hCa.le, hCt.le]
  have hC5 : 4 * Cg * √Cg + 2 * Cg * Cg * √Cμ ≤ ct * C := by
    rw [hcC]; linarith [hCg.le, hCa.le, hCt.le]
  have hC6 : 2 * √(2 * Cv) ≤ ct * C := by rw [hcC]; linarith [hCg.le, hCa.le, hCt.le]
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨C, hC0, fun e he hM hmass T ν ϑ hT hν0 hϑ hϑe hτ0 hτe η hη => ?_⟩
  have hτ1 : e.τ ≤ 1 := hτe.trans (Real.exp_le_one_iff.2 (by linarith))
  have hτ1' : e.τ < 1 := hτe.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  have hℓ1 : 1 ≤ Real.log ϑ⁻¹ := by
    rw [Real.log_inv]; have := Real.log_le_log hϑ hϑe; rw [Real.log_exp] at this; linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = shiftCut e.M / markProb e.M := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := hΛ ▸ div_pos (Real.rpow_pos_of_pos hM _) (Real.exp_pos _)
  have hN0 : (0 : ℝ) < e.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨Fb, hFb⟩ : ∃ Fb : ℝ, Fb = 3 * Real.log ϑ⁻¹ * (4 * (e.N : ℝ) ^ 4 * (15 * (e.N : ℝ) ^ 2)) :=
    ⟨_, rfl⟩
  obtain ⟨W₁, hW₁⟩ : ∃ W₁ : ℝ, W₁ = 8 * (Cg + Ct) * Ce + 8 * ct +
      (4 * Cg * √Cg + 2 * Cg * Cg * √Cμ) + 2 * ct + 2 := ⟨_, rfl⟩
  have hW₁0 : 0 ≤ W₁ := by rw [hW₁]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min 1 (ct * η / (W₁ + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := hε ▸ min_le_left _ _
  have hεW : W₁ * ε ≤ ct * η := by
    have h1 : ε ≤ ct * η / (W₁ + 1) := hε ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ ε := hε0.le
    linarith only [h1, h2]
  have hT0 : 0 < T := by linarith
  have hε₁ : 0 < ct * ε / (2 * T) := by positivity
  obtain ⟨p₀, hp₀, hgen'⟩ := hgen e he hM hτ0.le hτ1 ϑ hϑ hϑe _ hε₁
  obtain ⟨n₁, hn₁⟩ := cwk_exp_small (c := Real.exp (-T) / 8)
    (K := 8 * (e.N : ℝ) ^ 6 * T + 2 * ((e.N : ℝ) ^ 2) ^ 2 * (2 * Fb) ^ 2 * T) (by positivity)
    (by positivity : (0 : ℝ) < ε ^ 2 / 3)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + 32 / e.τ + 1 / (e.τ * p₀) + 1 / (c₁ * Λ) + 1 / (c₂ * Λ) +
      1 / (c₃ * Λ) := ⟨_, rfl⟩
  obtain ⟨hX0, hX1, hX2, hX3, hX4⟩ : 0 < 32 / e.τ ∧ 0 < 1 / (e.τ * p₀) ∧ 0 < 1 / (c₁ * Λ) ∧
      0 < 1 / (c₂ * Λ) ∧ 0 < 1 / (c₃ * Λ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  refine ⟨max n₁ ⌈X⌉₊, fun ncp hn => ?_⟩
  have hXn : X ≤ ncp := (Nat.le_ceil X).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn0 : (1 : ℝ) ≤ ncp := by rw [hX] at hXn; linarith only [hXn, hX0, hX1, hX2, hX3, hX4]
  have hXc : ∀ c : ℝ, 0 < c → 1 / (c * Λ) ≤ X → copyBeta e.τ ncp / Λ ≤ c := fun c hc h => by
    have h' := h.trans hXn
    rw [copyBeta, div_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h'
    have h1 : 1 - e.τ ≤ 1 := by linarith only [hτ0]
    linarith only [h', h1]
  have hrat₁ := hXc c₁ hc₁ (by rw [hX]; linarith only [hX0, hX1, hX3, hX4])
  have hrat₂ := hXc c₂ hc₂ (by rw [hX]; linarith only [hX0, hX1, hX2, hX4])
  have hrat₃ := hXc c₃ hc₃ (by rw [hX]; linarith only [hX0, hX1, hX2, hX3])
  rw [hΛ] at hrat₁ hrat₂ hrat₃
  have hpτ : 1 / ((ncp : ℝ) * e.τ) ≤ p₀ ∧ 1 / ((ncp : ℝ) * e.τ) ≤ 1 / 32 := by
    constructor
    · rw [div_le_iff₀ (by positivity)]
      have h : 1 / (e.τ * p₀) ≤ ncp := by rw [hX] at hXn; linarith only [hXn, hX0, hX2, hX3, hX4]
      rw [div_le_iff₀ (by positivity)] at h; linarith only [h]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h : 32 / e.τ ≤ ncp := by rw [hX] at hXn; linarith only [hXn, hX1, hX2, hX3, hX4]
      rw [div_le_iff₀ hτ0] at h; linarith only [h]
  intro E
  have hncp : 0 < E.ncp := by exact_mod_cast (show (0 : ℝ) < ncp by linarith only [hn0])
  have hν' : IsProbabilityMeasure E.shift :=
    E.shift_isProb (by rw [show E.χ = χ from he]; exact hχ)
  have hang' : ∀ z : ℂ, ‖z‖ < 1 → ‖closeMean E.shift (copyBeta E.τ E.ncp) z‖ ≤ Cμ := fun z hz => by
    have h := (hang _ (shiftCut e.M / markProb e.M)
      (show 0 < copyBeta e.τ ncp from div_pos (by linarith only [hτ1'])
      (by linarith only [hn0])) (hΛ ▸ hΛ0) hrat₃ z hz).2.1
    rw [← he] at h; exact h
  have hse : ∀ S i, 0 ≤ siteEnergy (N := E.N) S i := fun S i => Finset.sum_nonneg fun j _ =>
    mul_nonneg (cwk_W_nonneg _ _ _) (by rw [← siteVec_dist_sq]; positivity)
  have hJb : ∀ w : E.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y,
      0 ≤ E.feedJ w A y ∧ E.feedJ w A y ≤ Cμ * transEnergy (E.state w A y) := fun w hw A y => by
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg
      (cwk_omega_le E hτ0.le hτ1 A i).1 (norm_nonneg _)) (hse _ i),
      (E.feedJ_le hτ0.le hτ1 w A y).trans ?_⟩
    rw [show transEnergy (E.state w A y) = ∑ i, siteEnergy (E.state w A y) i from rfl,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (cwk_copyMean_le E hτ0.le hCμ.le hang' hw hτ1 A y i) (hse _ i)
  have hμ : ∀ w : E.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y' j, ‖E.copyMean w A y' j‖ ≤ Cμ :=
    fun w hw A y' j => cwk_copyMean_le E hτ0.le hCμ.le hang' hw hτ1 A y' j
  have hcp : ∀ A i, copyP E.τ (E.closed A) i ≤ 1 / ((ncp : ℝ) * e.τ) := fun A i =>
    copyP_le hτ0 hτ1 hncp (E.closed A) i
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℝ, D₀ = 8 * ((e.N : ℝ) ^ 2 * ncp) * (e.N : ℝ) ^ 4 * T * (1 + Cμ) *
      (1 + 4 * Cv * ϑ⁻¹ ^ 4) + 12 * ((e.N : ℝ) ^ 2 * ncp) ^ 2 * Fb ^ 2 * T +
      18 * ((e.N : ℝ) ^ 2 * ncp) ^ 4 * Fb ^ 2 * T ^ 2 := ⟨_, rfl⟩
  have hD₀0 : 0 ≤ D₀ := by rw [hD₀]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 4 * (e.N : ℝ) ^ 4 * T * (1 + Cμ) + 1 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ, h₀ = min (min 1 (1 / (1 + ν)))
      (ε ^ 2 / (3 * (D₀ + 1) * (2 * B + 1))) := ⟨_, rfl⟩
  have hh₀0 : 0 < h₀ := by rw [hh₀]; positivity
  have hh₀1 : h₀ ≤ 1 := hh₀ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hh₀ν : ν * h₀ ≤ 1 := by
    have h : h₀ ≤ 1 / (1 + ν) := by rw [hh₀]; exact (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith only [hν0])] at h
    linarith only [h, hh₀0]
  have hDh : D₀ * h₀ * (2 * B + 1) ≤ ε ^ 2 / 3 := by
    have h : h₀ ≤ ε ^ 2 / (3 * (D₀ + 1) * (2 * B + 1)) := hh₀ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    have h2 := mul_nonneg hh₀0.le (by positivity : 0 ≤ 2 * B + 1)
    linarith only [h, h2]
  refine ⟨hν', h₀, hh₀0, fun ng gr hfit j₀ hj₀ m L₀ π hπ hmL hLN β b ψ rs hβ hβ4 hψ hb hrs Rad
    hRad 𝒜 h𝒜 => ?_⟩
  have hh : ∀ k < j₀, clockStep gr k ≤ h₀ := fun k hk => hfit.1 k (by omega)
  have ht₀ := cwk_time_nonneg gr j₀
  have hI : ∀ k ≤ j₀, clockTime gr k ∈ Set.Icc 0 (clockTime gr j₀) := fun k hk =>
    ⟨cwk_time_nonneg gr k, cwk_time_mono gr hk⟩
  have hU := fun (w : E.Sample) (hw : ∀ x, 0 ≤ w.2 x) A y => E.state_unitary hτ0.le hτ1 hw A y
  have hst := cwk_step_exp gr hβ (by linarith only [hβ4, Real.log_pos one_lt_two]) hν0 hb hh hh₀ν
  have hL0 : 0 < L₀ := lt_of_lt_of_le (by positivity) hmL
  have hg := cwk_clipG_density E.N hL0 hLN (π := π)
  have hGs := cwk_spread (π := π) hmL hLN
  have hG1 : ∀ y i, gKer E.N (m + 1) (clipG E.N L₀ π) y (siteEmb i) ≤ 15 := fun y i =>
    (hGs.le y i).trans
      (div_le_self (by norm_num) (one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))))
  -- the sup `Δ` of (43.21)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = clipDelta ψ b rs (2 ^ m) (clockTime gr j₀) := ⟨_, rfl⟩
  have hfn : ∀ p : ℝ × ℝ, p ∈ Set.Icc 0 (clockTime gr j₀) ×ˢ Set.Ioi 0 →
      0 ≤ ψ (Real.logb 2 p.2 - b p.1) * (min 1 (p.2 / 2 ^ m) + min 1 (rs p.1 / p.2)) ∧
      ψ (Real.logb 2 p.2 - b p.1) * (min 1 (p.2 / 2 ^ m) + min 1 (rs p.1 / p.2)) ≤ 2 :=
    fun p hp => by
      have h1 := hψ.pos (Real.logb 2 p.2 - b p.1)
      have h2 := hψ.le_one (Real.logb 2 p.2 - b p.1)
      have h3 : 0 ≤ min 1 (p.2 / 2 ^ m) := le_min zero_le_one (div_nonneg hp.2.le (by positivity))
      have h4 : 0 ≤ min 1 (rs p.1 / p.2) := le_min zero_le_one (div_nonneg (hrs _).le hp.2.le)
      have h5 := min_le_left 1 (p.2 / 2 ^ m)
      have h6 := min_le_left 1 (rs p.1 / p.2)
      have h7 := mul_le_mul_of_nonneg_right h2 (add_nonneg h3 h4)
      exact ⟨mul_nonneg h1.le (add_nonneg h3 h4), by linarith only [h7, h5, h6]⟩
  have hbdd : BddAbove ((fun p : ℝ × ℝ => ψ (Real.logb 2 p.2 - b p.1) *
      (min 1 (p.2 / 2 ^ m) + min 1 (rs p.1 / p.2))) '' (Set.Icc 0 (clockTime gr j₀) ×ˢ
        Set.Ioi 0)) := ⟨2, by rintro _ ⟨p, hp, rfl⟩; exact (hfn p hp).2⟩
  have hΔs : ∀ s ∈ Set.Icc 0 (clockTime gr j₀), ∀ r : ℝ, 0 < r →
      ψ (Real.logb 2 r - b s) * (min 1 (r / 2 ^ m) + min 1 (rs s / r)) ≤ Δ := fun s hs r hr =>
    hΔ ▸ le_csSup hbdd ⟨(s, r), ⟨hs, hr⟩, rfl⟩
  have hΔ0 : 0 ≤ Δ := (hfn (0, 1) ⟨⟨le_rfl, ht₀⟩, one_pos⟩).1.trans (hΔs 0 ⟨le_rfl, ht₀⟩ 1 one_pos)
  have hΔ2 : Δ ≤ 2 := hΔ ▸ csSup_le ⟨_, ⟨(0, 1), ⟨⟨le_rfl, ht₀⟩, one_pos⟩, rfl⟩⟩
    (by rintro _ ⟨p, hp, rfl⟩; exact (hfn p hp).2)
  have hΔv : ∀ k < j₀, ∀ r : ℝ, 0 < r →
      ψ (Real.logb 2 r - b (clockTime gr (k + 1))) * min 1 (r / 2 ^ m) ≤ Δ := fun k hk r hr => by
    have h1 := hΔs _ (hI (k + 1) hk) r hr
    have := mul_nonneg (hψ.pos (Real.logb 2 r - b (clockTime gr (k + 1)))).le
      (le_min zero_le_one (div_nonneg (hrs (clockTime gr (k + 1))).le hr.le) :
        (0 : ℝ) ≤ min 1 (rs (clockTime gr (k + 1)) / r))
    rw [mul_add] at h1
    linarith only [h1, this]
  have hΔtr : ∀ k < j₀, ∀ r : ℝ, 0 < r → ψ (Real.logb 2 r - b (clockTime gr (k + 1))) *
      (min 1 (r / 2 ^ m) + min 1 (rs (clockTime gr k) / r)) ≤ 2 * Δ := fun k hk r hr => by
    have h1 := hΔs _ (hI k hk.le) r hr
    have h2 := cwk_psi_two hψ ((hst k hk).1.trans (hst k hk).2) (Real.logb 2 r)
    have h4 : 0 ≤ min 1 (r / 2 ^ m) + min 1 (rs (clockTime gr k) / r) :=
      add_nonneg (le_min zero_le_one (div_nonneg hr.le (by positivity)))
        (le_min zero_le_one (div_nonneg (hrs _).le hr.le))
    have h5 := mul_le_mul_of_nonneg_right h2 h4
    linarith only [h1, h5]
  subst hΔ
  have hvarS : ∀ ω : E.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀,
      ((E.N : ℝ) ^ 2)⁻¹ * ∫ y in torusBox E.N, clockSqRate (fun _ => E.shift)
        (clipWeak_F E ψ b (fun y i => gKer E.N (m + 1) (clipG E.N L₀ π) y (siteEmb i)) L₀ ϑ ω.1 y)
        (clockRung ω.2 k) (clockY ω.2 k) (clockTime gr (k + 1)) ≤
      Cv * ϑ⁻¹ ^ 4 * clipDelta ψ b rs (2 ^ m) (clockTime gr j₀) *
        (((E.N : ℝ) ^ 2)⁻¹ * transEnergy (E.nodeS ω k)) :=
    fun ω hω k hk => by
      simp only [cwk_sq_eq]
      exact hvar E he hM hτ0.le hτ1 hrat₂ ω.1 hω (clockRung ω.2 k) (clockY ω.2 k)
        (fun i => (hcp _ i).trans hpτ.2) ϑ hϑ hϑe m L₀ π hπ hmL hLN β b ψ (clockTime gr (k + 1)) _
        hψ (hΔv k hk)
  exact cwk_finish E hν' gr hmass hτ0 hτ1 hT hτe hncp hg hGs hG1 hβ hν0 hψ hϑ hϑe L₀ hΔ0 hΔ2
    hh₀0.le hh₀1 hj₀ hfit rs Rad a cl C₀ 𝒜 h𝒜 hct hCa.le hCt.le hCg.le hCe.le hCv.le hCμ.le
    hC1 hC2 hC3 hC4 hC5 hC6 (hW₁ ▸ hεW) hε0 hε1 hFb hD₀ hB hDh
    (hn₁ ncp ((le_max_left _ _).trans hn))
    hst hμ hJb _
    (fun ω hω k hk y => (cwk_gen_eq E ψ b _ L₀ ϑ ω.1 y _ _ _).trans_le
      ((hgen' ncp hrat₁ ω.1 hω (clockRung ω.2 k) (clockY ω.2 k)
      (fun i => (hcp _ i).trans hpτ.1) m L₀ π hπ hmL hLN β b ψ (clockTime gr (k + 1)) _ hβ hβ4
      hψ (by positivity)).1 y))
    (fun ω hω k hk y => htr E.N m L₀ π hπ hmL hLN (E.nodeS ω k) (hU ω.1 hω _ _).2
      (fun j => copyOmega E.τ (E.closed (clockRung ω.2 k)) j)
      (fun j => cwk_omega_le E hτ0.le hτ1 _ j) ϑ hϑ hϑe β b ψ (fun _ => rs (clockTime gr k))
      (clockTime gr (k + 1)) _ hβ hβ4 hψ (hrs _) (hΔtr k hk) cl (Rad k y ω) (hRad k y ω) y)
    (fun ω hω k hk => (hgen' ncp hrat₁ ω.1 hω (clockRung ω.2 k) (clockY ω.2 k)
      (fun i => (hcp _ i).trans hpτ.1) m L₀ π hπ hmL hLN β b ψ (clockTime gr (k + 1)) _ hβ hβ4
      hψ (by positivity)).2)
    (fun ω hω k hk => (herr E.N m L₀ π hπ hmL hLN (E.nodeS ω k) (hU ω.1 hω _ _).2 β ψ b
      (clockTime gr (k + 1)) _ hβ hβ4 hψ fun r hr => (hΔv k hk r hr).trans
        (by linarith only [hΔ0])).2)
    hvarS


/-! ### The threshold before the cell choice -/

section CwkShift

/-- The sample with the potential lowered by `E' − E`, where `E'` is the energy of the cell choice
`cc'` and `E` that of `ee`. -/
def clipWeak_shift (ee : Experiment) (cc' : CellChoice (cellSide ee.M))
    (w : ee.Sample) : ee.Sample :=
  (fun x => w.1 x - (cc'.E - ee.cc.E), w.2)

/-- The state of `ee.withCell cc'` at a sample is the state of `ee` at the shifted sample: the
energy enters the scattering matrix only through `Ĥ − E`. -/
private theorem cwk_state_shift (ee : Experiment) (cc' : CellChoice (cellSide ee.M))
    (w : ee.Sample) :
    (ee.withCell cc').state w = ee.state (clipWeak_shift ee cc' w) := by
  funext A y
  show physCopyState (torusHam ee.N w.1) w.2 ee.τ (ee.closed A) (y ∘ ee.lab) cc'.E =
    physCopyState (torusHam ee.N (fun x => w.1 x - (cc'.E - ee.cc.E))) w.2 ee.τ (ee.closed A)
      (y ∘ ee.lab) ee.cc.E
  unfold physCopyState scatMatrix scatResolvent
  have h : (physHam (torusHam ee.N w.1) w.2 (ee.closed A) (y ∘ ee.lab)).map (fun t => (t : ℂ)) -
      (cc'.E : ℂ) • (1 : Matrix (Site ee.N) (Site ee.N) ℂ) =
      (physHam (torusHam ee.N (fun x => w.1 x - (cc'.E - ee.cc.E))) w.2 (ee.closed A)
        (y ∘ ee.lab)).map (fun t => (t : ℂ)) -
        (ee.cc.E : ℂ) • (1 : Matrix (Site ee.N) (Site ee.N) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [physHam, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      simp only [smul_eq_mul, mul_one]
      push_cast
      ring
    · simp [physHam, torusHam, hij]
  rw [h]

/-- The angular mean of `ee.withCell cc'` at a sample is that of `ee` at the shifted sample. -/
private theorem cwk_copyMean_shift (ee : Experiment) (cc' : CellChoice (cellSide ee.M))
    (w : ee.Sample) :
    (ee.withCell cc').copyMean w = ee.copyMean (clipWeak_shift ee cc' w) := by
  funext A y i
  unfold Experiment.copyMean
  rw [cwk_state_shift]
  rfl

/-- The feed `𝒥` of `ee.withCell cc'` at a sample is that of `ee` at the shifted sample. -/
private theorem cwk_feedJ_shift (ee : Experiment) (cc' : CellChoice (cellSide ee.M))
    (w : ee.Sample) :
    (ee.withCell cc').feedJ w = ee.feedJ (clipWeak_shift ee cc' w) := by
  funext A y
  unfold Experiment.feedJ
  rw [cwk_copyMean_shift, cwk_state_shift]
  rfl

/-- The conclusion of the generator bound (43.29) [eq:FF9] at the state of the experiment `e'`,
the sample `w`, the clock set `A` and the shifts `y`. -/
def clipWeak_genConcl (e' : Experiment) (C ϑ ε : ℝ) (w : e'.Sample) (A : Finset (Fin e'.m))
    (y : Fin e'.m → ℝ) (m : ℕ) (L₀ : ℝ) (π : Measure (ℝ × ℝ)) (b ψ : ℝ → ℝ) (s Δ : ℝ) :
    Prop :=
  let S := e'.state w A y
  let G : ℝ × ℝ → Site e'.N → ℝ := fun yc i =>
    gKer e'.N (m + 1) (clipG e'.N L₀ π) yc (siteEmb i)
  let r : Site e'.N → Site e'.N → ℝ := fun a d => ‖siteVec e'.N a - siteVec e'.N d‖
  let wt : ℝ → ℝ := profU ψ (b s)
  let ℓ := Real.log ϑ⁻¹
  let ωc : Site e'.N → ℝ := fun j => copyOmega e'.τ (e'.closed A) j
  let μ := e'.copyMean w A y
  let U₀ := (S - 1) * Matrix.diagonal (fun j => (ωc j : ℂ) * μ j) * (S - 1)
  let wo : ℝ × ℝ → Site e'.N → Site e'.N → ℝ := fun yc => oneWeight ψ b G s yc
  let Dw : ℝ × ℝ → ℝ := fun yc => wEnergy S (wo yc)
  let Mo : ℝ × ℝ → ℝ := fun yc => ∑ i, ∑ k, wo yc i k * ‖U₀ i k‖ ^ 2
  let Jo : ℝ × ℝ → ℝ := fun yc => ∑ j, ωc j * ‖μ j‖ *
    ((∑ k, scatW S j k * wo yc j k) +
      scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * wo yc i k)
  (∀ yc, clockGen (fun _ => e'.shift)
      (fun A' y' _ => clipF (e'.state w A' y') (clipV ψ b G L₀ s yc) ϑ) A y 0 ≤
    (∑ j, ∑ i, ∑ k, ωc j * G yc j * scatW S i j * scatP S j k *
        (wt (r i k) * clipLplus S ϑ i j k -
          wt (r i j) * clipEntry S ϑ i j (wQ (scatW S) i j) -
          wt (r j k) * clipEntry S ϑ j k (wQ (scatW S) j k))) +
      C * Dw yc + C * ℓ * (clipErr S ψ b G L₀ s Δ yc + Real.sqrt (Dw yc * Mo yc) + Jo yc) +
      ε) ∧
  ∫ yc in torusBox e'.N, (Mo yc + Jo yc) ≤ C * e'.feedJ w A y

/-- The generator bound at the state of `ee.withCell cc'` follows from the bound at the state of
`ee` at the shifted sample. -/
private theorem clipWeak_genConcl_shift (ee : Experiment) (cc' : CellChoice (cellSide ee.M))
    (C ϑ ε : ℝ) (w : ee.Sample) (A : Finset (Fin ee.m)) (y : Fin ee.m → ℝ) (m : ℕ) (L₀ : ℝ)
    (π : Measure (ℝ × ℝ)) (b ψ : ℝ → ℝ) (s Δ : ℝ)
    (h : clipWeak_genConcl ee C ϑ ε (clipWeak_shift ee cc' w) A y m L₀ π b ψ s Δ) :
    clipWeak_genConcl (ee.withCell cc') C ϑ ε w A y m L₀ π b ψ s Δ := by
  unfold clipWeak_genConcl at h ⊢
  simp only [cwk_state_shift, cwk_copyMean_shift, cwk_feedJ_shift]
  exact h

end CwkShift

/-- `clip_weak` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem clip_weak' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (a cl C₀ : ℝ) (ha : 0 < a)
    (hcl : 0 < cl) (hcC : cl < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Experiment), e.χ = χ → 0 < e.M →
    ∀ T ν ϑ : ℝ, 2 ≤ T → 0 ≤ ν → 0 < ϑ → ϑ ≤ Real.exp (-1) → 0 < e.τ →
      e.τ ≤ Real.exp (-(2 * T)) →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ (j₀ : ℕ), j₀ ≤ ng →
      ∀ (m : ℕ) (L₀ : ℝ) (π : Measure (ℝ × ℝ)), IsProbabilityMeasure π → (2 : ℝ) ^ m ≤ L₀ →
        L₀ ≤ e'.N →
      ∀ (β : ℝ) (b ψ rs : ℝ → ℝ), 0 < β → β ≤ Real.log 2 / 4 → IsLogLip β ψ →
        LipschitzWith ν.toNNReal b → (∀ s, 0 < rs s) →
      ∀ (Rad : ℕ → ℝ × ℝ → e'.GridΩ ng → Site e'.N → ℝ), (∀ k y ω i, 0 < Rad k y ω i) →
      ∀ (𝒜 : ℝ × ℝ → Set (e'.GridΩ ng)),
        MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
        let t₀ := clockTime gr j₀
        let g := clipG e'.N L₀ π
        let G : ℝ × ℝ → Site e'.N → ℝ := fun y i => gKer e'.N (m + 1) g y (siteEmb i)
        let ℓ := Real.log ϑ⁻¹
        let Δ := clipDelta ψ b rs (2 ^ m) t₀
        let 𝒟 := ∫ s in (0 : ℝ)..t₀, e'.energy s
        let ℰ := ∫ s in (0 : ℝ)..t₀, ((e'.N : ℝ) ^ 2)⁻¹ * e'.mean e'.feedJ s
        let brD := e'.cInt hν gr 𝒜 (fun k y ω =>
          wEnergy (e'.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y)) j₀
        let brZ := e'.cInt hν gr 𝒜 (fun k y ω =>
          clipZ e'.N m g y (e'.nodeS ω k) ψ (b (clockTime gr k)) (rs (clockTime gr k))) j₀
        e'.cInt hν gr 𝒜 (fun k y ω =>
            clipWeak (e'.nodeS ω k) (G y) (Rad k y ω) ψ (b (clockTime gr k)) a cl C₀ ϑ) j₀ ≤
          C * ((ℓ⁻¹ + β * (1 + ν)) * brD + Real.sqrt (brD * brZ) + e'.initB ψ b +
            (Δ + Real.exp (-T)) * 𝒟 + Real.sqrt (𝒟 * ℰ) + ϑ⁻¹ ^ 2 * Real.sqrt (Δ * 𝒟)) + η := by
  obtain ⟨c₁, Cg, hc₁, hCg, hgen⟩ := clip_gen hχ
  obtain ⟨c₂, Cv, hc₂, hCv, hvar⟩ := clip_var hχ
  obtain ⟨Ct, Ca, ct, hCt, hCa, hct, htr⟩ := clip_transfer a C₀ ha (hcl.trans hcC)
  obtain ⟨Ce, hCe, herr⟩ := clipErr_int
  obtain ⟨c₃, Cμ, hc₃, hCμ, hang⟩ := angular_moments hχ
  have hq := Real.sqrt_nonneg
  have hK5 : 0 ≤ 4 * Cg * √Cg + 2 * Cg * Cg * √Cμ := by positivity
  have hK6 : 0 ≤ 2 * √(2 * Cv) := by positivity
  have hK4 : 0 ≤ 8 * (Cg + Ct) * Ce + 8 * ct := by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (4 * (Cg + Ca) + 12 + 4 * Ct + 6 + (8 * (Cg + Ct) * Ce + 8 * ct) +
      (4 * Cg * √Cg + 2 * Cg * Cg * √Cμ) + 2 * √(2 * Cv)) / ct := ⟨_, rfl⟩
  have hcC : ct * C = 4 * (Cg + Ca) + 12 + 4 * Ct + 6 + (8 * (Cg + Ct) * Ce + 8 * ct) +
      (4 * Cg * √Cg + 2 * Cg * Cg * √Cμ) + 2 * √(2 * Cv) := by
    rw [hC, mul_div_cancel₀ _ hct.ne']
  have hC1 : 4 * (Cg + Ca) + 12 ≤ ct * C := by rw [hcC]; linarith [hCt.le]
  have hC2 : 4 * Ct ≤ ct * C := by rw [hcC]; linarith [hCg.le, hCa.le]
  have hC3 : (6 : ℝ) ≤ ct * C := by rw [hcC]; linarith [hCg.le, hCa.le, hCt.le]
  have hC4 : 8 * (Cg + Ct) * Ce + 8 * ct ≤ ct * C := by rw [hcC]; linarith [hCg.le, hCa.le, hCt.le]
  have hC5 : 4 * Cg * √Cg + 2 * Cg * Cg * √Cμ ≤ ct * C := by
    rw [hcC]; linarith [hCg.le, hCa.le, hCt.le]
  have hC6 : 2 * √(2 * Cv) ≤ ct * C := by rw [hcC]; linarith [hCg.le, hCa.le, hCt.le]
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨C, hC0, fun e he hM T ν ϑ hT hν0 hϑ hϑe hτ0 hτe η hη => ?_⟩
  have hτ1 : e.τ ≤ 1 := hτe.trans (Real.exp_le_one_iff.2 (by linarith))
  have hτ1' : e.τ < 1 := hτe.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  have hℓ1 : 1 ≤ Real.log ϑ⁻¹ := by
    rw [Real.log_inv]; have := Real.log_le_log hϑ hϑe; rw [Real.log_exp] at this; linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = shiftCut e.M / markProb e.M := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := hΛ ▸ div_pos (Real.rpow_pos_of_pos hM _) (Real.exp_pos _)
  have hN0 : (0 : ℝ) < e.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨Fb, hFb⟩ : ∃ Fb : ℝ, Fb = 3 * Real.log ϑ⁻¹ * (4 * (e.N : ℝ) ^ 4 * (15 * (e.N : ℝ) ^ 2)) :=
    ⟨_, rfl⟩
  obtain ⟨W₁, hW₁⟩ : ∃ W₁ : ℝ, W₁ = 8 * (Cg + Ct) * Ce + 8 * ct +
      (4 * Cg * √Cg + 2 * Cg * Cg * √Cμ) + 2 * ct + 2 := ⟨_, rfl⟩
  have hW₁0 : 0 ≤ W₁ := by rw [hW₁]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min 1 (ct * η / (W₁ + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := hε ▸ min_le_left _ _
  have hεW : W₁ * ε ≤ ct * η := by
    have h1 : ε ≤ ct * η / (W₁ + 1) := hε ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ ε := hε0.le
    linarith only [h1, h2]
  have hT0 : 0 < T := by linarith
  have hε₁ : 0 < ct * ε / (2 * T) := by positivity
  obtain ⟨p₀, hp₀, hgen'⟩ := hgen e he hM hτ0.le hτ1 ϑ hϑ hϑe _ hε₁
  obtain ⟨n₁, hn₁⟩ := cwk_exp_small (c := Real.exp (-T) / 8)
    (K := 8 * (e.N : ℝ) ^ 6 * T + 2 * ((e.N : ℝ) ^ 2) ^ 2 * (2 * Fb) ^ 2 * T) (by positivity)
    (by positivity : (0 : ℝ) < ε ^ 2 / 3)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + 32 / e.τ + 1 / (e.τ * p₀) + 1 / (c₁ * Λ) + 1 / (c₂ * Λ) +
      1 / (c₃ * Λ) := ⟨_, rfl⟩
  obtain ⟨hX0, hX1, hX2, hX3, hX4⟩ : 0 < 32 / e.τ ∧ 0 < 1 / (e.τ * p₀) ∧ 0 < 1 / (c₁ * Λ) ∧
      0 < 1 / (c₂ * Λ) ∧ 0 < 1 / (c₃ * Λ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  refine ⟨max n₁ ⌈X⌉₊, fun cc' hmass ncp hn => ?_⟩
  have hXn : X ≤ ncp := (Nat.le_ceil X).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn0 : (1 : ℝ) ≤ ncp := by rw [hX] at hXn; linarith only [hXn, hX0, hX1, hX2, hX3, hX4]
  have hXc : ∀ c : ℝ, 0 < c → 1 / (c * Λ) ≤ X → copyBeta e.τ ncp / Λ ≤ c := fun c hc h => by
    have h' := h.trans hXn
    rw [copyBeta, div_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h'
    have h1 : 1 - e.τ ≤ 1 := by linarith only [hτ0]
    linarith only [h', h1]
  have hrat₁ := hXc c₁ hc₁ (by rw [hX]; linarith only [hX0, hX1, hX3, hX4])
  have hrat₂ := hXc c₂ hc₂ (by rw [hX]; linarith only [hX0, hX1, hX2, hX4])
  have hrat₃ := hXc c₃ hc₃ (by rw [hX]; linarith only [hX0, hX1, hX2, hX3])
  rw [hΛ] at hrat₁ hrat₂ hrat₃
  have hpτ : 1 / ((ncp : ℝ) * e.τ) ≤ p₀ ∧ 1 / ((ncp : ℝ) * e.τ) ≤ 1 / 32 := by
    constructor
    · rw [div_le_iff₀ (by positivity)]
      have h : 1 / (e.τ * p₀) ≤ ncp := by rw [hX] at hXn; linarith only [hXn, hX0, hX2, hX3, hX4]
      rw [div_le_iff₀ (by positivity)] at h; linarith only [h]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h : 32 / e.τ ≤ ncp := by rw [hX] at hXn; linarith only [hXn, hX1, hX2, hX3, hX4]
      rw [div_le_iff₀ hτ0] at h; linarith only [h]
  intro E
  have hgen'' : ∀ (w : E.Sample), (∀ x, 0 ≤ w.2 x) → ∀ (A : Finset (Fin E.m))
      (y : Fin E.m → ℝ), (∀ i, copyP E.τ (E.closed A) i ≤ p₀) → ∀ (m : ℕ) (L₀ : ℝ)
      (π : Measure (ℝ × ℝ)), IsProbabilityMeasure π → (2 : ℝ) ^ m ≤ L₀ → L₀ ≤ E.N →
      ∀ (β : ℝ) (b ψ : ℝ → ℝ) (s Δ : ℝ), 0 < β → β ≤ Real.log 2 / 4 → IsLogLip β ψ → 0 ≤ Δ →
      clipWeak_genConcl E Cg ϑ (ct * ε / (2 * T)) w A y m L₀ π b ψ s Δ := by
    intro w hw A y hpA m L₀ π hπ hmL hLN β b ψ s Δ hβ hβ2 hψ hΔ
    exact clipWeak_genConcl_shift (e.withNcp ncp) cc' Cg ϑ _ w A y m L₀ π b ψ s Δ
      (hgen' ncp hrat₁ (clipWeak_shift (e.withNcp ncp) cc' w) hw A y hpA m L₀ π hπ hmL hLN β b ψ s Δ
        hβ hβ2 hψ hΔ)
  have hncp : 0 < E.ncp := by exact_mod_cast (show (0 : ℝ) < ncp by linarith only [hn0])
  have hν' : IsProbabilityMeasure E.shift :=
    E.shift_isProb (by rw [show E.χ = χ from he]; exact hχ)
  have hang' : ∀ z : ℂ, ‖z‖ < 1 → ‖closeMean E.shift (copyBeta E.τ E.ncp) z‖ ≤ Cμ := fun z hz => by
    have h := (hang _ (shiftCut e.M / markProb e.M)
      (show 0 < copyBeta e.τ ncp from div_pos (by linarith only [hτ1'])
      (by linarith only [hn0])) (hΛ ▸ hΛ0) hrat₃ z hz).2.1
    rw [← he] at h; exact h
  have hse : ∀ S i, 0 ≤ siteEnergy (N := E.N) S i := fun S i => Finset.sum_nonneg fun j _ =>
    mul_nonneg (cwk_W_nonneg _ _ _) (by rw [← siteVec_dist_sq]; positivity)
  have hJb : ∀ w : E.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y,
      0 ≤ E.feedJ w A y ∧ E.feedJ w A y ≤ Cμ * transEnergy (E.state w A y) := fun w hw A y => by
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg
      (cwk_omega_le E hτ0.le hτ1 A i).1 (norm_nonneg _)) (hse _ i),
      (E.feedJ_le hτ0.le hτ1 w A y).trans ?_⟩
    rw [show transEnergy (E.state w A y) = ∑ i, siteEnergy (E.state w A y) i from rfl,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (cwk_copyMean_le E hτ0.le hCμ.le hang' hw hτ1 A y i) (hse _ i)
  have hμ : ∀ w : E.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y' j, ‖E.copyMean w A y' j‖ ≤ Cμ :=
    fun w hw A y' j => cwk_copyMean_le E hτ0.le hCμ.le hang' hw hτ1 A y' j
  have hcp : ∀ A i, copyP E.τ (E.closed A) i ≤ 1 / ((ncp : ℝ) * e.τ) := fun A i =>
    copyP_le hτ0 hτ1 hncp (E.closed A) i
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℝ, D₀ = 8 * ((e.N : ℝ) ^ 2 * ncp) * (e.N : ℝ) ^ 4 * T * (1 + Cμ) *
      (1 + 4 * Cv * ϑ⁻¹ ^ 4) + 12 * ((e.N : ℝ) ^ 2 * ncp) ^ 2 * Fb ^ 2 * T +
      18 * ((e.N : ℝ) ^ 2 * ncp) ^ 4 * Fb ^ 2 * T ^ 2 := ⟨_, rfl⟩
  have hD₀0 : 0 ≤ D₀ := by rw [hD₀]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 4 * (e.N : ℝ) ^ 4 * T * (1 + Cμ) + 1 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ, h₀ = min (min 1 (1 / (1 + ν)))
      (ε ^ 2 / (3 * (D₀ + 1) * (2 * B + 1))) := ⟨_, rfl⟩
  have hh₀0 : 0 < h₀ := by rw [hh₀]; positivity
  have hh₀1 : h₀ ≤ 1 := hh₀ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hh₀ν : ν * h₀ ≤ 1 := by
    have h : h₀ ≤ 1 / (1 + ν) := by rw [hh₀]; exact (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith only [hν0])] at h
    linarith only [h, hh₀0]
  have hDh : D₀ * h₀ * (2 * B + 1) ≤ ε ^ 2 / 3 := by
    have h : h₀ ≤ ε ^ 2 / (3 * (D₀ + 1) * (2 * B + 1)) := hh₀ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    have h2 := mul_nonneg hh₀0.le (by positivity : 0 ≤ 2 * B + 1)
    linarith only [h, h2]
  refine ⟨hν', h₀, hh₀0, fun ng gr hfit j₀ hj₀ m L₀ π hπ hmL hLN β b ψ rs hβ hβ4 hψ hb hrs Rad
    hRad 𝒜 h𝒜 => ?_⟩
  have hh : ∀ k < j₀, clockStep gr k ≤ h₀ := fun k hk => hfit.1 k (by omega)
  have ht₀ := cwk_time_nonneg gr j₀
  have hI : ∀ k ≤ j₀, clockTime gr k ∈ Set.Icc 0 (clockTime gr j₀) := fun k hk =>
    ⟨cwk_time_nonneg gr k, cwk_time_mono gr hk⟩
  have hU := fun (w : E.Sample) (hw : ∀ x, 0 ≤ w.2 x) A y => E.state_unitary hτ0.le hτ1 hw A y
  have hst := cwk_step_exp gr hβ (by linarith only [hβ4, Real.log_pos one_lt_two]) hν0 hb hh hh₀ν
  have hL0 : 0 < L₀ := lt_of_lt_of_le (by positivity) hmL
  have hg := cwk_clipG_density E.N hL0 hLN (π := π)
  have hGs := cwk_spread (π := π) hmL hLN
  have hG1 : ∀ y i, gKer E.N (m + 1) (clipG E.N L₀ π) y (siteEmb i) ≤ 15 := fun y i =>
    (hGs.le y i).trans
      (div_le_self (by norm_num) (one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))))
  -- the sup `Δ` of (43.21)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = clipDelta ψ b rs (2 ^ m) (clockTime gr j₀) := ⟨_, rfl⟩
  have hfn : ∀ p : ℝ × ℝ, p ∈ Set.Icc 0 (clockTime gr j₀) ×ˢ Set.Ioi 0 →
      0 ≤ ψ (Real.logb 2 p.2 - b p.1) * (min 1 (p.2 / 2 ^ m) + min 1 (rs p.1 / p.2)) ∧
      ψ (Real.logb 2 p.2 - b p.1) * (min 1 (p.2 / 2 ^ m) + min 1 (rs p.1 / p.2)) ≤ 2 :=
    fun p hp => by
      have h1 := hψ.pos (Real.logb 2 p.2 - b p.1)
      have h2 := hψ.le_one (Real.logb 2 p.2 - b p.1)
      have h3 : 0 ≤ min 1 (p.2 / 2 ^ m) := le_min zero_le_one (div_nonneg hp.2.le (by positivity))
      have h4 : 0 ≤ min 1 (rs p.1 / p.2) := le_min zero_le_one (div_nonneg (hrs _).le hp.2.le)
      have h5 := min_le_left 1 (p.2 / 2 ^ m)
      have h6 := min_le_left 1 (rs p.1 / p.2)
      have h7 := mul_le_mul_of_nonneg_right h2 (add_nonneg h3 h4)
      exact ⟨mul_nonneg h1.le (add_nonneg h3 h4), by linarith only [h7, h5, h6]⟩
  have hbdd : BddAbove ((fun p : ℝ × ℝ => ψ (Real.logb 2 p.2 - b p.1) *
      (min 1 (p.2 / 2 ^ m) + min 1 (rs p.1 / p.2))) '' (Set.Icc 0 (clockTime gr j₀) ×ˢ
        Set.Ioi 0)) := ⟨2, by rintro _ ⟨p, hp, rfl⟩; exact (hfn p hp).2⟩
  have hΔs : ∀ s ∈ Set.Icc 0 (clockTime gr j₀), ∀ r : ℝ, 0 < r →
      ψ (Real.logb 2 r - b s) * (min 1 (r / 2 ^ m) + min 1 (rs s / r)) ≤ Δ := fun s hs r hr =>
    hΔ ▸ le_csSup hbdd ⟨(s, r), ⟨hs, hr⟩, rfl⟩
  have hΔ0 : 0 ≤ Δ := (hfn (0, 1) ⟨⟨le_rfl, ht₀⟩, one_pos⟩).1.trans (hΔs 0 ⟨le_rfl, ht₀⟩ 1 one_pos)
  have hΔ2 : Δ ≤ 2 := hΔ ▸ csSup_le ⟨_, ⟨(0, 1), ⟨⟨le_rfl, ht₀⟩, one_pos⟩, rfl⟩⟩
    (by rintro _ ⟨p, hp, rfl⟩; exact (hfn p hp).2)
  have hΔv : ∀ k < j₀, ∀ r : ℝ, 0 < r →
      ψ (Real.logb 2 r - b (clockTime gr (k + 1))) * min 1 (r / 2 ^ m) ≤ Δ := fun k hk r hr => by
    have h1 := hΔs _ (hI (k + 1) hk) r hr
    have := mul_nonneg (hψ.pos (Real.logb 2 r - b (clockTime gr (k + 1)))).le
      (le_min zero_le_one (div_nonneg (hrs (clockTime gr (k + 1))).le hr.le) :
        (0 : ℝ) ≤ min 1 (rs (clockTime gr (k + 1)) / r))
    rw [mul_add] at h1
    linarith only [h1, this]
  have hΔtr : ∀ k < j₀, ∀ r : ℝ, 0 < r → ψ (Real.logb 2 r - b (clockTime gr (k + 1))) *
      (min 1 (r / 2 ^ m) + min 1 (rs (clockTime gr k) / r)) ≤ 2 * Δ := fun k hk r hr => by
    have h1 := hΔs _ (hI k hk.le) r hr
    have h2 := cwk_psi_two hψ ((hst k hk).1.trans (hst k hk).2) (Real.logb 2 r)
    have h4 : 0 ≤ min 1 (r / 2 ^ m) + min 1 (rs (clockTime gr k) / r) :=
      add_nonneg (le_min zero_le_one (div_nonneg hr.le (by positivity)))
        (le_min zero_le_one (div_nonneg (hrs _).le hr.le))
    have h5 := mul_le_mul_of_nonneg_right h2 h4
    linarith only [h1, h5]
  subst hΔ
  have hvarS : ∀ ω : E.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀,
      ((E.N : ℝ) ^ 2)⁻¹ * ∫ y in torusBox E.N, clockSqRate (fun _ => E.shift)
        (clipWeak_F E ψ b (fun y i => gKer E.N (m + 1) (clipG E.N L₀ π) y (siteEmb i)) L₀ ϑ ω.1 y)
        (clockRung ω.2 k) (clockY ω.2 k) (clockTime gr (k + 1)) ≤
      Cv * ϑ⁻¹ ^ 4 * clipDelta ψ b rs (2 ^ m) (clockTime gr j₀) *
        (((E.N : ℝ) ^ 2)⁻¹ * transEnergy (E.nodeS ω k)) :=
    fun ω hω k hk => by
      simp only [cwk_sq_eq]
      exact hvar E he hM hτ0.le hτ1 hrat₂ ω.1 hω (clockRung ω.2 k) (clockY ω.2 k)
        (fun i => (hcp _ i).trans hpτ.2) ϑ hϑ hϑe m L₀ π hπ hmL hLN β b ψ (clockTime gr (k + 1)) _
        hψ (hΔv k hk)
  exact cwk_finish E hν' gr hmass hτ0 hτ1 hT hτe hncp hg hGs hG1 hβ hν0 hψ hϑ hϑe L₀ hΔ0 hΔ2
    hh₀0.le hh₀1 hj₀ hfit rs Rad a cl C₀ 𝒜 h𝒜 hct hCa.le hCt.le hCg.le hCe.le hCv.le hCμ.le
    hC1 hC2 hC3 hC4 hC5 hC6 (hW₁ ▸ hεW) hε0 hε1 hFb hD₀ hB hDh
    (hn₁ ncp ((le_max_left _ _).trans hn))
    hst hμ hJb _
    (fun ω hω k hk y => (cwk_gen_eq E ψ b _ L₀ ϑ ω.1 y _ _ _).trans_le
      ((hgen'' ω.1 hω (clockRung ω.2 k) (clockY ω.2 k)
      (fun i => (hcp _ i).trans hpτ.1) m L₀ π hπ hmL hLN β b ψ (clockTime gr (k + 1)) _ hβ hβ4
      hψ (by positivity)).1 y))
    (fun ω hω k hk y => htr E.N m L₀ π hπ hmL hLN (E.nodeS ω k) (hU ω.1 hω _ _).2
      (fun j => copyOmega E.τ (E.closed (clockRung ω.2 k)) j)
      (fun j => cwk_omega_le E hτ0.le hτ1 _ j) ϑ hϑ hϑe β b ψ (fun _ => rs (clockTime gr k))
      (clockTime gr (k + 1)) _ hβ hβ4 hψ (hrs _) (hΔtr k hk) cl (Rad k y ω) (hRad k y ω) y)
    (fun ω hω k hk => (hgen'' ω.1 hω (clockRung ω.2 k) (clockY ω.2 k)
      (fun i => (hcp _ i).trans hpτ.1) m L₀ π hπ hmL hLN β b ψ (clockTime gr (k + 1)) _ hβ hβ4
      hψ (by positivity)).2)
    (fun ω hω k hk => (herr E.N m L₀ π hπ hmL hLN (E.nodeS ω k) (hU ω.1 hω _ _).2 β ψ b
      (clockTime gr (k + 1)) _ hβ hβ4 hψ fun r hr => (hΔv k hk r hr).trans
        (by linarith only [hΔ0])).2)
    hvarS

end Anderson2D.Variation
