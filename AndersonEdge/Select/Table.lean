module

public import AndersonEdge.Select.Register
public import Anderson2D.Assign.RunTools

/-!
# The table of a register

§32.3 [sub:admission-4]: the metrics and the blocks of all states as functions of the draws, defined
by recursion on the joins. The blocks of a join read the past of this join in all states.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Stage Anderson2D.Assign

noncomputable section

namespace AndersonEdge

variable {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ : Type}

/-- A table of §32.3 [sub:admission-4] as a function of the draws `r` of the squares and of the
displacement `D`, native minus assigned draws of the host. -/
structure RegTab (L k np n : ℕ) (κ : Type) where
  /-- The metrics and blocks of the square of `a` in the state `s` at a join. -/
  bk : (Tl k → Fin n → Site np → ℝ) → (Fin n → Site L → ℝ) → Tl k → Bits → ℕ → Run_Bk np κ
  /-- The common metric of a host cell. -/
  V : (Tl k → Fin n → Site np → ℝ) → (Fin n → Site L → ℝ) → ℕ → κ → Matrix (Site L) (Site L) ℝ
  /-- The two blocks of a host cell. -/
  Φ : (Tl k → Fin n → Site np → ℝ) → (Fin n → Site L → ℝ) → Bool → ℕ → κ →
    Matrix (Site L) (Site L) ℝ

/-- The register of a table: the shared draws `G`, the draws `r` of the squares and the native draws
`nat`, with the cells `cH` and `cP`. -/
def RegTab.reg {Ω : Type} (𝒯 : RegTab L k np n κ) (cH : ℕ → Site L → κ)
    (cP : ℕ → Tl k → Site np → κ) (nat G : Ω → Fin n → Site L → ℝ)
    (r : Ω → Tl k → Fin n → Site np → ℝ) : Reg L k np n Ω κ where
  G := G
  Gp := r
  cell := cH
  V := fun j ω q => 𝒯.V (r ω) (fun i x => nat ω i x - G ω i x) j q
  Φ := fun b j ω q => 𝒯.Φ (r ω) (fun i x => nat ω i x - G ω i x) b j q
  sq := fun a s => ⟨fun j => cP j a,
    fun j ω q => (𝒯.bk (r ω) (fun i x => nat ω i x - G ω i x) a s j q).1,
    fun j ω q => (𝒯.bk (r ω) (fun i x => nat ω i x - G ω i x) a s j q).2⟩

/-- The table satisfies the rule of §32.3 [sub:admission-4] for all draws that agree on the windows,
the blocks through a join read the draws before this join, and they are measurable. -/
structure RegTab.OK (𝒯 : RegTab L k np n κ) (F : Fr n) (Hact : ℝ) (θ : ℕ → ℝ)
    (cH : ℕ → Site L → κ) (cP : ℕ → Tl k → Site np → κ) : Prop where
  /-- The rule. -/
  rule : ∀ (Ω : Type) (nat G : Ω → Fin n → Site L → ℝ) (r : Ω → Tl k → Fin n → Site np → ℝ),
    (∀ ω a i x, Host.inWindow L k (ix a) x →
      r ω a i (Host.primEmb L k np (ix a) x) = G ω i x) →
    RegRule F Hact θ nat (𝒯.reg cH cP nat G r)
  /-- The blocks through the join `j` read the draws before the join `j`. -/
  causal : ∀ (j : ℕ) (r r' : Tl k → Fin n → Site np → ℝ) (D D' : Fin n → Site L → ℝ),
    (∀ a, ∀ i : Fin n, (i : ℕ) < F.k j → r a i = r' a i) →
    (∀ i : Fin n, (i : ℕ) < F.k j → D i = D' i) → ∀ j' ≤ j,
      (∀ a s, 𝒯.bk r D a s j' = 𝒯.bk r' D' a s j') ∧ 𝒯.V r D j' = 𝒯.V r' D' j' ∧
        ∀ b, 𝒯.Φ r D b j' = 𝒯.Φ r' D' b j'
  /-- The blocks are measurable. -/
  meas : ∀ j, (∀ a s, Measurable fun p : (Tl k → Fin n → Site np → ℝ) × (Fin n → Site L → ℝ) =>
      𝒯.bk p.1 p.2 a s j) ∧ (∀ q, Measurable fun p : (Tl k → Fin n → Site np → ℝ) ×
        (Fin n → Site L → ℝ) => 𝒯.V p.1 p.2 j q) ∧
      ∀ b q, Measurable fun p : (Tl k → Fin n → Site np → ℝ) × (Fin n → Site L → ℝ) =>
        𝒯.Φ p.1 p.2 b j q

/-! ### The recursion on the joins -/

/-- The metrics and the blocks of all squares in all states at one join. -/
abbrev table_Blk (k np : ℕ) (κ : Type) : Type := Tl k → Bits → Run_Bk np κ

omit [NeZero L] [NeZero k] in
/-- The own metric of the square of `a` in the state `s` before the join `j`, from the values `B`
at the joins. -/
def table_own (F : Fr n) (cP : ℕ → Tl k → Site np → κ) (r : Tl k → Fin n → Site np → ℝ)
    (B : ℕ → table_Blk k np κ) (j : ℕ) (a : Tl k) (s : Bits) (q : κ) :
    Matrix (Site np) (Site np) ℝ :=
  ownV ((run_hist (fun i => cP i a) (fun i => B i a s, r a)).pre F j) (cP j a) q

/-- The metric of a host cell at the join `j`: the sum of the copies of all states of all incident
squares. -/
def table_V (F : Fr n) (cH : ℕ → Site L → κ) (cP : ℕ → Tl k → Site np → κ)
    (r : Tl k → Fin n → Site np → ℝ) (B : ℕ → table_Blk k np κ) (j : ℕ) (q : κ) :
    Matrix (Site L) (Site L) ℝ :=
  cellBlock (cH j) q (of fun x z => ∑ p : Tl k × Bits, open Classical in
    if Host.inWindow L k (ix p.1) x then table_own F cP r B j p.1 p.2 q
      (Host.primEmb L k np (ix p.1) x) (Host.primEmb L k np (ix p.1) z) else 0)

omit [NeZero k] in
/-- The block of a host cell for the metric `V`, the displacement `D` and the bit `b`: the cell is
marked when the bit is set and its tile has a cost above `H_act`. -/
def table_Phi (k : ℕ) (F : Fr n) (Hact : ℝ) (θ : ℕ → ℝ) (cH : ℕ → Site L → κ)
    (V : Matrix (Site L) (Site L) ℝ) (D : Fin n → Site L → ℝ) (b : Bool) (j : ℕ) (q : κ) :
    Matrix (Site L) (Site L) ℝ :=
  primPhi V F.dl (θ j)
    (b = true ∧ ∃ x, cH j x = q ∧ ∃ a : Tl k, InTile L k a x ∧ Hact < tcost L k (F.stEnd j D) a)
    (cut (cH j) q fun z => F.sig j * F.stEnd j D z)

omit [NeZero L] in
/-- The bit of the tile of the host cell `q` in the state `s` of the square of `a`. -/
def table_bit (cH : ℕ → Site L → κ) (a : Tl k) (s : Bits) (j : ℕ) (q : κ) : Bool := by
  classical exact decide (∃ b, Marks a s b ∧ ∃ x, cH j x = q ∧ InTile L k b x)

/-- The metrics and the blocks of all squares in all states at the join `j`, from the values `B` at
the joins. A cell that meets the window carries the host metric and the host block for the bit of
its tile; another cell carries the own metric and no block. -/
def table_step (F : Fr n) (Hact : ℝ) (θ : ℕ → ℝ) (cH : ℕ → Site L → κ)
    (cP : ℕ → Tl k → Site np → κ) (r : Tl k → Fin n → Site np → ℝ) (D : Fin n → Site L → ℝ)
    (j : ℕ) (B : ℕ → table_Blk k np κ) : table_Blk k np κ :=
  fun a s q => open Classical in
    if ∃ x, Host.inWindow L k (ix a) x ∧ cH j x = q then
      (run_pull L k np a (table_V F cH cP r B j q),
        run_pull L k np a (table_Phi k F Hact θ cH (table_V F cH cP r B j q) D
          (table_bit cH a s j q) j q))
    else (table_own F cP r B j a s q, 0)

/-- The values at the joins before `m`, and `0` from the join `m` on. -/
def table_acc (F : Fr n) (Hact : ℝ) (θ : ℕ → ℝ) (cH : ℕ → Site L → κ)
    (cP : ℕ → Tl k → Site np → κ) (r : Tl k → Fin n → Site np → ℝ) (D : Fin n → Site L → ℝ) :
    ℕ → ℕ → table_Blk k np κ
  | 0 => fun _ => 0
  | m + 1 => fun j =>
      if j = m then table_step F Hact θ cH cP r D m (table_acc F Hact θ cH cP r D m)
      else table_acc F Hact θ cH cP r D m j

/-- The values of the recursion at the join `j`. -/
def table_sol (F : Fr n) (Hact : ℝ) (θ : ℕ → ℝ) (cH : ℕ → Site L → κ)
    (cP : ℕ → Tl k → Site np → κ) (r : Tl k → Fin n → Site np → ℝ) (D : Fin n → Site L → ℝ)
    (j : ℕ) : table_Blk k np κ :=
  table_acc F Hact θ cH cP r D (j + 1) j

/-- The table of the recursion. -/
def table_tab (F : Fr n) (Hact : ℝ) (θ : ℕ → ℝ) (cH : ℕ → Site L → κ)
    (cP : ℕ → Tl k → Site np → κ) : RegTab L k np n κ where
  bk := fun r D a s j => table_sol F Hact θ cH cP r D j a s
  V := fun r D j q => table_V F cH cP r (table_sol F Hact θ cH cP r D) j q
  Φ := fun r D b j q => table_Phi k F Hact θ cH
    (table_V F cH cP r (table_sol F Hact θ cH cP r D) j q) D b j q

/-! ### Dependence on the draws -/

omit [NeZero L] in
/-- The standardized endpoint of the stage `j` reads the draws before the join `j`. -/
private theorem table_stEnd_congr {F : Fr n} {D D' : Fin n → Site L → ℝ} {j : ℕ}
    (hD : ∀ i : Fin n, (i : ℕ) < F.k j → D i = D' i) : F.stEnd j D = F.stEnd j D' :=
  funext fun x => run_stEnd_congr F j fun i _ hi => congrFun (hD i hi) x

omit [NeZero L] [NeZero k] in
/-- The own metric reads the values at the joins before `j` and the draws before the join `j`. -/
private theorem table_own_congr {F : Fr n} (hF : StrictMono F.k) (cP : ℕ → Tl k → Site np → κ)
    {r r' : Tl k → Fin n → Site np → ℝ} {B B' : ℕ → table_Blk k np κ} {j : ℕ}
    (hr : ∀ a, ∀ i : Fin n, (i : ℕ) < F.k j → r a i = r' a i) (hB : ∀ i < j, B i = B' i) :
    table_own F cP r B j = table_own F cP r' B' j := by
  funext a s q
  have e : (run_hist (fun i => cP i a) (fun i => B i a s, r a)).pre F j =
      (run_hist (fun i => cP i a) (fun i => B' i a s, r' a)).pre F j := by
    refine run_pre_congr hF (fun i _ => ?_) (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
    · simp only [run_hist]
    · funext q
      simp only [run_hist, hB i hi]
    · funext q
      simp only [run_hist, hB i hi]
    · simp only [run_hist]
      exact hr a i hi
  unfold table_own
  rw [e]

/-- One step of the recursion reads the values at the joins before `j` and the draws before the
join `j`. -/
private theorem table_step_congr {F : Fr n} (hF : StrictMono F.k) (Hact : ℝ) (θ : ℕ → ℝ)
    (cH : ℕ → Site L → κ) (cP : ℕ → Tl k → Site np → κ) {r r' : Tl k → Fin n → Site np → ℝ}
    {D D' : Fin n → Site L → ℝ} {B B' : ℕ → table_Blk k np κ} {j : ℕ}
    (hr : ∀ a, ∀ i : Fin n, (i : ℕ) < F.k j → r a i = r' a i)
    (hD : ∀ i : Fin n, (i : ℕ) < F.k j → D i = D' i) (hB : ∀ i < j, B i = B' i) :
    table_step F Hact θ cH cP r D j B = table_step F Hact θ cH cP r' D' j B' := by
  have h1 := table_own_congr hF cP hr hB
  have h2 : table_V F cH cP r B j = table_V F cH cP r' B' j := by
    funext q
    unfold table_V
    rw [h1]
  have h3 : ∀ V b q, table_Phi k F Hact θ cH V D b j q = table_Phi k F Hact θ cH V D' b j q := by
    intro V b q
    unfold table_Phi
    rw [table_stEnd_congr hD]
  funext a s q
  unfold table_step
  rw [h1, h2, h3]

/-- Below `m` the accumulated values are the values of the recursion, and `0` from `m` on. -/
private theorem table_acc_eq (F : Fr n) (Hact : ℝ) (θ : ℕ → ℝ) (cH : ℕ → Site L → κ)
    (cP : ℕ → Tl k → Site np → κ) (r : Tl k → Fin n → Site np → ℝ) (D : Fin n → Site L → ℝ)
    (m j : ℕ) : table_acc F Hact θ cH cP r D m j =
      if j < m then table_sol F Hact θ cH cP r D j else 0 := by
  induction m with
  | zero => simp [table_acc]
  | succ m ih =>
    have hs : table_acc F Hact θ cH cP r D (m + 1) j =
        if j = m then table_step F Hact θ cH cP r D m (table_acc F Hact θ cH cP r D m)
        else table_acc F Hact θ cH cP r D m j := by
      simp only [table_acc]
    rcases lt_trichotomy j m with h | h | h
    · rw [ite_eq_left (show j < m + 1 by omega), hs, ite_eq_right h.ne, ih, ite_eq_left h]
    · subst h
      rw [ite_eq_left (Nat.lt_succ_self j)]
      unfold table_sol
      rfl
    · rw [ite_eq_right (show ¬ j < m + 1 by omega), hs, ite_eq_right h.ne', ih,
        ite_eq_right (show ¬ j < m by omega)]

/-- The values of the recursion solve it. -/
private theorem table_sol_eq {F : Fr n} (hF : StrictMono F.k) (Hact : ℝ) (θ : ℕ → ℝ)
    (cH : ℕ → Site L → κ) (cP : ℕ → Tl k → Site np → κ) (r : Tl k → Fin n → Site np → ℝ)
    (D : Fin n → Site L → ℝ) (j : ℕ) : table_sol F Hact θ cH cP r D j =
      table_step F Hact θ cH cP r D j (table_sol F Hact θ cH cP r D) := by
  have h1 : table_sol F Hact θ cH cP r D j =
      table_step F Hact θ cH cP r D j (table_acc F Hact θ cH cP r D j) := by
    simp only [table_sol, table_acc, ite_true]
  rw [h1]
  exact table_step_congr hF Hact θ cH cP (fun _ _ _ => rfl) (fun _ _ => rfl)
    fun i hi => (table_acc_eq F Hact θ cH cP r D j i).trans (ite_eq_left hi)

/-- The values at the joins through `j` read the draws before the join `j`. -/
private theorem table_sol_causal {F : Fr n} (hF : StrictMono F.k) (Hact : ℝ) (θ : ℕ → ℝ)
    (cH : ℕ → Site L → κ) (cP : ℕ → Tl k → Site np → κ) {r r' : Tl k → Fin n → Site np → ℝ}
    {D D' : Fin n → Site L → ℝ} {j : ℕ}
    (hr : ∀ a, ∀ i : Fin n, (i : ℕ) < F.k j → r a i = r' a i)
    (hD : ∀ i : Fin n, (i : ℕ) < F.k j → D i = D' i) :
    ∀ i ≤ j, table_sol F Hact θ cH cP r D i = table_sol F Hact θ cH cP r' D' i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hk : F.k i ≤ F.k j := hF.monotone hi
    refine (table_sol_eq hF Hact θ cH cP r D i).trans
      (Eq.trans ?_ (table_sol_eq hF Hact θ cH cP r' D' i).symm)
    exact table_step_congr hF Hact θ cH cP (fun a i' h => hr a i' (by omega))
      (fun i' h => hD i' (by omega)) fun i' h => ih i' h (by omega)

/-! ### Measurability -/

section Meas

variable {Ω : Type*} [MeasurableSpace Ω]

omit [NeZero L] [NeZero k] in
/-- The own metric is measurable. -/
private theorem table_own_meas {F : Fr n} (hF : StrictMono F.k) (cP : ℕ → Tl k → Site np → κ)
    {r : Ω → Tl k → Fin n → Site np → ℝ} (hr : Measurable r) {B : Ω → ℕ → table_Blk k np κ}
    (hB : Measurable B) (j : ℕ) (a : Tl k) (s : Bits) (q : κ) :
    Measurable fun ω => table_own F cP (r ω) (B ω) j a s q := by
  have h1 : Measurable fun ω => fun i => B ω i a s := Measurable.of_eval fun i =>
    (measurable_pi_apply s).comp ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp hB))
  have h : Measurable fun ω => ((fun i => B ω i a s, r ω a) : Run_HS np n κ) :=
    h1.prodMk ((measurable_pi_apply a).comp hr)
  exact (run_ownV_meas F hF (fun i => cP i a) j (cP j a) q).comp h

omit [NeZero L] [NeZero k] in
/-- The metric of a host cell is measurable. -/
private theorem table_V_meas {F : Fr n} (hF : StrictMono F.k) (cH : ℕ → Site L → κ)
    (cP : ℕ → Tl k → Site np → κ) {r : Ω → Tl k → Fin n → Site np → ℝ} (hr : Measurable r)
    {B : Ω → ℕ → table_Blk k np κ} (hB : Measurable B) (j : ℕ) (q : κ) :
    Measurable fun ω => table_V F cH cP (r ω) (B ω) j q := by
  refine (run_block_meas (cH j) q).comp (Measurable.of_eval_matrix _ fun x z => ?_)
  simp only [of_apply]
  refine Finset.measurable_sum _ fun p _ => ?_
  split_ifs
  · exact (table_own_meas hF cP hr hB j p.1 p.2 q).eval_matrix
  · exact measurable_const

omit [NeZero k] in
/-- The block of a host cell is measurable. -/
private theorem table_Phi_meas (F : Fr n) (Hact : ℝ) (θ : ℕ → ℝ) (cH : ℕ → Site L → κ)
    {V : Ω → Matrix (Site L) (Site L) ℝ} (hV : Measurable V) {D : Ω → Fin n → Site L → ℝ}
    (hD : Measurable D) (b : Bool) (j : ℕ) (q : κ) :
    Measurable fun ω => table_Phi k F Hact θ cH (V ω) (D ω) b j q := by
  have hst : Measurable fun ω => F.stEnd j (D ω) := (run_stEnd_meas F j).comp hD
  have hS : Measurable fun ω => b = true ∧ ∃ x, cH j x = q ∧
      ∃ a : Tl k, InTile L k a x ∧ Hact < tcost L k (F.stEnd j (D ω)) a :=
    measurable_const.and (Measurable.exists fun _ => measurable_const.and
      (Measurable.exists fun a => measurable_const.and (measurableSet_setOfPred.1
        (measurableSet_lt measurable_const ((run_tcost_meas a).comp hst)))))
  have hv : Measurable fun ω => cut (cH j) q fun z => F.sig j * F.stEnd j (D ω) z := by
    refine Measurable.of_eval fun x => ?_
    unfold cut
    split_ifs
    · exact ((measurable_pi_apply x).comp hst).const_mul _
    · exact measurable_const
  have hclip : Measurable fun ω =>
      clip (θ j) (cut (cH j) q fun z => F.sig j * F.stEnd j (D ω) z) := by
    refine Measurable.of_eval fun x => ?_
    have h := (measurable_pi_apply x).comp hv
    exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp h) measurable_const) h
      measurable_const
  unfold table_Phi primPhi
  exact Measurable.ite (measurableSet_setOfPred.2 hS) (run_phi_meas' _ hV hclip)
    (run_phi_meas' _ hV hv)

omit [NeZero np] [NeZero k] in
/-- A host matrix carried to a square is measurable. -/
private theorem table_pull_meas (a : Tl k) {M : Ω → Matrix (Site L) (Site L) ℝ}
    (hM : Measurable M) : Measurable fun ω => run_pull L k np a (M ω) := by
  refine Measurable.of_eval_matrix _ fun y y' => ?_
  simp only [run_pull, of_apply]
  split_ifs
  · exact hM.eval_matrix
  · exact measurable_const

/-- One step of the recursion is measurable. -/
private theorem table_step_meas {F : Fr n} (hF : StrictMono F.k) (Hact : ℝ) (θ : ℕ → ℝ)
    (cH : ℕ → Site L → κ) (cP : ℕ → Tl k → Site np → κ) {r : Ω → Tl k → Fin n → Site np → ℝ}
    (hr : Measurable r) {D : Ω → Fin n → Site L → ℝ} (hD : Measurable D)
    {B : Ω → ℕ → table_Blk k np κ} (hB : Measurable B) (j : ℕ) :
    Measurable fun ω => table_step F Hact θ cH cP (r ω) (D ω) j (B ω) := by
  refine Measurable.of_eval fun a => Measurable.of_eval fun s => Measurable.of_eval fun q => ?_
  have hV := table_V_meas hF cH cP hr hB j q
  simp only [table_step]
  split_ifs
  · exact (table_pull_meas a hV).prodMk
      (table_pull_meas a (table_Phi_meas F Hact θ cH hV hD _ j q))
  · exact (table_own_meas hF cP hr hB j a s q).prodMk measurable_const

/-- The values of the recursion are measurable in the draws and the displacement. -/
private theorem table_sol_meas {F : Fr n} (hF : StrictMono F.k) (Hact : ℝ) (θ : ℕ → ℝ)
    (cH : ℕ → Site L → κ) (cP : ℕ → Tl k → Site np → κ) {r : Ω → Tl k → Fin n → Site np → ℝ}
    (hr : Measurable r) {D : Ω → Fin n → Site L → ℝ} (hD : Measurable D) (j : ℕ) :
    Measurable fun ω => table_sol F Hact θ cH cP (r ω) (D ω) j := by
  have h : ∀ m, Measurable fun ω => table_acc F Hact θ cH cP (r ω) (D ω) m := by
    intro m
    induction m with
    | zero => exact measurable_const
    | succ m ih =>
      refine Measurable.of_eval fun i => ?_
      simp only [table_acc]
      split_ifs
      · exact table_step_meas hF Hact θ cH cP hr hD ih m
      · exact (measurable_pi_apply i).comp ih
  exact (measurable_pi_apply j).comp (h (j + 1))

end Meas

/-! ### The rule -/

omit [NeZero L] [NeZero np] [NeZero k] in
/-- A host matrix carried to a square is supported on the image of the window. -/
private theorem table_pull_supp (a : Tl k) (M : Matrix (Site L) (Site L) ℝ) {y y' : Site np}
    (h : run_pull L k np a M y y' ≠ 0) :
    (∃ x, Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = y) ∧
      ∃ x, Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = y' := by
  by_contra hc
  refine h ?_
  simp only [run_pull, of_apply]
  exact dite_eq_right hc

omit [NeZero k] in
/-- A block of a host cell is supported on the cell. -/
private theorem table_Phi_supp (F : Fr n) (Hact : ℝ) (θ : ℕ → ℝ) (cH : ℕ → Site L → κ)
    (cP : ℕ → Tl k → Site np → κ) (r : Tl k → Fin n → Site np → ℝ)
    (B : ℕ → table_Blk k np κ) (D : Fin n → Site L → ℝ) (b : Bool) (j : ℕ) (q : κ) {x z : Site L}
    (h : table_Phi k F Hact θ cH (table_V F cH cP r B j q) D b j q x z ≠ 0) :
    cH j x = q ∧ cH j z = q := by
  unfold table_Phi primPhi table_V at h
  split_ifs at h
  · exact run_phi_supp _ _ _ _ _ h
  · exact run_phi_supp _ _ _ _ _ h

omit [NeZero k] in
/-- The history of a square in the register of a table. -/
private theorem table_hs (𝒯 : RegTab L k np n κ) (cH : ℕ → Site L → κ)
    (cP : ℕ → Tl k → Site np → κ) {Ω : Type} (nat G : Ω → Fin n → Site L → ℝ)
    (r : Ω → Tl k → Fin n → Site np → ℝ) (ω : Ω) (a : Tl k) (s : Bits) :
    (𝒯.reg cH cP nat G r).hs ω a s = run_hist (fun j => cP j a)
      (fun j => 𝒯.bk (r ω) (fun i x => nat ω i x - G ω i x) a s j, r ω a) := by
  simp only [Reg.hs, frz, RegTab.reg, run_hist]

/-- The register of the table of the recursion satisfies the rule. -/
private theorem table_rule {Ω : Type} (hk : 4 ≤ k) (hkL : k ≤ L)
    (hnp : np = 6 * Host.tileLen L k) {F : Fr n} (hF : StrictMono F.k)
    {cH : ℕ → Site L → κ} {cP : ℕ → Tl k → Site np → κ}
    (hcell : ∀ j, CellMatch L k np (cH j) (cP j)) (Hact : ℝ) (θ : ℕ → ℝ)
    (nat G : Ω → Fin n → Site L → ℝ) (r : Ω → Tl k → Fin n → Site np → ℝ)
    (hr : ∀ ω a i x, Host.inWindow L k (ix a) x →
      r ω a i (Host.primEmb L k np (ix a) x) = G ω i x) :
    RegRule F Hact θ nat ((table_tab F Hact θ cH cP).reg cH cP nat G r) := by
  classical
  have hC : Run_Cfg.OK (⟨F, cH, cP, Empty.elim, Hact⟩ : Run_Cfg L k np n κ Empty) :=
    ⟨hk, hkL, hnp, hF, hcell⟩
  obtain ⟨D, hD⟩ : ∃ D : Ω → Fin n → Site L → ℝ, D = fun ω i x => nat ω i x - G ω i x :=
    ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Ω → ℕ → table_Blk k np κ,
      S = fun ω => table_sol F Hact θ cH cP (r ω) (D ω) := ⟨_, rfl⟩
  have hsol : ∀ ω j, S ω j = table_step F Hact θ cH cP (r ω) (D ω) j (S ω) := fun ω j => by
    rw [hS]
    exact table_sol_eq hF Hact θ cH cP (r ω) (D ω) j
  -- the parts of the register
  have hcl : ((table_tab F Hact θ cH cP).reg cH cP nat G r).cell = cH := by
    simp only [RegTab.reg]
  have hV : ∀ j ω q, ((table_tab F Hact θ cH cP).reg cH cP nat G r).V j ω q =
      table_V F cH cP (r ω) (S ω) j q := fun j ω q => by
    simp only [RegTab.reg, table_tab, hS, hD]
  have hΦ : ∀ b j ω q, ((table_tab F Hact θ cH cP).reg cH cP nat G r).Φ b j ω q =
      table_Phi k F Hact θ cH (table_V F cH cP (r ω) (S ω) j q) (D ω) b j q := fun b j ω q => by
    simp only [RegTab.reg, table_tab, hS, hD]
  have hsc : ∀ a s, (((table_tab F Hact θ cH cP).reg cH cP nat G r).sq a s).cell =
      fun j => cP j a := fun a s => by
    simp only [RegTab.reg]
  have hsV : ∀ a s j ω q, (((table_tab F Hact θ cH cP).reg cH cP nat G r).sq a s).V j ω q =
      (S ω j a s q).1 := fun a s j ω q => by
    simp only [RegTab.reg, table_tab, hS, hD]
  have hsΦ : ∀ a s j ω q, (((table_tab F Hact θ cH cP).reg cH cP nat G r).sq a s).Φ j ω q =
      (S ω j a s q).2 := fun a s j ω q => by
    simp only [RegTab.reg, table_tab, hS, hD]
  have hhs : ∀ ω a s, ((table_tab F Hact θ cH cP).reg cH cP nat G r).hs ω a s =
      run_hist (fun j => cP j a) (fun j => S ω j a s, r ω a) := fun ω a s => by
    rw [table_hs]
    simp only [table_tab, hS, hD]
  have hdv : ∀ ω j, ((table_tab F Hact θ cH cP).reg cH cP nat G r).dv F nat ω j =
      F.stEnd j (D ω) := fun ω j => by
    rw [hD]
    funext x
    simp only [Reg.dv, RegTab.reg]
    exact (run_stEnd_sub F j _ _ x).symm
  -- the two cases of a square
  have hsame : ∀ (j : ℕ) (a : Tl k) (x z : Site L), Host.inWindow L k (ix a) x →
      cH j x = cH j z → Host.inWindow L k (ix a) z := fun j a x z hx h =>
    run_tile_win hk (run_tile_mem hk x) ((hcell j).1 x z h _ (run_tile_mem hk x)) hx
  have hin : ∀ ω j a s x, Host.inWindow L k (ix a) x → S ω j a s (cH j x) =
      (run_pull L k np a (table_V F cH cP (r ω) (S ω) j (cH j x)),
        run_pull L k np a (table_Phi k F Hact θ cH (table_V F cH cP (r ω) (S ω) j (cH j x)) (D ω)
          (table_bit cH a s j (cH j x)) j (cH j x))) := by
    intro ω j a s x hx
    have h := congrFun (congrFun (congrFun (hsol ω j) a) s) (cH j x)
    unfold table_step at h
    rwa [ite_eq_left ⟨x, hx, rfl⟩] at h
  have hout : ∀ ω j a s q, (¬ ∃ x, Host.inWindow L k (ix a) x ∧ cH j x = q) →
      S ω j a s q = (table_own F cP (r ω) (S ω) j a s q, 0) := by
    intro ω j a s q hq
    have h := congrFun (congrFun (congrFun (hsol ω j) a) s) q
    unfold table_step at h
    rwa [ite_eq_right hq] at h
  have hpriv : ∀ (j : ℕ) (a : Tl k) (y : Site np),
      (∀ x, Host.inWindow L k (ix a) x → Host.primEmb L k np (ix a) x ≠ y) →
      ¬ ∃ x, Host.inWindow L k (ix a) x ∧ cH j x = cP j a y := by
    rintro j a y hy ⟨x, -, hx⟩
    exact (hcell j).2.2 a y hy x hx.symm
  -- a matrix with support in a host cell, carried to a square
  have hpull : ∀ (j : ℕ) (a : Tl k) (q : κ) (M : Matrix (Site L) (Site L) ℝ) (y y' : Site np),
      (∀ x z, M x z ≠ 0 → cH j x = q ∧ cH j z = q) → run_pull L k np a M y y' ≠ 0 →
      cP j a y = q ∧ cP j a y' = q := by
    intro j a q M y y' hM h
    obtain ⟨⟨x, hx, rfl⟩, z, hz, rfl⟩ := table_pull_supp a M h
    rw [run_pull_emb hC a M hx hz] at h
    obtain ⟨h1, h2⟩ := hM x z h
    exact ⟨((hcell j).2.1 a x hx).trans h1, ((hcell j).2.1 a z hz).trans h2⟩
  have hbit : ∀ (j : ℕ) (a : Tl k) (s : Bits) (b : Tl k) (x : Site L), InTile L k b x →
      table_bit cH a s j (cH j x) = decide (Marks a s b) := by
    intro j a s b x hb
    unfold table_bit
    refine decide_eq_decide.2 ⟨?_, fun h => ⟨b, h, x, rfl, hb⟩⟩
    rintro ⟨b', h, x', hx', hb'⟩
    rwa [resid_tile_unique hb ((hcell j).1 x' x hx' b' hb')]
  refine ⟨hr, fun j s => ?_, fun j a s s' => ?_, fun ω j x z h => ?_,
    fun ω j a s x z hx h => ?_, fun ω j a s y hy => ?_,
    ⟨fun ω j q x z h => ?_, fun ω j a s q y y' h => ?_⟩, fun b ω j x => ?_,
    fun ω j a s b x z z' hx hb h h' => ?_,
    ⟨fun b ω j q x z h => ?_, fun ω j a s q y y' h => ?_⟩, fun ω j a s y hy => ?_⟩
  · -- the cells match
    simp only [hcl, hsc]
    exact hcell j
  · -- all states have the same cells
    simp only [hsc]
  · -- the metric of a host cell
    rw [hcl] at h
    simp only [hcl, hV, hhs, hsc]
    simp only [table_V, cellBlock, of_apply]
    rw [ite_eq_left ⟨trivial, h.symm⟩]
    simp only [table_own]
  · -- the metric on a window
    rw [hcl] at h
    simp only [hcl, hV, hsV]
    rw [hin ω j a s x hx]
    exact run_pull_emb hC a _ hx (hsame j a x z hx h)
  · -- the metric of a private cell
    simp only [hsV, hsc, hhs]
    rw [hout ω j a s _ (hpriv j a y hy)]
    simp only [table_own]
  · -- the support of the host metrics
    rw [hV] at h
    rw [hcl]
    exact resid_cellBlock_supp h
  · -- the support of the metrics of the squares
    rw [hsV] at h
    rw [hsc]
    by_cases hq : ∃ x, Host.inWindow L k (ix a) x ∧ cH j x = q
    · obtain ⟨x, hx, rfl⟩ := hq
      rw [hin ω j a s x hx] at h
      exact hpull j a _ _ y y' (fun x z h => resid_cellBlock_supp h) h
    · rw [hout ω j a s q hq] at h
      exact run_ownV_supp _ _ _ h
  · -- the blocks of a host cell
    have h1 : (∃ x', cH j x' = cH j x ∧ ∃ a : Tl k, InTile L k a x' ∧
        Hact < tcost L k (F.stEnd j (D ω)) a) ↔
        ∃ a : Tl k, InTile L k a x ∧ Hact < tcost L k (F.stEnd j (D ω)) a := by
      constructor
      · rintro ⟨x', hx', a, ha, h⟩
        exact ⟨a, (hcell j).1 x' x hx' a ha, h⟩
      · rintro ⟨a, ha, h⟩
        exact ⟨x, rfl, a, ha, h⟩
    have h2 : cellBlock (cH j) (cH j x) (table_V F cH cP (r ω) (S ω) j (cH j x)) =
        table_V F cH cP (r ω) (S ω) j (cH j x) :=
      resid_cellBlock_self fun _ _ h => resid_cellBlock_supp h
    simp only [hcl, hΦ, hV, hdv, h2]
    simp only [table_Phi, h1]
  · -- the blocks on a window
    rw [hcl] at h h'
    simp only [hcl, hsΦ, hΦ]
    rw [hin ω j a s x hx]
    refine (run_pull_emb hC a _ (hsame j a x z hx h) (hsame j a x z' hx h')).trans ?_
    rw [hbit j a s b x hb]
  · -- the support of the host blocks
    rw [hΦ] at h
    rw [hcl]
    exact table_Phi_supp F Hact θ cH cP _ _ _ _ _ _ h
  · -- the support of the blocks of the squares
    rw [hsΦ] at h
    rw [hsc]
    by_cases hq : ∃ x, Host.inWindow L k (ix a) x ∧ cH j x = q
    · obtain ⟨x, hx, rfl⟩ := hq
      rw [hin ω j a s x hx] at h
      exact hpull j a _ _ y y' (fun x z h => table_Phi_supp F Hact θ cH cP _ _ _ _ _ _ h) h
    · rw [hout ω j a s q hq] at h
      exact absurd rfl h
  · -- no block on a private cell
    simp only [hsΦ, hsc]
    rw [hout ω j a s _ (hpriv j a y hy)]

/-- One table exists for all masks, §32.3 [sub:admission-4], by recursion on the joins: the metric
of a join reads the states before the join, and the blocks read the metric, the displacement and the
bit of the tile. -/
theorem table_exists [Finite κ] (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    (F : Fr n) (hF : StrictMono F.k) (cH : ℕ → Site L → κ) (cP : ℕ → Tl k → Site np → κ)
    (hcell : ∀ j, CellMatch L k np (cH j) (cP j)) (Hact : ℝ) (θ : ℕ → ℝ) :
    ∃ 𝒯 : RegTab L k np n κ, 𝒯.OK F Hact θ cH cP := by
  refine ⟨table_tab F Hact θ cH cP,
    fun Ω nat G r hr => table_rule hk hkL hnp hF hcell Hact θ nat G r hr, ?_, ?_⟩
  · intro j r r' D D' hr hD j' hj'
    have hle : F.k j' ≤ F.k j := hF.monotone hj'
    have h := table_sol_causal hF Hact θ cH cP hr hD
    have hV : table_V F cH cP r (table_sol F Hact θ cH cP r D) j' =
        table_V F cH cP r' (table_sol F Hact θ cH cP r' D') j' := by
      funext q
      unfold table_V
      rw [table_own_congr hF cP (r := r) (r' := r') (fun a i hi => hr a i (by omega))
        fun i hi => h i (by omega)]
    refine ⟨fun a s => ?_, ?_, fun b => ?_⟩
    · simp only [table_tab, h j' hj']
    · funext q
      simp only [table_tab, hV]
    · funext q
      simp only [table_tab, hV]
      unfold table_Phi
      rw [table_stEnd_congr (D := D) (D' := D') fun i hi => hD i (by omega)]
  · intro j
    have hS : Measurable fun p : (Tl k → Fin n → Site np → ℝ) × (Fin n → Site L → ℝ) =>
        table_sol F Hact θ cH cP p.1 p.2 :=
      Measurable.of_eval fun i => table_sol_meas hF Hact θ cH cP measurable_fst measurable_snd i
    refine ⟨fun a s => ?_, fun q => ?_, fun b q => ?_⟩
    · exact (measurable_pi_apply s).comp ((measurable_pi_apply a).comp
        (table_sol_meas hF Hact θ cH cP measurable_fst measurable_snd j))
    · exact table_V_meas hF cH cP measurable_fst hS j q
    · exact table_Phi_meas F Hact θ cH (table_V_meas hF cH cP measurable_fst hS j q)
        measurable_snd b j q

/-- The register of a table whose draws before the join `j` are functions of a σ-algebra has its
metrics and blocks through the join `j` in the same σ-algebra. -/
theorem table_adapted {𝒯 : RegTab L k np n κ} {F : Fr n} {Hact : ℝ} {θ : ℕ → ℝ}
    {cH : ℕ → Site L → κ} {cP : ℕ → Tl k → Site np → κ} (h𝒯 : 𝒯.OK F Hact θ cH cP) {Ω : Type}
    (mp : MeasurableSpace Ω) (nat G : Ω → Fin n → Site L → ℝ)
    (r : Ω → Tl k → Fin n → Site np → ℝ) (j : ℕ)
    (hr : ∀ a, ∀ i : Fin n, (i : ℕ) < F.k j → Measurable[mp] fun ω => r ω a i)
    (hG : ∀ i : Fin n, (i : ℕ) < F.k j → Measurable[mp] (fun ω => nat ω i) ∧
      Measurable[mp] fun ω => G ω i) :
    let R := 𝒯.reg cH cP nat G r
    (∀ q, Measurable[mp] fun ω => R.V j ω q) ∧ (∀ b q, Measurable[mp] fun ω => R.Φ b j ω q) ∧
      ∀ a s q, Measurable[mp] (fun ω => (R.sq a s).V j ω q) ∧
        Measurable[mp] fun ω => (R.sq a s).Φ j ω q := by
  intro R
  let : MeasurableSpace Ω := mp
  -- the draws from the join on are replaced by `0`
  obtain ⟨r', hr'⟩ : ∃ r' : Ω → Tl k → Fin n → Site np → ℝ,
      r' = fun ω a (i : Fin n) => if (i : ℕ) < F.k j then r ω a i else 0 := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : Ω → Fin n → Site L → ℝ,
      D' = fun ω (i : Fin n) => if (i : ℕ) < F.k j then fun x => nat ω i x - G ω i x else 0 :=
    ⟨_, rfl⟩
  have hrm : Measurable r' := by
    rw [hr']
    refine Measurable.of_eval fun a => Measurable.of_eval fun i => ?_
    by_cases hi : (i : ℕ) < F.k j
    · simp only [hi, ite_true]
      exact hr a i hi
    · simp only [hi, ite_false]
      exact measurable_const
  have hDm : Measurable D' := by
    rw [hD']
    refine Measurable.of_eval fun i => ?_
    by_cases hi : (i : ℕ) < F.k j
    · simp only [hi, ite_true]
      exact Measurable.of_eval fun x =>
        ((measurable_pi_apply x).comp (hG i hi).1).sub ((measurable_pi_apply x).comp (hG i hi).2)
    · simp only [hi, ite_false]
      exact measurable_const
  have hm : Measurable fun ω => (r' ω, D' ω) := hrm.prodMk hDm
  have h := fun ω => h𝒯.causal j (r ω) (r' ω) (fun i x => nat ω i x - G ω i x) (D' ω)
    (fun a i hi => by
      rw [hr']
      simp only [hi, ite_true])
    (fun i hi => by
      rw [hD']
      simp only [hi, ite_true]) j le_rfl
  have meas := h𝒯.meas j
  refine ⟨fun q => ?_, fun b q => ?_, fun a s q => ⟨?_, ?_⟩⟩
  · have e : (fun ω => R.V j ω q) = fun ω => 𝒯.V (r' ω) (D' ω) j q := by
      funext ω
      simp only [R, RegTab.reg]
      exact congrFun (h ω).2.1 q
    rw [e]
    exact (meas.2.1 q).comp hm
  · have e : (fun ω => R.Φ b j ω q) = fun ω => 𝒯.Φ (r' ω) (D' ω) b j q := by
      funext ω
      simp only [R, RegTab.reg]
      exact congrFun ((h ω).2.2 b) q
    rw [e]
    exact (meas.2.2 b q).comp hm
  · have e : (fun ω => (R.sq a s).V j ω q) = fun ω => (𝒯.bk (r' ω) (D' ω) a s j q).1 := by
      funext ω
      simp only [R, RegTab.reg]
      rw [(h ω).1 a s]
    rw [e]
    exact measurable_fst.comp ((measurable_pi_apply q).comp ((meas.1 a s).comp hm))
  · have e : (fun ω => (R.sq a s).Φ j ω q) = fun ω => (𝒯.bk (r' ω) (D' ω) a s j q).2 := by
      funext ω
      simp only [R, RegTab.reg]
      rw [(h ω).1 a s]
    rw [e]
    exact measurable_snd.comp ((measurable_pi_apply q).comp ((meas.1 a s).comp hm))

end AndersonEdge
