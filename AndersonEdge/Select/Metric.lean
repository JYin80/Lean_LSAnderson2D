module

public import AndersonEdge.Select.Admit
public import AndersonEdge.Glue.Layers
public import AndersonEdge.Select.Numbers

/-!
# The common metric of all states

§32.3 [sub:admission-4]: the metric of a cell is a sum of at most `9·2⁹ = 4608` copies. Its norm is
at most `9216/β_j`, and it is positive on the cell, so a clipped displacement is installed exactly.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Stage Anderson2D.Return
open Anderson2D.CommonJump Anderson2D.Assign

noncomputable section

namespace AndersonEdge

variable {L k np n : ℕ} [NeZero L] [NeZero np] {Ωs : Fin (n + 1) → Type}
  [∀ i, MeasurableSpace (Ωs i)] {κ : Type}

/-! ### The read-out of a register -/

/-- The assigned draws, cells and metrics of a read-out are those of the register, and the square of
`a` is read in the state `M ∩ window(a)`. -/
private theorem metric_read [NeZero k] {Ω : Type} (R : Reg L k np n Ω κ) (M : Finset (Tl k)) :
    (R.read M).c.cell = R.cell ∧ (R.read M).c.V = R.V ∧
      ∀ a, (R.read M).cp a = R.sq a (winBits a M) := by
  simp only [Reg.read, implies_true, and_self]

/-- The cells of the history of a square in a state are the cells of its corrections. -/
private theorem metric_hs_cell [NeZero k] {Ω : Type} (R : Reg L k np n Ω κ) (ω : Ω) (a : Tl k)
    (s : Bits) : (R.hs ω a s).c.cell = (R.sq a s).cell := by
  simp only [Reg.hs, frz]

/-- The metric of every read-out sums the copies of all `2⁹` states of the incident squares, §32.3
[sub:admission-4]. -/
theorem reg_sum [NeZero k] (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    {F : Fr n} {Hact : ℝ} {θ : ℕ → ℝ}
    {R : Reg L k np n (GridSpace (Site L) n Ωs) κ} (h : RegRule F Hact θ natD R)
    (M : Finset (Tl k)) (ω : GridSpace (Site L) n Ωs) : SumMet F (R.read M) (R.hs ω) ω := by
  obtain ⟨hcell, hV, hcp⟩ := metric_read R M
  refine ⟨reg_win hk hkL hnp h M, fun a s j => ?_, fun j x z hxz => ?_⟩
  · rw [metric_hs_cell, hcp]
    exact h.cellEq j a s (winBits a M)
  · rw [hcell] at hxz ⊢
    rw [hV, h.met ω j x z hxz]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hcp, h.cellEq j p.1 (winBits p.1 M) p.2]

/-- What §32.3 [sub:admission-4] reads of a register at one point `ω` of the event: the tiles, the
frame, the rule with the threshold `u^{.00014}` and the clip `u^{−.02}β_j`, and the bounds of all
states of all squares for the bases `u` and `𝔟`. -/
structure RegPt [NeZero k] (u γ CP C₁ L₀ : ℝ) (F : Fr n)
    (R : Reg L k np n (GridSpace (Site L) n Ωs) κ) (ω : GridSpace (Site L) n Ωs) : Prop where
  /-- The tiles and the side of a primary square. -/
  tiles : 4 ≤ k ∧ 2 * k ≤ L ∧ np = 6 * Host.tileLen L k
  /-- The frame. -/
  frame : GlueFrame u γ L₀ F
  /-- The rule. -/
  rule : RegRule F (selAct u) (selClip u F) natD R
  /-- The bounds of all states. -/
  states : StatesOk u γ u CP C₁ F (R.hs ω) ∧ StatesOk u γ F.𝔟 CP C₁ F (R.hs ω)

/-! ### One copy -/

/-- The block of a matrix `P ≤ 1` on a cell is at most `1`. -/
private theorem metric_block_le_one {l : ℕ} [NeZero l] (cell : Site l → κ) (q : κ)
    {P : Matrix (Site l) (Site l) ℝ} (hP : (1 - P).PosSemidef) :
    (1 - cellBlock cell q P).PosSemidef := by
  classical
  have e : (1 : Matrix (Site l) (Site l) ℝ) - cellBlock cell q P =
      diagonal (fun x => if cell x = q then (1 : ℝ) else 0) * (1 - P) *
          (diagonal fun x : Site l => if cell x = q then (1 : ℝ) else 0)ᴴ +
        diagonal (fun x => if cell x = q then (0 : ℝ) else 1) := by
    ext x z
    rw [Matrix.add_apply, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    simp only [Matrix.sub_apply, cellBlock, of_apply, Pi.star_apply, star_trivial,
      diagonal_apply]
    by_cases hxz : x = z
    · subst hxz
      by_cases hx : cell x = q <;> simp [hx]
    · by_cases hx : cell x = q <;> by_cases hz : cell z = q <;> simp [hx, hz, hxz]
  rw [e]
  exact (hP.mul_mul_conjTranspose_same _).add
    (PosSemidef.diagonal fun x => by dsimp; split_ifs <;> norm_num)

/-- A block of a positive semidefinite matrix on a cell is positive semidefinite. -/
private theorem metric_block_psd {l : ℕ} [NeZero l] (cell : Site l → κ) (q : κ)
    {X : Matrix (Site l) (Site l) ℝ} (hX : X.PosSemidef) : (cellBlock cell q X).PosSemidef := by
  classical
  have e : cellBlock cell q X = diagonal (fun x : Site l => if cell x = q then (1 : ℝ) else 0) *
      X * (diagonal fun x : Site l => if cell x = q then (1 : ℝ) else 0)ᴴ := by
    ext x z
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    simp only [cellBlock, of_apply, Pi.star_apply, star_trivial]
    by_cases hx : cell x = q <;> by_cases hz : cell z = q <;> simp [hx, hz]
  rw [e]
  exact hX.mul_mul_conjTranspose_same _

/-- `Z = (π|C|^{.98}π*)^{3/4}` of one copy is at most `1`, §32.3 [sub:admission-4]. -/
private theorem metric_cellZ_le {l : ℕ} [NeZero l] (d : RespData l) (cell : Site l → κ) (q : κ)
    (v : Site l → ℝ) : v ⬝ᵥ (cellZ d cell q *ᵥ v) ≤ v ⬝ᵥ v := by
  classical
  have hP : (1 - dpow 0.98 (realL d)).PosSemidef := by
    open scoped MatrixOrder in
    refine Matrix.le_iff.1 (cfc_le_one _ _ fun t _ => ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg t))
      (by norm_num)
  have hP0 : (dpow 0.98 (realL d)).PosSemidef := by
    open scoped MatrixOrder in
    exact Matrix.nonneg_iff_posSemidef.1
      (cfc_nonneg fun t _ => Real.rpow_nonneg (by positivity) _)
  have hZ : (1 - cellZ d cell q).PosSemidef := by
    have hB0 := metric_block_psd cell q hP0
    have hB1 := metric_block_le_one cell q hP
    open scoped MatrixOrder in
    refine Matrix.le_iff.1 (cfc_le_one _ _ fun t ht => ?_)
    open scoped MatrixOrder in
    exact Real.rpow_le_one
      (spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hB0) ht)
      ((CFC.le_one_iff (R := ℝ) _ hB0.isHermitian).1 (Matrix.le_iff.2 hB1) t ht) (by norm_num)
  have h := hZ.dotProduct_mulVec_nonneg v
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h
  linarith

/-- One copy on a cell is at most `2/β`, since `y ≥ 1/2` and the power of the covariance is at most
`1`, and it is positive on the vectors that do not vanish on the cell. -/
theorem copy_bounds {l : ℕ} [NeZero l] {d : RespData l} {K β CP : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (hd : RankCopy d K β CP) (cell : Site l → κ) (q : κ) (v : Site l → ℝ) :
    v ⬝ᵥ (ownV d cell q *ᵥ v) ≤ 2 / β * (v ⬝ᵥ v) ∧
      (ownV d cell q *ᵥ v = 0 → ∀ x, cell x = q → v x = 0) := by
  have hdβ : d.β = β := hd.2.1
  have hy : ∀ x, 1 / 2 ≤ d.y x := fun x => (hd.2.2.1 x).1
  have e : ownV d cell q = copyMetric (fun _ : Unit => d) cell q β := by
    unfold ownV copyMetric
    rw [hdβ]
  have hker := rankCount_kernel (τ := Unit) Fintype.card_pos (fun _ => d) cell q hK hβ
    (fun _ => hd) 0
  refine ⟨?_, fun hv => hker.2.1 v (e ▸ hv)⟩
  obtain ⟨w, hw⟩ : ∃ w : Site l → ℝ, w = fun x => v x / Real.sqrt (β * d.y x) := ⟨_, rfl⟩
  have hform : v ⬝ᵥ (ownV d cell q *ᵥ v) = w ⬝ᵥ (cellZ d cell q *ᵥ w) := by
    simp only [dotProduct, mulVec, ownV, cellMetric, of_apply, Finset.univ_unique,
      Finset.sum_singleton, hdβ, hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [hform]
  refine (metric_cellZ_le d cell q w).trans ?_
  rw [dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hy0 : 0 < d.y x := lt_of_lt_of_le (by norm_num) (hy x)
  have hβy : 0 < β * d.y x := mul_pos hβ hy0
  rw [hw]
  dsimp only
  rw [div_mul_div_comm, Real.mul_self_sqrt hβy.le, div_le_iff₀ hβy]
  have e2 : 2 / β * (v x * v x) * (β * d.y x) = v x * v x * (2 * d.y x) := by
    field_simp
  rw [e2]
  exact le_mul_of_one_le_right (mul_self_nonneg _) (by linarith [hy x])

/-! ### The metric of a host cell -/

/-- The metric of a cell for at most `m₀` states of a square, §32.3 [sub:admission-4]: positive
semidefinite, of norm at most `2·9m₀/β_j`, with kernel zero on the cell. For the register `m₀ = 2⁹`
and the bound is `9216/β_j`. -/
theorem metric_norm (hk : 4 ≤ k) (hkL : 2 * k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    {u γ CP C₁ : ℝ} (hu : 0 < u) {F : Fr n} (hγ : 0 < γ ∧ F.𝔪 = γ⁻¹) (hY : 0 < F.m.im)
    {A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty} {σ : Type} [Fintype σ] [Nonempty σ]
    {m₀ : ℕ} (hσ : Fintype.card σ ≤ m₀) {hs : Tl k → σ → Hist np n κ}
    {ω : GridSpace (Site L) n Ωs} (hA : SumMet F A hs ω) (hC : StatesOk u γ u CP C₁ F hs) {j : ℕ}
    (hj : j ≤ F.N) (hβ : 0 < F.bet j) (x : Site L) :
    let V := cellBlock (A.c.cell j) (A.c.cell j x) (A.c.V j ω (A.c.cell j x))
    V.PosSemidef ∧ (∀ v, v ⬝ᵥ (V *ᵥ v) ≤ 18 * m₀ / F.bet j * (v ⬝ᵥ v)) ∧
      ∀ v, V *ᵥ v = 0 → ∀ z, A.c.cell j z = A.c.cell j x → v z = 0 := by
  intro V
  classical
  have : NeZero k := ⟨by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, q = A.c.cell j x := ⟨_, rfl⟩
  have hVq : V = cellBlock (A.c.cell j) q (A.c.V j ω q) := by rw [hq]
  rw [← hq]
  obtain ⟨a₀, h0⟩ : ∃ a₀, InTile L k a₀ x := ⟨_, run_tile_mem hk x⟩
  obtain ⟨inc, τ, ha0, hcard, hmet⟩ := host_metric hk hkL hnp (u := u) hγ hA j a₀ x h0
  rw [← hq] at hmet
  obtain ⟨d, hd⟩ : ∃ d : inc × σ → RespData np,
      d = fun p => shiftData (edgePre u γ F (hs p.1.val p.2) j) (τ p.1.val) := ⟨_, rfl⟩
  obtain ⟨cP, hcP⟩ : ∃ cP : Site np → κ, cP = (A.cp a₀).cell j := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Site L → Site np, e = Host.primEmb L k np (ix a₀) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Site np) (Site np) ℝ, M = copyMetric d cP q (F.bet j) := ⟨_, rfl⟩
  have hK : 0 < u / F.m.im := div_pos hu hY
  have hdc : ∀ p, RankCopy (d p) (u / F.m.im) (F.bet j) CP := fun p => by
    rw [hd]
    exact (shift_copy _ _).1 _ _ _ (hC p.1.val p.2 j hj).1
  have hmet' : ∀ x' z', A.c.cell j x' = q → A.c.cell j z' = q →
      A.c.V j ω q x' z' = M (e x') (e z') := fun x' z' hx' hz' => by
    rw [hM, hd, hcP, he]
    exact hmet x' z' hx' hz'
  -- the sites of the cell in the primary square of the tile of `x`
  have hc := hA.win.cells j
  have hwin : ∀ x', A.c.cell j x' = q → Host.inWindow L k (ix a₀) x' := fun x' hx' =>
    resid_window_self hk (hc.1 x x' (hq.symm.trans hx'.symm) a₀ h0)
  have hinj : ∀ x' z', A.c.cell j x' = q → A.c.cell j z' = q → e x' = e z' → x' = z' :=
    fun x' z' hx' hz' h => by
      rw [he] at h
      exact Host.primEmb_injOn hk (by omega) hnp (ix a₀) (hwin x' hx') (hwin z' hz') h
  obtain ⟨w, hw⟩ : ∃ w : (Site L → ℝ) → Site np → ℝ,
      w = fun v y => ∑ x', if A.c.cell j x' = q ∧ e x' = y then v x' else 0 := ⟨_, rfl⟩
  have hwe : ∀ v x', A.c.cell j x' = q → w v (e x') = v x' := fun v x' hx' => by
    rw [hw]
    dsimp only
    refine (Finset.sum_eq_single_of_mem x' (Finset.mem_univ _) fun z' _ hz' => ?_).trans ?_
    · exact ite_eq_right fun h => hz' (hinj z' x' h.1 hx' h.2)
    · exact ite_eq_left ⟨hx', rfl⟩
  have hsw : ∀ (f : Site np → ℝ) (v : Site L → ℝ),
      f ⬝ᵥ w v = ∑ x', if A.c.cell j x' = q then f (e x') * v x' else 0 := fun f v => by
    rw [hw]
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    by_cases hx' : A.c.cell j x' = q
    · simp only [hx', true_and, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
    · simp only [hx', false_and, ite_false, mul_zero, Finset.sum_const_zero]
  have hVM : V = cellBlock (A.c.cell j) q (M.submatrix e e) := by
    rw [hVq]
    ext x' z'
    simp only [cellBlock, of_apply, submatrix_apply]
    split_ifs with h
    · exact hmet' x' z' h.1 h.2
    · rfl
  have hform : ∀ v, v ⬝ᵥ (V *ᵥ v) = w v ⬝ᵥ (M *ᵥ w v) := fun v => by
    have hMw : ∀ x', (M *ᵥ w v) (e x') =
        ∑ z', if A.c.cell j z' = q then M (e x') (e z') * v z' else 0 := fun x' =>
      hsw (fun y => M (e x') y) v
    rw [dotProduct_comm (w v), hsw, hVM]
    refine Finset.sum_congr rfl fun x' _ => ?_
    split_ifs with hx'
    · rw [hMw, mul_comm]
      refine congrArg (fun r : ℝ => r * v x') (Finset.sum_congr rfl fun z' _ => ?_)
      simp only [cellBlock, of_apply, submatrix_apply, hx', true_and, ite_mul, zero_mul]
    · have h0' : (cellBlock (A.c.cell j) q (M.submatrix e e) *ᵥ v) x' = 0 := by
        refine Finset.sum_eq_zero fun z' _ => ?_
        simp only [cellBlock, of_apply, hx', false_and, ite_false, zero_mul]
      rw [h0', mul_zero]
  have hww : ∀ v, w v ⬝ᵥ w v ≤ v ⬝ᵥ v := fun v => by
    rw [hsw]
    refine Finset.sum_le_sum fun x' _ => ?_
    split_ifs with hx'
    · rw [hwe v x' hx']
    · exact mul_self_nonneg _
  have hτ : 0 < Fintype.card (inc × σ) := by
    have : Nonempty inc := ⟨⟨a₀, ha0⟩⟩
    exact Fintype.card_pos
  have hcount : Fintype.card (inc × σ) ≤ 9 * m₀ := by
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul hcard hσ
  have hker := rankCount_kernel hτ d cP q hK hβ hdc 0
  rw [← hM] at hker
  refine ⟨?_, fun v => ?_, fun v hv z hz => ?_⟩
  · rw [hVM]
    exact metric_block_psd _ _ (hker.1.submatrix e)
  · have hsum : M = ∑ p, ownV (d p) cP q := by
      rw [hM]
      ext y y'
      simp only [copyMetric, ownV, cellMetric, of_apply, Matrix.sum_apply, Finset.univ_unique,
        Finset.sum_singleton]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [(hdc p).2.1]
    have hv0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hβ2 : 0 ≤ 2 / F.bet j := by positivity
    have hone : ∀ p, w v ⬝ᵥ (ownV (d p) cP q *ᵥ w v) ≤ 2 / F.bet j * (v ⬝ᵥ v) := fun p =>
      (copy_bounds hK hβ (hdc p) cP q (w v)).1.trans (mul_le_mul_of_nonneg_left (hww v) hβ2)
    rw [hform, hsum, sum_mulVec, dotProduct_sum]
    refine (Finset.sum_le_sum fun p _ => hone p).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcount)
      (mul_nonneg hβ2 hv0)).trans (le_of_eq ?_)
    push_cast
    ring
  · have h1 : w v ⬝ᵥ (M *ᵥ w v) = 0 := by rw [← hform, hv, dotProduct_zero]
    have h2 : M *ᵥ w v = 0 := hker.1.dotProduct_mulVec_zero_iff.1 (by rwa [star_trivial])
    have h3 : cP (e z) = q := by
      rw [hcP, he]
      exact (hc.2.1 a₀ z (hwin z hz)).trans hz
    rw [← hwe v z hz]
    exact hker.2.1 (w v) h2 (e z) h3

/-! ### The installation of a small displacement -/

/-- The square root and the inverse square root on the range of a positive semidefinite `V`:
both are symmetric, `V^{1/2}V^{1/2} = V`, they commute and `V(V^{1/2}V^{−1/2}) = V`. -/
private theorem metric_roots {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ}
    (hV : V.PosSemidef) :
    let A := cfc Real.sqrt V
    let W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V
    Aᵀ = A ∧ Wᵀ = W ∧ A * A = V ∧ W * A = A * W ∧ V * (A * W) = V := by
  intro A W
  have hs : IsSelfAdjoint V := hV.isHermitian
  have hsp : ∀ t ∈ spectrum ℝ V, 0 ≤ t := fun t ht => by
    open scoped MatrixOrder in
    exact spectrum_nonneg_of_nonneg hV.nonneg ht
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ V) := fun f =>
    (Matrix.finite_real_spectrum (A := V)).continuousOn f
  have hsymm : ∀ f : ℝ → ℝ, (cfc f V)ᵀ = cfc f V := fun f => by
    have h : IsSelfAdjoint (cfc f V) := cfc_predicate f V
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact h.star_eq
  have hAA : A * A = V := by
    rw [← cfc_mul _ _ V (hc _) (hc _)]
    conv_rhs => rw [← cfc_id' ℝ V hs]
    exact cfc_congr fun t ht => Real.mul_self_sqrt (hsp t ht)
  have hAWA : A * W * A = A := by
    rw [← cfc_mul _ _ V (hc _) (hc _), ← cfc_mul _ _ V (hc _) (hc _)]
    exact cfc_congr fun t _ => mul_inv_mul_cancel _
  have hWA : W * A = A * W := (cfc_commute_cfc _ _ V).eq
  refine ⟨hsymm _, hsymm _, hAA, hWA, ?_⟩
  rw [← hAA, ← hWA, Matrix.mul_assoc, ← Matrix.mul_assoc A W A, hAWA]

/-- The exact installation of a small displacement, §32.3 [sub:admission-4], third rule: a vector on
a cell with `|g| ≤ t` and `Λ₀t ≤ δ` for the norm `Λ₀` of the metric has no spectral part above `δ`,
so its block is installed as the diagonal of `g`. -/
theorem clip_install {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ}
    (hV : V.PosSemidef) {Λ₀ t δ : ℝ} (hΛ : ∀ v, v ⬝ᵥ (V *ᵥ v) ≤ Λ₀ * (v ⬝ᵥ v)) (hΛ₀ : 0 ≤ Λ₀)
    (ht : Λ₀ * t ≤ δ) {g : ι → ℝ} (hg : ∀ x, |g x| ≤ t)
    (hker : ∀ w : ι → ℝ, V *ᵥ w = 0 → ∀ x, g x ≠ 0 → w x = 0) :
    phi V δ g = scaled V g ∧ install V (phi V δ g) = diagonal g := by
  obtain ⟨hAt, hWt, hAA, hWA, hVP⟩ := metric_roots hV
  set A := cfc Real.sqrt V with hA
  set W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V with hW
  have hSt : (scaled V g)ᵀ = scaled V g := by
    simp only [scaled, ← hA, transpose_mul, diagonal_transpose, hAt, Matrix.mul_assoc]
  have hS : (scaled V g).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hSt
  -- every eigenvalue of `V^{1/2} diag(g) V^{1/2}` is at most `δ`
  have hsmall : ∀ k, |hS.eigenvalues k| ≤ δ := fun k => by
    have ht0 : 0 ≤ t := (abs_nonneg _).trans (hg k)
    obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = ⇑(hS.eigenvectorBasis k) := ⟨_, rfl⟩
    have hvv : v ⬝ᵥ v = 1 := by
      have := hS.eigenvectorBasis.orthonormal.1 k
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      rw [← this, hv]
      exact Finset.sum_congr rfl fun x _ => by rw [Real.norm_eq_abs, sq_abs, sq]
    have h1 : hS.eigenvalues k = v ⬝ᵥ (scaled V g *ᵥ v) := by
      rw [hv, hS.mulVec_eigenvectorBasis k, ← hv, dotProduct_smul, smul_eq_mul, hvv, mul_one]
    have h2 : v ⬝ᵥ (scaled V g *ᵥ v) = ∑ x, g x * (A *ᵥ v) x ^ 2 := by
      rw [scaled, ← hA, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose, hAt, dotProduct]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mulVec_diagonal]
      ring
    have h3 : ∑ x, (A *ᵥ v) x ^ 2 = v ⬝ᵥ (V *ᵥ v) := by
      rw [← hAA, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hAt]
      simp only [dotProduct, sq]
    rw [h1, h2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x, |g x * (A *ᵥ v) x ^ 2| ≤ ∑ x, t * (A *ᵥ v) x ^ 2 :=
          Finset.sum_le_sum fun x _ => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ((A *ᵥ v) x))]
            exact mul_le_mul_of_nonneg_right (hg x) (sq_nonneg _)
      _ = t * (v ⬝ᵥ (V *ᵥ v)) := by rw [← Finset.mul_sum, h3]
      _ ≤ t * Λ₀ := mul_le_mul_of_nonneg_left (by simpa [hvv] using hΛ v) ht0
      _ ≤ δ := by rwa [mul_comm]
  have hphi : phi V δ g = scaled V g := by
    unfold phi cutoff
    conv_rhs => rw [← cfc_id' ℝ (scaled V g) hS.isSelfAdjoint]
    refine cfc_congr fun s hs => ?_
    rw [hS.spectrum_real_eq_range_eigenvalues] at hs
    obtain ⟨k, rfl⟩ := hs
    exact ite_eq_left (hsmall k)
  refine ⟨hphi, ?_⟩
  -- the diagonal of `g` vanishes off the range of `V`
  have hgQ : diagonal g * (1 - A * W) = 0 := by
    ext x z
    rw [diagonal_mul, Matrix.zero_apply]
    by_cases hx : g x = 0
    · rw [hx, zero_mul]
    · have h1 := hker ((1 - A * W) *ᵥ Pi.single z 1) (by
        rw [mulVec_mulVec, Matrix.mul_sub, hVP, Matrix.mul_one, sub_self, zero_mulVec]) x hx
      rw [mulVec_single_one, col_apply] at h1
      rw [h1, mul_zero]
  have hgP : diagonal g * (A * W) = diagonal g := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hgQ
    exact hgQ.symm
  have hPg : W * A * diagonal g = diagonal g := by
    have := congrArg transpose hgP
    rwa [transpose_mul, transpose_mul, diagonal_transpose, hAt, hWt] at this
  have h : W * scaled V g * W = W * A * diagonal g * (A * W) := by
    simp only [scaled, ← hA, Matrix.mul_assoc]
  rw [hphi, install, ← hW, h, hPg, hgP]

/-! ### The size of the clip -/

/-- The size of the clip, §32.3 [sub:admission-4]: `9216u^{−.02} ≤ t_c/2` for large `u`, with
`t_c = 𝔟^{−b_c}` and the base `𝔟 = u^{1/10000}`. -/
theorem clip_size : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∀ β : ℝ, 0 < β →
    18 * (2 ^ 9 : ℕ) / β * (u ^ (-(0.02 : ℝ)) * β) ≤ glueBase u ^ (-bcExp) / 2 := by
  have h1000 : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ one_le_two
  refine ⟨2 ^ 1000, h1000, fun u hu β hβ => ?_⟩
  have h1 : 1 ≤ u := h1000.trans hu
  have hu0 : 0 < u := lt_of_lt_of_le one_pos h1
  have e : glueBase u ^ (-bcExp) = u ^ (-(bcExp / 10000)) := by
    unfold glueBase
    rw [← Real.rpow_mul hu0.le]
    exact congrArg (fun r : ℝ => u ^ r) (by ring)
  have hbig : (2 : ℝ) ^ (15 : ℕ) ≤ u ^ (0.02 - bcExp / 10000) := by
    have h2 : (2 : ℝ) ^ (15 : ℕ) = ((2 : ℝ) ^ 1000) ^ (0.015 : ℝ) := by
      rw [← Real.rpow_natCast_mul zero_le_two, ← Real.rpow_natCast]
      exact congrArg (fun r : ℝ => (2 : ℝ) ^ r) (by norm_num)
    rw [h2]
    refine (Real.rpow_le_rpow (by positivity) hu (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le h1 ?_)
    norm_num [bcExp]
  have hsplit : u ^ (-(bcExp / 10000)) = u ^ (-(0.02 : ℝ)) * u ^ (0.02 - bcExp / 10000) := by
    rw [← Real.rpow_add hu0]
    exact congrArg (fun r : ℝ => u ^ r) (by ring)
  have hl : 18 * ((2 ^ 9 : ℕ) : ℝ) / β * (u ^ (-(0.02 : ℝ)) * β) =
      u ^ (-(0.02 : ℝ)) * 9216 := by
    field_simp
    push_cast
    ring
  rw [e, hsplit, hl, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu0.le _)
  have h3 : (18432 : ℝ) ≤ u ^ (0.02 - bcExp / 10000) := le_trans (by norm_num) hbig
  linarith

end AndersonEdge
