module

public import AndersonEdge.Select.Table

/-!
# The corrections of a register are allowed at every history

§32.3 [sub:admission-4]: the common metric contains the copy of every state, and every block is a
spectral cut at `t_c` or below, so Proposition 19 [pr:warm] applies to each state as one adapted
family.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Stage Anderson2D.Assign

noncomputable section

namespace AndersonEdge

variable {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] {Ω κ : Type}

/-! ### Cell blocks and extension by zero -/

/-- A block of a positive semidefinite matrix on a cell is positive semidefinite. -/
private theorem admit_cellBlock_psd (cell : Site np → κ) (q : κ) {X : Matrix (Site np) (Site np) ℝ}
    (hX : X.PosSemidef) : (cellBlock cell q X).PosSemidef := by
  classical
  have e : cellBlock cell q X = diagonal (fun x : Site np => if cell x = q then (1 : ℝ) else 0) *
      X * (diagonal fun x : Site np => if cell x = q then (1 : ℝ) else 0)ᴴ := by
    ext x z
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    simp only [cellBlock, of_apply, Pi.star_apply, star_trivial]
    by_cases hx : cell x = q <;> by_cases hz : cell z = q <;> simp [hx, hz]
  rw [e]
  exact hX.mul_mul_conjTranspose_same _

omit [NeZero k] in
/-- A matrix of a square that is supported on the cell `q` and agrees there with a host matrix `M`
on the cell `q` is `M`, restricted to the window, extended by zero. -/
private theorem admit_square (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    {a : Tl k} {cH : Site L → κ} {cP : Site np → κ} {q : κ}
    (hwin : ∀ x, Host.inWindow L k (ix a) x → cP (Host.primEmb L k np (ix a) x) = cH x)
    (hpriv : ∀ y, (∀ x, Host.inWindow L k (ix a) x → Host.primEmb L k np (ix a) x ≠ y) →
      ∀ x, cP y ≠ cH x)
    (hq : ∃ x, Host.inWindow L k (ix a) x ∧ cH x = q)
    {N : Matrix (Site np) (Site np) ℝ} {M : Matrix (Site L) (Site L) ℝ}
    (hN : ∀ y y', N y y' ≠ 0 → cP y = q ∧ cP y' = q)
    (hM : ∀ x z, M x z ≠ 0 → cH x = q ∧ cH z = q)
    (hval : ∀ x z, Host.inWindow L k (ix a) x → Host.inWindow L k (ix a) z → cH x = q →
      cH z = q → N (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) = M x z)
    [Fintype {x : Site L // Host.inWindow L k (ix a) x}] :
    N = (1 : Matrix (Site np) (Site np) ℝ).submatrix id
          (fun i : {x // Host.inWindow L k (ix a) x} => Host.primEmb L k np (ix a) i.val) *
        M.submatrix Subtype.val Subtype.val *
        ((1 : Matrix (Site np) (Site np) ℝ).submatrix id
          (fun i : {x // Host.inWindow L k (ix a) x} => Host.primEmb L k np (ix a) i.val))ᵀ := by
  have he : Function.Injective
      (fun i : {x // Host.inWindow L k (ix a) x} => Host.primEmb L k np (ix a) i.val) :=
    fun i i' h => Subtype.ext (Host.primEmb_injOn hk hkL hnp (ix a) i.property i'.property h)
  have hrange : ∀ y, cP y = q → ∃ i : {x // Host.inWindow L k (ix a) x},
      Host.primEmb L k np (ix a) i.val = y := by
    intro y hy
    by_contra h
    obtain ⟨x, -, hx⟩ := hq
    exact hpriv y (fun x' hx' e => h ⟨⟨x', hx'⟩, e⟩) x (hy.trans hx.symm)
  have hsub : N.submatrix (fun i : {x // Host.inWindow L k (ix a) x} =>
        Host.primEmb L k np (ix a) i.val)
      (fun i : {x // Host.inWindow L k (ix a) x} => Host.primEmb L k np (ix a) i.val) =
      M.submatrix Subtype.val Subtype.val := by
    ext i j
    simp only [submatrix_apply]
    by_cases hc : cH i.val = q ∧ cH j.val = q
    · exact hval _ _ i.property j.property hc.1 hc.2
    · have h1 : M i.val j.val = 0 := by
        by_contra h
        exact hc (hM _ _ h)
      have h2 : N (Host.primEmb L k np (ix a) i.val) (Host.primEmb L k np (ix a) j.val) = 0 := by
        by_contra h
        have h3 := hN _ _ h
        rw [hwin _ i.property, hwin _ j.property] at h3
        exact hc h3
      rw [h1, h2]
  rw [← hsub]
  exact resid_emb_ext he N fun y y' h =>
    ⟨hrange y (hN y y' h).1, hrange y' (hN y y' h).2⟩

/-- The cells of the square of `a` in the state `s` match the host cells. -/
private theorem admit_match {F : Fr n} {Hact : ℝ} {θ : ℕ → ℝ} {nat : Ω → Fin n → Site L → ℝ}
    {R : Reg L k np n Ω κ} (h : RegRule F Hact θ nat R) (j : ℕ) (a : Tl k) (s : Bits) :
    (∀ x, Host.inWindow L k (ix a) x →
      (R.sq a s).cell j (Host.primEmb L k np (ix a) x) = R.cell j x) ∧
    ∀ y, (∀ x, Host.inWindow L k (ix a) x → Host.primEmb L k np (ix a) x ≠ y) →
      ∀ x, (R.sq a s).cell j y ≠ R.cell j x := by
  classical
  have hc := h.cells j fun _ => s
  exact ⟨hc.2.1 a, hc.2.2 a⟩

/-! ### The statements -/

/-- The block of a metric of one copy is positive semidefinite, for every history. -/
theorem ownV_psd (d : RespData np) (cell : Site np → κ) (q : κ) : (ownV d cell q).PosSemidef := by
  classical
  have hP : (CommonJump.dpow 0.98 (realL d)).PosSemidef :=
    resid_posSemidef_cfc _ _ fun t _ => Real.rpow_nonneg (by positivity) _
  have hZ : (cellZ d cell q).PosSemidef := by
    refine resid_posSemidef_cfc _ _ fun t ht => Real.rpow_nonneg ?_ _
    open scoped MatrixOrder in
    exact spectrum_nonneg_of_nonneg
      (Matrix.nonneg_iff_posSemidef.2 (admit_cellBlock_psd cell q hP)) ht
  have e : ownV d cell q = diagonal (fun x => (Real.sqrt (d.β * d.y x))⁻¹) * cellZ d cell q *
      (diagonal fun x => (Real.sqrt (d.β * d.y x))⁻¹)ᴴ := by
    ext x z
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    simp only [ownV, CommonJump.cellMetric, of_apply, Fintype.sum_unique, Pi.star_apply,
      star_trivial, div_eq_mul_inv, mul_inv]
    ring
  rw [e]
  exact hZ.mul_mul_conjTranspose_same _

/-- The metric of a host cell is positive semidefinite, and it dominates the copy of every state of
every incident square, §32.3 [sub:admission-4], since all other summands are positive. -/
theorem reg_dominates (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k) {F : Fr n}
    {Hact : ℝ} {θ : ℕ → ℝ} {nat : Ω → Fin n → Site L → ℝ} {R : Reg L k np n Ω κ}
    (h : RegRule F Hact θ nat R) (ω : Ω) (j : ℕ) (x : Site L) :
    (cellBlock (R.cell j) (R.cell j x) (R.V j ω (R.cell j x))).PosSemidef ∧
      ∀ a s, Host.inWindow L k (ix a) x →
        (cellBlock ((R.sq a s).cell j) (R.cell j x) ((R.sq a s).V j ω (R.cell j x)) -
          ownV ((R.hs ω a s).pre F j) ((R.sq a s).cell j) (R.cell j x)).PosSemidef := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, q = R.cell j x := ⟨_, rfl⟩
  rw [← hq]
  -- one summand for each square and state
  obtain ⟨T, hT⟩ : ∃ T : Tl k × Bits → Matrix (Site L) (Site L) ℝ, T = fun p =>
      if Host.inWindow L k (ix p.1) x then cellBlock (R.cell j) q
        ((ownV ((R.hs ω p.1 p.2).pre F j) ((R.sq p.1 p.2).cell j) q).submatrix
          (Host.primEmb L k np (ix p.1)) (Host.primEmb L k np (ix p.1))) else 0 := ⟨_, rfl⟩
  have hTpsd : ∀ p, (T p).PosSemidef := fun p => by
    rw [hT]
    dsimp only
    split_ifs
    · exact admit_cellBlock_psd _ _ ((ownV_psd _ _ _).submatrix _)
    · exact PosSemidef.zero
  have hsum : cellBlock (R.cell j) q (R.V j ω q) = ∑ p, T p := by
    ext x' z'
    rw [Matrix.sum_apply]
    by_cases hc : R.cell j x' = q ∧ R.cell j z' = q
    · have hxx : R.cell j x' = R.cell j x := hc.1.trans hq
      have hwin : ∀ a : Tl k, Host.inWindow L k (ix a) x' ↔ Host.inWindow L k (ix a) x := by
        intro a
        have hm := (h.cells j fun _ => ∅).1
        have h1 := run_tile_mem hk x
        have h2 := hm x x' hxx.symm _ h1
        exact ⟨run_tile_win hk h2 h1, run_tile_win hk h1 h2⟩
      have hmet := h.met ω j x' z' (hc.1.trans hc.2.symm)
      rw [hc.1] at hmet
      have hl : cellBlock (R.cell j) q (R.V j ω q) x' z' = R.V j ω q x' z' := by
        simp only [cellBlock, of_apply]
        exact ite_eq_left hc
      rw [hl, hmet]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hT]
      dsimp only
      simp only [hwin p.1]
      split_ifs
      · simp only [cellBlock, of_apply, submatrix_apply]
        rw [ite_eq_left hc]
      · rfl
    · have hl : cellBlock (R.cell j) q (R.V j ω q) x' z' = 0 := by
        simp only [cellBlock, of_apply]
        exact ite_eq_right hc
      rw [hl]
      refine (Finset.sum_eq_zero fun p _ => ?_).symm
      rw [hT]
      dsimp only
      split_ifs
      · simp only [cellBlock, of_apply]
        exact ite_eq_right hc
      · rfl
  refine ⟨?_, fun a s hx => ?_⟩
  · rw [hsum]
    exact posSemidef_sum _ fun p _ => hTpsd p
  obtain ⟨hwin, hpriv⟩ := admit_match h j a s
  have hq' : ∃ x, Host.inWindow L k (ix a) x ∧ R.cell j x = q := ⟨x, hx, hq.symm⟩
  have h1 := admit_square hk hkL hnp hwin hpriv hq'
    (N := cellBlock ((R.sq a s).cell j) q ((R.sq a s).V j ω q))
    (M := cellBlock (R.cell j) q (R.V j ω q))
    (fun y y' h0 => resid_cellBlock_supp h0) (fun x z h0 => resid_cellBlock_supp h0)
    (fun x' z' hx' hz' hcx hcz => by
      have e1 : (R.sq a s).cell j (Host.primEmb L k np (ix a) x') = q := (hwin x' hx').trans hcx
      have e2 : (R.sq a s).cell j (Host.primEmb L k np (ix a) z') = q := (hwin z' hz').trans hcz
      have hmet := h.metp ω j a s x' z' hx' (hcx.trans hcz.symm)
      rw [hcx] at hmet
      simp only [cellBlock, of_apply]
      rw [ite_eq_left ⟨e1, e2⟩, ite_eq_left ⟨hcx, hcz⟩]
      exact hmet)
  have h2 := admit_square hk hkL hnp hwin hpriv hq'
    (N := ownV ((R.hs ω a s).pre F j) ((R.sq a s).cell j) q) (M := T (a, s))
    (fun y y' h0 => run_ownV_supp _ _ _ h0)
    (fun x z h0 => by
      rw [hT] at h0
      dsimp only at h0
      rw [ite_eq_left hx] at h0
      exact resid_cellBlock_supp h0)
    (fun x' z' _ _ hcx hcz => by
      rw [hT]
      dsimp only
      rw [ite_eq_left hx]
      simp only [cellBlock, of_apply, submatrix_apply]
      rw [ite_eq_left ⟨hcx, hcz⟩])
  rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, ← conjTranspose_eq_transpose_of_trivial]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ _
  have hrest : (cellBlock (R.cell j) q (R.V j ω q) - T (a, s)).PosSemidef := by
    rw [hsum, ← Finset.sum_erase_eq_sub (Finset.mem_univ (a, s))]
    exact posSemidef_sum _ fun p _ => hTpsd p
  exact hrest.submatrix Subtype.val

/-- The two blocks of a cell are symmetric, of norm at most `t_c = 𝔟^{−b_c}`, for every history. -/
theorem reg_block (hk : 4 ≤ k) {F : Fr n} (hb : 1 ≤ F.𝔟) {Hact : ℝ} {θ : ℕ → ℝ}
    {nat : Ω → Fin n → Site L → ℝ} {R : Reg L k np n Ω κ} (h : RegRule F Hact θ nat R) (b : Bool)
    (ω : Ω) (j : ℕ) (x : Site L) : SymOpLe (R.Φ b j ω (R.cell j x)) F.dl := by
  classical
  have hdl : 0 ≤ F.dl := Real.rpow_nonneg (zero_le_one.trans hb) _
  rw [h.phi b ω j x]
  unfold primPhi
  split_ifs
  · have h2 : 0 ≤ F.dl / 2 := div_nonneg hdl zero_le_two
    exact resid_symOpLe_mono (resid_phi_symOpLe _ _ h2) h2 (half_le_self hdl)
  · exact resid_phi_symOpLe _ _ hdl

/-- Every state of every square is an allowed correction at every history, as Proposition 19
[pr:warm] asks, §32.3 [sub:admission-4]. -/
theorem reg_allowed (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k) {F : Fr n}
    (hb : 1 ≤ F.𝔟) {Hact : ℝ} {θ : ℕ → ℝ} {nat : Ω → Fin n → Site L → ℝ} {R : Reg L k np n Ω κ}
    (h : RegRule F Hact θ nat R) (ω : Ω) (a : Tl k) (s : Bits) (j : ℕ) :
    (R.sq a s).AllowedAt' F.dl j ω ((R.hs ω a s).pre F j) := by
  classical
  intro q
  unfold OwnCopyLe
  change SymOpLe ((R.sq a s).Φ j ω q) F.dl ∧
    cellBlock ((R.sq a s).cell j) q ((R.sq a s).Φ j ω q) = (R.sq a s).Φ j ω q ∧
    (cellBlock ((R.sq a s).cell j) q ((R.sq a s).V j ω q) -
      ownV ((R.hs ω a s).pre F j) ((R.sq a s).cell j) q).PosSemidef
  obtain ⟨hwin, hpriv⟩ := admit_match h j a s
  have hsupp : cellBlock ((R.sq a s).cell j) q ((R.sq a s).Φ j ω q) = (R.sq a s).Φ j ω q :=
    resid_cellBlock_self fun y y' h0 => h.phis.2 ω j a s q y y' h0
  by_cases hq : ∃ x, Host.inWindow L k (ix a) x ∧ R.cell j x = q
  · -- a host cell that meets the window
    obtain ⟨x, hx, hxq⟩ := hq
    refine ⟨?_, hsupp, ?_⟩
    · have h1 := admit_square hk hkL hnp hwin hpriv (q := q) ⟨x, hx, hxq⟩
        (N := (R.sq a s).Φ j ω q) (M := R.Φ (decide (Marks a s (run_tile k x))) j ω q)
        (fun y y' h0 => h.phis.2 ω j a s q y y' h0) (fun x z h0 => h.phis.1 _ ω j q x z h0)
        (fun x' z' hx' _ hcx hcz => by
          have hm := (h.cells j fun _ => ∅).1
          have ht : InTile L k (run_tile k x) x' :=
            hm x x' (hxq.trans hcx.symm) _ (run_tile_mem hk x)
          have h3 := h.phip ω j a s (run_tile k x) x' x' z' hx' ht rfl (hcx.trans hcz.symm)
          rw [hcx] at h3
          exact h3)
      have h2 : SymOpLe (R.Φ (decide (Marks a s (run_tile k x))) j ω q) F.dl := by
        rw [← hxq]
        exact reg_block hk hb h _ ω j x
      rw [h1]
      exact resid_symOpLe_emb
        (fun i i' e => Subtype.ext (Host.primEmb_injOn hk hkL hnp (ix a) i.property i'.property e))
        (resid_symOpLe_compress Subtype.val_injective h2)
    · rw [← hxq]
      exact (reg_dominates hk hkL hnp h ω j x).2 a s hx
  · -- the label of a private site, or of no site of the square
    have hΦ : (R.sq a s).Φ j ω q = 0 ∧
        cellBlock ((R.sq a s).cell j) q ((R.sq a s).V j ω q) =
          ownV ((R.hs ω a s).pre F j) ((R.sq a s).cell j) q := by
      by_cases hy : ∃ y, (R.sq a s).cell j y = q
      · obtain ⟨y, rfl⟩ := hy
        have hp : ∀ x, Host.inWindow L k (ix a) x → Host.primEmb L k np (ix a) x ≠ y :=
          fun x hx e => hq ⟨x, hx, (hwin x hx).symm.trans (by rw [e])⟩
        refine ⟨h.phiq ω j a s y hp, ?_⟩
        rw [h.metq ω j a s y hp]
        exact resid_cellBlock_self fun x z h0 => run_ownV_supp _ _ _ h0
      · refine ⟨?_, ?_⟩
        · ext y y'
          by_contra h0
          exact hy ⟨y, (h.phis.2 ω j a s q y y' h0).1⟩
        · have h1 : cellBlock ((R.sq a s).cell j) q ((R.sq a s).V j ω q) = 0 := by
            ext y y'
            by_contra h0
            exact hy ⟨y, (resid_cellBlock_supp h0).1⟩
          have h2 : ownV ((R.hs ω a s).pre F j) ((R.sq a s).cell j) q = 0 := by
            ext y y'
            by_contra h0
            exact hy ⟨y, (run_ownV_supp _ _ _ h0).1⟩
          rw [h1, h2]
    refine ⟨?_, hsupp, ?_⟩
    · rw [hΦ.1]
      refine ⟨isSymm_zero, fun v => ?_⟩
      simp only [Matrix.zero_mulVec, Pi.zero_apply]
      have : 0 ≤ F.dl ^ 2 * ∑ x, v x ^ 2 := by positivity
      simpa using this
    · rw [hΦ.2, sub_self]
      exact PosSemidef.zero

end AndersonEdge
