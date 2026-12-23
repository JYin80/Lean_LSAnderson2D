module

public import Anderson2D.HostWarm.Pair
public import Anderson2D.HostWarm.Resid
public import Anderson2D.Host.Entrance
public import Anderson2D.HostWarm.HostPoint
public import Anderson2D.HostWarm.TransferHost
public import Anderson2D.Return.ListCount
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The sources on the host

(27.3) [low:C:3], (27.12) [low:C:12], (28.11) [low:M:11] and the transfer of the sources to the
host, §§27.6 and 28.6.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

variable {n : ℕ}

/-! ### Ranks and the blocks of a primary square -/

section RankTools

/-- The rank does not grow when a real matrix is read over `ℂ`. -/
private lemma transfer_rank_map {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).rank ≤ M.rank := by
  classical
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_linearIndependent ℝ (Set.range M.col)
  have hbf : b.Finite := (Set.finite_range _).subset hb1
  have := hbf.fintype
  have h1 : Submodule.span ℂ (Set.range (M.map Complex.ofReal).col) ≤
      Submodule.span ℂ ((hbf.toFinset.image fun v : ι → ℝ => fun x => (v x : ℂ)) :
        Set (ι → ℂ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h2 : M.col j ∈ Submodule.span ℝ b := by
      rw [hb2]
      exact Submodule.subset_span ⟨j, rfl⟩
    have h3 : ∀ v ∈ Submodule.span ℝ b, (fun x => (v x : ℂ)) ∈
        Submodule.span ℂ ((hbf.toFinset.image fun v : ι → ℝ => fun x => (v x : ℂ)) :
          Set (ι → ℂ)) := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _
          (hbf.mem_toFinset.2 hv)))
      | zero =>
        refine (congrArg (· ∈ Submodule.span ℂ _) ?_).mp
          (Submodule.zero_mem (Submodule.span ℂ ((hbf.toFinset.image fun v : ι → ℝ =>
            fun x => (v x : ℂ)) : Set (ι → ℂ))))
        funext x
        simp
      | add u v _ _ hu hv =>
        refine (congrArg (· ∈ Submodule.span ℂ _) ?_).mp (Submodule.add_mem _ hu hv)
        funext x
        simp
      | smul c v _ hv =>
        have h := Submodule.smul_mem _ (c : ℂ) hv
        refine (congrArg (· ∈ _) ?_).mp h
        funext x
        simp
    exact h3 _ h2
  refine (Submodule.finrank_mono h1).trans ((finrank_span_finset_le_card _).trans ?_)
  refine Finset.card_image_le.trans ?_
  rw [← hb2, finrank_span_set_eq_card hb3, Set.Finite.card_toFinset, Set.toFinset_card]

private lemma transfer_rank_add {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℝ) :
    (M + N).rank ≤ M.rank + N.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin]
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨v, rfl⟩
  rw [Matrix.mulVecLin_add]
  exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩

private lemma transfer_rank_sum {ι τ : Type*} [Fintype ι] (s : Finset τ) (M : τ → Matrix ι ι ℝ) :
    ((∑ t ∈ s, M t).rank : ℝ) ≤ ∑ t ∈ s, ((M t).rank : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    have h : ((M t + ∑ t ∈ s, M t).rank : ℝ) ≤ (M t).rank + (∑ t ∈ s, M t).rank := by
      exact_mod_cast transfer_rank_add _ _
    linarith

private lemma transfer_rank_neg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    (-M).rank ≤ M.rank := by
  classical
  rw [show -M = M * -1 by rw [Matrix.mul_neg, Matrix.mul_one]]
  exact Matrix.rank_mul_le_left _ _

variable {L k np : ℕ} [NeZero L] [NeZero np] {Ω κ I : Type}

/-- The installed block of a primary square on a shared cell is the block of the host carried by
the window map: a host block `diag f − R` becomes `diag z − R'` with `rank R' ≤ rank R`. -/
private lemma transfer_prim_block (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    {F : Fr n} (hdl : 0 ≤ F.dl) {Hact : ℝ} {mk : Finset (Tl k)} {la : I → Tl k}
    {nat : Ω → Fin n → Site L → ℝ} {A : Asg L k np n Ω κ I} (hA : IsAsg F Hact mk la nat A)
    (ω : Ω) (j : ℕ) (a : Tl k) {q : κ} {x₀ : Site L} (hx₀ : A.c.cell j x₀ = q)
    (hw : Host.inWindow L k (ix a) x₀) (f : Site L → ℝ) (R : Matrix (Site L) (Site L) ℝ)
    (hR : install (cellBlock (A.c.cell j) q (A.c.V j ω q)) (A.c.Φ j ω q) = diagonal f - R)
    (z : Site np → ℝ) (hz : ∀ x, A.c.cell j x = q → z (Host.primEmb L k np (ix a) x) = f x)
    (hz0 : ∀ y, (A.cp a).cell j y ≠ q → z y = 0) :
    ∃ R' : Matrix (Site np) (Site np) ℝ,
      install (cellBlock ((A.cp a).cell j) q ((A.cp a).V j ω q))
        ((1 / 2 : ℝ) • ((A.cp a).Φ j ω q + ((A.cp a).Φ j ω q)ᵀ)) = diagonal z - R' ∧
      R'.rank ≤ R.rank ∧ (R = 0 → R' = 0) := by
  classical
  have hwin : ∀ x, A.c.cell j x = q → Host.inWindow L k (ix a) x := by
    intro x hx
    obtain ⟨b, hb⟩ := resid_exists_tile hk x₀
    have h := (hA.cells j).1 x₀ x (hx₀.trans hx.symm) b hb
    exact resid_window_tile hk _ x₀ x (h.1.trans hb.1.symm) (h.2.trans hb.2.symm) hw
  obtain ⟨e, he⟩ : ∃ e : {x // A.c.cell j x = q} → Site np,
      e = fun x => Host.primEmb L k np (ix a) x.1 := ⟨_, rfl⟩
  have hea : ∀ x, e x = Host.primEmb L k np (ix a) x.1 := fun x => by rw [he]
  have heinj : Function.Injective e := fun x y h => by
    rw [hea, hea] at h
    exact Subtype.ext (Host.primEmb_injOn hk hkL hnp (ix a) (hwin x.1 x.2) (hwin y.1 y.2) h)
  have hrange : ∀ y, (A.cp a).cell j y = q → ∃ x, e x = y := by
    intro y hy
    by_cases h : ∃ x, Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = y
    · obtain ⟨x, hx, rfl⟩ := h
      exact ⟨⟨x, ((hA.cells j).2.1 a x hx).symm.trans hy⟩, hea _⟩
    · refine absurd (hy.trans hx₀.symm) ((hA.cells j).2.2 a y (fun x hx hxy => h ⟨x, hx, hxy⟩) x₀)
  have hecell : ∀ x, (A.cp a).cell j (e x) = q := fun x => by
    rw [hea]
    exact ((hA.cells j).2.1 a x.1 (hwin x.1 x.2)).trans x.2
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Site np) {x // A.c.cell j x = q} ℝ,
    E = (1 : Matrix (Site np) (Site np) ℝ).submatrix id e := ⟨_, rfl⟩
  have hiso : Eᵀ * E = 1 := by rw [hE]; exact resid_emb_isometry heinj
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : Matrix {x // A.c.cell j x = q} {x // A.c.cell j x = q} ℝ,
    V₀ = (A.c.V j ω q).submatrix Subtype.val Subtype.val := ⟨_, rfl⟩
  have hV : cellBlock ((A.cp a).cell j) q ((A.cp a).V j ω q) = E * V₀ * Eᵀ := by
    rw [resid_emb_ext heinj (cellBlock ((A.cp a).cell j) q ((A.cp a).V j ω q)) fun x y h =>
      ⟨hrange x (resid_cellBlock_supp h).1, hrange y (resid_cellBlock_supp h).2⟩, hE]
    congr 2
    ext x y
    rw [hV₀, submatrix_apply, submatrix_apply]
    change (if (A.cp a).cell j (e x) = q ∧ (A.cp a).cell j (e y) = q then _ else 0) = _
    rw [ite_eq_left ⟨hecell x, hecell y⟩, hea, hea]
    have h := hA.metp ω j a x.1 y.1 (hwin x.1 x.2) (x.2.trans y.2.symm)
    rwa [x.2] at h
  have hsymm : (A.c.Φ j ω q).IsSymm := by
    have h := hA.phi ω j x₀
    rw [hx₀] at h
    rw [h]
    exact (install_block _ _ _ hdl _ _ 0).1.1
  obtain ⟨Φ₀, hΦ₀⟩ : ∃ Φ₀ : Matrix {x // A.c.cell j x = q} {x // A.c.cell j x = q} ℝ,
    Φ₀ = (A.c.Φ j ω q).submatrix Subtype.val Subtype.val := ⟨_, rfl⟩
  have hΦ : ((1 / 2 : ℝ) • ((A.cp a).Φ j ω q + ((A.cp a).Φ j ω q)ᵀ)).submatrix e e = Φ₀ := by
    ext x y
    have h := fun x y : {x // A.c.cell j x = q} =>
      hA.phip ω j a x₀ x.1 y.1 hw (hx₀.trans x.2.symm) (hx₀.trans y.2.symm)
    simp only [hx₀] at h
    rw [hΦ₀, submatrix_apply, submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
      transpose_apply, hea, hea, h x y, h y x, hsymm.apply, smul_eq_mul]
    ring
  have hN : install V₀ Φ₀ = diagonal (fun x => f x.1) - R.submatrix Subtype.val Subtype.val := by
    have h : (install (cellBlock (A.c.cell j) q (A.c.V j ω q)) (A.c.Φ j ω q)).submatrix
        (Subtype.val : {x // A.c.cell j x = q} → Site L) Subtype.val = install V₀ Φ₀ := by
      rw [resid_cellBlock_eq, resid_install_conj _ (resid_emb_isometry Subtype.val_injective),
        ← resid_emb_compress, ← hV₀, ← hΦ₀]
      ext x y
      exact resid_emb_apply Subtype.val_injective _ x y
    rw [← h, hR]
    ext x y
    simp only [submatrix_apply, Matrix.sub_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [diagonal_apply_ne _ hxy, diagonal_apply_ne _ fun h => hxy (Subtype.ext h)]
  have hdz : diagonal z = E * diagonal (fun x : {x // A.c.cell j x = q} => f x.1) * Eᵀ := by
    have h0 : ∀ x y, diagonal z x y ≠ 0 → x = y ∧ (A.cp a).cell j x = q := by
      intro x y h
      have hxy : x = y := by
        by_contra hc
        exact h (diagonal_apply_ne _ hc)
      subst hxy
      rw [diagonal_apply_eq] at h
      exact ⟨rfl, by_contra fun hc => h (hz0 x hc)⟩
    rw [resid_emb_ext heinj (diagonal z) fun x y h =>
      ⟨hrange x (h0 x y h).2, hrange y ((h0 x y h).1 ▸ (h0 x y h).2)⟩, hE]
    congr 2
    ext x y
    rw [submatrix_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [diagonal_apply_eq, diagonal_apply_eq, hea, hz x.1 x.2]
    · rw [diagonal_apply_ne _ hxy, diagonal_apply_ne _ fun h => hxy (heinj h)]
  refine ⟨E * R.submatrix Subtype.val Subtype.val * Eᵀ, ?_, ?_, fun h => ?_⟩
  · rw [hV, resid_install_conj _ hiso, hE, ← resid_emb_compress, ← hE, hΦ, hN, hdz,
      Matrix.mul_sub, Matrix.sub_mul]
  · exact (resid_rank_conj _ _).trans (Matrix.rank_submatrix_le _ _ _)
  · rw [h]
    simp

end RankTools

section Rank

variable {L k np : ℕ} [NeZero L] [NeZero np] {Ω κ I : Type}

private lemma transfer_partition (F : Fr n) (hk : StrictMono F.k) (i : ℕ) (f : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), if F.lo j ≤ i ∧ i < F.k j then f else 0) =
      if i < F.k N then f else 0 := by
  induction N with
  | zero => simp [Fr.lo]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h : F.k N < F.k (N + 1) := hk (Nat.lt_succ_self N)
    change (if i < F.k N then f else 0) + (if F.k N ≤ i ∧ i < F.k (N + 1) then f else 0) =
      if i < F.k (N + 1) then f else 0
    by_cases h1 : i < F.k N
    · rw [ite_eq_left h1, ite_eq_right (fun h2 => by omega), ite_eq_left (by omega), add_zero]
    · rw [ite_eq_right h1, zero_add]
      exact if_congr ⟨fun h2 => h2.2, fun h2 => ⟨by omega, h2⟩⟩ rfl rfl

/-- The potential after the join `N` is the sum of the standardized endpoints of the stages. -/
private lemma transfer_endpoints (F : Fr n) (hk : StrictMono F.k)
    (hvar : ∀ j ≤ F.N, 0 < F.var j) {ι : Type} [Fintype ι] (G : Fin n → ι → ℝ) (x : ι) :
    gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf G) x =
      ∑ j ∈ Finset.range (F.N + 1), Real.sqrt (F.var j) * F.stEnd j G x := by
  have h1 : ∀ j ∈ Finset.range (F.N + 1), Real.sqrt (F.var j) * F.stEnd j G x =
      ∑ i : Fin n, if F.lo j ≤ i ∧ (i : ℕ) < F.k j then
        Real.sqrt (F.g.stepVar (1 / F.𝔪) i) * G i x else 0 := by
    intro j hj
    have h2 := Real.sqrt_pos.2 (hvar j (by have := Finset.mem_range.1 hj; omega))
    unfold Fr.stEnd
    rw [mul_div_cancel₀ _ h2.ne']
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (transfer_partition F hk i _ F.N).symm

omit [NeZero np] in
/-- The value of a host vector on the primary square at a site of the window. -/
private lemma transfer_toSq (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    (a : Tl k) (v : Site L → ℝ) {x : Site L} (hx : Host.inWindow L k (ix a) x) :
    toSq L k np a v (Host.primEmb L k np (ix a) x) = v x := by
  classical
  have h : ∃ x', Host.inWindow L k (ix a) x' ∧
      Host.primEmb L k np (ix a) x' = Host.primEmb L k np (ix a) x := ⟨x, hx, rfl⟩
  unfold toSq
  rw [dite_eq_left h]
  exact congrArg v (Host.primEmb_injOn hk hkL hnp (ix a) h.choose_spec.1 hx h.choose_spec.2)

/-- (27.12) [low:C:12], (28.11) [low:M:11] from the price: every remaining discrepancy is below
the ceiling, and the ranks add. -/
theorem rank_of_price (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k) (F : Fr n)
    {cY : ℝ} (hF : F.OK cY) (hsig : ∀ j ≤ F.N, 0 < F.sig j) {Hact pr bmax ex Yo : ℝ}
    (hact : 0 ≤ Hact) (hex : 4 * Hact ≤ ex) (hpr : 0 ≤ pr) (hYo : 0 < Yo)
    {mk : Finset (Tl k)} {la : I → Tl k} {nat : Ω → Fin n → Site L → ℝ}
    {A : Asg L k np n Ω κ I} (hA : IsAsg F Hact mk la nat A) (ω : Ω)
    (hP : Price F pr bmax ex A ω) (i : I)
    (hb : 4 * A.Bu F nat Hact mk ω (la i) + 4 * A.Fx F la ω i ≤ bmax) :
    ((A.prim Yo F ω (la i) - A.auxm Yo F ω i).rank : ℝ) ≤
      pr * (3 * A.Bu F nat Hact mk ω (la i) + 4 * A.Fx F la ω i) := by
  classical
  have h𝔟1 : 1 ≤ F.𝔟 := hF.2.1
  have hY0 : 0 < F.m.im := lt_of_lt_of_le hF.2.2.1 hF.2.2.2.1
  have hmono : StrictMono F.k := hF.2.2.2.2.1
  have hdl0 : 0 ≤ F.dl := Real.rpow_nonneg (by linarith) _
  have hvar : ∀ j ≤ F.N, 0 < F.var j := fun j hj => by
    have h := hsig j hj
    unfold Fr.sig at h
    exact Real.sqrt_pos.1 (pos_of_mul_pos_right h hY0.le)
  have hclp : ∀ j ≤ F.N, 0 ≤ F.clp j := fun j hj => by
    have h1 := hF.2.2.2.2.2.2.2 j hj
    have h2 : 0 < F.sig j ^ 2 := pow_pos (hsig j hj) 2
    have h3 := pos_of_mul_pos_right (lt_of_lt_of_le h2 h1) (Real.rpow_nonneg (by linarith) _)
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith [hF.1]) hY0.le) _) h3.le
  obtain ⟨a, ha⟩ : ∃ a, a = la i := ⟨_, rfl⟩
  rw [← ha] at hb ⊢
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Site np → κ, c = fun j => (A.cp a).cell j := ⟨_, rfl⟩
  have hcp : ∀ j, (A.cp a).cell j = c j := fun j => by rw [hc]
  have hcx : ∀ j, (A.cx i).cell j = c j := fun j => by rw [hA.cellsx j i, ← ha, hc]
  have hwtile : ∀ (b : Tl k) (x x' : Site L), InTile L k b x → InTile L k b x' →
      Host.inWindow L k (ix a) x → Host.inWindow L k (ix a) x' := fun b x x' h h' hw =>
    resid_window_tile hk _ x x' (h'.1.trans h.1.symm) (h'.2.trans h.2.symm) hw
  have htile : ∀ (j : ℕ) (x z : Site L) (b : Tl k), A.c.cell j x = A.c.cell j z →
      InTile L k b x → InTile L k b z := fun j x z b h => (hA.cells j).1 x z h b
  have htcost : ∀ (u : Site L → ℝ) (b : Tl k),
      tcost L k u b = ∑ x, if InTile L k b x then u x ^ 2 else 0 := fun u b => by
    unfold tcost
    rw [Finset.sum_filter]
  -- the costs of a cell
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Site L → ℝ, u = fun j x => ∑ b : Tl k,
    if (b ∉ mk ∧ ∃ x, InTile L k b x ∧ Host.inWindow L k (ix a) x) ∧
      Hact < tcost L k (A.dv F nat ω j) b ∧ InTile L k b x then A.dv F nat ω j x ^ 2 else 0 :=
    ⟨_, rfl⟩
  have hu0 : ∀ j x, 0 ≤ u j x := fun j x => by
    rw [hu]
    exact Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
  obtain ⟨Tq, hTq⟩ : ∃ T : ℕ → κ → ℝ, T = fun j q => ∑ x, if A.c.cell j x = q then u j x else 0 :=
    ⟨_, rfl⟩
  have hTq0 : ∀ j q, 0 ≤ Tq j q := fun j q => by
    rw [hTq]
    exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hu0]
  obtain ⟨Wq, hWq⟩ : ∃ W : ℕ → κ → ℝ, W = fun j q =>
    ∑ y, if c j y = q then A.dw F la ω i j y ^ 2 else 0 := ⟨_, rfl⟩
  have hWq0 : ∀ j q, 0 ≤ Wq j q := fun j q => by
    rw [hWq]
    exact Finset.sum_nonneg fun x _ => by split_ifs <;> positivity
  have hsumT : ∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ Finset.univ.image (c j), Tq j q ≤
      A.Bu F nat Hact mk ω a := by
    have h1 : ∀ j, ∑ q ∈ Finset.univ.image (c j), Tq j q ≤ ∑ x, u j x := by
      intro j
      rw [hTq, Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_ite_eq]
      split_ifs
      · exact le_rfl
      · exact hu0 j x
    refine (Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
    unfold Asg.Bu Asg.tc
    rw [Finset.sum_congr rfl fun j _ => (by rw [hu, Finset.sum_comm] :
      ∑ x, u j x = ∑ b : Tl k, ∑ x, if (b ∉ mk ∧ ∃ x, InTile L k b x ∧
        Host.inWindow L k (ix a) x) ∧ Hact < tcost L k (A.dv F nat ω j) b ∧ InTile L k b x
          then A.dv F nat ω j x ^ 2 else 0), Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h2 : b ∉ mk ∧ ∃ x, InTile L k b x ∧ Host.inWindow L k (ix a) x
    · rw [ite_eq_left h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h3 : Hact < tcost L k (A.dv F nat ω j) b
      · rw [ite_eq_left h3, htcost]
        exact Finset.sum_congr rfl fun x _ => if_congr
          ⟨fun h => h.2.2, fun h => ⟨h2, by rwa [← htcost], h⟩⟩ rfl rfl
      · rw [ite_eq_right h3]
        exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h => h3 h.2.1
    · rw [ite_eq_right h2]
      exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun x _ =>
        ite_eq_right fun h => h2 h.1
  have hsumW : ∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ Finset.univ.image (c j), Wq j q =
      A.Fx F la ω i := by
    unfold Asg.Fx
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hWq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ y))]
  have hTle : ∀ j ∈ Finset.range (F.N + 1), ∀ q ∈ Finset.univ.image (c j),
      Tq j q ≤ A.Bu F nat Hact mk ω a := fun j hj q hq =>
    ((Finset.single_le_sum (fun q _ => hTq0 j q) hq).trans (Finset.single_le_sum
      (f := fun j => ∑ q ∈ Finset.univ.image (c j), Tq j q)
      (fun j _ => Finset.sum_nonneg fun q _ => hTq0 j q) hj)).trans hsumT
  have hWle : ∀ j ∈ Finset.range (F.N + 1), ∀ q ∈ Finset.univ.image (c j),
      Wq j q ≤ A.Fx F la ω i := fun j hj q hq =>
    ((Finset.single_le_sum (fun q _ => hWq0 j q) hq).trans (Finset.single_le_sum
      (f := fun j => ∑ q ∈ Finset.univ.image (c j), Wq j q)
      (fun j _ => Finset.sum_nonneg fun q _ => hWq0 j q) hj)).trans_eq hsumW
  have hBu0 : 0 ≤ A.Bu F nat Hact mk ω a := (Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun q _ => hTq0 j q).trans hsumT
  have hFx0 : 0 ≤ A.Fx F la ω i := hsumW ▸ Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun q _ => hWq0 j q
  -- the difference on one cell
  obtain ⟨w, hw⟩ : ∃ w : ℕ → κ → Site np → ℝ, w = fun j q =>
    cut (c j) q fun y => F.sig j * A.dw F la ω i j y := ⟨_, rfl⟩
  obtain ⟨Bp, hBp⟩ : ∃ B : ℕ → κ → Matrix (Site np) (Site np) ℝ, B = fun j q =>
    install (cellBlock ((A.cp a).cell j) q ((A.cp a).V j ω q))
      ((1 / 2 : ℝ) • ((A.cp a).Φ j ω q + ((A.cp a).Φ j ω q)ᵀ)) := ⟨_, rfl⟩
  obtain ⟨Bx, hBx⟩ : ∃ B : ℕ → κ → Matrix (Site np) (Site np) ℝ, B = fun j q =>
    install (cellBlock ((A.cx i).cell j) q ((A.cx i).V j ω q))
      ((1 / 2 : ℝ) • ((A.cx i).Φ j ω q + ((A.cx i).Φ j ω q)ᵀ)) := ⟨_, rfl⟩
  have hcell : ∀ j ∈ Finset.range (F.N + 1), ∀ q ∈ Finset.univ.image (c j),
      ((Bp j q - Bx j q + diagonal (w j q)).rank : ℝ) ≤ pr * (3 * Tq j q + 4 * Wq j q) := by
    intro j hj q hq
    have hjN : j ≤ F.N := by have := Finset.mem_range.1 hj; omega
    have hσ := hsig j hjN
    have hσ2 : 0 < F.sig j ^ 2 := pow_pos hσ 2
    have hT0 := hTq0 j q
    have hW0 := hWq0 j q
    have hTB := hTle j hj q hq
    have hWF := hWle j hj q hq
    obtain ⟨y₀, -, hy₀⟩ := Finset.mem_image.1 hq
    have hwoff : ∀ y, c j y ≠ q → w j q y = 0 := fun y hy => by rw [hw]; exact ite_eq_right hy
    have hwcost : (∑ y, w j q y ^ 2) / F.sig j ^ 2 = Wq j q := by
      rw [div_eq_iff hσ2.ne', hWq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hw]
      change (if c j y = q then F.sig j * A.dw F la ω i j y else 0) ^ 2 = _
      split_ifs <;> ring
    obtain ⟨Vx, hVx⟩ : ∃ V, V = cellBlock ((A.cx i).cell j) q ((A.cx i).V j ω q) := ⟨_, rfl⟩
    have hPx := (hP j hjN).2 i q
    rw [← hVx] at hPx
    have hxrest : ∀ z : Site np → ℝ, (∀ y, c j y ≠ q → z y = 0) →
        ((∑ y, z y ^ 2) / F.sig j ^ 2 ≤ bmax →
          ((rest Vx (F.dl / 2) z).rank : ℝ) ≤ pr * ((∑ y, z y ^ 2) / F.sig j ^ 2)) ∧
        ((∑ y, z y ^ 2) / F.sig j ^ 2 ≤ ex → rest Vx (F.dl / 2) z = 0) := fun z hz =>
      hPx.1 (F.dl / 2) z (Or.inr rfl) fun y hy => hz y (by rwa [hcx] at hy)
    have hXsym : ((A.cx i).Φ j ω q).IsSymm := by
      have h := hA.phix ω j i y₀
      simp only [hcx, hy₀] at h
      rw [h]
      exact (install_block _ _ _ hdl0 _ _ _).2.1
    have hBxe : Bx j q = install Vx ((A.cx i).Φ j ω q) := by
      rw [hBx, hVx]
      simp only
      rw [hXsym.eq, ← two_smul ℝ ((A.cx i).Φ j ω q), smul_smul]
      norm_num
    have hΦx := hA.phix ω j i y₀
    simp only [hcx, hy₀, ← ha] at hΦx
    rw [← hcx j, ← hVx] at hΦx
    simp only [hcx] at hΦx
    have hwq : cut (c j) q (fun z => F.sig j * A.dw F la ω i j z) = w j q := by rw [hw]
    rw [hwq] at hΦx
    by_cases hsh : ∃ x, Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = y₀
    swap
    · -- a private cell
      have hpriv : ∀ x, Host.inWindow L k (ix a) x → Host.primEmb L k np (ix a) x ≠ y₀ :=
        fun x hx h => hsh ⟨x, hx, h⟩
      have hnot : ∀ x, A.c.cell j x ≠ q := fun x h =>
        (hA.cells j).2.2 a y₀ hpriv x (((hcp j ▸ hy₀ : (A.cp a).cell j y₀ = q)).trans h.symm)
      have hv0 : cut (c j) q (toSq L k np a fun z => F.sig j * A.dv F nat ω j z) = 0 := by
        funext y
        by_cases hy : c j y = q
        · have : ¬ ∃ x, Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = y := by
            rintro ⟨x, hx, rfl⟩
            refine hnot x ?_
            rw [← hy, ← hcp]
            exact ((hA.cells j).2.1 a x hx).symm
          unfold cut
          rw [ite_eq_left hy]
          unfold toSq
          exact dite_eq_right this
        · exact ite_eq_right hy
      have hBp0 : Bp j q = 0 := by
        have h := hA.phiq ω j a y₀ hpriv
        rw [hcp, hy₀] at h
        rw [hBp]
        simp only [h]
        unfold install
        simp
      have hD : Bp j q - Bx j q + diagonal (w j q) = rest Vx (F.dl / 2) (w j q) := by
        rw [hBp0, hBxe, hΦx]
        unfold auxPhi
        rw [ite_eq_right (fun h => hnot _ h.choose_spec.2.1), hv0]
        unfold rest
        simp only [Pi.zero_apply, add_zero]
        abel
      rw [hD]
      have h := (hxrest (w j q) hwoff).1 (by rw [hwcost]; linarith)
      rw [hwcost] at h
      refine h.trans (mul_le_mul_of_nonneg_left (by linarith) hpr)
    -- a shared cell
    obtain ⟨x₀, hx₀w, hx₀e⟩ := hsh
    have hx₀ : A.c.cell j x₀ = q := by
      rw [← hy₀, ← hcp, ← hx₀e]
      exact ((hA.cells j).2.1 a x₀ hx₀w).symm
    obtain ⟨b, hbt⟩ := resid_exists_tile hk x₀
    have hbig : A.big F nat Hact mk ω j x₀ ↔ b ∈ mk ∧ Hact < tcost L k (A.dv F nat ω j) b := by
      constructor
      · rintro ⟨b', hb', hbx, hlt⟩
        obtain rfl := resid_tile_unique hbt hbx
        exact ⟨hb', hlt⟩
      · exact fun h => ⟨b, h.1, hbt, h.2⟩
    have hbigx : (∃ x, Host.inWindow L k (ix a) x ∧ A.c.cell j x = q ∧
        A.big F nat Hact mk ω j x) ↔ A.big F nat Hact mk ω j x₀ := by
      constructor
      · rintro ⟨x, -, hx, b', hb', hbx, hlt⟩
        exact ⟨b', hb', htile j x x₀ b' (hx.trans hx₀.symm) hbx, hlt⟩
      · exact fun h => ⟨x₀, hx₀w, hx₀, h⟩
    have hcw : ∀ x, A.c.cell j x = q → Host.inWindow L k (ix a) x := fun x hx =>
      hwtile b x₀ x hbt (htile j x₀ x b (hx₀.trans hx.symm) hbt) hx₀w
    obtain ⟨vH, hvH⟩ : ∃ v, v = cut (A.c.cell j) q fun z => F.sig j * A.dv F nat ω j z :=
      ⟨_, rfl⟩
    obtain ⟨vS, hvS⟩ : ∃ v, v = cut (c j) q
      (toSq L k np a fun z => F.sig j * A.dv F nat ω j z) := ⟨_, rfl⟩
    rw [← hvS] at hΦx
    have hvHoff : ∀ x, A.c.cell j x ≠ q → vH x = 0 := fun x hx => by
      rw [hvH]; exact ite_eq_right hx
    have hvSoff : ∀ y, c j y ≠ q → vS y = 0 := fun y hy => by rw [hvS]; exact ite_eq_right hy
    have hcemb : ∀ x, A.c.cell j x = q → c j (Host.primEmb L k np (ix a) x) = q := fun x hx => by
      rw [← hcp]
      exact ((hA.cells j).2.1 a x (hcw x hx)).trans hx
    have hvSe : ∀ x, A.c.cell j x = q → vS (Host.primEmb L k np (ix a) x) = vH x := by
      intro x hx
      rw [hvS, hvH]
      unfold cut
      rw [ite_eq_left (hcemb x hx), ite_eq_left hx, transfer_toSq hk hkL hnp a _ (hcw x hx)]
    have hvHcost : (∑ x, vH x ^ 2) / F.sig j ^ 2 =
        ∑ x, if A.c.cell j x = q then A.dv F nat ω j x ^ 2 else 0 := by
      rw [div_eq_iff hσ2.ne', Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hvH]
      change (if A.c.cell j y = q then F.sig j * A.dv F nat ω j y else 0) ^ 2 = _
      split_ifs <;> ring
    have hvScost : ∑ y, vS y ^ 2 = ∑ x, vH x ^ 2 := by
      symm
      refine Finset.sum_bij_ne_zero (fun x _ _ => Host.primEmb L k np (ix a) x)
        (fun _ _ _ => Finset.mem_univ _) (fun x _ hx x' _ hx' h => ?_) (fun y _ hy => ?_)
        fun x _ hx => ?_
      · have h1 : A.c.cell j x = q := by_contra fun hc => hx (by rw [hvHoff x hc]; simp)
        have h2 : A.c.cell j x' = q := by_contra fun hc => hx' (by rw [hvHoff x' hc]; simp)
        exact Host.primEmb_injOn hk hkL hnp (ix a) (hcw x h1) (hcw x' h2) h
      · have h1 : c j y = q := by_contra fun hc => hy (by rw [hvSoff y hc]; simp)
        have h2 : ∃ x, Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = y := by
          by_contra h
          refine (hA.cells j).2.2 a y (fun x hx hxy => h ⟨x, hx, hxy⟩) x₀ ?_
          change (A.cp a).cell j y = _
          rw [hcp, h1, hx₀]
        obtain ⟨x, hx, rfl⟩ := h2
        have h3 : A.c.cell j x = q := by
          rw [← h1, ← hcp]
          exact ((hA.cells j).2.1 a x hx).symm
        exact ⟨x, Finset.mem_univ _, by rwa [← hvSe x h3], rfl⟩
      · have h1 : A.c.cell j x = q := by_contra fun hc => hx (by rw [hvHoff x hc]; simp)
        rw [hvSe x h1]
    obtain ⟨Cv, hCv⟩ : ∃ C, C = ∑ x, if A.c.cell j x = q then A.dv F nat ω j x ^ 2 else 0 :=
      ⟨_, rfl⟩
    rw [← hCv] at hvHcost
    have hCv0 : 0 ≤ Cv := by
      rw [← hvHcost]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hσ2.le
    have hCvb : Cv ≤ tcost L k (A.dv F nat ω j) b := by
      rw [hCv, htcost]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : A.c.cell j x = q
      · rw [ite_eq_left hx, ite_eq_left (htile j x₀ x b (hx₀.trans hx.symm) hbt)]
      · rw [ite_eq_right hx]
        split_ifs <;> positivity
    have hsum4 : (∑ y, (w j q y + vS y) ^ 2) / F.sig j ^ 2 ≤ 2 * Wq j q + 2 * Cv := by
      rw [← hwcost, ← hvHcost, ← hvScost, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hσ2.le
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y _ => by nlinarith [sq_nonneg (w j q y - vS y)]
    have hoff4 : ∀ y, c j y ≠ q → w j q y + vS y = 0 := fun y hy => by
      rw [hwoff y hy, hvSoff y hy, add_zero]
    have hΦH := hA.phi ω j x₀
    rw [hx₀, ← hvH] at hΦH
    obtain ⟨VH, hVH⟩ : ∃ V, V = cellBlock (A.c.cell j) q (A.c.V j ω q) := ⟨_, rfl⟩
    have hPH := (hP j hjN).1 q
    rw [← hVH] at hPH hΦH
    by_cases hflag : A.big F nat Hact mk ω j x₀
    · -- a marked cell above the threshold
      unfold primPhi at hΦH
      rw [ite_eq_left hflag] at hΦH
      have hcl : ∀ {ι : Type} (v : ι → ℝ) x, |clip (F.clp j) v x| ≤ F.clp j := fun v x => by
        unfold clip
        split_ifs with h1
        · exact h1
        · rw [abs_zero]
          exact hclp j hjN
      have hcl0 : ∀ {ι : Type} (v : ι → ℝ) x, v x = 0 → clip (F.clp j) v x = 0 := fun v x h => by
        unfold clip
        rw [h, ite_self]
      have h0 := hPH.2 (clip (F.clp j) vH) (fun x hx => hcl0 _ _ (hvHoff x hx)) (hcl _)
      unfold rest at h0
      have hinst : install VH (A.c.Φ j ω q) = diagonal (clip (F.clp j) vH) - 0 := by
        rw [hΦH, sub_zero]
        exact (sub_eq_zero.1 h0).symm
      obtain ⟨R', h1, -, h3⟩ := transfer_prim_block hk hkL hnp hdl0 hA ω j a hx₀ hx₀w
        (clip (F.clp j) vH) 0 (hVH ▸ hinst) (clip (F.clp j) vS)
        (fun x hx => by unfold clip; rw [hvSe x hx])
        fun y hy => hcl0 _ _ (hvSoff y (by rwa [hcp] at hy))
      have h1' : Bp j q = diagonal (clip (F.clp j) vS) := by
        rw [h3 rfl, sub_zero] at h1
        rw [hBp]
        exact h1
      have h4 := hPx.2 (clip (F.clp j) vS)
        (fun y hy => hcl0 _ _ (hvSoff y (by rwa [hcx] at hy))) (hcl _)
      unfold rest at h4
      have hD : Bp j q - Bx j q + diagonal (w j q) = rest Vx (F.dl / 2) (w j q) := by
        rw [h1', hBxe, hΦx]
        unfold auxPhi
        rw [ite_eq_left (hbigx.2 hflag)]
        have h5 : install Vx (phi Vx (F.dl / 2) (w j q) + phi Vx (F.dl / 2)
            (clip (F.clp j) vS)) = install Vx (phi Vx (F.dl / 2) (w j q)) +
            install Vx (phi Vx (F.dl / 2) (clip (F.clp j) vS)) := by
          unfold install
          rw [Matrix.mul_add, Matrix.add_mul]
        rw [h5, ← sub_eq_zero.1 h4]
        unfold rest
        abel
      rw [hD]
      have h := (hxrest (w j q) hwoff).1 (by rw [hwcost]; linarith)
      rw [hwcost] at h
      refine h.trans (mul_le_mul_of_nonneg_left (by linarith) hpr)
    · -- a cell with the signed cutoff
      unfold primPhi at hΦH
      rw [ite_eq_right hflag] at hΦH
      have hinst : install VH (A.c.Φ j ω q) = diagonal vH - rest VH F.dl vH := by
        rw [hΦH]
        unfold rest
        abel
      obtain ⟨R', h1, h2, h3⟩ := transfer_prim_block hk hkL hnp hdl0 hA ω j a hx₀ hx₀w
        vH (rest VH F.dl vH) (hVH ▸ hinst) vS hvSe
        fun y hy => hvSoff y (by rwa [hcp] at hy)
      have h1' : Bp j q = diagonal vS - R' := by
        rw [hBp]
        exact h1
      have hD : Bp j q - Bx j q + diagonal (w j q) =
          rest Vx (F.dl / 2) (fun y => w j q y + vS y) + -R' := by
        rw [h1', hBxe, hΦx]
        unfold auxPhi
        rw [ite_eq_right fun h => hflag (hbigx.1 h)]
        unfold rest
        rw [← diagonal_add]
        abel
      have hHrest := hPH.1 F.dl vH (Or.inl rfl) hvHoff
      rw [hvHcost] at hHrest
      have hXr := hxrest (fun y => w j q y + vS y) hoff4
      by_cases hbc : Hact < tcost L k (A.dv F nat ω j) b
      · -- an unmarked tile above the threshold
        have hbm : b ∉ mk := fun h => hflag (hbig.2 ⟨h, hbc⟩)
        have hTC : Tq j q = Cv := by
          rw [hTq, hCv]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : A.c.cell j x = q
          · rw [ite_eq_left hx, ite_eq_left hx, hu]
            have hbx : InTile L k b x := htile j x₀ x b (hx₀.trans hx.symm) hbt
            simp only
            rw [Finset.sum_eq_single b]
            · exact ite_eq_left ⟨⟨hbm, x₀, hbt, hx₀w⟩, hbc, hbx⟩
            · exact fun b' _ hb' => ite_eq_right fun h => hb' (resid_tile_unique h.2.2 hbx)
            · exact fun h => absurd (Finset.mem_univ b) h
          · rw [ite_eq_right hx, ite_eq_right hx]
        have r1 := hHrest.1 (by linarith)
        have r2 := hXr.1 (by linarith)
        have r3 := r2.trans (mul_le_mul_of_nonneg_left hsum4 hpr)
        have r4 : ((-R').rank : ℝ) ≤ pr * Cv :=
          le_trans (by exact_mod_cast (transfer_rank_neg R').trans h2) r1
        have r5 : ((rest Vx (F.dl / 2) (fun y => w j q y + vS y) + -R').rank : ℝ) ≤
            (rest Vx (F.dl / 2) (fun y => w j q y + vS y)).rank + (-R').rank := by
          exact_mod_cast transfer_rank_add _ _
        rw [hD, hTC]
        have r6 := mul_nonneg hpr hW0
        linarith
      · -- a tile below the threshold
        have hR0 : R' = 0 := h3 (hHrest.2 (by linarith [not_lt.1 hbc]))
        rw [hD, hR0, neg_zero, add_zero]
        rcases le_or_gt (Wq j q) Hact with hWH | hWH
        · rw [hXr.2 (by linarith [not_lt.1 hbc]), Matrix.rank_zero, Nat.cast_zero]
          positivity
        · have r3 : (∑ y, (w j q y + vS y) ^ 2) / F.sig j ^ 2 ≤ 4 * Wq j q := by
            linarith [not_lt.1 hbc]
          refine (hXr.1 (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) hpr)
  -- the difference of the matrices
  have hmat : A.prim Yo F ω a - A.auxm Yo F ω i = ((Yo / F.m.im : ℝ) : ℂ) •
      (∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ Finset.univ.image (c j),
        (Bp j q - Bx j q + diagonal (w j q))).map Complex.ofReal := by
    have hEp : ∀ j, stageCorrE' (A.cp a) j ω = ∑ q ∈ Finset.univ.image (c j), Bp j q := by
      intro j
      unfold stageCorrE'
      rw [hcp, hBp]
      exact Finset.sum_congr (by congr) fun q _ => by rw [← hcp]
    have hEx : ∀ j, stageCorrE' (A.cx i) j ω = ∑ q ∈ Finset.univ.image (c j), Bx j q := by
      intro j
      unfold stageCorrE'
      rw [hcx, hBx]
      exact Finset.sum_congr (by congr) fun q _ => by rw [← hcx]
    have hdiag : ∀ j, ∑ q ∈ Finset.univ.image (c j), diagonal (w j q) =
        diagonal fun y => F.sig j * A.dw F la ω i j y := by
      intro j
      ext x z
      rw [Matrix.sum_apply]
      by_cases hxz : x = z
      · subst hxz
        simp only [diagonal_apply_eq]
        rw [hw]
        unfold cut
        rw [Finset.sum_ite_eq]
        exact ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      · simp [diagonal_apply_ne _ hxz]
    have hsum : ∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ Finset.univ.image (c j),
        (Bp j q - Bx j q + diagonal (w j q)) =
        (∑ j ∈ Finset.range (F.N + 1), stageCorrE' (A.cp a) j ω) -
        (∑ j ∈ Finset.range (F.N + 1), stageCorrE' (A.cx i) j ω) +
        diagonal fun y => F.m.im * (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (A.Gp ω a)) y -
          gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (A.Gx ω i)) y) := by
      have h1 : (diagonal fun y => F.m.im * (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (A.Gp ω a)) y -
          gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (A.Gx ω i)) y)) =
          ∑ j ∈ Finset.range (F.N + 1), diagonal fun y => F.sig j * A.dw F la ω i j y := by
        ext x z
        rw [Matrix.sum_apply]
        by_cases hxz : x = z
        · subst hxz
          simp only [diagonal_apply_eq]
          rw [transfer_endpoints F hmono hvar, transfer_endpoints F hmono hvar,
            ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold Fr.sig Asg.dw
          rw [ha]
          ring
        · simp [diagonal_apply_ne _ hxz]
      rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hEp, hEx, hdiag]
    rw [hsum]
    ext x z
    have hY : (F.m.im : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
    unfold Asg.prim Asg.auxm refMat stageBase' stageBaseE
    simp only [Matrix.sub_apply, Matrix.smul_apply, respHam', Matrix.add_apply, map_apply,
      smul_eq_mul]
    by_cases hxz : x = z
    · subst hxz
      simp only [diagonal_apply_eq]
      push_cast
      field_simp
      ring
    · simp only [diagonal_apply_ne _ hxz]
      push_cast
      field_simp
      ring
  rw [hmat]
  have hr1 : (((Yo / F.m.im : ℝ) : ℂ) •
      (∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ Finset.univ.image (c j),
        (Bp j q - Bx j q + diagonal (w j q))).map Complex.ofReal).rank ≤
      (∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ Finset.univ.image (c j),
        (Bp j q - Bx j q + diagonal (w j q))).rank := by
    refine le_trans ?_ (transfer_rank_map _)
    generalize (∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ Finset.univ.image (c j),
        (Bp j q - Bx j q + diagonal (w j q))).map Complex.ofReal = X
    rw [show ((Yo / F.m.im : ℝ) : ℂ) • X = X * ((Yo / F.m.im : ℝ) : ℂ) • 1 by
      rw [Matrix.mul_smul, Matrix.mul_one]]
    exact Matrix.rank_mul_le_left _ _
  calc ((((Yo / F.m.im : ℝ) : ℂ) • _ : Matrix (Site np) (Site np) ℂ).rank : ℝ)
      ≤ ((∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ Finset.univ.image (c j),
        (Bp j q - Bx j q + diagonal (w j q))).rank : ℝ) := by exact_mod_cast hr1
    _ ≤ ∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ Finset.univ.image (c j),
        ((Bp j q - Bx j q + diagonal (w j q)).rank : ℝ) :=
      (transfer_rank_sum _ _).trans (Finset.sum_le_sum fun j _ => transfer_rank_sum _ _)
    _ ≤ ∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ Finset.univ.image (c j),
        pr * (3 * Tq j q + 4 * Wq j q) :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun q hq => hcell j hj q hq
    _ = pr * (3 * (∑ j ∈ Finset.range (F.N + 1), ∑ q ∈ Finset.univ.image (c j), Tq j q) +
        4 * A.Fx F la ω i) := by
      rw [← hsumW]
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hpr

end Rank

/-! ### The sources on the host -/

section Host

/-- The host matrix is measurable for the past of the last join when the blocks at the joins `j ≤
N` and the draws before the join `N` are adapted. -/
private lemma transfer_host_measurable {l : ℕ} [NeZero l] {κ : Type} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (F : Fr n) (hk : StrictMono F.k) (Yo : ℝ)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
    {G : GridSpace (Site l) n Ωs → Fin n → Site l → ℝ}
    (hΦ : ∀ j ≤ F.N, ∀ i, Measurable[gridPast (F.k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j ≤ F.N, ∀ i, Measurable[gridPast (F.k j)] fun ω => c.V j ω i)
    (hG : ∀ i : Fin n, (i : ℕ) < F.k F.N → Measurable[gridPast (F.k F.N)] fun ω => G ω i) :
    Measurable[gridPast (F.k F.N)] fun ω => refMat Yo F c ω (G ω) := by
  classical
  have hE : ∀ j ≤ F.N, Measurable[gridPast (F.k F.N)] fun ω => stageCorrE' c j ω := by
    intro j hj
    obtain ⟨c', hc'⟩ : ∃ c' : StageCorr' l (GridSpace (Site l) n Ωs) κ, c' =
        ⟨c.cell, fun j ω i => if j ≤ F.N then c.V j ω i else 0,
          fun j ω i => if j ≤ F.N then c.Φ j ω i else 0⟩ := ⟨_, rfl⟩
    have h0 : ∀ (b : ℕ → GridSpace (Site l) n Ωs → κ → Matrix (Site l) (Site l) ℝ),
        (∀ j ≤ F.N, ∀ i, Measurable[gridPast (F.k j)] fun ω => b j ω i) →
        ∀ j i, Measurable[gridPast (F.k j)] fun ω => if j ≤ F.N then b j ω i else 0 := by
      intro b hb j i
      by_cases h : j ≤ F.N
      · simp only [h, ite_true]
        exact hb j h i
      · simp only [h, ite_false]
        exact @measurable_const _ _ _ (gridPast (F.k j)) _
    have h1 : Measurable[gridPast (F.k j)] (stageCorrE' c' j) :=
      stageCorrE'_measurable F.k c' (fun j i => by rw [hc']; exact h0 c.Φ hΦ j i)
        (fun j i => by rw [hc']; exact h0 c.V hV j i) j
    have h2 : stageCorrE' c' j = stageCorrE' c j := by
      funext ω
      simp only [stageCorrE', hc', hj, ite_true]
    rw [h2] at h1
    exact h1.mono (gridPast_mono (hk.monotone hj)) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (F.k F.N)
  have hX : ∀ x, Measurable fun ω => gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf (G ω)) x := by
    intro x
    unfold gridX
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : (i : ℕ) < F.k F.N
    · simp only [h, ite_true]
      exact ((measurable_pi_apply x).comp (hG i h)).const_mul _
    · simp only [h, ite_false]
      exact measurable_const
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [host_ref_apply]
  refine ((((Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun j hj => ?_)).const_mul
    _).const_add _).add ?_ |>.sub_const _).const_mul _
  · exact (hE j (by have := Finset.mem_range.1 hj; omega)).eval_matrix
  · split_ifs
    · exact Complex.measurable_ofReal.comp (hX x)
    · exact measurable_const

/-- The numbers of the scale `Y_o` at a large mass: `Y_o` is comparable to `Y`, and `1/β_o`,
`K_o/β_o`, `Y_o` are at most `M^{100}`. -/
private lemma transfer_numbers {cY Cν δ₁ : ℝ} (hcY : 0 < cY) (hCν : 1 ≤ Cν) (hδ₁ : 0 < δ₁) :
    ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ {n : ℕ} (F : Fr n), F.OK cY → F.𝔪 ≤ M → M ≤ 2 * F.𝔪 →
    F.m.im ≤ Real.log M ^ 2 → gridTime F.g (F.k F.N) = 60 * Real.log F.𝔪 →
    ‖F.m‖ ≤ Cν * F.m.im → ∀ (Yo : ℝ) (w : ℂ), F.Near Yo w →
    0 < Yo ∧ 0 < F.Ko Yo ∧ 0 < F.bo Yo ∧ (F.bo Yo)⁻¹ ≤ M ^ 100 ∧ F.Ko Yo / F.bo Yo ≤ M ^ 100 ∧
      Yo ≤ M ^ 100 ∧ ‖w‖ ≤ Cν + 1 ∧ 1 / 2 ≤ Yo / F.m.im ∧ F.K / (Yo / F.m.im) = F.Ko Yo ∧
      (Yo / F.m.im) ^ 2 * F.bet F.N = F.bo Yo ∧ ∀ v : ℂ, ‖v - F.m / (F.m.im : ℂ)‖ ≤ 1 →
        ‖v - F.m / (F.m.im : ℂ)‖ ≤ δ₁ / 2 → ‖v / ((Yo / F.m.im : ℝ) : ℂ) - w‖ ≤ δ₁ := by
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + 2 * (Cν + 1) / cY := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    rw [hB]
    have : 0 ≤ 2 * (Cν + 1) / cY := by positivity
    linarith
  refine ⟨max 2 (max (4 / cY) (4 * B / δ₁)), lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
  intro M hM n F hF h𝔪M hM𝔪 hYlog hs hm Yo w hN
  obtain ⟨-, hYo, hw⟩ := hN
  have hM2 : 2 ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hMc : 4 / cY ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMB : 4 * B / δ₁ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  rw [div_le_iff₀ hcY] at hMc
  rw [div_le_iff₀ hδ₁] at hMB
  have h𝔪1 : 1 ≤ F.𝔪 := hF.1
  have h𝔪0 : 0 < F.𝔪 := by linarith
  have hYc : cY ≤ F.m.im := hF.2.2.2.1
  have hY0 : 0 < F.m.im := hcY.trans_le hYc
  have hpow : F.𝔪 ^ (-(10 : ℝ)) ≤ 2 / M := by
    calc F.𝔪 ^ (-(10 : ℝ)) ≤ F.𝔪 ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      _ = F.𝔪⁻¹ := Real.rpow_neg_one _
      _ ≤ (M / 2)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      _ = 2 / M := inv_div _ _
  have hd := hYo.trans hpow
  have hw' := hw.trans hpow
  have h2M : 2 / M ≤ cY / 2 := by
    rw [div_le_iff₀ hM0]
    linarith
  have h2M1 : 2 / M ≤ 1 := by
    rw [div_le_iff₀ hM0]
    linarith
  have hd' := abs_le.1 hd
  have hYo2 : cY / 2 ≤ Yo := by linarith
  have hYo0 : 0 < Yo := by linarith
  have hYh : F.m.im / 2 ≤ Yo := by linarith
  have hβe : F.bo Yo = Yo ^ 2 * (F.𝔪 ^ 61)⁻¹ := by
    unfold Fr.bo remVar
    have e : Real.exp (-(60 * Real.log F.𝔪)) = (F.𝔪 ^ 60)⁻¹ := by
      rw [Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos h𝔪0]
      congr 1
      exact_mod_cast Real.rpow_natCast F.𝔪 60
    rw [e]
    field_simp
  have hK0 : 0 < F.Ko Yo := div_pos h𝔪0 hYo0
  have hβ0 : 0 < F.bo Yo := by rw [hβe]; positivity
  have hYi : Yo⁻¹ ≤ M := by
    rw [inv_le_comm₀ hYo0 hM0]
    refine le_trans ?_ hYo2
    rw [inv_eq_one_div, div_le_iff₀ hM0]
    linarith
  have hYi0 : 0 < Yo⁻¹ := inv_pos.2 hYo0
  have hβi : (F.bo Yo)⁻¹ = F.𝔪 ^ 61 * Yo⁻¹ ^ 2 := by
    rw [hβe]
    field_simp
  have hmc : ‖F.m / (F.m.im : ℂ)‖ ≤ Cν := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY0.le, div_le_iff₀ hY0]
    exact hm
  have hr0 : 0 < Yo / F.m.im := div_pos hYo0 hY0
  refine ⟨hYo0, hK0, hβ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v hv1 hv => ?_⟩
  · rw [hβi]
    calc F.𝔪 ^ 61 * Yo⁻¹ ^ 2 ≤ M ^ 61 * M ^ 2 := by gcongr
      _ = M ^ 63 := by ring
      _ ≤ M ^ 100 := pow_le_pow_right₀ hM1 (by norm_num)
  · rw [div_eq_mul_inv, hβi, Fr.Ko, div_eq_mul_inv]
    calc F.𝔪 * Yo⁻¹ * (F.𝔪 ^ 61 * Yo⁻¹ ^ 2) = F.𝔪 ^ 62 * Yo⁻¹ ^ 3 := by ring
      _ ≤ M ^ 62 * M ^ 3 := by gcongr
      _ = M ^ 65 := by ring
      _ ≤ M ^ 100 := pow_le_pow_right₀ hM1 (by norm_num)
  · have h1 : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hM0).trans (by linarith)
    have h2 : Real.log M ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (Real.log_nonneg hM1) h1 2
    have h3 : M ^ 3 ≤ M ^ 100 := pow_le_pow_right₀ hM1 (by norm_num)
    nlinarith
  · calc ‖w‖ = ‖(w - F.m / (F.m.im : ℂ)) + F.m / (F.m.im : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  · rw [le_div_iff₀ hY0]
    linarith
  · unfold Fr.K Fr.Ko
    field_simp
  · unfold Fr.bet Fr.bo
    rw [hs]
    field_simp
  · have hrc : ((Yo / F.m.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hvn : ‖v‖ ≤ Cν + 1 := by
      calc ‖v‖ = ‖(v - F.m / (F.m.im : ℂ)) + F.m / (F.m.im : ℂ)‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have e1 : v / ((Yo / F.m.im : ℝ) : ℂ) - v = (((F.m.im - Yo) / Yo : ℝ) : ℂ) * v := by
      have hYoc : (Yo : ℂ) ≠ 0 := by exact_mod_cast hYo0.ne'
      have hYc' : (F.m.im : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
      push_cast
      field_simp
    have h1 : ‖v / ((Yo / F.m.im : ℝ) : ℂ) - v‖ ≤ 2 / M * (2 * (Cν + 1) / cY) := by
      rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hYo0,
        abs_sub_comm]
      calc |Yo - F.m.im| / Yo * ‖v‖ ≤ 2 / M / (cY / 2) * (Cν + 1) := by gcongr
        _ = _ := by field_simp
    have h2 : 2 / M * B ≤ δ₁ / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hM0]
      linarith
    calc ‖v / ((Yo / F.m.im : ℝ) : ℂ) - w‖
        = ‖(v / ((Yo / F.m.im : ℝ) : ℂ) - v) + (v - F.m / (F.m.im : ℂ)) -
            (w - F.m / (F.m.im : ℂ))‖ := by congr 1; ring
      _ ≤ 2 / M * (2 * (Cν + 1) / cY) + δ₁ / 2 + 2 / M :=
          (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 hv)) hw')
      _ = 2 / M * B + δ₁ / 2 := by rw [hB]; ring
      _ ≤ δ₁ := by linarith

/-- The passage of the sources to the host: for every member of the family with sites within a
quarter tile of its tile, a past-measurable source on the host with (27.4) on at least `dim − 2
rank(ℋ′ − ℋ)` directions. The choice of the source is a measurable selection. -/
theorem host_source (Cw Cν : ℝ) (Cb Cv : ℕ → ℝ) (hCw : 1 ≤ Cw)
    (hCν : 1 ≤ Cν) : ∃ C' δ₀ : ℝ, 1 ≤ C' ∧
    0 < δ₀ ∧
    ∀ (B₀ cY CP : ℝ), 4000 < B₀ → 0 < cY → ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
    ∀ {n : ℕ} (F : Fr n), F.OK cY → F.𝔪 ≤ M → M ≤ 2 * F.𝔪 → F.m.im ≤ Real.log M ^ 2 →
    gridTime F.g (F.k F.N) = 60 * Real.log F.𝔪 → ‖F.m‖ ≤ Cν * F.m.im →
    ∀ (L k np : ℕ) [NeZero L] [NeZero np] [NeZero k],
    k = Host.tileCount L (Host.tileTarget M B₀) → 4 ≤ k → np = 6 * Host.tileLen L k →
    (np : ℝ) ≤ M ^ (B₀ + 1) → StrictMono F.k → F.k F.N ≤ n →
    ∀ (κ I : Type) [Fintype κ] [Fintype I] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (Hact Hrej Yo δ : ℝ) (w : ℂ) (Mo : ℕ) (am ap : ℝ) (la : I → Tl k) (lev : I → ℕ)
      (W : HistProp np n) (Mt : HistProp np n) (kk : I → ℕ) (pS : ∀ i, Fin (kk i) → Site L)
      (dim : I → ℝ) (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I)
      (Aw : Set (GridSpace (Site L) n Ωs)),
    δ ≤ δ₀ → 3 ≤ Mo → F.Near Yo w →
    (∀ i s, Host.NearTile L k (ix (la i)) (Host.tileLen L k / 4) (pS i s)) →
    (∀ i, (kk i : ℝ) ≤ M) →
    AsgOut F Hact Hrej la lev W (fun i => AuxEnd F Mt δ Cw (dim i)
      fun s => Host.primEmb L k np (ix (la i)) (pS i s)) P As Aw →
    (∀ ω ∈ Aw, ∀ mk, HostWarm L k np (M ^ 100) (F.Ko Yo) (F.bo Yo) w δ CP Mo Cb Cv am ap
      ((As mk).host Yo F ω)
      ((As mk).prim Yo F ω)) →
    ∀ (mk : Finset (Tl k)) (ν : GridSpace (Site L) n Ωs → Site L → ℂ), Measurable[gridPast
      (F.k F.N)] ν →
    (∀ ω ∈ Aw, IsPositiveRoot ((As mk).host Yo F ω) 0 (F.bo Yo) (ν ω) ∧ ∀ x, ‖ν ω x - w‖ ≤ 1 / 2) →
    ∀ i, ∃ q : GridSpace (Site L) n Ωs → Src L (kk i), Measurable[gridPast (F.k F.N)] q ∧
      ∀ ω ∈ Aw, WarmEnd (Host.resp (F.Ko Yo) (F.bo Yo) ((As mk).host Yo F ω) (ν ω)) (pS i) C' Yo
        (dim i - 2 * (((As mk).prim Yo F ω (la i) - (As mk).auxm Yo F ω i).rank : ℝ)) (q ω) := by
  obtain ⟨C₁, δ₁, hC₁, hδ₁, hpair⟩ := source_transfer (2 * Cw) (max 1 (Cv 3)) (Cν + 1)
    (by linarith) (le_max_left _ _) (by linarith)
  refine ⟨68 * C₁, min (min (δ₁ / 2) 1) (1 / 16), by linarith,
    lt_min (lt_min (half_pos hδ₁) one_pos) (by norm_num), fun B₀ cY CP hB₀ hcY => ?_⟩
  obtain ⟨M₁, hM₁, hroot⟩ := Host.host_root B₀ hB₀ (1 / 2) ⟨by norm_num, le_rfl⟩
  obtain ⟨M₂, hM₂, htile⟩ := transfer_tile B₀ C₁ hB₀ hC₁
  obtain ⟨M₃, hM₃, hnum⟩ := transfer_numbers hcY hCν hδ₁
  refine ⟨max M₁ (max M₂ M₃), lt_of_lt_of_le hM₁ (le_max_left _ _), ?_⟩
  intro M hM n F hF h𝔪M hM𝔪 hYlog hs hm L k np _ _ _ hk hk4 hnp _ hmono _ κ I _ _ Ωs _ P _ Hact
    Hrej Yo δ w Mo am ap la lev W Mt kk pS dim As Aw hδ hMo hnear hpS hkk hAs hHW mk ν hν hνr i
  have hMM₁ : M₁ ≤ M := (le_max_left _ _).trans hM
  have hMM₂ : M₂ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMM₃ : M₃ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  obtain ⟨hYo0, hK0, hβ0, hβZ, hKZ, hYoZ, hwn, hr, eK, eβ, hrv⟩ :=
    hnum M hMM₃ F hF h𝔪M hM𝔪 hYlog hs hm Yo w hnear
  have hw : w.im = 1 := hnear.1
  have hY0 : 0 < F.m.im := lt_of_lt_of_le hcY hF.2.2.2.1
  have hδ1 : δ ≤ δ₁ / 2 := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ ≤ 1 := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : δ ≤ 1 / 16 := hδ.trans (min_le_right _ _)
  have hHm := transfer_host_measurable F hmono Yo (As mk).c (fun j hj => (hAs.meas mk j hj).1)
    (fun j hj => (hAs.meas mk j hj).2.1)
    (fun i hi => ((hAs.meas mk F.N le_rfl).2.2.2.2.2.2 i hi).1)
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast (F.k F.N)
  refine transfer_select_source hHm hν hAs.aw.1 (pS i) hYo0.le _ fun ω hω => ?_
  -- the auxiliary source in the units of `Y_o`
  obtain ⟨νx, hdat, hXs, hXr, hXn, q₀, hq₀⟩ := ((hAs.comp ω hω mk).2.1 i).2 rfl
  rw [hdat] at hq₀
  have hq₁ := transfer_source_scale hr hXr (by linarith) hY0.le hq₀
  have hXr' := transfer_root_scale (by linarith : 0 < Yo / F.m.im) hXr
  have hYc : (F.m.im : ℂ) ≠ 0 := by exact_mod_cast hY0.ne'
  have eX : ((Yo / F.m.im : ℝ) : ℂ) • refMat F.m.im F ((As mk).hx ω i).c () ((As mk).hx ω i).G =
      (As mk).auxm Yo F ω i := by
    unfold refMat
    rw [smul_smul]
    have e : ((Yo / F.m.im : ℝ) : ℂ) * (F.m.im : ℂ) = Yo := by
      push_cast
      field_simp
    rw [e]
    rfl
  have eY : Yo / F.m.im * F.m.im = Yo := div_mul_cancel₀ _ hY0.ne'
  rw [eK, eβ, eX, eY] at hq₁
  rw [eβ, eX] at hXr'
  have hXs' : RealSym ((As mk).auxm Yo F ω i) := by
    rw [← eX]
    refine ⟨Matrix.IsHermitian.ext fun x z => ?_, fun x z => ?_⟩
    · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, star_mul',
        hXs.1.apply x z, Complex.star_def, Complex.conj_ofReal]
    · rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, hXs.2, mul_zero]
  -- the source on the primary square
  obtain ⟨hHs, hHR, hHS, hprim, hag⟩ := hHW ω hω mk
  choose hps hpR hpS' νp hpr hpn hpg hpb hpf hpp using hprim
  have hmix := transfer_mix (hps (la i)) hK0 hβ0 (hpr (la i))
    (((hpb (la i) ∅ {3} (Finset.empty_subset _)
      (Finset.singleton_subset_iff.2 (Finset.mem_range.2 (by omega)))).2 3
        (Finset.mem_singleton_self 3)).1)
  have hc0 : ∀ x, 0 < (Host.resp (F.Ko Yo) (F.bo Yo) ((As mk).prim Yo F ω (la i))
      (νp (la i))).mass x := fun x =>
    mul_pos (div_pos hβ0 hK0) (pow_pos ((hpr (la i)).2.2 x) 2)
  obtain ⟨q₂, hq₂⟩ := hpair np (F.Ko Yo) (F.bo Yo) Yo (dim i) w ((As mk).auxm Yo F ω i)
    ((As mk).prim Yo F ω (la i)) _ (νp (la i)) (kk i)
    (fun s => Host.primEmb L k np (ix (la i)) (pS i s)) _ hK0 hβ0 hYo0 hw hwn hXs' (hps (la i))
    hXr' (hpr (la i)) (fun x => hrv _ ((hXn x).trans hδ2) ((hXn x).trans hδ1))
    (fun x => (hpn (la i) x).trans (by linarith)) (Stage.pair_mix_le hc0 hmix (le_max_right _ _))
    hq₁
  -- the root on the host
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hpn (la i) (0, 0))
  have hmin : min ((1 / 2 : ℝ) / 4) (1 / 16) = 1 / 16 := by norm_num
  obtain ⟨ν', hν', -, -, -, hclose⟩ := hroot M hMM₁ L k hk hk4 np hnp (F.bo Yo) hβ0 hβZ w hw
    ((As mk).host Yo F ω) ((As mk).prim Yo F ω) νp hHs hHR hHS
    (fun a => ⟨hps a, hpR a, hpS' a⟩) hag (fun a => ⟨hpr a, fun x => by
      rw [hmin]; exact (hpn a x).trans hδ3, fun v => (hpg a v).trans (by
        rw [hmin]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ0 hδ3 2)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩)
  obtain ⟨hr1, hr2⟩ := hνr ω hω
  have eν : ν ω = ν' := prop_asm_root_unique hHs.1 hβ0 hν' hr1
  exact htile M hMM₂ L k np hk hk4 hnp (F.Ko Yo) (F.bo Yo) Yo w hK0 hβ0 hβZ hKZ hYo0.le hYoZ hw
    ((As mk).host Yo F ω) ((As mk).prim Yo F ω (la i)) (νp (la i)) (ν ω) (la i) hHs hHR hHS
    (hps (la i)) (hpR (la i)) (hpS' (la i)) (hag (la i)) hr1 hr2
    (fun x => (hpn (la i) x).trans hδ3) (fun x hx => by rw [eν]; exact hclose (la i) x hx) (kk i)
    (pS i) (hkk i) (hpS i) _ q₂ hq₂

end Host

/-! ### Lists on the host and on a primary square -/

section ListTools

/-- A list with a site has at least one step, of size at least one. -/
private lemma transfer_list_pos {root : ℤ × ℤ} {nn h H : ℕ} {D : List (ℤ × ℤ)}
    (hD : IsListFrom root nn h H D) (hne : 0 < D.length) : 1 ≤ nn ∧ 1 ≤ h := by
  obtain ⟨σ, step, ray, sel, qs, lo, hi, -, -, -, hsel, rfl⟩ := hD
  have h1 : sel.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    subst h0
    simp [listSites] at hne
  obtain ⟨j, hj⟩ := h1
  obtain ⟨-, h2, -, h3, h4, h5, -, -⟩ := hsel j hj
  exact ⟨Fin.pos j, by omega⟩

/-- A list translates with its root. -/
private lemma transfer_list_shift {root : ℤ × ℤ} {nn h H : ℕ} {D : List (ℤ × ℤ)}
    (hD : IsListFrom root nn h H D) (c : ℤ × ℤ) :
    IsListFrom (root + c) nn h H (D.map (· + c)) := by
  obtain ⟨σ, step, ray, sel, qs, lo, hi, h1, h2, h3, h4, rfl⟩ := hD
  refine ⟨σ, step, ray, sel, qs, lo, hi, h1, h2, h3, h4, ?_⟩
  unfold listSites
  rw [List.map_flatMap]
  congr 1
  funext j
  rw [List.map_map]
  congr 1
  funext q
  simp only [Function.comp_apply]
  exact Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)

/-- Near a tile the axis map into the primary square is a translation. -/
private lemma transfer_axis {L k np : ℕ} [NeZero L] (hk : 4 ≤ k) (i : ℕ) (z : ZMod L)
    (hz : Host.tileOf L k z = i) (d : ℤ) (hd : d.natAbs ≤ Host.tileLen L k) :
    Host.axisEmb L k np i (z + d) =
      ((z.val + d - Host.tileStart L k ((i : ℤ) - 1) + ((np - Host.winLen L k i) / 2 : ℕ) : ℤ) :
        ZMod np) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨-, h1, h2⟩ := Host.tileOf_spec (L := L) hk1 z
  rw [hz] at h1 h2
  have h3 := (Host.tileStart_step (L := L) hk1 ((i : ℤ) - 1)).1
  have h4 := (Host.tileStart_step (L := L) hk1 ((i : ℤ) + 1)).1
  rw [sub_add_cancel] at h3
  rw [show (i : ℤ) + 1 + 1 = i + 2 by ring] at h4
  have h5 := (Host.winLen_bounds (L := L) hk i).2.2
  have h6 : ((z + d - (Host.tileStart L k ((i : ℤ) - 1) : ZMod L)).val : ℤ) =
      z.val + d - Host.tileStart L k ((i : ℤ) - 1) := by
    have e : z + d - (Host.tileStart L k ((i : ℤ) - 1) : ZMod L) =
        ((z.val + d - Host.tileStart L k ((i : ℤ) - 1) : ℤ) : ZMod L) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [e, ZMod.val_intCast]
    unfold Host.winLen at h5
    exact Int.emod_eq_of_lt (by omega) (by omega)
  unfold Host.axisEmb
  rw [← h6, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Nat.cast_add]

/-- The number of residues of one axis in one tile. -/
private lemma transfer_tile_axis {L k : ℕ} [NeZero L] (hk : 4 ≤ k) (i : ℕ) :
    {t : ZMod L | Host.tileOf L k t = i}.ncard ≤ Host.tileLen L k + 1 := by
  have hk1 : 1 ≤ k := by omega
  have h3 := (Host.tileStart_step (L := L) hk1 (i : ℤ)).1
  have hsub : ((fun t : ZMod L => (t.val : ℤ)) '' {t : ZMod L | Host.tileOf L k t = i}) ⊆
      (Finset.Ico (Host.tileStart L k i) (Host.tileStart L k (i + 1)) : Set ℤ) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨-, h1, h2⟩ := Host.tileOf_spec (L := L) hk1 t
    rw [show Host.tileOf L k t = i from ht] at h1 h2
    exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨h1, h2⟩)
  have hinj : Function.Injective fun t : ZMod L => (t.val : ℤ) := fun s t h =>
    ZMod.val_injective L (Nat.cast_injective h)
  rw [← Set.ncard_image_of_injective _ hinj]
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Int.card_Ico]
  omega

end ListTools

section Lists

variable {L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type} [Fintype I]
  {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A list on the host near a tile is a list on its primary square, shifted. -/
theorem list_on_square (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k) (a : Tl k)
    (root : ℤ × ℤ) (nn h H : ℕ) (D : List (ℤ × ℤ)) (hD : IsListFrom root nn h H D)
    (hs : 100 * (nn * h) ≤ Host.tileLen L k)
    (hn : ∀ s, Host.NearTile L k (ix a) (Host.tileLen L k / 4) (listSite L D s)) :
    ∃ (root' : ℤ × ℤ) (D' : List (ℤ × ℤ)), IsListFrom root' nn h H D' ∧
      ∃ e : D.length = D'.length, ∀ s,
        Host.primEmb L k np (ix a) (listSite L D s) = listSite np D' (Fin.cast e s) := by
  rcases Nat.eq_zero_or_pos D.length with h0 | h0
  · exact ⟨root, D, hD, rfl, fun s => absurd s.isLt (by omega)⟩
  obtain ⟨hnn, hh⟩ := transfer_list_pos hD h0
  have hnh : nn ≤ nn * h := Nat.le_mul_of_pos_right nn hh
  obtain ⟨z, hz1, hz2, hz⟩ := hn ⟨0, h0⟩
  obtain ⟨c, hc⟩ : ∃ c, c = D.get ⟨0, h0⟩ := ⟨_, rfl⟩
  have hsite : listSite L D ⟨0, h0⟩ = ((c.1 : ZMod L), (c.2 : ZMod L)) := by rw [hc]; rfl
  rw [hsite] at hz
  obtain ⟨d1, hd1, e1⟩ := transfer_cyc_exists (c.1 : ZMod L) z.1
  obtain ⟨d2, hd2, e2⟩ := transfer_cyc_exists (c.2 : ZMod L) z.2
  have hz1' : cyclicDist (c.1 : ZMod L) z.1 ≤ Host.tileLen L k / 4 := (le_max_left _ _).trans hz
  have hz2' : cyclicDist (c.2 : ZMod L) z.2 ≤ Host.tileLen L k / 4 := (le_max_right _ _).trans hz
  obtain ⟨s1, hs1⟩ : ∃ s : ℤ, s = z.1.val + d1 - c.1 - Host.tileStart L k (((ix a).1 : ℤ) - 1) +
    ((np - Host.winLen L k (ix a).1) / 2 : ℕ) := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s : ℤ, s = z.2.val + d2 - c.2 - Host.tileStart L k (((ix a).2 : ℤ) - 1) +
    ((np - Host.winLen L k (ix a).2) / 2 : ℕ) := ⟨_, rfl⟩
  refine ⟨root + (s1, s2), D.map (· + (s1, s2)), transfer_list_shift hD _,
    (List.length_map _).symm, fun s => ?_⟩
  have hR : listSite np (D.map (· + (s1, s2))) (Fin.cast (List.length_map _).symm s) =
      ((((D.get s).1 + s1 : ℤ) : ZMod np), (((D.get s).2 + s2 : ℤ) : ZMod np)) := by
    unfold listSite toSite
    simp
  obtain ⟨b, hb⟩ : ∃ b, b = D.get s := ⟨_, rfl⟩
  have hb1 := hD.dist_le (hb ▸ List.get_mem D s)
  have hc1 := hD.dist_le (hc ▸ List.get_mem D ⟨0, h0⟩)
  have h3 : (nn : ℤ) * (2 * h + 1) = 2 * ((nn * h : ℕ) : ℤ) + nn := by push_cast; ring
  rw [h3] at hb1 hc1
  simp only [abs_le] at hb1 hc1
  have hL : listSite L D s = ((b.1 : ZMod L), (b.2 : ZMod L)) := by rw [hb]; rfl
  rw [hR, hL, ← hb]
  have f1 : (b.1 : ZMod L) = z.1 + ((d1 + (b.1 - c.1) : ℤ) : ZMod L) := by
    push_cast
    rw [← add_assoc, ← e1]
    ring
  have f2 : (b.2 : ZMod L) = z.2 + ((d2 + (b.2 - c.2) : ℤ) : ZMod L) := by
    push_cast
    rw [← add_assoc, ← e2]
    ring
  unfold Host.primEmb
  refine Prod.ext ?_ ?_
  · change Host.axisEmb L k np (ix a).1 (b.1 : ZMod L) = _
    rw [f1, transfer_axis hk _ z.1 hz1 _ (by omega)]
    congr 1
    omega
  · change Host.axisEmb L k np (ix a).2 (b.2 : ZMod L) = _
    rw [f2, transfer_axis hk _ z.2 hz2 _ (by omega)]
    congr 1
    omega

/-- (27.3) [low:C:3], the loss on an eligible list. With `B_u ≤ U ≤ C𝔟^{−.00006}k`, `F ≤ C n_l log
M` and `n_l 𝔟^{.0013} ≤ C k` the loss `2𝔟^{.000016}(3U + 4F)` is at most `ηk`. -/
theorem list_loss (C η : ℝ) (hC : 0 < C) (hη : 0 < η) : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M 𝔟 : ℝ, M₀ ≤ M →
    0 < 𝔟 → M ≤ 2 * 𝔟 ^ (10000 : ℝ) → ∀ kk nn U Fm : ℝ, 0 ≤ nn → nn * 𝔟 ^ (0.0013 : ℝ) ≤ C * kk →
    U ≤ C * (𝔟 ^ (-(0.00006 : ℝ)) * kk) → Fm ≤ C * nn * Real.log M →
    2 * (𝔟 ^ (0.000016 : ℝ) * (3 * U + 4 * Fm)) ≤ η * kk := by
  have hhalf : Filter.Tendsto (fun M : ℝ => M / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_div_const two_pos
  have ev1 : ∀ᶠ M : ℝ in Filter.atTop, 6 * C * (M / 2) ^ (-(4.4e-9 : ℝ)) ≤ η / 2 := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4.4e-9)).comp hhalf).const_mul
      (6 * C)
    rw [mul_zero] at h
    filter_upwards [h.eventually_le_const (half_pos hη)] with M hM using hM
  have ev2 : ∀ᶠ M : ℝ in Filter.atTop,
      8 * C ^ 2 * ((M / 2) ^ (-(1.284e-7 : ℝ)) * Real.log M) ≤ η / 2 := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1.284e-7)).def
      (show 0 < η / (32 * C ^ 2) by positivity)
    filter_upwards [h1, Filter.eventually_ge_atTop 1] with M hM hM1
    have hM0 : 0 < M := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg hM1),
      Real.norm_of_nonneg (Real.rpow_nonneg hM0.le _)] at hM
    have h2 : (M / 2) ^ (-(1.284e-7 : ℝ)) ≤ 2 * M ^ (-(1.284e-7 : ℝ)) := by
      rw [Real.div_rpow hM0.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hM0.le _)
      calc (2 : ℝ) ^ (1.284e-7 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h3 : M ^ (-(1.284e-7 : ℝ)) * M ^ (1.284e-7 : ℝ) = 1 := by
      rw [← Real.rpow_add hM0, neg_add_cancel, Real.rpow_zero]
    calc 8 * C ^ 2 * ((M / 2) ^ (-(1.284e-7 : ℝ)) * Real.log M)
        ≤ 8 * C ^ 2 * ((2 * M ^ (-(1.284e-7 : ℝ))) *
            (η / (32 * C ^ 2) * M ^ (1.284e-7 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul h2 hM (Real.log_nonneg hM1) (by positivity)
      _ = η / 2 * (M ^ (-(1.284e-7 : ℝ)) * M ^ (1.284e-7 : ℝ)) := by
          field_simp
          ring
      _ = η / 2 := by rw [h3, mul_one]
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 (ev1.and ev2)
  refine ⟨max M₁ 1, le_max_right _ _, fun M 𝔟 hM h𝔟 hM𝔟 kk nn U Fm hnn hkk hU hF => ?_⟩
  obtain ⟨h1, h2⟩ := hM₁ M ((le_max_left _ _).trans hM)
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  have hlog := Real.log_nonneg hM1
  have hp : ∀ x : ℝ, 0 < 𝔟 ^ x := fun x => Real.rpow_pos_of_pos h𝔟 x
  have hkk0 : 0 ≤ kk := by
    have := (mul_nonneg hnn (hp 0.0013).le).trans hkk
    exact nonneg_of_mul_nonneg_right this hC
  have hdec : ∀ x : ℝ, 0 ≤ x → 𝔟 ^ (-(10000 * x)) ≤ (M / 2) ^ (-x) := by
    intro x hx
    have h3 : M / 2 ≤ 𝔟 ^ (10000 : ℝ) := by linarith
    have h4 := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < M / 2) h3 (neg_nonpos.2 hx)
    rw [← Real.rpow_mul h𝔟.le] at h4
    rwa [show (10000 : ℝ) * -x = -(10000 * x) by ring] at h4
  have hU' : 6 * (𝔟 ^ (0.000016 : ℝ) * U) ≤ η / 2 * kk := by
    have h3 := hdec 4.4e-9 (by norm_num)
    have h4 : 𝔟 ^ (0.000016 : ℝ) * 𝔟 ^ (-(0.00006 : ℝ)) = 𝔟 ^ (-(10000 * 4.4e-9) : ℝ) := by
      rw [← Real.rpow_add h𝔟]
      norm_num
    calc 6 * (𝔟 ^ (0.000016 : ℝ) * U)
        ≤ 6 * (𝔟 ^ (0.000016 : ℝ) * (C * (𝔟 ^ (-(0.00006 : ℝ)) * kk))) := by
          have := mul_le_mul_of_nonneg_left hU (hp 0.000016).le
          linarith
      _ = 6 * C * (𝔟 ^ (0.000016 : ℝ) * 𝔟 ^ (-(0.00006 : ℝ))) * kk := by ring
      _ ≤ 6 * C * (M / 2) ^ (-(4.4e-9 : ℝ)) * kk := by
          rw [h4]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hkk0
      _ ≤ η / 2 * kk := mul_le_mul_of_nonneg_right h1 hkk0
  have hF' : 8 * (𝔟 ^ (0.000016 : ℝ) * Fm) ≤ η / 2 * kk := by
    have h3 := hdec 1.284e-7 (by norm_num)
    have h4 : 𝔟 ^ (0.000016 : ℝ) * 𝔟 ^ (-(0.0013 : ℝ)) = 𝔟 ^ (-(10000 * 1.284e-7) : ℝ) := by
      rw [← Real.rpow_add h𝔟]
      norm_num
    have h5 : nn ≤ C * kk * 𝔟 ^ (-(0.0013 : ℝ)) := by
      rw [Real.rpow_neg h𝔟.le, ← div_eq_mul_inv, le_div_iff₀ (hp _)]
      exact hkk
    have h6 : Fm ≤ C * (C * kk * 𝔟 ^ (-(0.0013 : ℝ))) * Real.log M :=
      hF.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hC.le) hlog)
    calc 8 * (𝔟 ^ (0.000016 : ℝ) * Fm)
        ≤ 8 * (𝔟 ^ (0.000016 : ℝ) * (C * (C * kk * 𝔟 ^ (-(0.0013 : ℝ))) * Real.log M)) := by
          have := mul_le_mul_of_nonneg_left h6 (hp 0.000016).le
          linarith
      _ = 8 * C ^ 2 * ((𝔟 ^ (0.000016 : ℝ) * 𝔟 ^ (-(0.0013 : ℝ))) * Real.log M) * kk := by ring
      _ ≤ 8 * C ^ 2 * ((M / 2) ^ (-(1.284e-7 : ℝ)) * Real.log M) * kk := by
          rw [h4]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h3 hlog) (by positivity)) hkk0
      _ ≤ η / 2 * kk := mul_le_mul_of_nonneg_right h2 hkk0
  linarith

/-- A list with root in the tile `a` stays within a quarter tile of `a`. -/
theorem near_of_root (hk : 4 ≤ k) (hkL : k ≤ L) (a : Tl k) (root : ℤ × ℤ) (nn h H : ℕ)
    (D : List (ℤ × ℤ)) (hH : 1 ≤ H) (hD : IsListFrom root nn h H D)
    (hs : 100 * (nn * h) ≤ Host.tileLen L k) (ha : InTile L k a (toSite L root))
      (s : Fin D.length) :
    Host.NearTile L k (ix a) (Host.tileLen L k / 4) (listSite L D s) := by
  obtain ⟨hnn, hh⟩ := transfer_list_pos hD (Fin.pos s)
  have hnh : nn ≤ nn * h := Nat.le_mul_of_pos_right nn hh
  refine ⟨toSite L root, ha.1, ha.2, ?_⟩
  have hb1 := hD.dist_le (List.get_mem D s)
  have h3 : (nn : ℤ) * (2 * h + 1) = 2 * ((nn * h : ℕ) : ℤ) + nn := by push_cast; ring
  rw [h3] at hb1
  simp only [abs_le] at hb1
  exact max_le ((transfer_cyc_le _ _).trans (by omega)) ((transfer_cyc_le _ _).trans (by omega))

/-- The site lists of one level with root in the tile `a`. -/
def tileLists (L k : ℕ) (a : Tl k) (nn h H : ℕ) : Set (List (Site L)) :=
  {S | ∃ (root : ℤ × ℤ) (D : List (ℤ × ℤ)), IsListFrom root nn h H D ∧ InTile L k a
    (toSite L root) ∧
    S = D.map (toSite L)}

omit [NeZero k] in
/-- The number of site lists of one level with root in one tile: a tile has at most `(N_tile +
1)²` sites, and a root has at most `6(4(h+1)⁴)ⁿ` lists. -/
private lemma transfer_count (hk : 4 ≤ k) (a : Tl k) (nn h H : ℕ) :
    (tileLists L k a nn h H).Finite ∧ (tileLists L k a nn h H).ncard ≤
      (Host.tileLen L k + 1) ^ 2 * (6 * (4 * (h + 1) ^ 4) ^ nn) := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : Finset (Site L), R = Finset.univ.filter (InTile L k a) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Site L → Set (List (Site L)), T = fun r => (List.map (toSite L)) ''
    {D | IsListFrom ((r.1.val : ℤ), (r.2.val : ℤ)) nn h H D} := ⟨_, rfl⟩
  have hfin : ∀ r : ℤ × ℤ, {D | IsListFrom r nn h H D}.Finite := fun r =>
    Set.finite_of_encard_le_coe (card_listFrom_le r nn h H)
  have hTf : ∀ r, (T r).Finite := fun r => by rw [hT]; exact (hfin _).image _
  have hTc : ∀ r, (T r).ncard ≤ 6 * (4 * (h + 1) ^ 4) ^ nn := fun r => by
    rw [hT]
    refine (Set.ncard_image_le (hfin _)).trans ?_
    have h1 := card_listFrom_le ((r.1.val : ℤ), (r.2.val : ℤ)) nn h H
    rw [← (hfin _).cast_ncard_eq] at h1
    exact_mod_cast h1
  have hsub : tileLists L k a nn h H ⊆ ⋃ r ∈ R, T r := by
    rintro S ⟨root, D, hD, ha, rfl⟩
    refine Set.mem_iUnion₂.2 ⟨toSite L root, by rw [hR]; simp [ha], ?_⟩
    rw [hT]
    obtain ⟨c, hc⟩ : ∃ c : ℤ × ℤ, c = (((toSite L root).1.val : ℤ), ((toSite L root).2.val : ℤ)) -
      root := ⟨_, rfl⟩
    refine ⟨D.map (· + c), ?_, ?_⟩
    · have h1 := transfer_list_shift hD c
      rwa [show root + c = (((toSite L root).1.val : ℤ), ((toSite L root).2.val : ℤ)) by
        rw [hc]; abel] at h1
    · rw [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      have h1 : ((c.1 : ℤ) : ZMod L) = 0 := by
        rw [hc]
        simp [toSite]
      have h2 : ((c.2 : ℤ) : ZMod L) = 0 := by
        rw [hc]
        simp [toSite]
      simp [toSite, h1, h2]
  have hRc : R.card ≤ (Host.tileLen L k + 1) ^ 2 := by
    have h1 : (R : Set (Site L)) = {t : ZMod L | Host.tileOf L k t = a.1.val} ×ˢ
        {t : ZMod L | Host.tileOf L k t = a.2.val} := by
      ext x
      simp [hR, InTile]
    rw [← Set.ncard_coe_finset, h1, Set.ncard_prod, sq]
    exact Nat.mul_le_mul (transfer_tile_axis hk _) (transfer_tile_axis hk _)
  have hU : (⋃ r ∈ R, T r).Finite := R.finite_toSet.biUnion fun r _ => hTf r
  refine ⟨hU.subset hsub, (Set.ncard_le_ncard hsub hU).trans ?_⟩
  refine (Finset.set_ncard_biUnion_le R T).trans ?_
  refine (Finset.sum_le_card_nsmul R _ _ fun r _ => hTc r).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ hRc

/-- The bound `F ≤ C n_l log M` of §27.5 from the number of lists of one level with root in one
tile, at most `(2N_tile)² 6 (4(h+1)⁴)ⁿ`, and `n_l ≥ c log M`. No side of the host occurs. -/
theorem list_count (B₀ Cr cl : ℝ) (hB : 0 < B₀) (hcl : 0 < cl) : ∃ C M₀ : ℝ, 0 < C ∧
    ∀ M : ℝ, M₀ ≤ M →
    ∀ (L k np : ℕ) [NeZero L], 4 ≤ k → k ≤ L → np = 6 * Host.tileLen L k →
      (np : ℝ) ≤ M ^ (B₀ + 1) →
    ∀ (nn h H N J : ℕ) (Hrej : ℝ), cl * Real.log M ≤ nn → (h : ℝ) ≤ M ^ 2 → (J : ℝ) ≤ M →
      (N : ℝ) + 1 ≤ 61 * Real.log M → Hrej ≤ Cr * Real.log M → ∀ a : Tl k,
    (tileLists L k a nn h H).Finite ∧
    ∀ c : ℕ, c ≤ (tileLists L k a nn h H).ncard →
      8 * (Real.log c + Real.log J +
        (N + 1) * Real.log (2 * Host.costConst (1 / 2) * Real.exp Hrej)) ≤ C * nn * Real.log M := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = Real.log (2 * Host.costConst (1 / 2)) := ⟨_, rfl⟩
  have hcc : 1 ≤ 2 * Host.costConst (1 / 2) := by
    unfold Host.costConst
    have := Real.one_le_exp (x := (1 + √(2 * Real.log (1 / (1 / 2)))) ^ 2 / 4) (by positivity)
    linarith
  have hc00 : 0 ≤ c₀ := hc₀ ▸ Real.log_nonneg hcc
  refine ⟨8 * (16 + (2 * (B₀ + 1) + 1) / cl + 61 * (c₀ + |Cr|) / cl), Real.exp 1, by positivity,
    fun M hM L k np _ hk hkL hnp hnpM nn h H N J Hrej hnn hh hJ hN hHr a => ?_⟩
  have hM0 : 0 < M := (Real.exp_pos 1).trans_le hM
  have hM1 : 1 ≤ M := (Real.one_le_exp zero_le_one).trans hM
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log M := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by rw [hΛ, Real.le_log_iff_exp_le hM0]; exact hM
  rw [← hΛ] at hnn hN hHr ⊢
  obtain ⟨hf, hcard⟩ := transfer_count (L := L) hk a nn h H
  refine ⟨hf, fun c hc => ?_⟩
  have hnn0 : (0 : ℝ) < nn := (mul_pos hcl (by linarith)).trans_le hnn
  have hnn1 : (1 : ℝ) ≤ nn := by exact_mod_cast (Nat.cast_pos.1 hnn0 : 0 < nn)
  have hnΛ : 1 ≤ nn * Λ := one_le_mul_of_one_le_of_one_le hnn1 hΛ1
  have hΛn : Λ ≤ nn * Λ / cl := by
    rw [le_div_iff₀ hcl]
    nlinarith
  have hT : 1 ≤ Host.tileLen L k := Nat.div_pos hkL (by omega)
  -- the three logarithms
  have l1 : Real.log c ≤ 2 * ((B₀ + 1) * Λ) + 16 * (nn * Λ) := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    have h1 : (c : ℝ) ≤ ((Host.tileLen L k + 1 : ℕ) : ℝ) ^ 2 * (6 * (4 * ((h : ℝ) + 1) ^ 4) ^ nn) :=
      by exact_mod_cast hc.trans hcard
    have h2 : (0 : ℝ) < ((Host.tileLen L k + 1 : ℕ) : ℝ) := by positivity
    have h3 : Real.log ((Host.tileLen L k + 1 : ℕ) : ℝ) ≤ (B₀ + 1) * Λ := by
      rw [hΛ, ← Real.log_rpow hM0]
      refine Real.log_le_log h2 (le_trans ?_ hnpM)
      exact_mod_cast (by omega : Host.tileLen L k + 1 ≤ np)
    have h4 : Real.log ((h : ℝ) + 1) ≤ 3 * Λ := by
      have e : 3 * Λ = Real.log (M ^ 3) := by rw [Real.log_pow, hΛ]; norm_num
      rw [e]
      refine Real.log_le_log (by positivity) ?_
      have h5 : 2 ≤ M := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h6 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
      nlinarith
    have h5 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))
      push_cast
      linarith
    have h6 : Real.log 6 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    calc Real.log c ≤ _ := Real.log_le_log (Nat.cast_pos.2 h0) h1
      _ = 2 * Real.log ((Host.tileLen L k + 1 : ℕ) : ℝ) +
          (Real.log 6 + nn * (Real.log 4 + 4 * Real.log ((h : ℝ) + 1))) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num)
          (by positivity), Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity),
          Real.log_pow]
        norm_num
      _ ≤ 2 * ((B₀ + 1) * Λ) + (2 + nn * (2 + 4 * (3 * Λ))) := by gcongr
      _ ≤ _ := by nlinarith
  have l2 : Real.log J ≤ Λ := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      linarith
    · rw [hΛ]
      exact Real.log_le_log (Nat.cast_pos.2 h0) hJ
  have l3 : (N + 1) * Real.log (2 * Host.costConst (1 / 2) * Real.exp Hrej) ≤
      61 * (c₀ + |Cr|) * (nn * Λ / cl) := by
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp, ← hc₀]
    have h1 : c₀ + Hrej ≤ (c₀ + |Cr|) * Λ := by
      have h2 := mul_le_mul_of_nonneg_right (le_abs_self Cr) (by linarith : 0 ≤ Λ)
      nlinarith
    have hcr : 0 ≤ c₀ + |Cr| := add_nonneg hc00 (abs_nonneg _)
    have h2 : Λ * Λ ≤ nn * Λ / cl := by
      rw [le_div_iff₀ hcl]
      nlinarith
    calc ((N : ℝ) + 1) * (c₀ + Hrej) ≤ (N + 1) * ((c₀ + |Cr|) * Λ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 61 * Λ * ((c₀ + |Cr|) * Λ) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = 61 * (c₀ + |Cr|) * (Λ * Λ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have e : 8 * (16 + (2 * (B₀ + 1) + 1) / cl + 61 * (c₀ + |Cr|) / cl) * nn * Λ =
      8 * (16 * (nn * Λ) + (2 * (B₀ + 1) + 1) * (nn * Λ / cl) +
        61 * (c₀ + |Cr|) * (nn * Λ / cl)) := by
    field_simp
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hΛn (by positivity : 0 ≤ 2 * (B₀ + 1) + 1)
  linarith

end Lists

end Anderson2D.Assign
