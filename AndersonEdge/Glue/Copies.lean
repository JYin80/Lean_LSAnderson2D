module

public import AndersonEdge.Glue.Charge
public import AndersonEdge.Glue.Frame
public import AndersonEdge.Sets.RankCount
public import AndersonEdge.Sets.RankFactor
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# The residual of one cell of the host

(17.2) [eq:W2] for the cells of the shared assignment, §25.2 [sub:common-path-2]: the metric of a
host cell is the sum over the incident primary squares, which translations bring to one torus. The
displacement of a cell in units of the remaining variance is bounded by the charge of its tile.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Stage Anderson2D.CommonJump
open Anderson2D.Assign Anderson2D.PathWarm Anderson2D.Return

noncomputable section

namespace AndersonEdge

/-- The state translated by `τ`. -/
def shiftData {l : ℕ} [NeZero l] (d : RespData l) (τ : Site l) : RespData l :=
  ⟨d.m, d.β, of fun x z => d.G (x + τ) (z + τ), fun x => d.ν (x + τ)⟩

/-! ### The variance of one stage -/

/-- The first node time is zero. -/
private theorem copies_time_zero {n : ℕ} (g : GridNodes n) : gridTime g 0 = 0 := by
  have e : (⟨min 0 n, Nat.lt_succ_of_le (min_le_right 0 n)⟩ : Fin (n + 1)) = 0 :=
    Fin.ext (Nat.zero_min n)
  unfold gridTime
  rw [e]
  exact g.time_zero

/-- The step variances from the node `a` to the node `b` add up to the difference of the remaining
variances. -/
private theorem copies_sum {n : ℕ} (g : GridNodes n) (γ : ℝ) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ n) :
    (∑ i : Fin n, if a ≤ (i : ℕ) ∧ (i : ℕ) < b then g.stepVar γ i else 0) =
      remVar γ (gridTime g a) - remVar γ (gridTime g b) := by
  have h1 : ∀ i : Fin n, g.stepVar γ i =
      remVar γ (gridTime g i) - remVar γ (gridTime g ((i : ℕ) + 1)) := fun i => by
    have a1 : gridTime g i = g.time i.castSucc :=
      congrArg g.time (Fin.ext (min_eq_left i.isLt.le))
    have a2 : gridTime g ((i : ℕ) + 1) = g.time i.succ :=
      congrArg g.time (Fin.ext (min_eq_left (Nat.succ_le_of_lt i.isLt)))
    rw [a1, a2, GridNodes.stepVar]
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => if a ≤ i ∧ i < b then
    remVar γ (gridTime g i) - remVar γ (gridTime g (i + 1)) else 0), ← Finset.sum_filter]
  have e : (Finset.range n).filter (fun i => a ≤ i ∧ i < b) = Finset.Ico a b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [e, Finset.sum_Ico_eq_sum_range]
  refine (Finset.sum_range_sub' (fun i => remVar γ (gridTime g (a + i))) (b - a)).trans ?_
  simp only [Nat.add_zero, Nat.add_sub_cancel' hab]

/-- The variance of the stage `j` in units of the remaining variance `β_j` is at most
`max(e^{2L₀}, 𝔟^{10^{-10}})`. -/
private theorem copies_ratio {n : ℕ} {u γ L₀ : ℝ} {F : Fr n} (hu : 1 ≤ u)
    (hF : GlueFrame u γ L₀ F) {j : ℕ} (hj : j ≤ F.N) :
    0 < F.bet j ∧ F.sig j ^ 2 / F.bet j ≤ max (Real.exp (2 * L₀)) (F.𝔟 ^ dExp) := by
  obtain ⟨hγ, -, h𝔪⟩ := hF.var
  obtain ⟨hY1, -⟩ := hF.root
  obtain ⟨hk, hkn, hs0, -, hstage⟩ := hF.stages
  have hY0 : 0 < F.m.im := by linarith
  have h𝔟0 : 0 < F.𝔟 := by
    rw [hF.base, glueBase]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hinv : 1 / F.𝔪 = γ := by rw [h𝔪, one_div, inv_inv]
  have hkj : F.k j ≤ n := (hk.monotone hj).trans hkn
  have hlo : F.lo j ≤ F.k j := by
    cases j with
    | zero => exact Nat.zero_le _
    | succ i => exact (hk (Nat.lt_succ_self i)).le
  have hbet : F.bet j = F.m.im ^ 2 * (γ * Real.exp (-gridTime F.g (F.k j))) := by
    rw [Fr.bet, hinv, remVar]
  have hvar : F.var j = γ * Real.exp (-gridTime F.g (F.lo j)) -
      γ * Real.exp (-gridTime F.g (F.k j)) := by
    rw [Fr.var, hinv]
    exact copies_sum F.g γ hlo hkj
  have hmono : gridTime F.g (F.lo j) ≤ gridTime F.g (F.k j) :=
    F.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hlo))
  have hvar0 : 0 ≤ F.var j := by
    rw [hvar]
    have h1 := Real.exp_le_exp.2 (neg_le_neg hmono)
    have h2 := mul_le_mul_of_nonneg_left h1 hγ.le
    linarith
  have hbet0 : 0 < F.bet j := by rw [hbet]; positivity
  refine ⟨hbet0, ?_⟩
  have hdiff : F.sig j ^ 2 / F.bet j ≤
      Real.exp (gridTime F.g (F.k j) - gridTime F.g (F.lo j)) := by
    rw [div_le_iff₀ hbet0, Fr.sig, mul_pow, Real.sq_sqrt hvar0, hvar, hbet]
    have e : Real.exp (gridTime F.g (F.k j) - gridTime F.g (F.lo j)) *
        Real.exp (-gridTime F.g (F.k j)) = Real.exp (-gridTime F.g (F.lo j)) := by
      rw [← Real.exp_add]
      ring_nf
    have h1 : 0 ≤ F.m.im ^ 2 * (γ * Real.exp (-gridTime F.g (F.k j))) := by positivity
    calc F.m.im ^ 2 * (γ * Real.exp (-gridTime F.g (F.lo j)) -
          γ * Real.exp (-gridTime F.g (F.k j)))
        ≤ F.m.im ^ 2 * (γ * Real.exp (-gridTime F.g (F.lo j))) := by
          have : 0 ≤ γ * Real.exp (-gridTime F.g (F.k j)) := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Real.exp (gridTime F.g (F.k j) - gridTime F.g (F.lo j)) *
          (F.m.im ^ 2 * (γ * Real.exp (-gridTime F.g (F.k j)))) := by
          rw [← e]
          ring
  refine hdiff.trans ?_
  cases j with
  | zero =>
    refine le_max_of_le_right ?_
    have h0 : F.lo 0 = 0 := rfl
    rw [h0, copies_time_zero, sub_zero, hs0, Real.rpow_def_of_pos h𝔟0, mul_comm]
  | succ i =>
    refine le_max_of_le_left (Real.exp_le_exp.2 ?_)
    exact (hstage i (by omega)).2

/-! ### Translations -/

/-- A function of a real matrix commutes with a relabelling of the indices. -/
private theorem copies_cfc_submatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (f : ℝ → ℝ) (M : Matrix n n ℝ) :
    cfc f (M.submatrix e e) = (cfc f M).submatrix e e := by
  let φ : Matrix n n ℝ →⋆ₐ[ℝ] Matrix m m ℝ :=
    { (Matrix.reindexAlgEquiv ℝ ℝ e.symm).toAlgHom with
      map_star' := fun N => by
        ext a b
        simp [Matrix.star_apply] }
  have hφ : ∀ N, φ N = N.submatrix e e := fun N => by
    ext a b
    simp [φ, Matrix.coe_reindexAlgEquiv]
  have hc : Continuous φ := by
    have h : (φ : Matrix n n ℝ → Matrix m m ℝ) = fun N => N.submatrix e e := funext hφ
    rw [h]
    exact Continuous.matrix_submatrix continuous_id _ _
  by_cases hM : IsSelfAdjoint M
  · have h := StarAlgHom.map_cfc φ f M
      ((Matrix.finite_real_spectrum (A := M)).continuousOn f) hc hM (hM.map φ)
    rw [hφ, hφ] at h
    exact h.symm
  · have hM' : ¬ IsSelfAdjoint (M.submatrix e e) := fun h => hM <| by
      have h1 := congrArg (fun N : Matrix m m ℝ => N.submatrix e.symm e.symm) h.star_eq
      ext a b
      have h2 := congrFun (congrFun h1 a) b
      simpa [Matrix.star_apply] using h2
    rw [cfc_apply_of_not_predicate _ hM', cfc_apply_of_not_predicate _ hM]
    rfl

/-- `Z_I` reads the cells only through the set of sites of the cell. -/
private theorem copies_cellZ_congr {l : ℕ} [NeZero l] {κc : Type*} (d : RespData l)
    {cell cell' : Site l → κc} {i : κc} (h : ∀ y, cell y = i ↔ cell' y = i) :
    cellZ d cell i = cellZ d cell' i := by
  classical
  have e : ∀ X : Matrix (Site l) (Site l) ℝ, cellBlock cell i X = cellBlock cell' i X := fun X => by
    ext a b
    simp only [cellBlock, of_apply, h a, h b]
  unfold cellZ
  rw [e]

/-- `Z_I` is supported on the sites of its cell. -/
private theorem copies_cellZ_supp {l : ℕ} [NeZero l] {κc : Type*} (d : RespData l)
    (cell : Site l → κc) (i : κc) {y y' : Site l} (h : cellZ d cell i y y' ≠ 0) :
    cell y = i ∧ cell y' = i := by
  classical
  have hE : ∀ E : Matrix (Site l) (Site l) ℝ, cellBlock cell i E =
      (1 : Matrix (Site l) (Site l) ℝ).submatrix id (Subtype.val : {x // cell x = i} → Site l) *
      E.submatrix Subtype.val Subtype.val *
      ((1 : Matrix (Site l) (Site l) ℝ).submatrix id
        (Subtype.val : {x // cell x = i} → Site l))ᵀ := fun E => resid_cellBlock_eq cell i E
  unfold cellZ at h
  rw [hE, resid_cfc_conj _ (resid_emb_isometry Subtype.val_injective)
    (fun t : ℝ => t ^ (3 / 4 : ℝ)) (Real.zero_rpow (by norm_num))] at h
  refine ⟨?_, ?_⟩
  · by_contra hc
    exact h (resid_emb_zero _ (Or.inl fun a ha => hc (ha ▸ a.property)))
  · by_contra hc
    exact h (resid_emb_zero _ (Or.inr fun a ha => hc (ha ▸ a.property)))

/-! ### The charge of a tile -/

/-- The bounds used for (17.2) [eq:W2] are invariant under translations, and the block of a cell
moves with the cell. -/
theorem shift_copy {l : ℕ} [NeZero l] (d : RespData l) (τ : Site l) :
    (∀ K β CP : ℝ, RankCopy d K β CP → RankCopy (shiftData d τ) K β CP) ∧
    (∀ u C₁ : ℝ, TrSets d u C₁ → TrSets (shiftData d τ) u C₁) ∧
    ∀ (κc : Type) (cell : Site l → κc) (i : κc) (x z : Site l),
      cellZ (shiftData d τ) (fun y => cell (y + τ)) i x z = cellZ d cell i (x + τ) (z + τ) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : Site l ≃ Site l, ∀ x, e x = x + τ :=
    ⟨Equiv.addRight τ, fun x => rfl⟩
  have hm : (shiftData d τ).m = d.m := by simp only [shiftData]
  have hβ : (shiftData d τ).β = d.β := by simp only [shiftData]
  have hy : ∀ x, (shiftData d τ).y x = d.y (e x) := fun x => by
    simp only [RespData.y, shiftData, he]
  have hmass : ∀ x, (shiftData d τ).mass x = d.mass (e x) := fun x => by
    simp only [RespData.mass, RespData.h, hm, hβ, hy]
  have hC : (shiftData d τ).C = d.C.submatrix e e := by
    ext x z
    simp only [RespData.C, of_apply, submatrix_apply, hβ, hy]
    simp only [shiftData, of_apply, he]
  have hCi : (shiftData d τ).C⁻¹ = d.C⁻¹.submatrix e e := by
    rw [hC, Matrix.inv_submatrix_equiv]
  have hL : realL (shiftData d τ) = (realL d).submatrix e e := by
    ext x z
    simp only [realL, of_apply, submatrix_apply, hCi]
  have hpC : ∀ w, Anderson2D.Evol.passiveC (shiftData d τ).C w =
      (Anderson2D.Evol.passiveC d.C w).submatrix e e := fun w => by
    have h : (shiftData d τ).C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
        (1 : Matrix (Site l) (Site l) ℂ) = (d.C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
        (1 : Matrix (Site l) (Site l) ℂ)).submatrix e e := by
      ext x z
      simp [hCi, Matrix.one_apply]
    unfold Anderson2D.Evol.passiveC
    rw [h, Matrix.inv_submatrix_equiv]
  have hpN : ∀ w, Anderson2D.Evol.passiveN (shiftData d τ).C w =
      (Anderson2D.Evol.passiveN d.C w).submatrix e e := fun w => by
    ext x z
    simp [Anderson2D.Evol.passiveN, hpC, conjTranspose_apply]
  refine ⟨fun K β CP h => ?_, fun u C₁ h S w hw => ?_, fun κc cell i x z => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨by rw [hm, h1], by rw [hβ, h2], fun x => by rw [hy]; exact h3 (e x), ?_, ?_, ?_⟩
    · rw [hCi, hL, h4]
      ext x z
      simp [Matrix.one_apply, map_apply]
    · rw [hL]
      exact h5.submatrix e
    · intro w hw x
      rw [hpN, hmass]
      exact h6 w hw (e x)
  · have hr : restr S = (restr (S.map e.toEmbedding)).submatrix e e := by
      ext a b
      simp [restr, diagonal_apply, e.injective.eq_iff]
    have hg : ∀ W : Matrix (Site l) (Site l) ℂ,
        gammaC (shiftData d τ) (W.submatrix e e) = (gammaC d W).submatrix e e := fun W => by
      ext a b
      simp only [gammaC, of_apply, submatrix_apply, hm, hmass]
    have hop : ∀ M : Matrix (Site l) (Site l) ℂ,
        Anderson2D.Evol.opNorm (M.submatrix e e) = Anderson2D.Evol.opNorm M := by
      intro M
      have h1 : ∀ t, OpNormLe (M.submatrix e e) t ↔ OpNormLe M t := by
        intro t
        have key : ∀ x : Site l → ℂ,
            (∑ a, ‖(M.submatrix e e *ᵥ x) a‖ ^ 2) = ∑ b, ‖(M *ᵥ (x ∘ e.symm)) b‖ ^ 2 := by
          intro x
          rw [Matrix.submatrix_mulVec_equiv]
          exact Equiv.sum_comp e fun b => ‖(M *ᵥ (x ∘ e.symm)) b‖ ^ 2
        have key' : ∀ (e' : Site l ≃ Site l) (x : Site l → ℂ),
            (∑ a, ‖(x ∘ e') a‖ ^ 2) = ∑ b, ‖x b‖ ^ 2 :=
          fun e' x => Equiv.sum_comp e' fun a => ‖x a‖ ^ 2
        refine ⟨fun h x => ?_, fun h x => ?_⟩
        · have h2 := h (x ∘ e)
          have h3 : (x ∘ e) ∘ e.symm = x := by
            funext b
            simp
          rw [key, h3] at h2
          exact h2.trans_eq (by rw [key' e x])
        · have h2 := h (x ∘ e.symm)
          rw [key]
          exact h2.trans_eq (by rw [key' e.symm x])
      unfold Anderson2D.Evol.opNorm
      simp only [h1]
    have hset : setSemiSq (shiftData d τ) S S (Anderson2D.Evol.passiveN (shiftData d τ).C w) =
        setSemiSq d (S.map e.toEmbedding) (S.map e.toEmbedding)
          (Anderson2D.Evol.passiveN d.C w) := by
      unfold setSemiSq
      rw [hpN, hg, hr, submatrix_mul_equiv, submatrix_mul_equiv, hop]
    have hs : ∑ x ∈ S, (shiftData d τ).mass x = ∑ y ∈ S.map e.toEmbedding, d.mass y := by
      rw [Finset.sum_map]
      simp only [hmass, Equiv.coe_toEmbedding]
    rw [hset, hs]
    exact h (S.map e.toEmbedding) w hw
  · have hD : dpow 0.98 (realL (shiftData d τ)) = (dpow 0.98 (realL d)).submatrix e e := by
      unfold dpow
      rw [hL]
      exact copies_cfc_submatrix e _ _
    have hB : cellBlock (fun y => cell (y + τ)) i ((dpow 0.98 (realL d)).submatrix e e) =
        (cellBlock cell i (dpow 0.98 (realL d))).submatrix e e := by
      ext a b
      simp only [cellBlock, of_apply, submatrix_apply, he]
    unfold cellZ
    rw [hD, hB, copies_cfc_submatrix, submatrix_apply, he, he]

/-- One axis of the maps of two incident primary squares: they differ by a fixed translation on the
tile `i₀`. -/
private theorem copies_axis {L k np : ℕ} [NeZero L] [NeZero np] (hk : 4 ≤ k) (i i₀ : ℕ)
    (t₀ : ZMod L) (h₀ : Host.tileOf L k t₀ = i₀)
    (h : (t₀ - (Host.tileStart L k ((i : ℤ) - 1) : ZMod L)).val < Host.winLen L k i) :
    ∃ τ : ZMod np, ∀ t : ZMod L, Host.tileOf L k t = i₀ →
      Host.axisEmb L k np i t = Host.axisEmb L k np i₀ t + τ := by
  have hk0 : 0 < k := by omega
  obtain ⟨m, hm1, hm2⟩ := resid_axis hk i t₀ h
  rw [h₀] at hm1 hm2
  refine ⟨((m * L + Host.tileStart L k ((i₀ : ℤ) - 1) - Host.tileStart L k ((i : ℤ) - 1) : ℤ) :
      ZMod np) + (((np - Host.winLen L k i) / 2 : ℕ) : ZMod np) -
      (((np - Host.winLen L k i₀) / 2 : ℕ) : ZMod np), fun t ht => ?_⟩
  obtain ⟨-, ht1, ht2⟩ := Host.tileOf_spec (L := L) (k := k) (by omega) t
  rw [ht] at ht1 ht2
  have hval : ∀ (s v : ℤ), 0 ≤ v → v < (L : ℤ) → (v : ZMod L) = t - (s : ZMod L) →
      ((t - (s : ZMod L)).val : ℤ) = v := fun s v hv0 hvL he => by
    rw [← he, ZMod.val_intCast, Int.emod_eq_of_lt hv0 hvL]
  have hwin : ∀ i' : ℕ, (Host.winLen L k i' : ℤ) ≤ L := fun i' => by
    exact_mod_cast le_trans (Nat.le_add_right _ _) (Host.winLen_bounds (L := L) hk i').2.2
  have hw := resid_winLen (L := L) hk0 i
  have hw₀ := resid_winLen (L := L) hk0 i₀
  have e1 : Host.tileStart L k ((i : ℤ) - 1) ≤ t.val + m * L := by
    have h2 := resid_tileStart_mono (L := L) hk0 (show (i : ℤ) - 1 ≤ i₀ + m * k by omega)
    rw [resid_tileStart_add hk0] at h2
    linarith
  have e2 : (t.val : ℤ) + m * L < Host.tileStart L k ((i : ℤ) + 2) := by
    have h2 := resid_tileStart_mono (L := L) hk0
      (show (i₀ : ℤ) + 1 + m * k ≤ i + 2 by omega)
    rw [resid_tileStart_add hk0] at h2
    linarith
  have e3 : Host.tileStart L k ((i₀ : ℤ) - 1) ≤ t.val :=
    le_trans (resid_tileStart_mono (L := L) hk0 (by omega)) ht1
  have e4 : (t.val : ℤ) < Host.tileStart L k ((i₀ : ℤ) + 2) :=
    lt_of_lt_of_le ht2 (resid_tileStart_mono (L := L) hk0 (by omega))
  have hv : (((t - (Host.tileStart L k ((i : ℤ) - 1) : ZMod L)).val : ℕ) : ℤ) =
      t.val + m * L - Host.tileStart L k ((i : ℤ) - 1) := by
    refine hval _ _ (by omega) (lt_of_lt_of_le (by omega) (hwin i)) ?_
    push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
  have hv₀ : (((t - (Host.tileStart L k ((i₀ : ℤ) - 1) : ZMod L)).val : ℕ) : ℤ) =
      t.val - Host.tileStart L k ((i₀ : ℤ) - 1) := by
    refine hval _ _ (by omega) (lt_of_lt_of_le (by omega) (hwin i₀)) ?_
    push_cast
    rw [ZMod.natCast_zmod_val]
  have c : ∀ v : ℕ, (v : ZMod np) = ((v : ℤ) : ZMod np) := fun v => (Int.cast_natCast v).symm
  unfold Host.axisEmb
  rw [Nat.cast_add, Nat.cast_add, c (t - (Host.tileStart L k ((i : ℤ) - 1) : ZMod L)).val,
    c (t - (Host.tileStart L k ((i₀ : ℤ) - 1) : ZMod L)).val, hv, hv₀]
  push_cast
  ring

/-- On a shared tile the maps into two incident primary squares differ by a translation, §25.2
[sub:common-path-2]. -/
theorem emb_shift {L k np : ℕ} [NeZero L] [NeZero np] (hk : 4 ≤ k) (hkL : 2 * k ≤ L)
    (hnp : np = 6 * Host.tileLen L k) (a a₀ : Tl k)
    (h : ∃ x, InTile L k a₀ x ∧ Host.inWindow L k (ix a) x) :
    ∃ τ : Site np, ∀ x, InTile L k a₀ x → Host.inWindow L k (ix a) x ∧
      Host.primEmb L k np (ix a) x = Host.primEmb L k np (ix a₀) x + τ := by
  have _ := hkL
  have _ := hnp
  obtain ⟨x₀, h0, hw⟩ := h
  obtain ⟨τ₁, h1⟩ := copies_axis (np := np) hk a.1.val a₀.1.val x₀.1 h0.1 hw.1
  obtain ⟨τ₂, h2⟩ := copies_axis (np := np) hk a.2.val a₀.2.val x₀.2 h0.2 hw.2
  refine ⟨(τ₁, τ₂), fun x hx => ⟨resid_window_tile hk (ix a) x₀ x (hx.1.trans h0.1.symm)
    (hx.2.trans h0.2.symm) hw, ?_⟩⟩
  simp only [Host.primEmb, ix, h1 x.1 hx.1, h2 x.2 hx.2, Prod.mk_add_mk]

variable {L k np n : ℕ} [NeZero L] [NeZero np] {Ωs : Fin (n + 1) → Type}
  [∀ i, MeasurableSpace (Ωs i)] {κ : Type}

/-- The primary squares of a completed assignment meet the hypotheses of (17.2) [eq:W2] at every
join: the normalized field, the passive diagonal and the restricted squares, with the size `u/Y`. -/
def CopiesOk (u γ CP C₁ : ℝ) (F : Fr n) (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty)
    (ω : GridSpace (Site L) n Ωs) : Prop :=
  ∀ (a : Tl k), ∀ j ≤ F.N, RankCopy (edgePre u γ F (A.hp ω a) j) (u / F.m.im) (F.bet j) CP ∧
    TrSets (edgePre u γ F (A.hp ω a) j) u C₁

/-- The same for a finite family `hs a s` of states of the primary squares, for the base `Ξ` of the
restricted squares, §32.3 [sub:admission-4]. -/
def StatesOk {σ : Type} (u γ Ξ CP C₁ : ℝ) (F : Fr n) (hs : Tl k → σ → Hist np n κ) : Prop :=
  ∀ (a : Tl k) (s : σ), ∀ j ≤ F.N, RankCopy (edgePre u γ F (hs a s) j) (u / F.m.im) (F.bet j) CP ∧
    TrSets (edgePre u γ F (hs a s) j) Ξ C₁

/-- The metric of §25.2 [sub:common-path-2] and §32.3 [sub:admission-4] at the point `ω`: the
squares agree with the host, and the metric of a host cell sums the copies of a finite family `hs a
s` of states of the incident primary squares. -/
structure SumMet {σ : Type} [Fintype σ] (F : Fr n)
    (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty) (hs : Tl k → σ → Hist np n κ)
    (ω : GridSpace (Site L) n Ωs) : Prop where
  /-- The agreement on the windows. -/
  win : WinAsg A
  /-- All states of a square have its cells. -/
  cell : ∀ a s j, (hs a s).c.cell j = (A.cp a).cell j
  /-- The metric of a host cell sums the copies of all states of all incident squares. -/
  met : ∀ j x z, A.c.cell j x = A.c.cell j z →
    A.c.V j ω (A.c.cell j x) x z = ∑ p : Tl k × σ, open Classical in
      if Host.inWindow L k (ix p.1) x then
        ownV ((hs p.1 p.2).pre F j) ((A.cp p.1).cell j) (A.c.cell j x)
          (Host.primEmb L k np (ix p.1) x) (Host.primEmb L k np (ix p.1) z) else 0

/-- One mask `mk` read at the point `ω`, §32.3 [sub:admission-4]: an unmarked tile has the spectral
cut of (17.1) [eq:W1] at `t_c`, and on a marked tile the residual is a real diagonal. §25 has the
empty mask and one state for each square. -/
structure MaskRule {σ : Type} [Fintype σ] (F : Fr n)
    (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty) (mk : Finset (Tl k))
    (hs : Tl k → σ → Hist np n κ) (ω : GridSpace (Site L) n Ωs) : Prop where
  /-- The agreement on the windows and the metric. -/
  sum : SumMet F A hs ω
  /-- The blocks are symmetric. -/
  symm : ∀ j x, (A.c.Φ j ω (A.c.cell j x)).IsSymm
  /-- The spectral cut on an unmarked tile. -/
  free : ∀ j ≤ F.N, ∀ a ∉ mk, ∀ x, InTile L k a x → A.c.Φ j ω (A.c.cell j x) =
    phi (cellBlock (A.c.cell j) (A.c.cell j x) (A.c.V j ω (A.c.cell j x))) F.dl
      (cut (A.c.cell j) (A.c.cell j x) fun z => F.sig j * A.dv F natD ω j z)
  /-- The residual on a marked tile is a real diagonal. -/
  marked : ∀ j ≤ F.N, ∀ a ∈ mk, ∀ x, InTile L k a x → (A.res F natD ω j (A.c.cell j x)).IsDiag

/-! ### The empty mask -/

/-- A function of a real matrix is symmetric. -/
private theorem copies_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (M : Matrix ι ι ℝ) : (cfc f M).IsSymm := by
  have h : IsSelfAdjoint (cfc f M) := cfc_predicate f M
  unfold Matrix.IsSymm
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact h.star_eq

/-- The assignment of §25.2 [sub:common-path-2] is the empty mask with one state for each square. -/
theorem maskRule_empty {F : Fr n} {A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty}
    (hA : IsAsg F 0 ∅ Empty.elim natD A) (ω : GridSpace (Site L) n Ωs) :
    MaskRule F A ∅ (fun a (_ : Unit) => A.hp ω a) ω := by
  classical
  have hfree : ∀ j x, A.c.Φ j ω (A.c.cell j x) =
      phi (cellBlock (A.c.cell j) (A.c.cell j x) (A.c.V j ω (A.c.cell j x))) F.dl
        (cut (A.c.cell j) (A.c.cell j x) fun z => F.sig j * A.dv F natD ω j z) := fun j x => by
    have hb : ¬ A.big F natD 0 ∅ ω j x := fun ⟨a, ha, _⟩ => Finset.notMem_empty a ha
    rw [hA.phi ω j x]
    unfold primPhi
    exact ite_eq_right hb
  refine ⟨⟨isAsg_win hA, fun a _ j => by simp only [Asg.hp, frz], fun j x z hxz => ?_⟩,
    fun j x => ?_, fun j _ a _ x _ => hfree j x, fun _ _ a ha => absurd ha (Finset.notMem_empty a)⟩
  · rw [hA.met ω j x z hxz]
    symm
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun a _ => ?_)
    exact Fintype.sum_unique _
  · rw [hfree]
    exact copies_symm _ _

/-! ### The host cell in the primary square -/

omit [NeZero L] [NeZero np] in
/-- A site of a primary square in the cell of a host site `x₀` is the image of a site of the same
host cell. -/
private theorem copies_site {cH : Site L → κ} {cP : Tl k → Site np → κ}
    (hc : CellMatch L k np cH cP) (x₀ : Site L) (a : Tl k) (y : Site np) (h : cP a y = cH x₀) :
    ∃ w, Host.inWindow L k (ix a) w ∧ Host.primEmb L k np (ix a) w = y ∧ cH w = cH x₀ := by
  by_contra h'
  refine hc.2.2 a y (fun w hw he => h' ⟨w, hw, he, ?_⟩) x₀ h
  rw [← h, ← he]
  exact (hc.2.1 a w hw).symm

/-- The states of the edge differ from those of a history only in the size. -/
private theorem copies_edge {u γ : ℝ} {F : Fr n} (h𝔪 : F.𝔪 = γ⁻¹) (h : Hist np n κ) (j : ℕ) :
    edgePre u γ F h j =
      ⟨u / F.m.im, (h.pre F j).β, (h.pre F j).G, (h.pre F j).ν⟩ := by
  have e : glueFr F.E γ F.𝔟 F.aρ F.m F.g F.N F.k = F := by
    cases F
    subst h𝔪
    simp only [glueFr]
  have h1 := (hist_edge F.E u γ F.𝔟 F.aρ F.m F.g F.N F.k h).1 j
  rwa [e] at h1

/-- The variance of the state of a history before the join `j` is `β_j`. -/
private theorem copies_beta (F : Fr n) (H : Hist np n κ) (j : ℕ) : (H.pre F j).β = F.bet j := by
  simp only [Hist.pre, Anderson2D.Stage.stagePre', Anderson2D.Stage.stagePreE,
    Anderson2D.Stage.stagePreOfE, Anderson2D.Stage.baseData, Fr.bet]

/-- The metric of a host cell in the tile `a₀`, carried to the primary square of `a₀`, is the common
metric of the translated copies of all states of at most nine squares, §25.2 [sub:common-path-2] and
§32.3 [sub:admission-4]. The translations do not depend on the state. -/
theorem host_metric (hk : 4 ≤ k) (hkL : 2 * k ≤ L) (hnp : np = 6 * Host.tileLen L k) {u γ : ℝ}
    {F : Fr n} (hγ : 0 < γ ∧ F.𝔪 = γ⁻¹) {A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty}
    {σ : Type} [Fintype σ] {hs : Tl k → σ → Hist np n κ}
    {ω : GridSpace (Site L) n Ωs} (hA : SumMet F A hs ω) (j : ℕ) (a₀ : Tl k)
    (x₀ : Site L) (h₀ : InTile L k a₀ x₀) :
    ∃ (inc : Finset (Tl k)) (τ : Tl k → Site np), a₀ ∈ inc ∧ inc.card ≤ 9 ∧
      ∀ x z, A.c.cell j x = A.c.cell j x₀ → A.c.cell j z = A.c.cell j x₀ →
        A.c.V j ω (A.c.cell j x₀) x z =
          copyMetric (fun p : inc × σ => shiftData (edgePre u γ F (hs p.1.1 p.2) j) (τ p.1.1))
            ((A.cp a₀).cell j) (A.c.cell j x₀) (F.bet j) (Host.primEmb L k np (ix a₀) x)
            (Host.primEmb L k np (ix a₀) z) := by
  classical
  have hc := hA.win.cells j
  have hτ : ∀ a : Tl k, ∃ τ : Site np, Host.inWindow L k (ix a) x₀ → ∀ x, InTile L k a₀ x →
      Host.inWindow L k (ix a) x ∧
      Host.primEmb L k np (ix a) x = Host.primEmb L k np (ix a₀) x + τ := fun a => by
    by_cases h : Host.inWindow L k (ix a) x₀
    · obtain ⟨τ, hτ⟩ := emb_shift hk hkL hnp a a₀ ⟨x₀, h₀, h⟩
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose τ hτ using hτ
  have hcard : (Finset.univ.filter fun a : Tl k => Host.inWindow L k (ix a) x₀).card ≤ 9 := by
    convert resid_card_windows hk x₀
  refine ⟨Finset.univ.filter fun a => Host.inWindow L k (ix a) x₀, τ,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, resid_window_self hk h₀⟩, hcard, ?_⟩
  intro x z hx hz
  have htile : ∀ w, A.c.cell j w = A.c.cell j x₀ → InTile L k a₀ w :=
    fun w hw => hc.1 x₀ w hw.symm a₀ h₀
  have hwin : ∀ a : Tl k, Host.inWindow L k (ix a) x ↔ Host.inWindow L k (ix a) x₀ := fun a =>
    ⟨resid_window_tile hk (ix a) x x₀ (h₀.1.trans (htile x hx).1.symm)
      (h₀.2.trans (htile x hx).2.symm),
    resid_window_tile hk (ix a) x₀ x ((htile x hx).1.trans h₀.1.symm)
      ((htile x hx).2.trans h₀.2.symm)⟩
  have hmet := hA.met j x z (hx.trans hz.symm)
  rw [hx] at hmet
  rw [hmet]
  symm
  have hterm : ∀ a : Tl k, Host.inWindow L k (ix a) x₀ → ∀ s : σ,
      cellZ (shiftData (edgePre u γ F (hs a s) j) (τ a)) ((A.cp a₀).cell j) (A.c.cell j x₀)
        (Host.primEmb L k np (ix a₀) x) (Host.primEmb L k np (ix a₀) z) /
        (Real.sqrt (F.bet j * (shiftData (edgePre u γ F (hs a s) j) (τ a)).y
            (Host.primEmb L k np (ix a₀) x)) *
          Real.sqrt (F.bet j * (shiftData (edgePre u γ F (hs a s) j) (τ a)).y
            (Host.primEmb L k np (ix a₀) z))) =
      ownV ((hs a s).pre F j) ((A.cp a).cell j) (A.c.cell j x₀)
        (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) := by
    intro a ha s
    have hX := (hτ a ha x (htile x hx)).2
    have hZ := (hτ a ha z (htile z hz)).2
    have hind : ∀ y, (A.cp a₀).cell j y = A.c.cell j x₀ ↔
        (A.cp a).cell j (y + τ a) = A.c.cell j x₀ := by
      intro y
      constructor
      · intro h
        obtain ⟨w, -, rfl, hwq⟩ := copies_site hc x₀ a₀ y h
        have ht := htile w hwq
        rw [← (hτ a ha w ht).2]
        exact (hc.2.1 a w (hτ a ha w ht).1).trans hwq
      · intro h
        obtain ⟨w, -, hwe, hwq⟩ := copies_site hc x₀ a (y + τ a) h
        have ht := htile w hwq
        have hy : y = Host.primEmb L k np (ix a₀) w :=
          add_right_cancel (hwe.symm.trans (hτ a ha w ht).2)
        rw [hy]
        exact (hc.2.1 a₀ w (resid_window_self hk ht)).trans hwq
    have he := copies_edge (u := u) hγ.2 (hs a s) j
    have hcz : ∀ (cell : Site np → κ) (i : κ), cellZ (edgePre u γ F (hs a s) j) cell i =
        cellZ ((hs a s).pre F j) cell i := fun cell i => by
      have hC : (edgePre u γ F (hs a s) j).C = ((hs a s).pre F j).C := by
        rw [he]
        ext a b
        simp only [RespData.C, RespData.y, of_apply]
      have hL : realL (edgePre u γ F (hs a s) j) = realL ((hs a s).pre F j) := by
        unfold realL
        rw [hC]
      unfold cellZ
      rw [hL]
    have hy : ∀ t, (shiftData (edgePre u γ F (hs a s) j) (τ a)).y t =
        ((hs a s).pre F j).y (t + τ a) := fun t => by
      simp only [he, shiftData, RespData.y]
    rw [copies_cellZ_congr (shiftData (edgePre u γ F (hs a s) j) (τ a)) hind,
      (shift_copy (edgePre u γ F (hs a s) j) (τ a)).2.2 κ ((A.cp a).cell j) (A.c.cell j x₀),
      hcz, hy, hy, ← hX, ← hZ, ← copies_beta F (hs a s) j]
    simp only [ownV, cellMetric, of_apply, Finset.univ_unique, Finset.sum_singleton]
  have hsum : ∀ a : Tl k, ∀ s : σ, (if Host.inWindow L k (ix a) x then
      ownV ((hs a s).pre F j) ((A.cp a).cell j) (A.c.cell j x₀)
        (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) else 0) =
      if a ∈ Finset.univ.filter (fun a => Host.inWindow L k (ix a) x₀) then
        ownV ((hs a s).pre F j) ((A.cp a).cell j) (A.c.cell j x₀)
          (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) else 0 := fun a s => by
    simp only [hwin a, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [copyMetric, cellMetric, of_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [hsum]
  have hirr : ∀ a : Tl k, (∑ s : σ,
      if a ∈ Finset.univ.filter (fun a => Host.inWindow L k (ix a) x₀) then
        ownV ((hs a s).pre F j) ((A.cp a).cell j) (A.c.cell j x₀)
          (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) else 0) =
      if a ∈ Finset.univ.filter (fun a => Host.inWindow L k (ix a) x₀) then
        ∑ s : σ, ownV ((hs a s).pre F j) ((A.cp a).cell j) (A.c.cell j x₀)
          (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) else 0 := fun a => by
    split_ifs <;> simp
  simp only [hirr]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort
    (Finset.univ.filter fun a => Host.inWindow L k (ix a) x₀)
    (fun a => ∑ s : σ, ownV ((hs a s).pre F j) ((A.cp a).cell j) (A.c.cell j x₀)
      (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
  exact hterm a.val (Finset.mem_filter.1 a.property).2 s

/-! ### The rank of the remainder -/

/-- A matrix of rank zero is zero. -/
private theorem copies_rank_zero {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ}
    (h : M.rank = 0) : M = 0 := by
  classical
  have := Fintype.ofFinite ι
  rw [← finrank_range_mulVecLin] at h
  have h1 : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h
  rw [LinearMap.range_eq_bot] at h1
  ext i j
  have h2 := congrFun (LinearMap.congr_fun h1 (Pi.single j 1)) i
  simpa using h2

/-- The rank of `T_I` of §18.4 [sec:compressions] is at most the number of eigenvalues of
`S = V^{1/2}[g]V^{1/2}` outside `[−δ, δ]`. -/
private theorem copies_eigs {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ}
    (hV : V.PosSemidef) {g : ι → ℝ}
    (hker : ∀ w : ι → ℝ, V *ᵥ w = 0 → ∀ x, g x ≠ 0 → w x = 0) {δ : ℝ} (hδ : 0 < δ)
    (hS : (scaled V g).IsHermitian) :
    (rest V δ g).rank ≤ Fintype.card {k // δ < |hS.eigenvalues k|} := by
  obtain ⟨-, r, U₀, lam, ⟨hU, hSU, hlam⟩, hrest⟩ := (rankFactor_split hV hker hδ)
  have hrank : (rest V δ g).rank ≤ r := by
    rw [hrest, install]
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans ?_)
    exact (rank_le_card_width U₀).trans_eq (Fintype.card_fin r)
  refine hrank.trans ?_
  set Q : Matrix ι ι ℝ := (hS.eigenvectorUnitary : Matrix ι ι ℝ) with hQ
  have hQ1 : Q * Qᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hS.eigenvectorUnitary
    rwa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hQS : Qᵀ * scaled V g = diagonal hS.eigenvalues * Qᵀ := by
    have h := hS.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    simp only [Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    have h2 : Qᵀ * scaled V g * Q = diagonal hS.eigenvalues := by
      rw [hQ]
      simpa using h
    rw [← h2, Matrix.mul_assoc _ Q, hQ1, Matrix.mul_one]
  set X : Matrix ι (Fin r) ℝ := Qᵀ * U₀ with hX
  have hXX : Xᵀ * X = 1 := by
    rw [hX, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Q,
      hQ1, Matrix.one_mul, hU]
  have hcomm : diagonal hS.eigenvalues * X = X * diagonal lam := by
    rw [hX, ← Matrix.mul_assoc, ← hQS, Matrix.mul_assoc, hSU, Matrix.mul_assoc]
  have hsupp : ∀ i, ¬ δ < |hS.eigenvalues i| → ∀ c, X i c = 0 := by
    intro i hi c
    have h := congrFun (congrFun hcomm i) c
    rw [diagonal_mul, mul_diagonal] at h
    by_contra h0
    have h1 : hS.eigenvalues i = lam c := mul_right_cancel₀ h0 (h.trans (mul_comm _ _))
    exact hi (h1 ▸ hlam c)
  obtain ⟨E, hE⟩ : ∃ E : Matrix ι {k // δ < |hS.eigenvalues k|} ℝ,
      E = (1 : Matrix ι ι ℝ).submatrix id Subtype.val := ⟨_, rfl⟩
  have hXE : X = E * X.submatrix Subtype.val id := by
    ext i c
    rw [Matrix.mul_apply]
    by_cases hi : δ < |hS.eigenvalues i|
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : {k // δ < |hS.eigenvalues k|})]
      · simp [hE, Matrix.one_apply]
      · intro b _ hb
        have : i ≠ b.val := fun h => hb (Subtype.ext h.symm)
        simp [hE, this]
      · simp
    · rw [hsupp i hi c]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      have : i ≠ b.val := fun h => hi (h ▸ b.property)
      simp [hE, this]
  have h1 : (1 : Matrix (Fin r) (Fin r) ℝ).rank ≤
      Fintype.card {k // δ < |hS.eigenvalues k|} := by
    rw [← hXX, hXE]
    refine (rank_mul_le_right _ _).trans ?_
    refine (rank_mul_le_right _ _).trans ?_
    exact rank_le_card_height _
  rwa [rank_one, Fintype.card_fin] at h1

/-- The remainder `T_I` of the spectral rule is symmetric. -/
private theorem copies_rest_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ) (δ : ℝ)
    (g : ι → ℝ) : (rest V δ g).IsSymm := by
  have hW := copies_symm (fun t : ℝ => (Real.sqrt t)⁻¹) V
  have hP : (phi V δ g).IsSymm := copies_symm _ _
  unfold rest install
  refine (isSymm_diagonal g).sub ?_
  unfold Matrix.IsSymm
  rw [transpose_mul, transpose_mul, hW.eq, hP.eq, Matrix.mul_assoc]

/-- (17.2) [eq:W2] and (32.2) [eq:L7] on a host cell in an unmarked tile, for its residual `𝒯_I` at
the join `j`, at most `m₀` states for each square, and the cost `b` of the cell. The residual is
symmetric and supported on the cell, and it vanishes for `b ≤ u^{.00014}`. Its rank is at most
`u^{−.00018}b` for `b ≤ u^{.99}`; for `b ≤ u^{1.9}` the rank is at most `u²` and the norm at most
`β_ju^{15}`. With the base `𝔟` the rank is at most `𝔟^{.000016}b` for every `b`, and at most
`𝔟^{−.00018}b` for `b ≤ u𝔟^{−.0105}`. -/
theorem cell_residual (CP C₁ L₀ : ℝ) (m₀ : ℕ) (hCP : 0 < CP) (hC₁ : 0 < C₁) (hL : 1 ≤ L₀) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u γ : ℝ), u₀ ≤ u →
    ∀ (n L k np : ℕ) [NeZero L] [NeZero np] (Ωs : Fin (n + 1) → Type) [∀ i, MeasurableSpace (Ωs i)]
      (κ σ : Type) [Fintype σ] (F : Fr n), 1 ≤ Fintype.card σ → Fintype.card σ ≤ m₀ → 4 ≤ k →
    2 * k ≤ L → np = 6 * Host.tileLen L k → GlueFrame u γ L₀ F →
    ∀ (A : Asg L k np n (GridSpace (Site L) n Ωs) κ Empty) (mk : Finset (Tl k))
      (hs : Tl k → σ → Hist np n κ) (ω : GridSpace (Site L) n Ωs), MaskRule F A mk hs ω →
    StatesOk u γ u CP C₁ F hs →
    ∀ j ≤ F.N, ∀ a ∉ mk, ∀ x : Site L, InTile L k a x →
      let R := A.res F natD ω j (A.c.cell j x)
      let b := ∑ z, cut (A.c.cell j) (A.c.cell j x) (A.dv F natD ω j) z ^ 2
      R.IsSymm ∧ (∀ y z, R y z ≠ 0 → A.c.cell j y = A.c.cell j x ∧ A.c.cell j z = A.c.cell j x) ∧
      (b ≤ u ^ (0.00014 : ℝ) → R = 0) ∧
      (b ≤ u ^ (0.99 : ℝ) → (R.rank : ℝ) ≤ u ^ (-(0.00018 : ℝ)) * b) ∧
      (b ≤ u ^ (1.9 : ℝ) → (R.rank : ℝ) ≤ u ^ 2 ∧ SymOpLe R (F.bet j * u ^ 15)) ∧
      (StatesOk u γ F.𝔟 CP C₁ F hs → (R.rank : ℝ) ≤ F.𝔟 ^ (0.000016 : ℝ) * b ∧
        (b ≤ u * F.𝔟 ^ (-(0.0105 : ℝ)) → (R.rank : ℝ) ≤ F.𝔟 ^ (-(0.00018 : ℝ)) * b)) := by
  obtain ⟨C, hC, hcard⟩ := rankCount_card C₁ CP (9 * m₀) hC₁ hCP
  obtain ⟨u₁, h1⟩ := rankCount_rank C₁ CP (2 * L₀) 10000 (9 * m₀) hC₁ hCP (by norm_num)
  obtain ⟨C', u₂, -, h2⟩ := rankFactor_norm CP 10000 (9 * m₀) hCP (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.exp (2 * L₀) + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have t1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.000058)).eventually_ge_atTop
    (2 * (C * M))
  have t2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.0004)).eventually_ge_atTop M
  have t3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.05)).eventually_ge_atTop (C * M)
  have t4 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.000003)).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000))).eventually_ge_atTop (C * M)
  obtain ⟨u₃, h3⟩ := Filter.eventually_atTop.1
    (t1.and (t2.and (t3.and (t4.and (Filter.eventually_ge_atTop 1)))))
  refine ⟨max 1 (max u₃ (max u₁ u₂)), le_max_left _ _, ?_⟩
  intro u γ hu n L k np _ _ Ωs _ κ σ _ F hσ1 hσm hk hkL hnp hF A mk hs ω hMR hSO j hj a ha x hx R b
  have _ := hL
  classical
  have hu' : max u₃ (max u₁ u₂) ≤ u := (le_max_right _ _).trans hu
  obtain ⟨g1, g2, g3, g4, hu1⟩ := h3 u ((le_max_left _ _).trans hu')
  have gu1 : u₁ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu')
  have gu2 : u₂ ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu')
  have hu0 : 0 < u := by linarith
  have h𝔟 : F.𝔟 = u ^ (1 / 10000 : ℝ) := by rw [hF.base, glueBase]
  have h𝔟0 : 0 < F.𝔟 := by rw [h𝔟]; positivity
  have h𝔟1 : 1 ≤ F.𝔟 := by
    rw [h𝔟]
    exact Real.one_le_rpow hu1 (by norm_num)
  have h𝔟2 : F.𝔟 ≤ 2 * u := by
    have h : F.𝔟 ≤ u := by
      rw [h𝔟]
      conv_rhs => rw [← Real.rpow_one u]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    linarith
  have hub : u ≤ F.𝔟 ^ (10000 : ℝ) := by
    rw [h𝔟, ← Real.rpow_mul hu0.le]
    norm_num
  obtain ⟨hbet0, hratio⟩ := copies_ratio hu1 hF hj
  have hY0 : 0 < F.m.im := by linarith [hF.root.1]
  have huK : u ≤ u / F.m.im := by
    rw [le_div_iff₀ hY0]
    nlinarith [hF.root.2]
  have hK0 : 0 < u / F.m.im := hu0.trans_le huK
  -- the host cell
  have hc := hMR.sum.win.cells j
  have htile : ∀ w, A.c.cell j w = A.c.cell j x → InTile L k a w :=
    fun w hw => hc.1 x w hw.symm a hx
  obtain ⟨inc, τ, hainc, hinc9, hV⟩ :=
    host_metric (u := u) hk hkL hnp ⟨hF.var.1, hF.var.2.2⟩ hMR.sum j a x hx
  let ds : inc × σ → RespData np := fun p =>
    shiftData (edgePre u γ F (hs p.1.val p.2) j) (τ p.1.val)
  have hds : ∀ p, RankCopy (ds p) (u / F.m.im) (F.bet j) CP ∧ TrSets (ds p) u C₁ := fun p => by
    have h := hSO p.1.val p.2 j hj
    exact ⟨(shift_copy _ _).1 _ _ _ h.1, (shift_copy _ _).2.1 _ _ h.2⟩
  have hτ0 : 0 < Fintype.card (inc × σ) := by
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_pos (Finset.card_pos.2 ⟨a, hainc⟩) hσ1
  have hτn : Fintype.card (inc × σ) ≤ 9 * m₀ := by
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul hinc9 hσm
  obtain ⟨q, hq⟩ : ∃ q : κ, q = A.c.cell j x := ⟨_, rfl⟩
  obtain ⟨cP, hcP⟩ : ∃ cP : Site np → κ, cP = (A.cp a).cell j := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Site L → ℝ,
      g = cut (A.c.cell j) q fun z => F.sig j * A.dv F natD ω j z := ⟨_, rfl⟩
  let V' := copyMetric ds cP q (F.bet j)
  let f : {z // A.c.cell j z = q} → Site np := fun z => Host.primEmb L k np (ix a) z.val
  have hfw : ∀ z : {z // A.c.cell j z = q}, Host.inWindow L k (ix a) z.val :=
    fun z => resid_window_self hk (htile z.val (z.property.trans hq))
  have hf : Function.Injective f := fun z z' h =>
    Subtype.ext (Host.primEmb_injOn hk (by omega) hnp (ix a) (hfw z) (hfw z') h)
  have hfc : ∀ z, cP (f z) = q := fun z => by
    rw [hcP]
    exact (hc.2.1 a z.val (hfw z)).trans z.property
  have hrange : ∀ y, cP y = q → ∃ z, f z = y := fun y hy => by
    rw [hcP] at hy
    obtain ⟨w, -, he, hw⟩ := copies_site hc x a y (hy.trans hq)
    exact ⟨⟨w, hw.trans hq.symm⟩, he⟩
  let Vq : Matrix {z // A.c.cell j z = q} {z // A.c.cell j z = q} ℝ :=
    (A.c.V j ω q).submatrix Subtype.val Subtype.val
  have hVq : Vq = V'.submatrix f f := by
    ext z z'
    simp only [Vq, V', f, submatrix_apply, hq, hcP]
    exact hV z.val z'.val (z.property.trans hq) (z'.property.trans hq)
  have hV'supp : ∀ y y', V' y y' ≠ 0 → cP y = q ∧ cP y' = q := by
    intro y y' h
    simp only [V', copyMetric, cellMetric, of_apply] at h
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact copies_cellZ_supp (ds p) cP q (left_ne_zero_of_mul hp)
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Site np) {z // A.c.cell j z = q} ℝ,
      E = (1 : Matrix (Site np) (Site np) ℝ).submatrix id f := ⟨_, rfl⟩
  have hEi : Eᵀ * E = 1 := by rw [hE]; exact resid_emb_isometry hf
  have hV'E : V' = E * Vq * Eᵀ := by
    rw [hVq, hE]
    exact resid_emb_ext hf V' fun y y' h =>
      ⟨hrange y (hV'supp y y' h).1, hrange y' (hV'supp y y' h).2⟩
  let a' : Site np → ℝ := Function.extend f (fun z => g z.val) 0
  have ha'f : ∀ z, a' (f z) = g z.val := fun z => hf.extend_apply _ _ z
  have ha'0 : ∀ y, a' y ≠ 0 → ∃ z, f z = y := fun y h => by
    by_contra hcon
    exact h (Function.extend_apply' _ _ _ hcon)
  have hdiag : diagonal a' = E * diagonal (fun z : {z // A.c.cell j z = q} => g z.val) * Eᵀ := by
    have h := resid_emb_ext hf (diagonal a') fun y y' hy => by
      have hyy : y = y' := by
        by_contra hne
        exact hy (diagonal_apply_ne _ hne)
      subst hyy
      rw [diagonal_apply_eq] at hy
      exact ⟨ha'0 y hy, ha'0 y hy⟩
    have e : (diagonal a').submatrix f f = diagonal fun z => g z.val := by
      rw [submatrix_diagonal a' f hf]
      exact congrArg diagonal (funext ha'f)
    rw [e, ← hE] at h
    exact h
  obtain ⟨T, hT⟩ : ∃ T, T = rest Vq F.dl (fun z => g z.val) := ⟨_, rfl⟩
  have hrest' : rest V' F.dl a' = E * T * Eᵀ := by
    rw [hV'E, hT]
    exact resid_rest_conj E hEi Vq F.dl a' _ hdiag
  -- the residual in the host
  have hR : R = rest (cellBlock (A.c.cell j) q (A.c.V j ω q)) F.dl g := by
    have h := hMR.free j hj a ha x hx
    rw [← hq] at h
    simp only [R, Asg.res, ← hq]
    rw [h, ← hg, rest]
  have hgz : ∀ z, A.c.cell j z ≠ q → g z = 0 := fun z hz => by
    rw [hg]
    unfold cut
    exact ite_eq_right hz
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : Matrix (Site L) {z // A.c.cell j z = q} ℝ,
      E₁ = (1 : Matrix (Site L) (Site L) ℝ).submatrix id Subtype.val := ⟨_, rfl⟩
  have hRE : R = E₁ * T * E₁ᵀ := by
    rw [hR, hT, hE₁]
    exact resid_rest_cell (A.c.cell j) q (A.c.V j ω q) F.dl g hgz
  have hrankR : R.rank ≤ (rest V' F.dl a').rank := by
    have h : T = Eᵀ * rest V' F.dl a' * E := by
      rw [hrest']
      simp only [Matrix.mul_assoc]
      rw [hEi, Matrix.mul_one, ← Matrix.mul_assoc, hEi, Matrix.one_mul]
    rw [hRE]
    refine (resid_rank_conj E₁ T).trans ?_
    rw [h]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  -- the displacement
  have hcellsupp : ∀ y, cP y ≠ q → a' y = 0 := fun y hy => by
    by_contra h
    obtain ⟨z, rfl⟩ := ha'0 y h
    exact hy (hfc z)
  have hb : b = ∑ z : {z // A.c.cell j z = q}, A.dv F natD ω j z.val ^ 2 := by
    refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun y hy => ?_)
      fun z => ?_).symm
    · have h : A.c.cell j y ≠ q := fun h => hy ⟨⟨y, h⟩, rfl⟩
      unfold cut
      rw [← hq, ite_eq_right h]
      ring
    · unfold cut
      rw [← hq, ite_eq_left z.property]
  have hsum : ∑ y, a' y ^ 2 = F.sig j ^ 2 * b := by
    rw [hb, Finset.mul_sum]
    refine (Fintype.sum_of_injective f hf _ _ (fun y hy => ?_) fun z => ?_).symm
    · have h : a' y = 0 := by
        by_contra h
        exact hy (ha'0 y h)
      rw [h]
      ring
    · rw [ha'f, hg]
      unfold cut
      rw [ite_eq_left z.property, mul_pow]
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : ℝ, 𝒜 = (∑ y, a' y ^ 2) / F.bet j := ⟨_, rfl⟩
  have h𝒜0 : 0 ≤ 𝒜 := by rw [h𝒜]; positivity
  have h𝒜max : 𝒜 ≤ max (Real.exp (2 * L₀)) (F.𝔟 ^ dExp) * b := by
    have e : 𝒜 = F.sig j ^ 2 / F.bet j * b := by
      rw [h𝒜, hsum]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hratio hb0
  have h𝒜M : 𝒜 ≤ M * F.𝔟 ^ dExp * b := by
    have h1 : 1 ≤ F.𝔟 ^ dExp := Real.one_le_rpow h𝔟1 (by norm_num [dExp])
    have h2 := Real.exp_pos (2 * L₀)
    refine h𝒜max.trans (mul_le_mul_of_nonneg_right ?_ hb0)
    rw [hM]
    exact max_le (by nlinarith) (by nlinarith)
  -- the count of the retained eigenvalues
  obtain ⟨hV', hker, hS⟩ := rankCount_kernel hτ0 ds cP q hK0 hbet0 (fun p => (hds p).1) a'
  have hker' : ∀ w : Site np → ℝ, V' *ᵥ w = 0 → ∀ y, a' y ≠ 0 → w y = 0 := fun w hw y hy =>
    hker w hw y (by
      by_contra hcon
      exact hy (hcellsupp y hcon))
  have hdl0 : 0 < F.dl := Real.rpow_pos_of_pos h𝔟0 _
  have hcount : ∀ Ξ, CapBase u F.𝔟 Ξ → (∀ p, TrSets (ds p) Ξ C₁) →
      (R.rank : ℝ) ≤ C * F.𝔟 ^ (2 * bcExp) * 𝒜 *
        trRho Ξ (C * F.𝔟 ^ (2 * bcExp) * 𝒜 / u) ^ (63 / 950 : ℝ) := by
    intro Ξ hΞ hTr
    have hdl : F.dl = F.𝔟 ^ (-bcExp) := rfl
    have h := hcard u F.𝔟 Ξ hu1 h𝔟1 hΞ np (inc × σ) κ hτ0 hτn ds cP q (u / F.m.im) (F.bet j)
      F.dl a' huK hbet0 (fun p => ⟨(hds p).1, hTr p⟩) (by rw [← hdl]; linarith) hdl.le hS
    dsimp only at h
    rw [← h𝒜] at h
    refine le_trans ?_ h
    exact_mod_cast hrankR.trans (copies_eigs hV' hker' hdl0 hS)
  have h𝔟pow : ∀ e : ℝ, F.𝔟 ^ e = u ^ (1 / 10000 * e) := fun e => by
    rw [h𝔟, ← Real.rpow_mul hu0.le]
  have h2bc : F.𝔟 ^ (2 * bcExp) = u ^ (0.00000000125 : ℝ) := by
    rw [h𝔟pow]
    norm_num [bcExp]
  have hdE : F.𝔟 ^ dExp = u ^ (0.00000000000001 : ℝ) := by
    rw [h𝔟pow]
    norm_num [dExp]
  have hMu : M ≤ u ^ (0.0004 : ℝ) := g2
  have hρ0 : ∀ Ξ h : ℝ, 0 ≤ Ξ → 0 ≤ trRho Ξ h := fun Ξ h hΞ =>
    le_min zero_le_one ((Real.rpow_nonneg hΞ _).trans (le_max_right _ _))
  -- the residual is symmetric and supported on the cell
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRE]
    have h := copies_rest_symm Vq F.dl (fun z => g z.val)
    rw [← hT] at h
    unfold Matrix.IsSymm at h ⊢
    rw [transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]
  · intro y z hyz
    rw [hRE, hE₁] at hyz
    refine ⟨?_, ?_⟩
    · by_contra hcon
      exact hyz (resid_emb_zero _ (Or.inl fun i hi => hcon (hq ▸ hi ▸ i.property)))
    · by_contra hcon
      exact hyz (resid_emb_zero _ (Or.inr fun i hi => hcon (hq ▸ hi ▸ i.property)))
  · intro hb14
    have h𝒜u : C * F.𝔟 ^ (2 * bcExp) * 𝒜 ≤ C * M * u ^ (0.00014000125001 : ℝ) := by
      have h1 : 𝒜 ≤ M * u ^ (0.00000000000001 : ℝ) * u ^ (0.00014 : ℝ) := by
        rw [← hdE]
        exact h𝒜M.trans (mul_le_mul_of_nonneg_left hb14 (by positivity))
      rw [h2bc]
      calc C * u ^ (0.00000000125 : ℝ) * 𝒜
          ≤ C * u ^ (0.00000000125 : ℝ) *
            (M * u ^ (0.00000000000001 : ℝ) * u ^ (0.00014 : ℝ)) := by gcongr
        _ = C * M * (u ^ (0.00000000125 : ℝ) * u ^ (0.00000000000001 : ℝ) *
            u ^ (0.00014 : ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
          norm_num
    have hCM : C * M ≤ u ^ (0.000058 : ℝ) / 2 := by linarith
    have hCM1 : C * M ≤ u ^ (0.000058 : ℝ) :=
      hCM.trans (half_le_self (Real.rpow_nonneg hu0.le _))
    have hfl : trRho u (C * F.𝔟 ^ (2 * bcExp) * 𝒜 / u) ≤ u ^ (-(0.003 : ℝ)) := by
      refine (min_le_right _ _).trans (max_le ?_ le_rfl)
      calc u ^ (0.0035 : ℝ) * (C * F.𝔟 ^ (2 * bcExp) * 𝒜 / u)
          ≤ u ^ (0.0035 : ℝ) * (u ^ (0.000058 : ℝ) * u ^ (0.00014000125001 : ℝ) / u) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_right
              (h𝒜u.trans (mul_le_mul_of_nonneg_right hCM1 (by positivity))) hu0.le
        _ = u ^ (-(0.99630199874999 : ℝ)) := by
            rw [← Real.rpow_add hu0, ← Real.rpow_sub_one hu0.ne', ← Real.rpow_add hu0]
            norm_num
        _ ≤ u ^ (-(0.003 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    have hρ : trRho u (C * F.𝔟 ^ (2 * bcExp) * 𝒜 / u) ^ (63 / 950 : ℝ) ≤
        u ^ (-(0.003 * (63 / 950)) : ℝ) := by
      refine (Real.rpow_le_rpow (hρ0 _ _ hu0.le) hfl (by norm_num)).trans (le_of_eq ?_)
      rw [← Real.rpow_mul hu0.le]
      norm_num
    have hlt : (R.rank : ℝ) < 1 := by
      have h := hcount u (.inl rfl) fun p => (hds p).2
      refine lt_of_le_of_lt (h.trans (mul_le_mul h𝒜u hρ (Real.rpow_nonneg (hρ0 _ _ hu0.le) _)
        (by positivity))) ?_
      calc C * M * u ^ (0.00014000125001 : ℝ) * u ^ (-(0.003 * (63 / 950)) : ℝ)
          ≤ u ^ (0.000058 : ℝ) / 2 * u ^ (0.00014000125001 : ℝ) *
              u ^ (-(0.003 * (63 / 950)) : ℝ) := by gcongr
        _ = u ^ (0.000058 : ℝ) * u ^ (0.00014000125001 : ℝ) *
              u ^ (-(0.003 * (63 / 950)) : ℝ) / 2 := by ring
        _ ≤ 1 / 2 := by
            refine div_le_div_of_nonneg_right ?_ zero_le_two
            rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
            exact Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
        _ < 1 := by norm_num
    have h0 : R.rank = 0 := by
      have : R.rank < 1 := by exact_mod_cast hlt
      omega
    exact copies_rank_zero h0
  · intro hb99
    have h𝒜u : 𝒜 ≤ u ^ (0.9905 : ℝ) := by
      refine h𝒜M.trans ?_
      rw [hdE]
      calc M * u ^ (0.00000000000001 : ℝ) * b
          ≤ u ^ (0.0004 : ℝ) * u ^ (0.00000000000001 : ℝ) * u ^ (0.99 : ℝ) := by gcongr
        _ = u ^ (0.99040000000001 : ℝ) := by
            rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
            norm_num
        _ ≤ u ^ (0.9905 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    have h := h1 u F.𝔟 gu1 h𝔟0 h𝔟2 hub np (inc × σ) κ hτ0 hτn ds cP q (u / F.m.im) (F.bet j)
      b a' huK hbet0 hds hcellsupp (h𝒜 ▸ h𝒜u) (h𝒜 ▸ h𝒜max)
    have hdl : F.dl = F.𝔟 ^ (-bcExp) := rfl
    rw [← hdl] at h
    refine le_trans ?_ h
    exact_mod_cast hrankR
  · intro hb19
    have h𝒜u : 𝒜 ≤ M * u ^ (0.00000000000001 : ℝ) * u ^ (1.9 : ℝ) := by
      rw [← hdE]
      exact h𝒜M.trans (mul_le_mul_of_nonneg_left hb19 (by positivity))
    have h𝒜2 : 𝒜 ≤ u ^ 2 := by
      refine h𝒜u.trans ?_
      calc M * u ^ (0.00000000000001 : ℝ) * u ^ (1.9 : ℝ)
          ≤ u ^ (0.0004 : ℝ) * u ^ (0.00000000000001 : ℝ) * u ^ (1.9 : ℝ) := by gcongr
        _ = u ^ (1.90040000000001 : ℝ) := by
            rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
            norm_num
        _ ≤ u ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
        _ = u ^ 2 := Real.rpow_natCast u 2
    refine ⟨?_, ?_⟩
    · have h := hcount u (.inl rfl) fun p => (hds p).2
      have hρ1 : trRho u (C * F.𝔟 ^ (2 * bcExp) * 𝒜 / u) ^ (63 / 950 : ℝ) ≤ 1 :=
        Real.rpow_le_one (hρ0 _ _ hu0.le) (min_le_left _ _) (by norm_num)
      refine h.trans ((mul_le_of_le_one_right (by positivity) hρ1).trans ?_)
      rw [h2bc]
      calc C * u ^ (0.00000000125 : ℝ) * 𝒜
          ≤ C * u ^ (0.00000000125 : ℝ) *
              (M * u ^ (0.00000000000001 : ℝ) * u ^ (1.9 : ℝ)) := by gcongr
        _ = C * M * (u ^ (0.00000000125 : ℝ) * u ^ (0.00000000000001 : ℝ) *
              u ^ (1.9 : ℝ)) := by ring
        _ ≤ u ^ (0.05 : ℝ) * (u ^ (0.00000000125 : ℝ) * u ^ (0.00000000000001 : ℝ) *
              u ^ (1.9 : ℝ)) := by gcongr
        _ = u ^ (1.95000000125001 : ℝ) := by
            rw [← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
            norm_num
        _ ≤ u ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
        _ = u ^ 2 := Real.rpow_natCast u 2
    · obtain ⟨-, r, U₀, lam, hret, hrestV⟩ := (rankFactor_split hV' hker' hdl0)
      have hdl : F.dl = F.𝔟 ^ (-bcExp) := rfl
      have h := h2 u F.𝔟 gu2 h𝔟0 h𝔟2 hub np (inc × σ) κ hτ0 hτn ds cP q (u / F.m.im) (F.bet j)
        F.dl a' hK0 hbet0 (fun p => (hds p).1) hcellsupp (h𝒜 ▸ h𝒜2) (by rw [← hdl]; linarith)
        hdl.le r U₀ lam hret
      have hsym : SymOpLe (rest V' F.dl a') (F.bet j * u ^ 15) := by
        rw [hrestV]
        exact h.2.2
      have hsymT : SymOpLe T (F.bet j * u ^ 15) := by
        have h4 := resid_symOpLe_compress hf hsym
        rw [hrest'] at h4
        have e : (E * T * Eᵀ).submatrix f f = T := by
          ext i i'
          rw [submatrix_apply, hE]
          exact resid_emb_apply hf T i i'
        rwa [e] at h4
      rw [hRE, hE₁]
      exact resid_symOpLe_emb Subtype.val_injective hsymT
  · intro hSb
    have hTr : ∀ p, TrSets (ds p) F.𝔟 C₁ := fun p =>
      (shift_copy _ _).2.1 _ _ (hSb p.1.val p.2 j hj).2
    have h := hcount F.𝔟 (.inr rfl) hTr
    have hCM𝔟 : C * M ≤ F.𝔟 ^ (0.000003 : ℝ) := by
      rw [h𝔟]
      exact g4
    have hρ1 : trRho F.𝔟 (C * F.𝔟 ^ (2 * bcExp) * 𝒜 / u) ^ (63 / 950 : ℝ) ≤ 1 :=
      Real.rpow_le_one (hρ0 _ _ h𝔟0.le) (min_le_left _ _) (by norm_num)
    have h2b : F.𝔟 ^ (2 * bcExp) = F.𝔟 ^ (0.0000125 : ℝ) := by norm_num [bcExp]
    have h2d : F.𝔟 ^ dExp = F.𝔟 ^ (0.0000000001 : ℝ) := by norm_num [dExp]
    have h𝒜b : C * F.𝔟 ^ (2 * bcExp) * 𝒜 ≤ C * M * F.𝔟 ^ (0.0000125001 : ℝ) * b := by
      rw [h2b]
      have h1 : 𝒜 ≤ M * F.𝔟 ^ (0.0000000001 : ℝ) * b := by
        rw [← h2d]
        exact h𝒜M
      calc C * F.𝔟 ^ (0.0000125 : ℝ) * 𝒜
          ≤ C * F.𝔟 ^ (0.0000125 : ℝ) * (M * F.𝔟 ^ (0.0000000001 : ℝ) * b) := by gcongr
        _ = C * M * (F.𝔟 ^ (0.0000125 : ℝ) * F.𝔟 ^ (0.0000000001 : ℝ)) * b := by ring
        _ = _ := by
          rw [← Real.rpow_add h𝔟0]
          norm_num
    refine ⟨?_, fun hbD => ?_⟩
    · refine h.trans ((mul_le_of_le_one_right (by positivity) hρ1).trans ?_)
      refine h𝒜b.trans (mul_le_mul_of_nonneg_right ?_ hb0)
      calc C * M * F.𝔟 ^ (0.0000125001 : ℝ)
          ≤ F.𝔟 ^ (0.000003 : ℝ) * F.𝔟 ^ (0.0000125001 : ℝ) := by gcongr
        _ = F.𝔟 ^ (0.0000155001 : ℝ) := by
            rw [← Real.rpow_add h𝔟0]
            norm_num
        _ ≤ F.𝔟 ^ (0.000016 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num)
    · have h𝒜u : C * F.𝔟 ^ (2 * bcExp) * 𝒜 / u ≤ C * M * F.𝔟 ^ (-(0.0104874999 : ℝ)) := by
        rw [div_le_iff₀ hu0]
        refine h𝒜b.trans ?_
        calc C * M * F.𝔟 ^ (0.0000125001 : ℝ) * b
            ≤ C * M * F.𝔟 ^ (0.0000125001 : ℝ) * (u * F.𝔟 ^ (-(0.0105 : ℝ))) := by gcongr
          _ = C * M * (F.𝔟 ^ (0.0000125001 : ℝ) * F.𝔟 ^ (-(0.0105 : ℝ))) * u := by ring
          _ = _ := by
            rw [← Real.rpow_add h𝔟0]
            norm_num
      have hfl : trRho F.𝔟 (C * F.𝔟 ^ (2 * bcExp) * 𝒜 / u) ≤ F.𝔟 ^ (-(0.003 : ℝ)) := by
        refine (min_le_right _ _).trans (max_le ?_ le_rfl)
        calc F.𝔟 ^ (0.0035 : ℝ) * (C * F.𝔟 ^ (2 * bcExp) * 𝒜 / u)
            ≤ F.𝔟 ^ (0.0035 : ℝ) *
                (F.𝔟 ^ (0.000003 : ℝ) * F.𝔟 ^ (-(0.0104874999 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact h𝒜u.trans (mul_le_mul_of_nonneg_right hCM𝔟 (by positivity))
          _ = F.𝔟 ^ (-(0.0069844999 : ℝ)) := by
              rw [← Real.rpow_add h𝔟0, ← Real.rpow_add h𝔟0]
              norm_num
          _ ≤ F.𝔟 ^ (-(0.003 : ℝ)) := Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num)
      have hρ : trRho F.𝔟 (C * F.𝔟 ^ (2 * bcExp) * 𝒜 / u) ^ (63 / 950 : ℝ) ≤
          F.𝔟 ^ (-(0.003 * (63 / 950)) : ℝ) := by
        refine (Real.rpow_le_rpow (hρ0 _ _ h𝔟0.le) hfl (by norm_num)).trans (le_of_eq ?_)
        rw [← Real.rpow_mul h𝔟0.le]
        norm_num
      refine h.trans ((mul_le_mul h𝒜b hρ (Real.rpow_nonneg (hρ0 _ _ h𝔟0.le) _)
        (by positivity)).trans ?_)
      calc C * M * F.𝔟 ^ (0.0000125001 : ℝ) * b * F.𝔟 ^ (-(0.003 * (63 / 950)) : ℝ)
          = (C * M * F.𝔟 ^ (0.0000125001 : ℝ) * F.𝔟 ^ (-(0.003 * (63 / 950)) : ℝ)) * b := by
            ring
        _ ≤ F.𝔟 ^ (-(0.00018 : ℝ)) * b := by
            refine mul_le_mul_of_nonneg_right ?_ hb0
            calc C * M * F.𝔟 ^ (0.0000125001 : ℝ) * F.𝔟 ^ (-(0.003 * (63 / 950)) : ℝ)
                ≤ F.𝔟 ^ (0.000003 : ℝ) * F.𝔟 ^ (0.0000125001 : ℝ) *
                    F.𝔟 ^ (-(0.003 * (63 / 950)) : ℝ) := by gcongr
              _ ≤ F.𝔟 ^ (-(0.00018 : ℝ)) := by
                  rw [← Real.rpow_add h𝔟0, ← Real.rpow_add h𝔟0]
                  exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num)

end AndersonEdge
