module

public import Anderson2D.Inner.Host
public import Anderson2D.Inner.LowOrder

/-!
# The candidates of the last test

A candidate meets the warm conditions of §32, and the exterior budget of every last component,
§33.5.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-! ### Distances on the torus and on the supertiles -/

section Dist

private theorem cand_cyc_eq {n : ℕ} [NeZero n] (x y : ZMod n) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private theorem cand_cyc_comm {n : ℕ} [NeZero n] (a b : ZMod n) :
    cyclicDist a b = cyclicDist b a := by
  rw [cand_cyc_eq, cand_cyc_eq, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

private theorem cand_cyc_triangle {n : ℕ} [NeZero n] (a b c : ZMod n) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [cand_cyc_eq, cand_cyc_eq, cand_cyc_eq]
  have h := ZMod.natAbs_min_of_le_div_two n (a - b + ((b - c).valMinAbs : ℤ)).valMinAbs
    ((a - b).valMinAbs + (b - c).valMinAbs) (by push_cast [ZMod.coe_valMinAbs]; rfl)
    (ZMod.natAbs_valMinAbs_le _)
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

private theorem cand_dist_comm {L : ℕ} [NeZero L] (x y : Site L) :
    torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, cand_cyc_comm x.1, cand_cyc_comm x.2]

private theorem cand_dist_tri {L : ℕ} [NeZero L] (x y z : Site L) :
    (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by
  have h1 := cand_cyc_triangle x.1 y.1 z.1
  have h2 := cand_cyc_triangle x.2 y.2 z.2
  have h : torusDist x z ≤ torusDist x y + torusDist y z := by
    simp only [torusDist]
    omega
  exact_mod_cast h

private theorem cand_index_self {n₁ n₂ : ℕ} (A : TileIndex n₁ n₂) :
    indexDist A A = 0 := by
  simp [indexDist, cyclicDist]

private theorem cand_index_tri {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (A B C : TileIndex n₁ n₂) :
    indexDist A C ≤ indexDist A B + indexDist B C := by
  have h1 := cand_cyc_triangle A.1 B.1 C.1
  have h2 := cand_cyc_triangle A.2 B.2 C.2
  simp only [indexDist]
  omega

/-- A ball of radius `r` has at most `(2r + 1)²` sites. -/
private theorem cand_card_ball {L : ℕ} [NeZero L] (z : Site L) {r : ℝ} (hr : 0 ≤ r) :
    ((Finset.univ.filter fun x : Site L => (torusDist x z : ℝ) ≤ r).card : ℝ) ≤
      (2 * r + 1) ^ 2 := by
  have hcyc : ∀ (a : ZMod L) (k : ℕ),
      (Finset.univ.filter fun x : ZMod L => cyclicDist x a ≤ k).card ≤ 2 * k + 1 := by
    intro a k
    have hsub : (Finset.univ.filter fun x : ZMod L => cyclicDist x a ≤ k) ⊆
        (Finset.Icc (-(k : ℤ)) k).image fun i : ℤ => a + (i : ZMod L) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cand_cyc_eq] at hx
      refine Finset.mem_image.2 ⟨(x - a).valMinAbs, Finset.mem_Icc.2 (by omega), ?_⟩
      rw [ZMod.coe_valMinAbs]
      ring
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Int.card_Icc]
    omega
  have hsub : (Finset.univ.filter fun x : Site L => (torusDist x z : ℝ) ≤ r) ⊆
      (Finset.univ.filter fun a => cyclicDist a z.1 ≤ ⌊r⌋₊) ×ˢ
        (Finset.univ.filter fun a => cyclicDist a z.2 ≤ ⌊r⌋₊) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have h := Nat.le_floor hy
    simp only [torusDist, max_le_iff] at h
    simpa only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] using h
  have hn : (Finset.univ.filter fun x : Site L => (torusDist x z : ℝ) ≤ r).card ≤
      (2 * ⌊r⌋₊ + 1) * (2 * ⌊r⌋₊ + 1) :=
    (Finset.card_le_card hsub).trans (by
      rw [Finset.card_product]
      exact Nat.mul_le_mul (hcyc _ _) (hcyc _ _))
  calc ((Finset.univ.filter fun x : Site L => (torusDist x z : ℝ) ≤ r).card : ℝ)
      ≤ (((2 * ⌊r⌋₊ + 1) * (2 * ⌊r⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hn
    _ ≤ (2 * r + 1) ^ 2 := by
      have := Nat.floor_le hr
      push_cast
      rw [sq]
      gcongr

/-- The diameter along a walk of supertiles. -/
private theorem cand_walk_dist {L : ℕ} [NeZero L] {α : Type*} {G : SimpleGraph α}
    (tile : Site L → α) {e s : ℝ}
    (hs : ∀ x z, tile x = tile z → (torusDist x z : ℝ) ≤ s)
    (hG : ∀ a b, G.Adj a b → ∃ x z, tile x = a ∧ tile z = b ∧ (torusDist x z : ℝ) ≤ e)
    {a b : α} (p : G.Walk a b) : ∀ x z, tile x = a → tile z = b →
      (torusDist x z : ℝ) ≤ s + p.length * (e + s) := by
  induction p with
  | nil =>
    intro x z hx hz
    simpa using hs x z (hx.trans hz.symm)
  | cons h p ih =>
    intro x z hx hz
    obtain ⟨u, v, hu, hv, huv⟩ := hG _ _ h
    have h1 := hs x u (hx.trans hu.symm)
    have h2 := ih v z hv hz
    have h3 := cand_dist_tri x u z
    have h4 := cand_dist_tri u v z
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    linarith

/-- The index distance along a walk of supertiles. -/
private theorem cand_walk_index {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {G : SimpleGraph (TileIndex n₁ n₂)} (hG : ∀ a b, G.Adj a b → indexDist a b ≤ 5)
    {a b : TileIndex n₁ n₂} (p : G.Walk a b) : indexDist a b ≤ 5 * p.length := by
  induction p with
  | nil => simp [cand_index_self]
  | @cons a b c h p ih =>
    have h1 := hG _ _ h
    have h2 := cand_index_tri a b c
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- Two vertices of one component are joined by a walk shorter than the number of vertices. -/
private theorem cand_comp_walk {α : Type*} {G : SimpleGraph α} {S P : Finset α}
    (hP : P ∈ comps G S) {a b : α} (ha : a ∈ P) (hb : b ∈ P) :
    ∃ p : G.Walk a b, p.length + 1 ≤ S.card := by
  classical
  rw [← graphs_eq_compOf hP ha] at hb
  obtain ⟨hx, hy, hr⟩ := graphs_mem_compOf.1 hb
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have h := hp.length_lt
  have h2 : Fintype.card (S : Set α) = S.card := by simp
  have h3 := SimpleGraph.Walk.length_map (SimpleGraph.Embedding.induce (S : Set α)).toHom p
  exact ⟨p.map (SimpleGraph.Embedding.induce (S : Set α)).toHom, by
    exact (congrArg (· + 1) h3).le.trans (by change p.length + 1 ≤ _; omega)⟩

/-- A set of sites near the supertiles of `S` is covered by the parts of `S`. -/
private theorem cand_covered {L : ℕ} [NeZero L] {α : Type*} (tile : Site L → α)
    {G : SimpleGraph α} {S : Finset α} {F : Finset (Site L)} {r d Dm : ℝ} {m : ℕ}
    (hF : ∀ x ∈ F, ∃ z, tile z ∈ S ∧ (torusDist x z : ℝ) ≤ r)
    (hd : ∀ P ∈ comps G S, ∀ x z, tile x ∈ P → tile z ∈ P → (torusDist x z : ℝ) ≤ d)
    (hm : (comps G S).card ≤ m) (hD : 2 * r + d ≤ Dm) : Covered F Dm m := by
  classical
  choose! z hzS hz using hF
  have hc : ∀ x ∈ F, compOf G S (tile (z x)) ∈ comps G S := fun x hx =>
    graphs_mem_comps.2 ⟨_, hzS x hx, rfl⟩
  refine ⟨fun x => if h : x ∈ F then ((comps G S).equivFin ⟨_, hc x h⟩ : ℕ) else 0,
    fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · simp only [dite_eq_left hx]
    exact (Fin.is_lt _).trans_le hm
  · simp only [dite_eq_left hx, dite_eq_left hy] at hxy
    have h1 : compOf G S (tile (z x)) = compOf G S (tile (z y)) :=
      congrArg Subtype.val ((comps G S).equivFin.injective (Fin.ext hxy))
    have h2 := hd _ (hc x hx) (z x) (z y) (graphs_self_mem G (hzS x hx))
      (h1 ▸ graphs_self_mem G (hzS y hy))
    have h3 := cand_dist_tri x (z x) y
    have h4 := cand_dist_tri (z x) (z y) y
    have h5 := hz y hy
    rw [cand_dist_comm] at h5
    linarith [hz x hx]

end Dist

/-! ### The residuals of a set of supertiles -/

section Residuals

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ}

/-- The number of nonzero cells of `S`. -/
private theorem cand_supp_card {D₂ M K : ℝ} {tile : Site L → TileIndex N₁ N₂}
    {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂} (h : ResidOK D₂ M K tile C r)
    (S : Finset (TileIndex N₁ N₂)) :
    ((r.supp S).card : ℝ) ≤ M ^ D₂ * ((S.card : ℝ) + ∑ A ∈ S, r.B A) := by
  have h1 : ((r.supp S).card : ℝ) ≤ ∑ A ∈ S, ((r.cells A).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  refine h1.trans ((Finset.sum_le_sum fun A _ => (h A).2.2.2.2.2.2.2.2.1).trans_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The `ℓ¹` norm of the installed diagonal of `S`: only marked supertiles contribute. -/
private theorem cand_diag_sum {D₂ M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    {tile : Site L → TileIndex N₁ N₂}
    {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂} (h : ResidOK D₂ M K tile C r)
    (S : Finset (TileIndex N₁ N₂)) :
    ∑ x, |r.d S x| ≤ K ^ (0.02 : ℝ) * dPow M (1 / 320000) * ∑ A ∈ S, r.B A := by
  have hc : 0 ≤ K ^ (0.02 : ℝ) * dPow M (1 / 320000) :=
    mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (Real.rpow_nonneg hM _) _)
  have hA : ∀ A, ∑ x, |r.dg A x| ≤ K ^ (0.02 : ℝ) * dPow M (1 / 320000) * r.B A := by
    intro A
    obtain ⟨hB, -, -, -, -, hm, hu, -⟩ := h A
    by_cases hAC : A ∈ C
    · exact (hm hAC).2
    · rw [(hu hAC).1]
      simpa using mul_nonneg hc hB
  calc ∑ x, |r.d S x| ≤ ∑ x, ∑ A ∈ S, |r.dg A x| :=
        Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ A ∈ S, ∑ x, |r.dg A x| := Finset.sum_comm
    _ ≤ ∑ A ∈ S, K ^ (0.02 : ℝ) * dPow M (1 / 320000) * r.B A := Finset.sum_le_sum fun A _ => hA A
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- A nonzero entry of the change of `S` lies in the cells of one supertile of `S`. -/
private theorem cand_change_supp {D₂ M K : ℝ} {tile : Site L → TileIndex N₁ N₂}
    {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂} (h : ResidOK D₂ M K tile C r)
    {S : Finset (TileIndex N₁ N₂)} {x z : Site L} (hx : r.Δ S x z ≠ 0) :
    ∃ A ∈ S, tile x = A ∧ tile z = A := by
  unfold Resid.Δ at hx
  rw [Matrix.sum_apply] at hx
  obtain ⟨A, hA, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨-, -, ht, hl, hd, -⟩ := h A
  have hcell : x ∈ r.cells A ∧ z ∈ r.cells A := by
    by_contra hcon
    have h0 : x ∉ r.cells A ∨ z ∉ r.cells A := by tauto
    refine hne ?_
    rw [Matrix.add_apply, hl x z h0, zero_add, rdiag, diagonal_apply]
    split_ifs with hxz
    · subst hxz
      rw [hd x (by tauto), Complex.ofReal_zero]
    · rfl
  exact ⟨A, hA, ht x hcell.1, ht z hcell.2⟩

end Residuals

/-! ### The powers of `M` -/

section Rows

private theorem cand_dPow {M : ℝ} (hM : 0 < M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM.le]
  congr 1
  ring

private theorem cand_Dq (M x : ℝ) : Dq M ^ x = dPow M x := rfl

/-- The lower bounds on `M`, after all other constants. -/
private theorem cand_large (C H : ℝ) : ∀ᶠ M : ℝ in atTop, 1 ≤ Real.log M ∧ 18 * H * C ≤ M ∧
    10 * H * C + 4 ≤ M ∧ C * Real.log M ≤ M ^ (2 / 10 ^ 8 : ℝ) ∧
    2 * C ^ 2 * H + 1 ≤ M ^ (0.03 : ℝ) := by
  have hr : (0 : ℝ) < 2 / 10 ^ 8 := by norm_num
  have hC : (0 : ℝ) < |C| + 1 := by positivity
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (18 * H * C),
    eventually_ge_atTop (10 * H * C + 4), eventually_ge_atTop (0 : ℝ),
    (isLittleO_log_rpow_atTop hr).bound (one_div_pos.2 hC),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.03)).eventually_ge_atTop (2 * C ^ 2 * H + 1)]
    with M h1 h2 h3 h0 h4 h5
  refine ⟨h1, h2, h3, ?_, h5⟩
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg h0 _), one_div,
    inv_mul_eq_div, le_div_iff₀ hC] at h4
  have := mul_le_mul_of_nonneg_left (le_abs_self C) (show 0 ≤ Real.log M by linarith)
  nlinarith

variable {C H M K p : ℝ}

/-- `M^{1-2·10^{-8}} ≤ K`. -/
private theorem cand_K_lower (hM : 0 < M) (hΛ : 1 ≤ Real.log M) (hK : 0 ≤ K)
    (h1 : M / Real.log M ≤ C * K) (h2 : C * Real.log M ≤ M ^ (2 / 10 ^ 8 : ℝ)) :
    M ^ (1 - 2 / 10 ^ 8 : ℝ) ≤ K := by
  have hp : 0 < M ^ (2 / 10 ^ 8 : ℝ) := Real.rpow_pos_of_pos hM _
  rw [div_le_iff₀ (by linarith)] at h1
  have h3 : M ^ (1 - 2 / 10 ^ 8 : ℝ) * M ^ (2 / 10 ^ 8 : ℝ) = M := by
    rw [← Real.rpow_add hM, sub_add_cancel, Real.rpow_one]
  refine le_of_mul_le_mul_right ?_ hp
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h2 hK]

/-- `k_0 ≤ K`. -/
private theorem cand_len_le (hM : 0 < M) (h : M ^ (1 - 2 / 10 ^ 8 : ℝ) ≤ K) :
    (lastLen0 M : ℝ) ≤ K := by
  refine le_trans ?_ h
  have h0 : 0 ≤ M * dPow M (-(2 / 10000)) := by
    rw [cand_dPow hM]
    positivity
  have h1 : (lastLen M : ℝ) ≤ M * dPow M (-(2 / 10000)) := by
    unfold lastLen lastCount
    push_cast
    rcases Nat.eq_zero_or_pos (listBlock M) with hb | hb
    · rw [hb, Nat.cast_zero, mul_zero]
      exact h0
    · have hb' : (0 : ℝ) < listBlock M := by exact_mod_cast hb
      rw [← le_div_iff₀ hb']
      exact Nat.floor_le (div_nonneg h0 hb'.le)
  have h2 : (lastLen0 M : ℝ) ≤ lastLen M := by
    unfold lastLen0
    exact_mod_cast Nat.div_le_self _ _
  refine h2.trans (h1.trans_eq ?_)
  rw [cand_dPow hM, ← Real.rpow_one_add' hM.le (by norm_num)]
  congr 1
  norm_num

/-- The weight row: `2K^{.02}D^{1/320000}B(S) + 1 ≤ K^{1.1}`. -/
private theorem cand_weight_row (hM1 : 1 ≤ M) (hC : 1 ≤ C) (hH : 1 ≤ H)
    (hK : M ^ (1 - 2 / 10 ^ 8 : ℝ) ≤ K) (h1 : M / Real.log M ≤ C * K)
    (hp : p ≤ C * (M / Real.log M)) (h5 : 2 * C ^ 2 * H + 1 ≤ M ^ (0.03 : ℝ)) :
    2 * (K ^ (0.02 : ℝ) * dPow M (1 / 320000) * (H * p)) + 1 ≤ K ^ (1.1 : ℝ) := by
  have hM : 0 < M := by linarith
  have hK2 : M ^ (1 / 2 : ℝ) ≤ K :=
    (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans hK
  have hK1 : 1 ≤ K := (Real.one_le_rpow hM1 (by norm_num)).trans hK2
  have hK0 : 0 < K := by linarith
  have hd : dPow M (1 / 320000) ≤ K ^ (0.02 : ℝ) := by
    rw [cand_dPow hM]
    refine (Real.rpow_le_rpow_of_exponent_le hM1
      (by norm_num : (1 / 320000 / 10000 : ℝ) ≤ 1 / 2 * 0.02)).trans ?_
    rw [Real.rpow_mul hM.le]
    exact Real.rpow_le_rpow (by positivity) hK2 (by norm_num)
  have hm : M ^ (0.03 : ℝ) ≤ K ^ (0.06 : ℝ) := by
    rw [show (0.03 : ℝ) = 1 / 2 * 0.06 by norm_num, Real.rpow_mul hM.le]
    exact Real.rpow_le_rpow (by positivity) hK2 (by norm_num)
  have hpK : H * p ≤ H * (C ^ 2 * K) := by
    refine mul_le_mul_of_nonneg_left (hp.trans ?_) (by linarith)
    nlinarith
  have hd0 : 0 ≤ dPow M (1 / 320000) := Real.rpow_nonneg (Real.rpow_nonneg hM.le _) _
  have h104 : 1 ≤ K ^ (1.04 : ℝ) := Real.one_le_rpow hK1 (by norm_num)
  have e1 : K ^ (0.02 : ℝ) * K ^ (0.02 : ℝ) * K = K ^ (1.04 : ℝ) := by
    rw [← Real.rpow_add hK0, ← Real.rpow_add_one hK0.ne']
    norm_num
  have e2 : K ^ (0.06 : ℝ) * K ^ (1.04 : ℝ) = K ^ (1.1 : ℝ) := by
    rw [← Real.rpow_add hK0]
    norm_num
  calc 2 * (K ^ (0.02 : ℝ) * dPow M (1 / 320000) * (H * p)) + 1
      ≤ 2 * (K ^ (0.02 : ℝ) * dPow M (1 / 320000) * (H * (C ^ 2 * K))) + 1 := by gcongr
    _ ≤ 2 * (K ^ (0.02 : ℝ) * K ^ (0.02 : ℝ) * (H * (C ^ 2 * K))) + 1 := by gcongr
    _ = 2 * C ^ 2 * H * K ^ (1.04 : ℝ) + 1 := by rw [← e1]; ring
    _ ≤ (2 * C ^ 2 * H + 1) * K ^ (1.04 : ℝ) := by linarith
    _ ≤ K ^ (0.06 : ℝ) * K ^ (1.04 : ℝ) := by gcongr; exact h5.trans hm
    _ = _ := e2

/-- The size of the `M²` neighbourhood: at most `M^{D_2+6}`. -/
private theorem cand_card_row {D₂ a b : ℝ} (hM1 : 1 ≤ M) (hH : 0 ≤ H) (hp : p ≤ C * M)
    (ha : a ≤ H * p) (hb : b ≤ H * p) (h : 18 * H * C ≤ M) :
    M ^ D₂ * (a + b) * (2 * M ^ 2 + 1) ^ 2 ≤ M ^ (D₂ + 6) := by
  have hM : 0 < M := by linarith
  have hP : 0 < M ^ D₂ := Real.rpow_pos_of_pos hM _
  have h1 : a + b ≤ 2 * H * C * M := by nlinarith [mul_le_mul_of_nonneg_left hp hH]
  have h2 : (2 * M ^ 2 + 1) ^ 2 ≤ 9 * M ^ 4 := by nlinarith [one_le_pow₀ (n := 2) hM1]
  have h3 : M ^ (D₂ + 6) = M ^ D₂ * M ^ 6 := by
    rw [Real.rpow_add hM]
    norm_cast
  have h4 : (a + b) * (2 * M ^ 2 + 1) ^ 2 ≤ M ^ 6 := by
    have h5 : (a + b) * (2 * M ^ 2 + 1) ^ 2 ≤ 2 * H * C * M * (2 * M ^ 2 + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    by_cases h0 : 0 ≤ 2 * H * C * M
    · have h6 := mul_le_mul_of_nonneg_left h2 h0
      have h7 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ M ^ 5)
      nlinarith
    · have h6 : 2 * H * C * M * (2 * M ^ 2 + 1) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_le.1 h0).le (sq_nonneg _)
      have : 0 ≤ M ^ 6 := by positivity
      linarith
  rw [h3, mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 hP.le

/-- The diameter of a part, from the bounds along a walk. -/
private theorem cand_diam_row {D₂ C₁ T n d : ℝ} (hM : 4 ≤ M) (hΛ : 1 ≤ Real.log M)
    (hD : 10 ≤ D₂) (hC₁ : 1 ≤ C₁) (hT : 0 ≤ T) (hn : n ≤ H * C * M)
    (hHC : 10 * H * C + 4 ≤ M) (hHC0 : 0 ≤ H * C)
    (hd : d ≤ n * (Real.exp (11 * T) + 10 * (M ^ (30 * C₁) * Real.log M ^ 2))) :
    2 * M ^ 2 + d ≤ M ^ (30 * C₁ + D₂) * Real.exp (12 * T) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hP : 1 ≤ M ^ (30 * C₁) := Real.one_le_rpow hM1 (by linarith)
  have hE : 1 ≤ Real.exp (12 * T) := Real.one_le_exp (by linarith)
  have hE1 : Real.exp (11 * T) ≤ Real.exp (12 * T) := Real.exp_le_exp.2 (by linarith)
  have hL : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hM0).trans (by linarith)
  have hL2 : Real.log M ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by linarith) hL 2
  have h10 : M ^ 10 ≤ M ^ D₂ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num; exact hD)
  rw [Real.rpow_add hM0]
  set P := M ^ (30 * C₁)
  set E := Real.exp (12 * T)
  have hPE : 1 ≤ P * E := one_le_mul_of_one_le_of_one_le hP hE
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
  have h1 : Real.exp (11 * T) + 10 * (P * Real.log M ^ 2) ≤ 11 * M ^ 2 * (P * E) := by
    have a1 : Real.exp (11 * T) ≤ M ^ 2 * (P * E) := by
      calc Real.exp (11 * T) ≤ 1 * (1 * E) := by linarith
        _ ≤ M ^ 2 * (P * E) := by gcongr
    have a2 : P * Real.log M ^ 2 ≤ M ^ 2 * (P * E) := by
      calc P * Real.log M ^ 2 ≤ P * M ^ 2 := by gcongr
        _ = M ^ 2 * (P * 1) := by ring
        _ ≤ M ^ 2 * (P * E) := by gcongr
    linarith
  have h2 : d ≤ H * C * M * (11 * M ^ 2 * (P * E)) :=
    hd.trans (mul_le_mul hn h1 (by positivity) (by positivity))
  have h3 : 2 * M ^ 2 ≤ 2 * M ^ 2 * (P * E) := le_mul_of_one_le_right (by positivity) hPE
  have h4 : 2 * M ^ 2 + 11 * (H * C) * M ^ 3 ≤ M ^ 10 := by
    have b1 : 11 * (H * C) ≤ 2 * M := by linarith
    have b2 := mul_le_mul_of_nonneg_right b1 (by positivity : 0 ≤ M ^ 3)
    have b3 : M ^ 4 * 4 ≤ M ^ 10 := by
      calc M ^ 4 * 4 ≤ M ^ 4 * M ^ 6 := by
            gcongr
            exact hM.trans (le_self_pow₀ hM1 (by norm_num))
        _ = M ^ 10 := by ring
    have b4 : 2 * M ^ 2 ≤ 2 * M ^ 4 := by
      gcongr
      norm_num
    nlinarith
  calc 2 * M ^ 2 + d ≤ (2 * M ^ 2 + 11 * (H * C) * M ^ 3) * (P * E) := by nlinarith
    _ ≤ M ^ 10 * (P * E) := by gcongr
    _ ≤ M ^ D₂ * (P * E) := by gcongr
    _ = P * M ^ D₂ * E := by ring

/-- The distance row of survival at the levels `j ≥ 2`. -/
private theorem cand_far_row {C₁ T : ℝ} (hM : 0 < M) (hΛ : 1 ≤ Real.log M) (hC₁ : 20 ≤ C₁)
    (hT : C₁ * Real.log M ≤ T) : Real.exp (9.9 * T) + M ^ 2 ≤ Real.exp (10 * T) := by
  have h20 : 20 * Real.log M ≤ T := by nlinarith
  have h1 : Real.exp (10 * T) = Real.exp (9.9 * T) * Real.exp (0.1 * T) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : 2 ≤ Real.exp (0.1 * T) := by linarith [Real.add_one_le_exp (0.1 * T)]
  have h3 : M ^ 2 ≤ Real.exp (9.9 * T) := by
    have : M ^ 2 = Real.exp (2 * Real.log M) := by
      rw [two_mul, Real.exp_add, Real.exp_log hM, sq]
    rw [this]
    exact Real.exp_le_exp.2 (by linarith)
  rw [h1]
  nlinarith [Real.exp_pos (9.9 * T)]

/-- The distance row of survival at the first level. -/
private theorem cand_far_row_one {C₁ : ℝ} (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M) (hC₁ : 1 ≤ C₁) :
    Real.exp (9.9 * (C₁ * Real.log M)) + M ^ 2 ≤ 5 * (M ^ (30 * C₁) * Real.log M ^ 2) := by
  have hM0 : 0 < M := by linarith
  have h1 : Real.exp (9.9 * (C₁ * Real.log M)) ≤ M ^ (30 * C₁) := by
    rw [Real.rpow_def_of_pos hM0]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : M ^ 2 ≤ M ^ (30 * C₁) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num; linarith)
  have h3 : 1 ≤ Real.log M ^ 2 := one_le_pow₀ hΛ
  have h4 : M ^ (30 * C₁) ≤ M ^ (30 * C₁) * Real.log M ^ 2 :=
    le_mul_of_one_le_right (by positivity) h3
  have h5 : 0 ≤ M ^ (30 * C₁) := by positivity
  linarith

end Rows

/-! ### The candidates on a central evolution -/

section Host

variable {h : CenHost} {lo : LowPar} {pr : CenPar} {e M : ℝ}

/-- An accepted entry at `T_j` comes from a tested component that passes its tests. -/
private theorem cand_accepted (hc : CompOK h.R h.rs (h.gd pr M) pr.τ (pr.J M)) {j : ℕ}
    (hj : 1 ≤ j) (hjJ : j ≤ pr.J M) {ω : h.Ω} {x z : Site h.L}
    (hx : h.R.Δacc (j - 1) ω x z ≠ 0) :
    ∃ P, (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P ∧ Tests h.R h.rs pr.τ ω j P ∧
      (h.rs ω).Δ P x z ≠ 0 := by
  classical
  obtain ⟨-, -, hc⟩ := hc
  obtain ⟨hn, hc⟩ := hc j hj hjJ
  unfold LegRun.Δacc at hx
  rw [Matrix.sum_apply] at hx
  obtain ⟨c, hcm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨hcr, hacc⟩ := Finset.mem_filter.1 hcm
  rw [Finset.mem_range, hn] at hcr
  obtain ⟨P, hP⟩ : ∃ P, ((Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂))) P : ℕ) = c :=
    ⟨(Fintype.equivFin _).symm ⟨c, hcr⟩, by simp⟩
  obtain ⟨h1, h2, h3⟩ := hc P ω
  rw [hP] at h1 h2 h3
  by_cases he : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P
  · simp only [he, ite_true] at h1 h2
    have h4 := h3.1 hacc
    rw [h1, h2] at h4
    exact ⟨P, he, h4, by rwa [h1] at hne⟩
  · simp only [he, ite_false] at h1
    rw [h1] at hne
    exact absurd rfl hne

/-- A last component survives: a restoration at `T_j` is at distance at least `e^{9.9T_j}` from its
neighbourhood. -/
private theorem cand_survives (hok : h.OK lo pr e M) (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M)
    (hC₁ : 20 ≤ pr.C₁) (hRs : 1 ≤ pr.Rs) {ω : h.Ω} {S : Finset (TileIndex h.N₁ h.N₂)}
    (hS : S ∈ h.last pr M ω) : Survives h.R ω (tN h.R) (pr.J M + 1) (h.nb M ω S) := by
  classical
  intro j hj hjJ x z u hx hu
  have hM0 : 0 < M := by linarith
  have hjJ' : j ≤ pr.J M := by omega
  obtain ⟨y, hy, huy⟩ : ∃ y ∈ (h.rs ω).supp S, (torusDist u y : ℝ) ≤ M ^ 2 :=
    (Finset.mem_filter.1 hu).2
  obtain ⟨A', hA', hyA'⟩ := Finset.mem_biUnion.1 hy
  have hty : h.tile y = A' := (hok.resid ω A').2.2.1 y hyA'
  -- the restored supertile that holds `x`
  obtain ⟨P, hel, htest, A, hAP, htx⟩ : ∃ P, (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P ∧
      Tests h.R h.rs pr.τ ω j P ∧ ∃ A ∈ P, h.tile x = A := by
    rcases hx with hx | hx <;> obtain ⟨P, h1, h2, h3⟩ := cand_accepted hok.comp hj hjJ' hx <;>
      obtain ⟨A, hA, h4, h5⟩ := cand_change_supp (hok.resid ω) h3
    · exact ⟨P, h1, h2, A, hA, h4⟩
    · exact ⟨P, h1, h2, A, hA, h5⟩
  set D := h.gd pr M ω with hD
  set fail := failR h.R h.rs pr.τ ω with hfail
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨hPc, hPl⟩ := hel
  rw [Nat.add_sub_cancel] at hPc
  have hPout := graphs_subset hPc
  have hA'out : A' ∈ D.out fail (i + 1) :=
    D.graphs_out_anti fail hjJ' (graphs_subset (hS : S ∈ comps (D.act (D.Jt + 1)) _) hA')
  have hnot : ∀ B ∈ P, B ∉ D.out fail (i + 1) := by
    intro B hB hBo
    have h1 := ((D.graphs_mem_out_succ fail i).1 hBo).2
    rw [graphs_eq_compOf hPc hB] at h1
    exact h1.elim (fun h => h hPl) fun h => h htest
  have hne : A ≠ A' := fun h => hnot A hAP (h ▸ hA'out)
  have hnadj : ¬ (D.act (i + 1)).Adj A A' := by
    intro hadj
    have h1 := graphs_compOf_adj (hPout hAP) (D.graphs_out_anti fail (Nat.le_succ i) hA'out) hadj
    rw [graphs_eq_compOf hPc hAP] at h1
    exact hnot A' (h1 ▸ graphs_self_mem _ (D.graphs_out_anti fail (Nat.le_succ i) hA'out)) hA'out
  have hGa : ¬ (h.Ga (i + 1)).Adj A A' := fun hadj => hnadj (Or.inl hadj)
  have htri := cand_dist_tri x u y
  have ht : tN h.R (i + 1) = levelTime pr.C₁ pr.Rs M (i + 1) := hok.nodes.1 _ hj hjJ'
  have hC₁Λ : 0 ≤ pr.C₁ * Real.log M := by nlinarith
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · -- the first level: index distance at least 6
    rw [(hok.first A A').2] at hGa
    have h6 : (6 : ℝ) ≤ indexDist A A' := by
      have : ¬ indexDist A A' ≤ 5 := fun h => hGa ⟨hne, h⟩
      exact_mod_cast (by omega : 6 ≤ indexDist A A')
    have h1 := (hok.tiles A A' x y htx hty).1
    have h2 := cand_far_row_one hM hΛ (by linarith : 1 ≤ pr.C₁)
    have h3 : levelTime pr.C₁ pr.Rs M (0 + 1) = pr.C₁ * Real.log M := by simp [levelTime]
    have h4 : 5 * (M ^ (30 * pr.C₁) * Real.log M ^ 2) ≤
        ((indexDist A A' : ℝ) - 1) * (M ^ (30 * pr.C₁) * Real.log M ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [ht, h3]
    linarith
  · rw [((hok.edges (i + 1) (by omega) A A').2)] at hGa
    have h1 : Real.exp (10 * tN h.R (i + 1)) < torusDist x y := by
      by_contra hcon
      exact hGa ⟨hne, x, y, htx, hty, not_lt.1 hcon⟩
    have h2 : pr.C₁ * Real.log M ≤ tN h.R (i + 1) := by
      rw [ht]
      exact le_mul_of_one_le_right hC₁Λ (one_le_pow₀ hRs)
    have h3 := cand_far_row hM0 hΛ hC₁ h2
    linarith

/-- The distance of two sites of one part of `S` at level `j`. -/
private theorem cand_part_diam (hok : h.OK lo pr e M) (hΛ : 1 ≤ Real.log M) (hM : 1 ≤ M)
    {ω : h.Ω} {S : Finset (TileIndex h.N₁ h.N₂)} {j : ℕ} (hj : 1 ≤ j) (hT : 0 ≤ tN h.R j) :
    ∀ P ∈ comps ((h.gd pr M ω).act j) S, ∀ x z, h.tile x ∈ P → h.tile z ∈ P →
      (torusDist x z : ℝ) ≤ S.card *
        (Real.exp (11 * tN h.R j) + 10 * (M ^ (30 * pr.C₁) * Real.log M ^ 2)) := by
  intro P hP x z hx hz
  obtain ⟨p, hp⟩ := cand_comp_walk hP hx hz
  have hp' : (p.length : ℝ) + 1 ≤ S.card := by exact_mod_cast hp
  have hσ : 0 ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 := by positivity
  set σ := M ^ (30 * pr.C₁) * Real.log M ^ 2
  have hE := (Real.exp_pos (11 * tN h.R j)).le
  have hn : 0 ≤ (p.length : ℝ) := Nat.cast_nonneg _
  rcases hj.eq_or_lt with rfl | hj2
  · have h1 : indexDist (h.tile x) (h.tile z) ≤ 5 * p.length := by
      refine cand_walk_index (fun A B hAB => ?_) p
      rcases hAB with hAB | ⟨hAB, -⟩
      · exact ((hok.first A B).2.1 hAB).2
      · exact ((hok.first A B).1.1 hAB).2
    have h1' : (indexDist (h.tile x) (h.tile z) : ℝ) ≤ 5 * p.length := by exact_mod_cast h1
    refine ((hok.tiles _ _ x z rfl rfl).2).trans ?_
    calc 2 * ((indexDist (h.tile x) (h.tile z) : ℝ) + 1) * σ ≤ 2 * (5 * p.length + 1) * σ := by
          gcongr
      _ ≤ (p.length + 1) * (10 * σ) := by nlinarith
      _ ≤ S.card * (Real.exp (11 * tN h.R 1) + 10 * σ) := by gcongr; linarith
  · have h1 := cand_walk_dist h.tile (e := Real.exp (11 * tN h.R j)) (s := 2 * σ)
      (fun x z hxz => ?_) (fun A B hAB => ?_) p x z rfl rfl
    · refine h1.trans ?_
      calc 2 * σ + p.length * (Real.exp (11 * tN h.R j) + 2 * σ)
          ≤ (p.length + 1) * (Real.exp (11 * tN h.R j) + 10 * σ) := by nlinarith
        _ ≤ _ := by gcongr
    · have h2 := (hok.tiles _ _ x z rfl rfl).2
      rw [hxz, cand_index_self] at h2
      simpa using h2
    · rcases hAB with hAB | ⟨hAB, -⟩
      · obtain ⟨-, x, z, h1, h2, h3⟩ := (hok.edges j hj2 A B).2.1 hAB
        exact ⟨x, z, h1, h2, h3.trans (Real.exp_le_exp.2 (by linarith))⟩
      · obtain ⟨-, x, z, h1, h2, h3⟩ := (hok.edges j hj2 A B).1.1 hAB
        exact ⟨x, z, h1, h2, h3⟩

/-- The number `m_j` of parts allowed at level `j`. -/
def candidates_parts (pr : CenPar) (M : ℝ) (j : ℕ) : ℕ :=
  ⌊M * dPow M (-(74 / 100000)) / levelTime pr.C₁ pr.Rs M j⌋₊

/-- A site of the neighbourhood is near a site of a supertile of `S`. -/
private theorem cand_nb_near (hok : h.OK lo pr e M) {ω : h.Ω}
    {S : Finset (TileIndex h.N₁ h.N₂)} {x : Site h.L} (hx : x ∈ h.nb M ω S) :
    ∃ z, h.tile z ∈ S ∧ (torusDist x z : ℝ) ≤ M ^ 2 := by
  classical
  obtain ⟨z, hz, hxz⟩ : ∃ z ∈ (h.rs ω).supp S, (torusDist x z : ℝ) ≤ M ^ 2 :=
    (Finset.mem_filter.1 hx).2
  obtain ⟨A, hA, hzA⟩ := Finset.mem_biUnion.1 hz
  exact ⟨z, by rw [(hok.resid ω A).2.2.1 z hzA]; exact hA, hxz⟩

/-- The size of the neighbourhood. -/
private theorem cand_nb_card (h : CenHost) (M : ℝ) (ω : h.Ω) (S : Finset (TileIndex h.N₁ h.N₂)) :
    ((h.nb M ω S).card : ℝ) ≤ ((h.rs ω).supp S).card * (2 * M ^ 2 + 1) ^ 2 := by
  classical
  have h1 : h.nb M ω S ⊆ ((h.rs ω).supp S).biUnion fun z =>
      Finset.univ.filter fun x => (torusDist x z : ℝ) ≤ M ^ 2 := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ : ∃ z ∈ (h.rs ω).supp S, (torusDist x z : ℝ) ≤ M ^ 2 :=
      (Finset.mem_filter.1 hx).2
    exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxz⟩⟩
  have h2 : ((h.nb M ω S).card : ℝ) ≤ ∑ z ∈ (h.rs ω).supp S,
      ((Finset.univ.filter fun x => (torusDist x z : ℝ) ≤ M ^ 2).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
  refine h2.trans ((Finset.sum_le_sum fun z _ => cand_card_ball z (sq_nonneg M)).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The warm conditions of §32 on a candidate, and the bound of its weights at every site. -/
private theorem cand_warm (hok : h.OK lo pr e M) (hlo : lo.OK) (hC₁ : 1 ≤ pr.C₁)
    (hRs : 1 ≤ pr.Rs) (hH : 1 ≤ pr.H₃) (hΛ : 1 ≤ Real.log M)
    (h18 : 18 * pr.H₃ * (lo.Cq + 1) ≤ M) (h10 : 10 * pr.H₃ * (lo.Cq + 1) + 4 ≤ M)
    (hr : (lo.Cq + 1) * Real.log M ≤ M ^ (2 / 10 ^ 8 : ℝ))
    (hw : 2 * (lo.Cq + 1) ^ 2 * pr.H₃ + 1 ≤ M ^ (0.03 : ℝ)) {ω : h.Ω}
    {S : Finset (TileIndex h.N₁ h.N₂)} (hS : h.WarmCand pr M ω S) :
    CandOK (2 * lo.D₂) (30 * pr.C₁ + lo.D₂) (h.K M) M (tN h.R) (candidates_parts pr M) (pr.J M + 1)
        (h.nb M ω S) (h.w0 lo M ω S) ∧
      ∀ x, h.w0 lo M ω S x ≤ h.K M ^ (1.1 : ℝ) := by
  obtain ⟨-, -, -, hB, hcard, -, -, hparts, -⟩ := hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCq, -, -, hD₂, -⟩ := hlo
  obtain ⟨-, hr1, hr2, hp1, hp2⟩ := hok.range.1
  have hC : 1 ≤ lo.Cq + 1 := by linarith
  have hHC : 0 ≤ pr.H₃ * (lo.Cq + 1) := by positivity
  have hM4 : 4 ≤ M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hX : 0 < M / Real.log M := by positivity
  have hK0 : 0 ≤ h.K M := by
    by_contra hcon
    nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < lo.Cq + 1) (not_le.1 hcon)]
  have hKl := cand_K_lower hM0 hΛ hK0 hr1 hr
  have hrow := cand_weight_row hM1 hC hH hKl hr1 hp2 hw
  have hpM : pVol h.L ≤ (lo.Cq + 1) * M :=
    hp2.trans (mul_le_mul_of_nonneg_left (div_le_self hM0.le hΛ) (by linarith))
  have hcard' : (S.card : ℝ) ≤ pr.H₃ * pVol h.L :=
    hcard.trans (div_le_self (by positivity) hΛ)
  have hres := hok.resid ω
  -- the size of the neighbourhood
  have hF : ((h.nb M ω S).card : ℝ) ≤ M ^ (lo.D₂ + 6) := by
    refine (cand_nb_card h M ω S).trans (le_trans ?_
      (cand_card_row (D₂ := lo.D₂) hM1 (by linarith) hpM hcard' hB h18))
    exact mul_le_mul_of_nonneg_right (cand_supp_card hres S) (sq_nonneg _)
  -- the weights
  have hd : ∑ x, |(h.rs ω).d S x| ≤
      h.K M ^ (0.02 : ℝ) * dPow M (1 / 320000) * (pr.H₃ * pVol h.L) :=
    (cand_diag_sum hM0.le hK0 hres S).trans (mul_le_mul_of_nonneg_left hB
      (mul_nonneg (Real.rpow_nonneg hK0 _) (Real.rpow_nonneg (Real.rpow_nonneg hM0.le _) _)))
  have hδ : 0 ≤ M ^ (-(lo.D₂ + 17)) := Real.rpow_nonneg hM0.le _
  have hδF : M ^ (lo.D₂ + 6) * M ^ (-(lo.D₂ + 17)) ≤ 1 := by
    rw [← Real.rpow_add hM0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
  have hδ1 : M ^ (-(lo.D₂ + 17)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
  have hC₁Λ : 1 ≤ pr.C₁ * Real.log M := one_le_mul_of_one_le_of_one_le hC₁ hΛ
  refine ⟨⟨hF.trans (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)), fun x => ?_, ?_,
    fun j hj hjJ => ?_⟩, fun x => ?_⟩
  · exact add_nonneg (by positivity) hδ
  · unfold CenHost.w0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ x ∈ h.nb M ω S, |(h.rs ω).d S x| ≤ ∑ x, |(h.rs ω).d S x| :=
      Finset.sum_le_univ_sum_of_nonneg fun x => abs_nonneg _
    have h2 := (mul_le_mul_of_nonneg_right hF hδ).trans hδF
    linarith
  · have hjJ' : j ≤ pr.J M := by omega
    have hT := hok.nodes.1 j hj hjJ'
    have hT1 : 1 ≤ levelTime pr.C₁ pr.Rs M j :=
      one_le_mul_of_one_le_of_one_le hC₁Λ (one_le_pow₀ hRs)
    refine cand_covered h.tile (fun x hx => cand_nb_near hok hx)
      (cand_part_diam hok hΛ hM1 hj (by rw [hT]; linarith))
      (Nat.le_floor (hparts j hj hjJ')) ?_
    exact cand_diam_row hM4 hΛ hD₂ hC₁ (by rw [hT]; linarith)
      (hcard'.trans (by nlinarith)) h10 hHC le_rfl
  · have h1 : |(h.rs ω).d S x| ≤ ∑ x, |(h.rs ω).d S x| :=
      Finset.single_le_sum (f := fun x => |(h.rs ω).d S x|) (fun x _ => abs_nonneg _)
        (Finset.mem_univ x)
    unfold CenHost.w0
    linarith

private theorem cand_weight_meas {Ω α β : Type*} {m : MeasurableSpace Ω} (S : Finset α)
    (g : Ω → α → β → ℝ) (hg : ∀ A, Measurable fun ω => g ω A) (c : ℝ) :
    Measurable fun ω x => 2 * |∑ A ∈ S, g ω A x| + c := by
  refine measurable_pi_iff.2 fun x => ?_
  have h2 : Measurable fun ω => ∑ A ∈ S, g ω A x :=
    Finset.measurable_fun_sum _ fun A _ => (measurable_pi_apply x).comp (hg A)
  exact ((continuous_abs.measurable.comp h2).const_mul 2).add_const _

/-- The candidate support and the weights are functions of the warm history. -/
private theorem cand_warmMeas (hok : h.OK lo pr e M) (S : Finset (TileIndex h.N₁ h.N₂)) :
    WarmMeas h.R (fun ω => h.nb M ω S) fun ω => h.w0 lo M ω S := by
  classical
  obtain ⟨hw, -, -⟩ := hok.warmData
  constructor
  · intro F
    have h1 : {ω | h.nb M ω S = F} = ⋃ c ∈ {c : TileIndex h.N₁ h.N₂ → Finset (Site h.L) |
        (Finset.univ.filter fun x => ∃ z ∈ S.biUnion c, (torusDist x z : ℝ) ≤ M ^ 2) = F},
          ⋂ A, {ω | (h.rs ω).cells A = c A} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
      constructor
      · intro hF
        refine ⟨(h.rs ω).cells, ?_, fun A => rfl⟩
        rw [← hF]
        ext x
        simp [CenHost.nb, Resid.supp]
      · rintro ⟨c, hc, hA⟩
        obtain rfl : (h.rs ω).cells = c := funext hA
        rw [← hc]
        ext x
        simp [CenHost.nb, Resid.supp]
    rw [h1]
    exact MeasurableSet.biUnion (Set.to_countable _) fun c _ =>
      MeasurableSet.iInter fun A => (hw A).2.2.2 _
  · refine cand_weight_meas (m := gridPast (h.R.ret 0)) S (fun ω => (h.rs ω).dg) (fun A => ?_) _
    exact (hw A).2.2.1

/-- The central region of §32.1 with the parts of the candidates. -/
private theorem cand_region (hok : h.OK lo pr e M) (hCq : 1 ≤ lo.Cq) (hM : 0 < M)
    (hΛ : 1 ≤ Real.log M) (hC₁ : 1 ≤ pr.C₁) (hRs : 1 < pr.Rs) :
    GrowthRegion (lo.Cq + 1) pr.C₁ pr.Rs (h.K M) (pVol h.L) M
      (M ^ 2 * Dq M ^ (-0.0006 : ℝ)) (tN h.R) (candidates_parts pr M) (pr.J M + 1) := by
  have hC₁Λ : 1 ≤ pr.C₁ * Real.log M := one_le_mul_of_one_le_of_one_le hC₁ hΛ
  obtain ⟨hJ1, hJ2, hJ3⟩ := firstLevel_spec (C₁ := pr.C₁) (R := pr.Rs) (M := M)
    (θ := M * dPow M (-(136 / 100000))) (by linarith) hRs
  change 1 ≤ pr.J M at hJ1
  change _ ≤ levelTime pr.C₁ pr.Rs M (pr.J M) at hJ2
  change ∀ l, 1 ≤ l → l < pr.J M → _ at hJ3
  obtain ⟨hT, hTl, -⟩ := hok.nodes
  have e1 : Dq M ^ (-0.00136 : ℝ) = dPow M (-(136 / 100000)) := by
    rw [cand_Dq]
    norm_num
  have e2 : Dq M ^ (-0.0001 : ℝ) = dPow M (-(1 / 10000)) := by
    rw [cand_Dq]
    norm_num
  have e3 : Dq M ^ (-0.00074 : ℝ) = dPow M (-(74 / 100000)) := by
    rw [cand_Dq]
    norm_num
  have hY : 0 ≤ M * dPow M (-(74 / 100000)) :=
    mul_nonneg hM.le (Real.rpow_nonneg (Real.rpow_nonneg hM.le _) _)
  have hl : ∀ j, 1 ≤ levelTime pr.C₁ pr.Rs M j := fun j =>
    one_le_mul_of_one_le_of_one_le hC₁Λ (one_le_pow₀ hRs.le)
  have hm : ∀ j, (candidates_parts pr M j : ℝ) ≤
      M * dPow M (-(74 / 100000)) / levelTime pr.C₁ pr.Rs M j := fun j =>
    Nat.floor_le (div_nonneg hY (by linarith [hl j]))
  have hCc : ∀ y : ℝ, 0 ≤ y → y ≤ (lo.Cq + 1) * y := fun y hy =>
    le_mul_of_one_le_left hy (by linarith)
  refine Or.inl ⟨⟨by omega, hok.range.1.2.2.1, fun j hj hjl => hT j hj (by omega),
    fun j hj hjl => ?_, ?_, ?_, ?_, fun j hj hjl => ?_⟩, rfl⟩
  · rw [hT j hj (by omega), e1]
    exact hJ3 j hj (by omega)
  · rw [Nat.add_sub_cancel, hT _ hJ1 le_rfl, e1]
    exact hJ2
  · rw [hTl, e2]
    rfl
  · rw [e3]
    exact (hm 1).trans ((div_le_self hY (hl 1)).trans (hCc _ hY))
  · rw [e3, hT j (by omega) (by omega)]
    exact (hm j).trans (hCc _ (div_nonneg hY (by linarith [hl j])))

/-- The run premises of §32. -/
private theorem cand_runBase (hok : h.OK lo pr e M) (hCq : 1 ≤ lo.Cq) (hM : 0 < M)
    (hk : 600 ≤ pr.k) (hH : 1 ≤ pr.H₂) : ∃ Ng : ℝ,
    RunBase (pr.grow lo) pr.AF pr.N0 lo.pow h.R Ng M (tN h.R) h.sc (pr.J M + 1) := by
  obtain ⟨Ng, hN⟩ := hok.hyps
  obtain ⟨hΛ, hr1, hr2, -, -⟩ := hok.range.1
  have hγ : 1 / (h.R.leg 0).γ = h.K M := by rw [hok.scale.2, one_div_one_div]
  refine ⟨Ng, hok.coh, hN, fun i => rfl, hok.nodes.2.2.le, fun i => ⟨?_, ?_⟩, hΛ, ?_, ?_⟩
  · rw [hok.sched.1 i]
    obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, -, -, v12, v13⟩ :=
      refSched_valid (k := 4 * pr.k) (δ := 1 / pr.H₂) (Amax := pr.H₂) (by omega)
        (by positivity) hH
    exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, le_rfl, fun _ => hH, v12, v13⟩
  · rw [hok.sched.1 i]
    rfl
  · rw [hγ]
    exact hr1
  · rw [hγ]
    exact hr2.trans (mul_le_mul_of_nonneg_left (div_le_self hM.le hΛ) (by linarith))

end Host

/-- The bounds of a candidate, at the low data of the start with the four ceilings. -/
theorem inner_candOK_mid (lo : LowPar) (hlo : lo.OK) : InLow fun kt sl c cx pr e M =>
    ∀ h : CenHost, h.OK (lo.mid kt sl c cx pr.H₂) pr e M →
    ∃ (m : ℕ → ℕ) (Ng : ℝ),
      GrowthRegion ((lo.mid kt sl c cx pr.H₂).Cq + 1) pr.C₁ pr.Rs (h.K M) (pVol h.L) M
        (M ^ 2 * Dq M ^ (-0.0006 : ℝ)) (tN h.R) m (pr.J M + 1) ∧
      RunBase (pr.grow (lo.mid kt sl c cx pr.H₂)) pr.AF pr.N0 (lo.mid kt sl c cx pr.H₂).pow h.R Ng
      M (tN h.R) h.sc (pr.J M + 1) ∧
      (∀ S, WarmMeas h.R (fun ω => h.nb M ω S) fun ω => h.w0 (lo.mid kt sl c cx pr.H₂) M ω S) ∧
      ∀ ω S, h.WarmCand pr M ω S →
        CandOK (2 * (lo.mid kt sl c cx pr.H₂).D₂) (30 * pr.C₁ + (lo.mid kt sl c cx pr.H₂).D₂) (h.K
        M) M (tN h.R) m (pr.J M + 1) (h.nb M ω S)
          (h.w0 (lo.mid kt sl c cx pr.H₂) M ω S) ∧
        (∀ x, h.w0 (lo.mid kt sl c cx pr.H₂) M ω S x ≤ h.K M ^ (1.1 : ℝ)) ∧
        (S ∈ h.last pr M ω → Survives h.R ω (tN h.R) (pr.J M + 1) (h.nb M ω S)) := by
  unfold InLow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with kt hkt
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with sl hsl
  filter_upwards [eventually_ge_atTop (2 * kt)] with c hckt
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with cx hcx
  unfold InOrder
  filter_upwards [eventually_ge_atTop 600] with k hk
  refine Eventually.of_forall fun H₁ => Eventually.of_forall fun τ =>
    Eventually.of_forall fun α => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ hH₂
  replace hlo := hlo.mid (cx := cx) hkt hsl hckt hcx hH₂
  refine Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_ge_atTop (20 : ℝ)] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with Rs hRs
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₃ hH₃ e _
  refine Eventually.of_forall fun cv => Eventually.of_forall fun AF => Eventually.of_forall
    fun N0 => ?_
  filter_upwards [cand_large (lo.Cq + 1) H₃] with M ⟨hΛ, h18, h10, hr, hw⟩ h hok
  have hCq : 1 ≤ lo.Cq := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCq, -⟩ := hlo
    exact hCq
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 10 * H₃ * (lo.Cq + 1) := by positivity
    linarith
  obtain ⟨Ng, hrun⟩ := cand_runBase hok hCq (by linarith) hk hH₂
  refine ⟨_, Ng, cand_region hok hCq (by linarith) hΛ (by change 1 ≤ C₁; linarith)
    (by change 1 < Rs; linarith), hrun, cand_warmMeas hok, fun ω S hS => ?_⟩
  obtain ⟨h1, h2⟩ := cand_warm hok hlo (by change 1 ≤ C₁; linarith) (by change 1 ≤ Rs; linarith)
    hH₃ hΛ h18 h10 hr hw hS
  exact ⟨h1, h2, cand_survives hok hM1 hΛ hC₁ (by change 1 ≤ Rs; linarith)⟩

/-- The bounds of a candidate, §33.5. -/
theorem inner_candOK' (lo : LowPar) (hlo : lo.OK) : ForHosts' lo fun lo pr _ M h =>
    ∃ (m : ℕ → ℕ) (Ng : ℝ),
      GrowthRegion (lo.Cq + 1) pr.C₁ pr.Rs (h.K M) (pVol h.L) M
        (M ^ 2 * Dq M ^ (-0.0006 : ℝ)) (tN h.R) m (pr.J M + 1) ∧
      RunBase (pr.grow lo) pr.AF pr.N0 lo.pow h.R Ng M (tN h.R) h.sc (pr.J M + 1) ∧
      (∀ S, WarmMeas h.R (fun ω => h.nb M ω S) fun ω => h.w0 lo M ω S) ∧
      ∀ ω S, h.WarmCand pr M ω S →
        CandOK (2 * lo.D₂) (30 * pr.C₁ + lo.D₂) (h.K M) M (tN h.R) m (pr.J M + 1) (h.nb M ω S)
          (h.w0 lo M ω S) ∧
        (∀ x, h.w0 lo M ω S x ≤ h.K M ^ (1.1 : ℝ)) ∧
        (S ∈ h.last pr M ω → Survives h.R ω (tN h.R) (pr.J M + 1) (h.nb M ω S)) := by
  exact InLow.of_mid (Q := fun lo pr _ M h =>
    ∃ (m : ℕ → ℕ) (Ng : ℝ),
      GrowthRegion (lo.Cq + 1) pr.C₁ pr.Rs (h.K M) (pVol h.L) M
        (M ^ 2 * Dq M ^ (-0.0006 : ℝ)) (tN h.R) m (pr.J M + 1) ∧
      RunBase (pr.grow lo) pr.AF pr.N0 lo.pow h.R Ng M (tN h.R) h.sc (pr.J M + 1) ∧
      (∀ S, WarmMeas h.R (fun ω => h.nb M ω S) fun ω => h.w0 lo M ω S) ∧
      ∀ ω S, h.WarmCand pr M ω S →
        CandOK (2 * lo.D₂) (30 * pr.C₁ + lo.D₂) (h.K M) M (tN h.R) m (pr.J M + 1) (h.nb M ω S)
          (h.w0 lo M ω S) ∧
        (∀ x, h.w0 lo M ω S x ≤ h.K M ^ (1.1 : ℝ)) ∧
        (S ∈ h.last pr M ω → Survives h.R ω (tN h.R) (pr.J M + 1) (h.nb M ω S))) hlo
    (inner_candOK_mid lo hlo)

/-- The parameters of §32 of the evolution are admissible. -/
private theorem cand_grow_ok {lo : LowPar} (hlo : lo.OK) {pr : CenPar} (hk : 600 ≤ pr.k)
    (hH : 1 ≤ pr.H₂) : (pr.grow lo).OK := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, -, -, -, -, -, -, -, -, a16, -⟩ := hlo
  exact ⟨a1, a2, a3, a4, by change lo.κm ≤ lo.κp; linarith, by change 0 < 1 / pr.H₂; positivity,
    (div_le_one (by linarith)).2 hH, by change 600 ≤ 4 * pr.k; omega, hH, hH, hH, hH,
    by change 1 ≤ lo.Cq + 1; linarith⟩

/-- The exterior budget of §32 at `T` gives (33.10) [low:I:6]. -/
private theorem cand_extGood {h : CenHost} {lo : LowPar} {pr : CenPar} {M : ℝ} {ω : h.Ω}
    {S : Finset (TileIndex h.N₁ h.N₂)} (hM : 0 ≤ M) (hk : (lastLen0 M : ℝ) ≤ h.K M)
    (hw : ∀ x, h.w0 lo M ω S x ≤ h.K M ^ (1.1 : ℝ))
    (hreq : RequiredFact (h.K M) (M ^ 2 * Dq M ^ (-0.0006 : ℝ)) h.R ω (pr.J M + 1)
      (h.nb M ω S) (h.w0 lo M ω S)) : h.ExtGood lo pr M ω S := by
  intro x₀ N e he hx hN
  have h0 : ∀ x, 0 ≤ h.w0 lo M ω S x := fun x =>
    add_nonneg (by positivity) (Real.rpow_nonneg hM _)
  have h1 := hreq x₀ N e (fun i => h.w0 lo M ω S (e i)) ⟨he, fun i => ⟨h0 _, ?_⟩⟩ _ hN hk
  · have e1 : Dq M ^ (-0.0006 : ℝ) = dPow M (-(6 / 10000)) := by
      rw [cand_Dq]
      norm_num
    rw [e1] at h1
    exact h1
  · by_cases hF : e i ∈ h.nb M ω S
    · exact Or.inl ⟨hF, le_rfl⟩
    · have h2 := (hx i).resolve_left hF
      exact Or.inr ⟨h2, h2 ▸ hF, hw _⟩

/-- (33.10) [low:I:6] for every last component and every extra site. -/
theorem inner_exterior' (lo : LowPar) (hlo : lo.OK) 
    (hS : ∀ (p : RespPar) (D : ℝ), p.OK → 0 < D → RespSingularStmt p D) :
    ForHosts' lo fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ h.GrowGood lo pr M ω ∧
      ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ ¬ h.ExtGood lo pr M ω S} ≤ h.small := by
  refine InLow.of_mid (Q := fun lo pr _ M h => h.μ {ω | ω ∈ h.warm ∧ h.GrowGood lo pr M ω ∧
      ∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ ¬ h.ExtGood lo pr M ω S} ≤ h.small) hlo ?_
  have hcand := inner_candOK_mid lo hlo
  unfold InLow at hcand ⊢
  filter_upwards [hcand, eventually_ge_atTop (1 : ℝ)] with kt hc hkt
  filter_upwards [hc, eventually_ge_atTop (1 : ℝ)] with sl hc hsl
  filter_upwards [hc, eventually_ge_atTop (2 * kt)] with c hc hckt
  filter_upwards [hc, eventually_ge_atTop (1 : ℝ)] with cx hc hcx
  unfold InOrder at hc ⊢
  filter_upwards [hc, eventually_ge_atTop 600] with k hc hk
  filter_upwards [hc] with H₁ hc
  filter_upwards [hc] with τ hc
  filter_upwards [hc] with α hc
  filter_upwards [hc, eventually_ge_atTop (1 : ℝ)] with H₂ hc hH₂
  replace hlo := hlo.mid (cx := cx) hkt hsl hckt hcx hH₂
  set lo' := lo.mid kt sl c cx H₂ with hlo'
  clear_value lo'
  filter_upwards [hc] with Hs hc
  filter_upwards [hc, eventually_ge_atTop (2 : ℝ)] with C₁ hc hC₁
  filter_upwards [hc] with D₁ hc
  have hCq : 1 ≤ lo'.Cq := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCq, -⟩ := hlo
    exact hCq
  have hD₂ : 10 ≤ lo'.D₂ := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hD₂, -⟩ := hlo
    exact hD₂
  have hCF : 0 ≤ lo'.CF := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCF, -⟩ := hlo
    exact hCF
  have hcount : ∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (p : ℝ),
      1 + Real.log ((m₁ : ℝ) * m₂) ≤ p → 0 ≤ p →
      (({S : Finset (TileIndex m₁ m₂) | S.Nonempty ∧ treeCost S ≤ 83 * p}.ncard : ℕ) : ℝ) ≤
        Real.exp (lo'.CF * p) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hlo
    exact h
  let gp : GrowPar := ⟨lo'.gp, lo'.aH, lo'.κm, lo'.κp, 1 / H₂, 1, lo'.Kt, lo'.Kt, lo'.Kt, 4 * k,
    H₂, H₂, H₂, H₂, H₂, lo'.Cq + 1⟩
  have hgp : gp.OK := cand_grow_ok (pr := ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, 0, 0, 0, 0, 0, 0, 0⟩) hlo
    hk hH₂
  obtain ⟨Rs0, -, HG⟩ := growth_required gp hgp H₂ hH₂
    (fun D hD => lowE1_of_resp hS plateau_stop gp hgp H₂ hH₂ D hD)
    C₁ (2 * lo'.D₂) (30 * C₁ + lo'.D₂) (lo'.Cq + 1) 88 lo'.CF hC₁ (by linarith) (by linarith)
    (by linarith) (by norm_num) hCF
  filter_upwards [hc, eventually_ge_atTop Rs0] with Rs hc hRs
  obtain ⟨cvol, hcvol, AF0, HG⟩ := HG Rs hRs
  filter_upwards [hc] with c₂ hc
  filter_upwards [hc] with c₃ hc
  filter_upwards [hc] with H₃ hc e he
  filter_upwards [hc e he, Ioc_mem_nhdsGT hcvol] with cv hc hcv
  filter_upwards [hc, eventually_ge_atTop AF0] with AF hc hAF
  obtain ⟨N0', M0, HG⟩ := HG AF hAF
  filter_upwards [hc, eventually_ge_atTop N0'] with N0 hc hN0
  filter_upwards [hc, eventually_ge_atTop M0, cand_large (lo'.Cq + 1) 1, eventually_ge_atTop 1]
    with M hc hM0 ⟨hΛ, _, _, hr, _⟩ hM1 h hok
  obtain ⟨m, Ng, hreg, hrun, hmeas, hcandS⟩ := hc h hok
  set pr : CenPar := ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ with hpr
  have hM : 0 < M := by linarith
  have hγ : 1 / (h.R.leg 0).γ = h.K M := by rw [hok.scale.2, one_div_one_div]
  have hK0 : 0 ≤ h.K M := by
    have h1 := hok.range.1.2.1
    have h2 : 0 < M / Real.log M := by positivity
    by_contra hcon
    nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < lo'.Cq + 1) (not_le.1 hcon)]
  have hk0 : (lastLen0 M : ℝ) ≤ h.K M :=
    cand_len_le hM (cand_K_lower hM hΛ hK0 hok.range.1.2.1 hr)
  have hp0 : 1 ≤ pVol h.L := hok.range.1.2.2.2.1
  classical
  have hcard : (Fintype.card {S : Finset (TileIndex h.N₁ h.N₂) //
      S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L} : ℝ) ≤ Real.exp (lo'.CF * pVol h.L) := by
    have h1 := hcount h.N₁ h.N₂ (pVol h.L) (by
      unfold pVol
      have h2 : (0 : ℝ) < (h.N₁ : ℝ) * h.N₂ := by
        have a := Nat.pos_of_ne_zero (NeZero.ne h.N₁)
        have b := Nat.pos_of_ne_zero (NeZero.ne h.N₂)
        positivity
      linarith [Real.log_le_log h2 hok.count]) (by linarith)
    rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h1
  have key := HG h.L h.n h.Ωs h.P h.R Ng M (M ^ 2 * Dq M ^ (-0.0006 : ℝ)) (tN h.R) h.sc h.Gl
    {pr.J M + 1} m {S : Finset (TileIndex h.N₁ h.N₂) // S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L}
    (fun S ω => h.nb M ω S.val) (fun S ω => h.w0 lo' M ω S.val) hM0
    (by
      rw [hγ]
      exact hok.vol.1.trans (mul_le_mul_of_nonneg_right hcv.2 hK0))
    (by simp)
    (by
      intro ell hell
      rw [Finset.mem_singleton.1 hell, hγ]
      refine ⟨runBase_mono hN0 hrun, hreg, ?_⟩
      rw [hok.nodes.2.1]
      linarith [hok.vol.2])
    hcard (fun S => hmeas S.val)
    (fun j s => by
      rw [hok.sched.1 j]
      exact le_rfl)
  rw [hγ] at key
  refine (measure_mono ?_).trans (key.trans ?_)
  · rintro ω ⟨-, hG, S, hSl, hSc, hSe⟩
    obtain ⟨h1, h2, h3⟩ := hcandS ω S hSc
    exact ⟨_, Finset.mem_singleton_self _, hG.1, ⟨S, hSc.1, hSc.2.2.1⟩, h1, h3 hSl,
      fun hreq => hSe (cand_extGood hM.le hk0 h2 hreq)⟩
  · refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le ?_ (by norm_num))
    have : 1 ≤ h.L := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    exact one_le_pow₀ (by exact_mod_cast this)

end Anderson2D.Inner
