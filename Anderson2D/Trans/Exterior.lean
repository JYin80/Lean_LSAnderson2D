module

public import Anderson2D.Growth.Required
public import Anderson2D.Trans.Host
public import Anderson2D.Trans.LowOrder
public import Anderson2D.Trans.Prefix
public import Anderson2D.Trans.Rows
public import Anderson2D.Trans.Run

/-!
# The exterior budget at a round

A tested part meets the conditions of §32 with the covers (34.10) [trn:covers], and its exterior
budget is at most `M²D^{−.3}`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.PathWarm Anderson2D.Stage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-! ### Distances on the torus and on the supertiles -/

section Dist

private theorem exterior_cyc_eq {n : ℕ} [NeZero n] (x y : ZMod n) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private theorem exterior_cyc_comm {n : ℕ} [NeZero n] (a b : ZMod n) :
    cyclicDist a b = cyclicDist b a := by
  rw [exterior_cyc_eq, exterior_cyc_eq, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

private theorem exterior_cyc_triangle {n : ℕ} [NeZero n] (a b c : ZMod n) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [exterior_cyc_eq, exterior_cyc_eq, exterior_cyc_eq]
  have h := ZMod.natAbs_min_of_le_div_two n (a - b + ((b - c).valMinAbs : ℤ)).valMinAbs
    ((a - b).valMinAbs + (b - c).valMinAbs) (by push_cast [ZMod.coe_valMinAbs]; rfl)
    (ZMod.natAbs_valMinAbs_le _)
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

private theorem exterior_dist_comm {L : ℕ} [NeZero L] (x y : Site L) :
    torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, exterior_cyc_comm x.1, exterior_cyc_comm x.2]

private theorem exterior_dist_tri {L : ℕ} [NeZero L] (x y z : Site L) :
    (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by
  have h1 := exterior_cyc_triangle x.1 y.1 z.1
  have h2 := exterior_cyc_triangle x.2 y.2 z.2
  have h : torusDist x z ≤ torusDist x y + torusDist y z := by
    simp only [torusDist]
    omega
  exact_mod_cast h

private theorem exterior_index_self {n₁ n₂ : ℕ} (A : TileIndex n₁ n₂) :
    indexDist A A = 0 := by
  simp [indexDist, cyclicDist]

private theorem exterior_index_tri {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (A B C : TileIndex n₁ n₂) :
    indexDist A C ≤ indexDist A B + indexDist B C := by
  have h1 := exterior_cyc_triangle A.1 B.1 C.1
  have h2 := exterior_cyc_triangle A.2 B.2 C.2
  simp only [indexDist]
  omega

/-- A ball of radius `r` has at most `(2r + 1)²` sites. -/
private theorem exterior_card_ball {L : ℕ} [NeZero L] (z : Site L) {r : ℝ} (hr : 0 ≤ r) :
    ((Finset.univ.filter fun x : Site L => (torusDist x z : ℝ) ≤ r).card : ℝ) ≤
      (2 * r + 1) ^ 2 := by
  have hcyc : ∀ (a : ZMod L) (k : ℕ),
      (Finset.univ.filter fun x : ZMod L => cyclicDist x a ≤ k).card ≤ 2 * k + 1 := by
    intro a k
    have hsub : (Finset.univ.filter fun x : ZMod L => cyclicDist x a ≤ k) ⊆
        (Finset.Icc (-(k : ℤ)) k).image fun i : ℤ => a + (i : ZMod L) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, exterior_cyc_eq] at hx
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
private theorem exterior_walk_dist {L : ℕ} [NeZero L] {α : Type*} {G : SimpleGraph α}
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
    have h3 := exterior_dist_tri x u z
    have h4 := exterior_dist_tri u v z
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    linarith

/-- The index distance along a walk of supertiles. -/
private theorem exterior_walk_index {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {G : SimpleGraph (TileIndex n₁ n₂)} (hG : ∀ a b, G.Adj a b → indexDist a b ≤ 5)
    {a b : TileIndex n₁ n₂} (p : G.Walk a b) : indexDist a b ≤ 5 * p.length := by
  induction p with
  | nil => simp [exterior_index_self]
  | @cons a b c h p ih =>
    have h1 := hG _ _ h
    have h2 := exterior_index_tri a b c
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- Two vertices of one component are joined by a walk shorter than the number of vertices. -/
private theorem exterior_comp_walk {α : Type*} {G : SimpleGraph α} {S P : Finset α}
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
private theorem exterior_covered {L : ℕ} [NeZero L] {α : Type*} (tile : Site L → α)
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
    have h3 := exterior_dist_tri x (z x) y
    have h4 := exterior_dist_tri (z x) (z y) y
    have h5 := hz y hy
    rw [exterior_dist_comm] at h5
    linarith [hz x hx]

end Dist

/-! ### The residuals of a set of supertiles -/

section Residuals

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ}

/-- The number of nonzero cells of `S`. -/
private theorem exterior_supp_card {D₂ M K : ℝ} {tile : Site L → TileIndex N₁ N₂}
    {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂} (h : ResidOK D₂ M K tile C r)
    (S : Finset (TileIndex N₁ N₂)) :
    ((r.supp S).card : ℝ) ≤ M ^ D₂ * ((S.card : ℝ) + ∑ A ∈ S, r.B A) := by
  have h1 : ((r.supp S).card : ℝ) ≤ ∑ A ∈ S, ((r.cells A).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  refine h1.trans ((Finset.sum_le_sum fun A _ => (h A).2.2.2.2.2.2.2.2.1).trans_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The `ℓ¹` norm of the installed diagonal of `S`: only marked supertiles contribute. -/
private theorem exterior_diag_sum {D₂ M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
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
private theorem exterior_change_supp {D₂ M K : ℝ} {tile : Site L → TileIndex N₁ N₂}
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

private theorem exterior_dPow {M : ℝ} (hM : 0 < M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM.le]
  congr 1
  ring

private theorem exterior_Dq (M x : ℝ) : Dq M ^ x = dPow M x := rfl

/-- The lower bounds on `M`, after all other constants. -/
private theorem exterior_large (C H : ℝ) : ∀ᶠ M : ℝ in atTop, 1 ≤ Real.log M ∧ 18 * H * C ≤ M ∧
    10 * H * C + 4 ≤ M ∧ C * Real.log M ≤ M ^ (2 / 10 ^ 8 : ℝ) ∧
    2 * C * H + 1 ≤ M ^ (0.025 : ℝ) := by
  have hr : (0 : ℝ) < 2 / 10 ^ 8 := by norm_num
  have hC : (0 : ℝ) < |C| + 1 := by positivity
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (18 * H * C),
    eventually_ge_atTop (10 * H * C + 4), eventually_ge_atTop (0 : ℝ),
    (isLittleO_log_rpow_atTop hr).bound (one_div_pos.2 hC),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.025)).eventually_ge_atTop (2 * C * H + 1)]
    with M h1 h2 h3 h0 h4 h5
  refine ⟨h1, h2, h3, ?_, h5⟩
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg h0 _), one_div,
    inv_mul_eq_div, le_div_iff₀ hC] at h4
  have := mul_le_mul_of_nonneg_left (le_abs_self C) (show 0 ≤ Real.log M by linarith)
  nlinarith

variable {C H M K p : ℝ}

/-- `M^{1-2·10^{-8}} ≤ K`. -/
private theorem exterior_K_lower (hM : 0 < M) (hΛ : 1 ≤ Real.log M) (hK : 0 ≤ K)
    (h1 : M / Real.log M ≤ C * K) (h2 : C * Real.log M ≤ M ^ (2 / 10 ^ 8 : ℝ)) :
    M ^ (1 - 2 / 10 ^ 8 : ℝ) ≤ K := by
  have hp : 0 < M ^ (2 / 10 ^ 8 : ℝ) := Real.rpow_pos_of_pos hM _
  rw [div_le_iff₀ (by linarith)] at h1
  have h3 : M ^ (1 - 2 / 10 ^ 8 : ℝ) * M ^ (2 / 10 ^ 8 : ℝ) = M := by
    rw [← Real.rpow_add hM, sub_add_cancel, Real.rpow_one]
  refine le_of_mul_le_mul_right ?_ hp
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h2 hK]

/-- The weight row: `2K^{.02}D^{1/320000}B(S) + 1 ≤ K^{1.1}` for `B(S) ≤ Hp`, `p ≤ CM`. -/
private theorem exterior_weight_row (hM1 : 1 ≤ M) (hC : 1 ≤ C) (hH : 1 ≤ H)
    (hK : M ^ (1 - 2 / 10 ^ 8 : ℝ) ≤ K) (hp : p ≤ C * M)
    (h5 : 2 * C * H + 1 ≤ M ^ (0.025 : ℝ)) :
    2 * (K ^ (0.02 : ℝ) * dPow M (1 / 320000) * (H * p)) + 1 ≤ K ^ (1.1 : ℝ) := by
  have hM : 0 < M := by linarith
  have hK2 : M ^ (1 / 2 : ℝ) ≤ K :=
    (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans hK
  have hK1 : 1 ≤ K := (Real.one_le_rpow hM1 (by norm_num)).trans hK2
  have hK0 : 0 < K := by linarith
  have hd : dPow M (1 / 320000) ≤ K ^ (0.02 : ℝ) := by
    rw [exterior_dPow hM]
    refine (Real.rpow_le_rpow_of_exponent_le hM1
      (by norm_num : (1 / 320000 / 10000 : ℝ) ≤ 1 / 2 * 0.02)).trans ?_
    rw [Real.rpow_mul hM.le]
    exact Real.rpow_le_rpow (by positivity) hK2 (by norm_num)
  have hm : M ^ (0.025 : ℝ) ≤ K ^ (0.05 : ℝ) := by
    rw [show (0.025 : ℝ) = 1 / 2 * 0.05 by norm_num, Real.rpow_mul hM.le]
    exact Real.rpow_le_rpow (by positivity) hK2 (by norm_num)
  have hMK : M ≤ K ^ (0.01 : ℝ) * K := by
    have e : M = M ^ (2 / 10 ^ 8 : ℝ) * M ^ (1 - 2 / 10 ^ 8 : ℝ) := by
      rw [← Real.rpow_add hM, add_sub_cancel, Real.rpow_one]
    have h1 : M ^ (2 / 10 ^ 8 : ℝ) ≤ K ^ (0.01 : ℝ) := by
      refine (Real.rpow_le_rpow_of_exponent_le hM1
        (by norm_num : (2 / 10 ^ 8 : ℝ) ≤ 1 / 2 * 0.01)).trans ?_
      rw [Real.rpow_mul hM.le]
      exact Real.rpow_le_rpow (by positivity) hK2 (by norm_num)
    calc M = M ^ (2 / 10 ^ 8 : ℝ) * M ^ (1 - 2 / 10 ^ 8 : ℝ) := e
      _ ≤ K ^ (0.01 : ℝ) * K := mul_le_mul h1 hK (by positivity) (by positivity)
  have hpK : H * p ≤ H * (C * (K ^ (0.01 : ℝ) * K)) :=
    mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hMK (by linarith)))
      (by linarith)
  have hd0 : 0 ≤ dPow M (1 / 320000) := Real.rpow_nonneg (Real.rpow_nonneg hM.le _) _
  have h105 : 1 ≤ K ^ (1.05 : ℝ) := Real.one_le_rpow hK1 (by norm_num)
  have e1 : K ^ (0.02 : ℝ) * K ^ (0.02 : ℝ) * (K ^ (0.01 : ℝ) * K) = K ^ (1.05 : ℝ) := by
    rw [← Real.rpow_add hK0, ← Real.rpow_add_one hK0.ne', ← Real.rpow_add hK0]
    norm_num
  have e2 : K ^ (0.05 : ℝ) * K ^ (1.05 : ℝ) = K ^ (1.1 : ℝ) := by
    rw [← Real.rpow_add hK0]
    norm_num
  calc 2 * (K ^ (0.02 : ℝ) * dPow M (1 / 320000) * (H * p)) + 1
      ≤ 2 * (K ^ (0.02 : ℝ) * dPow M (1 / 320000) * (H * (C * (K ^ (0.01 : ℝ) * K)))) + 1 := by
        gcongr
    _ ≤ 2 * (K ^ (0.02 : ℝ) * K ^ (0.02 : ℝ) * (H * (C * (K ^ (0.01 : ℝ) * K)))) + 1 := by gcongr
    _ = 2 * C * H * K ^ (1.05 : ℝ) + 1 := by rw [← e1]; ring
    _ ≤ (2 * C * H + 1) * K ^ (1.05 : ℝ) := by linarith
    _ ≤ K ^ (0.05 : ℝ) * K ^ (1.05 : ℝ) := by gcongr; exact h5.trans hm
    _ = _ := e2


/-- The size of the `M²` neighbourhood: at most `M^{D_2+6}`. -/
private theorem exterior_card_row {D₂ a b : ℝ} (hM1 : 1 ≤ M) (hH : 0 ≤ H) (hp : p ≤ C * M)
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
private theorem exterior_diam_row {D₂ C₁ T n d : ℝ} (hM : 4 ≤ M) (hΛ : 1 ≤ Real.log M)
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
private theorem exterior_far_row {C₁ T : ℝ} (hM : 0 < M) (hΛ : 1 ≤ Real.log M) (hC₁ : 20 ≤ C₁)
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
private theorem exterior_far_row_one {C₁ : ℝ} (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M) (hC₁ : 1 ≤ C₁) :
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

/-! ### The levels -/

section Levels

variable {pr : CenPar} {M : ℝ}

/-- The return time at an ordinary level. -/
private theorem exterior_T_ord {j : ℕ} (hj : j ≤ lvJ pr M) :
    lvT pr M j = levelTime pr.C₁ pr.Rs M j := ite_eq_left hj

/-- The return time at a round. -/
private theorem exterior_T_round {s : ℕ} (hs : 1 ≤ s) :
    lvT pr M (lvJ pr M + s) = roundTime pr.C₁ pr.Rs M s := by
  unfold lvT
  rw [ite_eq_right (show ¬ lvJ pr M + s ≤ lvJ pr M by omega), Nat.add_sub_cancel_left]

/-- Every return time is at least `C_1Λ`; beyond `H` it is at least `T_H`. -/
private theorem exterior_T_ge (hC : 0 ≤ pr.C₁ * Real.log M) (hR : 1 ≤ pr.Rs) (hM : 1 ≤ M) (j : ℕ) :
    pr.C₁ * Real.log M ≤ lvT pr M j ∧ (lvJ pr M < j → lvT pr M (lvJ pr M) ≤ lvT pr M j) := by
  have hl : ∀ i, pr.C₁ * Real.log M ≤ levelTime pr.C₁ pr.Rs M i := fun i =>
    le_mul_of_one_le_right hC (one_le_pow₀ hR)
  have h2 : lvJ pr M < j → lvT pr M (lvJ pr M) ≤ lvT pr M j := by
    intro hj
    obtain ⟨s, rfl⟩ : ∃ s, j = lvJ pr M + s := ⟨j - lvJ pr M, by omega⟩
    rw [exterior_T_round (by omega), exterior_T_ord le_rfl]
    exact le_mul_of_one_le_right (hC.trans (hl _))
      (Real.one_le_rpow (Real.one_le_rpow hM (by norm_num)) (by positivity))
  refine ⟨?_, h2⟩
  rcases le_or_gt j (lvJ pr M) with hj | hj
  · rw [exterior_T_ord hj]
    exact hl j
  · refine le_trans ?_ (h2 hj)
    rw [exterior_T_ord le_rfl]
    exact hl _

/-- The number `m_j = ⌊H_3 p min(D^{−1.4}, Λ²/T_j)⌋` of parts allowed at level `j`. -/
def exterior_parts (pr : CenPar) (M p : ℝ) (j : ℕ) : ℕ :=
  ⌊pr.H₃ * (p * min (dPow M (-(14 / 10))) (Real.log M ^ 2 / lvT pr M j))⌋₊

/-- The transition region of §32.1 at the times (34.2) [trn:ordinary], (34.4) [trn:rounds], with the
covers (34.10) [trn:covers]. -/
private theorem exterior_region_of {p K : ℝ} {T : ℕ → ℝ} (hC : 1 ≤ pr.C₁ * Real.log M)
    (hRs : 1 < pr.Rs) (hM : 1 ≤ M) (hH : 0 ≤ pr.H₃) (hp : 0 ≤ p)
    (hT : ∀ j, 1 ≤ j → j ≤ lvJ pr M + 500 → T j = lvT pr M j) {s : ℕ} (hs : 1 ≤ s) (hs' : s ≤ 500) :
    GrowthRegion pr.H₃ pr.C₁ pr.Rs K p M (trnH M) T (exterior_parts pr M p) (lvJ pr M + s) := by
  obtain ⟨hJ1, hJ2, hJ3⟩ := firstLevel_spec (C₁ := pr.C₁) (R := pr.Rs) (M := M)
    (θ := M * dPow M (-(4 / 100))) (by linarith) hRs
  change 1 ≤ lvJ pr M at hJ1
  change _ ≤ levelTime pr.C₁ pr.Rs M (lvJ pr M) at hJ2
  change ∀ l, 1 ≤ l → l < lvJ pr M → _ at hJ3
  have e1 : Dq M ^ (-0.04 : ℝ) = dPow M (-(4 / 100)) := by
    rw [exterior_Dq]
    norm_num
  have e2 : Dq M ^ (-1.4 : ℝ) = dPow M (-(14 / 10)) := by
    rw [exterior_Dq]
    norm_num
  have e3 : Dq M ^ (-0.3 : ℝ) = dPow M (-(3 / 10)) := by
    rw [exterior_Dq]
    norm_num
  have hd : 0 ≤ dPow M (-(14 / 10)) := Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _
  have hT0 : ∀ j, 0 ≤ lvT pr M j := fun j =>
    (by linarith : 0 ≤ pr.C₁ * Real.log M).trans (exterior_T_ge (by linarith) hRs.le hM j).1
  have hm : ∀ j, (exterior_parts pr M p j : ℝ) ≤
      pr.H₃ * (p * min (dPow M (-(14 / 10))) (Real.log M ^ 2 / lvT pr M j)) := fun j =>
    Nat.floor_le (mul_nonneg hH (mul_nonneg hp (le_min hd (div_nonneg (sq_nonneg _) (hT0 j)))))
  refine Or.inr ⟨⟨lvJ pr M, hJ1, by omega, by omega, fun j hj hjH => ?_,
    ⟨_, Or.inl rfl, fun j hj hjH => ?_, ?_⟩, fun i hi hi' => ?_, ?_, fun j hj hjl => ?_⟩, ?_⟩
  · rw [hT j hj (by omega), exterior_T_ord hjH]
    rfl
  · rw [hT j hj (by omega), exterior_T_ord hjH.le, e1]
    exact hJ3 j hj hjH
  · rw [hT _ hJ1 (by omega), exterior_T_ord le_rfl, e1]
    exact hJ2
  · rw [hT _ (by omega) (by omega), hT _ hJ1 (by omega), exterior_T_round hi, exterior_T_ord le_rfl,
      exterior_Dq, show (0.00006 * i : ℝ) = 6 / 100000 * i by norm_num]
    rfl
  · rw [e2]
    exact (hm 1).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hp) hH)
  · rw [e2, hT j (by omega) (by omega)]
    exact hm j
  · rw [e3]
    rfl

end Levels

/-! ### The candidates on an evolution -/

section Host

variable {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e M : ℝ}

/-- An accepted entry at `T_j` comes from a tested component that passes its tests. -/
private theorem exterior_accepted (hc : h.CompT pr M) {j : ℕ} (hj : 1 ≤ j)
    (hjJ : j ≤ lvJ pr M + 499) {ω : h.Ω} {x z : Site h.L}
    (hx : h.R.Δacc (j - 1) ω x z ≠ 0) :
    ∃ P, (h.gdT pr M ω).Elig (h.failT pr M ω) j P ∧ Tests h.R h.rs (lvθ pr M j) ω j P ∧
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
  by_cases he : (h.gdT pr M ω).Elig (h.failT pr M ω) j P
  · have h1' := h1.trans (ite_eq_left he)
    have h2' := h2.trans (ite_eq_left he)
    have h4 := h3.1 hacc
    rw [h1', h2'] at h4
    exact ⟨P, he, h4, by rwa [h1'] at hne⟩
  · have h1' := h1.trans (ite_eq_right he)
    rw [h1'] at hne
    exact absurd rfl hne

/-- A component tested at the round `s` survives: a restoration at `T_j`, `j < H + s`, is at
distance at least `e^{9.9T_j}` from its neighbourhood. -/
private theorem exterior_survives (hok : h.OK lo pr e M) (hM : 1 ≤ M) (hΛ : 1 ≤ Real.log M)
    (hC₁ : 20 ≤ pr.C₁) (hRs : 1 ≤ pr.Rs) (hJ : 2 ≤ lvJ pr M) {s : ℕ} (hs' : s ≤ 500) {ω : h.Ω}
    (hω : ω ∈ h.warm) {S : Finset (TileIndex h.N₁ h.N₂)} (hS : h.Tst pr M ω (lvJ pr M + s) S) :
    Survives h.R ω (tN h.R) (lvJ pr M + s) (h.nb M ω S) := by
  classical
  intro j hj hjJ x z u hx hu
  have hM0 : 0 < M := by linarith
  have hjJ' : j ≤ lvJ pr M + 499 := by omega
  have hres := (hok.resid ω hω).1
  obtain ⟨y, hy, huy⟩ : ∃ y ∈ (h.rs ω).supp S, (torusDist u y : ℝ) ≤ M ^ 2 :=
    (Finset.mem_filter.1 hu).2
  obtain ⟨A', hA', hyA'⟩ := Finset.mem_biUnion.1 hy
  have hty : h.tile y = A' := (hres A').2.2.1 y hyA'
  -- the restored supertile that holds `x`
  obtain ⟨P, hel, htest, A, hAP, htx⟩ : ∃ P, (h.gdT pr M ω).Elig (h.failT pr M ω) j P ∧
      Tests h.R h.rs (lvθ pr M j) ω j P ∧ ∃ A ∈ P, h.tile x = A := by
    rcases hx with hx | hx <;>
      obtain ⟨P, h1, h2, h3⟩ := exterior_accepted hok.comp hj hjJ' hx <;>
      obtain ⟨A, hA, h4, h5⟩ := exterior_change_supp hres h3
    · exact ⟨P, h1, h2, A, hA, h4⟩
    · exact ⟨P, h1, h2, A, hA, h5⟩
  have hSo : S ⊆ (h.gdT pr M ω).out (h.failT pr M ω) (lvJ pr M + s - 1) :=
    graphs_subset (G := (h.gdT pr M ω).act (lvJ pr M + s)) hS.1
  have hfl : ∀ P, h.failT pr M ω j P → ¬ Tests h.R h.rs (lvθ pr M j) ω j P := fun _ hP => hP
  set D := h.gdT pr M ω with hD
  set fail := h.failT pr M ω with hfail
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨hPc, hPl⟩ := hel
  rw [Nat.add_sub_cancel] at hPc
  have hPout := graphs_subset hPc
  have hA'out : A' ∈ D.out fail (i + 1) :=
    D.graphs_out_anti fail (by omega : i + 1 ≤ lvJ pr M + s - 1) (hSo hA')
  have hnot : ∀ B ∈ P, B ∉ D.out fail (i + 1) := by
    intro B hB hBo
    have h1 := ((D.graphs_mem_out_succ fail i).1 hBo).2
    rw [graphs_eq_compOf hPc hB] at h1
    exact h1.elim (fun h => h hPl) fun h => hfl P h htest
  have hne : A ≠ A' := fun h => hnot A hAP (h ▸ hA'out)
  have hnadj : ¬ (D.act (i + 1)).Adj A A' := by
    intro hadj
    have h1 := graphs_compOf_adj (hPout hAP) (D.graphs_out_anti fail (Nat.le_succ i) hA'out) hadj
    rw [graphs_eq_compOf hPc hAP] at h1
    exact hnot A' (h1 ▸ graphs_self_mem _ (D.graphs_out_anti fail (Nat.le_succ i) hA'out)) hA'out
  have hGa : ¬ (h.Ga (i + 1)).Adj A A' := fun hadj => hnadj (Or.inl hadj)
  have htri := exterior_dist_tri x u y
  have ht : tN h.R (i + 1) = lvT pr M (i + 1) := hok.nodes.1 _ hj (by omega)
  have hC₁Λ : 0 ≤ pr.C₁ * Real.log M := by nlinarith
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · -- the first level: index distance at least 6
    rw [(hok.first A A').2] at hGa
    have h6 : (6 : ℝ) ≤ indexDist A A' := by
      have : ¬ indexDist A A' ≤ 5 := fun h => hGa ⟨hne, h⟩
      exact_mod_cast (by omega : 6 ≤ indexDist A A')
    have h1 := (hok.tiles A A' x y htx hty).1
    have h2 := exterior_far_row_one hM hΛ (by linarith : 1 ≤ pr.C₁)
    have h3 : lvT pr M (0 + 1) = pr.C₁ * Real.log M := by
      rw [exterior_T_ord (by omega)]
      simp [levelTime]
    have h4 : 5 * (M ^ (30 * pr.C₁) * Real.log M ^ 2) ≤
        ((indexDist A A' : ℝ) - 1) * (M ^ (30 * pr.C₁) * Real.log M ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [ht, h3]
    linarith
  · rw [hok.edges.2.2 (i + 1) (by omega) A A'] at hGa
    have h1 : Real.exp (10 * lvT pr M (i + 1)) < torusDist x y := by
      by_contra hcon
      exact hGa ⟨hne, x, y, htx, hty, not_lt.1 hcon⟩
    have h3 := exterior_far_row hM0 hΛ hC₁ (exterior_T_ge hC₁Λ hRs hM (i + 1)).1
    rw [ht]
    linarith

/-- The distance of two sites of one part of `S` at level `j`. -/
private theorem exterior_part_diam (hok : h.OK lo pr e M) (hΛ : 1 ≤ Real.log M) (hM : 1 ≤ M)
    (hC : 0 ≤ pr.C₁ * Real.log M) (hRs : 1 ≤ pr.Rs) (hJ : 2 ≤ lvJ pr M) {ω : h.Ω}
    {S : Finset (TileIndex h.N₁ h.N₂)} {j : ℕ} (hj : 1 ≤ j) :
    ∀ P ∈ comps ((h.gdT pr M ω).act j) S, ∀ x z, h.tile x ∈ P → h.tile z ∈ P →
      (torusDist x z : ℝ) ≤ S.card *
        (Real.exp (11 * lvT pr M j) + 10 * (M ^ (30 * pr.C₁) * Real.log M ^ 2)) := by
  intro P hP x z hx hz
  obtain ⟨p, hp⟩ := exterior_comp_walk hP hx hz
  have hp' : (p.length : ℝ) + 1 ≤ S.card := by exact_mod_cast hp
  have hσ : 0 ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 := by positivity
  set σ := M ^ (30 * pr.C₁) * Real.log M ^ 2
  have hE := (Real.exp_pos (11 * lvT pr M j)).le
  have hn : 0 ≤ (p.length : ℝ) := Nat.cast_nonneg _
  have hT := exterior_T_ge hC hRs hM j
  rcases hj.eq_or_lt with rfl | hj2
  · have h1 : indexDist (h.tile x) (h.tile z) ≤ 5 * p.length := by
      refine exterior_walk_index (fun A B hAB => ?_) p
      rcases hAB with hAB | ⟨hAB, -⟩
      · exact ((hok.first A B).2.1 hAB).2
      · exact ((hok.first A B).1.1 hAB).2
    have h1' : (indexDist (h.tile x) (h.tile z) : ℝ) ≤ 5 * p.length := by exact_mod_cast h1
    refine ((hok.tiles _ _ x z rfl rfl).2).trans ?_
    calc 2 * ((indexDist (h.tile x) (h.tile z) : ℝ) + 1) * σ ≤ 2 * (5 * p.length + 1) * σ := by
          gcongr
      _ ≤ (p.length + 1) * (10 * σ) := by nlinarith
      _ ≤ S.card * (Real.exp (11 * lvT pr M 1) + 10 * σ) := by gcongr; linarith
  · have h1 := exterior_walk_dist h.tile (e := Real.exp (11 * lvT pr M j)) (s := 2 * σ)
      (fun x z hxz => ?_) (fun A B hAB => ?_) p x z rfl rfl
    · refine h1.trans ?_
      calc 2 * σ + p.length * (Real.exp (11 * lvT pr M j) + 2 * σ)
          ≤ (p.length + 1) * (Real.exp (11 * lvT pr M j) + 10 * σ) := by nlinarith
        _ ≤ _ := by gcongr
    · have h2 := (hok.tiles _ _ x z rfl rfl).2
      rw [hxz, exterior_index_self] at h2
      simpa using h2
    · rcases hAB with hAB | ⟨hAB, -⟩
      · obtain ⟨-, x, z, h1, h2, h3⟩ := (hok.edges.2.2 j hj2 A B).1 hAB
        exact ⟨x, z, h1, h2, h3.trans (Real.exp_le_exp.2 (by linarith [hT.1]))⟩
      · rcases le_or_gt j (lvJ pr M) with hjH | hjH
        · obtain ⟨-, x, z, h1, h2, h3⟩ := (hok.edges.1 j hj2 hjH A B).1 hAB
          exact ⟨x, z, h1, h2, h3⟩
        · -- beyond `H` the static edges are those of level `H`
          have hAB' : (h.Gs (lvJ pr M)).Adj A B := hok.edges.2.1 j hjH ▸ hAB
          obtain ⟨-, x, z, h1, h2, h3⟩ := (hok.edges.1 _ hJ le_rfl A B).1 hAB'
          exact ⟨x, z, h1, h2, h3.trans (Real.exp_le_exp.2 (by linarith [hT.2 hjH]))⟩

/-- A site of the neighbourhood is near a site of a supertile of `S`. -/
private theorem exterior_nb_near {ω : h.Ω}
    (hres : ResidOK lo.D₂ M (h.K M) h.tile (h.gdT pr M ω).marked (h.rs ω))
    {S : Finset (TileIndex h.N₁ h.N₂)} {x : Site h.L} (hx : x ∈ h.nb M ω S) :
    ∃ z, h.tile z ∈ S ∧ (torusDist x z : ℝ) ≤ M ^ 2 := by
  classical
  obtain ⟨z, hz, hxz⟩ : ∃ z ∈ (h.rs ω).supp S, (torusDist x z : ℝ) ≤ M ^ 2 :=
    (Finset.mem_filter.1 hx).2
  obtain ⟨A, hA, hzA⟩ := Finset.mem_biUnion.1 hz
  exact ⟨z, by rw [(hres A).2.2.1 z hzA]; exact hA, hxz⟩

/-- The size of the neighbourhood. -/
private theorem exterior_nb_card (h : TrnHost) (M : ℝ) (ω : h.Ω)
    (S : Finset (TileIndex h.N₁ h.N₂)) :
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
  refine h2.trans ((Finset.sum_le_sum fun z _ =>
    exterior_card_ball z (sq_nonneg M)).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The warm conditions of §32 on a component with the bounds (34.8)–(34.11), and the bound of its
weights at every site. -/
private theorem exterior_warm (hok : h.OK lo pr e M) (hCq : 1 ≤ lo.Cq) (hD₂ : 10 ≤ lo.D₂)
    (hC₁ : 1 ≤ pr.C₁) (hRs : 1 ≤ pr.Rs) (hJ : 2 ≤ lvJ pr M) (hH : 1 ≤ pr.H₃)
    (hΛ : 1 ≤ Real.log M) (h18 : 18 * pr.H₃ * (lo.Cq + 1) ≤ M)
    (h10 : 10 * pr.H₃ * (lo.Cq + 1) + 4 ≤ M)
    (hr : (lo.Cq + 1) * Real.log M ≤ M ^ (2 / 10 ^ 8 : ℝ))
    (hw : 2 * (lo.Cq + 1) * pr.H₃ + 1 ≤ M ^ (0.025 : ℝ)) {s : ℕ} (hsle : s ≤ 500)
    {ω : h.Ω} (hω : ω ∈ h.warm)
    {S : Finset (TileIndex h.N₁ h.N₂)} (hS : h.TrnCand pr M ω s S) :
    CandOK (2 * lo.D₂) (30 * pr.C₁ + lo.D₂) (h.K M) M (tN h.R) (exterior_parts pr M (pVol h.L))
        (lvJ pr M + s) (h.nb M ω S) (h.w0 lo.toLowPar M ω S) ∧
      ∀ x, h.w0 lo.toLowPar M ω S x ≤ h.K M ^ (1.1 : ℝ) := by
  obtain ⟨-, -, -, hB, hcard, -, -, hparts, -⟩ := hS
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
  have hKl := exterior_K_lower hM0 hΛ hK0 hr1 hr
  have hrow := exterior_weight_row hM1 hC hH hKl hp2 hw
  have hd1 : dPow M (-(14 / 10)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_rpow hM1 (by norm_num)) (by norm_num)
  have hcard' : (S.card : ℝ) ≤ pr.H₃ * pVol h.L :=
    hcard.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by linarith) hd1)
      (by linarith))
  have hres := (hok.resid ω hω).1
  -- the size of the neighbourhood
  have hF : ((h.nb M ω S).card : ℝ) ≤ M ^ (lo.D₂ + 6) := by
    refine (exterior_nb_card h M ω S).trans (le_trans ?_
      (exterior_card_row (D₂ := lo.D₂) hM1 (by linarith) hp2 hcard' hB h18))
    exact mul_le_mul_of_nonneg_right (exterior_supp_card hres S) (sq_nonneg _)
  -- the weights
  have hd : ∑ x, |(h.rs ω).d S x| ≤
      h.K M ^ (0.02 : ℝ) * dPow M (1 / 320000) * (pr.H₃ * pVol h.L) :=
    (exterior_diag_sum hM0.le hK0 hres S).trans (mul_le_mul_of_nonneg_left hB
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
  · have hTj : tN h.R j = lvT pr M j := hok.nodes.1 j hj (by omega)
    have hT0 : 0 ≤ lvT pr M j :=
      (by linarith : 0 ≤ pr.C₁ * Real.log M).trans (exterior_T_ge (by linarith) hRs hM1 j).1
    rw [hTj]
    refine exterior_covered h.tile (fun x hx => exterior_nb_near hres hx)
      (exterior_part_diam hok hΛ hM1 (by linarith) hRs hJ hj)
      (Nat.le_floor (hparts j hj (by omega))) ?_
    exact exterior_diam_row hM4 hΛ hD₂ hC₁ hT0 (hcard'.trans (by nlinarith)) h10 hHC le_rfl
  · have h1 : |(h.rs ω).d S x| ≤ ∑ x, |(h.rs ω).d S x| :=
      Finset.single_le_sum (f := fun x => |(h.rs ω).d S x|) (fun x _ => abs_nonneg _)
        (Finset.mem_univ x)
    unfold CenHost.w0
    linarith

private theorem exterior_weight_meas {Ω α β : Type*} {m : MeasurableSpace Ω} (S : Finset α)
    (g : Ω → α → β → ℝ) (hg : ∀ A, Measurable fun ω => g ω A) (c : ℝ) :
    Measurable fun ω x => 2 * |∑ A ∈ S, g ω A x| + c := by
  refine measurable_pi_iff.2 fun x => ?_
  have h2 : Measurable fun ω => ∑ A ∈ S, g ω A x :=
    Finset.measurable_fun_sum _ fun A _ => (measurable_pi_apply x).comp (hg A)
  exact ((continuous_abs.measurable.comp h2).const_mul 2).add_const _

/-- The support and the weights are functions of the warm history. -/
private theorem exterior_warmMeas (hok : h.OK lo pr e M) (S : Finset (TileIndex h.N₁ h.N₂)) :
    WarmMeas h.R (fun ω => h.nb M ω S) fun ω => h.w0 lo.toLowPar M ω S := by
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
  · refine exterior_weight_meas (m := gridPast (h.R.ret 0)) S (fun ω => (h.rs ω).dg)
      (fun A => ?_) _
    exact (hw A).2.2.1

/-- The run premises of §32. -/
private theorem exterior_runBase (hok : h.OK lo pr e M) (hk : 600 ≤ pr.k) (hH : 1 ≤ pr.H₂)
    {s : ℕ} (hs' : s ≤ 500) : ∃ Ng : ℝ,
    RunBase (pr.grow lo.toLowPar) pr.AF pr.N0 lo.pow h.R Ng M (tN h.R) h.sc (lvJ pr M + s) := by
  obtain ⟨Ng, hN⟩ := hok.hyps
  obtain ⟨hΛ, hr1, hr2, -, -⟩ := hok.range.1
  have hγ : 1 / (h.R.leg 0).γ = h.K M := by rw [hok.scale.2, one_div_one_div]
  have hret : h.R.ret (lvJ pr M + s) ≤ h.n :=
    (hok.coh.1.monotone (by omega : lvJ pr M + s ≤ lvJ pr M + 500)).trans hok.nodes.2.le
  refine ⟨Ng, hok.coh, hN, fun i => rfl, hret, fun i => ⟨?_, ?_⟩, hΛ, ?_, ?_⟩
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
    exact hr2

end Host


/-- The ranges of `C_q` and `D_2`. -/
private theorem exterior_low {lo : TrnLow} (hlo : lo.OK) : 1 ≤ lo.Cq ∧ 10 ≤ lo.D₂ := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCq, -, -, hD₂, -⟩, -⟩ := hlo
  exact ⟨hCq, hD₂⟩

/-- The components tested at a round and the warm conditions of §32 in the order of the constants
of §34, for low data that are a function of `H₂`. -/
private theorem exterior_candOK_order (low : ℝ → TrnLow)
    (hlow : ∀ H, 1 ≤ H → 1 ≤ (low H).Cq ∧ 10 ≤ (low H).D₂) :
    InOrder fun pr e M => ∀ h : TrnHost, h.OK (low pr.H₂) pr e M → ∀ s, 1 ≤ s → s ≤ 500 →
    ∃ (m : ℕ → ℕ) (Ng : ℝ), 1 ≤ pr.H₃ ∧
      GrowthRegion pr.H₃ pr.C₁ pr.Rs (h.K M) (pVol h.L) M (trnH M) (tN h.R) m (lvJ pr M + s) ∧
      RunBase (pr.grow (low pr.H₂).toLowPar) pr.AF pr.N0 (low pr.H₂).pow h.R Ng M (tN h.R) h.sc
        (lvJ pr M + s) ∧
      (∀ S, WarmMeas h.R (fun ω => h.nb M ω S) fun ω => h.w0 (low pr.H₂).toLowPar M ω S) ∧
      ∀ ω ∈ h.warm, ∀ S, h.TrnCand pr M ω s S →
        CandOK (2 * (low pr.H₂).D₂) (30 * pr.C₁ + (low pr.H₂).D₂) (h.K M) M (tN h.R) m
          (lvJ pr M + s) (h.nb M ω S) (h.w0 (low pr.H₂).toLowPar M ω S) ∧
        (∀ x, h.w0 (low pr.H₂).toLowPar M ω S x ≤ h.K M ^ (1.1 : ℝ)) ∧
        (h.Tst pr M ω (lvJ pr M + s) S →
          Survives h.R ω (tN h.R) (lvJ pr M + s) (h.nb M ω S)) := by
  unfold InOrder
  filter_upwards [eventually_ge_atTop 600] with k hk
  refine Eventually.of_forall fun H₁ => Eventually.of_forall fun τ =>
    Eventually.of_forall fun α => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ hH₂
  obtain ⟨lo', elo⟩ : ∃ lo' : TrnLow, lo' = low H₂ := ⟨_, rfl⟩
  obtain ⟨hCq, hD₂⟩ := hlow H₂ hH₂
  rw [← elo] at hCq hD₂
  refine Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_ge_atTop (20 : ℝ)] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with Rs hRs
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₃ hH₃ e _
  refine Eventually.of_forall fun cv => Eventually.of_forall fun AF => Eventually.of_forall
    fun N0 => ?_
  filter_upwards [exterior_large (lo'.Cq + 1) H₃, path_schedule_eventually (cp := 1) (C₁ := C₁)
    (R := Rs) (c₃ := 1) one_pos (by linarith) (by linarith) one_pos]
    with M ⟨hΛ, h18, h10, hr, hw⟩ hsch h hok s hs hs'
  rw [← elo] at hok ⊢
  set pr : CenPar := ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ with hpr
  have hJ : 2 ≤ lvJ pr M := hsch.1
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 10 * H₃ * (lo'.Cq + 1) := by positivity
    linarith
  have hC₁' : 20 ≤ pr.C₁ := hC₁
  have hRs' : 2 ≤ pr.Rs := hRs
  have hC₁Λ : 1 ≤ pr.C₁ * Real.log M := one_le_mul_of_one_le_of_one_le (by linarith) hΛ
  have hp0 : 1 ≤ pVol h.L := hok.range.1.2.2.2.1
  obtain ⟨Ng, hrun⟩ := exterior_runBase hok hk hH₂ hs'
  refine ⟨_, Ng, hH₃, exterior_region_of hC₁Λ (by linarith) hM1 (zero_le_one.trans hH₃)
    (by linarith) hok.nodes.1 hs hs', hrun, exterior_warmMeas hok, fun ω hω S hS => ?_⟩
  obtain ⟨h1, h2⟩ := exterior_warm hok hCq hD₂ (by linarith) (by linarith) hJ hH₃ hΛ h18 h10 hr hw
    hs' hω hS
  exact ⟨h1, h2, exterior_survives hok hM1 hΛ hC₁ (by linarith) hJ hs' hω⟩

/-- A component tested at a round survives in the sense of §32, meets its warm conditions with the
covers (32.1) [growth:covers] of (34.10) [trn:covers] at the constant `H_3`, and the evolution is
in the transition region. -/
theorem trn_candOK' (lo : TrnLow) (hlo : lo.OK) : ForTrn' lo fun lo pr _ M h => ∀ s, 1 ≤ s → s ≤
    500 →
    ∃ (m : ℕ → ℕ) (Ng : ℝ), 1 ≤ pr.H₃ ∧
      GrowthRegion pr.H₃ pr.C₁ pr.Rs (h.K M) (pVol h.L) M (trnH M) (tN h.R) m (lvJ pr M + s) ∧
      RunBase (pr.grow lo.toLowPar) pr.AF pr.N0 lo.pow h.R Ng M (tN h.R) h.sc (lvJ pr M + s) ∧
      (∀ S, WarmMeas h.R (fun ω => h.nb M ω S) fun ω => h.w0 lo.toLowPar M ω S) ∧
      ∀ ω ∈ h.warm, ∀ S, h.TrnCand pr M ω s S →
        CandOK (2 * lo.D₂) (30 * pr.C₁ + lo.D₂) (h.K M) M (tN h.R) m (lvJ pr M + s) (h.nb M ω S)
          (h.w0 lo.toLowPar M ω S) ∧
        (∀ x, h.w0 lo.toLowPar M ω S x ≤ h.K M ^ (1.1 : ℝ)) ∧
        (h.Tst pr M ω (lvJ pr M + s) S →
          Survives h.R ω (tN h.R) (lvJ pr M + s) (h.nb M ω S)) := by
  refine run_of_out hlo ?_
  exact Eventually.of_forall fun kt => Eventually.of_forall fun sl => Eventually.of_forall
    fun c => Eventually.of_forall fun cx => exterior_candOK_order (fun H => lo.out kt sl c cx H)
      fun _ _ => exterior_low (lo := lo) hlo

/-- The parameters of §32 of the evolution are admissible. -/
private theorem exterior_grow_ok {lo : LowPar} (hlo : lo.OK) {pr : CenPar} (hk : 600 ≤ pr.k)
    (hH : 1 ≤ pr.H₂) : (pr.grow lo).OK := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, -, -, -, -, -, -, -, -, a16, -⟩ := hlo
  exact ⟨a1, a2, a3, a4, by change lo.κm ≤ lo.κp; linarith, by change 0 < 1 / pr.H₂; positivity,
    (div_le_one (by linarith)).2 hH, by change 600 ≤ 4 * pr.k; omega, hH, hH, hH, hH,
    by change 1 ≤ lo.Cq + 1; linarith⟩

/-- The exterior budget of §32 at `t_s` gives (31.8) [low:H:8] at the order `k₀`. -/
private theorem exterior_extS {h : TrnHost} {lo : TrnLow} {pr : CenPar} {M : ℝ} {s : ℕ} {ω : h.Ω}
    {S : Finset (TileIndex h.N₁ h.N₂)} (hM : 0 ≤ M) (hk : (trnK0 lo.d₁ M : ℝ) ≤ h.K M)
    (hw : ∀ x, h.w0 lo.toLowPar M ω S x ≤ h.K M ^ (1.1 : ℝ))
    (hreq : RequiredFact (h.K M) (trnH M) h.R ω (lvJ pr M + s)
      (h.nb M ω S) (h.w0 lo.toLowPar M ω S)) : h.ExtS lo pr M s ω S := by
  intro x₀ N e he hx hN
  have h0 : ∀ x, 0 ≤ h.w0 lo.toLowPar M ω S x := fun x =>
    add_nonneg (by positivity) (Real.rpow_nonneg hM _)
  refine hreq x₀ N e (fun i => h.w0 lo.toLowPar M ω S (e i)) ⟨he, fun i => ⟨h0 _, ?_⟩⟩ _ hN hk
  by_cases hF : e i ∈ h.nb M ω S
  · exact Or.inl ⟨hF, le_rfl⟩
  · have h2 := (hx i).resolve_left hF
    exact Or.inr ⟨h2, h2 ▸ hF, hw _⟩

/-- The ranges of the low data that the exterior budget uses, with the parameters of §32. -/
private theorem exterior_ranges {lo : TrnLow} (hlo : lo.OK) : 0 < lo.d₁ ∧ 10 ≤ lo.D₂ ∧
    1 ≤ lo.Cq ∧ 0 ≤ lo.CF ∧
    (∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (p : ℝ), 1 + Real.log ((m₁ : ℝ) * m₂) ≤ p → 0 ≤ p →
      (({S : Finset (TileIndex m₁ m₂) | S.Nonempty ∧ treeCost S ≤ 83 * p}.ncard : ℕ) : ℝ) ≤
        Real.exp (lo.CF * p)) ∧
    ∀ pr : CenPar, 600 ≤ pr.k → 1 ≤ pr.H₂ → (pr.grow lo.toLowPar).OK := by
  obtain ⟨hlow, -, -, hd0, -⟩ := hlo
  have hlow' := hlow
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, -, -, h2, h3, -, -, -, -, h4⟩ := hlow'
  exact ⟨hd0, h2, h1, h3, h4, fun pr hk hH => exterior_grow_ok hlow hk hH⟩

/-- The exterior budget in the order of the constants of §34, for low data that are a function of
`H₂`. The constants of §32 are chosen after `H₂`. -/
private theorem exterior_order (low : ℝ → TrnLow)
    (hlow : ∀ H, 1 ≤ H → 0 < (low H).d₁ ∧ 10 ≤ (low H).D₂ ∧ 1 ≤ (low H).Cq ∧ 0 ≤ (low H).CF ∧
      (∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (p : ℝ), 1 + Real.log ((m₁ : ℝ) * m₂) ≤ p → 0 ≤ p →
        (({S : Finset (TileIndex m₁ m₂) | S.Nonempty ∧ treeCost S ≤ 83 * p}.ncard : ℕ) : ℝ) ≤
          Real.exp ((low H).CF * p)) ∧
      ∀ pr : CenPar, 600 ≤ pr.k → 1 ≤ pr.H₂ → (pr.grow (low H).toLowPar).OK)
    (hS : ∀ (p : RespPar) (D : ℝ), p.OK → 0 < D → RespSingularStmt p D) :
    InOrder fun pr e M => ∀ h : TrnHost, h.OK (low pr.H₂) pr e M → ∀ s, 1 ≤ s → s ≤ 500 →
    h.μ {ω | ω ∈ h.Base (low pr.H₂) pr M ∧ h.Prev (low pr.H₂) pr e M s ω ∧
      h.Arr (low pr.H₂) pr e M s ω ∧ h.Ent (low pr.H₂) pr M s ω ∧
      ∃ S, h.Tst pr M ω (lvJ pr M + s) S ∧ ¬ h.ExtS (low pr.H₂) pr M s ω S} ≤ h.small := by
  have hc := exterior_candOK_order low fun H hH => ⟨(hlow H hH).2.2.1, (hlow H hH).2.1⟩
  unfold InOrder at hc ⊢
  filter_upwards [hc, eventually_ge_atTop 600] with k hc hk
  filter_upwards [hc] with H₁ hc
  filter_upwards [hc] with τ hc
  filter_upwards [hc] with α hc
  filter_upwards [hc, eventually_ge_atTop (1 : ℝ)] with H₂ hc hH₂
  obtain ⟨hd0, hD₂, hCq, hCF, hcount, hgrow⟩ := hlow H₂ hH₂
  filter_upwards [hc] with Hs hc
  filter_upwards [hc, eventually_ge_atTop (2 : ℝ)] with C₁ hc hC₁
  filter_upwards [hc] with D₁ hc
  let gp : GrowPar := ⟨(low H₂).gp, (low H₂).aH, (low H₂).κm, (low H₂).κp, 1 / H₂, 1, (low H₂).Kt,
    (low H₂).Kt, (low H₂).Kt, 4 * k, H₂, H₂, H₂, H₂, H₂, (low H₂).Cq + 1⟩
  have hgp : gp.OK := hgrow ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, 0, 0, 0, 0, 0, 0, 0⟩ hk hH₂
  -- the threshold of `R_*` does not contain the constant of the covers
  obtain ⟨Rs0, -, HG⟩ := growth_required' gp hgp H₂ hH₂
    (fun D hD => lowE1_of_resp hS plateau_stop gp hgp H₂ hH₂ D hD)
    C₁ (2 * (low H₂).D₂) (30 * C₁ + (low H₂).D₂) 88 (low H₂).CF hC₁ (by linarith) (by linarith)
    (by norm_num) hCF
  filter_upwards [hc, eventually_ge_atTop Rs0, eventually_ge_atTop (2 : ℝ)] with Rs hc hRs hRs2
  filter_upwards [hc] with c₂ hc
  filter_upwards [hc, self_mem_nhdsWithin] with c₃ hc hc₃
  filter_upwards [hc, eventually_ge_atTop (1 : ℝ)] with H₃ hc hH₃ e he
  obtain ⟨cvol, hcvol, AF0, HG⟩ := HG Rs hRs H₃ hH₃
  filter_upwards [hc e he, Ioc_mem_nhdsGT hcvol] with cv hc hcv
  filter_upwards [hc, eventually_ge_atTop AF0] with AF hc hAF
  obtain ⟨N0', M0, HG⟩ := HG AF hAF
  filter_upwards [hc, eventually_ge_atTop N0'] with N0 hc hN0
  filter_upwards [hc, eventually_ge_atTop M0, eventually_ge_atTop (1 : ℝ),
    trn_rows (C₁ := C₁) (Rs := Rs) (c₃ := c₃) (d₁ := (low H₂).d₁) (B := (low H₂).Cq + 1) (δ := 1)
      (by linarith) (by linarith) hc₃ hd0 (by linarith) one_pos]
    with M hc hM0 hM1 hrows h hok s hs hs'
  obtain ⟨m, Ng, -, hreg, hrun, hmeas, hcandS⟩ := hc h hok s hs hs'
  set pr : CenPar := ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ with hpr
  obtain ⟨-, -, -, -, -, -, -, hTl, -, -, -, -, -, -, -, -, hk0, -⟩ :=
    hrows (h.K M) (pVol h.L) hok.range.1 s hs hs'
  have hM : 0 < M := by linarith
  have hγ : 1 / (h.R.leg 0).γ = h.K M := by rw [hok.scale.2, one_div_one_div]
  have hK0 : 0 ≤ h.K M := (Nat.cast_nonneg _).trans hk0
  have hp0 : 1 ≤ pVol h.L := hok.range.1.2.2.2.1
  classical
  have hcard : (Fintype.card {S : Finset (TileIndex h.N₁ h.N₂) //
      S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L} : ℝ) ≤ Real.exp ((low H₂).CF * pVol h.L) := by
    have h1 := hcount h.N₁ h.N₂ (pVol h.L) (by
      unfold pVol
      have h2 : (0 : ℝ) < (h.N₁ : ℝ) * h.N₂ := by
        have a := Nat.pos_of_ne_zero (NeZero.ne h.N₁)
        have b := Nat.pos_of_ne_zero (NeZero.ne h.N₂)
        positivity
      linarith [Real.log_le_log h2 hok.count]) (by linarith)
    rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h1
  have key := HG h.L h.n h.Ωs h.P h.R Ng M (trnH M) (tN h.R) h.sc h.Gl
    {lvJ pr M + s} m {S : Finset (TileIndex h.N₁ h.N₂) // S.Nonempty ∧ treeCost S ≤ 83 * pVol h.L}
    (fun S ω => h.nb M ω S.val) (fun S ω => h.w0 (low H₂).toLowPar M ω S.val) hM0
    (by
      rw [hγ]
      exact hok.vol.1.trans (mul_le_mul_of_nonneg_right hcv.2 hK0))
    (by simp)
    (by
      intro ell hell
      rw [Finset.mem_singleton.1 hell, hγ]
      refine ⟨runBase_mono hN0 hrun, hreg, ?_⟩
      rw [hok.nodes.1 _ (by omega) (by omega), exterior_T_round hs]
      have h1 := hok.vol.2
      change roundTime C₁ Rs M s ≤ _
      linarith)
    hcard (fun S => hmeas S.val)
    (fun j s => by
      rw [hok.sched.1 j]
      exact le_rfl)
  rw [hγ] at key
  refine (measure_mono ?_).trans (key.trans ?_)
  · rintro ω ⟨hB, hP, -, hE, S, hT, hSe⟩
    obtain ⟨hω, -, -, -, hpre⟩ := hB
    have hSc := hpre s (Finset.mem_Icc.2 ⟨hs, hs'⟩) (fun s' h1 h2 => (hP s' h1 h2).2.2) S hT
    obtain ⟨h1, h2, h3⟩ := hcandS ω hω S hSc
    exact ⟨_, Finset.mem_singleton_self _, hE.2.2.2, ⟨S, hSc.1, hSc.2.2.1⟩, h1, h3 hT,
      fun hreq => hSe (exterior_extS hM.le hk0 h2 hreq)⟩
  · refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le ?_ (by norm_num))
    have : 1 ≤ h.L := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    exact one_le_pow₀ (by exact_mod_cast this)

/-- The exterior budget `M²D^{−.3}` for every tested component and every further site. -/
theorem trn_exterior' (lo : TrnLow) (hlo : lo.OK)
    (hS : ∀ (p : RespPar) (D : ℝ), p.OK → 0 < D → RespSingularStmt p D) :
    ForTrn' lo fun lo pr e M h => ∀ s, 1 ≤ s → s ≤ 500 →
    h.μ {ω | ω ∈ h.Base lo pr M ∧ h.Prev lo pr e M s ω ∧ h.Arr lo pr e M s ω ∧ h.Ent lo pr M s ω ∧
      ∃ S, h.Tst pr M ω (lvJ pr M + s) S ∧ ¬ h.ExtS lo pr M s ω S} ≤ h.small := by
  refine run_of_out hlo ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with kt hkt
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with sl hsl
  filter_upwards [eventually_ge_atTop (2 * kt)] with c hc
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with cx hcx
  -- the ranges at `lo.mid`, whose fields read here are those of `lo.out`
  exact exterior_order (fun H => lo.out kt sl c cx H) (fun H hH => exterior_ranges
    (lo := { lo with toLowPar := lo.toLowPar.mid kt sl c cx H })
    ⟨hlo.1.mid hkt hsl hc hcx hH, hlo.2⟩) hS

end Anderson2D.Trans
