module

public import Anderson2D.Inner.HostRun
public import Anderson2D.Trans.LegJump
public import Anderson2D.Trans.LegReturns
public import Anderson2D.Trans.Host
public import Anderson2D.Trans.Run

/-!
# The transfer at a round

The premises (30.5)–(30.10) of the transfer at the round `s < 500` for the light components that
pass, §34.3, and the start of the next leg without a passing component.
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

/-! ### The residuals of a set of supertiles -/

section Residuals

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} {D₂ M K : ℝ} {tile : Site L → TileIndex N₁ N₂}
  {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}

/-- The change of one supertile vanishes off its residual cells. -/
private theorem legRounds_tile_zero (h : ResidOK D₂ M K tile C r) {A : TileIndex N₁ N₂}
    {x z : Site L} (hx : x ∉ r.cells A ∨ z ∉ r.cells A) : (r.lr A + rdiag (r.dg A)) x z = 0 := by
  obtain ⟨-, -, -, hl, hd, -⟩ := h A
  rw [Matrix.add_apply, hl x z hx, zero_add, rdiag, diagonal_apply]
  split_ifs with hxz
  · subst hxz
    rw [hd x (by tauto), Complex.ofReal_zero]
  · rfl

/-- One supertile meets each row. -/
private theorem legRounds_apply (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    (x z : Site L) :
    r.Δ S x z = if tile x ∈ S then (r.lr (tile x) + rdiag (r.dg (tile x))) x z else 0 := by
  unfold Resid.Δ
  rw [Matrix.sum_apply]
  have h0 : ∀ A ∈ S, A ≠ tile x → (r.lr A + rdiag (r.dg A)) x z = 0 := fun A _ hA =>
    legRounds_tile_zero h (Or.inl fun hx => hA ((h A).2.2.1 x hx).symm)
  split_ifs with hS
  · exact Finset.sum_eq_single_of_mem _ hS h0
  · exact Finset.sum_eq_zero fun A hA => h0 A hA fun e => hS (e ▸ hA)

/-- The change vanishes off the residual cells. -/
private theorem legRounds_supp (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    {x z : Site L} (hx : x ∉ r.supp S ∨ z ∉ r.supp S) : r.Δ S x z = 0 := by
  classical
  rw [legRounds_apply h]
  split_ifs with hS
  · refine legRounds_tile_zero h (hx.imp ?_ ?_) <;>
      exact fun h1 h2 => h1 (Finset.mem_biUnion.2 ⟨_, hS, h2⟩)
  · rfl

/-- The change is real symmetric. -/
private theorem legRounds_sym (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂)) :
    RealSym (r.Δ S) := by
  refine ⟨?_, fun x z => ?_⟩
  · refine isSelfAdjoint_sum S fun A _ => ?_
    exact IsSelfAdjoint.add (h A).2.1.1
      (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (r.dg A x)))
  · rw [legRounds_apply h]
    split_ifs
    · rw [Matrix.add_apply, Complex.add_im, (h _).2.1.2, zero_add, rdiag, diagonal_apply]
      split_ifs <;> simp
    · rfl

/-- The range and the row sums of the change. -/
private theorem legRounds_hop (h : ResidOK D₂ M K tile C r) (hM : 0 ≤ M)
    (S : Finset (TileIndex N₁ N₂)) {Kp : ℝ} (hK : M ^ D₂ ≤ Kp) : HopRange (r.Δ S) Kp := by
  have hP : 0 ≤ M ^ D₂ := Real.rpow_nonneg hM _
  have hoff : ∀ x z, x ≠ z → ‖r.Δ S x z‖ ≤ ‖r.lr (tile x) x z‖ := fun x z hxz => by
    rw [legRounds_apply h]
    split_ifs
    · rw [Matrix.add_apply, rdiag, diagonal_apply_ne _ hxz, add_zero]
    · rw [norm_zero]; exact norm_nonneg _
  have hh := fun A => (h A).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun x z hxz => ?_, fun x => ?_⟩
  · have hne : x ≠ z := by
      rintro rfl
      rw [torusDist_self, Nat.cast_zero] at hxz
      linarith
    have h1 := hoff x z hne
    rw [(hh (tile x)).1 x z (hK.trans_lt hxz), norm_zero] at h1
    exact norm_le_zero_iff.1 h1
  · refine le_trans (Finset.sum_le_sum fun z hz => ?_) (((hh (tile x)).2 x).trans hK)
    exact hoff x z (Finset.ne_of_mem_erase hz).symm

/-- The number of residual cells and the norm of the change. -/
private theorem legRounds_size (h : ResidOK D₂ M K tile C r) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (S : Finset (TileIndex N₁ N₂)) :
    ((r.supp S).card : ℝ) + ‖r.Δ S‖ ≤ M ^ D₂ * S.card +
      (2 * M ^ D₂ + K ^ (0.02 : ℝ) * dPow M (1 / 320000)) * ∑ A ∈ S, r.B A := by
  classical
  have hc : 0 ≤ K ^ (0.02 : ℝ) * dPow M (1 / 320000) :=
    mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (Real.rpow_nonneg hM _) _)
  have h1 : ((r.supp S).card : ℝ) ≤ ∑ A ∈ S, M ^ D₂ * (1 + r.B A) := by
    have h0 : ((r.supp S).card : ℝ) ≤ ∑ A ∈ S, ((r.cells A).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h0.trans (Finset.sum_le_sum fun A _ => ?_)
    exact (h A).2.2.2.2.2.2.2.2.1
  have h2 : ‖r.Δ S‖ ≤ ∑ A ∈ S, (M ^ D₂ * r.B A +
      K ^ (0.02 : ℝ) * dPow M (1 / 320000) * r.B A) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => (norm_add_le _ _).trans ?_)
    obtain ⟨hB, -, -, -, -, hm, hu, -, -, -, hn, -⟩ := h A
    refine add_le_add hn ?_
    unfold rdiag
    rw [l2_opNorm_diagonal]
    by_cases hAC : A ∈ C
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc hB)).2 fun x => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun x => |r.dg A x|) (fun x _ => abs_nonneg _)
        (Finset.mem_univ x)).trans (hm hAC).2
    · rw [(hu hAC).1]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc hB)).2 fun x => ?_
      simpa using mul_nonneg hc hB
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun A _ => by ring

/-- The range of the change lies in the coordinates of the support. -/
private theorem legRounds_src (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    (x : Site L) : srcSpace (r.Δ S) x ⊆ srcSpace (projOn (r.supp S)) x := by
  rintro ξ ⟨u, t, rfl⟩
  refine ⟨r.Δ S *ᵥ u, t, ?_⟩
  congr 1
  funext y
  unfold projOn
  rw [mulVec_diagonal]
  split_ifs with hy
  · rw [one_mul]
  · rw [zero_mul]
    simp only [mulVec, dotProduct]
    exact Finset.sum_eq_zero fun z _ => by rw [legRounds_supp h S (Or.inl hy), zero_mul]

/-- The residual cells of `S` as `m` disjoint pieces, each a part of `S` or empty. -/
private theorem legRounds_pieces (h : ResidOK D₂ M K tile C r) (G : SimpleGraph (TileIndex N₁ N₂))
    (S : Finset (TileIndex N₁ N₂)) {m : ℕ} (hm : (comps G S).card ≤ m) :
    ∃ Sp : Fin m → Finset (Site L), r.supp S = Finset.univ.biUnion Sp ∧
      (∀ c c', c ≠ c' → Disjoint (Sp c) (Sp c')) ∧
      ∀ c, Sp c = ∅ ∨ ∃ Q ∈ comps G S, Sp c = r.supp Q := by
  classical
  obtain ⟨g, hg⟩ : ∃ g, g = (comps G S).equivFin := ⟨_, rfl⟩
  have hcell : ∀ P x, x ∈ r.supp P → tile x ∈ P := fun P x hx => by
    obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
    rw [(h A).2.2.1 x hxA]; exact hA
  refine ⟨fun c => if hc : (c : ℕ) < (comps G S).card then r.supp (g.symm ⟨c, hc⟩).val else ∅, ?_,
    fun c c' hcc => Finset.disjoint_left.2 fun x hx hx' => ?_, fun c => ?_⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
      have hQ : compOf G S A ∈ comps G S := graphs_mem_comps.2 ⟨A, hA, rfl⟩
      refine ⟨⟨g ⟨_, hQ⟩, (Fin.is_lt _).trans_le hm⟩, ?_⟩
      simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      exact Finset.mem_biUnion.2 ⟨A, graphs_self_mem _ hA, hxA⟩
    · rintro ⟨c, hx⟩
      split_ifs at hx with hc
      · obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
        exact Finset.mem_biUnion.2 ⟨A, graphs_subset (g.symm ⟨c, hc⟩).property hA, hxA⟩
      · exact absurd hx (Finset.notMem_empty x)
  · simp only at hx hx'
    split_ifs at hx hx' with h1 h2 <;> try exact Finset.notMem_empty x (by assumption)
    have e := (graphs_eq_compOf (g.symm ⟨c, h1⟩).property (hcell _ _ hx)).symm.trans
      (graphs_eq_compOf (g.symm ⟨c', h2⟩).property (hcell _ _ hx'))
    have := g.symm.injective (Subtype.ext e)
    exact hcc (Fin.ext (by simpa using this))
  · simp only
    split_ifs with hc
    · exact Or.inr ⟨_, (g.symm ⟨c, hc⟩).property, rfl⟩
    · exact Or.inl rfl

end Residuals

/-- `OpNormLe` at the operator norm. -/
theorem legRounds_op_norm {l : ℕ} [NeZero l] (A : Matrix (Site l) (Site l) ℂ) :
    OpNormLe A ‖A‖ := by
  refine rootFixed_op_of_nrm fun v => ?_
  rw [transferSquares_nrm_eq, transferSquares_nrm_eq]
  exact l2_opNorm_mulVec A (WithLp.toLp 2 v)

/-- A real diagonal does not change the range and the row sums. -/
private theorem legRounds_hop_ham {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    {K₁ K₂ : ℝ} (hK : 0 ≤ K₁) (hK2 : K₁ ≤ K₂) (hH : HopRange H0 K₁) (Z : Site l → ℝ) :
    HopRange (respHam' H0 Z) K₂ := by
  refine ⟨fun x z hxz => ?_, fun x => ?_⟩
  · have hne : x ≠ z := by
      rintro rfl
      rw [torusDist_self, Nat.cast_zero] at hxz
      linarith
    rw [respHam', Matrix.add_apply, hH.1 x z (hK2.trans_lt hxz), diagonal_apply_ne _ hne, add_zero]
  · refine le_trans (le_of_eq ?_) ((hH.2 x).trans hK2)
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [respHam', Matrix.add_apply, diagonal_apply_ne _ (Finset.ne_of_mem_erase hz).symm, add_zero]

/-! ### The start of a leg without a passing component -/

set_option maxHeartbeats 800000 in
-- the tests at the two orders and the two starts are one argument in one context
/-- The entrance of the next leg at a round without a passing component: the high bounds of the
state at the order `4k` give the premises of the leg recovery at the unchanged state. -/
theorem legRounds_same (κm κp Ck δk δn lamOp : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (k : ℕ) (hk : 600 ≤ k)
    (hδk : 0 < δk) (hδn : 0 < δn ∧ δn ≤ 1) (hl : 0 < lamOp) :
    ∃ Cin₀ Ap₀ : ℝ, 0 ≤ Cin₀ ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (G G' : Spatial.CellGrid l)
      (i A0 Ap lamA env Cin : ℝ) (Hc Hp : ℕ → ℝ), 0 < d.h → (∀ a, 0 < d.mass a) →
      1 ≤ A0 → Ap₀ ≤ Ap → Cin₀ ≤ Cin → G.Comparable κm κp (ellOf d) →
      G'.Comparable (1 / 2) 2 (ellOf d) → (∀ I, IsRect (cellSet G' I)) → EntranceHigh d k Ck G →
      EntranceHigh d (4 * k) Ck G → (∀ j ∈ ({0, 60, 120} : Finset ℕ), 4 * d.J j ≤ Hc j + Hp j) →
      δk ^ (4 * k) * d.J (2 * k) ≤ 1 / 10 ^ 12 →
      dWeight δn 2 i i ^ (4 * (4 * k)) * d.J (2 * (4 * k)) ≤ 1 / 10 ^ 12 →
      (∀ a, ‖d.ν a‖ + 1 / d.y a ≤ env) →
      LegEntry (legSched k δk δn 2 i A0 Ap lamA lamOp) d i G' 6 Hc Hp env Cin k := by
  obtain ⟨C₁, A₁, hC₁, h1⟩ := highImprove_start κm κp 6 hκ k hk δk lamOp Ck hδk hl
  obtain ⟨C₂, A₂, -, h2⟩ := highImprove_start κm κp 6 hκ (4 * k) (by omega) 1 lamOp Ck one_pos hl
  refine ⟨max C₁ C₂, max 0 (max A₁ A₂), hC₁.trans (le_max_left _ _), ?_⟩
  intro l _ d G G' i A0 Ap lamA env Cin Hc Hp hh hc hA0 hAp hCin hG hG' hrect hE1 hE2 hJ hw1 hw2
    henv
  simp only [max_le_iff] at hAp hCin
  obtain ⟨sc, hsc⟩ : ∃ sc, sc = legSched k δk δn 2 i A0 Ap lamA lamOp := ⟨_, rfl⟩
  have hdk : sc.dw k i = δk := by simp [hsc, legSched]
  have h4k : sc.dw (4 * k) i = dWeight δn 2 i i := by
    simp [hsc, legSched, show 4 * k ≠ k by omega]
  have hord : ∀ m ∈ sc.orders, m = k ∨ m = 4 * k := by simp [hsc, legSched]
  have hA : sc.A i = A0 + Ap := by simp [hsc, legSched, AWeight]
  have hL : sc.lamOp = lamOp := by rw [hsc]; rfl
  have hdn : 0 ≤ dWeight δn 2 i i ∧ dWeight δn 2 i i ≤ 1 :=
    ⟨le_min hδn.1.le (Real.exp_pos _).le, (min_le_left _ _).trans hδn.2⟩
  have hc0 : ∀ a, 0 ≤ d.mass a := fun a => (hc a).le
  obtain ⟨a1, a2, a3⟩ := h1 l ⟨k, {k}, fun _ _ => δk, fun _ => A0 + Ap, lamOp⟩ d i (A0 + Ap) G G'
    rfl rfl (fun _ => rfl) rfl (fun _ => rfl) (by linarith) hh hc hG hG' hE1
  obtain ⟨b1, -, b3⟩ := h2 l ⟨4 * k, {4 * k}, fun _ _ => 1, fun _ => A0 + Ap, lamOp⟩ d i (A0 + Ap)
    G G' rfl rfl (fun _ => rfl) rfl (fun _ => rfl) (by linarith) hh hc hG hG' hE2
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (Site l → ℂ) → ℝ, Λ = fun x => lamOp * (A0 + Ap) ^ (2 + Probe.dExp) *
    (wNorm bStar d.mass x + (A0 + Ap) ^ (-Probe.dExp) * wNorm (4 / 3) d.mass x) := ⟨_, rfl⟩
  have hΛ0 : ∀ x, 0 ≤ Λ x := fun x => by
    have h3 := detect_wNorm_nonneg bStar d.mass hc x
    have h4 := detect_wNorm_nonneg (4 / 3) d.mass hc x
    have : 0 < A0 + Ap := by linarith
    rw [hΛ]; positivity
  have hΛs : ∀ x, sc.Lfun i * sc.Lam d.mass i x = Λ x := fun x => by
    unfold Schedule.Lfun Schedule.Lam; rw [hA, hL, hΛ]
  have hwt : ∀ (B : Finset (Site l)) (v : Site l → ℂ), wNorm 4 d.mass
      (fun y => ((dWeight δn 2 i i * rhoSet d B y) ^ (4 * k) : ℝ) * v y) ≤
        wNorm 4 d.mass (fun y => ((1 * rhoSet d B y) ^ (4 * k) : ℝ) * v y) := fun B v => by
    have hρ := afterJump_rhoSet_nonneg d B
    exact legPlateau_weight_mono hc0 (fun y => pow_nonneg (mul_nonneg hdn.1 (hρ y)) _)
      (fun y => pow_le_pow_left₀ (mul_nonneg hdn.1 (hρ y))
        (mul_le_mul_of_nonneg_right hdn.2 (hρ y)) _) v
  have hloc : ∀ B : Finset (Site l), IsRect B → (∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ 6) →
      ∀ x : Site l → ℂ, (∀ a ∉ B, x a = 0) →
      ∀ S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)), wNorm 4 d.mass (S *ᵥ x) ≤ Λ x ∧
        ∀ m ∈ sc.orders, wNorm 4 d.mass (fun y => ((sc.dw m i * rhoSet d B y) ^ m : ℝ) *
          (S *ᵥ x) y) ≤ Λ x := by
    intro B hB hdiam x hx S hS
    have e : ∀ t : ℝ, t ≤ 1 / 2 * (lamOp * (A0 + Ap) ^ (2 + Probe.dExp)) * (wNorm bStar d.mass x +
        (A0 + Ap) ^ (-Probe.dExp) * wNorm (4 / 3) d.mass x) → t ≤ Λ x := fun t ht => by
      have h3 := hΛ0 x
      have h4 : t ≤ 1 / 2 * Λ x := ht.trans (le_of_eq (by rw [hΛ]; ring))
      linarith
    refine ⟨e _ (a3 B hB hdiam x hx S hS).1, fun m hm => ?_⟩
    rcases hord m hm with rfl | rfl
    · rw [hdk]; exact e _ ((a3 B hB hdiam x hx S hS).2 _ (Finset.mem_singleton_self _))
    · rw [h4k]
      exact (hwt B _).trans (e _ ((b3 B hB hdiam x hx S hS).2 _ (Finset.mem_singleton_self _)))
  have hJw : ∀ m ∈ sc.orders, sc.dw m i ^ (4 * m) * d.J (2 * m) ≤ 1 / 10 ^ 12 := fun m hm => by
    rcases hord m hm with rfl | rfl
    · rw [hdk]; exact hw1
    · rw [h4k]; exact hw2
  have hceil : ∀ j, ceilH (Hc j) (Hp j) i i = Hc j + Hp j := fun j => by simp [ceilH]
  have hres : ∀ I (x : Site l → ℂ), ∀ a ∉ cellSet G' I, restrictTo (cellSet G' I) x a = 0 :=
    fun I x a ha => by simp [restrictTo, ha]
  have hdiam : ∀ I, ∀ a ∈ cellSet G' I, ∀ b ∈ cellSet G' I, d.rho a b ≤ 6 := fun I a ha b hb =>
    (detect_cell_diam d G' (1 / 2) 2 hG' hh a b
      ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)).trans (by norm_num)
  have hn := fun I x => detect_wNorm_nonneg (4 / 3) d.mass hc (restrictTo (cellSet G' I) x)
  rw [← hsc]
  refine ⟨⟨fun j hj => ?_, ⟨fun m hm => (hJw m hm).trans (by norm_num), fun S hS =>
    ⟨fun x => ?_, fun I x m hm => ?_⟩⟩, fun B hB hd x hx S hS => ?_, henv⟩, fun j hj => ?_,
    fun m hm => hJw m (by rw [hsc]; exact hm), fun S hS I x => ⟨?_, fun m hm => ?_⟩⟩
  · rw [hceil]; linarith [hJ j hj, detect_J_nonneg d hc j]
  · rw [hA]; exact a2 S hS x
  · rw [hΛs]
    exact (hloc _ (hrect I) (hdiam I) _ (hres I x) S hS).2 m hm
  · simp only [one_mul, hΛs]
    exact hloc B hB hd x hx S hS
  · rw [hceil]; linarith [hJ j hj]
  · exact ((a1 S hS I x).1).trans (mul_le_mul_of_nonneg_right hCin.1 (hn I x))
  · rcases hord m hm with rfl | rfl
    · rw [hdk]; exact ((a1 S hS I x).2 _ (Finset.mem_singleton_self _)).trans
        (mul_le_mul_of_nonneg_right hCin.1 (hn I x))
    · rw [h4k]; exact ((hwt _ _).trans ((b1 S hS I x).2 _ (Finset.mem_singleton_self _))).trans
        (mul_le_mul_of_nonneg_right hCin.2 (hn I x))

/-! ### The light components of a round -/

section Host

variable {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e M : ℝ} {ω : h.Ω}

open Classical in
/-- The supertiles of the light components at level `j`. -/
def legRounds_light (h : TrnHost) (pr : CenPar) (M : ℝ) (ω : h.Ω) (j : ℕ) :
    Finset (TileIndex h.N₁ h.N₂) :=
  Finset.univ.filter fun A => ∃ P, h.Tst pr M ω j P ∧ A ∈ P

/-- When all tests of the level `i + 1` pass, the accepted change is that of all light
components. -/
theorem legRounds_acc (hok : h.OK lo pr e M) (hw : ω ∈ h.warm) {i : ℕ}
    (hi : i + 1 < lvJ pr M + 500) (hpass : h.PassAt pr M (i + 1) ω) :
    h.R.Δacc i ω = (h.rs ω).Δ (legRounds_light h pr M ω (i + 1)) := by
  classical
  have hres := (hok.resid ω hw).1
  obtain ⟨hnc, hc⟩ := hok.comp.2.2 (i + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hnc hc
  have hT : ∀ P, (h.gdT pr M ω).Elig (h.failT pr M ω) (i + 1) P ↔ h.Tst pr M ω (i + 1) P :=
    fun P => ⟨fun H => ⟨H.1, fun _ => H.2⟩, fun H => ⟨H.1, H.2 hi⟩⟩
  have e1 : h.R.Δacc i ω = ∑ P, if h.Tst pr M ω (i + 1) P then (h.rs ω).Δ P else 0 := by
    unfold LegRun.Δacc
    rw [Finset.sum_filter, hnc, ← Fin.sum_univ_eq_sum_range (fun c => if h.R.acc i c ω then
      h.R.comp i c ω else 0), ← Equiv.sum_comp (Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂)))]
    refine Finset.sum_congr rfl fun P _ => ?_
    obtain ⟨c1, c2, c3⟩ := hc P ω
    by_cases he : (h.gdT pr M ω).Elig (h.failT pr M ω) (i + 1) P
    · have he' : (h.gdT pr M ω).Elig (fun i Q => ¬ Tests h.R h.rs (lvθ pr M i) ω i Q) (i + 1) P :=
        he
      rw [ite_eq_left he'] at c1 c2
      rw [c1, c2] at c3
      rw [c1, ite_eq_left ((hT P).1 he), ite_eq_left (c3.2 (hpass P ((hT P).1 he)))]
    · have he' : ¬ (h.gdT pr M ω).Elig (fun i Q => ¬ Tests h.R h.rs (lvθ pr M i) ω i Q)
        (i + 1) P := he
      rw [ite_eq_right he'] at c1
      rw [c1, ite_self, ite_eq_right fun H => he ((hT P).2 H)]
  ext x z
  rw [e1, Matrix.sum_apply, legRounds_apply hres]
  have e2 : ∀ P, (if h.Tst pr M ω (i + 1) P then (h.rs ω).Δ P else 0) x z =
      if h.Tst pr M ω (i + 1) P ∧ h.tile x ∈ P then
        ((h.rs ω).lr (h.tile x) + rdiag ((h.rs ω).dg (h.tile x))) x z else 0 := fun P => by
    by_cases h1 : h.Tst pr M ω (i + 1) P
    · rw [ite_eq_left h1, legRounds_apply hres]; exact if_congr (by simp [h1]) rfl rfl
    · rw [ite_eq_right h1, ite_eq_right fun H => h1 H.1]; rfl
  simp only [e2, legRounds_light, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hex : ∃ P, h.Tst pr M ω (i + 1) P ∧ h.tile x ∈ P
  · obtain ⟨P, hP, hxP⟩ := id hex
    rw [ite_eq_left hex, Finset.sum_eq_single_of_mem P (Finset.mem_univ _), ite_eq_left ⟨hP, hxP⟩]
    exact fun Q _ hQ => ite_eq_right fun H => hQ
      ((graphs_eq_compOf H.1.1 H.2).symm.trans (graphs_eq_compOf hP.1 hxP))
  · rw [ite_eq_right hex]
    exact Finset.sum_eq_zero fun P _ => ite_eq_right fun H => hex ⟨P, H⟩

/-- Each cell has a light component at the level `j` which holds, among the supertiles with a
residual site within `e^{4T}` of the cell, exactly those of all light components. -/
private theorem legRounds_choice (hok : h.OK lo pr e M) (j : ℕ) (hj : 2 ≤ j) {κm κp ℓ : ℝ}
    {cg : Spatial.CellGrid h.L} (hcg : cg.Comparable κm κp ℓ)
    (hgeo : 2 * Real.exp (4 * lvT pr M j) + κp * ℓ ≤ Real.exp (10 * lvT pr M j))
    {S₀ : Finset (TileIndex h.N₁ h.N₂)} (hS₀ : h.Tst pr M ω j S₀) (I : Fin cg.k₁ × Fin cg.k₂) :
    ∃ S, h.Tst pr M ω j S ∧ ∀ x : Site h.L,
      (∃ u ∈ cellSet cg I, (torusDist x u : ℝ) ≤ Real.exp (4 * lvT pr M j)) →
      (h.tile x ∈ legRounds_light h pr M ω j ↔ h.tile x ∈ S) := by
  classical
  have hmem : ∀ x S, h.Tst pr M ω j S → h.tile x ∈ S → h.tile x ∈ legRounds_light h pr M ω j :=
    fun x S hS hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, S, hS, hx⟩
  by_cases hex : ∃ x : Site h.L, h.tile x ∈ legRounds_light h pr M ω j ∧
      ∃ u ∈ cellSet cg I, (torusDist x u : ℝ) ≤ Real.exp (4 * lvT pr M j)
  swap
  · exact ⟨S₀, hS₀, fun x h2 => ⟨fun h1 => absurd ⟨x, h1, h2⟩ hex, hmem x S₀ hS₀⟩⟩
  obtain ⟨x, hx, u, hu, hxu⟩ := hex
  obtain ⟨-, S, hS, hxS⟩ := Finset.mem_filter.1 hx
  refine ⟨S, hS, fun z ⟨v, hv, hzv⟩ => ⟨fun hz => ?_, hmem z S hS⟩⟩
  obtain ⟨-, S', hS', hzS⟩ := Finset.mem_filter.1 hz
  by_cases hxz : h.tile x = h.tile z
  · rwa [← hxz]
  have hdist : (torusDist x z : ℝ) ≤ Real.exp (10 * lvT pr M j) := by
    have t1 : (torusDist x z : ℝ) ≤ torusDist x u + torusDist u z := by
      exact_mod_cast transferSquares_torusDist_triangle x u z
    have t2 : (torusDist u z : ℝ) ≤ torusDist u v + torusDist v z := by
      exact_mod_cast transferSquares_torusDist_triangle u v z
    have t3 := uniform_cell_diam cg hcg I u hu v hv
    rw [transferSquares_torusDist_comm] at hzv
    linarith
  have hadj : ((h.gdT pr M ω).act j).Adj (h.tile x) (h.tile z) :=
    Or.inl ((hok.edges.2.2 j hj _ _).2 ⟨hxz, x, z, rfl, rfl, hdist⟩)
  have h1 := graphs_subset hS.1 hxS
  have h2 := graphs_subset hS'.1 hzS
  rw [← graphs_eq_compOf hS.1 hxS, ← graphs_compOf_adj h1 h2 hadj]
  exact graphs_self_mem _ h2

/-- The premises of the transfer of §30.3 at a round before the last, when a light component is
tested and all pass, for any comparable grid. -/
theorem legRounds_hyp (hok : h.OK lo pr e M) (hw : ω ∈ h.warm) {clo chi Hn An T q : ℝ} {s i : ℕ}
    (hJ : 1 ≤ lvJ pr M) (h1 : 1 ≤ s) (h5 : s < 500) (hn : 1 ≤ ⌊roundA M s * h.K M⌋₊)
    (hi : i + 1 = lvJ pr M + s) (hT : T = roundTime pr.C₁ pr.Rs M s)
    (hH₃ : 0 ≤ pr.H₃) (hK : 1 ≤ h.K M) (hM : 1 ≤ M)
    (hp1 : M ^ lo.D₂ ≤ h.K M ^ (2 * lo.D₂ + 4))
    (hp2 : h.K M ^ (2 * lo.D₂) ≤ h.K M ^ (2 * lo.D₂ + 4))
    (hp3 : (3 * M ^ lo.D₂ + h.K M ^ (0.02 : ℝ) * dPow M (1 / 320000)) * (pr.H₃ * pVol h.L) ≤
      h.K M ^ (2 * lo.D₂ + 4))
    (hgeo : 2 * Real.exp (4 * T) + lo.κp * Spatial.ellAt (h.K M) T ≤ Real.exp (10 * T))
    (hpass : h.PassAt pr M (i + 1) ω)
    (hresp : ∀ S, h.Tst pr M ω (i + 1) S → h.RespS lo pr M s ω S)
    (hcand : ∀ S, h.Tst pr M ω (i + 1) S → h.TrnCand pr M ω s S)
    (hne : ∃ S, h.Tst pr M ω (i + 1) S) {cg : Spatial.CellGrid h.L} {d : RespData h.L}
    (hd : d = h.dR ω (i + 1)) (hsym : RealSym (h.Href ω i (h.R.ret (i + 1))))
    (hroot : IsPositiveRoot (h.Href ω i (h.R.ret (i + 1))) 0 d.β d.ν)
    (hG : d.G = (fieldPencil (h.Href ω i (h.R.ret (i + 1))) 0 d.β d.ν)⁻¹)
    (hdm : d.m = h.K M) (hdβ : d.β = remVar (1 / h.K M) T)
    (hcg : cg.Comparable lo.κm lo.κp (ellOf d)) (hell : ellOf d = Spatial.ellAt (h.K M) T)
    (hmass : ∀ I, clo ≤ cg.cellMass d.mass I ∧ cg.cellMass d.mass I ≤ chi)
    (hpre : PreReturn d cg q (Real.exp (pr.c₃ * roundA M s / 100 * T)) Hn An (4 * pr.k)) :
    ∃ Δc Sc, TransferHypResp (h.Href ω i (h.R.ret (i + 1))) 0 d cg (h.R.Δacc i ω) Δc Sc lo.κm
      lo.κp clo chi pr.k (srcOf lo.Sl pr.Hs) q Hn An (pr.c₂ * roundA M s) (pr.c₃ * roundA M s)
      (pr.c₃ * roundA M s / 100) T (d.m ^ (2 * lo.D₂ + 4)) ⌊pr.H₃ * mPrev M s⌋₊
      ⌊roundA M s * d.m⌋₊ := by
  classical
  have hK0 : 0 < h.K M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hres := (hok.resid ω hw).1
  obtain ⟨S₀, hS₀⟩ := hne
  have hsi : i + 1 - lvJ pr M = s := by omega
  have hlT : lvT pr M (i + 1) = T := by
    unfold lvT; rw [ite_eq_right (by omega), hsi, hT]
  have hθ : lvθ pr M (i + 1) = pr.c₃ * roundA M s := by
    unfold lvθ; rw [ite_eq_right (by omega), hsi]
  have htN : tN h.R (i + 1) = T := (hok.nodes.1 _ (by omega) (by omega)).trans hlT
  choose Sf hSf hSloc using fun I => legRounds_choice (ω := ω) hok (i + 1)
    (by omega) hcg (by rw [hlT, hell]; exact hgeo) hS₀ I
  have hβ' : d.β = Real.exp (-T) / d.m := by rw [hdm, hdβ]; unfold remVar; ring
  have hvol : 1 ≤ pVol h.L := hok.range.1.2.2.2.1
  have hR : ∀ S, h.Tst pr M ω (i + 1) S → _ := fun S hS => hresp S hS
  unfold TrnHost.RespS at hR
  simp only [← hi, Nat.add_sub_cancel, ← hd, ← hT] at hR
  rw [legRounds_acc hok hw (by omega) hpass]
  refine ⟨fun I => (h.rs ω).Δ (Sf I), fun I => (h.rs ω).supp (Sf I), hsym, hroot, hG,
    by rw [hdm]; exact hK0, hβ', hcg, hmass, hpre, legRounds_sym hres _, ?_, ?_,
    fun I => ⟨⟨fun x z hx => legRounds_supp hres _ hx, legRounds_sym hres _, ‖(h.rs ω).Δ (Sf I)‖,
      norm_nonneg _, legRounds_op_norm _, ?_⟩, ?_, ?_⟩, fun I x z hx => ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [hdm]
    exact legRounds_hop_ham (by positivity) hp2 (hok.hop i ω) _
  · rw [hdm]; exact legRounds_hop hres hM0 _ hp1
  · rw [hdm]
    refine (legRounds_size hres hM0 hK0.le (Sf I)).trans (le_trans ?_ hp3)
    obtain ⟨-, -, -, w1, w2, -, -, -, -⟩ := hcand _ (hSf I)
    have hp0 : 0 ≤ pr.H₃ * pVol h.L := mul_nonneg hH₃ (by linarith)
    have hD1 : 1 ≤ Transmission.transD M := Real.one_le_rpow hM (by norm_num)
    have w3 : ((Sf I).card : ℝ) ≤ pr.H₃ * pVol h.L := w2.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by linarith)
        (Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num))) hH₃)
    have hP : 0 ≤ M ^ lo.D₂ := Real.rpow_nonneg hM0 _
    have hc : 0 ≤ h.K M ^ (0.02 : ℝ) * dPow M (1 / 320000) :=
      mul_nonneg (Real.rpow_nonneg hK0.le _) (Real.rpow_nonneg (Real.rpow_nonneg hM0 _) _)
    have k1 := mul_le_mul_of_nonneg_left w3 hP
    have k2 := mul_le_mul_of_nonneg_left w1 (add_nonneg (mul_nonneg zero_le_two hP) hc)
    linarith
  · rw [hdm]; exact legRounds_hop hres hM0 _ hp1
  · obtain ⟨-, -, -, -, -, -, -, -, w9⟩ := hcand _ (hSf I)
    rw [← hi, Nat.add_sub_cancel] at w9
    obtain ⟨Sp, p1, p2, p3⟩ := legRounds_pieces hres ((h.gdT pr M ω).act i) (Sf I)
      (m := ⌊pr.H₃ * mPrev M s⌋₊) (Nat.le_floor w9)
    refine ⟨Sp, p1, p2, fun c => ?_⟩
    rw [hdm]
    rcases p3 c with h1 | ⟨Q, hQ, h1⟩ <;> rw [h1]
    · exact singLe_of_card _ _ (by rw [Finset.card_empty]; omega) (Real.exp_pos _).le
    · exact (hR _ (hSf I)).2 Q hQ
  · beta_reduce
    rw [legRounds_apply hres, legRounds_apply hres]
    exact if_congr (hSloc I x (by rw [hlT]; exact hx)) rfl rfl
  · intro i' ξ hξ
    obtain ⟨h1, h2⟩ := (hR _ (hSf (cg.cell x))).1 x i' ξ (legRounds_src hres _ x hξ)
    exact ⟨h1, fun j hj hj' ζ hζ => h2 j hj hj' ζ (legRounds_src hres _ x hζ)⟩
  · have h1 := hpass _ (hSf (cg.cell x)) x
    rwa [hθ, htN, show h.R.datAt ω (i + 1 - 1) (h.R.ret (i + 1)) = d from hd.symm] at h1

end Host

end Anderson2D.Trans
