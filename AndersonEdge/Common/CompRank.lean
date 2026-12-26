module

public import AndersonEdge.Common.Clock
public import AndersonEdge.Common.Tiles

/-!
# Rank and size of an eligible component

§25.4 [sub:common-path-4]: (25.3) [eq:G97] for a component whose charge is at most
`U_t = tu^{.00008}`, the least charge of an active tile, and the moment of the active charges.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial Anderson2D.Forest Anderson2D.Inner

noncomputable section

namespace AndersonEdge

/-- The components that are eligible at the end `t` of an interval, §25.4 [sub:common-path-4]: the
components of the graph at `t` on the surviving tiles `X` with active charge at most
`U_t = tu^{.00008}`. -/
def EligComp {l k : ℕ} [NeZero k] (u h t : ℝ) (Fa : TileIndex k k → Finset (Site l))
    (B : TileIndex k k → ℝ) (X P : Finset (TileIndex k k)) : Prop :=
  P ∈ comps (joinG h Fa t) X ∧ ∑ a ∈ P, B a ≤ t * u ^ (0.00008 : ℝ)

/-- A nonzero matrix has nonzero rank, used for the active tiles of §25.4 [sub:common-path-4]. -/
private lemma compRank_rank_pos {n : Type*} [Finite n] {M : Matrix n n ℂ}
    (hM : M ≠ 0) : 1 ≤ M.rank := by
  classical
  have := Fintype.ofFinite n
  refine Nat.one_le_iff_ne_zero.2 fun h => hM ?_
  rw [← Matrix.finrank_range_mulVecLin] at h
  have h1 : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h
  rw [LinearMap.range_eq_bot] at h1
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVecLin_apply, h1, zero_mulVec, LinearMap.zero_apply]

/-- The rank of a sum is at most the sum of the ranks, for (25.3) [eq:G97]. -/
private lemma compRank_rank_sum {n ι : Type*} [Finite n] (s : Finset ι)
    (M : ι → Matrix n n ℂ) : (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  have := Fintype.ofFinite n
  have two : ∀ A B : Matrix n n ℂ, (A + B).rank ≤ A.rank + B.rank := fun A B => by
    have h : LinearMap.range (A + B).mulVecLin ≤
        LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
      ← Matrix.finrank_range_mulVecLin]
    exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (two _ _).trans (Nat.add_le_add_left ih _)

/-- The square of the Hilbert–Schmidt norm of a Hermitian matrix of operator norm at most `c` is at
most its rank times `c²`, for the first norm in (25.3) [eq:G97]. -/
private lemma compRank_hs_le {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ}
    (hM : M.IsHermitian) {c : ℝ} (hc : OpNormLe M c) :
    ∑ x, ∑ z, ‖M x z‖ ^ 2 ≤ (M.rank : ℝ) * c ^ 2 := by
  have hev : ∀ i, hM.eigenvalues i ^ 2 ≤ c ^ 2 := fun i => by
    have h1 := hc (⇑(hM.eigenvectorBasis i))
    have h2 : ∑ a, ‖hM.eigenvectorBasis i a‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hM.eigenvectorBasis.orthonormal.1 i, one_pow]
    simp only [hM.mulVec_eigenvectorBasis, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, ← Finset.mul_sum] at h1
    rwa [h2, mul_one, mul_one] at h1
  have htr : (M * M).trace = ∑ i, ((hM.eigenvalues i : ℂ)) ^ 2 := by
    conv_lhs => rw [hM.spectral_theorem]
    rw [← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul, diagonal_mul_diagonal, trace_diagonal]
    simp [sq]
  have hhs : (M * M).trace = ((∑ x, ∑ z, ‖M x z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← hM.apply z x, ← starRingEnd_apply, Complex.mul_conj']
  have hsum : ∑ x, ∑ z, ‖M x z‖ ^ 2 = ∑ i, hM.eigenvalues i ^ 2 := by
    exact_mod_cast hhs.symm.trans htr
  rw [hsum, hM.rank_eq_card_non_zero_eigs, Fintype.card_subtype, ← nsmul_eq_mul,
    ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · exact hev i
  · rw [not_not.1 h]
    simp

/-- The sum of the moduli of the entries of a Hermitian matrix supported on `F × F`, for the first
norm in (25.3) [eq:G97]. -/
private lemma compRank_entry_sum {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ}
    (hM : M.IsHermitian) {c : ℝ} (hc0 : 0 ≤ c) (hc : OpNormLe M c) (F : Finset (Site l))
    (hF : ∀ x z, M x z ≠ 0 → x ∈ F ∧ z ∈ F) :
    ∑ x, ∑ z, ‖M x z‖ ≤ (F.card : ℝ) * c * M.rank := by
  have h1 : ∑ x, ∑ z, ‖M x z‖ = ∑ p ∈ F ×ˢ F, ‖M p.1 p.2‖ := by
    rw [← Fintype.sum_prod_type']
    refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
    by_contra h
    exact hp (Finset.mem_product.2 (hF _ _ (norm_ne_zero_iff.1 h)))
  have h2 : ∑ p ∈ F ×ˢ F, ‖M p.1 p.2‖ ^ 2 ≤ (M.rank : ℝ) * c ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (F ×ˢ F))
      fun _ _ _ => sq_nonneg _).trans ?_
    rw [Fintype.sum_prod_type]
    exact compRank_hs_le hM hc
  have h3 : (M.rank : ℝ) ≤ (M.rank : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
  rw [h1]
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).1 ?_
  calc (∑ p ∈ F ×ˢ F, ‖M p.1 p.2‖) ^ 2
      ≤ ((F ×ˢ F).card : ℝ) * ∑ p ∈ F ×ˢ F, ‖M p.1 p.2‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ ((F ×ˢ F).card : ℝ) * ((M.rank : ℝ) ^ 2 * c ^ 2) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
    _ = ((F.card : ℝ) * c * M.rank) ^ 2 := by
        rw [Finset.card_product, Nat.cast_mul]
        ring

/-- A ball of radius `m` on the cycle has at most `2m + 1` points, for the area of the region of a
tile in §25.5 [sub:common-path-5]. -/
private lemma compRank_cyc_ball {l : ℕ} [NeZero l] (x : ZMod l) (m : ℕ) (s : Finset (ZMod l))
    (hs : ∀ z ∈ s, cyclicDist x z ≤ m) : s.card ≤ 2 * m + 1 := by
  have h : s ⊆ (Finset.range (m + 1)).image (fun j : ℕ => x - (j : ZMod l)) ∪
      (Finset.range m).image (fun j : ℕ => x + ((j + 1 : ℕ) : ZMod l)) := by
    intro z hz
    have h1 := hs z hz
    unfold cyclicDist at h1
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases min_le_iff.1 h1 with h2 | h2
    · refine Or.inl ⟨(x - z).val, Finset.mem_range.2 (by omega), ?_⟩
      rw [ZMod.natCast_zmod_val, sub_sub_cancel]
    · rcases Nat.eq_zero_or_pos (z - x).val with h3 | h3
      · refine Or.inl ⟨0, Finset.mem_range.2 (by omega), ?_⟩
        rw [ZMod.val_eq_zero, sub_eq_zero] at h3
        rw [h3, Nat.cast_zero, sub_zero]
      · refine Or.inr ⟨(z - x).val - 1, Finset.mem_range.2 (by omega), ?_⟩
        rw [Nat.sub_add_cancel h3, ZMod.natCast_zmod_val, add_sub_cancel]
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := Finset.card_image_le (s := Finset.range (m + 1)) (f := fun j : ℕ => x - (j : ZMod l))
  have h2 := Finset.card_image_le (s := Finset.range m)
    (f := fun j : ℕ => x + ((j + 1 : ℕ) : ZMod l))
  rw [Finset.card_range] at h1 h2
  omega

/-- A tile with a residual has charge at least `u^{.00018}`, §25.4 [sub:common-path-4]. -/
theorem actCh_min {l k : ℕ} [NeZero l] [NeZero k] {Ω : Type*} {mp : MeasurableSpace Ω}
    [MeasurableSpace Ω] {μ : Measure Ω} {κ Ca u h T : ℝ} {A : Set Ω}
    {Fa : TileIndex k k → Finset (Site l)} {R : Ω → TileIndex k k → Matrix (Site l) (Site l) ℂ}
    {BA : Ω → TileIndex k k → ℝ} (hR : TileSum mp μ κ Ca u h T A Fa R BA) (hu : 1 ≤ u) {ω : Ω}
    (hω : ω ∈ A) {a : TileIndex k k} (ha : R ω a ≠ 0) :
    actCh A R BA ω a = BA ω a ∧ u ^ (0.00018 : ℝ) ≤ BA ω a := by
  refine ⟨ite_eq_left ⟨hω, ha⟩, ?_⟩
  have hu0 : 0 < u := by linarith
  rcases le_or_gt (BA ω a) (u ^ (0.99 : ℝ)) with h1 | h1
  · have h2 := hR.rank ω hω a h1
    have h3 : (1 : ℝ) ≤ (R ω a).rank := by exact_mod_cast compRank_rank_pos ha
    have h4 := mul_le_mul_of_nonneg_left (h3.trans h2) (Real.rpow_nonneg hu0.le (0.00018 : ℝ))
    rwa [mul_one, ← mul_assoc, ← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero,
      one_mul] at h4
  · exact (Real.rpow_le_rpow_of_exponent_le hu (by norm_num)).trans h1.le

/-- The scaled area of the region of a tile is at most a power of `u`, which bounds the number of
charts at a component in §25.5 [sub:common-path-5]. -/
theorem tileReg_area {l k : ℕ} [NeZero l] [NeZero k] {Ω : Type*} {mp : MeasurableSpace Ω}
    [MeasurableSpace Ω] {μ : Measure Ω} {κ Ca u h T : ℝ} {A : Set Ω}
    {Fa : TileIndex k k → Finset (Site l)} {R : Ω → TileIndex k k → Matrix (Site l) (Site l) ℂ}
    {BA : Ω → TileIndex k k → ℝ} (hR : TileSum mp μ κ Ca u h T A Fa R BA) (hu : 1 ≤ u)
    (hκ : 0 ≤ κ) (hh : 0 < h ∧ h ≤ 1) (a : TileIndex k k) :
    h ^ 2 * ((Fa a).card : ℝ) ≤ 9 * u ^ (2 * κ) := by
  obtain ⟨x₀, hx₀⟩ := hR.near.1 a
  have hu0 : 0 < u := by linarith
  have huk : 1 ≤ u ^ κ := Real.one_le_rpow hu hκ
  have hD : 1 ≤ u ^ κ / h := (one_le_div hh.1).2 (hh.2.trans huk)
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊u ^ κ / h⌋₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ Nat.le_floor (by exact_mod_cast hD)
  have hmD : (m : ℝ) ≤ u ^ κ / h := hm ▸ Nat.floor_le (by linarith)
  have hd : ∀ z ∈ Fa a, torusDist x₀ z ≤ m := fun z hz => by
    have h1 := (hR.near.2 a a x₀ hx₀ z hz).1
    have h2 : indexDist a a = 0 := by simp [indexDist, Anderson2D.cyclicDist]
    rw [h2, Nat.cast_zero, add_zero, mul_one] at h1
    rw [hm]
    refine Nat.le_floor ((le_div_iff₀ hh.1).2 ?_)
    linarith
  have h1 : ((Fa a).image Prod.fst).card ≤ 2 * m + 1 :=
    compRank_cyc_ball x₀.1 m _ fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact le_trans (le_max_left _ _) (hd y hy)
  have h2 : ((Fa a).image Prod.snd).card ≤ 2 * m + 1 :=
    compRank_cyc_ball x₀.2 m _ fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact le_trans (le_max_right _ _) (hd y hy)
  have h3 : (Fa a).card ≤ (3 * m) * (3 * m) := by
    refine (Finset.card_le_card Finset.subset_product).trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul (h1.trans (by omega)) (h2.trans (by omega))
  have h4 : ((Fa a).card : ℝ) ≤ 9 * (u ^ κ / h) ^ 2 := by
    refine (show ((Fa a).card : ℝ) ≤ 9 * (m : ℝ) ^ 2 by
      exact_mod_cast h3.trans_eq (by ring)).trans ?_
    gcongr
  refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg h)).trans_eq ?_
  rw [two_mul, Real.rpow_add hu0]
  have := hh.1.ne'
  field_simp

/-- (25.3) [eq:G97]: a set `S` of tiles with active charge at most `U_t = tu^{.00008}` has a
residual of rank at most `r_t = tu^{−.0001}`, with constant one, at most `r_t` active tiles, and
`‖Δ_S‖_{∞→1} ≤ u^C`; the scaled operator norm is in `tilePt_size`. -/
theorem comp_rank (κ Ca : ℝ) (hκ : 0 ≤ κ) (hCa : 0 ≤ Ca) : ∃ C u₀ : ℝ, 0 < C ∧
    ∀ (l k : ℕ) [NeZero l] [NeZero k] (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω]
      (μ : Measure Ω) (u h : ℝ) (A : Set Ω) (Fa : TileIndex k k → Finset (Site l))
      (R : Ω → TileIndex k k → Matrix (Site l) (Site l) ℂ) (BA : Ω → TileIndex k k → ℝ),
    u₀ ≤ u → 0 < h → h ≤ 1 → TileSum mp μ κ Ca u h (upT u) A Fa R BA →
    ∀ ω ∈ A, ∀ (S : Finset (TileIndex k k)) (t : ℝ), 1 ≤ t → t ≤ u →
      ∑ a ∈ S, actCh A R BA ω a ≤ t * u ^ (0.00008 : ℝ) →
      ((tilePt (R ω) S).rank : ℝ) ≤ t * u ^ (-(0.0001 : ℝ)) ∧
      (Nat.card {a // a ∈ S ∧ R ω a ≠ 0} : ℝ) ≤ t * u ^ (-(0.0001 : ℝ)) ∧
      ∑ x, ∑ z, ‖tilePt (R ω) S x z‖ ≤ u ^ C := by
  refine ⟨4 * κ + 2, max 9 ((32 * Ca) ^ (100 / 9 : ℝ)), by linarith, ?_⟩
  intro l k _ _ Ω mp _ μ u h A Fa R BA hu0' hh hh1 hR ω hω S t ht htu hS
  have hu9 : 9 ≤ u := (le_max_left _ _).trans hu0'
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hCu : 32 * Ca ≤ u ^ (0.09 : ℝ) := by
    have h1 : ((32 * Ca) ^ (100 / 9 : ℝ)) ^ (0.09 : ℝ) = 32 * Ca := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hu0') (by norm_num)
  have hBu : ∀ a, BA ω a ≤ u ^ (0.99 : ℝ) := fun a => by
    refine (hR.charge.2 ω hω a).trans ?_
    have h1 : Ca * upT u = (32 * Ca) * u ^ (0.9 : ℝ) := by
      unfold upT
      ring
    rw [h1, show (0.99 : ℝ) = 0.09 + 0.9 by norm_num, Real.rpow_add hu0]
    exact mul_le_mul_of_nonneg_right hCu (Real.rpow_nonneg hu0.le _)
  have hact0 : ∀ a, 0 ≤ actCh A R BA ω a := fun a => by
    unfold actCh
    split_ifs
    exacts [hR.charge.1.1 ω a, le_rfl]
  have hrank : ∀ a, ((R ω a).rank : ℝ) ≤ u ^ (-(0.00018 : ℝ)) * actCh A R BA ω a := fun a => by
    by_cases ha : R ω a = 0
    · rw [ha, rank_zero, Nat.cast_zero]
      exact mul_nonneg (Real.rpow_nonneg hu0.le _) (hact0 a)
    · rw [(actCh_min hR hu1 hω ha).1]
      exact hR.rank ω hω a (hBu a)
  have hexp : u ^ (-(0.00018 : ℝ)) * (t * u ^ (0.00008 : ℝ)) = t * u ^ (-(0.0001 : ℝ)) := by
    rw [mul_left_comm, ← Real.rpow_add hu0]
    norm_num
  have hsum : ∑ a ∈ S, ((R ω a).rank : ℝ) ≤ t * u ^ (-(0.0001 : ℝ)) := by
    refine (Finset.sum_le_sum fun a _ => hrank a).trans ?_
    rw [← Finset.mul_sum, ← hexp]
    exact mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hu0.le _)
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ hsum
    exact_mod_cast compRank_rank_sum S (R ω)
  · classical
    rw [Nat.subtype_card (S.filter fun a => R ω a ≠ 0) fun a => Finset.mem_filter]
    have h1 : ((S.filter fun a => R ω a ≠ 0).card : ℝ) * u ^ (0.00018 : ℝ) ≤
        t * u ^ (0.00008 : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine le_trans (Finset.sum_le_sum fun a ha => ?_) (le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
          fun a _ _ => hact0 a) hS)
      have h2 := actCh_min hR hu1 hω (Finset.mem_filter.1 ha).2
      rw [h2.1]
      exact h2.2
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hu0.le (-(0.00018 : ℝ)))
    rwa [hexp, mul_left_comm, ← Real.rpow_add hu0, neg_add_cancel, Real.rpow_zero,
      mul_one] at h3
  · have hone : ∀ a, ∑ x, ∑ z, ‖R ω a x z‖ ≤ 9 * u ^ (4 * κ) * (R ω a).rank := fun a => by
      have h1 := tilePt_size hR hu1 hκ ω {a}
      rw [show tilePt (R ω) {a} = R ω a from Finset.sum_singleton _ _] at h1
      refine (compRank_entry_sum h1.1.1 (by positivity) h1.2.1 (Fa a)
        (hR.support ω a)).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      have h2 := tileReg_area hR hu1 hκ ⟨hh, hh1⟩ a
      calc ((Fa a).card : ℝ) * (u ^ (2 * κ) * h ^ 2)
          = (h ^ 2 * (Fa a).card) * u ^ (2 * κ) := by ring
        _ ≤ (9 * u ^ (2 * κ)) * u ^ (2 * κ) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu0.le _)
        _ = 9 * u ^ (4 * κ) := by
            rw [mul_assoc, ← Real.rpow_add hu0, ← two_mul, ← mul_assoc]
            norm_num
    have htri : ∑ x, ∑ z, ‖tilePt (R ω) S x z‖ ≤ ∑ a ∈ S, ∑ x, ∑ z, ‖R ω a x z‖ := by
      calc ∑ x, ∑ z, ‖tilePt (R ω) S x z‖ ≤ ∑ x, ∑ z, ∑ a ∈ S, ‖R ω a x z‖ := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
            rw [tilePt, Matrix.sum_apply]
            exact norm_sum_le _ _
        _ = ∑ a ∈ S, ∑ x, ∑ z, ‖R ω a x z‖ := by
            conv_rhs => rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    refine htri.trans ((Finset.sum_le_sum fun a _ => hone a).trans ?_)
    rw [← Finset.mul_sum]
    have h1 : t * u ^ (-(0.0001 : ℝ)) ≤ u := by
      refine le_trans ?_ htu
      exact mul_le_of_le_one_right (by linarith)
        (Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num))
    calc 9 * u ^ (4 * κ) * ∑ a ∈ S, ((R ω a).rank : ℝ)
        ≤ 9 * u ^ (4 * κ) * u := by
          refine mul_le_mul_of_nonneg_left (hsum.trans h1) ?_
          exact mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)
      _ = u ^ (4 * κ) * (9 * u) := by ring
      _ ≤ u ^ (4 * κ) * u ^ (2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu0.le _)
          rw [Real.rpow_two, sq]
          exact mul_le_mul_of_nonneg_right hu9 hu0.le
      _ = u ^ (4 * κ + 2) := (Real.rpow_add hu0 _ _).symm

/-- (25.2) [eq:G96] for the active charges with half of the rate, §25.7 [sub:common-path-7]: the
other half pays the number of tiles, since an active tile has charge at least `u^{.00018}`. -/
theorem actCh_moment {l k : ℕ} [NeZero l] [NeZero k] {Ω : Type*} {mp : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} {κ Ca u h T : ℝ} {A : Set Ω}
    {Fa : TileIndex k k → Finset (Site l)} {R : Ω → TileIndex k k → Matrix (Site l) (Site l) ℂ}
    {BA : Ω → TileIndex k k → ℝ} (hmp : mp ≤ m0)
    (hR : TileSum mp μ κ Ca u h T A Fa R BA) (hu : 1 ≤ u) (S : Finset (TileIndex k k)) :
    ∫⁻ ω in {ω | ∀ a ∈ S, 0 < actCh A R BA ω a},
        ENNReal.ofReal (Real.exp (1 / 32 * ∑ a ∈ S, actCh A R BA ω a)) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(u ^ (0.00018 : ℝ) / 32 * S.card))) := by
  have hg : Measurable fun ω => ENNReal.ofReal (Real.exp (1 / 16 * ∑ a ∈ S, BA ω a)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum S fun a _ => (hR.meas.2 a).2.mono hmp le_rfl)))
  have hact : ∀ ω (a : TileIndex k k), 0 < actCh A R BA ω a →
      actCh A R BA ω a = BA ω a ∧ u ^ (0.00018 : ℝ) ≤ BA ω a := fun ω a h => by
    by_cases hc : ω ∈ A ∧ R ω a ≠ 0
    · exact actCh_min hR hu hc.1 hc.2
    · exact absurd h (by rw [actCh, ite_eq_right hc]; exact lt_irrefl 0)
  have hsub : {ω | ∀ a ∈ S, 0 < actCh A R BA ω a} ⊆ {ω | ∀ a ∈ S, 0 < BA ω a} :=
    fun ω hω a ha => (hact ω a (hω a ha)).1 ▸ hω a ha
  have hpt : ∀ ω ∈ {ω | ∀ a ∈ S, 0 < actCh A R BA ω a},
      ENNReal.ofReal (Real.exp (1 / 32 * ∑ a ∈ S, actCh A R BA ω a)) ≤
        ENNReal.ofReal (Real.exp (-(u ^ (0.00018 : ℝ) / 32 * S.card))) *
          ENNReal.ofReal (Real.exp (1 / 16 * ∑ a ∈ S, BA ω a)) := fun ω hω => by
    have h1 : ∑ a ∈ S, actCh A R BA ω a = ∑ a ∈ S, BA ω a :=
      Finset.sum_congr rfl fun a ha => (hact ω a (hω a ha)).1
    have h2 : (S.card : ℝ) * u ^ (0.00018 : ℝ) ≤ ∑ a ∈ S, BA ω a := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a ha => (hact ω a (hω a ha)).2
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, h1]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    linarith
  calc ∫⁻ ω in {ω | ∀ a ∈ S, 0 < actCh A R BA ω a},
        ENNReal.ofReal (Real.exp (1 / 32 * ∑ a ∈ S, actCh A R BA ω a)) ∂μ
      ≤ ∫⁻ ω in {ω | ∀ a ∈ S, 0 < actCh A R BA ω a},
          ENNReal.ofReal (Real.exp (-(u ^ (0.00018 : ℝ) / 32 * S.card))) *
            ENNReal.ofReal (Real.exp (1 / 16 * ∑ a ∈ S, BA ω a)) ∂μ :=
        setLIntegral_mono (hg.const_mul _) hpt
    _ = ENNReal.ofReal (Real.exp (-(u ^ (0.00018 : ℝ) / 32 * S.card))) *
          ∫⁻ ω in {ω | ∀ a ∈ S, 0 < actCh A R BA ω a},
            ENNReal.ofReal (Real.exp (1 / 16 * ∑ a ∈ S, BA ω a)) ∂μ :=
        lintegral_const_mul _ hg
    _ ≤ ENNReal.ofReal (Real.exp (-(u ^ (0.00018 : ℝ) / 32 * S.card))) * 1 :=
        mul_le_mul_right ((lintegral_mono_set hsub).trans (hR.charge.1.2 S)) _
    _ = _ := mul_one _

end AndersonEdge
