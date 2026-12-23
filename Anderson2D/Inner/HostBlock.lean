module

public import Anderson2D.Inner.Host

/-!
# The residuals of one matrix on the supertiles

The blocks of a matrix without entries between two supertiles, with the bounds (33.4) [low:I:4],
and three measurability facts.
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

variable {l : ℕ} [NeZero l]

/-- A torus ball of radius `T` has at most `(2T + 1)²` sites. -/
theorem ball_card (x : Site l) (T : ℕ) :
    (Finset.univ.filter fun z : Site l => torusDist x z ≤ T).card ≤ (2 * T + 1) ^ 2 := by
  have h1 : ∀ a b : ZMod l, cyclicDist a b ≤ T →
      ∃ n ∈ Finset.Icc (-(T : ℤ)) T, a + (n : ZMod l) = b := by
    intro a b h
    unfold cyclicDist at h
    rcases min_le_iff.1 h with h | h
    · refine ⟨-((a - b).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · refine ⟨((b - a).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  have hsub : (Finset.univ.filter fun z : Site l => torusDist x z ≤ T) ⊆
      (Finset.Icc (-(T : ℤ)) T ×ˢ Finset.Icc (-(T : ℤ)) T).image
        (fun p => (x.1 + (p.1 : ZMod l), x.2 + (p.2 : ZMod l))) := by
    intro z hz
    have hz' : torusDist x z ≤ T := (Finset.mem_filter.1 hz).2
    unfold torusDist at hz'
    obtain ⟨a, ha, ha'⟩ := h1 x.1 z.1 (le_of_max_le_left hz')
    obtain ⟨b, hb, hb'⟩ := h1 x.2 z.2 (le_of_max_le_right hz')
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, Prod.ext ha' hb'⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, Int.card_Icc, sq,
    show ((T : ℤ) + 1 - -(T : ℤ)).toNat = 2 * T + 1 by omega]

open Classical in
/-- The nonzero rows of a matrix of range `R`: at most `(4R + 1)²` sites for each unit of rank. No
diameter of a cell is needed. -/
theorem rows_card (D : Matrix (Site l) (Site l) ℂ) (R : ℕ)
    (hR : ∀ x z, R < torusDist x z → D x z = 0) :
    (Finset.univ.filter fun x : Site l => ∃ z, D x z ≠ 0).card ≤ D.rank * (4 * R + 1) ^ 2 := by
  classical
  let S := Finset.univ.filter fun x : Site l => ∃ z, D x z ≠ 0
  let Sep : Finset (Site l) → Prop := fun T => T ⊆ S ∧
    ∀ x ∈ T, ∀ z ∈ T, x ≠ z → 2 * R < torusDist x z
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image (Finset.univ.filter Sep) Finset.card
    ⟨∅, by simp [Sep]⟩
  obtain ⟨hTS, hsep⟩ : Sep T := (Finset.mem_filter.1 hT).2
  have hcov : S ⊆ T.biUnion fun t => Finset.univ.filter fun z : Site l =>
      torusDist t z ≤ 2 * R := by
    intro z hz
    by_contra hn
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and, not_le] at hn
    have hzT : z ∉ T := fun h => by
      have := hn z h
      rw [torusDist_self] at this
      omega
    have h1 : Sep (insert z T) := by
      refine ⟨Finset.insert_subset hz hTS, fun x hx y hy hxy => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact absurd rfl hxy
      · rw [transferSquares_torusDist_comm]; exact hn y hy'
      · exact hn x hx'
      · exact hsep x hx' y hy' hxy
    have h2 := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
    rw [Finset.card_insert_of_notMem hzT] at h2
    omega
  have hli : LinearIndependent ℂ fun t : T => D (t : Site l) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    obtain ⟨z, hz⟩ := (Finset.mem_filter.1 (hTS t.property)).2
    have h1 := congrFun hg z
    rw [Finset.sum_apply, Finset.sum_eq_single t] at h1
    · simpa [hz] using h1
    · intro s _ hs
      have h2 := hsep s s.property t t.property fun h => hs (Subtype.ext h)
      have h3 : torusDist (t : Site l) z ≤ R := by
        by_contra h
        exact hz (hR _ _ (not_le.1 h))
      have h4 : R < torusDist (s : Site l) z := by
        by_contra h
        have h5 := transferSquares_torusDist_triangle (s : Site l) z t
        rw [transferSquares_torusDist_comm z] at h5
        omega
      simp [hR _ _ h4]
    · simp
  have hrk : T.card ≤ D.rank := by
    have h1 := finrank_span_eq_card hli
    rw [Fintype.card_coe] at h1
    rw [← h1, ← Matrix.finrank_span_range_row]
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro _ ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  calc S.card ≤ _ := Finset.card_le_card hcov
    _ ≤ ∑ t ∈ T, (Finset.univ.filter fun z : Site l => torusDist t z ≤ 2 * R).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, (2 * (2 * R) + 1) ^ 2 := Finset.sum_le_sum fun t _ => ball_card t _
    _ = T.card * (4 * R + 1) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hrk

section Block

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]

open Classical in
/-- The residuals of a matrix `D` that has no entry between two supertiles, with costs `B` and
marked set `C`: `D_A` is the block of an unmarked supertile, `d_A` the diagonal of a marked one,
and the cells are the sites of the nonzero rows. -/
def blockResid (tile : Site L → TileIndex N₁ N₂) (B : TileIndex N₁ N₂ → ℝ)
    (C : Finset (TileIndex N₁ N₂)) (D : Matrix (Site L) (Site L) ℂ) : Resid L N₁ N₂ where
  B := B
  lr A := if A ∈ C then 0 else of fun x z => if tile x = A ∧ tile z = A then D x z else 0
  dg A x := if A ∈ C ∧ tile x = A then (D x x).re else 0
  cells A := Finset.univ.filter fun x => tile x = A ∧ ∃ z, D x z ≠ 0

/-- The block of `D` on one supertile. -/
def blk (tile : Site L → TileIndex N₁ N₂) (D : Matrix (Site L) (Site L) ℂ)
    (A : TileIndex N₁ N₂) : Matrix (Site L) (Site L) ℂ := by
  classical exact of fun x z => if tile x = A ∧ tile z = A then D x z else 0

variable {tile : Site L → TileIndex N₁ N₂} {B : TileIndex N₁ N₂ → ℝ}
  {C : Finset (TileIndex N₁ N₂)} {D : Matrix (Site L) (Site L) ℂ}

omit [NeZero N₁] [NeZero N₂] in
/-- One entry of the residual of a supertile. -/
theorem blockResid_apply (hD : RealSym D) (hC : ∀ x z, tile x ∈ C → x ≠ z → D x z = 0)
    (A : TileIndex N₁ N₂) (x z : Site L) :
    ((blockResid tile B C D).lr A + rdiag ((blockResid tile B C D).dg A)) x z =
      if tile x = A ∧ tile z = A then D x z else 0 := by
  classical
  simp only [blockResid, Matrix.add_apply, rdiag]
  by_cases hA : A ∈ C <;> by_cases hx : tile x = A <;> by_cases hxz : x = z
  · subst hxz
    have h1 : ((D x x).re : ℂ) = D x x := Complex.ext rfl (by simp [hD.2 x x])
    simp [hA, hx, h1]
  · simp [hA, hx, hxz, hC x z (hx ▸ hA) hxz]
  · subst hxz; simp [hA, hx]
  · simp [hA, hx, hxz]
  · subst hxz; simp [hA, hx]
  · simp [hA, hx, hxz]
  · subst hxz; simp [hA, hx]
  · simp [hA, hx, hxz]

omit [NeZero N₁] [NeZero N₂] in
/-- `D` is the sum of the residuals of the supertiles of positive cost. -/
theorem blockResid_sum (hD : RealSym D) (ht : ∀ x z, tile x ≠ tile z → D x z = 0)
    (hC : ∀ x z, tile x ∈ C → x ≠ z → D x z = 0)
    (h0 : ∀ x z, ¬ 0 < B (tile x) → D x z = 0) (S : Finset (TileIndex N₁ N₂))
    (hS : ∀ A, A ∈ S ↔ 0 < B A) : (blockResid tile B C D).Δ S = D := by
  classical
  ext x z
  rw [Resid.Δ, Matrix.sum_apply]
  simp only [blockResid_apply hD hC]
  by_cases hB : 0 < B (tile x)
  · rw [Finset.sum_eq_single (tile x) (fun A _ hA => ite_eq_right fun h => hA h.1.symm)
      (fun h => absurd ((hS _).2 hB) h)]
    by_cases hxz : tile z = tile x
    · simp [hxz]
    · simp [hxz, ht x z (Ne.symm hxz)]
  · rw [h0 x z hB]
    refine Finset.sum_eq_zero fun A hA => ite_eq_right fun h => hB ?_
    rw [h.1]
    exact (hS A).1 hA

omit [NeZero N₁] [NeZero N₂] in
set_option maxRecDepth 4000 in
/-- `ResidOK` at `D₂ = 202` from the bounds of `D` on each supertile: the rank with the price `pr`,
the `ℓ¹` norm and the number of the sites with a nonzero diagonal residual on a marked supertile,
range `M^{100}` and rows `3M^{100}`. No diameter of a cell enters. -/
theorem blockResid_ok {M K pr : ℝ} (hM : 25 ≤ M) (hpr : 0 < pr) (hprD : pr ≤ dPow M (5 / 100000))
    (hprM : pr ≤ M) (hD : RealSym D) (hB : ∀ A, 0 ≤ B A)
    (ht : ∀ x z, tile x ≠ tile z → D x z = 0)
    (hrk : ∀ A ∉ C, ((blk tile D A).rank : ℝ) ≤ pr * B A)
    (hl1 : ∀ A ∈ C, ∑ x, |(blockResid tile B C D).dg A x| ≤
      K ^ (0.02 : ℝ) * dPow M (1 / 320000) * B A)
    (hcd : ∀ A ∈ C, (((blockResid tile B C D).cells A).card : ℝ) ≤ M ^ (65 : ℕ) * B A)
    (hrng : ∀ x z, M ^ (100 : ℕ) < (torusDist x z : ℝ) → D x z = 0)
    (hrow : ∀ x, ∑ z, ‖D x z‖ ≤ 3 * M ^ (100 : ℕ)) :
    ResidOK 202 M K tile C (blockResid tile B C D) := by
  classical
  intro A
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have e202 : M ^ (202 : ℝ) = M ^ (202 : ℕ) := by exact_mod_cast Real.rpow_natCast M 202
  have hsub : ∀ a b : ℕ, a ≤ b → M ^ a ≤ M ^ b := fun a b h => pow_le_pow_right₀ hM1 h
  have hBA := hB A
  have hlr : A ∉ C → (blockResid tile B C D).lr A = blk tile D A := fun h => by
    simp only [blockResid, blk, h, ite_false]
  have hlr' : A ∈ C → (blockResid tile B C D).lr A = 0 := fun h => by
    simp only [blockResid, h, ite_true]
  have hbl : ∀ x z, blk tile D A x z = if tile x = A ∧ tile z = A then D x z else 0 :=
    fun x z => rfl
  have hherm : ∀ x z, star (D z x) = D x z := fun x z => congrFun (congrFun hD.1 x) z
  have hbsym : RealSym (blk tile D A) := by
    refine ⟨Matrix.IsHermitian.ext fun x z => ?_, fun x z => ?_⟩
    · rw [hbl, hbl]
      by_cases h1 : tile x = A <;> by_cases h2 : tile z = A <;> simp [h1, h2, ← hherm x z]
    · rw [hbl]
      split_ifs
      · exact hD.2 x z
      · rfl
  have hbn : ∀ x z, ‖blk tile D A x z‖ ≤ ‖D x z‖ := fun x z => by
    rw [hbl]; split_ifs <;> simp
  have hbrow : ∀ x, ∑ z, ‖blk tile D A x z‖ ≤ 3 * M ^ 100 := fun x =>
    (Finset.sum_le_sum fun z _ => hbn x z).trans (hrow x)
  have hbrng : ∀ x z, M ^ 100 < (torusDist x z : ℝ) → blk tile D A x z = 0 := fun x z h => by
    rw [hbl, hrng x z h]; simp
  -- the block vanishes at a small cost
  have hzero : A ∉ C → pr * B A < 1 → blk tile D A = 0 := fun h h1 => by
    have h2 := (hrk A h).trans_lt h1
    have h3 : (blk tile D A).rank = 0 := by
      have : (blk tile D A).rank < 1 := by exact_mod_cast h2
      omega
    have h4 := rows_card (blk tile D A) ⌊M ^ 100⌋₊ fun x z hx =>
      hbrng x z ((Nat.lt_of_floor_lt hx))
    rw [h3, zero_mul, Nat.le_zero, Finset.card_eq_zero] at h4
    ext x z
    by_contra h5
    have h6 : x ∈ Finset.univ.filter fun x : Site L => ∃ z, blk tile D A x z ≠ 0 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, z, h5⟩
    rw [h4] at h6
    exact absurd h6 (Finset.notMem_empty _)
  have hcells : A ∉ C → (((blockResid tile B C D).cells A).card : ℝ) ≤ M ^ 202 * B A := by
    intro h
    have h1 := rows_card (blk tile D A) ⌊M ^ 100⌋₊ fun x z hx =>
      hbrng x z ((Nat.lt_of_floor_lt hx))
    have h2 : (blockResid tile B C D).cells A ⊆
        Finset.univ.filter fun x : Site L => ∃ z, blk tile D A x z ≠ 0 := by
      intro x hx
      obtain ⟨-, h3, z, hz⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, z, ?_⟩
      have h4 : tile z = A := by
        by_contra h5
        exact hz (ht x z fun h6 => h5 (h6 ▸ h3))
      rw [hbl, ite_eq_left ⟨h3, h4⟩]
      exact hz
    have h3 := (Finset.card_le_card h2).trans h1
    have h4 : (((blockResid tile B C D).cells A).card : ℝ) ≤
        ((blk tile D A).rank : ℝ) * (4 * (⌊M ^ 100⌋₊ : ℝ) + 1) ^ 2 := by exact_mod_cast h3
    have h5 : (⌊M ^ 100⌋₊ : ℝ) ≤ M ^ 100 := Nat.floor_le (by positivity)
    have h6 : (1 : ℝ) ≤ M ^ 100 := one_le_pow₀ hM1
    calc _ ≤ _ := h4
      _ ≤ (pr * B A) * (5 * M ^ 100) ^ 2 := by
          gcongr
          · exact hrk A h
          · linarith
      _ ≤ (M * B A) * (5 * M ^ 100) ^ 2 := by gcongr
      _ = 25 * (M ^ 201 * B A) := by ring
      _ ≤ M * (M ^ 201 * B A) := by gcongr
      _ = M ^ 202 * B A := by ring
  have hcellsC : A ∈ C → (((blockResid tile B C D).cells A).card : ℝ) ≤ M ^ 202 * B A :=
    fun h => (hcd A h).trans (mul_le_mul_of_nonneg_right (hsub 65 202 (by norm_num)) hBA)
  have hcellsA : (((blockResid tile B C D).cells A).card : ℝ) ≤ M ^ 202 * B A := by
    by_cases h : A ∈ C
    · exact hcellsC h
    · exact hcells h
  have hbig : 3 * M ^ 100 ≤ M ^ 101 := by
    have : M ^ 101 = M * M ^ 100 := by ring
    rw [this]; gcongr; linarith
  refine ⟨hBA, ?_, ?_, ?_, ?_, fun h => ⟨hlr' h, hl1 A h⟩, fun h => ⟨?_, ?_⟩, fun _ => ?_, ?_, ?_,
    ?_, ?_⟩
  · by_cases h : A ∈ C
    · rw [hlr' h]; exact ⟨Matrix.isHermitian_zero, fun _ _ => rfl⟩
    · rw [hlr h]; exact hbsym
  · intro x hx
    exact (Finset.mem_filter.1 hx).2.1
  · intro x z hxz
    by_cases h : A ∈ C
    · rw [hlr' h]; rfl
    · rw [hlr h, hbl]
      split_ifs with h1
      · have key : ∀ y w : Site L, tile y = A → y ∉ (blockResid tile B C D).cells A →
            D y w = 0 := fun y w hy hn => by
          by_contra h2
          exact hn (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy, w, h2⟩)
        rcases hxz with h2 | h2
        · exact key x z h1.1 h2
        · rw [← hherm x z, key z x h1.2 h2, star_zero]
      · rfl
  · intro x hx
    simp only [blockResid]
    split_ifs with h
    · have : D x x = 0 := by
        by_contra h2
        exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2, x, h2⟩)
      rw [this]; rfl
    · rfl
  · funext x
    simp only [blockResid, h, false_and, ite_false, Pi.zero_apply]
  · rw [hlr h]
    exact (hrk A h).trans (mul_le_mul_of_nonneg_right hprD hBA)
  · rw [e202]; exact hcellsA
  · rw [e202]
    exact hcellsA.trans (mul_le_mul_of_nonneg_left (show B A ≤ 1 + B A by linarith) (by positivity))
  · intro h
    have h1 := hcellsA
    change B A = 0 at h
    rw [h, mul_zero] at h1
    exact Finset.card_eq_zero.1 (by exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _))
  · rw [e202]
    by_cases h : A ∈ C
    · rw [hlr' h, norm_zero]; exact mul_nonneg (by positivity) hBA
    · rw [hlr h]
      by_cases h1 : pr * B A < 1
      · rw [hzero h h1, norm_zero]; exact mul_nonneg (by positivity) hBA
      · have h2 : OpNormLe (blk tile D A) (3 * M ^ 100) :=
          transferSquares_schur _ _ (by positivity) hbrow fun z => by
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hbrow z)
            rw [← hbsym.1.apply x z, norm_star]
        have h3 : ‖blk tile D A‖ ≤ 3 * M ^ 100 := by
          rw [Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          have h4 := h2 v
          rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
            EuclideanSpace.norm_sq_eq]
          exact h4
        have h4 : 1 ≤ M * B A := (not_lt.1 h1).trans (mul_le_mul_of_nonneg_right hprM hBA)
        change ‖blk tile D A‖ ≤ M ^ 202 * B A
        calc _ ≤ 3 * M ^ 100 := h3
          _ ≤ M ^ 101 * 1 := by rw [mul_one]; exact hbig
          _ ≤ M ^ 101 * (M * B A) := by gcongr
          _ = M ^ 102 * B A := by ring
          _ ≤ M ^ 202 * B A := mul_le_mul_of_nonneg_right (hsub 102 202 (by norm_num)) hBA
  · rw [e202]
    by_cases h : A ∈ C
    · rw [hlr' h]
      refine ⟨fun _ _ _ => rfl, fun x => ?_⟩
      simp only [Matrix.zero_apply, norm_zero, Finset.sum_const_zero]
      positivity
    · rw [hlr h]
      refine ⟨fun x z h1 => hbrng x z (lt_of_le_of_lt (hsub 100 202 (by norm_num)) h1), fun x => ?_⟩
      exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun _ _ _ => norm_nonneg _).trans (hbrow x)).trans
          (hbig.trans (hsub 101 202 (by norm_num)))

end Block

/-- The static selection is a measurable function of the costs. -/
theorem staticSel_meas {α Ω : Type*} [Fintype α] [MeasurableSpace Ω] (G : ℕ → SimpleGraph α)
    (θ : ℕ → ℝ) (b : Ω → α → ℝ) (hb : ∀ x, Measurable fun ω => b ω x) (j : ℕ) (s : Finset α) :
    MeasurableSet {ω | staticSel G (b ω) θ j = s} := by
  classical
  induction j generalizing s with
  | zero =>
    have : {ω | staticSel G (b ω) θ 0 = s} = ⋂ x, {ω | 0 < b ω x ↔ x ∈ s} := by
      ext ω
      simp only [staticSel, Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
    rw [this]
    exact MeasurableSet.iInter fun x => by
      by_cases hx : x ∈ s
      · simpa [hx] using measurableSet_lt measurable_const (hb x)
      · simpa [hx] using measurableSet_le (hb x) measurable_const
  | succ j ih =>
    have : {ω | staticSel G (b ω) θ (j + 1) = s} = ⋃ X : Finset α, {ω | staticSel G (b ω) θ j = X} ∩
        ⋂ x, {ω | (x ∈ X ∧ θ (j + 1) < compWeight (G (j + 1)) X (b ω) x) ↔ x ∈ s} := by
      ext ω
      simp only [staticSel, Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter,
        Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨staticSel G (b ω) θ j, fun _ => Iff.rfl, h⟩
      · rintro ⟨X, hX, h⟩
        have : staticSel G (b ω) θ j = X := Finset.ext hX
        rw [this]
        exact h
    rw [this]
    refine MeasurableSet.iUnion fun X => (ih X).inter (MeasurableSet.iInter fun x => ?_)
    have hw : Measurable fun ω => compWeight (G (j + 1)) X (b ω) x := by
      unfold compWeight
      exact Finset.measurable_sum _ fun y _ => hb y
    have hset : MeasurableSet {ω | θ (j + 1) < compWeight (G (j + 1)) X (b ω) x} :=
      measurableSet_lt measurable_const hw
    by_cases hx : x ∈ s <;> by_cases hX : x ∈ X
    · simpa [hx, hX] using hset
    · simp [hx, hX]
    · have : {ω | (x ∈ X ∧ θ (j + 1) < compWeight (G (j + 1)) X (b ω) x) ↔ x ∈ s} =
          {ω | θ (j + 1) < compWeight (G (j + 1)) X (b ω) x}ᶜ := by
        ext ω; simp [hx, hX]
      rw [this]
      exact hset.compl
    · simp [hx, hX]

/-- A choice among finitely many measurable functions. -/
theorem choice_meas {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ] [Finite β] (f : Ω → β)
    (hf : ∀ b, MeasurableSet {ω | f ω = b}) (g : β → Ω → γ) (hg : ∀ b, Measurable (g b)) :
    Measurable fun ω => g (f ω) ω := fun s hs => by
  have : (fun ω => g (f ω) ω) ⁻¹' s = ⋃ b, {ω | f ω = b} ∩ g b ⁻¹' s := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iUnion fun b => (hf b).inter (hg b hs)

/-- The native path is measurable in the past. -/
theorem path_meas {ι : Type} {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (γ : ℝ) (k : ℕ) :
    Measurable[gridPast k] fun ω : GridSpace ι n Ωs => gridX g γ k ω := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun j _ => ?_
  split_ifs with h
  · have hj : Measurable (fun ω : GridSpace ι n Ωs => ω.2.1 j) :=
      Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le j h le_rfl))
    exact ((measurable_pi_apply x).comp hj).const_mul _
  · exact measurable_const

end Anderson2D.Inner
