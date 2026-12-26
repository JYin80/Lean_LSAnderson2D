module

public import AndersonEdge.Mesh.Tilt

/-!
# Pieces and tile laws for given meshes

Existence of common pieces for two meshes of any ratio with prescribed tile boundaries, a tiling for
the reference law, and the passage of tile laws between sites and pieces, §8.1 [ss:proxy:1].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Breakpoints -/

/-- The interval `[0, 1)` is cut at the points of both meshes and at finitely many other points,
§8.1 [ss:proxy:1]. -/
private theorem tiles_intervals (N N' : ℕ) [NeZero N] [NeZero N'] (B : Finset ℝ) :
    ∃ (n : ℕ) (I : Fin n → Set ℝ), (∀ i, MeasurableSet (I i)) ∧
      Pairwise (fun i j => Disjoint (I i) (I j)) ∧ ⋃ i, I i = Set.Ico 0 1 ∧
      (∀ i, (I i).Nonempty) ∧
      (∀ i, ∃ k : ZMod N, I i ⊆ Set.Ico ((k.val : ℝ) / N) ((k.val + 1) / N)) ∧
      (∀ i, ∃ k : ZMod N', I i ⊆ Set.Ico ((k.val : ℝ) / N') ((k.val + 1) / N')) ∧
      ∀ b ∈ B, ∀ i, (∀ x ∈ I i, x < b) ∨ ∀ x ∈ I i, b ≤ x := by
  classical
  set G : ℕ → Finset ℝ := fun M => (Finset.range (M + 1)).image fun k : ℕ => (k : ℝ) / M with hG
  set P : Finset ℝ := G N ∪ G N' ∪ B.filter fun b => 0 < b ∧ b < 1 with hP
  have hgrid (M k : ℕ) (hk : k ≤ M) : (k : ℝ) / M ∈ G M :=
    Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩
  have hGN : G N ⊆ P :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hGN' : G N' ⊆ P :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have hgrid01 (M : ℕ) (y : ℝ) (hy : y ∈ G M) : 0 ≤ y ∧ y ≤ 1 := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    have hk' : (k : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact ⟨by positivity, div_le_one_of_le₀ hk' (Nat.cast_nonneg _)⟩
  have hP01 (y : ℝ) (hy : y ∈ P) : 0 ≤ y ∧ y ≤ 1 := by
    rcases Finset.mem_union.1 hy with h | h
    · rcases Finset.mem_union.1 h with h | h
      exacts [hgrid01 _ _ h, hgrid01 _ _ h]
    · exact ⟨(Finset.mem_filter.1 h).2.1.le, (Finset.mem_filter.1 h).2.2.le⟩
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h0 : (0 : ℝ) ∈ P := by
    have h := hGN (hgrid N 0 (Nat.zero_le _))
    rwa [Nat.cast_zero, zero_div] at h
  have h1 : (1 : ℝ) ∈ P := by
    have h := hGN (hgrid N N le_rfl)
    rwa [div_self hN] at h
  set L : Finset ℝ := P.filter (· < 1) with hL
  have hne (x : L) : (P.filter fun y => x.val < y).Nonempty :=
    ⟨1, Finset.mem_filter.2 ⟨h1, (Finset.mem_filter.1 x.property).2⟩⟩
  set nxt : L → ℝ := fun x => (P.filter fun y => x.val < y).min' (hne x) with hnxt
  have hlt (x : L) : x.val < nxt x := (Finset.mem_filter.1 (Finset.min'_mem _ (hne x))).2
  have hmem (x : L) : nxt x ∈ P := (Finset.mem_filter.1 (Finset.min'_mem _ (hne x))).1
  have hle (x : L) (y : ℝ) (hy : y ∈ P) (hxy : x.val < y) : nxt x ≤ y :=
    Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hy, hxy⟩)
  have hx0 (x : L) : 0 ≤ x.val := (hP01 _ (Finset.mem_filter.1 x.property).1).1
  have hx1 (x : L) : x.val < 1 := (Finset.mem_filter.1 x.property).2
  have hdisj (x y : L) (h : x.val < y.val) :
      Disjoint (Set.Ico x.val (nxt x)) (Set.Ico y.val (nxt y)) :=
    Set.disjoint_left.2 fun z hz hz' =>
      absurd (hz.2.trans_le (hle x y.val (Finset.mem_filter.1 y.property).1 h)) (not_lt.2 hz'.1)
  have href (M : ℕ) [NeZero M] (hGM : G M ⊆ P) (x : L) :
      ∃ k : ZMod M, Set.Ico x.val (nxt x) ⊆ Set.Ico ((k.val : ℝ) / M) ((k.val + 1) / M) := by
    have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    have h00 : 0 ≤ (M : ℝ) * x.val := mul_nonneg hM.le (hx0 x)
    have hk : ⌊(M : ℝ) * x.val⌋₊ < M :=
      (Nat.floor_lt h00).2 (mul_lt_of_lt_one_right hM (hx1 x))
    refine ⟨(⌊(M : ℝ) * x.val⌋₊ : ZMod M), ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
    refine Set.Ico_subset_Ico ?_ ?_
    · rw [div_le_iff₀ hM, mul_comm x.val]
      exact Nat.floor_le h00
    · have h := hGM (hgrid M (⌊(M : ℝ) * x.val⌋₊ + 1) hk)
      rw [Nat.cast_add, Nat.cast_one] at h
      refine hle x _ h ?_
      rw [lt_div_iff₀ hM, mul_comm x.val]
      exact Nat.lt_floor_add_one _
  set e := L.equivFin with he
  refine ⟨L.card, fun i => Set.Ico (e.symm i).val (nxt (e.symm i)), fun i => measurableSet_Ico,
    ?_, ?_, fun i => Set.nonempty_Ico.2 (hlt _), fun i => href N hGN _, fun i => href N' hGN' _,
    ?_⟩
  · intro i j hij
    have hxy : (e.symm i).val ≠ (e.symm j).val :=
      fun h => hij (e.symm.injective (Subtype.ext h))
    rcases lt_or_gt_of_ne hxy with h | h
    exacts [hdisj _ _ h, (hdisj _ _ h).symm]
  · ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hz⟩
      exact ⟨(hx0 _).trans hz.1, hz.2.trans_le (hP01 _ (hmem _)).2⟩
    · rintro ⟨h0z, h1z⟩
      have hT : (P.filter (· ≤ z)).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, h0z⟩⟩
      have hx := Finset.mem_filter.1 (Finset.max'_mem _ hT)
      have hxL : (P.filter (· ≤ z)).max' hT ∈ L :=
        Finset.mem_filter.2 ⟨hx.1, hx.2.trans_lt h1z⟩
      refine ⟨e ⟨_, hxL⟩, ?_⟩
      rw [e.symm_apply_apply]
      refine ⟨hx.2, not_le.1 fun h => ?_⟩
      have h2 := Finset.le_max' (P.filter (· ≤ z)) (nxt ⟨_, hxL⟩)
        (Finset.mem_filter.2 ⟨hmem _, h⟩)
      exact absurd (hlt ⟨_, hxL⟩) (not_lt.2 h2)
  · intro b hb i
    by_cases hbx : b ≤ (e.symm i).val
    · exact Or.inr fun y hy => hbx.trans hy.1
    · refine Or.inl fun y hy => hy.2.trans_le ?_
      by_cases hb1 : b < 1
      · refine hle _ b (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hb, ?_, hb1⟩))
          (not_le.1 hbx)
        exact (hx0 _).trans_lt (not_le.1 hbx)
      · exact (hP01 _ (hmem _)).2.trans (not_lt.1 hb1)

/-- Two meshes of any ratio have common pieces, and the pieces can be taken on one side of finitely
many lines parallel to the axes, the tile boundaries of §8.1 [ss:proxy:1]. -/
theorem exists_pieces (N N' : ℕ) [NeZero N] [NeZero N'] (B : Finset ℝ) :
    ∃ (n : ℕ) (S : Fin n → Set (ℝ × ℝ)) (c : Fin n → Site N) (c' : Fin n → Site N'),
      IsPieces S ∧ IsRefined N S c ∧ IsRefined N' S c' ∧ (∀ i, (S i).Nonempty) ∧
      ∀ b ∈ B, ∀ i, ((∀ p ∈ S i, p.1 < b) ∨ ∀ p ∈ S i, b ≤ p.1) ∧
        ((∀ p ∈ S i, p.2 < b) ∨ ∀ p ∈ S i, b ≤ p.2) := by
  obtain ⟨n, I, hm, hd, hcov, hne, hN, hN', hB⟩ := tiles_intervals N N' B
  choose k hk using hN
  choose k' hk' using hN'
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  refine ⟨n * n, fun i => I (e.symm i).1 ×ˢ I (e.symm i).2,
    fun i => (k (e.symm i).1, k (e.symm i).2), fun i => (k' (e.symm i).1, k' (e.symm i).2),
    ⟨fun i => (hm _).prod (hm _), ?_, ?_⟩, fun i => Set.prod_mono (hk _) (hk _),
    fun i => Set.prod_mono (hk' _) (hk' _), fun i => (hne _).prod (hne _), fun b hb i => ?_⟩
  · intro i j hij
    have h : (e.symm i).1 ≠ (e.symm j).1 ∨ (e.symm i).2 ≠ (e.symm j).2 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hij (e.symm.injective (Prod.ext h.1 h.2))
    rcases h with h | h
    exacts [Set.Disjoint.set_prod_left (hd h) _ _, Set.Disjoint.set_prod_right (hd h) _ _]
  · rw [← hcov]
    ext p
    simp only [Set.mem_iUnion, Set.mem_prod]
    constructor
    · rintro ⟨i, h1, h2⟩
      exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨e (a, b), ?_⟩
      rw [e.symm_apply_apply]
      exact ⟨ha, hb⟩
  · exact ⟨(hB b hb (e.symm i).1).imp (fun h p hp => h _ hp.1) fun h p hp => h _ hp.1,
      (hB b hb (e.symm i).2).imp (fun h p hp => h _ hp.2) fun h p hp => h _ hp.2⟩

/-- The reference law of §8.1 [ss:proxy:1] is a probability measure. -/
private theorem tiles_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- For the reference law a tiling exists for all `R ≥ 2` and all meshes: squares of scaled side
between `1` and `2`, §8.1 [ss:proxy:1]. -/
theorem exists_refTiling {R : ℝ} (hR : 2 ≤ R) (N N' : ℕ) [NeZero N] [NeZero N'] :
    ∃ (n k : ℕ) (S : Fin n → Set (ℝ × ℝ)) (c : Fin n → Site N) (c' : Fin n → Site N')
      (tile : Fin n → Fin k), IsPieces S ∧ IsRefined N S c ∧ IsRefined N' S c' ∧
        IsTiling 16 R S tile ∧ MeshTileLaw tile (stdGauss (Fin n)) := by
  classical
  have hq2 : 2 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hR)
  have hqR : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hRq : R < ⌊R⌋₊ + 1 := Nat.lt_floor_add_one R
  generalize ⌊R⌋₊ = q at hq2 hqR hRq
  have : NeZero q := ⟨by omega⟩
  have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨n, S, c, c', hS, hc, hc', hne, hB⟩ :=
    exists_pieces N N' ((Finset.range (q + 1)).image fun j : ℕ => (j : ℝ) / q)
  have hline (j : ℕ) (hj : j ≤ q) :
      (j : ℝ) / q ∈ (Finset.range (q + 1)).image fun j : ℕ => (j : ℝ) / q :=
    Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩
  have hsq (i : Fin n) : ∃ d : Site q, S i ⊆ meshCell q d := by
    obtain ⟨p, hp⟩ := hne i
    have hU : p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 :=
      hS.cover ▸ Set.mem_iUnion.2 ⟨i, hp⟩
    have key (u : ℝ × ℝ → ℝ)
        (hu : ∀ b ∈ (Finset.range (q + 1)).image fun j : ℕ => (j : ℝ) / q,
          (∀ x ∈ S i, u x < b) ∨ ∀ x ∈ S i, b ≤ u x) (hup : u p ∈ Set.Ico (0 : ℝ) 1) :
        ∃ a : ZMod q, ∀ x ∈ S i, u x ∈ Set.Ico ((a.val : ℝ) / q) ((a.val + 1) / q) := by
      have h00 : 0 ≤ (q : ℝ) * u p := mul_nonneg hq0.le hup.1
      have hlt : ⌊(q : ℝ) * u p⌋₊ < q :=
        (Nat.floor_lt h00).2 (mul_lt_of_lt_one_right hq0 hup.2)
      refine ⟨(⌊(q : ℝ) * u p⌋₊ : ZMod q), fun x hx => ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      constructor
      · rcases hu _ (hline _ hlt.le) with h | h
        · refine absurd (h p hp) (not_lt.2 ?_)
          rw [div_le_iff₀ hq0, mul_comm (u p)]
          exact Nat.floor_le h00
        · exact h x hx
      · have h2 := hu _ (hline _ (Nat.succ_le_of_lt hlt))
        rw [Nat.cast_succ] at h2
        rcases h2 with h | h
        · exact h x hx
        · refine absurd (h p hp) (not_le.2 ?_)
          rw [lt_div_iff₀ hq0, mul_comm (u p)]
          exact Nat.lt_floor_add_one _
    obtain ⟨a, ha⟩ := key Prod.fst (fun b hb => (hB b hb i).1) hU.1
    obtain ⟨b, hb⟩ := key Prod.snd (fun b hb => (hB b hb i).2) hU.2
    exact ⟨(a, b), fun x hx => ⟨ha x hx, hb x hx⟩⟩
  choose d hd using hsq
  refine ⟨n, Fintype.card (Site q), S, c, c', fun i => Fintype.equivFin (Site q) (d i), hS, hc,
    hc', ⟨?_, ?_⟩, ?_⟩
  · intro i j hij p hp p' hp'
    have h1 := hd i hp
    have h2 := hd j hp'
    rw [← (Fintype.equivFin (Site q)).injective hij] at h2
    have key (a : ℕ) (s t : ℝ) (hs : s ∈ Set.Ico ((a : ℝ) / q) ((a + 1) / q))
        (ht : t ∈ Set.Ico ((a : ℝ) / q) ((a + 1) / q)) : |s - t - round (s - t)| ≤ 1 / q := by
      have h3 : |s - t| ≤ 1 / q := by
        rw [add_div] at hs ht
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      refine le_trans ?_ h3
      simpa using round_le (s - t) 0
    have h4 : squareDist p p' ≤ 1 / q := max_le (key _ _ _ h1.1 h2.1) (key _ _ _ h1.2 h2.2)
    refine (mul_le_mul_of_nonneg_left h4 (by linarith)).trans ?_
    rw [mul_one_div, div_le_iff₀ hq0]
    linarith
  · intro p
    let F (y : ℝ) : Finset (ZMod q) :=
      (Finset.Icc (⌊(q : ℝ) * y⌋ - 1) (⌊(q : ℝ) * y⌋ + 1)).image fun m : ℤ => (m : ZMod q)
    have hF (y : ℝ) : (F y).card ≤ 3 := by
      refine Finset.card_image_le.trans ?_
      rw [Int.card_Icc]
      omega
    have key (a : ZMod q) (y t : ℝ) (ht : t ∈ Set.Ico ((a.val : ℝ) / q) ((a.val + 1) / q))
        (hy : (q : ℝ) * |y - t - round (y - t)| ≤ 1) : a ∈ F y := by
      set m := round (y - t)
      rw [Set.mem_Ico, div_le_iff₀ hq0, lt_div_iff₀ hq0] at ht
      have hy' : |(q : ℝ) * (y - t - m)| ≤ 1 := by rwa [abs_mul, abs_of_pos hq0]
      rw [abs_le] at hy'
      have h1 := Int.floor_le ((q : ℝ) * y)
      have h2 := Int.lt_floor_add_one ((q : ℝ) * y)
      refine Finset.mem_image.2 ⟨(a.val : ℤ) + q * m, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
      · have h3 : ((⌊(q : ℝ) * y⌋ : ℤ) : ℝ) - 1 < (((a.val : ℤ) + q * m : ℤ) : ℝ) + 1 := by
          push_cast
          linarith [hy'.1, hy'.2, ht.1, ht.2]
        have h4 : ⌊(q : ℝ) * y⌋ - 1 < (a.val : ℤ) + q * m + 1 := by exact_mod_cast h3
        omega
      · have h3 : (((a.val : ℤ) + q * m : ℤ) : ℝ) < ((⌊(q : ℝ) * y⌋ : ℤ) : ℝ) + 2 := by
          push_cast
          linarith [hy'.1, hy'.2, ht.1, ht.2]
        have h4 : (a.val : ℤ) + q * m < ⌊(q : ℝ) * y⌋ + 2 := by exact_mod_cast h3
        omega
      · push_cast
        simp
    have hsub : {t : Fin (Fintype.card (Site q)) | ∃ i, Fintype.equivFin (Site q) (d i) = t ∧
          ∃ x ∈ S i, R * squareDist p x ≤ 1} ⊆
        ↑((F p.1 ×ˢ F p.2).image (Fintype.equivFin (Site q))) := by
      rintro t ⟨i, rfl, x, hx, h⟩
      have h0 : 0 ≤ squareDist p x := le_max_of_le_left (abs_nonneg _)
      have h2 : (q : ℝ) * squareDist p x ≤ 1 := (mul_le_mul_of_nonneg_right hqR h0).trans h
      rw [squareDist, mul_max_of_nonneg _ _ hq0.le, max_le_iff] at h2
      have h1 := hd i hx
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _
        (Finset.mem_product.2 ⟨key _ _ _ h1.1 h2.1, key _ _ _ h1.2 h2.2⟩))
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h9 : ((F p.1 ×ˢ F p.2).image (Fintype.equivFin (Site q))).card ≤ 9 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product]
      exact Nat.mul_le_mul (hF _) (hF _)
    exact_mod_cast (h1.trans h9).trans (by norm_num : 9 ≤ 16)
  · have := tiles_prob (Fin n)
    exact ⟨fun _ _ => 1, fun _ => measurable_const, fun _ _ _ _ => rfl, fun _ _ => by norm_num,
      fun _ => by simp, by simp⟩

/-! ### Independence of the tiles under the reference law -/

/-- Under a product law, the integral of a product of functions of the separate coordinates is the
product of the integrals, §8.1 [ss:proxy:1]. -/
private theorem tiles_pi_prod {κ : Type*} [Fintype κ] {X : κ → Type*} [∀ k, MeasurableSpace (X k)]
    (μ : ∀ k, Measure (X k)) [∀ k, IsProbabilityMeasure (μ k)] {f : ∀ k, X k → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) :
    ∫⁻ x, ∏ k, f k (x k) ∂Measure.pi μ = ∏ k, ∫⁻ y, f k y ∂μ k := by
  classical
  have hI : ProbabilityTheory.iIndepFun (fun k (x : ∀ k, X k) => f k (x k)) (Measure.pi μ) :=
    ProbabilityTheory.iIndepFun_pi fun k => (hf k).aemeasurable
  have hm (k : κ) : Measurable fun x : ∀ k, X k => f k (x k) :=
    (hf k).comp (measurable_pi_apply k)
  have h1 (s : Finset κ) : ∫⁻ x, ∏ k ∈ s, f k (x k) ∂Measure.pi μ =
      ∏ k ∈ s, ∫⁻ x, f k (x k) ∂Measure.pi μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hP : Measurable fun x : ∀ k, X k => ∏ k ∈ s, f k (x k) :=
        Finset.measurable_fun_prod s fun k _ => hm k
      have hind : ProbabilityTheory.IndepFun (fun x : ∀ k, X k => ∏ k ∈ s, f k (x k))
          (fun x => f a (x a)) (Measure.pi μ) := by
        have h := hI.indepFun_finsetProd_of_notMem hm ha
        rwa [Finset.prod_fn] at h
      have h2 := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (hm a).aemeasurable
        hP.aemeasurable).1 hind.symm
      have h3 := lintegral_map (μ := Measure.pi μ) (f := fun z : ℝ≥0∞ × ℝ≥0∞ => z.1 * z.2)
        (g := fun x => (f a (x a), ∏ k ∈ s, f k (x k))) (by fun_prop) ((hm a).prodMk hP)
      have h4 := lintegral_prod_mul (μ := (Measure.pi μ).map fun x => f a (x a))
        (ν := (Measure.pi μ).map fun x => ∏ k ∈ s, f k (x k)) (f := fun y => y)
        (g := fun y => y) measurable_id'.aemeasurable measurable_id'.aemeasurable
      rw [← h2, h3, lintegral_map measurable_id' (hm a), lintegral_map measurable_id' hP] at h4
      simp only [Finset.prod_insert ha]
      rw [h4, ih]
  rw [h1]
  exact Finset.prod_congr rfl fun k _ => (measurePreserving_eval μ k).lintegral_comp (hf k)

/-- Regrouping independent standard Gaussians tile by tile preserves the reference law,
§8.1 [ss:proxy:1]. -/
private theorem tiles_regroup {ι θ : Type*} [Fintype ι] [Fintype θ] [DecidableEq θ]
    (tile : ι → θ) :
    MeasurePreserving (fun (ω : ∀ t, {i // tile i = t} → ℝ) (i : ι) => ω (tile i) ⟨i, rfl⟩)
      (Measure.pi fun t => stdGauss {i // tile i = t}) (stdGauss ι) := by
  have hm : Measurable fun (ω : ∀ t, {i // tile i = t} → ℝ) (i : ι) => ω (tile i) ⟨i, rfl⟩ :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_pi_apply (tile i))
  refine ⟨hm, ?_⟩
  unfold stdGauss
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h : (fun (ω : ∀ t, {i // tile i = t} → ℝ) (i : ι) => ω (tile i) ⟨i, rfl⟩) ⁻¹'
      Set.univ.pi s = Set.univ.pi fun t => Set.univ.pi fun i : {i // tile i = t} => s i := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · rintro h t ⟨i, rfl⟩
      exact h i
    · exact fun h i => h (tile i) ⟨i, rfl⟩
  rw [h, Measure.pi_pi]
  simp only [Measure.pi_pi]
  exact Fintype.prod_fiberwise tile fun i => ProbabilityTheory.gaussianReal 0 1 (s i)

/-! ### Tile laws -/

variable {ι θ : Type*} [Fintype ι] [Fintype θ] {N : ℕ} [NeZero N]

/-- A product of laws of tiles, each at most three times the reference law, is a tile law,
§8.1 [ss:proxy:1]. It serves the laws with statuses of §§65, 66, given through their marginals. -/
theorem meshTileLaw_of_le [DecidableEq θ] {tile : ι → θ}
    (μ : ∀ t : θ, Measure ({i // tile i = t} → ℝ)) [∀ t, IsProbabilityMeasure (μ t)]
    (hμ : ∀ t, μ t ≤ (3 : ℝ≥0∞) • stdGauss {i // tile i = t}) :
    MeshTileLaw tile ((Measure.pi μ).map fun ω i => ω (tile i) ⟨i, rfl⟩) := by
  have hγ (t : θ) : IsProbabilityMeasure (stdGauss {i // tile i = t}) := tiles_prob _
  have hd (t : θ) : ∃ e : ({i // tile i = t} → ℝ) → ℝ≥0∞, Measurable e ∧ (∀ x, e x ≤ 3) ∧
      (stdGauss {i // tile i = t}).withDensity e = μ t := by
    have : SFinite (μ t) := inferInstance
    have : SigmaFinite (stdGauss {i // tile i = t}) := inferInstance
    have hr := Measure.withDensity_rnDeriv_eq (μ t) (stdGauss {i // tile i = t})
      (Measure.absolutelyContinuous_of_le_smul (hμ t))
    have h3 : (μ t).rnDeriv (stdGauss {i // tile i = t}) ≤ᵐ[stdGauss {i // tile i = t}]
        fun _ => 3 := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
        fun A hA _ => ?_
      rw [← withDensity_apply _ hA, hr, setLIntegral_const]
      exact hμ t A
    exact ⟨fun x => min ((μ t).rnDeriv (stdGauss {i // tile i = t}) x) 3,
      (Measure.measurable_rnDeriv _ _).min measurable_const, fun x => min_le_right _ _,
      (withDensity_congr_ae (h3.mono fun x hx => min_eq_left hx)).trans hr⟩
  choose e hm h3 he using hd
  have hE := tiles_regroup tile
  have hfib (t : θ) : Measurable fun (g : ι → ℝ) (i : {i // tile i = t}) => g i :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hres (ω : ∀ t, {i // tile i = t} → ℝ) (t : θ) :
      (fun i : {i // tile i = t} => ω (tile i.val) ⟨i.val, rfl⟩) = ω t := by
    funext ⟨i, hi⟩
    subst hi
    rfl
  have hprod : Measure.pi μ = (Measure.pi fun t => stdGauss {i // tile i = t}).withDensity
      fun ω => ∏ t, e t (ω t) := by
    refine Measure.pi_eq fun s hs => ?_
    have hind (ω : ∀ t, {i // tile i = t} → ℝ) :
        (Set.univ.pi s).indicator (fun ω => ∏ t, e t (ω t)) ω =
          ∏ t, (s t).indicator (e t) (ω t) := by
      by_cases h : ω ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem h]
        exact Finset.prod_congr rfl fun t _ =>
          (Set.indicator_of_mem (h t (Set.mem_univ _)) _).symm
      · rw [Set.indicator_of_notMem h]
        rw [Set.mem_univ_pi, not_forall] at h
        obtain ⟨t, ht⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ t) (Set.indicator_of_notMem ht _)).symm
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    simp only [hind]
    rw [tiles_pi_prod (fun t => stdGauss {i // tile i = t}) fun t => (hm t).indicator (hs t)]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [lintegral_indicator (hs t), ← withDensity_apply _ (hs t), he]
  have hH : Measurable fun g : ι → ℝ => ∏ t, e t fun i => g i :=
    Finset.measurable_fun_prod _ fun t _ => (hm t).comp (hfib t)
  refine ⟨fun t g => e t fun i => g i, fun t => (hm t).comp (hfib t),
    fun t g g' h => congrArg (e t) (funext fun i => h i i.property), fun t g => h3 t _,
    fun t => ?_, ?_⟩
  · change ∫⁻ g, e t (fun i => g i) ∂stdGauss ι = 1
    rw [← hE.lintegral_comp (f := fun g => e t fun i => g i) ((hm t).comp (hfib t))]
    simp only [hres]
    rw [(measurePreserving_eval (fun t => stdGauss {i // tile i = t}) t).lintegral_comp (hm t),
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, he, measure_univ]
  · refine Measure.ext fun A hA => ?_
    rw [hprod, Measure.map_apply hE.measurable hA, withDensity_apply _ (hE.measurable hA),
      withDensity_apply _ hA, ← hE.setLIntegral_comp_preimage hA hH]
    simp only [hres]

end AndersonEdge
