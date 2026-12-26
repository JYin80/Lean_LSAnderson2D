module

public import AndersonEdge.Hybrid.Abs
public import AndersonEdge.Lower.Levels

/-!
# Static sparsity of the charged supertiles

§35.1 [sub:compress-2]: (35.6) [eq:I7] from (32.4) [eq:L9], the number of charged supertiles that
meet a ball of scaled radius `e^{100i}`, and the polynomial bounds of the marked diagonal there.
-/

@[expose] public section

open MeasureTheory Finset
open Anderson2D.Assign AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l l' : ℕ} [NeZero l] [NeZero l'] {Ω : Type}

open Classical in
/-- Every ball of scaled radius `R` of the physical lattice meets fewer than `m₀` charged
supertiles, §35.1 [sub:compress-2]. -/
def SparseAt (W : SelObj Ω l l') (R : ℝ) (m₀ : ℕ) (ω : Ω) : Prop :=
  ∀ x : Site l, (univ.filter fun A : Tl W.q => 0 < W.BA ω A ∧
    ∃ y : Site l, W.h * (torusDist x y : ℝ) ≤ R ∧ W.AboveSet {A} y).card < m₀

/-- The number `m₀ = ⌈4(A + 20)T/(aH_act)⌉` of §35.1 [sub:compress-2], with `a = 3/128`. -/
def sparseCount (A T u : ℝ) : ℕ := ⌈4 * (A + 20) * T / (3 / 128 * selAct u)⌉₊

/-- (35.6) [eq:I7] from (32.4) [eq:L9]: the floor of a charged supertile, the exponential moment on
the event that all supertiles of a deterministic set are charged, and the (outer) probability of it,
with the rate `1/128` of (32.4) [eq:L9]. -/
theorem charge_moment [MeasurableSpace Ω] {μ : Measure Ω} {acap : ℝ} {W : SelObj Ω l l'}
    (hC : SelCharge μ acap W) (hu : 1 ≤ W.u) :
    (∀ ω A, W.BA ω A = 0 ∨ selAct W.u ≤ W.BA ω A) ∧
    (∀ S : Finset (Tl W.q), ∫⁻ ω in {ω | ∀ A ∈ S, 0 < W.BA ω A},
      ENNReal.ofReal (Real.exp (1 / 64 * W.BS ω S)) ∂μ ≤ 1) ∧
    ∀ S : Finset (Tl W.q), μ {ω | ∀ A ∈ S, 0 < W.BA ω A} ≤
      ENNReal.ofReal (Real.exp (-(1 / 128 * selAct W.u * S.card))) := by
  classical
  have hH : 0 < selAct W.u := by
    unfold selAct
    exact Real.rpow_pos_of_pos (by linarith) _
  have hbp : ∀ ω j a, 0 ≤ W.bp ω j a := fun ω j a => by
    rcases hC.floor ω j a with h | h <;> linarith
  have floor : ∀ ω A, W.BA ω A = 0 ∨ selAct W.u ≤ W.BA ω A := by
    intro ω A
    rw [hC.sum ω A]
    by_cases h : ∀ a ∈ univ.filter (InSuper W.k W.q A), ∀ j, W.bp ω j a = 0
    · exact Or.inl (Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun j _ => h a ha j)
    · push Not at h
      obtain ⟨a, ha, j, hj⟩ := h
      right
      have h1 : selAct W.u < W.bp ω j a := (hC.floor ω j a).resolve_left hj
      refine h1.le.trans (le_trans ?_
        (Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun i _ => hbp ω i b) ha))
      exact Finset.single_le_sum (fun i _ => hbp ω i a) (mem_univ j)
  have hBA : ∀ ω A, 0 ≤ W.BA ω A := fun ω A => by
    rcases floor ω A with h | h <;> linarith
  refine ⟨floor, fun S => (hC.moment S).trans ?_, fun S => ?_⟩
  · refine (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)).trans_eq ENNReal.ofReal_one
    have : 0 ≤ selAct W.u / 128 * S.card := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  · have h1 : μ {ω | ∀ A ∈ S, 0 < W.BA ω A} ≤ ∫⁻ ω in {ω | ∀ A ∈ S, 0 < W.BA ω A},
        ENNReal.ofReal (Real.exp (1 / 64 * W.BS ω S)) ∂μ := by
      rw [← setLIntegral_one]
      refine lintegral_mono fun ω => ?_
      refine ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_))
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun A _ => hBA ω A)
    refine h1.trans ((hC.moment S).trans_eq ?_)
    congr 3
    ring

/-- A run of `m` consecutive sites of an axis meets at most two tiles when `km ≤ L`. -/
private lemma sparse_run {L k m : ℕ} [NeZero L] (hk : 1 ≤ k) (hkm : k * m ≤ L) (t : ZMod L) :
    ((Finset.range m).image fun i : ℕ =>
      Anderson2D.Host.tileOf L k (t + (i : ZMod L))).card ≤ 2 := by
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hmL : m ≤ L := (Nat.le_mul_of_pos_left m hk).trans hkm
  refine (Finset.card_le_card
    (t := {Anderson2D.Host.tileOf L k t, (Anderson2D.Host.tileOf L k t + 1) % k})
    fun b hb => ?_).trans Finset.card_le_two
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
  rw [Finset.mem_range] at hi
  have hj0 := (Anderson2D.Host.tileOf_spec hk t).1
  have hj1 := (Anderson2D.Host.tileOf_spec hk (t + (i : ZMod L))).1
  have htv := ZMod.val_lt t
  have hki : k * i + k ≤ k * m := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left k hi
  have hv : (t + (i : ZMod L)).val = (t.val + i) % L := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hpos : 1 ≤ k * (t.val + 1) := Nat.mul_pos hk (Nat.succ_pos _)
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases lt_or_ge (t.val + i) L with h | h
  · rw [Nat.mod_eq_of_lt h] at hv
    have e : k * (t.val + i + 1) = k * (t.val + 1) + k * i := by ring
    have a1 : Anderson2D.Host.tileOf L k t ≤ Anderson2D.Host.tileOf L k (t + (i : ZMod L)) := by
      unfold Anderson2D.Host.tileOf
      rw [hv, e]
      exact Nat.div_le_div_right (by omega)
    have a2 : Anderson2D.Host.tileOf L k (t + (i : ZMod L)) ≤
        Anderson2D.Host.tileOf L k t + 1 := by
      unfold Anderson2D.Host.tileOf
      rw [hv, e, ← Nat.add_div_right _ hL0]
      exact Nat.div_le_div_right (by omega)
    rcases a1.eq_or_lt with a3 | a3
    · exact Or.inl a3.symm
    · have a4 : Anderson2D.Host.tileOf L k (t + (i : ZMod L)) =
          Anderson2D.Host.tileOf L k t + 1 := by omega
      right
      rw [← a4, Nat.mod_eq_of_lt hj1]
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hv
    have a1 : Anderson2D.Host.tileOf L k (t + (i : ZMod L)) = 0 := by
      unfold Anderson2D.Host.tileOf
      rw [hv]
      refine Nat.div_eq_of_lt ?_
      have : k * (t.val + i - L + 1) ≤ k * i := Nat.mul_le_mul_left k (by omega)
      omega
    have a2 : k - 1 ≤ Anderson2D.Host.tileOf L k t := by
      unfold Anderson2D.Host.tileOf
      rw [Nat.le_div_iff_mul_le hL0, Nat.sub_mul, one_mul]
      have e : k * (L + 1) ≤ k * (t.val + 1) + k * i := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left k (by omega)
      rw [Nat.mul_succ] at e
      omega
    have a3 : Anderson2D.Host.tileOf L k t + 1 = k := by omega
    right
    rw [a1, a3, Nat.mod_self]

/-- The number of tiles of an axis that meet the arc of radius `r` about `c`, when `kN ≤ L`. -/
private lemma sparse_arc {L k N : ℕ} [NeZero L] (hk : 1 ≤ k) (hN : 1 ≤ N) (hkN : k * N ≤ L)
    (c : ZMod L) (r : ℕ) :
    ((univ.filter fun t : ZMod L => Anderson2D.cyclicDist c t ≤ r).image
      (Anderson2D.Host.tileOf L k)).card ≤ 2 * (2 * r / N + 1) := by
  have hsub : (univ.filter fun t : ZMod L => Anderson2D.cyclicDist c t ≤ r).image
      (Anderson2D.Host.tileOf L k) ⊆ (range (2 * r / N + 1)).biUnion fun q =>
        (range N).image fun i : ℕ =>
          Anderson2D.Host.tileOf L k ((c - r + (q * N : ℕ)) + (i : ZMod L)) := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hj
    have hd := (mem_filter.1 ht).2
    obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, n ≤ 2 * r ∧ t = c - r + n := by
      unfold Anderson2D.cyclicDist at hd
      rcases min_le_iff.1 hd with h | h
      · refine ⟨r - (c - t).val, by omega, ?_⟩
        rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
        ring
      · refine ⟨r + (t - c).val, by omega, ?_⟩
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
        ring
    refine mem_biUnion.2 ⟨n / N, mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hn)),
      mem_image.2 ⟨n % N, mem_range.2 (Nat.mod_lt _ hN), ?_⟩⟩
    have e : ((n / N * N : ℕ) : ZMod L) + ((n % N : ℕ) : ZMod L) = (n : ZMod L) := by
      rw [← Nat.cast_add, Nat.div_add_mod']
    rw [add_assoc, e]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ 2 fun q _ => sparse_run hk hkN _).trans_eq ?_
  rw [card_range, smul_eq_mul, mul_comm]

/-- Two points of one tile of an axis are at cyclic distance at most the tile length plus one. -/
private lemma sparse_tile_dist {L k : ℕ} [NeZero L] (hk : 1 ≤ k) {s t : ZMod L}
    (h : Anderson2D.Host.tileOf L k s = Anderson2D.Host.tileOf L k t) :
    Anderson2D.cyclicDist s t ≤ Anderson2D.Host.tileLen L k + 1 := by
  obtain ⟨-, s1, s2⟩ := Anderson2D.Host.tileOf_spec hk s
  obtain ⟨-, t1, t2⟩ := Anderson2D.Host.tileOf_spec hk t
  rw [h] at s1 s2
  have hstep := (Anderson2D.Host.tileStart_step (L := L) hk (Anderson2D.Host.tileOf L k t)).1
  unfold Anderson2D.cyclicDist
  rcases le_total s.val t.val with h6 | h6
  · refine (min_le_right _ _).trans ?_
    rw [ZMod.val_sub h6]; omega
  · refine (min_le_left _ _).trans ?_
    rw [ZMod.val_sub h6]; omega

/-- §35.1 [sub:compress-2]: for `T = c_*u`, outside an event of probability `e^{−(A+2)T}` every ball
of scaled radius `e^{100i}` meets fewer than `m₀` charged supertiles. -/
theorem sparse_prob (A Cd cst : ℝ) (hA : 0 ≤ A) (hCd : 0 ≤ Cd) (hc : 0 < cst ∧ cst ≤ 1) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (l l' : ℕ) [NeZero l]
      [NeZero l'] (acap T : ℝ) (W : SelObj Ω l l'), u₀ ≤ W.u → T = cst * W.u →
      HybGeom (W.u ^ Cd) T W → SelCharge μ acap W →
      μ {ω | ¬ SparseAt W (Real.exp (100 * insertTime W.u)) (sparseCount A T W.u) ω} ≤
        ENNReal.ofReal (Real.exp (-((A + 2) * T))) := by
  have h3 : (0 : ℝ) < 3 * fineExp := by unfold fineExp; norm_num
  have e1 : ∀ᶠ u : ℝ in Filter.atTop, Cd * Real.log u ≤ u ^ (3 * fineExp) := by
    have := ((isLittleO_log_rpow_atTop h3).const_mul_left Cd).bound one_pos
    filter_upwards [this, Filter.eventually_ge_atTop 1] with u hu h1
    rwa [one_mul, Real.norm_of_nonneg (mul_nonneg hCd (Real.log_nonneg h1)),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hu
  have e2 : ∀ᶠ u : ℝ in Filter.atTop, (153600 : ℝ) ≤ u ^ (0.00014 - 3 * fineExp : ℝ) :=
    (tendsto_rpow_atTop (by unfold fineExp; norm_num)).eventually_ge_atTop _
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 (e1.and (e2.and (Filter.eventually_ge_atTop 1)))
  refine ⟨max u₀ 1, le_max_right _ _, ?_⟩
  intro Ω _ μ l l' _ _ acap T W hu hT hG hC
  classical
  obtain ⟨g1, g2, hu1⟩ := hu₀ W.u ((le_max_left _ _).trans hu)
  have hu0 : 0 < W.u := by linarith
  have hT0 : 0 < T := hT ▸ mul_pos hc.1 hu0
  -- the sizes of `i`, `H_act` and `R`
  obtain ⟨i, hi⟩ : ∃ i, i = insertTime W.u := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = selAct W.u := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = Real.exp (100 * i) := ⟨_, rfl⟩
  have hi1 : 1 ≤ i := by
    rw [hi]; unfold insertTime
    exact Real.one_le_rpow hu1 h3.le
  have hHi : 153600 * i ≤ H := by
    have : H = W.u ^ (0.00014 - 3 * fineExp : ℝ) * i := by
      rw [hH, hi]; unfold selAct insertTime
      rw [← Real.rpow_add hu0, sub_add_cancel]
    rw [this]
    exact mul_le_mul_of_nonneg_right g2 (by linarith)
  have hH0 : 0 < H := by linarith
  have hR100 : 100 ≤ R := by
    have := Real.add_one_le_exp (100 * i)
    linarith
  have hwR : W.u ^ Cd + 1 / 2 ≤ R := by
    have h1 : W.u ^ Cd ≤ Real.exp i := by
      rw [Real.rpow_def_of_pos hu0, mul_comm, hi]
      exact Real.exp_le_exp.2 g1
    have h2 : 100 ≤ Real.exp (99 * i) := by
      have := Real.add_one_le_exp (99 * i)
      linarith
    have h4 : R = Real.exp i * Real.exp (99 * i) := by
      rw [hR, ← Real.exp_add]
      congr 1
      ring
    have h5 : 1 ≤ Real.exp i := Real.one_le_exp (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos i).le
    linarith
  rw [← hi, ← hR]
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = sparseCount A T W.u := ⟨_, rfl⟩
  rw [← hm₀]
  -- the grid
  have hk4 : 4 ≤ W.k := hG.tiles.1
  have : NeZero W.k := ⟨by omega⟩
  have hk1 : 1 ≤ W.k := by omega
  have : Nonempty (Tl W.k) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨N, hN⟩ : ∃ N, N = Anderson2D.Host.tileLen l' W.k := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := hN ▸ Nat.div_pos hG.tiles.2.1 (by omega)
  have hkN : W.k * N ≤ l' := hN ▸ Nat.mul_div_le l' W.k
  have hh : 0 < W.h := hG.map.mesh.1
  have hh' : 0 < W.h' := hh.trans_le hG.map.mesh.2.1
  have hside : 1 ≤ W.h' * N := hN ▸ hG.side
  -- the supertiles that meet the ball of radius `2R` about a site of the construction
  obtain ⟨Tc, hTc⟩ : ∃ Tc : Site l' → Finset (Tl W.q), Tc = fun c => univ.filter fun B =>
      ∃ b : Site l', InSet l' W.k W.q {B} b ∧ W.h' * (torusDist c b : ℝ) ≤ 2 * R := ⟨_, rfl⟩
  obtain ⟨cen, hcen⟩ : ∃ cen : Tl W.k → Site l', cen = fun a =>
      Classical.epsilon (InTile l' W.k a) := ⟨_, rfl⟩
  have hsub : {ω | ¬ SparseAt W R m₀ ω} ⊆ ⋃ a ∈ (univ : Finset (Tl W.k)),
      ⋃ S ∈ (Tc (cen a)).powersetCard m₀, {ω | ∀ B ∈ S, 0 < W.BA ω B} := by
    intro ω hω
    unfold SparseAt at hω
    obtain ⟨x, hx⟩ := not_forall.1 hω
    rw [not_lt] at hx
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hx
    obtain ⟨a, ha, -⟩ := (hybrid_tiles hG hC.super).1 x
    have hca : InTile l' W.k a (cen a) := by
      rw [hcen]
      exact Classical.epsilon_spec (p := InTile l' W.k a) ⟨_, ha⟩
    have hdx : W.h' * (torusDist (cen a) (fibreSite W.a₀ x) : ℝ) ≤ W.u ^ Cd := by
      have hd : torusDist (cen a) (fibreSite W.a₀ x) ≤ N + 1 := by
        rw [hN]
        exact max_le (sparse_tile_dist hk1 (hca.1.trans ha.1.symm))
          (sparse_tile_dist hk1 (hca.2.trans ha.2.symm))
      have hd' : (torusDist (cen a) (fibreSite W.a₀ x) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hd
      refine (mul_le_mul_of_nonneg_left (hd'.trans ?_) hh'.le).trans hG.width
      rw [← hN]
      refine le_mul_of_one_le_left (by positivity) ?_
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    refine Set.mem_iUnion₂.2 ⟨a, mem_univ _, Set.mem_iUnion₂.2 ⟨S,
      mem_powersetCard.2 ⟨fun B hB => ?_, hcard⟩, fun B hB => (mem_filter.1 (hS hB)).2.1⟩⟩
    obtain ⟨-, y, hy, hab⟩ := (mem_filter.1 (hS hB)).2
    rw [hTc]
    refine mem_filter.2 ⟨mem_univ _, fibreSite W.a₀ y, hab, ?_⟩
    have tri : (torusDist (cen a) (fibreSite W.a₀ y) : ℝ) ≤
        torusDist (cen a) (fibreSite W.a₀ x) +
          torusDist (fibreSite W.a₀ x) (fibreSite W.a₀ y) := by
      exact_mod_cast Anderson2D.Return.transferSquares_torusDist_triangle _ _ _
    have h1 := mul_le_mul_of_nonneg_left tri hh'.le
    have h2 := (abs_le.1 (hG.map.dist x y)).2
    have h4 := hG.tol
    linarith
  have hT' : ∀ c : Site l', ((Tc c).card : ℝ) ≤ Real.exp (300 * i) := by
    intro c
    obtain ⟨r, hr⟩ : ∃ r, r = ⌊2 * R / W.h'⌋₊ := ⟨_, rfl⟩
    obtain ⟨I, hI⟩ : ∃ I : ZMod l' → Finset ℕ, I = fun s =>
        (univ.filter fun t : ZMod l' => Anderson2D.cyclicDist s t ≤ r).image
          (Anderson2D.Host.tileOf l' W.k) := ⟨_, rfl⟩
    have hex : ∀ B ∈ Tc c, ∃ a : Tl W.k, InSuper W.k W.q B a ∧ a.1.val ∈ I c.1 ∧
        a.2.val ∈ I c.2 := by
      intro B hB
      rw [hTc] at hB
      obtain ⟨b, ⟨B', hB', a, hsup, hin⟩, hd⟩ := (mem_filter.1 hB).2
      rw [mem_singleton] at hB'
      rw [hB'] at hsup
      have hdr : torusDist c b ≤ r := by
        rw [hr]
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hh', mul_comm]
        exact hd
      refine ⟨a, hsup, ?_, ?_⟩
      · rw [hI]
        exact mem_image.2 ⟨b.1, mem_filter.2 ⟨mem_univ _, (le_max_left _ _).trans hdr⟩, hin.1⟩
      · rw [hI]
        exact mem_image.2 ⟨b.2, mem_filter.2 ⟨mem_univ _, (le_max_right _ _).trans hdr⟩, hin.2⟩
    choose! f hf using hex
    have hcard : (Tc c).card ≤ (I c.1).card * (I c.2).card := by
      rw [← card_product]
      refine card_le_card_of_injOn (fun B => ((f B).1.val, (f B).2.val))
        (fun B hB => mem_coe.2 (mem_product.2 (hf B hB).2)) fun B hB B' hB' h => ?_
      have e : f B = f B' := Prod.ext (Fin.ext (congrArg Prod.fst h))
        (Fin.ext (congrArg Prod.snd h))
      have h1 := (hf B' hB').1
      rw [← e] at h1
      exact (hC.super (f B)).unique (hf B hB).1 h1
    have haxis : ∀ s : ZMod l', ((I s).card : ℝ) ≤ 8 * R + 2 := by
      intro s
      have h1 : (I s).card ≤ 2 * (2 * r / N + 1) := by
        rw [hI]
        exact sparse_arc hk1 hN1 hkN s r
      have h2 : ((I s).card : ℝ) ≤ 2 * (((2 * r / N : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      have h4 : ((2 * r / N : ℕ) : ℝ) ≤ 4 * R := by
        refine Nat.cast_div_le.trans ?_
        have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
        have h5 : (r : ℝ) * W.h' ≤ 2 * R := by
          rw [← le_div_iff₀ hh', hr]
          exact Nat.floor_le (div_nonneg (by linarith) hh'.le)
        have h6 : (r : ℝ) ≤ 2 * R * N := by
          refine (le_mul_of_one_le_right (Nat.cast_nonneg r) hside).trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h5 hN0.le
        rw [div_le_iff₀ hN0]
        push_cast
        linarith
      linarith
    have hR3 : Real.exp (300 * i) = R ^ 3 := by
      rw [hR, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    calc ((Tc c).card : ℝ) ≤ (I c.1).card * (I c.2).card := by exact_mod_cast hcard
      _ ≤ (8 * R + 2) * (8 * R + 2) :=
          mul_le_mul (haxis _) (haxis _) (Nat.cast_nonneg _) (by linarith)
      _ ≤ (10 * R) * (10 * R) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      _ = 100 * R ^ 2 := by ring
      _ ≤ R * R ^ 2 := mul_le_mul_of_nonneg_right hR100 (sq_nonneg _)
      _ = Real.exp (300 * i) := by rw [hR3]; ring
  -- the union bound
  have hE : ∀ S : Finset (Tl W.q), S.card = m₀ →
      μ {ω | ∀ B ∈ S, 0 < W.BA ω B} ≤ ENNReal.ofReal (Real.exp (-(1 / 128 * H * m₀))) := by
    intro S hS
    rw [hH, ← hS]
    exact (charge_moment hC hu1).2.2 S
  have hmid : ∀ a : Tl W.k, μ (⋃ S ∈ (Tc (cen a)).powersetCard m₀,
      {ω | ∀ B ∈ S, 0 < W.BA ω B}) ≤
        ENNReal.ofReal (Real.exp (300 * i * m₀) * Real.exp (-(1 / 128 * H * m₀))) := by
    intro a
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ _ fun S hS => hE S (mem_powersetCard.1 hS).2).trans ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h1 : ((Tc (cen a)).powersetCard m₀).card ≤ (Tc (cen a)).card ^ m₀ := by
      rw [card_powersetCard]
      exact Nat.choose_le_pow _ _
    calc (((Tc (cen a)).powersetCard m₀).card : ℝ) ≤ ((Tc (cen a)).card : ℝ) ^ m₀ := by
          exact_mod_cast h1
      _ ≤ Real.exp (300 * i) ^ m₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) (hT' _) _
      _ = Real.exp (300 * i * m₀) := by
          rw [← Real.exp_natCast_mul, mul_comm (m₀ : ℝ)]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ _ fun a _ => hmid a).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcount : ((univ : Finset (Tl W.k)).card : ℝ) ≤ Real.exp (12 * T) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq]
    exact hG.count
  refine (mul_le_mul_of_nonneg_right hcount
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hm : 4 * (A + 20) * T / (3 / 128 * H) ≤ m₀ := by
    rw [hm₀, hH]
    exact Nat.le_ceil _
  rw [div_le_iff₀ (by linarith)] at hm
  have h1 : 300 * i * m₀ ≤ H / 512 * m₀ :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have h2 : 0 ≤ (A + 20) * T := mul_nonneg (by linarith) hT0.le
  linarith

/-- The sparse event is a function of the charges, so it belongs to the past of `s_w`, §35.1
[sub:compress-2]. -/
theorem sparse_meas {mp : MeasurableSpace Ω} (W : SelObj Ω l l')
    (hW : ∀ A, Measurable[mp] fun ω => W.BA ω A) (R : ℝ) (m₀ : ℕ) :
    MeasurableSet[mp] {ω | SparseAt W R m₀ ω} := by
  classical
  have hf : Measurable[mp] fun ω (A : Tl W.q) => 0 < W.BA ω A :=
    Measurable.of_eval fun A =>
      measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hW A))
  have hP : MeasurableSet {g : Tl W.q → Prop | ∀ x : Site l, (univ.filter fun A => g A ∧
      ∃ y : Site l, W.h * (torusDist x y : ℝ) ≤ R ∧ W.AboveSet {A} y).card < m₀} :=
    MeasurableSet.of_discrete
  exact hf hP

/-- A sum of a nonnegative function whose support in `Z` is covered by the sets of `F` is at most
the sum of the sums over these sets. -/
private lemma sparse_cover {α β : Type*} (g : α → ℝ) (hg : ∀ z, 0 ≤ g z)
    (Z : Finset α) (F : Finset β) (X : β → Finset α)
    (h : ∀ z ∈ Z, g z ≠ 0 → ∃ B ∈ F, z ∈ X B) :
    ∑ z ∈ Z, g z ≤ ∑ B ∈ F, ∑ z ∈ X B, g z := by
  classical
  have h1 : ∀ z ∈ Z, g z ≤ ∑ B ∈ F, if z ∈ X B then g z else 0 := by
    intro z hz
    have h0 : ∀ B ∈ F, (0 : ℝ) ≤ if z ∈ X B then g z else 0 := fun B _ => by
      split_ifs
      exacts [hg z, le_rfl]
    by_cases hz0 : g z = 0
    · rw [hz0]
      simp
    · obtain ⟨B, hB, hzB⟩ := h z hz hz0
      refine le_trans ?_ (single_le_sum h0 hB)
      simp [hzB]
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun B _ => ?_
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.1 hz).2) fun z _ _ => hg z

/-- The bounds of §35.1 [sub:compress-2] on a ball of scaled radius `R` that meets fewer than `m₀`
charged supertiles: the absolute mass is at most `u^{2.03}`, and the second norm at most `uh`, for
every vector below the absolute residual, so for every mask. -/
theorem sparse_mass (A acap cst : ℝ) (hA : 0 ≤ A) (ha : 0 < acap) (hc : 0 < cst ∧ cst ≤ 1) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (l l' : ℕ) [NeZero l]
      [NeZero l'] (w T C R : ℝ) (W : SelObj Ω l l'), u₀ ≤ W.u → T = cst * W.u → HybGeom w T W →
      SelCharge μ acap W → SelResid C W → 1 / 8 ≤ W.m.im → ∀ ω ∈ W.A,
      SparseAt W R (sparseCount A T W.u) ω → ∀ e : Site l → ℝ, (∀ x, |e x| ≤ W.dAbs ω x) →
      ∀ x : Site l, ∑ z with W.h * (torusDist x z : ℝ) ≤ R, |e z| ≤ W.u ^ (2.03 : ℝ) ∧
        ∑ z with W.h * (torusDist x z : ℝ) ≤ R, e z ^ 2 ≤ (W.u * W.h) ^ 2 := by
  obtain ⟨u₁, h1, H⟩ := hybrid_group acap ha
  have e2 : ∀ᶠ u : ℝ in Filter.atTop, 512 / 3 * (A + 20) * cst ≤ u ^ (0.00014 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨u₂, hu₂⟩ := Filter.eventually_atTop.1 e2
  refine ⟨max u₁ (max u₂ (2 * acap)), h1.trans (le_max_left _ _), ?_⟩
  intro Ω _ μ l l' _ _ w T C R W hu hT hG hC hR him ω hω hsp e he x
  classical
  have hu1 : 1 ≤ W.u := h1.trans ((le_max_left _ _).trans hu)
  have hu0 : 0 < W.u := by linarith
  have hK : 512 / 3 * (A + 20) * cst ≤ selAct W.u :=
    hu₂ W.u ((le_max_left _ _).trans ((le_max_right _ _).trans hu))
  have hacap : 2 * acap ≤ W.u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hH : 0 < selAct W.u := by
    unfold selAct
    exact Real.rpow_pos_of_pos hu0 _
  obtain ⟨F, hF⟩ : ∃ F : Finset (Tl W.q), F = univ.filter fun B => 0 < W.BA ω B ∧
      ∃ y : Site l, W.h * (torusDist x y : ℝ) ≤ R ∧ W.AboveSet {B} y := ⟨_, rfl⟩
  have hFc : F.card < sparseCount A T W.u := by
    rw [hF]
    convert hsp x
  -- a site of the ball with a nonzero value lies above a charged supertile of the ball
  have hcov : ∀ z : Site l, W.h * (torusDist x z : ℝ) ≤ R → e z ≠ 0 →
      ∃ B ∈ F, z ∈ univ.filter (W.AboveSet {B}) := by
    intro z hz hez
    have hd : W.dAbs' ω (fibreSite W.a₀ z) ≠ 0 := fun h0 => by
      have h2 := he z
      unfold SelObj.dAbs liftDiag at h2
      rw [h0, zero_div] at h2
      exact hez (abs_nonpos_iff.1 h2)
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hd
    have hr : W.r ω j (fibreSite W.a₀ z) ≠ 0 := fun h0 => hj (by rw [h0, abs_zero])
    obtain ⟨a, haz, -⟩ := (hybrid_tiles hG hC.super).1 z
    obtain ⟨B, haB, -⟩ := hC.super a
    have hbp : W.bp ω j a ≠ 0 := fun h0 => hr ((hR.zero ω j a h0).2 _ haz)
    have hbp0 : ∀ i b, 0 ≤ W.bp ω i b := fun i b => by
      rcases hC.floor ω i b with h | h <;> linarith
    have hBA : 0 < W.BA ω B := by
      have h2 : selAct W.u < W.bp ω j a := (hC.floor ω j a).resolve_left hbp
      rw [hC.sum ω B]
      refine (hH.trans h2).trans_le (le_trans
        (single_le_sum (fun i _ => hbp0 i a) (mem_univ j)) ?_)
      exact single_le_sum (f := fun b => ∑ i, W.bp ω i b)
        (fun b _ => sum_nonneg fun i _ => hbp0 i b) (mem_filter.2 ⟨mem_univ _, haB⟩)
    have hab : W.AboveSet {B} z := ⟨B, mem_singleton_self _, a, haB, haz⟩
    refine ⟨B, ?_, mem_filter.2 ⟨mem_univ _, hab⟩⟩
    rw [hF]
    exact mem_filter.2 ⟨mem_univ _, hBA, z, hz, hab⟩
  -- each of these supertiles is a group of cost at most `acap · u`
  have hgr : ∀ B : Tl W.q, ∑ z ∈ univ.filter (W.AboveSet {B}), |e z| ≤ W.u ^ (1.03 : ℝ) ∧
      ∑ z ∈ univ.filter (W.AboveSet {B}), e z ^ 2 ≤ 2 * acap * W.h ^ 2 := by
    intro B
    have hBS : W.BS ω {B} ≤ acap * W.u := by
      unfold SelObj.BS
      rw [sum_singleton]
      exact hC.cap ω hω B
    obtain ⟨g1, g2⟩ := H Ω l l' w T C W ((le_max_left _ _).trans hu) hG hR him ω hω {B} hBS e he
    refine ⟨g1, ?_⟩
    have h2 := (Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) hG.map.mesh.1.le)).1 g2
    rwa [mul_pow, Real.sq_sqrt (by linarith)] at h2
  -- their number is at most `u`
  have hn : (F.card : ℝ) ≤ W.u := by
    unfold sparseCount at hFc
    rw [Nat.lt_ceil, lt_div_iff₀ (by positivity), hT] at hFc
    have h2 := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α := ℝ) F.card)
    have h3 : 0 < 512 / 3 * (A + 20) * cst := mul_pos (by linarith) hc.1
    refine le_of_lt (lt_of_mul_lt_mul_right (a := 512 / 3 * (A + 20) * cst) ?_ h3.le)
    linarith
  refine ⟨?_, ?_⟩
  · refine (sparse_cover (fun z => |e z|) (fun z => abs_nonneg _) _ F _ fun z hz hz0 =>
      hcov z (mem_filter.1 hz).2 (abs_ne_zero.1 hz0)).trans ?_
    refine (sum_le_card_nsmul F _ _ fun B _ => (hgr B).1).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hu0.le _)).trans_eq ?_
    nth_rewrite 1 [← Real.rpow_one W.u]
    rw [← Real.rpow_add hu0]
    norm_num
  · refine (sparse_cover (fun z => e z ^ 2) (fun z => sq_nonneg _) _ F _ fun z hz hz0 =>
      hcov z (mem_filter.1 hz).2 (ne_zero_pow two_ne_zero hz0)).trans ?_
    refine (sum_le_card_nsmul F _ _ fun B _ => (hgr B).2).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hn
      (mul_nonneg (by linarith) (sq_nonneg _))).trans ?_
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hacap (sq_nonneg W.h)) hu0.le
    linarith

end AndersonEdge
