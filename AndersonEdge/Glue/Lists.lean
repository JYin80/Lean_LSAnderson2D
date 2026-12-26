module

public import AndersonEdge.Glue.Gram
public import AndersonEdge.Lift.Lists
public import AndersonEdge.Glue.Params

/-!
# The lists on the lattice of the construction and on its primary squares

§25.2 [sub:common-path-2]: the lists are fixed before any field; the map of the grids moves their
columns by `O(h')`; each list lies near one tile and is tested on the primary square of that tile.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Assign

noncomputable section

namespace AndersonEdge

/-- The family of all deterministic lists `S i`, `i ∈ ι`, of §25.2 [sub:common-path-2] on a lattice
of mesh `h`: lengths at most `C_Lu𝔟^{−.04}`, columns with supports of scaled radius `1/10`, as in
§21.6 [sub:propagate-6], and centers separated in the list order, and at most `exp(C_ℓk₁ log u)`
lists of length `k₁` near every site, within scaled distance `u^{b₀+1}`. -/
structure ListFam {l : ℕ} [NeZero l] (h u B cs Cs CL Cl : ℝ) {ι : Type} [Fintype ι] (kk : ι → ℕ)
    (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ) : Prop where
  /-- The lengths. -/
  len : ∀ i, 1 ≤ kk i ∧ (kk i : ℝ) ≤ CL * u * glueBase u ^ (-(0.04 : ℝ))
  /-- The columns, in units that make the radius `1/10`. -/
  cols : ∀ i, PrimaryList (5 / 4 * h) u cs Cs (S i)
  /-- The number of lists near a site. -/
  count : ∀ (x₀ : Site l) (k : ℕ), (Nat.card {i // kk i = k ∧ ∃ x j, S i x j ≠ 0 ∧
    h * torusDist x x₀ ≤ u ^ (gluePow B + 1)} : ℝ) ≤ Real.exp (Cl * k * Real.log u)

/-- The two forms of the max distance `d_∞` on the torus, (2.3) [eq:radius], agree. -/
private theorem glueLists_dist {l : ℕ} [NeZero l] (x y : Site l) :
    torusDist x y = Anderson2D.torusDist x y := by
  simp only [torusDist, cyclicDist, Anderson2D.torusDist, Anderson2D.cyclicDist]

/-- The lists on the primed lattice, §25.2 [sub:common-path-2]: replacing each column by the sums
over the fibers moves the supports and the centers by at most `η ≤ 8u^{−B}`, so the scaled radius
`1/10` becomes at most the `1/8` of (17.3) [eq:W3]. The direct mesh is the case of the identity. -/
theorem lists_push (B cs Cs : ℝ) (hB : 1 ≤ B) (hcs : 0 < cs) (hCs : 0 < Cs) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (u h h' η : ℝ) (a₀ : ZMod l → ZMod l'), u₀ ≤ u → 0 < h →
    0 < h' → LiftMap h h' η a₀ → η ≤ 8 * u ^ (-B) → ∀ (q : ℕ) (S : Matrix (Site l) (Fin q) ℝ),
    PrimaryList (5 / 4 * h) u cs Cs S → PrimaryList h' u (cs / 2) (Cs + 1) (pushList a₀ S) := by
  refine ⟨320, by norm_num, ?_⟩
  intro l l' _ _ u h h' η a₀ hu hh _ ha hη q S hS
  obtain ⟨h0, h1, z, hz, hsep⟩ := hS
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hη1 : η ≤ 1 / 40 := by
    have a1 : u ^ (-B) ≤ u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_neg_one] at a1
    have a2 : u⁻¹ ≤ 320⁻¹ := inv_anti₀ (by norm_num) hu
    linarith
  have hz' : ∀ x j, S x j ≠ 0 → h * (Anderson2D.torusDist x (z j) : ℝ) ≤ 1 / 10 := by
    intro x j hx
    have := hz x j hx
    linarith
  obtain ⟨p0, p1, p2, p3⟩ := push_list ha h0 h1 hz'
  simp only [glueLists_dist] at p2 p3
  refine ⟨p0, p1, fun j => fibreSite a₀ (z j), fun b j hb => ?_, fun i j => ?_⟩
  · have := p2 b j hb
    exact this.trans (by linarith)
  · obtain ⟨d1, d2⟩ := abs_le.1 (p3 i j)
    obtain ⟨s1, s2⟩ := hsep i j
    have n0 := mul_nonneg hcs.le (abs_nonneg (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)))
    have c0 := mul_nonneg hCs.le hu0.le
    constructor
    · refine le_trans ?_ (show h * (Anderson2D.torusDist (z i) (z j) : ℝ) - η ≤ _ from
        by linarith [d1])
      linarith
    · refine le_trans (show _ ≤ h * (Anderson2D.torusDist (z i) (z j) : ℝ) + η from
        by linarith [d2]) ?_
      linarith

/-- The side of a tile is between `u^{b₀}` and `5(u^{b₀} + 1)/4`, and the tiles fill an axis,
§25.2 [sub:common-path-2]. -/
private theorem glueLists_tile {u B : ℝ} (hu : 1 ≤ u) (hB : 0 ≤ B) {L k : ℕ}
    (hk : k = glueCount u B L) (hk4 : 4 ≤ k) :
    u ^ gluePow B ≤ (Host.tileLen L k : ℝ) ∧
      4 * (Host.tileLen L k : ℝ) < 5 * (u ^ gluePow B + 1) ∧ k * Host.tileLen L k ≤ L := by
  have hu0 : 0 < u := by linarith
  have hk' : k = Host.tileCount L (Host.tileTarget (glueM u B) 5003) := hk
  have e : Host.tileTarget (glueM u B) 5003 = ⌈u ^ gluePow B⌉₊ := by
    unfold Host.tileTarget
    rw [(glue_pow hu hB).2.1]
  rw [e] at hk'
  have hN₀ : 1 ≤ ⌈u ^ gluePow B⌉₊ := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hu0 _)
  obtain ⟨t1, t2, -, t4⟩ := Host.tileLen_bounds hN₀ hk' hk4
  have c1 := Nat.le_ceil (u ^ gluePow B)
  have c2 := Nat.ceil_lt_add_one (Real.rpow_nonneg hu0.le (gluePow B))
  refine ⟨c1.trans (by exact_mod_cast t1), ?_, t2⟩
  have : 4 * (Host.tileLen L k : ℝ) < 5 * (⌈u ^ gluePow B⌉₊ : ℝ) := by exact_mod_cast t4
  linarith

/-- Two coordinates of one tile of an axis differ by at most the side of a tile,
§25.2 [sub:common-path-2]. -/
private theorem glueLists_axis {L k : ℕ} [NeZero L] (hk : 1 ≤ k) {t s : ZMod L}
    (h : Host.tileOf L k t = Host.tileOf L k s) :
    Anderson2D.cyclicDist t s ≤ Host.tileLen L k := by
  obtain ⟨-, t1, t2⟩ := Host.tileOf_spec hk t
  obtain ⟨-, s1, s2⟩ := Host.tileOf_spec hk s
  rw [h] at t1 t2
  have step := (Host.tileStart_step (L := L) hk (Host.tileOf L k s : ℤ)).1
  unfold Anderson2D.cyclicDist
  rcases le_total s.val t.val with hle | hle
  · refine (min_le_left _ _).trans ?_
    rw [ZMod.val_sub hle]
    omega
  · refine (min_le_right _ _).trans ?_
    rw [ZMod.val_sub hle]
    omega

/-- Every list on the lattice of the construction lies within a quarter tile of one tile, §25.3
[sub:common-path-3]: its diameter is `O(u/h')` and a tile has side at least `u^{b₀}`. -/
theorem lists_near (B cs Cs : ℝ) (hB : 0 < B) (hCs : 0 < Cs) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (u h : ℝ) (L k : ℕ) [NeZero L], u₀ ≤ u → u ^ (-(2 * B)) / 2 ≤ h → k = glueCount u B L →
    4 ≤ k → ∀ (q : ℕ) (S : Matrix (Site L) (Fin q) ℝ), 1 ≤ q → PrimaryList h u cs Cs S →
      ∃ a : Tl k, ∀ x j, S x j ≠ 0 → Host.NearTile L k (ix a) (Host.tileLen L k / 4) x := by
  refine ⟨8 * Cs + 2, by linarith, ?_⟩
  intro u h L k _ hu hh hk hk4 q S hq hS
  obtain ⟨-, -, z, hz, hsep⟩ := hS
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hk1 : 1 ≤ k := by omega
  have t1 := (Host.tileOf_spec (L := L) (k := k) hk1 (z ⟨0, hq⟩).1).1
  have t2 := (Host.tileOf_spec (L := L) (k := k) hk1 (z ⟨0, hq⟩).2).1
  refine ⟨(⟨_, t1⟩, ⟨_, t2⟩), fun x j hx => ⟨z ⟨0, hq⟩, rfl, rfl, ?_⟩⟩
  have hN := (glueLists_tile hu1 hB.le hk hk4).1
  have ha0 : 0 < u ^ (2 * B) := Real.rpow_pos_of_pos hu0 _
  have hh0 : 0 < h := lt_of_lt_of_le (half_pos (Real.rpow_pos_of_pos hu0 _)) hh
  have tri : (Anderson2D.torusDist x (z ⟨0, hq⟩) : ℝ) ≤
      Anderson2D.torusDist x (z j) + Anderson2D.torusDist (z j) (z ⟨0, hq⟩) := by
    exact_mod_cast Return.transferSquares_torusDist_triangle x (z j) (z ⟨0, hq⟩)
  have d1 := hz x j hx
  have d2 := (hsep j ⟨0, hq⟩).2
  have hD : h * (Anderson2D.torusDist x (z ⟨0, hq⟩) : ℝ) ≤ 1 / 8 + Cs * u := by
    have := mul_le_mul_of_nonneg_left tri hh0.le
    linarith
  have hmesh : 1 ≤ 2 * u ^ (2 * B) * h := by
    have b1 : (u ^ (2 * B))⁻¹ / 2 ≤ h := by rwa [← Real.rpow_neg hu0.le]
    have b2 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 2 * u ^ (2 * B) by positivity)
    have b3 : 2 * u ^ (2 * B) * ((u ^ (2 * B))⁻¹ / 2) = 1 := by field_simp
    rwa [b3] at b2
  have hbig : (Anderson2D.torusDist x (z ⟨0, hq⟩) : ℝ) * 4 ≤ u ^ gluePow B := by
    have a1 : (Anderson2D.torusDist x (z ⟨0, hq⟩) : ℝ) ≤ 2 * u ^ (2 * B) * (1 / 8 + Cs * u) := by
      have c1 := le_mul_of_one_le_left
        (Nat.cast_nonneg (α := ℝ) (Anderson2D.torusDist x (z ⟨0, hq⟩))) hmesh
      rw [mul_assoc] at c1
      exact c1.trans (mul_le_mul_of_nonneg_left hD (by positivity))
    have a2 : 1 + 8 * Cs * u ≤ u * u := by
      have c1 : 8 * Cs + 1 ≤ u := by linarith
      have c2 := mul_le_mul_of_nonneg_right c1 hu0.le
      linarith
    have a3 : u ^ (2 * B) * (u * u) ≤ u ^ gluePow B := by
      rw [← sq, ← Real.rpow_natCast u 2, ← Real.rpow_add hu0]
      refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
      unfold gluePow
      norm_num
      linarith
    have a4 := mul_le_mul_of_nonneg_left a2 ha0.le
    linarith
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  exact_mod_cast hbig.trans hN

/-- The lists tested on one primary square satisfy the premises of Proposition 19 [pr:warm] and of
§19 [sec:primary]: the lists assigned to the tile `a` number at most `exp(C_ℓk₁ log u)` for every
length `k₁`. -/
theorem lists_primary (B cs Cs CL Cl : ℝ) (hB : 1 ≤ B) (hcs : 0 < cs) (hCs : 0 < Cs) (hCL : 0 < CL)
    (hCl : 0 ≤ Cl) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (l l' k np : ℕ) [NeZero l] [NeZero l'] [NeZero np]
    (u h h' η : ℝ) (a₀ : ZMod l → ZMod l'), u₀ ≤ u → 0 < h → LiftMap h h' η a₀ →
    Function.Surjective a₀ → η ≤ 8 * u ^ (-B) → u ^ (-(2 * B)) / 2 ≤ h' → h' ≤ 1 →
    k = glueCount u B l' → 4 ≤ k → np = 6 * Host.tileLen l' k →
    ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ) (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ),
    ListFam h u B cs Cs CL Cl kk S → ∀ tl : ι → Tl k,
    (∀ i x j, pushList a₀ (S i) x j ≠ 0 →
      Host.NearTile l' k (ix (tl i)) (Host.tileLen l' k / 4) x) → ∀ a : Tl k,
      (∀ i : {i // tl i = a}, 1 ≤ kk i.1 ∧ (kk i.1 : ℝ) ≤ CL * u * glueBase u ^ (-(0.04 : ℝ)) ∧
        PrimaryList h' u (cs / 2) (Cs + 1) (primList l' k np a (pushList a₀ (S i.1)))) ∧
      ∀ q : ℕ, (Nat.card {i : {i // tl i = a} // kk i.1 = q} : ℝ) ≤
        Real.exp (Cl * q * Real.log u) := by
  obtain ⟨u₁, hu₁, hpush⟩ := lists_push B cs Cs hB hcs hCs
  refine ⟨max u₁ 320, hu₁.trans (le_max_left _ _), ?_⟩
  intro l l' k np _ _ _ u h h' η a₀ hu hh ha _ hη hh' hh'1 hk hk4 hnp ι _ kk S hF tl htl a
  have huU : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu320 : 320 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hh'0 : 0 < h' := lt_of_lt_of_le (half_pos (Real.rpow_pos_of_pos hu0 _)) hh'
  obtain ⟨hN, hN5, hkN⟩ := glueLists_tile hu1 (zero_le_one.trans hB) hk hk4
  have hb : 2 * B + 1 ≤ gluePow B := by
    unfold gluePow
    norm_num
    linarith
  have hX : u ≤ u ^ gluePow B := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hu1 (show (1 : ℝ) ≤ gluePow B by linarith)
  have hN2 : 2 ≤ Host.tileLen l' k := by
    have : (2 : ℝ) ≤ Host.tileLen l' k := by linarith
    exact_mod_cast this
  have h2k : 2 * k ≤ l' := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ hN2).trans hkN
  have hside : 1 ≤ h' * ((Host.tileLen l' k : ℝ) / 8) := by
    have a1 : u ≤ u ^ (-(2 * B)) * u ^ gluePow B := by
      rw [← Real.rpow_add hu0]
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hu1 (show (1 : ℝ) ≤ -(2 * B) + gluePow B by linarith)
    have a2 := mul_le_mul hh' hN (Real.rpow_nonneg hu0.le _) hh'0.le
    linarith
  refine ⟨fun i => ?_, fun q => ?_⟩
  · refine ⟨(hF.len i.val).left, (hF.len i.val).right, ?_⟩
    have hcol := hpush l l' u h h' η a₀ huU hh hh'0 ha hη _ _ (hF.cols i.val)
    refine primList_spec hk4 h2k hnp a hcol (fun x j hx => ?_) ⟨hh'0, hside⟩
    have := htl i.val x j hx
    rwa [i.property] at this
  · rcases isEmpty_or_nonempty {i : {i // tl i = a} // kk i.val = q} with hE | ⟨⟨i₀, -⟩⟩
    · rw [Nat.card_of_isEmpty, Nat.cast_zero]
      exact (Real.exp_pos _).le
    have col : ∀ i : ι, ∃ x j, S i x j ≠ 0 := by
      intro i
      obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ x, S i x ⟨0, (hF.len i).1⟩ ≠ 0 by rw [(hF.cols i).2.1]; norm_num)
      exact ⟨x, _, hx⟩
    choose x j hxj using col
    have near : ∀ i, tl i = a →
        Host.NearTile l' k (ix a) (Host.tileLen l' k / 4) (fibreSite a₀ (x i)) := by
      intro i hi
      rw [← hi]
      refine htl i _ (j i) fun h0 => hxj i (le_antisymm ?_ ((hF.cols i).1 _ _))
      rw [← h0]
      simp only [pushList, Matrix.of_apply]
      exact Finset.single_le_sum (f := fun y => S i y (j i)) (fun y _ => (hF.cols i).1 y (j i))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    have dist : ∀ i, tl i = a → h * (torusDist (x i) (x i₀.val) : ℝ) ≤ u ^ (gluePow B + 1) := by
      intro i hi
      obtain ⟨y, y1, y2, yd⟩ := near i hi
      obtain ⟨y', y1', y2', yd'⟩ := near i₀.val i₀.property
      have diam : Anderson2D.torusDist y y' ≤ Host.tileLen l' k :=
        max_le (glueLists_axis (by omega) (y1.trans y1'.symm))
          (glueLists_axis (by omega) (y2.trans y2'.symm))
      have t1 := Return.transferSquares_torusDist_triangle (fibreSite a₀ (x i)) y
        (fibreSite a₀ (x i₀.val))
      have t2 := Return.transferSquares_torusDist_triangle y y' (fibreSite a₀ (x i₀.val))
      rw [Return.transferSquares_torusDist_comm y' (fibreSite a₀ (x i₀.val))] at t2
      have tot : Anderson2D.torusDist (fibreSite a₀ (x i)) (fibreSite a₀ (x i₀.val)) ≤
          2 * Host.tileLen l' k := by omega
      have totR : (Anderson2D.torusDist (fibreSite a₀ (x i)) (fibreSite a₀ (x i₀.val)) : ℝ) ≤
          2 * (Host.tileLen l' k : ℝ) := by exact_mod_cast tot
      have d1 : h' * (Anderson2D.torusDist (fibreSite a₀ (x i)) (fibreSite a₀ (x i₀.val)) : ℝ) ≤
          2 * (Host.tileLen l' k : ℝ) :=
        (mul_le_of_le_one_left (Nat.cast_nonneg _) hh'1).trans totR
      have d2 : h * (torusDist (x i) (x i₀.val) : ℝ) ≤
          h' * (Anderson2D.torusDist (fibreSite a₀ (x i)) (fibreSite a₀ (x i₀.val)) : ℝ) + η := by
        have := (abs_le.1 (ha.dist (x i) (x i₀.val))).1
        rw [glueLists_dist (fibreSite a₀ (x i)) (fibreSite a₀ (x i₀.val))] at this
        linarith
      have hη1 : η ≤ 1 := by
        have a1 : u ^ (-B) ≤ u ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
        rw [Real.rpow_neg_one] at a1
        have a2 : u⁻¹ ≤ 320⁻¹ := inv_anti₀ (by norm_num) hu320
        linarith
      rw [Real.rpow_add_one hu0.ne']
      have a3 := mul_le_mul_of_nonneg_left hu320 (Real.rpow_nonneg hu0.le (gluePow B))
      linarith
    refine le_trans ?_ (hF.count (x i₀.val) q)
    refine Nat.cast_le.2 (Nat.card_le_card_of_injective
      (fun i => ⟨i.val.val, i.property, x i.val.val, j i.val.val, hxj _, dist _ i.val.property⟩)
      fun i i' e => ?_)
    have e' := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext e')

end AndersonEdge
