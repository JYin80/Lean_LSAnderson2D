module

public import AndersonEdge.Incoming.Block
public import AndersonEdge.Incoming.Scales
public import AndersonEdge.Restart.Decay

/-!
# The comparison of the two tori at a positive height

§53.3: at the height `a = h²e^{−3T/4}` the compression on the reference torus and
the one on the periodic copy of a block agree near the central tile.
-/

@[expose] public section

open Anderson2D Anderson2D.Transmission

noncomputable section

namespace AndersonEdge.Incoming

/-! ### The two resolvents -/

/-- The difference of the inverses of two invertible matrices, one on a set of sites `α` and one on
a set `β` included in `α` by `ι`, which agree on the columns of the sites of `S`: only the pairs
of sites that `S` separates contribute. -/
private theorem compare_resolvent {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : IsUnit A.det) (hB : IsUnit B.det)
    {ι : β → α} (hι : Function.Injective ι) {S : Finset β}
    (h1 : ∀ z ∈ S, ∀ z₁, A (ι z₁) (ι z) = B z₁ z)
    (h2 : ∀ z ∈ S, ∀ w, w ∉ Set.range ι → A w (ι z) = 0) {x y : β} (hx : x ∈ S) (hy : y ∈ S) :
    A⁻¹ (ι x) (ι y) - B⁻¹ x y =
      ∑ z₁, ∑ z, A⁻¹ (ι x) (ι z₁) *
        (((if z₁ ∈ S then (1 : ℂ) else 0) - (if z ∈ S then 1 else 0)) * B z₁ z) * B⁻¹ z y := by
  have e1 : ∑ z₁, ∑ z, A⁻¹ (ι x) (ι z₁) * ((if z₁ ∈ S then (1 : ℂ) else 0) * B z₁ z) * B⁻¹ z y =
      A⁻¹ (ι x) (ι y) := by
    have h : ∀ z₁, ∑ z, A⁻¹ (ι x) (ι z₁) * ((if z₁ ∈ S then (1 : ℂ) else 0) * B z₁ z) * B⁻¹ z y =
        A⁻¹ (ι x) (ι z₁) * (if z₁ ∈ S then 1 else 0) * (B * B⁻¹) z₁ y := fun z₁ => by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    simp only [h, Matrix.mul_nonsing_inv B hB, Matrix.one_apply]
    simp [hy]
  have e2 : ∑ z₁, ∑ z, A⁻¹ (ι x) (ι z₁) * ((if z ∈ S then (1 : ℂ) else 0) * B z₁ z) * B⁻¹ z y =
      B⁻¹ x y := by
    rw [Finset.sum_comm]
    have h : ∀ z, ∑ z₁, A⁻¹ (ι x) (ι z₁) * ((if z ∈ S then (1 : ℂ) else 0) * B z₁ z) * B⁻¹ z y =
        (if x = z then 1 else 0) * B⁻¹ z y := fun z => by
      by_cases hz : z ∈ S
      · have h3 : ∑ z₁, A⁻¹ (ι x) (ι z₁) * B z₁ z = (A⁻¹ * A) (ι x) (ι z) := by
          rw [Matrix.mul_apply]
          refine Fintype.sum_of_injective ι hι _ _ (fun w hw => ?_) fun z₁ => ?_
          · rw [h2 z hz w hw, mul_zero]
          · rw [h1 z hz z₁]
        rw [Matrix.nonsing_inv_mul A hA, Matrix.one_apply] at h3
        simp only [hz, ite_true, one_mul]
        rw [← Finset.sum_mul, h3]
        simp only [hι.eq_iff]
      · have hxz : x ≠ z := fun h => hz (h ▸ hx)
        simp [hz, hxz]
    simp only [h]
    simp
  rw [← e1, ← e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

/-! ### The torus Hamiltonian -/

/-- The entries of `Ĥ − E − iD − iξ` for the torus Hamiltonian with the potential `V`. -/
private theorem compare_entry {L : ℕ} [NeZero L] (V D : Site L → ℝ) (E ξ : ℝ) (i j : Site L) :
    scatArg (Anderson2D.Sampling.torusHam L V) D E ξ i j = Anderson2D.hopping L i j +
      if i = j then (V i : ℂ) - E - Complex.I * D i - Complex.I * ξ else 0 := by
  have hre : ((Anderson2D.hopping L i j).re : ℂ) = Anderson2D.hopping L i j := by
    simp only [Anderson2D.hopping, Matrix.of_apply, Complex.add_re, apply_ite Complex.re,
      Complex.one_re, Complex.zero_re, Complex.ofReal_add, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero]
  simp only [scatArg, Anderson2D.Sampling.torusHam, Matrix.sub_apply, Matrix.map_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
    Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_zero, hre, smul_eq_mul]
  split_ifs with h
  · subst h
    ring
  · simp

/-- The entries of the compression at a height `ξ` in terms of the inverse of `Ĥ − E − iD − iξ`. -/
private theorem compare_scat {L : ℕ} [NeZero L] (H : Matrix (Site L) (Site L) ℝ) (D : Site L → ℝ)
    (E ξ : ℝ) (x y : Site L) :
    scatMatrix H D E ξ x y = (if x = y then 1 else 0) +
      2 * Complex.I * (Real.sqrt (D x) * (scatArg H D E ξ)⁻¹ x y * Real.sqrt (D y)) := by
  simp only [scatMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, scatResolvent_eq, smul_eq_mul]

/-- The four steps of the torus have total weight at most four. -/
private theorem compare_hop_sum {L : ℕ} [NeZero L] (i : Site L) :
    ∑ j, ‖Anderson2D.hopping L i j‖ ≤ 4 := by
  have h : ∀ w : Site L, ∑ j : Site L, ‖(if j = w then (1 : ℂ) else 0)‖ = 1 := fun w => by
    simp [apply_ite (fun z : ℂ => ‖z‖)]
  calc ∑ j, ‖Anderson2D.hopping L i j‖
      ≤ ∑ j, (‖(if j = i + (1, 0) then (1 : ℂ) else 0)‖ +
          ‖(if j = i - (1, 0) then (1 : ℂ) else 0)‖ +
          ‖(if j = i + (0, 1) then (1 : ℂ) else 0)‖ +
          ‖(if j = i - (0, 1) then (1 : ℂ) else 0)‖) := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [Anderson2D.hopping, Matrix.of_apply]
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ = 4 := by
        simp only [Finset.sum_add_distrib, h]
        norm_num

/-- A nonzero entry of the hopping matrix joins neighbouring sites. -/
private theorem compare_hop_ne {L : ℕ} [NeZero L] {i j : Site L}
    (h : Anderson2D.hopping L i j ≠ 0) :
    j = i + (1, 0) ∨ j = i - (1, 0) ∨ j = i + (0, 1) ∨ j = i - (0, 1) := by
  by_contra hc
  push Not at hc
  exact h (by simp [Anderson2D.hopping, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2])

/-- At a site `z` of the smaller torus whose four steps `ι` carries to the steps of the larger one,
the neighbours of `ι z` are the images of the neighbours of `z`. -/
private theorem compare_hop {L N : ℕ} [NeZero L] [NeZero N] {ι : Site L → Site N}
    (hι : Function.Injective ι) {z : Site L}
    (h1 : ι (z + (1, 0)) = ι z + (1, 0)) (h2 : ι (z - (1, 0)) = ι z - (1, 0))
    (h3 : ι (z + (0, 1)) = ι z + (0, 1)) (h4 : ι (z - (0, 1)) = ι z - (0, 1)) :
    (∀ z₁, Anderson2D.hopping N (ι z₁) (ι z) = Anderson2D.hopping L z₁ z) ∧
      ∀ w, w ∉ Set.range ι → Anderson2D.hopping N w (ι z) = 0 := by
  have k1 : ∀ w, ι z = w + (1, 0) ↔ w = ι (z - (1, 0)) := fun w => by
    rw [h2, eq_sub_iff_add_eq, eq_comm]
  have k2 : ∀ w, ι z = w - (1, 0) ↔ w = ι (z + (1, 0)) := fun w => by
    rw [h1, eq_sub_iff_add_eq, eq_comm]
  have k3 : ∀ w, ι z = w + (0, 1) ↔ w = ι (z - (0, 1)) := fun w => by
    rw [h4, eq_sub_iff_add_eq, eq_comm]
  have k4 : ∀ w, ι z = w - (0, 1) ↔ w = ι (z + (0, 1)) := fun w => by
    rw [h3, eq_sub_iff_add_eq, eq_comm]
  refine ⟨fun z₁ => ?_, fun w hw => ?_⟩
  · have j1 : z₁ = z - (1, 0) ↔ z = z₁ + (1, 0) := by rw [eq_sub_iff_add_eq, eq_comm]
    have j2 : z₁ = z + (1, 0) ↔ z = z₁ - (1, 0) := by rw [eq_sub_iff_add_eq, eq_comm]
    have j3 : z₁ = z - (0, 1) ↔ z = z₁ + (0, 1) := by rw [eq_sub_iff_add_eq, eq_comm]
    have j4 : z₁ = z + (0, 1) ↔ z = z₁ - (0, 1) := by rw [eq_sub_iff_add_eq, eq_comm]
    simp only [Anderson2D.hopping, Matrix.of_apply, k1, k2, k3, k4, hι.eq_iff, j1, j2, j3, j4]
  · have hw' : ∀ z', w ≠ ι z' := fun z' h => hw ⟨z', h.symm⟩
    simp only [Anderson2D.hopping, Matrix.of_apply, k1, k2, k3, k4, hw', ite_false, add_zero]

/-! ### The block map on the sites -/

/-- A step that stays in `[0, L)` does not cross the seam of the cycle of length `L`. -/
private theorem compare_step {L : ℕ} [NeZero L] (u : ZMod L) {δ : ℤ} {v : ℕ}
    (h : (v : ℤ) = u.val + δ) (hv : v < L) : (u + (δ : ZMod L)).val = v := by
  have h2 := congrArg (fun n : ℤ => (n : ZMod L)) h
  simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
  rw [← h2, ZMod.val_natCast_of_lt hv]

/-- A map `z ↦ A + z`, with the coordinates of `z` read in `[0, L)`, commutes with the four steps at
a site off the boundary of the square of side `L`. -/
private theorem compare_inner {L N : ℕ} [NeZero L] {ι : Site L → Site N} {A : Site N}
    (hι : ∀ z, ι z = (A.1 + (z.1.val : ZMod N), A.2 + (z.2.val : ZMod N))) {z : Site L}
    (h1 : 1 ≤ z.1.val) (h1' : z.1.val + 1 < L) (h2 : 1 ≤ z.2.val) (h2' : z.2.val + 1 < L) :
    ι (z + (1, 0)) = ι z + (1, 0) ∧ ι (z - (1, 0)) = ι z - (1, 0) ∧
      ι (z + (0, 1)) = ι z + (0, 1) ∧ ι (z - (0, 1)) = ι z - (0, 1) := by
  have hz1 := ZMod.val_lt z.1
  have hz2 := ZMod.val_lt z.2
  have key : ∀ (B : ZMod N) (u : ZMod L) (δ : ℤ) (v : ℕ), (v : ℤ) = u.val + δ → v < L →
      B + ((u + (δ : ZMod L)).val : ZMod N) = B + (u.val : ZMod N) + (δ : ZMod N) := by
    intro B u δ v h hv
    have h3 := congrArg (fun n : ℤ => (n : ZMod N)) h
    simp only [Int.cast_add, Int.cast_natCast] at h3
    rw [compare_step u h hv, h3, add_assoc]
  have move : ∀ (δ₁ δ₂ : ℤ) (v₁ v₂ : ℕ), (v₁ : ℤ) = z.1.val + δ₁ → (v₂ : ℤ) = z.2.val + δ₂ →
      v₁ < L → v₂ < L →
      ι (z + ((δ₁ : ZMod L), (δ₂ : ZMod L))) = ι z + ((δ₁ : ZMod N), (δ₂ : ZMod N)) := by
    intro δ₁ δ₂ v₁ v₂ e₁ e₂ hv₁ hv₂
    rw [hι, hι]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      exact key _ _ _ _ e₁ hv₁
    · simp only [Prod.snd_add]
      exact key _ _ _ _ e₂ hv₂
  have a := move 1 0 (z.1.val + 1) z.2.val (by omega) (by omega) h1' hz2
  have b := move (-1) 0 (z.1.val - 1) z.2.val (by omega) (by omega) (by omega) hz2
  have c := move 0 1 z.1.val (z.2.val + 1) (by omega) (by omega) hz1 h2'
  have d := move 0 (-1) z.1.val (z.2.val - 1) (by omega) (by omega) hz1 (by omega)
  simp only [Int.cast_one, Int.cast_zero, Int.cast_neg] at a b c d
  refine ⟨a, ?_, c, ?_⟩
  · rw [sub_eq_add_neg, sub_eq_add_neg, Prod.neg_mk, Prod.neg_mk, neg_zero, neg_zero]
    exact b
  · rw [sub_eq_add_neg, sub_eq_add_neg, Prod.neg_mk, Prod.neg_mk, neg_zero, neg_zero]
    exact d

/-- One coordinate of `blockSite`: the position in the tile is kept and the column of tiles is moved
by `c − ⌊a/2⌋`. -/
private theorem compare_coord {P m a : ℕ} [NeZero P] [NeZero m] [NeZero a] (ha : a ≤ m) (c : ZMod m)
    (u : ZMod (P * a * 1)) (v : ZMod (P * m * 1))
    (hv : v = ((P * c.val : ℕ) : ZMod (P * m * 1)) - ((P * (a / 2) : ℕ) : ZMod (P * m * 1)) +
      (u.val : ZMod (P * m * 1))) :
    v.val % (P * 1) = u.val % (P * 1) ∧
      ((v.val / (P * 1) : ℕ) : ZMod m) =
        c + ((u.val / (P * 1) : ℕ) : ZMod m) - ((a / 2 : ℕ) : ZMod m) := by
  have hP := Nat.pos_of_neZero P
  have hm := Nat.pos_of_neZero m
  have ha2 : a / 2 ≤ m := (Nat.div_le_self a 2).trans ha
  obtain ⟨k, hk⟩ : ∃ k, k = (c.val + m - a / 2 + u.val / P) % m := ⟨_, rfl⟩
  have hkm : k < m := hk ▸ Nat.mod_lt _ hm
  have hr : u.val % P < P := Nat.mod_lt _ hP
  have hlt : P * k + u.val % P < P * m * 1 := by
    have h1 : P * (k + 1) ≤ P * m := Nat.mul_le_mul_left P hkm
    rw [Nat.mul_add, mul_one] at h1
    omega
  have hnat : P * k + u.val % P + P * (a / 2) + P * m * ((c.val + m - a / 2 + u.val / P) / m) =
      P * c.val + u.val + P * m := by
    have h1 : k + m * ((c.val + m - a / 2 + u.val / P) / m) = c.val + m - a / 2 + u.val / P := by
      rw [hk]
      exact Nat.mod_add_div _ _
    have h2 : k + m * ((c.val + m - a / 2 + u.val / P) / m) + a / 2 =
        c.val + m + u.val / P := by omega
    have h3 := congrArg (fun n => P * n) h2
    simp only [Nat.mul_add] at h3
    have h4 := Nat.div_add_mod u.val P
    have h5 : P * m * ((c.val + m - a / 2 + u.val / P) / m) =
        P * (m * ((c.val + m - a / 2 + u.val / P) / m)) := mul_assoc _ _ _
    omega
  have h0 : ((P * m : ℕ) : ZMod (P * m * 1)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, mul_one]
  have hcast := congrArg (Nat.cast : ℕ → ZMod (P * m * 1)) hnat
  rw [Nat.cast_add, Nat.cast_mul (P * m), h0, zero_mul, add_zero,
    Nat.cast_add (P * c.val + u.val), h0, add_zero,
    Nat.cast_add (P * k + u.val % P), Nat.cast_add (P * c.val)] at hcast
  have hv' : v = ((P * k + u.val % P : ℕ) : ZMod (P * m * 1)) := by
    rw [hv]
    linear_combination -hcast
  have hval : v.val = P * k + u.val % P := by rw [hv', ZMod.val_natCast_of_lt hlt]
  refine ⟨?_, ?_⟩
  · rw [hval, mul_one P, Nat.mul_add_mod, Nat.mod_mod]
  · rw [hval, mul_one P, Nat.mul_add_div hP, Nat.div_eq_of_lt hr, add_zero, hk, ZMod.natCast_mod,
      Nat.cast_add, Nat.cast_sub (by omega : a / 2 ≤ c.val + m), Nat.cast_add, ZMod.natCast_self,
      add_zero, ZMod.natCast_zmod_val]
    ring

/-- A block of `a × a` tiles, `a ≤ m`, keeps the tiles and the positions in the tiles. -/
private theorem compare_tile {P m a : ℕ} [NeZero P] [NeZero m] [NeZero a] (ha : a ≤ m) (c : Site m)
    (z : Site (P * a * 1)) :
    tileOf P 1 m (blockSite P m a c z) = blockTile m a c (tileOf P 1 a z) ∧
      tilePos P 1 m (blockSite P m a c z) = tilePos P 1 a z := by
  have e : ∀ (d : ZMod m) (u : ZMod (P * a * 1)),
      (((P * d.val + u.val : ℕ) : ZMod (P * m * 1)) - ((P * (a / 2) : ℕ) : ZMod (P * m * 1))) =
        ((P * d.val : ℕ) : ZMod (P * m * 1)) - ((P * (a / 2) : ℕ) : ZMod (P * m * 1)) +
          (u.val : ZMod (P * m * 1)) := fun d u => by
    rw [Nat.cast_add]
    ring
  have h1 := compare_coord ha c.1 z.1 _ (e c.1 z.1)
  have h2 := compare_coord ha c.2 z.2 _ (e c.2 z.2)
  have hq : ∀ u : ZMod (P * a * 1), (((u.val / (P * 1) : ℕ) : ZMod a)).val = u.val / (P * 1) :=
    fun u => ZMod.val_natCast_of_lt
      (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt u) (by ring)))
  refine ⟨Prod.ext ?_ ?_, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
  · simp only [tileOf, blockTile, blockSite, hq]
    exact h1.2
  · simp only [tileOf, blockTile, blockSite, hq]
    exact h2.2
  · simp only [tilePos, blockSite, Fin.val_ofNat]
    exact h1.1
  · simp only [tilePos, blockSite, Fin.val_ofNat]
    exact h2.1

/-! ### Distances -/

/-- The two definitions of the torus distance agree. -/
private theorem compare_dist {L : ℕ} (x y : Site L) :
    AndersonEdge.torusDist x y = Anderson2D.torusDist x y := by
  simp only [AndersonEdge.torusDist, Anderson2D.torusDist, AndersonEdge.cyclicDist,
    Anderson2D.cyclicDist]

/-- Two points of a cycle of length `N` whose coordinates differ by at least `δ`, and by at most
`N − δ`, are at distance at least `δ`. -/
private theorem compare_cyc {N a b δ : ℕ} [NeZero N] (ha : a < N) (hab : b + δ ≤ a)
    (hN : a - b + δ ≤ N) :
    δ ≤ Anderson2D.cyclicDist (a : ZMod N) b ∧ δ ≤ Anderson2D.cyclicDist (b : ZMod N) a := by
  rcases Nat.eq_zero_or_pos δ with h0 | h0
  · simp [h0]
  have h1 : (a : ZMod N) - b = ((a - b : ℕ) : ZMod N) := by rw [Nat.cast_sub (by omega)]
  have h2 : ((a : ZMod N) - b).val = a - b := by rw [h1, ZMod.val_natCast_of_lt (by omega)]
  have h3 : ((b : ZMod N) - a).val = N - (a - b) := by
    have h4 : (a : ZMod N) - b ≠ 0 := fun h => by
      rw [h, ZMod.val_zero] at h2
      omega
    rw [← neg_sub, ZMod.neg_val, ite_eq_right h4, h2]
  unfold Anderson2D.cyclicDist
  rw [h2, h3]
  exact ⟨le_min (by omega) (by omega), le_min (by omega) (by omega)⟩

/-- A point of the central tile of a block of side `L` and a point next to the boundary of the
middle half are at distance at least `L/8` in every larger cycle. -/
private theorem compare_far {N : ℕ} [NeZero N] (A : ZMod N) {L P u v : ℕ} (hLN : L ≤ N) (hu : u < L)
    (hv : v < L) (h1 : L ≤ 2 * u + P) (h2 : 2 * u ≤ L + 2 * P)
    (hb : 4 * v ≤ L + 4 ∨ 3 * L ≤ 4 * v + 4) (hL : 8 * P + 16 ≤ L) :
    L / 8 ≤ Anderson2D.cyclicDist (A + (u : ZMod N)) (A + (v : ZMod N)) := by
  have e : Anderson2D.cyclicDist (A + (u : ZMod N)) (A + v) =
      Anderson2D.cyclicDist (u : ZMod N) v := by
    unfold Anderson2D.cyclicDist
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  rw [e]
  rcases hb with hb | hb
  · exact (compare_cyc (a := u) (b := v) (by omega) (by omega) (by omega)).1
  · exact (compare_cyc (a := v) (b := u) (by omega) (by omega) (by omega)).2

/-- A displacement by at most the distance to the ends of the cycle does not cross the seam. -/
private theorem compare_near {L : ℕ} [NeZero L] {x y : ZMod L}
    (h : Anderson2D.cyclicDist x y ≤ x.val) (h' : x.val + Anderson2D.cyclicDist x y < L) :
    y.val ≤ x.val + Anderson2D.cyclicDist x y ∧ x.val ≤ y.val + Anderson2D.cyclicDist x y := by
  unfold Anderson2D.cyclicDist at h h' ⊢
  rcases le_total (x - y).val (y - x).val with hm | hm
  · rw [min_eq_left hm] at h h' ⊢
    have e := ZMod.val_sub (a := x) (b := x - y) h
    rw [sub_sub_cancel] at e
    omega
  · rw [min_eq_right hm] at h h' ⊢
    have e := ZMod.val_add_of_lt (a := x) (b := y - x) h'
    rw [add_sub_cancel] at e
    omega

/-! ### The decay and the absorbers on one torus -/

/-- (22.7) [eq:G40] at the height `h²e^{−i}`: if `i` is a large multiple of `1 + log u`, the matrix
`Ĥ − E − iD − ih²e^{−i}` is invertible and its inverse decays. -/
private theorem compare_decay : ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ (L : ℕ) [NeZero L] (u h E i : ℝ)
    (V D : Site L → ℝ), RestartScale L u h E → C₂ * (1 + Real.log u) ≤ i →
    PotForm (u ^ (3 : ℝ) * h ^ 2) V → (∀ x, 0 ≤ D x) →
    IsUnit (scatArg (Anderson2D.Sampling.torusHam L V) D E (h ^ 2 * Real.exp (-i))).det ∧
      ∀ x y, ‖(scatArg (Anderson2D.Sampling.torusHam L V) D E (h ^ 2 * Real.exp (-i)))⁻¹ x y‖ ≤
        Real.exp (2 * i) *
          Real.exp (-(Real.exp (-(2 * i)) * (h * Anderson2D.torusDist x y))) := by
  obtain ⟨C₂, hC₂, H⟩ := restart_decay_late 3 (by norm_num)
  obtain ⟨Cn, -, H'⟩ := restart_decay_native
  refine ⟨C₂, hC₂, fun L _ u h E i V D hs hi hV hD => ?_⟩
  have hu1 : 1 ≤ u := hs.size
  have hu0 : 0 < u := by linarith
  have h0 : 0 < h := hs.mesh.1
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hi0 : 0 ≤ i := le_trans (mul_nonneg (by linarith) (by linarith)) hi
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = h ^ 2 * Real.exp (-i) := ⟨_, rfl⟩
  rw [← hξ]
  have hξ0 : 0 < ξ := hξ ▸ mul_pos (pow_pos h0 2) (Real.exp_pos _)
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ξ / u := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Site L → ℂ, ∀ x, ν x = Complex.I * ((u * (1 + D x / ξ) : ℝ) : ℂ) :=
    ⟨_, fun _ => rfl⟩
  have hβν : ∀ x, (β : ℂ) * ν x = Complex.I * ((D x : ℂ) + (ξ : ℂ)) := fun x => by
    have h1 : β * (u * (1 + D x / ξ)) = D x + ξ := by
      rw [hβ]
      field_simp
      ring
    rw [hν, mul_left_comm, ← Complex.ofReal_mul, h1, Complex.ofReal_add]
  have hpencil : Anderson2D.Flow.fieldPencil (Anderson2D.Flow.respHam V) E β ν =
      scatArg (Anderson2D.Sampling.torusHam L V) D E ξ := by
    ext x y
    rw [compare_entry]
    simp only [Anderson2D.Flow.fieldPencil, Anderson2D.Flow.respHam, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hxy
    · rw [hβν]
      ring
    · ring
  have hK : (1 : ℝ) ≤ u ^ (3 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  have hb1 : h ^ 2 * Real.exp (-i) / u ≤ β := by rw [hβ, hξ]
  have hb2 : β ≤ h ^ 2 := by
    rw [hβ, div_le_iff₀ hu0, hξ]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_one_iff.2 (by linarith)).trans hu1) (sq_nonneg h)
  have hre : ∀ x, |(ν x).re| ≤ Real.exp 0 := fun x => by simp [hν]
  have him : ∀ x, Real.exp (-0) ≤ (ν x).im := fun x => by
    rw [neg_zero, Real.exp_zero, hν, Complex.I_mul_im, Complex.ofReal_re]
    exact one_le_mul_of_one_le_of_one_le hu1
      (le_add_of_nonneg_right (div_nonneg (hD x) hξ0.le))
  have A := (H' L u h E (u ^ (3 : ℝ)) β i 0 V ν hs hK hi0 le_rfl hb1 hb2 hV hre him).1
  have B := H L u h E (u ^ (3 : ℝ)) β i 0 V ν hs hK le_rfl hi le_rfl (by linarith) hb1 hb2 hV
    hre him
  rw [hpencil] at A B
  refine ⟨A, fun x y => ?_⟩
  have hxy := B x y
  rwa [compare_dist] at hxy

/-- The strengths at the centres lie in `[0, 1]` for the tile parameters of §44. -/
private theorem compare_abs (M E η a₀ Bch CΘ C₀ : ℝ) {P m : ℕ} [NeZero P] [NeZero m] {t : Tile P 1}
    (hu : 0 ≤ edgeU M E) (w : Site m → t.Sample) (x : Site (P * m * 1)) :
    0 ≤ atCentres P 1 m (startStr (edgeTile M E η a₀ Bch CΘ C₀) w) x ∧
      atCentres P 1 m (startStr (edgeTile M E η a₀ Bch CΘ C₀) w) x ≤ 1 := by
  have hp : Real.exp (-edgeP M E) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg hu _))
  simp only [atCentres, startStr, edgeTile]
  split_ifs <;> constructor <;> first | exact (Real.exp_pos _).le | exact hp | norm_num

/-- The strength at a site of a torus of tiles depends only on the position of the site in its tile
and on the sample of that tile, not on the number of tiles. -/
private theorem compare_strength (s : TileScale) {P : ℕ} [NeZero P] (t : Tile P 1) :
    ∃ f : Fin (P * 1) × Fin (P * 1) → t.Sample → ℝ, ∀ (n : ℕ) [NeZero n] (w : Site n → t.Sample)
      (x : Site (P * n * 1)),
      atCentres P 1 n (startStr s w) x = f (tilePos P 1 n x) (w (tileOf P 1 n x)) :=
  ⟨fun p v => if p = tileCtr P 1 then
      (if v.1 = 1 then s.p else if v.1 = 2 then s.σ' else 0) else 0,
    fun n _ w x => by simp only [atCentres, startStr]⟩

/-! ### The comparison -/

/-- §53.3: when both potentials satisfy the guard, the entries of the two
compressions at the height `a`, from the central tile up to the distance `R_*`, differ by at most
`e^{−u²}`. The decay (22.7) [eq:G40] at the height `a` has slope `e^{−3T/2}` in the scaled distance,
and the seam of the copy is at scaled distance at least `e^{4T}`. -/
theorem block_compare (Cl : ℝ) : ∃ u₀ : ℝ, ∀ (M E η a₀ Bch CΘ C₀ : ℝ) (P m : ℕ) [NeZero P]
    [NeZero m] (t : Tile P 1), 1 < M → 7 / 2 ≤ E → E ≤ 4 → u₀ ≤ edgeU M E → IsPitch M P →
    Real.log (P * m : ℕ) ≤ Cl * edgeU M E → auxCount M E P ≤ m →
    let s := edgeTile M E η a₀ Bch CΘ C₀
    let a := auxCount M E P
    ∀ (c : Site m) (w : Site m → t.Sample),
      PotForm (edgeU M E ^ (3 : ℝ) * edgeMesh M E ^ 2) (gluePot P 1 m M fun c => (w c).2.2) →
      PotForm (edgeU M E ^ (3 : ℝ) * edgeMesh M E ^ 2)
        (gluePot P 1 a M fun c' => (blockSample m a c w c').2.2) →
      ∀ x y : Site (P * a * 1), tileOf P 1 a x = midTile a →
        (Anderson2D.torusDist x y : ℝ) ≤ shortRad M E →
        ‖heightSites s t m (topHeight M E) w (blockSite P m a c x) (blockSite P m a c y) -
          heightSites s t a (topHeight M E) (blockSample m a c w) x y‖ ≤ regEps (edgeU M E) := by
  obtain ⟨C₂, hC₂, Hd⟩ := compare_decay
  obtain ⟨u₁, hu₁, Hclock⟩ := clock_rows (max (max 1000 (4 * C₂)) |Cl|)
  obtain ⟨u₂, -, Hpitch⟩ := pitch_rows
  obtain ⟨u₃, Haux⟩ := aux_scales 1 one_pos
  refine ⟨max u₁ (max u₂ u₃), fun M E η a₀ Bch CΘ C₀ P m _ _ t hM hE hE4 hu hP hlogN ham => ?_⟩
  intro s a c w hG hG' x y hx hxy
  have : NeZero a := auxCount_neZero M E P
  simp only [max_le_iff] at hu
  have hu1 : 1 ≤ edgeU M E := hu₁.trans hu.1
  have hu0 : 0 < edgeU M E := by linarith
  obtain ⟨cT, cTu, cTlog, cBlog, -⟩ := Hclock _ hu.1
  obtain ⟨-, hPh, h0, h1, hinv, -, hEh, -, -⟩ := Hpitch M E P hM hE hE4 hu.2.1 hP
  obtain ⟨-, -, -, ⟨haux, -⟩, -, -⟩ := Haux M E P hM hE hE4 hu.2.2 hP
  -- the rows of the clock
  have hB1 : (1000 : ℝ) ≤ max (max 1000 (4 * C₂)) |Cl| := (le_max_left _ _).trans (le_max_left _ _)
  have hB2 : 4 * C₂ ≤ max (max 1000 (4 * C₂)) |Cl| := (le_max_right _ _).trans (le_max_left _ _)
  have hB3 : |Cl| ≤ max (max 1000 (4 * C₂)) |Cl| := le_max_right _ _
  have hlog1000 : 1000 ≤ Real.log (edgeU M E) := hB1.trans cBlog
  have hu1000 : 1000 ≤ edgeU M E := by linarith [Real.log_le_sub_one_of_pos hu0]
  have hT1000 : 1000 ≤ upT (edgeU M E) := hB1.trans cT
  have hTu : upT (edgeU M E) ≤ edgeU M E :=
    (le_mul_of_one_le_left (by linarith) (by linarith)).trans cTu
  have hTlog : 3 * Real.log (edgeU M E) ≤ upT (edgeU M E) :=
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans cTlog
  have hC₂T : C₂ * (1 + Real.log (edgeU M E)) ≤ 3 / 4 * upT (edgeU M E) := by
    have h2 : 4 * C₂ * Real.log (edgeU M E) ≤ upT (edgeU M E) :=
      (mul_le_mul_of_nonneg_right hB2 (by linarith)).trans cTlog
    have h3 := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * Real.log (edgeU M E) by linarith)
      (show 0 ≤ C₂ by linarith)
    linarith
  -- the ranges of the two tori
  have hscale : ∀ n : ℕ, P * a * 1 ≤ n → RestartScale n (edgeU M E) (edgeMesh M E) E := by
    intro n hn
    refine ⟨hu1, ⟨h0, h1⟩, ?_, ?_, ⟨hEh, hE4⟩⟩
    · have h2 : (2 : ℝ) ≤ Real.exp (5 * upT (edgeU M E)) := by
        linarith [Real.add_one_le_exp (5 * upT (edgeU M E))]
      refine h2.trans (haux.trans (mul_le_mul_of_nonneg_left ?_ h0.le))
      exact_mod_cast (le_of_eq_of_le (mul_one _).symm hn : P * a ≤ n)
    · have h2 : Real.log (1 / edgeMesh M E) ≤ 7 * edgeU M E := by
        rw [one_div, Real.log_le_iff_le_exp (inv_pos.2 h0)]
        exact hinv
      linarith
  have hLN : P * a * 1 ≤ P * m * 1 := Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left P ham)
  -- the block map
  obtain ⟨A, hι⟩ : ∃ A : Site (P * m * 1), ∀ z : Site (P * a * 1), blockSite P m a c z =
      (A.1 + (z.1.val : ZMod (P * m * 1)), A.2 + (z.2.val : ZMod (P * m * 1))) :=
    ⟨(((P * c.1.val : ℕ) : ZMod (P * m * 1)) - ((P * (a / 2) : ℕ) : ZMod (P * m * 1)),
      ((P * c.2.val : ℕ) : ZMod (P * m * 1)) - ((P * (a / 2) : ℕ) : ZMod (P * m * 1))),
      fun z => by
        refine Prod.ext ?_ ?_ <;> simp only [blockSite, Nat.cast_add] <;> ring⟩
  have hinj : Function.Injective (blockSite P m a c) := by
    intro z z' hzz
    rw [hι, hι] at hzz
    have key : ∀ u v : ZMod (P * a * 1),
        (u.val : ZMod (P * m * 1)) = (v.val : ZMod (P * m * 1)) → u = v := by
      intro u v h
      have h' := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt u) hLN),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt v) hLN)] at h'
      exact ZMod.val_injective _ h'
    exact Prod.ext (key _ _ (add_left_cancel (congrArg Prod.fst hzz)))
      (key _ _ (add_left_cancel (congrArg Prod.snd hzz)))
  -- potentials and absorbers
  obtain ⟨V, hV⟩ : ∃ V, V = gluePot P 1 m M (fun d => (w d).2.2) := ⟨_, rfl⟩
  obtain ⟨V', hV'⟩ : ∃ V', V' = gluePot P 1 a M (fun d => (blockSample m a c w d).2.2) :=
    ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = atCentres P 1 m (startStr s w) := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = atCentres P 1 a (startStr s (blockSample m a c w)) := ⟨_, rfl⟩
  have ham' : a ≤ m := ham
  have hVV : ∀ z, V (blockSite P m a c z) = V' z := fun z => by
    simp only [hV, hV', gluePot, blockSample, (compare_tile ham' c z).1, (compare_tile ham' c z).2]
  obtain ⟨f, hf⟩ := compare_strength s t
  have hDD : ∀ z, D (blockSite P m a c z) = D' z := fun z => by
    simp only [hD, hD', hf, blockSample, (compare_tile ham' c z).1, (compare_tile ham' c z).2]
  have hD01 : ∀ z, 0 ≤ D z ∧ D z ≤ 1 := fun z =>
    hD ▸ compare_abs M E η a₀ Bch CΘ C₀ hu0.le w z
  have hD01' : ∀ z, 0 ≤ D' z ∧ D' z ≤ 1 := fun z =>
    hD' ▸ compare_abs M E η a₀ Bch CΘ C₀ hu0.le (blockSample m a c w) z
  obtain ⟨hA, hF⟩ := Hd (P * m * 1) _ _ E (3 / 4 * upT (edgeU M E)) V D (hscale _ hLN) hC₂T
    (hV ▸ hG) (fun z => (hD01 z).1)
  obtain ⟨hB, hF'⟩ := Hd (P * a * 1) _ _ E (3 / 4 * upT (edgeU M E)) V' D' (hscale _ le_rfl)
    hC₂T (hV' ▸ hG') (fun z => (hD01' z).1)
  have htop : edgeMesh M E ^ 2 * Real.exp (-(3 / 4 * upT (edgeU M E))) = topHeight M E := by
    simp only [topHeight]
  rw [htop] at hA hF hB hF'
  -- the seam of the block is far
  have hR0 : 0 ≤ shortRad M E := mul_nonneg (inv_nonneg.2 h0.le) (Real.exp_pos _).le
  have hlarge : 8 * (shortRad M E + P + 2) ≤ ((P * a : ℕ) : ℝ) := by
    have h2 : 8 * (shortRad M E + P + 2) * edgeMesh M E ≤ Real.exp (5 * upT (edgeU M E)) := by
      have h3 : shortRad M E * edgeMesh M E = Real.exp (upT (edgeU M E) / 4) := by
        unfold shortRad
        field_simp
      have h4 : edgeMesh M E * P ≤ 102 * edgeU M E := by
        refine hPh.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        rw [Real.sqrt_le_left hu0.le]
        exact le_self_pow₀ hu1 two_ne_zero
      have h5 : edgeU M E ≤ Real.exp (upT (edgeU M E)) := by
        calc edgeU M E = Real.exp (Real.log (edgeU M E)) := (Real.exp_log hu0).symm
          _ ≤ Real.exp (upT (edgeU M E)) := Real.exp_le_exp.2 (by linarith)
      have h6 : Real.exp (upT (edgeU M E) / 4) ≤ Real.exp (upT (edgeU M E)) :=
        Real.exp_le_exp.2 (by linarith)
      have h7 : 840 ≤ Real.exp (4 * upT (edgeU M E)) := by
        linarith [Real.add_one_le_exp (4 * upT (edgeU M E))]
      have h8 : Real.exp (5 * upT (edgeU M E)) =
          Real.exp (4 * upT (edgeU M E)) * Real.exp (upT (edgeU M E)) := by
        rw [← Real.exp_add]
        ring_nf
      have h9 : 1 ≤ Real.exp (upT (edgeU M E)) := Real.one_le_exp (by linarith)
      have h10 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (upT (edgeU M E))).le
      have h11 : 8 * (shortRad M E + P + 2) * edgeMesh M E =
          8 * (shortRad M E * edgeMesh M E) + 8 * (edgeMesh M E * P) + 16 * edgeMesh M E := by ring
      rw [h11, h3, h8]
      linarith
    refine le_of_mul_le_mul_right (h2.trans (haux.trans_eq (mul_comm _ _))) h0
  have hL16 : 8 * P + 16 ≤ P * a := by
    have h2 : ((8 * P + 16 : ℕ) : ℝ) ≤ ((P * a : ℕ) : ℝ) := by
      push_cast at hlarge ⊢
      linarith
    exact_mod_cast h2
  -- the central tile and the ball about it
  have hmid : x.1.val / P = a / 2 ∧ x.2.val / P = a / 2 := by
    have hlt : ∀ u : ZMod (P * a * 1), u.val / P < a := fun u =>
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt u) (by ring))
    have ha2 : a / 2 < a := Nat.div_lt_self (Nat.pos_of_neZero a) one_lt_two
    have e1 := congrArg (fun p : Site a => p.1.val) hx
    have e2 := congrArg (fun p : Site a => p.2.val) hx
    simp only [tileOf, midTile, mul_one, ZMod.val_natCast_of_lt (hlt _),
      ZMod.val_natCast_of_lt ha2] at e1 e2
    exact ⟨e1, e2⟩
  have hcen : ∀ u : ZMod (P * a * 1), u.val / P = a / 2 →
      P * a ≤ 2 * u.val + P ∧ 2 * u.val ≤ P * a + 2 * P := by
    intro u hu'
    have h2 := Nat.div_add_mod u.val P
    rw [hu'] at h2
    have h3 := Nat.mod_lt u.val (Nat.pos_of_neZero P)
    have h4 : P * a ≤ P * (2 * (a / 2) + 1) := Nat.mul_le_mul_left P (by omega)
    have h5 : P * (2 * (a / 2)) ≤ P * a := Nat.mul_le_mul_left P (by omega)
    rw [Nat.mul_add, mul_one, Nat.mul_left_comm] at h4
    rw [Nat.mul_left_comm] at h5
    omega
  obtain ⟨S, hS⟩ : ∃ S : Finset (Site (P * a * 1)), ∀ z, z ∈ S ↔
      (P * a * 1 ≤ 4 * z.1.val ∧ 4 * z.1.val ≤ 3 * (P * a * 1)) ∧
        (P * a * 1 ≤ 4 * z.2.val ∧ 4 * z.2.val ≤ 3 * (P * a * 1)) :=
    ⟨Finset.univ.filter (fun z : Site (P * a * 1) =>
      (P * a * 1 ≤ 4 * z.1.val ∧ 4 * z.1.val ≤ 3 * (P * a * 1)) ∧
        (P * a * 1 ≤ 4 * z.2.val ∧ 4 * z.2.val ≤ 3 * (P * a * 1))), fun z => by simp⟩
  have hhalf : ∀ u v : ZMod (P * a * 1), u.val / P = a / 2 →
      (Anderson2D.cyclicDist u v : ℝ) ≤ shortRad M E →
      P * a * 1 ≤ 4 * v.val ∧ 4 * v.val ≤ 3 * (P * a * 1) := by
    intro u v hu' hd
    have h2 : 8 * (Anderson2D.cyclicDist u v + P + 2) ≤ P * a := by
      have h3 : ((8 * (Anderson2D.cyclicDist u v + P + 2) : ℕ) : ℝ) ≤ ((P * a : ℕ) : ℝ) := by
        push_cast at hlarge ⊢
        linarith
      exact_mod_cast h3
    have h4 := hcen u hu'
    have h5 := compare_near (x := u) (y := v) (by omega) (by omega)
    omega
  have hself : ∀ u : ZMod (P * a * 1), (Anderson2D.cyclicDist u u : ℝ) ≤ shortRad M E :=
    fun u => by simpa [Anderson2D.cyclicDist] using hR0
  have hxS : x ∈ S := (hS x).2 ⟨hhalf _ _ hmid.1 (hself _), hhalf _ _ hmid.2 (hself _)⟩
  have hyS : y ∈ S := (hS y).2
    ⟨hhalf _ _ hmid.1 (le_trans (Nat.cast_le.2 (le_max_left _ _)) hxy),
      hhalf _ _ hmid.2 (le_trans (Nat.cast_le.2 (le_max_right _ _)) hxy)⟩
  have hinner : ∀ z ∈ S, 1 ≤ z.1.val ∧ z.1.val + 1 < P * a * 1 ∧ 1 ≤ z.2.val ∧
      z.2.val + 1 < P * a * 1 := fun z hz => by
    have h2 := (hS z).1 hz
    omega
  -- the two resolvents
  have hagree : ∀ z ∈ S, (∀ z₁, scatArg (Anderson2D.Sampling.torusHam (P * m * 1) V) D E
        (topHeight M E) (blockSite P m a c z₁) (blockSite P m a c z) =
        scatArg (Anderson2D.Sampling.torusHam (P * a * 1) V') D' E (topHeight M E) z₁ z) ∧
      ∀ v, v ∉ Set.range (blockSite P m a c) → scatArg (Anderson2D.Sampling.torusHam (P * m * 1) V)
        D E (topHeight M E) v (blockSite P m a c z) = 0 := fun z hz => by
    obtain ⟨a1, a2, a3, a4⟩ := hinner z hz
    obtain ⟨s1, s2, s3, s4⟩ := compare_inner hι a1 a2 a3 a4
    obtain ⟨k1, k2⟩ := compare_hop hinj s1 s2 s3 s4
    refine ⟨fun z₁ => ?_, fun v hv => ?_⟩
    · rw [compare_entry, compare_entry, k1, hVV, hDD]
      simp only [hinj.eq_iff]
    · rw [compare_entry, k2 v hv, ite_eq_right (fun h => hv ⟨z, h.symm⟩), add_zero]
  have hid := compare_resolvent hA hB hinj (fun z hz => (hagree z hz).1)
    (fun z hz => (hagree z hz).2) hxS hyS
  -- the decay between the central tile and the boundary of the middle half
  have hdec : ∀ d : ℕ, P * a ≤ 16 * d → Real.exp (7 / 2 * upT (edgeU M E)) / 16 ≤
      Real.exp (-(2 * (3 / 4 * upT (edgeU M E)))) * (edgeMesh M E * d) := by
    intro d hd
    have h2 : Real.exp (5 * upT (edgeU M E)) ≤ edgeMesh M E * (16 * d) :=
      haux.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) h0.le)
    have h3 : Real.exp (7 / 2 * upT (edgeU M E)) =
        Real.exp (-(2 * (3 / 4 * upT (edgeU M E)))) * Real.exp (5 * upT (edgeU M E)) := by
      rw [← Real.exp_add]
      ring_nf
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(2 * (3 / 4 * upT (edgeU M E))))).le
    rw [h3]
    linarith
  have hfar : ∀ z₁ : Site (P * a * 1),
      (4 * z₁.1.val ≤ P * a * 1 + 4 ∨ 3 * (P * a * 1) ≤ 4 * z₁.1.val + 4) ∨
        (4 * z₁.2.val ≤ P * a * 1 + 4 ∨ 3 * (P * a * 1) ≤ 4 * z₁.2.val + 4) →
      P * a ≤ 16 * Anderson2D.torusDist (blockSite P m a c x) (blockSite P m a c z₁) := by
    intro z₁ hz
    have h2 : P * a * 1 / 8 ≤
        Anderson2D.torusDist (blockSite P m a c x) (blockSite P m a c z₁) := by
      have c1 := hcen _ hmid.1
      have c2 := hcen _ hmid.2
      rw [hι x, hι z₁]
      rcases hz with hz | hz
      · refine le_trans ?_ (le_max_left _ _)
        exact compare_far A.1 (P := P) hLN (ZMod.val_lt _) (ZMod.val_lt _) (by omega) (by omega)
          hz (by omega)
      · refine le_trans ?_ (le_max_right _ _)
        exact compare_far A.2 (P := P) hLN (ZMod.val_lt _) (ZMod.val_lt _) (by omega) (by omega)
          hz (by omega)
    omega
  have hΔ : ∀ z, ‖(scatArg (Anderson2D.Sampling.torusHam (P * a * 1) V') D' E (topHeight M E))⁻¹
      z y‖ ≤ Real.exp (2 * (3 / 4 * upT (edgeU M E))) := fun z =>
    (hF' z y).trans (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))
  have hΓ : ∀ z₁ : Site (P * a * 1),
      (4 * z₁.1.val ≤ P * a * 1 + 4 ∨ 3 * (P * a * 1) ≤ 4 * z₁.1.val + 4) ∨
        (4 * z₁.2.val ≤ P * a * 1 + 4 ∨ 3 * (P * a * 1) ≤ 4 * z₁.2.val + 4) →
      ‖(scatArg (Anderson2D.Sampling.torusHam (P * m * 1) V) D E (topHeight M E))⁻¹
        (blockSite P m a c x) (blockSite P m a c z₁)‖ ≤
        Real.exp (2 * (3 / 4 * upT (edgeU M E))) *
          Real.exp (-(Real.exp (7 / 2 * upT (edgeU M E)) / 16)) := fun z₁ hz =>
    (hF _ _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg (hdec _ (hfar z₁ hz)))) (Real.exp_pos _).le)
  -- the terms of the resolvent identity
  have hup : ∀ u : ZMod (P * a * 1), u.val + 1 < P * a * 1 → (u + 1).val = u.val + 1 :=
    fun u h => by
      simpa using compare_step u (δ := 1) (v := u.val + 1) (by omega) h
  have hdn : ∀ u : ZMod (P * a * 1), 1 ≤ u.val → (u - 1).val = u.val - 1 := fun u h => by
    have h2 := compare_step u (δ := -1) (v := u.val - 1) (by omega)
      (by have := ZMod.val_lt u; omega)
    simpa [sub_eq_add_neg] using h2
  have hterm : ∀ z₁ z : Site (P * a * 1),
      ‖(scatArg (Anderson2D.Sampling.torusHam (P * m * 1) V) D E (topHeight M E))⁻¹
          (blockSite P m a c x) (blockSite P m a c z₁) *
        (((if z₁ ∈ S then (1 : ℂ) else 0) - (if z ∈ S then 1 else 0)) *
          scatArg (Anderson2D.Sampling.torusHam (P * a * 1) V') D' E (topHeight M E) z₁ z) *
        (scatArg (Anderson2D.Sampling.torusHam (P * a * 1) V') D' E (topHeight M E))⁻¹ z y‖ ≤
      Real.exp (2 * (3 / 4 * upT (edgeU M E))) *
          Real.exp (-(Real.exp (7 / 2 * upT (edgeU M E)) / 16)) *
        Real.exp (2 * (3 / 4 * upT (edgeU M E))) *
          ‖Anderson2D.hopping (P * a * 1) z₁ z‖ := by
    intro z₁ z
    by_cases hχ : (z₁ ∈ S ↔ z ∈ S)
    · have h2 : (if z₁ ∈ S then (1 : ℂ) else 0) - (if z ∈ S then 1 else 0) = 0 := by
        simp only [hχ, sub_self]
      rw [h2, zero_mul, mul_zero, zero_mul, norm_zero]
      positivity
    have hne : z₁ ≠ z := fun h => hχ (h ▸ Iff.rfl)
    have hBz : scatArg (Anderson2D.Sampling.torusHam (P * a * 1) V') D' E (topHeight M E) z₁ z =
        Anderson2D.hopping (P * a * 1) z₁ z := by
      rw [compare_entry, ite_eq_right hne, add_zero]
    by_cases hh : Anderson2D.hopping (P * a * 1) z₁ z = 0
    · rw [hBz, hh, mul_zero, mul_zero, zero_mul, norm_zero]
      positivity
    have hnear : (4 * z₁.1.val ≤ P * a * 1 + 4 ∨ 3 * (P * a * 1) ≤ 4 * z₁.1.val + 4) ∨
        (4 * z₁.2.val ≤ P * a * 1 + 4 ∨ 3 * (P * a * 1) ≤ 4 * z₁.2.val + 4) := by
      by_contra hc
      push Not at hc
      apply hχ
      have h2 : z₁ ∈ S := (hS z₁).2 (by omega)
      have h3 : z ∈ S := by
        obtain ⟨a1, a2, a3, a4⟩ := hinner z₁ h2
        rcases compare_hop_ne hh with e | e | e | e <;> refine (hS z).2 ?_ <;> rw [e] <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero]
        · rw [hup _ a2]
          omega
        · rw [hdn _ a1]
          omega
        · rw [hup _ a4]
          omega
        · rw [hdn _ a3]
          omega
      exact iff_of_true h2 h3
    have h4 : ‖(if z₁ ∈ S then (1 : ℂ) else 0) - (if z ∈ S then 1 else 0)‖ ≤ 1 := by
      split_ifs <;> simp
    rw [hBz, norm_mul, norm_mul, norm_mul]
    refine le_trans (mul_le_mul (mul_le_mul (hΓ z₁ hnear)
      (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)) (by positivity) (by positivity))
      (hΔ z) (norm_nonneg _) (by positivity)) (le_of_eq (by ring))
  -- the sum over the pairs
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp (2 * (3 / 4 * upT (edgeU M E))) *
      Real.exp (-(Real.exp (7 / 2 * upT (edgeU M E)) / 16)) *
      Real.exp (2 * (3 / 4 * upT (edgeU M E))) := ⟨_, rfl⟩
  rw [← hK] at hterm
  have hK0 : 0 ≤ K := hK ▸ by positivity
  have hsum : ‖(scatArg (Anderson2D.Sampling.torusHam (P * m * 1) V) D E (topHeight M E))⁻¹
        (blockSite P m a c x) (blockSite P m a c y) -
      (scatArg (Anderson2D.Sampling.torusHam (P * a * 1) V') D' E (topHeight M E))⁻¹ x y‖ ≤
      K * (4 * ((P * a * 1 : ℕ) : ℝ) ^ 2) := by
    rw [hid]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z₁ _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun z _ => hterm z₁ z)).trans ?_)
    simp only [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun z₁ _ => compare_hop_sum z₁).trans
      (le_of_eq ?_)) hK0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      Nat.cast_mul (P * a * 1)]
    push_cast
    ring
  -- the entries of the compressions
  have e1 : heightSites s t m (topHeight M E) w =
      scatMatrix (Anderson2D.Sampling.torusHam (P * m * 1) V) D E (topHeight M E) := by
    have hsM : s.M = M := rfl
    have hsE : s.E = E := rfl
    simp only [heightSites, startHam, hsM, hsE, hV, hD]
  have e2 : heightSites s t a (topHeight M E) (blockSample m a c w) =
      scatMatrix (Anderson2D.Sampling.torusHam (P * a * 1) V') D' E (topHeight M E) := by
    have hsM : s.M = M := rfl
    have hsE : s.E = E := rfl
    simp only [heightSites, startHam, hsM, hsE, hV', hD']
  have hdiff : heightSites s t m (topHeight M E) w (blockSite P m a c x) (blockSite P m a c y) -
        heightSites s t a (topHeight M E) (blockSample m a c w) x y =
      2 * Complex.I * (Real.sqrt (D' x) *
        ((scatArg (Anderson2D.Sampling.torusHam (P * m * 1) V) D E (topHeight M E))⁻¹
          (blockSite P m a c x) (blockSite P m a c y) -
        (scatArg (Anderson2D.Sampling.torusHam (P * a * 1) V') D' E (topHeight M E))⁻¹ x y) *
        Real.sqrt (D' y)) := by
    have h2 : (if blockSite P m a c x = blockSite P m a c y then (1 : ℂ) else 0) =
        if x = y then 1 else 0 := by
      simp only [hinj.eq_iff]
    rw [e1, e2, compare_scat, compare_scat, hDD x, hDD y, h2]
    ring
  have hsq : ∀ z, ‖((Real.sqrt (D' z) : ℝ) : ℂ)‖ ≤ 1 := fun z => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact (hD01' z).2
  have hnorm : ‖heightSites s t m (topHeight M E) w (blockSite P m a c x) (blockSite P m a c y) -
        heightSites s t a (topHeight M E) (blockSample m a c w) x y‖ ≤
      2 * (K * (4 * ((P * a * 1 : ℕ) : ℝ) ^ 2)) := by
    rw [hdiff, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
    refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul (mul_le_mul (hsq x) hsum
      (norm_nonneg _) zero_le_one) (hsq y) (norm_nonneg _) (by positivity))
      (le_of_eq (by ring))) zero_le_two
  -- the decay beats the number of pairs
  refine hnorm.trans ?_
  have hPm : ((P * m : ℕ) : ℝ) ≤ Real.exp (edgeU M E ^ 2) := by
    have hpos : (0 : ℝ) < ((P * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P * m))
    rw [← Real.log_le_iff_le_exp hpos]
    have hCl : Cl ≤ edgeU M E := (le_abs_self _).trans (hB3.trans (cBlog.trans
      (by linarith [Real.log_le_sub_one_of_pos hu0])))
    exact hlogN.trans ((mul_le_mul_of_nonneg_right hCl hu0.le).trans_eq (by ring))
  have hLe : ((P * a * 1 : ℕ) : ℝ) ≤ Real.exp (edgeU M E ^ 2) := by
    refine le_trans ?_ hPm
    exact_mod_cast (le_of_eq_of_le (mul_one _) (Nat.mul_le_mul_left P ham) : P * a * 1 ≤ P * m)
  have h8 : (8 : ℝ) ≤ Real.exp (edgeU M E) := by linarith [Real.add_one_le_exp (edgeU M E)]
  have hu3 : edgeU M E ^ 3 ≤ Real.exp (7 / 2 * upT (edgeU M E)) := by
    conv_lhs => rw [← Real.exp_log hu0]
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  have hrow : edgeU M E + 2 * edgeU M E ^ 2 + 3 * upT (edgeU M E) -
      Real.exp (7 / 2 * upT (edgeU M E)) / 16 ≤ -edgeU M E ^ 2 := by
    have h2 : 1000 * edgeU M E ^ 2 ≤ edgeU M E ^ 3 := by
      rw [pow_succ _ 2, mul_comm (edgeU M E ^ 2)]
      exact mul_le_mul_of_nonneg_right hu1000 (sq_nonneg _)
    have h3 : 1000 * edgeU M E ≤ edgeU M E ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hu1000 hu0.le
    linarith
  calc 2 * (K * (4 * ((P * a * 1 : ℕ) : ℝ) ^ 2))
      = 8 * ((P * a * 1 : ℕ) : ℝ) ^ 2 * K := by ring
    _ ≤ Real.exp (edgeU M E) * Real.exp (edgeU M E ^ 2) ^ 2 * K := by
        gcongr
    _ = Real.exp (edgeU M E + 2 * edgeU M E ^ 2 + 3 * upT (edgeU M E) -
          Real.exp (7 / 2 * upT (edgeU M E)) / 16) := by
        rw [hK, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add]
        push_cast
        ring_nf
    _ ≤ regEps (edgeU M E) := Real.exp_le_exp.2 hrow

end AndersonEdge.Incoming
