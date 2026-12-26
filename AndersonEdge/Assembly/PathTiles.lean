module

public import AndersonEdge.Assembly.PathSel

/-!
# The tiles and the charges of the path

§§32.4 [sub:admission-5] and 33.1 [sub:hybrid-1]: the supertiles as rectangles of the physical
lattice, their distance, and (32.4) [eq:L9].
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign Anderson2D.Spatial
open Anderson2D.Forest Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-! ### The sites above a supertile on one axis -/

/-- The tile of an axis coordinate is at least `i` if and only if the coordinate is at least the
start of the tile `i`, §33.1 [sub:hybrid-1]. -/
private lemma tiles_le_tileOf {L k : ℕ} [NeZero L] (hk : 1 ≤ k) (t : ZMod L) (i : ℕ) :
    i ≤ Host.tileOf L k t ↔ i * L / k ≤ t.val := by
  have hstart : ∀ j : ℕ, Host.tileStart L k (j : ℤ) = ((j * L / k : ℕ) : ℤ) := fun j => by
    unfold Host.tileStart
    push_cast
    rfl
  obtain ⟨-, h1, h2⟩ := Host.tileOf_spec (L := L) hk t
  rw [hstart] at h1
  rw [show (Host.tileOf L k t : ℤ) + 1 = ((Host.tileOf L k t + 1 : ℕ) : ℤ) by push_cast; rfl,
    hstart] at h2
  have h1' : Host.tileOf L k t * L / k ≤ t.val := by exact_mod_cast h1
  have h2' : t.val < (Host.tileOf L k t + 1) * L / k := by exact_mod_cast h2
  have hmono : ∀ j j' : ℕ, j ≤ j' → j * L / k ≤ j' * L / k := fun j j' h =>
    Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  refine ⟨fun h => (hmono _ _ h).trans h1', fun h => ?_⟩
  by_contra hc
  have := hmono (Host.tileOf L k t + 1) i (by omega)
  omega

/-- The coordinates of an axis above the supertile `j` form an interval, §33.1
[sub:hybrid-1]. -/
private lemma tiles_super_iff {L k q : ℕ} [NeZero L] [NeZero k] (hk : 1 ≤ k) (hq : 1 ≤ q)
    (t : ZMod L) (j : ℕ) :
    Host.tileOf k q (Host.tileOf L k t : ZMod k) = j ↔
      j * k / q * L / k ≤ t.val ∧ t.val < (j + 1) * k / q * L / k := by
  have hv : (Host.tileOf L k t : ZMod k).val = Host.tileOf L k t :=
    ZMod.val_natCast_of_lt (Host.tileOf_spec hk t).1
  have key : ∀ i : ℕ, i ≤ Host.tileOf k q (Host.tileOf L k t : ZMod k) ↔
      i * k / q * L / k ≤ t.val := fun i => by
    rw [tiles_le_tileOf hq, hv, tiles_le_tileOf hk]
  have h1 := key j
  have h2 := key (j + 1)
  omega

/-- On one axis the sites above a supertile form an arc of scaled length between `1/2` and `2w`,
§33.1 [sub:hybrid-1]. -/
private lemma tiles_super_arc {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l'] {w T : ℝ}
    {W : SelObj Ω l l'} [NeZero W.q] (hG : HybGeom w T W) (j : ℕ) (hj : j < W.q) :
    ∃ (c : ZMod l) (n : ℕ),
      (∀ s, Host.tileOf W.k W.q (Host.tileOf l' W.k (W.a₀ s) : ZMod W.k) = j ↔ (s - c).val < n) ∧
      n ≤ l ∧ 1 / 2 ≤ W.h * n ∧ W.h * n ≤ 2 * w := by
  obtain ⟨hk4, hkl, hq1, hqk⟩ := hG.tiles
  have : NeZero W.k := ⟨by omega⟩
  have hk0 : 0 < W.k := by omega
  have hq0 : 0 < W.q := by omega
  -- the first fine tile of the supertile and of the next one
  set s₀ := j * W.k / W.q with hs₀
  set s₁ := (j + 1) * W.k / W.q with hs₁
  have h01 : s₀ + 1 ≤ s₁ := by
    have h : (j * W.k + W.q) / W.q ≤ (j + 1) * W.k / W.q := by
      refine Nat.div_le_div_right ?_
      rw [add_one_mul]
      omega
    rwa [Nat.add_div_right _ hq0] at h
  have h1k : s₁ ≤ W.k := by
    rw [hs₁]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hj)
  have hdiff : s₁ ≤ s₀ + (W.k / W.q + 1) := by
    have h1 : s₁ = s₀ + W.k / W.q + if W.q ≤ j * W.k % W.q + W.k % W.q then 1 else 0 := by
      rw [hs₁, add_one_mul, Nat.add_div hq0]
    split_ifs at h1 <;> omega
  -- the first primed coordinate of the supertile and of the next one
  set t := l' / W.k with ht
  have ht1 : 1 ≤ t := (Nat.one_le_div_iff hk0).2 hkl
  set b := s₀ * l' / W.k with hb
  set e := s₁ * l' / W.k with he
  have hbe : b + t ≤ e := by
    have h1 : (s₀ * l' + l') / W.k ≤ s₁ * l' / W.k := by
      refine Nat.div_le_div_right ?_
      have := Nat.mul_le_mul_right l' h01
      rwa [add_one_mul] at this
    have h2 : s₀ * l' / W.k + l' / W.k ≤ (s₀ * l' + l') / W.k := by
      rw [Nat.add_div hk0]
      omega
    omega
  have hel : e ≤ l' := by
    rw [he]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h1k)
  have heb : e ≤ b + (W.k / W.q + 1) * (t + 1) := by
    have hl' : l' ≤ (t + 1) * W.k := by
      have h1 := Nat.lt_mul_div_succ l' hk0
      rw [mul_comm]
      exact h1.le
    have h1 : s₁ * l' ≤ s₀ * l' + (W.k / W.q + 1) * (t + 1) * W.k := by
      refine (Nat.mul_le_mul_right l' hdiff).trans ?_
      rw [add_mul, mul_assoc (W.k / W.q + 1) (t + 1)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hl') _
    have h2 := Nat.div_le_div_right (c := W.k) h1
    rwa [Nat.add_mul_div_right _ _ hk0] at h2
  set p := e - b with hp
  have hpl : p ≤ l' := (Nat.sub_le _ _).trans hel
  have hbl : b < l' := by omega
  have harc : ∀ v : ZMod l',
      Host.tileOf W.k W.q (Host.tileOf l' W.k v : ZMod W.k) = j ↔
        (v - (b : ZMod l')).val < p := by
    intro v
    have hv := ZMod.val_lt v
    have h2 : (v - (b : ZMod l')).val = if b ≤ v.val then v.val - b else v.val + l' - b := by
      split_ifs with h
      · rw [ZMod.val_sub (by rwa [ZMod.val_natCast_of_lt hbl]), ZMod.val_natCast_of_lt hbl]
      · have e1 : v - (b : ZMod l') = ((v.val + l' - b : ℕ) : ZMod l') := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
            ZMod.natCast_zmod_val]
        rw [e1, ZMod.val_natCast_of_lt (by omega)]
    rw [tiles_super_iff (by omega) hq1, ← hs₀, ← hs₁, ← hb, ← he, h2]
    split_ifs <;> omega
  -- the preimage of the arc on the physical lattice
  set n := (Finset.univ.filter fun s => (W.a₀ s - (b : ZMod l')).val < p).card with hn
  obtain ⟨c, hc⟩ := hG.map.preimage (b : ZMod l') p hpl
  have hnl : n ≤ l := (Finset.card_le_univ _).trans_eq (ZMod.card l)
  have hn1 : 1 ≤ n := by
    obtain ⟨s, hs⟩ := hG.map.onto (b : ZMod l')
    refine Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hs, sub_self, ZMod.val_zero]
    omega
  refine ⟨c, n, fun s => (harc _).trans (hc s), hnl, ?_⟩
  obtain ⟨hh, hhh, -⟩ := hG.map.mesh
  have harcl := abs_le.1 (hG.map.arc (b : ZMod l') p hpl)
  rw [← hn] at harcl
  have hh' : 0 ≤ W.h' := hh.le.trans hhh
  have htp : (t : ℝ) ≤ p := by exact_mod_cast (show t ≤ p by omega)
  have hpt : (p : ℝ) ≤ ((W.k / W.q : ℕ) + 1) * ((t : ℝ) + 1) := by
    exact_mod_cast (show p ≤ (W.k / W.q + 1) * (t + 1) by omega)
  have hlow : 1 ≤ W.h' * (p : ℝ) := by
    have hside : 1 ≤ W.h' * (t : ℝ) := hG.side
    exact hside.trans (mul_le_mul_of_nonneg_left htp hh')
  have hwidth : W.h' * (((W.k / W.q : ℕ) + 1) * ((t : ℝ) + 1)) ≤ w := hG.width
  have hup : W.h' * (p : ℝ) ≤ w := (mul_le_mul_of_nonneg_left hpt hh').trans hwidth
  have hhw : W.h ≤ w := by
    refine hhh.trans (le_trans ?_ hwidth)
    refine le_mul_of_one_le_right hh' (one_le_mul_of_one_le_of_one_le ?_ ?_)
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hhn : W.h ≤ W.h * n := le_mul_of_one_le_right hh.le (by exact_mod_cast hn1)
  constructor
  · rcases le_total W.h (1 / 2) with h | h
    · linarith [harcl.1]
    · exact h.trans hhn
  · linarith [harcl.2]

/-- The physical sites above a supertile, coordinate by coordinate, §33.1 [sub:hybrid-1]. -/
private lemma tiles_above_iff {Ω : Type} {l l' : ℕ} [NeZero l'] {W : SelObj Ω l l'}
    (hk : 1 ≤ W.k) (A : Assign.Tl W.q) (x : Site l) :
    W.AboveSet {A} x ↔
      Host.tileOf W.k W.q (Host.tileOf l' W.k (W.a₀ x.1) : ZMod W.k) = A.1.val ∧
        Host.tileOf W.k W.q (Host.tileOf l' W.k (W.a₀ x.2) : ZMod W.k) = A.2.val := by
  constructor
  · rintro ⟨A', hA', a, hsup, htile⟩
    rw [Finset.mem_singleton] at hA'
    subst hA'
    have t1 : Host.tileOf l' W.k (W.a₀ x.1) = a.1.val := htile.1
    have t2 : Host.tileOf l' W.k (W.a₀ x.2) = a.2.val := htile.2
    rw [t1, t2]
    exact hsup
  · intro h
    exact ⟨A, Finset.mem_singleton_self _,
      (⟨_, (Host.tileOf_spec hk (W.a₀ x.1)).1⟩, ⟨_, (Host.tileOf_spec hk (W.a₀ x.2)).1⟩),
      h, rfl, rfl⟩

/-! ### Rectangles -/

/-- The sites of a rectangle as a corner and two offsets. -/
private lemma tiles_mem_box {l : ℕ} (a x : Site l) (m₁ m₂ : ℕ) :
    x ∈ Packet.latBox a m₁ m₂ ↔
      ∃ i k : ℕ, i < m₁ ∧ k < m₂ ∧ x.1 = a.1 + (i : ZMod l) ∧ x.2 = a.2 + (k : ZMod l) := by
  unfold Packet.latBox
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, k⟩, h, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h
    exact ⟨i, k, h.1, h.2, rfl, rfl⟩
  · rintro ⟨i, k, hi, hk, h1, h2⟩
    exact ⟨(i, k), by simp [hi, hk], (Prod.ext h1 h2).symm⟩

/-- A rectangle with sides at most `l` is a product of two arcs. -/
private lemma tiles_mem_arcs {l : ℕ} [NeZero l] (a x : Site l) {m₁ m₂ : ℕ} (h₁ : m₁ ≤ l)
    (h₂ : m₂ ≤ l) :
    x ∈ Packet.latBox a m₁ m₂ ↔ (x.1 - a.1).val < m₁ ∧ (x.2 - a.2).val < m₂ := by
  rw [tiles_mem_box]
  constructor
  · rintro ⟨i, k, hi, hk, e1, e2⟩
    rw [e1, e2, add_sub_cancel_left, add_sub_cancel_left,
      ZMod.val_natCast_of_lt (hi.trans_le h₁), ZMod.val_natCast_of_lt (hk.trans_le h₂)]
    exact ⟨hi, hk⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, _, h1, h2, by rw [ZMod.natCast_zmod_val]; ring,
      by rw [ZMod.natCast_zmod_val]; ring⟩

/-- Two points of an arc of at most `n` sites are at cyclic distance at most `n`. -/
private lemma tiles_cyclic_arc {l : ℕ} (b : ZMod l) {i k n : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    Anderson2D.cyclicDist (b + (i : ZMod l)) (b + (k : ZMod l)) ≤ n := by
  have key : ∀ i k : ℕ, k ≤ i → i ≤ n →
      ((b + (i : ZMod l)) - (b + (k : ZMod l))).val ≤ n := by
    intro i k h1 h2
    have e : (b + (i : ZMod l)) - (b + (k : ZMod l)) = ((i - k : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h1]; ring
    rw [e, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  rcases le_total k i with h | h
  · exact (min_le_left _ _).trans (key i k h hi)
  · exact (min_le_right _ _).trans (key k i h hk)

/-- A rectangle of scaled sides at most `2w` has scaled diameter at most `2w`. -/
private lemma tiles_box_diam {l : ℕ} {h w : ℝ} (hh : 0 ≤ h) (a x y : Site l) {m₁ m₂ : ℕ}
    (h₁ : h * m₁ ≤ 2 * w) (h₂ : h * m₂ ≤ 2 * w) (hx : x ∈ Packet.latBox a m₁ m₂)
    (hy : y ∈ Packet.latBox a m₁ m₂) : h * (torusDist x y : ℝ) ≤ 2 * w := by
  obtain ⟨i, k, hi, hk, e1, e2⟩ := (tiles_mem_box _ _ _ _).1 hx
  obtain ⟨i', k', hi', hk', e1', e2'⟩ := (tiles_mem_box _ _ _ _).1 hy
  have hd : torusDist x y ≤ max m₁ m₂ := by
    change max (Anderson2D.cyclicDist x.1 y.1) (Anderson2D.cyclicDist x.2 y.2) ≤ max m₁ m₂
    rw [e1, e2, e1', e2']
    exact max_le_max (tiles_cyclic_arc _ hi.le hi'.le) (tiles_cyclic_arc _ hk.le hk'.le)
  have hd' : (torusDist x y : ℝ) ≤ max (m₁ : ℝ) m₂ := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_left hd' hh).trans ?_
  rw [mul_max_of_nonneg _ _ hh]
  exact max_le h₁ h₂

/-! ### The statements -/

/-- The supertiles are rectangles of the physical lattice of scaled sides between `1/2` and `2w`,
§33.1 [sub:hybrid-1]. -/
theorem super_tiles {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l'] {w T : ℝ} {W : SelObj Ω l l'}
    [NeZero W.q] (hG : HybGeom w T W) (hs : ∀ a : Tl W.k, ∃! A : Tl W.q, InSuper W.k W.q A a) :
    ∃ F : BoxFam l (TileIndex W.q W.q), TileGeom W.h w T F ∧
      ∀ a x, W.AboveSet {(tileIdx W.q).symm a} x ↔ x ∈ F.box a := by
  obtain ⟨hk4, hkl, hq1, hqk⟩ := hG.tiles
  have hk1 : 1 ≤ W.k := by omega
  choose c n hc hnl hlo hhi using fun j : Fin W.q => tiles_super_arc hG j.val j.isLt
  let A : TileIndex W.q W.q → Assign.Tl W.q := fun a => (tileIdx W.q).symm a
  let F : BoxFam l (TileIndex W.q W.q) :=
    ⟨fun a => (c (A a).1, c (A a).2), fun a => n (A a).1, fun a => n (A a).2⟩
  have hbox : ∀ a x, W.AboveSet {(tileIdx W.q).symm a} x ↔ x ∈ F.box a := by
    intro a x
    have hm : x ∈ F.box a ↔
        (x.1 - c (A a).1).val < n (A a).1 ∧ (x.2 - c (A a).2).val < n (A a).2 :=
      tiles_mem_arcs _ _ (hnl _) (hnl _)
    rw [tiles_above_iff hk1, hm]
    exact and_congr (hc (A a).1 x.1) (hc (A a).2 x.2)
  refine ⟨F, ⟨⟨hG.map.mesh.1, hG.map.mesh.2.1.trans hG.map.mesh.2.2⟩, ?_, ?_, ?_, ?_⟩, hbox⟩
  · intro a a' haa
    refine Finset.disjoint_left.2 fun x hx hx' => haa ?_
    by_contra hne
    exact (hybrid_tiles hG hs).2 {A a} {A a'}
      (Finset.disjoint_singleton.2 fun h => hne ((tileIdx W.q).symm.injective h)) x
      ⟨(hbox a x).2 hx, (hbox a' x).2 hx'⟩
  · intro x
    obtain ⟨b, hb, -⟩ := (hybrid_tiles hG hs).1 x
    obtain ⟨B, hB, -⟩ := hs b
    refine ⟨tileIdx W.q B, (hbox _ x).1 ?_⟩
    rw [Equiv.symm_apply_apply]
    exact ⟨B, Finset.mem_singleton_self _, b, hB, hb⟩
  · exact fun a => ⟨⟨hnl _, hlo _, hhi _⟩, hnl _, hlo _, hhi _⟩
  · have h1 : (W.q : ℝ) ≤ W.k := by exact_mod_cast hqk
    have h2 : (W.q : ℝ) * W.q ≤ (W.k : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul h1 h1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    exact h2.trans hG.count

/-- The field `tiles` of `AsmPath.Ok` for the supertiles: not empty, at the scaled distances
`d_∞`, with the comparison of the index distance, and at most `e^{12T}` of them. -/
theorem path_tiles {Cd κ : ℝ} (hCd : 0 ≤ Cd) (hκ : Cd + 2 ≤ κ) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (l l' n : ℕ) [NeZero l] [NeZero l'] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (D : PathSel l l' n Ωs) [NeZero D.W.q] (H : HostPar) (c : SelConst), c.Cd = Cd → u₀ ≤ H.u →
      D.SelOk H c → (∀ a, (D.reg a).Nonempty) ∧ TileDist D.W.supDist (H.u ^ κ) ∧
        (∀ a b, (indexDist a b : ℝ) ≤ 3 + D.W.supDist a b) ∧
        (D.W.q : ℝ) * D.W.q ≤ Real.exp (12 * H.T) ∧
        ∀ a b, ∀ x ∈ D.reg a, ∀ z ∈ D.reg b, D.W.supDist a b ≤ H.h * torusDist x z ∧
          H.h * torusDist x z ≤ D.W.supDist a b + 2 * H.u ^ κ := by
  classical
  refine ⟨2, le_rfl, ?_⟩
  intro l l' n _ _ Ωs _ D _ H c hc hu hD
  have hG : HybGeom (H.u ^ Cd) H.T D.W := hc ▸ hD.geom
  have hu1 : 1 ≤ H.u := by linarith
  have hu0 : 0 < H.u := by linarith
  have hh : D.W.h = H.h := hD.host.2.2
  have hh0 : 0 < H.h := hh ▸ hG.map.mesh.1
  have hw1 : 1 ≤ H.u ^ Cd := Real.one_le_rpow hu1 hCd
  have hw4 : 4 * H.u ^ Cd ≤ H.u ^ κ := by
    have h1 : H.u ^ (Cd + 2) ≤ H.u ^ κ := Real.rpow_le_rpow_of_exponent_le hu1 hκ
    rw [Real.rpow_add hu0, Real.rpow_two] at h1
    have h2 : 4 ≤ H.u ^ 2 := by nlinarith
    exact (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_left h2 (by linarith)).trans h1)
  obtain ⟨F, hF, hbox⟩ := super_tiles hG hD.sel.charge.super
  have hreg : ∀ a x, x ∈ D.reg a ↔ x ∈ F.box a := fun a x => by
    unfold PathSel.reg
    rw [Finset.mem_filter]
    exact ⟨fun h => (hbox a x).1 h.2, fun h => ⟨Finset.mem_univ _, (hbox a x).2 h⟩⟩
  obtain ⟨hdist, hindex⟩ := supDist_tile hG
  have hne : ∀ a, (D.reg a).Nonempty := by
    intro a
    have hpos : ∀ m : ℕ, 1 / 2 ≤ D.W.h * m → 0 < m := fun m hm => by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, Nat.cast_zero, mul_zero] at hm
        linarith
      · exact h0
    refine ⟨F.corner a, (hreg a _).2 ((tiles_mem_box _ _ _ _).2
      ⟨0, 0, hpos _ (hF.side a).1.2.1, hpos _ (hF.side a).2.2.1, ?_, ?_⟩)⟩
    · rw [Nat.cast_zero, add_zero]
    · rw [Nat.cast_zero, add_zero]
  have hdiam : ∀ a, ∀ x ∈ D.reg a, ∀ z ∈ D.reg a,
      H.h * (torusDist x z : ℝ) ≤ 2 * H.u ^ Cd := by
    intro a x hx z hz
    exact tiles_box_diam hh0.le (F.corner a) x z (hh ▸ (hF.side a).1.2.2)
      (hh ▸ (hF.side a).2.2.2) ((hreg a x).1 hx) ((hreg a z).1 hz)
  have habove : ∀ a, ∀ x ∈ D.reg a, D.W.AboveSet {(tileIdx D.W.q).symm a} x :=
    fun a x hx => (hbox a x).2 ((hreg a x).1 hx)
  refine ⟨hne, ⟨hdist.symm, hdist.nonneg, hdist.self, Real.rpow_nonneg hu0.le _,
    fun x y z => (hdist.triangle x y z).trans (by linarith)⟩, hindex, ?_, ?_⟩
  · have h1 := hF.count
    rw [Fintype.card_prod, ZMod.card] at h1
    exact_mod_cast h1
  intro a b x hx z hz
  refine ⟨csInf_le ⟨0, ?_⟩ ⟨x, z, habove a x hx, habove b z hz, by rw [hh]⟩, ?_⟩
  · rintro r ⟨s, t, -, -, rfl⟩
    exact mul_nonneg (hh ▸ hh0.le) (Nat.cast_nonneg _)
  have key : H.h * (torusDist x z : ℝ) - 2 * H.u ^ κ ≤ D.W.supDist a b := by
    refine le_csInf ⟨_, x, z, habove a x hx, habove b z hz, rfl⟩ ?_
    rintro r ⟨s, t, hs, ht, rfl⟩
    have hs' : s ∈ D.reg a := (hreg a s).2 ((hbox a s).1 hs)
    have ht' : t ∈ D.reg b := (hreg b t).2 ((hbox b t).1 ht)
    have h1 : torusDist x z ≤ torusDist x s + torusDist s t + torusDist t z :=
      (Anderson2D.Return.transferSquares_torusDist_triangle x t z).trans
        (Nat.add_le_add_right
          (Anderson2D.Return.transferSquares_torusDist_triangle x s t) _)
    have h1' : (torusDist x z : ℝ) ≤ torusDist x s + torusDist s t + torusDist t z := by
      exact_mod_cast h1
    have h2 := mul_le_mul_of_nonneg_left h1' hh0.le
    have h3 := hdiam a x hx s hs'
    have h4 := hdiam b t ht' z hz
    rw [mul_add, mul_add] at h2
    rw [hh]
    linarith
  linarith

/-- The two fields of `AsmPath.Ok` on the charges: they are known at `s_w` and above the floor,
and (32.4) [eq:L9] with the rate `1/64`. -/
theorem path_charge {l l' n : ℕ} [NeZero l] [NeZero l'] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (D : PathSel l l' n Ωs) [NeZero D.W.q] {H : HostPar}
    {c : SelConst} (hD : D.SelOk H c) (hu : 1 ≤ H.u) :
    ((∀ a, Measurable[gridPast (D.nd 0)] fun ω => D.ch ω a) ∧ (∀ ω a, 0 ≤ D.ch ω a) ∧
      ∀ ω a, 0 < D.ch ω a → actFloor H.u ≤ D.ch ω a) ∧
    ∀ S : Finset (TileIndex D.W.q D.W.q), S.Nonempty →
      ∫⁻ ω in {ω | ∀ x ∈ S, 0 < D.ch ω x}, ENNReal.ofReal (Real.exp (1 / 64 * ∑ x ∈ S, D.ch ω x))
        ∂gridMeasure D.P ≤ ENNReal.ofReal (Real.exp (-(actFloor H.u / 128 * S.card))) := by
  classical
  have hu0 : 0 < H.u := by linarith
  have hWu : D.W.u = H.u := hD.host.1
  have hfl : selAct D.W.u = actFloor H.u := by rw [hWu]; exact (act_floor hu0).1
  have hfl0 : 0 < actFloor H.u := hfl ▸ Real.rpow_pos_of_pos (hWu ▸ hu0) _
  have hC := hD.sel.charge
  have floor := (charge_moment hC (hWu.symm ▸ hu)).1
  have hBA : ∀ ω A, 0 ≤ D.W.BA ω A := fun ω A => by
    rcases floor ω A with h | h
    · exact h.ge
    · exact (hfl0.le.trans_eq hfl.symm).trans h
  have hch : ∀ ω ∈ D.A, ∀ a, D.ch ω a = D.W.BA ω ((tileIdx D.W.q).symm a) := fun ω hω a =>
    ite_eq_left hω
  have hmem : ∀ ω a, 0 < D.ch ω a → ω ∈ D.A := fun ω a h => by
    by_contra hω
    have h0 : D.ch ω a = 0 := ite_eq_right hω
    exact h.ne' h0
  have hmeas : ∀ a, Measurable[gridPast (D.nd 0)] fun ω => D.ch ω a := fun a =>
    Measurable.ite hD.event.2.1 (hD.sel.meas.2.2.2.2.2 _) measurable_const
  refine ⟨⟨hmeas, fun ω a => ?_, fun ω a h => ?_⟩, fun S hS => ?_⟩
  · by_cases hω : ω ∈ D.A
    · rw [hch ω hω]
      exact hBA _ _
    · exact le_of_eq (ite_eq_right hω).symm
  · have hω := hmem ω a h
    rw [hch ω hω] at h ⊢
    rcases floor ω ((tileIdx D.W.q).symm a) with h0 | h0
    · exact absurd h0 h.ne'
    · exact hfl.symm.trans_le h0
  · set S' := S.map (tileIdx D.W.q).symm.toEmbedding with hS'
    have hsum : ∀ ω ∈ D.A, ∑ x ∈ S, D.ch ω x = D.W.BS ω S' := fun ω hω => by
      rw [SelObj.BS, hS', Finset.sum_map]
      exact Finset.sum_congr rfl fun x _ => hch ω hω x
    have hsub : {ω | ∀ x ∈ S, 0 < D.ch ω x} ⊆ {ω | ∀ A ∈ S', 0 < D.W.BA ω A} := by
      intro ω h A hA
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hA
      have h1 := h x hx
      rwa [hch ω (hmem ω x h1)] at h1
    have hset : MeasurableSet {ω | ∀ x ∈ S, 0 < D.ch ω x} := by
      have e : {ω | ∀ x ∈ S, 0 < D.ch ω x} = ⋂ x ∈ S, {ω | 0 < D.ch ω x} := by
        ext ω
        simp
      rw [e]
      exact S.measurableSet_biInter fun x _ =>
        measurableSet_lt measurable_const ((hmeas x).mono (gridPast_le _) le_rfl)
    rw [setLIntegral_congr_fun hset (g := fun ω => ENNReal.ofReal
      (Real.exp (1 / 64 * D.W.BS ω S'))) fun ω h => by
        obtain ⟨x, hx⟩ := hS
        dsimp only
        rw [hsum ω (hmem ω x (h x hx))]]
    refine (lintegral_mono_set hsub).trans ((hC.moment S').trans_eq ?_)
    rw [hfl, hS', Finset.card_map]

end AndersonEdge
