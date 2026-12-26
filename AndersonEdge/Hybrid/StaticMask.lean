module

public import AndersonEdge.Hybrid.Lifted
public import AndersonEdge.Lower.PartCount
public import AndersonEdge.Lower.LevelGraph
public import AndersonEdge.Lower.Levels
public import Anderson2D.Forest.TreeCost

/-!
# The static mask

§33.6 [sub:hybrid-6]: the static mask of §31.2 [sub:returns-3] on the physical supertiles, as a
function of the charges and of a deterministic distance; it is chosen after the assignment and is
known at `s_w`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Assign Anderson2D.Forest

noncomputable section

namespace AndersonEdge

variable {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l']

/-- The indices of the supertiles as the periodic indices of §31 [sec:returns]. -/
def tileIdx (q : ℕ) [NeZero q] : Tl q ≃ TileIndex q q :=
  Equiv.prodCongr (ZMod.finEquiv q).toEquiv (ZMod.finEquiv q).toEquiv

/-- The array of charges `B_A` on the periodic indices, §33.6 [sub:hybrid-6]. -/
def SelObj.chg (W : SelObj Ω l l') [NeZero W.q] (ω : Ω) (x : TileIndex W.q W.q) : ℝ :=
  W.BA ω ((tileIdx W.q).symm x)

/-- The scaled distance of the lifted supertiles as sets of physical sites, §33.6 [sub:hybrid-6]; it
is deterministic. -/
def SelObj.supDist (W : SelObj Ω l l') [NeZero W.q] (x y : TileIndex W.q W.q) : ℝ :=
  sInf {r : ℝ | ∃ s t : Site l, W.AboveSet {(tileIdx W.q).symm x} s ∧
    W.AboveSet {(tileIdx W.q).symm y} t ∧ r = W.h * torusDist s t}

/-- The static mask at `ω`, §33.6 [sub:hybrid-6]: the fine tiles of the supertiles of the marked set
`𝒞` of §31.2 [sub:returns-3] for the charges at `ω`. -/
def SelObj.mask (W : SelObj Ω l l') [NeZero W.q] (Λ : Lower.LevelData) (ω : Ω) : Finset (Tl W.k) :=
  open Classical in Finset.univ.filter fun a => ∃ A : Tl W.q, InSuper W.k W.q A a ∧
    tileIdx W.q A ∈ Lower.markedTiles Λ W.supDist (W.chg ω)

/-- The first component of the periodic index is the number of the supertile. -/
private lemma tileIdx_cast (q : ℕ) [NeZero q] (i : Fin q) :
    ZMod.finEquiv q i = (i.val : ZMod q) := by
  cases q with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => exact (Fin.cast_val_eq_self i).symm

/-- A difference of tile starts is between `N_tile` and `N_tile + 1` per tile. -/
private lemma tileStart_sub {L k : ℕ} (hk : 1 ≤ k) {n m : ℤ} (h : n ≤ m) :
    (m - n) * Host.tileLen L k ≤ Host.tileStart L k m - Host.tileStart L k n ∧
      Host.tileStart L k m - Host.tileStart L k n ≤ (m - n) * (Host.tileLen L k + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = n + d := ⟨(m - n).toNat, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (by omega)
    have e0 : n + ((d + 1 : ℕ) : ℤ) = n + d + 1 := by push_cast; ring
    have e1 : (n + d + 1 - n) * (Host.tileLen L k : ℤ) =
        (n + d - n) * Host.tileLen L k + Host.tileLen L k := by ring
    have e2 : (n + d + 1 - n) * ((Host.tileLen L k : ℤ) + 1) =
        (n + d - n) * ((Host.tileLen L k : ℤ) + 1) + (Host.tileLen L k + 1) := by ring
    rw [e0]
    rcases (Host.tileStart_step (L := L) hk (n + d)).1 with h1 | h1 <;> constructor <;> omega

/-- The tile starts are monotone. -/
private lemma tileStart_le {L k : ℕ} (hk : 1 ≤ k) {n m : ℤ} (h : n ≤ m) :
    Host.tileStart L k n ≤ Host.tileStart L k m := by
  have h1 := (tileStart_sub (L := L) hk h).1
  have h2 : 0 ≤ (m - n) * (Host.tileLen L k : ℤ) :=
    mul_nonneg (by omega) (Int.natCast_nonneg _)
  omega

/-- Every tile number is attained. -/
private lemma tileOf_onto {L k : ℕ} [NeZero L] (hkL : k ≤ L) {j : ℕ} (hj : j < k) :
    ∃ t : ZMod L, Host.tileOf L k t = j := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hk : 0 < k := by omega
  have h1 := Nat.div_add_mod (j * L) k
  have h2 := Nat.mod_lt (j * L) hk
  have h3 : j * L / k < L := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hj hL)
  refine ⟨((j * L / k : ℕ) : ZMod L), ?_⟩
  unfold Host.tileOf
  rw [ZMod.val_natCast_of_lt h3]
  have h4 : k * (j * L / k + 1) = k * (j * L / k) + k := by ring
  have h5 : (j + 1) * L = j * L + L := by ring
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- The cyclic distance in representatives. -/
private lemma cyclicDist_val {n : ℕ} [NeZero n] (x y : ZMod n) (h : x.val ≤ y.val) :
    Anderson2D.cyclicDist x y = min (y.val - x.val) (n - (y.val - x.val)) := by
  have h1 : (y - x).val = y.val - x.val := ZMod.val_sub h
  have h2 : (x - y).val = if y - x = 0 then 0 else n - (y - x).val := by
    rw [← ZMod.neg_val, neg_sub]
  unfold Anderson2D.cyclicDist
  rw [h2, h1]
  split_ifs with h0
  · rw [h0, ZMod.val_zero] at h1
    omega
  · exact min_comm _ _

/-- The cyclic distance is symmetric. -/
private lemma cyclicDist_symm {n : ℕ} [NeZero n] (x y : ZMod n) :
    Anderson2D.cyclicDist x y = Anderson2D.cyclicDist y x := by
  unfold Anderson2D.cyclicDist
  exact min_comm _ _

/-- A site lies between the starts of the first tile of its supertile and of the next supertile. -/
private lemma supertile_range {L k q : ℕ} [NeZero L] [NeZero k] (hk : 1 ≤ k) (hq : 1 ≤ q)
    (t : ZMod L) :
    let I := Host.tileOf k q (Host.tileOf L k t : ZMod k)
    Host.tileStart k q I ≤ Host.tileOf L k t ∧
      (Host.tileOf L k t : ℤ) + 1 ≤ Host.tileStart k q (I + 1) ∧
      Host.tileStart L k (Host.tileStart k q I) ≤ t.val ∧
      (t.val : ℤ) < Host.tileStart L k (Host.tileStart k q (I + 1)) := by
  intro I
  have h1 := Host.tileOf_spec (L := L) hk t
  have h2 := Host.tileOf_spec (L := k) hq (Host.tileOf L k t : ZMod k)
  rw [ZMod.val_natCast_of_lt h1.1] at h2
  have h3 : (Host.tileOf L k t : ℤ) + 1 ≤ Host.tileStart k q (I + 1) := by
    have := h2.2.2
    change (Host.tileOf L k t : ℤ) < Host.tileStart k q (I + 1) at this
    omega
  exact ⟨h2.2.1, h3, (tileStart_le hk h2.2.1).trans h1.2.1,
    lt_of_lt_of_le h1.2.2 (tileStart_le hk h3)⟩

/-- Two sites of one supertile on an axis are at distance at most its diameter. -/
private lemma axis_diam {L k q : ℕ} [NeZero L] [NeZero k] (hk : 1 ≤ k) (hq : 1 ≤ q)
    (t t' : ZMod L) (h : Host.tileOf k q (Host.tileOf L k t : ZMod k) =
      Host.tileOf k q (Host.tileOf L k t' : ZMod k)) :
    Anderson2D.cyclicDist t t' ≤ (Host.tileLen k q + 1) * (Host.tileLen L k + 1) := by
  have h1 := supertile_range hk hq t
  have h2 := supertile_range hk hq t'
  simp only [← h] at h2
  set I := Host.tileOf k q (Host.tileOf L k t : ZMod k)
  have hI : (I : ℤ) ≤ I + 1 := by omega
  have h3 := (tileStart_sub (L := k) hq hI).2
  rw [add_sub_cancel_left, one_mul] at h3
  have h4 := (tileStart_sub (L := L) hk (tileStart_le (L := k) hq hI)).2
  have h5 := h4.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have h6 : ((Host.tileLen k q : ℤ) + 1) * ((Host.tileLen L k : ℤ) + 1) =
      (((Host.tileLen k q + 1) * (Host.tileLen L k + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [h6] at h5
  rcases le_total t.val t'.val with hle | hle
  · rw [cyclicDist_val t t' hle]
    exact (min_le_left _ _).trans (by omega)
  · rw [cyclicDist_symm, cyclicDist_val t' t hle]
    exact (min_le_left _ _).trans (by omega)

/-- Two sites in supertiles with index distance `m` on an axis are at distance at least `m − 1`
times the side of a fine tile. -/
private lemma axis_sep {L k q : ℕ} [NeZero L] [NeZero k] [NeZero q] (hq : 1 ≤ q) (hqk : q ≤ k)
    (t t' : ZMod L) :
    (Anderson2D.cyclicDist (Host.tileOf k q (Host.tileOf L k t : ZMod k) : ZMod q)
        (Host.tileOf k q (Host.tileOf L k t' : ZMod k) : ZMod q) - 1) * Host.tileLen L k ≤
      Anderson2D.cyclicDist t t' := by
  have hk : 1 ≤ k := hq.trans hqk
  wlog hII : Host.tileOf k q (Host.tileOf L k t : ZMod k) ≤
      Host.tileOf k q (Host.tileOf L k t' : ZMod k) generalizing t t' with H
  · have := H t' t (le_of_not_ge hII)
    rwa [cyclicDist_symm (Host.tileOf k q (Host.tileOf L k t' : ZMod k) : ZMod q),
      cyclicDist_symm t' t] at this
  have h1 := supertile_range hk hq t
  have h2 := supertile_range hk hq t'
  have hr := Host.tileOf_spec (L := L) hk t
  have hr' := Host.tileOf_spec (L := L) hk t'
  have hI := (Host.tileOf_spec (L := k) hq (Host.tileOf L k t : ZMod k)).1
  have hI' := (Host.tileOf_spec (L := k) hq (Host.tileOf L k t' : ZMod k)).1
  set I := Host.tileOf k q (Host.tileOf L k t : ZMod k)
  set I' := Host.tileOf k q (Host.tileOf L k t' : ZMod k)
  set i := Host.tileOf L k t
  set i' := Host.tileOf L k t'
  have hv : (I : ZMod q).val = I := ZMod.val_natCast_of_lt hI
  have hv' : (I' : ZMod q).val = I' := ZMod.val_natCast_of_lt hI'
  rw [cyclicDist_val (I : ZMod q) (I' : ZMod q) (by omega), hv, hv']
  rcases eq_or_lt_of_le hII with he | hlt
  · rw [← he]
    simp
  set m := min (I' - I) (q - (I' - I)) with hm
  have htq : 1 ≤ Host.tileLen k q := Nat.div_pos hqk (by omega)
  have gap : ∀ a b : ℤ, a ≤ b → b - a ≤ Host.tileStart k q b - Host.tileStart k q a := by
    intro a b hab
    refine le_trans ?_ (tileStart_sub (L := k) hq hab).1
    exact le_mul_of_one_le_right (by omega) (by exact_mod_cast htq)
  have fine : ∀ a b : ℤ, ((m - 1 : ℕ) : ℤ) ≤ b - a →
      (((m - 1) * Host.tileLen L k : ℕ) : ℤ) ≤
        Host.tileStart L k b - Host.tileStart L k a := by
    intro a b hab
    have hab' : a ≤ b := by omega
    refine le_trans ?_ (tileStart_sub (L := L) hk hab').1
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hab (Int.natCast_nonneg _)
  -- the gap between the two fine tiles inside the circle
  have g1 := gap ((I : ℤ) + 1) I' (by omega)
  have f1 := fine ((i : ℤ) + 1) i' (by
    have := h1.2.1
    have := h2.1
    omega)
  -- the gap between the two fine tiles around the circle
  have g2 := gap ((I' : ℤ) + 1) ((I : ℤ) + q) (by omega)
  rw [(Host.tileStart_step (L := k) hq (I : ℤ)).2] at g2
  have f2 := fine ((i' : ℤ) + 1) ((i : ℤ) + k) (by
    have := h2.2.1
    have := h1.1
    omega)
  rw [(Host.tileStart_step (L := L) hk (i : ℤ)).2] at f2
  have a1 := hr.2.1
  have a2 := hr.2.2
  have b1 := hr'.2.1
  have b2 := hr'.2.2
  change Host.tileStart L k (i : ℤ) ≤ t.val at a1
  change (t.val : ℤ) < Host.tileStart L k ((i : ℤ) + 1) at a2
  change Host.tileStart L k (i' : ℤ) ≤ t'.val at b1
  change (t'.val : ℤ) < Host.tileStart L k ((i' : ℤ) + 1) at b2
  have htt : t.val ≤ t'.val := by
    have : Host.tileStart L k ((i : ℤ) + 1) ≤ Host.tileStart L k (i' : ℤ) := by
      refine tileStart_le hk ?_
      have := h1.2.1
      have := h2.1
      omega
    omega
  have htL := ZMod.val_lt t'
  rw [cyclicDist_val t t' htt]
  exact le_min (by omega) (by omega)

/-- The max distance `d_∞` of §2 [sec:results] is that of the library of the grids. -/
private lemma torusDist_bridge {l : ℕ} [NeZero l] (s t : Site l) :
    torusDist s t = Anderson2D.torusDist s t := by
  unfold torusDist cyclicDist Anderson2D.torusDist Anderson2D.cyclicDist
  simp

/-- The lifted distance satisfies the premises of §31 [sec:returns]: symmetric, zero on the
diagonal, the triangle inequality with the width `w + 1`, and the distance of the indices is at
most `3` plus the scaled distance. -/
theorem supDist_tile {w T : ℝ} {W : SelObj Ω l l'} [NeZero W.q] (hG : HybGeom w T W) :
    Lower.TileDist W.supDist (w + 1) ∧ ∀ x y, (indexDist x y : ℝ) ≤ 3 + W.supDist x y := by
  obtain ⟨hk4, hkl, hq1, hqk⟩ := hG.tiles
  have hk1 : 1 ≤ W.k := by omega
  have : NeZero W.k := ⟨by omega⟩
  obtain ⟨hh, hhh, -⟩ := hG.map.mesh
  have hh' : 0 < W.h' := lt_of_lt_of_le hh hhh
  have htol := hG.tol
  -- every supertile has a physical site above it
  have hne : ∀ x : TileIndex W.q W.q, ∃ s : Site l,
      W.AboveSet {(tileIdx W.q).symm x} s := by
    intro x
    set A := (tileIdx W.q).symm x
    obtain ⟨j1, hj1⟩ := tileOf_onto (L := W.k) hqk A.1.isLt
    obtain ⟨j2, hj2⟩ := tileOf_onto (L := W.k) hqk A.2.isLt
    obtain ⟨y1, hy1⟩ := tileOf_onto (L := l') hkl (ZMod.val_lt j1)
    obtain ⟨y2, hy2⟩ := tileOf_onto (L := l') hkl (ZMod.val_lt j2)
    obtain ⟨s1, hs1⟩ := hG.map.onto y1
    obtain ⟨s2, hs2⟩ := hG.map.onto y2
    refine ⟨(s1, s2), A, Finset.mem_singleton_self _,
      (⟨j1.val, ZMod.val_lt j1⟩, ⟨j2.val, ZMod.val_lt j2⟩), ⟨?_, ?_⟩, ?_, ?_⟩
    · change Host.tileOf W.k W.q (j1.val : ZMod W.k) = A.1.val
      rw [ZMod.natCast_zmod_val, hj1]
    · change Host.tileOf W.k W.q (j2.val : ZMod W.k) = A.2.val
      rw [ZMod.natCast_zmod_val, hj2]
    · change Host.tileOf l' W.k (W.a₀ s1) = j1.val
      rw [hs1, hy1]
    · change Host.tileOf l' W.k (W.a₀ s2) = j2.val
      rw [hs2, hy2]
  -- the index of the supertile above which a site lies
  have hco : ∀ (x : TileIndex W.q W.q) (s : Site l), W.AboveSet {(tileIdx W.q).symm x} s →
      x.1 = (Host.tileOf W.k W.q (Host.tileOf l' W.k (W.a₀ s.1) : ZMod W.k) : ZMod W.q) ∧
      x.2 = (Host.tileOf W.k W.q (Host.tileOf l' W.k (W.a₀ s.2) : ZMod W.k) : ZMod W.q) := by
    intro x s hs
    obtain ⟨A, hA, a, hsup, htile⟩ := hs
    rw [Finset.mem_singleton] at hA
    have hx : x = tileIdx W.q A := by rw [hA, Equiv.apply_symm_apply]
    have t1 : Host.tileOf l' W.k (W.a₀ s.1) = a.1.val := htile.1
    have t2 : Host.tileOf l' W.k (W.a₀ s.2) = a.2.val := htile.2
    rw [t1, t2, hsup.1, hsup.2, hx]
    exact ⟨tileIdx_cast _ _, tileIdx_cast _ _⟩
  -- the diameter of a supertile
  have hdiam : ∀ (x : TileIndex W.q W.q) (s t : Site l),
      W.AboveSet {(tileIdx W.q).symm x} s → W.AboveSet {(tileIdx W.q).symm x} t →
      W.h * (Anderson2D.torusDist s t : ℝ) ≤ w + 1 / 2 := by
    intro x s t hs ht
    have axis : ∀ u v : ZMod l',
        (Host.tileOf W.k W.q (Host.tileOf l' W.k u : ZMod W.k) : ZMod W.q) =
          (Host.tileOf W.k W.q (Host.tileOf l' W.k v : ZMod W.k) : ZMod W.q) →
        Anderson2D.cyclicDist u v ≤ (Host.tileLen W.k W.q + 1) * (Host.tileLen l' W.k + 1) := by
      intro u v huv
      refine axis_diam hk1 hq1 u v ?_
      have := congrArg ZMod.val huv
      rwa [ZMod.val_natCast_of_lt (Host.tileOf_spec hq1 _).1,
        ZMod.val_natCast_of_lt (Host.tileOf_spec hq1 _).1] at this
    have h1 : Anderson2D.torusDist (fibreSite W.a₀ s) (fibreSite W.a₀ t) ≤
        (Host.tileLen W.k W.q + 1) * (Host.tileLen l' W.k + 1) :=
      max_le (axis _ _ (((hco x s hs).1).symm.trans (hco x t ht).1))
        (axis _ _ (((hco x s hs).2).symm.trans (hco x t ht).2))
    have h2 : (Anderson2D.torusDist (fibreSite W.a₀ s) (fibreSite W.a₀ t) : ℝ) ≤
        ((Host.tileLen W.k W.q : ℝ) + 1) * ((Host.tileLen l' W.k : ℝ) + 1) := by
      exact_mod_cast h1
    have h3 := (mul_le_mul_of_nonneg_left h2 hh'.le).trans hG.width
    have h4 := (abs_le.1 (hG.map.dist s t)).1
    rw [torusDist_bridge, torusDist_bridge] at h4
    linarith
  -- the infimum is attained
  have hfin : ∀ x y : TileIndex W.q W.q, {r : ℝ | ∃ s t : Site l,
      W.AboveSet {(tileIdx W.q).symm x} s ∧ W.AboveSet {(tileIdx W.q).symm y} t ∧
      r = W.h * torusDist s t}.Finite := by
    intro x y
    refine (Set.finite_range fun p : Site l × Site l =>
      W.h * (torusDist p.1 p.2 : ℝ)).subset ?_
    rintro r ⟨s, t, -, -, rfl⟩
    exact ⟨(s, t), by simp⟩
  have hle : ∀ (x y : TileIndex W.q W.q) (s t : Site l),
      W.AboveSet {(tileIdx W.q).symm x} s → W.AboveSet {(tileIdx W.q).symm y} t →
      W.supDist x y ≤ W.h * Anderson2D.torusDist s t :=
    fun x y s t hs ht => csInf_le (hfin x y).bddBelow ⟨s, t, hs, ht, by rw [torusDist_bridge]⟩
  have hmin : ∀ x y : TileIndex W.q W.q, ∃ s t : Site l,
      W.AboveSet {(tileIdx W.q).symm x} s ∧ W.AboveSet {(tileIdx W.q).symm y} t ∧
      W.supDist x y = W.h * Anderson2D.torusDist s t := by
    intro x y
    obtain ⟨s, hs⟩ := hne x
    obtain ⟨t, ht⟩ := hne y
    have hn : {r : ℝ | ∃ s t : Site l, W.AboveSet {(tileIdx W.q).symm x} s ∧
        W.AboveSet {(tileIdx W.q).symm y} t ∧ r = W.h * torusDist s t}.Nonempty :=
      ⟨_, s, t, hs, ht, rfl⟩
    obtain ⟨s', t', hs', ht', e⟩ := hn.csInf_mem (hfin x y)
    exact ⟨s', t', hs', ht', e.trans (by rw [torusDist_bridge])⟩
  have hnn : ∀ x y, 0 ≤ W.supDist x y := by
    intro x y
    obtain ⟨s, t, -, -, e⟩ := hmin x y
    rw [e]
    positivity
  have hsymm : ∀ x y, W.supDist x y ≤ W.supDist y x := by
    intro x y
    obtain ⟨s, t, hs, ht, e⟩ := hmin y x
    rw [e, Return.transferSquares_torusDist_comm]
    exact hle x y t s ht hs
  have hw : 0 ≤ w := le_trans (by positivity) hG.width
  refine ⟨⟨fun x y => le_antisymm (hsymm x y) (hsymm y x), hnn, fun x => ?_, by linarith,
    fun x y z => ?_⟩, fun x y => ?_⟩
  · obtain ⟨s, hs⟩ := hne x
    refine le_antisymm ?_ (hnn x x)
    refine (hle x x s s hs hs).trans (le_of_eq ?_)
    rw [Anderson2D.torusDist_self, Nat.cast_zero, mul_zero]
  · obtain ⟨s, t, hs, ht, e1⟩ := hmin x y
    obtain ⟨t', v, ht', hv, e2⟩ := hmin y z
    have h1 := Return.transferSquares_torusDist_triangle s t v
    have h2 := Return.transferSquares_torusDist_triangle t t' v
    have h3 : (Anderson2D.torusDist s v : ℝ) ≤ Anderson2D.torusDist s t +
        Anderson2D.torusDist t t' + Anderson2D.torusDist t' v := by
      have : Anderson2D.torusDist s v ≤ Anderson2D.torusDist s t + Anderson2D.torusDist t t' +
          Anderson2D.torusDist t' v := by omega
      exact_mod_cast this
    have h4 := mul_le_mul_of_nonneg_left h3 hh.le
    rw [mul_add, mul_add] at h4
    have h5 := hdiam y t t' ht ht'
    have h6 := hle x z s v hs hv
    rw [e1, e2]
    linarith
  · obtain ⟨s, t, hs, ht, e⟩ := hmin x y
    have h4 := (abs_le.1 (hG.map.dist s t)).2
    rw [torusDist_bridge, torusDist_bridge] at h4
    have key : ∀ m n : ℕ, (m - 1) * Host.tileLen l' W.k ≤ n →
        n ≤ Anderson2D.torusDist (fibreSite W.a₀ s) (fibreSite W.a₀ t) →
        (m : ℝ) ≤ 3 + W.supDist x y := by
      intro m n hm hn
      have h1 : ((m - 1 : ℕ) : ℝ) * Host.tileLen l' W.k ≤
          Anderson2D.torusDist (fibreSite W.a₀ s) (fibreSite W.a₀ t) := by
        exact_mod_cast hm.trans hn
      have h2 : ((m - 1 : ℕ) : ℝ) ≤
          W.h' * (((m - 1 : ℕ) : ℝ) * Host.tileLen l' W.k) := by
        rw [mul_left_comm]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) hG.side
      have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 hh'.le)
      have h5 : (m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show m ≤ m - 1 + 1 by omega)
      linarith
    have k1 : (Anderson2D.cyclicDist x.1 y.1 : ℝ) ≤ 3 + W.supDist x y := by
      refine key _ _ ?_ (le_max_left _ _)
      rw [(hco x s hs).1, (hco y t ht).1]
      exact axis_sep hq1 hqk _ _
    have k2 : (Anderson2D.cyclicDist x.2 y.2 : ℝ) ≤ 3 + W.supDist x y := by
      refine key _ _ ?_ (le_max_right _ _)
      rw [(hco x s hs).2, (hco y t ht).2]
      exact axis_sep hq1 hqk _ _
    unfold indexDist
    rw [Nat.cast_max]
    exact max_le k1 k2

/-- A finite set valued map is measurable at every value if every membership is measurable. -/
private lemma meas_finset {α : Type*} [Finite α] {mp : MeasurableSpace Ω} (s : Ω → Finset α)
    (hs : ∀ x, MeasurableSet[mp] {ω | x ∈ s ω}) (X : Finset α) :
    MeasurableSet[mp] {ω | s ω = X} := by
  have e : {ω | s ω = X} = ⋂ x, {ω | x ∈ s ω ↔ x ∈ X} := by
    ext ω
    simp [Finset.ext_iff]
  rw [e]
  refine MeasurableSet.iInter fun x => ?_
  by_cases hx : x ∈ X
  · simp only [hx, iff_true]
    exact hs x
  · simp only [hx, iff_false]
    exact (hs x).compl

/-- Every membership in the static selection is measurable in the charges. -/
private lemma meas_staticSel {α : Type*} [Fintype α] {mp : MeasurableSpace Ω}
    (G : ℕ → SimpleGraph α) (B : Ω → α → ℝ) (θ : ℕ → ℝ)
    (hB : ∀ x, Measurable[mp] fun ω => B ω x) (n : ℕ) (x : α) :
    MeasurableSet[mp] {ω | x ∈ staticSel G (B ω) θ n} := by
  classical
  induction n generalizing x with
  | zero =>
    have e : {ω | x ∈ staticSel G (B ω) θ 0} = {ω | 0 < B ω x} := by
      ext ω
      simp [staticSel]
    rw [e]
    exact measurableSet_lt measurable_const (hB x)
  | succ n ih =>
    have e : {ω | x ∈ staticSel G (B ω) θ (n + 1)} =
        {ω | x ∈ staticSel G (B ω) θ n} ∩ ⋃ X : Finset α,
          {ω | staticSel G (B ω) θ n = X} ∩ {ω | θ (n + 1) < compWeight (G (n + 1)) X (B ω) x} := by
      ext ω
      simp [staticSel]
    rw [e]
    refine (ih x).inter (MeasurableSet.iUnion fun X =>
      (meas_finset _ ih X).inter (measurableSet_lt measurable_const ?_))
    unfold compWeight
    exact Finset.measurable_sum _ fun y _ => hB y

omit [NeZero l] in
/-- Membership in the static mask. -/
private lemma mask_iff (W : SelObj Ω l l') [NeZero W.q] (Λ : Lower.LevelData) (ω : Ω)
    (a : Tl W.k) : a ∈ W.mask Λ ω ↔ ∃ A : Tl W.q, InSuper W.k W.q A a ∧
      tileIdx W.q A ∈ Lower.markedTiles Λ W.supDist (W.chg ω) := by
  unfold SelObj.mask
  simp

/-- The static mask is known at `s_w` if the charges are, §33.6 [sub:hybrid-6]. -/
theorem mask_measurable {mp : MeasurableSpace Ω} (W : SelObj Ω l l') [NeZero W.q]
    (Λ : Lower.LevelData) (hB : ∀ A, Measurable[mp] fun ω => W.BA ω A) (M : Finset (Tl W.k)) :
    MeasurableSet[mp] {ω | W.mask Λ ω = M} := by
  refine meas_finset _ (fun a => ?_) M
  have e : {ω | a ∈ W.mask Λ ω} = ⋃ A : Tl W.q, ⋃ _ : InSuper W.k W.q A a,
      {ω | tileIdx W.q A ∈ Lower.markedTiles Λ W.supDist (W.chg ω)} := by
    ext ω
    simp [mask_iff]
  rw [e]
  refine MeasurableSet.iUnion fun A => MeasurableSet.iUnion fun _ => ?_
  unfold Lower.markedTiles Lower.staticSet
  exact meas_staticSel _ (fun ω => W.chg ω) _ (fun x => hB _) _ _

/-- A tile of the static selection has positive weight. -/
private lemma staticSel_pos {α : Type*} [Fintype α] (G : ℕ → SimpleGraph α) (B : α → ℝ)
    (θ : ℕ → ℝ) (n : ℕ) (x : α) (hx : x ∈ staticSel G B θ n) : 0 < B x := by
  classical
  induction n with
  | zero =>
    unfold staticSel at hx
    exact (Finset.mem_filter.1 hx).2
  | succ n ih =>
    unfold staticSel at hx
    exact ih (Finset.mem_filter.1 hx).1

/-- A fine tile is in the static mask exactly if its supertile is marked, and a marked supertile has
positive charge, §33.6 [sub:hybrid-6]: positive charges are retained also when the displacements
vanish. -/
theorem mask_mem (W : SelObj Ω l l') [NeZero W.q] (Λ : Lower.LevelData)
    (hs : ∀ a : Tl W.k, ∃! A : Tl W.q, InSuper W.k W.q A a) (ω : Ω) {A : Tl W.q} {a : Tl W.k}
    (ha : InSuper W.k W.q A a) :
    (a ∈ W.mask Λ ω ↔ tileIdx W.q A ∈ Lower.markedTiles Λ W.supDist (W.chg ω)) ∧
      (a ∈ W.mask Λ ω → 0 < W.BA ω A) := by
  have h1 : a ∈ W.mask Λ ω ↔ tileIdx W.q A ∈ Lower.markedTiles Λ W.supDist (W.chg ω) := by
    rw [mask_iff]
    refine ⟨fun ⟨A', hA', h⟩ => ?_, fun h => ⟨A, ha, h⟩⟩
    rwa [(hs a).unique ha hA']
  refine ⟨h1, fun h => ?_⟩
  have h2 := h1.1 h
  unfold Lower.markedTiles Lower.staticSet at h2
  have h3 := staticSel_pos _ _ _ _ _ h2
  unfold SelObj.chg at h3
  rwa [Equiv.symm_apply_apply] at h3

/-- The floor and the base of §32 [sec:admission] are those of §31 [sec:returns]:
`u^{.00014} = D^{1.4}` and `𝔟 = D`. -/
theorem act_floor {u : ℝ} (hu : 0 < u) : selAct u = Lower.actFloor u ∧
    glueBase u = Lower.scaleD u := by
  unfold selAct Lower.actFloor glueBase Lower.scaleD
  refine ⟨?_, by simp⟩
  rw [← Real.rpow_mul hu.le]
  norm_num

end AndersonEdge
