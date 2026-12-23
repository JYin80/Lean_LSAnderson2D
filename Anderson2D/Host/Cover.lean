module

public import Anderson2D.MainDefs

/-!
# The cover of the host by tiles and windows

Tiles of length `N_tile` or `N_tile + 1`, windows of three tiles, their embeddings into a torus
of side `n`, and the overlap depth (Section 17.1).
-/

@[expose] public section

open Anderson2D

noncomputable section

namespace Anderson2D.Host


/-- The target tile length `⌈M^{B₀}⌉` of Section 17.1. -/
def tileTarget (M B₀ : ℝ) : ℕ := ⌈M ^ B₀⌉₊

/-- The number `⌊L/N₀⌋` of tiles on each axis of the host of side `L`. -/
def tileCount (L N₀ : ℕ) : ℕ := L / N₀

/-- `N_tile = ⌊L/k⌋`; the tiles have lengths `N_tile` and `N_tile + 1`. -/
def tileLen (L k : ℕ) : ℕ := L / k

/-- The start `⌊jL/k⌋` of the tile `j ∈ ℤ` of an axis; the tile `j` is `[⌊jL/k⌋, ⌊(j + 1)L/k⌋)`,
periodic in `j` with period `k`. -/
def tileStart (L k : ℕ) (j : ℤ) : ℤ := j * L / k

/-- The length of the window of the tile `i` on an axis, the union of the tiles `i − 1`, `i`,
`i + 1`. -/
def winLen (L k i : ℕ) : ℕ := (tileStart L k ((i : ℤ) + 2) - tileStart L k ((i : ℤ) - 1)).toNat

/-- The window of the tile `a`, the three by three block of tiles centered on `a`. -/
def inWindow (L k : ℕ) (a : ℕ × ℕ) (x : Site L) : Prop :=
  (x.1 - (tileStart L k ((a.1 : ℤ) - 1) : ZMod L)).val < winLen L k a.1 ∧
    (x.2 - (tileStart L k ((a.2 : ℤ) - 1) : ZMod L)).val < winLen L k a.2

/-- The axis map into the primary square of side `n` of the tile `i`: the window `[s, s + w)` goes
to `[p, p + w)` with `p = ⌊(n − w)/2⌋`, splitting the unused length equally up to rounding. -/
def axisEmb (L k n i : ℕ) (t : ZMod L) : ZMod n :=
  (((t - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val + (n - winLen L k i) / 2 : ℕ) : ZMod n)

/-- The map of the host into the primary square of side `n` of the tile `a`. -/
def primEmb (L k n : ℕ) (a : ℕ × ℕ) (x : Site L) : Site n :=
  (axisEmb L k n a.1 x.1, axisEmb L k n a.2 x.2)

/-- The tile `⌊(k(t + 1) − 1)/L⌋` of the axis coordinate `t`: the index `j` with
`⌊jL/k⌋ ≤ t < ⌊(j + 1)L/k⌋`. -/
def tileOf (L k : ℕ) (t : ZMod L) : ℕ := (k * (t.val + 1) - 1) / L

/-- `x` lies within distance `r` of the tile `a` (Section 17.2: the `N_tile/3` neighbourhood
of a tile). -/
def NearTile (L k : ℕ) (a : ℕ × ℕ) (r : ℕ) (x : Site L) : Prop :=
  ∃ y : Site L, tileOf L k y.1 = a.1 ∧ tileOf L k y.2 = a.2 ∧ torusDist x y ≤ r

/-- The tile length is between `N₀` and `5N₀/4` when there are at least four tiles per axis,
and the `k` tiles fill the host axis (Section 17.1). -/
theorem tileLen_bounds {L N₀ k : ℕ} (hN₀ : 1 ≤ N₀) (hk : k = tileCount L N₀) (hk4 : 4 ≤ k) :
    N₀ ≤ tileLen L k ∧ k * tileLen L k ≤ L ∧ k ≤ L ∧ 4 * tileLen L k < 5 * N₀ := by
  have hk0 : 0 < k := by omega
  have hN0 : 0 < N₀ := hN₀
  have h1 : k * N₀ ≤ L := by
    rw [hk, tileCount]
    exact Nat.mul_comm _ _ ▸ Nat.mul_div_le L N₀
  have h2 : L < N₀ * k + N₀ := by
    have h := Nat.div_add_mod L N₀
    have h' := Nat.mod_lt L hN0
    rw [← tileCount, ← hk] at h
    omega
  have h3 : k * tileLen L k ≤ L := Nat.mul_div_le L k
  have h4 : N₀ ≤ tileLen L k := (Nat.le_div_iff_mul_le hk0).2 (by rw [Nat.mul_comm]; exact h1)
  refine ⟨h4, h3, ?_, ?_⟩
  · calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * N₀ := Nat.mul_le_mul_left k hN₀
      _ ≤ L := h1
  · by_contra hcon
    push Not at hcon
    have h5 := Nat.mul_le_mul_left k hcon
    have h6 := Nat.mul_le_mul_right N₀ hk4
    nlinarith

/-- The two defining inequalities of the floor division `⌊jL/k⌋`. -/
private lemma cover_tileStart_bounds {L k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    (k : ℤ) * tileStart L k j ≤ j * L ∧ j * L < (k : ℤ) * tileStart L k j + k := by
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  exact ⟨Int.mul_ediv_self_le hk0.ne', Int.lt_mul_ediv_self_add hk0⟩

/-- Consecutive tile starts differ by `N_tile` or `N_tile + 1`, and the starts are periodic
with period `k` up to the shift `L` (Section 17.1). -/
theorem tileStart_step {L k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    (tileStart L k (j + 1) - tileStart L k j = tileLen L k ∨
        tileStart L k (j + 1) - tileStart L k j = tileLen L k + 1) ∧
      tileStart L k (j + k) = tileStart L k j + L := by
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  refine ⟨?_, ?_⟩
  · obtain ⟨a1, a2⟩ := cover_tileStart_bounds (L := L) hk j
    obtain ⟨b1, b2⟩ := cover_tileStart_bounds (L := L) hk (j + 1)
    have hL : k * tileLen L k + L % k = L := Nat.div_add_mod L k
    have hr : L % k < k := Nat.mod_lt L (by omega)
    have hL' : (k : ℤ) * tileLen L k + ((L % k : ℕ) : ℤ) = L := by exact_mod_cast hL
    have hr' : ((L % k : ℕ) : ℤ) < k := by exact_mod_cast hr
    have hr0 : (0 : ℤ) ≤ ((L % k : ℕ) : ℤ) := Int.natCast_nonneg _
    have hup : tileStart L k (j + 1) - tileStart L k j ≤ tileLen L k + 1 := by
      by_contra hcon
      push Not at hcon
      have := Int.mul_le_mul_of_nonneg_left (show (tileLen L k : ℤ) + 2 ≤
        tileStart L k (j + 1) - tileStart L k j by omega) hk0.le
      nlinarith
    have hlo : (tileLen L k : ℤ) ≤ tileStart L k (j + 1) - tileStart L k j := by
      by_contra hcon
      push Not at hcon
      have := Int.mul_le_mul_of_nonneg_left (show tileStart L k (j + 1) - tileStart L k j + 1 ≤
        (tileLen L k : ℤ) by omega) hk0.le
      nlinarith
    omega
  · unfold tileStart
    rw [add_mul, mul_comm (k : ℤ) (L : ℤ), Int.add_mul_ediv_right _ _ hk0.ne']

/-- The tile starts differ by `N_tile` or `N_tile + 1`, as two inequalities. -/
private lemma cover_step {L k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    (tileLen L k : ℤ) ≤ tileStart L k (j + 1) - tileStart L k j ∧
      tileStart L k (j + 1) - tileStart L k j ≤ tileLen L k + 1 := by
  rcases (tileStart_step (L := L) hk j).1 with h | h <;> omega

/-- The tile starts are monotone in the tile index. -/
private lemma cover_tileStart_mono {L k : ℕ} (hk : 1 ≤ k) {i j : ℤ} (h : i ≤ j) :
    tileStart L k i ≤ tileStart L k j := by
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  unfold tileStart
  exact Int.ediv_le_ediv hk0 (Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg L))

/-- A window has length between `3N_tile` and `3N_tile + 3`, and misses at least `N_tile` sites
of the axis when there are at least four tiles per axis (Section 17.1). -/
theorem winLen_bounds {L k : ℕ} (hk : 4 ≤ k) (i : ℕ) :
    3 * tileLen L k ≤ winLen L k i ∧ winLen L k i ≤ 3 * tileLen L k + 3 ∧
      winLen L k i + tileLen L k ≤ L := by
  have hk1 : 1 ≤ k := by omega
  have h1 := cover_step (L := L) hk1 ((i : ℤ) - 1)
  have h2 := cover_step (L := L) hk1 (i : ℤ)
  have h3 := cover_step (L := L) hk1 ((i : ℤ) + 1)
  have h4 := cover_step (L := L) hk1 ((i : ℤ) + 2)
  rw [sub_add_cancel] at h1
  rw [show (i : ℤ) + 1 + 1 = i + 2 by ring] at h3
  rw [show (i : ℤ) + 2 + 1 = i + 3 by ring] at h4
  have h5 := (tileStart_step (L := L) hk1 ((i : ℤ) - 1)).2
  have h6 := cover_tileStart_mono (L := L) hk1 (show (i : ℤ) + 3 ≤ (i : ℤ) - 1 + k by omega)
  unfold winLen
  omega

/-- `tileOf` gives the tile of an axis coordinate (Section 17.1). -/
theorem tileOf_spec {L k : ℕ} [NeZero L] (hk : 1 ≤ k) (t : ZMod L) :
    tileOf L k t < k ∧ tileStart L k (tileOf L k t) ≤ t.val ∧
      (t.val : ℤ) < tileStart L k (tileOf L k t + 1) := by
  have hv := ZMod.val_lt t
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  have h3 : k * (t.val + 1) ≤ k * L := Nat.mul_le_mul_left k hv
  have hpos : 1 ≤ k * (t.val + 1) := Nat.mul_pos hk (Nat.succ_pos _)
  have h1 : tileOf L k t * L ≤ k * (t.val + 1) - 1 := Nat.div_mul_le_self _ _
  have h2 : k * (t.val + 1) - 1 < L * (tileOf L k t + 1) := by
    have := Nat.lt_mul_div_succ (k * (t.val + 1) - 1) hL0
    exact this
  refine ⟨?_, ?_, ?_⟩
  · have : tileOf L k t < k := by
      change (k * (t.val + 1) - 1) / L < k
      rw [Nat.div_lt_iff_lt_mul hL0]
      omega
    exact this
  · have h1' : ((tileOf L k t : ℕ) : ℤ) * L + 1 ≤ (k : ℤ) * ((t.val : ℤ) + 1) := by
      have : tileOf L k t * L + 1 ≤ k * (t.val + 1) := by omega
      exact_mod_cast this
    have : tileStart L k (tileOf L k t) < (t.val : ℤ) + 1 := by
      unfold tileStart
      rw [Int.ediv_lt_iff_lt_mul hk0]
      linarith
    omega
  · have h2' : (k : ℤ) * ((t.val : ℤ) + 1) ≤ (L : ℤ) * ((tileOf L k t : ℕ) + 1) := by
      have : k * (t.val + 1) ≤ L * (tileOf L k t + 1) := by omega
      exact_mod_cast this
    have : (t.val : ℤ) + 1 ≤ tileStart L k ((tileOf L k t : ℕ) + 1) := by
      unfold tileStart
      rw [Int.le_ediv_iff_mul_le hk0]
      linarith
    omega

/-- The cyclic distance of a coordinate to itself is `0`. -/
private lemma cover_cyclicDist_self {l : ℕ} [NeZero l] (x : ZMod l) : cyclicDist x x = 0 := by
  simp [cyclicDist]

/-- A cyclic distance is realized by a shift by an integer of that absolute value. -/
private lemma cover_cyclicDist_exists {l : ℕ} [NeZero l] (x y : ZMod l) :
    ∃ δ : ℤ, δ.natAbs = cyclicDist x y ∧ y = x + δ := by
  by_cases h : (x - y).val ≤ (y - x).val
  · refine ⟨-((x - y).val : ℤ), ?_, ?_⟩
    · rw [cyclicDist, min_eq_left h]
      omega
    · push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  · push Not at h
    refine ⟨((y - x).val : ℤ), ?_, ?_⟩
    · rw [cyclicDist, min_eq_right h.le]
      omega
    · push_cast
      rw [ZMod.natCast_zmod_val]
      ring

/-- The cyclic distance is symmetric. -/
private lemma cover_cyclicDist_comm {l : ℕ} [NeZero l] (x y : ZMod l) :
    cyclicDist x y = cyclicDist y x := by
  unfold cyclicDist
  exact min_comm _ _

/-- A shift by an integer `δ` moves a coordinate by a cyclic distance at most `|δ|`. -/
private lemma cover_cyclicDist_le {l : ℕ} [NeZero l] (x : ZMod l) (δ : ℤ) :
    cyclicDist x (x + δ) ≤ δ.natAbs := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg δ
  · unfold cyclicDist
    apply min_le_of_right_le
    have h : (x + (m : ℤ)) - x = ((m : ℕ) : ZMod l) := by push_cast; ring
    rw [h, ZMod.val_natCast]
    simpa using Nat.mod_le m l
  · unfold cyclicDist
    apply min_le_of_left_le
    have h : x - (x + ((-(m : ℤ) : ℤ) : ZMod l)) = ((m : ℕ) : ZMod l) := by push_cast; ring
    rw [h, ZMod.val_natCast]
    simpa using Nat.mod_le m l

/-- A shift by an integer `δ` with `2|δ| < l` moves a coordinate by the cyclic distance `|δ|`. -/
private lemma cover_cyclicDist_eq {l : ℕ} [NeZero l] (x : ZMod l) (δ : ℤ)
    (h : 2 * δ.natAbs < l) : cyclicDist x (x + δ) = δ.natAbs := by
  have key : ∀ (x : ZMod l) (m : ℕ), 2 * m < l → cyclicDist x (x + (m : ℤ)) = m := by
    intro x m hm
    unfold cyclicDist
    have h1 : (x + (m : ℤ)) - x = ((m : ℕ) : ZMod l) := by push_cast; ring
    have h2 : x - (x + (m : ℤ)) = -((m : ℕ) : ZMod l) := by push_cast; ring
    rw [h1, h2, ZMod.neg_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    split_ifs with h0
    · have h3 := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h3
      omega
    · omega
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg δ
  · exact key x m (by simpa using h)
  · have h4 := key (x + -(m : ℤ)) m (by simpa using h)
    rw [show x + -(m : ℤ) + (m : ℤ) = x by ring] at h4
    rw [cover_cyclicDist_comm]
    simpa using h4

/-- The value of the residue of an integer `m` with `0 ≤ m < L`. -/
private lemma cover_val_intCast {L : ℕ} [NeZero L] (m : ℤ) (h0 : 0 ≤ m) (h1 : m < L) :
    ((m : ZMod L)).val = m.toNat := by
  have h := ZMod.val_intCast (n := L) m
  rw [Int.emod_eq_of_lt h0 h1] at h
  omega

/-- The value of the residue of `-1` is `L - 1`. -/
private lemma cover_val_neg_one {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    (((-1 : ℤ)) : ZMod L).val = L - 1 := by
  have h := ZMod.val_intCast (n := L) (-1 : ℤ)
  rw [Int.emod_eq_add_self_emod, Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

/-- Shifting a coordinate of the window by `δ` shifts its image by `δ` when the offset stays in
`[0, L)`. -/
private lemma cover_axis_shift {L n : ℕ} [NeZero L] (S y : ZMod L) (p : ℕ) (δ : ℤ)
    (h0 : 0 ≤ ((y - S).val : ℤ) + δ) (h1 : ((y - S).val : ℤ) + δ < L) :
    ((((y + δ) - S).val + p : ℕ) : ZMod n) = (((y - S).val + p : ℕ) : ZMod n) + δ := by
  have h : (y + δ) - S = ((((y - S).val : ℤ) + δ : ℤ) : ZMod L) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [h, cover_val_intCast _ h0 h1]
  have h2 : ((((y - S).val : ℤ) + δ).toNat : ℤ) = ((y - S).val : ℤ) + δ :=
    Int.toNat_of_nonneg h0
  rw [Nat.cast_add, Nat.cast_add,
    ← Int.cast_natCast (R := ZMod n) ((((y - S).val : ℤ) + δ).toNat), h2]
  push_cast
  ring

/-- A ball around `y` inside the axis window keeps at least `ρ` sites of the window on each side
of `y`. -/
private lemma cover_axis_window {L : ℕ} [NeZero L] (S y : ZMod L) (w ρ : ℕ) (hwL : w < L)
    (hball : ∀ t, cyclicDist y t ≤ ρ → (t - S).val < w) :
    ρ ≤ (y - S).val ∧ (y - S).val + ρ < w := by
  have ho : (y - S).val < w := hball y (by rw [cover_cyclicDist_self]; exact Nat.zero_le _)
  have e : (((y - S).val : ℕ) : ZMod L) = y - S := ZMod.natCast_zmod_val _
  constructor
  · by_contra hcon
    push Not at hcon
    obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀ : ℤ, δ₀ = -(((y - S).val : ℤ) + 1) := ⟨_, rfl⟩
    have hb := hball (y + δ₀) (le_trans (cover_cyclicDist_le y δ₀) (by omega))
    have h : (y + δ₀) - S = (((-1 : ℤ)) : ZMod L) := by
      rw [hδ₀]
      push_cast
      linear_combination (-1 : ZMod L) * e
    rw [h, cover_val_neg_one (by omega)] at hb
    omega
  · by_contra hcon
    push Not at hcon
    obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀ : ℤ, δ₀ = (w : ℤ) - ((y - S).val : ℤ) := ⟨_, rfl⟩
    have hb := hball (y + δ₀) (le_trans (cover_cyclicDist_le y δ₀) (by omega))
    have h : (y + δ₀) - S = (((w : ℤ)) : ZMod L) := by
      rw [hδ₀]
      push_cast
      linear_combination (-1 : ZMod L) * e
    rw [h, cover_val_intCast _ (by omega) (by omega)] at hb
    omega

/-- The axis map carries a ball inside the axis window onto the ball of the same radius,
preserving the distance to the center. -/
private lemma cover_axis_ball {L n : ℕ} [NeZero L] [NeZero n] (S y : ZMod L) (w p ρ : ℕ)
    (hwL : w < L) (hwn : w ≤ n) (hball : ∀ t, cyclicDist y t ≤ ρ → (t - S).val < w) :
    (∀ t, cyclicDist y t ≤ ρ →
      cyclicDist ((((y - S).val + p : ℕ)) : ZMod n) ((((t - S).val + p : ℕ)) : ZMod n) =
        cyclicDist y t) ∧
    (∀ v : ZMod n, cyclicDist ((((y - S).val + p : ℕ)) : ZMod n) v ≤ ρ →
      ∃ t, cyclicDist y t ≤ ρ ∧ ((((t - S).val + p : ℕ)) : ZMod n) = v) := by
  obtain ⟨hρo, how⟩ := cover_axis_window S y w ρ hwL hball
  have hshift : ∀ δ : ℤ, δ.natAbs ≤ ρ →
      ((((y + δ) - S).val + p : ℕ) : ZMod n) = (((y - S).val + p : ℕ) : ZMod n) + δ := by
    intro δ hδ
    exact cover_axis_shift S y p δ (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨δ, hδ, rfl⟩ := cover_cyclicDist_exists y t
    have hδρ : δ.natAbs ≤ ρ := by rw [hδ]; exact ht
    rw [hshift δ hδρ, cover_cyclicDist_eq _ _ (by omega), hδ]
  · intro v hv
    obtain ⟨δ, hδ, rfl⟩ := cover_cyclicDist_exists ((((y - S).val + p : ℕ)) : ZMod n) v
    have hδρ : δ.natAbs ≤ ρ := by rw [hδ]; exact hv
    exact ⟨y + δ, le_trans (cover_cyclicDist_le y δ) hδρ, hshift δ hδρ⟩

/-- Two coordinates of the axis window with the same image are equal. -/
private lemma cover_axis_inj {L n : ℕ} [NeZero L] (S s t : ZMod L) (w p : ℕ) (hwp : w + p ≤ n)
    (hs : (s - S).val < w) (ht : (t - S).val < w)
    (h : ((((s - S).val + p : ℕ)) : ZMod n) = ((((t - S).val + p : ℕ)) : ZMod n)) : s = t := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h
  have h' : (s - S).val = (t - S).val := by omega
  exact sub_left_injective (ZMod.val_injective L h')

/-- The map of the host into the primary square of side `6N_tile` is injective on the window
(Section 17.1). -/
theorem primEmb_injOn {L k n : ℕ} [NeZero L] (hk : 4 ≤ k) (hkL : k ≤ L)
    (hn : n = 6 * tileLen L k) (a : ℕ × ℕ) :
    Set.InjOn (primEmb L k n a) {x | inWindow L k a x} := by
  have hN : 1 ≤ tileLen L k := Nat.div_pos hkL (by omega)
  obtain ⟨w1, w2, w3⟩ := winLen_bounds (L := L) hk a.1
  obtain ⟨v1, v2, v3⟩ := winLen_bounds (L := L) hk a.2
  intro x hx x' hx' h
  have hx : inWindow L k a x := hx
  have hx' : inWindow L k a x' := hx'
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine Prod.ext ?_ ?_
  · exact cover_axis_inj _ _ _ _ _ (by omega) hx.1 hx'.1 h1
  · exact cover_axis_inj _ _ _ _ _ (by omega) hx.2 hx'.2 h2

/-- The map of the host into the primary square of side `6N_tile` carries every ball inside the
window onto the ball of the same radius, preserving the distance to the center
(Section 17.1). -/
theorem primEmb_ball {L k n : ℕ} [NeZero L] [NeZero n] (hk : 4 ≤ k) (hkL : k ≤ L)
    (hn : n = 6 * tileLen L k) (a : ℕ × ℕ) (y : Site L) (ρ : ℕ)
    (hy : ∀ y', torusDist y y' ≤ ρ → y' ∈ {x | inWindow L k a x}) :
    (∀ y', torusDist y y' ≤ ρ →
        torusDist (primEmb L k n a y) (primEmb L k n a y') = torusDist y y') ∧
      ∀ w, torusDist (primEmb L k n a y) w ≤ ρ →
        ∃ y', torusDist y y' ≤ ρ ∧ primEmb L k n a y' = w := by
  have hN : 1 ≤ tileLen L k := Nat.div_pos hkL (by omega)
  obtain ⟨w1, w2, w3⟩ := winLen_bounds (L := L) hk a.1
  obtain ⟨v1, v2, v3⟩ := winLen_bounds (L := L) hk a.2
  have hy1 : ∀ t, cyclicDist y.1 t ≤ ρ →
      (t - (tileStart L k ((a.1 : ℤ) - 1) : ZMod L)).val < winLen L k a.1 := by
    intro t ht
    have h : inWindow L k a (t, y.2) :=
      hy (t, y.2) (max_le ht (by rw [cover_cyclicDist_self]; exact Nat.zero_le _))
    exact h.1
  have hy2 : ∀ t, cyclicDist y.2 t ≤ ρ →
      (t - (tileStart L k ((a.2 : ℤ) - 1) : ZMod L)).val < winLen L k a.2 := by
    intro t ht
    have h : inWindow L k a (y.1, t) :=
      hy (y.1, t) (max_le (by rw [cover_cyclicDist_self]; exact Nat.zero_le _) ht)
    exact h.2
  obtain ⟨A1, A2⟩ := cover_axis_ball (n := n) _ y.1 (winLen L k a.1)
    ((n - winLen L k a.1) / 2) ρ (by omega) (by omega) hy1
  obtain ⟨B1, B2⟩ := cover_axis_ball (n := n) _ y.2 (winLen L k a.2)
    ((n - winLen L k a.2) / 2) ρ (by omega) (by omega) hy2
  refine ⟨?_, ?_⟩
  · intro y' hy'
    have h1 : cyclicDist y.1 y'.1 ≤ ρ := le_trans (le_max_left _ _) hy'
    have h2 : cyclicDist y.2 y'.2 ≤ ρ := le_trans (le_max_right _ _) hy'
    exact congrArg₂ max (A1 y'.1 h1) (B1 y'.2 h2)
  · intro v hv
    have h1 : cyclicDist (primEmb L k n a y).1 v.1 ≤ ρ := le_trans (le_max_left _ _) hv
    have h2 : cyclicDist (primEmb L k n a y).2 v.2 ≤ ρ := le_trans (le_max_right _ _) hv
    obtain ⟨t1, ht1, e1⟩ := A2 v.1 h1
    obtain ⟨t2, ht2, e2⟩ := B2 v.2 h2
    exact ⟨(t1, t2), max_le ht1 ht2, Prod.ext e1 e2⟩

/-- On one axis, a point within `r` of a tile coordinate with tile index `i` has its `ρ`-ball in
the window of `i` when `r + ρ ≤ N_tile`. -/
private lemma cover_depth_axis {L k : ℕ} [NeZero L] (hk : 4 ≤ k) (i r ρ : ℕ)
    (hrρ : r + ρ ≤ tileLen L k) (x z y : ZMod L) (hz : tileOf L k z = i)
    (hxz : cyclicDist x z ≤ r) (hxy : cyclicDist x y ≤ ρ) :
    (y - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val < winLen L k i := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨δ₁, hδ₁, e₁⟩ := cover_cyclicDist_exists x z
  obtain ⟨δ₂, hδ₂, e₂⟩ := cover_cyclicDist_exists x y
  obtain ⟨-, hs1, hs2⟩ := tileOf_spec (L := L) hk1 z
  rw [hz] at hs1 hs2
  have h1 := cover_step (L := L) hk1 ((i : ℤ) - 1)
  have h3 := cover_step (L := L) hk1 ((i : ℤ) + 1)
  rw [sub_add_cancel] at h1
  rw [show (i : ℤ) + 1 + 1 = i + 2 by ring] at h3
  have hw := (winLen_bounds (L := L) hk i).2.2
  have hy : y - (tileStart L k ((i : ℤ) - 1) : ZMod L) =
      ((((z.val : ℤ) + (δ₂ - δ₁)) - tileStart L k ((i : ℤ) - 1) : ℤ) : ZMod L) := by
    have ez : ((z.val : ℕ) : ZMod L) = z := ZMod.natCast_zmod_val z
    push_cast
    rw [ez, e₂]
    rw [e₁]
    ring
  unfold winLen at hw ⊢
  rw [hy, cover_val_intCast _ (by omega) (by omega)]
  omega

/-- A ball of radius `ρ` around a point within distance `r` of the tile `a` lies in the window
of `a` when `r + ρ ≤ N_tile` (Section 17.1; with `r = ⌊N_tile/3⌋`, `ρ = ⌊N_tile/2⌋` this is the
overlap depth of Section 17.2). -/
theorem window_depth {L k : ℕ} [NeZero L] (hk : 4 ≤ k) {a : ℕ × ℕ} {r ρ : ℕ} {x : Site L}
    (hx : NearTile L k a r x) (hrρ : r + ρ ≤ tileLen L k) (y : Site L)
    (hy : torusDist x y ≤ ρ) :
    inWindow L k a y := by
  obtain ⟨z, hz1, hz2, hz⟩ := hx
  exact ⟨cover_depth_axis hk a.1 r ρ hrρ x.1 z.1 y.1 hz1 (le_trans (le_max_left _ _) hz)
      (le_trans (le_max_left _ _) hy),
    cover_depth_axis hk a.2 r ρ hrρ x.2 z.2 y.2 hz2 (le_trans (le_max_right _ _) hz)
      (le_trans (le_max_right _ _) hy)⟩

end Anderson2D.Host
