module

public import AndersonEdge.Glue.Assign

/-!
# The local register of masks

§32.3 [sub:admission-4]: one assigned endpoint for every location and stage, and for every primary
square one state for each set of marked tiles in its window. A global mask is read afterwards, by
one state for each square.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Stage Anderson2D.Assign

noncomputable section

namespace AndersonEdge

/-- A state of a primary square, §32.3 [sub:admission-4]: the set of marked tiles among the nine
tiles of its window. -/
abbrev Bits : Type := Finset (Fin 3 × Fin 3)

/-- The tile at the place `p` of the window of the tile `a`, for the periodic order of the tiles. -/
def winTile {k : ℕ} [NeZero k] (a : Tl k) (p : Fin 3 × Fin 3) : Tl k :=
  (Fin.ofNat k (a.1.val + p.1.val + (k - 1)), Fin.ofNat k (a.2.val + p.2.val + (k - 1)))

/-- The state of the square of `a` that belongs to the global mask `M`. -/
def winBits {k : ℕ} [NeZero k] (a : Tl k) (M : Finset (Tl k)) : Bits :=
  Finset.univ.filter fun p => winTile a p ∈ M

/-- The state `s` of the square of `a` marks the tile `b`. -/
def Marks {k : ℕ} [NeZero k] (a : Tl k) (s : Bits) (b : Tl k) : Prop := ∃ p ∈ s, winTile a p = b

/-- The register of §32.3 [sub:admission-4]: shared draws, draws of the primary squares, one metric
and two blocks for every cell of the host, and a family of corrections for every state of every
square. No draw and no metric has a mask as an argument. -/
structure Reg (L k np n : ℕ) [NeZero L] [NeZero np] (Ω κ : Type) where
  /-- The assigned shared draws. -/
  G : Ω → Fin n → Site L → ℝ
  /-- The draws of the primary squares, the same for all states. -/
  Gp : Ω → Tl k → Fin n → Site np → ℝ
  /-- The cells of the host. -/
  cell : ℕ → Site L → κ
  /-- The common metric of a cell. -/
  V : ℕ → Ω → κ → Matrix (Site L) (Site L) ℝ
  /-- The block of a cell for the bit of its tile: `false` unmarked, `true` marked. -/
  Φ : Bool → ℕ → Ω → κ → Matrix (Site L) (Site L) ℝ
  /-- The corrections of the primary squares in every state. -/
  sq : Tl k → Bits → StageCorr' np Ω κ

variable {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] {Ω κ : Type}

/-- The history of the square of `a` in the state `s`. -/
def Reg.hs (R : Reg L k np n Ω κ) (ω : Ω) (a : Tl k) (s : Bits) : Hist np n κ :=
  ⟨frz (R.sq a s) ω, R.Gp ω a⟩

/-- The displacement `v/σ_j` of §32.3 [sub:admission-4], native minus assigned standardized
endpoint of the stage `j`; it has no mask as an argument. -/
def Reg.dv (R : Reg L k np n Ω κ) (F : Fr n) (nat : Ω → Fin n → Site L → ℝ) (ω : Ω) (j : ℕ)
    (x : Site L) : ℝ := F.stEnd j (nat ω) x - F.stEnd j (R.G ω) x

/-- The read-out of the mask `M`, §32.3 [sub:admission-4]: the host takes on each cell the block of
the bit of its tile, and the square of `a` is read in the state `M ∩ window(a)`. -/
def Reg.read (R : Reg L k np n Ω κ) (M : Finset (Tl k)) : Asg L k np n Ω κ Empty where
  G := R.G
  c := ⟨R.cell, R.V, fun j ω q => by
    classical exact R.Φ (decide (∃ a ∈ M, ∃ x, InTile L k a x ∧ R.cell j x = q)) j ω q⟩
  Gp := R.Gp
  cp := fun a => R.sq a (winBits a M)
  Gx := fun _ => Empty.elim
  cx := Empty.elim

/-- The rule of §32.3 [sub:admission-4] with the threshold `Hact` and the clip levels `θ j`. The
metric of a cell sums over every state of every incident square. The block is the spectral cut at
`t_c` for a tile that is unmarked or has cost at most `Hact`. For a marked tile of larger cost it is
the block of the clipped displacement, with a spectral cut at `t_c/2` that is void on the event. -/
structure RegRule (F : Fr n) (Hact : ℝ) (θ : ℕ → ℝ) (nat : Ω → Fin n → Site L → ℝ)
    (R : Reg L k np n Ω κ) : Prop where
  /-- A primary square carries the shared draws on its window. -/
  draws : ∀ ω a i x, Host.inWindow L k (ix a) x →
    R.Gp ω a i (Host.primEmb L k np (ix a) x) = R.G ω i x
  /-- The cells match, for every state. -/
  cells : ∀ j (s : Tl k → Bits), CellMatch L k np (R.cell j) fun a => (R.sq a (s a)).cell j
  /-- All states of a square have the same cells. -/
  cellEq : ∀ j a s s', (R.sq a s).cell j = (R.sq a s').cell j
  /-- The metric of a host cell sums the copies of all states of all incident squares. -/
  met : ∀ ω j x z, R.cell j x = R.cell j z →
    R.V j ω (R.cell j x) x z = ∑ p : Tl k × Bits, open Classical in
      if Host.inWindow L k (ix p.1) x then
        ownV ((R.hs ω p.1 p.2).pre F j) ((R.sq p.1 p.2).cell j) (R.cell j x)
          (Host.primEmb L k np (ix p.1) x) (Host.primEmb L k np (ix p.1) z) else 0
  /-- Every state carries the metric of the host on its window. -/
  metp : ∀ ω j a s x z, Host.inWindow L k (ix a) x → R.cell j x = R.cell j z →
    (R.sq a s).V j ω (R.cell j x) (Host.primEmb L k np (ix a) x) (Host.primEmb L k np (ix a) z) =
      R.V j ω (R.cell j x) x z
  /-- A private cell has the metric of its own state. -/
  metq : ∀ ω j a s y, (∀ x, Host.inWindow L k (ix a) x → Host.primEmb L k np (ix a) x ≠ y) →
    (R.sq a s).V j ω ((R.sq a s).cell j y) =
      ownV ((R.hs ω a s).pre F j) ((R.sq a s).cell j) ((R.sq a s).cell j y)
  /-- The metrics are supported on their cells. -/
  mets : (∀ ω j q x z, R.V j ω q x z ≠ 0 → R.cell j x = q ∧ R.cell j z = q) ∧
    ∀ ω j a s q y y', (R.sq a s).V j ω q y y' ≠ 0 →
      (R.sq a s).cell j y = q ∧ (R.sq a s).cell j y' = q
  /-- The two blocks of a host cell. -/
  phi : ∀ b ω j x, R.Φ b j ω (R.cell j x) =
    primPhi (cellBlock (R.cell j) (R.cell j x) (R.V j ω (R.cell j x))) F.dl (θ j)
      (b = true ∧ ∃ a, InTile L k a x ∧ Hact < tcost L k (R.dv F nat ω j) a)
      (cut (R.cell j) (R.cell j x) fun z => F.sig j * R.dv F nat ω j z)
  /-- Every state carries on a tile of its window the block of its bit. -/
  phip : ∀ ω j a s b x z z', Host.inWindow L k (ix a) x → InTile L k b x →
    R.cell j x = R.cell j z → R.cell j x = R.cell j z' → open Classical in
    (R.sq a s).Φ j ω (R.cell j x) (Host.primEmb L k np (ix a) z) (Host.primEmb L k np (ix a) z') =
      R.Φ (decide (Marks a s b)) j ω (R.cell j x) z z'
  /-- The blocks are supported on their cells. -/
  phis : (∀ b ω j q x z, R.Φ b j ω q x z ≠ 0 → R.cell j x = q ∧ R.cell j z = q) ∧
    ∀ ω j a s q y y', (R.sq a s).Φ j ω q y y' ≠ 0 →
      (R.sq a s).cell j y = q ∧ (R.sq a s).cell j y' = q
  /-- There is no block on a private cell. -/
  phiq : ∀ ω j a s y, (∀ x, Host.inWindow L k (ix a) x → Host.primEmb L k np (ix a) x ≠ y) →
    (R.sq a s).Φ j ω ((R.sq a s).cell j y) = 0

/-! ### The nine places of a window -/

/-- The start of a tile is monotone in the index. -/
private theorem register_start_mono {L k : ℕ} (hk : 0 < k) {i j : ℤ} (h : i ≤ j) :
    Host.tileStart L k i ≤ Host.tileStart L k j :=
  Int.ediv_le_ediv (by exact_mod_cast hk)
    (Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg L))

/-- The starts of the tiles are periodic up to multiples of `L`. -/
private theorem register_start_period {L k : ℕ} (hk : 0 < k) (j m : ℤ) :
    Host.tileStart L k (j + m * k) = Host.tileStart L k j + m * L := by
  unfold Host.tileStart
  rw [add_mul, mul_right_comm, Int.add_mul_ediv_right _ _ (by omega : (k : ℤ) ≠ 0)]

/-- The tile with index `j` of an axis starts before the next one, when no tile is empty. -/
private theorem register_start_lt {L k : ℕ} (hk : 0 < k) (hkL : k ≤ L) (j : ℤ) :
    Host.tileStart L k j < Host.tileStart L k (j + 1) := by
  have h1 : 1 ≤ Host.tileLen L k := Nat.div_pos hkL hk
  rcases (Host.tileStart_step (L := L) hk j).1 with h | h <;> omega

/-- The place `p` of an axis is the tile `i − 1 + p` modulo `k`. -/
private theorem register_place {k : ℕ} [NeZero k] (i : Fin k) (p : Fin 3) :
    ∃ m : ℤ, ((Fin.ofNat k (i.val + p.val + (k - 1))).val : ℤ) + m * k =
      (i.val : ℤ) - 1 + p.val := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h1 : (Fin.ofNat k (i.val + p.val + (k - 1))).val = (i.val + p.val + (k - 1)) % k := rfl
  have h2 := Nat.mod_add_div (i.val + p.val + (k - 1)) k
  refine ⟨((i.val + p.val + (k - 1)) / k : ℕ) - 1, ?_⟩
  rw [h1]
  have h3 : (((i.val + p.val + (k - 1)) % k : ℕ) : ℤ) +
      (k : ℤ) * (((i.val + p.val + (k - 1)) / k : ℕ) : ℤ) = i.val + p.val + (k - 1 : ℕ) := by
    exact_mod_cast h2
  have h4 : ((k - 1 : ℕ) : ℤ) = k - 1 := by omega
  rw [h4] at h3
  linarith [mul_comm (k : ℤ) (((i.val + p.val + (k - 1)) / k : ℕ) : ℤ)]

/-- An index of an axis is determined modulo `k`. -/
private theorem register_index_eq {k : ℕ} {i j : ℕ} (hi : i < k) (hj : j < k) {m m' : ℤ}
    (h : (i : ℤ) + m * k = j + m' * k) : i = j := by
  have h1 : ((i : ℤ) + m * k) % k = (j + m' * k) % k := by rw [h]
  rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right] at h1
  have h2 : i % k = j % k := by exact_mod_cast h1
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2

/-- The three places of an axis are different. -/
private theorem register_place_inj {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i : Fin k) {p p' : Fin 3}
    (h : Fin.ofNat k (i.val + p.val + (k - 1)) = Fin.ofNat k (i.val + p'.val + (k - 1))) :
    p = p' := by
  obtain ⟨m, hm⟩ := register_place i p
  obtain ⟨m', hm'⟩ := register_place i p'
  rw [h] at hm
  have h1 : (p.val : ℤ) + m' * k = p'.val + m * k := by linarith
  exact Fin.ext (register_index_eq (by omega) (by omega) h1)

/-- A site of an axis with a tile that is in the window of `i` is at one of the three places. -/
private theorem register_axis_mem {L k : ℕ} [NeZero L] [NeZero k] (hk : 4 ≤ k) (i j : Fin k)
    (t : ZMod L) (hj : Host.tileOf L k t = j.val)
    (h : (t - (Host.tileStart L k ((i.val : ℤ) - 1) : ZMod L)).val < Host.winLen L k i.val) :
    ∃ p : Fin 3, Fin.ofNat k (i.val + p.val + (k - 1)) = j := by
  obtain ⟨m, h1, h2⟩ := resid_axis hk i.val t h
  rw [hj] at h1 h2
  obtain ⟨p, hp⟩ : ∃ p : Fin 3, (p.val : ℤ) = j.val + m * k - (i.val - 1) :=
    ⟨⟨((j.val : ℤ) + m * k - (i.val - 1)).toNat, by omega⟩, by
      rw [Int.toNat_of_nonneg (by omega)]⟩
  obtain ⟨m', hm'⟩ := register_place i p
  refine ⟨p, Fin.ext (register_index_eq (Fin.isLt _) j.isLt (m := m') (m' := m) ?_)⟩
  rw [hm', hp]
  ring

/-- The tile at a place of an axis meets the window. -/
private theorem register_axis_site {L k : ℕ} [NeZero L] [NeZero k] (hk : 4 ≤ k) (hkL : k ≤ L)
    (i : Fin k) (p : Fin 3) : ∃ t : ZMod L,
      Host.tileOf L k t = (Fin.ofNat k (i.val + p.val + (k - 1))).val ∧
      (t - (Host.tileStart L k ((i.val : ℤ) - 1) : ZMod L)).val < Host.winLen L k i.val := by
  have hk0 : 0 < k := by omega
  obtain ⟨m, hm⟩ := register_place i p
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j = Fin.ofNat k (i.val + p.val + (k - 1)) := ⟨_, rfl⟩
  rw [← hj] at hm ⊢
  have hp := p.isLt
  have hjk := j.isLt
  -- the start of the tile is a site
  have z0 : Host.tileStart L k 0 = 0 := by simp [Host.tileStart]
  have zk : Host.tileStart L k k = L := by
    have h := register_start_period (L := L) hk0 0 1
    rw [z0] at h
    simpa using h
  have s0 := register_start_mono (L := L) hk0 (show (0 : ℤ) ≤ j.val by omega)
  have s1 := register_start_lt (L := L) hk0 hkL j.val
  have s2 := register_start_mono (L := L) hk0 (show (j.val : ℤ) + 1 ≤ k by omega)
  rw [z0] at s0
  rw [zk] at s2
  obtain ⟨t, ht⟩ : ∃ t : ZMod L, t = (Host.tileStart L k j.val : ZMod L) := ⟨_, rfl⟩
  have hv : (t.val : ℤ) = Host.tileStart L k j.val := by
    rw [ht, ZMod.val_intCast]
    exact Int.emod_eq_of_lt s0 (by omega)
  refine ⟨t, ?_, ?_⟩
  · -- the tile of this site
    obtain ⟨-, a1, a2⟩ := Host.tileOf_spec (L := L) (k := k) hk0 t
    rw [hv] at a1 a2
    rcases lt_trichotomy (Host.tileOf L k t) j.val with h | h | h
    · have := register_start_mono (L := L) hk0
        (show (Host.tileOf L k t : ℤ) + 1 ≤ j.val by omega)
      omega
    · exact h
    · have := register_start_mono (L := L) hk0
        (show (j.val : ℤ) + 1 ≤ Host.tileOf L k t by omega)
      omega
  · -- its position in the window
    have p1 := register_start_period (L := L) hk0 j.val m
    rw [hm] at p1
    obtain ⟨S, hS⟩ : ∃ S : ℤ, S = Host.tileStart L k ((i.val : ℤ) - 1) := ⟨_, rfl⟩
    have b0 := register_start_mono (L := L) hk0
      (show (i.val : ℤ) - 1 ≤ (i.val : ℤ) - 1 + p.val by omega)
    have b1 := register_start_lt (L := L) hk0 hkL ((i.val : ℤ) - 1 + p.val)
    have b2 := register_start_mono (L := L) hk0
      (show (i.val : ℤ) - 1 + p.val + 1 ≤ (i.val : ℤ) + 2 by omega)
    obtain ⟨-, -, w3⟩ := Host.winLen_bounds (L := L) hk i.val
    have hw : (Host.winLen L k i.val : ℤ) = Host.tileStart L k ((i.val : ℤ) + 2) - S := by
      unfold Host.winLen
      omega
    rw [← hS] at b0 ⊢
    have e : t - (S : ZMod L) =
        ((Host.tileStart L k ((i.val : ℤ) - 1 + p.val) - S : ℤ) : ZMod L) := by
      rw [ht, p1]
      push_cast
      rw [ZMod.natCast_self]
      ring
    have h3 : ((t - (S : ZMod L)).val : ℤ) =
        Host.tileStart L k ((i.val : ℤ) - 1 + p.val) - S := by
      rw [e, ZMod.val_intCast]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    omega

/-! ### The statements -/

/-- There are `2⁹` states, and the nine tiles of the window of `a` are the tiles that meet it, each
at one place, §32.3 [sub:admission-4]. -/
theorem window_tiles (hk : 4 ≤ k) (hkL : k ≤ L) (a : Tl k) : Fintype.card Bits = 2 ^ 9 ∧
    Function.Injective (winTile a) ∧
    (∀ b, (∃ x, InTile L k b x ∧ Host.inWindow L k (ix a) x) ↔ ∃ p, winTile a p = b) ∧
    ∀ (M : Finset (Tl k)) (p : Fin 3 × Fin 3), Marks a (winBits a M) (winTile a p) ↔
      winTile a p ∈ M := by
  refine ⟨by simp [Fintype.card_finset], ?_, fun b => ⟨?_, ?_⟩, fun M p => ⟨?_, fun h => ?_⟩⟩
  · intro p p' h
    exact Prod.ext (register_place_inj hk a.1 (congrArg Prod.fst h))
      (register_place_inj hk a.2 (congrArg Prod.snd h))
  · rintro ⟨x, hb, hx⟩
    obtain ⟨p1, h1⟩ := register_axis_mem hk a.1 b.1 x.1 hb.1 hx.1
    obtain ⟨p2, h2⟩ := register_axis_mem hk a.2 b.2 x.2 hb.2 hx.2
    exact ⟨(p1, p2), Prod.ext h1 h2⟩
  · rintro ⟨p, rfl⟩
    obtain ⟨t1, h1, w1⟩ := register_axis_site hk hkL a.1 p.1
    obtain ⟨t2, h2, w2⟩ := register_axis_site hk hkL a.2 p.2
    exact ⟨(t1, t2), ⟨h1, h2⟩, w1, w2⟩
  · rintro ⟨p', hp', h⟩
    rw [← h]
    exact (Finset.mem_filter.1 hp').2
  · exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- The assigned draws of a read-out are those of the register. -/
private theorem register_read_draws (R : Reg L k np n Ω κ) (M : Finset (Tl k)) :
    (R.read M).G = R.G ∧ (R.read M).Gp = R.Gp ∧ ∀ a, (R.read M).cp a = R.sq a (winBits a M) :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- The read-outs of all masks have the same displacement and the same draws, and the square of `a`
is read in the state `M ∩ window(a)`. -/
theorem reg_read (R : Reg L k np n Ω κ) (F : Fr n) (nat : Ω → Fin n → Site L → ℝ)
    (M : Finset (Tl k)) : (∀ ω j, (R.read M).dv F nat ω j = R.dv F nat ω j) ∧
      ∀ ω a, (R.read M).hp ω a = R.hs ω a (winBits a M) := by
  obtain ⟨h1, h2, h3⟩ := register_read_draws R M
  refine ⟨fun ω j => funext fun x => ?_, fun ω a => ?_⟩
  · unfold Asg.dv Reg.dv
    rw [h1]
  · unfold Asg.hp Reg.hs
    rw [h2, h3]

/-- Every global mask is realized by reading one state for each square, §32.3 [sub:admission-4]:
the squares of the read-out agree with its host. -/
theorem reg_win (hk : 4 ≤ k) (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k) {F : Fr n} {Hact : ℝ}
    {θ : ℕ → ℝ} {nat : Ω → Fin n → Site L → ℝ} {R : Reg L k np n Ω κ}
    (h : RegRule F Hact θ nat R) (M : Finset (Tl k)) : WinAsg (R.read M) := by
  classical
  refine ⟨h.draws, fun j => h.cells j fun a => winBits a M, fun ω j a x z hx hz =>
    h.metp ω j a (winBits a M) x z hx hz, fun ω j a x z z' hx hz hz' => ?_,
    fun ω j a q y y' hy => h.phis.2 ω j a (winBits a M) q y y' hy,
    fun ω j a y hy => h.phiq ω j a (winBits a M) y hy⟩
  -- the bit of the tile of `x` in the square and on the host
  have hb := run_tile_mem hk x
  obtain ⟨b, hbx⟩ : ∃ b, b = run_tile k x := ⟨_, rfl⟩
  rw [← hbx] at hb
  obtain ⟨-, -, w3, w4⟩ := window_tiles hk hkL a
  have h1 : Marks a (winBits a M) b ↔ b ∈ M := by
    obtain ⟨p, rfl⟩ := (w3 b).1 ⟨x, hb, hx⟩
    exact w4 M p
  have h2 : (∃ a₀ ∈ M, ∃ x₀, InTile L k a₀ x₀ ∧ R.cell j x₀ = R.cell j x) ↔ b ∈ M := by
    constructor
    · rintro ⟨a₀, ha₀, x₀, hx₀, e⟩
      have h3 := (h.cells j fun a => winBits a M).1 x₀ x e a₀ hx₀
      rwa [hbx, run_tile_eq hk h3]
    · exact fun hM => ⟨b, hM, x, hb, rfl⟩
  have h4 := h.phip ω j a (winBits a M) b x z z' hx hb hz hz'
  rw [decide_eq_decide.2 (h1.trans h2.symm)] at h4
  exact h4

end AndersonEdge
