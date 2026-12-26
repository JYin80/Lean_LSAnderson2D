module

public import AndersonEdge.Glue.Patch
public import AndersonEdge.Lift.Lists

/-!
# The lists on the host

§25.3 [sub:common-path-3]: every requested list lies in one overlap, its Gram matrix changes by at
most `k₁e^{−u²/2}`, and (17.3) [eq:W3] and (20.5) [eq:L6] hold on all lists at once.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Stage Anderson2D.Assign Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {L k np : ℕ} [NeZero L] [NeZero np]

/-- The columns of a list on the host, near the tile `a`, carried to its primary square. -/
def primList (L k np : ℕ) [NeZero L] {q : ℕ} (a : Tl k) (S : Matrix (Site L) (Fin q) ℝ) :
    Matrix (Site np) (Fin q) ℝ := by
  classical exact of fun y j => ∑ x ∈ Finset.univ.filter fun x =>
    Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = y, S x j

/-- The Gram bound (17.3) [eq:W3] with the constant `c'`: at least `c'k₁/log(2 + k₁)` eigenvalues of
the Gram matrix `S₀ᵗ(Im G)S₀` are at least `c'`. -/
def GramCount {l q : ℕ} [NeZero l] (d : RespData l) (S : Matrix (Site l) (Fin q) ℝ) (c' : ℝ) :
    Prop :=
  ∀ hS : (srcGram d S).IsHermitian,
    c' * (q / Real.log (2 + q)) ≤ (Fintype.card {i // c' ≤ hS.eigenvalues i} : ℝ)

/-! ### Distances on the host and on the primary squares -/

/-- The cyclic distance when the difference is a natural number at most half the side. -/
private theorem gram_cyc_nat {n : ℕ} [NeZero n] {x y : ZMod n} {m : ℕ}
    (h : x - y = (m : ZMod n)) (hm : 2 * m ≤ n) : Anderson2D.cyclicDist x y = m := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have e : (x - y).val = m := by rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [Anderson2D.cyclicDist, ← neg_sub x y, ZMod.neg_val, e]
  split_ifs with h0
  · rw [h0, ZMod.val_zero] at e
    omega
  · omega

/-- The cyclic distance is the absolute value of the least representative. -/
private theorem gram_cyc_abs {n : ℕ} [NeZero n] (x y : ZMod n) :
    Anderson2D.cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [Anderson2D.cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The torus distance is symmetric. -/
private theorem gram_dist_comm {l : ℕ} (x y : Site l) :
    Anderson2D.torusDist x y = Anderson2D.torusDist y x := by
  simp only [Anderson2D.torusDist, Anderson2D.cyclicDist, min_comm]

/-- The torus distance of a site to itself vanishes. -/
private theorem gram_dist_self {l : ℕ} (x : Site l) : Anderson2D.torusDist x x = 0 := by
  simp [Anderson2D.torusDist, Anderson2D.cyclicDist]

/-- A site within `ρ` of a site near the tile is near the tile. -/
private theorem gram_near_add {l k : ℕ} [NeZero l] {a : ℕ × ℕ} {r ρ : ℕ} {x z : Site l}
    (hx : Host.NearTile l k a r x) (h : Anderson2D.torusDist x z ≤ ρ) :
    Host.NearTile l k a (r + ρ) z := by
  obtain ⟨y, h1, h2, h3⟩ := hx
  refine ⟨y, h1, h2, (Return.transferSquares_torusDist_triangle z x y).trans ?_⟩
  rw [gram_dist_comm z x]
  omega

/-- The offset from the start of the window of a point within `ρ` of the tile `i` of an axis. -/
private theorem gram_offset {L k N ρ i : ℕ} [NeZero L] (hk : 1 ≤ k) (hN : N = Host.tileLen L k)
    (h4 : 4 * N ≤ L) (hN2 : 2 ≤ N) (hρ : ρ ≤ N) {t y : ZMod L} (hy : Host.tileOf L k y = i)
    (hd : Anderson2D.cyclicDist t y ≤ ρ) :
    Host.tileStart L k i - Host.tileStart L k (i - 1) - ρ ≤
        ((t - (Host.tileStart L k (i - 1) : ZMod L)).val : ℤ) ∧
      ((t - (Host.tileStart L k (i - 1) : ZMod L)).val : ℤ) <
        Host.tileStart L k (i + 1) - Host.tileStart L k (i - 1) + ρ := by
  obtain ⟨-, h1, h2⟩ := Host.tileOf_spec hk y
  rw [hy] at h1 h2
  have s0 := (Host.tileStart_step (L := L) hk ((i : ℤ) - 1)).1
  have s1 := (Host.tileStart_step (L := L) hk (i : ℤ)).1
  rw [sub_add_cancel, ← hN] at s0
  rw [← hN] at s1
  set δ := (t - y).valMinAbs with hδ
  have hδρ : δ.natAbs ≤ ρ := by rw [hδ, ← gram_cyc_abs]; exact hd
  set m : ℤ := (y.val : ℤ) - Host.tileStart L k (i - 1) + δ with hm
  have e : t - (Host.tileStart L k (i - 1) : ZMod L) = (m : ZMod L) := by
    rw [hm, hδ]
    push_cast [ZMod.coe_valMinAbs, ZMod.natCast_zmod_val]
    ring
  have hm0 : 0 ≤ m := by omega
  have hmL : m < L := by omega
  have hv : ((t - (Host.tileStart L k (i - 1) : ZMod L)).val : ℤ) = m := by
    rw [e, ZMod.val_intCast, Int.emod_eq_of_lt hm0 hmL]
  rw [hv]
  omega

/-- The embedding of one axis keeps the distance of two points whose window offsets differ by at
most twice the tile length. -/
private theorem gram_axis {L k np N i : ℕ} [NeZero L] [NeZero np] (h4 : 4 * N ≤ L)
    (hnp : np = 6 * N) {t t' : ZMod L}
    (h : ((t - (Host.tileStart L k (i - 1) : ZMod L)).val : ℤ) -
        (t' - (Host.tileStart L k (i - 1) : ZMod L)).val ≤ 2 * N)
    (h' : ((t' - (Host.tileStart L k (i - 1) : ZMod L)).val : ℤ) -
        (t - (Host.tileStart L k (i - 1) : ZMod L)).val ≤ 2 * N) :
    Anderson2D.cyclicDist (Host.axisEmb L k np i t) (Host.axisEmb L k np i t') =
      Anderson2D.cyclicDist t t' := by
  have key : ∀ s s' : ZMod L,
      (s' - (Host.tileStart L k (i - 1) : ZMod L)).val ≤
        (s - (Host.tileStart L k (i - 1) : ZMod L)).val →
      (s - (Host.tileStart L k (i - 1) : ZMod L)).val -
        (s' - (Host.tileStart L k (i - 1) : ZMod L)).val ≤ 2 * N →
      Anderson2D.cyclicDist (Host.axisEmb L k np i s) (Host.axisEmb L k np i s') =
        Anderson2D.cyclicDist s s' := by
    intro s s' hle hbd
    set p := (s - (Host.tileStart L k (i - 1) : ZMod L)).val with hp
    set p' := (s' - (Host.tileStart L k (i - 1) : ZMod L)).val with hp'
    have e1 : s - s' = ((p - p' : ℕ) : ZMod L) := by
      rw [Nat.cast_sub hle, hp, hp', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have e2 : Host.axisEmb L k np i s - Host.axisEmb L k np i s' = ((p - p' : ℕ) : ZMod np) := by
      rw [Host.axisEmb, Host.axisEmb, ← hp, ← hp', Nat.cast_sub hle]
      push_cast
      ring
    rw [gram_cyc_nat e2 (by omega), gram_cyc_nat e1 (by omega)]
  rcases le_total (t' - (Host.tileStart L k (i - 1) : ZMod L)).val
      (t - (Host.tileStart L k (i - 1) : ZMod L)).val with hle | hle
  · exact key t t' hle (by omega)
  · have e : ∀ {m : ℕ} [NeZero m] (x y : ZMod m),
        Anderson2D.cyclicDist x y = Anderson2D.cyclicDist y x := fun x y => min_comm _ _
    rw [e, e t t']
    exact key t' t hle (by omega)

/-- Two sites within `ρ ≤ N/2` of the tile `a` keep their distance in the primary square of `a`. -/
private theorem gram_emb_dist (hk : 4 ≤ k) (hkL : 2 * k ≤ L) (hnp : np = 6 * Host.tileLen L k)
    {a : Tl k} {ρ : ℕ} (hρ : 2 * ρ ≤ Host.tileLen L k) {z z' : Site L}
    (hz : Host.NearTile L k (ix a) ρ z) (hz' : Host.NearTile L k (ix a) ρ z') :
    Anderson2D.torusDist (Host.primEmb L k np (ix a) z) (Host.primEmb L k np (ix a) z') =
      Anderson2D.torusDist z z' := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨N, hN⟩ : ∃ N, N = Host.tileLen L k := ⟨_, rfl⟩
  have hN2 : 2 ≤ N := by
    rw [hN]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).2 hkL
  have h4 : 4 * N ≤ L := by
    rw [hN]
    exact (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le L k)
  rw [← hN] at hρ hnp
  obtain ⟨y, y1, y2, yd⟩ := hz
  obtain ⟨y', y1', y2', yd'⟩ := hz'
  have axis : ∀ {i : ℕ} {t t' s s' : ZMod L}, Host.tileOf L k s = i → Host.tileOf L k s' = i →
      Anderson2D.cyclicDist t s ≤ ρ → Anderson2D.cyclicDist t' s' ≤ ρ →
      Anderson2D.cyclicDist (Host.axisEmb L k np i t) (Host.axisEmb L k np i t') =
        Anderson2D.cyclicDist t t' := by
    intro i t t' s s' hs hs' hd hd'
    have a1 := gram_offset hk1 hN h4 hN2 (by omega : ρ ≤ N) hs hd
    have a2 := gram_offset hk1 hN h4 hN2 (by omega : ρ ≤ N) hs' hd'
    have s1 := (Host.tileStart_step (L := L) hk1 (i : ℤ)).1
    rw [← hN] at s1
    exact gram_axis h4 hnp (by omega) (by omega)
  have h1 := axis y1 y1' (le_trans (le_max_left _ _) yd) (le_trans (le_max_left _ _) yd')
  have h2 := axis y2 y2' (le_trans (le_max_right _ _) yd) (le_trans (le_max_right _ _) yd')
  simp only [Anderson2D.torusDist, Host.primEmb]
  rw [h1, h2]

/-! ### The carried list -/

/-- A sum against a carried column is the sum of the column against the composed function. -/
private theorem gram_push (L k np : ℕ) [NeZero L] [NeZero np] {q : ℕ} (a : Tl k)
    (S : Matrix (Site L) (Fin q) ℝ) (j : Fin q)
    (hw : ∀ x, S x j ≠ 0 → Host.inWindow L k (ix a) x) {M : Type*} [AddCommMonoid M]
    [Module ℝ M] (g : Site np → M) :
    ∑ y, primList L k np a S y j • g y = ∑ x, S x j • g (Host.primEmb L k np (ix a) x) := by
  classical
  have h : ∀ y, primList L k np a S y j = ∑ x ∈ (Finset.univ.filter fun x =>
      Host.inWindow L k (ix a) x).filter (fun x => Host.primEmb L k np (ix a) x = y), S x j := by
    intro y
    rw [Finset.filter_filter]
    simp only [primList, of_apply]
  have e : ∑ x, S x j • g (Host.primEmb L k np (ix a) x) =
      ∑ x ∈ Finset.univ.filter (fun x => Host.inWindow L k (ix a) x),
        S x j • g (Host.primEmb L k np (ix a) x) := by
    refine (Finset.sum_filter_of_ne fun x _ hx => hw x fun h0 => hx ?_).symm
    rw [h0, zero_smul]
  rw [e, ← Finset.sum_fiberwise _ (Host.primEmb L k np (ix a))
    fun x => S x j • g (Host.primEmb L k np (ix a) x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h, Finset.sum_smul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]

/-- A list whose columns lie within a quarter tile of the tile `a` is carried to the primary square
of `a` with its masses, supports and separations, §25.3 [sub:common-path-3]. -/
theorem primList_spec (hk : 4 ≤ k) (hkL : 2 * k ≤ L) (hnp : np = 6 * Host.tileLen L k) {q : ℕ}
    (a : Tl k) {S : Matrix (Site L) (Fin q) ℝ} {h u c C : ℝ} (hS : PrimaryList h u c C S)
    (hn : ∀ x j, S x j ≠ 0 → Host.NearTile L k (ix a) (Host.tileLen L k / 4) x)
    (hh : 0 < h ∧ 1 ≤ h * (Host.tileLen L k / 8 : ℝ)) :
    PrimaryList h u c C (primList L k np a S) := by
  classical
  obtain ⟨h0, h1, z, hz, hsep⟩ := hS
  obtain ⟨hh0, hh1⟩ := hh
  have hkL' : k ≤ L := by omega
  set N := Host.tileLen L k with hN
  have hw : ∀ j x, S x j ≠ 0 → Host.inWindow L k (ix a) x := fun j x hx =>
    Host.window_depth hk (ρ := 0) (hn x j hx) (by rw [← hN]; omega) x
      (by rw [gram_dist_self])
  have hrad : ∀ x j, S x j ≠ 0 → Anderson2D.torusDist x (z j) ≤ N / 64 := by
    intro x j hx
    have d1 := hz x j hx
    have d2 : (Anderson2D.torusDist x (z j) : ℝ) * 64 ≤ N := by
      have d3 : h * ((Anderson2D.torusDist x (z j) : ℝ) * 64) ≤ h * N := by linarith
      exact le_of_mul_le_mul_left d3 hh0
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    exact_mod_cast d2
  have hcen : ∀ j, Host.NearTile L k (ix a) (N / 4 + N / 64) (z j) := by
    intro j
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ x, S x j ≠ 0 by rw [h1 j]; norm_num)
    exact gram_near_add (hn x j hx) (hrad x j hx)
  have push : ∀ j (g : Site np → ℝ), ∑ y, primList L k np a S y j * g y =
      ∑ x, S x j * g (Host.primEmb L k np (ix a) x) := fun j g => by
    simpa only [smul_eq_mul] using gram_push L k np a S j (hw j) g
  refine ⟨fun y j => ?_, fun j => ?_, fun j => Host.primEmb L k np (ix a) (z j),
    fun y j hy => ?_, fun i j => ?_⟩
  · simp only [primList, of_apply]
    exact Finset.sum_nonneg fun x _ => h0 x j
  · have e := push j fun _ => 1
    simp only [mul_one] at e
    rw [e, h1 j]
  · simp only [primList, of_apply] at hy
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨-, -, rfl⟩ := Finset.mem_filter.1 hx
    have hb := Host.primEmb_ball hk hkL' hnp (ix a) x (N / 64) fun y' hy' =>
      Host.window_depth hk (hn x j hne) (by rw [← hN]; omega) y' hy'
    rw [hb.1 (z j) (hrad x j hne)]
    exact hz x j hne
  · rw [gram_emb_dist hk hkL hnp (by rw [← hN]; omega) (hcen i) (hcen j)]
    exact hsep i j

/-! ### The kernels on a tile and on its primary square -/

/-- The kernel of a field of the host is symmetric when the matrix is real symmetric. -/
private theorem gram_green_symm {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H) (β : ℝ) (ν : Site l → ℂ) : (Host.green H β ν)ᵀ = Host.green H β ν := by
  have hT : Hᵀ = H := by
    ext x z
    have a1 := congrFun (congrFun hH.1 x) z
    rw [conjTranspose_apply] at a1
    rw [transpose_apply, ← a1]
    exact (Complex.conj_eq_iff_im.2 (hH.2 z x)).symm
  have hP : (fieldPencil H 0 β ν)ᵀ = fieldPencil H 0 β ν := by
    simp only [fieldPencil, transpose_sub, transpose_smul, transpose_one, diagonal_transpose, hT]
  simp only [Host.green, transpose_nonsing_inv, hP]

/-- The sizes of `Z = M₁^{100}` and of the side of a tile, §25.2 [sub:common-path-2]. -/
private theorem gram_scale {u B : ℝ} (hu : 2 ≤ u) (hB : 0 < B) {L k : ℕ} [NeZero L]
    (hk : k = glueCount u B L) (hk4 : 4 ≤ k) :
    u ^ 2 ≤ glueM u B ^ 100 ∧ (2 : ℝ) ^ 200 ≤ glueM u B ^ 100 ∧
      10 * (glueM u B ^ 100) ^ 40 ≤ (Host.tileLen L k : ℝ) ∧
      (Host.tileLen L k : ℝ) ≤ 3 * (glueM u B ^ 100) ^ 51 ∧ 2 * k ≤ L ∧ k ≤ L := by
  have hu1 : 1 ≤ u := by linarith
  have hMu : u ^ 2 ≤ glueM u B := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  set M := glueM u B with hM
  have hM4 : 4 ≤ M := le_trans (by nlinarith) hMu
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hMZ : M ≤ M ^ 100 := le_self_pow₀ hM1 (by norm_num)
  have hZu : u ^ 2 ≤ M ^ 100 := hMu.trans hMZ
  have hZ2 : (2 : ℝ) ^ 200 ≤ M ^ 100 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hM4 100)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hrp : M ^ (5003 : ℝ) = M ^ 5003 := by
    rw [← Real.rpow_natCast]
    norm_num
  have hN₀ : 1 ≤ Host.tileTarget M 5003 := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hM0 _)
  have hkc : k = Host.tileCount L (Host.tileTarget M 5003) := hk
  obtain ⟨hlo, hkN, hkL, hup⟩ := Host.tileLen_bounds hN₀ hkc hk4
  have hlo' : M ^ 5003 ≤ (Host.tileTarget M 5003 : ℝ) := by
    rw [← hrp]
    exact Nat.le_ceil _
  have hup' : (Host.tileTarget M 5003 : ℝ) < M ^ 5003 + 1 := by
    rw [← hrp]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hM0.le _)
  have h40 : 10 * (M ^ 100) ^ 40 ≤ M ^ 5003 := by
    have e : M ^ 5003 = M ^ 1003 * (M ^ 100) ^ 40 := by
      rw [← pow_mul, ← pow_add]
    have h10 : (10 : ℝ) ≤ M ^ 1003 := by
      refine le_trans ?_ (pow_le_pow_right₀ hM1 (show 2 ≤ 1003 by norm_num))
      nlinarith
    rw [e]
    exact mul_le_mul_of_nonneg_right h10 (by positivity)
  have h51 : M ^ 5003 ≤ (M ^ 100) ^ 51 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hM1 (by norm_num)
  have h1 : (1 : ℝ) ≤ (M ^ 100) ^ 51 := one_le_pow₀ (one_le_pow₀ hM1)
  have hNlo : (Host.tileTarget M 5003 : ℝ) ≤ Host.tileLen L k := by exact_mod_cast hlo
  refine ⟨hZu, hZ2, h40.trans (hlo'.trans hNlo), ?_, ?_, hkL⟩
  · have h4 : 4 * (Host.tileLen L k : ℝ) < 5 * (Host.tileTarget M 5003 : ℝ) := by
      exact_mod_cast hup
    linarith
  · have h2 : 2 ≤ Host.tileLen L k := by
      have h3 : (2 : ℝ) ≤ Host.tileLen L k := by
        refine le_trans ?_ (h40.trans (hlo'.trans hNlo))
        have : (1 : ℝ) ≤ (M ^ 100) ^ 40 := one_le_pow₀ (one_le_pow₀ hM1)
        linarith
      exact_mod_cast h3
    exact (Nat.mul_comm 2 k ▸ Nat.mul_le_mul_left k h2).trans hkN

/-- The error of the comparison of the kernels at `r ≥ 0.8 Z^{40}` is at most `e^{−Z}`. -/
private theorem gram_error {Z r : ℝ} (hZ : 10000 ≤ Z) (hr : 4 / 5 * Z ^ 40 ≤ r) :
    2200 * Z ^ 19 * Real.exp (-(Z ^ 8)⁻¹ * r / 2) + 257 * Z ^ 17 * Real.exp (-Z ^ 5) ≤
      Real.exp (-Z) := by
  have hZ0 : 0 < Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hexp : ∀ n : ℕ, Z ^ n ≤ Real.exp (n * Z) := fun n => by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hZ0.le (by linarith [Real.add_one_le_exp Z]) n
  have h32 : 55 * Z ≤ Z ^ 32 := by
    have h : (55 : ℝ) ≤ Z ^ 31 :=
      le_trans (by linarith) (le_self_pow₀ hZ1 (by norm_num : (31 : ℕ) ≠ 0))
    rw [pow_succ Z 31]
    exact mul_le_mul_of_nonneg_right h hZ0.le
  have h5 : 20 * Z ≤ Z ^ 5 := by
    have h : (20 : ℝ) ≤ Z ^ 4 :=
      le_trans (by linarith) (le_self_pow₀ hZ1 (by norm_num : (4 : ℕ) ≠ 0))
    rw [pow_succ Z 4]
    exact mul_le_mul_of_nonneg_right h hZ0.le
  have hdec : Real.exp (-(Z ^ 8)⁻¹ * r / 2) ≤ Real.exp (-(22 * Z)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : 4 / 5 * Z ^ 32 ≤ (Z ^ 8)⁻¹ * r := by
      rw [le_inv_mul_iff₀ (by positivity)]
      calc Z ^ 8 * (4 / 5 * Z ^ 32) = 4 / 5 * Z ^ 40 := by ring
        _ ≤ r := hr
    rw [neg_mul]
    linarith
  have hA : 2200 * Z ^ 19 ≤ Real.exp (20 * Z) := by
    refine le_trans ?_ (hexp 20)
    rw [pow_succ' Z 19]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hC : 257 * Z ^ 17 ≤ Real.exp (18 * Z) := by
    refine le_trans ?_ (hexp 18)
    rw [pow_succ' Z 17]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hT1 : 2200 * Z ^ 19 * Real.exp (-(Z ^ 8)⁻¹ * r / 2) ≤ Real.exp (-(2 * Z)) := by
    refine (mul_le_mul hA hdec (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hT2 : 257 * Z ^ 17 * Real.exp (-Z ^ 5) ≤ Real.exp (-(2 * Z)) := by
    refine (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : 2 * Real.exp (-(2 * Z)) ≤ Real.exp (-Z) := by
    have e : Real.exp (-Z) = Real.exp Z * Real.exp (-(2 * Z)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp Z]) (Real.exp_pos _).le
  linarith

/-- The kernels of the host and of the primary square of `a` agree up to `e^{−Z}` between a site
within a quarter tile of `a` and a site of its window, §25.3 [sub:common-path-3]. -/
private theorem gram_compare {u B : ℝ} (hu : 2 ≤ u) (hB : 0 < B) (hk : k = glueCount u B L)
    (hk4 : 4 ≤ k) (hnp : np = 6 * Host.tileLen L k) {K β : ℝ} {w : ℂ} {𝔟 : ℝ} {c : PrimCst}
    {Mo : ℕ} {am ap : ℝ} {ι : Tl k → Type} {kk : ∀ a, ι a → ℕ}
    {S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ} {H : Matrix (Site L) (Site L) ℂ}
    {Hp : Tl k → Matrix (Site np) (Site np) ℂ} {νp : Tl k → Site np → ℂ} {ν : Site L → ℂ}
    (h𝔟 : 𝔟 ^ (-c.ϑ) ≤ 1 / 16)
    (hin : HostIn L k np (glueM u B ^ 100) K β w 𝔟 c Mo am ap S₀ H Hp νp)
    (hroot : HostRoot L k np (glueM u B ^ 100) β w (1 / 4) H νp ν) (a : Tl k) {x y : Site L}
    (hx : Host.NearTile L k (ix a) (Host.tileLen L k / 4) x)
    (hy : Host.inWindow L k (ix a) y) :
    ‖Host.green H β ν x y - Host.green (Hp a) β (νp a) (Host.primEmb L k np (ix a) x)
        (Host.primEmb L k np (ix a) y)‖ ≤ Real.exp (-(glueM u B ^ 100)) := by
  obtain ⟨-, hZ2, hNlo, -, -, hkL⟩ := gram_scale hu hB hk hk4
  set Z := glueM u B ^ 100 with hZdef
  have hZ : (10000 : ℝ) ≤ Z := le_trans (by norm_num) hZ2
  set N := Host.tileLen L k with hNdef
  set r := N / 3 - N / 4 with hrdef
  have hr : 4 / 5 * Z ^ 40 ≤ (r : ℝ) := by
    have h12 : N ≤ 12 * r + 11 := by omega
    have h12' : (N : ℝ) ≤ 12 * (r : ℝ) + 11 := by exact_mod_cast h12
    have h40 : (10000 : ℝ) ≤ Z ^ 40 :=
      hZ.trans (le_self_pow₀ (le_trans (by norm_num) hZ) (by norm_num : (40 : ℕ) ≠ 0))
    linarith
  have him : ∀ (v : ℂ) (s : ℝ), ‖v - w‖ ≤ s → s ≤ 1 / 2 → 1 / 2 ≤ v.im := by
    intro v s h hs
    have h' := (Complex.abs_im_le_norm (v - w)).trans (h.trans hs)
    rw [Complex.sub_im, hin.center] at h'
    have := (abs_le.1 h').1
    linarith
  have hνp : ∀ x, ‖νp a x - w‖ ≤ 1 / 16 := fun x => ((hin.prim a).near x).trans h𝔟
  have hC : Host.ChartPair {x | Host.inWindow L k (ix a) x} id (Host.primEmb L k np (ix a)) H
      (Hp a) :=
    ⟨Set.injOn_id _, Host.primEmb_injOn hk4 hkL hnp _,
      fun _ _ _ => ⟨fun _ _ => by simp only [id], fun z hz => ⟨z, hz, by simp only [id]⟩⟩,
      fun y ρ hy => Host.primEmb_ball hk4 hkL hnp _ y ρ hy,
      fun y hy y' hy' => by simpa only [id] using (hin.agree a y y' hy hy').symm⟩
  have hball : ∀ y', Anderson2D.torusDist x y' ≤ r → Host.inWindow L k (ix a) y' := fun y' hy' =>
    Host.window_depth hk4 hx (by rw [← hNdef]; omega) y' hy'
  have hη : ∀ y', Anderson2D.torusDist x y' ≤ r →
      ‖ν (id y') - νp a (Host.primEmb L k np (ix a) y')‖ ≤ Real.exp (-Z ^ 5) := by
    intro y' hy'
    have h1 := gram_near_add hx hy'
    have h2 : N / 4 + r ≤ N / 3 := by omega
    obtain ⟨z, z1, z2, z3⟩ := h1
    exact hroot.close a y' ⟨z, z1, z2, z3.trans (by rw [← hNdef]; exact h2)⟩
  have hΦ : ∀ y' ∈ {x | Host.inWindow L k (ix a) x},
      ‖ν (id y') - νp a (Host.primEmb L k np (ix a) y')‖ ≤ 1 := by
    intro y' _
    refine (norm_sub_le_norm_sub_add_norm_sub _ w _).trans ?_
    rw [norm_sub_rev w]
    exact (add_le_add (hroot.near y') (hνp _)).trans (by norm_num)
  refine (Host.green_compare hin.host.1 (hin.prim a).root.1 (le_trans (by norm_num) hZ)
    hin.host.2.1 hin.host.2.2 (hin.range a).1 (hin.range a).2 hin.scale.1 hin.scale.2.1
    (fun x => him _ _ (hroot.near x) (by norm_num))
    (fun x => him _ _ (hνp x) (by norm_num)) hC hball hη hΦ hy).trans ?_
  exact gram_error hZ hr

/-! ### The Gram matrices -/

/-- The entries of the Gram matrix `AᵗNA` of the columns of `A`. -/
private theorem gram_entry {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (N : Matrix ι ι ℝ)
    (i j : κ) : (Aᵀ * N * A) i j = ∑ x, A x i * ∑ y, A y j * N x y := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun x _ => by
    congr 1
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _

/-- A real quadratic form with entries at most `ε` is at most `qε|v|²`. -/
private theorem gram_form_le {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ i j, |M i j| ≤ ε) (v : Fin q → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ q * ε * ∑ j, v j ^ 2 := by
  have h1 : |v ⬝ᵥ (M *ᵥ v)| ≤ ∑ i, ∑ j, |v i| * ε * |v j| := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM i j) (abs_nonneg _))
      (abs_nonneg _)
  have h2 : ∑ i, ∑ j, |v i| * ε * |v j| = ε * (∑ j, |v j|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : (∑ j, |v j|) ^ 2 ≤ q * ∑ j, v j ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |v j|)
    simpa only [sq_abs, Finset.card_univ, Fintype.card_fin] using this
  calc |v ⬝ᵥ (M *ᵥ v)| ≤ ε * (∑ j, |v j|) ^ 2 := h1.trans_eq h2
    _ ≤ ε * (q * ∑ j, v j ^ 2) := mul_le_mul_of_nonneg_left h3 hε
    _ = q * ε * ∑ j, v j ^ 2 := by ring

/-- The Gram matrix on the columns of a list changes by at most `k₁e^{−u²/2}`, §25.3
[sub:common-path-3]. -/
theorem gram_host (B : ℝ) (hB : 0 < B) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    ∀ (L k np : ℕ) [NeZero L] [NeZero np], k = glueCount u B L → 4 ≤ k →
    np = 6 * Host.tileLen L k → ∀ (K β : ℝ) (w : ℂ) (𝔟 : ℝ) (c : PrimCst) (Mo : ℕ) (am ap : ℝ)
      (ι : Tl k → Type) (kk : ∀ a, ι a → ℕ) (S₀ : ∀ a i, Matrix (Site np) (Fin (kk a i)) ℝ)
      (H : Matrix (Site L) (Site L) ℂ) (Hp : Tl k → Matrix (Site np) (Site np) ℂ)
      (νp : Tl k → Site np → ℂ) (ν : Site L → ℂ), 𝔟 ^ (-c.ϑ) ≤ 1 / 16 →
    HostIn L k np (glueM u B ^ 100) K β w 𝔟 c Mo am ap S₀ H Hp νp →
    HostRoot L k np (glueM u B ^ 100) β w (1 / 4) H νp ν →
    ∀ (a : Tl k) (q : ℕ) (S : Matrix (Site L) (Fin q) ℝ), (∀ x j, 0 ≤ S x j) →
    (∀ j, ∑ x, S x j = 1) →
    (∀ x j, S x j ≠ 0 → Host.NearTile L k (ix a) (Host.tileLen L k / 4) x) → ∀ v : Fin q → ℝ,
      |v ⬝ᵥ (srcGram (Host.resp K β H ν) S *ᵥ v) -
          v ⬝ᵥ (srcGram (Host.resp K β (Hp a) (νp a)) (primList L k np a S) *ᵥ v)| ≤
        q * Real.exp (-(u ^ 2 / 2)) * ∑ j, v j ^ 2 := by
  refine ⟨2, by norm_num, ?_⟩
  intro u hu L k np _ _ hk hk4 hnp K β w 𝔟 c Mo am ap ι kk S₀ H Hp νp ν h𝔟 hin hroot a q S
    h0 h1 hn v
  have hZu := (gram_scale hu hB hk hk4).1
  have hw : ∀ j x, S x j ≠ 0 → Host.inWindow L k (ix a) x := fun j x hx =>
    Host.window_depth hk4 (ρ := 0) (hn x j hx) (by omega) x (by rw [gram_dist_self])
  have push : ∀ j (g : Site np → ℝ), ∑ y, primList L k np a S y j * g y =
      ∑ x, S x j * g (Host.primEmb L k np (ix a) x) := fun j g => by
    simpa only [smul_eq_mul] using gram_push L k np a S j (hw j) g
  rw [← dotProduct_sub, ← sub_mulVec]
  refine gram_form_le (Real.exp_pos _).le (fun i j => ?_) v
  simp only [srcGram, Host.resp]
  set G := Host.green H β ν with hG
  set G' := Host.green (Hp a) β (νp a) with hG'
  set e := Host.primEmb L k np (ix a) with he
  have e1 : ((primList L k np a S)ᵀ * G'.map Complex.im * primList L k np a S) i j =
      ∑ x, S x i * ∑ y, S y j * (G' (e x) (e y)).im := by
    rw [gram_entry, push i]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.map_apply]
    rw [push j]
  rw [Matrix.sub_apply, e1, gram_entry, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have row : ∀ x, |(S x i * ∑ y, S y j * (G.map Complex.im) x y) -
      (S x i * ∑ y, S y j * (G' (e x) (e y)).im)| ≤ S x i * Real.exp (-(u ^ 2 / 2)) := by
    intro x
    rw [← mul_sub, abs_mul, abs_of_nonneg (h0 x i), ← Finset.sum_sub_distrib]
    rcases eq_or_ne (S x i) 0 with hx | hx
    · rw [hx, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (h0 x i)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum : ∑ y, S y j * Real.exp (-(u ^ 2 / 2)) = Real.exp (-(u ^ 2 / 2)) := by
      rw [← Finset.sum_mul, h1 j, one_mul]
    refine (Finset.sum_le_sum (g := fun y => S y j * Real.exp (-(u ^ 2 / 2)))
      fun y _ => ?_).trans_eq hsum
    rw [Matrix.map_apply, ← mul_sub, abs_mul, abs_of_nonneg (h0 y j)]
    rcases eq_or_ne (S y j) 0 with hy | hy
    · rw [hy, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (h0 y j)
    rw [← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans ?_
    refine (gram_compare hu hB hk hk4 hnp h𝔟 hin hroot a (hn x i hx) (hw j y hy)).trans ?_
    exact Real.exp_le_exp.2 (by nlinarith)
  refine (Finset.sum_le_sum fun x _ => row x).trans_eq ?_
  rw [← Finset.sum_mul, h1 i, one_mul]

/-! ### The list output on the host -/

/-- Ward's identity `G* diag(βy) G = Im G` at a positive root of a real symmetric matrix. -/
private theorem gram_ward {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H)
    {β : ℝ} (hβ : 0 ≤ β) {ν : Site l → ℂ} (hν : IsPositiveRoot H 0 β ν) :
    (Host.green H β ν)ᴴ * (diagonal (fun x => ((Real.sqrt (β * (ν x).im) : ℝ) : ℂ)) *
        diagonal (fun x => ((Real.sqrt (β * (ν x).im) : ℝ) : ℂ))) * Host.green H β ν =
      ((Host.green H β ν).map Complex.im).map Complex.ofReal := by
  set G := Host.green H β ν with hG
  set P := fieldPencil H 0 β ν with hP
  have hPG : P * G = 1 := Matrix.mul_nonsing_inv _ hν.1
  have hsym : Gᵀ = G := gram_green_symm hH β ν
  have h2 : Pᴴ - P = (2 * Complex.I) • (diagonal (fun x => ((Real.sqrt (β * (ν x).im) : ℝ) : ℂ)) *
      diagonal (fun x => ((Real.sqrt (β * (ν x).im) : ℝ) : ℂ))) := by
    have e1 : Pᴴ = H - (β : ℂ) • diagonal (star ν) := by
      rw [hP]
      simp only [fieldPencil, Complex.ofReal_zero, zero_smul, sub_zero, conjTranspose_sub,
        conjTranspose_smul, diagonal_conjTranspose, hH.1.eq, Complex.star_def, Complex.conj_ofReal]
    have e2 : P = H - (β : ℂ) • diagonal ν := by
      rw [hP]
      simp only [fieldPencil, Complex.ofReal_zero, zero_smul, sub_zero]
    rw [e1, e2, diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      have hs : ((Real.sqrt (β * (ν a).im) : ℝ) : ℂ) * (Real.sqrt (β * (ν a).im) : ℂ) =
          (β : ℂ) * ((ν a).im : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hβ (hν.2.2 a).le),
          Complex.ofReal_mul]
      simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, Pi.star_apply,
        Complex.star_def, hs]
      have hc : ν a - (starRingEnd ℂ) (ν a) = 2 * ((ν a).im : ℂ) * Complex.I := by
        rw [Complex.sub_conj]
        push_cast
        ring
      linear_combination (β : ℂ) * hc
    · simp [hab]
  have h3 : Gᴴ * (Pᴴ - P) * G = G - Gᴴ := by
    have h4 : Gᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul, hPG, conjTranspose_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, h4, Matrix.one_mul, Matrix.mul_assoc Gᴴ P G, hPG,
      Matrix.mul_one]
  rw [h2, Matrix.mul_smul, Matrix.smul_mul] at h3
  ext a b
  have h5 := congrFun (congrFun h3 a) b
  have h6 : Gᴴ a b = (starRingEnd ℂ) (G a b) := by
    have h7 : G b a = G a b := congrFun (congrFun hsym a) b
    rw [conjTranspose_apply, h7, Complex.star_def]
  rw [Matrix.smul_apply, Matrix.sub_apply, h6, Complex.sub_conj, smul_eq_mul] at h5
  rw [Matrix.map_apply, Matrix.map_apply]
  have h8 : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine mul_left_cancel₀ h8 (h5.trans ?_)
  push_cast
  ring

/-- A Hermitian matrix whose form is positive has a real matrix `T` with `TᵗMT = 1`. -/
private theorem gram_root {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.IsHermitian) {s : ℝ}
    (hs : 0 < s) (h : ∀ v : Fin r → ℝ, s * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) :
    ∃ T : Matrix (Fin r) (Fin r) ℝ, Tᵀ * M * T = 1 := by
  have hpos : ∀ i, 0 < hM.eigenvalues i := by
    intro i
    have h1 := h (hM.eigenvectorBasis i).ofLp
    rw [hM.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul] at h1
    have h2 : (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis i).ofLp = 1 := by
      have h3 := hM.eigenvectorBasis.orthonormal.1 i
      have h4 := real_inner_self_eq_norm_sq (hM.eigenvectorBasis i)
      rw [h3, one_pow, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h4
      exact h4
    rw [h2, mul_one, mul_one] at h1
    exact hs.trans_le h1
  set U : Matrix (Fin r) (Fin r) ℝ := (hM.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ) with hU
  have hd : Uᵀ * M * U = diagonal hM.eigenvalues := by
    have h1 := hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, ← hU] at h1
    rw [h1]
    congr 1
  set D : Matrix (Fin r) (Fin r) ℝ := diagonal fun i => (Real.sqrt (hM.eigenvalues i))⁻¹ with hD
  refine ⟨U * D, ?_⟩
  have e : (U * D)ᵀ * M * (U * D) = Dᵀ * (Uᵀ * M * U) * D := by
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, hd, hD, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  have h1 : Real.sqrt (hM.eigenvalues i) ≠ 0 := (Real.sqrt_pos.2 (hpos i)).ne'
  have h2 := Real.mul_self_sqrt (hpos i).le
  field_simp
  linear_combination -h2

/-- The form of `BᵗAB` at `v` is the form of `A` at `Bv`. -/
private theorem gram_quad {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℝ)
    (B : Matrix m n ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((Bᵀ * A * B) *ᵥ v) = (B *ᵥ v) ⬝ᵥ (A *ᵥ (B *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- A bound of the square norms of a real matrix holds on complex vectors. -/
private theorem gram_cplx {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {C : ℝ}
    (h : ∀ v : n → ℝ, ∑ i, (A *ᵥ v) i ^ 2 ≤ C * ∑ j, v j ^ 2) (w : n → ℂ) :
    ∑ i, ‖(A.map Complex.ofReal *ᵥ w) i‖ ^ 2 ≤ C * ∑ j, ‖w j‖ ^ 2 := by
  have sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : ∀ i, ((A.map Complex.ofReal *ᵥ w) i).re = (A *ᵥ fun j => (w j).re) i := fun i => by
    simp only [mulVec, dotProduct, map_apply, Complex.re_sum, Complex.re_ofReal_mul]
  have him : ∀ i, ((A.map Complex.ofReal *ᵥ w) i).im = (A *ᵥ fun j => (w j).im) i := fun i => by
    simp only [mulVec, dotProduct, map_apply, Complex.im_sum, Complex.im_ofReal_mul]
  simp only [sq, hre, him, Finset.sum_add_distrib, mul_add]
  exact add_le_add (h _) (h _)

/-- `‖√(βy) g‖⁴` over the mass `(β/K)y²` is `βK‖g‖⁴`. -/
private theorem gram_mass {β K y : ℝ} (hβ : 0 < β) (hK : 0 < K) (hy : 0 < y) (g : ℂ) :
    ‖((Real.sqrt (β * y) : ℝ) : ℂ) * g‖ ^ 4 / (β / K * y ^ 2) = β * K * ‖g‖ ^ 4 := by
  have h : Real.sqrt (β * y) ^ 4 = (β * y) ^ 2 := by
    rw [show Real.sqrt (β * y) ^ 4 = (Real.sqrt (β * y) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (mul_nonneg hβ.le hy.le)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, h]
  field_simp

/-- A fourth power moves by at most `4M³e` when its base moves by at most `e`. -/
private theorem gram_fourth {a b M e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M) (hbM : b ≤ M)
    (he : 0 ≤ e) (h : a - b ≤ e) : a ^ 4 ≤ b ^ 4 + 4 * M ^ 3 * e := by
  have hM : 0 ≤ M := ha.trans haM
  rcases le_total a b with hab | hab
  · have h1 := pow_le_pow_left₀ ha hab 4
    have h2 : 0 ≤ 4 * M ^ 3 * e := by positivity
    linarith
  have h3 : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * M ^ 3 := by
    have e1 : a ^ 2 * b ≤ M ^ 2 * M :=
      mul_le_mul (pow_le_pow_left₀ ha haM 2) hbM hb (by positivity)
    have e2 : a * b ^ 2 ≤ M * M ^ 2 :=
      mul_le_mul haM (pow_le_pow_left₀ hb hbM 2) (by positivity) hM
    have e3 := pow_le_pow_left₀ ha haM 3
    have e4 := pow_le_pow_left₀ hb hbM 3
    linear_combination e1 + e2 + e3 + e4
  have h4 : (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) ≤ e * (4 * M ^ 3) :=
    mul_le_mul h h3 (by positivity) he
  linear_combination h4

/-- The errors of the fourth norm, on the window and outside it, are at most `e^{−Z/2}`. -/
private theorem gram_tail {Z P n : ℝ} (hZ : (2 : ℝ) ^ 200 ≤ Z) (hP : P ≤ 29 * Z)
    (hn0 : 0 ≤ n) (hn : n ≤ 324 * Z ^ 102) :
    P * (n * (256 * Z ^ 3 * Real.exp (-Z)) + 64 * Z ^ 4 * Real.exp (-(10 * Z ^ 32))) ≤
      Real.exp (-(Z / 2)) := by
  have hZ8 : (10 : ℝ) ^ 8 ≤ Z := le_trans (by norm_num) hZ
  have hZ0 : 0 < Z := lt_of_lt_of_le (by norm_num) hZ8
  have hZ1 : 1 ≤ Z := le_trans (by norm_num) hZ8
  have hexp : ∀ m : ℕ, Z ^ m ≤ Real.exp (m * Z) := fun m => by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hZ0.le (by linarith [Real.add_one_le_exp Z]) m
  have h32 : 7 * Z ≤ 10 * Z ^ 32 := by
    have h : Z ≤ Z ^ 32 := le_self_pow₀ hZ1 (by norm_num)
    linarith
  have hA : P * (n * (256 * Z ^ 3 * Real.exp (-Z))) ≤ Z ^ 108 * Real.exp (-Z) := by
    have h1 : P * (n * (256 * Z ^ 3)) ≤ 29 * Z * (324 * Z ^ 102 * (256 * Z ^ 3)) :=
      mul_le_mul hP (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)
        (by positivity)
    have h2 : 29 * Z * (324 * Z ^ 102 * (256 * Z ^ 3)) ≤ Z ^ 108 := by
      have e : 29 * Z * (324 * Z ^ 102 * (256 * Z ^ 3)) = 2405376 * Z ^ 106 := by ring
      have h3 : (2405376 : ℝ) ≤ Z ^ 2 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hZ8 2)
      rw [e, show Z ^ 108 = Z ^ 2 * Z ^ 106 by rw [← pow_add]]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have e : P * (n * (256 * Z ^ 3 * Real.exp (-Z))) =
        P * (n * (256 * Z ^ 3)) * Real.exp (-Z) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
  have hC : P * (64 * Z ^ 4 * Real.exp (-(10 * Z ^ 32))) ≤ Real.exp (-Z) := by
    have h1 : P * (64 * Z ^ 4) ≤ Z ^ 6 := by
      have h2 : P * (64 * Z ^ 4) ≤ 29 * Z * (64 * Z ^ 4) :=
        mul_le_mul_of_nonneg_right hP (by positivity)
      have e : 29 * Z * (64 * Z ^ 4) = 1856 * Z ^ 5 := by ring
      have h3 : (1856 : ℝ) * Z ^ 5 ≤ Z ^ 6 := by
        rw [pow_succ' Z 5]
        exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) hZ8) (by positivity)
      linarith
    have e : P * (64 * Z ^ 4 * Real.exp (-(10 * Z ^ 32))) =
        P * (64 * Z ^ 4) * Real.exp (-(10 * Z ^ 32)) := by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_right (h1.trans (hexp 6)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  have h109 : Z ^ 109 ≤ Real.exp (Z / 2) := by
    have hs : (436 : ℝ) ≤ Real.sqrt Z := by
      refine Real.le_sqrt_of_sq_le (le_trans (by norm_num) hZ8)
    have hl : Real.log Z ≤ 2 * Real.sqrt Z := by
      have h := Real.log_le_rpow_div hZ0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at h
      linarith
    have hss := Real.mul_self_sqrt hZ0.le
    have h2 : 109 * Real.log Z ≤ Z / 2 := by
      have h3 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg Z)
      linarith
    have e : Z ^ 109 = Real.exp (109 * Real.log Z) := by
      rw [show (109 : ℝ) = ((109 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hZ0]
    rw [e]
    exact Real.exp_le_exp.2 h2
  have h1 : (1 : ℝ) ≤ Z ^ 108 := one_le_pow₀ hZ1
  have hsum : Z ^ 108 * Real.exp (-Z) + Real.exp (-Z) ≤ Z ^ 109 * Real.exp (-Z) := by
    have h2 : Z ^ 108 + 1 ≤ Z ^ 109 := by
      have h3 : 2 * Z ^ 108 ≤ Z ^ 109 := by
        rw [pow_succ' Z 108]
        exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) hZ8) (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-Z)).le
    linarith
  have hlast : Z ^ 109 * Real.exp (-Z) ≤ Real.exp (-(Z / 2)) := by
    refine (mul_le_mul_of_nonneg_right h109 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  rw [mul_add]
  exact (add_le_add hA hC).trans (hsum.trans hlast)

/-- `u²Cw e^{−u²/2} ≤ 1/20` once `u ≥ 320Cw`. -/
private theorem gram_small {u C : ℝ} (hu : 1 ≤ u) (h : 320 * C ≤ u) :
    u ^ 2 * C * Real.exp (-(u ^ 2 / 2)) ≤ 1 / 20 := by
  have h1 : u ^ 2 / 4 ≤ Real.exp (u ^ 2 / 4) := by linarith [Real.add_one_le_exp (u ^ 2 / 4)]
  have h2 : (u ^ 2 / 4) ^ 2 ≤ Real.exp (u ^ 2 / 2) := by
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans_eq ?_
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  have h3 : 320 * C ≤ u ^ 2 := h.trans (le_self_pow₀ hu two_ne_zero)
  have h4 : u ^ 2 * (320 * C) ≤ u ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
  linear_combination (1 / 20 : ℝ) * h2 + (1 / 320 : ℝ) * h4

/-- (20.5) [eq:L6] passes to the host for all lists at once: the coefficient matrix is corrected by
the inverse root of its Gram matrix on the host. -/
theorem listOut_host (B : ℝ) (hB : 0 < B) (c : PrimCst) (hc : c.Ok) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ u : ℝ, u₀ ≤ u → ∀ (L k np : ℕ) [NeZero L] [NeZero np], k = glueCount u B L → 4 ≤ k →
    np = 6 * Host.tileLen L k → ∀ (K β : ℝ) (w : ℂ) (Mo : ℕ) (am ap : ℝ) (ι : Tl k → Type)
      (kk : ∀ a, ι a → ℕ) (S : ∀ a i, Matrix (Site L) (Fin (kk a i)) ℝ)
      (H : Matrix (Site L) (Site L) ℂ)
      (Hp : Tl k → Matrix (Site np) (Site np) ℂ) (νp : Tl k → Site np → ℂ) (ν : Site L → ℂ),
    HostIn L k np (glueM u B ^ 100) K β w (glueBase u) c Mo am ap
      (fun a i => primList L k np a (S a i)) H Hp νp →
    HostRoot L k np (glueM u B ^ 100) β w (1 / 4) H νp ν → ∀ (a : Tl k) (i : ι a),
    (kk a i : ℝ) ≤ u → (∀ x j, 0 ≤ S a i x j) → (∀ j, ∑ x, S a i x j = 1) →
    (∀ x j, S a i x j ≠ 0 → Host.NearTile L k (ix a) (Host.tileLen L k / 4) x) →
      ListOut (Host.resp K β H ν) (S a i) c.cw (2 * c.Cw) := by
  obtain ⟨ug, -, Hg⟩ := gram_host B hB
  have hCw : 0 < c.Cw := hc.last.2.2.2
  have hϑ : 0 < c.ϑ := hc.last.1
  refine ⟨max (max (max 2 ug) (320 * c.Cw)) ((16 : ℝ) ^ (10000 / c.ϑ)),
    le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro u hu L k np _ _ hk hk4 hnp K β w Mo am ap ι kk S H Hp νp ν hin hroot a i hq h0 h1 hn
  have hu2 : 2 ≤ u :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hu))
  have huC : 320 * c.Cw ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have h𝔟 : glueBase u ^ (-c.ϑ) ≤ 1 / 16 := by
    have hu0 : 0 < u := by linarith
    have h16 : (16 : ℝ) ≤ u ^ (c.ϑ / 10000) := by
      have h := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hu)
        (show (0 : ℝ) ≤ c.ϑ / 10000 by positivity)
      rw [← Real.rpow_mul (by norm_num)] at h
      have e : 10000 / c.ϑ * (c.ϑ / 10000) = 1 := by field_simp
      rwa [e, Real.rpow_one] at h
    have e : glueBase u ^ (-c.ϑ) = (u ^ (c.ϑ / 10000))⁻¹ := by
      unfold glueBase
      rw [← Real.rpow_mul hu0.le, ← Real.rpow_neg hu0.le]
      congr 1
      ring
    rw [e, one_div]
    exact inv_anti₀ (by norm_num) h16
  have hug : ug ≤ u :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hu))
  have hgram := Hg u hug L k np hk hk4 hnp K β w (glueBase u) c Mo am ap ι kk _ H Hp νp ν h𝔟
    hin hroot a (kk a i) (S a i) h0 h1 hn
  obtain ⟨hZu, hZ2, hNlo, hNup, -, hkL⟩ := gram_scale hu2 hB hk hk4
  have hlist := (hin.prim a).lists i
  set n := kk a i with hndef
  set T₀ := S a i with hT₀
  set d := Host.resp K β H ν with hd
  set d' := Host.resp K β (Hp a) (νp a) with hd'
  set S' := primList L k np a T₀ with hS'
  obtain ⟨r, B₀, hr, hB₀, -, hG₀, hF⟩ := hlist
  -- the Gram matrix on the host
  have hquad : ∀ (l : ℕ) [NeZero l] (e : RespData l) (X : Matrix (Site l) (Fin n) ℝ)
      (Y : Matrix (Fin n) (Fin r) ℝ), srcGram e (X * Y) = Yᵀ * srcGram e X * Y := by
    intro l _ e X Y
    simp only [srcGram, transpose_mul, Matrix.mul_assoc]
  set A := srcGram d T₀ with hA
  set A' := srcGram d' S' with hA'
  have hGsym : d.Gᵀ = d.G := by
    simp only [hd, Host.resp]
    exact gram_green_symm hin.host.1 β ν
  have hAsym : Aᵀ = A := by
    have h : (d.G.map Complex.im)ᵀ = d.G.map Complex.im := by rw [← transpose_map, hGsym]
    simp only [hA, srcGram, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]
  set M := B₀ᵀ * A * B₀ with hM
  have hMh : M.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hM]
    simp only [transpose_mul, transpose_transpose, hAsym, Matrix.mul_assoc]
  have hM' : B₀ᵀ * A' * B₀ = 1 := by rw [hA', ← hquad np d' S' B₀]; exact hG₀
  set δ := u * c.Cw * Real.exp (-(u ^ 2 / 2)) with hδ
  have hsmall := gram_small (by linarith) huC
  have hδ20 : δ ≤ 1 / 20 := by
    refine le_trans ?_ hsmall
    rw [hδ]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hCw.le) (Real.exp_pos _).le
    exact le_self_pow₀ (by linarith) two_ne_zero
  have hdot : ∀ {m : ℕ} (v : Fin m → ℝ), v ⬝ᵥ v = ∑ j, v j ^ 2 := fun v =>
    Finset.sum_congr rfl fun j _ => (sq (v j)).symm
  have hlow : ∀ v : Fin r → ℝ, 19 / 20 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
    intro v
    have e1 : v ⬝ᵥ v = (B₀ *ᵥ v) ⬝ᵥ (A' *ᵥ (B₀ *ᵥ v)) := by
      rw [← gram_quad, hM', one_mulVec]
    have e2 : v ⬝ᵥ (M *ᵥ v) = (B₀ *ᵥ v) ⬝ᵥ (A *ᵥ (B₀ *ᵥ v)) := by rw [hM, gram_quad]
    have h2 := hgram (B₀ *ᵥ v)
    rw [← e1, ← e2] at h2
    have h3 : (n : ℝ) * Real.exp (-(u ^ 2 / 2)) * ∑ j, (B₀ *ᵥ v) j ^ 2 ≤ δ * (v ⬝ᵥ v) := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le) (hB₀ v)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_
      rw [hδ, hdot]
      ring
    have h4 := (abs_le.1 (h2.trans h3)).1
    have h5 : 0 ≤ v ⬝ᵥ v := by
      rw [hdot]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h6 := mul_le_mul_of_nonneg_right hδ20 h5
    linarith
  obtain ⟨T, hT⟩ := gram_root hMh (by norm_num) hlow
  have hTn : ∀ v : Fin r → ℝ, ∑ j, (T *ᵥ v) j ^ 2 ≤ 20 / 19 * ∑ j, v j ^ 2 := by
    intro v
    have h2 := hlow (T *ᵥ v)
    rw [← gram_quad, hT, one_mulVec, hdot, hdot] at h2
    linarith
  have hGram : srcGram d (T₀ * (B₀ * T)) = 1 := by
    have e : (B₀ * T)ᵀ * A * (B₀ * T) = Tᵀ * M * T := by
      simp only [hM, transpose_mul, Matrix.mul_assoc]
    have e' : srcGram d (T₀ * (B₀ * T)) = (B₀ * T)ᵀ * A * (B₀ * T) := by
      simp only [hA, srcGram, transpose_mul, Matrix.mul_assoc]
    rw [e', e, hT]
  have hβ : 0 < β := hin.scale.1
  have hy : ∀ x, d.y x = (ν x).im := fun x => by simp only [hd, Host.resp, RespData.y]
  refine ⟨r, B₀ * T, hr, fun v => ?_, ?_, hGram, fun v => ?_⟩
  · rw [← mulVec_mulVec]
    refine (hB₀ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hTn v) hCw.le).trans ?_
    have h5 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := mul_nonneg hCw.le h5
    linarith
  · set X := T₀ * (B₀ * T) with hX
    have hW := gram_ward hin.host.1 hβ.le hroot.root
    set D : Matrix (Site L) (Site L) ℂ :=
      diagonal (fun x => ((Real.sqrt (β * (ν x).im) : ℝ) : ℂ)) with hD
    have hU : srcU d X = D * d.G * X.map Complex.ofReal := by
      simp only [srcU, hD, hy]
      simp only [hd, Host.resp]
    have hDH : Dᴴ = D := by
      rw [hD, diagonal_conjTranspose]
      congr 1
      funext x
      simp [Complex.conj_ofReal]
    have hXH : (X.map Complex.ofReal)ᴴ = Xᵀ.map Complex.ofReal := by
      ext x z
      simp [Complex.conj_ofReal]
    have hdG : d.G = Host.green H β ν := by simp only [hd, Host.resp]
    have e : (srcU d X)ᴴ * srcU d X = Xᵀ.map Complex.ofReal *
        ((Host.green H β ν)ᴴ * (D * D) * Host.green H β ν) * X.map Complex.ofReal := by
      rw [hU, hdG]
      simp only [conjTranspose_mul, hDH, hXH, Matrix.mul_assoc]
    rw [e, hW, ← hdG]
    change Xᵀ.map Complex.ofRealHom * (d.G.map Complex.im).map Complex.ofRealHom *
      X.map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    change (srcGram d X).map Complex.ofRealHom = 1
    rw [hGram, Matrix.map_one _ (map_zero _) (map_one _)]
  · -- the fourth norm
    classical
    set Z := glueM u B ^ 100 with hZdef
    have hZ : (10000 : ℝ) ≤ Z := le_trans (by norm_num) hZ2
    have hZ0 : 0 < Z := by linarith
    set N := Host.tileLen L k with hNdef
    have hK : 0 < K := by
      have h := hin.scale.2.2.1
      rw [le_div_iff₀ hβ] at h
      linarith
    set G := Host.green H β ν with hG
    set G' := Host.green (Hp a) β (νp a) with hG'
    set e := Host.primEmb L k np (ix a) with he
    have him : ∀ (z : ℂ) (s : ℝ), ‖z - w‖ ≤ s → s ≤ 1 / 2 → 1 / 2 ≤ z.im := by
      intro z s h hs
      have h' := (Complex.abs_im_le_norm (z - w)).trans (h.trans hs)
      rw [Complex.sub_im, hin.center] at h'
      have := (abs_le.1 h').1
      linarith
    have hν2 : ∀ x, 1 / 2 ≤ (ν x).im := fun x => him _ _ (hroot.near x) (by norm_num)
    have hνp2 : ∀ x, 1 / 2 ≤ (νp a x).im := fun x =>
      him _ _ (((hin.prim a).near x).trans h𝔟) (by norm_num)
    obtain ⟨-, hdec⟩ := Host.green_decay hin.host.1 (le_trans (by norm_num) hZ) hin.host.2.1
      hin.host.2.2 hβ hin.scale.2.1 hν2
    obtain ⟨-, hdec'⟩ := Host.green_decay (hin.prim a).root.1 (le_trans (by norm_num) hZ)
      (hin.range a).1 (hin.range a).2 hβ hin.scale.2.1 hνp2
    obtain ⟨-, hgap⟩ := Host.green_gap hin.host.1.1 hβ hν2
    rw [← hG] at hdec hgap
    rw [← hG'] at hdec'
    have hβ4 : 4 / β ≤ 4 * Z := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hin.scale.2.1 (by norm_num)
    have h4β : 0 ≤ 4 / β := by positivity
    have hβK : β * K ≤ 29 * Z := by
      have hx : ν 0 = G 0 0 := by
        have := hroot.root.2.1 0
        simpa only [hG, Host.green] using this
      have h1 : 1 / 2 ≤ 4 / β := by
        refine (hν2 0).trans ((Complex.im_le_norm _).trans ?_)
        rw [hx]
        refine (hdec 0 0).trans (le_of_eq ?_)
        rw [gram_dist_self, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      have h2 : β ≤ 8 := by
        rw [le_div_iff₀ hβ] at h1
        linarith
      have h3 : β ^ 2 ≤ 64 := by nlinarith
      have h4 : β * K = β ^ 2 * (K / β) := by field_simp
      have h5 : β ^ 2 * (K / β) ≤ 64 * Z :=
        mul_le_mul h3 hin.scale.2.2.2 (le_trans zero_le_one hin.scale.2.2.1) (by norm_num)
      have h6 : β ≤ 16 / 3 := by
        have h7 : 3 / 4 ≤ (ν 0).im := by
          have h' := (Complex.abs_im_le_norm (ν 0 - w)).trans (hroot.near 0)
          rw [Complex.sub_im, hin.center] at h'
          have := (abs_le.1 h').1
          linarith
        have h8 : 3 / 4 ≤ 4 / β := by
          refine h7.trans ((Complex.im_le_norm _).trans ?_)
          rw [hx]
          refine (hdec 0 0).trans (le_of_eq ?_)
          rw [gram_dist_self, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
        rw [le_div_iff₀ hβ] at h8
        linarith
      have h9 : β ^ 2 ≤ (16 / 3) ^ 2 := pow_le_pow_left₀ hβ.le h6 2
      have h10 : β ^ 2 * (K / β) ≤ (16 / 3) ^ 2 * Z :=
        mul_le_mul h9 hin.scale.2.2.2 (le_trans zero_le_one hin.scale.2.2.1) (by norm_num)
      rw [h4]
      linarith
    set z : Fin r → ℂ := T.map Complex.ofReal *ᵥ v with hz
    set b : Fin n → ℂ := B₀.map Complex.ofReal *ᵥ z with hb
    set f : Site L → ℂ := T₀.map Complex.ofReal *ᵥ b with hf
    set f' : Site np → ℂ := S'.map Complex.ofReal *ᵥ b with hf'
    set g : Site L → ℂ := G *ᵥ f with hg
    set g' : Site np → ℂ := G' *ᵥ f' with hg'
    have hUg : ∀ x, (srcU d (T₀ * (B₀ * T)) *ᵥ v) x =
        ((Real.sqrt (β * (ν x).im) : ℝ) : ℂ) * g x := by
      intro x
      have e1 : (T₀ * (B₀ * T)).map Complex.ofReal =
          T₀.map Complex.ofReal * (B₀.map Complex.ofReal * T.map Complex.ofReal) := by
        change (T₀ * (B₀ * T)).map Complex.ofRealHom = T₀.map Complex.ofRealHom *
          (B₀.map Complex.ofRealHom * T.map Complex.ofRealHom)
        rw [Matrix.map_mul, Matrix.map_mul]
      have e2 : srcU d (T₀ * (B₀ * T)) *ᵥ v =
          diagonal (fun x => ((Real.sqrt (β * (ν x).im) : ℝ) : ℂ)) *ᵥ g := by
        have e3 : srcU d (T₀ * (B₀ * T)) =
            diagonal (fun x => ((Real.sqrt (β * (ν x).im) : ℝ) : ℂ)) * G *
              (T₀ * (B₀ * T)).map Complex.ofReal := by
          simp only [srcU, hy]
          simp only [hd, Host.resp, ← hG]
        rw [e3, e1, hg, hf, hb, hz]
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [e2, mulVec_diagonal]
    have hUg' : ∀ y, (srcU d' (S' * B₀) *ᵥ z) y =
        ((Real.sqrt (β * (νp a y).im) : ℝ) : ℂ) * g' y := by
      intro y
      have e1 : (S' * B₀).map Complex.ofReal =
          S'.map Complex.ofReal * B₀.map Complex.ofReal := by
        change (S' * B₀).map Complex.ofRealHom =
          S'.map Complex.ofRealHom * B₀.map Complex.ofRealHom
        rw [Matrix.map_mul]
      have e2 : srcU d' (S' * B₀) *ᵥ z =
          diagonal (fun y => ((Real.sqrt (β * (νp a y).im) : ℝ) : ℂ)) *ᵥ g' := by
        have e3 : srcU d' (S' * B₀) =
            diagonal (fun y => ((Real.sqrt (β * (νp a y).im) : ℝ) : ℂ)) * G' *
              (S' * B₀).map Complex.ofReal := by
          simp only [srcU, hd', Host.resp, RespData.y, ← hG']
        rw [e3, e1, hg', hf', hb]
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [e2, mulVec_diagonal]
    have hmass : ∀ x, d.mass x = β / K * (ν x).im ^ 2 := fun x => by
      simp only [hd, Host.resp, RespData.mass, RespData.h, RespData.y]
    have hmass' : ∀ y, d'.mass y = β / K * (νp a y).im ^ 2 := fun y => by
      simp only [hd', Host.resp, RespData.mass, RespData.h, RespData.y]
    have hL : ∑ x, ‖(srcU d (T₀ * (B₀ * T)) *ᵥ v) x‖ ^ 4 / d.mass x =
        β * K * ∑ x, ‖g x‖ ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hUg, hmass, gram_mass hβ hK (by linarith [hν2 x])]
    have hR : β * K * ∑ y, ‖g' y‖ ^ 4 ≤ c.Cw * (∑ j, ‖z j‖ ^ 2) ^ 2 := by
      refine le_trans (le_of_eq ?_) (hF z)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hUg', hmass', gram_mass hβ hK (by linarith [hνp2 y])]
    rw [hL]
    set W := ∑ j, ‖z j‖ ^ 2 with hWdef
    set V := ∑ j, ‖v j‖ ^ 2 with hVdef
    have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hWV : W ≤ 20 / 19 * V := gram_cplx hTn v
    -- the source
    set F := ∑ x, ‖f x‖ with hFdef
    have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hFb : F ≤ ∑ j, ‖b j‖ := by
      have h2 : ∀ x, ‖f x‖ ≤ ∑ j, T₀ x j * ‖b j‖ := by
        intro x
        simp only [hf, mulVec, dotProduct, map_apply]
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 x j)]
      refine (Finset.sum_le_sum fun x _ => h2 x).trans_eq ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, h1 j, one_mul]
    have hF2 : F ^ 2 ≤ n * (c.Cw * W) := by
      refine (pow_le_pow_left₀ hF0 hFb 2).trans ?_
      have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖b j‖)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (gram_cplx hB₀ z) (Nat.cast_nonneg _))
    have hsupp : ∀ x, f x ≠ 0 → Host.NearTile L k (ix a) (N / 4) x := by
      intro x hx
      simp only [hf, mulVec, dotProduct, map_apply] at hx
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact hn x j fun h => hj (by rw [h, Complex.ofReal_zero, zero_mul])
    have hw : ∀ j x, T₀ x j ≠ 0 → Host.inWindow L k (ix a) x := fun j x hx =>
      Host.window_depth hk4 (ρ := 0) (hn x j hx) (by rw [← hNdef]; omega) x
        (by rw [gram_dist_self])
    have hgx : ∀ x, g x = ∑ y, G x y * f y := fun x => by simp only [hg, mulVec, dotProduct]
    have hg'x : ∀ x, g' (e x) = ∑ y, G' (e x) (e y) * f y := by
      intro x
      have h2 : ∀ j, ∑ y, (S' y j : ℂ) * G' (e x) y = ∑ y, (T₀ y j : ℂ) * G' (e x) (e y) := by
        intro j
        simpa only [Complex.real_smul] using
          gram_push L k np a T₀ j (hw j) fun y => G' (e x) y
      have h3 : ∀ y, f' y = ∑ j, (S' y j : ℂ) * b j := fun y => by
        simp only [hf', mulVec, dotProduct, map_apply]
      have h4 : ∀ y, f y = ∑ j, (T₀ y j : ℂ) * b j := fun y => by
        simp only [hf, mulVec, dotProduct, map_apply]
      have h5 : g' (e x) = ∑ y, G' (e x) y * f' y := by simp only [hg', mulVec, dotProduct]
      have h6 : ∀ (m : ℕ) [NeZero m] (R : Matrix (Site m) (Fin n) ℝ) (κ : Site m → ℂ),
          ∑ y, κ y * ∑ j, (R y j : ℂ) * b j = ∑ j, (∑ y, (R y j : ℂ) * κ y) * b j := by
        intro m _ R κ
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring
      rw [h5]
      simp only [h3, h4]
      rw [h6 np S' fun y => G' (e x) y, h6 L T₀ fun y => G' (e x) (e y)]
      exact Finset.sum_congr rfl fun j _ => by rw [h2 j]
    have hsymG : ∀ x y, G x y = G y x := fun x y =>
      congrFun (congrFun (gram_green_symm hin.host.1 β ν) y) x
    have hsymG' : ∀ x y, G' x y = G' y x := fun x y =>
      congrFun (congrFun (gram_green_symm (hin.prim a).root.1 β (νp a)) y) x
    have hsum : ∀ (κ : Site L → ℂ) (M : ℝ), (∀ y, f y ≠ 0 → ‖κ y‖ ≤ M) →
        ‖∑ y, κ y * f y‖ ≤ M * F := by
      intro κ M hκ
      refine (norm_sum_le _ _).trans ?_
      rw [hFdef, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [norm_mul]
      rcases eq_or_ne (f y) 0 with h | h
      · rw [h, norm_zero, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hκ y h) (norm_nonneg _)
    have hexp1 : ∀ s : ℕ, Real.exp (-(Z ^ 8)⁻¹ * s) ≤ 1 := fun s => by
      refine Real.exp_le_one_iff.2 ?_
      rw [neg_mul]
      exact neg_nonpos.2 (by positivity)
    have h4Z : ∀ s : ℕ, 4 / β * Real.exp (-(Z ^ 8)⁻¹ * s) ≤ 4 * Z := fun s =>
      (mul_le_of_le_one_right h4β (hexp1 s)).trans hβ4
    set Win := Finset.univ.filter fun x : Site L => Host.inWindow L k (ix a) x with hWin
    have hin4 : ∀ x ∈ Win, ‖g x‖ ^ 4 ≤
        ‖g' (e x)‖ ^ 4 + 256 * Z ^ 3 * Real.exp (-Z) * F ^ 4 := by
      intro x hx
      have hxW : Host.inWindow L k (ix a) x := (Finset.mem_filter.1 hx).2
      have a1 : ‖g x‖ ≤ 4 * Z * F := by
        rw [hgx]
        exact hsum _ _ fun y _ => (hdec x y).trans (h4Z _)
      have a2 : ‖g' (e x)‖ ≤ 4 * Z * F := by
        rw [hg'x]
        exact hsum _ _ fun y _ => (hdec' (e x) (e y)).trans (h4Z _)
      have a3 : ‖g x - g' (e x)‖ ≤ Real.exp (-Z) * F := by
        rw [hgx, hg'x, ← Finset.sum_sub_distrib]
        simp only [← sub_mul]
        refine hsum _ _ fun y hy => ?_
        rw [hsymG, hsymG']
        exact gram_compare hu2 hB hk hk4 hnp h𝔟 hin hroot a (hsupp y hy) hxW
      refine (gram_fourth (norm_nonneg _) (norm_nonneg _) a1 a2 (by positivity)
        ((norm_sub_norm_le _ _).trans a3)).trans_eq ?_
      ring
    have hout : ∀ x ∉ Win, ‖g x‖ ≤ 4 * Z * Real.exp (-(5 * Z ^ 32)) * F := by
      intro x hx
      rw [hgx]
      refine hsum _ _ fun y hy => ?_
      rw [hsymG]
      refine (hdec y x).trans (mul_le_mul hβ4 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (by positivity))
      have hfar : N - N / 4 < Anderson2D.torusDist y x := by
        by_contra h
        refine hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        exact Host.window_depth hk4 (hsupp y hy) (by rw [← hNdef]; omega) x (not_lt.1 h)
      have h2 : N ≤ 2 * Anderson2D.torusDist y x := by omega
      have h3 : (N : ℝ) ≤ 2 * Anderson2D.torusDist y x := by exact_mod_cast h2
      have h5 : 5 * Z ^ 40 ≤ (Anderson2D.torusDist y x : ℝ) := by linarith
      have h6 : 5 * Z ^ 32 ≤ (Z ^ 8)⁻¹ * Anderson2D.torusDist y x := by
        rw [le_inv_mul_iff₀ (by positivity)]
        refine le_trans (le_of_eq ?_) h5
        ring
      rw [neg_mul]
      linarith
    have hl2 : ∑ x, ‖g x‖ ^ 2 ≤ 4 * Z ^ 2 * F ^ 2 := by
      refine (hgap f).trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity))
      · have h2 : 2 / β ≤ 2 * Z := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hin.scale.2.1 (by norm_num)
        refine (pow_le_pow_left₀ (by positivity) h2 2).trans_eq ?_
        ring
      · exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    have hInner : ∑ x ∈ Win, ‖g x‖ ^ 4 ≤
        (∑ y, ‖g' y‖ ^ 4) + Win.card * (256 * Z ^ 3 * Real.exp (-Z)) * F ^ 4 := by
      refine (Finset.sum_le_sum hin4).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      refine add_le_add ?_ (le_of_eq (by ring))
      have hinj : Set.InjOn e Win := fun x hx y hy h =>
        Host.primEmb_injOn hk4 hkL hnp (ix a) (Finset.mem_filter.1 hx).2
          (Finset.mem_filter.1 hy).2 h
      rw [← Finset.sum_image (f := fun y => ‖g' y‖ ^ 4) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => by positivity
    have hOuter : ∑ x ∈ Finset.univ.filter (fun x : Site L => ¬ Host.inWindow L k (ix a) x),
        ‖g x‖ ^ 4 ≤ 64 * Z ^ 4 * Real.exp (-(10 * Z ^ 32)) * F ^ 4 := by
      set τ := 4 * Z * Real.exp (-(5 * Z ^ 32)) * F with hτ
      have h2 : ∀ x ∈ Finset.univ.filter (fun x : Site L => ¬ Host.inWindow L k (ix a) x),
          ‖g x‖ ^ 4 ≤ τ ^ 2 * ‖g x‖ ^ 2 := by
        intro x hx
        have h3 := hout x fun h => (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 h).2
        rw [show ‖g x‖ ^ 4 = ‖g x‖ ^ 2 * ‖g x‖ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h3 2) (sq_nonneg _)
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _).trans hl2) (sq_nonneg _)).trans_eq ?_
      have h4 : Real.exp (-(10 * Z ^ 32)) = Real.exp (-(5 * Z ^ 32)) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hτ, h4]
      ring
    have hcard : (Win.card : ℝ) ≤ 324 * Z ^ 102 := by
      have h2 : Win.card ≤ np * np := by
        have h3 := Finset.card_le_card_of_injOn (s := Win) (t := Finset.univ) e
          (fun _ _ => Finset.mem_univ _) fun x hx y hy h =>
            Host.primEmb_injOn hk4 hkL hnp (ix a) (Finset.mem_filter.1 hx).2
              (Finset.mem_filter.1 hy).2 h
        simpa only [Finset.card_univ, Fintype.card_prod, ZMod.card] using h3
      have h4 : (Win.card : ℝ) ≤ (np : ℝ) * np := by exact_mod_cast h2
      have h5 : (np : ℝ) = 6 * N := by exact_mod_cast hnp
      rw [h5] at h4
      have h6 := pow_le_pow_left₀ (Nat.cast_nonneg N) hNup 2
      have e1 : (3 * Z ^ 51) ^ 2 = 9 * Z ^ 102 := by ring
      linarith
    have htail := gram_tail hZ2 hβK (Nat.cast_nonneg _) hcard
    have htotal : β * K * ∑ x, ‖g x‖ ^ 4 ≤
        c.Cw * W ^ 2 + Real.exp (-(Z / 2)) * F ^ 4 := by
      have h2 : ∑ x, ‖g x‖ ^ 4 ≤ (∑ y, ‖g' y‖ ^ 4) +
          (Win.card * (256 * Z ^ 3 * Real.exp (-Z)) +
            64 * Z ^ 4 * Real.exp (-(10 * Z ^ 32))) * F ^ 4 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x : Site L => Host.inWindow L k (ix a) x), ← hWin]
        linear_combination hInner + hOuter
      refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hβ.le hK.le)).trans ?_
      rw [mul_add, ← mul_assoc (β * K)]
      exact add_le_add hR (mul_le_mul_of_nonneg_right htail (by positivity))
    have herr : Real.exp (-(Z / 2)) * F ^ 4 ≤ 1 / 20 * (c.Cw * W ^ 2) := by
      have h2 : F ^ 4 ≤ (u * (c.Cw * W)) ^ 2 := by
        rw [show F ^ 4 = (F ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _)
          (hF2.trans (mul_le_mul_of_nonneg_right hq (mul_nonneg hCw.le hW0))) 2
      have h3 : Real.exp (-(Z / 2)) ≤ Real.exp (-(u ^ 2 / 2)) :=
        Real.exp_le_exp.2 (by linarith)
      refine (mul_le_mul h3 h2 (by positivity) (Real.exp_pos _).le).trans ?_
      have e1 : Real.exp (-(u ^ 2 / 2)) * (u * (c.Cw * W)) ^ 2 =
          u ^ 2 * c.Cw * Real.exp (-(u ^ 2 / 2)) * (c.Cw * W ^ 2) := by ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right hsmall (mul_nonneg hCw.le (sq_nonneg _))
    have hW2 : W ^ 2 ≤ (20 / 19 * V) ^ 2 := pow_le_pow_left₀ hW0 hWV 2
    have hlast := mul_le_mul_of_nonneg_left hW2 hCw.le
    have hpos : 0 ≤ c.Cw * V ^ 2 := mul_nonneg hCw.le (sq_nonneg _)
    linear_combination htotal + herr + (21 / 20 : ℝ) * hlast + (302 / 361 : ℝ) * hpos

/-! ### The Gram bound after the lift -/

/-- (17.3) [eq:W3] on the original columns after the lift, §25.3 [sub:common-path-3]: the kernels
are close in their imaginary parts, so the count of eigenvalues passes with half the constant. -/
theorem gramCount_lift (c' : ℝ) (hc : 0 < c') : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (l l' : ℕ) [NeZero l]
    [NeZero l'] (u : ℝ) (a₀ : ZMod l → ZMod l') (d : RespData l) (d' : RespData l'), u₀ ≤ u →
    (∀ x y, |(d.G x y).im - (d'.G (fibreSite a₀ x) (fibreSite a₀ y)).im| ≤ u ^ (-(2 : ℝ))) →
    d'.Gᵀ = d'.G → ∀ (q : ℕ) (S : Matrix (Site l) (Fin q) ℝ), (q : ℝ) ≤ u →
    (∀ x j, 0 ≤ S x j) → (∀ j, ∑ x, S x j = 1) → GramCount d' (pushList a₀ S) c' →
      GramCount d S (c' / 2) := by
  refine ⟨max 1 (2 / c'), le_max_left _ _, ?_⟩
  intro l l' _ _ u a₀ d d' hu hG hsym q S hq h0 h1 hcount hS
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hS' : (srcGram d' (pushList a₀ S)).IsHermitian := by
    have h : (d'.G.map Complex.im)ᵀ = d'.G.map Complex.im := by rw [← transpose_map, hsym]
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [srcGram, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]
  have hform : ∀ v : Fin q → ℝ, |v ⬝ᵥ (srcGram d S *ᵥ v) -
      v ⬝ᵥ (srcGram d' (pushList a₀ S) *ᵥ v)| ≤ q * u ^ (-(2 : ℝ)) * ∑ j, v j ^ 2 :=
    fun v => gram_lift hG h0 h1 v
  have hcl := count_lift hS hS' (t := c') hform
  have hloss : (q : ℝ) * u ^ (-(2 : ℝ)) ≤ c' / 2 := by
    rw [Real.rpow_neg hu0.le, Real.rpow_two, mul_inv_le_iff₀ (by positivity)]
    have h2 : 2 / c' ≤ u := (le_max_right _ _).trans hu
    rw [div_le_iff₀ hc] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 hu0.le
    linear_combination hq + (1 / 2 : ℝ) * h3
  have hmono : Fintype.card {i // c' - q * u ^ (-(2 : ℝ)) ≤ hS.eigenvalues i} ≤
      Fintype.card {i // c' / 2 ≤ hS.eigenvalues i} :=
    Fintype.card_subtype_mono _ _ fun i hi => le_trans (by linarith) hi
  have h4 := hcount hS'
  have h5 : (0 : ℝ) ≤ q / Real.log (2 + q) :=
    div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      linarith))
  have h6 := mul_le_mul_of_nonneg_right (show c' / 2 ≤ c' by linarith) h5
  exact h6.trans (h4.trans (by exact_mod_cast hcl.trans hmono))

end AndersonEdge
