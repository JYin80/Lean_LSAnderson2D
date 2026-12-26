module

public import Anderson2D.Assign.Defs
public import AndersonEdge.Lift.Scale
public import AndersonEdge.Warm.EdgeDefs
public import AndersonEdge.Warm.FreeRoot

/-!
# The numbers of the shared assignment and of the patching

§25.1 [sub:common-path-1] to §25.3 [sub:common-path-3]: the number `Z = u^{4B+200}` and its
hundredth root, the power of the side of a tile, the rejection exponent `H = C_H log u`, and the
closing of every row of exponents in the order `B`, `Z`, side of a tile, `D₁`, `u`.
-/

@[expose] public section

open Anderson2D Anderson2D.Free

noncomputable section

namespace AndersonEdge

/-- The number `Z = u^{4B+200}` of §25.3 [sub:common-path-3]. -/
def glueZ (u B : ℝ) : ℝ := u ^ (4 * B + 200)

/-- The hundredth root `M₁ = u^{B/25+2}` of `Z`, the size at which the patching of §25.3
[sub:common-path-3] is applied. -/
def glueM (u B : ℝ) : ℝ := u ^ (B / 25 + 2)

/-- The power `b₀ = 200.12B + 10006` of `u` in the side of a tile, §25.2 [sub:common-path-2]: `N` is
between `u^{b₀}` and `2u^{b₀}`, above `Z^{50}u⁵`. -/
def gluePow (B : ℝ) : ℝ := 200.12 * B + 10006

/-- The number of tiles on an axis of the polynomial lattice of side `L`, §25.2
[sub:common-path-2]. -/
def glueCount (u B : ℝ) (L : ℕ) : ℕ := Host.tileCount L (Host.tileTarget (glueM u B) 5003)

/-- The side `6N` of a periodic primary, §25.2 [sub:common-path-2]. -/
def glueSide (u B : ℝ) (L : ℕ) : ℕ := 6 * Host.tileLen L (glueCount u B L)

/-- The rejection exponent `H = C_H log u` with `C_H = 2^{20}(D₁ + 1)`, before (25.2) [eq:G96]. -/
def glueRej (D₁ u : ℝ) : ℝ := 2 ^ 20 * (D₁ + 1) * Real.log u

/-- The power `D_* = C_H + 1` of the failure of the tests of one primary, §25.2
[sub:common-path-2]. -/
def glueFail (D₁ : ℝ) : ℝ := 2 ^ 20 * (D₁ + 1) + 1

/-- The base `𝔟 = u^{1/10000}` of the primary squares, `A_b = 10⁴`, Proposition 19 [pr:warm]. -/
def glueBase (u : ℝ) : ℝ := u ^ (1 / 10000 : ℝ)

/-- `M₁^{100} = Z`, `M₁^{5003} = u^{b₀}`, and `Z^{50}u⁵ ≤ u^{b₀}`, §25.3 [sub:common-path-3]. -/
theorem glue_pow {u B : ℝ} (hu : 1 ≤ u) (hB : 0 ≤ B) :
    glueM u B ^ 100 = glueZ u B ∧ glueM u B ^ (5003 : ℝ) = u ^ gluePow B ∧
      glueZ u B ^ 50 * u ^ 5 ≤ u ^ gluePow B := by
  have hu0 : 0 < u := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold glueM glueZ
    rw [← Real.rpow_mul_natCast hu0.le]
    congr 1
    push_cast
    ring
  · unfold glueM gluePow
    rw [← Real.rpow_mul hu0.le]
    congr 1
    norm_num
    ring
  · unfold glueZ
    rw [← Real.rpow_mul_natCast hu0.le, ← Real.rpow_natCast u 5, ← Real.rpow_add hu0]
    refine Real.rpow_le_rpow_of_exponent_le hu ?_
    unfold gluePow
    norm_num
    linarith

/-- The constant of (17.1) at mass one half is at most `6.5464`. -/
private theorem glue_costConst_half_le : Host.costConst (1 / 2) ≤ 6.5464 := by
  unfold Host.costConst
  rw [one_div_one_div]
  have hs : Real.sqrt (2 * Real.log 2) ≤ 1.1775 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hx : (1 + Real.sqrt (2 * Real.log 2)) ^ 2 / 4 ≤ 1 + 0.1854 := by
    have h0 := Real.sqrt_nonneg (2 * Real.log 2)
    have := pow_le_pow_left₀ (by linarith)
      (show 1 + Real.sqrt (2 * Real.log 2) ≤ 2.1775 by linarith) 2
    norm_num at this ⊢
    linarith
  have he : Real.exp 0.1854 ≤ 1.2038 := by
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 4) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h1 := Real.exp_one_lt_d9
  calc 2 * Real.exp ((1 + Real.sqrt (2 * Real.log 2)) ^ 2 / 4)
      ≤ 2 * Real.exp (1 + 0.1854) := by gcongr
    _ = 2 * (Real.exp 1 * Real.exp 0.1854) := by rw [Real.exp_add]
    _ ≤ 2 * (2.7182818286 * 1.2038) := by gcongr
    _ ≤ 6.5464 := by norm_num

/-- The rows of exponents of §25.2 [sub:common-path-2] before (25.2) [eq:G96]: the failure
`u^{−D_*}` is below the first threshold, the forbidden mass of a group is at most one half, and the
bound `ε₁` of one position with at most `61 log u + 2` stages gives the factor `u^{−D₁}` for a
tile. -/
theorem glue_rejection (D₁ : ℝ) (hD : 0 < D₁) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    u ^ (-glueFail D₁) ≤ Real.exp (-glueRej D₁ u) / 2 ∧
      9 * Real.exp (-glueRej D₁ u / 2 ^ 19) ≤ 1 / 2 ∧
      Assign.epsM (glueRej D₁ u) 0 ≤ 3930 * u ^ (-(D₁ + 1)) ∧
      ∀ N : ℕ, (N : ℝ) ≤ 61 * Real.log u + 2 →
        N * Assign.epsM (glueRej D₁ u) 0 * (1 + Assign.epsM (glueRej D₁ u) 0) ^ N ≤ u ^ (-D₁) := by
  refine ⟨10 ^ 12, by norm_num, fun u hu => ?_⟩
  have hu12 : (1000000000000 : ℝ) ≤ u := le_trans (by norm_num) hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hexp : Real.exp (-glueRej D₁ u / 2 ^ 19) = u ^ (-(2 * (D₁ + 1))) := by
    rw [Real.rpow_def_of_pos hu0]
    congr 1
    unfold glueRej
    ring
  have h1 : u ^ (-glueFail D₁) ≤ Real.exp (-glueRej D₁ u) / 2 := by
    have e : u ^ (-glueFail D₁) = Real.exp (-glueRej D₁ u) * u⁻¹ := by
      rw [Real.rpow_def_of_pos hu0, ← Real.exp_log (inv_pos.2 hu0), ← Real.exp_add, Real.log_inv]
      congr 1
      unfold glueFail glueRej
      ring
    rw [e, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ two_pos (by linarith)) (Real.exp_pos _).le
  have h2 : 9 * Real.exp (-glueRej D₁ u / 2 ^ 19) ≤ 1 / 2 := by
    rw [hexp]
    have a1 : u ^ (-(2 * (D₁ + 1))) ≤ u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_neg_one] at a1
    have a2 : u⁻¹ ≤ 18⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    linarith
  have h3 : Assign.epsM (glueRej D₁ u) 0 ≤ 3930 * u ^ (-(D₁ + 1)) := by
    have hx : 0 ≤ u ^ (-(D₁ + 1)) := Real.rpow_nonneg hu0.le _
    have hsq : u ^ (-(2 * (D₁ + 1))) = (u ^ (-(D₁ + 1))) ^ 2 := by
      rw [← Real.rpow_mul_natCast hu0.le]
      congr 1
      push_cast
      ring
    have a1 : Real.sqrt (Host.costConst (1 / 2) * (9 * Real.exp (-glueRej D₁ u / 2 ^ 19))) ≤
        3930 / 512 * u ^ (-(D₁ + 1)) := by
      rw [hexp, hsq]
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by norm_num) hx, ?_⟩
      have a2 := mul_le_mul_of_nonneg_right glue_costConst_half_le
        (show 0 ≤ 9 * (u ^ (-(D₁ + 1))) ^ 2 by positivity)
      refine a2.trans ?_
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    unfold Assign.epsM
    refine (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans a1) (by norm_num)).trans
      (le_of_eq ?_)
    ring
  refine ⟨h1, h2, h3, fun N hN => ?_⟩
  have h0 : 0 ≤ Assign.epsM (glueRej D₁ u) 0 := by
    have hc : 0 ≤ Host.costConst (1 / 2) := by unfold Host.costConst; positivity
    unfold Assign.epsM
    exact mul_nonneg (by norm_num)
      (le_min (Real.sqrt_nonneg _) (mul_nonneg hc (Real.exp_pos _).le))
  generalize Assign.epsM (glueRej D₁ u) 0 = ε at h0 h3 ⊢
  have hX0 : 0 ≤ u ^ (-D₁) := Real.rpow_nonneg hu0.le _
  have hX1 : u ^ (-D₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
  have hsplit : u ^ (-(D₁ + 1)) = u ^ (-D₁) * u⁻¹ := by
    rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0]
    congr 1
    ring
  have hεX : ε ≤ 3930 * u⁻¹ * u ^ (-D₁) := h3.trans (le_of_eq (by rw [hsplit]; ring))
  have hε : ε ≤ 3930 * u⁻¹ := hεX.trans (mul_le_of_le_one_right (by positivity) hX1)
  have hsmall : (N : ℝ) * (3930 * u⁻¹) ≤ 1 / 2 := by
    have s0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
    have ss : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
    have s6 : (1000000 : ℝ) ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have hlog : Real.log u ≤ 2 * Real.sqrt u := by
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hu0)
      rw [Real.log_sqrt hu0.le] at this
      linarith
    have a1 : (N : ℝ) * 7860 ≤ u := by
      have := mul_le_mul_of_nonneg_right s6 s0
      linarith
    have a2 : (N : ℝ) * (3930 * u⁻¹) = (N : ℝ) * 7860 / u / 2 := by ring
    rw [a2]
    have a3 : (N : ℝ) * 7860 / u ≤ 1 := (div_le_one hu0).2 a1
    linarith
  have hNε : (N : ℝ) * ε ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg N)).trans hsmall
  have hNεX : (N : ℝ) * ε ≤ 1 / 2 * u ^ (-D₁) := by
    refine (mul_le_mul_of_nonneg_left hεX (Nat.cast_nonneg N)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall hX0
  have hpow : (1 + ε) ^ N ≤ 2 := by
    have a1 : (1 + ε) ^ N ≤ Real.exp ε ^ N :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) N
    rw [← Real.exp_natCast_mul] at a1
    have a2 := Real.exp_bound_div_one_sub_of_interval (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    norm_num at a2
    exact (a1.trans (Real.exp_le_exp.2 hNε)).trans (by norm_num; exact a2)
  calc (N : ℝ) * ε * (1 + ε) ^ N ≤ (1 / 2 * u ^ (-D₁)) * 2 :=
        mul_le_mul hNεX hpow (pow_nonneg (by linarith) _) (mul_nonneg (by norm_num) hX0)
    _ = u ^ (-D₁) := by ring

/-- The tiles of §25.2 [sub:common-path-2]: at least `u` and at most `e^{6T}` tiles on an axis, so
at most `e^{12T}` tiles, of side between `u^{b₀}` and `2u^{b₀}`. -/
theorem glue_tiles (cT B : ℝ) (hcT : 0 < cT) (hB : 0 < B) : ∃ u₀ : ℝ, 4 ≤ u₀ ∧
    ∀ (u T h : ℝ) (L : ℕ), u₀ ≤ u → Real.sqrt u ≤ T → T ≤ cT * u → u ^ (-(2 * B)) / 2 ≤ h →
    h ≤ 1 → Real.exp (4 * T) ≤ h * L → h * L ≤ Real.exp (6 * T) →
      u ≤ glueCount u B L ∧ 2 * glueCount u B L ≤ L ∧
      (glueCount u B L : ℝ) ^ 2 ≤ Real.exp (12 * T) ∧
      u ^ gluePow B ≤ Host.tileLen L (glueCount u B L) ∧
      (Host.tileLen L (glueCount u B L) : ℝ) ≤ 2 * u ^ gluePow B := by
  refine ⟨max 4 ((gluePow B + 2) ^ 4), le_max_left _ _, ?_⟩
  intro u T h L hu hsT _ hh hh1 h4 h6
  have hu4 : 4 ≤ u := (le_max_left _ _).trans hu
  have hub : (gluePow B + 2) ^ 4 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hb : 2 * B + 1 ≤ gluePow B := by unfold gluePow; norm_num; linarith
  have hb0 : 0 ≤ gluePow B := by linarith
  have hb1 : 1 ≤ gluePow B := by linarith
  have hh0 : 0 < h := lt_of_lt_of_le (half_pos (Real.rpow_pos_of_pos hu0 _)) hh
  -- the side of the lattice is larger than `4u^{b₀+1}`
  have hL : 4 * (u ^ gluePow B * u) ≤ L := by
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (Real.sqrt u) := ⟨_, rfl⟩
    have s0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
    have s2 : s ^ 2 = Real.sqrt u := by rw [hs, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have s4 : s ^ 4 = u := by
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, s2, Real.sq_sqrt hu0.le]
    have sb : gluePow B + 2 ≤ s :=
      le_of_pow_le_pow_left₀ (n := 4) (by norm_num) s0 (by rw [s4]; exact hub)
    have spos : 0 < s := by linarith
    have hlogu : Real.log u ≤ 4 * s := by
      have a1 := Real.log_le_sub_one_of_pos spos
      have a2 : Real.log u = 4 * Real.log s := by
        rw [← s4, Real.log_pow]
        norm_num
      linarith
    have hlog4 : Real.log 4 ≤ 4 := (Real.log_le_self (by norm_num))
    have hkey : Real.log 4 + Real.log u * (gluePow B + 1) ≤ 4 * T := by
      have a1 := mul_le_mul_of_nonneg_right hlogu (show 0 ≤ gluePow B + 1 by linarith)
      have a2 := mul_le_mul_of_nonneg_right sb s0
      have a3 : 1 ≤ s := by linarith
      have a4 : s * s = Real.sqrt u := by rw [← s2]; ring
      linarith
    have a1 : 4 * (u ^ gluePow B * u) = Real.exp (Real.log 4 + Real.log u * (gluePow B + 1)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.rpow_def_of_pos hu0,
        Real.rpow_add hu0, Real.rpow_one]
    rw [a1]
    refine (Real.exp_le_exp.2 hkey).trans (h4.trans ?_)
    exact mul_le_of_le_one_left (Nat.cast_nonneg L) hh1
  -- the target side of a tile
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = Host.tileTarget (glueM u B) 5003 := ⟨_, rfl⟩
  have hN₀e : N₀ = ⌈u ^ gluePow B⌉₊ := by
    rw [hN₀]
    unfold Host.tileTarget
    rw [(glue_pow hu1 hB.le).2.1]
  have hX : u ≤ u ^ gluePow B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hu1 hb1
  have N1 : u ^ gluePow B ≤ N₀ := hN₀e ▸ Nat.le_ceil _
  have N2 : (N₀ : ℝ) < u ^ gluePow B + 1 :=
    hN₀e ▸ Nat.ceil_lt_add_one (Real.rpow_nonneg hu0.le _)
  have N4 : 4 ≤ N₀ := by exact_mod_cast (hu4.trans hX).trans N1
  -- the number of tiles
  have hk : glueCount u B L = Host.tileCount L N₀ := by rw [hN₀]; rfl
  have hku : ⌈u⌉₊ ≤ glueCount u B L := by
    rw [hk]
    unfold Host.tileCount
    rw [Nat.le_div_iff_mul_le (by omega)]
    have a1 : (⌈u⌉₊ : ℝ) ≤ 2 * u := by
      have := Nat.ceil_lt_add_one hu0.le
      linarith
    have a2 : (N₀ : ℝ) ≤ 2 * u ^ gluePow B := by linarith
    have a3 := mul_le_mul a1 a2 (Nat.cast_nonneg _) (by linarith)
    have a4 : (⌈u⌉₊ : ℝ) * N₀ ≤ L := a3.trans (le_trans (le_of_eq (by ring)) hL)
    exact_mod_cast a4
  have hkr : u ≤ glueCount u B L := (Nat.le_ceil u).trans (by exact_mod_cast hku)
  have hk4 : 4 ≤ glueCount u B L := by exact_mod_cast hu4.trans hkr
  obtain ⟨t1, t2, -, t4⟩ := Host.tileLen_bounds (show 1 ≤ N₀ by omega) hk hk4
  have hkN : glueCount u B L * N₀ ≤ L := (Nat.mul_le_mul_left _ t1).trans t2
  refine ⟨hkr, ?_, ?_, ?_, ?_⟩
  · exact (Nat.mul_comm 2 _).le.trans ((Nat.mul_le_mul_left _ (by omega)).trans hkN)
  · have a1 : (glueCount u B L : ℝ) * u ^ gluePow B ≤ L := by
      refine (mul_le_mul_of_nonneg_left N1 (Nat.cast_nonneg _)).trans ?_
      exact_mod_cast hkN
    have a2 : (L : ℝ) ≤ 2 * u ^ (2 * B) * Real.exp (6 * T) := by
      have b1 : (u ^ (2 * B))⁻¹ / 2 ≤ h := by rwa [← Real.rpow_neg hu0.le]
      have b2 := (mul_le_mul_of_nonneg_right b1 (Nat.cast_nonneg L)).trans h6
      have b3 : 0 < u ^ (2 * B) := Real.rpow_pos_of_pos hu0 _
      have b4 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 2 * u ^ (2 * B) by positivity)
      have b5 : 2 * u ^ (2 * B) * ((u ^ (2 * B))⁻¹ / 2 * L) = L := by
        field_simp
      rwa [b5] at b4
    have a3 : 2 * u ^ (2 * B) ≤ u ^ gluePow B := by
      refine (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ u by linarith)
        (Real.rpow_nonneg hu0.le _)).trans ?_
      rw [mul_comm, ← Real.rpow_add_one hu0.ne']
      exact Real.rpow_le_rpow_of_exponent_le hu1 hb
    have a4 : (glueCount u B L : ℝ) ≤ Real.exp (6 * T) := by
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hu0 (gluePow B))
      refine a1.trans (a2.trans ?_)
      rw [mul_comm (Real.exp (6 * T))]
      exact mul_le_mul_of_nonneg_right a3 (Real.exp_pos _).le
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) a4 2).trans (le_of_eq ?_)
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  · exact N1.trans (by exact_mod_cast t1)
  · have a1 : 4 * (Host.tileLen L (glueCount u B L) : ℝ) < 5 * N₀ := by exact_mod_cast t4
    linarith

/-- The hypotheses of Proposition 19 [pr:warm] on a primary of side `6N`, for every mesh
`h⁻¹ ≤ 2u^{2B}`: the parameters with the mesh power `B + 1`, the side power `b₀`, the base
`u^{1/10000}` and the free root at the side `6N`, with its range. -/
theorem glue_primary (cT B : ℝ) (hcT : 0 < cT) (hB : 0 < B) : ∃ d₁ C : ℝ, 0 < d₁ ∧ 0 < C ∧
    ∀ d₀ : ℝ, 0 < d₀ → d₀ ≤ d₁ → ∃ u₀ : ℝ, ∀ (u T M d h : ℝ) (L : ℕ), u₀ ≤ u → Real.sqrt u ≤ T →
    T ≤ cT * u → EdgeGrid u T M d h → d ≤ d₀ → u ^ (-(2 * B)) / 2 ≤ h → h ≤ 1 →
    Real.exp (4 * T) ≤ h * L → h * L ≤ Real.exp (6 * T) → ∀ [NeZero (glueSide u B L)],
      EdgeParams (B + 1) d₀ u M T d ∧ 40 < gluePow B ∧
      ∃ m : ℂ, BasePt 10000 (gluePow B) u (edgeVar M T) (glueBase u) (glueSide u B L) (4 - d) m ∧
        1 / 8 ≤ m.im ∧ m.im ≤ 1 / 2 ∧ |m.re| ≤ C * (2 + Real.log u) := by
  have hb40 : 40 < gluePow B := by unfold gluePow; norm_num; linarith
  have hb : 2 * B + 32 ≤ gluePow B := by unfold gluePow; norm_num; linarith
  obtain ⟨d₁, C, hd₁, -, hC, hev⟩ := edgeFree_root (B + 1) (gluePow B) (by linarith) hb40
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨U', -, htiles⟩ := glue_tiles cT B hcT hB
  refine ⟨d₁, C, hd₁, hC, fun d₀ _ hd₀₁ => ⟨max U (max U' 12), ?_⟩⟩
  intro u T M d h L hu hsT hTc hg hd hh hh1 h4 h6 _
  have huU : U ≤ u := (le_max_left _ _).trans hu
  have huU' : U' ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu12 : 12 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  obtain ⟨-, -, -, hN, hN2⟩ := htiles u T h L huU' hsT hTc hh hh1 h4 h6
  have hT1 : 1 ≤ T := (Real.one_le_sqrt.2 hu1).trans hsT
  have hM0 : 0 < M := by linarith [hg.one_le]
  have hexp : Real.exp (-T) ≤ 1 / 2 := by
    have := Real.exp_neg_one_lt_d9
    exact (Real.exp_le_exp.2 (show -T ≤ -1 by linarith)).trans (by norm_num at this ⊢; linarith)
  have hden : 0 < M * (1 - Real.exp (-T)) := mul_pos hM0 (by linarith)
  have hγ : 0 < edgeVar M T := one_div_pos.2 hden
  have hsq : h ^ 2 = u * edgeVar M T := by
    rw [← (edgeLog_width hu0 hγ 0).1, hg.mesh, sq, ← Real.exp_add]
    congr 1
    ring
  have hh0 : 0 < h := by rw [hg.mesh]; exact Real.exp_pos _
  have ha0 : 0 < u ^ (2 * B) := Real.rpow_pos_of_pos hu0 _
  have hah : 1 ≤ 2 * u ^ (2 * B) * h := by
    have b1 : (u ^ (2 * B))⁻¹ / 2 ≤ h := by rwa [← Real.rpow_neg hu0.le]
    have b2 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 2 * u ^ (2 * B) by positivity)
    have b3 : 2 * u ^ (2 * B) * ((u ^ (2 * B))⁻¹ / 2) = 1 := by field_simp
    rwa [b3] at b2
  have hMle : M ≤ 4 * u ^ (4 * (B + 1) + 1) := by
    have e1 : u ^ (4 * (B + 1) + 1) = (u ^ (2 * B)) ^ 2 * u ^ 5 := by
      rw [← Real.rpow_mul_natCast hu0.le, ← Real.rpow_natCast u 5, ← Real.rpow_add hu0]
      congr 1
      push_cast
      ring
    have e2 : h ^ 2 * (M * (1 - Real.exp (-T))) = u := by
      rw [hsq]
      unfold edgeVar
      rw [mul_assoc, one_div_mul_cancel hden.ne', mul_one]
    have a1 : h ^ 2 * M ≤ 2 * u := by
      have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - Real.exp (-T) by linarith)
        (show 0 ≤ h ^ 2 * M by positivity)
      linarith
    have a2 : 1 ≤ (2 * u ^ (2 * B) * h) ^ 2 := one_le_pow₀ hah
    have a3 : M ≤ 8 * (u ^ (2 * B)) ^ 2 * u := by
      refine (le_mul_of_one_le_left hM0.le a2).trans ?_
      have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 4 * (u ^ (2 * B)) ^ 2 by positivity)
      linarith
    have a4 : 2 * u ≤ u ^ 5 := by
      have b1 : (2 : ℝ) ≤ u ^ 4 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu12 4)
      have b2 := mul_le_mul_of_nonneg_right b1 hu0.le
      rwa [← pow_succ] at b2
    rw [e1]
    have := mul_le_mul_of_nonneg_left a4 (show 0 ≤ 4 * (u ^ (2 * B)) ^ 2 by positivity)
    linarith
  have hP : ∀ e : ℝ, d ≤ e → EdgeParams (B + 1) e u M T d := fun e he =>
    ⟨hM0, hg.nonneg, he, hT1, hg.size, hMle⟩
  refine ⟨hP d₀ hd, hb40, ?_⟩
  have hl : (glueSide u B L : ℝ) = 6 * Host.tileLen L (glueCount u B L) := by
    unfold glueSide
    push_cast
    ring
  have heven : Even (glueSide u B L) :=
    ⟨3 * Host.tileLen L (glueCount u B L), by unfold glueSide; omega⟩
  have hNa : u ^ (2 * B) * u ^ 32 ≤ Host.tileLen L (glueCount u B L) := by
    refine le_trans ?_ hN
    rw [← Real.rpow_natCast u 32, ← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by exact_mod_cast hb)
  have hlow : u ^ 63 ≤ edgeVar M T * (glueSide u B L : ℝ) ^ 2 := by
    have a1 : u ^ 32 ≤ h * (glueSide u B L) := by
      rw [hl]
      refine (le_mul_of_one_le_left (pow_nonneg hu0.le 32) hah).trans ?_
      have a2 := mul_le_mul_of_nonneg_left hNa (show 0 ≤ 2 * h by positivity)
      have a3 : 0 ≤ h * Host.tileLen L (glueCount u B L) := by positivity
      linarith
    have a2 := pow_le_pow_left₀ (pow_nonneg hu0.le 32) a1 2
    rw [← pow_mul, show 32 * 2 = 63 + 1 from rfl, pow_succ, mul_pow, hsq] at a2
    refine le_of_mul_le_mul_right (a2.trans (le_of_eq ?_)) hu0
    ring
  have hup : (glueSide u B L : ℝ) ≤ u ^ (gluePow B + 1) := by
    rw [hl, Real.rpow_add_one hu0.ne']
    have a1 := mul_le_mul_of_nonneg_left hu12 (Real.rpow_nonneg hu0.le (gluePow B))
    linarith
  obtain ⟨m, hm, m1, m2, m3, -, -⟩ :=
    hU u huU M T d (hP d₁ (hd.trans hd₀₁)) (glueSide u B L) heven hlow hup
  have h𝔟0 : 0 < glueBase u := Real.rpow_pos_of_pos hu0 _
  have h𝔟u : glueBase u ≤ 2 * u := by
    have : glueBase u ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have h𝔟A : u ≤ glueBase u ^ (10000 : ℝ) := by
    unfold glueBase
    rw [← Real.rpow_mul hu0.le]
    norm_num
  have hγu : edgeVar M T * u ≤ 1 := by
    rw [mul_comm, ← hsq]
    exact pow_le_one₀ hh0.le hh1
  exact ⟨m, ⟨hγ, hγu, h𝔟0, h𝔟u, h𝔟A, heven, hlow, hup, hm⟩, m1, m2, m3⟩

end AndersonEdge
