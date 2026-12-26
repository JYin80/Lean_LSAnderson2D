module

public import AndersonEdge.Glue.Charge
public import AndersonEdge.Glue.Params

/-!
# The numbers of the selection

§32.3 [sub:admission-4] and §32.4 [sub:admission-5]: the rejection exponent `H_rej = 2^{19} log 36`,
the threshold `H_act = D^{1.4} = u^{.00014}`, the count of the positions of a supertile and the
constant `c_*`.
-/

@[expose] public section

open Anderson2D Anderson2D.Assign

noncomputable section

namespace AndersonEdge

/-- The rejection exponent `H_rej = 2^{19} log 36` of §32.3 [sub:admission-4]. -/
def selRej : ℝ := 2 ^ 19 * Real.log 36

/-- The threshold `H_act = D^{1.4} = u^{.00014}` of §32.3 [sub:admission-4]. -/
def selAct (u : ℝ) : ℝ := u ^ (0.00014 : ℝ)

/-- The level `u^{−.02}β_j` of the clip of §32.3 [sub:admission-4]. -/
def selClip {n : ℕ} (u : ℝ) (F : Fr n) (j : ℕ) : ℝ := u ^ (-(0.02 : ℝ)) * F.bet j

/-- The least number `m = ⌈(log u)²⌉` of tiles on an axis of a supertile, §32.3
[sub:admission-4]. -/
def selTile (u : ℝ) : ℕ := ⌈Real.log u ^ 2⌉₊

/-- The number of supertiles on an axis for `k` tiles. -/
def selCount (u : ℝ) (k : ℕ) : ℕ := Host.tileCount k (selTile u)

/-- The forbidden mass of a group is `9e^{−H_rej/2^{19}} = 1/4`, and the failure of the `2⁹` states
of a square at the power `D₁ = 1` of the tests is at most half of `e^{−H_rej}`, §32.3
[sub:admission-4]. -/
theorem sel_reject : 9 * Real.exp (-selRej / 2 ^ 19) = 1 / 4 ∧ ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ,
    u₀ ≤ u → 2 ^ 9 * (Real.exp (-glueRej 1 u) / 2) ≤ Real.exp (-selRej) / 2 := by
  refine ⟨?_, 4, by norm_num, fun u hu => ?_⟩
  · have e : -selRej / 2 ^ 19 = -Real.log 36 := by unfold selRej; ring
    rw [e, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  · have h2 : (2 : ℝ) ^ 9 = Real.exp (9 * Real.log 2) := by
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log two_pos]
    have h36 : Real.log 36 ≤ 6 * Real.log 2 := by
      have := Real.log_le_log (show (0 : ℝ) < 36 by norm_num) (show (36 : ℝ) ≤ 2 ^ 6 by norm_num)
      rw [Real.log_pow] at this
      exact_mod_cast this
    have hlog : 2 * Real.log 2 ≤ Real.log u := by
      have := Real.log_le_log (show (0 : ℝ) < 2 ^ 2 by norm_num)
        (show (2 : ℝ) ^ 2 ≤ u by linarith)
      rw [Real.log_pow] at this
      exact_mod_cast this
    have h0 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have key : 2 ^ 9 * Real.exp (-glueRej 1 u) ≤ Real.exp (-selRej) := by
      rw [h2, ← Real.exp_add, Real.exp_le_exp]
      unfold glueRej selRej
      linarith
    linarith

/-- The threshold grows more slowly than every charge bound: `1 ≤ H_act ≤ u^{.99}` and
`(log u)⁵ ≤ H_act` for large `u`. -/
theorem sel_act : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → 1 ≤ selAct u ∧ selAct u ≤ u ^ (0.99 : ℝ) ∧
    Real.log u ^ 5 ≤ selAct u := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := 0.00014) 5 (by norm_num)).bound one_pos
  obtain ⟨v, hv⟩ := Filter.eventually_atTop.1 h
  refine ⟨max v 1, le_max_right _ _, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 ≤ u := zero_le_one.trans hu1
  refine ⟨Real.one_le_rpow hu1 (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num), ?_⟩
  have h5 := hv u ((le_max_left _ _).trans hu)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hu1) _)] at h5
  exact_mod_cast h5

/-- The least number of tiles on an axis of a supertile is at most a quarter of `u`. -/
private theorem sel_four_tile_le {u : ℝ} (hu : 10 ^ 4 ≤ u) : 1 ≤ selTile u ∧
    4 * (selTile u : ℝ) ≤ u := by
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hlog : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨Nat.one_le_ceil_iff.2 (by positivity), ?_⟩
  have hs : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
  have hs100 : (100 : ℝ) ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h4 : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div hu0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    linarith
  have hsq : (u ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt u := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hu0.le]
    norm_num
  have h16 : Real.log u ^ 2 ≤ 16 * Real.sqrt u := by
    refine (pow_le_pow_left₀ (by linarith) h4 2).trans_eq ?_
    rw [mul_pow, hsq]
    norm_num
  have hceil : (selTile u : ℝ) < Real.log u ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
  have h64 : 64 * Real.sqrt u + 4 ≤ u := by
    have := mul_le_mul_of_nonneg_right hs100 (Real.sqrt_nonneg u)
    linarith
  linarith

/-- The number of the points of an axis of `k` points in the interval `n` of `q` balanced
intervals. -/
private theorem sel_card_axis {k q : ℕ} [NeZero k] (hq : 1 ≤ q) (n : Fin q) :
    Nat.card {i : Fin k // Host.tileOf k q ((i.val : ℕ) : ZMod k) = n.val} = Host.tileLen k q ∨
      Nat.card {i : Fin k // Host.tileOf k q ((i.val : ℕ) : ZMod k) = n.val} =
        Host.tileLen k q + 1 := by
  have hcast : ∀ j : ℕ, Host.tileStart k q (j : ℤ) = ((j * k / q : ℕ) : ℤ) := fun j => by
    simp [Host.tileStart]
  have hcast' : ∀ j : ℕ, Host.tileStart k q ((j : ℤ) + 1) = (((j + 1) * k / q : ℕ) : ℤ) :=
    fun j => by
      rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hcast (j + 1)
  have hmono : ∀ a b : ℕ, a ≤ b → a * k / q ≤ b * k / q := fun a b h =>
    Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  have hiff : ∀ i : Fin k, Host.tileOf k q ((i.val : ℕ) : ZMod k) = n.val ↔
      n.val * k / q ≤ i.val ∧ i.val < (n.val + 1) * k / q := by
    intro i
    have hsp := Host.tileOf_spec (L := k) hq ((i.val : ℕ) : ZMod k)
    rw [hcast, hcast', ZMod.val_natCast_of_lt i.isLt] at hsp
    obtain ⟨-, h1, h2⟩ := hsp
    have h1' := Int.ofNat_le.1 h1
    have h2' := Int.ofNat_lt.1 h2
    constructor
    · intro h
      rw [h] at h1' h2'
      exact ⟨h1', h2'⟩
    · rintro ⟨h3, h4⟩
      refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · have := hmono _ _ (show n.val + 1 ≤ Host.tileOf k q ((i.val : ℕ) : ZMod k) from h)
        omega
      · have := hmono _ _ (show Host.tileOf k q ((i.val : ℕ) : ZMod k) + 1 ≤ n.val from h)
        omega
  have hend : (n.val + 1) * k / q ≤ k := by
    have := hmono (n.val + 1) q n.isLt
    rwa [Nat.mul_div_cancel_left k (by omega : 0 < q)] at this
  have hcard : Nat.card {i : Fin k // Host.tileOf k q ((i.val : ℕ) : ZMod k) = n.val} =
      (n.val + 1) * k / q - n.val * k / q := by
    let e : {i : Fin k // Host.tileOf k q ((i.val : ℕ) : ZMod k) = n.val} ≃
        {x // x ∈ Finset.Ico (n.val * k / q) ((n.val + 1) * k / q)} :=
      { toFun := fun i => ⟨i.val.val, Finset.mem_Ico.2 ((hiff i.val).1 i.property)⟩
        invFun := fun x => ⟨⟨x.val, lt_of_lt_of_le (Finset.mem_Ico.1 x.property).2 hend⟩,
          (hiff _).2 (Finset.mem_Ico.1 x.property)⟩
        left_inv := fun _ => Subtype.ext (Fin.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Ico]
  have hstep := (Host.tileStart_step (L := k) hq (n.val : ℤ)).1
  rw [hcast, hcast'] at hstep
  have hle := hmono n.val (n.val + 1) (Nat.le_succ _)
  rw [hcard]
  omega

/-- The supertiles, §32.3 [sub:admission-4]: every tile lies in exactly one, there are at most as
many as tiles, and each has between `m²` and `4m²` tiles, `m = ⌈(log u)²⌉`. -/
theorem sel_tiles : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u : ℝ) (k : ℕ), u₀ ≤ u → u ≤ k →
    1 ≤ selTile u ∧ 1 ≤ selCount u k ∧ selCount u k ≤ k ∧
    (∀ a : Tl k, ∃! A : Tl (selCount u k), InSuper k (selCount u k) A a) ∧
    ∀ A : Tl (selCount u k), selTile u ^ 2 ≤ Nat.card {a : Tl k // InSuper k (selCount u k) A a} ∧
      Nat.card {a : Tl k // InSuper k (selCount u k) A a} ≤ 4 * selTile u ^ 2 := by
  refine ⟨10 ^ 4, by norm_num, fun u k hu huk => ?_⟩
  obtain ⟨hm, h4m⟩ := sel_four_tile_le hu
  have h4mk : 4 * selTile u ≤ k := by exact_mod_cast h4m.trans huk
  have : NeZero k := ⟨by omega⟩
  have hq4 : 4 ≤ selCount u k := (Nat.le_div_iff_mul_le hm).2 h4mk
  have hq1 : 1 ≤ selCount u k := le_trans (by norm_num) hq4
  refine ⟨hm, hq1, Nat.div_le_self _ _, fun a => ?_, fun A => ?_⟩
  · have h1 := (Host.tileOf_spec (L := k) hq1 ((a.1.val : ℕ) : ZMod k)).1
    have h2 := (Host.tileOf_spec (L := k) hq1 ((a.2.val : ℕ) : ZMod k)).1
    refine ⟨(⟨_, h1⟩, ⟨_, h2⟩), ⟨rfl, rfl⟩, fun A hA => ?_⟩
    exact Prod.ext (Fin.ext hA.1.symm) (Fin.ext hA.2.symm)
  · obtain ⟨b1, -, -, b4⟩ := Host.tileLen_bounds (L := k) (k := selCount u k) hm rfl hq4
    have side : ∀ n : Fin (selCount u k),
        selTile u ≤ Nat.card
            {i : Fin k // Host.tileOf k (selCount u k) ((i.val : ℕ) : ZMod k) = n.val} ∧
          Nat.card {i : Fin k // Host.tileOf k (selCount u k) ((i.val : ℕ) : ZMod k) = n.val} ≤
            2 * selTile u := by
      intro n
      rcases sel_card_axis (k := k) hq1 n with h | h <;> rw [h] <;> omega
    have hprod : Nat.card {a : Tl k // InSuper k (selCount u k) A a} =
        Nat.card {i : Fin k // Host.tileOf k (selCount u k) ((i.val : ℕ) : ZMod k) = A.1.val} *
          Nat.card {i : Fin k // Host.tileOf k (selCount u k) ((i.val : ℕ) : ZMod k) = A.2.val} :=
      (Nat.card_congr (Equiv.subtypeProdEquivProd
        (p := fun i : Fin k => Host.tileOf k (selCount u k) ((i.val : ℕ) : ZMod k) = A.1.val)
        (q := fun i : Fin k =>
          Host.tileOf k (selCount u k) ((i.val : ℕ) : ZMod k) = A.2.val))).trans (Nat.card_prod _ _)
    rw [hprod, show 4 * selTile u ^ 2 = 2 * selTile u * (2 * selTile u) by ring, sq]
    exact ⟨Nat.mul_le_mul (side A.1).1 (side A.2).1, Nat.mul_le_mul (side A.1).2 (side A.2).2⟩

/-- The constant of the cost of one position at mass one half is at most `18`. -/
private theorem sel_costConst_le : Host.costConst (1 / 2) ≤ 18 := by
  unfold Host.costConst
  rw [one_div_one_div]
  have hs : Real.sqrt (2 * Real.log 2) ≤ 1.2 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := Real.log_two_lt_d9
    norm_num
    linarith
  have hx : (1 + Real.sqrt (2 * Real.log 2)) ^ 2 / 4 ≤ 2 := by
    have h0 := Real.sqrt_nonneg (2 * Real.log 2)
    have := pow_le_pow_left₀ (by linarith)
      (show 1 + Real.sqrt (2 * Real.log 2) ≤ 2.2 by linarith) 2
    norm_num at this ⊢
    linarith
  have he : Real.exp 2 ≤ 9 := by
    have h1 := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1 ≤ 3 by linarith) 2).trans
      (by norm_num)
  have := (Real.exp_le_exp.2 hx).trans he
  linarith

/-- The rows of (32.4) [eq:L9]: with at most `N_* = 4m²(61 log u + 2)` positions in a supertile and
the bound `ε` of one position, `N_*ε(1 + ε)^{N_*} ≤ e^{−H_act/128}`, written as the power `u^{−D₁}`
with `D₁ = H_act/(128 log u)`. -/
theorem sel_moment : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∀ N Ns : ℕ,
    (N : ℝ) + 1 ≤ 61 * Real.log u + 2 → Ns = 4 * selTile u ^ 2 * (N + 1) →
      Ns * epsM selRej (selAct u) * (1 + epsM selRej (selAct u)) ^ Ns ≤
        u ^ (-(selAct u / (128 * Real.log u))) ∧
      u ^ (-(selAct u / (128 * Real.log u))) = Real.exp (-(selAct u / 128)) := by
  obtain ⟨v, -, hv⟩ := sel_act
  refine ⟨max v (Real.exp 5), lt_of_lt_of_le (Real.one_lt_exp_iff.2 (by norm_num))
    (le_max_right _ _), fun u hu N Ns hN hNs => ?_⟩
  have hu5 : Real.exp 5 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := (Real.exp_pos 5).trans_le hu5
  have hx5 : 5 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hu5
  have hx0 : 0 < Real.log u := by linarith
  have hpow : u ^ (-(selAct u / (128 * Real.log u))) = Real.exp (-(selAct u / 128)) := by
    rw [Real.rpow_def_of_pos hu0]
    congr 1
    field_simp
  refine ⟨?_, hpow⟩
  rw [hpow]
  have hH5 : Real.log u ^ 5 ≤ selAct u := (hv u ((le_max_left _ _).trans hu)).2.2
  generalize selAct u = H at hH5 ⊢
  have hH : 1280 ≤ H :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx5 5)) hH5
  have hH0 : 0 ≤ H := le_trans (by norm_num) hH
  have hNsH : (Ns : ℝ) ≤ 1008 * H := by
    have hm : (selTile u : ℝ) ≤ 2 * Real.log u ^ 2 := by
      have h1 : (selTile u : ℝ) < Real.log u ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
      have h2 := pow_le_pow_left₀ (by norm_num) hx5 2
      norm_num at h2
      linarith
    have hN' : (N : ℝ) + 1 ≤ 63 * Real.log u := by linarith
    have e : (Ns : ℝ) = 4 * (selTile u : ℝ) ^ 2 * ((N : ℝ) + 1) := by
      rw [hNs]
      push_cast
      ring
    calc (Ns : ℝ) = 4 * (selTile u : ℝ) ^ 2 * ((N : ℝ) + 1) := e
      _ ≤ 4 * (2 * Real.log u ^ 2) ^ 2 * (63 * Real.log u) := by gcongr
      _ = 1008 * Real.log u ^ 5 := by ring
      _ ≤ 1008 * H := by gcongr
  have hε0 : 0 ≤ epsM selRej H := by
    unfold epsM Host.costConst
    positivity
  have hε : epsM selRej H ≤ 9216 * Real.exp (-H / 16) := by
    unfold epsM
    refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_right sel_costConst_le (Real.exp_pos _).le)) (by norm_num)).trans_eq ?_
    ring
  generalize epsM selRej H = ε at hε0 hε ⊢
  have h230 : (2 : ℝ) ^ 30 ≤ Real.exp 30 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    refine (pow_le_pow_left₀ (by norm_num) h2 30).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    norm_num
  have hNε : (Ns : ℝ) * ε ≤ 32 * 9289728 * Real.exp (-H / 32) := by
    have h1 : (Ns : ℝ) * ε ≤ 1008 * H * (9216 * Real.exp (-H / 16)) :=
      mul_le_mul hNsH hε hε0 (mul_nonneg (by norm_num) hH0)
    have h2 : H ≤ 32 * Real.exp (H / 32) := by
      linarith [Real.add_one_le_exp (H / 32)]
    have h3 : Real.exp (H / 32) * Real.exp (-H / 16) = Real.exp (-H / 32) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-H / 16)).le
    rw [mul_assoc, h3] at h4
    linarith
  have hsmall : (Ns : ℝ) * ε ≤ 1 := by
    refine hNε.trans ?_
    have h1 : (32 * 9289728 : ℝ) ≤ Real.exp (H / 32) :=
      (le_trans (by norm_num) h230).trans (Real.exp_le_exp.2 (by linarith))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-H / 32)).le
    rwa [← Real.exp_add, show H / 32 + -H / 32 = 0 by ring, Real.exp_zero] at h2
  have h3 : (1 + ε) ^ Ns ≤ 3 := by
    have a1 : (1 + ε) ^ Ns ≤ Real.exp ε ^ Ns :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) Ns
    rw [← Real.exp_natCast_mul] at a1
    have a2 := Real.exp_one_lt_d9
    exact (a1.trans (Real.exp_le_exp.2 hsmall)).trans (by linarith)
  have hfin : (96 * 9289728 : ℝ) * Real.exp (-H / 32) ≤ Real.exp (-(H / 128)) := by
    have h1 : (96 * 9289728 : ℝ) ≤ Real.exp (3 * H / 128) :=
      (le_trans (by norm_num) h230).trans (Real.exp_le_exp.2 (by linarith))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-H / 32)).le
    rwa [← Real.exp_add, show 3 * H / 128 + -H / 32 = -(H / 128) by ring] at h2
  calc (Ns : ℝ) * ε * (1 + ε) ^ Ns ≤ 32 * 9289728 * Real.exp (-H / 32) * 3 :=
        mul_le_mul hNε h3 (pow_nonneg (by linarith) _)
          (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    _ = 96 * 9289728 * Real.exp (-H / 32) := by ring
    _ ≤ Real.exp (-(H / 128)) := hfin

/-- The choice of `c_*` before (32.5) [eq:L10]: for `c_* < a_cap/(128(A₀ + 20))` and `T = c_*u` the
constant of the maximal charge gives `C_aT ≤ a_capu` at the rate `a = A₀ + 1`, and `a_capu ≤
u^{1.9}` for large `u`. -/
theorem sel_max (A₀ acap : ℝ) (hA : 0 < A₀) (hc : 0 < acap) :
    (∀ cs u : ℝ, 0 < cs → cs < acap / (128 * (A₀ + 20)) → 0 < u →
      chargeMax (A₀ + 1) * (cs * u) ≤ acap * u) ∧
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → acap * u ≤ u ^ (1.9 : ℝ) := by
  refine ⟨fun cs u hcs hlt hu => ?_,
    max 1 (acap ^ (10 / 9 : ℝ)), le_max_left _ _, fun u hu => ?_⟩
  · have h1 : cs * (128 * (A₀ + 20)) < acap := (lt_div_iff₀ (by linarith)).1 hlt
    have h2 : chargeMax (A₀ + 1) * cs ≤ acap := by
      unfold chargeMax
      nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 hu.le
  · have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
    have hu0 : 0 < u := by linarith
    have h1 : acap ≤ u ^ (0.9 : ℝ) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hc.le _) ((le_max_right _ _).trans hu)
        (show (0 : ℝ) ≤ 0.9 by norm_num)
      rwa [← Real.rpow_mul hc.le, show (10 / 9 : ℝ) * 0.9 = 1 by norm_num, Real.rpow_one] at h
    calc acap * u ≤ u ^ (0.9 : ℝ) * u := mul_le_mul_of_nonneg_right h1 hu0.le
      _ = u ^ (1.9 : ℝ) := by
        rw [← Real.rpow_add_one hu0.ne']
        norm_num

end AndersonEdge
