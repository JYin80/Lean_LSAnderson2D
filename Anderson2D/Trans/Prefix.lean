module

public import Anderson2D.Inner.Forest
public import Anderson2D.Inner.Prune
public import Anderson2D.Trans.Host
public import Anderson2D.Trans.HostAdapter
public import Anderson2D.Trans.LowOrder
public import Anderson2D.Trans.OrdFail
public import Anderson2D.Trans.Rows

/-!
# The surviving prefix

The bounds (34.8)–(34.11) [trn:prefix], [trn:unmarked], [trn:covers], [trn:prev] for every part
tested at a round.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.PathWarm Anderson2D.Stage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-! ### General facts -/

/-- The cyclic distance is the absolute value of the least representative. -/
private theorem prefix_cyc_eq {l : ℕ} [NeZero l] (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The triangle inequality for the torus distance. -/
private theorem prefix_triangle {l : ℕ} [NeZero l] (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have key : ∀ a b c : ZMod l, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
    intro a b c
    simp only [prefix_cyc_eq]
    have h := ZMod.natAbs_min_of_le_div_two l (a - c).valMinAbs
      ((a - b).valMinAbs + (b - c).valMinAbs)
      (by rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]; ring)
      (ZMod.natAbs_valMinAbs_le _)
    exact h.trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The rank of a sum is at most the sum of the ranks. -/
private theorem prefix_rank_sum {ι m : Type*} [Finite m] (s : Finset ι) (M : ι → Matrix m m ℂ) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  have := Fintype.ofFinite m
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine le_trans ?_ (Nat.add_le_add_left ih _)
    rw [← Matrix.finrank_range_mulVecLin (M a + ∑ i ∈ s, M i),
      ← Matrix.finrank_range_mulVecLin (M a), ← Matrix.finrank_range_mulVecLin (∑ i ∈ s, M i),
      Matrix.mulVecLin_add]
    refine (Submodule.finrank_mono (LinearMap.range_add_le (M a).mulVecLin
      (∑ i ∈ s, M i).mulVecLin)).trans ?_
    exact Submodule.finrank_add_le_finrank_add_finrank _ _

/-- `c (1 + log M)^n ≤ D^a` eventually, for `a > 0`. -/
private theorem prefix_log_le (c : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M in atTop, c * (1 + Real.log M) ^ n ≤ dPow M a := by
  have hb : 0 < a / 10000 := by positivity
  have hQ : (0 : ℝ) < |c| * 2 ^ n + 1 := by positivity
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (n : ℝ) hb).bound (one_div_pos.2 hQ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (0 : ℝ)]
    with M hM hΛ hM0
  have hΛ0 : 0 ≤ Real.log M := by linarith
  have hP : 0 ≤ M ^ (a / 10000) := Real.rpow_nonneg hM0.le _
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hΛ0 n), Real.norm_of_nonneg hP, one_div,
    inv_mul_eq_div, le_div_iff₀ hQ] at hM
  have h1 : (1 + Real.log M) ^ n ≤ 2 ^ n * Real.log M ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) n
  have h2 : dPow M a = M ^ (a / 10000) := by
    unfold dPow Transmission.transD
    rw [← Real.rpow_mul hM0.le]
    congr 1
    ring
  rw [h2]
  calc c * (1 + Real.log M) ^ n ≤ |c| * (2 ^ n * Real.log M ^ n) :=
        mul_le_mul (le_abs_self c) h1 (by positivity) (abs_nonneg c)
    _ = Real.log M ^ n * (|c| * 2 ^ n) := by ring
    _ ≤ Real.log M ^ n * (|c| * 2 ^ n + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hΛ0 n)
    _ ≤ M ^ (a / 10000) := hM

/-! ### The levels -/

/-- The ordinary times are at least `C_1Λ`. -/
private theorem prefix_level_ge {C₁ Rs M : ℝ} (hC : 0 ≤ C₁) (hR : 1 ≤ Rs) (hΛ : 0 ≤ Real.log M)
    (j : ℕ) : C₁ * Real.log M ≤ levelTime C₁ Rs M j :=
  le_mul_of_one_le_right (mul_nonneg hC hΛ) (one_le_pow₀ hR)

/-- `c_{path}T_j/2 ≤ k_j ≤ c_{path}T_j` and `k_j ≥ 1`, once `c_{path}T_1 ≥ 2`. -/
private theorem prefix_k {pr : CenPar} {M : ℝ} (hC : 0 ≤ pr.C₁) (hR : 1 ≤ pr.Rs)
    (hΛ : 0 ≤ Real.log M) (hτ : 0 < pr.τ) (hp : 2 ≤ cPath pr * (pr.C₁ * Real.log M)) (j : ℕ) :
    cPath pr * levelTime pr.C₁ pr.Rs M j / 2 ≤ (pathLen (cPath pr) pr.C₁ pr.Rs M j : ℝ) ∧
      (1 : ℝ) ≤ pathLen (cPath pr) pr.C₁ pr.Rs M j ∧
      (pathLen (cPath pr) pr.C₁ pr.Rs M j : ℝ) ≤ cPath pr * levelTime pr.C₁ pr.Rs M j := by
  have hc : 0 < cPath pr := by unfold cPath; positivity
  have h2 : 2 ≤ cPath pr * levelTime pr.C₁ pr.Rs M j :=
    hp.trans (mul_le_mul_of_nonneg_left (prefix_level_ge hC hR hΛ j) hc.le)
  have h3 := Nat.lt_floor_add_one (cPath pr * levelTime pr.C₁ pr.Rs M j)
  have h4 := Nat.floor_le (show 0 ≤ cPath pr * levelTime pr.C₁ pr.Rs M j by linarith)
  unfold pathLen
  exact ⟨by linarith, by linarith, h4⟩

/-- The return time at an ordinary level. -/
private theorem prefix_T_ord {pr : CenPar} {M : ℝ} {j : ℕ} (hj : j ≤ lvJ pr M) :
    lvT pr M j = levelTime pr.C₁ pr.Rs M j := ite_eq_left hj

/-- The return time at a round. -/
private theorem prefix_T_round {pr : CenPar} {M : ℝ} {s : ℕ} (hs : 1 ≤ s) :
    lvT pr M (lvJ pr M + s) = roundTime pr.C₁ pr.Rs M s := by
  unfold lvT
  rw [ite_eq_right (show ¬ lvJ pr M + s ≤ lvJ pr M by omega), Nat.add_sub_cancel_left]

/-- The threshold at an ordinary level. -/
private theorem prefix_U_ord {pr : CenPar} {M : ℝ} {j : ℕ} (hj : j ≤ lvJ pr M) :
    lvU pr M j = dPow M (12 / 100000) * pathLen (cPath pr) pr.C₁ pr.Rs M j :=
  (ite_eq_left hj).trans rfl

/-- The weight bound at a round. -/
private theorem prefix_U_round {pr : CenPar} {M : ℝ} {s : ℕ} (hs : 1 ≤ s) :
    lvU pr M (lvJ pr M + s) = roundTime pr.C₁ pr.Rs M s * dPow M (8 / 100000) := by
  unfold lvU
  rw [ite_eq_right (show ¬ lvJ pr M + s ≤ lvJ pr M by omega), Nat.add_sub_cancel_left]
  rfl

/-- The return times increase from level `1` on. -/
private theorem prefix_T_mono {pr : CenPar} {M : ℝ} (hC : 0 ≤ pr.C₁) (hR : 1 ≤ pr.Rs)
    (hΛ : 0 ≤ Real.log M) (hM : 1 ≤ M) {i j : ℕ} (hij : i ≤ j) :
    lvT pr M i ≤ lvT pr M j := by
  have hD : 1 ≤ Transmission.transD M := Real.one_le_rpow hM (by norm_num)
  have hlev : ∀ l, 0 ≤ levelTime pr.C₁ pr.Rs M l := fun l =>
    (mul_nonneg hC hΛ).trans (prefix_level_ge hC hR hΛ l)
  refine monotone_nat_of_le_succ (fun k => ?_) hij
  unfold lvT
  split_ifs with h1 h2 h2
  · unfold levelTime
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (mul_nonneg hC hΛ)
  · have hk : k = lvJ pr M := by omega
    rw [show k + 1 - lvJ pr M = 1 by omega, hk]
    unfold roundTime lvJ
    exact le_mul_of_one_le_right (hlev _) (Real.one_le_rpow hD (by positivity))
  · omega
  · unfold roundTime dPow
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD ?_) (hlev _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : k - lvJ pr M ≤ k + 1 - lvJ pr M))
      (by norm_num)

/-! ### The scalar rows -/

/-- The scalar inequalities of the forest iteration and of the pruning of §34.2, at one choice of
the constants and one size `M`, with `c_1 = d_1τ/200`. -/
structure Prefix_Rows (lo : TrnLow) (pr : CenPar) (M : ℝ) : Prop where
  /-- The exponent of the inverse tests is small. -/
  tau : 0 < pr.τ ∧ pr.τ ≤ 1 / 40000
  /-- The first level and the ratio of the levels. -/
  sched : 833 ≤ pr.C₁ ∧ 4 ≤ pr.Rs
  /-- The ceiling of (34.8)–(34.11) [trn:prefix] is large. -/
  ceil : 1000 * (lo.Cq + 1) / lo.a₁ + 2000 / pr.τ ≤ pr.H₃
  /-- The size. -/
  size : 1 < M ∧ 400 ≤ Real.log M
  /-- At least two ordinary levels, at most `Λ + 2`, and `T_H ≥ MD^{−.04}`. -/
  levels : 2 ≤ lvJ pr M ∧ (lvJ pr M : ℝ) ≤ Real.log M + 2 ∧
    M * dPow M (-(4 / 100)) ≤ levelTime pr.C₁ pr.Rs M (lvJ pr M)
  /-- `c_{path}T_1 ≥ 2`. -/
  path : 2 ≤ cPath pr * (pr.C₁ * Real.log M)
  /-- The tree row with its three sums. -/
  tree : 268 * ((∑ j ∈ Finset.Icc 1 (lvJ pr M), lvT pr M (j + 1) /
        ((Real.log M)⁻¹ ^ 2 * lvU pr M j)) +
      ∑ j ∈ Finset.Ioc (lvJ pr M) (lvJ pr M + 499), lvT pr M (j + 1) / lvU pr M j) ≤ lo.a₁
  /-- The charge row at the ordinary levels. -/
  charge : ∀ j, 1 ≤ j → j ≤ lvJ pr M → 268 * lvT pr M (j + 1) ≤ lo.d₁ * pr.τ / 200 * lvTk pr M j
  /-- `c_1Λ ≥ 1 + a_1`. -/
  large : 1 + lo.a₁ ≤ lo.d₁ * pr.τ / 200 * Real.log M
  /-- `D^{.00012} ≥ 1600/τ`. -/
  gain : 1600 / pr.τ ≤ dPow M (12 / 100000)
  /-- No failure is charged at the level `H`. -/
  nocharge : 332 * (lo.Cq + 1) * M ≤ lo.d₁ * pr.τ / 200 * lvTk pr M (lvJ pr M)
  /-- The unmarked cost of (34.9) [trn:unmarked]. -/
  unmarked : 166 * (lo.Cq + 1) / lo.d₁ ≤ dPow M (19976 / 100000)
  /-- The number of levels against the volume. -/
  volume : Real.log M + 502 ≤ 100 * lastTime M
  /-- The size of a tested part against `M`. -/
  card : 2 * pr.H₃ * (lo.Cq + 1) ≤ M

/-- The scalar rows hold for all large `M`, once `τ`, `C_1`, `R_*` and the ceiling are in range. -/
private theorem prefix_rows_eventually {lo : TrnLow} (hlo : lo.OK) (pr : CenPar)
    (hτ : 0 < pr.τ ∧ pr.τ ≤ 1 / 40000) (hs : 833 ≤ pr.C₁ ∧ 4 ≤ pr.Rs)
    (hH : 1000 * (lo.Cq + 1) / lo.a₁ + 2000 / pr.τ ≤ pr.H₃) :
    ∀ᶠ M in atTop, Prefix_Rows lo pr M := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCq, -, ha, -⟩, -, -, hd, -⟩ := hlo
  obtain ⟨hτ0, hτ1⟩ := hτ
  obtain ⟨hC, hR⟩ := hs
  have hC0 : 0 < pr.C₁ := by linarith
  have hR1 : 1 < pr.Rs := by linarith
  have hCq0 : 0 < lo.Cq + 1 := by linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (400 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1600 / pr.τ),
    Real.tendsto_log_atTop.eventually_ge_atTop (268 * pr.Rs * 320000 / (lo.d₁ * pr.τ ^ 2)),
    Real.tendsto_log_atTop.eventually_ge_atTop ((1 + lo.a₁) * 200 / (lo.d₁ * pr.τ)),
    path_schedule_eventually (cp := 1) (C₁ := pr.C₁) (R := pr.Rs) (c₃ := 1) one_pos hC0 hR1 one_pos,
    prefix_log_le (268 * 3200 * pr.Rs * 2 / (pr.τ * lo.a₁)) 3 (a := 6 / 100000) (by norm_num),
    prefix_log_le (268 * 499 * 2 / lo.a₁) 0 (a := 2 / 100000) (by norm_num),
    prefix_log_le (1600 / pr.τ) 0 (a := 12 / 100000) (by norm_num),
    prefix_log_le (268 * 320000 / (lo.d₁ * pr.τ ^ 2)) 0 (a := 999995 / 100) (by norm_num),
    prefix_log_le (332 * (lo.Cq + 1) * 320000 / (lo.d₁ * pr.τ ^ 2)) 0 (a := 999992 / 100)
      (by norm_num),
    prefix_log_le (166 * (lo.Cq + 1) / lo.d₁) 0 (a := 19976 / 100000) (by norm_num),
    prefix_log_le 502 1 (a := 9999) (by norm_num),
    eventually_ge_atTop (2 * pr.H₃ * (lo.Cq + 1))]
    with M hM1 hΛ hΛτ hΛR hΛa hsch E1 E2 E3 E4 E5 E6 E7 hMc
  simp only [pow_zero, pow_one, mul_one] at E2 E3 E4 E5 E6 E7
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hCΛ : 0 < pr.C₁ * Real.log M := mul_pos hC0 hΛ0
  -- the powers of `D`
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Transmission.transD M := ⟨_, rfl⟩
  have hdP : ∀ x : ℝ, dPow M x = D ^ x := fun x => by rw [hD]; rfl
  have hD1 : 1 ≤ D := by rw [hD]; exact Real.one_le_rpow hM1.le (by norm_num)
  have hD0 : 0 < D := by linarith
  have hMD : M = D ^ (10000 : ℝ) := by
    rw [hD, Transmission.transD, ← Real.rpow_mul hM0.le]; norm_num
  have hpos : ∀ x : ℝ, 0 < D ^ x := fun x => Real.rpow_pos_of_pos hD0 x
  have hadd : ∀ x y : ℝ, D ^ x * D ^ y = D ^ (x + y) := fun x y => (Real.rpow_add hD0 x y).symm
  have hmono : ∀ {x y : ℝ}, x ≤ y → D ^ x ≤ D ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le hD1 h
  have hMx : ∀ x : ℝ, M * D ^ x = D ^ (10000 + x) := fun x => by rw [← hadd, ← hMD]
  simp only [hdP] at E1 E2 E3 E4 E5 E6 E7
  -- the number of ordinary levels
  have hH2 : 2 ≤ lvJ pr M := hsch.1
  have hfl : 1 ≤ lvJ pr M ∧ M * dPow M (-(4 / 100)) ≤ levelTime pr.C₁ pr.Rs M (lvJ pr M) ∧
      ∀ l, 1 ≤ l → l < lvJ pr M → levelTime pr.C₁ pr.Rs M l < M * dPow M (-(4 / 100)) :=
    firstLevel_spec hCΛ hR1
  have hTH : M * D ^ (-(4 / 100) : ℝ) ≤ levelTime pr.C₁ pr.Rs M (lvJ pr M) := by
    rw [← hdP]; exact hfl.2.1
  have hHΛ : (lvJ pr M : ℝ) ≤ Real.log M + 2 := by
    have h := hfl.2.2 (lvJ pr M - 1) (by omega) (by omega)
    have h1 : M * dPow M (-(4 / 100)) ≤ M :=
      mul_le_of_le_one_right hM0.le
        (hdP _ ▸ Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num))
    have h2 : pr.Rs ^ (lvJ pr M - 1 - 1) < M := by
      refine lt_of_le_of_lt ?_ (h.trans_le h1)
      unfold levelTime
      exact le_mul_of_one_le_left (pow_nonneg (by linarith) _)
        (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
    have h3 := Real.log_lt_log (pow_pos (by linarith) _) h2
    rw [Real.log_pow] at h3
    have h4 : 1 ≤ Real.log pr.Rs := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hR
    have h5 : ((lvJ pr M - 1 - 1 : ℕ) : ℝ) = (lvJ pr M : ℝ) - 2 := by
      rw [Nat.sub_sub, Nat.cast_sub hH2]; norm_num
    rw [h5] at h3
    have h6 : (lvJ pr M : ℝ) - 2 ≤ ((lvJ pr M : ℝ) - 2) * Real.log pr.Rs :=
      le_mul_of_one_le_right (by
        have : (2 : ℝ) ≤ lvJ pr M := by exact_mod_cast hH2
        linarith) h4
    linarith
  have hpath : 2 ≤ cPath pr * (pr.C₁ * Real.log M) := by
    unfold cPath
    have h1 : 1600 ≤ Real.log M * pr.τ := (div_le_iff₀ hτ0).1 hΛτ
    have h2 := mul_le_mul_of_nonneg_left (show Real.log M ≤ pr.C₁ * Real.log M from
      le_mul_of_one_le_left hΛ0.le (by linarith)) hτ0.le
    linarith
  have hk := fun j => prefix_k (pr := pr) (M := M) hC0.le hR1.le hΛ0.le hτ0 hpath j
  have hk' : ∀ j, pr.τ * levelTime pr.C₁ pr.Rs M j ≤
      1600 * (pathLen (cPath pr) pr.C₁ pr.Rs M j : ℝ) := fun j => by
    have h := (hk j).1
    unfold cPath at h ⊢
    linarith
  have hT : ∀ j, pr.C₁ * Real.log M ≤ levelTime pr.C₁ pr.Rs M j :=
    fun j => prefix_level_ge hC0.le hR1.le hΛ0.le j
  have hT0 : ∀ j, 0 < levelTime pr.C₁ pr.Rs M j := fun j => hCΛ.trans_le (hT j)
  have hk0 : ∀ j, (0 : ℝ) < pathLen (cPath pr) pr.C₁ pr.Rs M j := fun j => by
    linarith [(hk j).2.1]
  -- the next ordinary time
  have hsucc : ∀ j, 1 ≤ j → j < lvJ pr M →
      lvT pr M (j + 1) = pr.Rs * levelTime pr.C₁ pr.Rs M j := by
    intro j hj hjH
    rw [prefix_T_ord (by omega : j + 1 ≤ lvJ pr M)]
    unfold levelTime
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  have hlast : lvT pr M (lvJ pr M + 1) =
      levelTime pr.C₁ pr.Rs M (lvJ pr M) * D ^ (6 / 100000 : ℝ) := by
    rw [prefix_T_round le_rfl]
    unfold roundTime
    rw [hdP, Nat.cast_one, mul_one]
    rfl
  have hc₁ : 0 < lo.d₁ * pr.τ / 200 := by positivity
  refine ⟨⟨hτ0, hτ1⟩, ⟨hC, hR⟩, hH, ⟨hM1, hΛ⟩, ⟨hH2, hHΛ, ?_⟩, hpath, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, hMc⟩
  · exact hfl.2.1
  · -- the tree row
    have hB : ∀ j ∈ Finset.Icc 1 (lvJ pr M), lvT pr M (j + 1) /
        ((Real.log M)⁻¹ ^ 2 * lvU pr M j) ≤
        1600 * pr.Rs * Real.log M ^ 2 / (pr.τ * D ^ (6 / 100000 : ℝ)) := by
      intro j hj
      obtain ⟨hj1, hjH⟩ := Finset.mem_Icc.1 hj
      rw [prefix_U_ord hjH, hdP]
      have h6 := hpos (6 / 100000)
      have h12 := hpos (12 / 100000)
      have hkj := hk0 j
      rw [div_le_div_iff₀ (mul_pos (pow_pos (inv_pos.2 hΛ0) 2) (mul_pos h12 hkj))
        (mul_pos hτ0 h6)]
      have e : 1600 * pr.Rs * Real.log M ^ 2 *
          ((Real.log M)⁻¹ ^ 2 * (D ^ (12 / 100000 : ℝ) * pathLen (cPath pr) pr.C₁ pr.Rs M j)) =
          pr.Rs * D ^ (12 / 100000 : ℝ) * (1600 * pathLen (cPath pr) pr.C₁ pr.Rs M j) := by
        rw [inv_pow]; field_simp
      rw [e]
      have h612 : D ^ (6 / 100000 : ℝ) ≤ D ^ (12 / 100000 : ℝ) := hmono (by norm_num)
      rcases lt_or_eq_of_le hjH with hjlt | hjeq
      · rw [hsucc j hj1 hjlt]
        calc pr.Rs * levelTime pr.C₁ pr.Rs M j * (pr.τ * D ^ (6 / 100000 : ℝ))
            = pr.Rs * D ^ (6 / 100000 : ℝ) * (pr.τ * levelTime pr.C₁ pr.Rs M j) := by ring
          _ ≤ pr.Rs * D ^ (12 / 100000 : ℝ) * (1600 * pathLen (cPath pr) pr.C₁ pr.Rs M j) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h612 (by linarith)) (hk' j)
                (mul_nonneg hτ0.le (hT0 j).le) (mul_nonneg (by linarith) h12.le)
      · rw [hjeq, hlast]
        calc levelTime pr.C₁ pr.Rs M (lvJ pr M) * D ^ (6 / 100000 : ℝ) *
              (pr.τ * D ^ (6 / 100000 : ℝ))
            = (D ^ (6 / 100000 : ℝ) * D ^ (6 / 100000 : ℝ)) *
              (pr.τ * levelTime pr.C₁ pr.Rs M (lvJ pr M)) := by ring
          _ = 1 * D ^ (12 / 100000 : ℝ) * (pr.τ * levelTime pr.C₁ pr.Rs M (lvJ pr M)) := by
              rw [hadd, one_mul]; norm_num
          _ ≤ pr.Rs * D ^ (12 / 100000 : ℝ) *
              (1600 * pathLen (cPath pr) pr.C₁ pr.Rs M (lvJ pr M)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) h12.le) (hk' _)
                (mul_nonneg hτ0.le (hT0 _).le) (mul_nonneg (by linarith) h12.le)
    have hS1 := Finset.sum_le_card_nsmul _ _ _ hB
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hS1
    have hS2 : ∑ j ∈ Finset.Ioc (lvJ pr M) (lvJ pr M + 499), lvT pr M (j + 1) / lvU pr M j =
        499 * D ^ (-(2 / 100000) : ℝ) := by
      have h : ∀ j ∈ Finset.Ioc (lvJ pr M) (lvJ pr M + 499),
          lvT pr M (j + 1) / lvU pr M j = D ^ (-(2 / 100000) : ℝ) := by
        intro j hj
        rw [Finset.mem_Ioc] at hj
        obtain ⟨s, rfl⟩ : ∃ s, j = lvJ pr M + s := ⟨j - lvJ pr M, by omega⟩
        rw [show lvJ pr M + s + 1 = lvJ pr M + (s + 1) by omega,
          prefix_T_round (by omega), prefix_U_round (by omega), ← hdP]
        exact hsch.2.2.2.2.2 s
      rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left,
        nsmul_eq_mul]
      norm_num
    rw [hS2]
    have hb0 : 0 ≤ 1600 * pr.Rs * Real.log M ^ 2 / (pr.τ * D ^ (6 / 100000 : ℝ)) :=
      div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_pos hτ0 (hpos _)).le
    have hS1' : ∑ j ∈ Finset.Icc 1 (lvJ pr M), lvT pr M (j + 1) /
        ((Real.log M)⁻¹ ^ 2 * lvU pr M j) ≤
        3200 * pr.Rs * (1 + Real.log M) ^ 3 / (pr.τ * D ^ (6 / 100000 : ℝ)) := by
      refine hS1.trans ?_
      have h1 : (lvJ pr M : ℝ) ≤ 2 * (1 + Real.log M) := by linarith
      have h2 : Real.log M ^ 2 ≤ (1 + Real.log M) ^ 2 :=
        pow_le_pow_left₀ hΛ0.le (by linarith) 2
      calc (lvJ pr M : ℝ) * (1600 * pr.Rs * Real.log M ^ 2 / (pr.τ * D ^ (6 / 100000 : ℝ)))
          ≤ (2 * (1 + Real.log M)) *
              (1600 * pr.Rs * (1 + Real.log M) ^ 2 / (pr.τ * D ^ (6 / 100000 : ℝ))) :=
            mul_le_mul h1 (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 (by linarith)) (mul_pos hτ0 (hpos _)).le) hb0
              (by linarith)
        _ = _ := by ring
    have hA : 268 * (3200 * pr.Rs * (1 + Real.log M) ^ 3 / (pr.τ * D ^ (6 / 100000 : ℝ))) ≤
        lo.a₁ / 2 := by
      have h6 := hpos (6 / 100000)
      rw [mul_div_assoc', div_le_iff₀ (mul_pos hτ0 h6)]
      have h := mul_le_mul_of_nonneg_left E1 (show 0 ≤ pr.τ * lo.a₁ / 2 by positivity)
      have e : pr.τ * lo.a₁ / 2 * (268 * 3200 * pr.Rs * 2 / (pr.τ * lo.a₁) *
          (1 + Real.log M) ^ 3) = 268 * (3200 * pr.Rs * (1 + Real.log M) ^ 3) := by
        field_simp
      rw [e] at h
      linarith
    have hB' : 268 * (499 * D ^ (-(2 / 100000) : ℝ)) ≤ lo.a₁ / 2 := by
      have h2 := hpos (2 / 100000)
      rw [Real.rpow_neg hD0.le, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ h2]
      have h := mul_le_mul_of_nonneg_left E2 (show 0 ≤ lo.a₁ / 2 by positivity)
      have e : lo.a₁ / 2 * (268 * 499 * 2 / lo.a₁) = 268 * 499 := by field_simp
      rw [e] at h
      linarith
    have h := mul_le_mul_of_nonneg_left hS1' (by norm_num : (0 : ℝ) ≤ 268)
    linarith
  · -- the charge row
    intro j hj hjH
    have hTj := hT0 j
    have hkj := hk0 j
    change 268 * lvT pr M (j + 1) ≤
      lo.d₁ * pr.τ / 200 * (levelTime pr.C₁ pr.Rs M j * pathLen (cPath pr) pr.C₁ pr.Rs M j)
    rcases lt_or_eq_of_le hjH with hjlt | hjeq
    · rw [hsucc j hj hjlt]
      have h1 : 268 * pr.Rs ≤ lo.d₁ * pr.τ / 200 * pathLen (cPath pr) pr.C₁ pr.Rs M j := by
        have h2 : 268 * pr.Rs * 320000 ≤ Real.log M * (lo.d₁ * pr.τ ^ 2) :=
          (div_le_iff₀ (by positivity)).1 hΛR
        have h3 : pr.τ * Real.log M ≤ 1600 * pathLen (cPath pr) pr.C₁ pr.Rs M j :=
          (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hΛ0.le (by linarith)).trans (hT j))
            hτ0.le).trans (hk' j)
        have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hd.le hτ0.le)
        linarith
      calc 268 * (pr.Rs * levelTime pr.C₁ pr.Rs M j)
          = levelTime pr.C₁ pr.Rs M j * (268 * pr.Rs) := by ring
        _ ≤ levelTime pr.C₁ pr.Rs M j *
              (lo.d₁ * pr.τ / 200 * pathLen (cPath pr) pr.C₁ pr.Rs M j) :=
            mul_le_mul_of_nonneg_left h1 hTj.le
        _ = _ := by ring
    · rw [hjeq, hlast]
      have h1 : 268 * D ^ (6 / 100000 : ℝ) ≤
          lo.d₁ * pr.τ / 200 * pathLen (cPath pr) pr.C₁ pr.Rs M (lvJ pr M) := by
        have h2 : 268 * 320000 ≤ D ^ (999995 / 100 : ℝ) * (lo.d₁ * pr.τ ^ 2) :=
          (div_le_iff₀ (by positivity)).1 E4
        have h3 : pr.τ * (M * D ^ (-(4 / 100) : ℝ)) ≤
            1600 * pathLen (cPath pr) pr.C₁ pr.Rs M (lvJ pr M) :=
          (mul_le_mul_of_nonneg_left hTH hτ0.le).trans (hk' _)
        rw [hMx] at h3
        have h4 : D ^ (999995 / 100 : ℝ) * D ^ (6 / 100000 : ℝ) ≤
            D ^ (10000 + -(4 / 100) : ℝ) := by
          rw [hadd]; exact hmono (by norm_num)
        have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hd.le hτ0.le)
        have h6 := mul_le_mul_of_nonneg_right h2 (hpos (6 / 100000)).le
        have h7 := mul_le_mul_of_nonneg_left h4
          (show 0 ≤ lo.d₁ * pr.τ ^ 2 by positivity)
        linarith
      calc 268 * (levelTime pr.C₁ pr.Rs M (lvJ pr M) * D ^ (6 / 100000 : ℝ))
          = levelTime pr.C₁ pr.Rs M (lvJ pr M) * (268 * D ^ (6 / 100000 : ℝ)) := by ring
        _ ≤ levelTime pr.C₁ pr.Rs M (lvJ pr M) *
              (lo.d₁ * pr.τ / 200 * pathLen (cPath pr) pr.C₁ pr.Rs M (lvJ pr M)) :=
            mul_le_mul_of_nonneg_left h1 (hT0 _).le
        _ = _ := by ring
  · -- `c_1Λ`
    have h := (div_le_iff₀ (mul_pos hd hτ0)).1 hΛa
    linarith
  · rw [hdP]; exact E3
  · -- no charged failure at `H`
    change 332 * (lo.Cq + 1) * M ≤ lo.d₁ * pr.τ / 200 *
      (levelTime pr.C₁ pr.Rs M (lvJ pr M) * pathLen (cPath pr) pr.C₁ pr.Rs M (lvJ pr M))
    have h2 : 332 * (lo.Cq + 1) * 320000 ≤ D ^ (999992 / 100 : ℝ) * (lo.d₁ * pr.τ ^ 2) :=
      (div_le_iff₀ (by positivity)).1 E5
    have h3 := mul_le_mul_of_nonneg_left (hk' (lvJ pr M)) (hT0 (lvJ pr M)).le
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg hM0.le (hpos (-(4 / 100))).le) hTH 2) hτ0.le
    have e : (M * D ^ (-(4 / 100) : ℝ)) ^ 2 = M * D ^ (999992 / 100 : ℝ) := by
      rw [sq, mul_assoc, mul_left_comm (D ^ (-(4 / 100) : ℝ)), hadd]
      rw [show (999992 / 100 : ℝ) = 10000 + (-(4 / 100) + -(4 / 100)) by norm_num,
        ← hadd 10000, ← hMD]
    rw [e] at h4
    have h5 := mul_le_mul_of_nonneg_left h2 hM0.le
    have h6 := mul_le_mul_of_nonneg_left (show pr.τ * (M * D ^ (999992 / 100 : ℝ)) ≤
      1600 * (levelTime pr.C₁ pr.Rs M (lvJ pr M) *
        pathLen (cPath pr) pr.C₁ pr.Rs M (lvJ pr M)) by linarith) (mul_nonneg hd.le hτ0.le)
    linarith
  · rw [hdP]; exact E6
  · -- the number of levels
    have h1 : lastTime M = D ^ (10000 + -(1 / 10000) : ℝ) := by
      unfold lastTime
      rw [hdP, hMx]
    have h2 : D ^ (9999 : ℝ) ≤ lastTime M := h1 ▸ hmono (by norm_num)
    have h3 : 0 ≤ lastTime M := (hpos _).le.trans h2
    linarith
/-- The scalar rows hold in the order of §33. -/
private theorem prefix_order {lo : TrnLow} (hlo : lo.OK) :
    InOrder fun pr _ M => Prefix_Rows lo pr M := by
  unfold InOrder
  refine Eventually.of_forall fun k => Eventually.of_forall fun H₁ => ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 40000 by norm_num)] with τ hτ
  refine Eventually.of_forall fun α => Eventually.of_forall fun H₂ => Eventually.of_forall
    fun Hs => ?_
  filter_upwards [eventually_ge_atTop (833 : ℝ)] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with Rs hRs
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ => ?_
  filter_upwards [eventually_ge_atTop (1000 * (lo.Cq + 1) / lo.a₁ + 2000 / τ)] with H₃ hH₃ e _
  refine Eventually.of_forall fun cv => Eventually.of_forall fun AF =>
    Eventually.of_forall fun N0 => ?_
  exact prefix_rows_eventually hlo ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩
    ⟨hτ.1, hτ.2⟩ ⟨hC₁, hRs⟩ hH₃

/-! ### The graphs of the host -/

section Graphs

variable {lo : TrnLow} {pr : CenPar} {e M : ℝ} {h : TrnHost}

/-- The sites of two supertiles at grid distance at most `5` are within `e^{10T_j}`, `j ≥ 2`. -/
private theorem prefix_sep (hr : Prefix_Rows lo pr M) {j : ℕ} (hj : 2 ≤ j) :
    12 * (M ^ (30 * pr.C₁) * Real.log M ^ 2) ≤ Real.exp (10 * lvT pr M j) := by
  obtain ⟨hM, hΛ⟩ := hr.size
  obtain ⟨hC, hR⟩ := hr.sched
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hT2 : lvT pr M 2 = pr.C₁ * Real.log M * pr.Rs := by
    rw [prefix_T_ord hr.levels.1]
    unfold levelTime
    norm_num
  have hTj : pr.C₁ * Real.log M * pr.Rs ≤ lvT pr M j :=
    hT2 ▸ prefix_T_mono (by linarith) (by linarith) hΛ0.le hM.le hj
  have h12 : (12 : ℝ) ≤ Real.exp 11 := by
    have := Real.add_one_le_exp (11 : ℝ)
    linarith
  have hsq : Real.log M ^ 2 ≤ Real.exp (2 * Real.log M) := by
    have h1 : Real.log M ≤ Real.exp (Real.log M) := by linarith [Real.add_one_le_exp (Real.log M)]
    have h2 := pow_le_pow_left₀ hΛ0.le h1 2
    rwa [← Real.exp_natCast_mul, Nat.cast_ofNat] at h2
  calc 12 * (M ^ (30 * pr.C₁) * Real.log M ^ 2)
      ≤ Real.exp 11 * (Real.exp (Real.log M * (30 * pr.C₁)) * Real.exp (2 * Real.log M)) := by
        rw [← Real.rpow_def_of_pos hM0]
        exact mul_le_mul h12 (mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hM0.le _))
          (mul_nonneg (Real.rpow_nonneg hM0.le _) (sq_nonneg _)) (Real.exp_pos _).le
    _ = Real.exp (11 + (Real.log M * (30 * pr.C₁) + 2 * Real.log M)) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (10 * lvT pr M j) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : 4 * (pr.C₁ * Real.log M) ≤ pr.C₁ * Real.log M * pr.Rs := by
          rw [mul_comm (pr.C₁ * Real.log M)]
          exact mul_le_mul_of_nonneg_right hR (mul_nonneg (by linarith) hΛ0.le)
        have h2 : 833 * Real.log M ≤ pr.C₁ * Real.log M := mul_le_mul_of_nonneg_right hC hΛ0.le
        linarith

/-- Supertiles at grid distance at most `5` are near at radius `e^{10T_j}`, `j ≥ 2`. -/
private theorem prefix_near5 (ok : h.OK lo pr e M) (hr : Prefix_Rows lo pr M)
    {A A' : TileIndex h.N₁ h.N₂} (hd : indexDist A A' ≤ 5) {j : ℕ} (hj : 2 ≤ j) :
    h.Near (Real.exp (10 * lvT pr M j)) A A' := by
  obtain ⟨x, hx⟩ := ok.onto A
  obtain ⟨z, hz⟩ := ok.onto A'
  refine ⟨x, z, hx, hz, (ok.tiles A A' x z hx hz).2.trans (le_trans ?_ (prefix_sep hr hj))⟩
  have h1 : (indexDist A A' : ℝ) ≤ 5 := by exact_mod_cast hd
  have h2 : 0 ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (by linarith [hr.size.1]) _) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (by linarith) h2

/-- Nearness is monotone in the radius. -/
private theorem prefix_near_mono {s s' : ℝ} (hs : s ≤ s') {A A' : TileIndex h.N₁ h.N₂}
    (hA : h.Near s A A') : h.Near s' A A' := by
  obtain ⟨x, z, hx, hz, hd⟩ := hA
  exact ⟨x, z, hx, hz, hd.trans hs⟩

/-- The static graphs increase. -/
private theorem prefix_Gs_mono (ok : h.OK lo pr e M) (hr : Prefix_Rows lo pr M) (j : ℕ)
    (hj : 1 ≤ j) : h.Gs j ≤ h.Gs (j + 1) := by
  intro A A' hAA'
  have hC : 0 ≤ pr.C₁ := by linarith [hr.sched.1]
  have hR : 1 ≤ pr.Rs := by linarith [hr.sched.2]
  have hΛ : 0 ≤ Real.log M := by linarith [hr.size.2]
  have hM : 1 ≤ M := hr.size.1.le
  have hH := hr.levels.1
  have hT := fun i k (hik : i ≤ k) => prefix_T_mono (pr := pr) hC hR hΛ hM hik
  rcases lt_trichotomy j 1 with h1 | h1 | h1
  · omega
  · subst h1
    obtain ⟨hne, hd⟩ := (ok.first A A').1.1 hAA'
    refine (ok.edges.1 2 le_rfl hH A A').2 ⟨hne, prefix_near_mono (Real.exp_le_exp.2 ?_)
      (prefix_near5 ok hr hd le_rfl)⟩
    have h0 : pr.C₁ * Real.log M ≤ lvT pr M 2 := by
      rw [prefix_T_ord hH]
      exact prefix_level_ge hC hR hΛ 2
    have := (mul_nonneg hC hΛ).trans h0
    linarith
  rcases lt_trichotomy j (lvJ pr M) with h2 | h2 | h2
  · obtain ⟨hne, hn⟩ := (ok.edges.1 j (by omega) (by omega) A A').1 hAA'
    refine (ok.edges.1 (j + 1) (by omega) (by omega) A A').2 ⟨hne, prefix_near_mono
      (Real.exp_le_exp.2 ?_) hn⟩
    linarith [hT j (j + 1) (by omega)]
  · rw [ok.edges.2.1 (j + 1) (by omega), ← h2]
    exact hAA'
  · rw [ok.edges.2.1 (j + 1) (by omega), ← ok.edges.2.1 j h2]
    exact hAA'

/-- The ordinary edges increase. -/
private theorem prefix_Ga_mono (ok : h.OK lo pr e M) (hr : Prefix_Rows lo pr M) (j : ℕ)
    (hj : 1 ≤ j) : h.Ga j ≤ h.Ga (j + 1) := by
  intro A A' hAA'
  have hC : 0 ≤ pr.C₁ := by linarith [hr.sched.1]
  have hR : 1 ≤ pr.Rs := by linarith [hr.sched.2]
  have hΛ : 0 ≤ Real.log M := by linarith [hr.size.2]
  have hM : 1 ≤ M := hr.size.1.le
  rcases eq_or_lt_of_le hj with h1 | h1
  · subst h1
    obtain ⟨hne, hd⟩ := (ok.first A A').2.1 hAA'
    exact (ok.edges.2.2 2 le_rfl A A').2 ⟨hne, prefix_near5 ok hr hd le_rfl⟩
  · obtain ⟨hne, hn⟩ := (ok.edges.2.2 j h1 A A').1 hAA'
    refine (ok.edges.2.2 (j + 1) (by omega) A A').2 ⟨hne, prefix_near_mono
      (Real.exp_le_exp.2 ?_) hn⟩
    linarith [prefix_T_mono (pr := pr) hC hR hΛ hM (Nat.le_succ j)]

/-- The actual graphs increase. -/
private theorem prefix_act_mono (ok : h.OK lo pr e M) (hr : Prefix_Rows lo pr M) (ω : h.Ω) (j : ℕ)
    (hj : 1 ≤ j) : (h.gdT pr M ω).act j ≤ (h.gdT pr M ω).act (j + 1) :=
  fun _ _ hxy => hxy.imp (fun hx => prefix_Ga_mono ok hr j hj hx)
    fun hx => ⟨prefix_Gs_mono ok hr j hj hx.1, hx.2⟩

/-- The two first graphs are equal. -/
private theorem prefix_first (ok : h.OK lo pr e M) : h.Gs 1 = h.Ga 1 := by
  ext A A'
  rw [(ok.first A A').1, (ok.first A A').2]

/-- The first actual graph joins only supertiles at grid distance at most `5`. -/
private theorem prefix_act_first (ok : h.OK lo pr e M) (ω : h.Ω) (A A' : TileIndex h.N₁ h.N₂)
    (hA : ((h.gdT pr M ω).act 1).Adj A A') : indexDist A A' ≤ 5 := by
  rcases hA with hA | hA
  · exact ((ok.first A A').2.1 hA).2
  · exact ((ok.first A A').1.1 hA.1).2

/-- The cost of an edge of level `j + 1` is at most `67T_{j+1}`. -/
private theorem prefix_edge (ok : h.OK lo pr e M) (hr : Prefix_Rows lo pr M) (ω : h.Ω) {j : ℕ}
    (hj : 1 ≤ j) (A A' : TileIndex h.N₁ h.N₂)
    (hA : ((h.gdT pr M ω).act (j + 1)).Adj A A') : edgeCost A A' ≤ 67 * lvT pr M (j + 1) := by
  have hC : 0 ≤ pr.C₁ := by linarith [hr.sched.1]
  have hR : 1 ≤ pr.Rs := by linarith [hr.sched.2]
  have hΛ : 0 ≤ Real.log M := by linarith [hr.size.2]
  have hM : 1 ≤ M := hr.size.1.le
  have hM0 : 0 < M := by linarith
  have hH := hr.levels.1
  set T := lvT pr M (j + 1) with hTd
  -- the ends hold sites at distance at most `e^{11T}`
  have hnear : h.Near (Real.exp (11 * T)) A A' := by
    have hTj0 : 0 ≤ T := by
      have h0 : pr.C₁ * Real.log M ≤ lvT pr M 1 := by
        rw [prefix_T_ord (by omega : 1 ≤ lvJ pr M)]
        exact prefix_level_ge hC hR hΛ 1
      exact ((mul_nonneg hC hΛ).trans h0).trans (prefix_T_mono hC hR hΛ hM (by omega))
    rcases hA with hA | hA
    · exact prefix_near_mono (Real.exp_le_exp.2 (by linarith))
        ((ok.edges.2.2 (j + 1) (by omega) A A').1 hA).2
    · rcases le_or_gt (j + 1) (lvJ pr M) with h1 | h1
      · exact ((ok.edges.1 (j + 1) (by omega) h1 A A').1 hA.1).2
      · have hG : (h.Gs (lvJ pr M)).Adj A A' := by
          rw [← ok.edges.2.1 (j + 1) h1]; exact hA.1
        refine prefix_near_mono (Real.exp_le_exp.2 ?_) ((ok.edges.1 _ hH le_rfl A A').1 hG).2
        exact mul_le_mul_of_nonneg_left (prefix_T_mono hC hR hΛ hM h1.le) (by norm_num)
  obtain ⟨x, z, hx, hz, hxz⟩ := hnear
  have hS : 1 ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hM (by positivity))
      (one_le_pow₀ (by linarith [hr.size.2]))
  have hd : (indexDist A A' : ℝ) ≤ 1 + Real.exp (11 * T) := by
    have h1 := (ok.tiles A A' x z hx hz).1.trans hxz
    rcases Nat.eq_zero_or_pos (indexDist A A') with h0 | h0
    · rw [h0, Nat.cast_zero]; positivity
    · have h2 : (1 : ℝ) ≤ indexDist A A' := by exact_mod_cast h0
      have h3 := le_mul_of_one_le_right (show 0 ≤ (indexDist A A' : ℝ) - 1 by linarith) hS
      linarith
  have hTbig : 833 * 400 ≤ T := by
    have h0 : pr.C₁ * Real.log M ≤ lvT pr M 1 := by
      rw [prefix_T_ord (by omega : 1 ≤ lvJ pr M)]
      exact prefix_level_ge hC hR hΛ 1
    have h1 : 833 * 400 ≤ pr.C₁ * Real.log M :=
      mul_le_mul hr.sched.1 hr.size.2 (by norm_num) hC
    exact (h1.trans h0).trans (prefix_T_mono hC hR hΛ hM (by omega))
  have h1 : 1 + (indexDist A A' : ℝ) ≤ 3 * Real.exp (11 * T) := by
    have h2 : (1 : ℝ) ≤ Real.exp (11 * T) := Real.one_le_exp (by linarith)
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  unfold edgeCost
  linarith

/-- On a set with `2|S| ≤ M^{C_1}` an ordinary path inside the set is a static edge. -/
private theorem prefix_geo (ok : h.OK lo pr e M) (hr : Prefix_Rows lo pr M) (ω : h.Ω)
    (S : Finset (TileIndex h.N₁ h.N₂))
    (hS : 2 * (S.card : ℝ) ≤ Real.exp (pr.C₁ * Real.log M)) : GeoOn (h.gdT pr M ω) S := by
  intro j hj hjH x y hxy hreach
  have hC : 0 ≤ pr.C₁ := by linarith [hr.sched.1]
  have hR : 1 ≤ pr.Rs := by linarith [hr.sched.2]
  have hΛ : 0 ≤ Real.log M := by linarith [hr.size.2]
  have hM : 1 ≤ M := hr.size.1.le
  have hM0 : 0 < M := by linarith
  change (h.Gs j).Adj x y
  refine (ok.edges.1 j hj hjH x y).2 ⟨fun hc => hxy (Subtype.ext hc), ?_⟩
  set T := lvT pr M j with hTd
  set S0 := M ^ (30 * pr.C₁) * Real.log M ^ 2 with hS0d
  have hS0 : 0 ≤ S0 := mul_nonneg (Real.rpow_nonneg hM0.le _) (sq_nonneg _)
  have h12 : 12 * S0 ≤ Real.exp (10 * T) := prefix_sep hr hj
  have key : ∀ (u v : (S : Set (TileIndex h.N₁ h.N₂)))
      (w : ((h.Ga j).induce (S : Set (TileIndex h.N₁ h.N₂))).Walk u v) (a : Site h.L),
      h.tile a = u → ∃ b : Site h.L, h.tile b = v ∧
        (torusDist a b : ℝ) ≤ w.length * (Real.exp (10 * T) + 2 * S0) := by
    intro u v w
    induction w with
    | nil =>
      intro a ha
      exact ⟨a, ha, by simp [torusDist_self]⟩
    | @cons u u' v hadj w ih =>
      intro a ha
      have hadj' : (h.Ga j).Adj u u' := hadj
      obtain ⟨-, a', b', ha', hb', hd⟩ := (ok.edges.2.2 j hj _ _).1 hadj'
      have h1 := (ok.tiles u u a a' ha ha').2
      have h0 : indexDist (u : TileIndex h.N₁ h.N₂) u = 0 := by simp [indexDist, cyclicDist]
      rw [h0, Nat.cast_zero, zero_add, mul_one] at h1
      obtain ⟨b, hb, hd'⟩ := ih b' hb'
      refine ⟨b, hb, ?_⟩
      have htri : torusDist a b ≤ torusDist a a' + torusDist a' b' + torusDist b' b :=
        (prefix_triangle a b' b).trans (Nat.add_le_add_right (prefix_triangle a a' b') _)
      have htri' : (torusDist a b : ℝ) ≤
          torusDist a a' + torusDist a' b' + torusDist b' b := by exact_mod_cast htri
      rw [SimpleGraph.Walk.length_cons, Nat.cast_add_one]
      rw [← hS0d] at h1
      linarith
  obtain ⟨w, hw⟩ := hreach.exists_isPath
  have hlen : (w.length : ℝ) ≤ S.card := by
    have h1 := hw.length_lt
    have h2 : Fintype.card (S : Set (TileIndex h.N₁ h.N₂)) = S.card := by simp
    exact_mod_cast (h2 ▸ h1).le
  obtain ⟨a, ha⟩ := ok.onto x
  obtain ⟨b, hb, hd⟩ := key x y w a ha
  refine ⟨a, b, ha, hb, hd.trans ?_⟩
  have h1 : Real.exp (10 * T) + 2 * S0 ≤ 2 * Real.exp (10 * T) := by
    linarith [Real.exp_pos (10 * T)]
  have h2 : pr.C₁ * Real.log M ≤ T := by
    refine le_trans ?_ (prefix_T_mono (pr := pr) hC hR hΛ hM (show 1 ≤ j by omega))
    rw [prefix_T_ord (by have := hr.levels.1; omega : 1 ≤ lvJ pr M)]
    exact prefix_level_ge hC hR hΛ 1
  calc (w.length : ℝ) * (Real.exp (10 * T) + 2 * S0)
      ≤ (S.card : ℝ) * (2 * Real.exp (10 * T)) :=
        mul_le_mul hlen h1 (add_nonneg (Real.exp_pos _).le (by linarith)) (Nat.cast_nonneg _)
    _ = 2 * (S.card : ℝ) * Real.exp (10 * T) := by ring
    _ ≤ Real.exp T * Real.exp (10 * T) :=
        mul_le_mul_of_nonneg_right (hS.trans (Real.exp_le_exp.2 h2)) (Real.exp_pos _).le
    _ = Real.exp (11 * T) := by rw [← Real.exp_add]; ring_nf

end Graphs

/-! ### The bounds on one component -/

/-- (34.8)–(34.11) [trn:prefix], [trn:unmarked], [trn:covers], [trn:prev] for one component tested
at the round `s`, on graph data of the shape of §34.2 off the exceptional set of the forest
iteration; the rank is not included. -/
private theorem prefix_cand {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {lo : TrnLow} (hlo : lo.OK)
    {pr : CenPar} {M : ℝ} (hr : Prefix_Rows lo pr M) (D : GraphData (TileIndex N₁ N₂))
    (hJ : D.J = lvJ pr M) (hJt : D.Jt = lvJ pr M + 499) (hU : D.U = lvU pr M)
    (hδ : D.δ = (Real.log M)⁻¹ ^ 2) (hB : ∀ A, 0 ≤ D.B A)
    (hact : ∀ A, D.B A = 0 ∨ actCost M < D.B A)
    (hmono : ∀ j, 1 ≤ j → D.act j ≤ D.act (j + 1))
    (hs : ∀ j, 1 ≤ j → D.Gs j ≤ D.Gs (j + 1)) (h1 : D.Gs 1 = D.Ga 1)
    (fail : ℕ → Finset (TileIndex N₁ N₂) → Prop) {p : ℝ} (hp1 : 1 ≤ p) (hpM : p ≤ (lo.Cq + 1) * M)
    {s : ℕ} (hs1 : 1 ≤ s) (hs5 : s ≤ 500)
    (hpass : ∀ i, lvJ pr M < i → i < lvJ pr M + s → ∀ P, D.Elig fail i P → ¬ fail i P)
    {S : Finset (TileIndex N₁ N₂)}
    (hS : S ∈ comps (D.act (lvJ pr M + s)) (D.out fail (lvJ pr M + s - 1)))
    (hlight : s < 500 → D.wt S ≤ lvU pr M (lvJ pr M + s))
    (hgeo : 2 * (S.card : ℝ) ≤ Real.exp (pr.C₁ * Real.log M) → GeoOn D S)
    (hA : lo.a₁ * D.wt S +
      lo.d₁ * pr.τ / 200 * D.cost (lvTk pr M) (lvJ pr M + s) S + Real.log M * S.card ≤ 332 * p)
    (htree : 4 * treeCost S ≤ 332 * p) :
    S.Nonempty ∧ S ⊆ D.out fail 0 ∧ treeCost S ≤ 83 * p ∧ D.wt S ≤ pr.H₃ * p ∧
      (S.card : ℝ) ≤ pr.H₃ * (p * dPow M (-(14 / 10))) ∧
      ∑ A ∈ S with A ∉ D.marked, D.B A ≤ termU M ∧
      (∀ j, 1 ≤ j → j < lvJ pr M + s → ((comps (D.act j) S).card : ℝ) ≤
        pr.H₃ * (p * min (dPow M (-(14 / 10))) (Real.log M ^ 2 / lvT pr M j))) ∧
      ((comps (D.act (lvJ pr M + s - 1)) S).card : ℝ) ≤ pr.H₃ * mPrev M s := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCq, -, ha, -⟩, -, -, hd, -⟩ := hlo
  obtain ⟨hτ0, hτ1⟩ := hr.tau
  obtain ⟨hC, hR⟩ := hr.sched
  obtain ⟨hM1, hΛ⟩ := hr.size
  obtain ⟨hH2, -, hTH⟩ := hr.levels
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hC0 : 0 ≤ pr.C₁ := by linarith
  have hR1 : 1 ≤ pr.Rs := by linarith
  have hC₁Λ : 0 < pr.C₁ * Real.log M := mul_pos (by linarith) hΛ0
  set H := lvJ pr M with hHd
  -- the powers of `D`
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Transmission.transD M := ⟨_, rfl⟩
  have hdP : ∀ x : ℝ, dPow M x = E ^ x := fun x => by rw [hE]; rfl
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_rpow hM1.le (by norm_num)
  have hE0 : 0 < E := by linarith
  have hME : M = E ^ (10000 : ℝ) := by
    rw [hE, Transmission.transD, ← Real.rpow_mul hM0.le]; norm_num
  have hpos : ∀ x : ℝ, 0 < E ^ x := fun x => Real.rpow_pos_of_pos hE0 x
  have hadd : ∀ x y : ℝ, E ^ x * E ^ y = E ^ (x + y) := fun x y => (Real.rpow_add hE0 x y).symm
  have hmonoE : ∀ {x y : ℝ}, x ≤ y → E ^ x ≤ E ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le hE1 h
  -- the levels
  have hk := fun j => prefix_k (pr := pr) (M := M) hC0 hR1 hΛ0.le hτ0 hr.path j
  have hk' : ∀ j, pr.τ * levelTime pr.C₁ pr.Rs M j ≤
      1600 * (pathLen (cPath pr) pr.C₁ pr.Rs M j : ℝ) := fun j => by
    have h := (hk j).1
    unfold cPath at h ⊢
    linarith
  have hT : ∀ j, pr.C₁ * Real.log M ≤ levelTime pr.C₁ pr.Rs M j :=
    fun j => prefix_level_ge hC0 hR1 hΛ0.le j
  have hT0 : ∀ j, 0 < levelTime pr.C₁ pr.Rs M j := fun j => hC₁Λ.trans_le (hT j)
  have hlvT0 : ∀ j, 1 ≤ j → 0 < lvT pr M j := fun j hj => by
    refine lt_of_lt_of_le ?_ (prefix_T_mono hC0 hR1 hΛ0.le hM1.le hj)
    rw [prefix_T_ord (by omega : 1 ≤ lvJ pr M)]
    exact hT0 1
  have hTk : ∀ j, 0 < lvTk pr M j := fun j =>
    mul_pos (hT0 j) (lt_of_lt_of_le one_pos (hk j).2.1)
  have hUpos : ∀ j, 1 ≤ j → 0 < lvU pr M j := by
    intro j hj
    rcases le_or_gt j H with h | h
    · rw [prefix_U_ord h, hdP]
      exact mul_pos (hpos _) (lt_of_lt_of_le one_pos (hk j).2.1)
    · obtain ⟨i, rfl⟩ : ∃ i, j = H + i := ⟨j - H, by omega⟩
      rw [prefix_U_round (by omega), hdP]
      have h1 := hlvT0 (H + i) hj
      rw [prefix_T_round (by omega)] at h1
      exact mul_pos h1 (hpos _)
  set c₁ := lo.d₁ * pr.τ / 200 with hc₁d
  have hc₁ : 0 < c₁ := by positivity
  set F := D.cost (lvTk pr M) (H + s) S with hFd
  have hF0 : 0 ≤ F :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hTk j).le
  have hwt0 : 0 ≤ D.wt S := Finset.sum_nonneg fun x _ => hB x
  have hcard0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hwt : D.wt S ≤ 332 * p / lo.a₁ := by
    rw [le_div_iff₀ ha]
    have h1 := mul_nonneg hc₁.le hF0
    have h2 := mul_nonneg hΛ0.le hcard0
    linarith
  have hF : F ≤ 332 * p / c₁ := by
    rw [le_div_iff₀ hc₁]
    have h1 := mul_nonneg ha.le hwt0
    have h2 := mul_nonneg hΛ0.le hcard0
    linarith
  -- the ceiling
  have hH₃ := hr.ceil
  have hτinv : 0 ≤ 2000 / pr.τ := by positivity
  have hainv : ∀ c : ℝ, c ≤ 1000 * (lo.Cq + 1) → c / lo.a₁ ≤ pr.H₃ := fun c hc =>
    (div_le_div_of_nonneg_right hc ha.le).trans (by linarith)
  have h332 : 332 / lo.a₁ ≤ pr.H₃ := hainv _ (by linarith)
  have h664 : 664 / lo.a₁ ≤ pr.H₃ := hainv _ (by linarith)
  have h332C : 332 * (lo.Cq + 1) / lo.a₁ ≤ pr.H₃ :=
    hainv _ (mul_le_mul_of_nonneg_right (by norm_num) (by linarith))
  have hH₃τ : 1600 / pr.τ + 1 ≤ pr.H₃ := by
    have h1 : 1 ≤ 400 / pr.τ := by
      rw [le_div_iff₀ hτ0]; linarith
    have h2 : 2000 / pr.τ = 1600 / pr.τ + 400 / pr.τ := by ring
    have h3 : 0 ≤ 1000 * (lo.Cq + 1) / lo.a₁ := div_nonneg (by linarith) ha.le
    linarith
  have hH₃1 : 1 ≤ pr.H₃ := by
    have : 0 ≤ 1600 / pr.τ := by positivity
    linarith
  -- the support and the number of supertiles
  have hSout : S ⊆ D.out fail 0 :=
    (graphs_subset hS).trans (D.graphs_out_anti fail (Nat.zero_le _))
  have hcard : (S.card : ℝ) ≤ 332 / lo.a₁ * (p * dPow M (-(14 / 10))) := by
    have h1 : ∀ x ∈ S, E ^ (14 / 10 : ℝ) ≤ D.B x := by
      intro x hx
      have h0 := (D.graphs_mem_out_zero fail).1 (hSout hx)
      rcases hact x with h | h
      · linarith
      · exact hdP _ ▸ h.le
    have h2 := Finset.card_nsmul_le_sum S D.B _ h1
    rw [nsmul_eq_mul] at h2
    have h3 : (S.card : ℝ) * E ^ (14 / 10 : ℝ) ≤ 332 * p / lo.a₁ := h2.trans hwt
    have h4 : E ^ (14 / 10 : ℝ) * E ^ (-(14 / 10) : ℝ) = 1 := by
      rw [hadd, add_neg_cancel, Real.rpow_zero]
    have h5 := mul_le_mul_of_nonneg_right h3 (hpos (-(14 / 10))).le
    rw [mul_assoc, h4, mul_one] at h5
    rw [hdP]
    exact h5.trans_eq (by ring)
  have hcardH : (S.card : ℝ) ≤ pr.H₃ * (p * dPow M (-(14 / 10))) :=
    hcard.trans (mul_le_mul_of_nonneg_right h332
      (mul_nonneg (by linarith) (hdP _ ▸ (hpos _).le)))
  have hgeoS : GeoOn D S := by
    refine hgeo ?_
    have h1 : (S.card : ℝ) ≤ pr.H₃ * p := by
      refine hcardH.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      exact mul_le_of_le_one_right (by linarith)
        (hdP _ ▸ Real.rpow_le_one_of_one_le_of_nonpos hE1 (by norm_num))
    have h2 : (S.card : ℝ) * 2 ≤ M * M := by
      have h3 := mul_le_mul_of_nonneg_left hpM (show 0 ≤ pr.H₃ by linarith)
      have h4 := mul_le_mul_of_nonneg_right hr.card hM0.le
      linarith
    have h3 : M * M ≤ Real.exp (pr.C₁ * Real.log M) := by
      have h4 : Real.exp (2 * Real.log M) = M * M := by
        rw [two_mul, Real.exp_add, Real.exp_log hM0]
      rw [← h4]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hΛ0.le)
    linarith
  -- the pruning
  set μ := pr.τ / 800 * E ^ (-(139976 / 100000) : ℝ) with hμd
  have hμ0 : 0 ≤ μ := mul_nonneg (by positivity) (hpos _).le
  have hcostJ : D.cost (lvTk pr M) (D.J + 1) S = F := by
    rw [hFd]
    unfold GraphData.cost
    rw [hJ, min_self, min_eq_right (show H + 1 ≤ H + s by omega)]
  have hact0 : 0 ≤ actCost M := by
    change 0 ≤ dPow M (14 / 10)
    rw [hdP]
    exact (hpos _).le
  have hprune := inner_prune D hB (actCost M) hact0 hact
    (by rw [hδ]; exact ⟨pow_pos (inv_pos.2 hΛ0) 2,
      pow_lt_one₀ (inv_nonneg.2 hΛ0.le) (inv_lt_one_of_one_lt₀ (by linarith)) two_ne_zero⟩)
    (by rw [hJ, hJt]; omega) (fun j hj _ => hU ▸ hUpos j hj) hmono hs h1 fail (lvTk pr M)
    (fun j _ _ => hTk j) μ
    (fun j hj hjJ hlt => by
      rw [hJ] at hjJ
      rw [hU, prefix_U_ord hjJ] at hlt ⊢
      have h14 : actCost M = E ^ (14 / 10 : ℝ) := hdP _
      rw [h14, hdP] at hlt
      rw [hdP]
      change E ^ (12 / 100000 : ℝ) * (pathLen (cPath pr) pr.C₁ pr.Rs M j : ℝ) ≤
        μ * (levelTime pr.C₁ pr.Rs M j * pathLen (cPath pr) pr.C₁ pr.Rs M j)
      set k : ℝ := (pathLen (cPath pr) pr.C₁ pr.Rs M j : ℝ) with hkd
      set T := levelTime pr.C₁ pr.Rs M j with hTd
      have hk1 : 1 ≤ k := (hk j).2.1
      have hk2 : 800 * k ≤ pr.τ * T := by
        have h : k ≤ cPath pr * T := (hk j).2.2
        have e : cPath pr * T = pr.τ * T / 800 := by unfold cPath; ring
        linarith
      have h3 : E ^ (139988 / 100000 : ℝ) ≤ k := by
        have h4 : E ^ (14 / 10 : ℝ) = E ^ (12 / 100000 : ℝ) * E ^ (139988 / 100000 : ℝ) := by
          rw [hadd]; norm_num
        rw [h4] at hlt
        exact (lt_of_mul_lt_mul_left hlt (hpos _).le).le
      have h5 : E ^ (-(139976 / 100000) : ℝ) * E ^ (139988 / 100000 : ℝ) =
          E ^ (12 / 100000 : ℝ) := by
        rw [hadd]; norm_num
      have h6 : E ^ (139988 / 100000 : ℝ) ≤ pr.τ / 800 * T := h3.trans (by linarith)
      calc E ^ (12 / 100000 : ℝ) * k
          = E ^ (-(139976 / 100000) : ℝ) * E ^ (139988 / 100000 : ℝ) * k := by rw [h5]
        _ ≤ E ^ (-(139976 / 100000) : ℝ) * (pr.τ / 800 * T) * k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (hpos _).le) (by linarith)
        _ = μ * (T * k) := by simp only [hμd]; ring)
    (H + s) (by rw [hJ]; omega) (by rw [hJt]; omega)
    (fun i hi hir P hP => hpass i (hJ ▸ hi) hir P hP) S hS hgeoS
  obtain ⟨hunm, hord, hdiag⟩ := hprune
  rw [hcostJ, hδ, hJ] at hunm
  have hunmarked : ∑ A ∈ S with A ∉ D.marked, D.B A ≤ termU M := by
    have hfac : (1 - (Real.log M)⁻¹ ^ 2)⁻¹ ^ H ≤ 2 := by
      have hδ1 : (Real.log M)⁻¹ ^ 2 ≤ 1 :=
        pow_le_one₀ (inv_nonneg.2 hΛ0.le) (inv_le_one_of_one_le₀ (by linarith))
      have hJδ : (H : ℝ) * (Real.log M)⁻¹ ^ 2 ≤ 1 / 2 := by
        rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hΛ0 2)]
        have h1 : (H : ℝ) ≤ Real.log M + 2 := hr.levels.2.1
        have h2 := mul_le_mul_of_nonneg_right hΛ hΛ0.le
        linarith
      have hbern := one_add_mul_le_pow (a := -(Real.log M)⁻¹ ^ 2) (by linarith) H
      rw [← sub_eq_add_neg] at hbern
      rw [inv_pow]
      refine inv_le_of_inv_le₀ two_pos (le_trans ?_ hbern)
      rw [mul_neg, ← sub_eq_add_neg, inv_eq_one_div]
      linarith
    have hunm' : ∑ A ∈ S with A ∉ D.marked, D.B A ≤
        (1 - (Real.log M)⁻¹ ^ 2)⁻¹ ^ H * (μ * F) := by
      convert hunm
    refine hunm'.trans ?_
    have hμF : μ * F ≤ μ * (332 * p / c₁) := mul_le_mul_of_nonneg_left hF hμ0
    have h1 : (1 - (Real.log M)⁻¹ ^ 2)⁻¹ ^ H * (μ * F) ≤ 2 * (μ * (332 * p / c₁)) :=
      mul_le_mul hfac hμF (mul_nonneg hμ0 hF0) zero_le_two
    have h2 : 2 * (μ * (332 * p / c₁)) =
        166 * p * E ^ (-(139976 / 100000) : ℝ) / lo.d₁ := by
      have hτne := hτ0.ne'
      have hdne := hd.ne'
      rw [hμd, hc₁d]
      field_simp
      ring
    have h3 : 166 * p * E ^ (-(139976 / 100000) : ℝ) / lo.d₁ ≤
        166 * (lo.Cq + 1) / lo.d₁ * M * E ^ (-(139976 / 100000) : ℝ) := by
      have h4 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpM (show (0 : ℝ) ≤ 166 by norm_num))
        (hpos (-(139976 / 100000))).le
      refine (div_le_div_of_nonneg_right h4 hd.le).trans_eq ?_
      ring
    have h5 : 166 * (lo.Cq + 1) / lo.d₁ * M * E ^ (-(139976 / 100000) : ℝ) ≤ termU M := by
      have h6 := hr.unmarked
      rw [hdP] at h6
      have h7 : E ^ (19976 / 100000 : ℝ) * E ^ (-(139976 / 100000) : ℝ) =
          E ^ (-(12 / 10) : ℝ) := by
        rw [hadd]; norm_num
      unfold termU
      rw [hdP, ← h7]
      have h8 := mul_le_mul_of_nonneg_right h6
        (mul_nonneg hM0.le (hpos (-(139976 / 100000))).le)
      linarith
    linarith
  -- the parts at the levels below the round
  have hcomps : ∀ j, ((comps (D.act j) S).card : ℝ) ≤ S.card := fun j => by
    refine Nat.cast_le.2 ?_
    unfold comps
    convert Finset.card_image_le (s := S) (f := compOf (D.act j) S)
  have hord' : ∀ j, 1 ≤ j → j ≤ H → ((comps (D.act j) S).card : ℝ) ≤
      Real.log M ^ 2 * D.wt S / lvU pr M j + F / lvTk pr M j := by
    intro j hj hjH
    have h := hord j hj (hJ ▸ hjH)
    rw [hcostJ, hδ, hU] at h
    refine h.trans (le_of_eq ?_)
    rw [inv_pow]
    have h1 := (hUpos j hj).ne'
    field_simp
  have hdiag' : ∀ j, H < j → j < H + s → ((comps (D.act j) S).card : ℝ) ≤
      D.wt S / lvU pr M j := by
    intro j hj hjr
    have h := hdiag j (hJ ▸ hj) hjr
    rwa [hU] at h
  have hgain := hr.gain
  have hUT : ∀ j, 1 ≤ j → j ≤ H → levelTime pr.C₁ pr.Rs M j ≤ lvU pr M j := by
    intro j _ hjH
    rw [prefix_U_ord hjH]
    have h1 : 1600 ≤ dPow M (12 / 100000) * pr.τ := (div_le_iff₀ hτ0).1 hgain
    have h2 := mul_le_mul_of_nonneg_left (hk' j)
      (show 0 ≤ dPow M (12 / 100000) by rw [hdP]; exact (hpos _).le)
    have h3 := mul_le_mul_of_nonneg_right h1 (hT0 j).le
    linarith
  have hparts : ∀ j, 1 ≤ j → j < H + s → ((comps (D.act j) S).card : ℝ) ≤
      pr.H₃ * (p * (Real.log M ^ 2 / lvT pr M j)) := by
    intro j hj hjr
    have hTj := hlvT0 j hj
    have hp0 : 0 ≤ p := by linarith
    have hΛ2 : 1 ≤ Real.log M ^ 2 := one_le_pow₀ (by linarith)
    have hb : 0 ≤ p * (Real.log M ^ 2 / lvT pr M j) :=
      mul_nonneg hp0 (div_nonneg (sq_nonneg _) hTj.le)
    have hmain : ∀ U, lvT pr M j ≤ U →
        D.wt S / U ≤ 332 * p / lo.a₁ / lvT pr M j := fun U hUj =>
      (div_le_div_of_nonneg_left hwt0 hTj hUj).trans (div_le_div_of_nonneg_right hwt hTj.le)
    rcases le_or_gt j H with hjH | hjH
    · have hTe : lvT pr M j = levelTime pr.C₁ pr.Rs M j := prefix_T_ord hjH
      have h1 : Real.log M ^ 2 * D.wt S / lvU pr M j ≤
          332 / lo.a₁ * (p * (Real.log M ^ 2 / lvT pr M j)) := by
        rw [mul_div_assoc]
        refine (mul_le_mul_of_nonneg_left (hmain _ (hTe ▸ hUT j hj hjH))
          (sq_nonneg _)).trans_eq ?_
        ring
      have h2 : F / lvTk pr M j ≤ 332 / lo.a₁ * (p * (Real.log M ^ 2 / lvT pr M j)) := by
        have hk1 := (hk j).2.1
        have h3 : lo.a₁ ≤ c₁ * Real.log M ^ 2 := by
          have h4 : c₁ * Real.log M ≤ c₁ * Real.log M ^ 2 :=
            mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) two_ne_zero) hc₁.le
          have h5 := hr.large
          rw [← hc₁d] at h5
          linarith
        have h6 : lo.a₁ ≤ c₁ * Real.log M ^ 2 * pathLen (cPath pr) pr.C₁ pr.Rs M j :=
          h3.trans (le_mul_of_one_le_right (mul_nonneg hc₁.le (sq_nonneg _)) hk1)
        refine (div_le_div_of_nonneg_right hF (hTk j).le).trans ?_
        rw [hTe]
        unfold lvTk
        have hTl := hT0 j
        have hkpos : (0 : ℝ) < pathLen (cPath pr) pr.C₁ pr.Rs M j := by linarith
        rw [show 332 / lo.a₁ * (p * (Real.log M ^ 2 / levelTime pr.C₁ pr.Rs M j)) =
          332 * p * Real.log M ^ 2 / (lo.a₁ * levelTime pr.C₁ pr.Rs M j) by
            field_simp, div_div,
          div_le_div_iff₀ (mul_pos hc₁ (mul_pos hTl hkpos)) (mul_pos ha hTl)]
        have h7 := mul_le_mul_of_nonneg_left h6
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 332) hp0) hTl.le)
        linarith
      have h8 := (hord' j hj hjH).trans (add_le_add h1 h2)
      refine h8.trans ?_
      have h9 := mul_le_mul_of_nonneg_right h664 hb
      have e : 332 / lo.a₁ * (p * (Real.log M ^ 2 / lvT pr M j)) +
          332 / lo.a₁ * (p * (Real.log M ^ 2 / lvT pr M j)) =
          664 / lo.a₁ * (p * (Real.log M ^ 2 / lvT pr M j)) := by ring
      rw [e]
      exact h9
    · obtain ⟨i, rfl⟩ : ∃ i, j = H + i := ⟨j - H, by omega⟩
      have hTe : lvT pr M (H + i) = roundTime pr.C₁ pr.Rs M i := prefix_T_round (by omega)
      have hUe : lvT pr M (H + i) ≤ lvU pr M (H + i) := by
        rw [hTe, prefix_U_round (by omega)]
        exact le_mul_of_one_le_right (hTe ▸ hTj.le)
          (hdP _ ▸ Real.one_le_rpow hE1 (by norm_num))
      refine ((hdiag' (H + i) hjH hjr).trans (hmain _ hUe)).trans ?_
      have h1 : 332 * p / lo.a₁ / lvT pr M (H + i) ≤
          332 / lo.a₁ * (p * (Real.log M ^ 2 / lvT pr M (H + i))) := by
        have h2 : 332 * p / lo.a₁ / lvT pr M (H + i) =
            332 / lo.a₁ * (p * (1 / lvT pr M (H + i))) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hΛ2 hTj.le) hp0) (div_nonneg (by norm_num) ha.le)
      exact h1.trans (mul_le_mul_of_nonneg_right h332 hb)
  have hmin : ∀ j, 1 ≤ j → j < H + s → ((comps (D.act j) S).card : ℝ) ≤
      pr.H₃ * (p * min (dPow M (-(14 / 10))) (Real.log M ^ 2 / lvT pr M j)) := by
    intro j hj hjr
    rcases le_total (dPow M (-(14 / 10))) (Real.log M ^ 2 / lvT pr M j) with h | h
    · rw [min_eq_left h]
      exact (hcomps j).trans hcardH
    · rw [min_eq_right h]
      exact hparts j hj hjr
  -- the parts at the preceding return
  have hprev : ((comps (D.act (H + s - 1)) S).card : ℝ) ≤ pr.H₃ * mPrev M s := by
    have hrT : ∀ i : ℕ, 1 ≤ i → roundTime pr.C₁ pr.Rs M i =
        levelTime pr.C₁ pr.Rs M H * E ^ (6 / 100000 * (i : ℝ)) := by
      intro i _
      unfold roundTime
      rw [hdP]
      rfl
    have hTHpos := hT0 H
    have hTHM : M * E ^ (-(4 / 100) : ℝ) ≤ levelTime pr.C₁ pr.Rs M H := by
      rw [← hdP]; exact hTH
    have hUw : ∀ i : ℕ, 1 ≤ i → lvU pr M (H + i) =
        levelTime pr.C₁ pr.Rs M H * E ^ (6 / 100000 * (i : ℝ) + 8 / 100000) := by
      intro i hi
      rw [prefix_U_round hi, hrT i hi, hdP, mul_assoc, hadd]
    rcases eq_or_lt_of_le hs1 with h1s | h1s
    · subst h1s
      have hm : mPrev M 1 = Real.log M ^ 2 * E ^ (2 / 100000 : ℝ) := by
        unfold mPrev
        rw [ite_eq_left le_rfl, hdP]
      rw [Nat.add_sub_cancel, hm]
      have hw : D.wt S ≤ levelTime pr.C₁ pr.Rs M H * E ^ (14 / 100000 : ℝ) := by
        have h := hlight (by norm_num)
        rw [hUw 1 le_rfl] at h
        refine h.trans (le_of_eq ?_)
        norm_num
      have hUH : lvU pr M H = E ^ (12 / 100000 : ℝ) * pathLen (cPath pr) pr.C₁ pr.Rs M H := by
        rw [prefix_U_ord le_rfl, hdP]
      have hkH := (hk H).2.1
      have h2 : Real.log M ^ 2 * D.wt S / lvU pr M H ≤
          1600 / pr.τ * (Real.log M ^ 2 * E ^ (2 / 100000 : ℝ)) := by
        rw [hUH, div_le_iff₀ (mul_pos (hpos _) (by linarith))]
        have h3 := hk' H
        have h4 : levelTime pr.C₁ pr.Rs M H ≤
            1600 / pr.τ * pathLen (cPath pr) pr.C₁ pr.Rs M H := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hτ0]
          linarith
        have h5 : E ^ (14 / 100000 : ℝ) =
            E ^ (2 / 100000 : ℝ) * E ^ (12 / 100000 : ℝ) := by
          rw [hadd]; norm_num
        calc Real.log M ^ 2 * D.wt S
            ≤ Real.log M ^ 2 * (1600 / pr.τ * pathLen (cPath pr) pr.C₁ pr.Rs M H *
              E ^ (14 / 100000 : ℝ)) :=
              mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right h4 (hpos _).le))
                (sq_nonneg _)
          _ = _ := by rw [h5]; ring
      have h6 : F / lvTk pr M H ≤ 1 := by
        rw [div_le_one (hTk H)]
        refine hF.trans ?_
        rw [div_le_iff₀ hc₁]
        have h7 := hr.nocharge
        rw [← hc₁d, ← hHd] at h7
        have h8 := mul_le_mul_of_nonneg_left hpM (show (0 : ℝ) ≤ 332 by norm_num)
        linarith
      have h9 := (hord' H (by omega) le_rfl).trans (add_le_add h2 h6)
      refine h9.trans ?_
      have h10 : 1 ≤ Real.log M ^ 2 * E ^ (2 / 100000 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
          (Real.one_le_rpow hE1 (by norm_num))
      have h11 := mul_le_mul_of_nonneg_right hH₃τ (le_trans zero_le_one h10)
      linarith
    · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      have ht : 1 ≤ t := by omega
      have hHt : H + (t + 1) - 1 = H + t := by omega
      rw [hHt]
      have h := hdiag' (H + t) (by omega) (by omega)
      rw [hUw t ht] at h
      have hden : 0 < levelTime pr.C₁ pr.Rs M H * E ^ (6 / 100000 * (t : ℝ) + 8 / 100000) :=
        mul_pos hTHpos (hpos _)
      refine h.trans ?_
      rcases lt_or_eq_of_le hs5 with h5 | h5
      · have hm : mPrev M (t + 1) = E ^ (6 / 100000 : ℝ) := by
          unfold mPrev
          rw [ite_eq_right (by omega), ite_eq_left h5, hdP]
        rw [hm]
        have hw := hlight h5
        rw [hUw (t + 1) (by omega)] at hw
        have e : levelTime pr.C₁ pr.Rs M H *
              E ^ (6 / 100000 * ((t + 1 : ℕ) : ℝ) + 8 / 100000) =
            E ^ (6 / 100000 : ℝ) *
              (levelTime pr.C₁ pr.Rs M H * E ^ (6 / 100000 * (t : ℝ) + 8 / 100000)) := by
          rw [mul_left_comm, hadd]
          push_cast
          ring_nf
        rw [e] at hw
        refine ((div_le_iff₀ hden).2 hw).trans ?_
        exact le_mul_of_one_le_left (hpos _).le hH₃1
      · have hm : mPrev M (t + 1) = E ^ (998 / 100000 : ℝ) := by
          unfold mPrev
          rw [ite_eq_right (by omega), ite_eq_right (by omega), hdP]
        have ht499 : t = 499 := by omega
        rw [hm, div_le_iff₀ hden]
        refine hwt.trans ?_
        have h1 : 332 * p / lo.a₁ ≤ 332 * (lo.Cq + 1) / lo.a₁ * M := by
          have h2 := mul_le_mul_of_nonneg_left hpM (show (0 : ℝ) ≤ 332 by norm_num)
          refine (div_le_div_of_nonneg_right h2 ha.le).trans_eq ?_
          ring
        have h3 : M ≤ E ^ (998 / 100000 : ℝ) *
            (levelTime pr.C₁ pr.Rs M H * E ^ (6 / 100000 * (t : ℝ) + 8 / 100000)) := by
          have h4 : E ^ (998 / 100000 : ℝ) *
              (M * E ^ (-(4 / 100) : ℝ) * E ^ (6 / 100000 * (t : ℝ) + 8 / 100000)) = M := by
            have h6 : E ^ (998 / 100000 : ℝ) * E ^ (-(4 / 100) : ℝ) *
                E ^ (6 / 100000 * (t : ℝ) + 8 / 100000) = 1 := by
              rw [hadd, hadd, ht499]
              norm_num
            linear_combination M * h6
          refine h4.symm.le.trans (mul_le_mul_of_nonneg_left ?_ (hpos _).le)
          exact mul_le_mul_of_nonneg_right hTHM (hpos _).le
        have h7 := mul_le_mul_of_nonneg_left h3
          (show 0 ≤ 332 * (lo.Cq + 1) / lo.a₁ from div_nonneg (by linarith) ha.le)
        have h8 := mul_le_mul_of_nonneg_right h332C
          (mul_nonneg (hpos (998 / 100000)).le hden.le)
        linarith
  refine ⟨graphs_nonempty hS, hSout, by linarith, ?_, hcardH, hunmarked, hmin, hprev⟩
  refine hwt.trans ?_
  have h := mul_le_mul_of_nonneg_right h332 (show 0 ≤ p by linarith)
  exact le_trans (le_of_eq (by ring)) h

/-! ### The exceptional set -/

/-- (34.8)–(34.11) for every component tested at a round, on the event off the exceptional set of
the forest iteration, at one size with the rows, from the joint bound (34.7) [trn:joint] and the
cutoff of the draws. -/
private theorem prefix_prob {lo : TrnLow} (hlo : lo.OK) {pr : CenPar} {e M : ℝ} {h : TrnHost}
    (hr : Prefix_Rows lo pr M) (ok : h.OK lo pr e M)
    (hfail : ∀ j, 1 ≤ j → j ≤ lvJ pr M → ∀ Q : Finset (Finset (TileIndex h.N₁ h.N₂)),
      JointFailureBound h.μ (gridPast (h.R.ret (j - 1)))
        {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ (∀ x, |h.v ω (h.R.ret j) x| ≤ 1) ∧ h.Reach ω j ∧
          RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀
            lo.κm j ∧ h.OrdFloor lo pr M j ω ∧
          ∀ P ∈ Q, h.Tst pr M ω j P ∧ ¬ Tests h.R h.rs (lvθ pr M j) ω j P}
        (Real.exp (-(lo.d₁ * pr.τ / 100 * Q.card * lvTk pr M j))))
    (hcut : h.μ h.Untrᶜ ≤ h.small) :
    h.μ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∩ h.Phys pr M ∧ h.OrdRun lo pr M ω ∧
      (∀ j, 1 ≤ j → j ≤ lvJ pr M → h.OrdFloor lo pr M j ω) ∧ ¬ h.PrefixGood pr M ω} ≤
      h.small := by
  classical
  have hlo' := hlo
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCq, -, ha, -⟩, -, -, hd, -⟩ := hlo'
  obtain ⟨hτ0, -⟩ := hr.tau
  obtain ⟨hC, hR⟩ := hr.sched
  obtain ⟨hM1, hΛ⟩ := hr.size
  obtain ⟨hH2, hHΛ, -⟩ := hr.levels
  have hΛ0 : 0 < Real.log M := by linarith
  have hC0 : 0 ≤ pr.C₁ := by linarith
  have hR1 : 1 ≤ pr.Rs := by linarith
  set H := lvJ pr M with hHd
  have hprob : IsProbabilityMeasure h.μ := by unfold CenHost.μ gridMeasure; infer_instance
  -- the volume
  set V : ℝ := (h.L : ℝ) ^ 2 with hVd
  have hp : pVol h.L = 1 + Real.log V := rfl
  have hV0 : 0 < V := by
    have : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
    positivity
  have hVp : pVol h.L ≤ V := by
    rw [hp]
    linarith [Real.log_le_sub_one_of_pos hV0]
  have hpvol : Real.log M + 502 ≤ pVol h.L := hr.volume.trans ok.vol.2
  have hVbig : Real.log M + 502 ≤ V := hpvol.trans hVp
  have hV2 : 2 ≤ V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hhalf : h.small ≤ ENNReal.ofReal (1 / 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : V ^ (-61 : ℝ) ≤ V ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    refine h1.trans ?_
    rw [one_div]
    exact inv_anti₀ two_pos hV2
  -- the filtration of the returns
  have hret := ok.coh.1.monotone
  have hle : ∀ i j, i ≤ j → gridPast (ι := Site h.L) (Ωs := h.Ωs) (h.R.ret i) ≤
      gridPast (h.R.ret j) := fun i j hij => gridPast_mono (hret hij)
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace h.Ω) :=
    ⟨fun j => gridPast (h.R.ret j), fun i j hij => hle i j hij, fun j => gridPast_le _⟩
  -- the two halves of the cutoff of the draws
  let early : ℕ → Set h.Ω := fun m => {ω | ∀ k, k < h.R.ret m → k < h.n → ∀ x,
    |drawAt ω k x| ≤ (h.R.leg 0).x}
  let late : ℕ → Set h.Ω := fun m => {ω | ∀ k, h.R.ret m ≤ k → k < h.n → ∀ x,
    |drawAt ω k x| ≤ (h.R.leg 0).x}
  have hsplit : ∀ m, ∀ ω ∈ early m, ω ∈ late m → ω ∈ h.Untr := by
    intro m ω h1 h2 k hk x
    rcases lt_or_ge k (h.R.ret m) with hkm | hkm
    · exact h1 k hkm hk x
    · exact h2 k hkm hk x
  have hearly : ∀ m, MeasurableSet[gridPast (h.R.ret m)] (early m) := by
    intro m
    have e1 : early m = ⋂ k : Fin h.n, ⋂ _ : (k : ℕ) < h.R.ret m, ⋂ x : Site h.L,
        (fun ω : h.Ω => ω.2.1 k x) ⁻¹' {t | |t| ≤ (h.R.leg 0).x} := by
      ext ω
      simp only [early, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h' k hk x
        have := h' k hk k.isLt x
        rwa [drawAt, dite_eq_left k.isLt] at this
      · intro h' k hk hkn x
        rw [drawAt, dite_eq_left hkn]
        exact h' ⟨k, hkn⟩ hk x
    rw [e1]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
      MeasurableSet.iInter fun x => ?_
    have hm : Measurable[gridPast (h.R.ret m)] fun ω : h.Ω => ω.2.1 k :=
      Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le k hk le_rfl))
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret m)
    exact ((measurable_pi_apply x).comp hm)
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hlate : ∀ m, MeasurableSet[gridFuture (h.R.ret m)] (late m) := by
    intro m
    have e1 : late m = ⋂ k : Fin h.n, ⋂ _ : h.R.ret m ≤ (k : ℕ), ⋂ x : Site h.L,
        (fun ω : h.Ω => ω.2.1 k x) ⁻¹' {t | |t| ≤ (h.R.leg 0).x} := by
      ext ω
      simp only [late, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h' k hk x
        have := h' k hk k.isLt x
        rwa [drawAt, dite_eq_left k.isLt] at this
      · intro h' k hk hkn x
        rw [drawAt, dite_eq_left hkn]
        exact h' ⟨k, hkn⟩ hk x
    rw [e1]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
      MeasurableSet.iInter fun x => ?_
    have hm : Measurable[gridFuture (h.R.ret m)] fun ω : h.Ω => ω.2.1 k :=
      Measurable.of_comap_le (le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le k hk le_rfl)))
    let _ : MeasurableSpace h.Ω := gridFuture (h.R.ret m)
    exact ((measurable_pi_apply x).comp hm)
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hUntrm : MeasurableSet h.Untr := ord_untr_meas h
  have hhalfle : ∀ m, ENNReal.ofReal (1 / 2) ≤ h.μ (late m) := by
    intro m
    have h1 : h.Untr ⊆ late m := fun ω hω k _ hk x => hω k hk x
    have h2 : h.μ h.Untr + h.μ h.Untrᶜ = 1 := by
      rw [measure_add_measure_compl hUntrm, measure_univ]
    have h3 : (1 : ENNReal) ≤ h.μ (late m) + ENNReal.ofReal (1 / 2) :=
      h2 ▸ add_le_add (measure_mono h1) (hcut.trans hhalf)
    have h4 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [← h4] at h3
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3
  -- the good events
  let ord : ℕ → Set h.Ω := fun i => {ω | (∀ x, |h.v ω (h.R.ret i) x| ≤ 1) ∧ h.Reach ω i ∧
    RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀
      lo.κm i ∧ h.OrdFloor lo pr M i ω}
  let pass : ℕ → Set h.Ω := fun i => {ω | h.PassAt pr M i ω}
  let G : ℕ → Set h.Ω := fun j => h.warm ∩ early (min j H) ∩
    (⋂ i ∈ Finset.Icc 1 (min j H), ord i) ∩ ⋂ i ∈ Finset.Ioc H (min j (H + 499)), pass i
  have hwarm : ∀ j, MeasurableSet[gridPast (h.R.ret j)] h.warm :=
    fun j => hle 0 j (Nat.zero_le _) _ ok.warmData.2.2
  obtain ⟨Ng, hhyps⟩ := ok.hyps
  have hord : ∀ i, 1 ≤ i → i ≤ H → MeasurableSet[gridPast (h.R.ret i)] (ord i) := by
    intro i hi hiH
    have hv := ord_v_meas ok (hret (Nat.zero_le i))
    have h1 : MeasurableSet[gridPast (h.R.ret i)] {ω | ∀ x, |h.v ω (h.R.ret i) x| ≤ 1} := by
      let _ : MeasurableSpace h.Ω := gridPast (h.R.ret i)
      have e1 : {ω : h.Ω | ∀ x, |h.v ω (h.R.ret i) x| ≤ 1} =
          ⋂ x, (fun ω => h.v ω (h.R.ret i) x) ⁻¹' {t | |t| ≤ 1} := by
        ext ω
        simp
      rw [e1]
      exact MeasurableSet.iInter fun x => ((measurable_pi_apply x).comp hv)
        (measurableSet_le continuous_abs.measurable measurable_const)
    exact h1.inter ((uniform_reach_meas h.R ok.coh _ _ _ _ _ _ hhyps i).inter
      ((ord_retGood_meas h.R ok.coh _ _ _ _ _ _ hhyps h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k
        (fun _ => pr.H₁) h.ms lo.ρ₀ lo.κm hi).inter (ord_floor_meas ok (by omega))))
  have hpass : ∀ i, i < H + 500 → MeasurableSet[gridPast (h.R.ret i)] (pass i) := by
    intro i hi
    have e1 : pass i = ⋂ P : Finset (TileIndex h.N₁ h.N₂), ({ω | h.Tst pr M ω i P}ᶜ ∪
        {ω | Tests h.R h.rs (lvθ pr M i) ω i P}) := by
      ext ω
      simp only [pass, TrnHost.PassAt, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union,
        Set.mem_compl_iff]
      exact forall_congr' fun P => imp_iff_not_or
    rw [e1]
    exact MeasurableSet.iInter fun P => (hle (i - 1) i (Nat.sub_le i 1) _
      (ord_tst_meas ok hi P)).compl.union (ord_tests_meas ok _ i P)
  have hGm : ∀ j, MeasurableSet[ℱ j] (G j) := by
    intro j
    change MeasurableSet[gridPast (h.R.ret j)] (G j)
    refine (((hwarm j).inter (hle _ j (min_le_left _ _) _ (hearly _))).inter ?_).inter ?_
    · refine Finset.measurableSet_biInter _ fun i hi => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
      exact hle i j (le_trans h2 (min_le_left _ _)) _
        (hord i h1 (h2.trans (min_le_right _ _)))
    · refine Finset.measurableSet_biInter _ fun i hi => ?_
      obtain ⟨-, h2⟩ := Finset.mem_Ioc.1 hi
      have := min_le_right j (H + 499)
      exact hle i j (le_trans h2 (min_le_left _ _)) _ (hpass i (by omega))
  have hG : Antitone G := by
    intro j j' hjj ω hω
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hω
    have hm1 : min j H ≤ min j' H := min_le_min_right _ hjj
    have hm2 : min j (H + 499) ≤ min j' (H + 499) := min_le_min_right _ hjj
    refine ⟨⟨⟨h1, fun k hk => h2 k (hk.trans_le (hret hm1))⟩, ?_⟩, ?_⟩
    · exact Set.biInter_subset_biInter_left
        (Finset.coe_subset.2 (Finset.Icc_subset_Icc_right hm1)) h3
    · exact Set.biInter_subset_biInter_left
        (Finset.coe_subset.2 (Finset.Ioc_subset_Ioc_right hm2)) h4
  -- the joint bound
  set c₁ := lo.d₁ * pr.τ / 200 with hc₁d
  have hc₁ : 0 < c₁ := by positivity
  have hjoint : ∀ j, 1 ≤ j → j ≤ H → ∀ Q : Finset (Finset (TileIndex h.N₁ h.N₂)),
      JointFailureBound h.μ (ℱ (j - 1)) {ω | ω ∈ G j ∧ ∀ P ∈ Q,
        (h.gdT pr M ω).Elig (h.failT pr M ω) j P ∧ h.failT pr M ω j P}
        (Real.exp (-(c₁ * Q.card * lvTk pr M j))) := by
    intro j hj hjH Q E hE
    rcases Q.eq_empty_or_nonempty with hQ | hQ
    · rw [hQ, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero,
        ENNReal.ofReal_one, one_mul]
      exact measure_mono Set.inter_subset_left
    set Bad : Set h.Ω := h.warm ∩ early j ∩ ord j ∩
      ⋂ P ∈ Q, ({ω | h.Tst pr M ω j P} ∩ {ω | Tests h.R h.rs (lvθ pr M j) ω j P}ᶜ) with hBad
    have hBadm : MeasurableSet[gridPast (h.R.ret j)] Bad := by
      refine (((hwarm j).inter (hearly j)).inter (hord j hj hjH)).inter
        (Finset.measurableSet_biInter _ fun P _ => ?_)
      exact (hle (j - 1) j (Nat.sub_le j 1) _ (ord_tst_meas ok (by omega) P)).inter
        (ord_tests_meas ok _ j P).compl
    have hsub : {ω | ω ∈ G j ∧ ∀ P ∈ Q,
        (h.gdT pr M ω).Elig (h.failT pr M ω) j P ∧ h.failT pr M ω j P} ⊆ Bad := by
      rintro ω ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, hQ'⟩
      rw [min_eq_left hjH] at h2
      refine ⟨⟨⟨h1, h2⟩, Set.mem_iInter₂.1 h3 j (Finset.mem_Icc.2 ⟨hj, le_min le_rfl hjH⟩)⟩,
        Set.mem_iInter₂.2 fun P hP => ?_⟩
      obtain ⟨⟨h5, h6⟩, h7⟩ := hQ' P hP
      exact ⟨⟨h5, fun _ => h6⟩, h7⟩
    refine (measure_mono (Set.inter_subset_inter_right E hsub)).trans ?_
    have hEB : MeasurableSet[gridPast (h.R.ret j)] (E ∩ Bad) :=
      (hle (j - 1) j (Nat.sub_le j 1) _ hE).inter hBadm
    have hind := (Indep_iff _ _ _).1 (gridFuture_indep h.P (h.R.ret j)) (E ∩ Bad) (late j) hEB
      (hlate j)
    change h.μ ((E ∩ Bad) ∩ late j) = h.μ (E ∩ Bad) * h.μ (late j) at hind
    set X := c₁ * Q.card * lvTk pr M j with hXd
    have hfull : h.μ ((E ∩ Bad) ∩ late j) ≤ ENNReal.ofReal (Real.exp (-(2 * X))) * h.μ E := by
      have e1 : lo.d₁ * pr.τ / 100 * Q.card * lvTk pr M j = 2 * X := by
        rw [hXd, hc₁d]; ring
      have h1 := hfail j hj hjH Q E hE
      rw [e1] at h1
      refine le_trans (measure_mono ?_) h1
      rintro ω ⟨⟨hωE, ⟨⟨⟨hw, he⟩, ho⟩, hQ'⟩⟩, hl⟩
      refine ⟨hωE, hw, hsplit j ω he hl, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, fun P hP => ?_⟩
      exact Set.mem_iInter₂.1 hQ' P hP
    have hX1 : 1 ≤ X := by
      have h1 : 1 ≤ c₁ * lvTk pr M j := by
        have h2 := hr.large
        rw [← hc₁d] at h2
        have h3 : Real.log M ≤ lvTk pr M j := by
          have h4 : Real.log M ≤ levelTime pr.C₁ pr.Rs M j :=
            (le_mul_of_one_le_left hΛ0.le (by linarith)).trans
              (prefix_level_ge hC0 hR1 hΛ0.le j)
          exact h4.trans (le_mul_of_one_le_right (hΛ0.le.trans h4)
            (prefix_k hC0 hR1 hΛ0.le hτ0 hr.path j).2.1)
        have h5 := mul_le_mul_of_nonneg_left h3 hc₁.le
        linarith
      have hQ1 : (1 : ℝ) ≤ Q.card := by exact_mod_cast hQ.card_pos
      have h6 := mul_le_mul hQ1 h1 zero_le_one (Nat.cast_nonneg _)
      rw [hXd]
      linarith
    have h2 : (1 : ENNReal) ≤ ENNReal.ofReal 2 * h.μ (late j) := by
      refine le_of_eq_of_le ?_ (mul_le_mul_right (hhalfle j) _)
      rw [← ENNReal.ofReal_mul zero_le_two]
      norm_num
    calc h.μ (E ∩ Bad) = h.μ (E ∩ Bad) * 1 := (mul_one _).symm
      _ ≤ h.μ (E ∩ Bad) * (ENNReal.ofReal 2 * h.μ (late j)) := mul_le_mul_right h2 _
      _ = ENNReal.ofReal 2 * (h.μ (E ∩ Bad) * h.μ (late j)) := mul_left_comm _ _ _
      _ = ENNReal.ofReal 2 * h.μ ((E ∩ Bad) ∩ late j) := by rw [hind]
      _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (Real.exp (-(2 * X))) * h.μ E) :=
          mul_le_mul_right hfull _
      _ = ENNReal.ofReal (2 * Real.exp (-(2 * X))) * h.μ E := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two]
      _ ≤ ENNReal.ofReal (Real.exp (-X)) * h.μ E := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have h3 : 2 ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
          have h4 : Real.exp (-X) = Real.exp X * Real.exp (-(2 * X)) := by
            rw [← Real.exp_add]; ring_nf
          rw [h4]
          exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  -- the forest iteration
  have hlam : 24 * Real.log 6 ≤ Real.log M ∧
      2 * walkConst ^ 2 * Real.exp (-(Real.log M / 4)) ≤ 1 := by
    constructor
    · have h1 : Real.log 6 ≤ 5 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)]
      linarith
    · obtain ⟨h1, h7⟩ := walkConst_bounds
      have hsq : walkConst ^ 2 ≤ 49 := by nlinarith
      have he : Real.exp (-(Real.log M / 4)) ≤ 1 / 100 := by
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ (by norm_num) ?_
        linarith [Real.add_one_le_exp (Real.log M / 4)]
      nlinarith [Real.exp_pos (-(Real.log M / 4))]
  have hTk : ∀ j, 0 < lvTk pr M j := fun j =>
    mul_pos (lt_of_lt_of_le (mul_pos (by linarith) hΛ0) (prefix_level_ge hC0 hR1 hΛ0.le j))
      (lt_of_lt_of_le one_pos (prefix_k hC0 hR1 hΛ0.le hτ0 hr.path j).2.1)
  have hlvT0 : ∀ j, 1 ≤ j → 0 < lvT pr M j := fun j hj => by
    refine lt_of_lt_of_le ?_ (prefix_T_mono hC0 hR1 hΛ0.le hM1.le hj)
    rw [prefix_T_ord (by omega : 1 ≤ lvJ pr M)]
    exact lt_of_lt_of_le (mul_pos (by linarith) hΛ0) (prefix_level_ge hC0 hR1 hΛ0.le 1)
  have hUpos : ∀ j, 1 ≤ j → 0 < lvU pr M j := by
    intro j hj
    have hD : 0 < Transmission.transD M := Real.rpow_pos_of_pos (by linarith) _
    rcases le_or_gt j H with h1 | h1
    · rw [prefix_U_ord h1]
      exact mul_pos (Real.rpow_pos_of_pos hD _)
        (lt_of_lt_of_le one_pos (prefix_k hC0 hR1 hΛ0.le hτ0 hr.path j).2.1)
    · obtain ⟨i, rfl⟩ : ∃ i, j = H + i := ⟨j - H, by omega⟩
      rw [prefix_U_round (by omega)]
      have h2 := hlvT0 (H + i) hj
      rw [prefix_T_round (by omega)] at h2
      exact mul_pos h2 (Real.rpow_pos_of_pos hD _)
  have hdat : ∀ ω, ((h.gdT pr M ω).J = H ∧ (h.gdT pr M ω).Jt = H + 499) ∧
      (h.gdT pr M ω).U = lvU pr M ∧ (h.gdT pr M ω).δ = (Real.log M)⁻¹ ^ 2 ∧
      (∀ A, 0 ≤ (h.gdT pr M ω).B A) ∧
      (∀ j, 1 ≤ j → (h.gdT pr M ω).act j ≤ (h.gdT pr M ω).act (j + 1)) ∧
      (∀ j, 1 ≤ j → (h.gdT pr M ω).Gs j ≤ (h.gdT pr M ω).Gs (j + 1)) ∧
      (h.gdT pr M ω).Gs 1 = (h.gdT pr M ω).Ga 1 ∧
      (∀ A A', ((h.gdT pr M ω).act 1).Adj A A' → indexDist A A' ≤ 5) ∧
      ∀ j, 1 ≤ j → j ≤ H + 499 → ∀ A A', ((h.gdT pr M ω).act (j + 1)).Adj A A' →
        edgeCost A A' ≤ 67 * lvT pr M (j + 1) := fun ω =>
    ⟨⟨rfl, rfl⟩, rfl, rfl, fun A => ok.cost.1 ω A, prefix_act_mono ok hr ω,
      prefix_Gs_mono ok hr, prefix_first ok, prefix_act_first ok ω,
      fun j hj _ A A' hA => prefix_edge ok hr ω hj A A' hA⟩
  have hBm : ∀ A, Measurable[ℱ 0] fun ω => (h.gdT pr M ω).B A := fun A => (ok.warmData.1 A).1
  have hfm : ∀ j P, MeasurableSet[ℱ j] (G j ∩ {ω | h.failT pr M ω j P}) := fun j P =>
    (hGm j).inter (show MeasurableSet[gridPast (h.R.ret j)] {ω | h.failT pr M ω j P} from
      (ord_tests_meas ok _ j P).compl)
  have hdiagf : ∀ j, H < j → j ≤ H + 499 → ∀ ω ∈ G j, ∀ P,
      (h.gdT pr M ω).Elig (h.failT pr M ω) j P → ¬ h.failT pr M ω j P := by
    intro j hj hjt ω hω P hP hf
    have hp' : h.PassAt pr M j ω := Set.mem_iInter₂.1 hω.2 j
      (Finset.mem_Ioc.2 ⟨hj, le_min le_rfl hjt⟩)
    exact hf (hp' P ⟨hP.1, fun _ => hP.2⟩)
  have key := inner_forest h.μ ℱ (fun ω => h.gdT pr M ω) H (H + 499) (by omega) (lvT pr M)
    (lvTk pr M) (lvU pr M) ((Real.log M)⁻¹ ^ 2) lo.a₁ c₁ (Real.log M) V (h.failT pr M) G hdat
    (fun _ _ => ⟨rfl, rfl⟩) hBm hG hGm hfm hdiagf
    ⟨pow_pos (inv_pos.2 hΛ0) 2,
      pow_lt_one₀ (inv_nonneg.2 hΛ0.le) (inv_lt_one_of_one_lt₀ (by linarith)) two_ne_zero⟩
    (fun j hj _ => ⟨hUpos j hj, (hlvT0 (j + 1) (by omega)).le⟩) (fun j _ _ => hTk j) ha hc₁
    ok.count hlam ⟨hr.tree, fun j hj hjH => hr.charge j hj hjH⟩ (fun S hS => ok.moment S hS)
    hjoint
  -- the event of the pin lies in the exceptional set
  refine (measure_mono ?_).trans (key.1.trans ?_)
  swap
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (((H + 499 : ℕ) : ℝ) + 1) ≤ V := by
      push_cast
      linarith
    have h2 : V * V ^ (-165 : ℝ) = V ^ (-164 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one V]
      rw [← Real.rpow_add hV0]
      norm_num
    calc (((H + 499 : ℕ) : ℝ) + 1) * V ^ (-165 : ℝ) ≤ V * V ^ (-165 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hV0.le _)
      _ = V ^ (-164 : ℝ) := h2
      _ ≤ V ^ (-61 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  rintro ω ⟨hw, ⟨hU, hPhys⟩, hrun, hfl, hbad⟩
  by_contra hnot
  apply hbad
  intro s hs hprev S hS
  obtain ⟨hs1, hs5⟩ := Finset.mem_Icc.1 hs
  have hGω : ω ∈ G (H + s - 1) := by
    have hm1 : min (H + s - 1) H = H := min_eq_right (by omega)
    have hm2 : min (H + s - 1) (H + 499) = H + s - 1 := min_eq_left (by omega)
    change ω ∈ h.warm ∩ early (min (H + s - 1) H) ∩
      (⋂ i ∈ Finset.Icc 1 (min (H + s - 1) H), ord i) ∩
      ⋂ i ∈ Finset.Ioc H (min (H + s - 1) (H + 499)), pass i
    rw [hm1, hm2]
    refine ⟨⟨⟨hw, fun k _ hk x => hU k hk x⟩, Set.mem_iInter₂.2 fun i hi => ?_⟩,
      Set.mem_iInter₂.2 fun i hi => ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
      have h3 := hrun i hi
      exact ⟨hPhys i (Finset.mem_Icc.2 ⟨h1, by omega⟩), h3.1, h3.2, hfl i h1 h2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hi
      have h3 := hprev (i - H) (by omega) (by omega)
      rwa [show H + (i - H) = i by omega] at h3
  have hdiagω : ∀ i, H < i → i < H + s → ∀ P, (h.gdT pr M ω).Elig (h.failT pr M ω) i P →
      ¬ h.failT pr M ω i P := by
    intro i hi hir P hP hf
    have h3 := hprev (i - H) (by omega) (by omega)
    rw [← hHd, show H + (i - H) = i by omega] at h3
    exact hf (h3 P ⟨hP.1, fun _ => hP.2⟩)
  have hSc : S ∈ comps ((h.gdT pr M ω).act (H + s))
      ((h.gdT pr M ω).out (h.failT pr M ω) (H + s - 1)) := hS.1
  have hA : lo.a₁ * (h.gdT pr M ω).wt S + c₁ * (h.gdT pr M ω).cost (lvTk pr M) (H + s) S +
      Real.log M * S.card ≤ 332 * pVol h.L := by
    by_contra hlt
    exact hnot ⟨H + s, by omega, by omega, hGω, S, hSc, hp ▸ not_le.1 hlt⟩
  have htree : 4 * treeCost S ≤ 332 * pVol h.L :=
    (key.2 ω (H + s) (by omega) (by omega) hdiagω S hSc).trans hA
  have hrange := ok.range.1
  have hcand := prefix_cand hlo hr (h.gdT pr M ω) rfl rfl rfl rfl (fun A => ok.cost.1 ω A)
    (fun A => (ok.cost.2 ω hw A).1) (prefix_act_mono ok hr ω) (prefix_Gs_mono ok hr)
    (prefix_first ok) (h.failT pr M ω) hrange.2.2.2.1 hrange.2.2.2.2 hs1 hs5 hdiagω hSc
    (fun h5 => (hS.2 (by omega)).2) (prefix_geo ok hr ω S) hA htree
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcand
  refine ⟨c1, c2, c3, c4, c5, c6, ?_, c7, c8⟩
  -- the rank
  have hres := ok.resid ω hw
  have h1 : ((h.rs ω).D S).rank ≤ ∑ A ∈ S, ((h.rs ω).lr A).rank :=
    prefix_rank_sum S _
  have hE : 0 ≤ dPow M (16 / 1000000) :=
    Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _
  have h2 : ∑ A ∈ S, (((h.rs ω).lr A).rank : ℝ) ≤
      dPow M (16 / 1000000) * ∑ A ∈ S with A ∉ (h.gdT pr M ω).marked, (h.rs ω).B A := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun A _ => ?_
    split_ifs with hA
    · have h3 : (h.rs ω).lr A = 0 := ((hres.1 A).2.2.2.2.2.1 (not_not.1 (by simpa using hA))).1
      simp [h3]
    · exact (hres.2 A hA).1
  have h4 : (((h.rs ω).D S).rank : ℝ) ≤ ∑ A ∈ S, (((h.rs ω).lr A).rank : ℝ) := by
    exact_mod_cast h1
  exact (h4.trans h2).trans (mul_le_mul_of_nonneg_left c6 hE)

/-! ### The surviving prefix -/

/-- The scalar rows do not read the guard: they hold at the low data of the start. -/
private theorem prefix_rows_warm {lo : TrnLow} {pr : CenPar} {M : ℝ} (hr : Prefix_Rows lo pr M)
    (kt c H : ℝ) : Prefix_Rows (lo.warm kt c H) pr M :=
  { hr with }

/-- (34.8)–(34.11) [trn:prefix], [trn:unmarked], [trn:covers], [trn:prev] for every
component tested at a round, from A6, the forest iteration and the pruning. -/
theorem trn_prefix' (lo : TrnLow) (hlo : lo.OK) : ForTrn' lo fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∩ h.Phys pr M ∧ h.OrdRun lo pr M ω ∧
      (∀ j, 1 ≤ j → j ≤ lvJ pr M → h.OrdFloor lo pr M j ω) ∧ ¬ h.PrefixGood pr M ω} ≤ h.small := by
  refine (InLow.and (InLow.and inLow_range (InLow.of_order (prefix_order hlo)))
    (InLow.and (trn_ordFail' lo hlo) (trn_native_id' lo hlo))).mono
    fun kt sl c cx pr e M ⟨⟨⟨hkt, _, hc, _, hH₂⟩, hr⟩, hj, hn⟩ h ok => ?_
  exact prefix_prob (lo := lo.warm kt c pr.H₂) (hlo.warm kt (by linarith) hH₂)
    (prefix_rows_warm hr kt c pr.H₂) ok (hj h ok) (hn h ok).1

end Anderson2D.Trans
