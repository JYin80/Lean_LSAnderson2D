module

public import AndersonEdge.Assembly.Legs
public import AndersonEdge.Assembly.PathRows
public import AndersonEdge.Assembly.Late
public import AndersonEdge.Growth.Volume

/-!
# The path as an observed evolution

§38.1 [sub:growth-1] on the path of §43 [sec:joint]: the observation times are nodes of the grid,
the
intervals between them lie on the legs of the schedule, and the hypotheses of Lemma 26 [lem:volume]
on the evolution follow from the legs of the path.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The observation times of §38.1 [sub:growth-1] at the nodes `ob` of the path: the nodes of `s_w`,
of `i` and of the levels are the nodes of the stages. -/
structure AsmPath.ObsGrid (Q : AsmPath l kt n Ωs) (H : HostPar) (C₀ R : ℝ) (jI jT : ℕ)
    (ob : ℕ → ℕ) : Prop where
  /-- The times. -/
  times : ObsTimes H.u C₀ R Q.τ jI jT fun k => physTime Q.g H.h (ob k)
  /-- The end of the warm stage. -/
  warm : ob 0 = Q.nd 0
  /-- The insertion time. -/
  insert : ob jI = Q.nd 1
  /-- The levels. -/
  sched : ∀ r < lastLevel, ob (jT + r) = Q.nd (r + 2)
  /-- The nodes increase. -/
  mono : ∀ k < obsLast jT, ob k ≤ ob (k + 1)

/-- On a grid of physical time at most zero at the first node, with steps at most `1/4`, there is a
monotone choice of nodes at the physical times: exact at the nodes, and at most `1/4` late. -/
private theorem growthEvo_nodes {n : ℕ} (g : GridNodes n) (h : ℝ) (h0 : physTime g h 0 ≤ 0)
    (hstep : ∀ j < n, physTime g h (j + 1) ≤ physTime g h j + 1 / 4) :
    ∃ N : ℝ → ℕ, Monotone N ∧ (∀ j ≤ n, N (physTime g h j) = j) ∧
      ∀ t, 0 ≤ t → t ≤ physTime g h n →
        t ≤ physTime g h (N t) ∧ physTime g h (N t) ≤ t + 1 / 4 := by
  classical
  have hex : ∀ t, ∃ j, t ≤ physTime g h j ∨ n ≤ j := fun t => ⟨n, Or.inr le_rfl⟩
  have hn : ∀ t, Nat.find (hex t) ≤ n := fun t => Nat.find_le (Or.inr le_rfl)
  have hlt : ∀ i j, i < j → j ≤ n → physTime g h i < physTime g h j := fun i j hij hj => by
    have h1 : gridTime g i < gridTime g j :=
      g.strictMono (Fin.mk_lt_mk.2 (by omega : min i n < min j n))
    unfold physTime
    linarith
  refine ⟨fun t => Nat.find (hex t), fun t s hts => ?_, fun j hj => ?_, fun t ht htn => ?_⟩
  · exact Nat.find_le ((Nat.find_spec (hex s)).imp_left hts.trans)
  · have h1 : Nat.find (hex (physTime g h j)) ≤ j := Nat.find_le (Or.inl le_rfl)
    refine le_antisymm h1 ?_
    rcases Nat.find_spec (hex (physTime g h j)) with h2 | h2
    · refine not_lt.1 fun h3 => ?_
      exact absurd (hlt _ _ h3 hj) (not_lt.2 h2)
    · exact hj.trans h2
  · have h1 : t ≤ physTime g h (Nat.find (hex t)) := by
      rcases Nat.find_spec (hex t) with h2 | h2
      · exact h2
      · rwa [le_antisymm (hn t) h2]
    refine ⟨h1, ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, Nat.find (hex t) = j := ⟨_, rfl⟩
    change physTime g h (Nat.find (hex t)) ≤ t + 1 / 4
    rw [hj]
    rcases j with _ | i
    · linarith
    · have h2 := Nat.find_min (hex t) (show i < Nat.find (hex t) by omega)
      rw [not_or, not_le, not_le] at h2
      linarith [hstep i h2.2, h2.1]

/-- The steps of the grid of a path are at most `1/4`: the mesh is a negative power of the side,
§38.1 [sub:growth-1]. -/
private theorem growthEvo_step {l n : ℕ} [NeZero l] {u Ng x N0 AF D : ℝ} {g : GridNodes n}
    (hg : GridSizes l (1 / u) g Ng x N0 AF D) (hu : 2 ≤ u) (hAF : 0 ≤ AF) :
    ∀ j < n, gridTime g (j + 1) ≤ gridTime g j + 1 / 4 := by
  obtain ⟨-, -, h1, -, h2, h3, -⟩ := hg
  intro j hj
  have huN : u ≤ Ng := by
    rw [one_div_one_div] at h1
    exact h1.trans h2
  have h4 : g.time (Fin.succ ⟨j, hj⟩) - g.time (Fin.castSucc ⟨j, hj⟩) ≤ g.mesh :=
    le_ciSup (Set.finite_range fun k : Fin n => g.time k.succ - g.time k.castSucc).bddAbove ⟨j, hj⟩
  have h5 : g.mesh ≤ 1 / 4 := by
    have h6 : Ng ^ (-(2 * AF + 36)) ≤ Ng ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h7 : Ng ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos two_pos (hu.trans huN) (by norm_num)
    have h8 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_two]
      norm_num
    exact h3.trans (h6.trans (h7.trans_eq h8))
  have e1 : gridTime g (j + 1) = g.time (Fin.succ ⟨j, hj⟩) :=
    congrArg g.time (Fin.ext (show min (j + 1) n = j + 1 by omega))
  have e2 : gridTime g j = g.time (Fin.castSucc ⟨j, hj⟩) :=
    congrArg g.time (Fin.ext (show min j n = j by omega))
  rw [e1, e2]
  linarith

/-- A quotient `B / A` that is at least `(5R/4)^4` is the power `q^m` of a number `q` between
`5R/4` and `4R²/5` with `m ≥ 4`. -/
private theorem growthEvo_geo {R A B : ℝ} (hR : 2 ≤ R) (hA : 0 < A) (h : (5 / 4 * R) ^ 4 * A ≤ B) :
    ∃ (m : ℕ) (q : ℝ), 4 ≤ m ∧ 5 / 4 * R ≤ q ∧ q ≤ 4 / 5 * R ^ 2 ∧ A * q ^ m = B := by
  have hS : 1 < 5 / 4 * R := by linarith
  have hS0 : 0 < 5 / 4 * R := by linarith
  have hB : 0 < B := lt_of_lt_of_le (by positivity) h
  have hlS : 0 < Real.log (5 / 4 * R) := Real.log_pos hS
  obtain ⟨X, hX⟩ : ∃ X, X = Real.log (B / A) := ⟨_, rfl⟩
  have h1 : 4 * Real.log (5 / 4 * R) ≤ X := by
    have h2 : (5 / 4 * R) ^ 4 ≤ B / A := by rwa [le_div_iff₀ hA]
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    rw [hX]
    exact_mod_cast h3
  have hX0 : 0 ≤ X := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊X / Real.log (5 / 4 * R)⌋₊ := ⟨_, rfl⟩
  have hm4 : 4 ≤ m := by
    rw [hm]
    exact Nat.le_floor (by rw [le_div_iff₀ hlS]; exact_mod_cast h1)
  have hm4' : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hm0 : (0 : ℝ) < m := by linarith
  have h2 : (m : ℝ) * Real.log (5 / 4 * R) ≤ X := by
    rw [← le_div_iff₀ hlS, hm]
    exact Nat.floor_le (by positivity)
  have h3 : X ≤ (m + 1) * Real.log (5 / 4 * R) := by
    rw [← div_le_iff₀ hlS, hm]
    exact (Nat.lt_floor_add_one _).le
  refine ⟨m, Real.exp (X / m), hm4, ?_, ?_, ?_⟩
  · rw [← Real.log_le_iff_le_exp hS0, le_div_iff₀ hm0]
    linarith
  · have h4 : Real.exp (X / m) ^ 4 ≤ (5 / 4 * R) ^ 5 := by
      rw [← Real.exp_natCast_mul, ← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
      push_cast
      rw [← mul_div_assoc, div_le_iff₀ hm0]
      nlinarith [mul_le_mul_of_nonneg_right hm4' hlS.le]
    have h5 : (5 / 4 * R) ^ 5 ≤ (4 / 5 * R ^ 2) ^ 4 := by
      have h6 : 8 ≤ R ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ two_pos.le hR 3)
      have h7 := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ (4 / 5) ^ 4 * R ^ 5 by positivity)
      have h8 : 0 ≤ R ^ 5 := by positivity
      linear_combination h7 + (4096 / 1250 - 3125 / 1024 : ℝ) * h8
    exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by positivity) four_ne_zero).1 (h4.trans h5)
  · rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hm0.ne', hX, Real.exp_log (div_pos hB hA),
      mul_div_cancel₀ _ hA.ne']

/-- The sizes that the observation times need hold for large `u`: `s₀ = C₀ log u` is far below `i`,
and `i` is far below `T₁`, §38.1 [sub:growth-1]. -/
private theorem growthEvo_large (S C : ℝ) (hC : 0 ≤ C) : ∀ᶠ u : ℝ in Filter.atTop,
    2 ≤ u ∧ 1 ≤ Real.log u ∧ S ^ 4 * (C + 1) * Real.log u ≤ insertTime u ∧
      2 * S ^ 4 ≤ u ^ (13 / 100000 - 3 * fineExp : ℝ) := by
  have h3 := (isLittleO_log_rpow_atTop (r := 3 * fineExp) (by unfold fineExp; norm_num)).bound
    (c := 1 / (S ^ 4 * (C + 1) + 1)) (by positivity)
  have h4 := (tendsto_rpow_atTop (y := 13 / 100000 - 3 * fineExp)
    (by unfold fineExp; norm_num)).eventually_ge_atTop (2 * S ^ 4)
  filter_upwards [h3, h4, Filter.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with u h1 h2 hu hl
  have hu0 : 0 < u := by linarith
  refine ⟨hu, hl, ?_, h2⟩
  have hl0 : 0 ≤ Real.log u := by linarith
  rw [Real.norm_of_nonneg hl0, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
    one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  unfold insertTime
  linarith

/-- The observation times exist on the grid of every path: the mesh is a negative power of the side,
so that the times between `s₀` and `T₁` can be taken at nodes with ratios in `[R, R²]`. -/
theorem obs_on_grid (C₀ R : ℝ) (hR : 2 ≤ R) (hC : 61 * R ≤ C₀) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (H : HostPar) (K : StageConst) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (A₀ κ : ℝ) (𝒞 : SiteFam)
      (a ε N0 AF D : ℝ), u₀ ≤ H.u → 0 ≤ AF → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D →
      ∃ (jI jT : ℕ) (ob : ℕ → ℕ), Q.ObsGrid H C₀ R jI jT ob := by
  have hC0 : 0 < C₀ := by linarith
  obtain ⟨u₁, hbig⟩ := Filter.eventually_atTop.1
    (growthEvo_large (5 / 4 * R) C₀ hC0.le)
  refine ⟨max u₁ 2, le_trans one_le_two (le_max_right _ _),
    fun H K l kt n _ _ Ωs _ Q A₀ κ 𝒞 a ε N0 AF D hu hAF hQ => ?_⟩
  obtain ⟨hu2, hlog, hs, hT⟩ := hbig H.u ((le_max_left _ _).trans hu)
  have hu0 : 0 < H.u := by linarith
  obtain ⟨Ng, x, hG⟩ := hQ.grid
  obtain ⟨t0, ⟨t1, t1'⟩, tτ, tl⟩ := hQ.times
  obtain ⟨-, nlt, nlast, -⟩ := hQ.nodes
  have hlast : 2 ≤ lastLevel := by unfold lastLevel numOrd; omega
  -- the nodes of the stages increase, and the nodes at the physical times
  have hnd : ∀ i j, i ≤ j → j ≤ lastLevel + 1 → Q.nd i ≤ Q.nd j := fun i j hij hj => by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (nlt j (by omega)).le
  have hnd1 : Q.nd 1 ≤ n := (hnd 1 _ (by omega) le_rfl).trans nlast.le
  have hnd2 : Q.nd 2 ≤ n := (hnd 2 _ (by omega) le_rfl).trans nlast.le
  have hmono : Monotone (physTime Q.g H.h) := fun i j hij => by
    have h1 : gridTime Q.g i ≤ gridTime Q.g j :=
      Q.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hij))
    unfold physTime
    linarith
  obtain ⟨N, Nmono, Nex, Nnear⟩ := growthEvo_nodes Q.g H.h
    ((hmono (Nat.zero_le _)).trans hG.start.2.le) (fun j hj => by
      have h1 := growthEvo_step hG.sizes hu2 hAF j hj
      unfold physTime
      linarith)
  -- the times `s₀`, `i` and `T₁`
  have hi1 : 1 ≤ insertTime H.u :=
    Real.one_le_rpow (by linarith) (by unfold fineExp; norm_num)
  have hS1 : 1 ≤ (5 / 4 * R) ^ 4 := one_le_pow₀ (by linarith)
  have hsmall : (C₀ + 1) * Real.log H.u ≤ insertTime H.u := by
    refine le_trans ?_ hs
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) hS1
  have hs0 : 122 ≤ C₀ * Real.log H.u :=
    (show (122 : ℝ) ≤ C₀ by linarith).trans (le_mul_of_one_le_right hC0.le hlog)
  obtain ⟨b₁, hb₁⟩ : ∃ b, b = physTime Q.g H.h (Q.nd 1) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b, b = physTime Q.g H.h (Q.nd 2) := ⟨_, rfl⟩
  have hib : insertTime H.u ≤ b₁ := hb₁ ▸ t1
  have hbi : b₁ ≤ insertTime H.u + 1 := hb₁ ▸ t1'
  have hb1n : b₁ ≤ physTime Q.g H.h n := hb₁ ▸ hmono hnd1
  have hb2n : b₂ ≤ physTime Q.g H.h n := hb₂ ▸ hmono hnd2
  have hb2τ : b₂ = Q.τ 1 := hb₂.trans (tl 1 le_rfl (by omega))
  have hτ1 : H.u ^ (13 / 100000 : ℝ) ≤ b₂ := by
    have h1 : levelScale H.u 1 = H.u ^ (13 / 100000 : ℝ) := by
      unfold levelScale
      rw [ite_eq_left (show 1 ≤ numOrd by unfold numOrd; omega)]
      unfold ordScale scaleD
      rw [← Real.rpow_mul hu0.le]
      norm_num
    rw [hb2τ, ← h1]
    exact (tτ 1).1
  have hs0n : C₀ * Real.log H.u ≤ physTime Q.g H.h n := by
    linarith
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = physTime Q.g H.h (N (C₀ * Real.log H.u)) := ⟨_, rfl⟩
  obtain ⟨ha1, ha2⟩ := Nnear _ (by linarith) hs0n
  rw [← ha₁] at ha1 ha2
  have ha0 : 0 < a₁ := by linarith
  -- the two geometric progressions
  have g1 : (5 / 4 * R) ^ 4 * a₁ ≤ b₁ := by
    refine le_trans ?_ (hs.trans hib)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have g2 : (5 / 4 * R) ^ 4 * b₁ ≤ b₂ := by
    refine le_trans ?_ hτ1
    have h1 : b₁ ≤ 2 * insertTime H.u := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (5 / 4 * R) ^ 4 by positivity)
    have h3 := mul_le_mul_of_nonneg_right hT (zero_le_one.trans hi1)
    have h4 : H.u ^ (13 / 100000 - 3 * fineExp : ℝ) * insertTime H.u =
        H.u ^ (13 / 100000 : ℝ) := by
      unfold insertTime
      rw [← Real.rpow_add hu0, sub_add_cancel]
    rw [h4] at h3
    linarith
  obtain ⟨m, q, hm, hq1, hq2, hq⟩ := growthEvo_geo hR ha0 g1
  obtain ⟨m', q', hm', hq1', hq2', hq'⟩ :=
    growthEvo_geo hR (show 0 < b₁ by linarith) g2
  -- the target times
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, y = fun k => if k = 0 then physTime Q.g H.h (Q.nd 0) else
      if k ≤ m + 1 then a₁ * q ^ (k - 1) else b₁ * q' ^ (k - (m + 1)) := ⟨_, rfl⟩
  have y0 : y 0 = physTime Q.g H.h (Q.nd 0) := by
    rw [hy]
    exact ite_eq_left rfl
  have yA : ∀ k, 1 ≤ k → k ≤ m + 1 → y k = a₁ * q ^ (k - 1) := fun k k1 k2 => by
    rw [hy]
    exact (ite_eq_right (by omega)).trans (ite_eq_left k2)
  have yI : y (m + 1) = b₁ := by
    rw [yA _ (by omega) le_rfl, Nat.add_sub_cancel, hq]
  have yB : ∀ k, m + 1 ≤ k → y k = b₁ * q' ^ (k - (m + 1)) := fun k k1 => by
    rcases Nat.eq_or_lt_of_le k1 with rfl | k2
    · rw [yI, Nat.sub_self, pow_zero, mul_one]
    · rw [hy]
      exact (ite_eq_right (by omega)).trans (ite_eq_right (by omega))
  have yT : y (m + 1 + m') = b₂ := by
    rw [yB _ (by omega), Nat.add_sub_cancel_left, hq']
  have y1 : y 1 = a₁ := by rw [yA 1 le_rfl (by omega), Nat.sub_self, pow_zero, mul_one]
  have hq0 : 0 ≤ q := by linarith
  have hq0' : 0 ≤ q' := by linarith
  have hstep : ∀ k, 1 ≤ k → k < m + 1 + m' →
      ∃ p, 5 / 4 * R ≤ p ∧ p ≤ 4 / 5 * R ^ 2 ∧ y (k + 1) = y k * p := fun k k1 k2 => by
    rcases Nat.lt_or_ge k (m + 1) with k3 | k3
    · refine ⟨q, hq1, hq2, ?_⟩
      rw [yA (k + 1) (by omega) k3, yA k k1 k3.le, mul_assoc, ← pow_succ]
      exact congrArg (fun j => a₁ * q ^ j) (by omega)
    · refine ⟨q', hq1', hq2', ?_⟩
      rw [yB (k + 1) (by omega), yB k k3, mul_assoc, ← pow_succ]
      exact congrArg (fun j => b₁ * q' ^ j) (by omega)
  have yge : ∀ k, 1 ≤ k → k ≤ m + 1 + m' → a₁ ≤ y k := fun k k1 => by
    induction k, k1 using Nat.le_induction with
    | base => exact fun _ => y1.ge
    | succ k k1 ih =>
      intro hk
      have h1 := ih (by omega)
      obtain ⟨p, p1, -, e⟩ := hstep k k1 (by omega)
      rw [e]
      exact h1.trans (le_mul_of_one_le_right (ha0.le.trans h1) (by linarith))
  have ymono : ∀ k < m + 1 + m', y k ≤ y (k + 1) := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | k1
    · have h1 : physTime Q.g H.h (Q.nd 0) = 60 * Real.log H.u := t0
      have h2 : 60 * Real.log H.u ≤ C₀ * Real.log H.u :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      rw [zero_add, y0, y1]
      linarith
    · obtain ⟨p, p1, -, e⟩ := hstep k k1 hk
      rw [e]
      exact le_mul_of_one_le_right (ha0.le.trans (yge k k1 hk.le)) (by linarith)
  have yle : ∀ k ≤ m + 1 + m', y k ≤ physTime Q.g H.h n := fun k hk => by
    have h1 : ∀ j, k ≤ j → j ≤ m + 1 + m' → y k ≤ y j := fun j hkj hj => by
      induction j, hkj using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (ih (by omega)).trans (ymono j (by omega))
    exact (h1 _ hk le_rfl).trans (yT.le.trans hb2n)
  have ynn : ∀ k ≤ m + 1 + m', 0 ≤ y k := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | k1
    · have h1 : physTime Q.g H.h (Q.nd 0) = 60 * Real.log H.u := t0
      rw [y0, h1]
      linarith
    · exact ha0.le.trans (yge k k1 hk)
  -- the nodes of the observations
  obtain ⟨ob, hob⟩ : ∃ ob : ℕ → ℕ, ob = fun k =>
      if k < m + 1 + m' then N (y k) else Q.nd (k - (m + 1 + m') + 2) := ⟨_, rfl⟩
  have obA : ∀ k < m + 1 + m', ob k = N (y k) := fun k hk => by
    rw [hob]
    exact ite_eq_left hk
  have obB : ∀ r, ob (m + 1 + m' + r) = Q.nd (r + 2) := fun r => by
    rw [hob]
    exact (ite_eq_right (by omega)).trans (congrArg (fun j => Q.nd (j + 2)) (by omega))
  have obT : ob (m + 1 + m') = N (y (m + 1 + m')) := by
    rw [yT, hb₂, Nex _ hnd2]
    exact obB 0
  have obN : ∀ k ≤ m + 1 + m', ob k = N (y k) := fun k hk => by
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · exact obA k h
    · exact obT
  have onear : ∀ k ≤ m + 1 + m',
      y k ≤ physTime Q.g H.h (ob k) ∧ physTime Q.g H.h (ob k) ≤ y k + 1 / 4 := fun k hk => by
    rw [obN k hk]
    exact Nnear _ (ynn k hk) (yle k hk)
  have ob0 : ob 0 = Q.nd 0 := by
    rw [obA 0 (by omega), y0, Nex _ ((hnd 0 1 (by omega) (by omega)).trans hnd1)]
  have obI : ob (m + 1) = Q.nd 1 := by rw [obA _ (by omega), yI, hb₁, Nex _ hnd1]
  have ob1 : physTime Q.g H.h (ob 1) = a₁ := by
    rw [obA 1 (by omega), y1, ha₁, Nex]
    have h1 : N (C₀ * Real.log H.u) ≤ N (physTime Q.g H.h n) := Nmono hs0n
    rwa [Nex n le_rfl] at h1
  refine ⟨m + 1, m + 1 + m', ob, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ob0, obI, fun r _ => obB r, ?_⟩⟩
  · have h1 : physTime Q.g H.h (Q.nd 0) = 60 * Real.log H.u := t0
    change 60 * Real.log H.u ≤ physTime Q.g H.h (ob 0) ∧
      physTime Q.g H.h (ob 0) ≤ 60 * Real.log H.u + 1
    rw [ob0, h1]
    exact ⟨le_rfl, by linarith⟩
  · rw [ob1]
    exact ⟨ha1, by linarith⟩
  · refine ⟨by omega, by omega, ?_⟩
    rw [obI, ← hb₁]
    exact ⟨hib, hbi⟩
  · intro r hr
    rw [obB]
    exact tl (r + 1) (by omega) (by omega)
  · intro k k1 k2
    obtain ⟨p, p1, p2, e⟩ := hstep k k1 k2
    obtain ⟨o1, o2⟩ := onear k k2.le
    obtain ⟨o3, o4⟩ := onear (k + 1) k2
    have hy1 : 1 ≤ y k := (show (1 : ℝ) ≤ a₁ by linarith).trans (yge k k1 k2.le)
    have hy0 : 0 ≤ y k := by linarith
    have hR2 : 4 ≤ R ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ two_pos.le hR 2)
    rw [e] at o3 o4
    constructor
    · have h1 := mul_le_mul_of_nonneg_left o2 (show 0 ≤ R by linarith)
      have h2 := mul_le_mul_of_nonneg_left p1 hy0
      have h3 := mul_le_mul_of_nonneg_left hy1 (show 0 ≤ R by linarith)
      linarith
    · have h1 := mul_le_mul_of_nonneg_left o1 (sq_nonneg R)
      have h2 := mul_le_mul_of_nonneg_left p2 hy0
      have h3 := mul_le_mul hR2 hy1 zero_le_one (sq_nonneg R)
      linarith
  · intro k hk
    have hk' : k < m + 1 + m' + lastLevel - 1 := hk
    rcases Nat.lt_or_ge k (m + 1 + m') with h | h
    · rw [obA k h, obN (k + 1) h]
      exact Nmono (ymono k h)
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show m + 1 + m' + r + 1 = m + 1 + m' + (r + 1) by omega, obB, obB]
      exact hnd _ _ (by omega) (by omega)

/-- The leg of the interval `k`: the warm leg before `i`, the leg from `i` to `T₁`, then one leg for
every level. -/
def obsStage (jI jT k : ℕ) : ℕ := if k < jI then 0 else if k < jT then 1 else k - jT + 2

/-- The path with the legs `L` as an evolution of `N` intervals between the nodes `ob`. -/
def AsmPath.evo (Q : AsmPath l kt n Ωs) (H : HostPar) (jI jT N : ℕ) (ob : ℕ → ℕ)
    (L : ℕ → Leg l n Ωs) : Evo l n Ωs where
  L := L
  r₀ m := Q.t H m
  X := -(2 * Real.log H.h)
  K := N
  o k := physTime Q.g H.h (ob k)
  lg := obsStage jI jT
  a k := ob k - Q.nd (obsStage jI jT k)
  b k := ob (k + 1) - Q.nd (obsStage jI jT k)

section Stage

variable {Q : AsmPath l kt n Ωs} {H : HostPar} {C₀ R : ℝ} {jI jT : ℕ} {ob : ℕ → ℕ}

/-- The nodes of the observations increase through the last level. -/
theorem AsmPath.ObsGrid.le (h : Q.ObsGrid H C₀ R jI jT ob) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ obsLast jT) : ob i ≤ ob j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h.mono j (by omega))

/-- An interval lies between the nodes of its stage and of the next one, and it ends at the next
stage exactly when the next interval belongs to the next leg. -/
theorem obs_nodes (h : Q.ObsGrid H C₀ R jI jT ob) {k : ℕ} (hk : k < obsLast jT) :
    Q.nd (obsStage jI jT k) ≤ ob k ∧ ob (k + 1) ≤ Q.nd (obsStage jI jT k + 1) ∧
      ((obsStage jI jT (k + 1) = obsStage jI jT k) ∨
        (obsStage jI jT (k + 1) = obsStage jI jT k + 1 ∧
          ob (k + 1) = Q.nd (obsStage jI jT k + 1))) := by
  obtain ⟨h1, h2, -⟩ := h.times.insert
  have hl : obsLast jT = jT + lastLevel - 1 := rfl
  have hl1 : 1 ≤ lastLevel := by unfold lastLevel numOrd; omega
  have hT : ob jT = Q.nd 2 := h.sched 0 hl1
  rcases Nat.lt_or_ge k jI with h3 | h3
  · have e : obsStage jI jT k = 0 := by simp [obsStage, h3]
    rw [e, ← h.warm, ← h.insert]
    refine ⟨h.le (Nat.zero_le _) hk.le, h.le (by omega) (by omega), ?_⟩
    rcases Nat.lt_or_ge (k + 1) jI with h4 | h4
    · left; simp [obsStage, h4]
    · right
      have h5 : k + 1 = jI := by omega
      rw [h5]; simp [obsStage, h2]
  · rcases Nat.lt_or_ge k jT with h4 | h4
    · have e : obsStage jI jT k = 1 := by simp [obsStage, h4, Nat.not_lt.2 h3]
      rw [e, ← h.insert, ← hT]
      refine ⟨h.le h3 hk.le, h.le (by omega) (by omega), ?_⟩
      rcases Nat.lt_or_ge (k + 1) jT with h5 | h5
      · left; simp [obsStage, h5, Nat.not_lt.2 (by omega : jI ≤ k + 1)]
      · right
        have h6 : k + 1 = jT := by omega
        rw [h6]; simp [obsStage, Nat.not_lt.2 h2.le]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h4
      have e : ∀ r, obsStage jI jT (jT + r) = r + 2 := fun r => by
        simp [obsStage, Nat.not_lt.2 (by omega : jI ≤ jT + r)]
      rw [Nat.add_assoc, e, e, h.sched r (by omega), h.sched (r + 1) (by omega)]
      exact ⟨le_rfl, le_rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- The stage of an interval that ends at the level `r` or before. -/
theorem obsStage_le {r k : ℕ} (hr : 1 ≤ r) (hk : k < jT + r - 1) :
    obsStage jI jT k ≤ r := by
  unfold obsStage
  split_ifs <;> omega

/-- The logarithm of the entries at the start of a leg is at most a constant times the time. -/
theorem stage_entry : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar) (K : StageConst) (l kt n : ℕ) [NeZero l]
      [NeZero kt] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs)
      (A₀ κ : ℝ) (𝒞 : SiteFam) (a ε N0 AF D : ℝ), u₀ ≤ H.u → 0 ≤ K.Cb → 0 ≤ K.θ → K.θ ≤ 1 →
      Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → ∀ m ≤ lastLevel + 1, 0 ≤ Q.t H m ∧
        K.b H.u Q.τ m ≤ 2 * K.Cb * (1 + Q.t H m) := by
  have hs := (isLittleO_log_rpow_atTop (r := 3 * fineExp) (by unfold fineExp; norm_num)).bound
    (c := 1) one_pos
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1 hs
  refine ⟨max u₁ 1, le_max_right _ _, fun H K l kt n _ _ Ωs _ Q A₀ κ 𝒞 a ε N0 AF D hu hCb hθ hθ1 hQ
    m hm => ?_⟩
  have hu1 : 1 ≤ H.u := (le_max_right _ _).trans hu
  have hu0 : 0 < H.u := one_pos.trans_le hu1
  have hlog : 0 ≤ Real.log H.u := Real.log_nonneg hu1
  obtain ⟨h0, h1, hτ, h2⟩ := hQ.times
  have hi : 1 ≤ insertTime H.u := by
    unfold insertTime; exact Real.one_le_rpow hu1 (by unfold fineExp; norm_num)
  have hli : Real.log H.u ≤ insertTime H.u := by
    have := hu₁ H.u ((le_max_left _ _).trans hu)
    rwa [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _), one_mul] at this
  rcases m with _ | _ | r
  · rw [h0]
    refine ⟨by positivity, ?_⟩
    change K.Cb * (1 + Real.log H.u) ≤ _
    nlinarith [mul_nonneg hCb hlog]
  · refine ⟨by linarith, ?_⟩
    change K.Cb * (1 + √(insertTime H.u) + Real.log H.u) ≤ _
    have h3 : √(insertTime H.u) ≤ insertTime H.u :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have h4 : 1 + √(insertTime H.u) + Real.log H.u ≤ 2 * (1 + Q.t H 1) := by linarith
    calc _ ≤ K.Cb * (2 * (1 + Q.t H 1)) := mul_le_mul_of_nonneg_left h4 hCb
      _ = _ := by ring
  · have h3 := h2 (r + 1) (by omega) (by omega)
    have h3' : Q.t H (r + 1 + 1) = Q.τ (r + 1) := h3
    rw [h3']
    have hD : 1 ≤ scaleD H.u := by unfold scaleD; exact Real.one_le_rpow hu1 (by norm_num)
    have h4 : 0 ≤ Q.τ (r + 1) := by
      refine le_trans ?_ (hτ (r + 1)).1
      have h7 : 0 < scaleD H.u := one_pos.trans_le hD
      unfold levelScale lateScale ordScale
      split_ifs
      · exact (Real.rpow_pos_of_pos h7 _).le
      · exact (mul_pos (Real.rpow_pos_of_pos h7 _) (Real.rpow_pos_of_pos h7 _)).le
    have h5 : 0 ≤ levelSlope H.u (r + 1) ∧ levelSlope H.u (r + 1) ≤ 1 := by
      unfold levelSlope lateSlope
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos hD
          (by have := Nat.cast_nonneg (α := ℝ) (r + 1 - numOrd); linarith)⟩
    refine ⟨h4, ?_⟩
    change K.Cb * (1 + K.θ * levelSlope H.u (r + 1) * Q.τ (r + 1)) ≤ _
    have h6 : K.θ * levelSlope H.u (r + 1) ≤ 1 := by
      nlinarith [mul_le_mul hθ1 h5.2 h5.1 zero_le_one]
    have h7 : K.θ * levelSlope H.u (r + 1) * Q.τ (r + 1) ≤ Q.τ (r + 1) :=
      mul_le_of_le_one_left h4 h6
    calc _ ≤ K.Cb * (2 * (1 + Q.τ (r + 1))) := mul_le_mul_of_nonneg_left (by linarith) hCb
      _ = _ := by ring

end Stage

/-- What Lemma 26 [lem:volume] reads of the leg from the stage `m`, with the constants `x`: the leg
has the sizes for the smallness `ε'` and the parameters `N'`, `AF`, `D`. -/
structure AsmPath.LegIn (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (x : LegPar)
    (ε' N' AF D : ℝ) (m : ℕ) (L : Leg l n Ωs) : Prop where
  /-- The leg is the interval of the path. -/
  leg : Q.IsLeg K H m L
  /-- The guard. -/
  gp : L.gp = x.S.gp
  /-- The sizes. -/
  adm : L.Adm x.c ε' N' AF D
  /-- The clock and the volume. -/
  rest : L.FromRest (physTime Q.g H.h (Q.nd m)) (-(2 * Real.log H.h))
  /-- The start record. -/
  starts : L.Starts x.c x.k x.Ck
  /-- The deviation is small. -/
  dev : x.CD * √(L.p / L.uSize) ≤ 1 / 200
  /-- The volume is at most the size. -/
  small : L.p ≤ L.uSize

/-- The size of a leg of the path. -/
theorem leg_size {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {m : ℕ} {L : Leg l n Ωs}
    (h : Q.IsLeg K H m L) : L.uSize = H.u := by rw [Leg.uSize, h.data.1, one_div_one_div]

/-- The constants of the evolution of the path: the constants of the legs before the errors, the
bounds of the guards, and the constants of the kernels and of the entries. -/
def growthPar (y : ℕ → LegCore) (KV KJ Ce CG Cb CJ : ℝ) : EvoPar :=
  ⟨lastLevel + 1, fun m => (y m).c, fun m => (y m).S, fun m => (y m).k, fun m => (y m).Ck, KV, KJ,
    60,
    Ce, CG, Cb, CJ⟩

/-- **The hypotheses of Lemma 26 [lem:volume] on the evolution hold on the path** through the level
`r`: they are the fields of the legs, of `Ok.times` and of the observation nodes. -/
theorem evo_ok {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {C₀ R : ℝ} {jI jT : ℕ}
    {ob : ℕ → ℕ} (hob : Q.ObsGrid H C₀ R jI jT ob) {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ lastLevel)
    {y : ℕ → LegCore} {x : ℕ → LegPar} (hxy : ∀ m, (x m).toLegCore = y m)
    {KV KJ Ce CG Cb CJ ε' N' AF D : ℝ} {L : ℕ → Leg l n Ωs}
    (hL : ∀ m ≤ r, Q.LegIn K H (x m) ε' N' AF D m (L m))
    (hb : ∀ m ≤ r, K.b H.u Q.τ m ≤ Cb * (1 + Q.t H m)) (hu : 0 < H.u) (hT : 0 < H.T)
    (hp : H.T ≤ pVol l ∧ pVol l ≤ CJ * H.T)
    (hstep : ∀ k < obsLast jT, 2 * physTime Q.g H.h (ob k) ≤ physTime Q.g H.h (ob (k + 1)))
    (hle : ∀ k ≤ obsLast jT, physTime Q.g H.h (ob k) ≤ H.u) :
    (Q.evo H jI jT (jT + r - 1) ob L).Ok (growthPar y KV KJ Ce CG Cb CJ) ε' N' AF D (H.T / H.u)
      H.u := by
  obtain ⟨h1, h2, -⟩ := hob.times.insert
  have hlast : jT + r - 1 ≤ obsLast jT := by unfold obsLast; omega
  have hst : ∀ k < jT + r - 1, obsStage jI jT k ≤ r := fun k hk => obsStage_le hr hk
  have hcore : ∀ m, (x m).c = (y m).c ∧ (x m).S = (y m).S ∧ (x m).k = (y m).k ∧
      (x m).Ck = (y m).Ck := fun m => by rw [← hxy m]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hstop : ∀ m ≤ r, (L m).k₀ = Q.nd m ∧ Q.nd m + (L m).nT = Q.nd (m + 1) := by
    intro m hm
    obtain ⟨-, h3, h4⟩ := (hL m hm).leg.nodes
    rw [h3, AsmPath.stop, ite_eq_left (hm.trans hr')] at h4
    exact ⟨h3, h4⟩
  have hclock : ∀ m ≤ r, ∀ j, Q.nd m ≤ j →
      (L m).t (j - Q.nd m) = physTime Q.g H.h j + -(2 * Real.log H.h) := by
    intro m hm j hj
    rw [Run.t, (hL m hm).leg.nodes.1, (hstop m hm).1, Nat.add_sub_cancel' hj]
    unfold physTime; ring
  have hsize : H.T / H.u * H.u = H.T := by field_simp
  have hreach : ∀ m, Q.Reach K H (m + 1) ⊆ Q.Reach K H m := fun m ω hω j hj =>
    hω j (hj.trans (Nat.le_succ m))
  refine ⟨fun k hk => ?_, fun k hk => ?_, ⟨by positivity, by rw [hsize]; exact hp.1,
    by rw [hsize]; exact hp.2⟩, fun k hk => ?_, fun k hk => ?_, ⟨?_, ?_, ?_⟩,
    fun k hk => hstep k (lt_of_lt_of_le hk hlast), fun k hk => hle k (hk.trans hlast)⟩
  · have h := hL _ (hst k hk)
    obtain ⟨e1, e2, -, -⟩ := hcore (obsStage jI jT k)
    refine ⟨?_, ?_, leg_size h.leg, h.rest.volume⟩
    · have h3 := h.adm; rw [e1] at h3; exact h3
    · have h3 := h.gp; rw [e2] at h3; exact h3
  · have h := hL _ (hst k hk)
    obtain ⟨e1, -, e3, e4⟩ := hcore (obsStage jI jT k)
    refine ⟨?_, h.rest, ?_⟩
    · have h3 := h.starts; rw [e1, e3, e4] at h3; exact h3
    · exact h.leg.scales.1.le.trans (hb _ (hst k hk))
  · have h := hst k hk
    obtain ⟨h3, h4, -⟩ := obs_nodes hob (lt_of_lt_of_le hk hlast)
    have h5 := hob.mono k (lt_of_lt_of_le hk hlast)
    refine ⟨h.trans (hr'.trans (Nat.le_succ _)), Nat.sub_le_sub_right h5 _, ?_,
      hclock _ h _ h3, hclock _ h _ (h3.trans h5)⟩
    have h6 := (hstop _ h).2
    change ob (k + 1) - Q.nd (obsStage jI jT k) ≤ (L (obsStage jI jT k)).nT
    omega
  · have hk' : k < jT + r - 1 := (Nat.lt_succ_self k).trans hk
    obtain ⟨h3, h4, h5⟩ := obs_nodes hob (lt_of_lt_of_le hk' hlast)
    rcases h5 with h5 | ⟨h5, h6⟩
    · refine Or.inl ⟨h5, ?_⟩
      change ob (k + 1) - Q.nd (obsStage jI jT (k + 1)) = ob (k + 1) - Q.nd (obsStage jI jT k)
      rw [h5]
    · have h7 := hst (k + 1) hk
      have h8 := hst k hk'
      have h9 := hstop _ h8
      refine Or.inr ⟨h5, ?_, ?_, ?_, ?_⟩
      · change ob (k + 1) - Q.nd (obsStage jI jT k) = (L (obsStage jI jT k)).nT
        omega
      · change ob (k + 1) - Q.nd (obsStage jI jT (k + 1)) = 0
        rw [h5, h6, Nat.sub_self]
      · change (L (obsStage jI jT (k + 1))).k₀ =
          (L (obsStage jI jT k)).k₀ + (L (obsStage jI jT k)).nT
        rw [(hstop _ h7).1, h9.1, h9.2, h5]
      · change (L (obsStage jI jT (k + 1))).A ⊆ (L (obsStage jI jT k)).A
        rw [(hL _ h7).leg.event, (hL _ h8).leg.event, h5]
        exact hreach _
  · change 0 < jT + r - 1; omega
  · change obsStage jI jT 0 = 0
    simp [obsStage, (by omega : 0 < jI)]
  · change ob 0 - Q.nd (obsStage jI jT 0) = 0
    have e : obsStage jI jT 0 = 0 := by simp [obsStage, (by omega : 0 < jI)]
    rw [e, hob.warm, Nat.sub_self]

/-- The state of a leg of the path at an alive node is the state of the path with the operator of
the leg. -/
theorem leg_state {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {m : ℕ} {L : Leg l n Ωs}
    (hL : Q.IsLeg K H m L) (hn : L.k₀ + L.nT ≤ n) {j : ℕ} (hj : j ≤ L.nT)
    {ω : GridSpace (Site l) n Ωs} (h : (L.st ω j).1 = true) :
    L.dat ω j = nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd m + j) ω := by
  have hz : (L.st ω j).2 = (nodePt Q.g H.u Q.n₀ (Q.nd m + j) ω).1 := by
    rw [nativeX_state L (n₀ := Q.n₀) (by omega) ?_ h, hL.nodes.2.1, hL.nodes.1, hL.data.1]
    · rfl
    · rw [hL.state, hL.nodes.1, hL.nodes.2.1, hL.data.1]; rfl
  have ht : L.t j = (nodePt Q.g H.u Q.n₀ (Q.nd m + j) ω).2 := by
    rw [Run.t, hL.nodes.1, hL.nodes.2.1]; rfl
  unfold Run.dat nodeSt
  rw [hz, ht, hL.data.1, hL.data.2.1, hL.data.2.2]

/-- **The guards of Lemma 25 [lem:rank] on a leg of the path**: a constant `C_e` of the entries that
does not depend on `C_D`, because `C_D√(p/u) ≤ 1/200` on the path. -/
theorem guard_of_good : ∃ CV : ℝ, 0 < CV ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ)
    (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (c : LegLow) (O : LegOut)
    (S : LegStop) (Ch CD eM ε N0 AF D KV KJ Ce : ℝ) (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs)
    (j ν : ℕ), L.Adm c ε N0 AF D → j ≤ L.nT → O.Holds → c.qin ≤ 1 / 16 → 0 ∈ c.low → ν ∈ c.low →
    0 ≤ CD → CD * √(L.p / L.uSize) ≤ 1 / 200 → L.p ≤ L.uSize → CV * O.mhi ≤ KV → O.K 0 ≤ KJ →
    O.K ν ≤ KJ → O.C + 1 ≤ Ce → RespGood c O S (1 / 8) Ch CD eM L ω j →
      RankGuard c S KV KJ Ce ν L ω j := by
  obtain ⟨CV, hCV, h⟩ := rankGuard_of_good
  refine ⟨CV, hCV, fun l _ n Ωs _ c O S Ch CD eM ε N0 AF D KV KJ Ce L ω j ν hadm hj hO hq h0 hν hCD
    hdev hsm hKV hK0 hKν hCe hG => ?_⟩
  have hR := h l n Ωs c O S Ch CD eM ε N0 AF D L ω j ν hadm hj hO hq h0 hν hCD (by linarith) hG
  have hp := hadm.one_le_p
  have hu0 : 0 < L.uSize := by linarith
  have hmono : ∀ i j, i ≤ j → L.t i ≤ L.t j := fun i j hij => by
    unfold Run.t gridTime
    exact L.g.strictMono.monotone (Fin.mk_le_mk.2 (by omega))
  have hel : 0 ≤ L.el j := sub_nonneg.2 (hmono 0 j (Nat.zero_le _))
  have hel' : L.el j ≤ L.p := (sub_le_sub_right (hmono j _ hj) _).trans hadm.len
  refine ⟨hR.node, fun a ρ hρ => (hR.mass a ρ hρ).trans
      (mul_le_mul_of_nonneg_right hKV (sq_nonneg _)),
    ⟨hR.moments.1.trans (max_le hK0 hKν), hR.moments.2.trans (max_le hK0 hKν)⟩, hR.gap,
    fun x' z' => (hG.entry x' z').trans ?_⟩
  have hb := hadm.bi_small.1
  have hs := Real.sqrt_nonneg (1 + L.el j)
  -- `(1 + v)/√u ≤ √(1 + v)√(2p/u)`
  have h2 : (1 + L.el j) / √L.uSize ≤ √(1 + L.el j) * (2 * √(L.p / L.uSize)) := by
    have h3 : (1 + L.el j) = √(1 + L.el j) * √(1 + L.el j) := (Real.mul_self_sqrt (by
      linarith)).symm
    have h4 : √(1 + L.el j) ≤ 2 * √L.p := by
      rw [show (2 : ℝ) * √L.p = √(4 * L.p) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    calc (1 + L.el j) / √L.uSize = √(1 + L.el j) * (√(1 + L.el j) / √L.uSize) := by
          rw [← mul_div_assoc, ← h3]
      _ ≤ √(1 + L.el j) * (2 * √L.p / √L.uSize) := by gcongr
      _ = _ := by rw [Real.sqrt_div (by linarith)]; ring
  have h5 : CD * ((1 + L.el j) / √L.uSize) ≤ √(1 + L.el j) * (1 / 100) := by
    calc _ ≤ CD * (√(1 + L.el j) * (2 * √(L.p / L.uSize))) := mul_le_mul_of_nonneg_left h2 hCD
      _ = √(1 + L.el j) * (2 * (CD * √(L.p / L.uSize))) := by ring
      _ ≤ _ := by gcongr; linarith
  have h1' : CD * √((1 + L.el j) * L.p / L.uSize) ≤ √(1 + L.el j) * (1 / 200) := by
    have h6 : √((1 + L.el j) * L.p / L.uSize) = √(1 + L.el j) * √(L.p / L.uSize) := by
      rw [mul_div_assoc, Real.sqrt_mul (by linarith)]
    rw [h6]
    calc _ = √(1 + L.el j) * (CD * √(L.p / L.uSize)) := by ring
      _ ≤ _ := by gcongr
  have hC := hO.entry
  have h7 : 0 ≤ (1 + L.el j) / √L.uSize := by positivity
  have h8 : (O.C + 1) * (1 + L.bi + √(1 + L.el j) + (1 + L.el j) / √L.uSize) ≤
      Ce * (1 + L.bi + √(1 + L.el j) + (1 + L.el j) / √L.uSize) :=
    mul_le_mul_of_nonneg_right hCe (by positivity)
  refine le_trans ?_ h8
  rw [mul_add CD]
  nlinarith [mul_nonneg hC.le hs, mul_nonneg hC.le h7]

end AndersonEdge
