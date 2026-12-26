module

public import AndersonEdge.Discard.Late
public import AndersonEdge.Growth.Entries
public import AndersonEdge.Leg.LogY
public import AndersonEdge.Response.Rank

/-!
# The observed evolution, and the bounds of the sites

The record of §38.1 [sub:growth-1]: legs of the evolution, observation times on them, and the guards
up to an observation; and (38.1) [eq:L28] at every node of the intervals, for the pairs of sites on
which every jump is small.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-- The constants of the successful estimates of the evolution in §38.1 [sub:growth-1]: they do not
depend on the size, and the number of legs is fixed. -/
structure EvoPar where
  /-- The index of the last leg. -/
  H : ℕ
  /-- The low data of each leg. -/
  c : ℕ → LegLow
  /-- The ordinary stop of each leg. -/
  S : ℕ → LegStop
  /-- The high order of each leg. -/
  k : ℕ → ℕ
  /-- The constant of the high data of each leg. -/
  Ck : ℕ → ℝ
  /-- The mass constant. -/
  KV : ℝ
  /-- The bound of the low moments. -/
  KJ : ℝ
  /-- The order of the second moment. -/
  ν : ℕ
  /-- The constant of the entries along a leg, (34.1) [eq:L15]. -/
  Ce : ℝ
  /-- The constant of the kernel at an observation, (34.4) [eq:L17]. -/
  CG : ℝ
  /-- The constant of the entry scale at the start of a leg. -/
  Cb : ℝ
  /-- The constant in `p ≤ C_JT`. -/
  CJ : ℝ

/-- The ranges of the constants of the evolution. -/
structure EvoPar.Ok (Q : EvoPar) : Prop where
  /-- The low data and the stops are admissible. -/
  legs : ∀ h ≤ Q.H, (Q.c h).Ok ∧ (Q.S h).Ok (Q.c h).low
  /-- `K_V ≥ 1`, `K_J ≥ 1`, `ν ≥ 4`. -/
  source : 1 ≤ Q.KV ∧ 1 ≤ Q.KJ ∧ 4 ≤ Q.ν
  /-- The constants of the entries and of the kernel. -/
  entry : 0 ≤ Q.Ce ∧ 0 ≤ Q.CG ∧ 0 ≤ Q.Cb
  /-- `C_J ≥ 1`. -/
  volume : 1 ≤ Q.CJ

/-- An observed evolution on one grid, §38.1 [sub:growth-1]: a sequence of legs, and `K` intervals
between consecutive observations. The interval `k` lies on the leg `lg k`, from the node `a k` at
the elapsed time `o k` to the node `b k` at the elapsed time `o (k + 1)`. -/
structure Evo (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) where
  /-- The legs. -/
  L : ℕ → Leg l n Ωs
  /-- The elapsed time at the start of each leg. -/
  r₀ : ℕ → ℝ
  /-- The shift `X` between the elapsed time and the clock, (15.4) [eq:dictionary]. -/
  X : ℝ
  /-- The number of intervals. -/
  K : ℕ
  /-- The observation times. -/
  o : ℕ → ℝ
  /-- The leg of an interval. -/
  lg : ℕ → ℕ
  /-- The first node of an interval, relative to its leg. -/
  a : ℕ → ℕ
  /-- The last node of an interval, relative to its leg. -/
  b : ℕ → ℕ

namespace Evo

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  (V : Evo l n Ωs)

/-- The state at the start `s⁺` of the interval `k`. -/
def dp (ω : GridSpace (Site l) n Ωs) (k : ℕ) : RespData l := (V.L (V.lg k)).dat ω (V.a k)

/-- The state at the end `v⁻` of the interval `k`. -/
def dm (ω : GridSpace (Site l) n Ωs) (k : ℕ) : RespData l := (V.L (V.lg k)).dat ω (V.b k)

/-- The first node of the interval `k` on the grid; its past is the history at `s⁺`. -/
def node (k : ℕ) : ℕ := (V.L (V.lg k)).k₀ + V.a k

/-- The hypotheses on the evolution: the sizes and the start of every leg, `T = c_*u ≤ p ≤ C_JT`,
the order of the legs, the nodes of the observations, and times that at least double. -/
structure Ok (Q : EvoPar) (ε N0 AF Dt cst u : ℝ) : Prop where
  /-- The sizes of the leg of an interval. -/
  adm : ∀ k < V.K, (V.L (V.lg k)).Adm (Q.c (V.lg k)) ε N0 AF Dt ∧
    (V.L (V.lg k)).gp = (Q.S (V.lg k)).gp ∧ (V.L (V.lg k)).uSize = u ∧
    (V.L (V.lg k)).p = pVol l
  /-- The start of the leg of an interval, with the entry scale `C_b(1 + r)`. -/
  starts : ∀ k < V.K, (V.L (V.lg k)).Starts (Q.c (V.lg k)) (Q.k (V.lg k)) (Q.Ck (V.lg k)) ∧
    (V.L (V.lg k)).FromRest (V.r₀ (V.lg k)) V.X ∧
    (V.L (V.lg k)).bi ≤ Q.Cb * (1 + V.r₀ (V.lg k))
  /-- `T ≤ p ≤ C_JT`. -/
  volume : 0 < cst ∧ cst * u ≤ pVol l ∧ pVol l ≤ Q.CJ * (cst * u)
  /-- The nodes of the interval and their times. -/
  interval : ∀ k < V.K, V.lg k ≤ Q.H ∧ V.a k ≤ V.b k ∧ V.b k ≤ (V.L (V.lg k)).nT ∧
    (V.L (V.lg k)).t (V.a k) = V.o k + V.X ∧ (V.L (V.lg k)).t (V.b k) = V.o (k + 1) + V.X
  /-- The next interval continues on the same leg or starts the next leg at the last node. -/
  link : ∀ k, k + 1 < V.K → (V.lg (k + 1) = V.lg k ∧ V.a (k + 1) = V.b k) ∨
    (V.lg (k + 1) = V.lg k + 1 ∧ V.b k = (V.L (V.lg k)).nT ∧ V.a (k + 1) = 0 ∧
      (V.L (V.lg (k + 1))).k₀ = (V.L (V.lg k)).k₀ + (V.L (V.lg k)).nT ∧
      (V.L (V.lg (k + 1))).A ⊆ (V.L (V.lg k)).A)
  /-- The first interval starts the first leg. -/
  first : 0 < V.K ∧ V.lg 0 = 0 ∧ V.a 0 = 0
  /-- The times at least double, and they are at most `u`. -/
  times : (∀ k < V.K, 2 * V.o k ≤ V.o (k + 1)) ∧ ∀ k ≤ V.K, V.o k ≤ u

/-- The history at the start of the interval `k`: the start event of its leg, the guards at every
node of the leg up to `s⁺`, and (34.4) [eq:L17] at `s⁺`. -/
structure At (Q : EvoPar) (ω : GridSpace (Site l) n Ωs) (k : ℕ) : Prop where
  /-- The start event of the leg. -/
  start : ω ∈ (V.L (V.lg k)).A
  /-- The guards up to `s⁺`. -/
  guard : ∀ j ≤ V.a k, RankGuard (Q.c (V.lg k)) (Q.S (V.lg k)) Q.KV Q.KJ Q.Ce Q.ν (V.L (V.lg k)) ω j
  /-- (34.4) [eq:L17] at `s⁺`. -/
  kernel : KernelStart (V.dp ω k) Q.CG (V.o k) V.X

/-- The interval `k` is run on its guards: the history at `s⁺` and the guards up to `v⁻`. -/
structure Run (Q : EvoPar) (ω : GridSpace (Site l) n Ωs) (k : ℕ) : Prop extends V.At Q ω k where
  /-- The guards up to `v⁻`. -/
  upto : ∀ j ≤ V.b k, RankGuard (Q.c (V.lg k)) (Q.S (V.lg k)) Q.KV Q.KJ Q.Ce Q.ν (V.L (V.lg k)) ω j

/-- The jumps at two sites through the start of the interval `k`: bounded data at `s_w`, and changes
of `log y` and of the entry by at most one at every observation, §38.1 [sub:growth-1]. -/
structure SiteJumps (B₀ u : ℝ) (ω : GridSpace (Site l) n Ωs) (k : ℕ) (x z : Site l) : Prop where
  /-- `y ≍ 1` at `s_w`. -/
  logy : |Real.log ((V.dp ω 0).y x)| ≤ B₀ ∧ |Real.log ((V.dp ω 0).y z)| ≤ B₀
  /-- The entry at `s_w` is polynomial. -/
  entry : ‖(V.dp ω 0).G x z‖ ≤ u ^ B₀
  /-- The changes of `log y`. -/
  jump_y : ∀ i < k, |Real.log ((V.dp ω (i + 1)).y x) - Real.log ((V.dm ω i).y x)| ≤ 1 ∧
    |Real.log ((V.dp ω (i + 1)).y z) - Real.log ((V.dm ω i).y z)| ≤ 1
  /-- The changes of the entry. -/
  jump_G : ∀ i < k, ‖(V.dp ω (i + 1)).G x z - (V.dm ω i).G x z‖ ≤ 1

end Evo

/-- (38.1) [eq:L28] at two sites and one state `d` of the elapsed time `t`, with the increment of
the entry from the state `d₀` at `s_w`. -/
structure SiteBound {l : ℕ} [NeZero l] (Cs u t : ℝ) (d₀ d : RespData l) (x z : Site l) : Prop where
  /-- `|log y| ≤ C_*(1 + √v)` at both sites. -/
  logy : |Real.log (d.y x)| ≤ Cs * (1 + √t) ∧ |Real.log (d.y z)| ≤ Cs * (1 + √t)
  /-- `log(2 + |G_xz|) ≤ C_*(1 + log u + √v)`. -/
  entry : Real.log (2 + ‖d.G x z‖) ≤ Cs * (1 + Real.log u + √t)
  /-- The increment of the entry is at most `e^{C_*(1 + √v)}`. -/
  incr : ‖d.G x z - d₀.G x z‖ ≤ Real.exp (Cs * (1 + √t))

/-- The sums over the intervals in §38.1 [sub:growth-1]: for times that at least double and start
above one, `∑_{i≤k}(1 + √o_{i+1}) ≤ 8√o_{k+1}`, and the increments with the envelope add up without
a constant to the power of the number of intervals. -/
theorem geo_sums {o : ℕ → ℝ} {K : ℕ} (h0 : 1 ≤ o 0) (h : ∀ k < K, 2 * o k ≤ o (k + 1)) (C : ℝ)
    (hC : 0 ≤ C) : ∀ k < K, ∑ i ∈ Finset.range (k + 1), (1 + √(o (i + 1))) ≤ 8 * √(o (k + 1)) ∧
      ∑ i ∈ Finset.range (k + 1), Real.exp (C * (1 + √(o (i + 1)))) ≤
        Real.exp ((C + 2) * (1 + √(o (k + 1)))) := by
  have hpow : ∀ k ≤ K, (2 : ℝ) ^ k ≤ o k := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := h k hk
      rw [pow_succ]
      linarith
  have key : ∀ k < K, ∑ i ∈ Finset.range (k + 1), (1 + √(o (i + 1))) ≤ 8 * √(o (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 := hpow 1 hk
      have h2 : 1 ≤ √(o (0 + 1)) := Real.one_le_sqrt.2 (by norm_num at h1 ⊢; linarith)
      rw [Finset.sum_range_one]
      linarith
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := h (k + 1) hk
      have h3 := hpow (k + 1) hk.le
      have h4 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
      rw [Finset.sum_range_succ]
      have h5 : 1 ≤ √(o (k + 1)) := Real.one_le_sqrt.2 (by linarith)
      have h6 : 4 / 3 * √(o (k + 1)) ≤ √(o (k + 1 + 1)) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        linarith
      linarith
  intro k hk
  refine ⟨key k hk, ?_⟩
  have hmono : ∀ i ≤ k, o (i + 1) ≤ o (k + 1) := by
    intro i hi
    induction k, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      have h1 := ih (by omega)
      have h2 := h (m + 1) hk
      have h3 := hpow (m + 1) hk.le
      have h4 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
      linarith
  have h1 : ∀ i ∈ Finset.range (k + 1), Real.exp (C * (1 + √(o (i + 1)))) ≤
      Real.exp (C * (1 + √(o (k + 1)))) := fun i hi => by
    have h2 := Real.sqrt_le_sqrt (hmono i (by have := Finset.mem_range.1 hi; omega))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hC)
  have h2 : ((k + 1 : ℕ) : ℝ) ≤ Real.exp (2 * (1 + √(o (k + 1)))) := by
    have h3 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
    have h4 := hpow (k + 1) hk
    have h5 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have h6 : √(o (k + 1)) ≤ Real.exp (1 + √(o (k + 1))) := by
      have := Real.add_one_le_exp (1 + √(o (k + 1)))
      linarith
    calc ((k + 1 : ℕ) : ℝ) ≤ √(o (k + 1)) ^ 2 := by
          rw [Real.sq_sqrt (by linarith)]
          linarith
      _ ≤ Real.exp (1 + √(o (k + 1))) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h6 2
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, add_mul, add_comm (C * _), Real.exp_add]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-! ### Tools -/

section Tools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A bound for finitely many real numbers. -/
private theorem evolution_max (H : ℕ) (f : ℕ → ℝ) : ∃ M : ℝ, 0 < M ∧ ∀ h ≤ H, f h ≤ M := by
  induction H with
  | zero => exact ⟨max (f 0) 1, by positivity, fun h hh => by
      rw [Nat.le_zero.1 hh]; exact le_max_left _ _⟩
  | succ H ih =>
    obtain ⟨M, hM, h1⟩ := ih
    refine ⟨max M (f (H + 1)), lt_max_of_lt_left hM, fun h hh => ?_⟩
    rcases Nat.le_succ_iff.1 hh with h2 | rfl
    · exact (h1 h h2).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- A positive lower bound for finitely many positive numbers. -/
private theorem evolution_min (H : ℕ) (f : ℕ → ℝ) (hf : ∀ h ≤ H, 0 < f h) :
    ∃ m : ℝ, 0 < m ∧ ∀ h ≤ H, m ≤ f h := by
  obtain ⟨M, hM, h1⟩ := evolution_max H fun h => 1 / f h
  refine ⟨1 / M, one_div_pos.2 hM, fun h hh => ?_⟩
  rw [one_div_le hM (hf h hh)]
  exact h1 h hh

/-- The truncation level increases with the order. -/
private theorem evolution_cap (d m : ℕ) {N D D' : ℝ} (hN : 1 ≤ N) (h : D ≤ D') :
    truncCap d m N D ≤ truncCap d m N D' := by
  unfold truncCap
  have := mul_le_mul_of_nonneg_right h (Real.log_nonneg hN)
  exact Real.sqrt_le_sqrt (by linarith)

/-- The sizes of a leg weaken when `ε` grows, `N₀` decreases and the order decreases. -/
private theorem evolution_adm {c : LegLow} {ε ε' N0 N0' AF D D' : ℝ} {L : Leg l n Ωs}
    (h : L.Adm c ε N0 AF D) (hε : ε ≤ ε') (hN : N0' ≤ N0) (hD : D' ≤ D) :
    L.Adm c ε' N0' AF D' := by
  have hp : 0 ≤ L.p := by linarith [h.one_le_p]
  have hu : 0 ≤ L.uSize := (one_div_pos.2 h.grid.1).le
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.grid
  have hNg : 1 ≤ L.Ng := le_trans (one_le_pow₀ (by exact_mod_cast NeZero.one_le)) a5
  have hcap := evolution_cap (Fintype.card (Site l)) n hNg
    (max_le_max_right (AF + 4) (show D' + 2 ≤ D + 2 by linarith))
  exact { h with
    grid := ⟨a1, a2, a3, hN.trans a4, a5, a6, a7, hcap.trans a8, a9⟩
    p_small := h.p_small.trans (mul_le_mul_of_nonneg_right hε hu)
    log_small := h.log_small.trans (mul_le_mul_of_nonneg_right hε hp)
    bi_small := ⟨h.bi_small.1, h.bi_small.2.trans (mul_le_mul_of_nonneg_right hε hp)⟩
    bs_small := ⟨h.bs_small.1, h.bs_small.2.trans (mul_le_mul_of_nonneg_right hε hp)⟩
    ei_small := ⟨h.ei_small.1, h.ei_small.2.trans hε⟩ }

/-- `Im ν > 0` at a node at which the guards hold. -/
private theorem evolution_pos {c : LegLow} {S : LegStop} {KV KJ Ce ε N0 AF Dt : ℝ} {ν : ℕ}
    {L : Leg l n Ωs} (hL : L.Adm c ε N0 AF Dt) {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (h : RankGuard c S KV KJ Ce ν L ω j) (x : Site l) : 0 < (L.dat ω j).y x :=
  (commOps_root (hL.base.2 ω) hL.grid.1 h.node.guard.1).2.2.2.2.1.2.2 x

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Times increase with the nodes of a leg. -/
private theorem evolution_mono (L : Leg l n Ωs) {i j : ℕ} (h : i ≤ j) : L.t i ≤ L.t j :=
  L.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (Nat.add_le_add_left h _)))

/-- `√(1 + e) ≤ 1 + √e`. -/
private theorem evolution_sqrt {e : ℝ} (he : 0 ≤ e) : √(1 + e) ≤ 1 + √e := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt he, Real.sqrt_nonneg e]

/-- `log y` on one leg from its first node, for all legs of the evolution with the same constants,
§38.1 [sub:growth-1]. -/
private theorem evolution_leg_logy (Q : EvoPar) (hQ : Q.Ok) (A : ℝ) (hA : 0 < A) :
    ∃ C' ε : ℝ, 0 < C' ∧ 0 < ε ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ h ≤ Q.H,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (r X : ℝ),
        L.Adm (Q.c h) ε N0 AF A → L.gp = (Q.S h).gp → L.Starts (Q.c h) (Q.k h) (Q.Ck h) →
        L.FromRest r X →
      gridMeasure P (L.A ∩ {ω | ∃ j ≤ L.nT,
          (∀ i ≤ j, RankGuard (Q.c h) (Q.S h) Q.KV Q.KJ Q.Ce Q.ν L ω i) ∧
          ∃ x, C' * (1 + √(L.el j)) <
            |Real.log ((L.dat ω j).y x) - Real.log ((L.dat ω 0).y x)|}) ≤
        ENNReal.ofReal (Real.exp (-(A * L.p))) * gridMeasure P L.A := by
  choose! CD hCD H using fun h hh => leg_logy_labels (Q.c h) (hQ.legs h hh).1 (Q.S h).gp
    (hQ.legs h hh).2.guard (Q.S h).η₀ A hA
  unfold LegFails at H
  choose! ε hε AF0 H using H
  obtain ⟨CM, hCM, hCM'⟩ := evolution_max Q.H CD
  obtain ⟨εm, hεm, hεm'⟩ := evolution_min Q.H ε hε
  obtain ⟨AM, -, hAM⟩ := evolution_max Q.H AF0
  refine ⟨3 * CM, min εm 1, by positivity, lt_min hεm one_pos, AM, fun AF hAF => ?_⟩
  choose! N0 H using fun h hh => H h hh AF ((hAM h hh).trans hAF)
  obtain ⟨NM, -, hNM⟩ := evolution_max Q.H N0
  refine ⟨NM, ?_⟩
  intro h hh l _ n Ωs _ P _ L r X hL hgp hs hF
  obtain ⟨t1, t2, t3, t4⟩ := L.tau_stop (Q.S h) hL
  have hrun : LegRun (Q.c h) (Q.S h).gp (Q.S h).η₀ (ε h) (N0 h) AF A L
      (L.tau (Q.c h) (Q.S h)) :=
    ⟨evolution_adm hL ((min_le_left _ _).trans (hεm' h hh)) (hNM h hh) le_rfl,
      ((starts_low L).1 hs).2.1, hgp, t1, t2,
      fun ω j hj => ⟨(t3 ω j hj).alive, (t3 ω j hj).guard⟩, fun ω j hj => (t3 ω j hj).pair,
      starts_cmp L hF _ _⟩
  refine (measure_mono ?_).trans (H h hh l n Ωs P L _ hrun trivial)
  rintro ω ⟨hω, j, hj, hg, x, hx⟩
  have hjτ : j ≤ L.tau (Q.c h) (Q.S h) ω := by
    by_contra hlt
    have h1 := t4 ω (hg _ (not_le.1 hlt).le).node
    omega
  refine ⟨hω, hF.sure ▸ Set.mem_univ _, j, hjτ, (hg j le_rfl).node.alive, 0, Nat.zero_le _, x, ?_⟩
  rw [hF.lab]
  refine lt_of_le_of_lt ?_ hx
  obtain ⟨-, -, hsz⟩ := L.sizes (lt_min hεm one_pos) hL
  obtain ⟨e1, -, e3, -, -⟩ := hsz j j le_rfl hj
  have hu : 1 ≤ L.uSize := by
    unfold Leg.uSize
    rw [le_div_iff₀ hL.grid.1, one_mul]
    exact hL.grid.2.1
  have hpu : L.p ≤ L.uSize := by
    have := hL.p_small.trans (mul_le_mul_of_nonneg_right (min_le_right εm 1) (by linarith))
    linarith
  rw [show L.t j - L.t 0 = L.el j from (Leg.el.eq_1 L j).symm]
  have hp0 : 0 ≤ L.p := by linarith [hL.one_le_p]
  have q1 : √((1 + L.el j) * L.p / L.uSize) ≤ 1 + √(L.el j) := by
    refine (Real.sqrt_le_sqrt ?_).trans (evolution_sqrt e1)
    rw [div_le_iff₀ (by linarith)]
    gcongr
  have q2 : (1 + L.el j) / √L.uSize ≤ 2 * (1 + √(L.el j)) := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith))]
    have w1 : √(L.el j) ≤ √L.uSize := Real.sqrt_le_sqrt (e3.trans hpu)
    have w2 : 1 ≤ √L.uSize := Real.one_le_sqrt.2 hu
    nlinarith [Real.sq_sqrt e1, Real.sqrt_nonneg (L.el j)]
  calc CD h * (√((1 + L.el j) * L.p / L.uSize) + (1 + L.el j) / √L.uSize)
      ≤ CM * (√((1 + L.el j) * L.p / L.uSize) + (1 + L.el j) / √L.uSize) :=
        mul_le_mul_of_nonneg_right (hCM' h hh) (by positivity)
    _ ≤ CM * (1 + √(L.el j) + 2 * (1 + √(L.el j))) :=
        mul_le_mul_of_nonneg_left (add_le_add q1 q2) hCM.le
    _ = _ := by ring

/-- The increments of the entries at two sites on one leg from its first node, against an envelope
of `log y` at these two sites in the elapsed time `r + el`, for all legs of the evolution with the
same constants, §38.1 [sub:growth-1]. -/
private theorem evolution_leg_entry (Q : EvoPar) (hQ : Q.Ok) (A : ℝ) (hA : 0 < A) :
    ∃ C' ε : ℝ, 0 < C' ∧ 0 < ε ∧ ∀ Dt : ℝ, ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ h ≤ Q.H,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs) (r Cs : ℝ),
        L.Adm (Q.c h) ε N0 AF Dt → L.gp = (Q.S h).gp → L.p = pVol l → 0 ≤ Cs →
      gridMeasure P (L.A ∩ {ω | ∃ j ≤ L.nT,
          (∀ i ≤ j, RankGuard (Q.c h) (Q.S h) Q.KV Q.KJ Q.Ce Q.ν L ω i) ∧ ∃ x z,
          (∀ i ≤ j, |Real.log ((L.dat ω i).y x)| ≤ Cs * (1 + √(r + L.el i)) ∧
            |Real.log ((L.dat ω i).y z)| ≤ Cs * (1 + √(r + L.el i))) ∧
          C' * Real.exp (Cs * (1 + √(r + (L.el j + 1)))) * √(2 + L.el j) <
            ‖(L.dat ω j).G x z - (L.dat ω 0).G x z‖}) ≤
        ENNReal.ofReal (Real.exp (-(A * L.uSize))) * gridMeasure P L.A := by
  choose! C ε hC hε H using fun h hh => entry_leg Q.KV
    (max Q.KJ (4 / (Q.S h).δ ^ (4 * (Q.S h).k))) (2 * (Q.S h).k)
    (by have := (hQ.legs h hh).2.order.1; omega) (Q.S h) (Q.c h).low (hQ.legs h hh).2 A hA
  obtain ⟨CM, hCM, hCM'⟩ := evolution_max Q.H C
  obtain ⟨εm, hεm, hεm'⟩ := evolution_min Q.H ε hε
  refine ⟨CM, εm, hCM, hεm, fun Dt => ?_⟩
  choose! AF0 H using fun h hh => H h hh (Q.c h) Dt
  obtain ⟨AM, -, hAM⟩ := evolution_max Q.H AF0
  refine ⟨AM, fun AF hAF => ?_⟩
  choose! N0 H using fun h hh => H h hh AF ((hAM h hh).trans hAF)
  obtain ⟨NM, -, hNM⟩ := evolution_max Q.H N0
  refine ⟨NM, ?_⟩
  intro h hh l _ n Ωs _ P _ L r Cs hL hgp hp hCs
  obtain ⟨τ, hτ, hτ2⟩ := guard_stop (KV := Q.KV) (KJ := Q.KJ) (Ce := Q.Ce) (ν := Q.ν) L hL
    (hQ.legs h hh).2 hgp
  refine (measure_mono ?_).trans (H h hh l n Ωs P L τ
    (evolution_adm hL (hεm' h hh) (hNM h hh) le_rfl) hp hτ
    (fun v => Real.exp (Cs * (1 + √(r + v)))) (fun a b hab => ?_)
    fun v => Real.one_le_exp (by positivity))
  · rintro ω ⟨hω, j, hj, hg, x, z, hy, hbad⟩
    obtain ⟨h1, h2⟩ := hτ2 ω j hj hg
    have q : ∀ i < j, ∀ w, |Real.log ((L.dat ω i).y w)| ≤ Cs * (1 + √(r + L.el i)) →
        (L.dat ω i).y w ≤ Real.exp (Cs * (1 + √(r + L.el i))) := fun i hi w hw =>
      (Real.log_le_iff_le_exp (evolution_pos hL (hg i hi.le) w)).1 ((le_abs_self _).trans hw)
    refine ⟨hω, j, h1, h2, x, z,
      fun i hi => ⟨q i hi x (hy i hi.le).1, q i hi z (hy i hi.le).2⟩, lt_of_le_of_lt ?_ hbad⟩
    have := hCM' h hh
    gcongr
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.sqrt_le_sqrt (by linarith))) hCs)

/-- The law of the grid is a probability measure. -/
private theorem evolution_prob (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] :
    IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  unfold gridMeasure
  infer_instance

/-- The union over the legs of an evolution: `2(H + 1)` events of probability at most
`e^{−(A+1)p}`, with `2(H + 1) ≤ p` and `T ≤ p`. -/
private theorem evolution_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set Ω}
    {E F : ℕ → Set Ω} {s : Finset ℕ} {H : ℕ} {A T p : ℝ} (hA : 0 < A)
    (hs : s ⊆ Finset.range (H + 1)) (hS : S ⊆ ⋃ h ∈ s, (E h ∪ F h))
    (hE : ∀ h ∈ s, μ (E h) ≤ ENNReal.ofReal (Real.exp (-((A + 1) * p))))
    (hF : ∀ h ∈ s, μ (F h) ≤ ENNReal.ofReal (Real.exp (-((A + 1) * p))))
    (hp : 2 * ((H : ℝ) + 1) ≤ p) (hT : T ≤ p) : μ S ≤ ENNReal.ofReal (Real.exp (-(A * T))) := by
  have h1 : ∀ h ∈ s, μ (E h ∪ F h) ≤ ENNReal.ofReal (2 * Real.exp (-((A + 1) * p))) :=
    fun h hh => by
      rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      exact (measure_union_le _ _).trans (add_le_add (hE h hh) (hF h hh))
  refine (measure_mono hS).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum h1).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : (s.card : ℝ) ≤ (H : ℝ) + 1 := by
    have := Finset.card_le_card hs
    rw [Finset.card_range] at this
    exact_mod_cast this
  have h2 : (s.card : ℝ) * 2 ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  calc (s.card : ℝ) * (2 * Real.exp (-((A + 1) * p)))
      = (s.card : ℝ) * 2 * Real.exp (-((A + 1) * p)) := by ring
    _ ≤ Real.exp p * Real.exp (-((A + 1) * p)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (-(A * p)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hT hA.le))

/-! ### The intervals of an evolution -/

/-- What the sums over the intervals use of the hypotheses on an evolution: the size, the times and
the elapsed time at the nodes of an interval. -/
private theorem evolution_facts {Q : EvoPar} {V : Evo l n Ωs} {ε N0 AF D cst u : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / (2 * Q.H + 3)) (h : V.Ok Q ε N0 AF D cst u)
    (h60 : 60 * Real.log u ≤ V.o 0) :
    1 ≤ u ∧ 1 ≤ V.o 0 ∧ 2 * ((Q.H : ℝ) + 1) ≤ pVol l ∧ pVol l ≤ u := by
  obtain ⟨hadm, -, huS, hp⟩ := h.adm 0 h.first.1
  obtain ⟨h1, -, -⟩ := (V.L (V.lg 0)).sizes hε hadm
  have hH : (0 : ℝ) ≤ Q.H := Nat.cast_nonneg _
  have h2 : 2 * (Q.H : ℝ) + 3 ≤ 1 / ε := by
    rw [le_one_div (by positivity) hε]; exact hε1
  have h3 : ε ≤ 1 := hε1.trans (by rw [div_le_one (by positivity)]; linarith)
  rw [huS] at h1
  have hu : 3 ≤ u := by linarith
  have hl : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h4 := hadm.log_small
  have h5 := hadm.p_small
  rw [huS, hp] at h4 h5
  have h6 : 1 / ε ≤ pVol l := by
    rw [div_le_iff₀ hε, mul_comm]; linarith
  refine ⟨by linarith, by linarith, by linarith, h5.trans ?_⟩
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ u)
  linarith

/-- The elapsed time at a node of a leg of the evolution. -/
private theorem evolution_elapsed {Q : EvoPar} {V : Evo l n Ωs} {ε N0 AF D cst u : ℝ}
    (h : V.Ok Q ε N0 AF D cst u) (hu : 1 ≤ u) {k : ℕ} (hk : k < V.K) :
    0 ≤ V.r₀ (V.lg k) ∧ (∀ j, V.r₀ (V.lg k) + (V.L (V.lg k)).el j = (V.L (V.lg k)).t j - V.X) ∧
      ∀ j, 0 ≤ (V.L (V.lg k)).el j := by
  obtain ⟨-, hF, -⟩ := h.starts k hk
  have h1 := hF.late
  rw [(h.adm k hk).2.2.1] at h1
  refine ⟨by linarith [Real.log_nonneg hu], fun j => ?_, fun j => ?_⟩
  · rw [Leg.el, hF.clock.2]; ring
  · rw [Leg.el]; linarith [evolution_mono (V.L (V.lg k)) (Nat.zero_le j)]

/-- The intervals up to `k` on the leg of `k` cover the nodes of this leg up to the last node of
`k`. -/
private theorem evolution_cover {Q : EvoPar} {V : Evo l n Ωs} {ε N0 AF D cst u : ℝ}
    (h : V.Ok Q ε N0 AF D cst u) : ∀ k < V.K, ∀ j ≤ V.b k,
      ∃ i ≤ k, V.lg i = V.lg k ∧ V.a i ≤ j ∧ j ≤ V.b i := by
  intro k
  induction k with
  | zero => exact fun _ j hj => ⟨0, le_rfl, rfl, by rw [h.first.2.2]; omega, hj⟩
  | succ k ih =>
    intro hk j hj
    rcases h.link k hk with ⟨h1, h2⟩ | ⟨-, -, h3, -⟩
    · rcases Nat.lt_or_ge j (V.b k) with h4 | h4
      · obtain ⟨i, i1, i2, i3⟩ := ih (by omega) j h4.le
        exact ⟨i, by omega, i2.trans h1.symm, i3⟩
      · exact ⟨k + 1, le_rfl, rfl, by omega, hj⟩
    · exact ⟨k + 1, le_rfl, rfl, by omega, hj⟩

/-- The changes on the intervals and at the observations add up. -/
private theorem evolution_telescope {E : Type*} [SeminormedAddCommGroup E] (f g : ℕ → E) (e : E)
    (k : ℕ) : ‖e - f 0‖ ≤
      (∑ i ∈ Finset.range k, (‖g i - f i‖ + ‖f (i + 1) - g i‖)) + ‖e - f k‖ := by
  have h : ‖f k - f 0‖ ≤ ∑ i ∈ Finset.range k, (‖g i - f i‖ + ‖f (i + 1) - g i‖) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h1 : f (k + 1) - f 0 = (f k - f 0) + ((g k - f k) + (f (k + 1) - g k)) := by abel
      rw [h1]
      exact (norm_add_le _ _).trans (add_le_add ih (norm_add_le _ _))
  have h1 : e - f 0 = (f k - f 0) + (e - f k) := by abel
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add h le_rfl)

/-- The step over the legs and the observations at one site, §38.1 [sub:growth-1]: with the bounds
of `log y` on every leg, small jumps at one site give `|log y| ≤ (B₀ + 18C' + 8)(1 + √v)`. -/
private theorem evolution_path_logy {Q : EvoPar} {V : Evo l n Ωs} {ε N0 AF D cst u C' B₀ : ℝ}
    (h : V.Ok Q ε N0 AF D cst u) (hu : 1 ≤ u) (ho : 1 ≤ V.o 0) (hC : 0 < C') (hB : 0 ≤ B₀)
    {ω : GridSpace (Site l) n Ωs} {k : ℕ} (hk : k < V.K) (hR : ∀ i ≤ k, V.Run Q ω i)
    (hleg : ∀ i ≤ k, ∀ j ≤ V.b i, ∀ x, |Real.log (((V.L (V.lg i)).dat ω j).y x) -
      Real.log (((V.L (V.lg i)).dat ω 0).y x)| ≤ C' * (1 + √((V.L (V.lg i)).el j)))
    {x : Site l} (hx : |Real.log ((V.dp ω 0).y x)| ≤ B₀)
    (hj : ∀ i < k, |Real.log ((V.dp ω (i + 1)).y x) - Real.log ((V.dm ω i).y x)| ≤ 1)
    {j : ℕ} (hj1 : V.a k ≤ j) (hj2 : j ≤ V.b k) :
    |Real.log (((V.L (V.lg k)).dat ω j).y x)| ≤
      (B₀ + 18 * C' + 8) * (1 + √((V.L (V.lg k)).t j - V.X)) := by
  have hint : ∀ i ≤ k, ∀ m, V.a i ≤ m → m ≤ V.b i →
      |Real.log (((V.L (V.lg i)).dat ω m).y x) - Real.log ((V.dp ω i).y x)| ≤
        2 * C' * (1 + √((V.L (V.lg i)).t m - V.X)) := by
    intro i hi m hm1 hm2
    obtain ⟨hr, he, he0⟩ := evolution_elapsed h hu (hi.trans_lt hk)
    have h1 := hleg i hi m hm2 x
    have h2 := hleg i hi (V.a i) (hm1.trans hm2) x
    have h3 : √((V.L (V.lg i)).el m) ≤ √((V.L (V.lg i)).t m - V.X) :=
      Real.sqrt_le_sqrt (by linarith [he m])
    have h4 : √((V.L (V.lg i)).el (V.a i)) ≤ √((V.L (V.lg i)).t m - V.X) :=
      Real.sqrt_le_sqrt (by
        linarith [he (V.a i), evolution_mono (V.L (V.lg i)) hm1])
    have h5 := mul_le_mul_of_nonneg_left h3 hC.le
    have h6 := mul_le_mul_of_nonneg_left h4 hC.le
    rw [abs_le] at h1 h2 ⊢
    unfold Evo.dp
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsum : ∑ i ∈ Finset.range k, (1 + √(V.o (i + 1))) ≤ 8 * √(V.o k) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [Finset.sum_range_zero]; positivity
    · have := (geo_sums ho h.times.1 0 le_rfl (k - 1) (by omega)).1
      rwa [Nat.sub_add_cancel hk0] at this
  have htel := evolution_telescope (fun i => Real.log ((V.dp ω i).y x))
    (fun i => Real.log ((V.dm ω i).y x)) (Real.log (((V.L (V.lg k)).dat ω j).y x)) k
  simp only [Real.norm_eq_abs] at htel
  have hS : ∑ i ∈ Finset.range k, (|Real.log ((V.dm ω i).y x) - Real.log ((V.dp ω i).y x)| +
      |Real.log ((V.dp ω (i + 1)).y x) - Real.log ((V.dm ω i).y x)|) ≤
        (2 * C' + 1) * (8 * √(V.o k)) := by
    refine le_trans (Finset.sum_le_sum fun i hi => ?_)
      (le_trans (Finset.mul_sum _ _ _).ge (mul_le_mul_of_nonneg_left hsum (by positivity)))
    have hik := Finset.mem_range.1 hi
    obtain ⟨-, i1, -, -, i2⟩ := h.interval i (by omega)
    have h1 := hint i hik.le (V.b i) i1 le_rfl
    rw [i2, add_sub_cancel_right] at h1
    have h2 := hj i hik
    unfold Evo.dm at h2 ⊢
    linarith [Real.sqrt_nonneg (V.o (i + 1))]
  obtain ⟨-, -, -, k1, -⟩ := h.interval k hk
  have h1 := hint k le_rfl j hj1 hj2
  have h2 : √(V.o k) ≤ √((V.L (V.lg k)).t j - V.X) :=
    Real.sqrt_le_sqrt (by linarith [evolution_mono (V.L (V.lg k)) hj1])
  have h3 : |Real.log (((V.L (V.lg k)).dat ω j).y x)| ≤ |Real.log ((V.dp ω 0).y x)| +
      |Real.log (((V.L (V.lg k)).dat ω j).y x) - Real.log ((V.dp ω 0).y x)| := by
    have := abs_add_le (Real.log ((V.dp ω 0).y x))
      (Real.log (((V.L (V.lg k)).dat ω j).y x) - Real.log ((V.dp ω 0).y x))
    rwa [add_sub_cancel] at this
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2 * C' + 1) * 8)
  have h5 := mul_nonneg hB (Real.sqrt_nonneg ((V.L (V.lg k)).t j - V.X))
  linarith

/-- The constant of the increments of the entries on an interval. -/
private theorem evolution_const {C C₁ e el : ℝ} (hC : 0 < C) (hC₁ : 0 ≤ C₁) (h0 : 0 ≤ el)
    (he : el ≤ e) : C * Real.exp (C₁ * (1 + √(e + 1))) * √(2 + el) ≤
      Real.exp ((2 * C₁ + 1 + C) * (1 + √e)) := by
  have hs := Real.sqrt_nonneg e
  have h1 : √(e + 1) ≤ 1 + √e := by rw [add_comm]; exact evolution_sqrt (h0.trans he)
  have h2 : √(2 + el) ≤ 2 + √e := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt (h0.trans he)]
  have h3 : √(2 + el) ≤ Real.exp (1 + √e) :=
    h2.trans (by linarith [Real.add_one_le_exp (1 + √e)])
  have h4 : C ≤ Real.exp (C * (1 + √e)) := by
    have h5 := Real.add_one_le_exp (C * (1 + √e))
    have h6 := mul_nonneg hC.le hs
    linarith
  have h5 : Real.exp (C₁ * (1 + √(e + 1))) ≤ Real.exp (2 * C₁ * (1 + √e)) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h1 hC₁, mul_nonneg hC₁ hs])
  calc _ ≤ Real.exp (C * (1 + √e)) * Real.exp (2 * C₁ * (1 + √e)) * Real.exp (1 + √e) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-- The step over the legs and the observations for the increment of one entry, §38.1
[sub:growth-1]: no constant is raised to the power of the number of intervals. -/
private theorem evolution_path_entry {Q : EvoPar} {V : Evo l n Ωs} {ε N0 AF D cst u C' : ℝ}
    (h : V.Ok Q ε N0 AF D cst u) (ho : 1 ≤ V.o 0) (hC : 0 < C')
    {ω : GridSpace (Site l) n Ωs} {k : ℕ} (hk : k < V.K) {x z : Site l}
    (hleg : ∀ i ≤ k, ∀ j ≤ V.b i, ‖((V.L (V.lg i)).dat ω j).G x z -
      ((V.L (V.lg i)).dat ω 0).G x z‖ ≤ Real.exp (C' * (1 + √((V.L (V.lg i)).t j - V.X))))
    (hj : ∀ i < k, ‖(V.dp ω (i + 1)).G x z - (V.dm ω i).G x z‖ ≤ 1)
    {j : ℕ} (hj1 : V.a k ≤ j) (hj2 : j ≤ V.b k) :
    ‖((V.L (V.lg k)).dat ω j).G x z - (V.dp ω 0).G x z‖ ≤
      Real.exp ((C' + 5) * (1 + √((V.L (V.lg k)).t j - V.X))) := by
  have two : ∀ e : ℝ, 2 * Real.exp (C' * (1 + √e)) ≤ Real.exp ((C' + 1) * (1 + √e)) := fun e => by
    have h1 : 2 ≤ Real.exp (1 + √e) := by
      linarith [Real.add_one_le_exp (1 + √e), Real.sqrt_nonneg e]
    rw [add_mul, one_mul, add_comm (C' * _), Real.exp_add]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hint : ∀ i ≤ k, ∀ m, V.a i ≤ m → m ≤ V.b i →
      ‖((V.L (V.lg i)).dat ω m).G x z - (V.dp ω i).G x z‖ ≤
        Real.exp ((C' + 1) * (1 + √((V.L (V.lg i)).t m - V.X))) := by
    intro i hi m hm1 hm2
    refine le_trans ?_ (two _)
    have h1 := hleg i hi m hm2
    have h2 := hleg i hi (V.a i) (hm1.trans hm2)
    have h3 : √((V.L (V.lg i)).t (V.a i) - V.X) ≤ √((V.L (V.lg i)).t m - V.X) :=
      Real.sqrt_le_sqrt (by linarith [evolution_mono (V.L (V.lg i)) hm1])
    have h4 : Real.exp (C' * (1 + √((V.L (V.lg i)).t (V.a i) - V.X))) ≤
        Real.exp (C' * (1 + √((V.L (V.lg i)).t m - V.X))) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hC.le)
    have h5 := norm_sub_le_norm_sub_add_norm_sub (((V.L (V.lg i)).dat ω m).G x z)
      (((V.L (V.lg i)).dat ω 0).G x z) (((V.L (V.lg i)).dat ω (V.a i)).G x z)
    rw [norm_sub_rev (((V.L (V.lg i)).dat ω 0).G x z)] at h5
    unfold Evo.dp
    linarith
  have hsum : ∑ i ∈ Finset.range k, Real.exp ((C' + 1) * (1 + √(V.o (i + 1)))) ≤
      Real.exp ((C' + 1 + 2) * (1 + √(V.o k))) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [Finset.sum_range_zero]; positivity
    · have := (geo_sums ho h.times.1 (C' + 1) (by positivity) (k - 1) (by omega)).2
      rwa [Nat.sub_add_cancel hk0] at this
  have htel := evolution_telescope (fun i => (V.dp ω i).G x z) (fun i => (V.dm ω i).G x z)
    (((V.L (V.lg k)).dat ω j).G x z) k
  have hS : ∑ i ∈ Finset.range k, (‖(V.dm ω i).G x z - (V.dp ω i).G x z‖ +
      ‖(V.dp ω (i + 1)).G x z - (V.dm ω i).G x z‖) ≤
        2 * Real.exp ((C' + 1 + 2) * (1 + √(V.o k))) := by
    refine le_trans (Finset.sum_le_sum fun i hi => ?_)
      (le_trans (Finset.mul_sum _ _ _).ge (mul_le_mul_of_nonneg_left hsum (by norm_num)))
    have hik := Finset.mem_range.1 hi
    obtain ⟨-, i1, -, -, i2⟩ := h.interval i (by omega)
    have h1 := hint i hik.le (V.b i) i1 le_rfl
    rw [i2, add_sub_cancel_right] at h1
    have h2 := hj i hik
    have h3 : 1 ≤ Real.exp ((C' + 1) * (1 + √(V.o (i + 1)))) := Real.one_le_exp (by positivity)
    unfold Evo.dm at h2 ⊢
    linarith
  obtain ⟨-, -, -, k1, -⟩ := h.interval k hk
  have h1 := hint k le_rfl j hj1 hj2
  obtain ⟨s, hs⟩ : ∃ s, s = √((V.L (V.lg k)).t j - V.X) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have h2 : √(V.o k) ≤ s :=
    hs ▸ Real.sqrt_le_sqrt (by linarith [evolution_mono (V.L (V.lg k)) hj1])
  rw [← hs] at h1 ⊢
  have h3 : Real.exp ((C' + 1 + 2) * (1 + √(V.o k))) ≤ Real.exp ((C' + 3) * (1 + s)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h4 : Real.exp ((C' + 1) * (1 + s)) ≤ Real.exp ((C' + 3) * (1 + s)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h5 : 3 ≤ Real.exp (2 * (1 + s)) := by linarith [Real.add_one_le_exp (2 * (1 + s))]
  calc _ ≤ 3 * Real.exp ((C' + 3) * (1 + s)) := by linarith
    _ ≤ Real.exp (2 * (1 + s)) * Real.exp ((C' + 3) * (1 + s)) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- (38.1) [eq:L28] for the entry from the increment and the polynomial bound at `s_w`. -/
private theorem evolution_entry_log {C B₀ u s : ℝ} {a b : ℂ} (hC : 0 ≤ C) (hB : 0 ≤ B₀)
    (hu : 1 ≤ u) (hs : 0 ≤ s) (h0 : ‖b‖ ≤ u ^ B₀) (h : ‖a - b‖ ≤ Real.exp (C * (1 + s))) :
    Real.log (2 + ‖a‖) ≤ (C + B₀ + 2) * (1 + Real.log u + s) := by
  have hl := Real.log_nonneg hu
  have hp : u ^ B₀ = Real.exp (B₀ * Real.log u) := by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  have h1 : 1 ≤ Real.exp (B₀ * Real.log u) := Real.one_le_exp (by positivity)
  have h2 : 1 ≤ Real.exp (C * (1 + s)) := Real.one_le_exp (by positivity)
  have h3 : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    have := norm_add_le (a - b) b
    rwa [sub_add_cancel] at this
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    linarith
  rw [hp] at h0
  rw [Real.log_le_iff_le_exp (by positivity)]
  calc 2 + ‖a‖ ≤ 4 * (Real.exp (C * (1 + s)) * Real.exp (B₀ * Real.log u)) := by nlinarith
    _ ≤ Real.exp 2 * (Real.exp (C * (1 + s)) * Real.exp (B₀ * Real.log u)) := by gcongr
    _ = Real.exp (2 + (C * (1 + s) + B₀ * Real.log u)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hC hl, mul_nonneg hB hs])

end Tools

/-! ### The bounds of the sites -/

/-- **(38.1) [eq:L28]** of Lemma 26 [lem:volume]: on the guards, at every node of every interval,
both sides of every observation included, and for all pairs of sites with small jumps, both bounds
and the bound of the increment hold except with probability `e^{−AT}`. The constant `C_*` depends on
the constants of the evolution and on `A`. -/
theorem evo_entries (Q : EvoPar) (hQ : Q.Ok) (A B₀ : ℝ) (hA : 0 < A) (hB : 0 ≤ B₀) :
    ∃ Cs ε : ℝ, 0 < Cs ∧ 0 < ε ∧ ∀ Dt : ℝ, A + 2 ≤ Dt → ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (V : Evo l n Ωs) (cst u : ℝ),
        V.Ok Q ε N0 AF Dt cst u → 60 * Real.log u ≤ V.o 0 →
      gridMeasure P ((V.L 0).A ∩ {ω | ∃ k < V.K, (∀ i ≤ k, V.Run Q ω i) ∧
          ∃ x z, V.SiteJumps B₀ u ω k x z ∧ ∃ j, V.a k ≤ j ∧ j ≤ V.b k ∧
            ¬ SiteBound Cs u ((V.L (V.lg k)).t j - V.X) (V.dp ω 0) ((V.L (V.lg k)).dat ω j) x z}) ≤
        ENNReal.ofReal (Real.exp (-(A * (cst * u)))) := by
  obtain ⟨C', ε₁, hC', hε₁, AF1, H1⟩ := evolution_leg_logy Q hQ (A + 1) (by linarith)
  obtain ⟨C, ε₂, hC, hε₂, H2⟩ := evolution_leg_entry Q hQ (A + 1) (by linarith)
  have hH : (0 : ℝ) < 1 / (2 * Q.H + 3) := by positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = B₀ + 18 * C' + 8 := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 2 * C₁ + 1 + C := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := by rw [hC₂]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min ε₁ ε₂) (1 / (2 * Q.H + 3)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min (lt_min hε₁ hε₂) hH
  have hεa : ε ≤ ε₁ := hε ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hεb : ε ≤ ε₂ := hε ▸ (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨C₂ + 5 + B₀ + 2, ε, by positivity, hε0, fun Dt hDt => ?_⟩
  obtain ⟨AF2, H2⟩ := H2 Dt
  refine ⟨max AF1 AF2, fun AF hAF => ?_⟩
  obtain ⟨N1, H1⟩ := H1 AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, H2⟩ := H2 AF ((le_max_right _ _).trans hAF)
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ V cst u hV h60
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := evolution_prob P
  obtain ⟨hu, ho, hpH, hpu⟩ := evolution_facts hε0 (hε ▸ min_le_right _ _) hV h60
  refine evolution_union (E := fun h => (V.L h).A ∩ {ω | ∃ j ≤ (V.L h).nT,
      (∀ i ≤ j, RankGuard (Q.c h) (Q.S h) Q.KV Q.KJ Q.Ce Q.ν (V.L h) ω i) ∧
      ∃ x, C' * (1 + √((V.L h).el j)) <
        |Real.log (((V.L h).dat ω j).y x) - Real.log (((V.L h).dat ω 0).y x)|})
    (F := fun h => (V.L h).A ∩ {ω | ∃ j ≤ (V.L h).nT,
      (∀ i ≤ j, RankGuard (Q.c h) (Q.S h) Q.KV Q.KJ Q.Ce Q.ν (V.L h) ω i) ∧ ∃ x z,
      (∀ i ≤ j, |Real.log (((V.L h).dat ω i).y x)| ≤ C₁ * (1 + √(V.r₀ h + (V.L h).el i)) ∧
        |Real.log (((V.L h).dat ω i).y z)| ≤ C₁ * (1 + √(V.r₀ h + (V.L h).el i))) ∧
      C * Real.exp (C₁ * (1 + √(V.r₀ h + ((V.L h).el j + 1)))) * √(2 + (V.L h).el j) <
        ‖((V.L h).dat ω j).G x z - ((V.L h).dat ω 0).G x z‖})
    (s := (Finset.range V.K).image V.lg) (H := Q.H) (p := pVol l) hA
    (fun h hh => ?_) ?_ (fun h hh => ?_) (fun h hh => ?_) hpH hV.volume.2.1
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hh
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (hV.interval k (Finset.mem_range.1 hk)).1)
  · rintro ω ⟨-, k, hk, hR, x, z, hx, j, hj1, hj2, hbad⟩
    by_contra hno
    have hmem : ∀ i ≤ k, V.lg i ∈ (Finset.range V.K).image V.lg := fun i hi =>
      Finset.mem_image_of_mem _ (Finset.mem_range.2 (hi.trans_lt hk))
    -- `log y` on every leg and then at the two sites on every interval
    have hleg : ∀ i ≤ k, ∀ m ≤ V.b i, ∀ y, |Real.log (((V.L (V.lg i)).dat ω m).y y) -
        Real.log (((V.L (V.lg i)).dat ω 0).y y)| ≤ C' * (1 + √((V.L (V.lg i)).el m)) := by
      intro i hi m hm y
      by_contra hlt
      exact hno (Set.mem_biUnion (Finset.mem_coe.2 (hmem i hi)) (Or.inl ⟨(hR i hi).start, m,
        hm.trans (hV.interval i (hi.trans_lt hk)).2.2.1,
        fun i' hi' => (hR i hi).upto i' (hi'.trans hm), y, not_le.1 hlt⟩))
    have hlog : ∀ i ≤ k, ∀ m, V.a i ≤ m → m ≤ V.b i →
        |Real.log (((V.L (V.lg i)).dat ω m).y x)| ≤
          C₁ * (1 + √((V.L (V.lg i)).t m - V.X)) ∧
        |Real.log (((V.L (V.lg i)).dat ω m).y z)| ≤
          C₁ * (1 + √((V.L (V.lg i)).t m - V.X)) := by
      intro i hi m hm1 hm2
      rw [hC₁]
      exact ⟨evolution_path_logy hV hu ho hC' hB (hi.trans_lt hk) (fun a ha => hR a (ha.trans hi))
          (fun a ha => hleg a (ha.trans hi)) hx.logy.1
          (fun a ha => (hx.jump_y a (ha.trans_le hi)).1) hm1 hm2,
        evolution_path_logy hV hu ho hC' hB (hi.trans_lt hk) (fun a ha => hR a (ha.trans hi))
          (fun a ha => hleg a (ha.trans hi)) hx.logy.2
          (fun a ha => (hx.jump_y a (ha.trans_le hi)).2) hm1 hm2⟩
    -- the increments of the entry on every leg
    have hent : ∀ i ≤ k, ∀ m ≤ V.b i, ‖((V.L (V.lg i)).dat ω m).G x z -
        ((V.L (V.lg i)).dat ω 0).G x z‖ ≤
          Real.exp (C₂ * (1 + √((V.L (V.lg i)).t m - V.X))) := by
      intro i hi m hm
      obtain ⟨hr, he, he0⟩ := evolution_elapsed hV hu (hi.trans_lt hk)
      rw [← he m, hC₂]
      refine le_trans ?_ (evolution_const hC hC₁0.le (he0 m) (by linarith))
      rw [add_assoc (V.r₀ (V.lg i))]
      by_contra hlt
      refine hno (Set.mem_biUnion (Finset.mem_coe.2 (hmem i hi)) (Or.inr ⟨(hR i hi).start, m,
        hm.trans (hV.interval i (hi.trans_lt hk)).2.2.1,
        fun i' hi' => (hR i hi).upto i' (hi'.trans hm), x, z, fun i' hi' => ?_, not_le.1 hlt⟩))
      obtain ⟨a, a1, a2, a3, a4⟩ := evolution_cover hV i (hi.trans_lt hk) i' (hi'.trans hm)
      rw [he i', ← a2]
      exact hlog a (a1.trans hi) i' a3 a4
    have hinc := evolution_path_entry hV ho hC₂0 hk hent hx.jump_G hj1 hj2
    obtain ⟨h1, h2⟩ := hlog k le_rfl j hj1 hj2
    have hs : 0 ≤ √((V.L (V.lg k)).t j - V.X) := Real.sqrt_nonneg _
    have hle : C₁ ≤ C₂ + 5 + B₀ + 2 := by rw [hC₂]; linarith
    refine hbad ⟨⟨h1.trans (mul_le_mul_of_nonneg_right hle (by positivity)),
      h2.trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩,
      evolution_entry_log (by positivity) hB hu hs hx.entry hinc,
      hinc.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hh
    have hk := Finset.mem_range.1 hk
    obtain ⟨h1, h2, h3, h4⟩ := hV.adm k hk
    obtain ⟨h5, h6, -⟩ := hV.starts k hk
    have := H1 (V.lg k) (hV.interval k hk).1 l n Ωs P (V.L (V.lg k)) _ _
      (evolution_adm h1 hεa (le_max_left _ _) (by linarith)) h2 h5 h6
    rw [h4] at this
    exact this.trans (mul_le_of_le_one_right zero_le prob_le_one)
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hh
    have hk := Finset.mem_range.1 hk
    obtain ⟨h1, h2, h3, h4⟩ := hV.adm k hk
    have := H2 (V.lg k) (hV.interval k hk).1 l n Ωs P (V.L (V.lg k)) (V.r₀ (V.lg k)) C₁
      (evolution_adm h1 hεb (le_max_right _ _) le_rfl) h2 h4 hC₁0.le
    rw [h3] at this
    refine this.trans ((mul_le_of_le_one_right zero_le prob_le_one).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))))
    exact mul_le_mul_of_nonneg_left hpu (by linarith)

end AndersonEdge
