module

public import AndersonEdge.Common.LegRun
public import AndersonEdge.Glue.Out

/-!
# The first interval starts at the warm host

§25.3 [sub:common-path-3], last paragraph, and §25.4 [sub:common-path-4]: the warm host at
`s_w = 60 log u` as a sum over tiles on the physical lattice, with the entrance record in which the
low constants do not depend on the high order.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest

noncomputable section

namespace AndersonEdge

/-- The seeds of the auxiliary variables at the node of `s_w`, §25.2 [sub:common-path-2]: the grid
has a node `k` at the physical time `60 log u`, and its extra coins carry a sequence of independent
standard Gaussian variables. -/
def HasSeeds {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) (g : GridNodes n) (u h : ℝ) (k : ℕ) : Prop :=
  physTime g h k = 60 * Real.log u ∧ ∃ (hk : k < n + 1) (f : Ωs ⟨k, hk⟩ → ℕ → ℝ), Measurable f ∧
    (P ⟨k, hk⟩).map f = seqLaw

/-- The native potential at a node `m ≤ k` is a function of the past of `k`, §25.2
[sub:common-path-2]. -/
private theorem warm_gridX_meas {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ i, MeasurableSpace (Ωs i)] (g : GridNodes n) (γ : ℝ) {m k : ℕ} (hm : m ≤ k) :
    Measurable[gridPast k] (gridX (ι := Site l) (Ωs := Ωs) g γ m) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  have hdraw : ∀ j : Fin n, (j : ℕ) < k →
      Measurable fun ω : GridSpace (Site l) n Ωs => ω.2.1 j := fun j hj =>
    Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl))
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun j _ => ?_
  by_cases hj : (j : ℕ) < m
  · simp only [hj, ite_true]
    exact ((measurable_pi_apply x).comp (hdraw j (hj.trans_le hm))).const_mul _
  · simp only [hj, ite_false]
    exact measurable_const

/-- The native potential at `s_w` counted from the physical time zero, with the seeds, is the past
of §25.2 [sub:common-path-2]: its variance is `γ(1 − u^{−60})`, also when the grid has nodes before
the physical time zero. -/
theorem native_past {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} [∀ i, MeasurableSpace (Ωs i)]
    (P : ∀ i, Measure (Ωs i)) [∀ i, IsProbabilityMeasure (P i)] (g : GridNodes n) {u h : ℝ}
    (hu : 1 < u) (hh : 0 < h) {n₀ k : ℕ} (hn : n₀ ≤ k) (h0 : physTime g h n₀ = 0)
    (hs : HasSeeds P g u h k) : ∃ S : GridSpace (Site l) n Ωs → ℕ → ℝ,
      SeededPast (gridPast k) (gridMeasure P) (warmVar u h) (nativeX g (1 / u) n₀ k) S := by
  obtain ⟨hw, hk, f, hf, hP⟩ := hs
  have hu0 : 0 < u := by linarith
  have hg : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := Assign.run_grid_prob P
  have hsg : IsProbabilityMeasure (stdGauss (Site l)) := by
    unfold stdGauss
    infer_instance
  have hγ : (0 : ℝ) < 1 / u := one_div_pos.2 hu0
  have hn0 : n₀ < n + 1 := hn.trans_lt hk
  have htime : ∀ (m : ℕ) (hm : m < n + 1), g.time ⟨m, hm⟩ = gridTime g m := fun m hm => by
    unfold gridTime
    exact congrArg g.time (Fin.ext (min_eq_left (Nat.lt_succ_iff.1 hm)).symm)
  have t0 : g.time ⟨n₀, hn0⟩ = -(2 * Real.log h) := by
    rw [htime]
    unfold physTime at h0
    linarith
  have tk : g.time ⟨k, hk⟩ = 60 * Real.log u - 2 * Real.log h := by
    rw [htime]
    unfold physTime at hw
    linarith
  have hseed : Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs => ω.1 ⟨k, hk⟩ :=
    Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) le_rfl
      le_rfl))
  have hX : Measurable[gridPast k] (nativeX (l := l) (Ωs := Ωs) g (1 / u) n₀ k) := by
    have h1 := warm_gridX_meas (l := l) (Ωs := Ωs) g (1 / u) (le_refl k)
    have h2 := warm_gridX_meas (l := l) (Ωs := Ωs) g (1 / u) hn
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
    exact Measurable.of_eval fun x =>
      ((measurable_pi_apply x).comp h1).sub ((measurable_pi_apply x).comp h2)
  have hvar : remVar (1 / u) (g.time ⟨n₀, hn0⟩) - remVar (1 / u) (g.time ⟨k, hk⟩) =
      warmVar u h := by
    have e1 : Real.exp (2 * Real.log h) = h ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log hh, sq]
    have e2 : Real.exp (-(60 * Real.log u - 2 * Real.log h)) =
        h ^ 2 * Real.exp (-(60 * Real.log u)) := by
      rw [← e1, ← Real.exp_add]
      congr 1
      ring
    unfold remVar warmVar
    rw [t0, tk, neg_neg, e1, e2]
    ring
  refine ⟨fun ω => f (ω.1 ⟨k, hk⟩), gridPast_le k, ⟨hX, hf.comp hseed⟩, ?_, ?_, ?_⟩
  · have h1 := (gridX_increment (ι := Site l) P g hγ ⟨n₀, hn0⟩ ⟨k, hk⟩ hn).2
    rw [hvar] at h1
    exact h1
  · have h1 : MeasurePreserving (fun ω : GridSpace (Site l) n Ωs => ω.1 ⟨k, hk⟩) (gridMeasure P)
        (P ⟨k, hk⟩) := (measurePreserving_eval P ⟨k, hk⟩).comp measurePreserving_fst
    exact (MeasurePreserving.comp ⟨hf, hP⟩ h1).map_eq
  · have hY : Measurable fun (q : (Fin n → Site l → ℝ) × (Site l → ℝ)) (x : Site l) =>
        (∑ j : Fin n, if (j : ℕ) < k then Real.sqrt (g.stepVar (1 / u) j) * q.1 j x else 0) -
          ∑ j : Fin n, if (j : ℕ) < n₀ then Real.sqrt (g.stepVar (1 / u) j) * q.1 j x else 0 := by
      have hsum : ∀ (m : ℕ) (x : Site l), Measurable fun q : (Fin n → Site l → ℝ) × (Site l → ℝ) =>
          ∑ j : Fin n, if (j : ℕ) < m then Real.sqrt (g.stepVar (1 / u) j) * q.1 j x else 0 := by
        intro m x
        refine Finset.measurable_sum _ fun j _ => ?_
        by_cases hj : (j : ℕ) < m
        · simp only [hj, ite_true]
          fun_prop
        · simp only [hj, ite_false]
          exact measurable_const
      exact Measurable.of_eval fun x => (hsum k x).sub (hsum n₀ x)
    exact (indepFun_prod (μ := Measure.pi P)
      (ν := (Measure.pi fun _ : Fin n => stdGauss (Site l)).prod (stdGauss (Site l)))
      (hf.comp (measurable_pi_apply (⟨k, hk⟩ : Fin (n + 1)))) hY).symm

/-! ### The tiles on the lattice of the construction -/

section Tiles

variable {L k : ℕ} [NeZero L] [NeZero k]

/-- The tile index of §25.2 [sub:common-path-2] as a pair of residues and as a pair of numbers. -/
def warm_idx (a : TileIndex k k) : Assign.Tl k :=
  (⟨a.1.val, ZMod.val_lt a.1⟩, ⟨a.2.val, ZMod.val_lt a.2⟩)

/-- The tile of a site, §25.2 [sub:common-path-2]. -/
def warm_at (k : ℕ) (x : Site L) : TileIndex k k :=
  ((Host.tileOf L k x.1 : ZMod k), (Host.tileOf L k x.2 : ZMod k))

/-- A site lies in the tile `a` exactly when its tile is `a`, §25.2 [sub:common-path-2]. -/
private theorem warm_inTile (hk : 1 ≤ k) (a : TileIndex k k) (x : Site L) :
    Assign.InTile L k (warm_idx a) x ↔ warm_at k x = a := by
  have key : ∀ (t : ZMod L) (b : ZMod k), Host.tileOf L k t = b.val ↔
      (Host.tileOf L k t : ZMod k) = b := by
    intro t b
    refine ⟨fun h => by rw [h, ZMod.natCast_zmod_val], fun h => ?_⟩
    rw [← h, ZMod.val_natCast_of_lt (Host.tileOf_spec hk t).1]
  unfold Assign.InTile warm_idx warm_at
  rw [Prod.ext_iff]
  exact and_congr (key x.1 a.1) (key x.2 a.2)

/-- The parts of a block on a set of tiles form its compression to these tiles, since no block
joins two tiles, §25.3 [sub:common-path-3]. -/
private theorem warm_tilePart_sum (hk : 1 ≤ k) (T : Matrix (Site L) (Site L) ℂ)
    (hT : ∀ x z, T x z ≠ 0 → ∃ a : Assign.Tl k, Assign.InTile L k a x ∧ Assign.InTile L k a z)
    (S : Finset (TileIndex k k)) :
    ∑ a ∈ S, tilePart k T (warm_idx a) =
      Matrix.of fun x z => if warm_at k x ∈ S ∧ warm_at k z ∈ S then T x z else 0 := by
  ext x z
  have hsame : T x z ≠ 0 → warm_at k x = warm_at k z := fun h => by
    obtain ⟨a, hx, hz⟩ := hT x z h
    unfold warm_at
    rw [hx.1, hx.2, hz.1, hz.2]
  have hterm : ∀ a, tilePart k T (warm_idx a) x z =
      if warm_at k x = a then (if warm_at k z = a then T x z else 0) else 0 := by
    intro a
    simp only [tilePart, Matrix.of_apply, warm_inTile hk]
    exact ite_and _ _ _ _
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_ite_eq,
    Matrix.of_apply]
  by_cases h0 : T x z = 0
  · simp [h0]
  · rw [← hsame h0]
    simp

omit [NeZero k] in
/-- The starts of the tiles of §25.2 [sub:common-path-2] are periodic. -/
private theorem warm_start_per (L : ℕ) (hk : 1 ≤ k) (a c : ℤ) :
    Host.tileStart L k (a + c * k) = Host.tileStart L k a + c * L := by
  have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  unfold Host.tileStart
  rw [add_mul, show c * (k : ℤ) * L = c * L * k by ring, Int.add_mul_ediv_right _ _ hk0]

omit [NeZero k] in
/-- The sides of the tiles of §25.2 [sub:common-path-2] are `N` or `N + 1`. -/
private theorem warm_start_gap (L : ℕ) (hk : 1 ≤ k) {a b : ℤ} (hab : a ≤ b) :
    (b - a) * Host.tileLen L k ≤ Host.tileStart L k b - Host.tileStart L k a ∧
      Host.tileStart L k b - Host.tileStart L k a ≤ (b - a) * (Host.tileLen L k + 1) := by
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  have hr0 : (0 : ℤ) ≤ ((L % k : ℕ) : ℤ) := Int.natCast_nonneg _
  have hr : ((L % k : ℕ) : ℤ) < k := by exact_mod_cast Nat.mod_lt L (by omega)
  have hL : (L : ℤ) = k * Host.tileLen L k + ((L % k : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod L k).symm
  have e : ∀ x : ℤ, Host.tileStart L k x =
      x * ((L % k : ℕ) : ℤ) / k + x * Host.tileLen L k := by
    intro x
    unfold Host.tileStart
    have e0 : x * (L : ℤ) = x * ((L % k : ℕ) : ℤ) + x * Host.tileLen L k * k := by
      conv_lhs => rw [hL]
      ring
    rw [e0, Int.add_mul_ediv_right _ _ hk0.ne']
  have m1 : a * ((L % k : ℕ) : ℤ) / k ≤ b * ((L % k : ℕ) : ℤ) / k :=
    Int.ediv_le_ediv hk0 (Int.mul_le_mul_of_nonneg_right hab hr0)
  have m2 : b * ((L % k : ℕ) : ℤ) / k ≤ a * ((L % k : ℕ) : ℤ) / k + (b - a) := by
    rw [← Int.add_mul_ediv_right _ _ hk0.ne']
    refine Int.ediv_le_ediv hk0 ?_
    have := Int.mul_le_mul_of_nonneg_left hr.le (sub_nonneg.2 hab)
    nlinarith
  rw [e a, e b]
  constructor <;> nlinarith

omit [NeZero k] in
/-- A shift by an integer `δ` moves a residue by a cyclic distance at most `|δ|`, on the torus of
§2 [sec:results]. -/
private theorem warm_cyc_le {m : ℕ} [NeZero m] (x : ZMod m) (δ : ℤ) :
    Anderson2D.cyclicDist x (x + δ) ≤ δ.natAbs := by
  obtain ⟨d, rfl | rfl⟩ := Int.eq_nat_or_neg δ
  · unfold Anderson2D.cyclicDist
    refine min_le_of_right_le ?_
    rw [show (x + ((d : ℤ) : ZMod m)) - x = ((d : ℕ) : ZMod m) by push_cast; ring,
      ZMod.val_natCast]
    simpa using Nat.mod_le d m
  · unfold Anderson2D.cyclicDist
    refine min_le_of_left_le ?_
    rw [show x - (x + ((-(d : ℤ) : ℤ) : ZMod m)) = ((d : ℕ) : ZMod m) by push_cast; ring,
      ZMod.val_natCast]
    simpa using Nat.mod_le d m

omit [NeZero k] in
/-- A cyclic distance is realized by a shift, on the torus of §2 [sec:results]. -/
private theorem warm_cyc_ex {m : ℕ} [NeZero m] (x y : ZMod m) :
    ∃ δ : ℤ, δ.natAbs = Anderson2D.cyclicDist x y ∧ y = x + δ := by
  by_cases h : (x - y).val ≤ (y - x).val
  · refine ⟨-((x - y).val : ℤ), ?_, ?_⟩
    · rw [Anderson2D.cyclicDist, min_eq_left h]
      omega
    · push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  · refine ⟨((y - x).val : ℤ), ?_, ?_⟩
    · rw [Anderson2D.cyclicDist, min_eq_right (not_le.1 h).le]
      omega
    · push_cast
      rw [ZMod.natCast_zmod_val]
      ring

/-- The distance of two sites on an axis against the distance of their tiles, §25.2
[sub:common-path-2], upper bound. -/
private theorem warm_axis_le (hk : 1 ≤ k) (s t : ZMod L) :
    Anderson2D.cyclicDist s t ≤ (Anderson2D.cyclicDist (Host.tileOf L k s : ZMod k)
      (Host.tileOf L k t : ZMod k) + 1) * (Host.tileLen L k + 1) := by
  obtain ⟨-, s1, s2⟩ := Host.tileOf_spec (L := L) hk s
  obtain ⟨-, t1, t2⟩ := Host.tileOf_spec (L := L) hk t
  obtain ⟨δ, hδ, hj⟩ := warm_cyc_ex (Host.tileOf L k s : ZMod k) (Host.tileOf L k t : ZMod k)
  rw [← hδ]
  have hdvd : (k : ℤ) ∣ (Host.tileOf L k t : ℤ) - (Host.tileOf L k s + δ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hj]
    ring
  obtain ⟨c, hc⟩ := hdvd
  have hj' : (Host.tileOf L k t : ℤ) = Host.tileOf L k s + δ + c * k := by
    rw [mul_comm] at hc
    omega
  rw [hj', warm_start_per L hk] at t1
  rw [hj', show (Host.tileOf L k s : ℤ) + δ + c * k + 1 = Host.tileOf L k s + δ + 1 + c * k by
    ring, warm_start_per L hk] at t2
  have htv : t = s + (((t.val : ℤ) - c * L - s.val : ℤ) : ZMod L) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self]
    ring
  have hle : Anderson2D.cyclicDist s t ≤ ((t.val : ℤ) - c * L - s.val).natAbs := by
    conv_lhs => rw [htv]
    exact warm_cyc_le _ _
  refine hle.trans ?_
  have hN : (0 : ℤ) ≤ Host.tileLen L k := Int.natCast_nonneg _
  have key : |(t.val : ℤ) - c * L - s.val| ≤ (|δ| + 1) * (Host.tileLen L k + 1) := by
    rw [abs_le]
    rcases le_or_gt 0 δ with hd | hd
    · have g1 := (warm_start_gap L hk (a := Host.tileOf L k s) (b := Host.tileOf L k s + δ + 1)
        (by omega)).2
      have g2 := (warm_start_gap L hk (a := Host.tileOf L k s)
        (b := (Host.tileOf L k s : ℤ) + 1) (by omega)).2
      have g3 := (warm_start_gap L hk (a := Host.tileOf L k s) (b := Host.tileOf L k s + δ)
        (by omega)).1
      rw [show (Host.tileOf L k s : ℤ) + δ + 1 - Host.tileOf L k s = δ + 1 by ring] at g1
      rw [show (Host.tileOf L k s : ℤ) + 1 - Host.tileOf L k s = 1 by ring] at g2
      rw [show (Host.tileOf L k s : ℤ) + δ - Host.tileOf L k s = δ by ring] at g3
      have g4 := mul_nonneg hd hN
      rw [abs_of_nonneg hd]
      constructor <;> nlinarith
    · have g1 := (warm_start_gap L hk (a := Host.tileOf L k s + δ)
        (b := (Host.tileOf L k s : ℤ) + 1) (by omega)).2
      have g2 := (warm_start_gap L hk (a := (Host.tileOf L k s : ℤ) + δ + 1)
        (b := (Host.tileOf L k s : ℤ) + 1) (by omega)).1
      rw [show (Host.tileOf L k s : ℤ) + 1 - (Host.tileOf L k s + δ) = 1 - δ by ring] at g1
      rw [show (Host.tileOf L k s : ℤ) + 1 - (Host.tileOf L k s + δ + 1) = -δ by ring] at g2
      have g4 := mul_nonneg (neg_nonneg.2 hd.le) hN
      have g5 := (warm_start_gap L hk (a := (Host.tileOf L k s : ℤ) + δ + 1)
        (b := (Host.tileOf L k s : ℤ)) (by omega)).1
      have g6 : 0 ≤ ((Host.tileOf L k s : ℤ) - (Host.tileOf L k s + δ + 1)) * Host.tileLen L k :=
        mul_nonneg (by omega) hN
      rw [abs_of_neg hd]
      constructor <;> nlinarith
  rw [← Int.ofNat_le]
  push_cast
  exact key

/-- The distance of two sites on an axis against the distance of their tiles, §25.2
[sub:common-path-2], lower bound. -/
private theorem warm_axis_ge (hk : 1 ≤ k) (hkL : k ≤ L) (s t : ZMod L) :
    Host.tileLen L k * Anderson2D.cyclicDist (Host.tileOf L k s : ZMod k)
      (Host.tileOf L k t : ZMod k) ≤ Anderson2D.cyclicDist s t + Host.tileLen L k := by
  obtain ⟨-, s1, s2⟩ := Host.tileOf_spec (L := L) hk s
  obtain ⟨-, t1, t2⟩ := Host.tileOf_spec (L := L) hk t
  obtain ⟨Δ, hΔ, ht⟩ := warm_cyc_ex s t
  have hN : 1 ≤ Host.tileLen L k := Nat.div_pos hkL (by omega)
  have hdvd : (L : ℤ) ∣ (t.val : ℤ) - (s.val + Δ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ht]
    ring
  obtain ⟨c, hc⟩ := hdvd
  obtain ⟨j', hj'⟩ : ∃ j' : ℤ, j' = (Host.tileOf L k t : ℤ) - c * k := ⟨_, rfl⟩
  have hj : (Host.tileOf L k t : ℤ) = j' + c * k := by omega
  rw [hj, warm_start_per L hk] at t1
  rw [hj, show j' + c * (k : ℤ) + 1 = j' + 1 + c * k by ring, warm_start_per L hk] at t2
  have htv : (t.val : ℤ) - c * L = s.val + Δ := by
    rw [mul_comm] at hc
    omega
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Anderson2D.cyclicDist s t / Host.tileLen L k := ⟨_, rfl⟩
  have q1 : Host.tileLen L k * q ≤ Anderson2D.cyclicDist s t := hq ▸ Nat.mul_div_le _ _
  have q2 : Anderson2D.cyclicDist s t < Host.tileLen L k * (q + 1) :=
    hq ▸ Nat.lt_mul_div_succ _ (by omega)
  have q2' : (Anderson2D.cyclicDist s t : ℤ) + 1 ≤ ((q : ℤ) + 1) * Host.tileLen L k := by
    rw [mul_comm]
    exact_mod_cast q2
  have hΔ1 : Δ ≤ (Anderson2D.cyclicDist s t : ℤ) := by omega
  have hΔ2 : -(Anderson2D.cyclicDist s t : ℤ) ≤ Δ := by omega
  have lo : (Host.tileOf L k s : ℤ) - q - 1 ≤ j' := by
    by_contra hcon
    have hmono := (warm_start_gap L hk (a := j' + 1) (b := (Host.tileOf L k s : ℤ) - q - 1)
      (by omega)).1
    have h1 := (warm_start_gap L hk (a := (Host.tileOf L k s : ℤ) - q - 1)
      (b := (Host.tileOf L k s : ℤ)) (by omega)).1
    rw [show (Host.tileOf L k s : ℤ) - (Host.tileOf L k s - q - 1) = q + 1 by ring] at h1
    have h2 : 0 ≤ ((Host.tileOf L k s : ℤ) - q - 1 - (j' + 1)) * Host.tileLen L k :=
      mul_nonneg (by omega) (Int.natCast_nonneg _)
    omega
  have hi : j' ≤ (Host.tileOf L k s : ℤ) + q + 1 := by
    by_contra hcon
    have hmono := (warm_start_gap L hk (a := (Host.tileOf L k s : ℤ) + q + 2) (b := j')
      (by omega)).1
    have h1 := (warm_start_gap L hk (a := (Host.tileOf L k s : ℤ) + 1)
      (b := (Host.tileOf L k s : ℤ) + q + 2) (by omega)).1
    rw [show (Host.tileOf L k s : ℤ) + q + 2 - (Host.tileOf L k s + 1) = q + 1 by ring] at h1
    have h2 : 0 ≤ (j' - ((Host.tileOf L k s : ℤ) + q + 2)) * Host.tileLen L k :=
      mul_nonneg (by omega) (Int.natCast_nonneg _)
    omega
  have hm : Anderson2D.cyclicDist (Host.tileOf L k s : ZMod k)
      (Host.tileOf L k t : ZMod k) ≤ q + 1 := by
    have e : (Host.tileOf L k t : ZMod k) =
        (Host.tileOf L k s : ZMod k) + ((j' - Host.tileOf L k s : ℤ) : ZMod k) := by
      have e1 : ((Host.tileOf L k t : ℤ) : ZMod k) = ((j' + c * k : ℤ) : ZMod k) := by rw [hj]
      push_cast at e1 ⊢
      rw [e1, ZMod.natCast_self]
      ring
    rw [e]
    refine (warm_cyc_le _ _).trans ?_
    omega
  calc Host.tileLen L k * Anderson2D.cyclicDist (Host.tileOf L k s : ZMod k)
        (Host.tileOf L k t : ZMod k)
      ≤ Host.tileLen L k * (q + 1) := Nat.mul_le_mul_left _ hm
    _ = Host.tileLen L k * q + Host.tileLen L k := by ring
    _ ≤ Anderson2D.cyclicDist s t + Host.tileLen L k := by omega

/-- The distance of two sites against the distance of their tiles, §25.2 [sub:common-path-2]. -/
private theorem warm_tile_dist (hk : 1 ≤ k) (hkL : k ≤ L) (x z : Site L) :
    Anderson2D.torusDist x z ≤
        (indexDist (warm_at k x) (warm_at k z) + 1) * (Host.tileLen L k + 1) ∧
      Host.tileLen L k * indexDist (warm_at k x) (warm_at k z) ≤
        Anderson2D.torusDist x z + Host.tileLen L k := by
  simp only [Anderson2D.torusDist, indexDist, warm_at]
  constructor
  · exact max_le
      ((warm_axis_le hk x.1 z.1).trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right (le_max_left _ _) 1)))
      ((warm_axis_le hk x.2 z.2).trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right (le_max_right _ _) 1)))
  · rw [← Nat.mul_max_mul_left]
    exact max_le
      ((warm_axis_ge hk hkL x.1 z.1).trans (Nat.add_le_add_right (le_max_left _ _) _))
      ((warm_axis_ge hk hkL x.2 z.2).trans (Nat.add_le_add_right (le_max_right _ _) _))

/-- Every tile of §25.2 [sub:common-path-2] has a site. -/
private theorem warm_tile_ex (hk : 1 ≤ k) (hkL : k ≤ L) (a : TileIndex k k) :
    ∃ x : Site L, warm_at k x = a := by
  have hN : 1 ≤ Host.tileLen L k := Nat.div_pos hkL (by omega)
  have key : ∀ b : ZMod k, ∃ t : ZMod L, (Host.tileOf L k t : ZMod k) = b := by
    intro b
    have hb : (b.val : ℤ) < k := by exact_mod_cast ZMod.val_lt b
    have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have s0 : Host.tileStart L k 0 = 0 := by simp [Host.tileStart]
    have sk : Host.tileStart L k k = L := by
      unfold Host.tileStart
      exact Int.mul_ediv_cancel_left _ hk0
    have hmono : ∀ {i j : ℤ}, i ≤ j → Host.tileStart L k i ≤ Host.tileStart L k j := by
      intro i j h
      have := (warm_start_gap L hk h).1
      have h2 : 0 ≤ (j - i) * Host.tileLen L k := mul_nonneg (by omega) (Int.natCast_nonneg _)
      omega
    have step : ∀ i : ℤ, Host.tileStart L k i < Host.tileStart L k (i + 1) := by
      intro i
      have := (warm_start_gap L hk (show i ≤ i + 1 by omega)).1
      rw [show i + 1 - i = 1 by ring, one_mul] at this
      omega
    have h0 : 0 ≤ Host.tileStart L k b.val := s0 ▸ hmono (Int.natCast_nonneg _)
    have h1 : Host.tileStart L k b.val < L := (step _).trans_le (sk ▸ hmono (by omega))
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0
    have hmL : m < L := by omega
    refine ⟨(m : ZMod L), ?_⟩
    obtain ⟨-, t1, t2⟩ := Host.tileOf_spec (L := L) hk (m : ZMod L)
    rw [ZMod.val_natCast_of_lt hmL] at t1 t2
    have e : Host.tileOf L k (m : ZMod L) = b.val := by
      have st := step b.val
      rcases lt_trichotomy (Host.tileOf L k (m : ZMod L)) b.val with h | h | h
      · have := hmono (show (Host.tileOf L k (m : ZMod L) : ℤ) + 1 ≤ b.val by omega)
        omega
      · exact h
      · have := hmono (show (b.val : ℤ) + 1 ≤ Host.tileOf L k (m : ZMod L) by omega)
        omega
    rw [e, ZMod.natCast_zmod_val]
  obtain ⟨s, hs⟩ := key a.1
  obtain ⟨t, ht⟩ := key a.2
  exact ⟨(s, t), Prod.ext hs ht⟩

end Tiles

/-! ### Compressions and lifts of the signed blocks -/

/-- The bounds on the signed blocks of §23.1 [sub:warm-lift-1] hold for their compressions to a set
of sites. -/
private theorem warm_compress {l : ℕ} [NeZero l] {h K : ℝ} {nl : ℕ} {cg : Fin nl → CellGrid l}
    {D : Fin nl → Matrix (Site l) (Site l) ℂ} (hD : SignedLayers h K cg D) (P : Site l → Prop)
    [DecidablePred P] :
    SignedLayers h K cg fun j => Matrix.of fun x z => if P x ∧ P z then D j x z else 0 := by
  refine ⟨hD.one_le, hD.layers, fun j => ⟨?_, fun x z => ?_⟩, fun j x y hxy => ?_, fun j v => ?_,
    fun j I => ?_, hD.range, hD.meet⟩
  · refine Matrix.IsHermitian.ext fun x z => ?_
    simp only [Matrix.of_apply, and_comm (a := P z)]
    split_ifs
    · exact (hD.real j).1.apply x z
    · simp
  · simp only [Matrix.of_apply]
    split_ifs
    · exact (hD.real j).2 x z
    · simp
  · simp only [Matrix.of_apply, hD.block j x y hxy, ite_self]
  · have hv : ∀ x, ((Matrix.of fun x z => if P x ∧ P z then D j x z else 0) *ᵥ v) x =
        if P x then (D j *ᵥ fun z => if P z then v z else 0) x else 0 := by
      intro x
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      split_ifs with hx
      · refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : P z <;> simp [hx, hz]
      · simp [hx]
    have h1 := hD.norm j fun z => if P z then v z else 0
    refine (Finset.sum_le_sum fun x _ => ?_).trans (h1.trans ?_)
    · rw [hv]
      split_ifs
      · exact le_rfl
      · simp
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
      split_ifs
      · exact le_rfl
      · simp
  · have e : (Matrix.of fun x y => if (cg j).cell x = I then
        (Matrix.of fun x z => if P x ∧ P z then D j x z else 0 : Matrix (Site l) (Site l) ℂ) x y
          else 0) =
        diagonal (fun x => if P x then (1 : ℂ) else 0) *
          (Matrix.of fun x y => if (cg j).cell x = I then D j x y else 0) *
          diagonal (fun x => if P x then (1 : ℂ) else 0) := by
      ext x y
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.of_apply]
      by_cases hx : P x <;> by_cases hy : P y <;> simp [hx, hy]
    rw [e]
    refine le_trans (Nat.cast_le.2 ?_) (hD.rank j I)
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The bounds on the signed blocks of §23.1 [sub:warm-lift-1] are monotone in `K`. -/
private theorem warm_layers_mono {l : ℕ} [NeZero l] {h K K' : ℝ} (hK : K ≤ K') {nl : ℕ}
    {cg : Fin nl → CellGrid l} {D : Fin nl → Matrix (Site l) (Site l) ℂ}
    (hD : SignedLayers h K cg D) : SignedLayers h K' cg D :=
  ⟨hD.one_le.trans hK, hD.layers.trans hK, hD.real, hD.block, fun j v => (hD.norm j v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hD.one_le) (sq_nonneg h))
      (mul_le_mul_of_nonneg_right hK (sq_nonneg h)) 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
    fun j I => (hD.rank j I).trans hK, fun j x y hxy => (hD.range j x y hxy).trans hK,
    fun j x m h1 h2 h3 => (hD.meet j x m h1 h2 h3).trans hK⟩

/-- The entries of a lifted block, (23.3) [eq:G42]. -/
private theorem warm_liftMat_apply {l l' : ℕ} [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l')
    (T : Matrix (Site l') (Site l') ℂ) (x z : Site l) :
    liftMat a₀ T x z = ((fibreCard a₀ (fibreSite a₀ x) : ℂ))⁻¹ *
      T (fibreSite a₀ x) (fibreSite a₀ z) * ((fibreCard a₀ (fibreSite a₀ z) : ℂ))⁻¹ := by
  simp only [liftMat, Matrix.mul_apply, Matrix.transpose_apply, liftU, Matrix.of_apply, ite_mul,
    mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The lift of (23.3) [eq:G42] is additive. -/
private theorem warm_liftMat_sum {l l' : ℕ} [NeZero l] [NeZero l'] (a₀ : ZMod l → ZMod l')
    {τ : Type*} (s : Finset τ) (T : τ → Matrix (Site l') (Site l') ℂ) :
    liftMat a₀ (∑ t ∈ s, T t) = ∑ t ∈ s, liftMat a₀ (T t) := by
  simp only [liftMat, Matrix.mul_sum, Matrix.sum_mul]

/-- The rank of a sum is at most the sum of the ranks, used for (25.3) [eq:G97]. -/
private theorem warm_rank_sum {ι τ : Type*} [Finite ι] (s : Finset τ) (M : τ → Matrix ι ι ℂ) :
    (∑ t ∈ s, M t).rank ≤ ∑ t ∈ s, (M t).rank := by
  have := Fintype.ofFinite ι
  classical
  have hadd : ∀ A B : Matrix ι ι ℂ, (A + B).rank ≤ A.rank + B.rank := fun A B => by
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
      ← Matrix.finrank_range_mulVecLin]
    refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_add]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Matrix.rank_zero]; exact Nat.zero_le _
  | insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (hadd _ _).trans (Nat.add_le_add_left ih _)

/-! ### The tiles on the physical lattice -/

section Lift

variable {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l'] (W : GlueObj Ω l l') [NeZero W.k]

/-- The region of the tile `a` on the physical lattice, §25.3 [sub:common-path-3]. -/
def warm_reg (a : TileIndex W.k W.k) : Finset (Site l) :=
  Finset.univ.filter fun x => warm_at W.k (fibreSite W.a₀ x) = a

/-- The lifted part of the tile `a`, (23.3) [eq:G42]. -/
def warm_res (ω : Ω) (a : TileIndex W.k W.k) : Matrix (Site l) (Site l) ℂ :=
  ∑ j, liftMat W.a₀ (tilePart W.k (W.Bl ω j) (warm_idx a))

/-- The lifted parts of a set of tiles are the lifts of the compressed blocks, §25.3
[sub:common-path-3]. -/
private theorem warm_res_sum (hk : 1 ≤ W.k) (ω : Ω)
    (ht : ∀ j x z, W.Bl ω j x z ≠ 0 →
      ∃ a : Assign.Tl W.k, Assign.InTile l' W.k a x ∧ Assign.InTile l' W.k a z)
    (S : Finset (TileIndex W.k W.k)) :
    ∑ a ∈ S, warm_res W ω a = ∑ j, liftMat W.a₀ (Matrix.of fun x z =>
      if warm_at W.k x ∈ S ∧ warm_at W.k z ∈ S then W.Bl ω j x z else 0) := by
  unfold warm_res
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← warm_liftMat_sum, warm_tilePart_sum hk _ (ht j)]

omit [NeZero W.k] in
/-- The base matrix of a point of §23.3 [sub:warm-lift-3] without a real diagonal. -/
private theorem warm_point_base (G : GluePar l l') (X : Site l → ℝ) (X' : Site l' → ℝ)
    (Bl : Fin G.nl → Matrix (Site l') (Site l') ℂ) (ν : Site l' → ℂ) :
    (G.point X X' Bl ν).base = Anderson2D.hopping l - ∑ j, liftMat G.a₀ (Bl j) := by
  have hq : (diagonal fun x => ((liftDiag (l := l) G.a₀ (0 : Site l' → ℝ) x : ℝ) : ℂ)) = 0 := by
    have : (fun x => ((liftDiag (l := l) G.a₀ (0 : Site l' → ℝ) x : ℝ) : ℂ)) = 0 := by
      funext x
      simp [liftDiag]
    rw [this]
    exact Matrix.diagonal_zero
  simp only [GluePar.point, LiftData.base, LiftData.resid, residSum, hq, add_zero]
  rfl

/-- The base matrix of the point of §23.3 [sub:warm-lift-3] is the operator with the residual of all
tiles. -/
private theorem warm_base (hk : 1 ≤ W.k) (X : Ω → Site l → ℝ) (ω : Ω)
    (ht : ∀ j x z, W.Bl ω j x z ≠ 0 →
      ∃ a : Assign.Tl W.k, Assign.InTile l' W.k a x ∧ Assign.InTile l' W.k a z) :
    (W.pt X ω).base = tileOp (warm_res W ω) Finset.univ := by
  have e : ∀ j, (Matrix.of fun x z => if warm_at W.k x ∈ (Finset.univ : Finset _) ∧
      warm_at W.k z ∈ (Finset.univ : Finset _) then W.Bl ω j x z else 0) = W.Bl ω j := by
    intro j
    ext x z
    simp
  unfold tileOp GlueObj.pt
  rw [warm_res_sum W hk ω ht, Finset.sum_congr rfl fun j _ => by rw [e j], warm_point_base]

/-- The lifted parts are functions of the past of `s_w`, §25.3 [sub:common-path-3]. -/
private theorem warm_res_meas [MeasurableSpace Ω] (h : ∀ j, Measurable fun ω => W.Bl ω j)
    (a : TileIndex W.k W.k) : Measurable fun ω => warm_res W ω a := by
  classical
  have h1 : ∀ j x z, Measurable fun ω => tilePart W.k (W.Bl ω j) (warm_idx a) x z := by
    intro j x z
    simp only [tilePart, Matrix.of_apply]
    split_ifs
    · exact (measurable_pi_apply z).comp ((measurable_pi_apply x).comp (h j))
    · exact measurable_const
  refine Measurable.of_eval fun x => Measurable.of_eval fun z => ?_
  unfold warm_res
  simp only [Matrix.sum_apply, warm_liftMat_apply]
  exact Finset.measurable_sum _ fun j _ => ((h1 j _ _).const_mul _).mul_const _

/-- The output of §25.3 [sub:common-path-3] with its geometry is a sum over tiles on the physical
lattice, with (25.2) [eq:G96] and the link of rank and charge for (25.3) [eq:G97]. -/
private theorem warm_tileSum {mp : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {b' B' e₀ CP Ca aT T B : ℝ} {Mo : ℕ} {Ck : ℕ → ℝ} {X : Ω → Site l → ℝ}
    (hW : GlueOut mp μ (gluePar 1) b' B' e₀ CP Ca aT 1 T Mo Ck X W) (hGe : GlueGeom B T X W)
    (hB : 1 ≤ B) (hu : 32 ≤ W.u) (hk : 1 ≤ W.k) (hkl : W.k ≤ l')
    (hN1 : W.u ^ gluePow B ≤ Host.tileLen l' W.k)
    (hN2 : (Host.tileLen l' W.k : ℝ) ≤ 2 * W.u ^ gluePow B) :
    TileSum mp μ (gluePow B + 1) Ca W.u W.h T W.A (warm_reg W) (warm_res W)
      (fun ω a => W.BA ω (warm_idx a)) := by
  have hu0 : 0 < W.u := by linarith
  have hu1 : 1 ≤ W.u := by linarith
  have hb : 2 * B + 1 ≤ gluePow B := by unfold gluePow; norm_num; linarith
  have hb64 : (64 : ℝ) ≤ gluePow B := by unfold gluePow; norm_num; linarith
  have hη : W.η ≤ 1 / 2 := by
    have a1 : W.u ^ (-B) ≤ W.u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have a2 : W.u⁻¹ ≤ 32⁻¹ := inv_anti₀ (by norm_num) hu
    rw [Real.rpow_neg_one] at a1
    have := hGe.map.2
    linarith
  have hmap := hGe.map.1
  have hres : ∀ (ω : Ω) (S : Finset (TileIndex W.k W.k)),
      ∑ a ∈ S, warm_res W ω a = ∑ j, liftMat W.a₀ (Matrix.of fun x z =>
        if warm_at W.k x ∈ S ∧ warm_at W.k z ∈ S then W.Bl ω j x z else 0) :=
    fun ω S => warm_res_sum W hk ω (hW.tiles ω) S
  have hidx : Function.Injective (warm_idx (k := W.k)) := by
    intro a c h
    have h1 := congrArg (fun p => (p.1 : ℕ)) h
    have h2 := congrArg (fun p => (p.2 : ℕ)) h
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  refine ⟨⟨hW.event.1, fun a => ⟨?_, hW.meas.2.2.2 _⟩⟩, fun ω S => ?_, fun ω a x z h => ?_,
    ⟨fun a => ?_, fun a c x hx z hz => ?_⟩, hGe.count.2, fun ω hω a hBA => ?_,
    ⟨fun ω a => hW.charge.1.1 ω _, fun S => ?_⟩, fun ω hω a => hW.charge.2 ω hω _⟩
  · exact @warm_res_meas Ω l l' _ _ W _ mp hW.meas.2.1 a
  · refine ⟨W.nl, fun j => liftCells W.a₀ (W.cg j), _, ?_, hres ω S⟩
    have h1 := lift_layers hmap hη
      (warm_compress (hW.layers ω) fun x => warm_at W.k x ∈ S)
    refine warm_layers_mono ?_ h1
    have a1 : W.u ^ (65 : ℝ) ≤ W.u ^ (gluePow B + 1) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have a2 : W.u ^ (65 : ℝ) = W.u ^ (64 : ℝ) * W.u := by
      rw [show (65 : ℝ) = 64 + 1 by norm_num, Real.rpow_add hu0, Real.rpow_one]
    have a3 := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hu0.le (64 : ℝ))
    have a4 : (gluePar 1).κ = 64 := by simp only [gluePar]
    rw [a4]
    calc 32 * W.u ^ (64 : ℝ) = W.u ^ (64 : ℝ) * 32 := mul_comm _ _
      _ ≤ W.u ^ (64 : ℝ) * W.u := a3
      _ = W.u ^ (65 : ℝ) := a2.symm
      _ ≤ _ := a1
  · unfold warm_res at h
    rw [Matrix.sum_apply] at h
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [warm_liftMat_apply] at hj
    have h0 := right_ne_zero_of_mul (left_ne_zero_of_mul hj)
    have h1 : Assign.InTile l' W.k (warm_idx a) (fibreSite W.a₀ x) ∧
        Assign.InTile l' W.k (warm_idx a) (fibreSite W.a₀ z) := by
      by_contra hc
      exact h0 (by simp only [tilePart, Matrix.of_apply, ite_eq_right hc])
    unfold warm_reg
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, (warm_inTile hk _ _).1 h1.1⟩,
      Finset.mem_univ _, (warm_inTile hk _ _).1 h1.2⟩
  · obtain ⟨y, hy⟩ := warm_tile_ex (L := l') hk hkl a
    obtain ⟨s, hs⟩ := hmap.onto y.1
    obtain ⟨t, ht⟩ := hmap.onto y.2
    refine ⟨(s, t), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rw [show fibreSite W.a₀ (s, t) = y from Prod.ext hs ht]
    exact hy
  · have ex := (Finset.mem_filter.1 hx).2
    have ez := (Finset.mem_filter.1 hz).2
    obtain ⟨d1, d2⟩ := warm_tile_dist (L := l') hk hkl (fibreSite W.a₀ x) (fibreSite W.a₀ z)
    rw [ex, ez] at d1 d2
    have hd := abs_le.1 (hmap.dist x z)
    have hh' := hmap.mesh.2.2
    have hh'0 : 0 ≤ W.h' := hmap.mesh.1.le.trans hmap.mesh.2.1
    have hX1 : 1 ≤ W.u ^ gluePow B := Real.one_le_rpow hu1 (by linarith)
    have hm0 : (0 : ℝ) ≤ indexDist a c := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ torusDist (fibreSite W.a₀ x) (fibreSite W.a₀ z) := Nat.cast_nonneg _
    have d1' : (torusDist (fibreSite W.a₀ x) (fibreSite W.a₀ z) : ℝ) ≤
        ((indexDist a c : ℝ) + 1) * ((Host.tileLen l' W.k : ℝ) + 1) := by exact_mod_cast d1
    have d2' : (Host.tileLen l' W.k : ℝ) * (indexDist a c : ℝ) ≤
        (torusDist (fibreSite W.a₀ x) (fibreSite W.a₀ z) : ℝ) + (Host.tileLen l' W.k : ℝ) := by
      exact_mod_cast d2
    constructor
    · have e1 : W.u ^ (gluePow B + 1) = W.u ^ gluePow B * W.u := by
        rw [Real.rpow_add hu0, Real.rpow_one]
      have e2 := mul_le_mul_of_nonneg_left hu (show 0 ≤ W.u ^ gluePow B by linarith)
      have e3 := mul_le_of_le_one_left hD0 hh'
      have e4 := d1'.trans (mul_le_mul_of_nonneg_left (show (Host.tileLen l' W.k : ℝ) + 1 ≤
        2 * W.u ^ gluePow B + 1 by linarith) (by linarith))
      have e5 := mul_le_mul_of_nonneg_left (show 2 * W.u ^ gluePow B + 2 ≤ W.u ^ (gluePow B + 1)
        by linarith) (show (0 : ℝ) ≤ (indexDist a c : ℝ) + 1 by linarith)
      nlinarith
    · rcases le_or_gt (indexDist a c : ℝ) 3 with h3 | h3
      · have : 0 ≤ W.h * (torusDist x z : ℝ) := mul_nonneg hmap.mesh.1.le (Nat.cast_nonneg _)
        linarith
      · have hN : 2 ≤ W.h' * (Host.tileLen l' W.k : ℝ) := by
          have a1 := mul_le_mul hGe.mesh.1 hN1 (Real.rpow_nonneg hu0.le _) hh'0
          have a2 : W.u ^ (-(2 * B)) / 2 * W.u ^ gluePow B = W.u ^ (gluePow B - 2 * B) / 2 := by
            rw [sub_eq_add_neg, add_comm, Real.rpow_add hu0]
            ring
          have a3 : W.u ^ (1 : ℝ) ≤ W.u ^ (gluePow B - 2 * B) :=
            Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
          rw [Real.rpow_one] at a3
          linarith
        have a4 := mul_le_mul_of_nonneg_left d2' hh'0
        have a5 := mul_le_mul_of_nonneg_right hN
          (show (0 : ℝ) ≤ (indexDist a c : ℝ) - 1 by linarith)
        nlinarith
  · have h1 := (hW.rank ω hω (warm_idx a)).2 hBA
    have h2 : (warm_res W ω a).rank ≤ ∑ j, (tilePart W.k (W.Bl ω j) (warm_idx a)).rank := by
      unfold warm_res
      refine (warm_rank_sum _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact ((lift_algebra hmap.onto).2.2.2.2 _).le
    refine le_trans ?_ h1
    exact_mod_cast h2
  · have h1 := hW.charge.1.2.2 (S.map ⟨warm_idx, hidx⟩)
    have e : {ω | ∀ a ∈ S.map ⟨warm_idx, hidx⟩, 0 < W.BA ω a} =
        {ω | ∀ a ∈ S, 0 < W.BA ω (warm_idx a)} := by
      ext ω
      simp only [Finset.forall_mem_map, Function.Embedding.coeFn_mk]
    rw [e] at h1
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Finset.card_map] at h1
    refine h1.trans (ENNReal.ofReal_le_one.2 (pow_le_one₀ (Real.rpow_nonneg hu0.le _) ?_))
    exact Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)

end Lift

/-- A bound of the operator norm holds with every larger number, as for the gap (A) [eq:gap]. -/
private theorem warm_opNorm_mono {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ}
    (h : OpNormLe M s) (hs : 0 ≤ s) (hst : s ≤ t) : OpNormLe M t := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The state at the first node of an interval of §15.1 [sub:continuation-1] that starts at the
node `kw` is the state of its start potential at that node. -/
private theorem warm_first {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) {g : GridNodes n} {u E : ℝ} {n₀ kw : ℕ}
    (hg : L.g = g) (hk : L.k₀ = kw) (hγ : L.γ = 1 / u) (hE : L.E = E)
    (hz : L.z₀ = nativeX g (1 / u) n₀ kw) (ω : GridSpace (Site l) n Ωs) :
    L.dat ω 0 = nodeSt g u E n₀ (L.H0 ω) kw ω ∧ (L.z₀ ω, L.t 0) = nodePt g u n₀ kw ω := by
  have h2 : (L.z₀ ω, L.t 0) = nodePt g u n₀ kw ω := by
    simp only [Run.t, nodePt, hg, hk, hz, add_zero]
  refine ⟨?_, h2⟩
  have h1 : L.dat ω 0 = stateData' (L.H0 ω) L.E L.γ (L.z₀ ω, L.t 0) := by
    simp only [Run.dat, Run.st, frozenSeq]
  rw [h1, h2]
  unfold nodeSt
  rw [hE, hγ]

/-- The physical state of the point of §23.3 [sub:warm-lift-3], by its operator and its data. -/
private theorem warm_dat {l l' n : ℕ} [NeZero l] [NeZero l'] {Ωs : Fin (n + 1) → Type}
    (P : LiftData l l') (g : GridNodes n) {u E : ℝ} (n₀ kw : ℕ) (ω : GridSpace (Site l) n Ωs)
    {H : Matrix (Site l) (Site l) ℂ} (hH : P.base = H) (hE : 4 - P.d = E) (hu : P.u = u)
    (hX : P.X = nativeX g (1 / u) n₀ kw ω) (ht : liftTime P.u P.h = gridTime g kw) :
    P.dat = nodeSt g u E n₀ H kw ω := by
  unfold LiftData.dat nodeSt nodePt
  rw [hH, hE, ht, hX, hu]

/-- The warm host on the physical lattice, §25.3 [sub:common-path-3], in the order of constants of
§25.1 [sub:common-path-1]: the low record `c` is fixed before the high order `k`, and only `C_k`
depends on `k`. On an event of the past of `s_w` with failure at most `e^{−aT}` the residual is a
sum over tiles, the state has the entrance record with the logarithm `C₀ log u` of the entries,
`y` lies between two constants, and (17.3) [eq:W3] holds on all lists. -/
theorem warm_start (hE : EdgeListsStmt) (a ρ₀ Clab : ℝ) (ha : 0 < a) (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 32)
    (hlab : 0 < Clab) (low : Finset ℕ) (hlow : 0 ∈ low ∧ 60 ∈ low ∧ ∀ j ∈ low, j = 0 ∨ 60 ≤ j) :
    ∃ (c : LegLow) (κ Ca C₀ B Y d₀ : ℝ), c.Ok ∧ c.low = low ∧ c.ρ₀ = ρ₀ ∧ c.Clab = Clab ∧
      c.qin = 5 / 8 ∧ 1 ≤ c.aH ∧ (1 / 16 ≤ c.ym ∧ c.Yp ≤ 1) ∧ 3 ≤ κ ∧ 0 ≤ Ca ∧ 0 < C₀ ∧ 1 ≤ B ∧
      1 ≤ Y ∧ 0 < d₀ ∧ ∀ k : ℕ, ∃ Ck : ℝ,
    ∀ e₀ cs Cs CL Cl : ℝ, 0 < e₀ → 0 < cs → 0 < Cs → 0 < CL → 0 ≤ Cl →
    ∃ c' u₀ : ℝ, 0 < c' ∧ ∀ (u M dd h : ℝ) (l : ℕ) [NeZero l], u₀ ≤ u →
    PhysScale 1 d₀ u (upT u) M dd h l → ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ)
      (S : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ), ListFam h u B cs Cs CL Cl kk S →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ i, MeasurableSpace (Ωs i)] (P : ∀ i, Measure (Ωs i))
      [∀ i, IsProbabilityMeasure (P i)] (g : GridNodes n) (n₀ kw : ℕ), n₀ ≤ kw →
      physTime g h n₀ = 0 → HasSeeds P g u h kw →
    ∃ (kt : ℕ) (_ : NeZero kt) (Fa : TileIndex kt kt → Finset (Site l))
      (R : GridSpace (Site l) n Ωs → TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
      (BA : GridSpace (Site l) n Ωs → TileIndex kt kt → ℝ) (A : Set (GridSpace (Site l) n Ωs))
      (m₀ : ℂ) (G : CellGrid l),
      TileSum (gridPast kw) (gridMeasure P) κ Ca u h (upT u) A Fa R BA ∧
      gridMeasure P Aᶜ ≤ ENNReal.ofReal (Real.exp (-(a * upT u))) ∧
      (c.ym ≤ m₀.im ∧ m₀.im ≤ c.Yp) ∧
      ∀ ω ∈ A, nodePt g u n₀ kw ω ∈ rootDomain' (tileOp (R ω) Finset.univ) (4 - dd) (1 / u) ∧
        StateRec c k Ck (C₀ * Real.log u) e₀ m₀ G
          (nodeSt g u (4 - dd) n₀ (tileOp (R ω) Finset.univ) kw ω) ∧
        (∀ x, Y⁻¹ ≤ (nodeSt g u (4 - dd) n₀ (tileOp (R ω) Finset.univ) kw ω).y x ∧
          (nodeSt g u (4 - dd) n₀ (tileOp (R ω) Finset.univ) kw ω).y x ≤ Y) ∧
        ∀ i, GramCount (nodeSt g u (4 - dd) n₀ (tileOp (R ω) Finset.univ) kw ω) (S i) c' := by
  obtain ⟨C₀, B, d₀, CP, hC₀, hB, hd₀, -, Ck₀, b', B', hb', -, H⟩ :=
    warm_entrance' hE 1 a one_pos ha low hlow
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (1 / 16) (b' / 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := hηdef ▸ lt_min (by norm_num) (half_pos hb')
  have hη1 : η ≤ 1 / 16 := hηdef ▸ min_le_left _ _
  have hη2 : η < b' := (hηdef ▸ min_le_right _ _ : η ≤ b' / 2).trans_lt (half_lt_self hb')
  obtain ⟨hOk, H⟩ := H ρ₀ Clab η hρ.1 hρ.2 hlab hη0 (lt_min (by linarith) hη2)
  obtain ⟨cl, hcl⟩ : ∃ cl : LegLow, cl = { (glueLow ρ₀ b' B' Clab 1 low
    fun j => max 1 (Ck₀ j)).lifted η with qin := 5 / 8 } := ⟨_, rfl⟩
  have c1 : cl.low = low := by rw [hcl]; simp only [LegLow.lifted, glueLow]
  have c2 : cl.ρ₀ = ρ₀ := by rw [hcl]; simp only [LegLow.lifted, glueLow]
  have c3 : cl.Clab = Clab := by rw [hcl]; simp only [LegLow.lifted, glueLow]
  have c4 : cl.qin = 5 / 8 := by rw [hcl]
  have c5 : cl.aH = 1 := by rw [hcl]; simp only [LegLow.lifted]
  have c6 : cl.ym = 1 / 8 - η := by rw [hcl]; simp only [LegLow.lifted, glueLow]
  have c7 : cl.Yp = 1 / 2 + η := by rw [hcl]; simp only [LegLow.lifted, glueLow]
  have hclOk : cl.Ok := by
    rw [hcl]
    exact ⟨⟨by norm_num, by norm_num⟩, hOk.side, hOk.form, hOk.part, hOk.center, hOk.lab,
      hOk.orders⟩
  have hgap : ((glueLow ρ₀ b' B' Clab 1 low fun j => max 1 (Ck₀ j)).lifted η).qin = 1 / 2 + η := by
    simp only [LegLow.lifted, glueLow]
  have hb200 : (200 : ℝ) ≤ gluePow B := by unfold gluePow; norm_num; linarith
  refine ⟨cl, gluePow B + 1, chargeMax a, C₀, B, 32, d₀, hclOk, c1, c2, c3, c4, c5.ge,
    ⟨by rw [c6]; linarith, by rw [c7]; linarith⟩, by linarith,
    by unfold chargeMax; linarith, hC₀, hB, by norm_num, hd₀, fun k => ?_⟩
  obtain ⟨Mo, Ck, -, -, H⟩ := H {k}
  refine ⟨Ck k + 1, fun e₀ cs Cs CL Cl he hcs hCs hCL hCl => ?_⟩
  obtain ⟨c', u₀, hc', H⟩ := H (e₀ / 2) 1 cs Cs CL Cl (half_pos he) one_pos hcs hCs hCL hCl
  obtain ⟨ut, -, Ht⟩ := glue_tiles 1 B one_pos (by linarith)
  refine ⟨c', max u₀ (max ut (max (6 / e₀) 32)), hc', ?_⟩
  intro u M dd h l _ hu hph ι _ kk S hS n Ωs _ P _ g n₀ kw hn h0 hs
  have hu0' : u₀ ≤ u := (le_max_left _ _).trans hu
  have hu' := (le_max_right _ _).trans hu
  have hut : ut ≤ u := (le_max_left _ _).trans hu'
  have hu' := (le_max_right _ _).trans hu'
  have hue : 6 / e₀ ≤ u := (le_max_left _ _).trans hu'
  have hu32 : 32 ≤ u := (le_max_right _ _).trans hu'
  have hu0 : 0 < u := by linarith
  have hu1 : 1 < u := by linarith
  have hh : 0 < h :=
    pos_of_mul_pos_left ((Real.exp_pos _).trans_le hph.side.1) (Nat.cast_nonneg _)
  obtain ⟨S₁, hX⟩ := native_past (l := l) P g hu1 hh hn h0 hs
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := Assign.run_grid_prob P
  obtain ⟨l', _, W, ⟨w1, w2, w3⟩, hW, hGe, hGr, hL⟩ :=
    H u (upT u) M dd h l hu0' hph ι kk S hS n Ωs P kw _ S₁ hX
  have hmap := hGe.map.1
  have hT : 0 < upT u := (Real.sqrt_pos.2 hu0).trans_le hph.clock.1
  have t1 := Ht u (upT u) W.h' l' hut hph.clock.1 hph.clock.2 (w1 ▸ hGe.mesh.1) hGe.mesh.2
    (by rw [← hmap.side, w3]; exact hph.side.1) (by rw [← hmap.side, w3]; exact hph.side.2)
  have hkc : W.k = glueCount u B l' := by rw [hGe.count.1, w1]
  rw [← hkc] at t1
  obtain ⟨k1, k2, -, k4, k5⟩ := t1
  have hk : 1 ≤ W.k := by
    have : (1 : ℝ) ≤ (W.k : ℝ) := by linarith
    exact_mod_cast this
  have : NeZero W.k := ⟨by omega⟩
  have hsum := warm_tileSum W hW hGe hB (w1 ▸ hu32) hk (by omega) (w1 ▸ k4) (w1 ▸ k5)
  rw [w1, w3] at hsum
  have hA : W.A.Nonempty := by
    by_contra hc
    have a1 := hW.event.2
    rw [Set.not_nonempty_iff_eq_empty.1 hc, Set.compl_empty, measure_univ] at a1
    have a2 : Real.exp (-(a * upT u)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos ha hT))
    exact absurd a1 (not_le.2 (ENNReal.ofReal_lt_one.2 a2))
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1.le
  have htime : liftTime u h = gridTime g kw := by
    have := hs.1
    unfold physTime at this
    unfold liftTime
    linarith
  obtain ⟨L, hLdef⟩ : ∃ L : Leg l n Ωs, L =
      { E := 4 - W.d, γ := 1 / u, gp := ⟨1, 1, 1, 1, 1⟩, g := g, x := 1, k₀ := kw,
        z₀ := nativeX g (1 / u) n₀ kw, H0 := fun ω => (W.pt (nativeX g (1 / u) n₀ kw) ω).base,
        nT := 1, Ng := 1, p := 1, bi := C₀ * Real.log u, bs := 0, ei := e₀,
        m₀ := W.m + (liftShift W.h W.h' : ℂ), part := liftCells W.a₀ W.part,
        Gs := fun _ => liftCells W.a₀ W.part, cut := ∅, lab := id, Hev := Set.univ, A := W.A } :=
    ⟨_, rfl⟩
  have l1 : L.g = g := by rw [hLdef]
  have l2 : L.k₀ = kw := by rw [hLdef]
  have l3 : L.γ = 1 / u := by rw [hLdef]
  have l4 : L.E = 4 - W.d := by rw [hLdef]
  have l5 : L.z₀ = nativeX g (1 / u) n₀ kw := by rw [hLdef]
  have l6 : ∀ ω, L.H0 ω = (W.pt (nativeX g (1 / u) n₀ kw) ω).base := fun ω => by rw [hLdef]
  have l7 : L.A = W.A := by rw [hLdef]
  have l8 : L.bi = C₀ * Real.log u := by rw [hLdef]
  have l9 : L.ei = e₀ := by rw [hLdef]
  have l10 : L.m₀ = W.m + (liftShift W.h W.h' : ℂ) := by rw [hLdef]
  have l11 : L.part = liftCells W.a₀ W.part := by rw [hLdef]
  have hLu : L.uSize = u := by
    unfold Leg.uSize
    rw [l3]
    exact one_div_one_div u
  have htL : ∀ ω, (L.z₀ ω, L.t 0) = nodePt g u n₀ kw ω ∧
      L.dat ω 0 = nodeSt g u (4 - W.d) n₀ (L.H0 ω) kw ω := fun ω =>
    ⟨(warm_first L l1 l2 l3 l4 l5 ω).2, (warm_first L l1 l2 l3 l4 l5 ω).1⟩
  have hAt : L.AtWarm (nativeX g (1 / u) n₀ kw) W C₀ (e₀ / 2) := by
    refine ⟨⟨by rw [l3]; exact one_div_pos.2 hu0, hLu.trans w1.symm, ?_, l4⟩, ⟨l7, hA⟩,
      fun ω _ => ⟨by rw [l5], l6 ω⟩, l11, ?_, ?_⟩
    · have : L.t 0 = gridTime g kw := by simp only [Run.t, l1, l2, add_zero]
      rw [this, w1, w3, htime]
    · rw [l10, w1]
      have : W.m + (liftShift W.h W.h' : ℂ) - W.m - (liftShift W.h W.h' : ℂ) = 0 := by ring
      rw [this, norm_zero]
      positivity
    · rw [w1, l8, l9]
      refine ⟨le_rfl, ?_⟩
      have a1 : 3 / u ≤ e₀ / 2 := by
        rw [div_le_iff₀ hu0]
        rw [div_le_iff₀ he] at hue
        linarith
      linarith
  obtain ⟨hLow, hHigh⟩ := hL L hAt
  have hHigh := hHigh k (Finset.mem_singleton_self k)
  have hbase : ∀ ω, L.H0 ω = tileOp (warm_res W ω) Finset.univ := fun ω => by
    rw [l6]
    exact warm_base W hk _ ω (hW.tiles ω)
  have hfail := hW.event.2
  refine ⟨W.k, this, warm_reg W, warm_res W, fun ω a => W.BA ω (warm_idx a), W.A, L.m₀, L.part,
    hsum, hfail, ⟨?_, ?_⟩, fun ω hω => ?_⟩
  · refine le_of_eq_of_le ?_ hLow.center.1
    rw [c6]
    simp only [LegLow.lifted, glueLow]
  · refine hLow.center.2.trans_eq ?_
    rw [c7]
    simp only [LegLow.lifted, glueLow]
  have hLA : ω ∈ L.A := l7 ▸ hω
  have hd : L.dat ω 0 = nodeSt g u (4 - dd) n₀ (tileOp (warm_res W ω) Finset.univ) kw ω := by
    rw [(htL ω).2, hbase, w2]
  have hdat : (W.pt (nativeX g (1 / u) n₀ kw) ω).dat =
      nodeSt g u (4 - dd) n₀ (tileOp (warm_res W ω) Finset.univ) kw ω := by
    refine warm_dat _ g n₀ kw ω (warm_base W hk _ ω (hW.tiles ω)) ?_ w1 ?_ ?_
    · simp only [GlueObj.pt, GluePar.point, w2]
    · simp only [GlueObj.pt, GluePar.point]
    · simp only [GlueObj.pt, GluePar.point, w1, w3]
      exact htime
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun x => ?_, fun i => ?_⟩
  · have := hLow.root ω hLA
    rwa [(htL ω).1, hbase, l4, l3, w2] at this
  · rw [← hd, c4]
    have h1 := hLow.gap ω hLA
    rw [hgap] at h1
    exact warm_opNorm_mono h1 (by linarith) (by linarith)
  · rw [← hd, ← l8]
    exact hLow.cap ω hLA
  · rw [← hd, ← l9, c2]
    have h1 := hLow.emp ω hLA
    simpa only [LegLow.lifted, glueLow] using h1
  · rw [← hd]
    have h1 := hLow.part_cmp ω hLA
    rw [hcl]
    exact h1
  · rw [← hd]
    have h1 := hLow.form ω hLA
    rw [hcl]
    exact h1
  · rw [← hd]
    intro j hj
    have h1 := hLow.moments ω hLA j (by rw [hcl] at hj; exact hj)
    rw [hcl]
    exact h1
  · rw [← hd]
    exact hHigh ω hLA
  · rw [← hdat]
    have h1 := hGe.field ω hω x
    refine ⟨le_trans ?_ h1.1, h1.2.trans (by norm_num)⟩
    norm_num
  · rw [← hdat]
    exact hGr ω hω i

/-- A tile sum gives the crude bound of the operator and the perturbation of §24.1
[sub:native-legs-1] for every set of surviving tiles, with the power `2κ + 1`, §25.4
[sub:common-path-4]. -/
theorem tileOp_pert (κ Ca : ℝ) (hκ : 0 ≤ κ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l kt : ℕ) [NeZero l] [NeZero kt] (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω]
      (μ : Measure Ω) (u h E : ℝ) (A : Set Ω) (Fa : TileIndex kt kt → Finset (Site l))
      (R : Ω → TileIndex kt kt → Matrix (Site l) (Site l) ℂ) (BA : Ω → TileIndex kt kt → ℝ),
      NatScale ε l u h E (upT u) → TileSum mp μ κ Ca u h (upT u) A Fa R BA →
      ∀ (ω : Ω) (X : Finset (TileIndex kt kt)), BaseMat (tileOp (R ω) X) 1 ((l : ℝ) ^ 2) ∧
        RowPert (2 * κ + 1) u h (upT u) 0 (tileOp (R ω) X - Anderson2D.hopping l) 0 := by
  obtain ⟨εp, hεp, HP⟩ := blockSum_pert κ hκ
  obtain ⟨C, -, HM⟩ := blockSum_mass
  have hε : 0 < min εp (1 / (κ + 1)) := lt_min hεp (by positivity)
  refine ⟨_, hε, ?_⟩
  intro l kt _ _ Ω mp _ μ u h E A Fa R BA hs hR ω X
  have hu1 : 1 ≤ u := hs.base.size
  have hu0 : 0 < u := by linarith
  have hh := hs.base.mesh
  obtain ⟨nl, cg, Bl, hB, hsum⟩ := hR.layers ω X
  have hblock : blockSum cg Bl (fun _ => Finset.univ) = ∑ a ∈ X, R ω a := by
    rw [hsum]
    unfold blockSum
    refine Finset.sum_congr rfl fun j _ => ?_
    ext x y
    simp
  have hop : tileOp (R ω) X = Anderson2D.hopping l - blockSum cg Bl fun _ => Finset.univ := by
    unfold tileOp
    rw [hblock]
  have hs' : NatScale εp l u h E (upT u) := by
    have hT : 0 ≤ upT u := by unfold upT; positivity
    refine ⟨hs.base, (one_div_le_one_div_of_le hε (min_le_left _ _)).trans hs.large,
      hs.log_small.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hT),
      hs.clock.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu0.le), hs.side⟩
  have hP := HP l u h E (upT u) nl cg Bl (fun _ => Finset.univ) hs' hB
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hBR : RealSym (blockSum cg Bl fun _ => Finset.univ) := by
      have h1 := hP.real
      refine ⟨by simpa using h1.1.neg, fun x y => ?_⟩
      have := h1.2 x y
      rwa [Matrix.neg_apply, Complex.neg_im, neg_eq_zero] at this
    have hA : RealSym (Anderson2D.hopping l) := Probe.realSym_hopping
    rw [hop]
    refine ⟨hA.1.sub hBR.1, fun x y => ?_⟩
    rw [Matrix.sub_apply, Complex.sub_im, hA.2, hBR.2, sub_zero]
  · have hT32 : 32 ≤ upT u := by
      have := Real.one_le_rpow hu1 (show (0 : ℝ) ≤ 0.9 by norm_num)
      unfold upT
      linarith
    have hκT : κ * Real.log u ≤ upT u := by
      have h1 : Real.log u ≤ 1 / (κ + 1) * upT u :=
        hs.log_small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h1
      have := Real.log_nonneg hu1
      nlinarith
    have hl : Real.exp (4 * upT u) ≤ (l : ℝ) :=
      hs.side.1.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hh.2)
    have hK : u ^ κ ≤ Real.exp (upT u) := by
      rw [Real.rpow_def_of_pos hu0, mul_comm]
      exact Real.exp_le_exp.2 hκT
    have hK0 : 0 ≤ u ^ κ := Real.rpow_nonneg hu0.le _
    have hB1 := (HM l h (u ^ κ) nl cg Bl (fun _ => Finset.univ) hh.1 hh.2
      (le_trans one_le_two hs.base.side) hB).1
    have hA1 : OpNormLe (Anderson2D.hopping l) 4 := Stage.BorelJoinStep_hopping
    intro v
    have key : ∑ a, ‖(tileOp (R ω) X *ᵥ v) a‖ ^ 2 ≤
        2 * (∑ a, ‖(Anderson2D.hopping l *ᵥ v) a‖ ^ 2) +
          2 * ∑ a, ‖((blockSum cg Bl fun _ => Finset.univ) *ᵥ v) a‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hop, Matrix.sub_mulVec, Pi.sub_apply]
      have h1 := norm_sub_le ((Anderson2D.hopping l *ᵥ v) x)
        (((blockSum cg Bl fun _ => Finset.univ) *ᵥ v) x)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖(Anderson2D.hopping l *ᵥ v) x‖ -
        ‖((blockSum cg Bl fun _ => Finset.univ) *ᵥ v) x‖)]
    have hv : 0 ≤ ∑ a, ‖v a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hK2 : (u ^ κ) ^ 2 * h ^ 2 ≤ Real.exp (upT u) ^ 2 := by
      have h1 : h ^ 2 ≤ 1 := pow_le_one₀ hh.1.le hh.2
      exact (mul_le_of_le_one_right (sq_nonneg _) h1).trans (pow_le_pow_left₀ hK0 hK 2)
    have hK4 : ((u ^ κ) ^ 2 * h ^ 2) ^ 2 ≤ Real.exp (upT u) ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hK2 2
      rwa [← pow_mul] at this
    have hsmall : 2 * 4 ^ 2 + 2 * ((u ^ κ) ^ 2 * h ^ 2) ^ 2 ≤
        (((l : ℝ) ^ 2) ^ (1 : ℝ)) ^ 2 := by
      rw [Real.rpow_one, ← pow_mul]
      have e1 := pow_le_pow_left₀ (Real.exp_pos _).le hl 4
      have e2 : Real.exp (4 * upT u) ^ 4 = Real.exp (upT u) ^ 4 * Real.exp (upT u) ^ 12 := by
        rw [← pow_add, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      have e3 : 33 ≤ Real.exp (upT u) := by
        have := Real.add_one_le_exp (upT u)
        linarith
      have e4 : 1 ≤ Real.exp (upT u) ^ 4 := one_le_pow₀ (by linarith)
      have e5 : 34 ≤ Real.exp (upT u) ^ 12 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) e3 12)
      have e6 := mul_le_mul_of_nonneg_left e5
        (show (0 : ℝ) ≤ Real.exp (upT u) ^ 4 by positivity)
      rw [e2] at e1
      rw [show 2 * 2 = 4 by norm_num]
      linarith
    have a1 := hA1 v
    have a2 := hB1 v
    have a3 := mul_le_mul_of_nonneg_right hsmall hv
    linarith
  · have e : tileOp (R ω) X - Anderson2D.hopping l = -blockSum cg Bl fun _ => Finset.univ := by
      rw [hop]
      abel
    rw [e]
    refine ⟨hP.real, hP.total, hP.rows, fun x y hxy => hP.range x y ?_, hP.point, hP.apart⟩
    exact (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)).trans_lt hxy

end AndersonEdge
