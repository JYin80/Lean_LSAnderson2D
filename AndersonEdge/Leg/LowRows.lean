module

public import AndersonEdge.Leg.Record
public import AndersonEdge.Leg.Labels

/-!
# The low rows

§15.5 [sub:continuation-5], first paragraph: with constant ceilings, the rows at the labels stay
below half of their ceilings, and all rows below three quarters of them.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

/-! ## Deterministic block argument -/

section Det

/-- The block argument of §15.5 [sub:continuation-5] for one real sequence: if `X` starts below
`θ`, moves by at most `Δ(−cX + b)` plus errors `e`, block increments `L` (each at most `2r`) and
martingale increments `N`, and `cθ − b ≥ r`, then `X ≤ θ + δb + ε_e + 2ε_N + 5r` up to `K`. -/
private theorem lm_cross (K : ℕ) (X t e L N : ℕ → ℝ) (c b θ r εe εN δ : ℝ)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hr : 0 ≤ r) (hκ : r ≤ c * θ - b) (hδ : 0 ≤ δ)
    (ht : ∀ k < K, 0 ≤ t (k + 1) - t k ∧ t (k + 1) - t k ≤ δ)
    (hX0 : X 0 ≤ θ) (hXnn : ∀ k ≤ K, 0 ≤ X k)
    (hstep : ∀ k < K, X (k + 1) - X k ≤
      (t (k + 1) - t k) * (-c * X k + b) + e k + L k + (N (k + 1) - N k))
    (he : ∀ m' m, m' ≤ m → m ≤ K → ∑ k ∈ Finset.Ico m' m, e k ≤ εe)
    (hN : ∀ m ≤ K, |N m| ≤ εN) (hL1 : ∀ k < K, L k ≤ 2 * r)
    (hL : ∀ m' m, m' ≤ m → m ≤ K → ∑ k ∈ Finset.Ico m' m, L k ≤ r * (t m - t m') + 3 * r) :
    ∀ m ≤ K, X m ≤ θ + δ * b + εe + 2 * εN + 5 * r := by
  classical
  intro m hm
  have hεe : 0 ≤ εe := by simpa using he 0 0 le_rfl (Nat.zero_le K)
  have hεN : 0 ≤ εN := (abs_nonneg _).trans (hN 0 (Nat.zero_le K))
  set m' := Nat.findGreatest (fun k => X k ≤ θ) m with hm'
  have hm'm : m' ≤ m := Nat.findGreatest_le m
  have hXm' : X m' ≤ θ := Nat.findGreatest_spec (P := fun k => X k ≤ θ) (Nat.zero_le m) hX0
  have hgt : ∀ k, m' < k → k ≤ m → θ < X k := fun k h1 h2 =>
    lt_of_not_ge (Nat.findGreatest_is_greatest h1 h2)
  rcases hm'm.eq_or_lt with heq | hlt
  · rw [← heq]
    have : 0 ≤ δ * b := mul_nonneg hδ hb
    linarith
  -- telescoping sums over `[m', m)`
  have htel : ∀ (f : ℕ → ℝ) (p q : ℕ), p ≤ q →
      ∑ k ∈ Finset.Ico p q, (f (k + 1) - f k) = f q - f p := by
    intro f p q hpq
    rw [Finset.sum_Ico_eq_sub _ hpq, Finset.sum_range_sub, Finset.sum_range_sub]
    ring
  have hsum : X m - X m' ≤ ∑ k ∈ Finset.Ico m' m,
      ((t (k + 1) - t k) * (-c * X k + b) + e k + L k + (N (k + 1) - N k)) := by
    rw [← htel X m' m hlt.le]
    exact Finset.sum_le_sum fun k hk => hstep k (by have := (Finset.mem_Ico.1 hk).2; omega)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    htel N m' m hlt.le] at hsum
  -- the drift part
  have hd0 : (t (m' + 1) - t m') * (-c * X m' + b) ≤ δ * b := by
    obtain ⟨h1, h2⟩ := ht m' (by omega)
    have hX := hXnn m' (by omega)
    have : -c * X m' + b ≤ b := by nlinarith
    calc (t (m' + 1) - t m') * (-c * X m' + b) ≤ (t (m' + 1) - t m') * b :=
          mul_le_mul_of_nonneg_left this h1
      _ ≤ δ * b := mul_le_mul_of_nonneg_right h2 hb
  have hd1 : ∑ k ∈ Finset.Ico (m' + 1) m, (t (k + 1) - t k) * (-c * X k + b) ≤
      (b - c * θ) * (t m - t (m' + 1)) := by
    rw [← htel t (m' + 1) m hlt, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
    obtain ⟨h1, -⟩ := ht k (by omega)
    have hX := hgt k (by omega) hk2.le
    have : -c * X k + b ≤ b - c * θ := by nlinarith
    calc (t (k + 1) - t k) * (-c * X k + b) ≤ (t (k + 1) - t k) * (b - c * θ) :=
          mul_le_mul_of_nonneg_left this h1
      _ = (b - c * θ) * (t (k + 1) - t k) := mul_comm _ _
  have hdrift : ∑ k ∈ Finset.Ico m' m, (t (k + 1) - t k) * (-c * X k + b) ≤
      δ * b + (b - c * θ) * (t m - t (m' + 1)) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    linarith
  have hLs : ∑ k ∈ Finset.Ico m' m, L k ≤ 2 * r + (r * (t m - t (m' + 1)) + 3 * r) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    exact add_le_add (hL1 m' (by omega)) (hL (m' + 1) m hlt hm)
  -- the time between `m' + 1` and `m` is nonnegative
  have htm : 0 ≤ t m - t (m' + 1) := by
    rw [← htel t (m' + 1) m hlt]
    exact Finset.sum_nonneg fun k hk => (ht k (by have := (Finset.mem_Ico.1 hk).2; omega)).1
  have hE := he m' m hlt.le hm
  have hNm := abs_le.1 (hN m hm)
  have hNm' := abs_le.1 (hN m' (by omega))
  have hk1 : (b - c * θ + r) * (t m - t (m' + 1)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) htm
  have e1 : (b - c * θ) * (t m - t (m' + 1)) + r * (t m - t (m' + 1)) =
      (b - c * θ + r) * (t m - t (m' + 1)) := by ring
  linarith

/-- A single block increment is at most `2r`: it is the difference of two initial pieces of
its block. -/
private theorem lm_blockOne (K : ℕ) (L : ℕ → ℝ) (r : ℝ) (u B : ℕ → ℕ)
    (hB : ∀ k ≤ K, u (B k) ≤ k ∧ k < u (B k + 1))
    (hblk : ∀ k ≤ K, ∀ k', u (B k) ≤ k' → k' ≤ u (B k + 1) →
      |∑ j ∈ Finset.Ico (u (B k)) k', L j| ≤ r) :
    ∀ k < K, L k ≤ 2 * r := by
  intro k hk
  obtain ⟨h1, h2⟩ := hB k hk.le
  have e : L k = (∑ j ∈ Finset.Ico (u (B k)) (k + 1), L j) -
      ∑ j ∈ Finset.Ico (u (B k)) k, L j := by
    rw [Finset.sum_Ico_succ_top h1]
    ring
  rw [e]
  have a1 := (abs_le.1 (hblk k hk.le (k + 1) (by omega) h2)).2
  have a2 := (abs_le.1 (hblk k hk.le k h1 h2.le)).1
  linarith

/-- The sum of block increments over `[m', m)`: with nodes in blocks `B k` of unit time and the
increment over every initial piece of a block at most `r`, the sum is at most
`r(t_m − t_{m'}) + 3r`. -/
private theorem lm_blockSum (K : ℕ) (L t : ℕ → ℝ) (i r : ℝ) (u B : ℕ → ℕ) (hr : 0 ≤ r)
    (hu : Monotone u) (hB : ∀ k ≤ K, u (B k) ≤ k ∧ k < u (B k + 1))
    (hBt : ∀ k ≤ K, (B k : ℝ) ≤ t k - i ∧ t k - i < B k + 1)
    (hmono : ∀ k k', k ≤ k' → k' ≤ K → t k ≤ t k')
    (hblk : ∀ b ≤ B K, ∀ k, u b ≤ k → k ≤ u (b + 1) →
      |∑ j ∈ Finset.Ico (u b) k, L j| ≤ r) :
    ∀ m' m, m' ≤ m → m ≤ K → ∑ k ∈ Finset.Ico m' m, L k ≤ r * (t m - t m') + 3 * r := by
  intro m' m hm'm hmK
  set s : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, L j with hs
  have hIco : ∀ p q, p ≤ q → ∑ j ∈ Finset.Ico p q, L j = s q - s p := fun p q h =>
    Finset.sum_Ico_eq_sub _ h
  have hBle : ∀ k ≤ K, B k ≤ B K := by
    intro k hk
    have h1 := (hBt k hk).1
    have h2 := (hBt K le_rfl).2
    have h3 := hmono k K hk le_rfl
    have : (B k : ℝ) < B K + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hBmono : B m' ≤ B m := by
    have h1 := (hBt m' (hm'm.trans hmK)).1
    have h2 := (hBt m hmK).2
    have h3 := hmono m' m hm'm hmK
    have : (B m' : ℝ) < B m + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  -- the three pieces
  have hp1 : |s m - s (u (B m))| ≤ r := by
    obtain ⟨h1, h2⟩ := hB m hmK
    rw [← hIco _ _ h1]
    exact hblk (B m) (hBle m hmK) m h1 h2.le
  have hp3 : |s (u (B m')) - s m'| ≤ r := by
    obtain ⟨h1, h2⟩ := hB m' (hm'm.trans hmK)
    rw [abs_sub_comm, ← hIco _ _ h1]
    exact hblk (B m') (hBle m' (hm'm.trans hmK)) m' h1 h2.le
  have hp2 : s (u (B m)) - s (u (B m')) ≤ r * ((B m : ℝ) - B m') := by
    have htel : ∑ b ∈ Finset.Ico (B m') (B m), (s (u (b + 1)) - s (u b)) =
        s (u (B m)) - s (u (B m')) := by
      rw [Finset.sum_Ico_eq_sub _ hBmono, Finset.sum_range_sub (fun k => s (u k)),
        Finset.sum_range_sub (fun k => s (u k))]
      ring
    rw [← htel]
    calc ∑ b ∈ Finset.Ico (B m') (B m), (s (u (b + 1)) - s (u b))
        ≤ ∑ _b ∈ Finset.Ico (B m') (B m), r := by
          refine Finset.sum_le_sum fun b hb => ?_
          obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.1 hb
          have hub : u b ≤ u (b + 1) := hu (Nat.le_succ b)
          rw [← hIco _ _ hub]
          exact (le_abs_self _).trans (hblk b ((hb2.le.trans (hBle m hmK)).trans' (by omega))
            (u (b + 1)) hub le_rfl)
      _ = r * ((B m : ℝ) - B m') := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hBmono, mul_comm]
  have hcount : (B m : ℝ) - B m' ≤ t m - t m' + 1 := by
    have h1 := (hBt m hmK).1
    have h2 := (hBt m' (hm'm.trans hmK)).2
    linarith
  rw [hIco _ _ hm'm]
  have e : s m - s m' = (s m - s (u (B m))) + (s (u (B m)) - s (u (B m'))) +
      (s (u (B m')) - s m') := by ring
  rw [e]
  have h1 := (abs_le.1 hp1).2
  have h3 := (abs_le.1 hp3).2
  have h4 : r * ((B m : ℝ) - B m') ≤ r * (t m - t m' + 1) := mul_le_mul_of_nonneg_left hcount hr
  linarith

/-- The unit blocks of a nondecreasing node time `t` on `[0, K]` from `t₀ = i`: block starts
`u_b` (the first node with time `≥ i + b`, or `K + 1`), with `k < u_b` iff `t_k < i + b`. -/
private theorem lm_blocks (K : ℕ) (t : ℕ → ℝ) (i : ℝ) (ht0 : t 0 = i)
    (hmono : ∀ k k', k ≤ k' → k' ≤ K → t k ≤ t k') :
    ∃ u : ℕ → ℕ, Monotone u ∧ u 0 = 0 ∧ (∀ b, u b ≤ K + 1) ∧
      ∀ b k, k ≤ K → (k < u b ↔ t k < i + b) := by
  set S : ℕ → Set ℕ := fun b => {k | K < k ∨ i + b ≤ t k} with hS
  have hne : ∀ b, (S b).Nonempty := fun b => ⟨K + 1, Or.inl (Nat.lt_succ_self K)⟩
  refine ⟨fun b => sInf (S b), fun b b' hbb' => ?_, ?_, fun b => Nat.sInf_le (Or.inl
    (Nat.lt_succ_self K)), fun b k hk => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine le_csInf (hne b') fun k hk => Nat.sInf_le ?_
    rcases hk with hk | hk
    · exact Or.inl hk
    · refine Or.inr (le_trans ?_ hk)
      have : (b : ℝ) ≤ b' := by exact_mod_cast hbb'
      linarith
  · refine Nat.eq_zero_of_le_zero (Nat.sInf_le (Or.inr ?_))
    simp [ht0]
  · by_contra hc
    exact Nat.notMem_of_lt_sInf h (Or.inr (le_of_not_gt hc))
  · by_contra hc
    have hmem := Nat.sInf_mem (hne b)
    have hle : sInf (S b) ≤ k := le_of_not_gt hc
    rcases hmem with h1 | h1
    · omega
    · have := hmono _ _ hle hk
      linarith

/-- Shifting a sum over `[k₀ + p, k₀ + q)` to `[p, q)`. -/
private theorem lm_sum_shift (f : ℕ → ℝ) (k₀ p q : ℕ) :
    ∑ j ∈ Finset.Ico (k₀ + p) (k₀ + q), f j = ∑ m ∈ Finset.Ico p q, f (k₀ + m) := by
  rw [add_comm k₀ p, add_comm k₀ q, ← Finset.sum_Ico_add']
  exact Finset.sum_congr rfl fun m _ => by rw [add_comm]

/-- Telescoping over `[p, q)`. -/
private theorem lm_tel (f : ℕ → ℝ) {p q : ℕ} (h : p ≤ q) :
    ∑ k ∈ Finset.Ico p q, (f (k + 1) - f k) = f q - f p := by
  rw [Finset.sum_Ico_eq_sub _ h, Finset.sum_range_sub, Finset.sum_range_sub]
  ring

end Det

/-! ## Grid steps, measurability and the row functional -/

section Grid

variable {n : ℕ}

/-- Node times are nondecreasing. -/
private theorem lm_time_mono (g : GridNodes n) {k k' : ℕ} (h : k ≤ k') :
    gridTime g k ≤ gridTime g k' :=
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- Every node time is at most the last one. -/
private theorem lm_time_le_last (g : GridNodes n) (k : ℕ) : gridTime g k ≤ gridTime g n :=
  g.strictMono.monotone (Fin.mk_le_mk.2 ((min_le_right k n).trans (min_self n).ge))

/-- One grid step: `0 ≤ t_k ≤ t_{k+1}`, `t_{k+1} − t_k ≤ δ_g`, `v_k = β_{t_k} − β_{t_{k+1}}`
and `0 ≤ v_k ≤ β_{t_k}(t_{k+1} − t_k)`. -/
private theorem lm_gridStep (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ gridTime g k ∧ gridTime g k ≤ gridTime g (k + 1) ∧
      gridTime g (k + 1) - gridTime g k ≤ g.mesh ∧
      g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) ∧
      0 ≤ g.stepVarN γ k ∧
      g.stepVarN γ k ≤ remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) := by
  have hmono := g.strictMono.monotone
  have h1 : gridTime g k ≤ gridTime g (k + 1) := lm_time_mono g (Nat.le_succ k)
  have h0 : 0 ≤ gridTime g k := by
    rw [← g.time_zero]
    exact hmono (Fin.zero_le _)
  have hmesh0 : 0 ≤ g.mesh :=
    Real.iSup_nonneg fun k => sub_nonneg.2 (hmono (Fin.castSucc_lt_succ (i := k)).le)
  have hβ : 0 ≤ remVar γ (gridTime g k) := mul_nonneg hγ (Real.exp_pos _).le
  by_cases h : k < n
  · have e1 : gridTime g k = g.time (Fin.castSucc ⟨k, h⟩) := by
      unfold gridTime
      congr 1
      exact Fin.ext (min_eq_left h.le)
    have e2 : gridTime g (k + 1) = g.time (Fin.succ ⟨k, h⟩) := by
      unfold gridTime
      congr 1
      exact Fin.ext (min_eq_left h)
    have ev : g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
      rw [GridNodes.stepVarN, dite_eq_left h, GridNodes.stepVar, e1, e2]
    have hm : gridTime g (k + 1) - gridTime g k ≤ g.mesh := by
      rw [e1, e2]
      exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
        (Set.finite_range _).bddAbove ⟨k, h⟩
    set t := gridTime g k
    set Δ := gridTime g (k + 1) - t with hΔ
    have ee : remVar γ (gridTime g (k + 1)) = remVar γ t * Real.exp (-Δ) := by
      unfold remVar
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      rw [hΔ]
      ring
    have hlo := Real.add_one_le_exp (-Δ)
    have hhi : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    refine ⟨h0, h1, hm, ev, ?_, ?_⟩
    · rw [ev, ee]
      nlinarith
    · rw [ev, ee]
      nlinarith
  · have hv : g.stepVarN γ k = 0 := by rw [GridNodes.stepVarN, dite_eq_right h]
    have ht : gridTime g (k + 1) = gridTime g k := by
      have hk : n ≤ k := not_lt.1 h
      simp only [gridTime, Nat.min_eq_right hk, Nat.min_eq_right (hk.trans (Nat.le_succ k))]
    refine ⟨h0, h1, by rw [ht, sub_self]; exact hmesh0, by rw [hv, ht, sub_self], hv.ge, ?_⟩
    rw [hv, ht, sub_self, mul_zero]

end Grid

section Meas

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Classical in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the frozen process. -/
private theorem lm_frozen_succ {ι : Type*} [Fintype ι] (g : GridNodes n) (γ : ℝ)
    (guard : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ)
    (ω : GridSpace ι n Ωs) (m : ℕ) :
    frozenSeq g γ guard x k₀ z₀ ω (m + 1) =
      if (frozenSeq g γ guard x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
        (true, (frozenSeq g γ guard x k₀ z₀ ω m).2 +
          Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m))
      else (false, (frozenSeq g γ guard x k₀ z₀ ω m).2) :=
  rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Off the active event, or when the draw leaves the box, the value does not move. -/
private theorem lm_stay {ι : Type*} [Fintype ι] (g : GridNodes n) (γ : ℝ)
    (guard : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ)
    (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : ¬ (frozenActive g γ guard x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x)) :
    (frozenSeq g γ guard x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ guard x k₀ z₀ ω m).2 := by
  classical
  rw [lm_frozen_succ, ite_eq_right fun h' => h ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩]

/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem lm_drawAt {ι : Type*} (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace ι n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

variable {l : ℕ} [NeZero l]

/-- The frozen run is adapted and its active events are predictable. -/
private theorem lm_adapted (r : Run l n Ωs) (hγ : 0 < r.γ) (hB : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)]
        {ω | frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω} := by
  classical
  have hθ : ∀ m, Measurable[gridPast (r.k₀ + m)] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) := fun m =>
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  have hguard := fun k => stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac
    r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g k
  have hgd : ∀ m, Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) →
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
    fun m hZ => ((hθ m).prodMk hZ) (hguard (r.k₀ + m))
  have key : ∀ m, Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
    intro m
    induction m with
    | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
    | succ m ih =>
      have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
          gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
      have hg := hgd m ih.1
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
      have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
      have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
        lm_drawAt (r.k₀ + m)
      have hbox : MeasurableSet
          {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun y =>
          measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
            measurable_const
      have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧
          (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧ ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
        (hle _ ih.2).inter ((hle _ hg).inter hbox)
      have hval : (fun ω => (r.st ω (m + 1)).2) = fun ω =>
          if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
              ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
            (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m)
          else (r.st ω m).2 := by
        funext ω
        exact apply_ite Prod.snd _ _ _
      have halive : {ω | (r.st ω (m + 1)).1 = true} =
          {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
            ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Run.st, frozenSeq]
        split_ifs with h
        · exact iff_of_true rfl h
        · exact iff_of_false (by simp) h
      refine ⟨?_, halive ▸ hstep⟩
      rw [hval]
      exact Measurable.ite hstep
        (hZ.add (hdraw.const_smul (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m))))) hZ
  exact ⟨(key m).1, (key m).2.inter (hgd m (key m).1)⟩

/-- The row functional is jointly Borel in the real symmetric base matrix and the state. -/
private theorem lm_rowF_meas (E γ : ℝ) (hγ : 0 < γ) (j : ℕ) (a : Site l) :
    Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
      rowF (stateData' q.1.val E γ q.2) j a := by
  obtain ⟨-, hν, hG⟩ := rootField_smooth' (l := l) E γ hγ
  have hy : ∀ x, Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => (rootField' q.1.val E γ q.2 x).im := fun x =>
    Complex.measurable_im.comp (hν.eval (a := x))
  have hGe : ∀ x z, Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => stateG' q.1.val E γ q.2 x z := fun x z => hG.eval_matrix
  have hs : Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => q.2.2 := measurable_snd.comp measurable_snd
  unfold rowF
  simp only [RespData.mass, RespData.D, RespData.C, RespData.rho, RespData.h, RespData.y,
    stateData', remVar, Matrix.of_apply]
  refine Finset.measurable_sum _ fun x _ => ?_
  have := hy x
  have := hy a
  have := hGe x a
  fun_prop

/-- The normalized row at a fixed time along the run is measurable for the past at the node of
its potential. -/
private theorem lm_rowX_meas (r : Run l n Ωs) (hγ : 0 < r.γ) (hB : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (Hc Hp i : ℝ) (j : ℕ) (a : Site l) (m : ℕ) (s : ℝ) :
    Measurable[gridPast (r.k₀ + m)] fun ω =>
      rowX (r.H0 ω) r.E r.γ Hc Hp i j a s (r.st ω m).2 := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + m)
  have hθ : Measurable fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  exact ((lm_rowF_meas r.E r.γ hγ j a).comp
    (hθ.prodMk ((lm_adapted r hγ hB hz m).1.prodMk measurable_const))).div_const _

end Meas

section State

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem lm_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm ((x.1 - y.1).val), min_comm ((x.2 - y.2).val)]

/-- `D` is symmetric at every state with a root over a real symmetric base. -/
private theorem lm_D_symm {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (x a : Site l) :
    (stateData' H0 E γ p).D x a = (stateData' H0 E γ p).D a x := by
  obtain ⟨ν, q, hν⟩ := hp
  have he := (rootField_eq' hH hν hγ).2
  have hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) :=
    he ▸ hν.1
  have hgap : AnalyticGap (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) q := by
    unfold stateG'
    rw [he]
    exact hν.2.2.2
  have hHh : (respHam' H0 p.1).IsHermitian :=
    hH.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (p.1 x)))
  have hHr : ∀ x z, (respHam' H0 p.1 x z).im = 0 := by
    intro x z
    rw [respHam', Matrix.add_apply, Complex.add_im]
    have h2 : (diagonal (fun x => ((p.1 x : ℝ) : ℂ)) x z).im = 0 := by
      by_cases h : x = z
      · subst h
        simp
      · simp [diagonal_apply_ne _ h]
    rw [hH.2 x z, h2, add_zero]
  obtain ⟨hsym, -⟩ := resp_markov hHh hHr (stateData' H0 E γ p) (one_div_pos.mpr hγ)
    (mul_pos hγ (Real.exp_pos _)) hroot rfl ⟨hν.2.1, hν.2.2.1⟩ hgap
  have e : (stateData' H0 E γ p).C a x = (stateData' H0 E γ p).C x a := by
    have := congrFun (congrFun hsym x) a
    simpa [Matrix.transpose_apply] using this
  simp only [RespData.D, e]
  ring

/-- The masses vanish at a state without a root. -/
private theorem lm_mass_off {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hp : p ∉ rootDomain' H0 E γ) (x : Site l) :
    (stateData' H0 E γ p).mass x = 0 := by
  classical
  have h0 : rootField' H0 E γ p = 0 := by
    unfold rootField'
    exact dite_eq_right_of_eq_false (eq_false hp)
  simp [RespData.mass, RespData.y, stateData', h0]

/-- The row functional is the row sum of `J`: `F_{j,a} = ∑_b c_b ρ_{ab}^{2j} D_{ab}²` at every
state of a real symmetric base (`D` is symmetric on the root domain and `c = 0` off it). -/
private theorem lm_rowF_eq {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) (j : ℕ) (a : Site l) :
    rowF (stateData' H0 E γ p) j a = ∑ b, (stateData' H0 E γ p).mass b *
      (stateData' H0 E γ p).rho a b ^ (2 * j) * (stateData' H0 E γ p).D a b ^ 2 := by
  classical
  unfold rowF
  refine Finset.sum_congr rfl fun x _ => ?_
  have hρ : (stateData' H0 E γ p).rho x a = (stateData' H0 E γ p).rho a x := by
    simp only [RespData.rho, lm_dist_comm x a]
  rw [hρ]
  by_cases hp : p ∈ rootDomain' H0 E γ
  · rw [lm_D_symm hH hγ hp x a]
  · simp only [lm_mass_off hp, zero_mul]

/-- `F_{j,a} ≤ J_j` at every state of a real symmetric base. -/
private theorem lm_rowF_le_J {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) (j : ℕ) (a : Site l) :
    rowF (stateData' H0 E γ p) j a ≤ (stateData' H0 E γ p).J j := by
  rw [lm_rowF_eq hH hγ p j a]
  exact le_ciSup (f := fun a => ∑ b, (stateData' H0 E γ p).mass b *
    (stateData' H0 E γ p).rho a b ^ (2 * j) * (stateData' H0 E γ p).D a b ^ 2)
    (Set.finite_range _).bddAbove a

/-- `J_j = 0` at a state without a root. -/
private theorem lm_J_off {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hp : p ∉ rootDomain' H0 E γ) (j : ℕ) :
    (stateData' H0 E γ p).J j = 0 := by
  unfold RespData.J
  simp only [lm_mass_off hp, zero_mul, Finset.sum_const_zero, ciSup_const]

/-- The scale `ℓ` of a state at the time `s` is `ue^{s/2}` with `u = 1/γ`. -/
private theorem lm_ellOf (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Z : Site l → ℝ) (s : ℝ) :
    ellOf (stateData' H0 E γ (Z, s)) = Spatial.ellAt (1 / γ) s := by
  have h1 : (stateData' H0 E γ (Z, s)).h = (γ * Real.exp (-(s / 2))) ^ 2 := by
    have h2 : Real.exp (-s) = Real.exp (-(s / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    simp only [RespData.h, stateData', remVar, h2]
    field_simp
  unfold ellOf Spatial.ellAt
  rw [h1, Real.sqrt_sq (by positivity), Real.exp_neg]
  field_simp

/-- For a constant ceiling the normalized row is `F_{j,a}/H°`. -/
private theorem lm_rowX_const (H0 : Matrix (Site l) (Site l) ℂ) (E γ Hc i : ℝ) (j : ℕ)
    (a : Site l) (s : ℝ) (Z : Site l → ℝ) :
    rowX H0 E γ Hc 0 i j a s Z = rowF (stateData' H0 E γ (Z, s)) j a / Hc := by
  simp only [rowX, ceilH, zero_mul, add_zero]

/-- The row functional is nonnegative at every state for `γ > 0`. -/
private theorem lm_rowF_nonneg (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (j : ℕ) (a : Site l) : 0 ≤ rowF (stateData' H0 E γ p) j a := by
  refine Finset.sum_nonneg fun x _ => ?_
  have hh : 0 ≤ (stateData' H0 E γ p).h :=
    div_nonneg (mul_pos hγ (Real.exp_pos _)).le (one_div_pos.2 hγ).le
  have hc : 0 ≤ (stateData' H0 E γ p).mass x := mul_nonneg hh (sq_nonneg _)
  have h0 : 0 ≤ (stateData' H0 E γ p).rho x a :=
    mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  positivity

end State

/-! ## Node estimates: the box draws, the bracket and the step errors -/

section Node

section Box

variable {ι : Type*} [Fintype ι]

/-- The box indicator is Borel. -/
private theorem lm_boxInd_meas (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

/-- A box-truncated coordinate of a standard Gaussian vector has mean `0`. -/
private theorem lm_integral_boxInd_mul (x : ℝ) (y : ι) :
    ∫ w, boxInd x w * w y ∂stdGauss ι = 0 := by
  have hneg : MeasurePreserving (fun w : ι → ℝ => -w) (stdGauss ι) (stdGauss ι) := by
    have h1 : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    exact measurePreserving_pi _ _ fun _ => h1
  have hemb : MeasurableEmbedding (fun w : ι → ℝ => -w) :=
    (MeasurableEquiv.neg (ι → ℝ)).measurableEmbedding
  have h := hneg.integral_comp hemb (fun w => boxInd x w * w y)
  have hb : ∀ w : ι → ℝ, boxInd x (-w) = boxInd x w := fun w => by simp [boxInd, abs_neg]
  simp only [hb, Pi.neg_apply, mul_neg, integral_neg] at h
  linarith

/-- The box indicator is `0` or `1`. -/
private theorem lm_boxInd_01 (x : ℝ) (w : ι → ℝ) : boxInd x w = 0 ∨ boxInd x w = 1 := by
  unfold boxInd
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

end Box

variable {l : ℕ} [NeZero l]

/-- A linear form at `w` is `∑_y w_y` times its values at the unit vectors. -/
private theorem lm_clm_sum (L : (Site l → ℝ) →L[ℝ] ℝ) (w : Site l → ℝ) :
    ∑ y, L (Pi.single y 1) * w y = L w := by
  classical
  conv_rhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : (Pi.single y (w y) : Site l → ℝ) = w y • Pi.single y 1 := by
    funext z
    by_cases h : z = y
    · subst h
      simp
    · simp [h]
  rw [e, map_smul, smul_eq_mul, mul_comm]

/-- `|1/H(t′) − 1/H(t)| ≤ (t′ − t)/H°` for `t ≤ t′`, `H` the ceiling `H° + H⁺e^{−(s−i)/100}`. -/
private theorem lm_inv_incr {Hc Hp : ℝ} (hHc : 0 < Hc) (hHp : 0 ≤ Hp) (i : ℝ) {t t' : ℝ}
    (htt : t ≤ t') :
    |(ceilH Hc Hp i t')⁻¹ - (ceilH Hc Hp i t)⁻¹| ≤ (t' - t) / Hc := by
  set e := Real.exp (-(t - i) / 100) with he
  set f := Real.exp (-((t' - t) / 100)) with hf
  have hE : Real.exp (-(t' - i) / 100) = e * f := by
    rw [he, hf, ← Real.exp_add]
    ring_nf
  have he0 : 0 < e := Real.exp_pos _
  have hf0 : 0 < f := Real.exp_pos _
  have h1 : 1 - (t' - t) / 100 ≤ f := by
    have := Real.add_one_le_exp (-((t' - t) / 100))
    linarith
  have h2 : f ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hH : ceilH Hc Hp i t = Hc + Hp * e := rfl
  have hH' : ceilH Hc Hp i t' = Hc + Hp * (e * f) := by
    simp only [ceilH, hE]
  rw [hH, hH']
  have hA : 0 < Hc + Hp * e := by positivity
  have hB : 0 < Hc + Hp * (e * f) := by positivity
  rw [inv_sub_inv hB.ne' hA.ne', abs_div, abs_of_pos (mul_pos hB hA)]
  have hnum : |Hc + Hp * e - (Hc + Hp * (e * f))| ≤ (Hc + Hp * e) * (t' - t) := by
    have e1 : Hc + Hp * e - (Hc + Hp * (e * f)) = Hp * e * (1 - f) := by ring
    rw [e1, abs_of_nonneg (by have := mul_nonneg hHp he0.le; nlinarith)]
    have h3 : Hp * e * (1 - f) ≤ Hp * e * ((t' - t) / 100) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hHp he0.le)
    have h4 : Hp * e * ((t' - t) / 100) ≤ (Hc + Hp * e) * (t' - t) := by
      have : 0 ≤ t' - t := by linarith
      nlinarith [mul_nonneg hHp he0.le]
    linarith
  rw [div_le_div_iff₀ (mul_pos hB hA) hHc]
  have hBge : Hc ≤ Hc + Hp * (e * f) := by
    have := mul_nonneg hHp (mul_pos he0 hf0).le
    linarith
  calc |Hc + Hp * e - (Hc + Hp * (e * f))| * Hc ≤ (Hc + Hp * e) * (t' - t) * Hc :=
        mul_le_mul_of_nonneg_right hnum hHc.le
    _ ≤ (t' - t) * ((Hc + Hp * (e * f)) * (Hc + Hp * e)) := by
        have : 0 ≤ t' - t := by linarith
        have := mul_le_mul_of_nonneg_left hBge (mul_nonneg this hA.le)
        nlinarith

/-- The derivative of `f/c` is that of `f` divided by `c`. -/
private theorem lm_fderiv_div {f : (Site l → ℝ) → ℝ} {Z : Site l → ℝ}
    (hf : DifferentiableAt ℝ f Z) (c : ℝ) (v : Site l → ℝ) :
    fderiv ℝ (fun z => f z / c) Z v = fderiv ℝ f Z v / c := by
  have h := hf.hasFDerivAt.const_mul c⁻¹
  have e : (fun z => f z / c) = fun z => c⁻¹ * f z := funext fun z => by rw [div_eq_inv_mul]
  rw [e, h.fderiv]
  exact (div_eq_inv_mul _ _).symm

/-- The bracket of one grid step of a normalized functional `F/H` with the gradient at the next
node: `v|∇(F/H)(t′)|² ≤ 2Δ·bracketT + 2v|Λ|(2νΔ/H°)²`, from the bracket bound at `t`, `v ≤ β_tΔ`,
the gradient increment `≤ νΔ` and `‖DF(t)‖ ≤ ν`. -/
private theorem lm_bracket (F : ℝ → (Site l → ℝ) → ℝ) (Z : Site l → ℝ)
    (Hc Hp i t t' γ v Cb ν : ℝ) (hHc : 0 < Hc) (hHp : 0 ≤ Hp) (htt : t ≤ t') (hv0 : 0 ≤ v)
    (hv : v ≤ remVar γ t * (t' - t))
    (hd' : DifferentiableAt ℝ (F t') Z) (hd : DifferentiableAt ℝ (F t) Z)
    (hinc : ∀ y, |fderiv ℝ (F t') Z (Pi.single y 1) - fderiv ℝ (F t) Z (Pi.single y 1)| ≤
      ν * (t' - t))
    (hD : ‖fderiv ℝ (F t) Z‖ ≤ ν)
    (hbr : bracketT γ (fun s Z' => F s Z' / ceilH Hc Hp i s) Z t ≤ Cb * γ / Hc ^ 2) :
    v * ∑ y, (fderiv ℝ (fun Z' => F t' Z' / ceilH Hc Hp i t') Z (Pi.single y 1)) ^ 2 ≤
      2 * (Cb * γ / Hc ^ 2) * (t' - t) +
        2 * v * Fintype.card (Site l) * (ν * (t' - t) * (2 / Hc)) ^ 2 := by
  set H := ceilH Hc Hp i t with hHdef
  set H' := ceilH Hc Hp i t' with hH'def
  have hHge : Hc ≤ H := by
    simp only [hHdef, ceilH]
    have := mul_nonneg hHp (Real.exp_pos (-(t - i) / 100)).le
    linarith
  have hH'ge : Hc ≤ H' := by
    simp only [hH'def, ceilH]
    have := mul_nonneg hHp (Real.exp_pos (-(t' - i) / 100)).le
    linarith
  have hH0 : 0 < H := lt_of_lt_of_le hHc hHge
  have hH'0 : 0 < H' := lt_of_lt_of_le hHc hH'ge
  have hΔ : 0 ≤ t' - t := by linarith
  set g' : Site l → ℝ := fun y => fderiv ℝ (F t') Z (Pi.single y 1) with hg'
  set g : Site l → ℝ := fun y => fderiv ℝ (F t) Z (Pi.single y 1) with hg
  have hgy : ∀ y, |g y| ≤ ν := by
    intro y
    have h1 := (fderiv ℝ (F t) Z).le_opNorm (Pi.single y 1)
    have h2 : ‖(Pi.single y (1 : ℝ) : Site l → ℝ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => ?_
      by_cases h : z = y
      · subst h
        simp
      · simp [h]
    rw [← Real.norm_eq_abs]
    calc ‖g y‖ ≤ ‖fderiv ℝ (F t) Z‖ * ‖(Pi.single y (1 : ℝ) : Site l → ℝ)‖ := h1
      _ ≤ ν * 1 := mul_le_mul hD h2 (norm_nonneg _) ((norm_nonneg _).trans hD)
      _ = ν := mul_one ν
  have hν : 0 ≤ ν := (norm_nonneg _).trans hD
  have hinv := lm_inv_incr hHc hHp i htt
  -- the difference of the normalized gradients
  have hdiff : ∀ y, |g' y / H' - g y / H| ≤ ν * (t' - t) * (2 / Hc) := by
    intro y
    have e : g' y / H' - g y / H = (g' y - g y) * H'⁻¹ + g y * (H'⁻¹ - H⁻¹) := by
      field_simp
      ring
    rw [e]
    have hi1 : |H'⁻¹| ≤ 1 / Hc := by
      rw [abs_of_pos (inv_pos.2 hH'0), one_div]
      exact inv_anti₀ hHc hH'ge
    have a1 : |(g' y - g y) * H'⁻¹| ≤ ν * (t' - t) * (1 / Hc) := by
      rw [abs_mul]
      exact mul_le_mul (hinc y) hi1 (abs_nonneg _) (by positivity)
    have a2 : |g y * (H'⁻¹ - H⁻¹)| ≤ ν * ((t' - t) / Hc) := by
      rw [abs_mul]
      exact mul_le_mul (hgy y) hinv (abs_nonneg _) hν
    have e2 : ν * (t' - t) * (2 / Hc) = ν * (t' - t) * (1 / Hc) + ν * ((t' - t) / Hc) := by
      ring
    rw [e2]
    exact (abs_add_le _ _).trans (add_le_add a1 a2)
  have hfd' : ∀ y, fderiv ℝ (fun Z' => F t' Z' / H') Z (Pi.single y 1) = g' y / H' :=
    fun y => lm_fderiv_div hd' H' _
  have hfd : ∀ y, fderiv ℝ (fun Z' => F t Z' / H) Z (Pi.single y 1) = g y / H :=
    fun y => lm_fderiv_div hd H _
  have hbr' : remVar γ t * ∑ y, (g y / H) ^ 2 ≤ Cb * γ / Hc ^ 2 := by
    have e : bracketT γ (fun s Z' => F s Z' / ceilH Hc Hp i s) Z t =
        remVar γ t * ∑ y, (g y / H) ^ 2 := by
      unfold bracketT
      congr 1
      exact Finset.sum_congr rfl fun y _ => by rw [hfd y]
    rw [← e]
    exact hbr
  simp only [hfd']
  have hsq : ∀ y, (g' y / H') ^ 2 ≤ 2 * (g y / H) ^ 2 + 2 * (ν * (t' - t) * (2 / Hc)) ^ 2 := by
    intro y
    have h1 := hdiff y
    have h2 : (g' y / H' - g y / H) ^ 2 ≤ (ν * (t' - t) * (2 / Hc)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (g' y / H' - 2 * (g y / H)), sq_nonneg (g' y / H')]
  have hS0 : 0 ≤ ∑ y, (g y / H) ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  have hsum : ∑ y, (g' y / H') ^ 2 ≤
      2 * (∑ y, (g y / H) ^ 2) + 2 * Fintype.card (Site l) * (ν * (t' - t) * (2 / Hc)) ^ 2 := by
    calc ∑ y, (g' y / H') ^ 2 ≤ ∑ y, (2 * (g y / H) ^ 2 + 2 * (ν * (t' - t) * (2 / Hc)) ^ 2) :=
          Finset.sum_le_sum fun y _ => hsq y
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
  have h1 : v * ∑ y, (g y / H) ^ 2 ≤ (Cb * γ / Hc ^ 2) * (t' - t) := by
    calc v * ∑ y, (g y / H) ^ 2 ≤ remVar γ t * (t' - t) * ∑ y, (g y / H) ^ 2 :=
          mul_le_mul_of_nonneg_right hv hS0
      _ = (remVar γ t * ∑ y, (g y / H) ^ 2) * (t' - t) := by ring
      _ ≤ (Cb * γ / Hc ^ 2) * (t' - t) := mul_le_mul_of_nonneg_right hbr' hΔ
  calc v * ∑ y, (g' y / H') ^ 2 ≤ v * (2 * (∑ y, (g y / H) ^ 2) +
        2 * Fintype.card (Site l) * (ν * (t' - t) * (2 / Hc)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hv0
    _ = 2 * (v * ∑ y, (g y / H) ^ 2) +
        2 * v * Fintype.card (Site l) * (ν * (t' - t) * (2 / Hc)) ^ 2 := by ring
    _ ≤ _ := by linarith

/-- The step errors of a normalized row along the run sum to at most `10⁻³`: with steps
`v ≤ Δ ≤ δ_g ≤ N_g^{−36}ν^{−2}` (`ν = N_g^{A_F}`), `∑ v ≤ 1`, `∑ Δ ≤ N_g`, the truncation level
`x` with `e^{−x²/2} ≤ (2n|Λ|νN_g⁶)^{−1}`, rows at most `H° + H⁺` and `N_g^{35} ≥ 10⁵(1 + H⁺/H°)`. -/
private theorem lm_errSum (d nn K' : ℕ) (Ng ν x Hc Hp δg : ℝ) (v Δ Fm : ℕ → ℝ)
    (hd1 : 1 ≤ d) (hd : (d : ℝ) ≤ Ng) (hNg : 1 ≤ Ng) (hν : 1 ≤ ν) (hx1 : 1 ≤ x)
    (hxN : x ^ 2 ≤ Ng) (hHc : 1 ≤ Hc) (hHp : 0 ≤ Hp) (hK' : K' ≤ nn)
    (hδ : δg ≤ 1 / (Ng ^ 36 * ν ^ 2))
    (hexp : 0 < nn → Real.exp (-x ^ 2 / 2) ≤ 1 / (2 * nn * d * ν * Ng ^ 6))
    (hv : ∀ m < K', 0 ≤ v m ∧ v m ≤ Δ m) (hΔ : ∀ m < K', 0 ≤ Δ m ∧ Δ m ≤ δg)
    (hsv : ∑ m ∈ Finset.range K', v m ≤ 1) (hsΔ : ∑ m ∈ Finset.range K', Δ m ≤ Ng)
    (hF : ∀ m < K', |Fm m| ≤ Hc + Hp) (hN10 : 10 ≤ Ng)
    (hN35 : 10 ^ 5 * (1 + Hp / Hc) ≤ Ng ^ 35) :
    ∑ m ∈ Finset.range K',
      (ν * taylorErr d (v m) x / Hc + Δ m ^ 2 * (2 * d * ν + |Fm m|) / Hc) ≤ 1 / 1000 := by
  rcases Nat.eq_zero_or_pos K' with hK0 | hKpos
  · subst hK0
    norm_num
  have hnn : 0 < nn := lt_of_lt_of_le hKpos hK'
  have hNg0 : 0 < Ng := by linarith
  have hHc0 : 0 < Hc := by linarith
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hnn' : (1 : ℝ) ≤ nn := by exact_mod_cast hnn
  set h := Hp / Hc with hh
  have hh0 : 0 ≤ h := div_nonneg hHp hHc0.le
  have hδ1 : δg ≤ 1 := by
    refine hδ.trans ?_
    rw [div_le_one (by positivity)]
    have h1 : 1 ≤ Ng ^ 36 := one_le_pow₀ hNg
    have h2 : 1 ≤ ν ^ 2 := one_le_pow₀ hν
    nlinarith
  have hsqδ : Real.sqrt δg ≤ 1 / (Ng ^ 18 * ν) := by
    have e : 1 / (Ng ^ 36 * ν ^ 2) = (1 / (Ng ^ 18 * ν)) ^ 2 := by
      field_simp
    rw [e] at hδ
    calc Real.sqrt δg ≤ Real.sqrt ((1 / (Ng ^ 18 * ν)) ^ 2) := Real.sqrt_le_sqrt hδ
      _ = 1 / (Ng ^ 18 * ν) := Real.sqrt_sq (by positivity)
  have hd32 : (d : ℝ) ^ (3 / 2 : ℝ) ≤ Ng ^ 2 := by
    calc (d : ℝ) ^ (3 / 2 : ℝ) ≤ Ng ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hd (by norm_num)
      _ ≤ Ng ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNg (by norm_num)
      _ = Ng ^ 2 := by norm_cast
  have hxNg : x ≤ Ng := by nlinarith
  -- the bound of one step
  have hterm : ∀ m < K', ν * taylorErr d (v m) x / Hc + Δ m ^ 2 * (2 * d * ν + |Fm m|) / Hc ≤
      v m / (2 * Ng ^ 16) + 9 / (4 * nn * Ng ^ 5) +
        Δ m * (2 / Ng ^ 35 + (1 + h) / Ng ^ 36) := by
    intro m hm
    obtain ⟨hv0, hvΔ⟩ := hv m hm
    obtain ⟨hΔ0, hΔδ⟩ := hΔ m hm
    have hv1 : v m ≤ 1 := hvΔ.trans (hΔδ.trans hδ1)
    have hsv' : Real.sqrt (v m) ≤ Real.sqrt δg := Real.sqrt_le_sqrt (hvΔ.trans hΔδ)
    have hsv1 : Real.sqrt (v m) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hv1
    have hv32 : v m ^ (3 / 2 : ℝ) = v m * Real.sqrt (v m) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hv0 (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
    -- the cubic Taylor part
    have hT1 : ν * ((d : ℝ) ^ (3 / 2 : ℝ) * v m ^ (3 / 2 : ℝ) / 2) ≤ v m / (2 * Ng ^ 16) := by
      rw [hv32]
      have h1 : (d : ℝ) ^ (3 / 2 : ℝ) * (v m * Real.sqrt (v m)) ≤
          Ng ^ 2 * (v m * (1 / (Ng ^ 18 * ν))) :=
        mul_le_mul hd32 (mul_le_mul_of_nonneg_left (hsv'.trans hsqδ) hv0)
          (mul_nonneg hv0 (Real.sqrt_nonneg _)) (by positivity)
      have e : ν * (Ng ^ 2 * (v m * (1 / (Ng ^ 18 * ν))) / 2) = v m / (2 * Ng ^ 16) := by
        field_simp
      calc ν * ((d : ℝ) ^ (3 / 2 : ℝ) * (v m * Real.sqrt (v m)) / 2) ≤
            ν * (Ng ^ 2 * (v m * (1 / (Ng ^ 18 * ν))) / 2) := by
            have := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 by norm_num)
            exact mul_le_mul_of_nonneg_left this (by linarith)
        _ = v m / (2 * Ng ^ 16) := e
    -- the Gaussian tail part
    have hT2 : ν * ((Real.sqrt (v m) / x + v m / 2) * gaussTail d x) ≤ 9 / (4 * nn * Ng ^ 5) := by
      have h1 : Real.sqrt (v m) / x + v m / 2 ≤ 3 / 2 := by
        have : Real.sqrt (v m) / x ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        linarith
      have h1' : 0 ≤ Real.sqrt (v m) / x + v m / 2 := by
        have := Real.sqrt_nonneg (v m)
        positivity
      have h2 : gaussTail d x ≤ (d : ℝ) * (3 * Ng) * (1 / (2 * nn * d * ν * Ng ^ 6)) := by
        unfold gaussTail
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (hexp hnn)
          (Real.exp_pos _).le (by positivity)
      have e : ν * (3 / 2 * ((d : ℝ) * (3 * Ng) * (1 / (2 * nn * d * ν * Ng ^ 6)))) =
          9 / (4 * nn * Ng ^ 5) := by
        field_simp
        ring
      have hg0 : 0 ≤ gaussTail d x := by
        unfold gaussTail
        have := Real.exp_pos (-x ^ 2 / 2)
        positivity
      calc ν * ((Real.sqrt (v m) / x + v m / 2) * gaussTail d x) ≤
            ν * (3 / 2 * ((d : ℝ) * (3 * Ng) * (1 / (2 * nn * d * ν * Ng ^ 6)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hg0 (by norm_num)) (by linarith)
        _ = 9 / (4 * nn * Ng ^ 5) := e
    have hte : ν * taylorErr d (v m) x / Hc ≤ v m / (2 * Ng ^ 16) + 9 / (4 * nn * Ng ^ 5) := by
      have h0 : 0 ≤ ν * taylorErr d (v m) x := by
        unfold taylorErr gaussTail
        have := Real.rpow_nonneg hv0 (3 / 2)
        have := Real.rpow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (3 / 2)
        have := Real.sqrt_nonneg (v m)
        have := Real.exp_pos (-x ^ 2 / 2)
        have : 0 ≤ x := by linarith
        have : 0 ≤ ν := by linarith
        positivity
      calc ν * taylorErr d (v m) x / Hc ≤ ν * taylorErr d (v m) x := div_le_self h0 hHc
        _ = ν * ((d : ℝ) ^ (3 / 2 : ℝ) * v m ^ (3 / 2 : ℝ) / 2) +
            ν * ((Real.sqrt (v m) / x + v m / 2) * gaussTail d x) := by
            unfold taylorErr
            ring
        _ ≤ _ := add_le_add hT1 hT2
    -- the time part
    have hF' := hF m hm
    have hq : Δ m ^ 2 * (2 * d * ν + |Fm m|) / Hc ≤ Δ m * (δg * (2 * Ng * ν + (1 + h))) := by
      have e1 : (2 * d * ν + |Fm m|) / Hc ≤ 2 * Ng * ν + (1 + h) := by
        rw [div_le_iff₀ hHc0]
        have h1 : 2 * d * ν ≤ 2 * Ng * ν * Hc := by
          have : (d : ℝ) ≤ Ng * Hc := hd.trans (le_mul_of_one_le_right hNg0.le hHc)
          nlinarith
        have h2 : |Fm m| ≤ (1 + h) * Hc := by
          rw [hh, add_mul, one_mul, div_mul_cancel₀ _ hHc0.ne']
          exact hF'
        nlinarith
      calc Δ m ^ 2 * (2 * d * ν + |Fm m|) / Hc = Δ m * (Δ m * ((2 * d * ν + |Fm m|) / Hc)) := by
            ring
        _ ≤ Δ m * (δg * (2 * Ng * ν + (1 + h))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hΔδ e1 (by
              have := abs_nonneg (Fm m)
              positivity) (hΔ0.trans hΔδ)) hΔ0
    have hδ2 : δg * (2 * Ng * ν + (1 + h)) ≤ 2 / Ng ^ 35 + (1 + h) / Ng ^ 36 := by
      have hδ0 : 0 ≤ δg := (hΔ0.trans hΔδ)
      have h1 : δg * (2 * Ng * ν) ≤ 2 / Ng ^ 35 := by
        calc δg * (2 * Ng * ν) ≤ 1 / (Ng ^ 36 * ν ^ 2) * (2 * Ng * ν) :=
              mul_le_mul_of_nonneg_right hδ (by positivity)
          _ = 2 / (Ng ^ 35 * ν) := by field_simp
          _ ≤ 2 / Ng ^ 35 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (le_mul_of_one_le_right (by positivity) hν)
      have h2 : δg * (1 + h) ≤ (1 + h) / Ng ^ 36 := by
        calc δg * (1 + h) ≤ 1 / (Ng ^ 36 * ν ^ 2) * (1 + h) :=
              mul_le_mul_of_nonneg_right hδ (by positivity)
          _ = (1 + h) / (Ng ^ 36 * ν ^ 2) := by ring
          _ ≤ (1 + h) / Ng ^ 36 := div_le_div_of_nonneg_left (by positivity) (by positivity)
              (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hν))
      nlinarith
    have := mul_le_mul_of_nonneg_left hδ2 hΔ0
    linarith
  -- summing over the steps
  have hsum := Finset.sum_le_sum fun m hm => hterm m (Finset.mem_range.1 hm)
  have esum : ∑ m ∈ Finset.range K', (v m / (2 * Ng ^ 16) + 9 / (4 * nn * Ng ^ 5) +
      Δ m * (2 / Ng ^ 35 + (1 + h) / Ng ^ 36)) =
      (∑ m ∈ Finset.range K', v m) / (2 * Ng ^ 16) + (K' : ℝ) * (9 / (4 * nn * Ng ^ 5)) +
        (∑ m ∈ Finset.range K', Δ m) * (2 / Ng ^ 35 + (1 + h) / Ng ^ 36) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Finset.sum_mul]
  rw [esum] at hsum
  have hP : ∀ k : ℕ, 1 / Ng ^ k ≤ 1 / 10 ^ k := fun k =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hN10 k)
  have a1 : (∑ m ∈ Finset.range K', v m) / (2 * Ng ^ 16) ≤ 1 / 2 * (1 / 10 ^ 16) := by
    have h1 := hP 16
    have e : (∑ m ∈ Finset.range K', v m) / (2 * Ng ^ 16) =
        1 / 2 * (∑ m ∈ Finset.range K', v m) * (1 / Ng ^ 16) := by ring
    rw [e]
    have hS : 0 ≤ ∑ m ∈ Finset.range K', v m :=
      Finset.sum_nonneg fun m hm => (hv m (Finset.mem_range.1 hm)).1
    have h2 : 0 ≤ 1 / Ng ^ 16 := by positivity
    nlinarith
  have a2 : (K' : ℝ) * (9 / (4 * nn * Ng ^ 5)) ≤ 9 / 4 * (1 / 10 ^ 5) := by
    have hK'' : (K' : ℝ) ≤ nn := by exact_mod_cast hK'
    have e : (K' : ℝ) * (9 / (4 * nn * Ng ^ 5)) = 9 / 4 * ((K' : ℝ) / nn) * (1 / Ng ^ 5) := by
      field_simp
    rw [e]
    have h1 : (K' : ℝ) / nn ≤ 1 := by rw [div_le_one (by linarith)]; exact hK''
    have h2 := hP 5
    have h3 : 0 ≤ (K' : ℝ) / nn := by positivity
    calc 9 / 4 * ((K' : ℝ) / nn) * (1 / Ng ^ 5) ≤ 9 / 4 * 1 * (1 / 10 ^ 5) := by
          gcongr
      _ = 9 / 4 * (1 / 10 ^ 5) := by ring
  have a3 : (∑ m ∈ Finset.range K', Δ m) * (2 / Ng ^ 35 + (1 + h) / Ng ^ 36) ≤
      2 * (1 / 10 ^ 34) + 1 / 10 ^ 5 := by
    have hS0' : 0 ≤ ∑ m ∈ Finset.range K', Δ m :=
      Finset.sum_nonneg fun m hm => (hΔ m (Finset.mem_range.1 hm)).1
    have h35 : (1 + h) / Ng ^ 35 ≤ 1 / 10 ^ 5 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (∑ m ∈ Finset.range K', Δ m) * (2 / Ng ^ 35 + (1 + h) / Ng ^ 36) ≤
          Ng * (2 / Ng ^ 35 + (1 + h) / Ng ^ 36) :=
          mul_le_mul_of_nonneg_right hsΔ (by positivity)
      _ = 2 * (1 / Ng ^ 34) + (1 + h) / Ng ^ 35 := by
          field_simp
      _ ≤ 2 * (1 / 10 ^ 34) + 1 / 10 ^ 5 := by
          have h1 := hP 34
          linarith
  norm_num at a1 a2 a3
  linarith

end Node

/-! ## The conditional mean of the box-truncated linear part -/

section Mean

variable {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The box-truncated linear part `1_box(w_k)·c·⟨Y, w_k⟩` with a bounded coefficient `Y` known at
node `k` is integrable and has conditional mean `0` given the past at `k`. -/
private theorem lm_condExp_box (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : ℕ) (Y : GridSpace ι n Ωs → ι → ℝ) (hY : ∀ y, Measurable[gridPast k] fun ω => Y ω y)
    (x c K : ℝ) (hK : ∀ ω y, |Y ω y| ≤ K) :
    Integrable (fun ω => boxInd x (drawAt ω k) * c * ∑ y, Y ω y * drawAt ω k y)
      (gridMeasure P) ∧
    (gridMeasure P)[fun ω => boxInd x (drawAt ω k) * c * ∑ y, Y ω y * drawAt ω k y |
      gridPast k] =ᵐ[gridMeasure P] 0 := by
  have hG : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  by_cases hk : k < n
  · set f : (ι → ℝ) → (ι → ℝ) → ℝ := fun a w => boxInd x w * c * ∑ y, a y * w y with hf
    have hYm : Measurable[gridPast k] Y := by
      let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
      exact Measurable.of_eval hY
    have hfm : Measurable (Function.uncurry f) := by
      refine ((((lm_boxInd_meas x).comp measurable_snd).mul measurable_const)).mul ?_
      exact Finset.measurable_sum _ fun y _ =>
        ((measurable_pi_apply y).comp measurable_fst).mul ((measurable_pi_apply y).comp
          measurable_snd)
    have hbound : ∀ a w, (∀ y, |a y| ≤ K) → |f a w| ≤ |c| * (Fintype.card ι * (K * |x|)) := by
      intro a w ha
      simp only [hf]
      rcases lm_boxInd_01 x w with h0 | h1
      · rw [h0, zero_mul, zero_mul, abs_zero]
        have hK0 : ∀ y, 0 ≤ K := fun y => (abs_nonneg _).trans (ha y)
        by_cases hι : Nonempty ι
        · obtain ⟨y⟩ := hι
          have := hK0 y
          positivity
        · have : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hι)
          simp [this]
      · have hw : ∀ y, |w y| ≤ x := by
          by_contra hc
          simp only [boxInd, hc, ite_false] at h1
          exact zero_ne_one h1
        rw [h1, one_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ y, |a y * w y| ≤ ∑ _y : ι, K * |x| := Finset.sum_le_sum fun y _ => by
              rw [abs_mul]
              exact mul_le_mul (ha y) ((hw y).trans (le_abs_self x)) (abs_nonneg _)
                ((abs_nonneg _).trans (ha y))
          _ = Fintype.card ι * (K * |x|) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hdraw : ∀ ω : GridSpace ι n Ωs, drawAt ω k = ω.2.1 ⟨k, hk⟩ := fun ω => by
      simp only [drawAt, dite_eq_left hk]
    have hint : Integrable (fun ω => f (Y ω) (ω.2.1 ⟨k, hk⟩)) (gridMeasure P) := by
      refine Integrable.of_bound ?_ (|c| * (Fintype.card ι * (K * |x|)))
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbound _ _ (hK ω))
      have h1 : Measurable fun ω : GridSpace ι n Ωs => (Y ω, ω.2.1 ⟨k, hk⟩) :=
        (hYm.mono (gridPast_le k) le_rfl).prodMk
          ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
      exact (hfm.comp h1).aestronglyMeasurable
    have h := grid_freeze (P := P) ⟨k, hk⟩ Y hYm f hfm hint
    have e1 : (fun ω : GridSpace ι n Ωs => boxInd x (drawAt ω k) * c *
        ∑ y, Y ω y * drawAt ω k y) = fun ω => f (Y ω) (ω.2.1 ⟨k, hk⟩) := by
      funext ω
      rw [hdraw]
    rw [e1]
    refine ⟨hint, h.trans (ae_of_all _ fun ω => ?_)⟩
    simp only [Pi.zero_apply, hf]
    have hi : ∀ y, Integrable (fun w : ι → ℝ => boxInd x w * w y) (stdGauss ι) := by
      intro y
      refine Integrable.of_bound (((lm_boxInd_meas x).mul
        (measurable_pi_apply y)).aestronglyMeasurable) |x| (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      rcases lm_boxInd_01 x w with h0 | h1
      · rw [h0, abs_zero, zero_mul]
        exact abs_nonneg _
      · have hw : |w y| ≤ x := by
          by_contra hc
          have : ¬ ∀ y, |w y| ≤ x := fun h => hc (h y)
          simp only [boxInd, this, ite_false] at h1
          exact zero_ne_one h1
        rw [h1, abs_one, one_mul]
        exact hw.trans (le_abs_self x)
    have e2 : (fun w : ι → ℝ => boxInd x w * c * ∑ y, Y ω y * w y) =
        fun w => ∑ y, (c * Y ω y) * (boxInd x w * w y) := by
      funext w
      rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [e2, integral_finsetSum _ fun y _ => (hi y).const_mul _]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [integral_const_mul, lm_integral_boxInd_mul, mul_zero]
  · have e : (fun ω : GridSpace ι n Ωs => boxInd x (drawAt ω k) * c *
        ∑ y, Y ω y * drawAt ω k y) = 0 := by
      funext ω
      simp [drawAt, hk]
    rw [e, condExp_zero]
    exact ⟨integrable_zero _ _ _, Filter.EventuallyEq.rfl⟩

end Mean

/-! ## One row along the stopped run -/

section Row

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The block argument for one normalized row `X_m = F(t_m, ω, Z_m)` along the run
stopped at `τ`: with the drift `−cX + b` (`cθ − b ≥ 1/256` at `θ = 0.42`), the one-step mean
errors `e` (summing to at most `10⁻³`), the box remainders `ρ`, and the bracket
`v|∇X|² ≤ C_gΔ + q`, the probability on `A` that `X` exceeds `1/2` up to `τ` is at most the
unit-block maximal bound plus the Azuma bound; the unit blocks are counted up to `τ`. -/
private theorem lm_row (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (r : Run l n Ωs) (Fx : ℝ → GridSpace (Site l) n Ωs → (Site l → ℝ) → ℝ)
    (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs))
    (i c b δ K1 Cg Cq η : ℝ) (I : ℕ) (e : ℕ → GridSpace (Site l) n Ωs → ℝ) (ρ q : ℕ → ℝ)
    (hγ : 0 < r.γ) (hτ : r.IsStop τ)
    (hact : ∀ ω m, m < τ ω → frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω)
    (hXm : ∀ m s, Measurable[gridPast (r.k₀ + m)] fun ω => Fx s ω (r.st ω m).2)
    (hgm : ∀ m y, Measurable[gridPast (r.k₀ + m)]
      ({ω | frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω}.indicator fun ω =>
        fderiv ℝ (Fx (r.t (m + 1)) ω) (r.st ω m).2 (Pi.single y 1)))
    (hA : MeasurableSet[gridPast r.k₀] A)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hb25 : b ≤ 25) (hcb : 1 / 256 ≤ c * (42 / 100) - b)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 1000) (ht : ∀ m, r.t (m + 1) - r.t m ≤ δ) (ht0 : r.t 0 = i)
    (hI : ∀ ω, ∀ m ≤ τ ω, r.t m - i < I)
    (hX0 : ∀ ω ∈ A, Fx (r.t 0) ω (r.st ω 0).2 ≤ 1 / 4)
    (hXnn : ∀ ω m, 0 ≤ Fx (r.t m) ω (r.st ω m).2)
    (hdrift : ∀ ω m, m < τ ω → genT r.γ (fun s => Fx s ω) (r.st ω m).2 (r.t m) ≤
      -c * Fx (r.t m) ω (r.st ω m).2 + b)
    (h1 : ∀ m, ∀ᵐ ω ∂gridMeasure P, m < τ ω →
      |(gridMeasure P)[fun ω' => Fx (r.t (m + 1)) ω' (r.st ω' (m + 1)).2 -
          Fx (r.t (m + 1)) ω' (r.st ω' m).2 | gridPast (r.k₀ + m)] ω +
        (Fx (r.t (m + 1)) ω (r.st ω m).2 - Fx (r.t m) ω (r.st ω m).2) -
        (r.t (m + 1) - r.t m) * genT r.γ (fun s => Fx s ω) (r.st ω m).2 (r.t m)| ≤ e m ω)
    (h2 : ∀ ω m, frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω →
      (∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x) →
      |Fx (r.t (m + 1)) ω (r.st ω (m + 1)).2 - Fx (r.t (m + 1)) ω (r.st ω m).2 -
        Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) *
          fderiv ℝ (Fx (r.t (m + 1)) ω) (r.st ω m).2 (drawAt ω (r.k₀ + m))| ≤ ρ m)
    (hK1 : ∀ ω m, frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω → ∀ y,
      |fderiv ℝ (Fx (r.t (m + 1)) ω) (r.st ω m).2 (Pi.single y 1)| ≤ K1)
    (he0 : ∀ ω m, m < τ ω → 0 ≤ e m ω)
    (hes : ∀ ω, ∑ m ∈ Finset.range (τ ω), e m ω ≤ 1 / 1000)
    (hρ0 : ∀ m, 0 ≤ ρ m) (hη : 0 < η)
    (hbr : ∀ ω m, m < τ ω → r.g.stepVarN r.γ (r.k₀ + m) *
        ∑ y, (fderiv ℝ (Fx (r.t (m + 1)) ω) (r.st ω m).2 (Pi.single y 1)) ^ 2 ≤
      Cg * (r.t (m + 1) - r.t m) + q m)
    (hCg : 0 < Cg) (hq0 : ∀ m, 0 ≤ q m) (hq : ∑ m ∈ Finset.range (n + 1), q m ≤ Cq) :
    (gridMeasure P).real (A ∩ {ω | ∃ m ≤ τ ω, 1 / 2 < Fx (r.t m) ω (r.st ω m).2}) ≤
      (2 * I * Real.exp (-(1 / 256) ^ 2 / (2 * (Cg * (1 + δ) + Cq))) +
        2 * Real.exp (-(1 / 1000) ^ 2 / (2 * ∑ m ∈ Finset.range (n + 1), (2 * ρ m + η) ^ 2))) *
        (gridMeasure P).real A := by
  classical
  have hG0 : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hPμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμ
  set k₀ := r.k₀ with hk₀
  -- the pieces of one step
  obtain ⟨S, hS⟩ : ∃ S : ℕ → GridSpace (Site l) n Ωs → ℝ, S = fun m ω =>
      Fx (r.t (m + 1)) ω (r.st ω (m + 1)).2 - Fx (r.t (m + 1)) ω (r.st ω m).2 := ⟨_, rfl⟩
  obtain ⟨ac, hac⟩ : ∃ ac : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ, ac = fun m ω y =>
      {ω | frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω}.indicator (fun ω =>
        fderiv ℝ (Fx (r.t (m + 1)) ω) (r.st ω m).2 (Pi.single y 1)) ω := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → GridSpace (Site l) n Ωs → ℝ, L = fun m ω =>
      boxInd r.x (drawAt ω (k₀ + m)) * Real.sqrt (r.g.stepVarN r.γ (k₀ + m)) *
        ∑ y, ac m ω y * drawAt ω (k₀ + m) y := ⟨_, rfl⟩
  have hstay : ∀ m ω, ¬ (frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω ∧
      ∀ y, |drawAt ω (k₀ + m) y| ≤ r.x) → S m ω = 0 := by
    intro m ω h
    rw [hS]
    simp only
    have := lm_stay r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω m h
    simp only [Run.st] at this ⊢
    rw [this, sub_self]
  -- the remainder `R = S − L` is bounded by `ρ`
  have hRb : ∀ m ω, |S m ω - L m ω| ≤ ρ m := by
    intro m ω
    by_cases ha : frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω
    · by_cases hbx : ∀ y, |drawAt ω (k₀ + m) y| ≤ r.x
      · have hb1 : boxInd r.x (drawAt ω (k₀ + m)) = 1 := by
          unfold boxInd
          split_ifs
          rfl
        have hL' : L m ω = Real.sqrt (r.g.stepVarN r.γ (k₀ + m)) *
            fderiv ℝ (Fx (r.t (m + 1)) ω) (r.st ω m).2 (drawAt ω (k₀ + m)) := by
          rw [hL, hac]
          simp only [hb1, one_mul, Set.indicator_of_mem (show ω ∈ {ω | frozenActive r.g r.γ
            (r.guard ω) r.x r.k₀ r.z₀ m ω} from ha)]
          rw [lm_clm_sum]
        rw [hL', hS]
        exact h2 ω m ha hbx
      · have hb0 : boxInd r.x (drawAt ω (k₀ + m)) = 0 := by
          unfold boxInd
          split_ifs
          rfl
        rw [hstay m ω fun h => hbx h.2, hL]
        simp only [hb0, zero_mul, sub_zero, abs_zero]
        exact hρ0 m
    · have h0 : ∀ y, ac m ω y = 0 := fun y => by
        rw [hac]
        exact Set.indicator_of_notMem (show ω ∉ {ω | frozenActive r.g r.γ (r.guard ω) r.x
          r.k₀ r.z₀ m ω} from ha) _
      rw [hstay m ω fun h => ha h.1, hL]
      simp only [h0, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero, abs_zero]
      exact hρ0 m
  -- measurability
  have hSm : ∀ m, Measurable[gridPast (k₀ + (m + 1))] (S m) := by
    intro m
    rw [hS]
    exact (hXm (m + 1) _).sub ((hXm m _).mono (gridPast_mono (by omega)) le_rfl)
  have hacm : ∀ m y, Measurable[gridPast (k₀ + m)] fun ω => ac m ω y := by
    intro m y
    rw [hac]
    exact hgm m y
  have hacb : ∀ m ω y, |ac m ω y| ≤ max K1 0 := by
    intro m ω y
    rw [hac]
    by_cases ha : frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω
    · simp only [Set.indicator_of_mem (show ω ∈ {ω | frozenActive r.g r.γ (r.guard ω) r.x
          r.k₀ r.z₀ m ω} from ha)]
      exact (hK1 ω m ha y).trans (le_max_left _ _)
    · simp only [Set.indicator_of_notMem (show ω ∉ {ω | frozenActive r.g r.γ (r.guard ω) r.x
          r.k₀ r.z₀ m ω} from ha), abs_zero]
      exact le_max_right _ _
  have hLm : ∀ m, Measurable[gridPast (k₀ + (m + 1))] (L m) := by
    intro m
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + (m + 1))
    have hd : Measurable fun ω : GridSpace (Site l) n Ωs => drawAt ω (k₀ + m) := lm_drawAt _
    rw [hL]
    refine (((lm_boxInd_meas r.x).comp hd).mul measurable_const).mul ?_
    refine Finset.measurable_sum _ fun y _ => ?_
    exact ((hacm m y).mono (gridPast_mono (by omega)) le_rfl).mul
      ((measurable_pi_apply y).comp hd)
  have hLc : ∀ m, Integrable (L m) μ ∧ μ[L m | gridPast (k₀ + m)] =ᵐ[μ] 0 := by
    intro m
    have h := lm_condExp_box P (k₀ + m) (ac m) (hacm m) r.x
      (Real.sqrt (r.g.stepVarN r.γ (k₀ + m))) (max K1 0) (hacb m)
    rw [hL]
    exact h
  have hRm : ∀ m, Measurable[gridPast (k₀ + (m + 1))] fun ω => S m ω - L m ω :=
    fun m => (hSm m).sub (hLm m)
  have hRint : ∀ m, Integrable (fun ω => S m ω - L m ω) μ := fun m =>
    Integrable.of_bound ((hRm m).mono (gridPast_le _) le_rfl).aestronglyMeasurable (ρ m)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hRb m ω)
  -- the clipped conditional mean of the remainder
  obtain ⟨G, hG⟩ : ∃ G : ℕ → GridSpace (Site l) n Ωs → ℝ, G = fun m ω =>
      max (-ρ m) (min (ρ m) (μ[fun ω => S m ω - L m ω | gridPast (k₀ + m)] ω)) := ⟨_, rfl⟩
  have hGm : ∀ m, Measurable[gridPast (k₀ + m)] (G m) := by
    intro m
    rw [hG]
    exact measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hGb : ∀ m ω, |G m ω| ≤ ρ m := by
    intro m ω
    rw [hG]
    have := hρ0 m
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hGae : ∀ m, G m =ᵐ[μ] μ[fun ω => S m ω - L m ω | gridPast (k₀ + m)] := by
    intro m
    have hb' := ae_bdd_abs_condExp_of_ae_bdd_abs (μ := μ) (m := gridPast (k₀ + m))
      (ae_of_all _ fun ω => hRb m ω)
    filter_upwards [hb'] with ω hω
    rw [hG]
    obtain ⟨h1', h2'⟩ := abs_le.1 hω
    simp only
    rw [min_eq_right h2', max_eq_right h1']
  have hGint : ∀ m, Integrable (G m) μ := fun m =>
    Integrable.of_bound ((hGm m).mono (gridPast_le _) le_rfl).aestronglyMeasurable (ρ m)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hGb m ω)
  have hSE : ∀ m, μ[S m | gridPast (k₀ + m)] =ᵐ[μ] G m := by
    intro m
    have e : S m = L m + fun ω => S m ω - L m ω := by
      funext ω
      simp only [Pi.add_apply]
      ring
    have hadd := condExp_add (hLc m).1 (hRint m) (gridPast (k₀ + m))
    rw [e]
    filter_upwards [hadd, (hLc m).2, hGae m] with ω h1' h2' h3'
    rw [h1', Pi.add_apply, h2', h3', Pi.zero_apply, zero_add]
  -- the martingale part and Azuma
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → GridSpace (Site l) n Ωs → ℝ, Y = fun j ω =>
      ∑ m ∈ Finset.range j, ((S m ω - L m ω) - G m ω) := ⟨_, rfl⟩
  have hYm : ∀ j, Measurable[gridPast (k₀ + j)] (Y j) := by
    intro j
    rw [hY]
    refine Finset.measurable_sum _ fun m hm => ?_
    have hmj : m + 1 ≤ j := Finset.mem_range.1 hm
    exact ((hRm m).mono (gridPast_mono (by omega)) le_rfl).sub
      ((hGm m).mono (gridPast_mono (by omega)) le_rfl)
  have hYinc : ∀ j ω, Y (j + 1) ω - Y j ω = (S j ω - L j ω) - G j ω := by
    intro j ω
    rw [hY]
    simp only [Finset.sum_range_succ]
    ring
  have hYc : ∀ j ω, |Y (j + 1) ω - Y j ω| ≤ 2 * ρ j + η := by
    intro j ω
    rw [hYinc]
    have := abs_sub (S j ω - L j ω) (G j ω)
    linarith [hRb j ω, hGb j ω]
  have hYmean : ∀ j, μ[fun ω => Y (j + 1) ω - Y j ω | gridPast (k₀ + j)] =ᵐ[μ] 0 := by
    intro j
    have e : (fun ω => Y (j + 1) ω - Y j ω) = (fun ω => S j ω - L j ω) - G j := by
      funext ω
      rw [hYinc, Pi.sub_apply]
    rw [e]
    have hsub := condExp_sub (hRint j) (hGint j) (gridPast (k₀ + j))
    have hGG : μ[G j | gridPast (k₀ + j)] = G j :=
      condExp_of_stronglyMeasurable (gridPast_le _) (hGm j).stronglyMeasurable (hGint j)
    rw [hGG] at hsub
    filter_upwards [hsub, hGae j] with ω h1' h2'
    rw [h1', Pi.sub_apply, ← h2', sub_self, Pi.zero_apply]
  have hY0 : ∀ ω, Y 0 ω = 0 := fun ω => by rw [hY]; simp
  have hAz := grid_condAzuma (Site l) n Ωs P k₀ (n + 1) Y (fun j => 2 * ρ j + η) A hYm hY0 hYc
    hYmean hA (1 / 1000) (by norm_num)
  -- the unit blocks and the stopped coefficients
  have htm : ∀ k k', k ≤ k' → r.t k ≤ r.t k' := fun k k' h =>
    lm_time_mono r.g (Nat.add_le_add_left h r.k₀)
  obtain ⟨u, hu, hu0, hun, huiff⟩ := lm_blocks n r.t i ht0 fun k k' h _ => htm k k' h
  obtain ⟨a, ha⟩ : ∃ a : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ, a = fun j ω y =>
      if k₀ ≤ j ∧ j - k₀ < τ ω then ac (j - k₀) ω y else 0 := ⟨_, rfl⟩
  have ham : ∀ j y, Measurable[gridPast j] fun ω => a j ω y := by
    intro j y
    rw [ha]
    by_cases hj : k₀ ≤ j
    · obtain ⟨m, rfl⟩ : ∃ m, j = k₀ + m := ⟨j - k₀, by omega⟩
      have hset : MeasurableSet[gridPast (k₀ + m)] {ω | k₀ ≤ k₀ + m ∧ k₀ + m - k₀ < τ ω} := by
        have e : {ω | k₀ ≤ k₀ + m ∧ k₀ + m - k₀ < τ ω} = {ω | τ ω ≤ m}ᶜ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
          omega
        rw [e]
        exact (hτ.1 m).compl
      simp only [Nat.add_sub_cancel_left]
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + m)
      simp only [Nat.add_sub_cancel_left] at hset
      exact Measurable.ite hset (hacm m y) measurable_const
    · simp only [hj, false_and, ite_false]
      exact measurable_const
  have hak : ∀ m ω y, a (k₀ + m) ω y = if m < τ ω then ac m ω y else 0 := by
    intro m ω y
    rw [ha]
    simp
  have hCq : 0 ≤ Cq := (Finset.sum_nonneg fun m _ => hq0 m).trans hq
  set σ := Real.sqrt (Cg * (1 + δ) + Cq) with hσdef
  have hσ2 : σ ^ 2 = Cg * (1 + δ) + Cq := Real.sq_sqrt (by positivity)
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hblock : ∀ b' : ℕ, ∑ m ∈ Finset.Ico (u b') (u (b' + 1)), (r.t (m + 1) - r.t m) ≤
      1 + δ := by
    intro b'
    by_cases hp : u b' < u (b' + 1)
    · rw [lm_tel r.t hp.le]
      have hp1 : u b' ≤ n := by have := hun (b' + 1); omega
      have hlo : i + b' ≤ r.t (u b') := by
        by_contra hc
        exact lt_irrefl _ ((huiff b' (u b') hp1).2 (lt_of_not_ge hc))
      have hq1 : u (b' + 1) - 1 ≤ n := by have := hun (b' + 1); omega
      have hhi : r.t (u (b' + 1) - 1) < i + ↑(b' + 1) :=
        (huiff (b' + 1) (u (b' + 1) - 1) hq1).1 (by omega)
      have hst := ht (u (b' + 1) - 1)
      have e : u (b' + 1) - 1 + 1 = u (b' + 1) := by omega
      rw [e] at hst
      push_cast at hhi
      linarith
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      linarith
  have hbrk : ∀ b' < I, ∀ ω, ∑ j ∈ Finset.Ico (k₀ + u b') (k₀ + u (b' + 1)),
      r.g.stepVarN r.γ j * ∑ y, a j ω y ^ 2 ≤ σ ^ 2 := by
    intro b' _ ω
    rw [lm_sum_shift (fun j => r.g.stepVarN r.γ j * ∑ y, a j ω y ^ 2), hσ2]
    have hterm : ∀ m ∈ Finset.Ico (u b') (u (b' + 1)),
        r.g.stepVarN r.γ (k₀ + m) * ∑ y, a (k₀ + m) ω y ^ 2 ≤
          Cg * (r.t (m + 1) - r.t m) + q m := by
      intro m _
      simp only [hak]
      by_cases hm : m < τ ω
      · simp only [hm, ite_true]
        have hacm' : ∀ y, ac m ω y =
            fderiv ℝ (Fx (r.t (m + 1)) ω) (r.st ω m).2 (Pi.single y 1) := fun y => by
          rw [hac]
          exact Set.indicator_of_mem (show ω ∈ {ω | frozenActive r.g r.γ (r.guard ω) r.x
            r.k₀ r.z₀ m ω} from hact ω m hm) _
        simp only [hacm']
        exact hbr ω m hm
      · simp only [hm, ite_false]
        have := sub_nonneg.2 (htm m (m + 1) (Nat.le_succ m))
        have := hq0 m
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, mul_zero]
        positivity
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hq' : ∑ m ∈ Finset.Ico (u b') (u (b' + 1)), q m ≤ Cq := by
      refine le_trans ?_ hq
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => hq0 m
      have := (Finset.mem_Ico.1 hm).2
      have := hun (b' + 1)
      exact Finset.mem_range.2 (by omega)
    have := mul_le_mul_of_nonneg_left (hblock b') hCg.le
    linarith
  have hUM := grid_condUnitMax (Site l) n Ωs P r.g r.γ r.x σ (1 / 256) I (fun b' => k₀ + u b')
    a A hγ hσ (by norm_num) (fun b₁ b₂ h => Nat.add_le_add_left (hu h) k₀) ham hbrk
    (by rw [hu0, add_zero]; exact hA)
  rw [hσ2] at hUM
  -- the good event
  have hgood : ∀ᵐ ω ∂μ, ∀ m, (m < τ ω →
      |μ[fun ω' => Fx (r.t (m + 1)) ω' (r.st ω' (m + 1)).2 -
          Fx (r.t (m + 1)) ω' (r.st ω' m).2 | gridPast (r.k₀ + m)] ω +
        (Fx (r.t (m + 1)) ω (r.st ω m).2 - Fx (r.t m) ω (r.st ω m).2) -
        (r.t (m + 1) - r.t m) * genT r.γ (fun s => Fx s ω) (r.st ω m).2 (r.t m)| ≤ e m ω) ∧
      μ[S m | gridPast (k₀ + m)] ω = G m ω :=
    ae_all_iff.2 fun m => (h1 m).and (hSE m)
  -- the deterministic block argument on the good event
  have hdet : ∀ ω ∈ A, (∀ m, (m < τ ω →
      |μ[fun ω' => Fx (r.t (m + 1)) ω' (r.st ω' (m + 1)).2 -
          Fx (r.t (m + 1)) ω' (r.st ω' m).2 | gridPast (r.k₀ + m)] ω +
        (Fx (r.t (m + 1)) ω (r.st ω m).2 - Fx (r.t m) ω (r.st ω m).2) -
        (r.t (m + 1) - r.t m) * genT r.γ (fun s => Fx s ω) (r.st ω m).2 (r.t m)| ≤ e m ω) ∧
      μ[S m | gridPast (k₀ + m)] ω = G m ω) →
      ω ∉ {ω | ∃ b' < I, ∃ k, k₀ + u b' ≤ k ∧ k ≤ k₀ + u (b' + 1) ∧
        1 / 256 ≤ |∑ j ∈ Finset.Ico (k₀ + u b') k, boxInd r.x (drawAt ω j) *
          Real.sqrt (r.g.stepVarN r.γ j) * ∑ y, a j ω y * drawAt ω j y|} →
      ω ∉ {ω | ∃ j ≤ n + 1, 1 / 1000 ≤ |Y j ω|} →
      ∀ m ≤ τ ω, Fx (r.t m) ω (r.st ω m).2 ≤ 1 / 2 - 1 / 100 := by
    intro ω hωA hg hL' hY'
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hL' hY'
    have hτn : τ ω ≤ n := by have := hτ.2 ω; omega
    set Lc : ℕ → ℝ := fun m => boxInd r.x (drawAt ω (k₀ + m)) *
      Real.sqrt (r.g.stepVarN r.γ (k₀ + m)) * ∑ y, a (k₀ + m) ω y * drawAt ω (k₀ + m) y
      with hLc
    have hLcL : ∀ m < τ ω, Lc m = L m ω := by
      intro m hm
      rw [hLc, hL]
      simp only [hak, hm, ite_true]
    have hge : ∀ k, i ≤ r.t k := fun k => ht0 ▸ htm 0 k (Nat.zero_le k)
    set B : ℕ → ℕ := fun k => ⌊r.t k - i⌋₊ with hBdef
    have hBt : ∀ k, (B k : ℝ) ≤ r.t k - i ∧ r.t k - i < B k + 1 := fun k =>
      ⟨Nat.floor_le (sub_nonneg.2 (hge k)), Nat.lt_floor_add_one _⟩
    have hBI : ∀ k ≤ τ ω, B k < I := fun k hk => by
      have h := (hBt k).1
      have h' := hI ω k hk
      exact_mod_cast (lt_of_le_of_lt h h')
    have hB : ∀ k ≤ τ ω, u (B k) ≤ k ∧ k < u (B k + 1) := by
      intro k hk
      have hkn : k ≤ n := hk.trans hτn
      refine ⟨?_, (huiff (B k + 1) k hkn).2 ?_⟩
      · by_contra hc
        have := (huiff (B k) k hkn).1 (lt_of_not_ge hc)
        linarith [(hBt k).1]
      · push_cast
        linarith [(hBt k).2]
    have hblkAll : ∀ b' < I, ∀ k', u b' ≤ k' → k' ≤ u (b' + 1) →
        |∑ j ∈ Finset.Ico (u b') k', Lc j| ≤ 1 / 256 := by
      intro b' hb' k' hk1 hk2
      have h := hL' b' hb' (k₀ + k') (Nat.add_le_add_left hk1 _) (Nat.add_le_add_left hk2 _)
      rw [lm_sum_shift (fun j => boxInd r.x (drawAt ω j) * Real.sqrt (r.g.stepVarN r.γ j) *
        ∑ y, a j ω y * drawAt ω j y)] at h
      exact h.le
    have hLsum := lm_blockSum (τ ω) Lc r.t i (1 / 256) u B (by norm_num) hu hB
      (fun k _ => hBt k) (fun k k' h _ => htm k k' h)
      (fun b' hb' k' h1 h2 => hblkAll b' (lt_of_le_of_lt hb' (hBI _ le_rfl)) k' h1 h2)
    have hL1 := lm_blockOne (τ ω) Lc (1 / 256) u B hB
      (fun k hk k' h1 h2 => hblkAll (B k) (hBI k hk) k' h1 h2)
    have hcr := lm_cross (τ ω) (fun m => Fx (r.t m) ω (r.st ω m).2) r.t (fun m => e m ω) Lc
      (fun j => Y j ω) c b (42 / 100) (1 / 256) (1 / 1000) (1 / 1000) δ hc hb (by norm_num)
      hcb hδ (fun k _ => ⟨sub_nonneg.2 (htm k (k + 1) (Nat.le_succ k)), ht k⟩)
      ((hX0 ω hωA).trans (by norm_num)) (fun k _ => hXnn ω k) ?_ ?_ ?_ hL1 hLsum
    · intro m hm
      have := hcr m hm
      have hδb : δ * b ≤ 1 / 1000 * 25 := mul_le_mul hδ1 hb25 hb (by norm_num)
      linarith
    · intro k hk
      obtain ⟨hk1, hk2⟩ := hg k
      have hE := hk1 hk
      rw [show (fun ω' => Fx (r.t (k + 1)) ω' (r.st ω' (k + 1)).2 -
          Fx (r.t (k + 1)) ω' (r.st ω' k).2) = S k from hS ▸ rfl, hk2] at hE
      have hdr := hdrift ω k hk
      have hΔ : 0 ≤ r.t (k + 1) - r.t k := sub_nonneg.2 (htm k (k + 1) (Nat.le_succ k))
      have hdr' := mul_le_mul_of_nonneg_left hdr hΔ
      have hinc := hYinc k ω
      have hLk := hLcL k hk
      have hSk : S k ω = Fx (r.t (k + 1)) ω (r.st ω (k + 1)).2 -
          Fx (r.t (k + 1)) ω (r.st ω k).2 := by rw [hS]
      have hE' := (abs_le.1 hE).2
      change Fx (r.t (k + 1)) ω (r.st ω (k + 1)).2 - Fx (r.t k) ω (r.st ω k).2 ≤
        (r.t (k + 1) - r.t k) * (-c * Fx (r.t k) ω (r.st ω k).2 + b) + e k ω + Lc k +
          (Y (k + 1) ω - Y k ω)
      linarith
    · intro m' m hm'm hm
      refine le_trans ?_ (hes ω)
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k hk _ =>
        he0 ω k (Finset.mem_range.1 hk)
      have := (Finset.mem_Ico.1 hk).2
      exact Finset.mem_range.2 (by omega)
    · intro m hm
      exact (hY' m (by omega)).le
  -- the measure of the bad event
  set BL := {ω | ∃ b' < I, ∃ k, k₀ + u b' ≤ k ∧ k ≤ k₀ + u (b' + 1) ∧
        1 / 256 ≤ |∑ j ∈ Finset.Ico (k₀ + u b') k, boxInd r.x (drawAt ω j) *
          Real.sqrt (r.g.stepVarN r.γ j) * ∑ y, a j ω y * drawAt ω j y|} with hBL
  set BY := {ω | ∃ j ≤ n + 1, 1 / 1000 ≤ |Y j ω|} with hBY
  obtain ⟨N0, hN0⟩ : ∃ N0 : Set (GridSpace (Site l) n Ωs), N0 = {ω | ¬ ∀ m, (m < τ ω →
      |μ[fun ω' => Fx (r.t (m + 1)) ω' (r.st ω' (m + 1)).2 -
          Fx (r.t (m + 1)) ω' (r.st ω' m).2 | gridPast (r.k₀ + m)] ω +
        (Fx (r.t (m + 1)) ω (r.st ω m).2 - Fx (r.t m) ω (r.st ω m).2) -
        (r.t (m + 1) - r.t m) * genT r.γ (fun s => Fx s ω) (r.st ω m).2 (r.t m)| ≤ e m ω) ∧
      μ[S m | gridPast (k₀ + m)] ω = G m ω} := ⟨_, rfl⟩
  have hN00 : μ.real N0 = 0 := by
    rw [measureReal_def, hN0, ae_iff.1 hgood, ENNReal.toReal_zero]
  have hsub : A ∩ {ω | ∃ m ≤ τ ω, 1 / 2 < Fx (r.t m) ω (r.st ω m).2} ⊆
      ((A ∩ BL) ∪ (A ∩ BY)) ∪ N0 := by
    rintro ω ⟨hωA, m, hm, hX⟩
    by_contra hc
    simp only [Set.mem_union, Set.mem_inter_iff, not_or, not_and] at hc
    obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
    have hg : ∀ m, (m < τ ω →
      |μ[fun ω' => Fx (r.t (m + 1)) ω' (r.st ω' (m + 1)).2 -
          Fx (r.t (m + 1)) ω' (r.st ω' m).2 | gridPast (r.k₀ + m)] ω +
        (Fx (r.t (m + 1)) ω (r.st ω m).2 - Fx (r.t m) ω (r.st ω m).2) -
        (r.t (m + 1) - r.t m) * genT r.γ (fun s => Fx s ω) (r.st ω m).2 (r.t m)| ≤ e m ω) ∧
      μ[S m | gridPast (k₀ + m)] ω = G m ω := by
      rw [hN0] at hc3
      simpa only [Set.mem_ofPred_eq, not_not] using hc3
    have := hdet ω hωA hg (hc1 hωA) (hc2 hωA) m hm
    linarith
  calc μ.real (A ∩ {ω | ∃ m ≤ τ ω, 1 / 2 < Fx (r.t m) ω (r.st ω m).2})
      ≤ μ.real (((A ∩ BL) ∪ (A ∩ BY)) ∪ N0) := measureReal_mono hsub
    _ ≤ μ.real (A ∩ BL) + μ.real (A ∩ BY) + μ.real N0 :=
        (measureReal_union_le _ _).trans (by
          have := measureReal_union_le (μ := μ) (A ∩ BL) (A ∩ BY)
          linarith)
    _ ≤ _ := by
        rw [hN00, add_zero]
        have e1 : A ∩ BL = A ∩ {ω | ∃ i' < I, ∃ k, k₀ + u i' ≤ k ∧ k ≤ k₀ + u (i' + 1) ∧
            1 / 256 ≤ |∑ j ∈ Finset.Ico (k₀ + u i') k, boxInd r.x (drawAt ω j) *
              Real.sqrt (r.g.stepVarN r.γ j) * ∑ y, a j ω y * drawAt ω j y|} := rfl
        rw [e1]
        have := add_le_add hUM hAz
        linarith

end Row

/-! ## The union bound over the low rows -/

section Final

/-- The union bound over `|low|·M` rows, `M ≤ e^{C_lab p}`, §15.5 [sub:continuation-5]: with
`γp ≤ (2²⁰C_sumΛ)^{−1}`, `Λ = D + C_lab + 2 + log(12|low|)`, block variance `σ² ≤ 5C_sumγ` and
Azuma variance `S² ≤ 4N_g^{−34}`, `N_g ≥ 8·10⁶(6|low| + D + C_lab)` and `p ≤ N_g`, the sum of the
row bounds is at most `e^{−Dp}`. -/
private theorem lm_final (M Ng p D Cl Csum γ σ2 S2 : ℝ) (nl : ℕ) (hp : 1 ≤ p) (hpN : p ≤ Ng)
    (hD : 0 < D) (hCl : 0 ≤ Cl) (hM : M ≤ Real.exp (Cl * p)) (hnl : 1 ≤ nl)
    (hCs : 1 ≤ Csum)
    (hγp : γ * p ≤ 1 / (1048576 * Csum * (D + Cl + 2 + Real.log (12 * nl))))
    (hσ2 : σ2 ≤ 5 * Csum * γ) (hσ20 : 0 < σ2)
    (hS2 : S2 ≤ 4 / Ng ^ 34) (hS20 : 0 < S2) (hNaz : 8 * 10 ^ 6 * (6 * nl + D + Cl) ≤ Ng) :
    nl * M * (2 * ((⌊p⌋₊ + 1 : ℕ) : ℝ) * Real.exp (-(1 / 256) ^ 2 / (2 * σ2)) +
      2 * Real.exp (-(1 / 1000) ^ 2 / (2 * S2))) ≤ Real.exp (-(D * p)) := by
  have hNg1 : 1 ≤ Ng := hp.trans hpN
  have hNg0 : 0 < Ng := by linarith
  have hp0 : 0 < p := by linarith
  have hnl' : (1 : ℝ) ≤ nl := by exact_mod_cast hnl
  have hl12 : 0 ≤ Real.log (12 * nl) := Real.log_nonneg (by linarith)
  set Λ := D + Cl + 2 + Real.log (12 * nl) with hΛ
  have hΛ0 : 0 < Λ := by linarith
  set W := Real.exp (-(D * p)) with hWdef
  have hW0 : 0 < W := Real.exp_pos _
  set eC := Real.exp (Cl * p) with heC
  have heC0 : 0 < eC := Real.exp_pos _
  set e1 := Real.exp p with he1
  have he10 : 0 < e1 := Real.exp_pos _
  -- the unit-block part
  have hγp' : γ * p * (Csum * Λ) ≤ 1 / 1048576 := by
    have h := mul_le_mul_of_nonneg_right hγp (by positivity : 0 ≤ Csum * Λ)
    have e : 1 / (1048576 * Csum * Λ) * (Csum * Λ) = 1 / 1048576 := by
      field_simp
    linarith
  have hE1 : Real.exp (-(1 / 256) ^ 2 / (2 * σ2)) ≤ Real.exp (-(p * Λ)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h1 : p * Λ * (2 * σ2) ≤ p * Λ * (2 * (5 * Csum * γ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : p * Λ * (2 * (5 * Csum * γ)) = 10 * (γ * p * (Csum * Λ)) := by ring
    nlinarith
  have hE1' : Real.exp (-(p * Λ)) ≤ 1 / (12 * nl) * (W / (eC * e1)) := by
    have e : 1 / (12 * nl) * (W / (eC * e1)) =
        Real.exp (-(D * p) - Cl * p - p - Real.log (12 * nl)) := by
      rw [Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log (by positivity), hWdef, heC, he1]
      ring
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have h1 : Real.log (12 * nl) ≤ p * Real.log (12 * nl) := le_mul_of_one_le_left hl12 hp
    rw [hΛ]
    nlinarith
  have hI : (((⌊p⌋₊ + 1 : ℕ) : ℝ)) ≤ e1 := by
    have h1 := Nat.floor_le hp0.le
    have h2 := Real.add_one_le_exp p
    push_cast
    linarith
  have hT1 : nl * M * (2 * ((⌊p⌋₊ + 1 : ℕ) : ℝ) * Real.exp (-(1 / 256) ^ 2 / (2 * σ2))) ≤
      W / 6 := by
    have hE := hE1.trans hE1'
    have hI0 : (0 : ℝ) ≤ ((⌊p⌋₊ + 1 : ℕ) : ℝ) := by positivity
    calc nl * M * (2 * ((⌊p⌋₊ + 1 : ℕ) : ℝ) * Real.exp (-(1 / 256) ^ 2 / (2 * σ2))) ≤
          nl * eC * (2 * e1 * (1 / (12 * nl) * (W / (eC * e1)))) := by
          gcongr
      _ = W / 6 := by field_simp; ring
  -- the Azuma part
  have hX : Real.log (6 * nl) + (D + Cl) * p ≤ Ng ^ 34 / (8 * 10 ^ 6) := by
    have h1 : Real.log (6 * nl) ≤ 6 * nl := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 * nl by positivity)
      linarith
    have h3 : (D + Cl) * p ≤ (D + Cl) * Ng := mul_le_mul_of_nonneg_left hpN (by linarith)
    have h4 : Ng ^ 2 ≤ Ng ^ 34 := pow_le_pow_right₀ hNg1 (by norm_num)
    have h5 : 6 * nl + (D + Cl) * Ng ≤ Ng * (6 * nl + D + Cl) := by nlinarith
    have h6 : Ng * (6 * nl + D + Cl) ≤ Ng * (Ng / (8 * 10 ^ 6)) :=
      mul_le_mul_of_nonneg_left (by rw [le_div_iff₀ (by norm_num)]; linarith) hNg0.le
    have e : Ng * (Ng / (8 * 10 ^ 6)) = Ng ^ 2 / (8 * 10 ^ 6) := by ring
    have h7 : Ng ^ 2 / (8 * 10 ^ 6) ≤ Ng ^ 34 / (8 * 10 ^ 6) :=
      div_le_div_of_nonneg_right h4 (by norm_num)
    linarith
  have hE2 : Real.exp (-(1 / 1000) ^ 2 / (2 * S2)) ≤ W / (6 * nl * eC) := by
    have h1 : -(1 / 1000) ^ 2 / (2 * S2) ≤ -(D * p) - (Real.log (6 * nl) + Cl * p) := by
      have h0 : (1 / 1000) ^ 2 / (2 * S2) ≥ Real.log (6 * nl) + (D + Cl) * p := by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]
        have h2 : Ng ^ 34 / (8 * 10 ^ 6) * (2 * S2) ≤ (1 / 1000) ^ 2 := by
          have h3 : 2 * S2 ≤ 8 / Ng ^ 34 := by
            have e : 8 / Ng ^ 34 = 2 * (4 / Ng ^ 34) := by ring
            linarith
          calc Ng ^ 34 / (8 * 10 ^ 6) * (2 * S2) ≤ Ng ^ 34 / (8 * 10 ^ 6) * (8 / Ng ^ 34) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = (1 / 1000) ^ 2 := by field_simp; norm_num
        have h4 : 0 ≤ 2 * S2 := by linarith
        nlinarith
      rw [neg_div]
      linarith
    refine (Real.exp_le_exp.2 h1).trans (le_of_eq ?_)
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (by positivity)]
  have hT2 : nl * M * (2 * Real.exp (-(1 / 1000) ^ 2 / (2 * S2))) ≤ W / 3 := by
    calc nl * M * (2 * Real.exp (-(1 / 1000) ^ 2 / (2 * S2))) ≤
          nl * eC * (2 * (W / (6 * nl * eC))) := by gcongr
      _ = W / 3 := by field_simp; ring
  rw [mul_add]
  linarith

end Final

/-! ## Step facts along the run -/

/-- The one-step Taylor error is nonnegative. -/
private theorem lm_taylorErr_nonneg (d : ℕ) {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) :
    0 ≤ taylorErr d v x := by
  unfold taylorErr gaussTail
  have := Real.rpow_nonneg hv (3 / 2)
  have := Real.rpow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (3 / 2)
  have := Real.sqrt_nonneg v
  have := Real.exp_pos (-x ^ 2 / 2)
  positivity

/-- The step variances from node `k₀` on sum to at most `γ`. -/
private theorem lm_sumVar {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k₀ M : ℕ) :
    ∑ m ∈ Finset.range M, g.stepVarN γ (k₀ + m) ≤ γ := by
  have e : ∑ m ∈ Finset.range M, g.stepVarN γ (k₀ + m) =
      remVar γ (gridTime g (k₀ + 0)) - remVar γ (gridTime g (k₀ + M)) := by
    rw [← Finset.sum_range_sub' (fun m => remVar γ (gridTime g (k₀ + m)))]
    exact Finset.sum_congr rfl fun m _ => (lm_gridStep g hγ (k₀ + m)).2.2.2.1
  rw [e]
  have h0 := (lm_gridStep g hγ (k₀ + 0)).1
  have h1 : remVar γ (gridTime g (k₀ + 0)) ≤ γ := by
    unfold remVar
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 h0)
    nlinarith
  have h2 : 0 ≤ remVar γ (gridTime g (k₀ + M)) := mul_nonneg hγ (Real.exp_pos _).le
  linarith

/-- The truncation level `x ≥ truncCap d n N_g D′` with `D′ ≥ A_F + 4` gives
`e^{−x²/2} ≤ (2nd N_g^{A_F}N_g⁶)^{−1}`. -/
private theorem lm_expTrunc (d n : ℕ) (Ng D' AF x : ℝ) (hn : 0 < n) (hd : 1 ≤ d)
    (hNg : 1 ≤ Ng) (hAF : 0 ≤ AF) (hD' : AF + 4 ≤ D') (hx : truncCap d n Ng D' ≤ x) :
    Real.exp (-x ^ 2 / 2) ≤ 1 / (2 * n * d * Ng ^ AF * Ng ^ 6) := by
  have hNg0 : 0 < Ng := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlN : 0 ≤ Real.log Ng := Real.log_nonneg hNg
  have h2nd : 0 < (2 * n * d : ℝ) := by positivity
  have hl2 : 0 ≤ Real.log (2 * n * d) := Real.log_nonneg (by nlinarith)
  have hin : 0 ≤ 2 * Real.log (2 * n * d) + 2 * (D' + 2) * Real.log Ng := by
    have : 0 ≤ D' + 2 := by linarith
    positivity
  have hx0 : 0 ≤ x := (Real.sqrt_nonneg _).trans hx
  have hx2 : 2 * Real.log (2 * n * d) + 2 * (D' + 2) * Real.log Ng ≤ x ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
    rwa [Real.sq_sqrt hin] at h
  have hmono : (AF + 6) * Real.log Ng ≤ (D' + 2) * Real.log Ng :=
    mul_le_mul_of_nonneg_right (by linarith) hlN
  have e : 1 / (2 * n * d * Ng ^ AF * Ng ^ 6) =
      Real.exp (-(Real.log (2 * n * d) + (AF + 6) * Real.log Ng)) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log h2nd, mul_comm (AF + 6), ← Real.rpow_def_of_pos
      hNg0, Real.rpow_add hNg0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  rw [e]
  refine Real.exp_le_exp.2 ?_
  linarith

/-- A coordinate value of a linear form is at most its norm. -/
private theorem lm_single_le {l : ℕ} [NeZero l] (L : (Site l → ℝ) →L[ℝ] ℝ) (y : Site l) :
    |L (Pi.single y 1)| ≤ ‖L‖ := by
  have h2 : ‖(Pi.single y (1 : ℝ) : Site l → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => ?_
    by_cases h : z = y
    · subst h
      simp
    · simp [h]
  rw [← Real.norm_eq_abs]
  calc ‖L (Pi.single y 1)‖ ≤ ‖L‖ * ‖(Pi.single y (1 : ℝ) : Site l → ℝ)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖L‖ := mul_one _

/-! ## The low moments along the stopped run -/

/-- The torus has `l²` sites. -/
private theorem lm_card {l : ℕ} [NeZero l] : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- The ceiling `H(s) = H° + H⁺e^{−(s−i)/100}` lies in `[H°, H° + H⁺]` for `s ≥ i`. -/
private theorem lm_ceil_bounds {Hc Hp i s : ℝ} (hHp : 0 ≤ Hp) (hs : i ≤ s) :
    Hc ≤ ceilH Hc Hp i s ∧ ceilH Hc Hp i s ≤ Hc + Hp := by
  have h1 : Real.exp (-(s - i) / 100) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h0 := Real.exp_pos (-(s - i) / 100)
  unfold ceilH
  constructor <;> nlinarith

/-- The Azuma variance of a row: with `ρ_m = N_g^{A_F}v_mx²/(2H°)` and `η = (N_g^{17}(n+1))^{−1}`,
`0 < ∑_{m ≤ n}(2ρ_m + η)² ≤ 4N_g^{−34}` under the mesh `N_g^{−(2A_F+36)}` and `x² ≤ N_g`. -/
private theorem lm_azVar {n : ℕ} (g : GridNodes n) (γ Ng AF x Hc : ℝ) (k₀ : ℕ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hNg : 1 ≤ Ng) (hAF0 : 0 ≤ AF) (hmesh : g.MeshCond Ng (2 * AF + 36))
    (hxN : x ^ 2 ≤ Ng) (hHc : 1 ≤ Hc) :
    0 < ∑ m ∈ Finset.range (n + 1), (2 * (Ng ^ AF * g.stepVarN γ (k₀ + m) * x ^ 2 / (2 * Hc)) +
      1 / (Ng ^ 17 * (n + 1))) ^ 2 ∧
    ∑ m ∈ Finset.range (n + 1), (2 * (Ng ^ AF * g.stepVarN γ (k₀ + m) * x ^ 2 / (2 * Hc)) +
      1 / (Ng ^ 17 * (n + 1))) ^ 2 ≤ 4 / Ng ^ 34 := by
  have hNg0 : 0 < Ng := by linarith
  set ν : ℝ := Ng ^ AF with hνdef
  have hν1 : 1 ≤ ν := Real.one_le_rpow hNg hAF0
  have hHc0 : 0 < Hc := by linarith
  set η : ℝ := 1 / (Ng ^ 17 * (n + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hmeshν : g.mesh ≤ 1 / (Ng ^ 36 * ν ^ 2) := by
    have e : Ng ^ (-(2 * AF + 36)) = 1 / (Ng ^ 36 * ν ^ 2) := by
      rw [Real.rpow_neg hNg0.le, Real.rpow_add hNg0, show 2 * AF = AF * 2 by ring,
        Real.rpow_mul hNg0.le, Real.rpow_two, show (36 : ℝ) = ((36 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div, mul_comm]
    have h := hmesh
    unfold GridNodes.MeshCond at h
    rw [e] at h
    exact h
  have hv : ∀ m, 0 ≤ g.stepVarN γ (k₀ + m) ∧ g.stepVarN γ (k₀ + m) ≤ 1 / (Ng ^ 36 * ν ^ 2) := by
    intro m
    obtain ⟨h0, -, hm, -, hv0, hv1⟩ := lm_gridStep g hγ.le (k₀ + m)
    have hβ : remVar γ (gridTime g (k₀ + m)) ≤ 1 := by
      unfold remVar
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 h0)
      nlinarith [Real.exp_pos (-gridTime g (k₀ + m))]
    have hΔ : 0 ≤ gridTime g (k₀ + m + 1) - gridTime g (k₀ + m) := by
      have := (lm_gridStep g hγ.le (k₀ + m)).2.1
      linarith
    refine ⟨hv0, hv1.trans ?_⟩
    calc remVar γ (gridTime g (k₀ + m)) * (gridTime g (k₀ + m + 1) - gridTime g (k₀ + m)) ≤
        1 * g.mesh := mul_le_mul hβ hm hΔ zero_le_one
      _ ≤ _ := by rw [one_mul]; exact hmeshν
  have hρ : ∀ m, (2 * (ν * g.stepVarN γ (k₀ + m) * x ^ 2 / (2 * Hc))) ^ 2 ≤
      g.stepVarN γ (k₀ + m) / Ng ^ 34 := by
    intro m
    obtain ⟨hv0, hv1⟩ := hv m
    set v := g.stepVarN γ (k₀ + m)
    have h1 : 2 * (ν * v * x ^ 2 / (2 * Hc)) ≤ ν * v * Ng := by
      rw [show 2 * (ν * v * x ^ 2 / (2 * Hc)) = ν * v * x ^ 2 / Hc by field_simp]
      rw [div_le_iff₀ hHc0]
      have h2 : ν * v * x ^ 2 ≤ ν * v * Ng := mul_le_mul_of_nonneg_left hxN (by positivity)
      have h3 : ν * v * Ng ≤ ν * v * Ng * Hc := le_mul_of_one_le_right (by positivity) hHc
      linarith
    have h0 : 0 ≤ 2 * (ν * v * x ^ 2 / (2 * Hc)) := by positivity
    have h4 := pow_le_pow_left₀ h0 h1 2
    have h5 : (ν * v * Ng) ^ 2 ≤ v / Ng ^ 34 := by
      have e : (ν * v * Ng) ^ 2 = v * (v * (ν ^ 2 * Ng ^ 2)) := by ring
      rw [e]
      have h6 : v * (ν ^ 2 * Ng ^ 2) ≤ 1 / (Ng ^ 36 * ν ^ 2) * (ν ^ 2 * Ng ^ 2) :=
        mul_le_mul_of_nonneg_right hv1 (by positivity)
      have e2 : 1 / (Ng ^ 36 * ν ^ 2) * (ν ^ 2 * Ng ^ 2) = 1 / Ng ^ 34 := by
        field_simp
      rw [e2] at h6
      calc v * (v * (ν ^ 2 * Ng ^ 2)) ≤ v * (1 / Ng ^ 34) := mul_le_mul_of_nonneg_left h6 hv0
        _ = v / Ng ^ 34 := by ring
    linarith
  constructor
  · refine lt_of_lt_of_le (by positivity : 0 < η ^ 2) ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun m => (2 * (ν * g.stepVarN γ (k₀ + m) *
      x ^ 2 / (2 * Hc)) + η) ^ 2) (fun m _ => sq_nonneg _) (Finset.mem_range.2 n.succ_pos))
    have h0 : 0 ≤ 2 * (ν * g.stepVarN γ (k₀ + 0) * x ^ 2 / (2 * Hc)) := by
      have := (hv 0).1
      positivity
    exact pow_le_pow_left₀ hη0.le (by linarith) 2
  · have hterm : ∀ m ∈ Finset.range (n + 1),
        (2 * (ν * g.stepVarN γ (k₀ + m) * x ^ 2 / (2 * Hc)) + η) ^ 2 ≤
          2 * (g.stepVarN γ (k₀ + m) / Ng ^ 34) + 2 * η ^ 2 := by
      intro m _
      have := hρ m
      nlinarith [sq_nonneg (2 * (ν * g.stepVarN γ (k₀ + m) * x ^ 2 / (2 * Hc)) - η)]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hs := (lm_sumVar g hγ.le k₀ (n + 1)).trans hγ1
    have h1 : 2 * ((∑ m ∈ Finset.range (n + 1), g.stepVarN γ (k₀ + m)) / Ng ^ 34) ≤
        2 / Ng ^ 34 := by
      have := div_le_div_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ Ng ^ 34)
      have e : 2 * (1 / Ng ^ 34) = 2 / Ng ^ 34 := by ring
      linarith
    have h2 : ((n + 1 : ℕ) : ℝ) * (2 * η ^ 2) ≤ 2 / Ng ^ 34 := by
      rw [hη]
      push_cast
      have hn : (1 : ℝ) ≤ n + 1 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      rw [show ((n : ℝ) + 1) * (2 * (1 / (Ng ^ 17 * ((n : ℝ) + 1))) ^ 2) =
        2 / Ng ^ 34 / ((n : ℝ) + 1) by field_simp]
      exact div_le_self (by positivity) hn
    have e : (4 : ℝ) / Ng ^ 34 = 2 / Ng ^ 34 + 2 / Ng ^ 34 := by ring
    linarith

/-- One low row along the stopped run, from the node drift and bracket at every node before
`τ`, the grid step of `lowNode_runStep` and the grid caps of `derivCaps_grid`: the probability on
`A` that `X_{j,a}` exceeds `1/2` up to `τ` is at most the unit-block bound plus the Azuma bound. -/
private theorem lm_rowRun {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (r : Run l n Ωs) (Ng AF D N0 i Hc Hp p : ℝ) (j : ℕ) (a : Site l)
    (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)) (c b Cs : ℝ)
    (hsz : GridSizes l r.γ r.g Ng r.x N0 AF D) (hN10 : 10 ≤ Ng) (hAF0 : 0 ≤ AF)
    (hN35 : 10 ^ 5 * (1 + Hp / Hc) ≤ Ng ^ 35) (hT : gridTime r.g n ≤ pVol l)
    (hlen : ∀ ω, ∀ m ≤ τ ω, r.t m - i ≤ p)
    (ht0 : r.t 0 = i) (hi0 : 0 ≤ i) (hB : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀)
    (hA : MeasurableSet[gridPast r.k₀] A) (hτ : r.IsStop τ) (hAB : r.AliveBefore τ)
    (hHc1 : 1 ≤ Hc) (hHp : 0 ≤ Hp)
    (hcj : 0 ≤ c) (hbj : 0 ≤ b) (hbj25 : b ≤ 25) (hcbj : 1 / 256 ≤ c * (42 / 100) - b)
    (hCs : 0 < Cs)
    (hdrift : ∀ ω m, m < τ ω →
      genT r.γ (rowX (r.H0 ω) r.E r.γ Hc Hp i j a) (r.st ω m).2 (r.t m) ≤
        -c * rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t m) (r.st ω m).2 + b)
    (hbrk : ∀ ω m, m < τ ω →
      bracketT r.γ (rowX (r.H0 ω) r.E r.γ Hc Hp i j a) (r.st ω m).2 (r.t m) ≤ Cs * r.γ / Hc ^ 2)
    (hrun : ∀ m, (∀ᵐ ω ∂gridMeasure P, frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω →
        |(gridMeasure P)[fun ω' =>
            rowX (r.H0 ω') r.E r.γ Hc Hp i j a (r.t (m + 1)) (r.st ω' (m + 1)).2 -
              rowX (r.H0 ω') r.E r.γ Hc Hp i j a (r.t (m + 1)) (r.st ω' m).2 |
              gridPast (r.k₀ + m)] ω +
            (rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (m + 1)) (r.st ω m).2 -
              rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t m) (r.st ω m).2) -
            (r.t (m + 1) - r.t m) *
              genT r.γ (rowX (r.H0 ω) r.E r.γ Hc Hp i j a) (r.st ω m).2 (r.t m)| ≤
          Ng ^ AF * taylorErr (Fintype.card (Site l)) (r.g.stepVarN r.γ (r.k₀ + m)) r.x / Hc +
            (r.t (m + 1) - r.t m) ^ 2 *
              (2 * Fintype.card (Site l) * Ng ^ AF + |rowF (r.dat ω m) j a|) / Hc) ∧
      ∀ ω, frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω →
        (∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x) →
        |rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (m + 1)) (r.st ω (m + 1)).2 -
            rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (m + 1)) (r.st ω m).2 -
            Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) *
              fderiv ℝ (rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (m + 1))) (r.st ω m).2
                (drawAt ω (r.k₀ + m))| ≤
          Ng ^ AF * r.g.stepVarN r.γ (r.k₀ + m) * r.x ^ 2 / (2 * Hc))
    (hcap : ∀ ω k, ∀ Z ∈ r.guard ω k,
      Anderson2D.Grid.DerivCap
          (fun Z => rowF (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g (k + 1))) j a) Z
          (Real.sqrt (r.g.stepVarN r.γ k) * r.x) (Ng ^ AF) ∧
        (∀ y, |fderiv ℝ (fun Z => rowF (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g (k + 1)))
            j a) Z (Pi.single y 1) -
          fderiv ℝ (fun Z => rowF (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g k)) j a) Z
            (Pi.single y 1)| ≤ Ng ^ AF * (gridTime r.g (k + 1) - gridTime r.g k)) ∧
        Anderson2D.Grid.DerivCap
          (fun Z => rowF (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g k)) j a) Z 0 (Ng ^ AF))
    (hX0 : ∀ ω ∈ A, (r.dat ω 0).J j ≤ ceilH Hc Hp i i / 4)
    (hJ : ∀ ω m, m < τ ω → (r.dat ω m).J j ≤ ceilH Hc Hp i (r.t m)) :
    (gridMeasure P).real (A ∩ {ω | ∃ m ≤ τ ω,
      1 / 2 < rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t m) (r.st ω m).2}) ≤
      (2 * ((⌊p⌋₊ + 1 : ℕ) : ℝ) * Real.exp (-(1 / 256) ^ 2 /
          (2 * (2 * (Cs * r.γ / Hc ^ 2) * (1 + r.g.mesh) + r.γ))) +
        2 * Real.exp (-(1 / 1000) ^ 2 / (2 * ∑ m ∈ Finset.range (n + 1),
          (2 * (Ng ^ AF * r.g.stepVarN r.γ (r.k₀ + m) * r.x ^ 2 / (2 * Hc)) +
            1 / (Ng ^ 17 * (n + 1))) ^ 2))) * (gridMeasure P).real A := by
  obtain ⟨hγ, hγ1, hγV, -, hlN, hmesh, hx1, htr, hxN⟩ := hsz
  have hNg1 : (1 : ℝ) ≤ Ng := by linarith
  have hNg0 : (0 : ℝ) < Ng := by linarith
  set ν : ℝ := Ng ^ AF with hνdef
  have hν1 : 1 ≤ ν := Real.one_le_rpow hNg1 hAF0
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := lm_card
  have hdN : (Fintype.card (Site l) : ℝ) ≤ Ng := hcard ▸ hlN
  have hd1 : 1 ≤ Fintype.card (Site l) := Fintype.card_pos
  have hx0 : 0 ≤ r.x := by linarith
  have hHc0 : 0 < Hc := lt_of_lt_of_le one_pos hHc1
  -- the mesh
  have hmeshν : r.g.mesh ≤ 1 / (Ng ^ 36 * ν ^ 2) := by
    have e : Ng ^ (-(2 * AF + 36)) = 1 / (Ng ^ 36 * ν ^ 2) := by
      rw [Real.rpow_neg hNg0.le, Real.rpow_add hNg0, show 2 * AF = AF * 2 by ring,
        Real.rpow_mul hNg0.le, Real.rpow_two, show (36 : ℝ) = ((36 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div, mul_comm]
    have h := hmesh
    unfold GridNodes.MeshCond at h
    rw [e] at h
    exact h
  have hmesh0 : 0 ≤ r.g.mesh := by
    have h := lm_gridStep r.g hγ.le 0
    linarith [h.2.1, h.2.2.1]
  have hmeshs : 1 / (Ng ^ 36 * ν ^ 2) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (10 : ℝ) ^ 36 ≤ Ng ^ 36 := pow_le_pow_left₀ (by norm_num) hN10 36
    have h2 : 1 ≤ ν ^ 2 := one_le_pow₀ hν1
    nlinarith
  have hδ1 : r.g.mesh ≤ 1 / 1000 := hmeshν.trans hmeshs
  -- times
  have htm : ∀ m m', m ≤ m' → r.t m ≤ r.t m' := fun m m' h =>
    lm_time_mono r.g (Nat.add_le_add_left h _)
  have htp : ∀ m, r.t m ≤ pVol l := fun m => (lm_time_le_last r.g _).trans hT
  have hti : ∀ m, i ≤ r.t m := fun m => ht0 ▸ htm 0 m (Nat.zero_le m)
  have hstp : ∀ m, r.t (m + 1) - r.t m ≤ r.g.mesh := fun m =>
    (lm_gridStep r.g hγ.le (r.k₀ + m)).2.2.1
  have hpVN : pVol l ≤ Ng := by
    unfold pVol
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (l : ℝ) ^ 2 by positivity)]
  -- the time and variance facts of one step
  have hΔ : ∀ m, 0 ≤ r.t (m + 1) - r.t m := fun m => sub_nonneg.2 (htm m (m + 1) (Nat.le_succ m))
  have hv0 : ∀ m, 0 ≤ r.g.stepVarN r.γ (r.k₀ + m) := fun m =>
    (lm_gridStep r.g hγ.le (r.k₀ + m)).2.2.2.2.1
  have hvΔ : ∀ m, r.g.stepVarN r.γ (r.k₀ + m) ≤ r.t (m + 1) - r.t m := by
    intro m
    have h := (lm_gridStep r.g hγ.le (r.k₀ + m)).2.2.2.2.2
    have h1 : remVar r.γ (r.t m) ≤ 1 := by
      have h0 : 0 ≤ r.t m := (lm_gridStep r.g hγ.le (r.k₀ + m)).1
      have h3 : Real.exp (-r.t m) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h0])
      have h4 := Real.exp_pos (-r.t m)
      change r.γ * Real.exp (-r.t m) ≤ 1
      nlinarith only [h3, h4, hγ1, hγ]
    have h2 : remVar r.γ (r.t m) * (r.t (m + 1) - r.t m) ≤ r.t (m + 1) - r.t m :=
      mul_le_of_le_one_left (hΔ m) h1
    exact h.trans h2
  have hceil : ∀ s, 0 < ceilH Hc Hp i s := fun s => by
    unfold ceilH
    have := Real.exp_pos (-(s - i) / 100)
    positivity
  have hceil1 : ∀ s, 1 ≤ ceilH Hc Hp i s := fun s => by
    unfold ceilH
    have := mul_nonneg hHp (Real.exp_pos (-(s - i) / 100)).le
    linarith only [this, hHc1]
  refine lm_row P r (fun s ω Z => rowX (r.H0 ω) r.E r.γ Hc Hp i j a s Z) τ A i c b r.g.mesh ν
    (2 * (Cs * r.γ / Hc ^ 2)) r.γ (1 / (Ng ^ 17 * (n + 1))) (⌊p⌋₊ + 1)
    (fun m ω => ν * taylorErr (Fintype.card (Site l)) (r.g.stepVarN r.γ (r.k₀ + m)) r.x /
        Hc + (r.t (m + 1) - r.t m) ^ 2 *
          (2 * Fintype.card (Site l) * ν + |rowF (r.dat ω m) j a|) / Hc)
    (fun m => ν * r.g.stepVarN r.γ (r.k₀ + m) * r.x ^ 2 / (2 * Hc))
    (fun m => 2 * r.g.stepVarN r.γ (r.k₀ + m) * Fintype.card (Site l) *
      (ν * (r.t (m + 1) - r.t m) * (2 / Hc)) ^ 2)
    hγ hτ ?_ ?_ ?_ hA hcj hbj hbj25 hcbj hmesh0 hδ1 hstp ht0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · exact fun ω m hm => hAB ω m hm
  · exact fun m s => lm_rowX_meas r hγ hB hz _ _ i j a m s
  · exact fun m y => (lowNode_measurable r hγ hB hz τ hτ (Hc) (Hp) i j a m).2 y
  · intro ω m hm
    have h1 := hlen ω m hm
    have h2 := Nat.lt_floor_add_one p
    push_cast
    linarith only [h1, h2]
  · intro ω hω
    have h1 : rowF (r.dat ω 0) j a ≤ (r.dat ω 0).J j := lm_rowF_le_J (hB.2 ω) hγ _ j a
    have h2 := hX0 ω hω
    change rowF (r.dat ω 0) j a / ceilH (Hc) (Hp) i (r.t 0) ≤ 1 / 4
    rw [div_le_iff₀ (hceil _), ht0]
    linarith only [h1, h2]
  · intro ω m
    exact div_nonneg (lm_rowF_nonneg _ _ hγ _ j a) (hceil _).le
  · exact fun ω m hm => hdrift ω m hm
  · intro m
    filter_upwards [(hrun m).1] with ω hω hm
    exact hω (hAB ω m hm)
  · exact fun ω m hact hbox => (hrun m).2 ω hact hbox
  · intro ω m hact y
    obtain ⟨c1, -, -⟩ := hcap ω (r.k₀ + m) (r.st ω m).2 hact.2
    obtain ⟨hcd, hb⟩ := c1 _ (Metric.mem_closedBall_self (by positivity))
    have hD1 := hb 1 (Finset.mem_Icc.2 ⟨le_rfl, by norm_num⟩)
    rw [norm_iteratedFDeriv_one] at hD1
    change |fderiv ℝ (fun Z => rowF (stateData' (r.H0 ω) r.E r.γ (Z, gridTime r.g (r.k₀ + m + 1)))
      j a / ceilH Hc Hp i (gridTime r.g (r.k₀ + m + 1))) (r.st ω m).2 (Pi.single y 1)| ≤ ν
    rw [lm_fderiv_div (hcd.differentiableAt (by norm_num)), abs_div,
      abs_of_pos (hceil _)]
    have h3 := (lm_single_le (fderiv ℝ (fun Z => rowF (stateData' (r.H0 ω) r.E r.γ
      (Z, gridTime r.g (r.k₀ + m + 1))) j a) (r.st ω m).2) y).trans hD1
    exact (div_le_self (abs_nonneg _) (hceil1 _)).trans h3
  · intro ω m _
    have := lm_taylorErr_nonneg (Fintype.card (Site l)) (hv0 m) hx0
    have := abs_nonneg (rowF (r.dat ω m) j a)
    positivity
  · intro ω
    have hτn : τ ω ≤ n := by have := hτ.2 ω; omega
    refine lm_errSum (Fintype.card (Site l)) n (τ ω) Ng ν r.x (Hc) (Hp) r.g.mesh
      (fun m => r.g.stepVarN r.γ (r.k₀ + m)) (fun m => r.t (m + 1) - r.t m)
      (fun m => rowF (r.dat ω m) j a) hd1 hdN hNg1 hν1 hx1 hxN hHc1 hHp hτn hmeshν ?_
      (fun m _ => ⟨hv0 m, hvΔ m⟩) (fun m _ => ⟨hΔ m, hstp m⟩)
      ((lm_sumVar r.g hγ.le r.k₀ (τ ω)).trans hγ1) ?_ ?_ hN10 ?_
    · intro hn
      have h := lm_expTrunc (Fintype.card (Site l)) n Ng (max (D + 2) (AF + 4)) AF r.x hn hd1
        hNg1 hAF0 (le_max_right _ _) htr
      refine h.trans (le_of_eq ?_)
      ring
    · rw [Finset.sum_range_sub (fun m => r.t m), ht0]
      linarith only [htp (τ ω), hi0, hpVN]
    · intro m hm
      have h1 : 0 ≤ rowF (r.dat ω m) j a :=
        lm_rowF_nonneg (r.H0 ω) r.E hγ ((r.st ω m).2, r.t m) j a
      have h2 : rowF (r.dat ω m) j a ≤ (r.dat ω m).J j := lm_rowF_le_J (hB.2 ω) hγ _ j a
      have h3 := hJ ω m hm
      have h4 := (lm_ceil_bounds (Hc := Hc) hHp (hti m)).2
      rw [abs_of_nonneg h1]
      linarith only [h2, h3, h4]
    · exact hN35
  · intro m
    have := hv0 m
    positivity
  · positivity
  · intro ω m hm
    obtain ⟨-, hZg⟩ := hAB ω m hm
    obtain ⟨c1, c4, c5⟩ := hcap ω (r.k₀ + m) _ hZg
    obtain ⟨hcd', -⟩ := c1 _ (Metric.mem_closedBall_self (by positivity))
    obtain ⟨hcd, hb5⟩ := c5 _ (Metric.mem_closedBall_self le_rfl)
    have hD1 := hb5 1 (Finset.mem_Icc.2 ⟨le_rfl, by norm_num⟩)
    rw [norm_iteratedFDeriv_one] at hD1
    have hstep := lm_gridStep r.g hγ.le (r.k₀ + m)
    exact lm_bracket (fun s Z => rowF (stateData' (r.H0 ω) r.E r.γ (Z, s)) j a) (r.st ω m).2
      (Hc) (Hp) i (r.t m) (r.t (m + 1)) r.γ (r.g.stepVarN r.γ (r.k₀ + m)) Cs ν hHc0 hHp
      (htm m (m + 1) (Nat.le_succ m)) (hv0 m) hstep.2.2.2.2.2
      (hcd'.differentiableAt (by norm_num)) (hcd.differentiableAt (by norm_num)) c4 hD1
      (hbrk ω m hm)
  · have := hCs
    have := hγ
    have : 0 < Hc ^ 2 := by positivity
    positivity
  · intro m
    have := hv0 m
    positivity
  · -- the tiny part of the bracket
    have hterm : ∀ m ∈ Finset.range (n + 1), 2 * r.g.stepVarN r.γ (r.k₀ + m) *
        Fintype.card (Site l) * (ν * (r.t (m + 1) - r.t m) * (2 / Hc)) ^ 2 ≤
        r.g.stepVarN r.γ (r.k₀ + m) * (8 * Ng * (ν ^ 2 * (1 / (Ng ^ 36 * ν ^ 2)) ^ 2)) := by
      intro m _
      have h1 : 2 / Hc ≤ 2 := by
        rw [div_le_iff₀ hHc0]
        linarith only [hHc1]
      have h2 : ν * (r.t (m + 1) - r.t m) * (2 / Hc) ≤ ν * (1 / (Ng ^ 36 * ν ^ 2)) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left ((hstp m).trans hmeshν) (by positivity)) h1
          (by positivity) (by positivity)
      have h3 : 0 ≤ ν * (r.t (m + 1) - r.t m) * (2 / Hc) := by
        have := hΔ m
        positivity
      have h4 := pow_le_pow_left₀ h3 h2 2
      have h5 := hv0 m
      have e : (ν * (1 / (Ng ^ 36 * ν ^ 2)) * 2) ^ 2 =
          4 * (ν ^ 2 * (1 / (Ng ^ 36 * ν ^ 2)) ^ 2) := by ring
      rw [e] at h4
      have h6 : 2 * r.g.stepVarN r.γ (r.k₀ + m) * Fintype.card (Site l) ≤
          2 * r.g.stepVarN r.γ (r.k₀ + m) * Ng :=
        mul_le_mul_of_nonneg_left hdN (by positivity)
      calc 2 * r.g.stepVarN r.γ (r.k₀ + m) * Fintype.card (Site l) *
            (ν * (r.t (m + 1) - r.t m) * (2 / Hc)) ^ 2 ≤
          2 * r.g.stepVarN r.γ (r.k₀ + m) * Ng *
            (4 * (ν ^ 2 * (1 / (Ng ^ 36 * ν ^ 2)) ^ 2)) :=
            mul_le_mul h6 h4 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hs := (lm_sumVar r.g hγ.le r.k₀ (n + 1))
    have hsmall : 8 * Ng * (ν ^ 2 * (1 / (Ng ^ 36 * ν ^ 2)) ^ 2) ≤ 1 := by
      have e : 8 * Ng * (ν ^ 2 * (1 / (Ng ^ 36 * ν ^ 2)) ^ 2) =
          8 / (Ng ^ 71 * ν ^ 2) := by
        field_simp
      rw [e, div_le_one (by positivity)]
      have h1 : (10 : ℝ) ^ 71 ≤ Ng ^ 71 := pow_le_pow_left₀ (by norm_num) hN10 71
      have h2 : 1 ≤ ν ^ 2 := one_le_pow₀ hν1
      nlinarith only [h1, h2]
    have hs0 : 0 ≤ ∑ m ∈ Finset.range (n + 1), r.g.stepVarN r.γ (r.k₀ + m) :=
      Finset.sum_nonneg fun m _ => hv0 m
    calc (∑ m ∈ Finset.range (n + 1), r.g.stepVarN r.γ (r.k₀ + m)) *
          (8 * Ng * (ν ^ 2 * (1 / (Ng ^ 36 * ν ^ 2)) ^ 2)) ≤
        (∑ m ∈ Finset.range (n + 1), r.g.stepVarN r.γ (r.k₀ + m)) * 1 :=
          mul_le_mul_of_nonneg_left hsmall hs0
      _ ≤ r.γ := by rw [mul_one]; exact hs

/-- The unit-interval estimate of the normalized rows at the labels, §15.5 [sub:continuation-5]: the
ceilings and the list of accuracies depend on the low data and the spatial constants only, and
the amplitude is chosen after `k, δ, λ_op`. -/
theorem leg_low_labels (c : LegLow) (hc : c.Ok) (Csh Cε : ℝ) (Rst : ℝ → ℝ)
    (hsp : 0 < Csh ∧ 0 < Cε ∧ ∀ w, 1 ≤ Rst w) :
    ∃ (Hc : ℕ → ℝ) (W : Finset ℝ), (∀ i ∈ c.low, 4 ≤ Hc i ∧ 4 * c.K i ≤ Hc i) ∧
      (∀ w ∈ W, 0 < w) ∧ ∀ (q J KV K40 δ lam : ℝ) (k : ℕ), 0 < q → q < 1 → 1 ≤ J → 600 ≤ k →
      0 < δ → 0 < lam → lam ≤ 1 → ∃ Amin : ℝ, ∀ S : LegStop, S.Ok c.low →
        S.gp = ⟨q, J, S.Amp, KV, K40⟩ → (S.k = k ∧ S.δ = δ ∧ S.lam = lam) → Amin ≤ S.Amp →
        (S.Csh = Csh ∧ S.Cε = Cε ∧ S.Rst = Rst ∧ S.Hc = Hc ∧ W ⊆ S.W) → ∀ D : ℝ, 0 < D →
        LegFails c S.gp S.η₀ D (fun _ _ _ _ _ L τ => L.Before c S τ) fun _ _ _ _ _ L ω j =>
          ∃ i ∈ c.low, ∃ x, S.Hc i / 2 < rowF (L.dat ω j) i (L.lab x) := by
  classical
  obtain ⟨hlow0, hlow60, hlow⟩ := hc.orders
  -- the accuracies `w_j` and the levels `D_j` of the orders `j ≥ 60`
  choose! wj hwj0 hwjD using fun (j : ℕ) (h : 60 ≤ j) (H' : ℝ) => lowNode_drift60' Csh j h H'
  choose! Dr hDr0 hDr using hwjD
  -- the ceilings, at `j = 0` first
  let Hc0 : ℝ := max 4 (max (4 * c.K 0) (192 * Cε))
  let Hc : ℕ → ℝ := fun j =>
    if j = 0 then Hc0 else max 4 (max (4 * c.K j) (Dr j Hc0 (Rst (wj j Hc0))))
  have hHc4 : ∀ j, 4 ≤ Hc j ∧ 4 * c.K j ≤ Hc j := fun j => by
    by_cases h : j = 0
    · subst h
      simp only [Hc, ite_true]
      exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _)⟩
    · simp only [Hc, h, ite_false]
      exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _)⟩
  have hHc0 : 192 * max Cε 0 ≤ Hc 0 := by
    rw [max_eq_left hsp.2.1.le]
    simp only [Hc, ite_true]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hHcD : ∀ j, 60 ≤ j → Dr j (Hc 0) (Rst (wj j (Hc 0))) ≤ Hc j := by
    intro j hj
    have hj0 : j ≠ 0 := by omega
    simp only [Hc, hj0, ite_false, ite_true]
    exact (le_max_right _ _).trans (le_max_right _ _)
  clear_value Hc Hc0
  have hWm : ∀ j ∈ c.low, 60 ≤ j →
      wj j (Hc 0) ∈ (c.low.filter (60 ≤ ·)).image fun j => wj j (Hc 0) := fun j hj h60 =>
    Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨hj, h60⟩, rfl⟩
  refine ⟨Hc, (c.low.filter (60 ≤ ·)).image fun j => wj j (Hc 0), fun j _ => hHc4 j, ?_, ?_⟩
  · intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
    exact hwj0 j (Finset.mem_filter.1 hj).2 _
  intro q J KV K40 δ lam k hq0 hq1 hJ hk hδ hl0 hl1
  -- the amplitude
  obtain ⟨A0, hA0⟩ := lowNode_drift0' q J KV K40 ⟨hq0.le, hq1⟩ hJ (Hc 60) (1 / 2) 2
    ⟨by norm_num, by norm_num⟩ k δ lam hk hδ hl0 hl1
  choose! Aj hAj using fun (j : ℕ) (h : 60 ≤ j ∧ j ≤ 2 * k) =>
    hDr j h.1 (Hc 0) (Rst (wj j (Hc 0))) q J KV K40 ⟨hq0.le, hq1⟩ hJ (Hc 60) (1 / 2) 2
      ⟨by norm_num, by norm_num⟩ k δ lam hk hδ hl0 hl1 h.2
  refine ⟨max A0 (∑ j ∈ c.low, max (Aj j) 0), ?_⟩
  rintro S hS hgp ⟨hSk, hSδ, hSl⟩ hAm ⟨hCsh, hCε, hRst, hHc, hWs⟩ D hD
  have hsc : S.sc.Valid δ S.Amp := by
    refine ⟨hS.order.1, Or.inl rfl, hδ, fun _ => hSδ, fun m hm hne => ?_, fun m hm hne => ?_,
      continuous_const, antitone_const, ⟨S.Amp, ?_⟩, hS.amp.1, fun _ => le_rfl, hS.weight.2.1,
      hS.weight.2.2⟩
    · exact absurd (Finset.mem_singleton.1 hm) hne
    · exact absurd (Finset.mem_singleton.1 hm) hne
    · rintro _ ⟨s, rfl⟩
      exact le_rfl
  -- the constants of the drift and of the bracket
  obtain ⟨C0, hC0, hC0spec⟩ := hA0 S.sc S.Amp hsc hSk hSl ((le_max_left _ _).trans hAm) S.Amp
  have hAjS : ∀ j ∈ c.low, Aj j ≤ S.Amp := by
    intro j hj
    have h1 : max (Aj j) 0 ≤ ∑ j ∈ c.low, max (Aj j) 0 :=
      Finset.single_le_sum (f := fun j => max (Aj j) 0) (fun i _ => le_max_right _ _) hj
    exact (le_max_left _ _).trans (h1.trans ((le_max_right _ _).trans hAm))
  choose! Cj hCj using fun (j : ℕ) (h : 60 ≤ j ∧ j ≤ 2 * k ∧ j ∈ c.low) =>
    hAj j ⟨h.1, h.2.1⟩ S.sc S.Amp hsc hSk hSl (hAjS j h.2.2) S.Amp
  set Csum : ℝ := C0 + (∑ j ∈ c.low, max (Cj j) 0) + 1 with hCsum
  have hsum0 : 0 ≤ ∑ j ∈ c.low, max (Cj j) 0 := Finset.sum_nonneg fun j _ => le_max_right _ _
  have hCs1 : 1 ≤ Csum := by linarith
  have hCsum0 : 0 < Csum := by linarith
  have hC0s : C0 ≤ Csum := by linarith
  have hCjs : ∀ j ∈ c.low, Cj j ≤ Csum := by
    intro j hj
    have h1 : max (Cj j) 0 ≤ ∑ j ∈ c.low, max (Cj j) 0 :=
      Finset.single_le_sum (f := fun j => max (Cj j) 0) (fun i _ => le_max_right _ _) hj
    have h2 := le_max_left (Cj j) 0
    linarith
  -- the smallness `ε`, then `A_F` and `N₀`
  have hcard1 : 1 ≤ c.low.card := Finset.card_pos.2 ⟨0, hlow0⟩
  have hcard1' : (1 : ℝ) ≤ c.low.card := by exact_mod_cast hcard1
  have hl12 : 0 ≤ Real.log (12 * (c.low.card : ℝ)) := Real.log_nonneg (by linarith)
  have hCl := hc.lab
  set cLF : ℝ := 1 / (1048576 * Csum * (D + c.Clab + 2 + Real.log (12 * (c.low.card : ℝ))))
    with hcLF
  have hcLF0 : 0 < cLF := by positivity
  obtain ⟨AF0r, hRS⟩ := lowNode_runStep q c.aH ⟨hq0.le, hq1⟩ (c.low.sup id)
  obtain ⟨cR, hcR, a₀, a₂, CR, Hrow⟩ := derivCaps_rowF' q ⟨hq0.le, hq1⟩ c.aH (c.low.sup id)
  obtain ⟨AF0g, Hg⟩ := derivCaps_grid cR a₀ a₂ CR hcR
  refine ⟨min ((1 / (32 * Csum)) ^ 2) cLF, lt_min (by positivity) hcLF0,
    max (max AF0r AF0g) 0, fun AF hAF => ?_⟩
  have hAFr : AF0r ≤ AF := (le_max_left _ _).trans ((le_max_left _ _).trans hAF)
  have hAFg : AF0g ≤ AF := (le_max_right _ _).trans ((le_max_left _ _).trans hAF)
  have hAF0 : 0 ≤ AF := (le_max_right _ _).trans hAF
  obtain ⟨N0r, hRS'⟩ := hRS AF hAFr
  obtain ⟨N0g, Hg'⟩ := Hg AF hAFg
  refine ⟨max (max N0r N0g) (max 10 (8 * 10 ^ 6 * (6 * c.low.card + D + c.Clab))), ?_⟩
  intro l _ n Ωs _ P _ L τ hrun hbef
  have hadm := hrun.adm
  have hE := hadm.energy
  have hB := hadm.base
  have hBM := hadm.norm
  have hT := hadm.time
  have hz := hadm.meas_z
  have hA := hadm.meas_A
  have hτ := hrun.stop
  have hAB := hrun.alive
  have hLgp : L.gp = ⟨q, J, S.Amp, KV, K40⟩ := hrun.gp_eq.trans hgp
  -- sizes
  obtain ⟨hγ, hγ1, hγV, hN0, hlN, hmesh, hx1, htr, hxN⟩ := hadm.grid
  have hNr : N0r ≤ L.Ng := ((le_max_left _ _).trans (le_max_left _ _)).trans hN0
  have hNgg : N0g ≤ L.Ng := ((le_max_right _ _).trans (le_max_left _ _)).trans hN0
  have hN10 : (10 : ℝ) ≤ L.Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hN0
  have hNaz : 8 * 10 ^ 6 * (6 * (c.low.card : ℝ) + D + c.Clab) ≤ L.Ng :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN0
  have hNg1 : (1 : ℝ) ≤ L.Ng := by linarith
  have hszr : GridSizes l L.γ L.g L.Ng L.x N0r AF D :=
    ⟨hγ, hγ1, hγV, hNr, hlN, hmesh, hx1, htr, hxN⟩
  have hq' : L.gp.q = q := by rw [hLgp]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hmesh0 : 0 ≤ L.g.mesh := by
    have h := lm_gridStep L.g hγ.le 0
    linarith [h.2.1, h.2.2.1]
  have hmesh1 : L.g.mesh ≤ 1 := by
    have h := hmesh
    unfold GridNodes.MeshCond at h
    exact h.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))
  -- times
  have htm : ∀ m m', m ≤ m' → L.t m ≤ L.t m' := fun m m' h =>
    lm_time_mono L.g (Nat.add_le_add_left h _)
  have hi0 : 0 ≤ L.t 0 := (lm_gridStep L.g hγ.le (L.k₀ + 0)).1
  have hlen : ∀ ω, ∀ m ≤ τ ω, L.t m - L.t 0 ≤ L.p := by
    intro ω m hm
    have h1 := hadm.len
    have h2 := htm m L.nT (hm.trans (hrun.le_nT ω))
    unfold Leg.el at h1
    linarith
  have hpN : L.p ≤ L.Ng := by
    have h1 := hadm.p_le
    unfold pVol at h1
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (l : ℝ) ^ 2 by positivity)]
  -- the smallness of `p/u`
  have hγp : L.γ * L.p ≤ min ((1 / (32 * Csum)) ^ 2) cLF := by
    have h1 := hadm.p_small
    unfold Leg.uSize at h1
    rw [mul_one_div, le_div_iff₀ hγ] at h1
    linarith
  have hγc : L.γ ≤ (1 / (32 * Csum)) ^ 2 := by
    have h1 := min_le_left ((1 / (32 * Csum)) ^ 2) cLF
    have h2 : L.γ ≤ L.γ * L.p := le_mul_of_one_le_right hγ.le hadm.one_le_p
    linarith only [h1, h2, hγp]
  have hsγ : Real.sqrt L.γ ≤ 1 / (32 * Csum) := by
    calc Real.sqrt L.γ ≤ Real.sqrt ((1 / (32 * Csum)) ^ 2) := Real.sqrt_le_sqrt hγc
      _ = 1 / (32 * Csum) := Real.sqrt_sq (by positivity)
  have hCγ : ∀ C, 0 < C → C ≤ Csum → ∀ j, C * Real.sqrt L.γ ≤ Hc j / 32 := by
    intro C hC hCs j
    have h1 : C * Real.sqrt L.γ ≤ Csum * (1 / (32 * Csum)) :=
      mul_le_mul hCs hsγ (Real.sqrt_nonneg _) hCsum0.le
    have e : Csum * (1 / (32 * Csum)) = 1 / 32 := by field_simp
    have := (hHc4 j).1
    linarith
  have hceilE : ∀ j s, ceilH (Hc j) 0 (L.t 0) s = Hc j := fun j s => by
    unfold ceilH
    rw [zero_mul, add_zero]
  -- the drift and the bracket at the nodes before `τ`
  have hnodeD : ∀ j ∈ c.low, ∀ (a : Site l) ω m, m < τ ω →
      genT L.γ (rowX (L.H0 ω) L.E L.γ (Hc j) 0 (L.t 0) j a) (L.st ω m).2 (L.t m) ≤
        -(if j = 0 then (74 / 100 : ℝ) else (j : ℝ) + 99 / 100) *
          rowX (L.H0 ω) L.E L.γ (Hc j) 0 (L.t 0) j a (L.t m) (L.st ω m).2 +
          (if j = 0 then (1 / 8 : ℝ) else 25) ∧
      bracketT L.γ (rowX (L.H0 ω) L.E L.γ (Hc j) 0 (L.t 0) j a) (L.st ω m).2 (L.t m) ≤
        Csum * L.γ / Hc j ^ 2 := by
    intro j hj a ω m hm
    have hnode := hbef ω m hm
    have hZg := hnode.guard
    simp only [Run.guard, respGuardSet', hLgp] at hZg
    have hdom : ((L.st ω m).2, L.t m) ∈ rootDomain' (L.H0 ω) L.E L.γ := hZg.1
    have hRG : RespGuard (stateData' (L.H0 ω) L.E L.γ ((L.st ω m).2, L.t m)) q J S.Amp KV K40
        40 := hZg.2.1
    have hJc : ∀ i ∈ c.low, (stateData' (L.H0 ω) L.E L.γ ((L.st ω m).2, L.t m)).J i ≤ Hc i :=
      fun i hi => (hnode.ceil i hi).trans_eq (congrFun hHc i)
    have hcomp : (L.Gs m).Comparable (1 / 2) 2
        (ellOf (stateData' (L.H0 ω) L.E L.γ ((L.st ω m).2, L.t m))) := by
      rw [lm_ellOf _ _ hγ]
      exact hadm.cells m (hm.le.trans (hrun.le_nT ω))
    have hMB : MatrixBounds S.sc (stateData' (L.H0 ω) L.E L.γ ((L.st ω m).2, L.t m)) (L.t m)
        (L.Gs m) := hnode.matrix
    have hcpt : ∀ i ∈ c.low, 60 ≤ i →
        Compact (stateData' (L.H0 ω) L.E L.γ ((L.st ω m).2, L.t m)) (L.Gs m) (1 / 24) Cε
          (wj i (Hc 0)) (Rst (wj i (Hc 0))) := by
      intro i hi h60
      have h := hnode.compact _ (hWs (hWm i hi h60))
      rw [hCε, hRst] at h
      exact h
    have hHcj : 0 < Hc j := lt_of_lt_of_le four_pos (hHc4 j).1
    have hdiv : ∀ C, C ≤ Csum → C * L.γ / Hc j ^ 2 ≤ Csum * L.γ / Hc j ^ 2 := fun C hC =>
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hγ.le) (by positivity)
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true]
      obtain ⟨hg, hbr⟩ := hC0spec Cε _ _ (Hc 0) 0 (L.t 0) hHc0 hHcj le_rfl l (L.H0 ω)
        L.E L.γ (L.t m) (L.st ω m).2 (L.Gs m) a (hB.2 ω) hγ hγ1 hdom hRG (hJc 60 hlow60) hcomp
        hMB (hcpt 60 hlow60 le_rfl) (hCγ C0 hC0 hC0s 0)
      exact ⟨hg, hbr.trans (hdiv C0 hC0s)⟩
    · have h60 : 60 ≤ j := (hlow j hj).resolve_left hj0
      have hj2k : j ≤ 2 * k := by have := hS.order.2 j hj; omega
      simp only [hj0, ite_false]
      obtain ⟨hCpos, hspec⟩ := hCj j ⟨h60, hj2k, hj⟩
      have h4 : Cj j * Real.sqrt L.γ ≤ Hc j / 4 := by
        have := hCγ (Cj j) hCpos (hCjs j hj) j
        linarith
      have hsh := hnode.shell j hj
      rw [hCsh, hHc] at hsh
      obtain ⟨hg, hbr⟩ := hspec (Hc j) 0 (L.t 0) hHcj le_rfl l (L.H0 ω) L.E L.γ (L.t m)
        (L.st ω m).2 (L.Gs m) a (hB.2 ω) hγ hγ1 hdom hRG (hJc 60 hlow60) hcomp hMB
        (by rw [hceilE]; exact hJc j hj) (hJc 0 hlow0) (by rw [hceilE]; exact hHcD j h60)
        (by rw [hceilE]; exact hsh) (hcpt j hj h60).2 h4
      exact ⟨hg, hbr.trans (hdiv _ (hCjs j hj))⟩
  -- the grid caps of the rows on the guard
  have htime : ∀ k', 0 ≤ gridTime L.g k' ∧ gridTime L.g k' ≤ 1 + Real.log ((l : ℝ) ^ 2) :=
    fun k' => ⟨(lm_gridStep L.g hγ.le k').1, (lm_time_le_last L.g k').trans hT⟩
  have hmesh' : L.g.MeshCond L.Ng (2 * AF + 10) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))
  have hcapJ : ∀ j ∈ c.low, ∀ (a : Site l) ω k', ∀ Z ∈ L.guard ω k',
      JointCap (fun p => rowF (stateData' (L.H0 ω) L.E L.γ p) j a) Z (gridTime L.g k')
        (cR * ((l : ℝ) ^ 2) ^ (-a₀)) (CR * ((l : ℝ) ^ 2) ^ a₂) := by
    intro j hj a ω k' Z hZ
    have hcp : CappedPt (L.H0 ω) L.E L.γ q ((l : ℝ) ^ 2) Z (gridTime L.g k') :=
      ⟨hZ.1, hq' ▸ hZ.2.1.1, hZ.2.2⟩
    exact Hrow l (L.H0 ω) L.E L.γ ((l : ℝ) ^ 2) (gridTime L.g k') Z (hBM ω) hE hγ hγ1 hV1 hγV
      le_rfl (htime k').1 (htime k').2 hcp j a (Finset.le_sup (f := id) hj)
  have hgrid := fun j (hj : j ∈ c.low) (a : Site l) ω =>
    Hg' l n L.g L.γ L.Ng L.x (L.guard ω)
      (fun s Z => rowF (stateData' (L.H0 ω) L.E L.γ (Z, s)) j a) hγ hγ1 hNgg hlN hmesh' hxN
      (hcapJ j hj a ω)
  -- one row
  have hrow : ∀ j ∈ c.low, ∀ a : Site l, (gridMeasure P).real (L.A ∩ {ω | ∃ m ≤ τ ω,
      1 / 2 < rowX (L.H0 ω) L.E L.γ (Hc j) 0 (L.t 0) j a (L.t m) (L.st ω m).2}) ≤
      (2 * ((⌊L.p⌋₊ + 1 : ℕ) : ℝ) * Real.exp (-(1 / 256) ^ 2 /
          (2 * (2 * (Csum * L.γ / Hc j ^ 2) * (1 + L.g.mesh) + L.γ))) +
        2 * Real.exp (-(1 / 1000) ^ 2 / (2 * ∑ m ∈ Finset.range (n + 1),
          (2 * (L.Ng ^ AF * L.g.stepVarN L.γ (L.k₀ + m) * L.x ^ 2 / (2 * Hc j)) +
            1 / (L.Ng ^ 17 * (n + 1))) ^ 2))) * (gridMeasure P).real L.A := by
    intro j hj a
    have hHcj1 : 1 ≤ Hc j := by linarith [(hHc4 j).1]
    have hHcj : 0 < Hc j := lt_of_lt_of_le one_pos hHcj1
    have hcj : 0 ≤ (if j = 0 then (74 / 100 : ℝ) else (j : ℝ) + 99 / 100) := by
      split_ifs
      · norm_num
      · positivity
    have hbj : 0 ≤ (if j = 0 then (1 / 8 : ℝ) else 25) := by
      split_ifs
      · norm_num
      · norm_num
    have hbj25 : (if j = 0 then (1 / 8 : ℝ) else 25) ≤ 25 := by
      split_ifs
      · norm_num
      · norm_num
    have hcbj : 1 / 256 ≤ (if j = 0 then (74 / 100 : ℝ) else (j : ℝ) + 99 / 100) * (42 / 100) -
        (if j = 0 then (1 / 8 : ℝ) else 25) := by
      split_ifs with h0
      · norm_num
      · have : (60 : ℝ) ≤ j := by exact_mod_cast (hlow j hj).resolve_left h0
        nlinarith only [this]
    have hN35j : 10 ^ 5 * (1 + 0 / Hc j) ≤ L.Ng ^ 35 := by
      have h1 : (10 : ℝ) ^ 35 ≤ L.Ng ^ 35 := pow_le_pow_left₀ (by norm_num) hN10 35
      rw [zero_div, add_zero, mul_one]
      refine le_trans ?_ h1
      norm_num
    exact lm_rowRun P L.toRun L.Ng AF D N0r (L.t 0) (Hc j) 0 L.p j a τ L.A _ _ Csum hszr hN10
      hAF0 hN35j hT hlen rfl hi0 hB hz hA hτ hAB hHcj1 le_rfl hcj hbj hbj25 hcbj hCsum0
      (fun ω m hm => (hnodeD j hj a ω m hm).1) (fun ω m hm => (hnodeD j hj a ω m hm).2)
      (fun m => hRS' l n Ωs P L.toRun L.Ng D (Hc j) 0 (L.t 0) j a m hszr hE hq' hB hBM hT hz
        hHcj le_rfl (Finset.le_sup (f := id) hj))
      (fun ω k' Z hZ => by
        obtain ⟨c1, -, -, c4, c5⟩ := hgrid j hj a ω k' Z hZ
        exact ⟨c1, c4, c5⟩)
      (fun ω hω => by
        rw [hceilE]
        linarith [hrun.low.moments ω hω j hj, (hHc4 j).2])
      (fun ω m hm => by
        rw [hceilE]
        exact ((hbef ω m hm).ceil j hj).trans_eq (congrFun hHc j))
  -- the union bound over the low orders and the labels
  have hG0 : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hPμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hM1 : 0 < (Finset.univ.image L.lab).card :=
    Finset.card_pos.2 (Finset.univ_nonempty.image _)
  set M : ℝ := ((Finset.univ.image L.lab).card : ℝ) with hMdef
  have hM0 : 0 < M := by
    rw [hMdef]
    exact Nat.cast_pos.2 hM1
  have hlM : (0 : ℝ) < c.low.card * M := mul_pos (by linarith) hM0
  set Wp : ℝ := Real.exp (-(D * L.p)) with hWp
  have hW0 : 0 ≤ Wp := (Real.exp_pos _).le
  have hrowW : ∀ j ∈ c.low, ∀ a : Site l, (gridMeasure P).real (L.A ∩ {ω | ∃ m ≤ τ ω,
      1 / 2 < rowX (L.H0 ω) L.E L.γ (Hc j) 0 (L.t 0) j a (L.t m) (L.st ω m).2}) ≤
      Wp / (c.low.card * M) * (gridMeasure P).real L.A := by
    intro j hj a
    refine (hrow j hj a).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    have hHcj1 : 1 ≤ Hc j := by linarith [(hHc4 j).1]
    have h2 : 0 ≤ Csum * L.γ / Hc j ^ 2 := by
      have := lt_of_lt_of_le one_pos hHcj1
      positivity
    have hσ2 : 2 * (Csum * L.γ / Hc j ^ 2) * (1 + L.g.mesh) + L.γ ≤ 5 * Csum * L.γ := by
      have h1 : Csum * L.γ / Hc j ^ 2 ≤ Csum * L.γ :=
        div_le_self (by positivity) (one_le_pow₀ hHcj1)
      have h3 : L.γ ≤ Csum * L.γ := le_mul_of_one_le_left hγ.le hCs1
      nlinarith only [h1, h2, h3, hmesh0, hmesh1]
    have hσ20 : 0 < 2 * (Csum * L.γ / Hc j ^ 2) * (1 + L.g.mesh) + L.γ := by
      have : 0 ≤ 2 * (Csum * L.γ / Hc j ^ 2) * (1 + L.g.mesh) := by positivity
      linarith only [this, hγ]
    obtain ⟨hS20, hS2⟩ := lm_azVar L.g L.γ L.Ng AF L.x (Hc j) L.k₀ hγ hγ1 hNg1 hAF0 hmesh hxN
      hHcj1
    have hfin := lm_final M L.Ng L.p D c.Clab Csum L.γ _ _ c.low.card hadm.one_le_p hpN hD hCl
      hadm.labels hcard1 hCs1 (hγp.trans (min_le_right _ _)) hσ2 hσ20 hS2 hS20 hNaz
    rw [le_div_iff₀ hlM]
    linarith only [hfin]
  -- every bad node has a row at a label above `1/2`
  have hsub : L.A ∩ (L.Hev ∩ {ω | ∃ j ≤ τ ω, (L.st ω j).1 = true ∧
      ∃ i ∈ c.low, ∃ x, S.Hc i / 2 < rowF (L.dat ω j) i (L.lab x)}) ⊆
      ⋃ j ∈ c.low, ⋃ a ∈ Finset.univ.image L.lab, L.A ∩ {ω | ∃ m ≤ τ ω,
        1 / 2 < rowX (L.H0 ω) L.E L.γ (Hc j) 0 (L.t 0) j a (L.t m) (L.st ω m).2} := by
    rintro ω ⟨hωA, -, m, hm, -, i, hi, x, hbad⟩
    refine Set.mem_iUnion₂.2 ⟨i, hi, Set.mem_iUnion₂.2 ⟨L.lab x,
      Finset.mem_image_of_mem _ (Finset.mem_univ x), hωA, m, hm, ?_⟩⟩
    rw [hHc] at hbad
    rw [lm_rowX_const, lt_div_iff₀ (lt_of_lt_of_le four_pos (hHc4 i).1)]
    have hbad' : Hc i / 2 < rowF (stateData' (L.H0 ω) L.E L.γ ((L.st ω m).2, L.t m)) i
      (L.lab x) := hbad
    linarith only [hbad']
  -- the real bound and the conditional failure
  have hreal : (gridMeasure P).real (L.A ∩ (L.Hev ∩ {ω | ∃ j ≤ τ ω, (L.st ω j).1 = true ∧
      ∃ i ∈ c.low, ∃ x, S.Hc i / 2 < rowF (L.dat ω j) i (L.lab x)})) ≤
      Wp * (gridMeasure P).real L.A := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    calc ∑ j ∈ c.low, (gridMeasure P).real (⋃ a ∈ Finset.univ.image L.lab, L.A ∩ {ω | ∃ m ≤ τ ω,
          1 / 2 < rowX (L.H0 ω) L.E L.γ (Hc j) 0 (L.t 0) j a (L.t m) (L.st ω m).2}) ≤
        ∑ j ∈ c.low, ∑ a ∈ Finset.univ.image L.lab,
          Wp / (c.low.card * M) * (gridMeasure P).real L.A :=
          Finset.sum_le_sum fun j hj => (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun a _ => hrowW j hj a)
      _ = Wp * (gridMeasure P).real L.A := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hMdef]
          generalize (gridMeasure P).real L.A = X
          rw [show (c.low.card : ℝ) * (M * (Wp / (c.low.card * M) * X)) =
            (c.low.card * M) / (c.low.card * M) * Wp * X by ring, div_self hlM.ne', one_mul]
  unfold CondFailP
  calc (gridMeasure P) (L.A ∩ _) = ENNReal.ofReal ((gridMeasure P).real (L.A ∩ _)) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Wp * (gridMeasure P).real L.A) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal Wp * (gridMeasure P) L.A := by
        rw [ENNReal.ofReal_mul hW0, ofReal_measureReal (measure_ne_top _ _)]

/-- §15.5 [sub:continuation-5]: all low moments stay below three quarters of their ceilings. -/
theorem leg_low_rows (c : LegLow) (hc : c.Ok) (Csh Cε : ℝ) (Rst : ℝ → ℝ)
    (hsp : 0 < Csh ∧ 0 < Cε ∧ ∀ w, 1 ≤ Rst w) :
    ∃ (Hc : ℕ → ℝ) (W : Finset ℝ), (∀ i ∈ c.low, 4 ≤ Hc i ∧ 4 * c.K i ≤ Hc i) ∧
      (∀ w ∈ W, 0 < w) ∧ ∀ (q J KV K40 δ lam : ℝ) (k : ℕ), 0 < q → q < 1 → 1 ≤ J → 600 ≤ k →
      0 < δ → 0 < lam → lam ≤ 1 → ∃ Amin : ℝ, ∀ S : LegStop, S.Ok c.low →
        S.gp = ⟨q, J, S.Amp, KV, K40⟩ → (S.k = k ∧ S.δ = δ ∧ S.lam = lam) → Amin ≤ S.Amp →
        (S.Csh = Csh ∧ S.Cε = Cε ∧ S.Rst = Rst ∧ S.Hc = Hc ∧ W ⊆ S.W) → ∀ D : ℝ, 0 < D →
        LegFails c S.gp S.η₀ D (fun _ _ _ _ _ L τ => L.Before c S τ) fun _ _ _ _ _ L ω j =>
          ∃ i ∈ c.low, 3 / 4 * S.Hc i < (L.dat ω j).J i := by
  obtain ⟨Hc, W, hH, hW, h⟩ := leg_low_labels c hc Csh Cε Rst hsp
  refine ⟨Hc, W, hH, hW, fun q J KV K40 δ lam k hq0 hq1 hJ hk hδ hl0 hl1 => ?_⟩
  obtain ⟨Amin, h⟩ := h q J KV K40 δ lam k hq0 hq1 hJ hk hδ hl0 hl1
  refine ⟨Amin, fun S hS hgp hSk hAm hSc D hD => ?_⟩
  obtain ⟨ε, hε, AF0, h⟩ := h S hS hgp hSk hAm hSc D hD
  refine ⟨ε, hε, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, h⟩ := h AF hAF
  refine ⟨N0, fun l _ n Ωs _ P _ L τ hrun hbef => ?_⟩
  refine le_trans (measure_mono ?_) (h l n Ωs P L τ hrun hbef)
  rintro ω ⟨hωA, hωH, j, hj, halive, i, hi, hbad⟩
  refine ⟨hωA, hωH, j, hj, halive, ?_⟩
  by_contra hc'
  push Not at hc'
  have hγ : 0 < L.γ := hrun.adm.grid.1
  have hH4 : 4 ≤ S.Hc i := hS.ceil i hi
  have hJ : (L.dat ω j).J i ≤ 3 / 4 * S.Hc i := by
    by_cases hr : L.pt ω j ∈ rootDomain' (L.H0 ω) L.E L.γ
    · have hcmp := hrun.cmp ω ⟨hωA, hωH⟩ j hj halive hr
      have h1 : (L.dat ω j).J i ≤ S.Hc i / 2 + L.p⁻¹ :=
        labels_row (fun a b => lm_D_symm (hrun.adm.base.2 ω) hγ hr a b) hcmp hi (hc' i hi)
      have h2 : L.p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hrun.adm.one_le_p
      linarith
    · have h1 : (L.dat ω j).J i = 0 := lm_J_off hr i
      rw [h1]
      linarith
  exact absurd hbad (not_lt.2 hJ)

end AndersonEdge
