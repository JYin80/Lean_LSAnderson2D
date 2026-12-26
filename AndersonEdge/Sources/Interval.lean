module

public import AndersonEdge.Sources.Unit

/-!
# The sources on one interval

Proposition 18 [pr:sources] with the Euclidean form of the coefficients: the bounds (16.1) [eq:F58]
for a finite family of coefficient spaces up to the stop of an interval, with the failure
`C(1+p)∑_v e^{C dim v − b₀u}` of (34.3) [eq:L16].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

/-! ### The reset nodes -/

/-- The greedy choice of resets for a monotone sequence of times with steps at most `1/10`: from
`js` on, gaps in `[7/10, 1]` up to a last piece of length at most one. -/
private theorem interval_resets {t : ℕ → ℝ} (ht : Monotone t) {T : ℕ}
    (hmesh : ∀ j < T, t (j + 1) - t j ≤ 1 / 10) (d : ℕ) : ∀ js ≤ T, T - js ≤ d →
    ∃ (R : ℕ) (ρ : ℕ → ℕ), 7 / 10 * (R : ℝ) ≤ t T - t js ∧ ρ 0 = js ∧
      (∀ i < R, ρ i < ρ (i + 1) ∧ ρ (i + 1) ≤ T ∧ 7 / 10 ≤ t (ρ (i + 1)) - t (ρ i) ∧
        t (ρ (i + 1)) - t (ρ i) ≤ 1) ∧ t T ≤ t (ρ R) + 1 := by
  classical
  induction d with
  | zero =>
    intro js hjs hd
    obtain rfl : js = T := by omega
    exact ⟨0, fun _ => js, by simp, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), by simp⟩
  | succ d ih =>
    intro js hjs hd
    by_cases hlast : t T ≤ t js + 1
    · exact ⟨0, fun _ => js, by simpa using ht hjs, rfl,
        fun i hi => absurd hi (Nat.not_lt_zero i), hlast⟩
    -- the last node with time at most `t js + 1`
    obtain ⟨k, hk⟩ : ∃ k, k = Nat.findGreatest (fun k => t k ≤ t js + 1) T := ⟨_, rfl⟩
    have hk1 : t k ≤ t js + 1 := by
      rw [hk]
      exact Nat.findGreatest_spec (P := fun k => t k ≤ t js + 1) hjs (by linarith)
    have hkT : k ≤ T := hk ▸ Nat.findGreatest_le T
    have hkT' : k < T := lt_of_le_of_ne hkT fun h => hlast (h ▸ hk1)
    have hk2 : t js + 1 < t (k + 1) := by
      refine not_le.1 (Nat.findGreatest_is_greatest (P := fun k => t k ≤ t js + 1) (n := T) ?_ hkT')
      rw [← hk]
      exact Nat.lt_succ_self k
    have hk3 := hmesh k hkT'
    have hjk : js < k := by
      by_contra h
      have := ht (not_lt.1 h)
      linarith
    obtain ⟨R, ρ, h1, h2, h3, h4⟩ := ih k hkT (by omega)
    refine ⟨R + 1, fun i => Nat.casesOn i js ρ, ?_, rfl, fun i hi => ?_, h4⟩
    · push_cast
      linarith
    · cases i with
      | zero =>
        have h : js < ρ 0 ∧ ρ 0 ≤ T ∧ 7 / 10 ≤ t (ρ 0) - t js ∧ t (ρ 0) - t js ≤ 1 := by
          rw [h2]
          exact ⟨hjk, hkT, by linarith, by linarith⟩
        exact h
      | succ i => exact h3 i (by omega)

/-- The times of an interval are monotone. -/
private theorem interval_time {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) : Monotone L.t := fun _ _ h =>
  sourcesSteps_time_mono L.g (Nat.add_le_add_left h _)

/-- The reset nodes of §16.3 [sub:sources-3]: on a grid with mesh at most `1/10`, from every node
`js` of the interval there are at most `2 + 2p` nodes with gaps of time in `[7/10, 1]`, up to a last
piece of length at most one. -/
theorem reset_nodes {c : LegLow} {ε N0 AF Dt : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs)
    (hL : L.Adm c ε N0 AF Dt) (hmesh : ∀ j < L.nT, L.t (j + 1) - L.t j ≤ 1 / 10) {js : ℕ}
    (hjs : js ≤ L.nT) :
    ∃ (R : ℕ) (ρ : ℕ → ℕ), (R : ℝ) ≤ 1 + 2 * L.p ∧ ρ 0 = js ∧ (∀ i < R, ρ i < ρ (i + 1) ∧
      ρ (i + 1) ≤ L.nT ∧ 7 / 10 ≤ L.t (ρ (i + 1)) - L.t (ρ i) ∧
      L.t (ρ (i + 1)) - L.t (ρ i) ≤ 1) ∧ L.t L.nT ≤ L.t (ρ R) + 1 := by
  obtain ⟨R, ρ, h1, h2, h3, h4⟩ := interval_resets (interval_time L) hmesh _ js hjs le_rfl
  refine ⟨R, ρ, ?_, h2, h3, h4⟩
  have h5 : L.t L.nT - L.t 0 ≤ L.p := hL.len
  have h6 := interval_time L (Nat.zero_le js)
  linarith [hL.one_le_p]

/-- The steps of the grid of an admissible interval are at most `1/10` for `N₀ ≥ 10`, `A_F ≥ 0`. -/
private theorem interval_mesh {c : LegLow} {ε N0 AF Dt : ℝ} {l : ℕ} [NeZero l] {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs)
    (hL : L.Adm c ε N0 AF Dt) (hN : 10 ≤ N0) (hA : 0 ≤ AF) :
    ∀ j < L.nT, L.t (j + 1) - L.t j ≤ 1 / 10 := by
  intro j hj
  obtain ⟨hγ, hγ1, -, g1, -, g2, -⟩ := hL.grid
  have h5 := (sourcesSteps_step L.g L.γ hγ hγ1 (L.k₀ + j)).2.1
  have e1 : L.t (j + 1) = gridTime L.g (L.k₀ + j + 1) := by simp only [Run.t, Nat.add_assoc]
  have e2 : L.t j = gridTime L.g (L.k₀ + j) := by simp only [Run.t]
  rw [e1, e2]
  refine h5.trans (g2.trans ?_)
  calc L.Ng ^ (-(2 * AF + 36)) ≤ L.Ng ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ 1 / 10 := by
        rw [Real.rpow_neg_one, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (hN.trans g1)

/-! ### From unit to unit -/

/-- The iteration over the resets, §16.3 [sub:sources-3]: if on every unit the half bounds at the
reset give the bounds up to time one and the half bounds from `7/10` on, then the half bounds at the
first reset give the bounds at every alive node up to `τ`. -/
private theorem interval_iterate {t : ℕ → ℝ} (ht : Monotone t) {T R τ : ℕ} {ρ : ℕ → ℕ}
    (hρ : ∀ i < R, ρ i < ρ (i + 1) ∧ ρ (i + 1) ≤ T ∧ 7 / 10 ≤ t (ρ (i + 1)) - t (ρ i) ∧
      t (ρ (i + 1)) - t (ρ i) ≤ 1) (hlast : t T ≤ t (ρ R) + 1) {alive half full : ℕ → Prop}
    (halive : ∀ i j, i ≤ j → alive j → alive i)
    (hunit : ∀ i ≤ R, alive (ρ i) → half (ρ i) → ∀ j ≤ τ, ρ i ≤ j → t j ≤ t (ρ i) + 1 → alive j →
      full j ∧ (t (ρ i) + 7 / 10 ≤ t j → half j))
    (hstart : half (ρ 0)) {j : ℕ} (hjτ : j ≤ τ) (hjT : j ≤ T) (hj : ρ 0 ≤ j) (ha : alive j) :
    full j := by
  classical
  have hhalf : ∀ i ≤ R, ρ i ≤ j → half (ρ i) := by
    intro i
    induction i with
    | zero => exact fun _ _ => hstart
    | succ i ih =>
      intro hi hij
      obtain ⟨h1, -, h3, h4⟩ := hρ i hi
      have h5 := h1.le.trans hij
      exact (hunit i (Nat.le_of_succ_le hi) (halive _ _ h5 ha) (ih (Nat.le_of_succ_le hi) h5)
        (ρ (i + 1)) (hij.trans hjτ) h1.le (by linarith) (halive _ _ hij ha)).2 (by linarith)
  -- the last reset before `j`
  obtain ⟨i, hi⟩ : ∃ i, i = Nat.findGreatest (fun i => ρ i ≤ j) R := ⟨_, rfl⟩
  have hij : ρ i ≤ j := by
    rw [hi]
    exact Nat.findGreatest_spec (P := fun i => ρ i ≤ j) (Nat.zero_le R) hj
  have hiR : i ≤ R := hi ▸ Nat.findGreatest_le R
  have htj : t j ≤ t (ρ i) + 1 := by
    rcases hiR.eq_or_lt with h | h
    · rw [h]
      exact (ht hjT).trans hlast
    · have h1 : ¬ ρ (i + 1) ≤ j :=
        Nat.findGreatest_is_greatest (P := fun i => ρ i ≤ j) (n := R)
          (by rw [← hi]; exact Nat.lt_succ_self i) h
      linarith [ht (not_le.1 h1).le, (hρ i h).2.2.2]
  exact (hunit i hiR (halive _ _ hij ha) (hhalf i hiR hij) j hjτ hij htj ha).1

section State

variable {l : ℕ} [NeZero l]

/-- The form is nonnegative under the condition at the start. -/
private theorem interval_start_form {d : RespData l} {K₀ : ℝ} {φ : Site l → ℝ} {m n : ℕ}
    {D : Matrix (Site l) (Fin n) ℂ} (h : StartBounds d K₀ φ m D) (f : Fin n → ℂ) :
    0 ≤ mapForm d K₀ D f := by
  have h1 := (h false f 0 (Nat.zero_le m)).1
  have h2 : 0 ≤ outN d φ 0 false (D *ᵥ f) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- The condition at the start gives the tests with half of the ceilings, §16.3
[sub:sources-3]. -/
private theorem interval_start_tests {d : RespData l} {K₀ : ℝ} {φ : Site l → ℝ} {m n : ℕ}
    {D : Matrix (Site l) (Fin n) ℂ} (h : StartBounds d K₀ φ m D) {HN HF : ℕ → ℝ}
    (hH : ∀ j, 1 ≤ HN j ∧ 1 ≤ HF j) :
    MapTests d K₀ φ m (fun j => HN j / 2) (fun j => HF j / 2) (fun _ => 1 / 2) D := by
  intro rev f j hj
  obtain ⟨h1, h2, h3⟩ := h rev f j hj
  have hB := interval_start_form h f
  refine ⟨fun _ => ?_, ?_, fun hj' g im => ?_⟩
  · nlinarith [(hH j).1]
  · nlinarith [(hH j).2, sq_nonneg (mapForm d K₀ D f)]
  · have h4 := h3 hj' g
    have h5 : |partC im (srcPair d φ j rev (D *ᵥ g) (D *ᵥ f))| ≤
        ‖srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)‖ := by
      cases im
      · simpa only [partC, Bool.false_eq_true, ite_false] using Complex.abs_re_le_norm _
      · simpa only [partC, ite_true] using Complex.abs_im_le_norm _
    have h6 : 0 ≤ Real.sqrt (mapForm d K₀ D g) * Real.sqrt (mapForm d K₀ D f) := by positivity
    refine h5.trans (h4.trans ?_)
    rw [mul_assoc]
    linarith

/-- The condition at the start gives (16.1) [eq:F58] at the start node for all constants `≥ 2`,
whether or not the state lies in the root domain. -/
private theorem interval_start_out {d : RespData l} {K₀ : ℝ} {φ : Site l → ℝ} {m n : ℕ}
    {D : Matrix (Site l) (Fin n) ℂ} (h : StartBounds d K₀ φ m D) {C : ℕ → ℝ} (hC : ∀ j, 2 ≤ C j) :
    OutBounds d φ m C D (mapForm d K₀ D) := by
  intro rev f
  have hB := interval_start_form h f
  refine ⟨fun j hj => ?_, fun j hj' hj g => ?_⟩
  · obtain ⟨h1, h2, -⟩ := h rev f j hj
    have h3 : Real.sqrt (l2sq (srcOut d φ j rev (D *ᵥ f))) ≤ Real.sqrt (mapForm d K₀ D f) :=
      Real.sqrt_le_sqrt (h1.trans (by linarith))
    have h4 : wNorm 4 d.mass (srcOut d φ j rev (D *ᵥ f)) ≤ Real.sqrt (mapForm d K₀ D f) := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (Real.sqrt_nonneg _) ?_
      have h5 : Real.sqrt (mapForm d K₀ D f) ^ 4 = mapForm d K₀ D f ^ 2 := by
        rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hB]
      rw [h5]
      exact h2.trans (by linarith [sq_nonneg (mapForm d K₀ D f)])
    nlinarith [hC j, Real.sqrt_nonneg (mapForm d K₀ D f)]
  · refine ((h rev f j hj).2.2 hj' g).trans ?_
    have h6 : 0 ≤ Real.sqrt (mapForm d K₀ D g) * Real.sqrt (mapForm d K₀ D f) := by positivity
    rw [mul_assoc]
    nlinarith [hC j]

end State

/-- The regularizer at the start time is its amplitude. -/
private theorem interval_kap (K₀ r : ℝ) : srcKap K₀ r r = K₀ := by
  simp [srcKap]

/-- The high tests of an admissible stop satisfy the conditions of the library on the schedule. -/
private theorem interval_valid {S : LegStop} {low : Finset ℕ} (hS : S.Ok low) :
    S.sc.Valid S.δ 1 :=
  ⟨hS.order.1, Or.inl rfl, hS.weight.1, fun _ => rfl,
    fun j hj hne => absurd (Finset.mem_singleton.1 hj) hne,
    fun j hj hne => absurd (Finset.mem_singleton.1 hj) hne, continuous_const,
    fun _ _ _ => le_rfl, ⟨S.Amp, by rintro _ ⟨x, rfl⟩; exact le_rfl⟩, le_rfl, fun _ => hS.amp.1,
    hS.weight.2.1, hS.weight.2.2⟩

section Run

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- An alive node has only alive nodes before it. -/
private theorem interval_alive (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) {i j : ℕ}
    (hij : i ≤ j) (h : (r.st ω j).1 = true) : (r.st ω i).1 = true := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact ih (sourcesSteps_alive_succ r ω j h).1

/-- The size condition of a family against the regularizer at the last node. -/
private theorem interval_size {c : LegLow} {ε N0 AF Dt : ℝ} (L : Leg l n Ωs)
    (hL : L.Adm c ε N0 AF Dt) {F : SrcFam l n Ωs} (hF : F.Ok L) (v : Fin F.card)
    (ω : GridSpace (Site l) n Ωs) (f : Fin (F.dim v) → ℂ) : l2sq (F.map v ω *ᵥ f) ≤
      (l : ℝ) ^ 2 * srcKap (F.K₀ v) (L.t (F.js v)) (L.t L.nT) * ∑ i, ‖f i‖ ^ 2 := by
  have h1 := hF.size v ω f
  have h2 : 0 ≤ l2sq (F.map v ω *ᵥ f) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : L.t L.nT - L.t 0 ≤ L.p := hL.len
  have h4 := interval_time L (Nat.zero_le (F.js v))
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-(L.t L.nT - L.t (F.js v)) / 100) := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ Real.exp_pos _
  have h5 : 1 ≤ e * Real.exp (L.p / 100) := by
    rw [he, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  unfold srcKap
  rw [← he]
  calc l2sq (F.map v ω *ᵥ f) ≤ e * Real.exp (L.p / 100) * l2sq (F.map v ω *ᵥ f) :=
        le_mul_of_one_le_left h2 h5
    _ = e * (Real.exp (L.p / 100) * l2sq (F.map v ω *ᵥ f)) := mul_assoc _ _ _
    _ ≤ e * (F.K₀ v * (l : ℝ) ^ 2 * ∑ i, ‖f i‖ ^ 2) := mul_le_mul_of_nonneg_left h1 he0.le
    _ = _ := by ring

end Run

/-- `2 + 2p` units, each failing with probability `C₁e^{C₁ dim − 2b₀u}`, against
`2C₁(1 + p)e^{2C₁ dim − b₀u}`. -/
private theorem interval_count {C b u p dim : ℝ} (hC : 0 < C) (hb : 0 < b) (hu : 0 ≤ u)
    (hp : 1 ≤ p) (hd : 0 ≤ dim) : (2 + 2 * p) * (C * Real.exp (C * dim - 2 * b * u)) ≤
      2 * C * (1 + p) * Real.exp (2 * C * dim - b * u) := by
  have h1 : Real.exp (C * dim - 2 * b * u) ≤ Real.exp (2 * C * dim - b * u) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hC.le hd, mul_nonneg hb.le hu])
  calc _ = 2 * C * (1 + p) * Real.exp (C * dim - 2 * b * u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Proposition 18 [pr:sources] in the form of (34.2) [eq:restr] and (34.3) [eq:L16], for sites
and for labels. The constants `C_j`, `j ≤ j₀`, depend on `K_V`, `K_J` and `ν ≥ 2j₀ + 2` only, the
others also on the high order `k` and the weight `δ`; `b₀` and `C_n` depend on the constants of
the stop, and `ε` after them. For every finite family of coefficient spaces the event that a
space `v` satisfies the start condition at its start node and then violates (16.1) [eq:F58], with
`κ_s = K₀e^{−(s−r)/100}`, at an alive node up to `τ` has probability at most `C_n(1+p)∑_v e^{C_n
dim v − b₀u}`, conditionally on the past of the interval. -/
theorem leg_sources (KV KJ : ℝ) (j₀ ν : ℕ) (hν : 2 * j₀ + 2 ≤ ν) :
    ∃ Clow : ℕ → ℝ, (∀ j, 1 ≤ Clow j) ∧ ∀ m k : ℕ, j₀ ≤ m → 2 * m + 200 < k → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ (∀ j ≤ j₀, C j = Clow j) ∧
    ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → S.k = k → S.δ = δ →
    ∃ b₀ Cn ε : ℝ, 0 < b₀ ∧ 0 < Cn ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (F : SrcFam l n Ωs), L.Adm c ε N0 AF Dt →
        SrcStop S KV KJ ν L τ → F.Ok L → ∀ φ : Site l → ℝ, IsLip φ →
      gridMeasure P (L.A ∩ {ω | ∃ v, StartBounds (L.dat ω (F.js v)) (F.K₀ v) φ m (F.map v ω) ∧
          ∃ j ≤ τ ω, F.js v ≤ j ∧ (L.st ω j).1 = true ∧
            ¬ OutBounds (L.dat ω j) φ m C (F.map v ω)
              (mapForm (L.dat ω j) (F.kap L v j) (F.map v ω))}) ≤
        ENNReal.ofReal (Cn * (1 + L.p) * ∑ v, Real.exp (Cn * F.dim v - b₀ * L.uSize)) *
          gridMeasure P L.A := by
  obtain ⟨HN0, HF0, hH0, hceil⟩ := srcCeil_exists KV KJ j₀ ν hν
  have hge : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → 4 ≤ Real.sqrt x + y ^ (1 / 4 : ℝ) + 2 * 1 :=
    fun x y hx hy => by
      linarith [Real.one_le_sqrt.2 hx, Real.one_le_rpow hy (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  refine ⟨fun j => Real.sqrt (HN0 j) + HF0 j ^ (1 / 4 : ℝ) + 2 * 1,
    fun j => by linarith [hge _ _ (hH0 j).1 (hH0 j).2], fun m k hm hk δ hδ => ?_⟩
  obtain ⟨HN, HF, hH, heq, hceil⟩ := hceil m k hm hk δ hδ
  obtain ⟨C, hCd⟩ : ∃ C : ℕ → ℝ, C = fun j => Real.sqrt (HN j) + HF j ^ (1 / 4 : ℝ) + 2 * 1 :=
    ⟨_, rfl⟩
  have hC4 : ∀ j, 4 ≤ C j := fun j => by rw [hCd]; exact hge _ _ (hH j).1 (hH j).2
  refine ⟨C, fun j => by linarith [hC4 j], fun j hj => by rw [hCd]; simp only [heq j hj],
    fun S low hS hSk hSδ => ?_⟩
  have hc : CeilOK S.gp S.sc KV KJ ν m HN HF :=
    hceil S.gp S.sc 1 (hSδ ▸ interval_valid hS) hSk hS.guard.1.le hS.guard.2.1
  obtain ⟨b₁, C₁, ε, hb₁, hC₁, hε, hunit⟩ :=
    src_unit S low hS KV KJ ν m (by rw [hSk]; exact hk) HN HF hH hc
  refine ⟨b₁, 2 * C₁, ε, hb₁, by positivity, hε, fun c Dt hDt => ?_⟩
  -- the constants of the grid
  obtain ⟨A1, hunit⟩ := hunit c Dt hDt
  obtain ⟨A2, hdom⟩ := sourcesSteps_dom S.gp.q c.aH ⟨hS.guard.1.le, hS.guard.2.1⟩
  refine ⟨max (max A1 A2) 0, fun AF hAF => ?_⟩
  obtain ⟨⟨hA1, hA2⟩, hA3⟩ : (A1 ≤ AF ∧ A2 ≤ AF) ∧ 0 ≤ AF := by
    simpa only [max_le_iff] using hAF
  obtain ⟨N1, hunit⟩ := hunit AF hA1
  obtain ⟨N2, hdom⟩ := hdom AF hA2
  refine ⟨max (max N1 N2) 10, ?_⟩
  intro l _ n Ωs _ P _ L τ F hL hτ hF φ hφ
  have hsz := hL.grid
  obtain ⟨⟨hN1, hN2⟩, -⟩ : (N1 ≤ L.Ng ∧ N2 ≤ L.Ng) ∧ 10 ≤ L.Ng := by
    simpa only [max_le_iff] using hsz.2.2.2.1
  have hL1 : L.Adm c ε N1 AF Dt :=
    { hL with grid := ⟨hsz.1, hsz.2.1, hsz.2.2.1, hN1, hsz.2.2.2.2⟩ }
  have hγ : 0 < L.γ := hsz.1
  have hu : 0 ≤ L.uSize := (one_div_pos.2 hγ).le
  have hgp : L.gp.q = S.gp.q := by rw [hτ.gp_eq]
  -- the resets of each space
  choose R ρ hR hρ0 hρ hlast using fun v : Fin F.card =>
    reset_nodes L hL (interval_mesh L hL (le_max_right _ _) hA3) (hF.start_le v)
  have hρT : ∀ v, ∀ i ≤ R v, F.js v ≤ ρ v i ∧ ρ v i ≤ L.nT := by
    intro v i
    induction i with
    | zero => exact fun _ => ⟨(hρ0 v).ge, (hρ0 v).trans_le (hF.start_le v)⟩
    | succ i ih => exact fun hi => ⟨(ih (Nat.le_of_succ_le hi)).1.trans (hρ v i hi).1.le,
        (hρ v i hi).2.1⟩
  -- the events of the units
  obtain ⟨EU, hEU⟩ : ∃ EU : ∀ v : Fin F.card, Fin (R v + 1) → Set (GridSpace (Site l) n Ωs),
      EU = fun (v : Fin F.card) (i : Fin (R v + 1)) => L.A ∩ {ω | (L.st ω (ρ v i)).1 = true ∧
        MapTests (L.dat ω (ρ v i)) (srcKap (F.K₀ v) (L.t (F.js v)) (L.t (ρ v i))) φ m
          (fun j => HN j / 2) (fun j => HF j / 2) (fun _ => 1 / 2) (F.map v ω) ∧
        ∃ j ≤ τ ω, ρ v i ≤ j ∧ L.t j ≤ L.t (ρ v i) + 1 ∧ (L.st ω j).1 = true ∧
          ¬ (MapTests (L.dat ω j) (srcKap (F.K₀ v) (L.t (F.js v)) (L.t j)) φ m HN HF
              (fun _ => 1) (F.map v ω) ∧
            (L.t (ρ v i) + 7 / 10 ≤ L.t j →
              MapTests (L.dat ω j) (srcKap (F.K₀ v) (L.t (F.js v)) (L.t j)) φ m
                (fun j => HN j / 2) (fun j => HF j / 2) (fun _ => 1 / 2) (F.map v ω)))} :=
    ⟨_, rfl⟩
  have hPU : ∀ v i, gridMeasure P (EU v i) ≤
      ENNReal.ofReal (C₁ * Real.exp (C₁ * F.dim v - 2 * b₁ * L.uSize)) * gridMeasure P L.A := by
    intro v i
    obtain ⟨h1, h2⟩ := hρT v i (Nat.lt_succ_iff.1 i.isLt)
    rw [hEU]
    exact hunit l n Ωs P L τ hL1 hτ φ hφ (F.dim v) (ρ v i) (F.map v) (F.K₀ v) (L.t (F.js v)) h2
      ((hF.meas v).mono (gridPast_mono (Nat.add_le_add_left h1 _)) le_rfl) (hF.pos v)
      (interval_size L hL hF v)
  -- outside the events every space is good
  have hincl : L.A ∩ {ω | ∃ v, StartBounds (L.dat ω (F.js v)) (F.K₀ v) φ m (F.map v ω) ∧
      ∃ j ≤ τ ω, F.js v ≤ j ∧ (L.st ω j).1 = true ∧
        ¬ OutBounds (L.dat ω j) φ m C (F.map v ω)
          (mapForm (L.dat ω j) (F.kap L v j) (F.map v ω))} ⊆ ⋃ v, ⋃ i, EU v i := by
    rintro ω ⟨hA, v, hstart, j, hjτ, hjs, halive, hbad⟩
    by_contra hout
    simp only [Set.mem_iUnion, not_exists] at hout
    refine hbad ?_
    unfold SrcFam.kap
    rcases hjs.eq_or_lt with hj | hj
    · rw [← hj, interval_kap]
      exact interval_start_out hstart fun j => by linarith [hC4 j]
    have hhalf : MapTests (L.dat ω (ρ v 0)) (srcKap (F.K₀ v) (L.t (F.js v)) (L.t (ρ v 0))) φ m
        (fun j => HN j / 2) (fun j => HF j / 2) (fun _ => 1 / 2) (F.map v ω) := by
      rw [hρ0 v, interval_kap]
      exact interval_start_tests hstart hH
    have hfull := interval_iterate (interval_time L) (hρ v) (hlast v)
      (alive := fun j => (L.st ω j).1 = true)
      (half := fun j => MapTests (L.dat ω j) (srcKap (F.K₀ v) (L.t (F.js v)) (L.t j)) φ m
        (fun j => HN j / 2) (fun j => HF j / 2) (fun _ => 1 / 2) (F.map v ω))
      (full := fun j => MapTests (L.dat ω j) (srcKap (F.K₀ v) (L.t (F.js v)) (L.t j)) φ m HN HF
        (fun _ => 1) (F.map v ω))
      (fun _ _ hij h => interval_alive L.toRun ω hij h)
      (fun i hi ha hh j' hj' hij ht' ha' => by
        by_contra hcon
        refine hout v ⟨i, Nat.lt_succ_of_le hi⟩ ?_
        rw [hEU]
        exact ⟨hA, ha, hh, j', hj', hij, ht', ha', hcon⟩)
      hhalf hjτ (hjτ.trans (hτ.le_nT ω)) ((hρ0 v).trans_le hjs) halive
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hp := hdom l n Ωs L.toRun L.Ng Dt ⟨hsz.1, hsz.2.1, hsz.2.2.1, hN2, hsz.2.2.2.2⟩ hL.energy
      hgp hL.base hL.norm hL.time ω i halive
    have hκ : 0 ≤ srcKap (F.K₀ v) (L.t (F.js v)) (L.t (i + 1)) :=
      (mul_pos (hF.pos v) (Real.exp_pos _)).le
    rw [hCd]
    exact outBounds_of_tests (hL.base.2 ω) hγ hp hκ (fun j => (hH j).1)
      (fun j => zero_le_one.trans (hH j).2) (fun _ => zero_le_one) hfull
  -- the count
  have hp1 := hL.one_le_p
  have hPv : ∀ v, gridMeasure P (⋃ i, EU v i) ≤ ENNReal.ofReal (2 * C₁ * (1 + L.p) *
      Real.exp (2 * C₁ * F.dim v - b₁ * L.uSize)) * gridMeasure P L.A := fun v => by
    refine (sourcesSteps_union (gridMeasure P) (EU v) L.A _ (2 + 2 * L.p) (by positivity) ?_
      (hPU v)).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (interval_count hC₁ hb₁ hu hp1 (Nat.cast_nonneg _))) _)
    rw [Fintype.card_fin]
    push_cast
    linarith [hR v]
  refine (measure_mono hincl).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum fun v _ => hPv v).trans_eq ?_))
  rw [← Finset.sum_mul, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun v _ => by positivity]

end AndersonEdge
