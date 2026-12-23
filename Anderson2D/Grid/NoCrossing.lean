module

public import Anderson2D.Grid.CondMax
public import Anderson2D.Grid.Dilation
public import Anderson2D.Flow.GridStep

/-!
# No crossing of a damped ratio on the node grid

A ratio with drift pushing it below `1/4` and small noise, started below `1/8`, does not reach
`1` before a stop, outside an event of small conditional probability.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D.Flow

noncomputable section

namespace Anderson2D.Grid


/-- The node time on `ℕ` is nondecreasing. -/
private theorem noCross_gridTime_mono {n : ℕ} (g : GridNodes n) : Monotone (gridTime g) :=
  fun _ _ h => g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- Up to the last node, the node time on `ℕ` is the node time. -/
private theorem noCross_gridTime_of_le {n : ℕ} (g : GridNodes n) {m : ℕ} (hm : m ≤ n) :
    gridTime g m = g.time ⟨m, Nat.lt_succ_of_le hm⟩ := by
  unfold gridTime
  congr 1
  exact Fin.ext (min_eq_left hm)

/-- A telescoping sum over a half-open interval. -/
private theorem noCross_sum_tel (s : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (s (i + 1) - s i) = s b - s a := by
  rw [Finset.sum_Ico_eq_sub _ h, Finset.sum_range_sub, Finset.sum_range_sub]
  ring

/-- Over a stretch of clock length at least `3/(4j)` with steps `jΔ ≤ 1/8`, the product of the
weights `1 − jΔ_i/2` is at most `3/4`. -/
private theorem noCross_prod_le (s : ℕ → ℝ) (j : ℝ) (hj : 0 < j)
    (hstep : ∀ i, j * (s (i + 1) - s i) ≤ 1 / 8) (a b : ℕ) (hab : a ≤ b)
    (hd : 3 / (4 * j) ≤ s b - s a) :
    ∏ i ∈ Finset.Ico a b, (1 - j * (s (i + 1) - s i) / 2) ≤ 3 / 4 := by
  have h1 : ∏ i ∈ Finset.Ico a b, (1 - j * (s (i + 1) - s i) / 2) ≤
      ∏ i ∈ Finset.Ico a b, Real.exp (-(j * (s (i + 1) - s i) / 2)) := by
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · have := hstep i
      linarith
    · have := Real.add_one_le_exp (-(j * (s (i + 1) - s i) / 2))
      linarith
  rw [← Real.exp_sum] at h1
  have h2 : ∑ i ∈ Finset.Ico a b, -(j * (s (i + 1) - s i) / 2) = -(j / 2 * (s b - s a)) := by
    rw [← noCross_sum_tel s hab, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2] at h1
  have h3 : 3 / 8 ≤ j / 2 * (s b - s a) := by
    have := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ j / 2)
    have h4 : j / 2 * (3 / (4 * j)) = 3 / 8 := by field_simp; norm_num
    linarith
  have h4 : Real.exp (-(j / 2 * (s b - s a))) ≤ Real.exp (-(3 / 8)) :=
    Real.exp_le_exp.2 (by linarith)
  have h5 := Real.add_one_le_exp (3 / 8 : ℝ)
  have h6 : Real.exp (-(3 / 8)) * Real.exp (3 / 8) = 1 := by
    rw [← Real.exp_add]; simp
  have h7 := Real.exp_pos (-(3 / 8 : ℝ))
  nlinarith

/-- The event before the first hit, on the event `A` and before the stop `τ`, belongs to the past
at the node `k₀ + i`. -/
private theorem noCross_stopSet_meas {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (k₀ : ℕ) (X : GridSpace ι n Ωs → ℕ → ℝ)
    (τ : GridSpace ι n Ωs → ℕ) (A : Set (GridSpace ι n Ωs))
    (hXm : ∀ i, Measurable[gridPast (k₀ + i)] fun ω => X ω i)
    (hτm : ∀ i, MeasurableSet[gridPast (k₀ + i)] {ω | τ ω ≤ i})
    (hA : MeasurableSet[gridPast k₀] A) (i : ℕ) :
    MeasurableSet[gridPast (k₀ + i)] {ω | ω ∈ A ∧ i < τ ω ∧ ∀ i' ≤ i, X ω i' < 1} := by
  have hAi : MeasurableSet[gridPast (k₀ + i)] A := gridPast_mono (Nat.le_add_right k₀ i) _ hA
  have hτi : MeasurableSet[gridPast (k₀ + i)] {ω | i < τ ω} := by
    have : {ω | i < τ ω} = {ω | τ ω ≤ i}ᶜ := by
      ext ω; simp
    rw [this]
    exact (hτm i).compl
  have hXi : MeasurableSet[gridPast (k₀ + i)] {ω | ∀ i' ≤ i, X ω i' < 1} := by
    have : {ω | ∀ i' ≤ i, X ω i' < 1} =
        ⋂ i' ∈ Finset.range (i + 1), (fun ω => X ω i') ⁻¹' Set.Iio 1 := by
      ext ω; simp
    rw [this]
    refine Finset.measurableSet_biInter _ fun i' hi' => ?_
    have hle : k₀ + i' ≤ k₀ + i :=
      Nat.add_le_add_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')) _
    exact ((hXm i').mono (gridPast_mono hle) le_rfl) measurableSet_Iio
  have : {ω | ω ∈ A ∧ i < τ ω ∧ ∀ i' ≤ i, X ω i' < 1} =
      A ∩ ({ω | i < τ ω} ∩ {ω | ∀ i' ≤ i, X ω i' < 1}) := rfl
  rw [this]
  exact hAi.inter (hτi.inter hXi)

/-- Damped recursion on one block `[a, b]`: if `Z_{i+1} = w_i Z_i + f_i` with `0 ≤ w_i ≤ 1` and
the partial sums of `f` from `a` stay within `r`, then
`|Z_m| ≤ (∏_{a ≤ i < m} w_i) |Z_a| + 2r` for `a ≤ m ≤ b`. -/
private theorem noCross_ou_block (w f Z : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hZ : ∀ i, Z (i + 1) = w i * Z i + f i) (a b : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hS : ∀ k, a ≤ k → k ≤ b → |∑ i ∈ Finset.Ico a k, f i| ≤ r) :
    ∀ m, a ≤ m → m ≤ b →
      |Z m| ≤ (∏ i ∈ Finset.Ico a m, w i) * |Z a| + 2 * r := by
  have hP0 : ∀ m, 0 ≤ ∏ i ∈ Finset.Ico a m, w i := fun m =>
    Finset.prod_nonneg fun i _ => (hw i).1
  have hP1 : ∀ m, ∏ i ∈ Finset.Ico a m, w i ≤ 1 := fun m =>
    Finset.prod_le_one₀ (fun i _ => (hw i).1) fun i _ => (hw i).2
  have key : ∀ m, a ≤ m → m ≤ b →
      |Z m - ∑ i ∈ Finset.Ico a m, f i| ≤
        (∏ i ∈ Finset.Ico a m, w i) * |Z a| + (1 - ∏ i ∈ Finset.Ico a m, w i) * r := by
    intro m ham
    induction m, ham using Nat.le_induction with
    | base => intro _; simp
    | succ m ham ih =>
      intro hmb
      have ih := ih (by omega)
      have hSm := hS m ham (by omega)
      have hsucc : Z (m + 1) - ∑ i ∈ Finset.Ico a (m + 1), f i =
          w m * (Z m - ∑ i ∈ Finset.Ico a m, f i) - (1 - w m) * ∑ i ∈ Finset.Ico a m, f i := by
        rw [Finset.sum_Ico_succ_top ham, hZ m]; ring
      rw [Finset.prod_Ico_succ_top ham, hsucc]
      have h1 : |w m * (Z m - ∑ i ∈ Finset.Ico a m, f i) - (1 - w m) * ∑ i ∈ Finset.Ico a m, f i| ≤
          w m * |Z m - ∑ i ∈ Finset.Ico a m, f i| + (1 - w m) * |∑ i ∈ Finset.Ico a m, f i| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hw m).1, abs_of_nonneg (sub_nonneg.2 (hw m).2)]
      have h2 := mul_le_mul_of_nonneg_left ih (hw m).1
      have h3 := mul_le_mul_of_nonneg_left hSm (sub_nonneg.2 (hw m).2)
      nlinarith
  intro m ham hmb
  have h := key m ham hmb
  have hSm := hS m ham hmb
  have h1 : |Z m| ≤ |Z m - ∑ i ∈ Finset.Ico a m, f i| + |∑ i ∈ Finset.Ico a m, f i| := by
    have := abs_add_le (Z m - ∑ i ∈ Finset.Ico a m, f i) (∑ i ∈ Finset.Ico a m, f i)
    simpa using this
  have h2 := mul_nonneg (hP0 m) hr
  nlinarith

/-- Damped recursion across blocks `u_0 = 0 ≤ u_1 ≤ ⋯ ≤ u_I = N`: if every block that ends before
`N` contracts the weights by `3/4` and the partial sums of `f` within each block stay within `r`,
then `|Z_m| ≤ 10 r` for `m ≤ N`. -/
private theorem noCross_ou (w f Z : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hZ0 : Z 0 = 0)
    (hZ : ∀ i, Z (i + 1) = w i * Z i + f i) (N I : ℕ) (u : ℕ → ℕ) (hu0 : u 0 = 0)
    (hu : Monotone u) (huI : u I = N) (r : ℝ) (hr : 0 ≤ r)
    (hfull : ∀ p < I, u (p + 1) < N → ∏ i ∈ Finset.Ico (u p) (u (p + 1)), w i ≤ 3 / 4)
    (hS : ∀ p < I, ∀ k, u p ≤ k → k ≤ u (p + 1) → |∑ i ∈ Finset.Ico (u p) k, f i| ≤ r) :
    ∀ m ≤ N, |Z m| ≤ 10 * r := by
  have hblock : ∀ p < I, ∀ m, u p ≤ m → m ≤ u (p + 1) →
      |Z m| ≤ (∏ i ∈ Finset.Ico (u p) m, w i) * |Z (u p)| + 2 * r := fun p hp =>
    noCross_ou_block w f Z hw hZ (u p) (u (p + 1)) r hr (hS p hp)
  have hP0 : ∀ a m, 0 ≤ ∏ i ∈ Finset.Ico a m, w i := fun a m =>
    Finset.prod_nonneg fun i _ => (hw i).1
  have hP1 : ∀ a m, ∏ i ∈ Finset.Ico a m, w i ≤ 1 := fun a m =>
    Finset.prod_le_one₀ (fun i _ => (hw i).1) fun i _ => (hw i).2
  -- the value at a block start is at most `8 r`
  have hstart : ∀ p, p < I → u p < N → |Z (u p)| ≤ 8 * r := by
    intro p
    induction p with
    | zero => intro _ _; rw [hu0, hZ0]; simpa using hr.trans (by linarith)
    | succ p ih =>
      intro hp hlt
      have hpI : p < I := by omega
      have hlt' : u p < N := lt_of_le_of_lt (hu (Nat.le_succ p)) hlt
      have h1 := hblock p hpI (u (p + 1)) (hu (Nat.le_succ p)) le_rfl
      have h2 := hfull p hpI hlt
      have h3 := ih hpI hlt'
      have h4 : (∏ i ∈ Finset.Ico (u p) (u (p + 1)), w i) * |Z (u p)| ≤ 3 / 4 * (8 * r) :=
        mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)
      linarith
  have hall : ∀ p ≤ I, ∀ m ≤ u p, |Z m| ≤ 10 * r := by
    intro p
    induction p with
    | zero =>
      intro _ m hm
      rw [hu0] at hm
      obtain rfl : m = 0 := by omega
      rw [hZ0]; simpa using hr.trans (by linarith)
    | succ p ih =>
      intro hp m hm
      by_cases hmp : m ≤ u p
      · exact ih (by omega) m hmp
      · have hpm : u p < m := not_le.1 hmp
        have hpI : p < I := by omega
        have hmN : m ≤ N := hm.trans (huI ▸ hu hp)
        have h1 := hblock p hpI m hpm.le hm
        have h3 := hstart p hpI (lt_of_lt_of_le hpm hmN)
        have h4 : (∏ i ∈ Finset.Ico (u p) m, w i) * |Z (u p)| ≤ 1 * (8 * r) :=
          mul_le_mul (hP1 _ _) h3 (abs_nonneg _) (by norm_num)
        linarith
  intro m hm
  exact hall I le_rfl m (huI ▸ hm)

/-- Comparison with the damped recursion: if `X_{i+1} ≤ w_i X_i + (1 − w_i)/4 + f_i + e_i` for
`i < t`, `X_0 ≤ 1/8` and `0 ≤ w_i ≤ 1`, then `X_m ≤ 1/4 + Z_m + ∑_{i<m} |e_i|` for `m ≤ t`,
where `Z_0 = 0` and `Z_{i+1} = w_i Z_i + f_i`. -/
private theorem noCross_comp (w f e X Z : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hZ0 : Z 0 = 0)
    (hZ : ∀ i, Z (i + 1) = w i * Z i + f i) (t : ℕ) (hX0 : X 0 ≤ 1 / 8)
    (hX : ∀ i < t, X (i + 1) ≤ w i * X i + (1 - w i) / 4 + f i + e i) :
    ∀ m ≤ t, X m ≤ 1 / 4 + Z m + ∑ i ∈ Finset.range m, |e i| := by
  intro m
  induction m with
  | zero => intro _; simp [hZ0]; linarith
  | succ m ih =>
    intro hm
    have ih := ih (by omega)
    have h1 := hX m (by omega)
    have h2 := mul_le_mul_of_nonneg_left ih (hw m).1
    have hSg : 0 ≤ ∑ i ∈ Finset.range m, |e i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have h3 : w m * ∑ i ∈ Finset.range m, |e i| ≤ ∑ i ∈ Finset.range m, |e i| :=
      mul_le_of_le_one_left hSg (hw m).2
    rw [Finset.sum_range_succ, hZ m]
    have h4 := le_abs_self (e m)
    nlinarith [(hw m).1, (hw m).2]

/-- Node blocks of time length between `3/(4j)` (before the last block) and `1/j`: for a clock `s`
increasing on `[0, N]` with steps at most `1/(8j)`, there are `I ≤ 1 + 2 j · span` blocks
`0 = u_0 ≤ ⋯ ≤ u_I = N`, the clock increasing by at most `1/j` on each and by at least `3/(4j)` on
each one that ends before `N`. -/
private theorem noCross_blocks (s : ℕ → ℝ) (N : ℕ) (j span : ℝ) (hj : 0 < j)
    (hspan : s N - s 0 ≤ span) (hmono : Monotone s)
    (hstrict : ∀ a b, a ≤ N → b ≤ N → s a ≤ s b → a ≤ b)
    (hstep : ∀ i, j * (s (i + 1) - s i) ≤ 1 / 8) :
    ∃ (I : ℕ) (u : ℕ → ℕ), (I : ℝ) ≤ 1 + 2 * j * span ∧ u 0 = 0 ∧ Monotone u ∧ u I = N ∧
      (∀ p, s (u (p + 1)) - s (u p) ≤ 1 / j) ∧
      (∀ p, u (p + 1) < N → 3 / (4 * j) ≤ s (u (p + 1)) - s (u p)) := by
  classical
  set q : ℝ := 1 / (8 * j) with hq
  have hq0 : 0 < q := by positivity
  have hΔ : ∀ i, s (i + 1) - s i ≤ q := by
    intro i
    rw [hq, le_div_iff₀ (by positivity)]
    nlinarith [hstep i]
  set T : ℕ → ℝ := fun p => s 0 + (p : ℝ) * (7 * q) with hT
  have hT0 : ∀ p, s 0 ≤ T p := fun p => by
    simp only [hT]; have : 0 ≤ (p : ℝ) * (7 * q) := by positivity
    linarith
  have hTmono : Monotone T := fun p p' h => by
    simp only [hT]
    have : (p : ℝ) ≤ p' := by exact_mod_cast h
    nlinarith
  have hTsucc : ∀ p, T (p + 1) = T p + 7 * q := fun p => by simp only [hT]; push_cast; ring
  set u : ℕ → ℕ := fun p => Nat.findGreatest (fun m => s m ≤ T p) N with hu
  have hspec : ∀ p, s (u p) ≤ T p := fun p =>
    Nat.findGreatest_spec (P := fun m => s m ≤ T p) (Nat.zero_le N) (hT0 p)
  have hle : ∀ p, u p ≤ N := fun p => Nat.findGreatest_le N
  have hgreat : ∀ p, u p < N → T p < s (u p + 1) := fun p hp => by
    have := Nat.findGreatest_is_greatest (P := fun m => s m ≤ T p) (n := N) (k := u p + 1)
      (Nat.lt_succ_self _) hp
    exact not_le.1 this
  have hu0 : u 0 = 0 := by
    have h1 : s (u 0) ≤ s 0 := by have := hspec 0; simpa [hT] using this
    exact Nat.le_zero.1 (hstrict _ _ (hle 0) (Nat.zero_le _) h1)
  have humono : Monotone u := fun p p' h =>
    Nat.findGreatest_mono (fun m hm => hm.trans (hTmono h)) le_rfl
  have hspan0 : 0 ≤ span := (sub_nonneg.2 (hmono (Nat.zero_le N))).trans hspan
  have hjs : 0 ≤ j * span := mul_nonneg hj.le hspan0
  set I : ℕ := ⌊8 * (j * span) / 7⌋₊ + 1 with hI
  have hI1 : (I : ℝ) ≤ 1 + 2 * j * span := by
    have h := Nat.floor_le (a := 8 * (j * span) / 7) (by positivity)
    rw [hI]; push_cast; nlinarith
  have huI : u I = N := by
    refine Nat.findGreatest_eq (P := fun m => s m ≤ T I) ?_
    simp only [hT]
    have h := Nat.lt_floor_add_one (8 * (j * span) / 7)
    have h2 : 8 * (j * span) / 7 < (I : ℝ) := by rw [hI]; push_cast; exact h
    have h3 : span < (I : ℝ) * (7 * q) := by
      rw [hq]
      have : (I : ℝ) * (7 * (1 / (8 * j))) = 7 * I / (8 * j) := by field_simp
      rw [this, lt_div_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨I, u, hI1, hu0, humono, huI, fun p => ?_, fun p hp => ?_⟩
  · have h8 : 1 / j = 8 * q := by rw [hq]; field_simp
    rw [h8]
    by_cases hlt : u p < N
    · have h1 := hgreat p hlt
      have h2 := hΔ (u p)
      have h3 := hspec (p + 1)
      rw [hTsucc] at h3
      linarith
    · have h1 : u p = N := le_antisymm (hle p) (not_lt.1 hlt)
      have h2 : u (p + 1) = N := le_antisymm (hle _) (h1 ▸ humono (Nat.le_succ p))
      rw [h1, h2]; linarith
  · have h6 : 3 / (4 * j) = 6 * q := by rw [hq]; field_simp; ring
    rw [h6]
    have h1 := hgreat (p + 1) hp
    have h2 := hΔ (u (p + 1))
    have h3 := hspec p
    rw [hTsucc] at h1
    linarith

/-- No crossing of a damped ratio on the node grid (§7.1.6):
step size `jΔ_i ≤ 1/8`; increments bounded above by `Δ_i dr_i + noise + dd_i + ee_i`
on `A ∩ S` before the first hit and `τ`; drift `dr ≤ (j/2)(1/4 − X)`; bracket at most
`v` per unit time on `A`; `∑ ddc² ≤ N_g^{−7}`; stopped `∑|ee| ≤ N_g^{−3}`. -/
theorem ratio_noCrossing :
    ∃ N0 : ℝ, ∀ (ι : Type) [Fintype ι] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (γ x Ng j v span : ℝ) (k₀ : ℕ) (X : GridSpace ι n Ωs → ℕ → ℝ)
      (τ : GridSpace ι n Ωs → ℕ) (dr dd ee : ℕ → GridSpace ι n Ωs → ℝ)
      (a : ℕ → GridSpace ι n Ωs → ι → ℝ) (ddc : ℕ → ℝ) (A S : Set (GridSpace ι n Ωs)),
      0 < γ → 1 ≤ x → N0 ≤ Ng → (Fintype.card ι : ℝ) ≤ Ng → 0 < j → 0 < v →
      gridTime g n - gridTime g k₀ ≤ span →
      (∀ i, j * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) ≤ 1 / 8) →
      (∀ i, Measurable[gridPast (k₀ + i)] fun ω => X ω i) →
      (∀ i y, Measurable[gridPast (k₀ + i)] fun ω => a i ω y) →
      (∀ i, Measurable[gridPast (k₀ + i + 1)] (dd i)) →
      (∀ i, (gridMeasure P)[dd i | gridPast (k₀ + i)] =ᵐ[gridMeasure P] 0) →
      (∀ i ω, |dd i ω| ≤ ddc i) → ∑ i ∈ Finset.range n, ddc i ^ 2 ≤ Ng ^ (-7 : ℝ) →
      (∀ i, MeasurableSet[gridPast (k₀ + i)] {ω | τ ω ≤ i}) → (∀ ω, k₀ + τ ω ≤ n) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, ∀ i < τ ω, (∀ i' ≤ i, X ω i' < 1) →
        g.stepVarN γ (k₀ + i) * ∑ y, a i ω y ^ 2 ≤
          v * (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i))) →
      (∀ ω ∈ A ∩ S, ∀ i < τ ω, (∀ i' ≤ i, X ω i' < 1) →
        X ω (i + 1) - X ω i ≤
            (gridTime g (k₀ + i + 1) - gridTime g (k₀ + i)) * dr i ω +
              boxInd x (drawAt ω (k₀ + i)) * Real.sqrt (g.stepVarN γ (k₀ + i)) *
                (∑ y, a i ω y * drawAt ω (k₀ + i) y) + dd i ω + ee i ω ∧
          dr i ω ≤ j / 2 * (1 / 4 - X ω i)) →
      (∀ ω ∈ A ∩ S, ∑ i ∈ Finset.range (τ ω),
        (if ∀ i' ≤ i, X ω i' < 1 then |ee i ω| else 0) ≤ Ng ^ (-3 : ℝ)) →
      gridMeasure P (A ∩ S ∩ {ω | X ω 0 ≤ 1 / 8} ∩ {ω | ∃ t ≤ τ ω, 1 ≤ X ω t}) ≤
        ENNReal.ofReal (2 * (1 + 2 * j * span) * Real.exp (-j / (512 * v)) +
          2 * Real.exp (-Ng / 2)) *
          gridMeasure P A := by
  refine ⟨10, ?_⟩
  intro ι _ n Ωs _ P _ g γ x Ng j v span k₀ X τ dr dd ee a ddc A S hγ hx hN0 hcard hj hv hspan
    hstep hXm ham hddm hdd0 hddb hddsum hτm hτn hA hbr hinc hee
  classical
  have hNg10 : (10 : ℝ) ≤ Ng := hN0
  have hNg0 : 0 < Ng := by linarith
  have hstd : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hprob : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by
    unfold gridMeasure; infer_instance
  -- the start node lies in the grid
  obtain ⟨ω₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (gridMeasure (ι := ι) P)
  have hk₀ : k₀ ≤ n := by have := hτn ω₀; omega
  have hNn : n - k₀ ≤ n := Nat.sub_le _ _
  -- the clock from `k₀`
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ i, s i = gridTime g (k₀ + i) :=
    ⟨fun i => gridTime g (k₀ + i), fun _ => rfl⟩
  have hs' : ∀ i, s (i + 1) = gridTime g (k₀ + i + 1) := fun i => hs (i + 1)
  have hsmono : Monotone s := fun a b hab => by
    rw [hs, hs]; exact noCross_gridTime_mono g (by omega)
  have hstep' : ∀ i, j * (s (i + 1) - s i) ≤ 1 / 8 := fun i => by
    rw [hs', hs]; exact hstep i
  have hΔ0 : ∀ i, 0 ≤ s (i + 1) - s i := fun i => sub_nonneg.2 (hsmono (Nat.le_succ i))
  have hsN : s (n - k₀) = gridTime g n := by
    rw [hs]; congr 1; omega
  have hs0 : s 0 = gridTime g k₀ := by rw [hs]; simp
  have hstrict : ∀ a b, a ≤ n - k₀ → b ≤ n - k₀ → s a ≤ s b → a ≤ b := by
    intro a b ha hb hab
    rw [hs, hs, noCross_gridTime_of_le g (by omega), noCross_gridTime_of_le g (by omega)] at hab
    have := g.strictMono.le_iff_le.1 hab
    simp only [Fin.mk_le_mk] at this
    omega
  obtain ⟨I, u, hI, hu0, humono, huI, hupper, hlower⟩ :=
    noCross_blocks s (n - k₀) j span hj (by rw [hsN, hs0]; exact hspan) hsmono hstrict hstep'
  have hu_le : ∀ p ≤ I, u p ≤ n - k₀ := fun p hp => huI ▸ humono hp
  -- the coefficients stopped at the first hit and the stop, on `A`
  obtain ⟨a', ha'm, ha'b, ha'e⟩ : ∃ a' : ℕ → GridSpace ι n Ωs → ι → ℝ,
      (∀ j' y, Measurable[gridPast j'] fun ω => a' j' ω y) ∧
      (∀ i ω, g.stepVarN γ (k₀ + i) * ∑ y, a' (k₀ + i) ω y ^ 2 ≤ v * (s (i + 1) - s i)) ∧
      (∀ i ω, ω ∈ A → i < τ ω → (∀ i' ≤ i, X ω i' < 1) → ∀ y, a' (k₀ + i) ω y = a i ω y) := by
    refine ⟨fun j' ω y => if k₀ ≤ j' ∧ ω ∈ A ∧ j' - k₀ < τ ω ∧ ∀ i' ≤ j' - k₀, X ω i' < 1
      then a (j' - k₀) ω y else 0, ?_, ?_, ?_⟩
    · intro j' y
      by_cases hj' : k₀ ≤ j'
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj'
        have hset := noCross_stopSet_meas k₀ X τ A hXm hτm hA i
        have key : Measurable[gridPast (k₀ + i)] fun ω : GridSpace ι n Ωs =>
            if ω ∈ A ∧ i < τ ω ∧ ∀ i' ≤ i, X ω i' < 1 then a i ω y else 0 :=
          Measurable.ite hset (ham i y) measurable_const
        simpa using key
      · have : (fun ω : GridSpace ι n Ωs => if k₀ ≤ j' ∧ ω ∈ A ∧ j' - k₀ < τ ω ∧
            ∀ i' ≤ j' - k₀, X ω i' < 1 then a (j' - k₀) ω y else 0) = fun _ => 0 := by
          funext ω; simp [hj']
        rw [this]
        exact measurable_const
    · intro i ω
      have hΔ := hΔ0 i
      simp only [Nat.add_sub_cancel_left]
      by_cases hc : ω ∈ A ∧ i < τ ω ∧ ∀ i' ≤ i, X ω i' < 1
      · have hc' : k₀ ≤ k₀ + i ∧ ω ∈ A ∧ i < τ ω ∧ ∀ i' ≤ i, X ω i' < 1 :=
          ⟨Nat.le_add_right _ _, hc⟩
        simp only [ite_eq_left hc']
        rw [hs', hs]
        exact hbr ω hc.1 i hc.2.1 hc.2.2
      · have hc' : ¬ (k₀ ≤ k₀ + i ∧ ω ∈ A ∧ i < τ ω ∧ ∀ i' ≤ i, X ω i' < 1) := fun h => hc h.2
        simp only [ite_eq_right hc']
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
          mul_zero]
        exact mul_nonneg hv.le hΔ
    · intro i ω hωA hi hX y
      simp only [Nat.add_sub_cancel_left]
      have hc' : k₀ ≤ k₀ + i ∧ ω ∈ A ∧ i < τ ω ∧ ∀ i' ≤ i, X ω i' < 1 :=
        ⟨Nat.le_add_right _ _, hωA, hi, hX⟩
      simp only [ite_eq_left hc']
  -- block maxima of the stopped noise
  have hσ2 : (0 : ℝ) < v / j := div_pos hv hj
  obtain ⟨σ, hσ0, hσsq⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = v / j :=
    ⟨Real.sqrt (v / j), Real.sqrt_pos.2 hσ2, Real.sq_sqrt hσ2.le⟩
  have hEn := grid_condUnitMax ι n Ωs P g γ x σ (1 / 16) I (fun p => u p + k₀) a' A hγ hσ0
    (by norm_num) (fun p q hpq => Nat.add_le_add_right (humono hpq) k₀) ha'm
    (fun p hp ω => by
      rw [← Finset.sum_Ico_add (fun j' => g.stepVarN γ j' * ∑ y, a' j' ω y ^ 2) (u p) (u (p + 1))
        k₀]
      calc ∑ i ∈ Finset.Ico (u p) (u (p + 1)), g.stepVarN γ (k₀ + i) * ∑ y, a' (k₀ + i) ω y ^ 2
          ≤ ∑ i ∈ Finset.Ico (u p) (u (p + 1)), v * (s (i + 1) - s i) :=
            Finset.sum_le_sum fun i _ => ha'b i ω
        _ = v * (s (u (p + 1)) - s (u p)) := by
            rw [← Finset.mul_sum, noCross_sum_tel s (humono (Nat.le_succ p))]
        _ ≤ v * (1 / j) := mul_le_mul_of_nonneg_left (hupper p) hv.le
        _ = σ ^ 2 := by rw [hσsq]; field_simp)
    (by show MeasurableSet[gridPast (u 0 + k₀)] A; rw [hu0, Nat.zero_add]; exact hA)
  obtain ⟨En, hEnd⟩ : ∃ En : Set (GridSpace ι n Ωs), En = {ω | ∃ p < I, ∃ k, u p + k₀ ≤ k ∧
      k ≤ u (p + 1) + k₀ ∧ 1 / 16 ≤ |∑ j' ∈ Finset.Ico (u p + k₀) k,
        boxInd x (drawAt ω j') * Real.sqrt (g.stepVarN γ j') *
          ∑ y, a' j' ω y * drawAt ω j' y|} := ⟨_, rfl⟩
  have hEnP : (gridMeasure P).real (A ∩ En) ≤
      2 * I * Real.exp (-j / (512 * v)) * (gridMeasure P).real A := by
    have hexp : -(1 / 16 : ℝ) ^ 2 / (2 * σ ^ 2) = -j / (512 * v) := by
      rw [hσsq]; field_simp; norm_num
    rw [hEnd]
    rw [hexp] at hEn
    exact hEn
  -- the martingale part of the increments
  have hrd0 : 0 < Ng ^ (-3 : ℝ) := Real.rpow_pos_of_pos hNg0 _
  obtain ⟨Edd, hEddd⟩ : ∃ Edd : Set (GridSpace ι n Ωs), Edd = {ω | ∃ j' ≤ n,
      Ng ^ (-3 : ℝ) ≤ |∑ i ∈ Finset.range j', dd i ω|} := ⟨_, rfl⟩
  have hEddP : (gridMeasure P).real (A ∩ Edd) ≤
      2 * Real.exp (-Ng / 2) * (gridMeasure P).real A := by
    have hY : ∀ j', Measurable[gridPast (k₀ + j')] fun ω => ∑ i ∈ Finset.range j', dd i ω :=
      fun j' => Finset.measurable_sum _ fun i hi =>
        (hddm i).mono (gridPast_mono (by have := Finset.mem_range.1 hi; omega)) le_rfl
    have hY0 : ∀ ω : GridSpace ι n Ωs, ∑ i ∈ Finset.range 0, dd i ω = 0 := fun ω => by simp
    have hc : ∀ j' (ω : GridSpace ι n Ωs),
        |(∑ i ∈ Finset.range (j' + 1), dd i ω) - ∑ i ∈ Finset.range j', dd i ω| ≤ ddc j' :=
      fun j' ω => by rw [Finset.sum_range_succ, add_sub_cancel_left]; exact hddb j' ω
    have hmean : ∀ j', (gridMeasure P)[fun ω => (∑ i ∈ Finset.range (j' + 1), dd i ω) -
        ∑ i ∈ Finset.range j', dd i ω | gridPast (k₀ + j')] =ᵐ[gridMeasure P] 0 := by
      intro j'
      have : (fun ω : GridSpace ι n Ωs => (∑ i ∈ Finset.range (j' + 1), dd i ω) -
          ∑ i ∈ Finset.range j', dd i ω) = dd j' := by
        funext ω; rw [Finset.sum_range_succ]; ring
      rw [this]
      exact hdd0 j'
    have hAz := grid_condAzuma ι n Ωs P k₀ n (fun j' ω => ∑ i ∈ Finset.range j', dd i ω) ddc A
      hY hY0 hc hmean hA (Ng ^ (-3 : ℝ)) hrd0
    rw [hEddd]
    have hSdd0 : 0 ≤ ∑ j' ∈ Finset.range n, ddc j' ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases hSdd0.eq_or_lt with h0 | hpos
    · -- every `ddc` vanishes, so the event is empty
      have hz : ∀ i ∈ Finset.range n, ddc i = 0 := fun i hi => by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0.symm i hi
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have hemp : A ∩ {ω | ∃ j' ≤ n, Ng ^ (-3 : ℝ) ≤ |∑ i ∈ Finset.range j', dd i ω|} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun ω ⟨_, j', hj', hge⟩ => ?_
        have hsum0 : ∑ i ∈ Finset.range j', dd i ω = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hin : i < n := lt_of_lt_of_le (Finset.mem_range.1 hi) hj'
            have := hddb i ω
            rw [hz i (Finset.mem_range.2 hin)] at this
            exact abs_nonpos_iff.1 this
        rw [hsum0, abs_zero] at hge
        exact absurd hge (not_le.2 hrd0)
      rw [hemp]
      simp only [measureReal_empty]
      positivity
    · refine hAz.trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        zero_le_two) measureReal_nonneg
      have h2S : 0 < 2 * ∑ j' ∈ Finset.range n, ddc j' ^ 2 := by linarith
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ two_pos h2S]
      have h7 : Ng * Ng ^ (-7 : ℝ) = Ng ^ (-6 : ℝ) := by
        rw [show (-6 : ℝ) = 1 + (-7) by norm_num, Real.rpow_add hNg0, Real.rpow_one]
      have h8 : (Ng ^ (-3 : ℝ)) ^ 2 = Ng ^ (-6 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNg0.le]; norm_num
      have h9 := mul_le_mul_of_nonneg_left hddsum hNg0.le
      nlinarith [h7, h8]
  -- the target event lies in the union of the two bad events
  have hrd_small : Ng ^ (-3 : ℝ) ≤ 1 / 1000 := by
    have h3 : Ng ^ (-3 : ℝ) = (Ng ^ 3)⁻¹ := by
      rw [Real.rpow_neg hNg0.le]
      congr 1
      exact_mod_cast Real.rpow_natCast Ng 3
    rw [h3]
    have h1000 : (1000 : ℝ) ≤ Ng ^ 3 := by nlinarith [sq_nonneg Ng]
    calc (Ng ^ 3)⁻¹ ≤ (1000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1000
      _ = 1 / 1000 := by norm_num
  have hsub : A ∩ S ∩ {ω | X ω 0 ≤ 1 / 8} ∩ {ω | ∃ t ≤ τ ω, 1 ≤ X ω t} ⊆
      (A ∩ En) ∪ (A ∩ Edd) := by
    rintro ω ⟨⟨⟨hωA, hωS⟩, hX0⟩, hhit⟩
    by_contra hcon
    have hnEn : ω ∉ En := fun h => hcon (Or.inl ⟨hωA, h⟩)
    have hnEdd : ω ∉ Edd := fun h => hcon (Or.inr ⟨hωA, h⟩)
    rw [hEnd] at hnEn
    rw [hEddd] at hnEdd
    have hdd_lt : ∀ j' ≤ n, |∑ i ∈ Finset.range j', dd i ω| < Ng ^ (-3 : ℝ) := by
      intro j' hj'
      by_contra hge
      exact hnEdd ⟨j', hj', not_lt.1 hge⟩
    have hEn_lt : ∀ p < I, ∀ k, u p + k₀ ≤ k → k ≤ u (p + 1) + k₀ →
        |∑ j' ∈ Finset.Ico (u p + k₀) k, boxInd x (drawAt ω j') * Real.sqrt (g.stepVarN γ j') *
          ∑ y, a' j' ω y * drawAt ω j' y| < 1 / 16 := by
      intro p hp k hk1 hk2
      by_contra hge
      exact hnEn ⟨p, hp, k, hk1, hk2, not_lt.1 hge⟩
    -- the first hit
    have hex : ∃ t, t ≤ τ ω ∧ 1 ≤ X ω t := hhit
    obtain ⟨hts1, hts2⟩ := Nat.find_spec hex
    have hbefore : ∀ i < Nat.find hex, i < τ ω ∧ ∀ i' ≤ i, X ω i' < 1 := by
      intro i hi
      refine ⟨lt_of_lt_of_le hi hts1, fun i' hi' => ?_⟩
      by_contra hge
      exact Nat.find_min hex (lt_of_le_of_lt hi' hi) ⟨by omega, not_lt.1 hge⟩
    have htsN : Nat.find hex ≤ n - k₀ := by have := hτn ω; omega
    -- the damped recursion
    obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ i, w i = 1 - j * (s (i + 1) - s i) / 2 :=
      ⟨_, fun _ => rfl⟩
    have hw01 : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := fun i => by
      have h1 := hstep' i
      have h2 := mul_nonneg hj.le (hΔ0 i)
      rw [hw]
      constructor <;> linarith
    obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ i, f i = boxInd x (drawAt ω (k₀ + i)) *
        Real.sqrt (g.stepVarN γ (k₀ + i)) * (∑ y, a' (k₀ + i) ω y * drawAt ω (k₀ + i) y) +
        dd i ω := ⟨_, fun _ => rfl⟩
    obtain ⟨Z, hZ0, hZ⟩ : ∃ Z : ℕ → ℝ, Z 0 = 0 ∧ ∀ i, Z (i + 1) = w i * Z i + f i :=
      ⟨fun m => Nat.rec 0 (fun i z => w i * z + f i) m, rfl, fun _ => rfl⟩
    have hrec : ∀ i < Nat.find hex, X ω (i + 1) ≤
        w i * X ω i + (1 - w i) / 4 + f i + ee i ω := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := hbefore i hi
      obtain ⟨h1, h2⟩ := hinc ω ⟨hωA, hωS⟩ i hi1 hi2
      have hsum : ∑ y, a i ω y * drawAt ω (k₀ + i) y =
          ∑ y, a' (k₀ + i) ω y * drawAt ω (k₀ + i) y :=
        Finset.sum_congr rfl fun y _ => by rw [ha'e i ω hωA hi1 hi2 y]
      rw [← hs', ← hs, hsum] at h1
      have h3 := mul_le_mul_of_nonneg_left h2 (hΔ0 i)
      rw [hf, hw]
      nlinarith
    -- the sums of `f` over a block
    have hS : ∀ p < I, ∀ k, u p ≤ k → k ≤ u (p + 1) →
        |∑ i ∈ Finset.Ico (u p) k, f i| ≤ 1 / 16 + 2 * Ng ^ (-3 : ℝ) := by
      intro p hp k hk1 hk2
      have hup1 : u (p + 1) ≤ n - k₀ := hu_le (p + 1) hp
      have hup : u p ≤ n - k₀ := hk1.trans (hk2.trans hup1)
      have hsplit : ∑ i ∈ Finset.Ico (u p) k, f i =
          (∑ j' ∈ Finset.Ico (u p + k₀) (k + k₀), boxInd x (drawAt ω j') *
            Real.sqrt (g.stepVarN γ j') * ∑ y, a' j' ω y * drawAt ω j' y) +
          ((∑ i ∈ Finset.range k, dd i ω) - ∑ i ∈ Finset.range (u p), dd i ω) := by
        simp only [hf]
        rw [Finset.sum_add_distrib, Finset.sum_Ico_add (fun j' => boxInd x (drawAt ω j') *
          Real.sqrt (g.stepVarN γ j') * ∑ y, a' j' ω y * drawAt ω j' y) (u p) k k₀,
          Finset.sum_Ico_eq_sub (fun i => dd i ω) hk1]
      rw [hsplit]
      have h1 := hEn_lt p hp (k + k₀) (by omega) (by omega)
      have h2 := hdd_lt k (by omega)
      have h3 := hdd_lt (u p) (by omega)
      have h4 := abs_sub (∑ i ∈ Finset.range k, dd i ω) (∑ i ∈ Finset.range (u p), dd i ω)
      have h5 := abs_add_le (∑ j' ∈ Finset.Ico (u p + k₀) (k + k₀), boxInd x (drawAt ω j') *
            Real.sqrt (g.stepVarN γ j') * ∑ y, a' j' ω y * drawAt ω j' y)
        ((∑ i ∈ Finset.range k, dd i ω) - ∑ i ∈ Finset.range (u p), dd i ω)
      linarith
    have hfull : ∀ p < I, u (p + 1) < n - k₀ → ∏ i ∈ Finset.Ico (u p) (u (p + 1)), w i ≤ 3 / 4 := by
      intro p hp hlt
      have := noCross_prod_le s j hj hstep' (u p) (u (p + 1)) (humono (Nat.le_succ p))
        (hlower p hlt)
      simpa only [hw] using this
    have hZb := noCross_ou w f Z hw01 hZ0 hZ (n - k₀) I u hu0 humono huI
      (1 / 16 + 2 * Ng ^ (-3 : ℝ)) (by positivity) hfull hS
    have hcomp := noCross_comp w f (fun i => ee i ω) (fun i => X ω i) Z hw01 hZ0 hZ
      (Nat.find hex) hX0 hrec (Nat.find hex) le_rfl
    have hee' : ∑ i ∈ Finset.range (Nat.find hex), |ee i ω| ≤ Ng ^ (-3 : ℝ) := by
      refine le_trans ?_ (hee ω ⟨hωA, hωS⟩)
      calc ∑ i ∈ Finset.range (Nat.find hex), |ee i ω|
          = ∑ i ∈ Finset.range (Nat.find hex),
              (if ∀ i' ≤ i, X ω i' < 1 then |ee i ω| else 0) :=
            Finset.sum_congr rfl fun i hi => by
              rw [ite_eq_left (hbefore i (Finset.mem_range.1 hi)).2]
        _ ≤ ∑ i ∈ Finset.range (τ ω), (if ∀ i' ≤ i, X ω i' < 1 then |ee i ω| else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hts1) fun i _ _ => by
              split_ifs <;> positivity
    have hZt := (abs_le.1 (hZb (Nat.find hex) htsN)).2
    linarith
  -- the two bounds, combined
  have hspan0 : 0 ≤ j * span := by
    have h1 : gridTime g k₀ ≤ gridTime g n := noCross_gridTime_mono g hk₀
    exact mul_nonneg hj.le (by linarith)
  have hreal : (gridMeasure P).real (A ∩ S ∩ {ω | X ω 0 ≤ 1 / 8} ∩ {ω | ∃ t ≤ τ ω, 1 ≤ X ω t}) ≤
      (2 * (1 + 2 * j * span) * Real.exp (-j / (512 * v)) + 2 * Real.exp (-Ng / 2)) *
        (gridMeasure P).real A := by
    have h1 := measureReal_mono (μ := gridMeasure P) hsub (measure_ne_top _ _)
    have h2 := measureReal_union_le (μ := gridMeasure P) (A ∩ En) (A ∩ Edd)
    have h3 : 2 * (I : ℝ) * Real.exp (-j / (512 * v)) ≤
        2 * (1 + 2 * j * span) * Real.exp (-j / (512 * v)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h5 : 0 ≤ (gridMeasure P).real A := measureReal_nonneg
    have h6 := mul_le_mul_of_nonneg_right h3 h5
    nlinarith
  have hc0 : 0 ≤ 2 * (1 + 2 * j * span) * Real.exp (-j / (512 * v)) +
      2 * Real.exp (-Ng / 2) := by
    have h1 := Real.exp_pos (-Ng / 2)
    have h2 : 0 ≤ 2 * (1 + 2 * j * span) * Real.exp (-j / (512 * v)) :=
      mul_nonneg (by nlinarith) (Real.exp_pos _).le
    linarith
  calc gridMeasure P (A ∩ S ∩ {ω | X ω 0 ≤ 1 / 8} ∩ {ω | ∃ t ≤ τ ω, 1 ≤ X ω t})
      = ENNReal.ofReal ((gridMeasure P).real (A ∩ S ∩ {ω | X ω 0 ≤ 1 / 8} ∩
          {ω | ∃ t ≤ τ ω, 1 ≤ X ω t})) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ((2 * (1 + 2 * j * span) * Real.exp (-j / (512 * v)) +
          2 * Real.exp (-Ng / 2)) * (gridMeasure P).real A) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (2 * (1 + 2 * j * span) * Real.exp (-j / (512 * v)) +
          2 * Real.exp (-Ng / 2)) * gridMeasure P A := by
        rw [ENNReal.ofReal_mul hc0]
        congr 1
        exact ENNReal.ofReal_toReal (measure_ne_top _ _)

end Anderson2D.Grid
