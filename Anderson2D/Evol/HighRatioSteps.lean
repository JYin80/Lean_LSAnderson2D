module

public import Anderson2D.Evol.HighStep
public import Anderson2D.Evol.HighBarrier

/-!
# Step tools of §13.3 in the high ratio

Riemann sums of the corner profile of the barrier, the damped recursion of the ratio `X`,
the identities of the data of §13 at a positive root, and the expansion of `X` along one grid
step of the continued positive solution.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Riemann sums of the corner profile -/

/-- The primitive of `min(e^{a(t−c)}, e^{−b(t−c)})`. -/
private theorem hr_prim_bound (a b c t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (if t ≤ c then Real.exp (a * (t - c)) / a else
      1 / a + (1 - Real.exp (-(b * (t - c)))) / b) ∧
    (if t ≤ c then Real.exp (a * (t - c)) / a else
      1 / a + (1 - Real.exp (-(b * (t - c)))) / b) ≤ 1 / a + 1 / b := by
  split_ifs with h
  · have h1 : Real.exp (a * (t - c)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    refine ⟨by positivity, ?_⟩
    have : Real.exp (a * (t - c)) / a ≤ 1 / a := div_le_div_of_nonneg_right h1 ha.le
    have : 0 < 1 / b := by positivity
    linarith
  · have h1 : Real.exp (-(b * (t - c))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 := Real.exp_pos (-(b * (t - c)))
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (1 - Real.exp (-(b * (t - c)))) / b := div_nonneg (by linarith) hb.le
      positivity
    · have : (1 - Real.exp (-(b * (t - c)))) / b ≤ 1 / b :=
        div_le_div_of_nonneg_right (by linarith) hb.le
      linarith

/-- One step of the Riemann sum of `g = min(e^{a(t−c)}, e^{−b(t−c)})` against its primitive
`G`: `(t − s)g(s) ≤ e^{b(t−s)}(G(t) − G(s))` for `s ≤ t`. -/
private theorem hr_prim_step (a b c s t : ℝ) (ha : 0 < a) (hb : 0 < b) (hst : s ≤ t) :
    (t - s) * min (Real.exp (a * (s - c))) (Real.exp (-(b * (s - c)))) ≤
      Real.exp (b * (t - s)) *
        ((if t ≤ c then Real.exp (a * (t - c)) / a else
          1 / a + (1 - Real.exp (-(b * (t - c)))) / b) -
        (if s ≤ c then Real.exp (a * (s - c)) / a else
          1 / a + (1 - Real.exp (-(b * (s - c)))) / b)) := by
  have hts : 0 ≤ t - s := by linarith
  have hE : 1 ≤ Real.exp (b * (t - s)) := Real.one_le_exp (by positivity)
  have hm1 := min_le_left (Real.exp (a * (s - c))) (Real.exp (-(b * (s - c))))
  have hm2 := min_le_right (Real.exp (a * (s - c))) (Real.exp (-(b * (s - c))))
  have hm0 : 0 ≤ min (Real.exp (a * (s - c))) (Real.exp (-(b * (s - c)))) :=
    le_min (Real.exp_pos _).le (Real.exp_pos _).le
  by_cases htc : t ≤ c
  · have hsc : s ≤ c := hst.trans htc
    simp only [htc, hsc, ↓reduceIte]
    -- `e^{a(t−c)} − e^{a(s−c)} ≥ a(t − s)e^{a(s−c)}`
    have e1 : Real.exp (a * (t - c)) = Real.exp (a * (s - c)) * Real.exp (a * (t - s)) := by
      rw [← Real.exp_add]; ring_nf
    have h1 := Real.add_one_le_exp (a * (t - s))
    have hpos := Real.exp_pos (a * (s - c))
    have key : (t - s) * Real.exp (a * (s - c)) ≤
        Real.exp (a * (t - c)) / a - Real.exp (a * (s - c)) / a := by
      rw [e1, ← sub_div, le_div_iff₀ ha]
      nlinarith
    have hk0 : 0 ≤ Real.exp (a * (t - c)) / a - Real.exp (a * (s - c)) / a :=
      le_trans (mul_nonneg hts hpos.le) key
    calc (t - s) * min (Real.exp (a * (s - c))) (Real.exp (-(b * (s - c))))
        ≤ (t - s) * Real.exp (a * (s - c)) := mul_le_mul_of_nonneg_left hm1 hts
      _ ≤ Real.exp (a * (t - c)) / a - Real.exp (a * (s - c)) / a := key
      _ ≤ _ := le_mul_of_one_le_left hk0 hE
  · simp only [htc, ↓reduceIte]
    by_cases hsc : s ≤ c
    · simp only [hsc, ↓reduceIte]
      push Not at htc
      -- `1 − e^{a(s−c)} ≥ a(c − s)e^{a(s−c)}` and `1 − e^{−b(t−c)} ≥ b(t − c)e^{−b(t−c)}`
      have h1 := Real.add_one_le_exp (a * (c - s))
      have h2 := Real.add_one_le_exp (b * (t - c))
      have e1 : Real.exp (a * (s - c)) * Real.exp (a * (c - s)) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have e2 : Real.exp (-(b * (t - c))) * Real.exp (b * (t - c)) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have e3 : Real.exp (b * (t - s)) * Real.exp (-(b * (t - c))) = Real.exp (b * (c - s)) := by
        rw [← Real.exp_add]; ring_nf
      have hA : (c - s) * Real.exp (a * (s - c)) ≤ 1 / a - Real.exp (a * (s - c)) / a := by
        rw [← sub_div, le_div_iff₀ ha]
        have hp := Real.exp_pos (a * (s - c))
        nlinarith
      have hB : (t - c) * Real.exp (-(b * (t - c))) ≤ (1 - Real.exp (-(b * (t - c)))) / b := by
        rw [le_div_iff₀ hb]
        have hp := Real.exp_pos (-(b * (t - c)))
        nlinarith
      have hcs : 1 ≤ Real.exp (b * (c - s)) := Real.one_le_exp (by nlinarith)
      have hg1 : min (Real.exp (a * (s - c))) (Real.exp (-(b * (s - c)))) ≤ 1 :=
        hm1.trans (Real.exp_le_one_iff.mpr (by nlinarith))
      have hA0 : 0 ≤ 1 / a - Real.exp (a * (s - c)) / a :=
        le_trans (mul_nonneg (by linarith) (Real.exp_pos _).le) hA
      have hB0 : 0 ≤ (1 - Real.exp (-(b * (t - c)))) / b :=
        le_trans (mul_nonneg (by linarith) (Real.exp_pos _).le) hB
      have eq : (t - s) * min (Real.exp (a * (s - c))) (Real.exp (-(b * (s - c)))) =
          (c - s) * min (Real.exp (a * (s - c))) (Real.exp (-(b * (s - c)))) +
          (t - c) * min (Real.exp (a * (s - c))) (Real.exp (-(b * (s - c)))) := by ring
      have i1 : (c - s) * min (Real.exp (a * (s - c))) (Real.exp (-(b * (s - c)))) ≤
          Real.exp (b * (t - s)) * (1 / a - Real.exp (a * (s - c)) / a) :=
        ((mul_le_mul_of_nonneg_left hm1 (by linarith)).trans hA).trans
          (le_mul_of_one_le_left hA0 hE)
      have i2 : (t - c) * min (Real.exp (a * (s - c))) (Real.exp (-(b * (s - c)))) ≤
          Real.exp (b * (t - s)) * ((1 - Real.exp (-(b * (t - c)))) / b) := by
        calc (t - c) * min (Real.exp (a * (s - c))) (Real.exp (-(b * (s - c))))
            ≤ (t - c) * Real.exp (b * (c - s)) :=
              mul_le_mul_of_nonneg_left (hg1.trans hcs) (by linarith)
          _ = Real.exp (b * (t - s)) * ((t - c) * Real.exp (-(b * (t - c)))) := by
              rw [← e3]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
      rw [eq]
      have : Real.exp (b * (t - s)) * (1 / a + (1 - Real.exp (-(b * (t - c)))) / b -
          Real.exp (a * (s - c)) / a) = Real.exp (b * (t - s)) * (1 / a -
            Real.exp (a * (s - c)) / a) +
          Real.exp (b * (t - s)) * ((1 - Real.exp (-(b * (t - c)))) / b) := by ring
      rw [this]
      exact add_le_add i1 i2
    · simp only [hsc, ↓reduceIte]
      push Not at hsc
      have h1 := Real.add_one_le_exp (b * (t - s))
      have e3 : Real.exp (b * (t - s)) * Real.exp (-(b * (t - c))) =
          Real.exp (-(b * (s - c))) := by
        rw [← Real.exp_add]; ring_nf
      have hp := Real.exp_pos (-(b * (t - c)))
      have key : (t - s) * Real.exp (-(b * (s - c))) ≤
          Real.exp (b * (t - s)) *
            ((Real.exp (-(b * (s - c))) - Real.exp (-(b * (t - c)))) / b) := by
        rw [mul_div_assoc', le_div_iff₀ hb, ← e3]
        have hq := Real.exp_pos (b * (t - s))
        nlinarith [mul_pos hq hp]
      calc (t - s) * min (Real.exp (a * (s - c))) (Real.exp (-(b * (s - c))))
          ≤ (t - s) * Real.exp (-(b * (s - c))) := mul_le_mul_of_nonneg_left hm2 hts
        _ ≤ _ := key
        _ = _ := by ring

/-- A left Riemann sum of the corner profile `min(e^{a(t−c)}, e^{−b(t−c)})` along a
nondecreasing sequence with steps at most `M` is at most `e^{bM}(1/a + 1/b)`. -/
theorem highRatioSteps_rs {s : ℕ → ℝ} (hs : Monotone s) {M a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hM : ∀ j, s (j + 1) - s j ≤ M) (N : ℕ) :
    ∑ j ∈ Finset.range N, (s (j + 1) - s j) *
      min (Real.exp (a * (s j - c))) (Real.exp (-(b * (s j - c)))) ≤
      Real.exp (b * M) * (1 / a + 1 / b) := by
  set G : ℝ → ℝ := fun t => if t ≤ c then Real.exp (a * (t - c)) / a else
    1 / a + (1 - Real.exp (-(b * (t - c)))) / b with hG
  have hstep : ∀ j, (s (j + 1) - s j) *
      min (Real.exp (a * (s j - c))) (Real.exp (-(b * (s j - c)))) ≤
      Real.exp (b * M) * (G (s (j + 1)) - G (s j)) := fun j => by
    have hle := hs (Nat.le_succ j)
    have h := hr_prim_step a b c (s j) (s (j + 1)) ha hb hle
    have hd : 0 ≤ G (s (j + 1)) - G (s j) := by
      have hm0 : 0 ≤ min (Real.exp (a * (s j - c))) (Real.exp (-(b * (s j - c)))) :=
        le_min (Real.exp_pos _).le (Real.exp_pos _).le
      by_contra hneg
      push Not at hneg
      have : (s (j + 1) - s j) * min (Real.exp (a * (s j - c)))
          (Real.exp (-(b * (s j - c)))) < 0 := by
        calc _ ≤ _ := h
          _ < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hneg
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) hm0]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hd)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM j) hb.le)
  calc _ ≤ ∑ j ∈ Finset.range N, Real.exp (b * M) * (G (s (j + 1)) - G (s j)) :=
        Finset.sum_le_sum fun j _ => hstep j
    _ = Real.exp (b * M) * (G (s N) - G (s 0)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => G (s j))]
    _ ≤ Real.exp (b * M) * (1 / a + 1 / b) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have h1 := (hr_prim_bound a b c (s N) ha hb).2
        have h2 := (hr_prim_bound a b c (s 0) ha hb).1
        simp only [hG]
        linarith

/-! ### The damped recursion of the ratio -/

/-- The damping weights `w_k = ∏_{k<i<m}(1 − Δ_i)` lie in `[0, 1]` and increase in `k`. -/
private theorem hr_pi_facts {Δ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ Δ k) (h1 : ∀ k, Δ k ≤ 1) (m : ℕ) :
    (∀ k, 0 ≤ ∏ i ∈ Finset.Ioo k m, (1 - Δ i)) ∧ (∀ k, ∏ i ∈ Finset.Ioo k m, (1 - Δ i) ≤ 1) ∧
      Monotone fun k => ∏ i ∈ Finset.Ioo k m, (1 - Δ i) := by
  have hf0 : ∀ i, 0 ≤ 1 - Δ i := fun i => by linarith [h1 i]
  have hf1 : ∀ i, 1 - Δ i ≤ 1 := fun i => by linarith [h0 i]
  refine ⟨fun k => Finset.prod_nonneg fun i _ => hf0 i,
    fun k => Finset.prod_le_one₀ (fun i _ => hf0 i) fun i _ => hf1 i, ?_⟩
  intro k k' hkk'
  have hsub : Finset.Ioo k' m ⊆ Finset.Ioo k m := Finset.Ioo_subset_Ioo_left hkk'
  change ∏ i ∈ Finset.Ioo k m, (1 - Δ i) ≤ ∏ i ∈ Finset.Ioo k' m, (1 - Δ i)
  rw [← Finset.prod_sdiff hsub]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => hf0 i)
    (Finset.prod_le_one₀ (fun i _ => hf0 i) fun i _ => hf1 i)

/-- `∑_{k<m} w_kΔ_k = 1 − ∏_{k<m}(1 − Δ_k) ≤ 1`. -/
private theorem hr_sum_pi {Δ : ℕ → ℝ} (h1 : ∀ k, Δ k ≤ 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, (∏ i ∈ Finset.Ioo k m, (1 - Δ i)) * Δ k ≤ 1 := by
  have h := (grid_duhamel).1 ℝ Δ (fun k => 1 - ∏ i ∈ Finset.range k, (1 - Δ i)) Δ
    (fun k => by rw [Finset.prod_range_succ]; simp only [smul_eq_mul]; ring) m
  simp only [Finset.range_zero, Finset.prod_empty, sub_self, smul_eq_mul, mul_zero,
    zero_add] at h
  have hp : 0 ≤ ∏ i ∈ Finset.range m, (1 - Δ i) :=
    Finset.prod_nonneg fun i _ => by linarith [h1 i]
  linarith

/-- `(m − 1, m)` contains no natural number. -/
private theorem hr_Ioo_last (m : ℕ) (hm : 0 < m) : Finset.Ioo (m - 1) m = ∅ := by
  ext i
  simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and, not_lt]
  omega

/-- Abel summation of a damped scalar primitive: `|∑_{k<m} w_k(L_{k+1} − L_k)| ≤ 2C` when
`L_0 = 0` and `|L_k| ≤ C` for `k ≤ m`. -/
private theorem hr_abel {Δ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ Δ k) (h1 : ∀ k, Δ k ≤ 1)
    (L : ℕ → ℝ) (hL0 : L 0 = 0) {C : ℝ} (m : ℕ) (hL : ∀ k ≤ m, |L k| ≤ C) :
    ∑ k ∈ Finset.range m, (∏ i ∈ Finset.Ioo k m, (1 - Δ i)) * (L (k + 1) - L k) ≤ 2 * C := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := (abs_nonneg _).trans (hL 0 le_rfl)
    simp only [Finset.range_zero, Finset.sum_empty]
    linarith
  obtain ⟨hπ0, -, hπm⟩ := hr_pi_facts h0 h1 m
  have hab := (grid_duhamel).2 ℝ (fun k => ∏ i ∈ Finset.Ioo k m, (1 - Δ i)) L m C hm hL0 hπ0
    hπm (fun k hk => by rw [Real.norm_eq_abs]; exact hL k hk)
  simp only [hr_Ioo_last m hm, Finset.prod_empty, mul_one, smul_eq_mul, Real.norm_eq_abs] at hab
  exact (le_abs_self _).trans hab

/-- The damped recursion of §13.3: if `X_{j+1} − (1 − aΔ_j)X_j ≤ bΔ_j + (L_{j+1} − L_j) +
(Q_{j+1} − Q_j) + r_j` for `j < k` with `0 ≤ aΔ_j ≤ 1`, `r_j ≥ 0`, `L_0 = Q_0 = 0`,
`|L_i| ≤ c_L`, `|Q_i| ≤ c_Q` for `i ≤ k`, then
`X_k ≤ |X_0| + b/a + 2c_L + 2c_Q + ∑_{j<k} r_j`. -/
theorem highRatioSteps_damp {a b cL cQ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {Δ : ℕ → ℝ}
    (hΔ0 : ∀ j, 0 ≤ Δ j) (hΔ1 : ∀ j, a * Δ j ≤ 1) (X L Q r : ℕ → ℝ) (k : ℕ)
    (hL0 : L 0 = 0) (hQ0 : Q 0 = 0) (hL : ∀ i ≤ k, |L i| ≤ cL) (hQ : ∀ i ≤ k, |Q i| ≤ cQ)
    (hr : ∀ j < k, 0 ≤ r j)
    (hstep : ∀ j < k, X (j + 1) - (1 - a * Δ j) * X j ≤
      b * Δ j + (L (j + 1) - L j) + (Q (j + 1) - Q j) + r j) :
    X k ≤ |X 0| + b / a + 2 * cL + 2 * cQ + ∑ j ∈ Finset.range k, r j := by
  set D : ℕ → ℝ := fun j => a * Δ j with hD
  have hD0 : ∀ j, 0 ≤ D j := fun j => mul_nonneg ha.le (hΔ0 j)
  have hD1 : ∀ j, D j ≤ 1 := hΔ1
  set F : ℕ → ℝ := fun j => X (j + 1) - (1 - D j) * X j with hF
  have hrep := (grid_duhamel).1 ℝ D X F (fun j => by simp only [hF, smul_eq_mul]; ring) k
  simp only [smul_eq_mul] at hrep
  obtain ⟨hw0, hw1, -⟩ := hr_pi_facts hD0 hD1 k
  set w : ℕ → ℝ := fun j => ∏ i ∈ Finset.Ioo j k, (1 - D i) with hw
  have hP0 : 0 ≤ ∏ i ∈ Finset.range k, (1 - D i) :=
    Finset.prod_nonneg fun i _ => by linarith [hD1 i]
  have hP1 : ∏ i ∈ Finset.range k, (1 - D i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => by linarith [hD1 i]) fun i _ => by linarith [hD0 i]
  have hX0 : (∏ i ∈ Finset.range k, (1 - D i)) * X 0 ≤ |X 0| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg hP0]
    exact mul_le_of_le_one_left (abs_nonneg _) hP1
  have hsum : ∑ j ∈ Finset.range k, w j * F j ≤
      b * (∑ j ∈ Finset.range k, w j * Δ j) +
        (∑ j ∈ Finset.range k, w j * (L (j + 1) - L j)) +
        (∑ j ∈ Finset.range k, w j * (Q (j + 1) - Q j)) +
        ∑ j ∈ Finset.range k, w j * r j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have h := hstep j (Finset.mem_range.mp hj)
    have := mul_le_mul_of_nonneg_left h (hw0 j)
    simp only [hF, hD] at this ⊢
    nlinarith
  have hΔsum : b * ∑ j ∈ Finset.range k, w j * Δ j ≤ b / a := by
    have h := hr_sum_pi hD1 k
    have e : ∑ j ∈ Finset.range k, w j * Δ j = (∑ j ∈ Finset.range k, w j * D j) / a := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hD]
      field_simp
    rw [e, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) ha.le
  have hLs := hr_abel hD0 hD1 L hL0 k hL
  have hQs := hr_abel hD0 hD1 Q hQ0 k hQ
  have hrs : ∑ j ∈ Finset.range k, w j * r j ≤ ∑ j ∈ Finset.range k, r j :=
    Finset.sum_le_sum fun j hj => mul_le_of_le_one_left (hr j (Finset.mem_range.mp hj)) (hw1 j)
  rw [hrep]
  linarith

/-! ### The data of §13 at a positive root -/

omit [NeZero l] in
/-- The scaled pencil: `fieldPencil (YH) (YE) (Y²β) (ν/Y) = Y·fieldPencil H E β ν`. -/
private theorem hr_pencil (Y E β : ℝ) (hY : Y ≠ 0) (R : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) :
    fieldPencil ((Y : ℂ) • R) (Y * E) (Y ^ 2 * β) (fun x => ν x / (Y : ℂ)) =
      (Y : ℂ) • fieldPencil R E β ν := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  by_cases h : x = z
  · subst h
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
      smul_eq_mul]
    push_cast
    field_simp
  · simp [fieldPencil, h]

/-- At a positive root `ν` of (4.2), the data of §13 are those of a positive root of `YH`,
`YE`. -/
private theorem hr_root {E γ Y : ℝ} (hY : 0 < Y) {q : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) :
    ((Y : ℂ) • respHam q.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam q.1) x z).im = 0) ∧
      IsPositiveRoot ((Y : ℂ) • respHam q.1) (Y * E) (clData E γ Y q ν).β
        (clData E γ Y q ν).ν ∧
      (clData E γ Y q ν).G = (fieldPencil ((Y : ℂ) • respHam q.1) (Y * E)
        (clData E γ Y q ν).β (clData E γ Y q ν).ν)⁻¹ := by
  obtain ⟨hdet, hdiag, him⟩ := hr
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hP : fieldPencil ((Y : ℂ) • respHam q.1) (Y * E) (clData E γ Y q ν).β
      (clData E γ Y q ν).ν = (Y : ℂ) • fieldPencil (respHam q.1) E (remVar γ q.2) ν :=
    hr_pencil Y E _ hY.ne' _ _
  have hinv : (fieldPencil ((Y : ℂ) • respHam q.1) (Y * E) (clData E γ Y q ν).β
      (clData E γ Y q ν).ν)⁻¹ = (clData E γ Y q ν).G := by
    rw [hP]
    apply Matrix.inv_eq_right_inv
    change _ * (((Y⁻¹ : ℝ) : ℂ) • _) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  refine ⟨(gen_herm _).smul (Complex.conj_ofReal Y), fun x z => ?_, ⟨?_, fun x => ?_, fun x => ?_⟩,
    hinv.symm⟩
  · simp [Complex.mul_im, gen_real q.1 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv]
    change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam q.1) E (remVar γ q.2)
      ν)⁻¹) x x
    rw [Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · change 0 < (ν x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (him x) hY

/-- The Ward identity for the columns of `C` at a positive root:
`∑_y |C_yx|² = 𝔪c_x`. -/
private theorem hr_ward_col {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E : ℝ}
    (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (x : Site l) :
    ∑ y, ‖d.C y x‖ ^ 2 = d.m * d.mass x := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have hW := Ward.weighted_column hHs hGK x
  have hGx : (d.G x x).im = d.y x := by
    rw [hG, ← hν.2.1 x]
    rfl
  simp only [Complex.im_ofReal_mul] at hW
  rw [hGx] at hW
  have hterm : ∀ y, ‖d.C y x‖ ^ 2 = d.β * d.y x * (d.β * d.y y * ‖d.G y x‖ ^ 2) := fun y => by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hy y).le, Real.sq_sqrt (hy x).le]
    ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum]
  change d.β * d.y x * ∑ y, d.β * d.y y * ‖d.G y x‖ ^ 2 = d.m * (d.β / d.m * d.y x ^ 2)
  have : (∑ y, d.β * d.y y * ‖d.G y x‖ ^ 2) = d.y x := by
    rw [hW]
    rfl
  rw [this]
  field_simp

/-- `G` of the data of §13 is symmetric at every state. -/
private theorem hr_G_symm (E γ Y : ℝ) (q : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) (a b : Site l) :
    (clData E γ Y q ν).G b a = (clData E γ Y q ν).G a b := by
  simp only [clData, Matrix.smul_apply]
  congr 1
  by_cases h : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) ν).det
  · exact root_resolvent_symm (gen_herm q.1) (gen_real q.1) h a b
  · simp [Matrix.nonsing_inv_apply_not_isUnit _ h]

/-- The data of §13 at a positive root `ν` of (4.2) at the state `q`: `y > 0`, `c > 0`, `D` is
symmetric, `∫D_{·x}dc = 1` (Ward), `P = cD` is a reversible stochastic matrix,
`∫D_{·x}²dc = B X_x` for the ratio `X_x` of §13.3 with barrier value `B ≠ 0`, the rows of `J₀`
are the columns `∫D_{·x}²dc`, and the entry bounds `|ν_x/Y|² ≤ 1/β`, `|Q_kx| ≤ y_x/y_k`. -/
theorem highRatioSteps_node {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {q : (Site l → ℝ) × ℝ}
    {ν : Site l → ℂ} (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) :
    let d := clData E γ Y q ν
    (∀ a, 0 < d.y a) ∧ (∀ a, 0 < d.mass a) ∧ (∀ a b, d.D a b = d.D b a) ∧
      (∀ x, ∑ i, d.mass i * d.D i x = 1) ∧ (∀ a b, 0 ≤ d.P a b) ∧
      (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) ∧ (∀ a, ∑ b, d.P a b = 1) ∧
      (∀ (B : ℝ → ℝ) (x : Site l), B q.2 ≠ 0 →
        ∑ i, d.mass i * d.D i x ^ 2 = B q.2 * fourthX E γ Y (fun _ => ν) B x q) ∧
      (∀ a, ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 = ∑ b, d.mass b * d.D b a ^ 2) ∧
      (∀ x, ‖d.ν x‖ ^ 2 ≤ 1 / d.β) ∧ (∀ k x, ‖analyticQ d.G d.β k x‖ ≤ d.y x / d.y k) := by
  intro d
  obtain ⟨hH, -, hroot, hG⟩ := hr_root (γ := γ) (E := E) hY hr
  have hm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * remVar γ q.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  have hy : ∀ a, 0 < d.y a := fun a => hroot.2.2 a
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hW := hr_ward_col hH d hm hβ hroot hG
  have hGs : ∀ a b, d.G b a = d.G a b := hr_G_symm E γ Y q ν
  have hCn : ∀ a b, ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := fun a b => by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy b).le]
    ring
  have hCs : ∀ a b, ‖d.C a b‖ = ‖d.C b a‖ := fun a b => by
    simp only [RespData.C, of_apply, hGs a b]
    ring_nf
  have hDs : ∀ a b, d.D a b = d.D b a := fun a b => by
    simp only [RespData.D, hCs a b]
    ring
  have hcol : ∀ x, ∑ i, d.mass i * d.D i x = 1 := fun x => by
    have e : ∀ i, d.mass i * d.D i x = ‖d.C i x‖ ^ 2 / (d.m * d.mass x) := fun i => by
      simp only [RespData.D]
      field_simp [(hmass i).ne', (hmass x).ne', hm.ne']
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_div, hW x]
    exact div_self (mul_pos hm (hmass x)).ne'
  have hP0 : ∀ a b, 0 ≤ d.P a b := fun a b => mul_nonneg (hmass b).le
    (div_nonneg (sq_nonneg _) (mul_pos (mul_pos hm (hmass a)) (hmass b)).le)
  have hrev : ∀ a b, d.mass a * d.P a b = d.mass b * d.P b a := fun a b => by
    simp only [RespData.P, hDs a b]
    ring
  have hrow : ∀ a, ∑ b, d.P a b = 1 := fun a => by
    simp only [RespData.P, hDs a]
    exact hcol a
  refine ⟨hy, hmass, hDs, hcol, hP0, hrev, hrow, fun B x hB => ?_, fun a => ?_, fun x => ?_,
    fun k x => ?_⟩
  · simp only [fourthX, branchCl]
    change ∑ i, d.mass i * d.D i x ^ 2 = B q.2 *
      (d.β * d.m / (B q.2 * d.y x ^ 2) * ∑ j, ‖d.G j x‖ ^ 4)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e4 : ‖d.C i x‖ ^ 4 = (d.β ^ 2 * d.y i * d.y x * ‖d.G i x‖ ^ 2) ^ 2 := by
      rw [← hCn]; ring
    have hyi := hy i
    have hyx := hy x
    simp only [RespData.D, RespData.mass, RespData.h]
    rw [div_pow, show (‖d.C i x‖ ^ 2) ^ 2 = ‖d.C i x‖ ^ 4 by ring, e4]
    field_simp
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_zero, pow_zero, mul_one, hDs a b]
  · -- the diagonal term of the Ward identity
    have h1 : ‖d.C x x‖ ^ 2 ≤ ∑ y, ‖d.C y x‖ ^ 2 :=
      Finset.single_le_sum (f := fun y => ‖d.C y x‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ x)
    rw [hW x, hCn] at h1
    have hνG : d.ν x = d.G x x := by
      rw [hG]
      exact hroot.2.1 x
    rw [hνG, le_div_iff₀ hβ]
    have e : d.m * d.mass x = d.β * d.y x ^ 2 := by
      simp only [RespData.mass, RespData.h]
      field_simp
    rw [e] at h1
    have hyx := hy x
    have : d.β * d.y x ^ 2 * (d.β * ‖d.G x x‖ ^ 2) ≤ d.β * d.y x ^ 2 * 1 := by nlinarith
    have hpos : 0 < d.β * d.y x ^ 2 := by positivity
    nlinarith [le_of_mul_le_mul_left this hpos]
  · have h1 : ‖d.C k x‖ ^ 2 ≤ ∑ y, ‖d.C y x‖ ^ 2 :=
      Finset.single_le_sum (f := fun y => ‖d.C y x‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ k)
    rw [hW x, hCn] at h1
    have e : d.m * d.mass x = d.β * d.y x ^ 2 := by
      simp only [RespData.mass, RespData.h]
      field_simp
    rw [e] at h1
    have hyx := hy x
    have hyk := hy k
    have hQ : ‖analyticQ d.G d.β k x‖ = d.β * ‖d.G k x‖ ^ 2 := by
      simp only [analyticQ, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ, norm_pow]
    rw [hQ, le_div_iff₀ hyk]
    have : d.β * d.y x * (d.β * ‖d.G k x‖ ^ 2 * d.y k) ≤ d.β * d.y x * d.y x := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)

/-- A reversible Markov matrix `P ≥ 0` with rows summing to `1` contracts the form of the masses:
`∑_i c_if_i∑_kP_ikf_k ≤ ∑_i c_if_i²`. -/
theorem highRatioSteps_markov (c : Site l → ℝ) (P : Matrix (Site l) (Site l) ℝ)
    (hc : ∀ a, 0 < c a) (hP0 : ∀ a b, 0 ≤ P a b) (hrev : ∀ a b, c a * P a b = c b * P b a)
    (hrow : ∀ a, ∑ b, P a b = 1) (f : Site l → ℝ) :
    ∑ i, c i * f i * ∑ k, P i k * f k ≤ ∑ i, c i * f i ^ 2 := by
  have h1 : ∀ i k, c i * f i * (P i k * f k) ≤
      c i * P i k * f i ^ 2 / 2 + c k * P k i * f k ^ 2 / 2 := fun i k => by
    rw [← hrev i k]
    have hw : 0 ≤ c i * P i k := mul_nonneg (hc i).le (hP0 i k)
    nlinarith [mul_nonneg hw (sq_nonneg (f i - f k))]
  have e1 : ∀ i, ∑ k, c i * P i k * f i ^ 2 / 2 = c i * f i ^ 2 / 2 := fun i => by
    rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, hrow i]
    ring
  calc ∑ i, c i * f i * ∑ k, P i k * f k = ∑ i, ∑ k, c i * f i * (P i k * f k) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, (c i * P i k * f i ^ 2 / 2 + c k * P k i * f k ^ 2 / 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h1 i k
    _ = (∑ i, c i * f i ^ 2 / 2) + ∑ k, c k * f k ^ 2 / 2 := by
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_comm (f := fun i k => c k * P k i * f k ^ 2 / 2)]
        rw [Finset.sum_congr rfl fun i _ => e1 i]
    _ = ∑ i, c i * f i ^ 2 := by rw [← Finset.sum_add_distrib]; simp only [add_halves]

/-! ### One grid step of the ratio -/

/-- The step ball `{‖Z' − Z‖_∞ + |s' − s| < r}` is open and convex. -/
private theorem hr_W (p : (Site l → ℝ) × ℝ) (r : ℝ) :
    IsOpen {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} ∧
      Convex ℝ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} := by
  refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  obtain rfl : b = 1 - a := by linarith
  have e1 : (a • x + (1 - a) • y).1 - p.1 = a • (x.1 - p.1) + (1 - a) • (y.1 - p.1) := by
    simp only [Prod.fst_add, Prod.smul_fst]; module
  have e2 : (a • x + (1 - a) • y).2 - p.2 = a * (x.2 - p.2) + (1 - a) * (y.2 - p.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  have n1 : ‖(a • x + (1 - a) • y).1 - p.1‖ ≤ a * ‖x.1 - p.1‖ + (1 - a) * ‖y.1 - p.1‖ := by
    rw [e1]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have n2 : |(a • x + (1 - a) • y).2 - p.2| ≤ a * |x.2 - p.2| + (1 - a) * |y.2 - p.2| := by
    rw [e2]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases le_total (‖x.1 - p.1‖ + |x.2 - p.2|) (‖y.1 - p.1‖ + |y.2 - p.2|) with h | h
  · nlinarith
  · nlinarith

/-- The number of sites is `V = l²`. -/
private theorem hr_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- A real linear form at `c` in coordinates: `f(c) = ∑_y c_y f(e_y)`. -/
private theorem hr_lin (f : (Site l → ℝ) →L[ℝ] ℝ) (c : Site l → ℝ) :
    f c = ∑ y, c y * f (Pi.single y 1) := by
  conv_lhs => rw [← Finset.univ_sum_single c]
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show Pi.single y (c y) = c y • (Pi.single y 1 : Site l → ℝ) by
    ext x; simp [Pi.single_apply], map_smul, smul_eq_mul]

/-- A real bilinear form at `c` in coordinates: `D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
private theorem hr_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℝ) (c : Site l → ℝ) :
    D c c = ∑ y, ∑ y', c y * c y' * D (Pi.single y 1) (Pi.single y' 1) := by
  have hD : D c = ∑ y, c y • D (Pi.single y 1) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y (c y) = c y • (Pi.single y 1 : Site l → ℝ) by
      ext x; simp [Pi.single_apply], map_smul]
  rw [hD, sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_apply, smul_eq_mul, hr_lin (D (Pi.single y 1)) c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  ring

section Affine

variable {F' G' H' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G']
  [NormedSpace ℝ G'] [NormedAddCommGroup H'] [NormedSpace ℝ H']

/-- The iterated derivative of `y ↦ X(Ly + c)` at a point where `X` is smooth on an open set. -/
private theorem hr_iFD_affine (L : F' →L[ℝ] G') (c : G') {X : G' → H'} {W : Set G'}
    (hW : IsOpen W) {n : WithTop ℕ∞} (hX : ContDiffOn ℝ n X W) {x : F'} (hx : L x + c ∈ W)
    {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv ℝ i (fun y => X (L y + c)) x =
      (iteratedFDeriv ℝ i X (L x + c)).compContinuousLinearMap (fun _ => L) := by
  have hW' : IsOpen ((· + c) ⁻¹' W) := hW.preimage (continuous_id.add continuous_const)
  have hX' : ContDiffOn ℝ n (fun z => X (z + c)) ((· + c) ⁻¹' W) :=
    hX.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  have hpre : IsOpen (L ⁻¹' ((· + c) ⁻¹' W)) := hW'.preimage L.continuous
  have hx' : x ∈ L ⁻¹' ((· + c) ⁻¹' W) := hx
  have hx'' : L x ∈ (· + c) ⁻¹' W := hx
  have e : (fun y => X (L y + c)) = (fun z => X (z + c)) ∘ L := rfl
  rw [e, ← iteratedFDerivWithin_of_isOpen i hpre hx',
    L.iteratedFDerivWithin_comp_right hX' hW'.uniqueDiffOn hpre.uniqueDiffOn hx'' hi,
    iteratedFDerivWithin_of_isOpen i hW' hx'', iteratedFDeriv_comp_add_right]

/-- Real iterated derivatives commute with the embedding `ℝ → ℂ`. -/
private theorem hr_ofReal_iFD {f : F' → ℝ} {z : F'} (hf : ContDiffAt ℝ 2 f z) {i : ℕ}
    (hi : i ≤ 2) (v : Fin i → F') :
    iteratedFDeriv ℝ i (fun u => (f u : ℂ)) z v = ((iteratedFDeriv ℝ i f z v : ℝ) : ℂ) := by
  have h := Complex.ofRealCLM.iteratedFDeriv_comp_left hf (i := i) (by exact_mod_cast hi)
  have e : (fun u => (f u : ℂ)) = Complex.ofRealCLM ∘ f := rfl
  rw [e, h]
  rfl

end Affine

/-- A second-order coefficient in `Z` is at most the norm of the full second derivative. -/
private theorem hr_quad_le {F : (Site l → ℝ) × ℝ → ℂ} {W : Set ((Site l → ℝ) × ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 3 F W) {p : (Site l → ℝ) × ℝ} (hp : p ∈ W)
    (y y' : Site l) :
    ‖iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 ![Pi.single y 1, Pi.single y' 1]‖ ≤
      ‖iteratedFDeriv ℝ 2 F p‖ := by
  have e : (fun Z => F (Z, p.2)) =
      fun Z => F (ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ Z + ((0 : Site l → ℝ), p.2)) := by
    funext Z
    simp
  have hx : ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ p.1 + ((0 : Site l → ℝ), p.2) = p := by
    simp
  rw [e, hr_iFD_affine _ _ hW hF (by rw [hx]; exact hp) (by norm_num),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, hx]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  have hn : ∀ i, ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ
      (![Pi.single y 1, Pi.single y' 1] i)‖ = 1 := by
    intro i
    fin_cases i <;> simp [Prod.norm_def, Pi.norm_single]
  have hp1 : ∏ i, ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ
      (![Pi.single y 1, Pi.single y' 1] i)‖ = 1 := by
    simp only [hn, Finset.prod_const_one]
  rw [hp1, mul_one]

/-- A function of the state that is `C³` on an open set is `C³` in `Z` at fixed `s` inside it. -/
private theorem hr_slice {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {F : (Site l → ℝ) × ℝ → G'} {W : Set ((Site l → ℝ) × ℝ)} (hW : IsOpen W)
    (hF : ContDiffOn ℝ 3 F W) {p : (Site l → ℝ) × ℝ} (hp : p ∈ W) :
    ContDiffAt ℝ 3 (fun Z => F (Z, p.2)) p.1 :=
  (hF.contDiffAt (hW.mem_nhds hp)).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

section Nodes

variable {n : ℕ}

/-- The step variance at node `k`: `0 ≤ v_k ≤ β_kΔs_k` and `β_kΔs_k − v_k ≤ β_kΔs_k²/2`, with
`β_k = γe^{−s_k}` and `Δs_k = s_{k+1} − s_k`. -/
theorem highRatioSteps_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ g.stepVarN γ k ∧
      g.stepVarN γ k ≤ remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) ∧
      remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) - g.stepVarN γ k ≤
        remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) ^ 2 / 2 := by
  by_cases hk : k < n
  · have hv : g.stepVarN γ k = g.stepVar γ ⟨k, hk⟩ := by simp [GridNodes.stepVarN, hk]
    have hd := gridTime_succ_sub g ⟨k, hk⟩
    have he : gridTime g k = g.time (⟨k, hk⟩ : Fin n).castSucc := by
      simp only [gridTime]
      congr 1
      ext
      simp [min_eq_left hk.le]
    simp only at hd
    obtain ⟨h1, h2⟩ := stepVar_sub_le g hγ ⟨k, hk⟩
    rw [hv, hd, he]
    have hmono : g.time (⟨k, hk⟩ : Fin n).castSucc ≤ g.time (⟨k, hk⟩ : Fin n).succ :=
      g.strictMono.monotone (Fin.castSucc_le_succ _)
    refine ⟨?_, by linarith, h2⟩
    simp only [GridNodes.stepVar, remVar]
    have := Real.exp_le_exp.mpr (neg_le_neg hmono)
    nlinarith
  · have hv : g.stepVarN γ k = 0 := by simp [GridNodes.stepVarN, hk]
    have hs : gridTime g (k + 1) = gridTime g k := by
      simp only [gridTime]
      congr 2
      omega
    rw [hv, hs]
    simp

/-- Node times lie in `[0, s_n]` and increase along `ℕ`. -/
theorem highRatioSteps_time (g : GridNodes n) :
    (∀ k, 0 ≤ gridTime g k ∧ gridTime g k ≤ g.time (Fin.last n)) ∧
      ∀ j k, j ≤ k → gridTime g j ≤ gridTime g k := by
  have hmono : ∀ j k, j ≤ k → gridTime g j ≤ gridTime g k := fun j k hjk => by
    simp only [gridTime]
    exact g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hjk))
  refine ⟨fun k => ⟨?_, ?_⟩, hmono⟩
  · have h := hmono 0 k (Nat.zero_le k)
    simp only [gridTime, Nat.zero_min] at h
    rw [← g.time_zero]
    exact h
  · simp only [gridTime]
    exact g.strictMono.monotone (Fin.le_last _)

end Nodes

/-- The ratio `X_x` at a state depends on the root field at this state only. -/
private theorem hr_fourthX_congr {E γ Y : ℝ} {ν ν' : (Site l → ℝ) × ℝ → Site l → ℂ} {B : ℝ → ℝ}
    {x : Site l} {p : (Site l → ℝ) × ℝ} (h : ν p = ν' p) :
    fourthX E γ Y ν B x p = fourthX E γ Y ν' B x p := by
  simp only [fourthX, branchCl, h]

set_option maxHeartbeats 1000000 in -- the caps, the Taylor step and the real part in one proof
/-- One grid step of the ratio `X_x` of §13.3 from a good node `k`, for a barrier `B` that is
`C³` with `B ≥ b₋ > 0` and `|B^{(j)}| ≤ C_BB`, `V = l²`, `γ = 1/𝔪`, `Y ≥ 1`: the second-order
coefficients of `X_x` in `Z` are at most `K_X = C₁(1 + C_B)³b₋⁻¹V^{A₁}`, and on a step in the
ball of radius `V^{−A₁}/C₁` the positive solution continues and
`X_{k+1} − X_k = Δs·Re 𝓛X + ∑_y ΔZ_y∂_yX + (v/2)(wᵀHw − tr H)` up to
`K_X(‖ΔZ‖_∞³ + Δs^{3/2})`, `ΔZ = √v w` (the grid form of the Itô differential of §13.3). -/
theorem highRatioSteps_expand (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    1 ≤ m.im →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    ∀ (B : ℝ → ℝ) (bm CB : ℝ), 0 < bm → 0 ≤ CB → ContDiff ℝ 3 B → (∀ s, bm ≤ B s) →
    (∀ s, ∀ j ∈ Finset.Icc 1 3, |iteratedDeriv j B s| ≤ CB * B s) →
    let γ := 1 / 𝔪
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let Kx := C₁ * (1 + CB) ^ 3 / bm * V ^ A₁
    ∀ (x : Site l) (ω : GridSpace (Site l) n Ωs) (k : ℕ),
    comparisonStep_good E 𝔪 cg ρ m g ω k →
    let ν₀ := (rootPath E γ ρ m g ω k).getD 0
    let p : (Site l → ℝ) × ℝ := (gridX g γ k ω, gridTime g k)
    let H := hiStep_quadProc E 𝔪 cg ρ m g B x k ω
    (∀ a b, |H a b| ≤ Kx) ∧
    (k < n →
      let ΔZ := gridX g γ (k + 1) ω - gridX g γ k ω
      let Δs := gridTime g (k + 1) - gridTime g k
      let w := drawAt ω k
      ‖ΔZ‖ + Δs < 1 / C₁ * V ^ (-A₁) →
      rootPath E γ ρ m g ω (k + 1) =
          some ((contStep E γ ρ (gridX g γ (k + 1) ω, gridTime g (k + 1)) ν₀).getD 0) ∧
        |fourthX E γ m.im (fun _ => (rootPath E γ ρ m g ω (k + 1)).getD 0) B x
              (gridX g γ (k + 1) ω, gridTime g (k + 1)) -
            fourthX E γ m.im (fun _ => ν₀) B x p -
            Δs * (gen γ (fun q => (fourthX E γ m.im (fun q' => (contStep E γ ρ q' ν₀).getD 0)
              B x q : ℂ)) p).re -
            (∑ y, ΔZ y * hiStep_linProc E 𝔪 cg ρ m g B x k ω y) -
            g.stepVarN γ k / 2 * (w ⬝ᵥ (H *ᵥ w) - H.trace)| ≤
          Kx * (‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ))) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₀, A₀, 𝔪c, hC0, hA0, hcaps⟩ :=
    comparisonNode_caps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪b, -, hbranch⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cf, hCf, hXc⟩ := fourthX_caps
  have hC00 : 0 < C₀ := by linarith
  refine ⟨max (4 * C₀) (9 * Cf * (C₀ + 6) ^ 6), 6 * A₀ + 10, max (max 𝔪c 𝔪b) 1,
    (by linarith : (1 : ℝ) ≤ 4 * C₀).trans (le_max_left _ _), by linarith, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap hY1 n Ωs _ g hT B bm CB hbm hCB hB hBlo hBd γ V ρ Kx x ω k
    hgood ν₀ p H
  set C₁ := max (4 * C₀) (9 * Cf * (C₀ + 6) ^ 6) with hC₁
  have hC₁a : 4 * C₀ ≤ C₁ := le_max_left _ _
  have hC₁b : 9 * Cf * (C₀ + 6) ^ 6 ≤ C₁ := le_max_right _ _
  have hC₁0 : 0 < C₁ := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ0 : 0 ≤ γ := by positivity
  have hY0 : 0 < m.im := by linarith
  have hl0 : (0 : ℝ) ≤ l := by positivity
  have hV8 : 𝔪 ^ 8 ≤ V := by
    have := pow_le_pow_left₀ (by positivity) hl 2
    rw [← pow_mul] at this
    exact this
  have hV1 : 1 ≤ V := (one_le_pow₀ h𝔪1).trans hV8
  have hV0 : 0 < V := by linarith
  obtain ⟨htime, -⟩ := highRatioSteps_time g
  have hs0 : 0 ≤ p.2 := (htime k).1
  have hsT : p.2 ≤ CT * Real.log 𝔪 := (htime k).2.trans hT
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hmarg : comparisonNode_margin E 𝔪 cg m p ν₀ := hgood.2
  obtain ⟨hsome, hc⟩ := hcaps 𝔪 h𝔪c l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  obtain ⟨-, hνp, -, hyb, -, -⟩ := hbranch 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  -- the radius of the step ball
  set P := V ^ A₀ with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hV1 hA0
  set r := 1 / C₁ * V ^ (-(6 * A₀ + 10)) with hr
  set r₀ := 1 / C₀ * V ^ (-A₀) with hr₀
  have hVn : V ^ (-(6 * A₀ + 10)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
  have hVn0 : 0 < V ^ (-(6 * A₀ + 10)) := Real.rpow_pos_of_pos hV0 _
  have hr0 : 0 < r := by positivity
  have hrr₀ : r ≤ r₀ := by
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)) hVn0.le
      (by positivity)
    exact one_div_le_one_div_of_le hC00 (by linarith)
  have hPr : P * V ^ (-(6 * A₀ + 10)) ≤ 1 := by
    rw [hP, ← Real.rpow_add hV0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
  have hrC : C₀ * P * r ≤ 1 / 4 := by
    have h1 : 1 / C₁ ≤ 1 / (4 * C₀) := one_div_le_one_div_of_le (by positivity) hC₁a
    calc C₀ * P * r = C₀ / C₁ * (P * V ^ (-(6 * A₀ + 10))) := by rw [hr]; ring
      _ ≤ C₀ / C₁ * 1 := mul_le_mul_of_nonneg_left hPr (by positivity)
      _ ≤ 1 / 4 := by
        rw [mul_one, div_le_iff₀ hC₁0]
        linarith
  have hr1 : r ≤ 1 := by
    have h1 : 1 / C₁ ≤ 1 := by rw [div_le_one hC₁0]; linarith
    calc r ≤ 1 * 1 := mul_le_mul h1 hVn hVn0.le zero_le_one
      _ = 1 := one_mul 1
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} with hW
  set W₀ : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₀ * V ^ (-A₀)}
    with hW₀
  have hWW : W ⊆ W₀ := fun q hq => lt_of_lt_of_le hq hrr₀
  obtain ⟨hWo, hWc⟩ := hr_W p r
  have hpW : p ∈ W := by
    simp only [hW, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    exact hr0
  have hqp : ∀ q ∈ W, ‖q - p‖ ≤ r := fun q hq => by
    have h1 : ‖q - p‖ ≤ ‖q.1 - p.1‖ + |q.2 - p.2| := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      exact max_le_add_of_nonneg (norm_nonneg _) (abs_nonneg _)
    exact h1.trans hq.le
  -- the field and the entries of `Q` along the continuation step
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0 with hν
  set yf : (Site l → ℝ) × ℝ → ℂ := fun q =>
    comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν) ν₀ q x x with hyf
  set wf : (Site l → ℝ) × ℝ → Site l → ℂ := fun q k' =>
    comparisonNode_fn E γ m.im ρ (fun d => analyticQ d.G d.β) ν₀ q k' x with hwf
  have hyd := hc (fun d => diagonal d.ν) (Set.mem_insert _ _) x x
  have hwd := fun k' => hc (fun d => analyticQ d.G d.β)
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) k' x
  have hyfe : ∀ q, yf q = (clData E γ m.im q (ν q)).ν x := fun q => by
    simp only [hyf, comparisonNode_fn, diagonal_apply_eq]
    rfl
  have hνp' : ν p = ν₀ := hνp
  -- the data at `p`
  set d := clData E γ m.im p ν₀ with hd
  obtain ⟨-, -, -, -, -, -, -, -, -, hνb, hQb⟩ :=
    highRatioSteps_node (E := E) (γ := γ) (by positivity) hY0 hmarg.1
  have hyp : yf p = d.ν x := by rw [hyfe, hνp']
  have hβ : 1 / d.β ≤ V := by
    have hd1 : d.β = m.im ^ 2 * (γ * Real.exp (-p.2)) := rfl
    have he : Real.exp p.2 ≤ 𝔪 ^ 7 := by
      calc Real.exp p.2 ≤ Real.exp (7 * Real.log 𝔪) :=
            Real.exp_le_exp.mpr (hsT.trans (mul_le_mul_of_nonneg_right hCT hlog))
        _ = 𝔪 ^ 7 := by
            rw [show (7 : ℝ) * Real.log 𝔪 = Real.log (𝔪 ^ 7) by rw [Real.log_pow]; norm_num,
              Real.exp_log (by positivity)]
    have hY2 : 1 ≤ m.im ^ 2 := one_le_pow₀ hY1
    rw [hd1, one_div, Real.exp_neg]
    have e : (m.im ^ 2 * (γ * (Real.exp p.2)⁻¹))⁻¹ = 𝔪 * Real.exp p.2 / m.im ^ 2 := by
      simp only [γ]
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    calc 𝔪 * Real.exp p.2 ≤ 𝔪 * 𝔪 ^ 7 := mul_le_mul_of_nonneg_left he h𝔪0.le
      _ = 𝔪 ^ 8 := by ring
      _ ≤ V := hV8
      _ ≤ V * m.im ^ 2 := le_mul_of_one_le_right hV0.le hY2
  have hyp1 : ‖yf p‖ ≤ V := by
    rw [hyp]
    have h := (hνb x).trans hβ
    nlinarith [norm_nonneg (d.ν x)]
  have hyp2 : 7 / 8 ≤ (yf p).im := by
    rw [hyp]
    have h1 : ‖d.ν x - m / (m.im : ℂ)‖ ≤ 1 / 8 :=
      (le_ciSup (f := fun x => ‖d.ν x - m / (m.im : ℂ)‖) (Finite.bddAbove_range _) x).trans
        hmarg.2.1
    have h2 := Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))
    have h3 : (m / (m.im : ℂ)).im = 1 := by
      rw [Complex.div_ofReal_im, div_self hY0.ne']
    rw [Complex.sub_im, h3] at h2
    have := neg_abs_le ((d.ν x).im - 1)
    linarith
  have hwp : ∀ k', ‖wf p k'‖ ≤ 4 := fun k' => by
    have e : wf p k' = analyticQ d.G d.β k' x := by
      simp only [hwf, comparisonNode_fn]
      rw [show (contStep E γ ρ p ν₀).getD 0 = ν₀ from hνp']
    rw [e]
    refine (hQb k' x).trans ?_
    obtain ⟨h1, h2⟩ := hyb x
    obtain ⟨h3, -⟩ := hyb k'
    rw [div_le_iff₀ (by linarith)]
    linarith
  -- mean value bounds on the step ball
  have hmv : ∀ (f : (Site l → ℝ) × ℝ → ℂ), ContDiffOn ℝ 3 f W₀ →
      (∀ q ∈ W₀, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j f q‖ ≤ C₀ * P) →
      ∀ q ∈ W, ‖f q - f p‖ ≤ 1 / 4 := fun f hf hb q hq => by
    have hfW := hf.mono hWW
    have hdiff : ∀ z ∈ W, DifferentiableAt ℝ f z := fun z hz =>
      (hfW.differentiableOn (by norm_num) z hz).differentiableAt (hWo.mem_nhds hz)
    have hbd : ∀ z ∈ W, ‖fderiv ℝ f z‖ ≤ C₀ * P := fun z hz => by
      rw [← norm_iteratedFDeriv_one]
      exact hb z (hWW hz) 1 (by simp)
    calc ‖f q - f p‖ ≤ C₀ * P * ‖q - p‖ := hWc.norm_image_sub_le_of_norm_fderiv_le hdiff hbd hpW hq
      _ ≤ C₀ * P * r := mul_le_mul_of_nonneg_left (hqp q hq) (by positivity)
      _ ≤ 1 / 4 := hrC
  -- the caps of the ratio on the step ball
  set T : ℝ := C₀ * P + V + 5 with hTdef
  set S : ℝ := CT * Real.log 𝔪 + 1 with hS
  have hT1 : 1 ≤ T := by have := mul_pos hC00 (by linarith : (0 : ℝ) < P); linarith
  have hbounds : ∀ q ∈ W, 1 / 2 ≤ (yf q).im ∧ ‖yf q‖ ≤ T ∧ q.2 ≤ S ∧ (∀ k', ‖wf q k'‖ ≤ T) ∧
      ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j yf q‖ ≤ T ∧
        ∀ k', ‖iteratedFDeriv ℝ j (fun q' => wf q' k') q‖ ≤ T := fun q hq => by
    have hy := hmv yf hyd.1 hyd.2 q hq
    have hCP : 0 ≤ C₀ * P := by positivity
    refine ⟨?_, ?_, ?_, fun k' => ?_, fun j hj => ⟨?_, fun k' => ?_⟩⟩
    · have h1 := Complex.abs_im_le_norm (yf q - yf p)
      rw [Complex.sub_im] at h1
      have := neg_abs_le ((yf q).im - (yf p).im)
      linarith
    · have := norm_le_norm_add_norm_sub' (yf q) (yf p)
      linarith
    · have h1 : |q.2 - p.2| < r := by
        have := norm_nonneg (q.1 - p.1)
        have := hq
        simp only [hW, Set.mem_ofPred_eq] at this
        linarith
      have := (abs_lt.mp h1).2
      simp only [hS]
      linarith
    · have hw := hmv (fun q' => wf q' k') (hwd k').1 (hwd k').2 q hq
      have := norm_le_norm_add_norm_sub' (wf q k') (wf p k')
      have := hwp k'
      linarith
    · have := hyd.2 q (hWW hq) j hj
      linarith
    · have := (hwd k').2 q (hWW hq) j hj
      linarith
  obtain ⟨hXcd, hXcb⟩ := hXc l W wf yf B T S bm CB hWo hT1 hbm hCB hB hBlo hBd
    (hyd.1.mono hWW) (fun k' => (hwd k').1.mono hWW) hbounds
  -- the ratio along the continuation step
  set Xc : (Site l → ℝ) × ℝ → ℂ := fun q =>
    ((Real.exp q.2 * (∑ k', ‖wf q k'‖ ^ 2) / (B q.2 * (yf q).im ^ 2) : ℝ) : ℂ) with hXcdef
  set cX : ℝ := 1 / (γ ^ 2 * m.im ^ 3) with hcX
  set Xt : (Site l → ℝ) × ℝ → ℝ := fourthX E γ m.im ν B x with hXt
  set F : (Site l → ℝ) × ℝ → ℂ := fun q => (Xt q : ℂ) with hF
  have hFeq : F = cX • Xc := by
    funext q
    simp only [hF, hXt, Pi.smul_apply, hXcdef, Complex.real_smul]
    rw [fourthX_eq E γ m.im (by positivity) hY0 ν B x q]
    push_cast
    have e1 : ∀ j, analyticQ (branchCl E γ m.im ν q).G (branchCl E γ m.im ν q).β j x =
        wf q j := fun j => rfl
    have e2 : (branchCl E γ m.im ν q).y x = (yf q).im := by
      rw [hyfe]
      rfl
    simp only [e1, e2, hcX]
    push_cast
    ring
  have hcX0 : 0 ≤ cX := by positivity
  have hcXV : cX ≤ V := by
    have e : cX = 𝔪 ^ 2 / m.im ^ 3 := by
      simp only [hcX, γ]
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    calc 𝔪 ^ 2 ≤ 𝔪 ^ 8 := pow_le_pow_right₀ h𝔪1 (by norm_num)
      _ ≤ V := hV8
      _ ≤ V * m.im ^ 3 := le_mul_of_one_le_right hV0.le (one_le_pow₀ hY1)
  have hFd : ContDiffOn ℝ 3 F W := by
    rw [hFeq]
    exact hXcd.const_smul cX
  set Kc : ℝ := Cf * (1 + CB) ^ 3 * Real.exp S / bm * (Fintype.card (Site l) : ℝ) * T ^ 6
    with hKc
  have hFb : ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j F q‖ ≤ cX * Kc :=
    fun q hq j hj => by
    have hj3 : j ≤ 3 := (Finset.mem_Icc.mp hj).2
    have hca : ContDiffAt ℝ j Xc q :=
      (hXcd.contDiffAt (hWo.mem_nhds hq)).of_le (by exact_mod_cast hj3)
    rw [hFeq, iteratedFDeriv_const_smul_apply hca, norm_smul, Real.norm_of_nonneg hcX0]
    exact mul_le_mul_of_nonneg_left (hXcb q hq j hj) hcX0
  -- the size of the caps
  have hcard : (Fintype.card (Site l) : ℝ) = V := hr_card
  have hS3 : Real.exp S ≤ 3 * V := by
    have h1 : Real.exp (CT * Real.log 𝔪) ≤ 𝔪 ^ 7 := by
      calc Real.exp (CT * Real.log 𝔪) ≤ Real.exp (7 * Real.log 𝔪) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCT hlog)
        _ = 𝔪 ^ 7 := by
            rw [show (7 : ℝ) * Real.log 𝔪 = Real.log (𝔪 ^ 7) by rw [Real.log_pow]; norm_num,
              Real.exp_log (by positivity)]
    have h2 : 𝔪 ^ 7 ≤ V := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hV8
    have h3 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    rw [hS, Real.exp_add]
    calc Real.exp (CT * Real.log 𝔪) * Real.exp 1 ≤ V * 3 :=
          mul_le_mul (h1.trans h2) h3 (Real.exp_pos _).le hV0.le
      _ = 3 * V := by ring
  have hTb : T ≤ (C₀ + 6) * (P * V) := by
    have h1 : C₀ * P ≤ C₀ * (P * V) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hV1) hC00.le
    have h2 : V ≤ P * V := le_mul_of_one_le_left hV0.le hP1
    have h3 : (1 : ℝ) ≤ P * V := one_le_mul_of_one_le_of_one_le hP1 hV1
    simp only [hTdef]
    nlinarith
  have hVA : V ^ (6 * A₀ + 10) = P ^ 6 * V ^ 10 := by
    rw [Real.rpow_add hV0, hP, mul_comm 6 A₀, Real.rpow_mul hV0.le]
    norm_cast
  have hQ0 : 0 ≤ (1 + CB) ^ 3 / bm := by positivity
  have hKx : 3 * V * (cX * Kc) ≤ Kx := by
    have hT6 : T ^ 6 ≤ (C₀ + 6) ^ 6 * (P ^ 6 * V ^ 6) := by
      calc T ^ 6 ≤ ((C₀ + 6) * (P * V)) ^ 6 := pow_le_pow_left₀ (by linarith) hTb 6
        _ = (C₀ + 6) ^ 6 * (P ^ 6 * V ^ 6) := by ring
    have hKc' : Kc ≤ Cf * ((1 + CB) ^ 3 / bm) * (3 * V) * V *
        ((C₀ + 6) ^ 6 * (P ^ 6 * V ^ 6)) := by
      simp only [hKc, hcard]
      have e : Cf * (1 + CB) ^ 3 * Real.exp S / bm * V * T ^ 6 =
          Cf * ((1 + CB) ^ 3 / bm) * Real.exp S * V * T ^ 6 := by ring
      rw [e]
      gcongr
    have hKc0 : 0 ≤ Kc := by positivity
    calc 3 * V * (cX * Kc) ≤ 3 * V * (V * (Cf * ((1 + CB) ^ 3 / bm) * (3 * V) * V *
          ((C₀ + 6) ^ 6 * (P ^ 6 * V ^ 6)))) := by gcongr
      _ = 9 * Cf * (C₀ + 6) ^ 6 * ((1 + CB) ^ 3 / bm) * (P ^ 6 * V ^ 10) := by ring
      _ ≤ C₁ * ((1 + CB) ^ 3 / bm) * (P ^ 6 * V ^ 10) := by gcongr
      _ = Kx := by simp only [Kx]; rw [hVA]; ring
  have hKK : cX * Kc ≤ Kx := by
    have h0 : 0 ≤ cX * Kc := by positivity
    have : cX * Kc ≤ 3 * V * (cX * Kc) := le_mul_of_one_le_left h0 (by linarith)
    linarith
  -- real and complex derivatives in `Z` at `p`
  have hXtd : ContDiffOn ℝ 3 Xt W := by
    have h := Complex.reCLM.contDiff.comp_contDiffOn hFd
    refine h.congr fun q _ => ?_
    simp [hF]
  have hsl : ContDiffAt ℝ 3 (fun Z => Xt (Z, p.2)) p.1 := hr_slice hWo hXtd hpW
  have hsl2 : ContDiffAt ℝ 2 (fun Z => Xt (Z, p.2)) p.1 := hsl.of_le (by norm_num)
  have hc1 : ∀ u, fderiv ℝ (fun Z => F (Z, p.2)) p.1 u =
      ((fderiv ℝ (fun Z => Xt (Z, p.2)) p.1 u : ℝ) : ℂ) := fun u => by
    have h := hr_ofReal_iFD hsl2 (i := 1) (by norm_num) (fun _ => u)
    rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at h
    exact h
  have hc2 : ∀ v : Fin 2 → (Site l → ℝ), iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 v =
      ((iteratedFDeriv ℝ 2 (fun Z => Xt (Z, p.2)) p.1 v : ℝ) : ℂ) := fun v =>
    hr_ofReal_iFD hsl2 (i := 2) le_rfl v
  have hlin : ∀ y, hiStep_linProc E 𝔪 cg ρ m g B x k ω y =
      fderiv ℝ (fun Z => Xt (Z, p.2)) p.1 (Pi.single y 1) := fun y => by
    unfold hiStep_linProc
    rw [ite_eq_left hgood]
  have hH : ∀ a b, H a b = iteratedFDeriv ℝ 2 (fun Z => Xt (Z, p.2)) p.1
      ![Pi.single a 1, Pi.single b 1] := fun a b => by
    simp only [H]
    unfold hiStep_quadProc
    rw [ite_eq_left hgood, of_apply]
  have h2mem : (2 : ℕ) ∈ Finset.Icc 1 3 := by decide
  have h3mem : (3 : ℕ) ∈ Finset.Icc 1 3 := by decide
  have hF2 : ‖iteratedFDeriv ℝ 2 F p‖ ≤ Kx := (hFb p hpW 2 h2mem).trans hKK
  -- the cap of the second-order coefficients
  refine ⟨fun a b => ?_, fun hk => ?_⟩
  · have h := hr_quad_le hWo hFd hpW a b
    have h2 := hc2 ![Pi.single a 1, Pi.single b 1]
    rw [h2, Complex.norm_real, Real.norm_eq_abs] at h
    rw [hH a b]
    exact h.trans hF2
  intro ΔZ Δs w hball
  -- one grid step
  set q : (Site l → ℝ) × ℝ := (gridX g γ (k + 1) ω, gridTime g (k + 1)) with hq
  obtain ⟨hv0, hvle, hvsub⟩ := highRatioSteps_stepVar g hγ0 k
  have hΔs0 : 0 ≤ Δs := sub_nonneg.mpr ((highRatioSteps_time g).2 k (k + 1) (Nat.le_succ k))
  have hqW : q ∈ W := by
    simp only [hW, Set.mem_ofPred_eq]
    have e : |q.2 - p.2| = Δs := abs_of_nonneg hΔs0
    rw [e]
    exact hball
  have hroot : rootPath E γ ρ m g ω k = some ν₀ := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hgood.1
    change rootPath E γ ρ m g ω k = some ((rootPath E γ ρ m g ω k).getD 0)
    rw [hv]
    rfl
  have hsucc := rootPath_succ_eq E γ ρ m g ω k ν₀ hroot (hsome q (hWW hqW))
  refine ⟨hsucc, ?_⟩
  have hqp2 : q.2 - p.2 = Δs := rfl
  have hΔs1 : q.2 - p.2 ≤ 1 := by
    rw [hqp2]
    linarith only [norm_nonneg ΔZ, hball, hr1]
  have hv : |g.stepVarN γ k - remVar γ p.2 * (q.2 - p.2)| ≤
      remVar γ p.2 * (q.2 - p.2) ^ 2 / 2 := by
    rw [hqp2, abs_sub_comm, abs_of_nonneg (by linarith only [hvle])]
    exact hvsub
  have ht := branch_step_taylor (X := F) (W := W) (p := p) (q := q) (γ := γ)
    (K := cX * Kc) (v := g.stepVarN γ k) hWo hWc hFd hpW hqW
    (fun r hr => ⟨hFb r hr 2 h2mem, hFb r hr 3 h3mem⟩) hγ0 hΔs0 hΔs1 hv
  have hβ1 : remVar γ p.2 ≤ 1 := by
    simp only [remVar]
    have h1 : γ ≤ 1 := by
      change 1 / 𝔪 ≤ 1
      rw [div_le_one h𝔪0]
      exact h𝔪1
    have h2 : Real.exp (-p.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-p.2)]
  have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ0 (Real.exp_pos _).le
  have hR : 0 ≤ ‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ) := by positivity
  have hK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * (cX * Kc) ≤ Kx := by
    rw [hcard]
    have h0 : 0 ≤ cX * Kc := by positivity
    have : 2 + V * remVar γ p.2 ≤ 3 * V := by nlinarith
    calc (2 + V * remVar γ p.2) * (cX * Kc) ≤ 3 * V * (cX * Kc) :=
          mul_le_mul_of_nonneg_right this h0
      _ ≤ Kx := hKx
  -- the real part of the expansion
  have hZ : ΔZ = fun y => Real.sqrt (g.stepVarN γ k) * drawAt ω k y :=
    gridX_succ_sub g γ k hk ω
  have hd1 : fderiv ℝ (fun Z => Xt (Z, p.2)) p.1 (q.1 - p.1) =
      ∑ y, ΔZ y * hiStep_linProc E 𝔪 cg ρ m g B x k ω y := by
    rw [hr_lin]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hlin]
  have hd2 : iteratedFDeriv ℝ 2 (fun Z => Xt (Z, p.2)) p.1 (fun _ => q.1 - p.1) =
      g.stepVarN γ k * (w ⬝ᵥ (H *ᵥ w)) := by
    change iteratedFDeriv ℝ 2 (fun Z => Xt (Z, p.2)) p.1 (fun _ => ΔZ) = _
    rw [iteratedFDeriv_two_apply, hr_bilin, hZ]
    simp only [dotProduct, mulVec, Finset.mul_sum, hH, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, w]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    have hs : Real.sqrt (g.stepVarN γ k) * Real.sqrt (g.stepVarN γ k) = g.stepVarN γ k :=
      Real.mul_self_sqrt hv0
    linear_combination (drawAt ω k y * drawAt ω k y' *
      (fderiv ℝ (fderiv ℝ fun Z => Xt (Z, p.2)) p.1 (Pi.single y 1)) (Pi.single y' 1)) * hs
  have hd3 : H.trace = ∑ y, iteratedFDeriv ℝ 2 (fun Z => Xt (Z, p.2)) p.1
      (fun _ => Pi.single y 1) := by
    simp only [Matrix.trace, Matrix.diag, hH]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  have hX1 : fourthX E γ m.im (fun _ => (rootPath E γ ρ m g ω (k + 1)).getD 0) B x q = Xt q := by
    rw [hsucc, Option.getD_some]
    exact hr_fourthX_congr rfl
  have hX0 : fourthX E γ m.im (fun _ => ν₀) B x p = Xt p :=
    hr_fourthX_congr hνp'.symm
  have hre : (F q - F p - ((q.2 - p.2 : ℝ) : ℂ) * gen γ F p -
      fderiv ℝ (fun Z => F (Z, p.2)) p.1 (q.1 - p.1) -
      (1 / 2 : ℂ) * (iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => q.1 - p.1) -
        (g.stepVarN γ k : ℂ) * ∑ y, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1
          (fun _ => Pi.single y 1))).re =
      Xt q - Xt p - Δs * (gen γ F p).re -
        (∑ y, ΔZ y * hiStep_linProc E 𝔪 cg ρ m g B x k ω y) -
        g.stepVarN γ k / 2 * (w ⬝ᵥ (H *ᵥ w) - H.trace) := by
    rw [hc1, hc2]
    simp only [hc2]
    rw [hd1, hd2, hd3]
    simp only [hF, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum, Complex.im_sum, Complex.ofReal_im,
      Finset.sum_const_zero, mul_zero]
    norm_num
    ring
  rw [hX1, hX0]
  calc _ = |(F q - F p - ((q.2 - p.2 : ℝ) : ℂ) * gen γ F p -
        fderiv ℝ (fun Z => F (Z, p.2)) p.1 (q.1 - p.1) -
        (1 / 2 : ℂ) * (iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => q.1 - p.1) -
          (g.stepVarN γ k : ℂ) * ∑ y, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1
            (fun _ => Pi.single y 1))).re| := by rw [hre]
    _ ≤ _ := Complex.abs_re_le_norm _
    _ ≤ _ := ht
    _ ≤ _ := mul_le_mul_of_nonneg_right hK hR

/-- Real powers of the corner profile: for `0 < p ≤ 1`,
`min(e^{αt}, e^{−βt})^p ≤ min(e^{pαt}, e^{−pβt})`. -/
private theorem hr_min_rpow {α β t p : ℝ} (hp : 0 ≤ p) :
    min (Real.exp (α * t)) (Real.exp (-(β * t))) ^ p ≤
      min (Real.exp (p * α * t)) (Real.exp (-(p * β * t))) := by
  have h0 : 0 ≤ min (Real.exp (α * t)) (Real.exp (-(β * t))) :=
    le_min (Real.exp_pos _).le (Real.exp_pos _).le
  refine le_min ?_ ?_
  · calc _ ≤ Real.exp (α * t) ^ p := Real.rpow_le_rpow h0 (min_le_left _ _) hp
      _ = Real.exp (p * α * t) := by rw [← Real.exp_mul]; ring_nf
  · calc _ ≤ Real.exp (-(β * t)) ^ p := Real.rpow_le_rpow h0 (min_le_right _ _) hp
      _ = Real.exp (-(p * β * t)) := by rw [← Real.exp_mul]; ring_nf

/-- A left Riemann sum of `f^p`, `0 < p ≤ 1`, for `0 ≤ f ≤ c₁ + c₂min(e^{α(s−c)}, e^{−β(s−c)})`
along a nondecreasing sequence with steps at most `1`:
`∑_{j<k}Δs_j f_j^p ≤ (s_k − s_0)c₁^p + c₂^p e^{pβ}(1/(pα) + 1/(pβ))`. -/
theorem highRatioSteps_rsPow {s : ℕ → ℝ} (hs : Monotone s) (hM : ∀ j, s (j + 1) - s j ≤ 1)
    {α β c c₁ c₂ p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hp : 0 < p)
    (hp1 : p ≤ 1) (f : ℕ → ℝ) (hf0 : ∀ j, 0 ≤ f j)
    (hf : ∀ j, f j ≤ c₁ + c₂ * min (Real.exp (α * (s j - c))) (Real.exp (-(β * (s j - c)))))
    (k : ℕ) :
    ∑ j ∈ Finset.range k, (s (j + 1) - s j) * f j ^ p ≤
      (s k - s 0) * c₁ ^ p + c₂ ^ p * (Real.exp (p * β) * (1 / (p * α) + 1 / (p * β))) := by
  have hΔ : ∀ j, 0 ≤ s (j + 1) - s j := fun j => sub_nonneg.mpr (hs (Nat.le_succ j))
  have hmin0 : ∀ j, 0 ≤ min (Real.exp (α * (s j - c))) (Real.exp (-(β * (s j - c)))) :=
    fun j => le_min (Real.exp_pos _).le (Real.exp_pos _).le
  have hterm : ∀ j, f j ^ p ≤ c₁ ^ p + c₂ ^ p *
      min (Real.exp (p * α * (s j - c))) (Real.exp (-(p * β * (s j - c)))) := fun j => by
    have h1 : f j ^ p ≤ (c₁ + c₂ * min (Real.exp (α * (s j - c)))
        (Real.exp (-(β * (s j - c))))) ^ p := Real.rpow_le_rpow (hf0 j) (hf j) hp.le
    have h2 := Real.rpow_add_le_add_rpow hc₁ (mul_nonneg hc₂ (hmin0 j)) hp.le hp1
    rw [Real.mul_rpow hc₂ (hmin0 j)] at h2
    have h3 := hr_min_rpow (α := α) (β := β) (t := s j - c) hp.le
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hc₂ p)
    linarith
  have hrs := highRatioSteps_rs hs (M := 1) (a := p * α) (b := p * β) (c := c)
    (by positivity) (by positivity) hM k
  calc ∑ j ∈ Finset.range k, (s (j + 1) - s j) * f j ^ p
      ≤ ∑ j ∈ Finset.range k, ((s (j + 1) - s j) * c₁ ^ p + c₂ ^ p * ((s (j + 1) - s j) *
          min (Real.exp (p * α * (s j - c))) (Real.exp (-(p * β * (s j - c)))))) :=
        Finset.sum_le_sum fun j _ => by
          have := mul_le_mul_of_nonneg_left (hterm j) (hΔ j)
          linarith
    _ = (s k - s 0) * c₁ ^ p + c₂ ^ p * ∑ j ∈ Finset.range k, (s (j + 1) - s j) *
          min (Real.exp (p * α * (s j - c))) (Real.exp (-(p * β * (s j - c)))) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_sub (fun j => s j),
          ← Finset.mul_sum]
    _ ≤ (s k - s 0) * c₁ ^ p + c₂ ^ p * (Real.exp (p * β * 1) *
          (1 / (p * α) + 1 / (p * β))) := by
        gcongr
    _ = _ := by rw [mul_one]

/-- The real derivative commutes with the embedding `ℝ → ℂ`:
`D(ι ∘ f)(z) = ι ∘ Df(z)` for every `f`. -/
theorem highRatioSteps_ofReal_fderiv {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : F' → ℝ) (z : F') :
    fderiv ℝ (fun u => (f u : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ f z) := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  · have hg : ¬ DifferentiableAt ℝ (fun u => (f u : ℂ)) z := fun hg => by
      have h := (Complex.reCLM.differentiableAt).comp z hg
      have e : (⇑Complex.reCLM ∘ fun u => ((f u : ℝ) : ℂ)) = f := by
        funext u
        simp
      exact hf (e ▸ h)
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hg,
      ContinuousLinearMap.comp_zero]

/-! ### Thresholds in `𝔪` -/

/-- `C(log 𝔪)^a/𝔪^b ≤ D` for large `𝔪` (`b > 0`). -/
theorem highRatioSteps_logPow (C a b D : ℝ) (hb : 0 < b) (hD : 0 < D) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, C * (Real.log 𝔪 ^ a / 𝔪 ^ b) ≤ D := by
  have h := ((isLittleO_log_rpow_rpow_atTop a hb).tendsto_div_nhds_zero).const_mul C
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds hD)).mono fun _ h => h.le

/-- `C(log 𝔪)^{−a} ≤ D` for large `𝔪` (`a > 0`). -/
theorem highRatioSteps_logNeg (C a D : ℝ) (ha : 0 < a) (hD : 0 < D) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, C * Real.log 𝔪 ^ (-a) ≤ D := by
  have h := ((tendsto_rpow_neg_atTop ha).comp Real.tendsto_log_atTop).const_mul C
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds hD)).mono fun _ h => h.le

/-- `C(1 + log log 𝔪)(log 𝔪)^{−a} ≤ D` for large `𝔪` (`a > 0`). -/
theorem highRatioSteps_logLog (C a D : ℝ) (ha : 0 < a) (hD : 0 < D) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop,
      C * ((1 + Real.log (Real.log 𝔪)) * Real.log 𝔪 ^ (-a)) ≤ D := by
  have h1 : Filter.Tendsto (fun u : ℝ => (1 + Real.log u) * u ^ (-a)) Filter.atTop (nhds 0) := by
    have hA := tendsto_rpow_neg_atTop ha
    have hB := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
    have hC := hA.add hB
    rw [add_zero] at hC
    refine hC.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.rpow_neg hu.le, add_mul, one_mul, div_eq_mul_inv]
  have h := (h1.comp Real.tendsto_log_atTop).const_mul C
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds hD)).mono fun _ h => h.le

/-- `min(e^{10t}, e^{−3t/5}) ≤ 1`. -/
theorem highRatioSteps_minExp (t : ℝ) :
    min (Real.exp (10 * t)) (Real.exp (-(3 / 5 * t))) ≤ 1 := by
  rcases le_total t 0 with h | h
  · exact (min_le_left _ _).trans (Real.exp_le_one_iff.2 (by linarith))
  · exact (min_le_right _ _).trans (Real.exp_le_one_iff.2 (by linarith))

end Anderson2D.Evol
