module

public import Anderson2D.Profiles.Retained

/-!
# The summation of the stage widths, §45.3

The assembly of the pad bound, the reverse bound and the halving step into the small terminal
energy, over an abstract stage family, §45.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

section Stages

variable {In : ℝ → ℝ → Type*}

/-! ### Finite compositions of grid statements -/

/-- Finitely many statements of the form `∃ n₀, ∀ n_cp ≥ n₀, ∃ h₀ > 0, ∀ stage grid at h₀, P`
hold together at one copy count and one mesh bound: take the largest `n₀` and the smallest `h₀`,
a stage grid at the smallest being a stage grid at every larger bound. -/
private theorem stage_forall {T : ℝ} {m : ℕ} {P : ℕ → ℕ → (ng : ℕ) → GridNodes ng → Prop}
    (h : ∀ i < m, ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ T → P i ncp ng gr) :
    ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ T → ∀ i < m, P i ncp ng gr := by
  induction m with
  | zero => exact ⟨0, fun ncp _ => ⟨1, one_pos, fun ng gr _ i hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  | succ m ih =>
    obtain ⟨n₁, h₁⟩ := ih fun i hi => h i (by omega)
    obtain ⟨n₂, h₂⟩ := h m (by omega)
    refine ⟨max n₁ n₂, fun ncp hncp => ?_⟩
    obtain ⟨e₁, he₁, hP₁⟩ := h₁ ncp (le_trans (le_max_left _ _) hncp)
    obtain ⟨e₂, he₂, hP₂⟩ := h₂ ncp (le_trans (le_max_right _ _) hncp)
    refine ⟨min e₁ e₂, lt_min he₁ he₂, fun ng gr hgr i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact hP₁ ng gr (stageGrid_mono hgr (min_le_left _ _)) i hi
    · exact hP₂ ng gr (stageGrid_mono hgr (min_le_right _ _))

/-- Every stage time `min(T, 16 i)` of (45.11) is a node of a stage grid. -/
private theorem stage_node {ng : ℕ} {gr : GridNodes ng} {h₀ T : ℝ} (h : StageGrid gr h₀ T)
    (i : ℕ) : ∃ j ≤ ng, clockTime gr j = min T (16 * (i : ℝ)) := by
  by_cases hi : 16 * (i : ℝ) ≤ T
  · rw [min_eq_right hi]
    exact h.2 i hi
  · rw [min_eq_left (not_le.1 hi).le]
    exact ⟨ng, le_rfl, h.1.2⟩

/-! ### The arithmetic of the accumulated excess -/

/-- The error terms of (45.31): `2 r_J + 𝓑⁻¹⁰ + 𝓑⁻¹ ≤ 8 𝓑⁻¹ L^{2J}` for
`r_J ≤ L^J (𝓑⁻¹⁰ + 𝓑⁻¹) + 𝓑⁻¹ Σ_{i<J} L^i`, with `L ≥ 2` and `0 < 𝓑⁻¹ ≤ 1`. -/
private theorem stage_arith {L β r : ℝ} {J : ℕ} (hL : 2 ≤ L) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hr : r ≤ L ^ J * (β ^ 10 + β) + β * ∑ i ∈ Finset.range J, L ^ i) :
    2 * r + β ^ 10 + β ≤ 8 * β * (L ^ J * L ^ J) := by
  have hL1 : 1 ≤ L := by linarith
  have hLJ : 1 ≤ L ^ J := one_le_pow₀ hL1
  have hβ10 : β ^ 10 ≤ β := pow_le_of_le_one hβ0.le hβ1 (by norm_num)
  have hS : ∑ i ∈ Finset.range J, L ^ i ≤ J * L ^ J := by
    calc ∑ i ∈ Finset.range J, L ^ i ≤ ∑ i ∈ Finset.range J, L ^ J :=
          Finset.sum_le_sum fun i hi => pow_le_pow_right₀ hL1 (Finset.mem_range.1 hi).le
      _ = J * L ^ J := by simp
  have hJ : (J : ℝ) + 1 ≤ L ^ J := by
    have h1 : (J : ℝ) + 1 ≤ 2 ^ J := by exact_mod_cast Nat.lt_two_pow_self
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hL J)
  have h1 : r ≤ L ^ J * (2 * β) + β * (J * L ^ J) := by
    refine hr.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hS hβ0.le))
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : 2 * r + β ^ 10 + β ≤ β * (L ^ J * (4 + 2 * J) + 2) := by nlinarith
  have h3 : β * (L ^ J * (4 + 2 * J) + 2) ≤ β * (L ^ J * (6 + 2 * J)) := by
    apply mul_le_mul_of_nonneg_left _ hβ0.le
    nlinarith
  have h4 : β * (L ^ J * (6 + 2 * J)) ≤ β * (L ^ J * (8 * L ^ J)) := by
    apply mul_le_mul_of_nonneg_left _ hβ0.le
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  calc 2 * r + β ^ 10 + β ≤ β * (L ^ J * (8 * L ^ J)) := h2.trans (h3.trans h4)
    _ = 8 * β * (L ^ J * L ^ J) := by ring

/-! ### The eventual statements in `K` and in `M` -/

/-- Row I-d of §45.3: for all large `K`, any stage count `J` with all heights `H_j`, `j < J`,
at least `H_fin` has `8 𝓑⁻¹ K^{20J} ≤ 3ε₀/4`, because `J ≤ A₁(1 + log K)` and
`A(1 + log K)² ≤ (log K)⁴` for the constants `A₁`, `A` below. -/
private theorem stage_error_eventually {Cpad Hfin ε₀ : ℝ} (hCpad : 0 < Cpad) (hHfin : 0 < Hfin)
    (hε₀ : 0 < ε₀) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ J : ℕ, (∀ j < J, Hfin ≤ 2 * Cpad * K / 2 ^ j) →
      8 * (boxScale K)⁻¹ * ((K ^ 10) ^ J * (K ^ 10) ^ J) ≤ 3 * ε₀ / 4 := by
  set A₁ : ℝ := 1 + (1 + |Real.log (2 * Cpad / Hfin)|) / Real.log 2 with hA₁
  set c : ℝ := 3 * ε₀ / 32 with hc
  set A : ℝ := 20 * A₁ + |Real.log c| with hA
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA₁0 : 0 < A₁ := by positivity
  have hc0 : 0 < c := by positivity
  filter_upwards [accumulated_excess_eventually A, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with K hKA hK2 hKl
  have hK0 : 0 < K := by linarith
  refine ⟨hK2, fun J hJ => ?_⟩
  -- the number of stages is `O(1 + log K)`
  have hJA : (J : ℝ) ≤ A₁ * (1 + Real.log K) := by
    rcases Nat.eq_zero_or_pos J with h0 | hpos
    · rw [h0, Nat.cast_zero]
      exact mul_nonneg hA₁0.le (by linarith)
    · have h := hJ (J - 1) (by omega)
      rw [le_div_iff₀ (by positivity)] at h
      have h' : (2 : ℝ) ^ (J - 1) ≤ 2 * Cpad / Hfin * K := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hHfin, mul_comm]
        exact h
      have hlog := Real.log_le_log (by positivity) h'
      rw [Real.log_pow, Real.log_mul (by positivity) hK0.ne', Nat.cast_sub (by omega : 1 ≤ J),
        Nat.cast_one] at hlog
      have hm := le_abs_self (Real.log (2 * Cpad / Hfin))
      have h4 : (J : ℝ) - 1 ≤ (Real.log K + |Real.log (2 * Cpad / Hfin)|) / Real.log 2 := by
        rw [le_div_iff₀ hl2]
        linarith
      have h5 : (Real.log K + |Real.log (2 * Cpad / Hfin)|) / Real.log 2 ≤
          (1 + |Real.log (2 * Cpad / Hfin)|) / Real.log 2 * (1 + Real.log K) := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hl2.le
        nlinarith [mul_nonneg (abs_nonneg (Real.log (2 * Cpad / Hfin))) (zero_le_one.trans hKl)]
      have h6 : A₁ * (1 + Real.log K) = 1 + Real.log K +
          (1 + |Real.log (2 * Cpad / Hfin)|) / Real.log 2 * (1 + Real.log K) := by
        rw [hA₁]
        ring
      linarith
  -- the exponent
  have hexp : 20 * (J : ℝ) * Real.log K + |Real.log c| ≤ Real.log K ^ 4 := by
    have h1 : 20 * (J : ℝ) * Real.log K ≤ 20 * A₁ * (1 + Real.log K) ^ 2 := by
      have : (J : ℝ) * Real.log K ≤ A₁ * (1 + Real.log K) * (1 + Real.log K) :=
        mul_le_mul hJA (by linarith) (by linarith) (by positivity)
      nlinarith
    have h2 : |Real.log c| ≤ |Real.log c| * (1 + Real.log K) ^ 2 := by
      have : 1 ≤ (1 + Real.log K) ^ 2 := by nlinarith
      nlinarith [abs_nonneg (Real.log c)]
    have h3 : A * (1 + Real.log K) ^ 2 = 20 * A₁ * (1 + Real.log K) ^ 2 +
        |Real.log c| * (1 + Real.log K) ^ 2 := by
      rw [hA]
      ring
    linarith
  have hKpow : (K ^ 10) ^ J * (K ^ 10) ^ J = Real.exp (((20 * J : ℕ) : ℝ) * Real.log K) := by
    rw [Real.exp_natCast_mul, Real.exp_log hK0, ← pow_add, ← pow_mul]
    congr 1
    ring
  have hB : (boxScale K)⁻¹ = Real.exp (-(Real.log K ^ 4)) := by
    rw [boxScale, Real.exp_neg]
  have hy : ((20 * J : ℕ) : ℝ) * Real.log K - Real.log K ^ 4 ≤ Real.log c := by
    push_cast
    have := neg_abs_le (Real.log c)
    linarith
  calc 8 * (boxScale K)⁻¹ * ((K ^ 10) ^ J * (K ^ 10) ^ J)
      = 8 * Real.exp (((20 * J : ℕ) : ℝ) * Real.log K - Real.log K ^ 4) := by
        rw [hKpow, hB, Real.exp_sub, Real.exp_neg]
        field_simp
    _ ≤ 8 * Real.exp (Real.log c) := by gcongr
    _ = 3 * ε₀ / 4 := by
        rw [Real.exp_log hc0, hc]
        ring

/-- `K₀ ≤ c_κ M / log M` for all large `M`. -/
private theorem stage_scale_eventually {cK : ℝ} (hcK : 0 < cK) (K₀ : ℝ) :
    ∀ᶠ M : ℝ in atTop, K₀ ≤ cK * M / Real.log M := by
  have hm : 0 < max K₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h := Real.isLittleO_log_id_atTop.bound (c := cK / max K₀ 1) (by positivity)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with M hM hM1
  have hl : 0 < Real.log M := Real.log_pos hM1
  rw [le_div_iff₀ hl]
  have h1 : Real.log M ≤ cK / max K₀ 1 * M := by
    have := (Real.le_norm_self (Real.log M)).trans hM
    simpa [abs_of_pos (zero_lt_one.trans hM1)] using this
  calc K₀ * Real.log M ≤ max K₀ 1 * Real.log M :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hl.le
    _ ≤ max K₀ 1 * (cK / max K₀ 1 * M) := mul_le_mul_of_nonneg_left h1 hm.le
    _ = cK * M := by field_simp

/-! ### The assembly at one input -/

/-- The assembly of §45.3 at one input: from the pad bound, the reverse bound, the halving step
at every `a ≥ n_in` and `H ∈ [H_fin, 2C_pad K]`, the mean bound `⟨A⟩ ≤ H + ⟨(A − H)_+⟩`, the
total width `C_sum K` of the stages `j < J` and the smallness of the accumulated excess, the
terminal energy `f̄(C_T K)` is at most `ε₀` at one copy count and one stage grid. -/
private theorem stage_core (Y : ℕ → (ng : ℕ) → GridNodes ng → StageObs)
    {K CT Cpad Cw U Hfin Csum ε₀ : ℝ} (hK : 2 ≤ K) (hHfin : 0 < Hfin) (hHε : 8 * Hfin ≤ ε₀)
    (hCpad : 0 < Cpad) (hCT0 : 0 ≤ CT)
    (hCT : Csum + 5 ≤ CT * (1 / (3 * Real.log 2) - 1 / 16))
    (hsum : ∀ J : ℕ, (∀ j < J, Hfin ≤ 2 * Cpad * K / 2 ^ j) →
      (∑ j ∈ Finset.range J, (stageWidth Cw U K (2 * Cpad * K / 2 ^ j) : ℝ)) ≤ Csum * K)
    (herr : ∀ J : ℕ, (∀ j < J, Hfin ≤ 2 * Cpad * K / 2 ^ j) →
      8 * (boxScale K)⁻¹ * ((K ^ 10) ^ J * (K ^ 10) ^ J) ≤ 3 * ε₀ / 4)
    (hpad : ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ (CT * K) →
      ∀ k : ℕ, startIndex K ≤ k → k ≤ topIndex (CT * K) →
      ∀ j ≤ ng, (Y ncp ng gr).excess k (clockTime gr j) (2 * Cpad * K) ≤
        (boxScale K)⁻¹ ^ 10 + η)
    (hrev : ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ (CT * K) →
      (Y ncp ng gr).fbar (CT * K) - (boxScale K)⁻¹ ^ 10 - η ≤
        2 * (Y ncp ng gr).meanA (topIndex (CT * K)) (CT * K))
    (hhalf : ∀ a : ℕ, startIndex K ≤ a → ∀ H ∈ Set.Icc Hfin (2 * Cpad * K),
      ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ (CT * K) →
      stageExcess (Y ncp ng gr).excess (topIndex (CT * K)) (CT * K)
          (a + stageWidth Cw U K H) (H / 2) ≤
        K ^ 10 * stageExcess (Y ncp ng gr).excess (topIndex (CT * K)) (CT * K) a H +
          (boxScale K)⁻¹)
    (hmono : ∀ ncp ng (gr : GridNodes ng) k s H, 0 ≤ H →
      (Y ncp ng gr).meanA k s ≤ H + (Y ncp ng gr).excess k s H) :
    ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ (CT * K) →
      (Y ncp ng gr).fbar (CT * K) ≤ ε₀ := by
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hβ0 : 0 < (boxScale K)⁻¹ := inv_pos.2 (Real.exp_pos _)
  have hβ1 : (boxScale K)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity))
  -- the heights `H_j = 2 C_pad K / 2^j` and the least `J` with `H_J < H_fin`
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, ∀ j, H j = 2 * Cpad * K / 2 ^ j := ⟨_, fun _ => rfl⟩
  have hex : ∃ J : ℕ, H J < Hfin := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * Cpad * K / Hfin) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    rw [hH, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hHfin] at hn
    linarith
  classical
  obtain ⟨J, hJlt, hJmin⟩ : ∃ J : ℕ, H J < Hfin ∧ ∀ j < J, Hfin ≤ H j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_lt.1 (Nat.find_min hex hj)⟩
  have hJmin' : ∀ j < J, Hfin ≤ 2 * Cpad * K / 2 ^ j := fun j hj => (hH j) ▸ hJmin j hj
  -- the start indices `a_j = n_in + Σ_{i<j} width_i`
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ,
      ∀ j, a j = startIndex K + ∑ i ∈ Finset.range j, stageWidth Cw U K (H i) :=
    ⟨_, fun _ => rfl⟩
  have ha0 : a 0 = startIndex K := by rw [ha]; simp
  have haS : ∀ j, a (j + 1) = a j + stageWidth Cw U K (H j) := by
    intro j
    rw [ha, ha, Finset.sum_range_succ]
    ring
  have hamin : ∀ j, startIndex K ≤ a j := fun j => by rw [ha]; omega
  have hHs : ∀ j, H (j + 1) = H j / 2 := by
    intro j
    rw [hH, hH, pow_succ]
    field_simp
  have hH0 : H 0 = 2 * Cpad * K := by rw [hH]; simp
  have hHnn : ∀ j, 0 ≤ H j := fun j => by rw [hH]; positivity
  have hHmem : ∀ j < J, H j ∈ Set.Icc Hfin (2 * Cpad * K) := by
    intro j hj
    refine ⟨hJmin j hj, ?_⟩
    rw [hH]
    exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  -- the final stage still reaches `n_top` at time `T`
  have hreach : (a J : ℝ) + CT * K / 16 ≤ topIndex (CT * K) := by
    have h1 := startIndex_add_le_topIndex hK1 hCT
    have h2 := hsum J hJmin'
    have h3 : (a J : ℝ) ≤ startIndex K + Csum * K := by
      rw [ha]
      push_cast
      simp only [hH]
      linarith
    linarith
  have hJtop : a J ≤ topIndex (CT * K) := by
    have : (a J : ℝ) ≤ topIndex (CT * K) := by
      have : 0 ≤ CT * K / 16 := by positivity
      linarith
    exact_mod_cast this
  -- the finitely many grid statements at one copy count
  obtain ⟨n₁, h₁⟩ := hpad _ hβ0
  obtain ⟨n₂, h₂⟩ := hrev _ hβ0
  obtain ⟨n₃, h₃⟩ := stage_forall (T := CT * K) (m := J)
    (P := fun j ncp ng gr =>
      stageExcess (Y ncp ng gr).excess (topIndex (CT * K)) (CT * K)
          (a j + stageWidth Cw U K (H j)) (H j / 2) ≤
        K ^ 10 * stageExcess (Y ncp ng gr).excess (topIndex (CT * K)) (CT * K) (a j) (H j) +
          (boxScale K)⁻¹)
    fun j hj => hhalf (a j) (hamin j) (H j) (hHmem j hj)
  refine ⟨max n₁ (max n₂ n₃), fun ncp hncp => ?_⟩
  obtain ⟨e₁, he₁, hP⟩ := h₁ ncp ((le_max_left _ _).trans hncp)
  obtain ⟨e₂, he₂, hR⟩ := h₂ ncp (((le_max_left _ _).trans (le_max_right _ _)).trans hncp)
  obtain ⟨e₃, he₃, hS⟩ := h₃ ncp (((le_max_right _ _).trans (le_max_right _ _)).trans hncp)
  refine ⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃), fun ng gr hgr => ?_⟩
  have hPd := hP ng gr (stageGrid_mono hgr (min_le_left _ _))
  have hRv := hR ng gr (stageGrid_mono hgr ((min_le_right _ _).trans (min_le_left _ _)))
  have hSt := hS ng gr (stageGrid_mono hgr ((min_le_right _ _).trans (min_le_right _ _)))
  -- the accumulated excess `r_j = ℛ(a_j, H_j)`
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, ∀ j, r j =
      stageExcess (Y ncp ng gr).excess (topIndex (CT * K)) (CT * K) (a j) (H j) :=
    ⟨_, fun _ => rfl⟩
  have hr0 : r 0 ≤ (boxScale K)⁻¹ ^ 10 + (boxScale K)⁻¹ := by
    rw [hr, ha0, hH0]
    apply stageExcess_le (by positivity)
    intro k hk1 hk2
    obtain ⟨j, hj, hjt⟩ := stage_node hgr (k - startIndex K)
    rw [← hjt]
    exact hPd k hk1 hk2 j hj
  have hrstep : ∀ j < J, r (j + 1) ≤ K ^ 10 * r j + (boxScale K)⁻¹ := by
    intro j hj
    rw [hr, hr, haS, hHs]
    exact hSt j hj
  have hrJ := excess_recursion (L := K ^ 10) (b := (boxScale K)⁻¹)
    (e := (boxScale K)⁻¹ ^ 10 + (boxScale K)⁻¹) (by positivity) r J hr0 hrstep
  -- the last term of `ℛ(a_J, H_J)` is the excess at `k = n_top`, `s = T`
  have hterm : (Y ncp ng gr).excess (topIndex (CT * K)) (CT * K) (H J) ≤ r J := by
    have h1 := le_stageExcess (Exc := (Y ncp ng gr).excess) (ntop := topIndex (CT * K))
      (T := CT * K) (a := a J) (k := topIndex (CT * K)) (H := H J) hJtop le_rfl
    have h2 : CT * K ≤ 16 * ((topIndex (CT * K) - a J : ℕ) : ℝ) := by
      rw [Nat.cast_sub hJtop]
      linarith
    rw [min_eq_left h2] at h1
    rw [hr]
    exact h1
  have hm := hmono ncp ng gr (topIndex (CT * K)) (CT * K) (H J) (hHnn J)
  have hAr := stage_arith (L := K ^ 10) (β := (boxScale K)⁻¹) (r := r J) (J := J)
    (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK 10]) hβ0 hβ1 hrJ
  have hE := herr J hJmin'
  linarith

/-- The assembly of §45.3 over a stage family. -/
theorem small_of_halving (X : StageFamily In) (Kof : (M CN : ℝ) → In M CN → ℝ)
    (Adm : (M CN : ℝ) → In M CN → Prop) (Bud : (M CT CN : ℝ) → In M CN → Prop)
    {cK CK Cpad : ℝ} (hcK : 0 < cK) (hCK : 0 < CK) (hCpad : 0 < Cpad)
    (hband : ScaleBand Kof Adm cK CK)
    (hmono : ∀ CT CN : ℝ, ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ x : In M CN, Adm M CN x →
      ∀ ncp ng (gr : GridNodes ng) k s H, 0 ≤ H →
        (X M CT CN x ncp ng gr).meanA k s ≤ H + (X M CT CN x ncp ng gr).excess k s H)
    (hpad : PadBound X Kof Adm Bud Cpad) (hrev : ReverseBound X Kof Adm Bud)
    (hhalf : ∀ Hfin : ℝ, 0 < Hfin → ∃ Cw U : ℝ, 0 < Cw ∧ 0 < U ∧
      HalvingStep X Kof Adm Bud Cpad Hfin Cw U) :
    ∀ ε₀ : ℝ, 0 < ε₀ → SmallTerminal X Kof Adm Bud ε₀ := by
  intro ε₀ hε₀
  have hHfin : 0 < ε₀ / 8 := by positivity
  obtain ⟨Cw, U, hCw, hU, hhalf'⟩ := hhalf (ε₀ / 8) hHfin
  obtain ⟨Csum, hCsum, hsumEv⟩ := stageWidth_sum_le hCpad hCw hU hHfin
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmult : 0 < 1 / (3 * Real.log 2) - 1 / 16 := by
    have h := Real.log_two_lt_d9
    have : 1 / 16 < 1 / (3 * Real.log 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by norm_num at h ⊢; linarith)
    linarith
  obtain ⟨CT, hCT3, hCTR⟩ : ∃ CT : ℝ, 3 ≤ CT ∧
      Csum + 5 ≤ CT * (1 / (3 * Real.log 2) - 1 / 16) :=
    ⟨max 3 ((Csum + 5) / (1 / (3 * Real.log 2) - 1 / 16)), le_max_left _ _,
      (div_le_iff₀ hmult).1 (le_max_right _ _)⟩
  refine ⟨CT, by linarith, 100 * (4 + CT), le_rfl, by linarith, fun CN hCN => ?_⟩
  obtain ⟨Mb, hMb⟩ := hband
  obtain ⟨Mm, hMm⟩ := hmono CT CN
  obtain ⟨Mp, hMp⟩ := hpad CT CN (by linarith) hCN
  obtain ⟨Mr, hMr⟩ := hrev CT CN hCT3 hCN
  obtain ⟨Mh, hMh⟩ := hhalf' CT CN (by linarith) hCN
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hsumEv.and (stage_error_eventually hCpad hHfin hε₀))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (stage_scale_eventually hcK K₀)
  refine ⟨max (max (max Mb Mm) (max Mp Mr)) (max Mh M₁), fun M hM x hadm hbud => ?_⟩
  have hMb' : Mb ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hM)
  have hMm' : Mm ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hM)
  have hMp' : Mp ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hM)
  have hMr' : Mr ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hM)
  have hMh' : Mh ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM)
  have hM₁' : M₁ ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM)
  have hK : K₀ ≤ Kof M CN x := le_trans (hM₁ M hM₁') (hMb M hMb' CN x hadm).1
  obtain ⟨hsum, h2K, herr⟩ := hK₀ _ hK
  exact stage_core (X M CT CN x) h2K hHfin (le_of_eq (by ring)) hCpad (by linarith) hCTR hsum herr
    (fun η hη => hMp M hMp' x hadm hbud η hη) (fun η hη => hMr M hMr' x hadm hbud η hη)
    (fun a ha H hH => hMh M hMh' x hadm hbud a ha H hH) (hMm M hMm' x hadm)

end Stages

end Anderson2D.Variation
