module

public import Anderson2D.Profiles.KernelShift
public import Anderson2D.Profiles.StageAssembly
public import Anderson2D.Profiles.SpatialLower
public import Anderson2D.Profiles.ClipWeak
public import Anderson2D.Profiles.ApertureActive
public import Anderson2D.Profiles.ThresholdBound
public import Anderson2D.Profiles.PadBound
public import Anderson2D.Profiles.ReverseBound

/-!
# The moving centroid

The sums (45.21) [eq:FL12] and the centroid bounds (45.20) [eq:FL11]–(45.22) [eq:FL13] of
§45.2.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The weights `ω_b` -/

/-- `Ψ(x + 1) − Ψ(x) ≤ e^β ψ(x)`. -/
private theorem mc_cdf_step {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    moveCdf β (x + 1) - moveCdf β x ≤ Real.exp β * movePsi β x := by
  have hb2 : 0 ≤ β / 2 := by positivity
  unfold moveCdf movePsi
  by_cases h1 : x + 1 ≤ 0
  · have h0 : x ≤ 0 := by linarith
    rw [if_pos h1, if_pos h0, abs_of_nonpos h0]
    have e1 : Real.exp (β * (x + 1)) = Real.exp (β * x) * Real.exp β := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(β * -x)) = Real.exp (β * x) := by ring_nf
    rw [e1, e2]
    have hp := Real.exp_pos (β * x)
    have hexp1 : Real.exp β - 1 ≤ β * Real.exp β := by
      have h := Real.add_one_le_exp (-β)
      have h2 : Real.exp (-β) * Real.exp β = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos β]
    have := mul_le_mul_of_nonneg_left hexp1 hp.le
    nlinarith
  · by_cases h0 : x ≤ 0
    · rw [if_neg h1, if_pos h0, abs_of_nonpos h0]
      have a1 : 1 - Real.exp (-(β * (x + 1))) ≤ β * (x + 1) := by
        linarith [Real.add_one_le_exp (-(β * (x + 1)))]
      have a2 : 1 - Real.exp (β * x) ≤ β * (-x) := by
        linarith [Real.add_one_le_exp (β * x)]
      have a3 : 1 ≤ Real.exp β * Real.exp (-(β * -x)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have a4 := mul_le_mul_of_nonneg_left a3 hb2
      nlinarith
    · push_neg at h0 h1
      rw [if_neg (by linarith : ¬ x + 1 ≤ 0), if_neg (not_le.mpr h0), abs_of_pos h0]
      have e1 : Real.exp (-(β * (x + 1))) = Real.exp (-(β * x)) * Real.exp (-β) := by
        rw [← Real.exp_add]; ring_nf
      rw [e1]
      have hp := Real.exp_pos (-(β * x))
      have h3 : 1 - Real.exp (-β) ≤ β := by linarith [Real.add_one_le_exp (-β)]
      have h4 : 1 ≤ Real.exp β := Real.one_le_exp hβ.le
      have h5 := mul_le_mul_of_nonneg_left h3 hp.le
      have h6 : β / 2 * Real.exp (-(β * x)) ≤ Real.exp β * (β / 2 * Real.exp (-(β * x))) :=
        le_mul_of_one_le_left (by positivity) h4
      nlinarith

/-- `ω_b(k) = Ψ(k + 1 − b) − Ψ(k − b)` at the interior indices `0 < k < m`. -/
private theorem mc_w_eq {β : ℝ} {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) (b : ℝ) :
    moveW β m b k = moveCdf β (((k : ℝ) - b) + 1) - moveCdf β ((k : ℝ) - b) := by
  unfold moveW moveCdfAt
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
  push_cast
  rw [show (k : ℝ) + 1 - b = ((k : ℝ) - b) + 1 by ring]

/-- `ψ(x) ≤ ψ(y) e^{β|x − y|}`. -/
private theorem mc_psi_shift {β : ℝ} (hβ : 0 ≤ β) (x y : ℝ) :
    movePsi β x ≤ movePsi β y * Real.exp (β * |x - y|) := by
  unfold movePsi
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h1 := abs_sub_abs_le_abs_sub y x
  have h2 : |y - x| = |x - y| := abs_sub_comm y x
  nlinarith

/-- `ω_b(k) ≤ e^β ψ(L − b) e^{β|k − L|}` at the interior indices. -/
private theorem mc_w_le {β : ℝ} (hβ : 0 < β) {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) (b L : ℝ) :
    moveW β m b k ≤ Real.exp β * movePsi β (L - b) * Real.exp (β * |(k : ℝ) - L|) := by
  rw [mc_w_eq hk0 hkm]
  refine (mc_cdf_step hβ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have := mc_psi_shift hβ.le ((k : ℝ) - b) (L - b)
  rwa [show (k : ℝ) - b - (L - b) = (k : ℝ) - L by ring] at this

/-- `e^{β|k − log₂ r|} ≤ e^{|k log 2 − log r|/32}` for `β ≤ log 2/32`. -/
private theorem mc_exp_cmp {β : ℝ} (hβ' : β ≤ Real.log 2 / 32) (k r : ℝ) :
    Real.exp (β * |k - Real.logb 2 r|) ≤ Real.exp (|k * Real.log 2 - Real.log r| / 32) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine Real.exp_le_exp.mpr ?_
  have e : k * Real.log 2 - Real.log r = (k - Real.logb 2 r) * Real.log 2 := by
    rw [Real.logb]; field_simp
  rw [e, abs_mul, abs_of_pos hl]
  have h0 := abs_nonneg (k - Real.logb 2 r)
  have := mul_le_mul_of_nonneg_left hβ' h0
  nlinarith

/-- The `ω_b` bound of (45.21) [eq:FL12] in natural logarithms:
`ω_b(k) ≤ 2 p(r) e^{|k log 2 − log r|/32}`. -/
private theorem mc_w_le' {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ Real.log 2 / 32) {m k : ℕ}
    (hk0 : 0 < k) (hkm : k < m) (b r : ℝ) :
    moveW β m b k ≤ 2 * movePsi β (Real.logb 2 r - b) *
      Real.exp (|(k : ℝ) * Real.log 2 - Real.log r| / 32) := by
  have h1 := mc_w_le hβ hk0 hkm b (Real.logb 2 r)
  have h2 := mc_exp_cmp hβ' (k : ℝ) r
  have h3 : Real.exp β ≤ 2 := by
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    calc Real.exp β ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log (by norm_num)
  have hp : 0 ≤ movePsi β (Real.logb 2 r - b) := by unfold movePsi; positivity
  calc moveW β m b k ≤ Real.exp β * movePsi β (Real.logb 2 r - b) *
        Real.exp (β * |(k : ℝ) - Real.logb 2 r|) := h1
    _ ≤ 2 * movePsi β (Real.logb 2 r - b) *
        Real.exp (|(k : ℝ) * Real.log 2 - Real.log r| / 32) := by gcongr

/-! ### Geometric sums -/

/-- `Σ_{n < N} qⁿ ≤ (1 − q)⁻¹` for `0 ≤ q < 1`. -/
private theorem mc_geom_range {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, q ^ i ≤ (1 - q)⁻¹ := by
  have h := geom_sum_mul q n
  have hpos : 0 < 1 - q := by linarith
  have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
  rw [← one_div, le_div_iff₀ hpos]
  nlinarith

/-- `Σ_{k ≤ L} e^{c(k − L)} ≤ (1 − e^{−c})⁻¹` over any finite set of indices. -/
private theorem mc_geom_le (s : Finset ℕ) {c : ℝ} (hc : 0 < c) (L : ℝ) :
    ∑ k ∈ s.filter (fun k : ℕ => (k : ℝ) ≤ L), Real.exp (c * ((k : ℝ) - L)) ≤
      (1 - Real.exp (-c))⁻¹ := by
  set t := s.filter (fun k : ℕ => (k : ℝ) ≤ L) with ht
  set q := Real.exp (-c) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  rcases t.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]
    exact (inv_pos.mpr (by linarith)).le
  set k₀ := t.max' hne with hk₀
  have hk₀L : (k₀ : ℝ) ≤ L := (Finset.mem_filter.mp (t.max'_mem hne)).2
  have hterm : ∀ k ∈ t, Real.exp (c * ((k : ℝ) - L)) ≤ q ^ (k₀ - k) := by
    intro k hk
    have hkk : k ≤ k₀ := t.le_max' k hk
    rw [hq, ← Real.exp_natCast_mul, Nat.cast_sub hkk]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc ∑ k ∈ t, Real.exp (c * ((k : ℝ) - L)) ≤ ∑ k ∈ t, q ^ (k₀ - k) :=
        Finset.sum_le_sum hterm
    _ = ∑ n ∈ t.image (fun k => k₀ - k), q ^ n := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        have := t.le_max' x hx
        have := t.le_max' y hy
        simp only at hxy
        omega
    _ ≤ ∑ n ∈ Finset.range (k₀ + 1), q ^ n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => (pow_pos hq0 n).le
        intro n hn
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hn
        exact Finset.mem_range.mpr (by omega)
    _ ≤ (1 - q)⁻¹ := mc_geom_range hq0.le hq1 _

/-- `Σ_{k ≥ L} e^{−c(k − L)} ≤ (1 − e^{−c})⁻¹` over any finite set of indices. -/
private theorem mc_geom_ge (s : Finset ℕ) {c : ℝ} (hc : 0 < c) (L : ℝ) :
    ∑ k ∈ s.filter (fun k : ℕ => L ≤ (k : ℝ)), Real.exp (-(c * ((k : ℝ) - L))) ≤
      (1 - Real.exp (-c))⁻¹ := by
  set t := s.filter (fun k : ℕ => L ≤ (k : ℝ)) with ht
  set q := Real.exp (-c) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  rcases t.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]
    exact (inv_pos.mpr (by linarith)).le
  set k₁ := t.min' hne with hk₁
  have hk₁L : L ≤ (k₁ : ℝ) := (Finset.mem_filter.mp (t.min'_mem hne)).2
  have hterm : ∀ k ∈ t, Real.exp (-(c * ((k : ℝ) - L))) ≤ q ^ (k - k₁) := by
    intro k hk
    have hkk : k₁ ≤ k := t.min'_le k hk
    rw [hq, ← Real.exp_natCast_mul, Nat.cast_sub hkk]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc ∑ k ∈ t, Real.exp (-(c * ((k : ℝ) - L))) ≤ ∑ k ∈ t, q ^ (k - k₁) :=
        Finset.sum_le_sum hterm
    _ = ∑ n ∈ t.image (fun k => k - k₁), q ^ n := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        have := t.min'_le x hx
        have := t.min'_le y hy
        simp only at hxy
        omega
    _ ≤ ∑ n ∈ Finset.range (t.max' hne + 1), q ^ n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => (pow_pos hq0 n).le
        intro n hn
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
        have := t.le_max' k hk
        exact Finset.mem_range.mpr (by omega)
    _ ≤ (1 - q)⁻¹ := mc_geom_range hq0.le hq1 _

/-- `A(r) ≥ e^{|log r − log R_*|/8}`. -/
private theorem mc_A_ge {Rs r : ℝ} (hRs : 0 < Rs) (hr : 0 < r) :
    Real.exp (|Real.log r - Real.log Rs| / 8) ≤
      (r / Rs) ^ ((1 : ℝ) / 8) + (Rs / r) ^ ((1 : ℝ) / 8) := by
  rw [Real.rpow_def_of_pos (div_pos hr hRs), Real.rpow_def_of_pos (div_pos hRs hr),
    Real.log_div hr.ne' hRs.ne', Real.log_div hRs.ne' hr.ne']
  have e1 := Real.exp_pos ((Real.log r - Real.log Rs) * (1 / 8))
  have e2 := Real.exp_pos ((Real.log Rs - Real.log r) * (1 / 8))
  rcases le_total 0 (Real.log r - Real.log Rs) with h | h
  · rw [abs_of_nonneg h]
    have : Real.exp (|Real.log r - Real.log Rs| / 8) =
        Real.exp ((Real.log r - Real.log Rs) * (1 / 8)) := by
      rw [abs_of_nonneg h]; ring_nf
    rw [abs_of_nonneg h] at this
    linarith
  · rw [abs_of_nonpos h]
    have : Real.exp (-(Real.log r - Real.log Rs) / 8) =
        Real.exp ((Real.log Rs - Real.log r) * (1 / 8)) := by ring_nf
    linarith

/-- `2^k = e^{k log 2}`. -/
private theorem mc_two_pow (k : ℕ) : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]

/-- One term of the first sum of (45.21) [eq:FL12], split at `R_k = r`. -/
private theorem mc_first_term {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ Real.log 2 / 32) {m k : ℕ}
    (hk0 : 0 < k) (hkm : k < m) (b Rs r : ℝ) (hRs : 0 < Rs) (hr : 0 < r)
    (hkR : (2 : ℝ) ^ k ≤ Rs) :
    moveW β m b k * min (r ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r / 2 ^ k))) ≤
      (if (k : ℝ) ≤ Real.log r / Real.log 2 then
        2 * movePsi β (Real.logb 2 r - b) * r ^ 2 *
          Real.exp (Real.log 2 / 2 * ((k : ℝ) - Real.log r / Real.log 2)) else 0) +
      (if (k : ℝ) ≤ Real.log Rs / Real.log 2 then
        2 * movePsi β (Real.logb 2 r - b) * r ^ 2 *
          ((r / Rs) ^ ((1 : ℝ) / 8) + (Rs / r) ^ ((1 : ℝ) / 8)) ^ 2 *
          Real.exp (Real.log 2 / 4 * ((k : ℝ) - Real.log Rs / Real.log 2)) else 0) := by
  set ℓ := Real.log 2 with hℓ
  have hl : 0 < ℓ := Real.log_pos one_lt_two
  set p := movePsi β (Real.logb 2 r - b) with hp
  have hp0 : 0 ≤ p := by rw [hp]; unfold movePsi; positivity
  set A := (r / Rs) ^ ((1 : ℝ) / 8) + (Rs / r) ^ ((1 : ℝ) / 8) with hA
  set d := (k : ℝ) * ℓ - Real.log r with hd
  have hw := mc_w_le' hβ hβ' hk0 hkm b r
  rw [← hd] at hw
  have hw0 : 0 ≤ moveW β m b k := by
    rw [mc_w_eq hk0 hkm]
    unfold moveCdf
    have h1 : 0 < β := hβ
    split_ifs with h1 h2 h2
    · exact sub_nonneg.mpr (by gcongr; linarith)
    · linarith
    · have : Real.exp (β * ((k : ℝ) - b)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have : Real.exp (-(β * ((k : ℝ) - b + 1))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    · have : Real.exp (-(β * ((k : ℝ) - b + 1))) ≤ Real.exp (-(β * ((k : ℝ) - b))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
  have h2k := mc_two_pow k
  have hr' : r = Real.exp (Real.log r) := (Real.exp_log hr).symm
  have hkd : (2 : ℝ) ^ k = r * Real.exp d := by
    rw [h2k, hr', ← Real.exp_add]; congr 1; rw [hd, hℓ]; ring
  have hAge := mc_A_ge hRs hr
  have hA1 : 1 ≤ A := (Real.one_le_exp (by positivity)).trans hAge
  have hX0 : 0 ≤ (if (k : ℝ) ≤ Real.log r / ℓ then 2 * p * r ^ 2 *
      Real.exp (ℓ / 2 * ((k : ℝ) - Real.log r / ℓ)) else 0) := by
    split_ifs <;> positivity
  have hY0 : 0 ≤ (if (k : ℝ) ≤ Real.log Rs / ℓ then 2 * p * r ^ 2 * A ^ 2 *
      Real.exp (ℓ / 4 * ((k : ℝ) - Real.log Rs / ℓ)) else 0) := by
    split_ifs <;> positivity
  rcases le_or_gt d 0 with hdn | hdp
  · -- `R_k ≤ r`
    have hkL : (k : ℝ) ≤ Real.log r / ℓ := by
      rw [le_div_iff₀ hl]; linarith
    rw [if_pos hkL]
    have e1 : ℓ / 2 * ((k : ℝ) - Real.log r / ℓ) = d / 2 := by
      rw [hd]; field_simp
    rw [e1]
    have hpl : Real.posLog (r / 2 ^ k) = -d := by
      have hge : 1 ≤ r / 2 ^ k := by
        rw [hkd, le_div_iff₀ (by positivity), one_mul]
        calc r * Real.exp d ≤ r * 1 := by gcongr; exact Real.exp_le_one_iff.mpr hdn
          _ = r := mul_one r
      rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hge), hkd,
        Real.log_div hr.ne' (by positivity), Real.log_mul hr.ne' (Real.exp_pos _).ne',
        Real.log_exp]
      ring
    have hmin : min (r ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r / 2 ^ k))) ≤
        r ^ 2 * Real.exp d := by
      refine (min_le_right _ _).trans ?_
      rw [hpl, hkd]
      have h1 : 1 + -d ≤ Real.exp (-d) := by linarith [Real.add_one_le_exp (-d)]
      have h2 : Real.exp d ^ 2 * Real.exp (-d) = Real.exp d := by
        rw [sq, mul_assoc, ← Real.exp_add]; simp
      calc (r * Real.exp d) ^ 2 * (1 + -d) ≤ (r * Real.exp d) ^ 2 * Real.exp (-d) := by gcongr
        _ = r ^ 2 * (Real.exp d ^ 2 * Real.exp (-d)) := by ring
        _ = r ^ 2 * Real.exp d := by rw [h2]
    have hmin0 : 0 ≤ min (r ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r / 2 ^ k))) := by
      refine le_min (by positivity) (mul_nonneg (by positivity) ?_)
      have := Real.posLog_nonneg (x := r / 2 ^ k); linarith
    have hexp : Real.exp (|d| / 32) * Real.exp d ≤ Real.exp (d / 2) := by
      rw [← Real.exp_add, abs_of_nonpos hdn]
      exact Real.exp_le_exp.mpr (by linarith)
    calc moveW β m b k * min (r ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r / 2 ^ k)))
        ≤ (2 * p * Real.exp (|d| / 32)) * (r ^ 2 * Real.exp d) :=
          mul_le_mul hw hmin hmin0 (by positivity)
      _ = 2 * p * r ^ 2 * (Real.exp (|d| / 32) * Real.exp d) := by ring
      _ ≤ 2 * p * r ^ 2 * Real.exp (d / 2) := by gcongr
      _ ≤ _ := le_add_of_nonneg_right hY0
  · -- `r < R_k ≤ R_*`
    have hkL : (k : ℝ) ≤ Real.log Rs / ℓ := by
      rw [le_div_iff₀ hl]
      have := Real.log_le_log (by positivity) hkR
      rw [h2k, Real.log_exp] at this
      linarith
    rw [if_pos hkL]
    set D := Real.log Rs - Real.log r with hD
    have e1 : ℓ / 4 * ((k : ℝ) - Real.log Rs / ℓ) = (d - D) / 4 := by
      rw [hd, hD]; field_simp; ring
    rw [e1]
    have hA2 : Real.exp (D / 4) ≤ A ^ 2 := by
      have h1 : Real.exp (|Real.log r - Real.log Rs| / 8) ^ 2 ≤ A ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hAge 2
      refine le_trans ?_ h1
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have := neg_abs_le (Real.log r - Real.log Rs)
      push_cast
      rw [hD]; linarith
    have hmin : min (r ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r / 2 ^ k))) ≤ r ^ 2 :=
      min_le_left _ _
    have hmin0 : 0 ≤ min (r ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r / 2 ^ k))) := by
      refine le_min (by positivity) (mul_nonneg (by positivity) ?_)
      have := Real.posLog_nonneg (x := r / 2 ^ k); linarith
    have hexp : Real.exp (|d| / 32) ≤ Real.exp (D / 4) * Real.exp ((d - D) / 4) := by
      rw [← Real.exp_add, abs_of_pos hdp]
      exact Real.exp_le_exp.mpr (by linarith)
    calc moveW β m b k * min (r ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r / 2 ^ k)))
        ≤ (2 * p * Real.exp (|d| / 32)) * r ^ 2 :=
          mul_le_mul hw hmin hmin0 (by positivity)
      _ ≤ (2 * p * (Real.exp (D / 4) * Real.exp ((d - D) / 4))) * r ^ 2 := by gcongr
      _ ≤ (2 * p * (A ^ 2 * Real.exp ((d - D) / 4))) * r ^ 2 := by gcongr
      _ = 2 * p * r ^ 2 * A ^ 2 * Real.exp ((d - D) / 4) := by ring
      _ ≤ _ := le_add_of_nonneg_left hX0

/-- `ω_b(k) ≥ 0`. -/
private theorem mc_w_nonneg {β : ℝ} (hβ : 0 < β) (m : ℕ) (b : ℝ) (k : ℕ) : 0 ≤ moveW β m b k := by
  have hcdf0 : ∀ v, 0 ≤ moveCdf β v := fun v => by
    unfold moveCdf
    split_ifs with h
    · positivity
    · have : Real.exp (-(β * v)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
  have hcdf1 : ∀ v, moveCdf β v ≤ 1 := fun v => by
    unfold moveCdf
    split_ifs with h
    · have : Real.exp (β * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    · have := Real.exp_pos (-(β * v)); linarith
  have hmono : ∀ v w, v ≤ w → moveCdf β v ≤ moveCdf β w := fun v w hvw => by
    unfold moveCdf
    split_ifs with h1 h2 h2
    · exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)
    · have : Real.exp (β * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have : Real.exp (-(β * w)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    · exact absurd (hvw.trans h2) h1
    · have : Real.exp (-(β * w)) ≤ Real.exp (-(β * v)) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
  unfold moveW moveCdfAt
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  all_goals first
    | contradiction
    | omega
    | linarith
    | exact sub_nonneg.mpr (hmono _ _ (by push_cast; linarith))
    | exact sub_nonneg.mpr (hcdf0 _)
    | exact sub_nonneg.mpr (hcdf1 _)

/-- One term of the second sum of (45.21) [eq:FL12], split at `R_k = max(r, t)`. -/
private theorem mc_second_term {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ Real.log 2 / 32) {m k : ℕ}
    (hk0 : 0 < k) (hkm : k < m) (b Rs v : ℝ) (hRs : 0 < Rs) (hv : 0 < v)
    (hkR : Rs < (2 : ℝ) ^ k) :
    moveW β m b k * min 1 (v / 2 ^ k) ≤
      (if Real.log v / Real.log 2 ≤ (k : ℝ) then
        2 * movePsi β (Real.logb 2 v - b) *
          Real.exp (-(Real.log 2 / 2 * ((k : ℝ) - Real.log v / Real.log 2))) else 0) +
      (if Real.log Rs / Real.log 2 ≤ (k : ℝ) then
        2 * movePsi β (Real.logb 2 v - b) *
          Real.exp (max (Real.log v - Real.log Rs) 0 / 16) *
          Real.exp (-(Real.log 2 / 32 * ((k : ℝ) - Real.log Rs / Real.log 2))) else 0) := by
  set ℓ := Real.log 2 with hℓ
  have hl : 0 < ℓ := Real.log_pos one_lt_two
  set p := movePsi β (Real.logb 2 v - b) with hp
  have hp0 : 0 ≤ p := by rw [hp]; unfold movePsi; positivity
  set d := (k : ℝ) * ℓ - Real.log v with hd
  have hw := mc_w_le' hβ hβ' hk0 hkm b v
  rw [← hd] at hw
  have h2k := mc_two_pow k
  have hkd : (2 : ℝ) ^ k = v * Real.exp d := by
    rw [h2k, (Real.exp_log hv).symm, ← Real.exp_add]; congr 1; rw [hd, hℓ]; ring
  have hX0 : 0 ≤ (if Real.log v / ℓ ≤ (k : ℝ) then 2 * p *
      Real.exp (-(ℓ / 2 * ((k : ℝ) - Real.log v / ℓ))) else 0) := by
    split_ifs <;> positivity
  have hY0 : 0 ≤ (if Real.log Rs / ℓ ≤ (k : ℝ) then 2 * p *
      Real.exp (max (Real.log v - Real.log Rs) 0 / 16) *
      Real.exp (-(ℓ / 32 * ((k : ℝ) - Real.log Rs / ℓ))) else 0) := by
    split_ifs <;> positivity
  have hmin0 : 0 ≤ min 1 (v / 2 ^ k) := le_min zero_le_one (by positivity)
  rcases le_or_gt 0 d with hdn | hdp
  · have hkL : Real.log v / ℓ ≤ (k : ℝ) := by
      rw [div_le_iff₀ hl]; linarith
    rw [if_pos hkL]
    have e1 : -(ℓ / 2 * ((k : ℝ) - Real.log v / ℓ)) = -d / 2 := by
      rw [hd]; field_simp
    rw [e1]
    have hmin : min 1 (v / 2 ^ k) ≤ Real.exp (-d) := by
      refine (min_le_right _ _).trans (le_of_eq ?_)
      rw [hkd, div_mul_eq_div_div, div_self hv.ne', one_div, Real.exp_neg]
    have hexp : Real.exp (|d| / 32) * Real.exp (-d) ≤ Real.exp (-d / 2) := by
      rw [← Real.exp_add, abs_of_nonneg hdn]
      exact Real.exp_le_exp.mpr (by linarith)
    calc moveW β m b k * min 1 (v / 2 ^ k)
        ≤ (2 * p * Real.exp (|d| / 32)) * Real.exp (-d) :=
          mul_le_mul hw hmin hmin0 (by positivity)
      _ = 2 * p * (Real.exp (|d| / 32) * Real.exp (-d)) := by ring
      _ ≤ 2 * p * Real.exp (-d / 2) := by gcongr
      _ ≤ _ := le_add_of_nonneg_right hY0
  · have hlogk : Real.log Rs < (k : ℝ) * ℓ := by
      have := Real.log_lt_log hRs hkR
      rwa [h2k, Real.log_exp] at this
    have hkL : Real.log Rs / ℓ ≤ (k : ℝ) := by
      rw [div_le_iff₀ hl]; linarith
    rw [if_pos hkL]
    set W := Real.log v - Real.log Rs with hW
    have e1 : -(ℓ / 32 * ((k : ℝ) - Real.log Rs / ℓ)) = -(d + W) / 32 := by
      rw [hd, hW]; field_simp; ring
    rw [e1]
    have hmin : min 1 (v / 2 ^ k) ≤ 1 := min_le_left _ _
    have hexp : Real.exp (|d| / 32) ≤
        Real.exp (max W 0 / 16) * Real.exp (-(d + W) / 32) := by
      rw [← Real.exp_add, abs_of_neg hdp]
      refine Real.exp_le_exp.mpr ?_
      have h1 := le_max_left W 0
      have h2 := le_max_right W 0
      linarith
    calc moveW β m b k * min 1 (v / 2 ^ k)
        ≤ (2 * p * Real.exp (|d| / 32)) * 1 :=
          mul_le_mul hw hmin hmin0 (by positivity)
      _ ≤ (2 * p * (Real.exp (max W 0 / 16) * Real.exp (-(d + W) / 32))) * 1 := by gcongr
      _ = 2 * p * Real.exp (max W 0 / 16) * Real.exp (-(d + W) / 32) := by ring
      _ ≤ _ := le_add_of_nonneg_left hX0

/-- `p(max(r, t)) ≤ √(p(r) p(t)) e^{|log r − log t|/64}` for `β ≤ log 2/32`. -/
private theorem mc_p_max {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ Real.log 2 / 32) (b r t : ℝ)
    (_hr : 0 < r) (_ht : 0 < t) :
    movePsi β (Real.logb 2 (max r t) - b) ≤
      Real.sqrt (movePsi β (Real.logb 2 r - b) * movePsi β (Real.logb 2 t - b)) *
        Real.exp (|Real.log r - Real.log t| / 64) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp0 : ∀ x, 0 ≤ movePsi β x := fun x => by unfold movePsi; positivity
  -- the ratio of `p` at two radii
  have hrat : ∀ x y : ℝ, movePsi β (Real.logb 2 x - b) ≤
      movePsi β (Real.logb 2 y - b) * Real.exp (|Real.log x - Real.log y| / 32) := by
    intro x y
    refine (mc_psi_shift hβ.le _ _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (hp0 _))
    have e : Real.logb 2 x - b - (Real.logb 2 y - b) = (Real.log x - Real.log y) / Real.log 2 := by
      rw [Real.logb, Real.logb]; ring
    rw [e, abs_div, abs_of_pos hl]
    have h0 := abs_nonneg (Real.log x - Real.log y)
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ hl (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hβ' h0]
  have key : ∀ x y : ℝ, movePsi β (Real.logb 2 x - b) ≤
      Real.sqrt (movePsi β (Real.logb 2 x - b) * movePsi β (Real.logb 2 y - b)) *
        Real.exp (|Real.log x - Real.log y| / 64) := by
    intro x y
    set px := movePsi β (Real.logb 2 x - b)
    set py := movePsi β (Real.logb 2 y - b)
    set E := Real.exp (|Real.log x - Real.log y| / 64)
    have hE : E ^ 2 = Real.exp (|Real.log x - Real.log y| / 32) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h1 : px ^ 2 ≤ (px * py) * E ^ 2 := by
      rw [hE]
      have := mul_le_mul_of_nonneg_left (hrat x y) (hp0 (Real.logb 2 x - b))
      nlinarith
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    calc px = Real.sqrt (px ^ 2) := (Real.sqrt_sq (hp0 _)).symm
      _ ≤ Real.sqrt ((px * py) * E ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (px * py) * E := by
          rw [Real.sqrt_mul (mul_nonneg (hp0 _) (hp0 _)), Real.sqrt_sq hE0]
  rcases le_total r t with h | h
  · rw [max_eq_right h]
    have := key t r
    rwa [mul_comm (movePsi β (Real.logb 2 t - b)), abs_sub_comm] at this
  · rw [max_eq_left h]
    exact key r t

/-- (45.21) [eq:FL12] for `γ = β/log 2 ≤ 1/32`, over the interior indices `0 < k < m`. -/
theorem move_sums : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 < β → β ≤ Real.log 2 / 32 →
    ∀ (m : ℕ) (b Rs : ℝ), 0 < Rs →
    let p := fun r : ℝ => movePsi β (Real.logb 2 r - b)
    let A := fun r : ℝ => (r / Rs) ^ ((1 : ℝ) / 8) + (Rs / r) ^ ((1 : ℝ) / 8)
    (∀ r : ℝ, 0 < r →
      ∑ k ∈ (Finset.Ioo 0 m).filter (fun k => (2 : ℝ) ^ k ≤ Rs),
        moveW β m b k * min (r ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r / 2 ^ k))) ≤
      C * r ^ 2 * p r * A r ^ 2) ∧
    ∀ r t : ℝ, 0 < r → 0 < t →
      ∑ k ∈ (Finset.Ioo 0 m).filter (fun k => Rs < (2 : ℝ) ^ k),
        moveW β m b k * min 1 (max r t / 2 ^ k) ≤ C * Real.sqrt (p r * p t) * A r * A t := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hG : ∀ c : ℝ, 0 < c → 0 < (1 - Real.exp (-c))⁻¹ := fun c hc => inv_pos.mpr (by
    have : Real.exp (-c) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    linarith)
  set G1 := (1 - Real.exp (-(Real.log 2 / 2)))⁻¹ with hG1
  set G2 := (1 - Real.exp (-(Real.log 2 / 4)))⁻¹ with hG2
  set G3 := (1 - Real.exp (-(Real.log 2 / 32)))⁻¹ with hG3
  have hG1p : 0 < G1 := hG _ (by positivity)
  have hG2p : 0 < G2 := hG _ (by positivity)
  have hG3p : 0 < G3 := hG _ (by positivity)
  refine ⟨2 * (G1 + G2 + G3), by positivity, ?_⟩
  intro β hβ hβ' m b Rs hRs p A
  have hp0 : ∀ x, 0 ≤ p x := fun x => by simp only [p]; unfold movePsi; positivity
  refine ⟨fun r hr => ?_, fun r t hr ht => ?_⟩
  · set F := (Finset.Ioo 0 m).filter (fun k => (2 : ℝ) ^ k ≤ Rs) with hF
    have hA := mc_A_ge hRs hr
    have hA1 : 1 ≤ A r := (Real.one_le_exp (by positivity)).trans hA
    have hterm : ∀ k ∈ F, moveW β m b k *
        min (r ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r / 2 ^ k))) ≤
        (if (k : ℝ) ≤ Real.log r / Real.log 2 then
          2 * p r * r ^ 2 *
            Real.exp (Real.log 2 / 2 * ((k : ℝ) - Real.log r / Real.log 2)) else 0) +
        (if (k : ℝ) ≤ Real.log Rs / Real.log 2 then
          2 * p r * r ^ 2 * A r ^ 2 *
            Real.exp (Real.log 2 / 4 * ((k : ℝ) - Real.log Rs / Real.log 2)) else 0) :=
      fun k hk => by
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
        obtain ⟨h0, hm⟩ := Finset.mem_Ioo.mp hk1
        exact mc_first_term hβ hβ' h0 hm b Rs r hRs hr hk2
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have g1 := mc_geom_le F (c := Real.log 2 / 2) (by positivity) (Real.log r / Real.log 2)
    have g2 := mc_geom_le F (c := Real.log 2 / 4) (by positivity) (Real.log Rs / Real.log 2)
    have hq : 0 ≤ 2 * p r * r ^ 2 := by have := hp0 r; positivity
    have hX : 0 ≤ 2 * p r * r ^ 2 * A r ^ 2 := by have := hp0 r; positivity
    have hA2 : 1 ≤ A r ^ 2 := by nlinarith
    refine (add_le_add (mul_le_mul_of_nonneg_left g1 hq) (mul_le_mul_of_nonneg_left g2 hX)).trans ?_
    calc 2 * p r * r ^ 2 * G1 + 2 * p r * r ^ 2 * A r ^ 2 * G2
        ≤ 2 * p r * r ^ 2 * (A r ^ 2 * G1) + 2 * p r * r ^ 2 * A r ^ 2 * G2 := by
          gcongr
          nlinarith
      _ ≤ 2 * (G1 + G2 + G3) * r ^ 2 * p r * A r ^ 2 := by
          have : 0 ≤ 2 * p r * r ^ 2 * A r ^ 2 * G3 := by positivity
          nlinarith
  · set v := max r t with hv
    have hv0 : 0 < v := lt_max_of_lt_left hr
    set F := (Finset.Ioo 0 m).filter (fun k => Rs < (2 : ℝ) ^ k) with hF
    set M := Real.exp (max (Real.log v - Real.log Rs) 0 / 16) with hM
    have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
    have hterm : ∀ k ∈ F, moveW β m b k * min 1 (v / 2 ^ k) ≤
        (if Real.log v / Real.log 2 ≤ (k : ℝ) then
          2 * p v * Real.exp (-(Real.log 2 / 2 * ((k : ℝ) - Real.log v / Real.log 2))) else 0) +
        (if Real.log Rs / Real.log 2 ≤ (k : ℝ) then
          2 * p v * M *
            Real.exp (-(Real.log 2 / 32 * ((k : ℝ) - Real.log Rs / Real.log 2))) else 0) :=
      fun k hk => by
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
        obtain ⟨h0, hm⟩ := Finset.mem_Ioo.mp hk1
        exact mc_second_term hβ hβ' h0 hm b Rs v hRs hv0 hk2
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have g1 := mc_geom_ge F (c := Real.log 2 / 2) (by positivity) (Real.log v / Real.log 2)
    have g3 := mc_geom_ge F (c := Real.log 2 / 32) (by positivity) (Real.log Rs / Real.log 2)
    have hpv := hp0 v
    -- `p(v) M ≤ √(p(r) p(t)) A(r) A(t)`
    have hkey : p v * M ≤ Real.sqrt (p r * p t) * A r * A t := by
      have h1 := mc_p_max hβ hβ' b r t hr ht
      have hAr := mc_A_ge hRs hr
      have hAt := mc_A_ge hRs ht
      have hexp : Real.exp (|Real.log r - Real.log t| / 64) * M ≤
          Real.exp (|Real.log r - Real.log Rs| / 8) *
            Real.exp (|Real.log t - Real.log Rs| / 8) := by
        rw [hM, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have e1 := abs_sub_le (Real.log r) (Real.log Rs) (Real.log t)
        have e2 : |Real.log Rs - Real.log t| = |Real.log t - Real.log Rs| := abs_sub_comm _ _
        have e3 : max (Real.log v - Real.log Rs) 0 ≤
            |Real.log r - Real.log Rs| + |Real.log t - Real.log Rs| := by
          have a1 := abs_nonneg (Real.log r - Real.log Rs)
          have a2 := abs_nonneg (Real.log t - Real.log Rs)
          refine max_le ?_ (by linarith)
          rcases le_total r t with h | h
          · rw [hv, max_eq_right h]; linarith [le_abs_self (Real.log t - Real.log Rs)]
          · rw [hv, max_eq_left h]; linarith [le_abs_self (Real.log r - Real.log Rs)]
        have a1 := abs_nonneg (Real.log r - Real.log Rs)
        have a2 := abs_nonneg (Real.log t - Real.log Rs)
        linarith
      have hs0 := Real.sqrt_nonneg (p r * p t)
      calc p v * M ≤ (Real.sqrt (p r * p t) * Real.exp (|Real.log r - Real.log t| / 64)) * M :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Real.sqrt (p r * p t) * (Real.exp (|Real.log r - Real.log t| / 64) * M) := by ring
        _ ≤ Real.sqrt (p r * p t) * (Real.exp (|Real.log r - Real.log Rs| / 8) *
              Real.exp (|Real.log t - Real.log Rs| / 8)) := by gcongr
        _ ≤ Real.sqrt (p r * p t) * (A r * A t) := by
            gcongr
        _ = _ := by ring
    have hq : 0 ≤ 2 * p v := by positivity
    have hX : 0 ≤ 2 * p v * M := by positivity
    refine (add_le_add (mul_le_mul_of_nonneg_left g1 hq) (mul_le_mul_of_nonneg_left g3 hX)).trans ?_
    calc 2 * p v * G1 + 2 * p v * M * G3
        ≤ 2 * (G1 + G2 + G3) * (p v * M) := by
          have h1 : p v * G1 ≤ p v * M * G1 := by
            have := mul_le_mul_of_nonneg_left hM1 hpv
            nlinarith
          have : 0 ≤ p v * M * G2 := by positivity
          nlinarith
      _ ≤ 2 * (G1 + G2 + G3) * (Real.sqrt (p r * p t) * A r * A t) := by gcongr
      _ = _ := by ring

/-! ### Continuity and integrals on the torus -/

private theorem mc_continuous_chordVec (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)

private theorem mc_integrableOn (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

private theorem mc_box_ae (N : ℕ) :
    torusBox N =ᵐ[volume] (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) := by
  rw [torusBox, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc

/-- A parametric integral over `[0, N)²` of a jointly continuous integrand is continuous. -/
private theorem mc_continuous_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (N : ℕ) {f : X → ℝ × ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y in torusBox N, f x y := by
  have h : (fun x => ∫ y in torusBox N, f x y) =
      fun x => ∫ y in Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ), f x y := by
    funext x
    exact setIntegral_congr_set (mc_box_ae N)
  rw [h]
  exact continuous_parametric_integral_of_continuous hf (isCompact_Icc.prod isCompact_Icc)

/-- Fubini on `[0, N)² × [0, N)²` for a jointly continuous integrand. -/
private theorem mc_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y := by
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hc : IsCompact ((Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) ×ˢ
      (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ))) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  exact (hF.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self))

private theorem mc_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have hc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 :=
    ((((mc_continuous_chordVec N).comp continuous_fst).sub
      ((mc_continuous_chordVec N).comp continuous_snd)).norm).pow 2
  have hden : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      s ^ 2 * (1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2) ^ 2 :=
    continuous_const.mul ((continuous_const.add (hc.div_const _)).pow 2)
  have hne : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      s ^ 2 * (1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / s ^ 2) ^ 2 ≠ 0 := fun p => by
    positivity
  exact continuous_const.mul (continuous_const.div hden hne)

private theorem mc_lam_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => sphereLam N s (f x) (g x) := by
  have h := (mc_lam_cont N hs).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem mc_embL_apply (a : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    sphere_embL (a, t) = WithLp.toLp 2 fun k : Fin 5 =>
      if h : (k : ℕ) < 4 then WithLp.ofLp a ⟨k, h⟩ else t := rfl

private theorem mc_sphereTest_eq (N : ℕ) (R : ℝ) (x : ℝ × ℝ) (i : Site N) :
    sphereTest N R x i = sphereC N R • sphere_sig (R⁻¹ • (siteVec N i - chordVec N x)) := by
  rw [sphere_sig, smul_smul, ← div_eq_mul_inv, sphereTest, stereo, mc_embL_apply]
  congr 1

private theorem mc_sig_cont : Continuous sphere_sig := by
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 4) => (1 + ‖v‖ ^ 2)⁻¹ :=
    (continuous_const.add (continuous_norm.pow 2)).inv₀ fun v =>
      (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2).ne'
  have h2 : Continuous fun v : EuclideanSpace ℝ (Fin 4) =>
      sphere_embL ((2 : ℝ) • v, 1 - ‖v‖ ^ 2) :=
    sphere_embL.continuous.comp ((continuous_id.const_smul (2 : ℝ)).prodMk
      (continuous_const.sub (continuous_norm.pow 2)))
  exact h1.smul h2

private theorem mc_test_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun y => sphereTest N R y i := by
  simp_rw [mc_sphereTest_eq]
  exact (mc_sig_cont.comp ((continuous_const.sub (mc_continuous_chordVec N)).const_smul
    R⁻¹)).const_smul (sphereC N R)

/-- `‖Σ_k w_k v_k‖² ≤ (Σ_k w_k)(Σ_k w_k ‖v_k‖²)` for `w ≥ 0`. -/
private theorem mc_cs {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : ι → ℝ) (v : ι → F) (hw : ∀ k, 0 ≤ w k) :
    ‖∑ k, w k • v k‖ ^ 2 ≤ (∑ k, w k) * ∑ k, w k * ‖v k‖ ^ 2 := by
  have h1 : ‖∑ k, w k • v k‖ ≤ ∑ k, w k * ‖v k‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw k)]
  have h2 : (∑ k, w k * ‖v k‖) ^ 2 ≤ (∑ k, w k) * ∑ k, w k * ‖v k‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Real.sqrt (w k))
      (fun k => Real.sqrt (w k) * ‖v k‖)
    have e1 : ∀ k, Real.sqrt (w k) * (Real.sqrt (w k) * ‖v k‖) = w k * ‖v k‖ := fun k => by
      rw [← mul_assoc, Real.mul_self_sqrt (hw k)]
    have e2 : ∀ k, Real.sqrt (w k) ^ 2 = w k := fun k => Real.sq_sqrt (hw k)
    have e3 : ∀ k, (Real.sqrt (w k) * ‖v k‖) ^ 2 = w k * ‖v k‖ ^ 2 := fun k => by
      rw [mul_pow, Real.sq_sqrt (hw k)]
    simp only [e1, e2, e3] at this
    exact this
  calc ‖∑ k, w k • v k‖ ^ 2 ≤ (∑ k, w k * ‖v k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- The weighted Cauchy–Schwarz inequality `Σ w a b ≤ √(Σ w a²) √(Σ w b²)` for `w ≥ 0`. -/
private theorem mc_wcs {ι : Type*} (s : Finset ι) (w a b : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * a i * b i ≤
      Real.sqrt (∑ i ∈ s, w i * a i ^ 2) * Real.sqrt (∑ i ∈ s, w i * b i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (w i) * a i)
    (fun i => Real.sqrt (w i) * b i)
  have e1 : ∀ i ∈ s, Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i) = w i * a i * b i :=
    fun i hi => by
      have := Real.mul_self_sqrt (hw i hi)
      calc Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i) =
          (Real.sqrt (w i) * Real.sqrt (w i)) * a i * b i := by ring
        _ = _ := by rw [this]
  have e2 : ∀ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 = w i * a i ^ 2 := fun i hi => by
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have e3 : ∀ i ∈ s, (Real.sqrt (w i) * b i) ^ 2 = w i * b i ^ 2 := fun i hi => by
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
  exact h

/-- `X ≤ A B` from `X ≤ t A²/2 + B²/(2t)` for every `t > 0`. -/
private theorem mc_amgm_opt {X A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → X ≤ t * A ^ 2 / 2 + B ^ 2 / (2 * t)) : X ≤ A * B := by
  rcases hA.eq_or_lt with hA0 | hA0
  · rw [← hA0, zero_mul]
    by_contra hX
    push_neg at hX
    have := h (B ^ 2 / X + 1) (by positivity)
    rw [← hA0] at this
    have h2 : B ^ 2 / (2 * (B ^ 2 / X + 1)) < X := by
      rw [div_lt_iff₀ (by positivity)]
      have : X * (2 * (B ^ 2 / X + 1)) = 2 * B ^ 2 + 2 * X := by field_simp
      rw [this]; nlinarith
    simp at this
    linarith
  rcases hB.eq_or_lt with hB0 | hB0
  · rw [← hB0, mul_zero]
    by_contra hX
    push_neg at hX
    have := h (X / (A ^ 2 + 1)) (by positivity)
    rw [← hB0] at this
    have h2 : X / (A ^ 2 + 1) * A ^ 2 / 2 < X := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have : X / (A ^ 2 + 1) * A ^ 2 ≤ X := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      linarith
    simp at this
    linarith
  · have := h (B / A) (by positivity)
    have e : B / A * A ^ 2 / 2 + B ^ 2 / (2 * (B / A)) = A * B := by
      field_simp; ring
    linarith

/-- Cauchy–Schwarz on `[0, N)²` for continuous nonnegative functions. -/
private theorem mc_int_cs (N : ℕ) {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfA : ∫ x in torusBox N, f x ^ 2 ≤ A ^ 2) (hgB : ∫ x in torusBox N, g x ^ 2 ≤ B ^ 2) :
    ∫ x in torusBox N, f x * g x ≤ A * B := by
  refine mc_amgm_opt hA hB fun t ht => ?_
  have i1 := mc_integrableOn N (f := fun x => f x ^ 2) (hf.pow 2)
  have i2 := mc_integrableOn N (f := fun x => g x ^ 2) (hg.pow 2)
  have hpt : ∀ x, f x * g x ≤ t / 2 * f x ^ 2 + 1 / (2 * t) * g x ^ 2 := fun x => by
    have h := sq_nonneg (t * f x - g x)
    have e : t / 2 * f x ^ 2 + 1 / (2 * t) * g x ^ 2 - f x * g x =
        (t * f x - g x) ^ 2 / (2 * t) := by field_simp; ring
    have : 0 ≤ (t * f x - g x) ^ 2 / (2 * t) := by positivity
    linarith
  calc ∫ x in torusBox N, f x * g x
      ≤ ∫ x in torusBox N, (t / 2 * f x ^ 2 + 1 / (2 * t) * g x ^ 2) :=
        integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hf0 x) (hg0 x))
          ((i1.const_mul _).add (i2.const_mul _)) (ae_of_all _ hpt)
    _ = t / 2 * (∫ x in torusBox N, f x ^ 2) + 1 / (2 * t) * ∫ x in torusBox N, g x ^ 2 := by
        rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ t / 2 * A ^ 2 + 1 / (2 * t) * B ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hfA (by positivity : (0 : ℝ) ≤ t / 2))
          (mul_le_mul_of_nonneg_left hgB (by positivity : (0 : ℝ) ≤ 1 / (2 * t)))
    _ = t * A ^ 2 / 2 + B ^ 2 / (2 * t) := by ring

/-- `‖Σ_i a_i v_i‖² = Σ_{i,i'} a_i a_{i'} ⟪v_i, v_{i'}⟫`. -/
private theorem mc_norm_sum_sq {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (a : ι → ℝ) (v : ι → F) :
    ‖∑ i, a i • v i‖ ^ 2 = ∑ i, ∑ i', a i * a i' * inner ℝ (v i) (v i') := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- The bilinear form of the sphere tests against the chord data, for one pair of outgoing
steps from `j` (§45.2.4): `|∫⟪Δ_i, Δ_{i'}⟫ − ⟪U_i, U_{i'}⟫| ≤ C r r' min(1, max(r, r')/R)`. -/
private theorem mc_pair : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (R : ℝ), 1 ≤ R → R ≤ N →
    ∀ i i' j : Site N,
    |(∫ x in torusBox N, inner ℝ (sphereTest N R x i - sphereTest N R x j)
        (sphereTest N R x i' - sphereTest N R x j)) -
      inner ℝ (siteVec N i - siteVec N j) (siteVec N i' - siteVec N j)| ≤
      C * ‖siteVec N i - siteVec N j‖ * ‖siteVec N i' - siteVec N j‖ *
        min 1 (max ‖siteVec N i - siteVec N j‖ ‖siteVec N i' - siteVec N j‖ / R) := by
  obtain ⟨C₀, hC₀, hid⟩ := sphere_identities
  obtain ⟨C₁, hC₁, hpair⟩ := sphere_pair
  refine ⟨2 * C₀ + 4, by positivity, fun N _ R hR1 hRN i i' j => ?_⟩
  have hR : 0 < R := by linarith
  set U := siteVec N i - siteVec N j with hU
  set U' := siteVec N i' - siteVec N j with hU'
  set r := ‖U‖ with hr
  set r' := ‖U'‖ with hr'
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr0' : 0 ≤ r' := norm_nonneg _
  set Δ := fun x => sphereTest N R x i - sphereTest N R x j with hΔ
  set Δ' := fun x => sphereTest N R x i' - sphereTest N R x j with hΔ'
  set lam := fun x => sphereLam N R x (siteEmb j) with hlam
  have hΔc : Continuous Δ := (mc_test_cont N R i).sub (mc_test_cont N R j)
  have hΔc' : Continuous Δ' := (mc_test_cont N R i').sub (mc_test_cont N R j)
  have hlamc : Continuous lam := mc_lam_cont' N hR continuous_id continuous_const
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => (sphereLam_pos N hR _ _).le
  have hlamI : ∫ x in torusBox N, lam x = 1 := sphereLam_integral N hR _
  have hsqc : Continuous fun x => Real.sqrt (lam x) := Real.continuous_sqrt.comp hlamc
  have hD1 : ∫ x in torusBox N, ‖Δ x‖ ^ 2 ≤ r ^ 2 :=
    ((hpair N R hR1 hRN i j).1).trans (min_le_left _ _)
  have hD2 : ∫ x in torusBox N, ‖Δ' x‖ ^ 2 ≤ r' ^ 2 :=
    ((hpair N R hR1 hRN i' j).1).trans (min_le_left _ _)
  have hsq2 : ∫ x in torusBox N, Real.sqrt (lam x) ^ 2 ≤ 1 ^ 2 := by
    simp_rw [Real.sq_sqrt (hlam0 _)]; rw [hlamI]; norm_num
  -- `∫ √λ ‖Δ'‖ ≤ r'` and `∫ ‖Δ‖ ‖Δ'‖ ≤ r r'`
  have hcs1 : ∫ x in torusBox N, Real.sqrt (lam x) * ‖Δ' x‖ ≤ 1 * r' :=
    mc_int_cs N hsqc hΔc'.norm (fun x => Real.sqrt_nonneg _) (fun x => norm_nonneg _)
      zero_le_one hr0' hsq2 hD2
  have hcs2 : ∫ x in torusBox N, ‖Δ x‖ * ‖Δ' x‖ ≤ r * r' :=
    mc_int_cs N hΔc.norm hΔc'.norm (fun x => norm_nonneg _) (fun x => norm_nonneg _)
      hr0 hr0' hD1 hD2
  -- the pointwise decomposition
  have hpt : ∀ x, |inner ℝ (Δ x) (Δ' x) - lam x * inner ℝ U U'| ≤
      ‖Δ x - fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j) U‖ * ‖Δ' x‖ +
        Real.sqrt (lam x) * r *
          ‖Δ' x - fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j) U'‖ := by
    intro x
    set J := fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j) with hJ
    have hJ2 : ∀ w, ‖J w‖ ^ 2 = lam x * ‖w‖ ^ 2 := (hid N R hR1 hRN x i j).2.1
    have hpol : inner ℝ (J U) (J U') = lam x * inner ℝ U U' := by
      have h1 := hJ2 (U + U')
      rw [map_add, norm_add_sq_real, norm_add_sq_real, hJ2 U, hJ2 U'] at h1
      linear_combination h1 / 2
    have hnJ : ‖J U‖ = Real.sqrt (lam x) * r := by
      rw [← Real.sqrt_sq (norm_nonneg (J U)), hJ2 U, Real.sqrt_mul (hlam0 x),
        Real.sqrt_sq hr0]
    have gen : ∀ a b p q : EuclideanSpace ℝ (Fin 5),
        inner ℝ a b - inner ℝ p q = inner ℝ (a - p) b + inner ℝ p (b - q) := by
      intro a b p q
      rw [inner_sub_left, inner_sub_right]; ring
    have e : inner ℝ (Δ x) (Δ' x) - lam x * inner ℝ U U' =
        inner ℝ (Δ x - J U) (Δ' x) + inner ℝ (J U) (Δ' x - J U') := by
      rw [← hpol]; exact gen _ _ _ _
    rw [e, ← hnJ]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact abs_real_inner_le_norm _ _
    · exact abs_real_inner_le_norm _ _
  have hJ3 : ∀ x, ‖Δ x - fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j) U‖ ≤
      C₀ * Real.sqrt (lam x) * r ^ 2 / R := fun x => (hid N R hR1 hRN x i j).2.2
  have hJ3' : ∀ x, ‖Δ' x - fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j) U'‖ ≤
      C₀ * Real.sqrt (lam x) * r' ^ 2 / R := fun x => (hid N R hR1 hRN x i' j).2.2
  have hnJ : ∀ x, ‖fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j) U‖ =
      Real.sqrt (lam x) * r := fun x => by
    rw [← Real.sqrt_sq (norm_nonneg _), (hid N R hR1 hRN x i j).2.1 U, Real.sqrt_mul (hlam0 x),
      Real.sqrt_sq hr0]
  have hnJ' : ∀ x, ‖fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j) U'‖ =
      Real.sqrt (lam x) * r' := fun x => by
    rw [← Real.sqrt_sq (norm_nonneg _), (hid N R hR1 hRN x i j).2.1 U', Real.sqrt_mul (hlam0 x),
      Real.sqrt_sq hr0']
  -- the integral identity
  have hIc : Continuous fun x => inner ℝ (Δ x) (Δ' x) := hΔc.inner hΔc'
  have hLc : Continuous fun x => lam x * inner ℝ U U' := hlamc.mul continuous_const
  have hc : (∫ x in torusBox N, inner ℝ (Δ x) (Δ' x)) - inner ℝ U U' =
      ∫ x in torusBox N, (inner ℝ (Δ x) (Δ' x) - lam x * inner ℝ U U') := by
    rw [integral_sub (mc_integrableOn N hIc) (mc_integrableOn N hLc),
      integral_mul_const, hlamI, one_mul]
  have hc1 : Continuous fun x => Real.sqrt (lam x) * ‖Δ' x‖ := hsqc.mul hΔc'.norm
  have hc2 : Continuous fun x => ‖Δ x‖ * ‖Δ' x‖ := hΔc.norm.mul hΔc'.norm
  have hFc : Continuous fun x => |inner ℝ (Δ x) (Δ' x) - lam x * inner ℝ U U'| :=
    (hIc.sub (hlamc.mul continuous_const)).abs
  change |(∫ x in torusBox N, inner ℝ (Δ x) (Δ' x)) - inner ℝ U U'| ≤ _
  rw [hc]
  refine (abs_integral_le_integral_abs).trans ?_
  have hsl : ∀ x, Real.sqrt (lam x) * Real.sqrt (lam x) = lam x := fun x =>
    Real.mul_self_sqrt (hlam0 x)
  by_cases hmax : max r r' ≤ R
  · -- both steps within the scale `R`
    have hmin : min 1 (max r r' / R) = max r r' / R :=
      min_eq_right ((div_le_one hR).mpr hmax)
    rw [hmin]
    have hB : ∀ x, |inner ℝ (Δ x) (Δ' x) - lam x * inner ℝ U U'| ≤
        C₀ * (r ^ 2 / R) * (Real.sqrt (lam x) * ‖Δ' x‖) + C₀ * (r * r' ^ 2 / R) * lam x := by
      intro x
      refine (hpt x).trans ?_
      have h1 := mul_le_mul_of_nonneg_right (hJ3 x) (norm_nonneg (Δ' x))
      have h2 := mul_le_mul_of_nonneg_left (hJ3' x)
        (mul_nonneg (Real.sqrt_nonneg (lam x)) hr0)
      have e1 : C₀ * Real.sqrt (lam x) * r ^ 2 / R * ‖Δ' x‖ =
          C₀ * (r ^ 2 / R) * (Real.sqrt (lam x) * ‖Δ' x‖) := by ring
      have e2 : Real.sqrt (lam x) * r * (C₀ * Real.sqrt (lam x) * r' ^ 2 / R) =
          C₀ * (r * r' ^ 2 / R) * (Real.sqrt (lam x) * Real.sqrt (lam x)) := by ring
      rw [e1] at h1
      rw [e2, hsl] at h2
      linarith
    have hBc : Continuous fun x => C₀ * (r ^ 2 / R) * (Real.sqrt (lam x) * ‖Δ' x‖) +
        C₀ * (r * r' ^ 2 / R) * lam x :=
      (continuous_const.mul (hsqc.mul hΔc'.norm)).add (continuous_const.mul hlamc)
    calc ∫ x in torusBox N, |inner ℝ (Δ x) (Δ' x) - lam x * inner ℝ U U'|
        ≤ ∫ x in torusBox N, (C₀ * (r ^ 2 / R) * (Real.sqrt (lam x) * ‖Δ' x‖) +
            C₀ * (r * r' ^ 2 / R) * lam x) :=
          integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) (mc_integrableOn N hBc)
            (ae_of_all _ hB)
      _ = C₀ * (r ^ 2 / R) * (∫ x in torusBox N, Real.sqrt (lam x) * ‖Δ' x‖) +
            C₀ * (r * r' ^ 2 / R) * ∫ x in torusBox N, lam x := by
          have i1 : Continuous fun x => C₀ * (r ^ 2 / R) * (Real.sqrt (lam x) * ‖Δ' x‖) :=
            continuous_const.mul hc1
          have i2 : Continuous fun x => C₀ * (r * r' ^ 2 / R) * lam x := continuous_const.mul hlamc
          rw [integral_add (mc_integrableOn N i1) (mc_integrableOn N i2), integral_const_mul,
            integral_const_mul]
      _ ≤ C₀ * (r ^ 2 / R) * (1 * r') + C₀ * (r * r' ^ 2 / R) * 1 := by
          rw [hlamI]; gcongr
      _ ≤ (2 * C₀ + 4) * r * r' * (max r r' / R) := by
          have hm1 := le_max_left r r'
          have hm2 := le_max_right r r'
          have e : C₀ * (r ^ 2 / R) * (1 * r') + C₀ * (r * r' ^ 2 / R) * 1 =
              C₀ * r * r' * ((r + r') / R) := by ring
          rw [e]
          have h3 : (r + r') / R ≤ 2 * (max r r' / R) := by
            rw [← mul_div_assoc]; gcongr; linarith
          have h4 : 0 ≤ C₀ * r * r' := by positivity
          have h5 : 0 ≤ r * r' * (max r r' / R) := by positivity
          calc C₀ * r * r' * ((r + r') / R) ≤ C₀ * r * r' * (2 * (max r r' / R)) := by gcongr
            _ = 2 * C₀ * (r * r' * (max r r' / R)) := by ring
            _ ≤ (2 * C₀ + 4) * (r * r' * (max r r' / R)) := by gcongr; linarith
            _ = _ := by ring
  · -- a step beyond the scale `R`
    push_neg at hmax
    have hmin : min 1 (max r r' / R) = 1 :=
      min_eq_left ((one_le_div hR).mpr hmax.le)
    rw [hmin]
    have hB : ∀ x, |inner ℝ (Δ x) (Δ' x) - lam x * inner ℝ U U'| ≤
        ‖Δ x‖ * ‖Δ' x‖ + 2 * r * (Real.sqrt (lam x) * ‖Δ' x‖) + r * r' * lam x := by
      intro x
      refine (hpt x).trans ?_
      have h1 : ‖Δ x - fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j) U‖ ≤
          ‖Δ x‖ + Real.sqrt (lam x) * r := (norm_sub_le _ _).trans (by rw [hnJ x])
      have h2 : ‖Δ' x - fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j) U'‖ ≤
          ‖Δ' x‖ + Real.sqrt (lam x) * r' := (norm_sub_le _ _).trans (by rw [hnJ' x])
      have h3 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (Δ' x))
      have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.sqrt_nonneg (lam x)) hr0)
      have e : Real.sqrt (lam x) * r * (‖Δ' x‖ + Real.sqrt (lam x) * r') =
          r * (Real.sqrt (lam x) * ‖Δ' x‖) + r * r' * (Real.sqrt (lam x) * Real.sqrt (lam x)) := by
        ring
      rw [e, hsl] at h4
      nlinarith
    have hBc : Continuous fun x => ‖Δ x‖ * ‖Δ' x‖ + 2 * r * (Real.sqrt (lam x) * ‖Δ' x‖) +
        r * r' * lam x :=
      ((hΔc.norm.mul hΔc'.norm).add (continuous_const.mul (hsqc.mul hΔc'.norm))).add
        (continuous_const.mul hlamc)
    calc ∫ x in torusBox N, |inner ℝ (Δ x) (Δ' x) - lam x * inner ℝ U U'|
        ≤ ∫ x in torusBox N, (‖Δ x‖ * ‖Δ' x‖ + 2 * r * (Real.sqrt (lam x) * ‖Δ' x‖) +
            r * r' * lam x) :=
          integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) (mc_integrableOn N hBc)
            (ae_of_all _ hB)
      _ = (∫ x in torusBox N, ‖Δ x‖ * ‖Δ' x‖) +
            2 * r * (∫ x in torusBox N, Real.sqrt (lam x) * ‖Δ' x‖) +
            r * r' * ∫ x in torusBox N, lam x := by
          have i1 : Continuous fun x => 2 * r * (Real.sqrt (lam x) * ‖Δ' x‖) :=
            continuous_const.mul hc1
          have i2 : Continuous fun x => r * r' * lam x := continuous_const.mul hlamc
          have i3 : Continuous fun x => ‖Δ x‖ * ‖Δ' x‖ + 2 * r * (Real.sqrt (lam x) * ‖Δ' x‖) :=
            hc2.add i1
          rw [integral_add (mc_integrableOn N i3) (mc_integrableOn N i2),
            integral_add (mc_integrableOn N hc2) (mc_integrableOn N i1),
            integral_const_mul, integral_const_mul]
      _ ≤ r * r' + 2 * r * (1 * r') + r * r' * 1 := by
          rw [hlamI]; gcongr
      _ ≤ (2 * C₀ + 4) * r * r' * 1 := by
          have : 0 ≤ C₀ * r * r' := by positivity
          nlinarith

/-- `Q(r) = r² p(r)` at `r > 0`. -/
private theorem mc_fsQ_pos {β b r : ℝ} (hr : 0 < r) :
    fsQ β b r = r ^ 2 * movePsi β (Real.logb 2 r - b) := by
  unfold fsQ fsPsi movePsi
  rw [if_pos hr]

/-- The radius `R_*` of §45.2.4 with `w_b(R_*) = e` exists for every `e > 0`. -/
private theorem mc_Rstar {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ Real.log 2 / 32) (b : ℝ) {e : ℝ}
    (he : 0 < e) : ∃ Rs : ℝ, 0 < Rs ∧ fsQ β b Rs = e := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a := Real.sqrt (2 * e / β) with ha
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hQa : fsQ β b a ≤ e := by
    rw [mc_fsQ_pos ha0]
    unfold movePsi
    have h1 : Real.exp (-(β * |Real.logb 2 a - b|)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := abs_nonneg (Real.logb 2 a - b); nlinarith)
    have h2 : a ^ 2 = 2 * e / β := Real.sq_sqrt (by positivity)
    calc a ^ 2 * (β / 2 * Real.exp (-(β * |Real.logb 2 a - b|))) ≤ a ^ 2 * (β / 2 * 1) := by
          gcongr
      _ = e := by rw [h2]; field_simp
  have hQa0 : 0 < fsQ β b a := by
    rw [mc_fsQ_pos ha0]; unfold movePsi; positivity
  set K := max 1 (e / fsQ β b a) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hγ : β / Real.log 2 ≤ 1 := by
    rw [div_le_one hl]; linarith
  have hQc : e ≤ fsQ β b (K * a) := by
    have h1 := (fsQ_ratio (b := b) hβ ha0 hK1).1
    have h2 : K ≤ K ^ (2 - β / Real.log 2) := by
      calc K = K ^ (1 : ℝ) := (Real.rpow_one K).symm
        _ ≤ K ^ (2 - β / Real.log 2) := Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
    have h3 : e ≤ K * fsQ β b a := by
      have := le_max_right 1 (e / fsQ β b a)
      rw [← hK, div_le_iff₀ hQa0] at this
      linarith
    nlinarith
  have hac : a ≤ K * a := le_mul_of_one_le_left ha0.le hK1
  have hcont : ContinuousOn (fsQ β b) (Set.Icc a (K * a)) := by
    have hg : ContinuousOn (fun r : ℝ => r ^ 2 * (β / 2 *
        Real.exp (-(β * |Real.log r / Real.log 2 - b|)))) (Set.Icc a (K * a)) := by
      have hlog : ContinuousOn Real.log (Set.Icc a (K * a)) :=
        Real.continuousOn_log.mono fun r hr => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact (lt_of_lt_of_le ha0 hr.1).ne'
      refine (continuousOn_id.pow 2).mul (continuousOn_const.mul ?_)
      refine Real.continuous_exp.comp_continuousOn ?_
      exact ((continuousOn_const.mul (((hlog.div_const _).sub continuousOn_const).abs)).neg)
    refine hg.congr fun r hr => ?_
    have hr0 : 0 < r := lt_of_lt_of_le ha0 hr.1
    rw [mc_fsQ_pos hr0]
    unfold movePsi
    rw [Real.logb]
  obtain ⟨R, hR, hRe⟩ := intermediate_value_Icc hac hcont ⟨hQa, hQc⟩
  exact ⟨R, lt_of_lt_of_le ha0 hR.1, hRe⟩

/-- `v A(r) ≤ 2(v^{1/2} + v^{3/2})` for `v = (w_b(r)/w_b(R_*))^{1/2}`, `γ ≤ 1/32`. -/
private theorem mc_vA {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ Real.log 2 / 32) (b : ℝ) {Rs r : ℝ}
    (hRs : 0 < Rs) (hr : 0 < r) (hQRs : 0 < fsQ β b Rs) :
    Real.sqrt (fsQ β b r / fsQ β b Rs) *
        ((r / Rs) ^ ((1 : ℝ) / 8) + (Rs / r) ^ ((1 : ℝ) / 8)) ≤
      2 * (Real.sqrt (Real.sqrt (fsQ β b r / fsQ β b Rs)) +
        Real.sqrt (fsQ β b r / fsQ β b Rs) * Real.sqrt (Real.sqrt (fsQ β b r / fsQ β b Rs))) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ : β / Real.log 2 ≤ 3 / 2 := by
    rw [div_le_iff₀ hl]; linarith
  set q := fsQ β b r / fsQ β b Rs with hq
  have hQr : 0 < fsQ β b r := by rw [mc_fsQ_pos hr]; unfold movePsi; positivity
  have hq0 : 0 < q := div_pos hQr hQRs
  set v := Real.sqrt q with hv
  have hv0 : 0 < v := Real.sqrt_pos.mpr hq0
  set u := Real.sqrt v with hu
  have hu0 : 0 < u := Real.sqrt_pos.mpr hv0
  have hu4 : u ^ 4 = q := by
    rw [hu, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hv0.le, hv, Real.sq_sqrt hq0.le]
  have hvu : v = u ^ 2 := by rw [hu, Real.sq_sqrt hv0.le]
  -- `(x^{1/8})^4 = x^{1/2}`
  have h8 : ∀ x : ℝ, 0 < x → (x ^ ((1 : ℝ) / 8)) ^ 4 = x ^ ((1 : ℝ) / 2) := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  rcases le_total Rs r with hle | hlt
  · -- `r ≥ R_*`
    set x := r / Rs with hx
    have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hRs, one_mul]; exact hle
    have hx0 : 0 < x := by linarith
    have hrat := (fsQ_ratio (b := b) hβ hRs hx1).1
    rw [show x * Rs = r by rw [hx]; field_simp] at hrat
    have hqx : x ^ ((1 : ℝ) / 2) ≤ q := by
      rw [hq, le_div_iff₀ hQRs]
      refine le_trans ?_ hrat
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
        hQRs.le
    have hx8 : x ^ ((1 : ℝ) / 8) ≤ u := by
      have h0 : 0 ≤ x ^ ((1 : ℝ) / 8) := Real.rpow_nonneg hx0.le _
      rw [← pow_le_pow_iff_left₀ h0 hu0.le (by norm_num : (4 : ℕ) ≠ 0), h8 x hx0, hu4]
      exact hqx
    have hinv : (Rs / r) ^ ((1 : ℝ) / 8) ≤ x ^ ((1 : ℝ) / 8) := by
      have h1 : Rs / r ≤ 1 := by rw [div_le_one hr]; exact hle
      calc (Rs / r) ^ ((1 : ℝ) / 8) ≤ 1 := Real.rpow_le_one (by positivity) h1 (by norm_num)
        _ ≤ x ^ ((1 : ℝ) / 8) := Real.one_le_rpow hx1 (by norm_num)
    calc v * (x ^ ((1 : ℝ) / 8) + (Rs / r) ^ ((1 : ℝ) / 8)) ≤ v * (2 * u) := by
          gcongr; linarith
      _ ≤ 2 * (u + v * u) := by nlinarith
  · -- `r < R_*`
    set y := Rs / r with hy
    have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ hr, one_mul]; exact hlt
    have hy0 : 0 < y := by linarith
    have hrat := (fsQ_ratio (b := b) hβ hr hy1).1
    rw [show y * r = Rs by rw [hy]; field_simp] at hrat
    have hqy : q * y ^ ((1 : ℝ) / 2) ≤ 1 := by
      rw [hq, div_mul_eq_mul_div, div_le_one hQRs]
      refine le_trans ?_ hrat
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))
        hQr.le
    have hy8 : u * y ^ ((1 : ℝ) / 8) ≤ 1 := by
      have h0 : 0 ≤ u * y ^ ((1 : ℝ) / 8) := mul_nonneg hu0.le (Real.rpow_nonneg hy0.le _)
      rw [← pow_le_pow_iff_left₀ h0 zero_le_one (by norm_num : (4 : ℕ) ≠ 0), mul_pow, h8 y hy0,
        hu4, one_pow]
      exact hqy
    have hinv : (r / Rs) ^ ((1 : ℝ) / 8) ≤ y ^ ((1 : ℝ) / 8) := by
      have h1 : r / Rs ≤ 1 := by rw [div_le_one hRs]; exact hlt
      calc (r / Rs) ^ ((1 : ℝ) / 8) ≤ 1 := Real.rpow_le_one (by positivity) h1 (by norm_num)
        _ ≤ y ^ ((1 : ℝ) / 8) := Real.one_le_rpow hy1 (by norm_num)
    have hy80 : 0 ≤ y ^ ((1 : ℝ) / 8) := Real.rpow_nonneg hy0.le _
    calc v * ((r / Rs) ^ ((1 : ℝ) / 8) + y ^ ((1 : ℝ) / 8)) ≤ v * (2 * y ^ ((1 : ℝ) / 8)) := by
          gcongr; linarith
      _ = 2 * u * (u * y ^ ((1 : ℝ) / 8)) := by rw [hvu]; ring
      _ ≤ 2 * u * 1 := by gcongr
      _ ≤ 2 * (u + v * u) := by nlinarith

/-- `∫‖Σ_i a_i Δ_i‖² = Σ_{i,i'} a_i a_{i'} ∫⟪Δ_i, Δ_{i'}⟫` for the sphere tests. -/
private theorem mc_int_expand (N : ℕ) [NeZero N] (R : ℝ) (a : Site N → ℝ) (j : Site N) :
    ∫ x in torusBox N, ‖∑ i, a i • (sphereTest N R x i - sphereTest N R x j)‖ ^ 2 =
      ∑ i, ∑ i', a i * a i' * ∫ x in torusBox N,
        inner ℝ (sphereTest N R x i - sphereTest N R x j)
          (sphereTest N R x i' - sphereTest N R x j) := by
  have hc : ∀ i i' : Site N, Continuous fun x => a i * a i' *
      inner ℝ (sphereTest N R x i - sphereTest N R x j)
        (sphereTest N R x i' - sphereTest N R x j) := fun i i' =>
    continuous_const.mul (((mc_test_cont N R i).sub (mc_test_cont N R j)).inner
      ((mc_test_cont N R i').sub (mc_test_cont N R j)))
  simp_rw [mc_norm_sum_sq]
  rw [integral_finsetSum _ fun i _ =>
    mc_integrableOn N (continuous_finsetSum _ fun i' _ => hc i i')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun i' _ => mc_integrableOn N (hc i i')]
  exact Finset.sum_congr rfl fun i' _ => integral_const_mul _ _

/-- `Σ_k w_k Σ_{i,i'} P_i P_{i'} X_{k,i,i'} = Σ_{i,i'} P_i P_{i'} Σ_k w_k X_{k,i,i'}`. -/
private theorem mc_rearr {ι : Type*} [Fintype ι] (K : Finset ℕ) (w : ℕ → ℝ) (P : ι → ℝ)
    (X : ℕ → ι → ι → ℝ) :
    ∑ k ∈ K, w k * ∑ i, ∑ i', P i * P i' * X k i i' =
      ∑ i, ∑ i', P i * P i' * ∑ k ∈ K, w k * X k i i' := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `Σ_{i,i'} P_i P_{i'} a_i a_{i'} = (Σ_i P_i a_i)²`. -/
private theorem mc_sq_sum {ι : Type*} [Fintype ι] (P a : ι → ℝ) :
    ∑ i, ∑ i', P i * P i' * (a i * a i') = (∑ i, P i * a i) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  ring

/-- `min(r², C x) ≤ max(C, 1) min(r², x)` for `x ≥ 0`. -/
private theorem mc_min_le {a x C : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    min a (C * x) ≤ max C 1 * min a x := by
  rcases le_total a x with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_mul_of_one_le_left ha (le_max_right _ _))
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)

/-- (45.20) [eq:FL11] at one row, for any index set `𝒦 ⊂ {1, …, m − 1}`. -/
theorem move_centroid_row : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (β : ℝ), 0 < β →
    β ≤ Real.log 2 / 32 → ∀ (m : ℕ) (b : ℝ), (2 : ℝ) ^ m ≤ N →
    ∀ (S : Matrix (Site N) (Site N) ℂ) (j : Site N) (𝒦 : Finset ℕ), 𝒦 ⊆ Finset.Ioo 0 m →
    ∑ k ∈ 𝒦, moveW β m b k * ((∫ x in torusBox N,
        ‖∑ i, scatP S j i • (sphereTest N (2 ^ k) x i - sphereTest N (2 ^ k) x j)‖ ^ 2) -
      ‖∑ i, scatP S j i • (siteVec N i - siteVec N j)‖ ^ 2) ≤
      C * fsE S β b j * Real.sqrt (fsL S β b j / Real.sqrt (fsE S β b j)) := by
  obtain ⟨Cs, hCs, hsums⟩ := move_sums
  obtain ⟨Cp, hCp, hpair⟩ := mc_pair
  obtain ⟨C₁, hC₁, hsph⟩ := kernel_shift_sphere
  refine ⟨16 * (max C₁ 1 * Cs + Cp * Cs), by positivity,
    fun N _ β hβ hβ' m b hmN S j 𝒦 h𝒦 => ?_⟩
  set Cl := max C₁ 1 * Cs with hCl
  set Ch := Cp * Cs with hCh
  have hCl0 : 0 ≤ Cl := by positivity
  have hCh0 : 0 ≤ Ch := by positivity
  have hW : ∀ i k, 0 ≤ scatW S i k := fun i k => sq_nonneg _
  have hα0 : 0 ≤ scatAlpha S j := Finset.sum_nonneg fun k _ => hW j k
  set P : Site N → ℝ := fun i => scatP S j i with hP
  have hP0 : ∀ i, 0 ≤ P i := fun i => div_nonneg (hW j i) hα0
  have hPs : ∑ i, P i ≤ 1 := by
    simp only [hP, scatP]
    rw [← Finset.sum_div]
    rcases hα0.eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_one h]; exact le_of_eq rfl
  set r : Site N → ℝ := fun i => ‖siteVec N i - siteVec N j‖ with hr
  have hr0 : ∀ i, 0 ≤ r i := fun i => norm_nonneg _
  set p : ℝ → ℝ := fun x => movePsi β (Real.logb 2 x - b) with hp
  have hp0 : ∀ x, 0 ≤ p x := fun x => by simp only [hp]; unfold movePsi; positivity
  set Aof : ℝ → ℝ → ℝ := fun Rs x => (x / Rs) ^ ((1 : ℝ) / 8) + (Rs / x) ^ ((1 : ℝ) / 8)
    with hAof
  have hA0 : ∀ Rs x, 0 < Rs → 0 < x → 0 ≤ Aof Rs x := fun Rs x hRs hx => by
    simp only [hAof]; positivity
  set T : ℝ → Site N → ℝ := fun Rs i =>
    if 0 < r i then r i * Real.sqrt (p (r i)) * Aof Rs (r i) else 0 with hT
  have hT0 : ∀ Rs, 0 < Rs → ∀ i, 0 ≤ T Rs i := fun Rs hRs i => by
    simp only [hT]
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (hr0 i) (Real.sqrt_nonneg _)) (hA0 Rs _ hRs h)
    · exact le_rfl
  have hω0 : ∀ k, 0 ≤ moveW β m b k := mc_w_nonneg hβ m b
  have hk : ∀ k ∈ 𝒦, 0 < k ∧ k < m := fun k hk => Finset.mem_Ioo.mp (h𝒦 hk)
  have hRk : ∀ k ∈ 𝒦, (1 : ℝ) ≤ 2 ^ k ∧ (2 : ℝ) ^ k ≤ N := fun k hk' => by
    refine ⟨one_le_pow₀ (by norm_num), le_trans ?_ hmN⟩
    exact pow_le_pow_right₀ (by norm_num) (hk k hk').2.le
  -- the pair quantities
  set Ik : ℕ → Site N → Site N → ℝ := fun k i i' => ∫ x in torusBox N,
    inner ℝ (sphereTest N (2 ^ k) x i - sphereTest N (2 ^ k) x j)
      (sphereTest N (2 ^ k) x i' - sphereTest N (2 ^ k) x j) with hIk
  set nk : ℕ → Site N → ℝ := fun k i => Real.sqrt (∫ x in torusBox N,
    ‖sphereTest N (2 ^ k) x i - sphereTest N (2 ^ k) x j‖ ^ 2) with hnk
  have hD : ∀ k, (∫ x in torusBox N,
      ‖∑ i, scatP S j i • (sphereTest N (2 ^ k) x i - sphereTest N (2 ^ k) x j)‖ ^ 2) -
      ‖∑ i, scatP S j i • (siteVec N i - siteVec N j)‖ ^ 2 =
      ∑ i, ∑ i', P i * P i' *
        (Ik k i i' - inner ℝ (siteVec N i - siteVec N j) (siteVec N i' - siteVec N j)) := by
    intro k
    rw [mc_int_expand, mc_norm_sum_sq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i' _ => ?_
    ring
  have hIn : ∀ k ∈ 𝒦, ∀ i i', Ik k i i' ≤ nk k i * nk k i' := by
    intro k hk' i i'
    have hc : ∀ i : Site N, Continuous fun x =>
        sphereTest N (2 ^ k) x i - sphereTest N (2 ^ k) x j := fun i =>
      (mc_test_cont N _ i).sub (mc_test_cont N _ j)
    have hsq : ∀ i : Site N, ∫ x in torusBox N,
        ‖sphereTest N (2 ^ k) x i - sphereTest N (2 ^ k) x j‖ ^ 2 = nk k i ^ 2 := fun i => by
      simp only [hnk]
      rw [Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
    calc Ik k i i' ≤ ∫ x in torusBox N,
          ‖sphereTest N (2 ^ k) x i - sphereTest N (2 ^ k) x j‖ *
            ‖sphereTest N (2 ^ k) x i' - sphereTest N (2 ^ k) x j‖ :=
          integral_mono (mc_integrableOn N ((hc i).inner (hc i')))
            (mc_integrableOn N ((hc i).norm.mul (hc i').norm))
            fun x => real_inner_le_norm _ _
      _ ≤ nk k i * nk k i' :=
          mc_int_cs N (hc i).norm (hc i').norm (fun x => norm_nonneg _) (fun x => norm_nonneg _)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (le_of_eq (hsq i)) (le_of_eq (hsq i'))
  have hn2 : ∀ k ∈ 𝒦, ∀ i, nk k i ^ 2 ≤
      max C₁ 1 * min (r i ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r i / 2 ^ k))) := by
    intro k hk' i
    simp only [hnk]
    rw [Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
    refine ((hsph N (2 ^ k) (hRk k hk').1 (hRk k hk').2 i j).1).trans ?_
    rw [mul_assoc]
    refine mc_min_le (sq_nonneg _) (mul_nonneg (sq_nonneg _) ?_)
    have := Real.posLog_nonneg (x := r i / 2 ^ k); linarith
  -- the main inequality at every scale `R_* > 0`
  have hmain : ∀ Rs : ℝ, 0 < Rs →
      ∑ k ∈ 𝒦, moveW β m b k * ((∫ x in torusBox N,
          ‖∑ i, scatP S j i • (sphereTest N (2 ^ k) x i - sphereTest N (2 ^ k) x j)‖ ^ 2) -
        ‖∑ i, scatP S j i • (siteVec N i - siteVec N j)‖ ^ 2) ≤
      (Cl + Ch) * (∑ i, P i * T Rs i) ^ 2 := by
    intro Rs hRs
    obtain ⟨hs1, hs2⟩ := hsums β hβ hβ' m b Rs hRs
    simp_rw [hD]
    rw [← Finset.sum_filter_add_sum_filter_not 𝒦 (fun k => (2 : ℝ) ^ k ≤ Rs)]
    rw [mc_rearr, mc_rearr]
    have hsumPT := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      mul_nonneg (hP0 i) (hT0 Rs hRs i)
    -- the indices `R_k ≤ R_*`
    have hlow : ∑ i, ∑ i', P i * P i' * ∑ k ∈ 𝒦.filter (fun k => (2 : ℝ) ^ k ≤ Rs),
        moveW β m b k * (Ik k i i' -
          inner ℝ (siteVec N i - siteVec N j) (siteVec N i' - siteVec N j)) ≤
        Cl * (∑ i, P i * T Rs i) ^ 2 := by
      set KL := 𝒦.filter (fun k => (2 : ℝ) ^ k ≤ Rs) with hKL
      set sk : Site N → ℝ := fun i => Real.sqrt (∑ k ∈ KL, moveW β m b k * nk k i ^ 2) with hsk
      have hdrop : ∀ i i', ∑ k ∈ KL, moveW β m b k * (Ik k i i' -
            inner ℝ (siteVec N i - siteVec N j) (siteVec N i' - siteVec N j)) =
          (∑ k ∈ KL, moveW β m b k * Ik k i i') -
            (∑ k ∈ KL, moveW β m b k) *
              inner ℝ (siteVec N i - siteVec N j) (siteVec N i' - siteVec N j) := by
        intro i i'
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hdrop, mul_sub, Finset.sum_sub_distrib]
      have hU : 0 ≤ ∑ i, ∑ i', P i * P i' * ((∑ k ∈ KL, moveW β m b k) *
          inner ℝ (siteVec N i - siteVec N j) (siteVec N i' - siteVec N j)) := by
        have e : ∑ i, ∑ i', P i * P i' * ((∑ k ∈ KL, moveW β m b k) *
            inner ℝ (siteVec N i - siteVec N j) (siteVec N i' - siteVec N j)) =
            (∑ k ∈ KL, moveW β m b k) * ‖∑ i, P i • (siteVec N i - siteVec N j)‖ ^ 2 := by
          rw [mc_norm_sum_sq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i' _ => by ring
        rw [e]
        exact mul_nonneg (Finset.sum_nonneg fun k _ => hω0 k) (sq_nonneg _)
      have hcs : ∀ i i', ∑ k ∈ KL, moveW β m b k * Ik k i i' ≤ sk i * sk i' := by
        intro i i'
        calc ∑ k ∈ KL, moveW β m b k * Ik k i i'
            ≤ ∑ k ∈ KL, moveW β m b k * nk k i * nk k i' := by
              refine Finset.sum_le_sum fun k hkK => ?_
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (hIn k (Finset.mem_filter.mp hkK).1 i i') (hω0 k)
          _ ≤ sk i * sk i' := mc_wcs KL _ _ _ fun k _ => hω0 k
      have hsT : ∀ i, sk i ≤ Real.sqrt Cl * T Rs i := by
        intro i
        have hsum : ∑ k ∈ KL, moveW β m b k * nk k i ^ 2 ≤
            max C₁ 1 * ∑ k ∈ KL, moveW β m b k *
              min (r i ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r i / 2 ^ k))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hkK => ?_
          have := hn2 k (Finset.mem_filter.mp hkK).1 i
          calc moveW β m b k * nk k i ^ 2 ≤ moveW β m b k * (max C₁ 1 *
              min (r i ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r i / 2 ^ k)))) :=
                mul_le_mul_of_nonneg_left this (hω0 k)
            _ = _ := by ring
        have hmin0 : ∀ k, 0 ≤ moveW β m b k *
            min (r i ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r i / 2 ^ k))) := fun k =>
          mul_nonneg (hω0 k) (le_min (sq_nonneg _) (mul_nonneg (sq_nonneg _)
            (by have := Real.posLog_nonneg (x := r i / 2 ^ k); linarith)))
        have hsub : KL ⊆ (Finset.Ioo 0 m).filter (fun k => (2 : ℝ) ^ k ≤ Rs) := by
          intro k hkK
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hkK
          exact Finset.mem_filter.mpr ⟨h𝒦 h1, h2⟩
        rcases (hr0 i).eq_or_lt with h0 | hpos
        · -- `r = 0`: every `n_{k,i}` vanishes
          have hz : ∑ k ∈ KL, moveW β m b k * nk k i ^ 2 ≤ 0 := by
            refine hsum.trans ?_
            have : ∀ k ∈ KL, moveW β m b k *
                min (r i ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r i / 2 ^ k))) ≤ 0 :=
              fun k _ => by
                rw [← h0]
                have h1 : min ((0 : ℝ) ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (0 / 2 ^ k))) ≤
                    0 :=
                  (min_le_left _ _).trans (by norm_num)
                exact mul_nonpos_of_nonneg_of_nonpos (hω0 k) h1
            have := Finset.sum_nonpos this
            nlinarith [le_max_right C₁ 1]
          have : sk i = 0 := by
            simp only [hsk]
            exact Real.sqrt_eq_zero'.mpr hz
          rw [this]
          exact mul_nonneg (Real.sqrt_nonneg _) (hT0 Rs hRs i)
        · have h1 := hs1 (r i) hpos
          have h2 : ∑ k ∈ KL, moveW β m b k *
              min (r i ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r i / 2 ^ k))) ≤
              Cs * r i ^ 2 * p (r i) * Aof Rs (r i) ^ 2 :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hmin0 k).trans h1
          have hTi : T Rs i = r i * Real.sqrt (p (r i)) * Aof Rs (r i) := by
            simp only [hT]; rw [if_pos hpos]
          have hT2 : T Rs i ^ 2 = r i ^ 2 * p (r i) * Aof Rs (r i) ^ 2 := by
            rw [hTi, mul_pow, mul_pow, Real.sq_sqrt (hp0 _)]
          have h3 : ∑ k ∈ KL, moveW β m b k * nk k i ^ 2 ≤ Cl * T Rs i ^ 2 := by
            rw [hT2, hCl]
            calc _ ≤ max C₁ 1 * ∑ k ∈ KL, moveW β m b k *
                min (r i ^ 2) (((2 : ℝ) ^ k) ^ 2 * (1 + Real.posLog (r i / 2 ^ k))) := hsum
              _ ≤ max C₁ 1 * (Cs * r i ^ 2 * p (r i) * Aof Rs (r i) ^ 2) := by
                  gcongr
              _ = _ := by ring
          calc sk i ≤ Real.sqrt (Cl * T Rs i ^ 2) := Real.sqrt_le_sqrt h3
            _ = Real.sqrt Cl * T Rs i := by
                rw [Real.sqrt_mul hCl0, Real.sqrt_sq (hT0 Rs hRs i)]
      have hsk0 : ∀ i, 0 ≤ sk i := fun i => Real.sqrt_nonneg _
      calc (∑ i, ∑ i', P i * P i' * ∑ k ∈ KL, moveW β m b k * Ik k i i') -
            ∑ i, ∑ i', P i * P i' * ((∑ k ∈ KL, moveW β m b k) *
              inner ℝ (siteVec N i - siteVec N j) (siteVec N i' - siteVec N j))
          ≤ ∑ i, ∑ i', P i * P i' * (sk i * sk i') := by
            refine (sub_le_self _ hU).trans ?_
            exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ =>
              mul_le_mul_of_nonneg_left (hcs i i') (mul_nonneg (hP0 i) (hP0 i'))
        _ = (∑ i, P i * sk i) ^ 2 := mc_sq_sum P sk
        _ ≤ (∑ i, P i * (Real.sqrt Cl * T Rs i)) ^ 2 := by
            refine pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hP0 i) (hsk0 i))
              (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsT i) (hP0 i)) 2
        _ = Cl * (∑ i, P i * T Rs i) ^ 2 := by
            have e : ∑ i, P i * (Real.sqrt Cl * T Rs i) = Real.sqrt Cl * ∑ i, P i * T Rs i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
            rw [e, mul_pow, Real.sq_sqrt hCl0]
    -- the indices `R_k > R_*`
    have hhigh : ∑ i, ∑ i', P i * P i' * ∑ k ∈ 𝒦.filter (fun k => ¬ (2 : ℝ) ^ k ≤ Rs),
        moveW β m b k * (Ik k i i' -
          inner ℝ (siteVec N i - siteVec N j) (siteVec N i' - siteVec N j)) ≤
        Ch * (∑ i, P i * T Rs i) ^ 2 := by
      set KH := 𝒦.filter (fun k => ¬ (2 : ℝ) ^ k ≤ Rs) with hKH
      have hpairs : ∀ i i', ∑ k ∈ KH, moveW β m b k * (Ik k i i' -
          inner ℝ (siteVec N i - siteVec N j) (siteVec N i' - siteVec N j)) ≤
          Ch * (T Rs i * T Rs i') := by
        intro i i'
        have hmin0 : ∀ k, 0 ≤ moveW β m b k * min 1 (max (r i) (r i') / 2 ^ k) := fun k =>
          mul_nonneg (hω0 k) (le_min zero_le_one
            (div_nonneg (le_max_of_le_left (hr0 i)) (by positivity)))
        have h1 : ∑ k ∈ KH, moveW β m b k * (Ik k i i' -
            inner ℝ (siteVec N i - siteVec N j) (siteVec N i' - siteVec N j)) ≤
            Cp * r i * r i' * ∑ k ∈ KH, moveW β m b k * min 1 (max (r i) (r i') / 2 ^ k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hkK => ?_
          have hk' := (Finset.mem_filter.mp hkK).1
          have hb := hpair N (2 ^ k) (hRk k hk').1 (hRk k hk').2 i i' j
          calc moveW β m b k * (Ik k i i' -
                inner ℝ (siteVec N i - siteVec N j) (siteVec N i' - siteVec N j))
              ≤ moveW β m b k * (Cp * r i * r i' * min 1 (max (r i) (r i') / 2 ^ k)) :=
                mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) (hω0 k)
            _ = _ := by ring
        refine h1.trans ?_
        rcases (hr0 i).eq_or_lt with h0 | hpos
        · rw [← h0]; simp only [mul_zero, zero_mul]
          exact mul_nonneg hCh0 (mul_nonneg (hT0 Rs hRs i) (hT0 Rs hRs i'))
        rcases (hr0 i').eq_or_lt with h0' | hpos'
        · rw [← h0']; simp only [mul_zero, zero_mul]
          exact mul_nonneg hCh0 (mul_nonneg (hT0 Rs hRs i) (hT0 Rs hRs i'))
        have hsub : KH ⊆ (Finset.Ioo 0 m).filter (fun k => Rs < (2 : ℝ) ^ k) := by
          intro k hkK
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hkK
          exact Finset.mem_filter.mpr ⟨h𝒦 h1, not_le.mp h2⟩
        have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hmin0 k).trans
          (hs2 (r i) (r i') hpos hpos')
        have hTi : T Rs i = r i * Real.sqrt (p (r i)) * Aof Rs (r i) := by
          simp only [hT]; rw [if_pos hpos]
        have hTi' : T Rs i' = r i' * Real.sqrt (p (r i')) * Aof Rs (r i') := by
          simp only [hT]; rw [if_pos hpos']
        calc Cp * r i * r i' * ∑ k ∈ KH, moveW β m b k * min 1 (max (r i) (r i') / 2 ^ k)
            ≤ Cp * r i * r i' * (Cs * Real.sqrt (p (r i) * p (r i')) * Aof Rs (r i) *
                Aof Rs (r i')) := by
              gcongr
          _ = Ch * (T Rs i * T Rs i') := by
              rw [hTi, hTi', hCh, Real.sqrt_mul (hp0 _)]; ring
      calc ∑ i, ∑ i', P i * P i' * ∑ k ∈ KH, moveW β m b k * (Ik k i i' -
            inner ℝ (siteVec N i - siteVec N j) (siteVec N i' - siteVec N j))
          ≤ ∑ i, ∑ i', P i * P i' * (Ch * (T Rs i * T Rs i')) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ =>
              mul_le_mul_of_nonneg_left (hpairs i i') (mul_nonneg (hP0 i) (hP0 i'))
        _ = Ch * (∑ i, P i * T Rs i) ^ 2 := by
            rw [← mc_sq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i' _ => by ring
    linarith
  -- the row energy `e_j^ψ` and the closing step
  have hfsE : fsE S β b j = ∑ i, P i * fsQ β b (r i) := by
    unfold fsE
    exact Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
  have hfsL : fsL S β b j = ∑ i, P i * Real.sqrt (fsQ β b (r i)) := by
    unfold fsL
    exact Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
  have hQ0 : ∀ x, 0 ≤ fsQ β b x := fun x => by
    unfold fsQ fsPsi; split_ifs <;> positivity
  have he0 : 0 ≤ fsE S β b j := by
    rw [hfsE]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hP0 i) (hQ0 _)
  rcases he0.eq_or_lt with he | he
  · -- zero moment: every outgoing step with positive weight has length zero
    have hPT : ∑ i, P i * T 1 i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hz : P i * fsQ β b (r i) = 0 := by
        have h := he.symm
        rw [hfsE] at h
        exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hP0 i) (hQ0 _)).mp h i
          (Finset.mem_univ i)
      by_cases hpos : 0 < r i
      · have hQ : 0 < fsQ β b (r i) := by
          rw [mc_fsQ_pos hpos]; unfold movePsi; positivity
        rw [(mul_eq_zero.mp hz).resolve_right hQ.ne', zero_mul]
      · simp only [hT, if_neg hpos, mul_zero]
    have := hmain 1 one_pos
    rw [hPT] at this
    rw [← he]
    simpa using this
  · obtain ⟨Rs, hRs, hRse⟩ := mc_Rstar hβ hβ' b he
    set e := fsE S β b j with he_def
    have hm := hmain Rs hRs
    set v : Site N → ℝ := fun i => Real.sqrt (fsQ β b (r i) / e) with hv
    have hv0 : ∀ i, 0 ≤ v i := fun i => Real.sqrt_nonneg _
    have hse : 0 < Real.sqrt e := Real.sqrt_pos.mpr he
    -- `T_i ≤ 2 √e (v_i^{1/2} + v_i^{3/2})`
    have hTv : ∀ i, T Rs i ≤ 2 * Real.sqrt e * (Real.sqrt (v i) + v i * Real.sqrt (v i)) := by
      intro i
      by_cases hpos : 0 < r i
      · have hTi : T Rs i = r i * Real.sqrt (p (r i)) * Aof Rs (r i) := by
          simp only [hT]; rw [if_pos hpos]
        have hrp : r i * Real.sqrt (p (r i)) = Real.sqrt e * v i := by
          simp only [hv]
          rw [Real.sqrt_div (hQ0 _), mc_fsQ_pos hpos, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (hr0 i)]
          field_simp
          rfl
        have hvA := mc_vA hβ hβ' b hRs hpos (by rw [hRse]; exact he)
        rw [hRse] at hvA
        rw [hTi, hrp, mul_assoc]
        calc Real.sqrt e * (v i * Aof Rs (r i)) ≤
            Real.sqrt e * (2 * (Real.sqrt (v i) + v i * Real.sqrt (v i))) := by
              gcongr
          _ = _ := by ring
      · simp only [hT, if_neg hpos]
        have := hv0 i
        positivity
    -- the moments `Σ P v = ξ`, `Σ P v² = 1`
    have hPv2 : ∑ i, P i * v i ^ 2 = 1 := by
      simp only [hv]
      simp_rw [Real.sq_sqrt (div_nonneg (hQ0 _) he.le)]
      have : ∑ i, P i * (fsQ β b (r i) / e) = (∑ i, P i * fsQ β b (r i)) / e := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, ← hfsE, div_self he.ne']
    set ξ := fsL S β b j / Real.sqrt e with hξ
    have hPv : ∑ i, P i * v i = ξ := by
      rw [hξ, hfsL, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hv]
      rw [Real.sqrt_div (hQ0 _)]; ring
    have hξ0 : 0 ≤ ξ := by rw [← hPv]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hP0 i) (hv0 i)
    have hξ1 : ξ ≤ 1 := by
      have := mc_wcs Finset.univ P (fun _ => 1) v fun i _ => hP0 i
      simp only [one_pow, mul_one] at this
      rw [hPv, hPv2, Real.sqrt_one, mul_one] at this
      calc ξ ≤ Real.sqrt (∑ i, P i) := this
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hPs
        _ = 1 := Real.sqrt_one
    have hS1 : ∑ i, P i * Real.sqrt (v i) ≤ Real.sqrt ξ := by
      have := mc_wcs Finset.univ P (fun _ => 1) (fun i => Real.sqrt (v i)) fun i _ => hP0 i
      simp only [one_pow, mul_one] at this
      simp_rw [Real.sq_sqrt (hv0 _)] at this
      rw [hPv] at this
      calc ∑ i, P i * Real.sqrt (v i) ≤ Real.sqrt (∑ i, P i) * Real.sqrt ξ := this
        _ ≤ 1 * Real.sqrt ξ := by
            gcongr
            calc Real.sqrt (∑ i, P i) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hPs
              _ = 1 := Real.sqrt_one
        _ = Real.sqrt ξ := one_mul _
    have hS2 : ∑ i, P i * (v i * Real.sqrt (v i)) ≤ Real.sqrt ξ := by
      have := mc_wcs Finset.univ P v (fun i => Real.sqrt (v i)) fun i _ => hP0 i
      simp_rw [Real.sq_sqrt (hv0 _)] at this
      rw [hPv, hPv2, Real.sqrt_one, one_mul] at this
      calc ∑ i, P i * (v i * Real.sqrt (v i)) = ∑ i, P i * v i * Real.sqrt (v i) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ ≤ Real.sqrt ξ := this
    have hPT : ∑ i, P i * T Rs i ≤ 4 * Real.sqrt e * Real.sqrt ξ := by
      calc ∑ i, P i * T Rs i ≤ ∑ i, P i * (2 * Real.sqrt e *
            (Real.sqrt (v i) + v i * Real.sqrt (v i))) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hTv i) (hP0 i)
        _ = 2 * Real.sqrt e * ((∑ i, P i * Real.sqrt (v i)) +
              ∑ i, P i * (v i * Real.sqrt (v i))) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 2 * Real.sqrt e * (Real.sqrt ξ + Real.sqrt ξ) := by gcongr
        _ = 4 * Real.sqrt e * Real.sqrt ξ := by ring
    have hPT0 : 0 ≤ ∑ i, P i * T Rs i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hP0 i) (hT0 Rs hRs i)
    have hsq : (∑ i, P i * T Rs i) ^ 2 ≤ 16 * e * Real.sqrt ξ := by
      have h1 : (∑ i, P i * T Rs i) ^ 2 ≤ (4 * Real.sqrt e * Real.sqrt ξ) ^ 2 :=
        pow_le_pow_left₀ hPT0 hPT 2
      have h2 : (4 * Real.sqrt e * Real.sqrt ξ) ^ 2 = 16 * e * ξ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt he.le, Real.sq_sqrt hξ0]; ring
      have h3 : ξ ≤ Real.sqrt ξ := by
        rw [Real.le_sqrt hξ0 hξ0]; nlinarith
      nlinarith
    calc _ ≤ (Cl + Ch) * (∑ i, P i * T Rs i) ^ 2 := hm
      _ ≤ (Cl + Ch) * (16 * e * Real.sqrt ξ) := by gcongr
      _ = 16 * (max C₁ 1 * Cs + Cp * Cs) * e * Real.sqrt (fsL S β b j / Real.sqrt e) := by
          rw [hξ, hCl, hCh]; ring

/-! ### The kernels `G_k` and the smoothed tests -/

/-- The composition of two jointly continuous kernels is jointly continuous. -/
private theorem mc_comp_cont (N : ℕ) {A B : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hA : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => A p.1 p.2)
    (hB : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => B p.1 p.2) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => ∫ w in torusBox N, A p.1 w * B w p.2 := by
  refine mc_continuous_param N (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) w => A p.1 w * B w p.2) ?_
  have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => A q.1.1 q.2 :=
    hA.comp (continuous_fst.fst.prodMk continuous_snd)
  have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => B q.2 q.1.2 :=
    hB.comp (continuous_snd.prodMk continuous_fst.snd)
  exact h1.mul h2

/-- Unit column mass of a composition of kernels with unit column masses. -/
private theorem mc_comp_mass (N : ℕ) {A B : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hA : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => A p.1 p.2)
    (hB : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => B p.1 p.2)
    (hAc : ∀ w, ∫ a in torusBox N, A a w = 1) (hBc : ∀ b, ∫ w in torusBox N, B w b = 1)
    (b : ℝ × ℝ) : ∫ a in torusBox N, ∫ w in torusBox N, A a w * B w b = 1 := by
  have hF : Continuous (Function.uncurry fun a w => A a w * B w b) := by
    have h2 : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => B q.2 b :=
      hB.comp (continuous_snd.prodMk continuous_const)
    exact hA.mul h2
  rw [mc_swap N hF]
  simp_rw [integral_mul_const, hAc, one_mul]
  exact hBc b

/-- `∫_x f(x) ∫_z A(x, z) u(z) = ∫_z (∫_x f(x) A(x, z)) u(z)`. -/
private theorem mc_swap_mul (N : ℕ) {f u : ℝ × ℝ → ℝ} {A : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hf : Continuous f) (hA : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => A p.1 p.2)
    (hu : Continuous u) :
    ∫ x in torusBox N, f x * ∫ z in torusBox N, A x z * u z =
      ∫ z in torusBox N, (∫ x in torusBox N, f x * A x z) * u z := by
  have hF : Continuous (Function.uncurry fun x z => f x * (A x z * u z)) :=
    (hf.comp continuous_fst).mul (hA.mul (hu.comp continuous_snd))
  simp_rw [← integral_const_mul]
  rw [mc_swap N hF]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)

private theorem mc_kerP_cont (N : ℕ) : ∀ n : ℕ,
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2
  | 0 => mc_lam_cont N one_pos
  | n + 1 => mc_comp_cont N (mc_lam_cont N (by positivity)) (mc_kerP_cont N n)

private theorem mc_kerK_cont (N : ℕ) (k : ℕ) : ∀ d : ℕ,
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerK N k (d + 1) p.1 p.2
  | 0 => mc_lam_cont N (by positivity)
  | d + 1 => mc_comp_cont N (mc_lam_cont N (by positivity)) (mc_kerK_cont N k d)

/-- The displacement density `g = λ_L` as a kernel `(y, z) ↦ g(y − z)`. -/
private theorem mc_g_cont (N : ℕ) {L : ℝ} (hL : 0 < L) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => stageG N L (p.1 - p.2) := by
  have h : Continuous fun z : ℝ × ℝ => stageG N L z :=
    mc_lam_cont' N hL continuous_id continuous_const
  exact h.comp (continuous_fst.sub continuous_snd)

private theorem mc_g_mass (N : ℕ) [NeZero N] {L : ℝ} (hL : 0 < L) (z : ℝ × ℝ) :
    ∫ y in torusBox N, stageG N L (y - z) = 1 := by
  simp_rw [← sphereLam_eq_stageG]
  exact sphereLam_integral N hL z

private theorem mc_g_nonneg (N : ℕ) [NeZero N] {L : ℝ} (hL : 0 < L) (z : ℝ × ℝ) :
    0 ≤ stageG N L z := (sphereLam_pos N hL z 0).le

/-- `G_k = g ∗ H_k` with `H_k = K_{m,k} ∗ P_{k−1}` a continuous probability kernel, and the
smoothing of `P_{k−1} ∗ u` in `Z_k^y` is `H_k ∗ u` (§45.2.3, `1 ≤ m`, `k ≤ m`). -/
private theorem mc_Gk_H (N : ℕ) [NeZero N] (g : ℝ × ℝ → ℝ) {m k : ℕ} (hm : 1 ≤ m)
    (hkm : k ≤ m) : ∃ H : ℝ × ℝ → ℝ × ℝ → ℝ,
    (Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => H p.1 p.2) ∧ (∀ a c, 0 ≤ H a c) ∧
    (∀ c, ∫ a in torusBox N, H a c = 1) ∧
    (∀ y x, moveGk N g m k y x = ∫ z in torusBox N, g (y - z) * H z x) ∧
    (∀ u : ℝ × ℝ → ℝ, Continuous u → ∀ x,
      (if k < m then ∫ z in torusBox N, kerK N k (m - k) x z * convPrev N k u z
        else convPrev N k u x) = ∫ z in torusBox N, H x z * u z) := by
  obtain ⟨hKm, hPm⟩ := kerK_mass N
  rcases Nat.lt_or_ge k m with hlt | hge
  · cases k with
    | zero =>
      obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
      refine ⟨kerK N 0 (d + 1), mc_kerK_cont N 0 d, fun a c => (hKm 0 (d + 1) (by omega) a c).1,
        fun c => (hKm 0 (d + 1) (by omega) c c).2.1, fun y x => ?_, fun u hu x => ?_⟩
      · simp only [moveGk, hlt, if_true]
      · rw [if_pos hlt]; rfl
    | succ k' =>
      obtain ⟨d, hd⟩ : ∃ d, m - (k' + 1) = d + 1 := ⟨m - (k' + 1) - 1, by omega⟩
      refine ⟨fun z x => ∫ w in torusBox N, kerK N (k' + 1) (m - (k' + 1)) z w * kerP N k' w x,
        ?_, fun a c => ?_, fun c => ?_, fun y x => ?_, fun u hu x => ?_⟩
      · rw [hd]; exact mc_comp_cont N (mc_kerK_cont N _ d) (mc_kerP_cont N k')
      · exact integral_nonneg fun w => mul_nonneg (hKm _ _ (by omega) _ _).1 (hPm k' w c).1
      · rw [hd]
        exact mc_comp_mass N (mc_kerK_cont N _ d) (mc_kerP_cont N k')
          (fun w => (hKm _ _ (by omega) w w).2.1) (fun c => (hPm k' c c).2.1) c
      · simp only [moveGk, hlt, if_true]
      · rw [if_pos hlt]
        have hK : Continuous fun z => kerK N (k' + 1) (m - (k' + 1)) x z := by
          rw [hd]
          exact (mc_kerK_cont N _ d).comp (continuous_const.prodMk continuous_id)
        exact mc_swap_mul N hK (mc_kerP_cont N k') hu
  · have hk : k = m := le_antisymm hkm hge
    subst hk
    obtain ⟨d, hd⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    subst hd
    refine ⟨kerP N d, mc_kerP_cont N d, fun a c => (hPm d a c).1, fun c => (hPm d c c).2.1,
      fun y x => ?_, fun u hu x => ?_⟩
    · simp only [moveGk, lt_irrefl, if_false]; rfl
    · rw [if_neg (lt_irrefl _)]; rfl

/-- The smoothed test as an integral against `G_k`: for `k ≤ m`, `1 ≤ m`,
`(g ∗ K_{m,k} ∗ P_{k−1} ∗ u)(y) = ∫ G_k(y, x) u(x) dx`, and the properties of `G_k`. -/
private theorem mc_Gk (N : ℕ) [NeZero N] {L : ℝ} (hL : 0 < L) {m k : ℕ} (hm : 1 ≤ m)
    (hkm : k ≤ m) :
    (Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => moveGk N (stageG N L) m k p.1 p.2) ∧
    (∀ y x, 0 ≤ moveGk N (stageG N L) m k y x) ∧
    (∀ x, ∫ y in torusBox N, moveGk N (stageG N L) m k y x = 1) ∧
    (∀ u : ℝ × ℝ → ℝ, Continuous u → ∀ y,
      moveSmooth N (stageG N L) m k (convPrev N k u) y =
        ∫ x in torusBox N, moveGk N (stageG N L) m k y x * u x) := by
  obtain ⟨H, hHc, hH0, hHm, hG, hS⟩ := mc_Gk_H N (stageG N L) hm hkm
  have hGe : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => moveGk N (stageG N L) m k p.1 p.2) =
      fun p => ∫ z in torusBox N, stageG N L (p.1 - z) * H z p.2 := funext fun p => hG _ _
  refine ⟨?_, fun y x => ?_, fun x => ?_, fun u hu y => ?_⟩
  · rw [hGe]; exact mc_comp_cont N (A := fun y z => stageG N L (y - z)) (mc_g_cont N hL) hHc
  · rw [hG]; exact integral_nonneg fun z => mul_nonneg (mc_g_nonneg N hL _) (hH0 _ _)
  · simp_rw [hG]
    exact mc_comp_mass N (A := fun y z => stageG N L (y - z)) (mc_g_cont N hL) hHc
      (mc_g_mass N hL) hHm x
  · unfold moveSmooth
    simp_rw [hS u hu]
    have hg1 : Continuous fun z : ℝ × ℝ => stageG N L z :=
      mc_lam_cont' N hL continuous_id continuous_const
    have hf : Continuous fun x : ℝ × ℝ => stageG N L (y - x) :=
      hg1.comp (continuous_const.sub continuous_id)
    rw [mc_swap_mul N hf hHc hu]
    simp_rw [hG]

/-- `G(y − j) = (g ∗ P_m)(y − j)`: continuous in `y`, nonnegative, of unit mass. -/
private theorem mc_G (N : ℕ) [NeZero N] {L : ℝ} (hL : 0 < L) (m : ℕ) (j : Site N) :
    (Continuous fun y => moveG N (stageG N L) m y j) ∧
    (∀ y, 0 ≤ moveG N (stageG N L) m y j) ∧
    ∫ y in torusBox N, moveG N (stageG N L) m y j = 1 := by
  obtain ⟨_, hPm⟩ := kerK_mass N
  have he : ∀ y, moveG N (stageG N L) m y j =
      ∫ z in torusBox N, stageG N L (y - z) * kerP N m z (siteEmb j) := fun y => rfl
  refine ⟨?_, fun y => ?_, ?_⟩
  · simp_rw [he]
    refine mc_continuous_param N
      (f := fun y z => stageG N L (y - z) * kerP N m z (siteEmb j)) ?_
    have h2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N m p.2 (siteEmb j) :=
      (mc_kerP_cont N m).comp (continuous_snd.prodMk continuous_const)
    exact (mc_g_cont N hL).mul h2
  · rw [he]; exact integral_nonneg fun z => mul_nonneg (mc_g_nonneg N hL _) (hPm m z _).1
  · simp_rw [he]
    exact mc_comp_mass N (A := fun y z => stageG N L (y - z)) (mc_g_cont N hL) (mc_kerP_cont N m)
      (mc_g_mass N hL) (fun c => (hPm m c c).2.1) _

private theorem mc_rowZ_cont {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (R : ℝ) (i : Site N) :
    Continuous fun y => rowZ W (sphereTest N R y) i := by
  have h : Continuous fun y => rowCent W (sphereTest N R y) i := by
    unfold rowCent
    exact continuous_finsetSum _ fun k _ =>
      ((mc_test_cont N R k).sub (mc_test_cont N R i)).const_smul (W i k)
  unfold rowZ
  exact (h.norm.pow 2).div_const _

/-- `Z_j ≤ d_j` for any nonnegative weights. -/
private theorem mc_rowZ_le {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (hW : ∀ i k, 0 ≤ W i k)
    (X : Site N → EuclideanSpace ℝ (Fin 5)) (j : Site N) : rowZ W X j ≤ rowEn W X j := by
  have hd : 0 ≤ rowEn W X j := Finset.sum_nonneg fun k _ => mul_nonneg (hW j k) (sq_nonneg _)
  have hα : 0 ≤ wAlpha W j := Finset.sum_nonneg fun k _ => hW j k
  rcases hα.eq_or_lt with h0 | hpos
  · rw [rowZ, ← h0, div_zero]
    exact hd
  · rw [rowZ, div_le_iff₀ hpos]
    have := mc_cs (fun k => W j k) (fun k => X k - X j) (hW j)
    refine this.trans (le_of_eq ?_)
    rw [rowEn, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_sub_rev]

private theorem mc_rowZ_nonneg {N : ℕ} [NeZero N] (W : Site N → Site N → ℝ) (hW : ∀ i k, 0 ≤ W i k)
    (X : Site N → EuclideanSpace ℝ (Fin 5)) (j : Site N) : 0 ≤ rowZ W X j :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => hW j k)

/-- `Z_j(f) = α_j ‖Σ_i P_{ji}(f_i − f_j)‖²`. -/
private theorem mc_rowZ_eq {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
    (X : Site N → EuclideanSpace ℝ (Fin 5)) (j : Site N) :
    rowZ (scatW S) X j = scatAlpha S j * ‖∑ i, scatP S j i • (X i - X j)‖ ^ 2 := by
  have hα0 : 0 ≤ scatAlpha S j := Finset.sum_nonneg fun k _ => sq_nonneg _
  unfold rowZ rowCent
  change ‖∑ k, scatW S j k • (X k - X j)‖ ^ 2 / scatAlpha S j = _
  rcases hα0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, zero_mul]
  · have e : ∑ i, scatP S j i • (X i - X j) =
        (scatAlpha S j)⁻¹ • ∑ k, scatW S j k • (X k - X j) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, scatP, div_eq_inv_mul]
    rw [e, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    field_simp

/-- The smoothed test `(g ∗ K_{m,k} ∗ Z_k)(y)` over a row set as a sum of row integrals against
`G_k` (`1 ≤ m`, `k ≤ m`). -/
private theorem mc_Zrep (N : ℕ) [NeZero N] {L : ℝ} (hL : 0 < L) {m k : ℕ} (hm : 1 ≤ m)
    (hkm : k ≤ m) (W : Site N → Site N → ℝ) (sel : Finset (Site N)) (y : ℝ × ℝ) :
    moveSmooth N (stageG N L) m k (testZ W sel k) y =
      ∑ j ∈ sel, ∫ x in torusBox N,
        moveGk N (stageG N L) m k y x * rowZ W (sphereTest N (2 ^ k) x) j := by
  obtain ⟨hGkc, -, -, hrep⟩ := mc_Gk N hL hm hkm
  have hu : Continuous fun x => ∑ j ∈ sel, rowZ W (sphereTest N (2 ^ k) x) j :=
    continuous_finsetSum _ fun j _ => mc_rowZ_cont W _ j
  have h := hrep _ hu y
  change moveSmooth N (stageG N L) m k
    (convPrev N k fun x => ∑ j ∈ sel, rowZ W (sphereTest N (2 ^ k) x) j) y = _
  rw [h]
  simp_rw [Finset.mul_sum]
  have hc : ∀ j, Continuous fun x =>
      moveGk N (stageG N L) m k y x * rowZ W (sphereTest N (2 ^ k) x) j := fun j =>
    (hGkc.comp (continuous_const.prodMk continuous_id)).mul (mc_rowZ_cont W _ j)
  exact integral_finsetSum _ fun j _ => mc_integrableOn N (hc j)

/-- The row integral against `G_k`: continuous and nonnegative in `y`, with total mass
`∫ Z_j(f_{R_k, x}) dx`. -/
private theorem mc_Zkj (N : ℕ) [NeZero N] {L : ℝ} (hL : 0 < L) {m k : ℕ} (hm : 1 ≤ m)
    (hkm : k ≤ m) (W : Site N → Site N → ℝ) (hW : ∀ a c, 0 ≤ W a c) (j : Site N) :
    (Continuous fun y => ∫ x in torusBox N,
      moveGk N (stageG N L) m k y x * rowZ W (sphereTest N (2 ^ k) x) j) ∧
    (∀ y, 0 ≤ ∫ x in torusBox N,
      moveGk N (stageG N L) m k y x * rowZ W (sphereTest N (2 ^ k) x) j) ∧
    ∫ y in torusBox N, ∫ x in torusBox N,
      moveGk N (stageG N L) m k y x * rowZ W (sphereTest N (2 ^ k) x) j =
      ∫ x in torusBox N, rowZ W (sphereTest N (2 ^ k) x) j := by
  obtain ⟨hGkc, hGk0, hGkm, -⟩ := mc_Gk N hL hm hkm
  have hFc := mc_rowZ_cont W (2 ^ k : ℝ) j
  have hJ : Continuous (Function.uncurry fun y x =>
      moveGk N (stageG N L) m k y x * rowZ W (sphereTest N (2 ^ k) x) j) :=
    hGkc.mul (hFc.comp continuous_snd)
  refine ⟨mc_continuous_param N hJ, fun y => integral_nonneg fun x =>
    mul_nonneg (hGk0 y x) (mc_rowZ_nonneg W hW _ j), ?_⟩
  rw [mc_swap N (F := fun y x => moveGk N (stageG N L) m k y x *
    rowZ W (sphereTest N (2 ^ k) x) j) hJ]
  simp_rw [integral_mul_const, hGkm, one_mul]

/-- `∫ Z_j(f_{R,x}) dx ≤ d_j` for `1 ≤ R ≤ N`. -/
private theorem mc_F_le (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {R : ℝ} (hR1 : 1 ≤ R)
    (hRN : R ≤ N) (j : Site N) :
    ∫ x in torusBox N, rowZ (scatW S) (sphereTest N R x) j ≤ rowEn (scatW S) (siteVec N) j := by
  obtain ⟨C₁, hC₁, hpair⟩ := sphere_pair
  have hW : ∀ a c, 0 ≤ scatW S a c := fun a c => sq_nonneg _
  have hc : ∀ i, Continuous fun x => scatW S j i * ‖sphereTest N R x j - sphereTest N R x i‖ ^ 2 :=
    fun i => continuous_const.mul ((((mc_test_cont N R j).sub (mc_test_cont N R i)).norm).pow 2)
  calc ∫ x in torusBox N, rowZ (scatW S) (sphereTest N R x) j
      ≤ ∫ x in torusBox N, rowEn (scatW S) (sphereTest N R x) j :=
        integral_mono (mc_integrableOn N (mc_rowZ_cont _ _ j))
          (mc_integrableOn N (continuous_finsetSum _ fun i _ => hc i))
          fun x => mc_rowZ_le _ hW _ j
    _ = ∑ i, scatW S j i * ∫ x in torusBox N, ‖sphereTest N R x j - sphereTest N R x i‖ ^ 2 := by
        unfold rowEn
        rw [integral_finsetSum _ fun i _ => mc_integrableOn N (hc i)]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    _ ≤ ∑ i, scatW S j i * ‖siteVec N j - siteVec N i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (((hpair N R hR1 hRN j i).1).trans (min_le_left _ _)) (hW j i)
    _ = rowEn (scatW S) (siteVec N) j := rfl

/-- The replacement of `G_k(y − x)` by `G(y − j)` in the row integral, weighted by
`φ ∈ [0, 1]`, at cost `C 𝓑^{−31} d_j` ((45.16) [eq:FL7] and Jensen). -/
private theorem mc_replace : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (m k : ℕ) (Bs G₀ : ℝ),
    1 ≤ m → k ≤ m → 2 ≤ Bs → 131 ≤ G₀ → Bs ^ G₀ * 2 ^ m ≤ N →
    ∀ (S : Matrix (Site N) (Site N) ℂ) (j : Site N) (φ : ℝ × ℝ → ℝ), Measurable φ →
    (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) →
    |(∫ y in torusBox N, φ y * ∫ x in torusBox N,
        moveGk N (stageG N (Bs ^ G₀ * 2 ^ m)) m k y x *
          rowZ (scatW S) (sphereTest N (2 ^ k) x) j) -
      (∫ y in torusBox N, φ y * moveG N (stageG N (Bs ^ G₀ * 2 ^ m)) m y j) *
        ∫ x in torusBox N, rowZ (scatW S) (sphereTest N (2 ^ k) x) j| ≤
      C * Bs ^ (-31 : ℝ) * rowEn (scatW S) (siteVec N) j := by
  obtain ⟨C, hC, hrep⟩ := kernel_shift_replace
  refine ⟨C, hC, fun N _ m k Bs G₀ hm hkm hB hG hL S j φ hφ hφb => ?_⟩
  have hBpos : 0 < Bs := by linarith
  have hLpos : 0 < Bs ^ G₀ * 2 ^ m := by
    have := Real.rpow_pos_of_pos hBpos G₀; positivity
  set L := Bs ^ G₀ * 2 ^ m with hLdef
  obtain ⟨hGkc, hGk0, hGkm, -⟩ := mc_Gk N hLpos hm hkm
  obtain ⟨hGc, hG0, hGm⟩ := mc_G N hLpos m j
  have hW : ∀ a c, 0 ≤ scatW S a c := fun a c => sq_nonneg _
  set Gk := moveGk N (stageG N L) m k with hGk
  set Gj := fun y => moveG N (stageG N L) m y j with hGj
  set F := fun x => rowZ (scatW S) (sphereTest N (2 ^ k) x) j with hF
  have hFc : Continuous F := mc_rowZ_cont _ _ j
  have hF0 : ∀ x, 0 ≤ F x := fun x => mc_rowZ_nonneg _ hW _ j
  set Δ := fun (i : Site N) (x : ℝ × ℝ) => ‖sphereTest N (2 ^ k) x i - sphereTest N (2 ^ k) x j‖ ^ 2
    with hΔ
  have hΔc : ∀ i, Continuous (Δ i) := fun i =>
    (((mc_test_cont N _ i).sub (mc_test_cont N _ j)).norm).pow 2
  have hFle : ∀ x, F x ≤ ∑ i, scatW S j i * Δ i x := fun x => by
    refine (mc_rowZ_le _ hW _ j).trans (le_of_eq ?_)
    unfold rowEn
    exact Finset.sum_congr rfl fun i _ => by rw [hΔ]; simp only; rw [norm_sub_rev]
  have hDc : Continuous (Function.uncurry fun y x => (Gk y x - Gj y) * F x) :=
    (hGkc.sub (hGc.comp continuous_fst)).mul (hFc.comp continuous_snd)
  set h := fun y => ∫ x in torusBox N, (Gk y x - Gj y) * F x with hh
  have hhc : Continuous h := mc_continuous_param N hDc
  have hZ : ∀ y, ∫ x in torusBox N, Gk y x * F x = h y + Gj y * ∫ x in torusBox N, F x := by
    intro y
    have i1 : IntegrableOn (fun x => Gk y x * F x) (torusBox N) :=
      mc_integrableOn N ((hGkc.comp (continuous_const.prodMk continuous_id)).mul hFc)
    have i2 : IntegrableOn (fun x => Gj y * F x) (torusBox N) :=
      mc_integrableOn N (continuous_const.mul hFc)
    simp only [hh]
    rw [← integral_const_mul, ← integral_add ?_ i2]
    · exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
    · exact mc_integrableOn N (((hGkc.comp (continuous_const.prodMk continuous_id)).sub
        continuous_const).mul hFc)
  have hφm : AEStronglyMeasurable φ (volume.restrict (torusBox N)) := hφ.aestronglyMeasurable
  have hφb' : ∀ᵐ y ∂(volume.restrict (torusBox N)), ‖φ y‖ ≤ 1 := ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφb y).1]; exact (hφb y).2
  have i1 : Integrable (fun y => φ y * h y) (volume.restrict (torusBox N)) :=
    (mc_integrableOn N hhc).bdd_mul hφm hφb'
  have i2 : Integrable (fun y => φ y * Gj y) (volume.restrict (torusBox N)) :=
    (mc_integrableOn N hGc).bdd_mul hφm hφb'
  have e : (∫ y in torusBox N, φ y * ∫ x in torusBox N, Gk y x * F x) -
      (∫ y in torusBox N, φ y * Gj y) * ∫ x in torusBox N, F x =
      ∫ y in torusBox N, φ y * h y := by
    simp_rw [hZ, mul_add]
    rw [integral_add i1 ?_, ← integral_mul_const]
    · have : ∀ y, φ y * (Gj y * ∫ x in torusBox N, F x) =
          φ y * Gj y * ∫ x in torusBox N, F x := fun y => by ring
      simp_rw [this]; ring
    · have := i2.mul_const (∫ x in torusBox N, F x)
      refine this.congr (ae_of_all _ fun y => ?_)
      simp only; ring
  change |(∫ y in torusBox N, φ y * ∫ x in torusBox N, Gk y x * F x) -
      (∫ y in torusBox N, φ y * Gj y) * ∫ x in torusBox N, F x| ≤ _
  rw [e]
  -- the bound on `|h|`
  have hJ : ∀ i, Continuous (Function.uncurry fun y x => |Gk y x - Gj y| * Δ i x) := fun i =>
    ((hGkc.sub (hGc.comp continuous_fst)).abs).mul ((hΔc i).comp continuous_snd)
  have hJc : ∀ i, Continuous fun y => ∫ x in torusBox N, |Gk y x - Gj y| * Δ i x := fun i =>
    mc_continuous_param N (hJ i)
  have hGy : ∀ y, Continuous fun x => |Gk y x - Gj y| :=
    fun y => ((hGkc.comp (continuous_const.prodMk continuous_id)).sub continuous_const).abs
  have hhb : ∀ y, |h y| ≤ ∑ i, scatW S j i * ∫ x in torusBox N, |Gk y x - Gj y| * Δ i x := by
    intro y
    have hc1 : Continuous fun x => |Gk y x - Gj y| * F x := (hGy y).mul hFc
    have hc2 : ∀ i, Continuous fun x => scatW S j i * (|Gk y x - Gj y| * Δ i x) := fun i =>
      continuous_const.mul ((hGy y).mul (hΔc i))
    calc |h y| ≤ ∫ x in torusBox N, |(Gk y x - Gj y) * F x| := abs_integral_le_integral_abs
      _ = ∫ x in torusBox N, |Gk y x - Gj y| * F x := by
          simp_rw [abs_mul, abs_of_nonneg (hF0 _)]
      _ ≤ ∫ x in torusBox N, ∑ i, scatW S j i * (|Gk y x - Gj y| * Δ i x) :=
          integral_mono (mc_integrableOn N hc1)
            (mc_integrableOn N (continuous_finsetSum _ fun i _ => hc2 i)) fun x => by
              have := mul_le_mul_of_nonneg_left (hFle x) (abs_nonneg (Gk y x - Gj y))
              refine this.trans (le_of_eq ?_)
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, scatW S j i * ∫ x in torusBox N, |Gk y x - Gj y| * Δ i x := by
          rw [integral_finsetSum _ fun i _ => mc_integrableOn N (hc2 i)]
          exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hbd : ∀ i, ∫ y in torusBox N, ∫ x in torusBox N, |Gk y x - Gj y| * Δ i x ≤
      C * Bs ^ (-31 : ℝ) * ‖siteVec N i - siteVec N j‖ ^ 2 := fun i =>
    hrep N m k Bs G₀ hkm hB hG hL i j
  have hsc : ∀ i, Continuous fun y => scatW S j i * ∫ x in torusBox N, |Gk y x - Gj y| * Δ i x :=
    fun i => continuous_const.mul (hJc i)
  calc |∫ y in torusBox N, φ y * h y| ≤ ∫ y in torusBox N, |φ y * h y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y in torusBox N, ∑ i, scatW S j i * ∫ x in torusBox N, |Gk y x - Gj y| * Δ i x :=
        integral_mono i1.abs (mc_integrableOn N (continuous_finsetSum _ fun i _ => hsc i))
          fun y => by
            rw [abs_mul]
            have h1 : |φ y| ≤ 1 := by rw [abs_of_nonneg (hφb y).1]; exact (hφb y).2
            calc |φ y| * |h y| ≤ 1 * |h y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
              _ ≤ _ := by rw [one_mul]; exact hhb y
    _ = ∑ i, scatW S j i * ∫ y in torusBox N, ∫ x in torusBox N, |Gk y x - Gj y| * Δ i x := by
        rw [integral_finsetSum _ fun i _ => mc_integrableOn N (hsc i)]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    _ ≤ ∑ i, scatW S j i * (C * Bs ^ (-31 : ℝ) * ‖siteVec N i - siteVec N j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbd i) (hW j i)
    _ = C * Bs ^ (-31 : ℝ) * rowEn (scatW S) (siteVec N) j := by
        unfold rowEn
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]; ring

/-! ### The weights in the window `2h³ ≤ b ≤ m − 2h³` -/

/-- `Σ_{a ≤ k < c} ω_b(k) = Ψ_c − Ψ_a` (telescoping). -/
private theorem mc_w_Ico (β : ℝ) (m : ℕ) (b : ℝ) {a c : ℕ} (h : a ≤ c) :
    ∑ k ∈ Finset.Ico a c, moveW β m b k = moveCdfAt β m b c - moveCdfAt β m b a := by
  rw [Finset.sum_Ico_eq_sub _ h]
  unfold moveW
  rw [Finset.sum_range_sub, Finset.sum_range_sub]
  simp [moveCdfAt]

/-- `Σ_{k ≤ m} ω_b(k) = 1`. -/
private theorem mc_w_total (β : ℝ) (m : ℕ) (b : ℝ) :
    ∑ k ∈ Finset.range (m + 1), moveW β m b k = 1 := by
  rw [Finset.range_eq_Ico, mc_w_Ico β m b (Nat.zero_le _)]
  simp [moveCdfAt]

/-- `Ψ(v) = e^{βv}/2 ≤ e^{−h²}/2` for `v ≤ 1 − 2h³`, `β = 1/h`, `h ≥ 1`. -/
private theorem mc_cdf_low {h v : ℝ} (hh : 1 ≤ h) (hv : v ≤ 1 - 2 * h ^ 3) :
    moveCdf (1 / h) v ≤ Real.exp (-h ^ 2) / 2 := by
  have hh0 : 0 < h := by linarith
  have hh3 : 1 ≤ h ^ 3 := one_le_pow₀ hh
  have hv0 : v ≤ 0 := by nlinarith
  unfold moveCdf
  rw [if_pos hv0]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by norm_num)
  rw [one_div, inv_mul_le_iff₀ hh0]
  nlinarith

/-- `1 − Ψ(v) = e^{−βv}/2 ≤ e^{−h²}/2` for `v ≥ h³`, `β = 1/h`, `h ≥ 1`. -/
private theorem mc_cdf_high {h v : ℝ} (hh : 1 ≤ h) (hv : h ^ 3 ≤ v) :
    1 - moveCdf (1 / h) v ≤ Real.exp (-h ^ 2) / 2 := by
  have hh0 : 0 < h := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  unfold moveCdf
  rw [if_neg (not_le.mpr hv0)]
  have : Real.exp (-(1 / h * v)) ≤ Real.exp (-h ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have : h ^ 2 ≤ 1 / h * v := by
      rw [one_div, le_inv_mul_iff₀ hh0]; nlinarith
    linarith
  linarith

/-- The removed indices `k = 0` and `k > m − h³` carry weight at most `e^{−h²}`. -/
private theorem mc_w_removed {h b : ℝ} {m : ℕ} (hh : 1 ≤ h) (hb1 : 2 * h ^ 3 ≤ b)
    (hb2 : b ≤ m - 2 * h ^ 3) :
    ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => ¬ (1 ≤ k ∧ (k : ℝ) ≤ m - h ^ 3)),
      moveW (1 / h) m b k ≤ Real.exp (-h ^ 2) := by
  have hh0 : 0 < h := by linarith
  have hh3 : 1 ≤ h ^ 3 := one_le_pow₀ hh
  have hmh : 0 ≤ (m : ℝ) - h ^ 3 := by nlinarith
  set k₁ := ⌊(m : ℝ) - h ^ 3⌋₊ + 1 with hk₁
  have hfl : (⌊(m : ℝ) - h ^ 3⌋₊ : ℝ) ≤ m - h ^ 3 := Nat.floor_le hmh
  have hk₁m : k₁ ≤ m := by
    have : (⌊(m : ℝ) - h ^ 3⌋₊ : ℝ) + 1 ≤ m := by linarith
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hβ0 : 0 < 1 / h := by positivity
  have hw0 := mc_w_nonneg hβ0 m b
  have hsub : (Finset.range (m + 1)).filter (fun k : ℕ => ¬ (1 ≤ k ∧ (k : ℝ) ≤ m - h ^ 3)) ⊆
      Finset.Ico 0 1 ∪ Finset.Ico k₁ (m + 1) := by
    intro k hk
    obtain ⟨hkr, hkn⟩ := Finset.mem_filter.mp hk
    have hkm := Finset.mem_range.mp hkr
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
    by_cases hk0 : k = 0
    · left; omega
    · right
      have hlt : (m : ℝ) - h ^ 3 < k := by
        by_contra hc; push_neg at hc; exact hkn ⟨by omega, hc⟩
      have : ⌊(m : ℝ) - h ^ 3⌋₊ < k := (Nat.floor_lt hmh).mpr hlt
      omega
  calc ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => ¬ (1 ≤ k ∧ (k : ℝ) ≤ m - h ^ 3)),
        moveW (1 / h) m b k
      ≤ ∑ k ∈ Finset.Ico 0 1 ∪ Finset.Ico k₁ (m + 1), moveW (1 / h) m b k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw0 k
    _ ≤ (∑ k ∈ Finset.Ico 0 1, moveW (1 / h) m b k) +
          ∑ k ∈ Finset.Ico k₁ (m + 1), moveW (1 / h) m b k := by
        refine le_of_eq (Finset.sum_union (Finset.disjoint_left.mpr fun a ha hb => ?_))
        rw [Finset.mem_Ico] at ha hb
        omega
    _ ≤ Real.exp (-h ^ 2) / 2 + Real.exp (-h ^ 2) / 2 := by
        rw [mc_w_Ico _ _ _ (Nat.zero_le 1), mc_w_Ico _ _ _ (by omega : k₁ ≤ m + 1)]
        refine add_le_add ?_ ?_
        · have e1 : moveCdfAt (1 / h) m b 1 = moveCdf (1 / h) (1 - b) := by
            unfold moveCdfAt; rw [if_neg (by omega), if_pos hm1]; push_cast; ring_nf
          have e0 : moveCdfAt (1 / h) m b 0 = 0 := by simp [moveCdfAt]
          rw [e1, e0, sub_zero]
          exact mc_cdf_low hh (by linarith)
        · have e1 : moveCdfAt (1 / h) m b (m + 1) = 1 := by
            unfold moveCdfAt; rw [if_neg (by omega), if_neg (by omega)]
          have e2 : moveCdfAt (1 / h) m b k₁ = moveCdf (1 / h) ((k₁ : ℝ) - b) := by
            unfold moveCdfAt; rw [if_neg (by omega), if_pos hk₁m]
          rw [e1, e2]
          refine mc_cdf_high hh ?_
          have : (m : ℝ) - h ^ 3 < k₁ := by
            rw [hk₁]; push_cast; exact Nat.lt_floor_add_one _
          linarith
    _ = Real.exp (-h ^ 2) := by ring

/-- The retained indices `1 ≤ k ≤ ⌊b⌋` carry weight at least `1/4`. -/
private theorem mc_w_retained {h b : ℝ} {m : ℕ} (hh : 1 ≤ h) (hb1 : 2 * h ^ 3 ≤ b)
    (hb2 : b ≤ m - 2 * h ^ 3) :
    1 / 4 ≤ ∑ k ∈ Finset.Ico 1 (⌊b⌋₊ + 1), moveW (1 / h) m b k := by
  have hh0 : 0 < h := by linarith
  have hh3 : 1 ≤ h ^ 3 := one_le_pow₀ hh
  have hb0 : 0 ≤ b := by nlinarith
  have hfl : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb0
  have hfl' : b < ⌊b⌋₊ + 1 := Nat.lt_floor_add_one b
  have hfm : ⌊b⌋₊ + 1 ≤ m := by
    have : (⌊b⌋₊ : ℝ) + 1 ≤ m := by nlinarith
    exact_mod_cast this
  rw [mc_w_Ico _ _ _ (by omega : 1 ≤ ⌊b⌋₊ + 1)]
  have e1 : moveCdfAt (1 / h) m b (⌊b⌋₊ + 1) = moveCdf (1 / h) (((⌊b⌋₊ + 1 : ℕ) : ℝ) - b) := by
    unfold moveCdfAt; rw [if_neg (by omega), if_pos hfm]
  have e2 : moveCdfAt (1 / h) m b 1 = moveCdf (1 / h) (1 - b) := by
    unfold moveCdfAt; rw [if_neg (by omega), if_pos (by omega)]; push_cast; ring_nf
  rw [e1, e2]
  have hlow := mc_cdf_low hh (v := 1 - b) (by linarith)
  have hpos : 0 < ((⌊b⌋₊ + 1 : ℕ) : ℝ) - b := by push_cast; linarith
  have hup : 1 / 2 ≤ moveCdf (1 / h) (((⌊b⌋₊ + 1 : ℕ) : ℝ) - b) := by
    unfold moveCdf
    rw [if_neg (not_le.mpr hpos)]
    have : Real.exp (-(1 / h * (((⌊b⌋₊ + 1 : ℕ) : ℝ) - b))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 < 1 / h := by positivity
        have := mul_pos this hpos
        linarith)
    linarith
  have hsmall : Real.exp (-h ^ 2) / 2 ≤ 1 / 4 := by
    have : Real.exp (-h ^ 2) ≤ 1 / 2 := by
      have h1 : Real.exp (-h ^ 2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
      have h2 : Real.exp (-1) < 1 / 2 := by
        have := Real.exp_one_gt_d9
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; norm_num; linarith
      linarith
    linarith
  linarith

/-- The bookkeeping of the proof of (45.22) [eq:FL13]: the removed indices, the large rows, the
small rows and the centroid rows, combined over `k ≤ m` and the rows `j`. -/
private theorem mc_assemble {ι : Type*} [Fintype ι] (m : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (Lg : ℕ → ι → Prop) [∀ k j, Decidable (Lg k j)] (ω : ℕ → ℝ) (z P : ℕ → ι → ℝ)
    (d Φa D X : ι → ℝ) (𝒞 : Finset ι) (K₁ : Finset ℕ) (ε E₁ E₂ Cr : ℝ)
    (hω0 : ∀ k, 0 ≤ ω k) (hωt : ∑ k ∈ Finset.range (m + 1), ω k = 1)
    (hR : ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ p k), ω k ≤ ε)
    (hz0 : ∀ j, 0 ≤ z m j) (hzd : ∀ k ∈ Finset.range (m + 1), ∀ j, z k j ≤ d j)
    (hd0 : ∀ j, 0 ≤ d j) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hlarge : ∀ k ∈ (Finset.range (m + 1)).filter p,
      ∑ j ∈ Finset.univ.filter (Lg k), z k j ≤ E₁ * ∑ j, d j)
    (hsmall : ∀ k ∈ (Finset.range (m + 1)).filter p, ∀ j, ¬ Lg k j →
      z k j - z m j ≤ Φa j * (P k j - D j) + E₂ * d j)
    (hΦa : ∀ j, 0 ≤ Φa j)
    (hrow : ∀ j, ∑ k ∈ ((Finset.range (m + 1)).filter p).filter (fun k => ¬ Lg k j),
      ω k * (P k j - D j) ≤ Cr * X j)
    (hK : ∀ j ∈ 𝒞, K₁ ⊆ ((Finset.range (m + 1)).filter p).filter (fun k => Lg k j))
    (hK4 : 1 / 4 ≤ ∑ k ∈ K₁, ω k) :
    ∑ k ∈ Finset.range (m + 1), ω k * ∑ j, (z k j - z m j) ≤
      -(1 / 4 * ∑ j ∈ 𝒞, z m j) + Cr * (∑ j, Φa j * X j) + (ε + E₁ + E₂) * ∑ j, d j := by
  set M := (Finset.range (m + 1)).filter p with hM
  have hsd : 0 ≤ ∑ j, d j := Finset.sum_nonneg fun j _ => hd0 j
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) p]
  -- the removed indices
  have hRb : ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ p k), ω k * ∑ j, (z k j - z m j) ≤
      ε * ∑ j, d j := by
    calc _ ≤ ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ p k), ω k * ∑ j, d j :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => by
              have := hzd k (Finset.mem_of_mem_filter k hk) j
              have := hz0 j
              linarith) (hω0 k)
      _ = (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ p k), ω k) * ∑ j, d j :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ε * ∑ j, d j := mul_le_mul_of_nonneg_right hR hsd
  -- the retained indices, one `k` at a time
  set A : ℕ → ℝ := fun k => ∑ j, if Lg k j then 0 else Φa j * (P k j - D j) with hA
  set B : ℕ → ℝ := fun k => ∑ j, if Lg k j then z m j else 0 with hB
  have hk : ∀ k ∈ M, ω k * ∑ j, (z k j - z m j) ≤
      ω k * ((E₁ + E₂) * ∑ j, d j) + ω k * A k - ω k * B k := by
    intro k hkM
    have h1 : ∑ j, (z k j - z m j) ≤ ∑ j, ((if Lg k j then z k j else 0) + E₂ * d j +
        (if Lg k j then 0 else Φa j * (P k j - D j)) - (if Lg k j then z m j else 0)) :=
      Finset.sum_le_sum fun j _ => by
        have := mul_nonneg hE₂ (hd0 j)
        split_ifs with hL
        · linarith
        · have := hsmall k hkM j hL; linarith
    have h2 : ∑ j, (if Lg k j then z k j else 0) ≤ E₁ * ∑ j, d j := by
      rw [← Finset.sum_filter]; exact hlarge k hkM
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have h3 : ∑ j, (z k j - z m j) ≤ (E₁ + E₂) * (∑ j, d j) + A k - B k := by
      simp only [hA, hB, Finset.sum_sub_distrib]; linarith
    have := mul_le_mul_of_nonneg_left h3 (hω0 k)
    linarith
  have hMs : ∑ k ∈ M, ω k ≤ 1 := by
    rw [← hωt]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun k _ _ => hω0 k
  -- the small rows
  have hAs : ∑ k ∈ M, ω k * A k ≤ Cr * ∑ j, Φa j * X j := by
    have e : ∑ k ∈ M, ω k * A k =
        ∑ j, Φa j * ∑ k ∈ M.filter (fun k => ¬ Lg k j), ω k * (P k j - D j) := by
      simp only [hA, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_filter (s := M)]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [e, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      have := mul_le_mul_of_nonneg_left (hrow j) (hΦa j)
      linarith
  -- the centroid rows
  have hBs : 1 / 4 * ∑ j ∈ 𝒞, z m j ≤ ∑ k ∈ M, ω k * B k := by
    have e : ∑ k ∈ M, ω k * B k = ∑ j, z m j * ∑ k ∈ M.filter (fun k => Lg k j), ω k := by
      simp only [hB, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_filter (s := M)]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [e, Finset.mul_sum]
    have hW0 : ∀ j, 0 ≤ z m j * ∑ k ∈ M.filter (fun k => Lg k j), ω k := fun j =>
      mul_nonneg (hz0 j) (Finset.sum_nonneg fun k _ => hω0 k)
    calc ∑ j ∈ 𝒞, 1 / 4 * z m j ≤ ∑ j ∈ 𝒞, z m j * ∑ k ∈ M.filter (fun k => Lg k j), ω k :=
          Finset.sum_le_sum fun j hj => by
            have hsub : ∑ k ∈ K₁, ω k ≤ ∑ k ∈ M.filter (fun k => Lg k j), ω k :=
              Finset.sum_le_sum_of_subset_of_nonneg (hK j hj) fun k _ _ => hω0 k
            have := mul_le_mul_of_nonneg_left (hK4.trans hsub) (hz0 j)
            linarith
      _ ≤ ∑ j, z m j * ∑ k ∈ M.filter (fun k => Lg k j), ω k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hW0 j
  have hMb : ∑ k ∈ M, ω k * ∑ j, (z k j - z m j) ≤
      (∑ k ∈ M, ω k) * ((E₁ + E₂) * ∑ j, d j) + (∑ k ∈ M, ω k * A k) -
        ∑ k ∈ M, ω k * B k := by
    calc _ ≤ ∑ k ∈ M, (ω k * ((E₁ + E₂) * ∑ j, d j) + ω k * A k - ω k * B k) :=
          Finset.sum_le_sum hk
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
  have hE : (∑ k ∈ M, ω k) * ((E₁ + E₂) * ∑ j, d j) ≤ (E₁ + E₂) * ∑ j, d j :=
    mul_le_of_le_one_left (mul_nonneg (add_nonneg hE₁ hE₂) hsd) hMs
  nlinarith

/-- The error budget of (45.22) [eq:FL13]:
`e^{−h²} + C_L 𝓑^{−99} + 𝓑^{−30} + 2 C_R 𝓑^{−31} ≤ 𝓑^{−20}` for `𝓑 = e^h`, `h ≥ 47`,
`𝓑 ≥ C_L + 2 C_R + 4`. -/
private theorem mc_budget {CL CR h Bs : ℝ} (hCL : 0 < CL) (hCR : 0 < CR) (hh : 47 ≤ h)
    (hB : Real.exp h = Bs) (hBC : CL + 2 * CR + 4 ≤ Bs) :
    Real.exp (-h ^ 2) + CL * Bs ^ (-99 : ℝ) + (Bs ^ (-30 : ℝ) + 2 * CR * Bs ^ (-31 : ℝ)) ≤
      Bs ^ (-20 : ℝ) := by
  have hBpos : 0 < Bs := by rw [← hB]; exact Real.exp_pos h
  have hB1 : 1 ≤ Bs := by linarith
  have hlog : Real.log Bs = h := by rw [← hB, Real.log_exp]
  set t := Bs ^ (-21 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hBpos _
  have hsplit : ∀ a c : ℝ, a + c = -21 → t = Bs ^ a * Bs ^ c := fun a c hac => by
    rw [← Real.rpow_add hBpos, hac]
  have hpow : ∀ a : ℝ, 1 ≤ a → Bs ≤ Bs ^ a := fun a ha => by
    calc Bs = Bs ^ (1 : ℝ) := (Real.rpow_one Bs).symm
      _ ≤ Bs ^ a := Real.rpow_le_rpow_of_exponent_le hB1 ha
  have e1 : Real.exp (-h ^ 2) ≤ t := by
    rw [ht, Real.rpow_def_of_pos hBpos, hlog]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have e2 : CL * Bs ^ (-99 : ℝ) ≤ t := by
    rw [hsplit 78 (-99) (by norm_num)]
    exact mul_le_mul_of_nonneg_right ((by linarith : CL ≤ Bs).trans (hpow 78 (by norm_num)))
      (Real.rpow_nonneg hBpos.le _)
  have e3 : Bs ^ (-30 : ℝ) ≤ t := by
    rw [hsplit 9 (-30) (by norm_num)]
    have := Real.rpow_nonneg hBpos.le (-30 : ℝ)
    have := (hpow 9 (by norm_num))
    nlinarith
  have e4 : 2 * CR * Bs ^ (-31 : ℝ) ≤ t := by
    rw [hsplit 10 (-31) (by norm_num)]
    exact mul_le_mul_of_nonneg_right ((by linarith : 2 * CR ≤ Bs).trans (hpow 10 (by norm_num)))
      (Real.rpow_nonneg hBpos.le _)
  have e5 : Bs ^ (-20 : ℝ) = Bs * t := by
    rw [ht, ← Real.rpow_one_add' hBpos.le (by norm_num)]; norm_num
  rw [e5]
  nlinarith

/-- (45.22) [eq:FL13] at one state, weighted by any `φ ∈ [0, 1]`, for `2h³ ≤ b ≤ m − 2h³`. -/
theorem move_centroid : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ h₀ : ℝ,
    ∀ (N : ℕ) [NeZero N] (m : ℕ) (Bs G₀ b : ℝ),
    h₀ ≤ Real.log Bs → 500 ≤ G₀ → Bs ^ G₀ * 2 ^ m ≤ N → 1 + Real.log N ≤ Bs →
    2 * Real.log Bs ^ 3 ≤ b → b ≤ m - 2 * Real.log Bs ^ 3 →
    ∀ S : Matrix (Site N) (Site N) ℂ, S ∈ unitaryGroup (Site N) ℂ → Sᵀ = S →
    ∀ φ : ℝ × ℝ → ℝ, Measurable φ → (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) →
    let β := 1 / Real.log Bs
    let g := stageG N (Bs ^ G₀ * 2 ^ m)
    ∫ y in torusBox N, φ y * ∑ k ∈ Finset.range (m + 1),
        moveW β m b k * (moveZ N g (scatW S) m k y - moveZ N g (scatW S) m m y) ≤
      -(c * ∫ y in torusBox N, φ y * moveCen N Bs g S m b y) +
        C * (∫ y in torusBox N, φ y * moveXiMass N β g S m b y) +
        Bs ^ (-20 : ℝ) * ∑ j, rowEn (scatW S) (siteVec N) j := by
  obtain ⟨Cr, hCr, hrowT⟩ := move_centroid_row
  obtain ⟨CR, hCR, hrep⟩ := mc_replace
  obtain ⟨CL, hCL, hlargeT⟩ := kernel_shift_large
  obtain ⟨hs₀, hsmallT⟩ := kernel_shift_small
  refine ⟨1 / 4, Cr, by norm_num, hCr, max (max 47 hs₀) (Real.log (CL + 2 * CR + 4)), ?_⟩
  intro N _ m Bs G₀ b hh hG hLN hBN hb1 hb2 S hS hST φ hφ hφb
  dsimp only
  set h := Real.log Bs with hhdef
  have hh47 : 47 ≤ h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hh
  have hhs : hs₀ ≤ h := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hh
  have hhC : Real.log (CL + 2 * CR + 4) ≤ h := (le_max_right _ _).trans hh
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hB1 : 1 ≤ Bs := by linarith
  have hBpos : 0 < Bs := by linarith
  have hBexp : Real.exp h = Bs := Real.exp_log hBpos
  have hBC : CL + 2 * CR + 4 ≤ Bs := by
    rw [← hBexp, ← Real.exp_log (by positivity : (0 : ℝ) < CL + 2 * CR + 4)]
    exact Real.exp_le_exp.mpr hhC
  have hB2 : 2 ≤ Bs := by linarith
  have hBG : 1 ≤ Bs ^ G₀ := Real.one_le_rpow hB1 (by linarith)
  have h2m1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hmN : (2 : ℝ) ^ m ≤ N := le_trans (le_mul_of_one_le_left (by positivity) hBG) hLN
  have hh1 : 1 ≤ h := by linarith
  have hh3 : 1 ≤ h ^ 3 := one_le_pow₀ hh1
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hLpos : 0 < Bs ^ G₀ * 2 ^ m := by positivity
  set L := Bs ^ G₀ * 2 ^ m with hLdef
  have hβ : 0 < 1 / h := by positivity
  have hβ' : 1 / h ≤ Real.log 2 / 32 := by
    have := Real.log_two_gt_d9
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hW : ∀ a c, 0 ≤ scatW S a c := fun a c => sq_nonneg _
  have hφm : AEStronglyMeasurable φ (volume.restrict (torusBox N)) := hφ.aestronglyMeasurable
  have hφb' : ∀ᵐ y ∂(volume.restrict (torusBox N)), ‖φ y‖ ≤ 1 := ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφb y).1]; exact (hφb y).2
  -- the row integrals against `G_k`
  set Zf : ℕ → Site N → ℝ × ℝ → ℝ := fun k j y => ∫ x in torusBox N,
    moveGk N (stageG N L) m k y x * rowZ (scatW S) (sphereTest N (2 ^ k) x) j with hZf
  set z : ℕ → Site N → ℝ := fun k j => ∫ y in torusBox N, φ y * Zf k j y with hz
  set Φ : Site N → ℝ := fun j => ∫ y in torusBox N, φ y * moveG N (stageG N L) m y j with hΦ
  set I : ℕ → Site N → ℝ := fun k j => ∫ x in torusBox N,
    rowZ (scatW S) (sphereTest N (2 ^ k) x) j with hI
  set Pq : ℕ → Site N → ℝ := fun k j => ∫ x in torusBox N,
    ‖∑ i, scatP S j i • (sphereTest N (2 ^ k) x i - sphereTest N (2 ^ k) x j)‖ ^ 2 with hPq
  set D : Site N → ℝ := fun j => ‖∑ i, scatP S j i • (siteVec N i - siteVec N j)‖ ^ 2 with hD
  set d : Site N → ℝ := fun j => rowEn (scatW S) (siteVec N) j with hd
  set X : Site N → ℝ := fun j =>
    fsE S (1 / h) b j * Real.sqrt (fsL S (1 / h) b j / Real.sqrt (fsE S (1 / h) b j)) with hX
  have hZ : ∀ k ≤ m, ∀ j, Continuous (Zf k j) ∧ (∀ y, 0 ≤ Zf k j y) ∧
      ∫ y in torusBox N, Zf k j y = I k j := fun k hk j => mc_Zkj N hLpos hm1 hk _ hW j
  have hzint : ∀ k ≤ m, ∀ j, Integrable (fun y => φ y * Zf k j y) (volume.restrict (torusBox N)) :=
    fun k hk j => (mc_integrableOn N (hZ k hk j).1).bdd_mul hφm hφb'
  have hGj := fun j => mc_G N hLpos m j
  have hGint : ∀ j, Integrable (fun y => φ y * moveG N (stageG N L) m y j)
      (volume.restrict (torusBox N)) := fun j =>
    (mc_integrableOn N (hGj j).1).bdd_mul hφm hφb'
  have hd0 : ∀ j, 0 ≤ d j := fun j => Finset.sum_nonneg fun k _ => mul_nonneg (hW j k) (sq_nonneg _)
  have hz0 : ∀ j, 0 ≤ z m j := fun j =>
    integral_nonneg fun y => mul_nonneg (hφb y).1 ((hZ m le_rfl j).2.1 y)
  have hzZ : ∀ k ≤ m, ∀ j, z k j ≤ I k j := fun k hk j => by
    rw [← (hZ k hk j).2.2]
    exact integral_mono (hzint k hk j) (mc_integrableOn N (hZ k hk j).1) fun y =>
      mul_le_of_le_one_left ((hZ k hk j).2.1 y) (hφb y).2
  have hId : ∀ k ≤ m, ∀ j, I k j ≤ d j := fun k hk j =>
    mc_F_le N S (one_le_pow₀ (by norm_num))
      ((pow_le_pow_right₀ (by norm_num) hk).trans hmN) j
  have hIP : ∀ k j, I k j = scatAlpha S j * Pq k j := fun k j => by
    simp only [hI, hPq]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mc_rowZ_eq S _ j)
  have hΦ0 : ∀ j, 0 ≤ Φ j := fun j =>
    integral_nonneg fun y => mul_nonneg (hφb y).1 ((hGj j).2.1 y)
  have hΦ1 : ∀ j, Φ j ≤ 1 := fun j => by
    rw [← (hGj j).2.2]
    exact integral_mono (hGint j) (mc_integrableOn N (hGj j).1) fun y =>
      mul_le_of_le_one_left ((hGj j).2.1 y) (hφb y).2
  have hα0 : ∀ j, 0 ≤ scatAlpha S j := fun j => Finset.sum_nonneg fun k _ => hW j k
  have hαe : ∀ j, scatAlpha S j * moveRowE N S j ≤ d j := fun j => by
    rcases (hα0 j).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; exact hd0 j
    · rw [moveRowE, mul_div_cancel₀ _ hpos.ne']
  have he0 : ∀ j, 0 ≤ moveRowE N S j := fun j => div_nonneg (hd0 j) (hα0 j)
  -- the three integrals of the statement
  have hmz : ∀ k ≤ m, ∀ y, moveZ N (stageG N L) (scatW S) m k y = ∑ j, Zf k j y :=
    fun k hk y => mc_Zrep N hLpos hm1 hk (scatW S) Finset.univ y
  have hLHS : ∫ y in torusBox N, φ y * ∑ k ∈ Finset.range (m + 1), moveW (1 / h) m b k *
      (moveZ N (stageG N L) (scatW S) m k y - moveZ N (stageG N L) (scatW S) m m y) =
      ∑ k ∈ Finset.range (m + 1), moveW (1 / h) m b k * ∑ j, (z k j - z m j) := by
    have hint : ∀ k ∈ Finset.range (m + 1), Integrable (fun y => moveW (1 / h) m b k *
        ∑ j, (φ y * Zf k j y - φ y * Zf m j y)) (volume.restrict (torusBox N)) := fun k hk =>
      (integrable_finsetSum _ fun j _ => (hzint k (by have := Finset.mem_range.mp hk; omega) j).sub
        (hzint m le_rfl j)).const_mul _
    calc _ = ∫ y in torusBox N, ∑ k ∈ Finset.range (m + 1), moveW (1 / h) m b k *
          ∑ j, (φ y * Zf k j y - φ y * Zf m j y) := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          simp only
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hmz k (by have := Finset.mem_range.mp hk; omega) y, hmz m le_rfl y]
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          rw [integral_finsetSum _ hint]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ m := by have := Finset.mem_range.mp hk; omega
          rw [integral_const_mul, integral_finsetSum
            (f := fun j y => φ y * Zf k j y - φ y * Zf m j y) _ fun j _ =>
            (hzint k hk' j).sub (hzint m le_rfl j)]
          congr 1
          exact Finset.sum_congr rfl fun j _ => integral_sub (hzint k hk' j) (hzint m le_rfl j)
  set 𝒞 := Finset.univ.filter fun j => Bs ^ (100 : ℝ) * (2 : ℝ) ^ (2 * b) ≤ moveRowE N S j
    with h𝒞
  have hCen : ∫ y in torusBox N, φ y * moveCen N Bs (stageG N L) S m b y = ∑ j ∈ 𝒞, z m j := by
    have hc : ∀ y, moveCen N Bs (stageG N L) S m b y = ∑ j ∈ 𝒞, Zf m j y := fun y => by
      have : moveCen N Bs (stageG N L) S m b y =
          moveSmooth N (stageG N L) m m (testZ (scatW S) 𝒞 m) y := by
        unfold moveCen moveSmooth
        simp only [lt_irrefl, ite_false]
        rfl
      rw [this]
      exact mc_Zrep N hLpos hm1 le_rfl (scatW S) 𝒞 y
    simp_rw [hc, Finset.mul_sum]
    exact integral_finsetSum _ fun j _ => hzint m le_rfl j
  have hXi : ∫ y in torusBox N, φ y * moveXiMass N (1 / h) (stageG N L) S m b y =
      ∑ j, Φ j * scatAlpha S j * X j := by
    have e : ∀ y, φ y * moveXiMass N (1 / h) (stageG N L) S m b y =
        ∑ j, (φ y * moveG N (stageG N L) m y j) * (scatAlpha S j * X j) := fun y => by
      unfold moveXiMass
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [hX]; ring
    simp_rw [e]
    rw [integral_finsetSum _ fun j _ => (hGint j).mul_const _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_mul_const]; ring
  rw [hLHS, hCen, hXi]
  have hsd : 0 ≤ ∑ j, d j := Finset.sum_nonneg fun j _ => hd0 j
  -- the large rows: (45.19) [eq:FL10]
  have hlarge : ∀ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => 1 ≤ k ∧ (k : ℝ) ≤ m - h ^ 3),
      ∑ j ∈ Finset.univ.filter (fun j => Bs ^ (100 : ℝ) * ((2 : ℝ) ^ k) ^ 2 ≤ moveRowE N S j),
        z k j ≤ CL * Bs ^ (-99 : ℝ) * ∑ j, d j := by
    intro k hk
    obtain ⟨hkr, -⟩ := Finset.mem_filter.mp hk
    have hk' : k ≤ m := by have := Finset.mem_range.mp hkr; omega
    set sel := Finset.univ.filter
      (fun j => Bs ^ (100 : ℝ) * ((2 : ℝ) ^ k) ^ 2 ≤ moveRowE N S j) with hsel
    have hT := hlargeT N m k Bs G₀ hk' hB1 (by linarith) hLN S sel
      (fun j hj => (Finset.mem_filter.mp hj).2)
    have hGkc := (mc_Gk N hLpos hm1 hk').1
    have hN1 : (1 + Real.log N) * Bs ^ (-100 : ℝ) ≤ Bs ^ (-99 : ℝ) := by
      rw [show (-99 : ℝ) = 1 + (-100) by norm_num, Real.rpow_one_add' hBpos.le (by norm_num)]
      exact mul_le_mul_of_nonneg_right hBN (Real.rpow_nonneg hBpos.le _)
    calc ∑ j ∈ sel, z k j ≤ ∑ j ∈ sel, ∫ y in torusBox N, Zf k j y :=
          Finset.sum_le_sum fun j _ => (hzZ k hk' j).trans (hZ k hk' j).2.2.symm.le
      _ = ∫ y in torusBox N, ∑ j ∈ sel, Zf k j y :=
          (integral_finsetSum _ fun j _ => mc_integrableOn N (hZ k hk' j).1).symm
      _ = ∫ y in torusBox N, ∫ x in torusBox N, moveGk N (stageG N L) m k y x *
            ∑ j ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ k) x) j := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          simp only [hZf]
          simp_rw [Finset.mul_sum]
          rw [integral_finsetSum (f := fun j x => moveGk N (stageG N L) m k y x *
              rowZ (scatW S) (sphereTest N (2 ^ k) x) j) _ fun j _ => mc_integrableOn N
            ((hGkc.comp (continuous_const.prodMk continuous_id)).mul (mc_rowZ_cont _ _ j))]
      _ ≤ CL * (1 + Real.log N) * Bs ^ (-100 : ℝ) * ∑ j, rowEn (scatW S) (siteVec N) j := hT
      _ = CL * ((1 + Real.log N) * Bs ^ (-100 : ℝ)) * ∑ j, d j := by ring
      _ ≤ CL * Bs ^ (-99 : ℝ) * ∑ j, d j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1 hCL.le) hsd
  -- the small rows: (45.16) [eq:FL7] and (45.18) [eq:FL9]
  have hsmall : ∀ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => 1 ≤ k ∧ (k : ℝ) ≤ m - h ^ 3),
      ∀ j, ¬ (Bs ^ (100 : ℝ) * ((2 : ℝ) ^ k) ^ 2 ≤ moveRowE N S j) →
      z k j - z m j ≤ Φ j * scatAlpha S j * (Pq k j - D j) +
        (Bs ^ (-30 : ℝ) + 2 * CR * Bs ^ (-31 : ℝ)) * d j := by
    intro k hk j hL
    obtain ⟨hkr, hkp⟩ := Finset.mem_filter.mp hk
    have hk' : k ≤ m := by have := Finset.mem_range.mp hkr; omega
    have r1 : |z k j - Φ j * I k j| ≤ CR * Bs ^ (-31 : ℝ) * d j :=
      hrep N m k Bs G₀ hm1 hk' hB2 (by linarith) hLN S j φ hφ hφb
    have r2 : |z m j - Φ j * I m j| ≤ CR * Bs ^ (-31 : ℝ) * d j :=
      hrep N m m Bs G₀ hm1 le_rfl hB2 (by linarith) hLN S j φ hφ hφb
    have ks : |Pq m j - D j| ≤ Bs ^ (-30 : ℝ) * moveRowE N S j :=
      hsmallT N m k Bs hhs hkp.2 hmN S j (le_of_lt (not_le.mp hL))
    rw [hIP] at r1 r2
    have hΦα : 0 ≤ Φ j * scatAlpha S j := mul_nonneg (hΦ0 j) (hα0 j)
    have t1 : Φ j * scatAlpha S j * (D j - Pq m j) ≤
        Φ j * scatAlpha S j * (Bs ^ (-30 : ℝ) * moveRowE N S j) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp ks).1]) hΦα
    have t2 : Φ j * scatAlpha S j * (Bs ^ (-30 : ℝ) * moveRowE N S j) ≤ Bs ^ (-30 : ℝ) * d j := by
      have : Φ j * (scatAlpha S j * moveRowE N S j) ≤ d j :=
        (mul_le_of_le_one_left (mul_nonneg (hα0 j) (he0 j)) (hΦ1 j)).trans (hαe j)
      calc _ = Bs ^ (-30 : ℝ) * (Φ j * (scatAlpha S j * moveRowE N S j)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hBpos.le _)
    linarith [(abs_le.mp r1).2, (abs_le.mp r2).1]
  -- (45.20) [eq:FL11] on the small rows
  have hrow : ∀ j, ∑ k ∈ ((Finset.range (m + 1)).filter
      (fun k : ℕ => 1 ≤ k ∧ (k : ℝ) ≤ m - h ^ 3)).filter
      (fun k => ¬ (Bs ^ (100 : ℝ) * ((2 : ℝ) ^ k) ^ 2 ≤ moveRowE N S j)),
      moveW (1 / h) m b k * (Pq k j - D j) ≤ Cr * X j := by
    intro j
    have h𝒦 : ((Finset.range (m + 1)).filter (fun k : ℕ => 1 ≤ k ∧ (k : ℝ) ≤ m - h ^ 3)).filter
        (fun k => ¬ (Bs ^ (100 : ℝ) * ((2 : ℝ) ^ k) ^ 2 ≤ moveRowE N S j)) ⊆
        Finset.Ioo 0 m := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨⟨-, hk1, hk2⟩, -⟩ := hk
      rw [Finset.mem_Ioo]
      refine ⟨by omega, ?_⟩
      have : (k : ℝ) < m := by linarith
      exact_mod_cast this
    exact (hrowT N (1 / h) hβ hβ' m b hmN S j _ h𝒦).trans (le_of_eq (by simp only [hX]; ring))
  -- the centroid rows
  have hK : ∀ j ∈ 𝒞, Finset.Ico 1 (⌊b⌋₊ + 1) ⊆ ((Finset.range (m + 1)).filter
      (fun k : ℕ => 1 ≤ k ∧ (k : ℝ) ≤ m - h ^ 3)).filter
      (fun k => Bs ^ (100 : ℝ) * ((2 : ℝ) ^ k) ^ 2 ≤ moveRowE N S j) := by
    intro j hj k hk
    have hj' := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_Ico] at hk
    have hb0 : 0 ≤ b := by linarith
    have hkb : (k : ℝ) ≤ b :=
      (Nat.cast_le.mpr (by omega : k ≤ ⌊b⌋₊)).trans (Nat.floor_le hb0)
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨?_, hk.1, by linarith⟩, ?_⟩
    · have : (k : ℝ) < m + 1 := by linarith
      exact_mod_cast this
    · have e : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * (k : ℝ)) := by
        rw [← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf
      rw [e]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hBpos.le _)) hj'
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have key := mc_assemble m (fun k : ℕ => 1 ≤ k ∧ (k : ℝ) ≤ m - h ^ 3)
    (fun k j => Bs ^ (100 : ℝ) * ((2 : ℝ) ^ k) ^ 2 ≤ moveRowE N S j) (moveW (1 / h) m b) z Pq d
    (fun j => Φ j * scatAlpha S j) D X 𝒞 (Finset.Ico 1 (⌊b⌋₊ + 1)) (Real.exp (-h ^ 2))
    (CL * Bs ^ (-99 : ℝ)) (Bs ^ (-30 : ℝ) + 2 * CR * Bs ^ (-31 : ℝ)) Cr
    (fun k => mc_w_nonneg hβ m b k) (mc_w_total _ m b) (mc_w_removed hh1 hb1 hb2) hz0
    (fun k hk j => (hzZ k (by have := Finset.mem_range.mp hk; omega) j).trans
      (hId k (by have := Finset.mem_range.mp hk; omega) j)) hd0 (by positivity) (by positivity)
    hlarge hsmall (fun j => mul_nonneg (hΦ0 j) (hα0 j)) hrow hK (mc_w_retained hh1 hb1 hb2)
  have hbud := mc_budget hCL hCR hh47 hBexp hBC
  have fin : -(1 / 4 * ∑ j ∈ 𝒞, z m j) + Cr * (∑ j, Φ j * scatAlpha S j * X j) +
      (Real.exp (-h ^ 2) + CL * Bs ^ (-99 : ℝ) + (Bs ^ (-30 : ℝ) + 2 * CR * Bs ^ (-31 : ℝ))) *
        ∑ j, d j ≤
      -(1 / 4 * ∑ j ∈ 𝒞, z m j) + Cr * (∑ j, Φ j * scatAlpha S j * X j) +
        Bs ^ (-20 : ℝ) * ∑ j, d j :=
    add_le_add_right (mul_le_mul_of_nonneg_right hbud hsd) _
  exact le_trans key fin

end Anderson2D.Variation
