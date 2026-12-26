module

public import AndersonEdge.Returns.Elapsed
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-!
# The host of the lower bound and its logarithmic volume (Proposition 15, §30)

The relations between `u`, `T = c_*u`, `M`, `d` and the even side `N` of the host of Proposition 15
[pr:lower], and the estimates (30.1) [eq:realvolume]. The constant `c_*` enters only through `T`.
-/

@[expose] public section

open Anderson2D Anderson2D.Flow Anderson2D.Grid
open Filter Topology

noncomputable section

namespace AndersonEdge.Lower

/-- The parameters of Proposition 15 [pr:lower] with explicit tolerances: `T = c_*u`, `u = Md + (log
M)/(4π)`, `0 ≤ d ≤ η`, `log M ≤ 2J_ref T` (11.3) [eq:meshbudget], and an even side with `|log(hN) −
5T| ≤ η`, `h = (u/M)^{1/2}`. -/
structure HostParams (c J η u T M d : ℝ) (N : ℕ) : Prop where
  /-- `T = c_*u`. -/
  time : T = c * u
  /-- The mass is larger than one. -/
  mass_gt : 1 < M
  /-- `u = Md + (log M)/(4π)`. -/
  size : u = M * d + Real.log M / (4 * Real.pi)
  /-- The distance to the edge is nonnegative. -/
  gap_nonneg : 0 ≤ d
  /-- The distance to the edge is small. -/
  gap_le : d ≤ η
  /-- (11.3) [eq:meshbudget]. -/
  mesh : Real.log M ≤ 2 * J * T
  /-- The side is even. -/
  even : Even N
  /-- The scaled side is `e^{5T}` up to the factor `e^{±η}`. -/
  side : |Real.log (√(u / M) * N) - 5 * T| ≤ η

/-- (30.1) [eq:realvolume] and the relations used with it. Here `p = 1 + log N²` and `ℓ_T =
(u/β_T)^{1/2}` with `β_T = γe^{−T}`, `γ = 1/(M(1 − e^{−T}))`. -/
structure VolumeRows (J η u T M d : ℝ) (N : ℕ) : Prop where
  /-- `p = 10T + log M − log u + 1 + o(1)`. -/
  volume : |(1 + Real.log ((N : ℝ) ^ 2)) - (10 * T + Real.log M - Real.log u + 1)| ≤ 2 * η
  /-- `T ≤ p`. -/
  volume_ge : T ≤ 1 + Real.log ((N : ℝ) ^ 2)
  /-- `p ≤ C_JT` with `C_J = 11 + 2J_ref`. -/
  volume_le : 1 + Real.log ((N : ℝ) ^ 2) ≤ (11 + 2 * J) * T
  /-- `ℓ_T/N ∼ ue^{−9T/2}`. -/
  ratio : |Real.log (√(u / remVar (edgeVar M T) T) / N) - (Real.log u - 9 * T / 2)| ≤ 2 * η
  /-- `0 ≤ log(1/h) ≤ J_ref T`. -/
  mesh : 0 ≤ Real.log √(M / u) ∧ Real.log √(M / u) ≤ J * T
  /-- `γu ≤ 1`, that is `X ≥ 0` for the shift `X` of (15.4) [eq:dictionary]. -/
  width : edgeVar M T * u ≤ 1
  /-- `p = 10T + X + 1 + O(1)`. -/
  shift : |(1 + Real.log ((N : ℝ) ^ 2)) - (10 * T + edgeLog u (edgeVar M T) + 1)| ≤ 2 * η + 1 / 2
  /-- The number of unit tiles is at most `e^{11T}`. -/
  tiles : (√(u / M) * N) ^ 2 ≤ Real.exp (11 * T)
  /-- The term `Md` carries at least half of the size. -/
  half : u / 2 ≤ M * d

/-! ### Elementary bounds -/

/-- `(log M)/(4π) ≤ M/12`. -/
private theorem volume_log_le {M : ℝ} (hM : 0 < M) : Real.log M / (4 * Real.pi) ≤ M / 12 := by
  have h1 := Real.log_le_sub_one_of_pos hM
  have h2 := Real.pi_gt_three
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `−log(1 − e^{−T}) ≤ η` for large `T`. -/
private theorem volume_log_one_sub {η : ℝ} (hη : 0 < η) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T → -Real.log (1 - Real.exp (-T)) ≤ η := by
  have h : Tendsto (fun T : ℝ => -Real.log (1 - Real.exp (-T))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 1 - Real.exp (-T)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero)
    have h2 := (Real.continuousAt_log (by norm_num : (1 - 0 : ℝ) ≠ 0)).tendsto.comp h1
    simpa using h2.neg
  obtain ⟨T₀, h₀⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hη))
  exact ⟨max T₀ 1, le_max_right _ _, fun T hT => (h₀ T (le_trans (le_max_left _ _) hT)).le⟩

/-- `u/β_T = uM(1 − e^{−T})e^T` for `β_T = γe^{−T}`, `γ = 1/(M(1 − e^{−T}))`. -/
private theorem volume_ratio_arg {u M T : ℝ} (hM : M ≠ 0) :
    u / remVar (edgeVar M T) T = u * M * (1 - Real.exp (-T)) * Real.exp T := by
  unfold remVar edgeVar
  rw [Real.exp_neg]
  field_simp

/-- (30.1) [eq:realvolume] at each single host with `u ≥ 1`, `T ≥ 5` and `−log(1 − e^{−T}) ≤ η`. -/
theorem volume_rows_of_host {c J η u T M d : ℝ} {N : ℕ} (hJc : J * c ≤ Real.pi)
    (hη1 : η ≤ 1 / 2) (hu1 : 1 ≤ u) (hT5 : 5 ≤ T) (hδ : -Real.log (1 - Real.exp (-T)) ≤ η)
    (h : HostParams c J η u T M d N) : VolumeRows J η u T M d N := by
  have hu0 : 0 < u := by linarith
  have hT : 1 ≤ T := by linarith
  have hM0 : 0 < M := by linarith [h.mass_gt]
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hη0 : 0 ≤ η := h.gap_nonneg.trans h.gap_le
  have huM : u ≤ 7 / 12 * M := by
    have := volume_log_le hM0
    have h2 : M * d ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left (h.gap_le.trans hη1) hM0.le
    rw [h.size]; linarith
  have hMu : 0 < M / u := by positivity
  have hloguM : Real.log u ≤ Real.log M := Real.log_le_log hu0 (by linarith)
  have hN : 0 < (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · have := h.side
      rw [hN, Nat.cast_zero, mul_zero, Real.log_zero, zero_sub, abs_neg,
        abs_of_nonneg (by linarith)] at this
      linarith
    · exact_mod_cast hN
  have hsq : Real.log √(u / M) = (Real.log u - Real.log M) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_div hu0.ne' hM0.ne']
  have hsq' : Real.log √(M / u) = (Real.log M - Real.log u) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_div hM0.ne' hu0.ne']
  have hs0 : 0 < √(u / M) := by positivity
  have hside := h.side
  rw [Real.log_mul hs0.ne' hN.ne', hsq] at hside
  obtain ⟨s1, s2⟩ := abs_le.1 hside
  have hN2 : Real.log ((N : ℝ) ^ 2) = 2 * Real.log N := by rw [Real.log_pow]; norm_num
  have hexp : 0 < 1 - Real.exp (-T) := by
    have : Real.exp (-T) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hδ0 : Real.log (1 - Real.exp (-T)) ≤ 0 :=
    Real.log_nonpos hexp.le (by linarith [Real.exp_pos (-T)])
  have hX := edgeLog_edgeVar hu0 hM0 hT
  have hlq : Real.log (M / u) = Real.log M - Real.log u := Real.log_div hM0.ne' hu0.ne'
  have hmesh := h.mesh
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hN2, abs_le]; constructor <;> linarith
  · rw [hN2]; linarith
  · rw [hN2]; linarith
  · have hv : √(u / remVar (edgeVar M T) T) = √(u * M * (1 - Real.exp (-T)) * Real.exp T) := by
      rw [volume_ratio_arg hM0.ne']
    have hl : Real.log (√(u / remVar (edgeVar M T) T) / N) =
        (Real.log u + Real.log M + Real.log (1 - Real.exp (-T)) + T) / 2 - Real.log N := by
      rw [hv, Real.log_div (by positivity) hN.ne', Real.log_sqrt (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) hexp.ne',
        Real.log_mul hu0.ne' hM0.ne', Real.log_exp]
    rw [hl, abs_le]; constructor <;> linarith
  · rw [hsq']; linarith
  · rw [hsq']; linarith
  · have h1 : Real.exp (-T) ≤ 5 / 12 := by
      have h2 : Real.exp (-T) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have h3 := Real.exp_neg_one_lt_d9
      linarith
    unfold edgeVar
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    have : M * (7 / 12) ≤ M * (1 - Real.exp (-T)) := mul_le_mul_of_nonneg_left (by linarith) hM0.le
    linarith
  · obtain ⟨-, x1, x2⟩ := hX
    rw [hlq] at x1 x2
    rw [hN2, abs_le]; constructor <;> linarith
  · rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_mul hs0.ne' hN.ne', hsq]
    push_cast; linarith
  · have h1 : Real.log M / (4 * Real.pi) ≤ u / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : J * T ≤ Real.pi * u := by
        rw [h.time]
        calc J * (c * u) = J * c * u := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hJc hu0.le
      linarith
    have := h.size
    linarith

/-- (30.1) [eq:realvolume]: `J_ref` is fixed first, then `c_*` with `J_refc_* ≤ π`, then `η`, then
the threshold on `u`. -/
theorem volumeRows_eventually {c J η : ℝ} (hc : 0 < c) (hJ : 1 ≤ J) (hJc : J * c ≤ Real.pi)
    (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ u₀ : ℝ, ∀ (u T M d : ℝ) (N : ℕ), u₀ ≤ u → HostParams c J η u T M d N →
      VolumeRows J η u T M d N := by
  obtain ⟨T₀, hT₀1, hT₀⟩ := volume_log_one_sub hη
  refine ⟨max 1 (T₀ / c + 4 / c), fun u T M d N hu h => ?_⟩
  have hT4 : T₀ + 4 ≤ T := by
    have := le_trans (le_max_right _ _) hu
    rw [← add_div, div_le_iff₀ hc] at this
    rw [h.time]; linarith
  exact volume_rows_of_host hJc hη1 (le_trans (le_max_left _ _) hu) (by linarith)
    (hT₀ T (by linarith)) h

/-- The hosts of Proposition 15 [pr:lower] exist for every ratio `m = (log M)/T` in `(0, 2J_ref]`
and all large `u`. -/
theorem hostParams_exists {c J η m : ℝ} (hc : 0 < c) (hJc : J * c ≤ Real.pi) (hη : 0 < η)
    (hm : 0 < m) (hmJ : m ≤ 2 * J) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → ∃ N : ℕ, HostParams c J η u (c * u) (Real.exp (m * (c * u)))
      ((u - m * (c * u) / (4 * Real.pi)) / Real.exp (m * (c * u))) N := by
  have hmc : 0 < m * c := by positivity
  have h1 : Tendsto (fun u : ℝ => u * Real.exp (-(m * c) * u)) atTop (𝓝 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (m * c) hmc
    simpa using this
  have h2 : Tendsto (fun u : ℝ => Real.exp (-(5 * c) * u)) atTop (𝓝 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (5 * c) (by positivity)
    simpa using this
  obtain ⟨u₀, h₀⟩ := eventually_atTop.1 ((h1.eventually (gt_mem_nhds (show (0 : ℝ) < min η 1 by
    positivity))).and ((h2.eventually (gt_mem_nhds (show (0 : ℝ) < η / 2 by positivity))).and
    (eventually_ge_atTop 1)))
  refine ⟨u₀, fun u hu => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h₀ u hu
  have hu0 : 0 < u := by linarith
  set M := Real.exp (m * (c * u)) with hM
  have hM0 : 0 < M := Real.exp_pos _
  have hmu : 0 < m * (c * u) := by positivity
  have huM : u / M < min η 1 := by
    rw [div_eq_mul_inv, hM, ← Real.exp_neg]
    convert a1 using 3; ring
  set h := √(u / M) with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := by
    rw [hh]; refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩; rw [one_pow]
    exact (huM.trans_le (min_le_right _ _)).le
  set x := Real.exp (5 * (c * u)) / h with hx
  have hx0 : 0 < x := by positivity
  refine ⟨2 * ⌈x / 2⌉₊, rfl, ?_, ?_, ?_, ?_, ?_, even_two_mul _, ?_⟩
  · rw [hM]; exact Real.one_lt_exp_iff.2 hmu
  · rw [hM, Real.log_exp]; field_simp; ring
  · apply div_nonneg _ hM0.le
    have h4 : m * (c * u) ≤ 2 * Real.pi * u := by
      calc m * (c * u) ≤ 2 * J * (c * u) := by gcongr
        _ = 2 * (J * c) * u := by ring
        _ ≤ _ := by gcongr
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    have := Real.pi_pos
    nlinarith [mul_pos this hu0]
  · refine le_trans (div_le_div_of_nonneg_right (b := u) ?_ hM0.le)
      (huM.trans_le (min_le_left _ _)).le
    have : 0 ≤ m * (c * u) / (4 * Real.pi) := by positivity
    linarith
  · rw [hM, Real.log_exp]
    have : 0 < c * u := by positivity
    nlinarith
  · have c1 : x ≤ ((2 * ⌈x / 2⌉₊ : ℕ) : ℝ) := by
      have := Nat.le_ceil (x / 2); push_cast; linarith
    have c2 : ((2 * ⌈x / 2⌉₊ : ℕ) : ℝ) ≤ x + 2 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ x / 2 by positivity)).le; push_cast; linarith
    set N : ℝ := ((2 * ⌈x / 2⌉₊ : ℕ) : ℝ)
    have hN : 0 < N := by linarith
    have hxl : Real.log (h * x) = 5 * (c * u) := by
      rw [hx, mul_div_cancel₀ _ hh0.ne', Real.log_exp]
    have l1 : Real.log (h * x) ≤ Real.log (h * N) := Real.log_le_log (by positivity) (by gcongr)
    have l2 : Real.log (h * N) ≤ Real.log (h * x) + η := by
      have : h * N ≤ h * x * (1 + η) := by
        have : h * 2 ≤ h * x * η := by
          rw [hx, mul_div_cancel₀ _ hh0.ne']
          have e : Real.exp (5 * (c * u)) * Real.exp (-(5 * c) * u) = 1 := by
            rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
          have := mul_lt_mul_of_pos_left a2 (Real.exp_pos (5 * (c * u)))
          rw [e] at this
          linarith
        nlinarith
      calc Real.log (h * N) ≤ Real.log (h * x * (1 + η)) := Real.log_le_log (by positivity) this
        _ = Real.log (h * x) + Real.log (1 + η) := Real.log_mul (by positivity) (by positivity)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + η by positivity)]
    rw [hxl] at l1 l2
    rw [abs_le]; constructor <;> linarith

end AndersonEdge.Lower
