module

public import AndersonEdge.Tube.Bands

/-!
# Directional packets

The band `|A_n - μ| ≤ C k` is covered by `O(√k)` arcs, and each arc is seen by the translates of one
vector on a rectangle of `O(n² / √k)` sites, §73.6 [tube:packets].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-! ### Scales -/

/-- The dyadic size is at least the frequency when `A ≥ 1`, §73.2 [tube:aux]. -/
private theorem tube_arcs_size_ge {A : ℕ} (hA : 1 ≤ A) {k : ℝ} (hk : 1 ≤ k) :
    k ≤ tubeSize A k := by
  have hk0 : 0 < k := by linarith
  have h1 : Real.logb 2 k ≤ (⌈A * Real.logb 2 k⌉₊ : ℕ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    have : 0 ≤ Real.logb 2 k := Real.logb_nonneg one_lt_two hk
    have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
    nlinarith
  calc k = (2 : ℝ) ^ Real.logb 2 k := (Real.rpow_logb two_pos (by norm_num) hk0).symm
    _ ≤ (2 : ℝ) ^ ((⌈A * Real.logb 2 k⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two h1
    _ = _ := by rw [Real.rpow_natCast, tubeSize]; push_cast; rfl

/-- The side is at least `k²` when `k⁸ ≤ n³`, §73.6 [tube:packets]. -/
private theorem tube_arcs_side {k : ℝ} (hk : 1 ≤ k) {n : ℕ} (h : k ^ 8 ≤ (n : ℝ) ^ 3) :
    k ^ 2 ≤ (n : ℝ) := by
  have h1 : (k ^ 2) ^ 3 ≤ (n : ℝ) ^ 3 := by
    refine le_trans ?_ h
    rw [← pow_mul]
    exact pow_le_pow_right₀ hk (by norm_num)
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) three_ne_zero).1 h1

/-! ### The band -/

/-- The dispersion error on the low modes is bounded when `N⁴ ≤ n²`, §73.2 [tube:aux]. -/
private theorem tube_arcs_symbol : ∃ E : ℝ, 0 ≤ E ∧ ∀ (n : ℕ) [NeZero n] (N : ℕ),
    N ^ 4 ≤ n ^ 2 → ∀ p : Site n, lattice_shell p < N →
      |gridSymbol p - 4 * Real.pi ^ 2 * freqSq p| ≤ E := by
  obtain ⟨C, hC, hs⟩ := tube_symbol
  refine ⟨4 * C, by positivity, fun n _ N hN p hp => (hs n p).trans ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [div_le_iff₀ (by positivity)]
  have hv : ∀ z : ℤ, z.natAbs ≤ lattice_shell p → (z : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    intro z hz
    have h1 : ((z.natAbs : ℕ) : ℝ) ≤ N := by exact_mod_cast hz.trans hp.le
    rw [Nat.cast_natAbs, Int.cast_abs] at h1
    rw [← sq_abs]
    gcongr
  have h2 : freqSq p ≤ 2 * (N : ℝ) ^ 2 := by
    have h3 := hv p.1.valMinAbs (le_max_left _ _)
    have h4 := hv p.2.valMinAbs (le_max_right _ _)
    unfold freqSq
    linarith
  have h5 : (N : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 := by exact_mod_cast hN
  have h6 : 0 ≤ freqSq p := by unfold freqSq; positivity
  calc C * freqSq p ^ 2 ≤ C * (2 * (N : ℝ) ^ 2) ^ 2 := by gcongr
    _ = 4 * C * (N : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr

/-- At `A = 0` the only low mode is `p = 0`, which is not in the band, §73.6 [tube:packets]. -/
private theorem tube_arcs_zero {c₁ Ce k μ : ℝ} (hc₁ : 0 < c₁) (hk : |Ce| / c₁ + 1 ≤ k)
    (hμ : c₁ * k ^ 2 ≤ μ) {n : ℕ} [NeZero n] (p : Site n) (hp : lattice_shell p < tubeSize 0 k) :
    ¬ |gridSymbol p - μ| ≤ Ce * k := by
  intro h
  have h0 : lattice_shell p = 0 := by
    simp only [tubeSize, Nat.cast_zero, zero_mul, Nat.ceil_zero, pow_zero] at hp
    omega
  have hp0 : p = 0 := by
    simp only [lattice_shell] at h0
    have h1 : p.1.valMinAbs = 0 := by omega
    have h2 : p.2.valMinAbs = 0 := by omega
    exact Prod.ext ((ZMod.valMinAbs_eq_zero p.1).1 h1) ((ZMod.valMinAbs_eq_zero p.2).1 h2)
  have h3 : gridSymbol (0 : Site n) = 0 := by simp [gridSymbol]
  rw [hp0, h3, zero_sub, abs_neg] at h
  have hk1 : 1 ≤ k := le_trans (le_add_of_nonneg_left (by positivity)) hk
  have h4 : |Ce| + c₁ ≤ c₁ * k := by
    have := mul_le_mul_of_nonneg_left hk hc₁.le
    rwa [mul_add, mul_div_cancel₀ _ hc₁.ne', mul_one] at this
  have h5 : c₁ * k ^ 2 ≤ |Ce| * k :=
    calc c₁ * k ^ 2 ≤ μ := hμ
      _ ≤ |μ| := le_abs_self _
      _ ≤ Ce * k := h
      _ ≤ |Ce| * k := by gcongr; exact le_abs_self _
  nlinarith

/-! ### The arcs -/

/-- A point `(a, b)` within `ρ` of the circle of radius `r` lies in the rectangle of the arc whose
midpoint angle `2π i / m` is nearest to its angle, for every centre `(q₁, q₂)` within `1/2` of the
midpoint in each coordinate, §73.6 [tube:packets]. -/
private theorem tube_arcs_polar {a b r ρ : ℝ} (hr : 0 ≤ r)
    (h : |Real.sqrt (a ^ 2 + b ^ 2) - r| ≤ ρ) {m : ℕ} (hm : 0 < m) :
    ∃ i : Fin m, ∀ q₁ q₂ : ℝ, |q₁ - r * Real.cos (2 * Real.pi * i / m)| ≤ 1 / 2 →
      |q₂ - r * Real.sin (2 * Real.pi * i / m)| ≤ 1 / 2 →
      |(a - q₁) * Real.cos (2 * Real.pi * i / m) + (b - q₂) * Real.sin (2 * Real.pi * i / m)| ≤
          ρ + r * (Real.pi / m) ^ 2 / 2 + 1 ∧
        |(b - q₂) * Real.cos (2 * Real.pi * i / m) - (a - q₁) * Real.sin (2 * Real.pi * i / m)| ≤
          (r + ρ) * (Real.pi / m) + 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨a, b⟩ := ⟨_, rfl⟩
  have hz1 : ‖z‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, hz, Complex.normSq_mk, sq, sq]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Complex.arg z := ⟨_, rfl⟩
  have ha : ‖z‖ * Real.cos θ = a := by rw [hθ, Complex.norm_mul_cos_arg, hz]
  have hb : ‖z‖ * Real.sin θ = b := by rw [hθ, Complex.norm_mul_sin_arg, hz]
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = round (θ * m / (2 * Real.pi)) := ⟨_, rfl⟩
  have h0 : 0 ≤ j % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
  have h1 : j % (m : ℤ) < m := Int.emod_lt_of_pos _ hmZ
  refine ⟨⟨(j % (m : ℤ)).toNat, by omega⟩, ?_⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = 2 * Real.pi * j / m := ⟨_, rfl⟩
  have hij : φ = 2 * Real.pi * ((j % (m : ℤ)).toNat : ℕ) / m +
      (j / (m : ℤ) : ℤ) * (2 * Real.pi) := by
    have h2 : (((j % (m : ℤ)).toNat : ℕ) : ℝ) + (m : ℝ) * ((j / (m : ℤ) : ℤ) : ℝ) = j := by
      have h3 : (((j % (m : ℤ)).toNat : ℕ) : ℤ) + (m : ℤ) * (j / (m : ℤ)) = j := by
        rw [Int.toNat_of_nonneg h0]; exact Int.emod_add_mul_ediv j m
      exact_mod_cast h3
    rw [hφ, ← h2]; field_simp
  have hcos : Real.cos (2 * Real.pi * ((j % (m : ℤ)).toNat : ℕ) / m) = Real.cos φ := by
    rw [hij, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin (2 * Real.pi * ((j % (m : ℤ)).toNat : ℕ) / m) = Real.sin φ := by
    rw [hij, Real.sin_add_int_mul_two_pi]
  have hδ : |θ - φ| ≤ Real.pi / m := by
    have h2 : θ - φ = 2 * Real.pi / m * (θ * m / (2 * Real.pi) - j) := by
      rw [hφ]; field_simp
    rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / m)]
    calc 2 * Real.pi / m * |θ * m / (2 * Real.pi) - j| ≤ 2 * Real.pi / m * (1 / 2) := by
          gcongr; rw [hj]; exact abs_sub_round _
      _ = _ := by ring
  intro q₁ q₂ hq₁ hq₂
  simp only [hcos, hsin] at hq₁ hq₂ ⊢
  have hzr : ‖z‖ ≤ r + ρ := by rw [hz1]; linarith [(abs_le.1 h).2]
  have hzρ : |‖z‖ - r| ≤ ρ := by rw [hz1]; exact h
  have hc := Real.abs_cos_le_one φ
  have hs := Real.abs_sin_le_one φ
  have hcs := Real.cos_sq_add_sin_sq φ
  have hq1 : |(q₁ - r * Real.cos φ) * Real.cos φ| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_mul hq₁ hc (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have hq2 : |(q₂ - r * Real.sin φ) * Real.sin φ| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_mul hq₂ hs (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have hq3 : |(q₂ - r * Real.sin φ) * Real.cos φ| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_mul hq₂ hc (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have hq4 : |(q₁ - r * Real.cos φ) * Real.sin φ| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_mul hq₁ hs (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  rw [abs_le] at hq1 hq2 hq3 hq4
  constructor
  · have e1 : (a - q₁) * Real.cos φ + (b - q₂) * Real.sin φ =
        (‖z‖ - r) * Real.cos (θ - φ) - r * (1 - Real.cos (θ - φ)) -
          ((q₁ - r * Real.cos φ) * Real.cos φ + (q₂ - r * Real.sin φ) * Real.sin φ) := by
      rw [← ha, ← hb, Real.cos_sub]
      linear_combination (-r) * hcs
    have e2 : |(‖z‖ - r) * Real.cos (θ - φ)| ≤ ρ := by
      rw [abs_mul]
      exact (mul_le_mul hzρ (Real.abs_cos_le_one _) (abs_nonneg _)
        ((abs_nonneg _).trans hzρ)).trans_eq (mul_one _)
    have e3 : 1 - Real.cos (θ - φ) ≤ (Real.pi / m) ^ 2 / 2 := by
      have h2 := Real.one_sub_sq_div_two_le_cos (x := θ - φ)
      have h3 : (θ - φ) ^ 2 ≤ (Real.pi / m) ^ 2 := by
        rw [← sq_abs]; gcongr
      linarith
    have e4 : 0 ≤ r * (1 - Real.cos (θ - φ)) :=
      mul_nonneg hr (sub_nonneg.2 (Real.cos_le_one _))
    have e5 : r * (1 - Real.cos (θ - φ)) ≤ r * (Real.pi / m) ^ 2 / 2 := by
      rw [mul_div_assoc]; gcongr
    rw [e1, abs_le]
    obtain ⟨e6, e7⟩ := abs_le.1 e2
    constructor <;> linarith [hq1.1, hq1.2, hq2.1, hq2.2]
  · have e1 : (b - q₂) * Real.cos φ - (a - q₁) * Real.sin φ =
        ‖z‖ * Real.sin (θ - φ) -
          ((q₂ - r * Real.sin φ) * Real.cos φ - (q₁ - r * Real.cos φ) * Real.sin φ) := by
      rw [← ha, ← hb, Real.sin_sub]
      ring
    have e2 : |‖z‖ * Real.sin (θ - φ)| ≤ (r + ρ) * (Real.pi / m) := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg z)]
      exact mul_le_mul hzr (Real.abs_sin_le_abs.trans hδ) (abs_nonneg _)
        ((norm_nonneg z).trans hzr)
    rw [e1, abs_le]
    obtain ⟨e6, e7⟩ := abs_le.1 e2
    constructor <;> linarith [hq3.1, hq3.2, hq4.1, hq4.2]

/-- The band is covered by `O(√k)` arcs, each contained in a rectangle of frequencies of size `C'`
in the normal direction and `C' √k` in the tangential direction, §73.6 [tube:packets]. -/
theorem tube_arcs (A : ℕ) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (Ce : ℝ) : ∃ C k₀ : ℝ, 0 < C ∧ 1 ≤ k₀ ∧
    ∀ (n : ℕ) [NeZero n] (k μ : ℝ), k₀ ≤ k → tubeSize A k ^ 8 ≤ n ^ 3 → c₁ * k ^ 2 ≤ μ →
      μ ≤ C₁ * k ^ 2 → ∃ (m : ℕ) (e : Fin m → ℝ × ℝ) (p₀ : Fin m → Site n),
        (m : ℝ) ≤ C * Real.sqrt k ∧ (∀ i, (e i).1 ^ 2 + (e i).2 ^ 2 = 1) ∧
        ∀ p : Site n, lattice_shell p < tubeSize A k → |gridSymbol p - μ| ≤ Ce * k → ∃ i,
          |((p.1.valMinAbs - (p₀ i).1.valMinAbs : ℤ) : ℝ) * (e i).1 +
              ((p.2.valMinAbs - (p₀ i).2.valMinAbs : ℤ) : ℝ) * (e i).2| ≤ C ∧
            |((p.2.valMinAbs - (p₀ i).2.valMinAbs : ℤ) : ℝ) * (e i).1 -
              ((p.1.valMinAbs - (p₀ i).1.valMinAbs : ℤ) : ℝ) * (e i).2| ≤ C * Real.sqrt k := by
  obtain ⟨E, hE, hsym⟩ := tube_arcs_symbol
  obtain ⟨B, hB⟩ : ∃ B, B = Real.sqrt |C₁| := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ Real.sqrt_nonneg _
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (|Ce| + E) / (2 * Real.pi * Real.sqrt c₁) := ⟨_, rfl⟩
  have hsc : 0 < Real.sqrt c₁ := Real.sqrt_pos.2 hc₁
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = max (max (ρ + Real.pi * B / 4 + 1) (B / 2 + Real.pi * ρ + 1)) 2 :=
    ⟨_, rfl⟩
  have hC1 : ρ + Real.pi * B / 4 + 1 ≤ C := hC ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : B / 2 + Real.pi * ρ + 1 ≤ C := hC ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : 2 ≤ C := hC ▸ le_max_right _ _
  refine ⟨C, max (B + 4) (|Ce| / c₁ + 1), by linarith, le_max_of_le_left (by linarith), ?_⟩
  intro n _ k μ hk hN hμ hμ'
  have hkB : B + 4 ≤ k := (le_max_left _ _).trans hk
  have hkC : |Ce| / c₁ + 1 ≤ k := (le_max_right _ _).trans hk
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · refine ⟨0, fun i => i.elim0, fun i => i.elim0, by rw [Nat.cast_zero]; positivity,
      fun i => i.elim0, fun p hp hb => ?_⟩
    exact absurd hb (tube_arcs_zero hc₁ hkC hμ p hp)
  have hkn : k ^ 8 ≤ (n : ℝ) ^ 3 :=
    (pow_le_pow_left₀ hk0.le (tube_arcs_size_ge hA hk1) 8).trans (by exact_mod_cast hN)
  have hn2 : k ^ 2 ≤ (n : ℝ) := tube_arcs_side hk1 hkn
  have hN4 : tubeSize A k ^ 4 ≤ n ^ 2 := by
    refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
    rw [← pow_mul, ← pow_mul]
    exact hN.trans (Nat.pow_le_pow_right (NeZero.pos n) (by norm_num))
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hsk1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 hk1
  have hsk2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈Real.sqrt k⌉₊ := ⟨_, rfl⟩
  have hmk : Real.sqrt k ≤ m := hm ▸ Nat.le_ceil _
  have hm0 : 0 < m := by rw [hm]; exact Nat.ceil_pos.2 hsk
  have hm2 : (m : ℝ) ≤ 2 * Real.sqrt k := by
    have := Nat.ceil_lt_add_one hsk.le
    rw [← hm] at this; linarith
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have hC₁ : 0 ≤ C₁ :=
    le_of_lt (pos_of_mul_pos_left (hμ0.trans_le hμ') (by positivity))
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt μ / (2 * Real.pi) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; have := Real.sqrt_pos.2 hμ0; positivity
  have hsμ : Real.sqrt μ ≤ B * k := by
    rw [hB, abs_of_nonneg hC₁, ← Real.sqrt_sq hk0.le, ← Real.sqrt_mul hC₁]
    exact Real.sqrt_le_sqrt hμ'
  have hsμ' : Real.sqrt c₁ * k ≤ Real.sqrt μ := by
    rw [← Real.sqrt_sq hk0.le, ← Real.sqrt_mul hc₁.le]
    exact Real.sqrt_le_sqrt hμ
  have hrB : r ≤ B * k / (2 * Real.pi) := by rw [hr]; gcongr
  have hrB' : r ≤ B * k / 6 := by
    refine hrB.trans ?_
    gcongr
    linarith [Real.pi_gt_three]
  have hval : ∀ x : ℝ, |x| ≤ r → ((round x : ZMod n)).valMinAbs = round x := by
    intro x hx
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
    have h1 : |(round x : ℝ)| ≤ r + 1 / 2 := by
      have h2 := abs_sub_round x
      have h3 := abs_sub_abs_le_abs_sub (round x : ℝ) x
      rw [abs_sub_comm] at h3
      linarith
    have h4 : |(round x : ℝ)| * 2 < n := by
      have h5 : (B + 4) * k ≤ k * k := mul_le_mul_of_nonneg_right hkB hk0.le
      have h6 : 0 ≤ B * k := mul_nonneg hB0 hk0.le
      nlinarith
    have h7 : |round x| * 2 < (n : ℤ) := by exact_mod_cast h4
    have h8 := le_abs_self (round x)
    have h9 := neg_abs_le (round x)
    exact Set.mem_Ioc.2 ⟨by omega, by omega⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin m → ℝ, φ = fun i : Fin m => 2 * Real.pi * i / m := ⟨_, rfl⟩
  refine ⟨m, fun i => (Real.cos (φ i), Real.sin (φ i)),
    fun i => ((round (r * Real.cos (φ i)) : ZMod n), (round (r * Real.sin (φ i)) : ZMod n)),
    hm2.trans (by gcongr), fun i => Real.cos_sq_add_sin_sq _, ?_⟩
  intro p hp hb
  have hf : |4 * Real.pi ^ 2 * freqSq p - μ| ≤ (|Ce| + E) * k := by
    have h1 := hsym n _ hN4 p hp
    have h2 : Ce * k ≤ |Ce| * k := by gcongr; exact le_abs_self _
    have h3 : E ≤ E * k := le_mul_of_one_le_right hE hk1
    have h4 := abs_sub_le (4 * Real.pi ^ 2 * freqSq p) (gridSymbol p) μ
    rw [abs_sub_comm] at h1
    rw [add_mul]; linarith
  have hrad : |Real.sqrt ((p.1.valMinAbs : ℝ) ^ 2 + (p.2.valMinAbs : ℝ) ^ 2) - r| ≤ ρ := by
    have hfr : (p.1.valMinAbs : ℝ) ^ 2 + (p.2.valMinAbs : ℝ) ^ 2 = freqSq p := rfl
    rw [hfr]
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (freqSq p) := ⟨_, rfl⟩
    rw [← hs]
    have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
    have hs2 : s ^ 2 = freqSq p := hs ▸ Real.sq_sqrt (by unfold freqSq; positivity)
    have hr1 : Real.sqrt c₁ * k / (2 * Real.pi) ≤ r := by rw [hr]; gcongr
    have hr2 : 4 * Real.pi ^ 2 * r ^ 2 = μ := by
      rw [hr, div_pow, Real.sq_sqrt hμ0.le]; field_simp; ring
    have h1 : 4 * Real.pi ^ 2 * (|s - r| * (s + r)) ≤ (|Ce| + E) * k := by
      have h2 : |s - r| * (s + r) = |s ^ 2 - r ^ 2| := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hs0 hr0.le), mul_comm]
      rw [h2, ← abs_of_pos (show (0 : ℝ) < 4 * Real.pi ^ 2 by positivity), ← abs_mul, mul_sub,
        hs2, hr2]
      exact hf
    have h3 : 4 * Real.pi ^ 2 * (|s - r| * (Real.sqrt c₁ * k / (2 * Real.pi))) ≤
        (|Ce| + E) * k := by
      refine le_trans ?_ h1
      gcongr
      linarith
    rw [hρ, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hk0
    calc |s - r| * (2 * Real.pi * Real.sqrt c₁) * k
        = 4 * Real.pi ^ 2 * (|s - r| * (Real.sqrt c₁ * k / (2 * Real.pi))) := by
          field_simp; ring
      _ ≤ _ := h3
  obtain ⟨i, hi⟩ := tube_arcs_polar hr0.le hrad hm0
  have hi' : φ i = 2 * Real.pi * i / m := by rw [hφ]
  rw [← hi'] at hi
  obtain ⟨h1, h2⟩ := hi (round (r * Real.cos (φ i))) (round (r * Real.sin (φ i)))
    (by rw [abs_sub_comm]; exact abs_sub_round _) (by rw [abs_sub_comm]; exact abs_sub_round _)
  have hv1 := hval (r * Real.cos (φ i)) (by
    rw [abs_mul, abs_of_nonneg hr0.le]
    exact mul_le_of_le_one_right hr0.le (Real.abs_cos_le_one _))
  have hv2 := hval (r * Real.sin (φ i)) (by
    rw [abs_mul, abs_of_nonneg hr0.le]
    exact mul_le_of_le_one_right hr0.le (Real.abs_sin_le_one _))
  have hpm : Real.pi / m ≤ Real.pi / Real.sqrt k := by gcongr
  refine ⟨i, ?_, ?_⟩
  · simp only [hv1, hv2, Int.cast_sub]
    refine h1.trans (le_trans ?_ hC1)
    have h3 : (Real.pi / m) ^ 2 ≤ Real.pi ^ 2 / k := by
      refine (pow_le_pow_left₀ (by positivity) hpm 2).trans_eq ?_
      rw [div_pow, Real.sq_sqrt hk0.le]
    have h4 : r * (Real.pi / m) ^ 2 ≤ B * k / (2 * Real.pi) * (Real.pi ^ 2 / k) := by
      gcongr
    have h5 : B * k / (2 * Real.pi) * (Real.pi ^ 2 / k) = Real.pi * B / 2 := by
      field_simp
    linarith
  · simp only [hv1, hv2, Int.cast_sub]
    refine h2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hC2 hsk.le))
    have h3 : (r + ρ) * (Real.pi / m) ≤
        (B * k / (2 * Real.pi) + ρ) * (Real.pi / Real.sqrt k) := by
      gcongr
    have h4 : (B * k / (2 * Real.pi) + ρ) * (Real.pi / Real.sqrt k) =
        B / 2 * Real.sqrt k + Real.pi * ρ / Real.sqrt k := by
      field_simp
      rw [Real.sq_sqrt hk0.le]
    have h5 : Real.pi * ρ / Real.sqrt k ≤ Real.pi * ρ * Real.sqrt k :=
      (div_le_self (by positivity) hsk1).trans (le_mul_of_one_le_right (by positivity) hsk1)
    linarith

/-! ### The test vector of one arc -/

/-- A rotated rectangle with half sides `a, b ≥ 4` has a set of at least `a b / 4` and at most `a b`
integer points, uniformly over the orientations, §73.6 [tube:packets]. -/
private theorem tube_arcs_lattice {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) {a b : ℝ}
    (ha : 4 ≤ a) (hb : 4 ≤ b) :
    ∃ R : Finset (ℤ × ℤ), a * b / 4 ≤ R.card ∧ (R.card : ℝ) ≤ a * b ∧
      ∀ j ∈ R, |j.1 * e.1 + j.2 * e.2| ≤ a ∧ |j.2 * e.1 - j.1 * e.2| ≤ b := by
  have he1 : |e.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg e.2])
  have he2 : |e.2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg e.1])
  have hhalf : ∀ x : ℝ, 4 ≤ x → ∃ A : ℕ, (2 * A + 1 : ℝ) ≤ x ∧ x / 2 ≤ 2 * A + 1 := by
    intro x hx
    refine ⟨⌊(x - 1) / 2⌋₊, ?_, ?_⟩
    · have := Nat.floor_le (show 0 ≤ (x - 1) / 2 by linarith)
      linarith
    · have := Nat.lt_floor_add_one ((x - 1) / 2)
      linarith
  obtain ⟨A, hA1, hA2⟩ := hhalf a ha
  obtain ⟨B, hB1, hB2⟩ := hhalf b hb
  obtain ⟨f, hf⟩ : ∃ f : ℤ × ℤ → ℤ × ℤ, f = fun t =>
      (round (2 * t.1 * e.1 - 2 * t.2 * e.2), round (2 * t.1 * e.2 + 2 * t.2 * e.1)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Finset (ℤ × ℤ),
      G = Finset.Icc (-(A : ℤ)) A ×ˢ Finset.Icc (-(B : ℤ)) B := ⟨_, rfl⟩
  have hclose : ∀ t : ℤ × ℤ, |((f t).1 : ℝ) - (2 * t.1 * e.1 - 2 * t.2 * e.2)| ≤ 1 / 2 ∧
      |((f t).2 : ℝ) - (2 * t.1 * e.2 + 2 * t.2 * e.1)| ≤ 1 / 2 := by
    intro t
    rw [hf]
    exact ⟨by rw [abs_sub_comm]; exact abs_sub_round _,
      by rw [abs_sub_comm]; exact abs_sub_round _⟩
  have hinj : Set.InjOn f G := by
    intro s _ t _ h
    by_contra hne
    have h1 : 1 ≤ (s.1 - t.1) ^ 2 + (s.2 - t.2) ^ 2 := by
      have h2 : s.1 - t.1 ≠ 0 ∨ s.2 - t.2 ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hne (Prod.ext (sub_eq_zero.1 hc.1) (sub_eq_zero.1 hc.2))
      rcases h2 with h2 | h2
      · have := sq_pos_of_ne_zero h2
        nlinarith [sq_nonneg (s.2 - t.2)]
      · have := sq_pos_of_ne_zero h2
        nlinarith [sq_nonneg (s.1 - t.1)]
    have h3 : (1 : ℝ) ≤ ((s.1 : ℝ) - t.1) ^ 2 + ((s.2 : ℝ) - t.2) ^ 2 := by exact_mod_cast h1
    obtain ⟨x1, x2⟩ := hclose s
    obtain ⟨y1, y2⟩ := hclose t
    rw [h] at x1 x2
    have d1 : |(2 * s.1 * e.1 - 2 * s.2 * e.2) - (2 * t.1 * e.1 - 2 * t.2 * e.2)| ≤ 1 := by
      rw [abs_le] at x1 y1 ⊢
      constructor <;> linarith [x1.1, x1.2, y1.1, y1.2]
    have d2 : |(2 * s.1 * e.2 + 2 * s.2 * e.1) - (2 * t.1 * e.2 + 2 * t.2 * e.1)| ≤ 1 := by
      rw [abs_le] at x2 y2 ⊢
      constructor <;> linarith [x2.1, x2.2, y2.1, y2.2]
    have d3 := (sq_le_one_iff_abs_le_one _).2 d1
    have d4 := (sq_le_one_iff_abs_le_one _).2 d2
    have d5 : ((2 * s.1 * e.1 - 2 * s.2 * e.2) - (2 * t.1 * e.1 - 2 * t.2 * e.2)) ^ 2 +
        ((2 * s.1 * e.2 + 2 * s.2 * e.1) - (2 * t.1 * e.2 + 2 * t.2 * e.1)) ^ 2 =
          4 * (((s.1 : ℝ) - t.1) ^ 2 + ((s.2 : ℝ) - t.2) ^ 2) := by
      linear_combination (4 * (((s.1 : ℝ) - t.1) ^ 2 + ((s.2 : ℝ) - t.2) ^ 2)) * he
    linarith
  have hcard : (G.image f).card = (2 * A + 1) * (2 * B + 1) := by
    have hside : ∀ N : ℕ, ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := fun N => by omega
    rw [Finset.card_image_of_injOn hinj, hG, Finset.card_product, Int.card_Icc, Int.card_Icc,
      hside, hside]
  have hcard' : ((G.image f).card : ℝ) = (2 * A + 1) * (2 * B + 1) := by
    rw [hcard]; push_cast; ring
  refine ⟨G.image f, ?_, ?_, ?_⟩
  · rw [hcard']
    calc a * b / 4 = a / 2 * (b / 2) := by ring
      _ ≤ _ := by gcongr
  · rw [hcard']
    gcongr
  · intro j hj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hj
    rw [hG, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at ht
    have ht1 : |(t.1 : ℝ)| ≤ A := by
      rw [abs_le]; exact ⟨by exact_mod_cast ht.1.1, by exact_mod_cast ht.1.2⟩
    have ht2 : |(t.2 : ℝ)| ≤ B := by
      rw [abs_le]; exact ⟨by exact_mod_cast ht.2.1, by exact_mod_cast ht.2.2⟩
    obtain ⟨x1, x2⟩ := hclose t
    have hmul : ∀ u v : ℝ, |u| ≤ 1 / 2 → |v| ≤ 1 → |u * v| ≤ 1 / 2 := by
      intro u v hu hv
      rw [abs_mul]
      exact (mul_le_mul hu hv (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
    constructor
    · have d1 := hmul _ _ x1 he1
      have d2 := hmul _ _ x2 he2
      have d3 : ((f t).1 : ℝ) * e.1 + (f t).2 * e.2 = 2 * t.1 +
          (((f t).1 - (2 * t.1 * e.1 - 2 * t.2 * e.2)) * e.1 +
            ((f t).2 - (2 * t.1 * e.2 + 2 * t.2 * e.1)) * e.2) := by
        linear_combination (2 * (t.1 : ℝ)) * he
      rw [d3, abs_le]
      rw [abs_le] at d1 d2 ht1
      constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, ht1.1, ht1.2]
    · have d1 := hmul _ _ x2 he1
      have d2 := hmul _ _ x1 he2
      have d3 : ((f t).2 : ℝ) * e.1 - (f t).1 * e.2 = 2 * t.2 +
          (((f t).2 - (2 * t.1 * e.2 + 2 * t.2 * e.1)) * e.1 -
            ((f t).1 - (2 * t.1 * e.1 - 2 * t.2 * e.2)) * e.2) := by
        linear_combination (2 * (t.2 : ℝ)) * he
      rw [d3, abs_le]
      rw [abs_le] at d1 d2 ht2
      constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, ht2.1, ht2.2]

/-- The character has modulus one, §73.1 [tube:fourier]. -/
private theorem tube_arcs_phase_norm {n : ℕ} [NeZero n] (p x : Site n) :
    ‖Anderson2D.Fourier.phase n p x‖ = 1 := by
  simp [Anderson2D.Fourier.phase, ZMod.stdAddChar_apply, Circle.norm_coe]

/-- The character is multiplicative in the frequency, §73.1 [tube:fourier]. -/
private theorem tube_arcs_phase_freq {n : ℕ} [NeZero n] (p q x : Site n) :
    Anderson2D.Fourier.phase n (p + q) x =
      Anderson2D.Fourier.phase n p x * Anderson2D.Fourier.phase n q x := by
  simp only [Anderson2D.Fourier.phase, Prod.fst_add, Prod.snd_add, add_mul,
    AddChar.map_add_eq_mul]
  ring

/-- The character is multiplicative in the site, §73.1 [tube:fourier]. -/
private theorem tube_arcs_phase_site {n : ℕ} [NeZero n] (p x y : Site n) :
    Anderson2D.Fourier.phase n p (x + y) =
      Anderson2D.Fourier.phase n p x * Anderson2D.Fourier.phase n p y := by
  simp only [Anderson2D.Fourier.phase, Prod.fst_add, Prod.snd_add, mul_add,
    AddChar.map_add_eq_mul]
  ring

/-- The character at integer frequency and site is `exp (2π i d · j / n)`,
§73.1 [tube:fourier]. -/
private theorem tube_arcs_phase_int {n : ℕ} [NeZero n] (d j : ℤ × ℤ) :
    Anderson2D.Fourier.phase n ((d.1 : ZMod n), (d.2 : ZMod n))
        ((j.1 : ZMod n), (j.2 : ZMod n)) =
      Complex.exp (((2 * Real.pi * (d.1 * j.1 + d.2 * j.2 : ℤ) / n : ℝ) : ℂ) * Complex.I) := by
  simp only [Anderson2D.Fourier.phase]
  rw [← AddChar.map_add_eq_mul, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add,
    ZMod.stdAddChar_coe]
  push_cast
  ring_nf

/-- One vector for a rectangle of frequencies: a unit vector on `O(n² / √k)` sites whose Fourier
coefficients on the rectangle have modulus at least `c k^{-1/4}`, uniformly over the orientations,
§73.6 [tube:packets]. -/
theorem tube_arc_test (C : ℝ) : ∃ c C' k₀ : ℝ, 0 < c ∧ 0 < C' ∧ 1 ≤ k₀ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℝ), k₀ ≤ k → k ^ 8 ≤ n ^ 3 → ∀ e : ℝ × ℝ, e.1 ^ 2 + e.2 ^ 2 = 1 →
      ∀ p₀ : Site n, ∃ (w : Site n → ℂ) (S : Finset (Site n)),
        (S.card : ℝ) ≤ C' * (n ^ 2 / Real.sqrt k) ∧ (∀ x ∉ S, w x = 0) ∧ ∑ x, ‖w x‖ ^ 2 = 1 ∧
        ∀ d : ℤ × ℤ, |d.1 * e.1 + d.2 * e.2| ≤ C → |d.2 * e.1 - d.1 * e.2| ≤ C * Real.sqrt k →
          c / Real.sqrt k ≤ ‖tubeHat w (p₀.1 + (d.1 : ZMod n), p₀.2 + (d.2 : ZMod n))‖ ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M, M = max |C| 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM ▸ le_max_right _ _
  have hCM : C ≤ M := hM ▸ (le_abs_self C).trans (le_max_left _ _)
  obtain ⟨c₁, hc⟩ : ∃ c₁ : ℝ, c₁ = 1 / (32 * M) := ⟨_, rfl⟩
  have hc0 : 0 < c₁ := by rw [hc]; positivity
  have hcM : M * c₁ = 1 / 32 := by rw [hc]; field_simp
  have hc1 : c₁ ≤ 1 / 32 := by nlinarith
  refine ⟨c₁ ^ 2 / 8, c₁ ^ 2, 4 / c₁, by positivity, by positivity,
    by rw [le_div_iff₀ hc0]; linarith, ?_⟩
  intro n _ k hk hkn e he p₀
  have hk4 : 4 ≤ c₁ * k := by rwa [div_le_iff₀ hc0, mul_comm] at hk
  have hk1 : 1 ≤ k := by
    have : 4 / c₁ ≥ 1 := by rw [ge_iff_le, le_div_iff₀ hc0]; linarith
    linarith
  have hk0 : 0 < k := by linarith
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hsk1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 hk1
  have hsk2 : Real.sqrt k ≤ k := by
    have := Real.mul_self_sqrt hk0.le
    nlinarith
  have hn2 : k ^ 2 ≤ (n : ℝ) := tube_arcs_side hk1 hkn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨a, ha⟩ : ∃ a, a = c₁ * n := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = c₁ * n / Real.sqrt k := ⟨_, rfl⟩
  have hb4 : 4 ≤ b := by
    rw [hb, le_div_iff₀ hsk]
    calc 4 * Real.sqrt k ≤ (c₁ * k) * k := by gcongr
      _ = c₁ * k ^ 2 := by ring
      _ ≤ c₁ * n := by gcongr
  have hba : b ≤ a := by rw [ha, hb]; exact div_le_self (by positivity) hsk1
  have ha4 : 4 ≤ a := hb4.trans hba
  have hab : a * b = c₁ ^ 2 * (n ^ 2 / Real.sqrt k) := by rw [ha, hb]; ring
  obtain ⟨R, hR1, hR2, hR3⟩ := tube_arcs_lattice he ha4 hb4
  obtain ⟨g, hg⟩ : ∃ g : ℤ × ℤ → Site n, g = fun j => ((j.1 : ZMod n), (j.2 : ZMod n)) :=
    ⟨_, rfl⟩
  have he1 : |e.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg e.2])
  have he2 : |e.2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg e.1])
  have hmul : ∀ u v x y : ℝ, |u| ≤ x → |v| ≤ y → |u * v| ≤ x * y := by
    intro u v x y hu hv
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  -- the integer points do not wrap around the square
  have hsize : ∀ j ∈ R, |(j.1 : ℝ)| ≤ 2 * a ∧ |(j.2 : ℝ)| ≤ 2 * a := by
    intro j hj
    obtain ⟨h1, h2⟩ := hR3 j hj
    have h2' := h2.trans hba
    have e1 : (j.1 : ℝ) = (j.1 * e.1 + j.2 * e.2) * e.1 - (j.2 * e.1 - j.1 * e.2) * e.2 := by
      linear_combination (-(j.1 : ℝ)) * he
    have e2 : (j.2 : ℝ) = (j.1 * e.1 + j.2 * e.2) * e.2 + (j.2 * e.1 - j.1 * e.2) * e.1 := by
      linear_combination (-(j.2 : ℝ)) * he
    constructor
    · rw [e1]
      refine (abs_sub _ _).trans ?_
      linarith [hmul _ _ _ _ h1 he1, hmul _ _ _ _ h2' he2]
    · rw [e2]
      refine (abs_add_le _ _).trans ?_
      linarith [hmul _ _ _ _ h1 he2, hmul _ _ _ _ h2' he1]
  have han : 4 * a < n := by
    rw [ha]; nlinarith
  have hinj : Set.InjOn g R := by
    intro s hs t ht h
    have key : ∀ x y : ℤ, |(x : ℝ)| ≤ 2 * a → |(y : ℝ)| ≤ 2 * a → (x : ZMod n) = y → x = y := by
      intro x y hx hy hxy
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hxy
      have h1 : |(y : ℝ) - x| < n := by
        refine lt_of_le_of_lt (abs_sub _ _) ?_
        linarith
      have h2 : |y - x| < (n : ℤ) := by exact_mod_cast h1
      have := Int.eq_zero_of_abs_lt_dvd hxy h2
      omega
    rw [hg] at h
    exact Prod.ext (key _ _ (hsize s hs).1 (hsize t ht).1 (congrArg Prod.fst h))
      (key _ _ (hsize s hs).2 (hsize t ht).2 (congrArg Prod.snd h))
  have hR0 : (0 : ℝ) < R.card := lt_of_lt_of_le (by positivity) hR1
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (Real.sqrt R.card)⁻¹ := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hα2 : α ^ 2 = (R.card : ℝ)⁻¹ := by rw [hα, inv_pow, Real.sq_sqrt hR0.le]
  obtain ⟨w, hw⟩ : ∃ w : Site n → ℂ, w = fun x =>
      if x ∈ R.image g then (α : ℂ) * Anderson2D.Fourier.phase n p₀ x else 0 := ⟨_, rfl⟩
  have hScard : (R.image g).card = R.card := Finset.card_image_of_injOn hinj
  refine ⟨w, R.image g, ?_, fun x hx => by rw [hw]; exact ite_eq_right hx, ?_, ?_⟩
  · rw [hScard, ← hab]; exact hR2
  · have h1 : ∀ x, ‖w x‖ ^ 2 = if x ∈ R.image g then α ^ 2 else 0 := by
      intro x
      rw [hw]
      dsimp only
      split_ifs
      · rw [norm_mul, tube_arcs_phase_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hα0]
      · rw [norm_zero, zero_pow two_ne_zero]
    simp only [h1]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hScard, nsmul_eq_mul, hα2,
      mul_inv_cancel₀ hR0.ne']
  intro d hd1 hd2
  have hq : (p₀.1 + (d.1 : ZMod n), p₀.2 + (d.2 : ZMod n)) = p₀ + g d := by
    rw [hg]; exact Prod.ext (by simp) (by simp)
  have hsum : ∑ x, star (Anderson2D.Fourier.phase n (p₀ + g d) x) * w x =
      (α : ℂ) * ∑ j ∈ R, star (Anderson2D.Fourier.phase n (g d) (g j)) := by
    have h1 : ∀ x, star (Anderson2D.Fourier.phase n (p₀ + g d) x) * w x =
        if x ∈ R.image g then (α : ℂ) * star (Anderson2D.Fourier.phase n (g d) x) else 0 := by
      intro x
      rw [hw]
      dsimp only
      split_ifs
      · have h2 : star (Anderson2D.Fourier.phase n p₀ x) * Anderson2D.Fourier.phase n p₀ x = 1 := by
          rw [← starRingEnd_apply, Complex.conj_mul', tube_arcs_phase_norm]
          norm_num
        rw [tube_arcs_phase_freq, star_mul']
        linear_combination ((α : ℂ) * star (Anderson2D.Fourier.phase n (g d) x)) * h2
      · rw [mul_zero]
    simp only [h1]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, Finset.sum_image hinj]
  have hhat : tubeHat w (p₀ + g d) =
      (n : ℂ)⁻¹ * ((α : ℂ) * ∑ j ∈ R, star (Anderson2D.Fourier.phase n (g d) (g j))) := by
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [← hsum, tubeHat, gridHat]
    field_simp
  have hcos : ∀ j ∈ R, (3 : ℝ) / 4 ≤ (star (Anderson2D.Fourier.phase n (g d) (g j))).re := by
    intro j hj
    obtain ⟨h1, h2⟩ := hR3 j hj
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * Real.pi * (d.1 * j.1 + d.2 * j.2 : ℤ) / n := ⟨_, rfl⟩
    have h3 : (star (Anderson2D.Fourier.phase n (g d) (g j))).re = Real.cos θ := by
      rw [hg]
      dsimp only
      rw [tube_arcs_phase_int, ← hθ, Complex.star_def, Complex.conj_re,
        Complex.exp_ofReal_mul_I_re]
    have h4 : |((d.1 * j.1 + d.2 * j.2 : ℤ) : ℝ)| ≤ n / 16 := by
      have e1 : ((d.1 * j.1 + d.2 * j.2 : ℤ) : ℝ) =
          (d.1 * e.1 + d.2 * e.2) * (j.1 * e.1 + j.2 * e.2) +
            (d.2 * e.1 - d.1 * e.2) * (j.2 * e.1 - j.1 * e.2) := by
        push_cast
        linear_combination (-((d.1 : ℝ) * j.1 + d.2 * j.2)) * he
      have e2 := hmul _ _ _ _ (hd1.trans hCM) h1
      have e3 := hmul _ _ _ _ (hd2.trans (mul_le_mul_of_nonneg_right hCM hsk.le)) h2
      have e4 : M * Real.sqrt k * b = M * a := by
        rw [ha, hb]; field_simp
      have e5 : M * a = n / 32 := by rw [ha, ← mul_assoc, hcM]; ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      linarith
    have h5 : |θ| ≤ 2 / 5 := by
      rw [hθ, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_pos hn0, div_le_iff₀ hn0]
      calc 2 * Real.pi * |((d.1 * j.1 + d.2 * j.2 : ℤ) : ℝ)| ≤ 2 * Real.pi * (n / 16) := by
            gcongr
        _ ≤ 2 / 5 * n := by nlinarith [Real.pi_lt_d2]
    rw [h3]
    have h6 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h7 : θ ^ 2 ≤ (2 / 5) ^ 2 := by rw [← sq_abs]; gcongr
    linarith
  have hnorm : 3 / 4 * (R.card : ℝ) ≤
      ‖∑ j ∈ R, star (Anderson2D.Fourier.phase n (g d) (g j))‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    calc 3 / 4 * (R.card : ℝ) = ∑ _j ∈ R, (3 / 4 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hcos
  rw [hq, hhat, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hα0, mul_pow, mul_pow, hα2]
  have h1 : (9 / 64 : ℝ) * c₁ ^ 2 / Real.sqrt k ≤ (n : ℝ)⁻¹ ^ 2 * ((R.card : ℝ)⁻¹ *
      (3 / 4 * (R.card : ℝ)) ^ 2) := by
    have h2 : (n : ℝ)⁻¹ ^ 2 * ((R.card : ℝ)⁻¹ * (3 / 4 * (R.card : ℝ)) ^ 2) =
        9 / 16 * (R.card : ℝ) / n ^ 2 := by
      field_simp
      ring
    have h3 : c₁ ^ 2 * (n ^ 2 / Real.sqrt k) / 4 ≤ R.card := hab ▸ hR1
    rw [h2, le_div_iff₀ (by positivity)]
    calc 9 / 64 * c₁ ^ 2 / Real.sqrt k * n ^ 2
        = 9 / 16 * (c₁ ^ 2 * (n ^ 2 / Real.sqrt k) / 4) := by ring
      _ ≤ _ := by gcongr
  refine le_trans ?_ (h1.trans (by gcongr))
  gcongr
  linarith [sq_nonneg c₁]

/-! ### The tests of the band -/

/-- The overlaps of a function with all translates of a vector, by Parseval,
§73.6 [tube:packets]. -/
private theorem tube_arcs_corr {n : ℕ} [NeZero n] (w f : Site n → ℂ) :
    ∑ y, ‖∑ x, star (w (x - y)) * tubeInv f x‖ ^ 2 =
      (n : ℝ) ^ 2 * ∑ p, ‖tubeHat w p‖ ^ 2 * ‖f p‖ ^ 2 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have key : ∀ y, ∑ x, star (w (x - y)) * tubeInv f x =
      tubeInv (fun p => (n : ℂ) * star (tubeHat w p) * f p) y := by
    intro y
    have e1 : ∑ x, star (w (x - y)) * tubeInv f x = ∑ x, star (w x) * tubeInv f (x + y) :=
      (Equiv.sum_comp (Equiv.addRight y) fun x => star (w (x - y)) * tubeInv f x).symm.trans
        (Finset.sum_congr rfl fun x _ => by simp)
    have e2 : ∀ p, (n : ℂ) * star (tubeHat w p) =
        ∑ x, Anderson2D.Fourier.phase n p x * star (w x) := by
      intro p
      simp only [tubeHat, gridHat, star_mul', star_sum, star_star, star_inv₀, star_pow,
        star_natCast]
      rw [← mul_assoc, ← mul_assoc]
      have : (n : ℂ) * n * ((n : ℂ) ^ 2)⁻¹ = 1 := by field_simp
      rw [this, one_mul]
    rw [e1]
    simp only [tubeInv, e2, tube_arcs_phase_site, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => by ring
  simp only [key]
  rw [← (tubeHat_inv (tubeInv fun p => (n : ℂ) * star (tubeHat w p) * f p)).2.2,
    (tubeHat_inv _).2.1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_mul, norm_mul, norm_star, Complex.norm_natCast]; ring

/-- The mass of `P₀ f` against the overlaps with the translates of `O(√k)` vectors on `O(n² / √k)`
sites, §73.6 [tube:packets]. The vectors do not depend on `f`. -/
theorem tube_ring_tests (A : ℕ) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (Ce : ℝ) : ∃ C k₀ : ℝ, 0 < C ∧
    1 ≤ k₀ ∧ ∀ (n : ℕ) [NeZero n] (k μ : ℝ), k₀ ≤ k → tubeSize A k ^ 8 ≤ n ^ 3 →
      c₁ * k ^ 2 ≤ μ → μ ≤ C₁ * k ^ 2 →
      ∃ (m : ℕ) (w : Fin m → Site n → ℂ) (S : Fin m → Finset (Site n)),
        (m : ℝ) ≤ C * Real.sqrt k ∧
        (∀ i, ((S i).card : ℝ) ≤ C * (n ^ 2 / Real.sqrt k) ∧ (∀ x ∉ S i, w i x = 0) ∧
          ∑ x, ‖w i x‖ ^ 2 = 1) ∧
        ∀ f : Site n → ℂ, ∑ p, ‖tubeRing (tubeSize A k) k μ Ce f p‖ ^ 2 ≤
          C * (Real.sqrt k / n ^ 2) * ∑ i, ∑ y, ‖∑ x, star (w i (x - y)) * tubeInv f x‖ ^ 2 := by
  obtain ⟨C, k₁, hC, hk₁, ha⟩ := tube_arcs A (C₁ := C₁) hc₁ Ce
  obtain ⟨c, C', k₂, hc, hC', hk₂, ht⟩ := tube_arc_test C
  refine ⟨max (max C C') c⁻¹, max (max k₁ k₂) (|Ce| / c₁ + 1), by positivity,
    le_max_of_le_left (le_max_of_le_left hk₁), ?_⟩
  intro n _ k μ hk hN hμ hμ'
  have hk1 : k₁ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hk2 : k₂ ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hk3 : |Ce| / c₁ + 1 ≤ k := (le_max_right _ _).trans hk
  have hk0 : 0 < k := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · -- only the frequency zero, which is not in the band
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, by rw [Nat.cast_zero]; positivity,
      fun i => i.elim0, fun f => ?_⟩
    have : ∀ p, tubeRing (tubeSize 0 k) k μ Ce f p = 0 := fun p =>
      ite_eq_right fun h => tube_arcs_zero hc₁ hk3 hμ p h.1 h.2
    simp [this]
  obtain ⟨m, e, p₀, hm, he, ha⟩ := ha n k μ hk1 hN hμ hμ'
  have hkn : k ^ 8 ≤ (n : ℝ) ^ 3 :=
    (pow_le_pow_left₀ hk0.le (tube_arcs_size_ge hA (hk₁.trans hk1)) 8).trans (by exact_mod_cast hN)
  choose w S hS hw0 hw1 hwc using fun i => ht n k hk2 hkn (e i) (he i) (p₀ i)
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  refine ⟨m, w, S, hm.trans ?_, fun i => ⟨(hS i).trans ?_, hw0 i, hw1 i⟩, fun f => ?_⟩
  · gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
  · gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
  simp only [tube_arcs_corr]
  -- each frequency of the band is seen by one arc
  have h1 : ∀ p, ‖tubeRing (tubeSize A k) k μ Ce f p‖ ^ 2 ≤
      c⁻¹ * Real.sqrt k * ∑ i, ‖tubeHat (w i) p‖ ^ 2 * ‖f p‖ ^ 2 := by
    intro p
    unfold tubeRing
    split_ifs with h
    · obtain ⟨i, hi1, hi2⟩ := ha p h.1 h.2
      have h2 := hwc i (p.1.valMinAbs - (p₀ i).1.valMinAbs, p.2.valMinAbs - (p₀ i).2.valMinAbs)
        hi1 hi2
      have h3 : ((p₀ i).1 + ((p.1.valMinAbs - (p₀ i).1.valMinAbs : ℤ) : ZMod n),
          (p₀ i).2 + ((p.2.valMinAbs - (p₀ i).2.valMinAbs : ℤ) : ZMod n)) = p := by
        ext <;> simp
      simp only [h3] at h2
      calc ‖f p‖ ^ 2 = c⁻¹ * Real.sqrt k * (c / Real.sqrt k * ‖f p‖ ^ 2) := by field_simp
        _ ≤ c⁻¹ * Real.sqrt k * (‖tubeHat (w i) p‖ ^ 2 * ‖f p‖ ^ 2) := by gcongr
        _ ≤ _ := by
          gcongr
          exact Finset.single_le_sum (f := fun i => ‖tubeHat (w i) p‖ ^ 2 * ‖f p‖ ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ i)
    · rw [norm_zero, zero_pow two_ne_zero]; positivity
  calc ∑ p, ‖tubeRing (tubeSize A k) k μ Ce f p‖ ^ 2
      ≤ ∑ p, c⁻¹ * Real.sqrt k * ∑ i, ‖tubeHat (w i) p‖ ^ 2 * ‖f p‖ ^ 2 :=
        Finset.sum_le_sum fun p _ => h1 p
    _ = c⁻¹ * (Real.sqrt k / n ^ 2) *
          ∑ i, (n : ℝ) ^ 2 * ∑ p, ‖tubeHat (w i) p‖ ^ 2 * ‖f p‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]; field_simp
    _ ≤ _ := by gcongr; exact le_max_right _ _

end AndersonEdge
