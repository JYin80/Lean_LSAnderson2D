module

public import Anderson2D.Transmission.Resonant.Cell
public import Anderson2D.Transmission.Resonant.Carrier
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The resonant profile, §37.4.2

The profile `φ` built from the carrier, its core potential, and the bounds (37.13), (37.14) with
the ratio and boundary sizes.
-/

@[expose] public section

open Matrix Filter MeasureTheory

noncomputable section

namespace Anderson2D.Transmission.Resonant

/-- `r_x = B + g(t) + u²` with `t = x₁ + x₂`, `u = x₁ - x₂`, §37.4.2. -/
def profR (B E α : ℝ) (x : Plane) : ℝ := B + carrierG E α (x.1 + x.2) + ((x.1 - x.2 : ℤ) : ℝ) ^ 2

/-- The profile `φ_x = s_t F(t,u) / (s_0 F(0,0))`, `F = exp(-r^{1/10})`, §37.4.2. -/
def profile (B E α : ℝ) (x : Plane) : ℝ :=
  carrier E α (x.1 + x.2) * Real.exp (-(profR B E α x ^ (1 / 10 : ℝ))) /
    (carrier E α 0 * Real.exp (-(B ^ (1 / 10 : ℝ))))

/-- The sum of a function over the four lattice neighbours of `x`. -/
def nbrSum (φ : Plane → ℝ) (x : Plane) : ℝ :=
  φ (x + (1, 0)) + φ (x - (1, 0)) + φ (x + (0, 1)) + φ (x - (0, 1))

/-- The core potential `v_x = E - Σ_{y∼x} φ_y/φ_x` of §37.4.2. -/
def corePot (B E α : ℝ) (x : Plane) : ℝ := E - nbrSum (profile B E α) x / profile B E α x

/-! ### The profile in the diagonal coordinates `t = x₁ + x₂`, `u = x₁ - x₂` -/

/-- The radius `r = B + g(t) + u²` of §37.4.2 as a function of `(t, u)`. -/
def profile_rad (B E α : ℝ) (t u : ℤ) : ℝ := B + carrierG E α t + (u : ℝ) ^ 2

/-- The profile `φ_{t,u} = s_t F(t,u) / (s_0 F(0,0))` of §37.4.2 as a function of `(t, u)`. -/
def profile_tu (B E α : ℝ) (t u : ℤ) : ℝ :=
  carrier E α t * Real.exp (-(profile_rad B E α t u ^ (1 / 10 : ℝ))) /
    (carrier E α 0 * Real.exp (-(B ^ (1 / 10 : ℝ))))

/-- `r_x` is the radius at `(t, u) = (x₁ + x₂, x₁ - x₂)`. -/
private theorem profile_profR_eq (B E α : ℝ) (x : Plane) :
    profR B E α x = profile_rad B E α (x.1 + x.2) (x.1 - x.2) := rfl

/-- `φ_x` is the profile at `(t, u) = (x₁ + x₂, x₁ - x₂)`. -/
private theorem profile_eq_TU (B E α : ℝ) (x : Plane) :
    profile B E α x = profile_tu B E α (x.1 + x.2) (x.1 - x.2) := rfl

/-- The four neighbours of `x` are `(t ± 1, u ± 1)` with independent signs. -/
private theorem profile_nbrSum_eq (B E α : ℝ) (x : Plane) :
    nbrSum (profile B E α) x =
      profile_tu B E α (x.1 + x.2 + 1) (x.1 - x.2 + 1) +
        profile_tu B E α (x.1 + x.2 - 1) (x.1 - x.2 - 1) +
        profile_tu B E α (x.1 + x.2 + 1) (x.1 - x.2 - 1) +
        profile_tu B E α (x.1 + x.2 - 1) (x.1 - x.2 + 1) := by
  simp only [nbrSum, profile_eq_TU, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  congr 1
  · congr 1
    · congr 1
      · congr 1 <;> ring
      · congr 1 <;> ring
    · congr 1 <;> ring
  · congr 1 <;> ring

/-! ### The increments of `g` -/

/-- `g ≥ 0`. -/
private theorem profile_carrierG_nonneg (E α : ℝ) (j : ℤ) : 0 ≤ carrierG E α j := by
  unfold carrierG
  split_ifs <;> exact Finset.sum_nonneg fun _ _ => by positivity

/-- `g` on the nonnegative ray. -/
private theorem profile_carrierG_nat (E α : ℝ) (n : ℕ) :
    carrierG E α n = ∑ i ∈ Finset.range n, carrier E α i ^ 2 * carrier E α (i + 1) ^ 2 := by
  simp [carrierG]

/-- `g` on the nonpositive ray. -/
private theorem profile_carrierG_negNat (E α : ℝ) (m : ℕ) :
    carrierG E α (-(m : ℤ)) =
      ∑ i ∈ Finset.range m, carrier E α (-(i : ℤ) - 1) ^ 2 * carrier E α (-(i : ℤ)) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp [carrierG]
  · simp only [carrierG, Int.natAbs_neg, Int.natAbs_natCast]
    split_ifs with h0
    · omega
    · rfl

/-- `|g(t+1) - g(t)| = s_t² s_{t+1}²`. -/
private theorem profile_carrierG_succ (E α : ℝ) (t : ℤ) :
    |carrierG E α (t + 1) - carrierG E α t| = carrier E α t ^ 2 * carrier E α (t + 1) ^ 2 := by
  rcases le_or_gt 0 t with ht | ht
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ht
    have h1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, profile_carrierG_nat, profile_carrierG_nat, Finset.sum_range_succ]
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    push_cast
    ring_nf
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, t = -((m + 1 : ℕ) : ℤ) := ⟨(-t - 1).toNat, by omega⟩
    have h1 : t + 1 = -((m : ℕ) : ℤ) := by rw [hm]; push_cast; ring
    rw [h1, hm, profile_carrierG_negNat, profile_carrierG_negNat, Finset.sum_range_succ]
    rw [show ∀ a b : ℝ, a - (a + b) = -b by intros; ring, abs_neg,
      abs_of_nonneg (by positivity)]
    have h2 : (-((m : ℕ) : ℤ) - 1) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h2]

/-- `|g(t ± 1) - g(t)| ≤ s_t²`. -/
private theorem profile_carrierG_step (E α : ℝ) (t σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    |carrierG E α (t + σ) - carrierG E α t| ≤ carrier E α t ^ 2 := by
  have hs1 : carrier E α (t + 1) ^ 2 ≤ 1 := by
    unfold carrier; exact Real.sin_sq_le_one _
  have hs2 : carrier E α (t - 1) ^ 2 ≤ 1 := by
    unfold carrier; exact Real.sin_sq_le_one _
  rcases hσ with rfl | rfl
  · rw [profile_carrierG_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hs1
  · have h := profile_carrierG_succ E α (t + -1)
    rw [show t + -1 + 1 = t by ring, abs_sub_comm] at h
    rw [h, show t + -1 = t - 1 by ring, mul_comm]
    exact mul_le_of_le_one_right (sq_nonneg _) hs2

/-! ### The carrier -/

/-- `s_{t+1} + s_{t-1} = 2 cos k · s_t = (E/2) s_t`. -/
private theorem profile_carrier_add (E α : ℝ) (hE : |E| ≤ 4) (t : ℤ) :
    carrier E α (t + 1) + carrier E α (t - 1) = E / 2 * carrier E α t := by
  have hcos : Real.cos (Real.arccos (E / 4)) = E / 4 := by
    have := abs_le.mp hE
    exact Real.cos_arccos (by linarith) (by linarith)
  simp only [carrier]
  push_cast
  set k := Real.arccos (E / 4)
  rw [show k * (t + 1) + α = (k * t + α) + k by ring,
    show k * (t - 1) + α = (k * t + α) - k by ring, Real.sin_add, Real.sin_sub, hcos]
  ring

/-- `|s_j| ≤ 1`. -/
private theorem profile_carrier_abs_le (E α : ℝ) (j : ℤ) : |carrier E α j| ≤ 1 :=
  Real.abs_sin_le_one _

/-- On the window `|α - π/4| ≤ π/32`, `s_0 = sin α ≥ 1/2`. -/
private theorem profile_carrier_zero (E α : ℝ) (hα : |α - Real.pi / 4| ≤ Real.pi / 32) :
    1 / 2 ≤ carrier E α 0 := by
  have hpi := Real.pi_pos
  have h := abs_le.mp hα
  simp only [carrier, Int.cast_zero, mul_zero, zero_add]
  rw [← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-! ### Tenth roots and the exponential -/

/-- `(ρ^{1/10})^{10} = ρ` for `ρ ≥ 0`. -/
private theorem profile_root_pow (ρ : ℝ) (hρ : 0 ≤ ρ) : (ρ ^ (1 / 10 : ℝ)) ^ 10 = ρ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hρ]; norm_num

/-- The tangent line of `y ↦ y^{10}` at `b ≥ 0` lies below the graph on `[0, ∞)`. -/
private theorem profile_tangent (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    10 * b ^ 9 * (a - b) ≤ a ^ 10 - b ^ 10 := by
  rcases hb.eq_or_lt with rfl | hb
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      sub_zero]
    positivity
  · have hab : -2 ≤ a / b - 1 := by
      have : 0 ≤ a / b := by positivity
      linarith
    have h := one_add_mul_le_pow hab 10
    have e : 1 + (a / b - 1) = a / b := by ring
    rw [e, div_pow, le_div_iff₀ (by positivity)] at h
    have e2 : (1 + ((10 : ℕ) : ℝ) * (a / b - 1)) * b ^ 10 = b ^ 10 + 10 * b ^ 9 * (a - b) := by
      field_simp
      push_cast
      ring
    linarith

/-- `10 m^9 |p - q| ≤ |p^{10} - q^{10}|` for `p, q ≥ m > 0`. -/
private theorem profile_root_lip (p q m : ℝ) (hm : 0 < m) (hp : m ≤ p) (hq : m ≤ q) :
    10 * m ^ 9 * |p - q| ≤ |p ^ 10 - q ^ 10| := by
  rcases le_total q p with h | h
  · have t := profile_tangent p q (by linarith) (by linarith)
    have hm9 : m ^ 9 ≤ q ^ 9 := pow_le_pow_left₀ hm.le hq 9
    have h0 : 0 ≤ 10 * q ^ 9 * (p - q) := by
      have : 0 ≤ q ^ 9 := pow_nonneg (by linarith) 9
      have : 0 ≤ p - q := by linarith
      positivity
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    nlinarith
  · have t := profile_tangent q p (by linarith) (by linarith)
    have hm9 : m ^ 9 ≤ p ^ 9 := pow_le_pow_left₀ hm.le hp 9
    have h0 : 0 ≤ 10 * p ^ 9 * (q - p) := by
      have : 0 ≤ p ^ 9 := pow_nonneg (by linarith) 9
      have : 0 ≤ q - p := by linarith
      positivity
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    nlinarith

/-- Second order: `0 ≤ (p^{10} - q^{10}) - 10 q^9 (p - q) ≤ 90 (2q)^8 (p - q)²` for
`0 ≤ p ≤ 2q`. -/
private theorem profile_root_second (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≤ 2 * q) :
    0 ≤ (p ^ 10 - q ^ 10) - 10 * q ^ 9 * (p - q) ∧
      (p ^ 10 - q ^ 10) - 10 * q ^ 9 * (p - q) ≤ 90 * (2 * q) ^ 8 * (p - q) ^ 2 := by
  refine ⟨by linarith [profile_tangent p q hp hq], ?_⟩
  have t := profile_tangent q p hq hp
  have h9 := abs_pow_sub_pow_le p q 9
  norm_num at h9
  have hmax : max |p| |q| ≤ 2 * q := by
    rw [abs_of_nonneg hp, abs_of_nonneg hq]; exact max_le hpq (by linarith)
  have hmax8 : max |p| |q| ^ 8 ≤ (2 * q) ^ 8 :=
    pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax 8
  have step : (p ^ 10 - q ^ 10) - 10 * q ^ 9 * (p - q) ≤ 10 * ((p ^ 9 - q ^ 9) * (p - q)) := by
    linarith
  have step2 : (p ^ 9 - q ^ 9) * (p - q) ≤ |p ^ 9 - q ^ 9| * |p - q| := by
    rw [← abs_mul]; exact le_abs_self _
  have step3 : |p ^ 9 - q ^ 9| * |p - q| ≤ 9 * (2 * q) ^ 8 * (p - q) ^ 2 := by
    calc |p ^ 9 - q ^ 9| * |p - q| ≤ (|p - q| * 9 * max |p| |q| ^ 8) * |p - q| := by
          gcongr
      _ ≤ (|p - q| * 9 * (2 * q) ^ 8) * |p - q| := by gcongr
      _ = 9 * (2 * q) ^ 8 * (p - q) ^ 2 := by rw [← sq_abs (p - q)]; ring
  linarith

/-- From `10 (q/2)^9 X ≤ K q^k` with `k ≤ 9` and `q > 0`: `q^{9-k} X ≤ 52 K`. -/
private theorem profile_cancel (q X K : ℝ) (k : ℕ) (hq : 0 < q) (hK : 0 ≤ K) (hk : k ≤ 9)
    (h : 10 * (q / 2) ^ 9 * X ≤ K * q ^ k) : q ^ (9 - k) * X ≤ 52 * K := by
  have e9 : q ^ 9 = q ^ k * q ^ (9 - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have e : 10 * (q / 2) ^ 9 * X = q ^ k * (10 / 512 * (q ^ (9 - k) * X)) := by
    rw [div_pow, e9]; ring
  rw [e, mul_comm K] at h
  have h' := le_of_mul_le_mul_left h (pow_pos hq k)
  linarith

/-- `|e^z - 1| ≤ |z| e^{|z|}`. -/
private theorem profile_exp_sub_one (z : ℝ) : |Real.exp z - 1| ≤ |z| * Real.exp |z| := by
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp z])]
    have h1 := Real.add_one_le_exp (-z)
    have h2 : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos z]
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h])]
    have h1 := Real.add_one_le_exp z
    have h2 : 1 ≤ Real.exp (-z) := Real.one_le_exp (by linarith)
    nlinarith

/-! ### Neighbouring radii -/

/-- `B ≤ r` and `u² ≤ r` for `B ≥ 1`. -/
private theorem profile_rad_ge (B E α : ℝ) (hB : 1 ≤ B) (t u : ℤ) :
    B ≤ profile_rad B E α t u ∧ (u : ℝ) ^ 2 ≤ profile_rad B E α t u := by
  have := profile_carrierG_nonneg E α t
  unfold profile_rad
  constructor <;> nlinarith [sq_nonneg (u : ℝ)]

/-- A neighbouring radius is at least a quarter of the radius. -/
private theorem profile_quarter (B g g' w w' : ℝ) (hB : 1 ≤ B) (hg' : 0 ≤ g') (hgg : g - 1 ≤ g')
    (hw' : w ^ 2 / 2 - 1 ≤ w' ^ 2) : (B + g + w ^ 2) / 4 ≤ B + g' + w' ^ 2 := by
  have := sq_nonneg w'
  rcases le_total 1 g with h1 | h1 <;> rcases le_total 2 (w ^ 2) with h2 | h2 <;> linarith

/-- The tenth roots `q`, `p`, `Q` of the radii at `(t, u)`, `(t, u')`, `(t', u')`, for a
neighbour `(t', u') = (t ± 1, u ± 1)`: their sizes and differences. -/
private theorem profile_nbr (B E α : ℝ) (hB : 1 ≤ B) (t u t' u' : ℤ)
    (ht : t' - t = 1 ∨ t' - t = -1) (hu : u' - u = 1 ∨ u' - u = -1) (q p Q : ℝ)
    (hq : q = profile_rad B E α t u ^ (1 / 10 : ℝ)) (hp : p = profile_rad B E α t u' ^ (1 / 10 : ℝ))
    (hQ : Q = profile_rad B E α t' u' ^ (1 / 10 : ℝ)) :
    1 ≤ q ∧ 0 ≤ p ∧ p ≤ 2 * q ∧ p ^ 10 - q ^ 10 = (u' : ℝ) ^ 2 - (u : ℝ) ^ 2 ∧
      q ^ 4 * |p - q| ≤ 156 ∧ q ^ 9 * |Q - p| ≤ 52 * carrier E α t ^ 2 ∧
      q ^ 4 * |Q - q| ≤ 208 := by
  obtain ⟨hBr, hur⟩ := profile_rad_ge B E α hB t u
  have hg := profile_carrierG_nonneg E α t
  have hg' := profile_carrierG_nonneg E α t'
  have hstep : |carrierG E α t' - carrierG E α t| ≤ carrier E α t ^ 2 := by
    have h := profile_carrierG_step E α t (t' - t) ht
    rwa [show t + (t' - t) = t' by ring] at h
  have hs1 : carrier E α t ^ 2 ≤ 1 := by unfold carrier; exact Real.sin_sq_le_one _
  have hstep1 := abs_le.mp hstep
  have huu : (u' : ℝ) - u = 1 ∨ (u' : ℝ) - u = -1 := by
    rcases hu with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hw : (u : ℝ) ^ 2 / 2 - 1 ≤ (u' : ℝ) ^ 2 := by
    rcases huu with h | h <;>
    · have : (u' : ℝ) = u + ((u' : ℝ) - u) := by ring
      rw [this, h]; nlinarith [sq_nonneg ((u : ℝ) + 2 * ((u' : ℝ) - u))]
  have hd : (u' : ℝ) ^ 2 - (u : ℝ) ^ 2 = 2 * u * ((u' : ℝ) - u) + 1 := by
    have : ((u' : ℝ) - u) ^ 2 = 1 := by rcases huu with h | h <;> rw [h] <;> norm_num
    nlinarith
  set ρ := profile_rad B E α t u with hρ
  set ρp := profile_rad B E α t u' with hρp
  set ρQ := profile_rad B E α t' u' with hρQ
  have hρ0 : 0 ≤ ρ := by linarith
  have hρp4 : ρ / 4 ≤ ρp := by
    simp only [hρ, hρp, profile_rad]
    exact profile_quarter B _ _ _ _ hB hg (by linarith) hw
  have hρQ4 : ρ / 4 ≤ ρQ := by
    simp only [hρ, hρQ, profile_rad]
    exact profile_quarter B _ _ _ _ hB hg' (by linarith) hw
  have hρp0 : 0 ≤ ρp := by linarith
  have hρQ0 : 0 ≤ ρQ := by linarith
  have hq10 : q ^ 10 = ρ := by rw [hq]; exact profile_root_pow ρ hρ0
  have hp10 : p ^ 10 = ρp := by rw [hp]; exact profile_root_pow ρp hρp0
  have hQ10 : Q ^ 10 = ρQ := by rw [hQ]; exact profile_root_pow ρQ hρQ0
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_rpow (by linarith) (by norm_num)
  have hq0 : 0 < q := by linarith
  have hp0 : 0 ≤ p := by rw [hp]; exact Real.rpow_nonneg hρp0 _
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact Real.rpow_nonneg hρQ0 _
  have hq5 : 1 ≤ q ^ 5 := one_le_pow₀ hq1
  have hu5 : |(u : ℝ)| ≤ q ^ 5 :=
    abs_le_of_sq_le_sq (by rw [← pow_mul]; norm_num; linarith) (by positivity)
  have hdiff : p ^ 10 - q ^ 10 = (u' : ℝ) ^ 2 - (u : ℝ) ^ 2 := by
    rw [hp10, hq10, hρp, hρ, profile_rad, profile_rad]; ring
  have hdabs : |(u' : ℝ) ^ 2 - (u : ℝ) ^ 2| ≤ 3 * q ^ 5 := by
    rw [hd]
    calc |2 * u * ((u' : ℝ) - u) + 1| ≤ |2 * u * ((u' : ℝ) - u)| + |(1 : ℝ)| := abs_add_le _ _
      _ = 2 * |(u : ℝ)| + 1 := by
          rw [abs_mul, abs_mul]
          rcases huu with h | h <;> rw [h] <;> norm_num
      _ ≤ 3 * q ^ 5 := by linarith
  have hhalf : ∀ y : ℝ, 0 ≤ y → ρ / 4 ≤ y ^ 10 → q / 2 ≤ y := by
    intro y hy h
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hy ?_
    have : (q / 2) ^ 10 = q ^ 10 / 1024 := by ring
    rw [this, hq10]
    linarith
  have hpq2 : q / 2 ≤ p := hhalf p hp0 (by rw [hp10]; exact hρp4)
  have hQq2 : q / 2 ≤ Q := hhalf Q hQ0 (by rw [hQ10]; exact hρQ4)
  have hp2 : p ≤ 2 * q := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by linarith) ?_
    have h1 : p ^ 10 ≤ q ^ 10 + 3 * q ^ 5 := by linarith [abs_le.mp hdabs, hdiff]
    have h2 : q ^ 5 ≤ q ^ 10 := pow_le_pow_right₀ hq1 (by norm_num)
    have h3 : (2 * q) ^ 10 = 1024 * q ^ 10 := by ring
    rw [h3]; nlinarith
  refine ⟨hq1, hp0, hp2, hdiff, ?_, ?_, ?_⟩
  · have h := profile_root_lip p q (q / 2) (by linarith) hpq2 (by linarith)
    rw [hdiff] at h
    have h' : 10 * (q / 2) ^ 9 * |p - q| ≤ 3 * q ^ 5 := le_trans h hdabs
    have := profile_cancel q |p - q| 3 5 hq0 (by norm_num) (by norm_num) h'
    norm_num at this
    linarith
  · have h := profile_root_lip Q p (q / 2) (by linarith) hQq2 hpq2
    have hQp : Q ^ 10 - p ^ 10 = carrierG E α t' - carrierG E α t := by
      rw [hQ10, hp10, hρQ, hρp, profile_rad, profile_rad]; ring
    rw [hQp] at h
    have h' : 10 * (q / 2) ^ 9 * |Q - p| ≤ carrier E α t ^ 2 * q ^ 0 := by
      rw [pow_zero, mul_one]; exact le_trans h hstep
    have := profile_cancel q |Q - p| _ 0 hq0 (sq_nonneg _) (by norm_num) h'
    simpa using this
  · have h := profile_root_lip Q q (q / 2) (by linarith) hQq2 (by linarith)
    have hQq : Q ^ 10 - q ^ 10 =
        (carrierG E α t' - carrierG E α t) + ((u' : ℝ) ^ 2 - (u : ℝ) ^ 2) := by
      rw [hQ10, hq10, hρQ, hρ, profile_rad, profile_rad]; ring
    rw [hQq] at h
    have h' : 10 * (q / 2) ^ 9 * |Q - q| ≤ 4 * q ^ 5 := by
      refine le_trans h (le_trans (abs_add_le _ _) ?_)
      linarith
    have := profile_cancel q |Q - q| 4 5 hq0 (by norm_num) (by norm_num) h'
    norm_num at this
    linarith

/-! ### The core potential, (37.13) -/

/-- The main term of (37.13): `q^8 |2 - e^{-(p₁-q)} - e^{-(p₂-q)}|` is bounded when
`p₁^{10} + p₂^{10} = 2q^{10} + 2` and `q^4 |p_i - q| ≤ 156`. -/
private theorem profile_main_term (q p₁ p₂ : ℝ) (hq : 1 ≤ q) (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 2 * q)
    (hp₂ : 0 ≤ p₂) (hp₂' : p₂ ≤ 2 * q) (h₁ : q ^ 4 * |p₁ - q| ≤ 156)
    (h₂ : q ^ 4 * |p₂ - q| ≤ 156) (hsum : (p₁ ^ 10 - q ^ 10) + (p₂ ^ 10 - q ^ 10) = 2) :
    q ^ 8 * |2 - Real.exp (-(p₁ - q)) - Real.exp (-(p₂ - q))| ≤
      156 ^ 2 * (2 + 2 * Real.exp 156) + 2 * 10 ^ 8 := by
  have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨s₁a, s₁b⟩ := profile_root_second p₁ q hp₁ hq0 hp₁'
  obtain ⟨s₂a, s₂b⟩ := profile_root_second p₂ q hp₂ hq0 hp₂'
  set δ₁ := p₁ - q with hδ₁
  set δ₂ := p₂ - q with hδ₂
  have hd₁ : |δ₁| ≤ 156 := by nlinarith [abs_nonneg δ₁]
  have hd₂ : |δ₂| ≤ 156 := by nlinarith [abs_nonneg δ₂]
  have hK1 : 0 ≤ 156 ^ 2 * (2 + 2 * Real.exp 156) := by positivity
  rcases le_or_gt 156 (q ^ 4) with hbig | hsmall
  · have hδ₁1 : |δ₁| ≤ 1 := by
      by_contra hc; push Not at hc; nlinarith
    have hδ₂1 : |δ₂| ≤ 1 := by
      by_contra hc; push Not at hc; nlinarith
    have e₁ := Real.abs_exp_sub_one_sub_id_le (x := -δ₁) (by rwa [abs_neg])
    have e₂ := Real.abs_exp_sub_one_sub_id_le (x := -δ₂) (by rwa [abs_neg])
    have hsq : ∀ δ : ℝ, q ^ 4 * |δ| ≤ 156 → q ^ 8 * δ ^ 2 ≤ 156 ^ 2 := by
      intro δ h
      have h2 : (q ^ 4 * |δ|) ^ 2 ≤ 156 ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      have e : q ^ 8 * δ ^ 2 = (q ^ 4 * |δ|) ^ 2 := by rw [mul_pow, ← pow_mul, sq_abs]
      rw [e]; exact h2
    have hq8₁ := hsq δ₁ h₁
    have hq8₂ := hsq δ₂ h₂
    have hS : |q ^ 9 * (δ₁ + δ₂)| ≤ (2 + 2 * 90 * 256 * 156 ^ 2) / 10 := by
      have e₁ : 90 * (2 * q) ^ 8 * δ₁ ^ 2 = 90 * 256 * (q ^ 8 * δ₁ ^ 2) := by ring
      have e₂ : 90 * (2 * q) ^ 8 * δ₂ ^ 2 = 90 * 256 * (q ^ 8 * δ₂ ^ 2) := by ring
      rw [abs_le]; constructor <;> nlinarith
    have hsplit : 2 - Real.exp (-δ₁) - Real.exp (-δ₂) =
        (δ₁ + δ₂) - (Real.exp (-δ₁) - 1 - -δ₁) - (Real.exp (-δ₂) - 1 - -δ₂) := by ring
    have hM : |2 - Real.exp (-δ₁) - Real.exp (-δ₂)| ≤ |δ₁ + δ₂| + δ₁ ^ 2 + δ₂ ^ 2 := by
      rw [hsplit]
      have := abs_sub (δ₁ + δ₂ - (Real.exp (-δ₁) - 1 - -δ₁)) (Real.exp (-δ₂) - 1 - -δ₂)
      have := abs_sub (δ₁ + δ₂) (Real.exp (-δ₁) - 1 - -δ₁)
      rw [neg_sq] at e₁ e₂
      linarith
    have hq89 : q ^ 8 * |δ₁ + δ₂| ≤ |q ^ 9 * (δ₁ + δ₂)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q ^ 9)]
      have : q ^ 8 ≤ q ^ 9 := pow_le_pow_right₀ hq (by norm_num)
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    calc q ^ 8 * |2 - Real.exp (-δ₁) - Real.exp (-δ₂)|
        ≤ q ^ 8 * (|δ₁ + δ₂| + δ₁ ^ 2 + δ₂ ^ 2) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ = q ^ 8 * |δ₁ + δ₂| + q ^ 8 * δ₁ ^ 2 + q ^ 8 * δ₂ ^ 2 := by ring
      _ ≤ (2 + 2 * 90 * 256 * 156 ^ 2) / 10 + 156 ^ 2 + 156 ^ 2 := by linarith
      _ ≤ 156 ^ 2 * (2 + 2 * Real.exp 156) + 2 * 10 ^ 8 := by norm_num; linarith
  · have hq8 : q ^ 8 ≤ 156 ^ 2 := by
      have e : q ^ 8 = (q ^ 4) ^ 2 := by ring
      rw [e]; exact pow_le_pow_left₀ (by positivity) hsmall.le 2
    have hA₁ : Real.exp (-δ₁) ≤ Real.exp 156 :=
      Real.exp_le_exp.mpr (by linarith [neg_abs_le δ₁])
    have hA₂ : Real.exp (-δ₂) ≤ Real.exp 156 :=
      Real.exp_le_exp.mpr (by linarith [neg_abs_le δ₂])
    have habs : |2 - Real.exp (-δ₁) - Real.exp (-δ₂)| ≤ 2 + 2 * Real.exp 156 := by
      rw [abs_le]; constructor <;> linarith [Real.exp_pos (-δ₁), Real.exp_pos (-δ₂)]
    calc q ^ 8 * |2 - Real.exp (-δ₁) - Real.exp (-δ₂)| ≤ 156 ^ 2 * (2 + 2 * Real.exp 156) :=
          mul_le_mul hq8 habs (abs_nonneg _) (by positivity)
      _ ≤ 156 ^ 2 * (2 + 2 * Real.exp 156) + 2 * 10 ^ 8 := by linarith

/-- One neighbour's error term in (37.13): `q^9 |(s'/s) e^{-δ} (e^z - 1)| ≤ 52 e^{208}`. -/
private theorem profile_err (q s c δ z : ℝ) (hq : 1 ≤ q) (hs : s ≠ 0) (hs1 : |s| ≤ 1)
    (hc : |c| ≤ 1) (hδ : q ^ 4 * |δ| ≤ 156) (hz : q ^ 9 * |z| ≤ 52 * s ^ 2) :
    q ^ 9 * |c / s * Real.exp (-δ) * (Real.exp z - 1)| ≤ 52 * Real.exp 208 := by
  have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq
  have hq9 : 1 ≤ q ^ 9 := one_le_pow₀ hq
  have hδ' : |δ| ≤ 156 := by nlinarith [abs_nonneg δ]
  have hs2 : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  have hz' : |z| ≤ 52 := by nlinarith [abs_nonneg z]
  have hA : Real.exp (-δ) ≤ Real.exp 156 := Real.exp_le_exp.mpr (by linarith [neg_abs_le δ])
  have hE : |Real.exp z - 1| ≤ |z| * Real.exp 52 :=
    le_trans (profile_exp_sub_one z) (by gcongr)
  have hspos : 0 < |s| := abs_pos.mpr hs
  rw [abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _)]
  calc q ^ 9 * (|c| / |s| * Real.exp (-δ) * |Real.exp z - 1|)
      ≤ q ^ 9 * (1 / |s| * Real.exp 156 * (|z| * Real.exp 52)) := by gcongr
    _ = (q ^ 9 * |z|) * (Real.exp 156 * Real.exp 52) / |s| := by ring
    _ ≤ (52 * s ^ 2) * (Real.exp 156 * Real.exp 52) / |s| := by gcongr
    _ = 52 * Real.exp 208 * |s| := by
        rw [← Real.exp_add]; norm_num; rw [← sq_abs s]; field_simp
    _ ≤ 52 * Real.exp 208 := by
        have := Real.exp_pos 208
        nlinarith

/-- `φ_{t',u'}/φ_{t,u} = (s_{t'}/s_t) e^{q - Q}` with `q`, `Q` the tenth roots of the radii. -/
private theorem profile_ratio (B E α : ℝ) (hs0 : carrier E α 0 ≠ 0) (t u t' u' : ℤ)
    (hs : carrier E α t ≠ 0) :
    profile_tu B E α t' u' / profile_tu B E α t u = carrier E α t' / carrier E α t *
      Real.exp (profile_rad B E α t u ^ (1 / 10 : ℝ) - profile_rad B E α t' u' ^ (1 / 10 : ℝ)) := by
  unfold profile_tu
  rw [Real.exp_sub, Real.exp_neg, Real.exp_neg, Real.exp_neg]
  have := Real.exp_pos (profile_rad B E α t u ^ (1 / 10 : ℝ))
  have := Real.exp_pos (profile_rad B E α t' u' ^ (1 / 10 : ℝ))
  have := Real.exp_pos (B ^ (1 / 10 : ℝ))
  field_simp

/-- (37.13) in the diagonal coordinates: `q^8 |v| ≤ C_v` with `q = r^{1/10}`, wherever
`s_t ≠ 0`; `C_v` is absolute. -/
private theorem profile_corePot_TU : ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ B E α : ℝ, 1 ≤ B → |E| ≤ 4 →
    carrier E α 0 ≠ 0 → ∀ t u : ℤ, carrier E α t ≠ 0 →
      (profile_rad B E α t u ^ (1 / 10 : ℝ)) ^ 8 *
        |E - (profile_tu B E α (t + 1) (u + 1) + profile_tu B E α (t - 1) (u - 1) +
          profile_tu B E α (t + 1) (u - 1) + profile_tu B E α (t - 1) (u + 1)) /
          profile_tu B E α t u| ≤ Cv := by
  refine ⟨2 * (156 ^ 2 * (2 + 2 * Real.exp 156) + 2 * 10 ^ 8) + 4 * (52 * Real.exp 208),
    by positivity, ?_⟩
  intro B E α hB hE hs0 t u hs
  rw [add_div, add_div, add_div, profile_ratio B E α hs0 t u _ _ hs,
    profile_ratio B E α hs0 t u _ _ hs, profile_ratio B E α hs0 t u _ _ hs,
    profile_ratio B E α hs0 t u _ _ hs]
  obtain ⟨hq1, hpP0, hpP2, hdP, hδP, he₁, -⟩ := profile_nbr B E α hB t u (t + 1) (u + 1)
    (Or.inl (by ring)) (Or.inl (by ring)) _ _ _ rfl rfl rfl
  obtain ⟨-, -, -, -, -, he₂, -⟩ := profile_nbr B E α hB t u (t - 1) (u - 1)
    (Or.inr (by ring)) (Or.inr (by ring)) _ _ _ rfl rfl rfl
  obtain ⟨-, hpM0, hpM2, hdM, hδM, he₃, -⟩ := profile_nbr B E α hB t u (t + 1) (u - 1)
    (Or.inl (by ring)) (Or.inr (by ring)) _ _ _ rfl rfl rfl
  obtain ⟨-, -, -, -, -, he₄, -⟩ := profile_nbr B E α hB t u (t - 1) (u + 1)
    (Or.inr (by ring)) (Or.inl (by ring)) _ _ _ rfl rfl rfl
  set q := profile_rad B E α t u ^ (1 / 10 : ℝ)
  set pP := profile_rad B E α t (u + 1) ^ (1 / 10 : ℝ)
  set pM := profile_rad B E α t (u - 1) ^ (1 / 10 : ℝ)
  set Q₁ := profile_rad B E α (t + 1) (u + 1) ^ (1 / 10 : ℝ)
  set Q₂ := profile_rad B E α (t - 1) (u - 1) ^ (1 / 10 : ℝ)
  set Q₃ := profile_rad B E α (t + 1) (u - 1) ^ (1 / 10 : ℝ)
  set Q₄ := profile_rad B E α (t - 1) (u + 1) ^ (1 / 10 : ℝ)
  have hc : carrier E α (t + 1) / carrier E α t + carrier E α (t - 1) / carrier E α t = E / 2 := by
    rw [← add_div, profile_carrier_add E α hE t]; field_simp
  set s := carrier E α t
  set a := carrier E α (t + 1)
  set b := carrier E α (t - 1)
  have hx : ∀ p Q : ℝ, Real.exp (q - Q) = Real.exp (-(p - q)) * Real.exp (p - Q) := by
    intro p Q; rw [← Real.exp_add]; congr 1; ring
  rw [hx pP Q₁, hx pM Q₂, hx pM Q₃, hx pP Q₄]
  set AP := Real.exp (-(pP - q))
  set AM := Real.exp (-(pM - q))
  have hid : E - (a / s * (AP * Real.exp (pP - Q₁)) + b / s * (AM * Real.exp (pM - Q₂)) +
      a / s * (AM * Real.exp (pM - Q₃)) + b / s * (AP * Real.exp (pP - Q₄))) =
      E / 2 * (2 - AP - AM) -
        (a / s * AP * (Real.exp (pP - Q₁) - 1) + b / s * AM * (Real.exp (pM - Q₂) - 1) +
          a / s * AM * (Real.exp (pM - Q₃) - 1) + b / s * AP * (Real.exp (pP - Q₄) - 1)) := by
    linear_combination (-(AP + AM)) * hc
  rw [hid]
  have hsum : (pP ^ 10 - q ^ 10) + (pM ^ 10 - q ^ 10) = 2 := by
    rw [hdP, hdM]; push_cast; ring
  have hM := profile_main_term q pP pM hq1 hpP0 hpP2 hpM0 hpM2 hδP hδM hsum
  have hs1 : |s| ≤ 1 := profile_carrier_abs_le E α t
  have ha1 : |a| ≤ 1 := profile_carrier_abs_le E α _
  have hb1 : |b| ≤ 1 := profile_carrier_abs_le E α _
  have hz : ∀ p Q : ℝ, q ^ 9 * |Q - p| ≤ 52 * s ^ 2 → q ^ 9 * |p - Q| ≤ 52 * s ^ 2 := by
    intro p Q h; rwa [abs_sub_comm]
  have r₁ := profile_err q s a _ _ hq1 hs hs1 ha1 hδP (hz _ _ he₁)
  have r₂ := profile_err q s b _ _ hq1 hs hs1 hb1 hδM (hz _ _ he₂)
  have r₃ := profile_err q s a _ _ hq1 hs hs1 ha1 hδM (hz _ _ he₃)
  have r₄ := profile_err q s b _ _ hq1 hs hs1 hb1 hδP (hz _ _ he₄)
  have hq8 : q ^ 8 ≤ q ^ 9 := pow_le_pow_right₀ hq1 (by norm_num)
  have hq80 : 0 ≤ q ^ 8 := by positivity
  have hE2 : |E / 2| ≤ 2 := by rw [abs_div]; norm_num; linarith
  set e₁ := a / s * AP * (Real.exp (pP - Q₁) - 1)
  set e₂ := b / s * AM * (Real.exp (pM - Q₂) - 1)
  set e₃ := a / s * AM * (Real.exp (pM - Q₃) - 1)
  set e₄ := b / s * AP * (Real.exp (pP - Q₄) - 1)
  have he : ∀ e : ℝ, q ^ 9 * |e| ≤ 52 * Real.exp 208 → q ^ 8 * |e| ≤ 52 * Real.exp 208 :=
    fun e h => le_trans (mul_le_mul_of_nonneg_right hq8 (abs_nonneg _)) h
  have htri : |E / 2 * (2 - AP - AM) - (e₁ + e₂ + e₃ + e₄)| ≤
      |E / 2| * |2 - AP - AM| + (|e₁| + |e₂| + |e₃| + |e₄|) := by
    rw [← abs_mul]
    have := abs_sub (E / 2 * (2 - AP - AM)) (e₁ + e₂ + e₃ + e₄)
    have := abs_add_le (e₁ + e₂ + e₃) e₄
    have := abs_add_le (e₁ + e₂) e₃
    have := abs_add_le e₁ e₂
    linarith
  have hMM : q ^ 8 * (|E / 2| * |2 - AP - AM|) ≤
      2 * (156 ^ 2 * (2 + 2 * Real.exp 156) + 2 * 10 ^ 8) := by
    calc q ^ 8 * (|E / 2| * |2 - AP - AM|) = |E / 2| * (q ^ 8 * |2 - AP - AM|) := by ring
      _ ≤ 2 * (156 ^ 2 * (2 + 2 * Real.exp 156) + 2 * 10 ^ 8) :=
          mul_le_mul hE2 hM (by positivity) (by norm_num)
  calc q ^ 8 * |E / 2 * (2 - AP - AM) - (e₁ + e₂ + e₃ + e₄)|
      ≤ q ^ 8 * (|E / 2| * |2 - AP - AM| + (|e₁| + |e₂| + |e₃| + |e₄|)) :=
        mul_le_mul_of_nonneg_left htri hq80
    _ = q ^ 8 * (|E / 2| * |2 - AP - AM|) + q ^ 8 * |e₁| + q ^ 8 * |e₂| + q ^ 8 * |e₃| +
          q ^ 8 * |e₄| := by ring
    _ ≤ _ := by linarith [he _ r₁, he _ r₂, he _ r₃, he _ r₄]

/-! ### Lattice sums, (37.14) -/

/-- `Σ_{i<N} (y + i + 1)^{-s} ≤ y^{1-s}/(s-1)` for `y > 0`, `s > 1`. -/
private theorem profile_tail (y s : ℝ) (hy : 0 < y) (hs : 1 < s) (N : ℕ) :
    ∑ i ∈ Finset.range N, (y + ((i + 1 : ℕ) : ℝ)) ^ (-s) ≤ y ^ (1 - s) / (s - 1) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc y (y + N)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (by linarith [ha.1]) hab (by linarith)
  have h := hanti.sum_le_integral
  have h0 : (0 : ℝ) ∉ Set.uIcc y (y + N) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h0; linarith [h0.1]
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)] at h
  have e : -s + 1 = 1 - s := by ring
  rw [e] at h
  have hpos : 0 ≤ (y + N) ^ (1 - s) := Real.rpow_nonneg (by positivity) _
  have e2 : ((y + N) ^ (1 - s) - y ^ (1 - s)) / (1 - s) =
      (y ^ (1 - s) - (y + N) ^ (1 - s)) / (s - 1) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  rw [e2] at h
  exact le_trans h (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- `Σ_{|n| ≤ N} (y + |n|)^{-s} ≤ 2 (y^{-s} + y^{1-s}/(s-1))` for `y > 0`, `s > 1`. -/
private theorem profile_sum_Icc (y s : ℝ) (hy : 0 < y) (hs : 1 < s) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (y + |(n : ℝ)|) ^ (-s) ≤
      2 * (y ^ (-s) + y ^ (1 - s) / (s - 1)) := by
  have hf0 : ∀ n : ℤ, 0 ≤ (y + |(n : ℝ)|) ^ (-s) := fun n => Real.rpow_nonneg (by positivity) _
  have hsub : Finset.Icc (-(N : ℤ)) N ⊆ (Finset.range (N + 1)).image (fun m : ℕ => (m : ℤ)) ∪
      (Finset.range (N + 1)).image (fun m : ℕ => -(m : ℤ)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases le_total 0 n with h | h
    · left; exact ⟨n.toNat, by simp only [Finset.mem_range]; omega, by omega⟩
    · right; exact ⟨(-n).toNat, by simp only [Finset.mem_range]; omega, by omega⟩
  have hrange : ∑ m ∈ Finset.range (N + 1), (y + (m : ℝ)) ^ (-s) ≤
      y ^ (-s) + y ^ (1 - s) / (s - 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero]
    have := profile_tail y s hy hs N
    linarith
  have hA : ∑ n ∈ (Finset.range (N + 1)).image (fun m : ℕ => (m : ℤ)), (y + |(n : ℝ)|) ^ (-s) =
      ∑ m ∈ Finset.range (N + 1), (y + (m : ℝ)) ^ (-s) := by
    rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]
    simp
  have hA' : ∑ n ∈ (Finset.range (N + 1)).image (fun m : ℕ => -(m : ℤ)),
      (y + |(n : ℝ)|) ^ (-s) = ∑ m ∈ Finset.range (N + 1), (y + (m : ℝ)) ^ (-s) := by
    rw [Finset.sum_image (by intro a _ b _ h; simp only [neg_inj, Nat.cast_inj] at h; exact h)]
    simp
  calc ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (y + |(n : ℝ)|) ^ (-s)
      ≤ ∑ n ∈ (Finset.range (N + 1)).image (fun m : ℕ => (m : ℤ)) ∪
          (Finset.range (N + 1)).image (fun m : ℕ => -(m : ℤ)), (y + |(n : ℝ)|) ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf0 n)
    _ ≤ (∑ n ∈ (Finset.range (N + 1)).image (fun m : ℕ => (m : ℤ)), (y + |(n : ℝ)|) ^ (-s)) +
          ∑ n ∈ (Finset.range (N + 1)).image (fun m : ℕ => -(m : ℤ)),
            (y + |(n : ℝ)|) ^ (-s) := by
        rw [← Finset.sum_union_inter]
        have := Finset.sum_nonneg (s := (Finset.range (N + 1)).image (fun m : ℕ => (m : ℤ)) ∩
          (Finset.range (N + 1)).image (fun m : ℕ => -(m : ℤ))) (fun n _ => hf0 n)
        linarith
    _ ≤ _ := by rw [hA, hA']; linarith

/-- A sum over the core of `F(t) G(u)` is at most the product of the sums over `|t|, |u| ≤ 2L`. -/
private theorem profile_sum_product (L : ℕ) (F G : ℤ → ℝ) (hF : ∀ n, 0 ≤ F n)
    (hG : ∀ n, 0 ≤ G n) :
    ∑ x ∈ coreSet L, F (x.1 + x.2) * G (x.1 - x.2) ≤
      (∑ n ∈ Finset.Icc (-((2 * L : ℕ) : ℤ)) ((2 * L : ℕ) : ℤ), F n) *
        ∑ n ∈ Finset.Icc (-((2 * L : ℕ) : ℤ)) ((2 * L : ℕ) : ℤ), G n := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hinj : Set.InjOn (fun x : Plane => (x.1 + x.2, x.1 - x.2)) (coreSet L) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    ext <;> omega
  rw [← Finset.sum_image (f := fun p : ℤ × ℤ => F p.1 * G p.2) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => mul_nonneg (hF _) (hG _))
  intro p hp
  simp only [Finset.mem_image, coreSet, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  obtain ⟨x, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩ := hp
  push_cast
  omega

/-- `(B + w²)^{-11/20} ≤ 2 (√B + |w|)^{-11/10}` for `B ≥ 1`. -/
private theorem profile_G_le (B w : ℝ) (hB : 1 ≤ B) :
    (B + w ^ 2) ^ (-(11 / 20) : ℝ) ≤ 2 * (Real.sqrt B + |w|) ^ (-(11 / 10) : ℝ) := by
  have hr : Real.sqrt B ^ 2 = B := Real.sq_sqrt (by linarith)
  have hr1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB
  set r := Real.sqrt B
  have hpos : 0 < (r + |w|) ^ 2 / 2 := by have := abs_nonneg w; positivity
  have hle : (r + |w|) ^ 2 / 2 ≤ B + w ^ 2 := by
    rw [← hr, ← sq_abs w]; nlinarith [sq_nonneg (r - |w|)]
  have h1 := Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num : (-(11 / 20) : ℝ) ≤ 0)
  refine le_trans h1 ?_
  rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast (r + |w|) 2,
    ← Real.rpow_mul (by positivity), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  have h2 : (2 : ℝ) ^ (11 / 20 : ℝ) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (11 / 20 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have h3 : (2 : ℝ) * (-(11 / 20)) = -(11 / 10) := by norm_num
  push_cast
  rw [h3, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) _)

/-- (37.14) from the pointwise bound: `Σ_C f ≤ 1848 K c^{-21/20} B^{-1/10}` whenever
`f(x) ≤ K (c(B + |t|))^{-21/20} (B + u²)^{-11/20}` on the core. -/
private theorem profile_sum_bound (L : ℕ) (B c K : ℝ) (hB : 1 ≤ B) (hc : 0 < c) (hK : 0 ≤ K)
    (f : Plane → ℝ)
    (hf : ∀ x ∈ coreSet L, f x ≤ K * ((c * (B + |((x.1 + x.2 : ℤ) : ℝ)|)) ^ (-(21 / 20) : ℝ) *
      (B + ((x.1 - x.2 : ℤ) : ℝ) ^ 2) ^ (-(11 / 20) : ℝ))) :
    ∑ x ∈ coreSet L, f x ≤ K * (1848 * c ^ (-(21 / 20) : ℝ) * B ^ (-(1 / 10) : ℝ)) := by
  have hB0 : 0 < B := by linarith
  have hr1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB
  have hpt : ∀ x ∈ coreSet L, f x ≤ K * ((c ^ (-(21 / 20) : ℝ) *
      (B + |((x.1 + x.2 : ℤ) : ℝ)|) ^ (-(21 / 20) : ℝ)) *
      (2 * (Real.sqrt B + |((x.1 - x.2 : ℤ) : ℝ)|) ^ (-(11 / 10) : ℝ))) := by
    intro x hx
    refine le_trans (hf x hx) (mul_le_mul_of_nonneg_left ?_ hK)
    rw [Real.mul_rpow hc.le (by positivity)]
    exact mul_le_mul_of_nonneg_left (profile_G_le B _ hB) (by positivity)
  have hSF : ∑ n ∈ Finset.Icc (-((2 * L : ℕ) : ℤ)) ((2 * L : ℕ) : ℤ),
      (B + |(n : ℝ)|) ^ (-(21 / 20) : ℝ) ≤ 42 * B ^ (-(1 / 20) : ℝ) := by
    have h := profile_sum_Icc B (21 / 20) hB0 (by norm_num) (2 * L)
    have e1 : (1 : ℝ) - 21 / 20 = -(1 / 20) := by norm_num
    have e2 : (21 / 20 : ℝ) - 1 = 1 / 20 := by norm_num
    rw [e1, e2, div_div_eq_mul_div, div_one] at h
    have hle : B ^ (-(21 / 20) : ℝ) ≤ B ^ (-(1 / 20) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
    linarith
  have hSG : ∑ n ∈ Finset.Icc (-((2 * L : ℕ) : ℤ)) ((2 * L : ℕ) : ℤ),
      (Real.sqrt B + |(n : ℝ)|) ^ (-(11 / 10) : ℝ) ≤ 22 * B ^ (-(1 / 20) : ℝ) := by
    have h := profile_sum_Icc (Real.sqrt B) (11 / 10) (by linarith) (by norm_num) (2 * L)
    have e1 : (1 : ℝ) - 11 / 10 = -(1 / 10) := by norm_num
    have e2 : (11 / 10 : ℝ) - 1 = 1 / 10 := by norm_num
    rw [e1, e2, div_div_eq_mul_div, div_one] at h
    have hle : Real.sqrt B ^ (-(11 / 10) : ℝ) ≤ Real.sqrt B ^ (-(1 / 10) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    have e3 : Real.sqrt B ^ (-(1 / 10) : ℝ) = B ^ (-(1 / 20) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hB0.le]; norm_num
    rw [e3] at h hle
    linarith
  have hc0 : 0 ≤ c ^ (-(21 / 20) : ℝ) := Real.rpow_nonneg hc.le _
  have hb0 : 0 ≤ B ^ (-(1 / 20) : ℝ) := Real.rpow_nonneg hB0.le _
  calc ∑ x ∈ coreSet L, f x
      ≤ ∑ x ∈ coreSet L, K * ((c ^ (-(21 / 20) : ℝ) *
          (B + |((x.1 + x.2 : ℤ) : ℝ)|) ^ (-(21 / 20) : ℝ)) *
          (2 * (Real.sqrt B + |((x.1 - x.2 : ℤ) : ℝ)|) ^ (-(11 / 10) : ℝ))) :=
        Finset.sum_le_sum hpt
    _ = K * ∑ x ∈ coreSet L, (fun n : ℤ => c ^ (-(21 / 20) : ℝ) *
          (B + |(n : ℝ)|) ^ (-(21 / 20) : ℝ)) (x.1 + x.2) *
          (fun n : ℤ => 2 * (Real.sqrt B + |(n : ℝ)|) ^ (-(11 / 10) : ℝ)) (x.1 - x.2) := by
        rw [Finset.mul_sum]
    _ ≤ K * ((∑ n ∈ Finset.Icc (-((2 * L : ℕ) : ℤ)) ((2 * L : ℕ) : ℤ),
          c ^ (-(21 / 20) : ℝ) * (B + |(n : ℝ)|) ^ (-(21 / 20) : ℝ)) *
          ∑ n ∈ Finset.Icc (-((2 * L : ℕ) : ℤ)) ((2 * L : ℕ) : ℤ),
            2 * (Real.sqrt B + |(n : ℝ)|) ^ (-(11 / 10) : ℝ)) :=
        mul_le_mul_of_nonneg_left (profile_sum_product L
          (fun n : ℤ => c ^ (-(21 / 20) : ℝ) * (B + |(n : ℝ)|) ^ (-(21 / 20) : ℝ))
          (fun n : ℤ => 2 * (Real.sqrt B + |(n : ℝ)|) ^ (-(11 / 10) : ℝ))
          (fun n => by positivity) (fun n => by positivity)) hK
    _ ≤ K * ((c ^ (-(21 / 20) : ℝ) * (42 * B ^ (-(1 / 20) : ℝ))) *
          (2 * (22 * B ^ (-(1 / 20) : ℝ)))) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        gcongr
    _ = K * (1848 * c ^ (-(21 / 20) : ℝ) * B ^ (-(1 / 10) : ℝ)) := by
        have e : B ^ (-(1 / 10) : ℝ) = B ^ (-(1 / 20) : ℝ) * B ^ (-(1 / 20) : ℝ) := by
          rw [← Real.rpow_add hB0]; norm_num
        rw [e]; ring

/-! ### Sites of the core and of its first exterior layer -/

/-- Coordinates of a site of the core `C = {|x|_∞ ≤ L}`. -/
private theorem profile_mem_core (L : ℕ) (x : Plane) (hx : x ∈ coreSet L) :
    -(L : ℤ) ≤ x.1 ∧ x.1 ≤ L ∧ -(L : ℤ) ≤ x.2 ∧ x.2 ≤ L := by
  simp only [coreSet, Finset.mem_product, Finset.mem_Icc] at hx
  omega

/-- Coordinates of a site with `|x|_∞ ≤ n`. -/
private theorem profile_dist_le (x : Plane) (n : ℕ) (h : planeDist x 0 ≤ n) :
    -(n : ℤ) ≤ x.1 ∧ x.1 ≤ n ∧ -(n : ℤ) ≤ x.2 ∧ x.2 ≤ n := by
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at h
  omega

/-- A site with `|x|_∞ ≥ n` has `|t| ≥ n` or `|u| ≥ n`. -/
private theorem profile_dist_ge (x : Plane) (n : ℕ) (h : n ≤ planeDist x 0) :
    (n : ℤ) ≤ x.1 + x.2 ∨ x.1 + x.2 ≤ -(n : ℤ) ∨ (n : ℤ) ≤ x.1 - x.2 ∨ x.1 - x.2 ≤ -(n : ℤ) := by
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, le_max_iff] at h
  omega

/-! ### The profile bounds, one at a time -/

/-- (37.13): `|v_x| ≤ C_v r_x^{-4/5}` wherever `s_t ≠ 0`, with an absolute `C_v`. -/
private theorem profile_corePot_le : ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ B E α : ℝ, 1 ≤ B → |E| ≤ 4 →
    carrier E α 0 ≠ 0 → ∀ x : Plane, carrier E α (x.1 + x.2) ≠ 0 →
      |corePot B E α x| ≤ Cv * profR B E α x ^ (-(4 / 5) : ℝ) := by
  obtain ⟨Cv, hCv0, hCv⟩ := profile_corePot_TU
  refine ⟨Cv, hCv0, fun B E α hB1 hE4 hs0ne x hs => ?_⟩
  have h := hCv B E α hB1 hE4 hs0ne (x.1 + x.2) (x.1 - x.2) hs
  rw [corePot, profile_nbrSum_eq, profile_eq_TU, profile_profR_eq]
  set ρ := profile_rad B E α (x.1 + x.2) (x.1 - x.2)
  have hρ : 0 < ρ := lt_of_lt_of_le one_pos (le_trans hB1 (profile_rad_ge B E α hB1 _ _).1)
  have e : (ρ ^ (1 / 10 : ℝ)) ^ 8 * ρ ^ (-(4 / 5) : ℝ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, ← Real.rpow_add hρ]; norm_num
  set v := E - (profile_tu B E α (x.1 + x.2 + 1) (x.1 - x.2 + 1) +
    profile_tu B E α (x.1 + x.2 - 1) (x.1 - x.2 - 1) +
    profile_tu B E α (x.1 + x.2 + 1) (x.1 - x.2 - 1) +
    profile_tu B E α (x.1 + x.2 - 1) (x.1 - x.2 + 1)) /
    profile_tu B E α (x.1 + x.2) (x.1 - x.2)
  calc |v| = ((ρ ^ (1 / 10 : ℝ)) ^ 8 * |v|) * ρ ^ (-(4 / 5) : ℝ) := by
        rw [mul_comm _ |v|, mul_assoc, e, mul_one]
    _ ≤ Cv * ρ ^ (-(4 / 5) : ℝ) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hρ.le _)

/-- (37.14) from (37.13) and the lower half of (37.12). -/
private theorem profile_sumsq (L : ℕ) (B E α Cv cg cg' : ℝ) (hB1 : 1 ≤ B)
    (hcg'0 : 0 < cg') (hcg'1 : cg' ≤ 1) (hcg'c : cg' ≤ cg)
    (hgL : ∀ j : ℤ, cg * |(j : ℝ)| ≤ carrierG E α j)
    (h1 : ∀ x ∈ coreSet L, |corePot B E α x| ≤ Cv * profR B E α x ^ (-(4 / 5) : ℝ)) :
    ∑ x ∈ coreSet L, corePot B E α x ^ 2 ≤
      Cv ^ 2 * (1848 * cg' ^ (-(21 / 20) : ℝ) * B ^ (-(1 / 10) : ℝ)) := by
  have hB0 : 0 < B := by linarith
  refine profile_sum_bound L B cg' (Cv ^ 2) hB1 hcg'0 (sq_nonneg _) _ fun x hx => ?_
  have h := h1 x hx
  rw [profile_profR_eq] at h
  set ρ := profile_rad B E α (x.1 + x.2) (x.1 - x.2) with hρdef
  have hρ : 0 < ρ := lt_of_lt_of_le one_pos (le_trans hB1 (profile_rad_ge B E α hB1 _ _).1)
  have hg := hgL (x.1 + x.2)
  have hg0 := profile_carrierG_nonneg E α (x.1 + x.2)
  have hρA : cg' * (B + |((x.1 + x.2 : ℤ) : ℝ)|) ≤ ρ := by
    have : cg' * |((x.1 + x.2 : ℤ) : ℝ)| ≤ cg * |((x.1 + x.2 : ℤ) : ℝ)| :=
      mul_le_mul_of_nonneg_right hcg'c (abs_nonneg _)
    have : cg' * B ≤ B := by nlinarith
    simp only [hρdef, profile_rad]
    nlinarith [sq_nonneg ((x.1 - x.2 : ℤ) : ℝ)]
  have hρB : B + ((x.1 - x.2 : ℤ) : ℝ) ^ 2 ≤ ρ := by
    simp only [hρdef, profile_rad]; linarith
  have hApos : 0 < cg' * (B + |((x.1 + x.2 : ℤ) : ℝ)|) := by positivity
  have hBpos : 0 < B + ((x.1 - x.2 : ℤ) : ℝ) ^ 2 := by positivity
  have hsq : corePot B E α x ^ 2 ≤ Cv ^ 2 * ρ ^ (-(8 / 5) : ℝ) := by
    have h0 : 0 ≤ |corePot B E α x| := abs_nonneg _
    have e : (ρ ^ (-(4 / 5) : ℝ)) ^ 2 = ρ ^ (-(8 / 5) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
    rw [← sq_abs, ← e, ← mul_pow]
    exact pow_le_pow_left₀ h0 h 2
  have e2 : ρ ^ (-(8 / 5) : ℝ) = ρ ^ (-(21 / 20) : ℝ) * ρ ^ (-(11 / 20) : ℝ) := by
    rw [← Real.rpow_add hρ]; norm_num
  rw [e2] at hsq
  refine le_trans hsq (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hApos hρA (by norm_num))
    (Real.rpow_le_rpow_of_nonpos hBpos hρB (by norm_num)) (Real.rpow_nonneg hρ.le _)
    (Real.rpow_nonneg hApos.le _)

/-- `φ_x ≠ 0` wherever `s_t ≠ 0`. -/
private theorem profile_ne_zero (B E α : ℝ) (hs0 : carrier E α 0 ≠ 0) (x : Plane)
    (hs : carrier E α (x.1 + x.2) ≠ 0) : profile B E α x ≠ 0 := by
  rw [profile_eq_TU, profile_tu]
  exact div_ne_zero (mul_ne_zero hs (Real.exp_pos _).ne')
    (mul_ne_zero hs0 (Real.exp_pos _).ne')

/-- The ratio bound: `|φ_y| ≤ (e^{208}/c₁) L |φ_x|` for adjacent `x`, `y` when
`|s_t| ≥ c₁/L`. -/
private theorem profile_ratio_le (L : ℕ) (B E α c₁ : ℝ) (hB1 : 1 ≤ B) (hc₁ : 0 < c₁)
    (hL : 0 < (L : ℝ)) (hs0 : carrier E α 0 ≠ 0) (x y : Plane)
    (hcs : c₁ / L ≤ |carrier E α (x.1 + x.2)|) (hxy : planeAdj x y) :
    |profile B E α y| ≤ Real.exp 208 / c₁ * L * |profile B E α x| := by
  have hc1L : 0 < c₁ / L := by positivity
  have hspos : 0 < |carrier E α (x.1 + x.2)| := lt_of_lt_of_le hc1L hcs
  have hs : carrier E α (x.1 + x.2) ≠ 0 := abs_pos.mp hspos
  unfold planeAdj at hxy
  have ht : (y.1 + y.2) - (x.1 + x.2) = 1 ∨ (y.1 + y.2) - (x.1 + x.2) = -1 := by omega
  have hu : (y.1 - y.2) - (x.1 - x.2) = 1 ∨ (y.1 - y.2) - (x.1 - x.2) = -1 := by omega
  obtain ⟨hq1, -, -, -, -, -, hQq⟩ := profile_nbr B E α hB1 (x.1 + x.2) (x.1 - x.2)
    (y.1 + y.2) (y.1 - y.2) ht hu _ _ _ rfl rfl rfl
  set q := profile_rad B E α (x.1 + x.2) (x.1 - x.2) ^ (1 / 10 : ℝ)
  set Q := profile_rad B E α (y.1 + y.2) (y.1 - y.2) ^ (1 / 10 : ℝ)
  have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq1
  have hQq' : |Q - q| ≤ 208 := by nlinarith [abs_nonneg (Q - q)]
  have hφx := profile_ne_zero B E α hs0 x hs
  have hrat := profile_ratio B E α hs0 (x.1 + x.2) (x.1 - x.2) (y.1 + y.2) (y.1 - y.2) hs
  rw [← profile_eq_TU, ← profile_eq_TU] at hrat
  have hy' : profile B E α y = (profile B E α y / profile B E α x) * profile B E α x := by
    field_simp
  rw [hy', abs_mul, hrat, abs_mul, abs_div, abs_of_pos (Real.exp_pos _)]
  have hinv : 1 / |carrier E α (x.1 + x.2)| ≤ L / c₁ := by
    rw [div_le_div_iff₀ hspos hc₁]
    have := (div_le_iff₀ hL).mp hcs
    linarith
  have hexp : Real.exp (q - Q) ≤ Real.exp 208 := by
    rw [Real.exp_le_exp]; have := neg_abs_le (Q - q); linarith
  have hcy := profile_carrier_abs_le E α (y.1 + y.2)
  have hstep : |carrier E α (y.1 + y.2)| / |carrier E α (x.1 + x.2)| * Real.exp (q - Q) ≤
      Real.exp 208 / c₁ * L := by
    calc _ ≤ 1 / |carrier E α (x.1 + x.2)| * Real.exp 208 := by gcongr
      _ ≤ L / c₁ * Real.exp 208 := by gcongr
      _ = Real.exp 208 / c₁ * L := by ring
  exact mul_le_mul_of_nonneg_right hstep (abs_nonneg _)

/-- The boundary size: `|φ_x| ≤ e^{-(γ/8) L^{1/10}}` for `L ≤ |x|_∞`, with `γ = c^{1/10}` for
the constant `c ≤ 1` of (37.12) and `L ≥ (256/γ^4)^{10}`. -/
private theorem profile_boundary (L : ℕ) (B E α cg cg' : ℝ) (hB1 : 1 ≤ B)
    (hBL : B ≤ (L : ℝ) ^ (3 / 4 : ℝ)) (hcg : 0 < cg) (hcg'0 : 0 < cg') (hcg'1 : cg' ≤ 1)
    (hcg'c : cg' ≤ cg) (hgL : ∀ j : ℤ, cg * |(j : ℝ)| ≤ carrierG E α j)
    (hceil : (256 / (cg' ^ (1 / 10 : ℝ)) ^ 4) ^ 10 ≤ (L : ℝ)) (hs0 : 1 / 2 ≤ carrier E α 0)
    (x : Plane) (hxL : L ≤ planeDist x 0) :
    |profile B E α x| ≤
      Real.exp (-(cg' ^ (1 / 10 : ℝ) / 8 * (L : ℝ) ^ (1 / 10 : ℝ))) := by
  have hB0 : 0 < B := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hγ0 : 0 < cg' ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hcg'0 _
  have hγ1 : cg' ^ (1 / 10 : ℝ) ≤ 1 := Real.rpow_le_one hcg'0.le hcg'1 (by norm_num)
  have hγ10 : (cg' ^ (1 / 10 : ℝ)) ^ 10 = cg' := profile_root_pow cg' hcg'0.le
  have hℓ0 : 0 ≤ (L : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_nonneg hL0 _
  have hℓ10 : ((L : ℝ) ^ (1 / 10 : ℝ)) ^ 10 = L := profile_root_pow _ hL0
  have hb0 : 0 ≤ B ^ (1 / 10 : ℝ) := Real.rpow_nonneg hB0.le _
  have hb10 : (B ^ (1 / 10 : ℝ)) ^ 10 = B := profile_root_pow B hB0.le
  set γ := cg' ^ (1 / 10 : ℝ)
  set ℓ := (L : ℝ) ^ (1 / 10 : ℝ)
  set b := B ^ (1 / 10 : ℝ)
  have hℓγ : 256 / γ ^ 4 ≤ ℓ :=
    le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hℓ0 (by rw [hℓ10]; exact hceil)
  have hℓγ' : 256 ≤ ℓ * γ ^ 4 := by rwa [div_le_iff₀ (by positivity)] at hℓγ
  have hB4 : B ^ 4 ≤ (L : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ hB0.le hBL 4
    have e : ((L : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (L : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0,
        show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [e] at h
  have hb4 : b ^ 4 ≤ ℓ ^ 3 := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [← pow_mul, mul_comm, pow_mul, hb10, ← pow_mul, mul_comm, pow_mul, hℓ10]
    exact hB4
  have hbγ : b ≤ γ * ℓ / 4 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    have e : (γ * ℓ / 4) ^ 4 = (ℓ * γ ^ 4) * ℓ ^ 3 / 256 := by ring
    rw [e]
    have : 256 * ℓ ^ 3 ≤ (ℓ * γ ^ 4) * ℓ ^ 3 :=
      mul_le_mul_of_nonneg_right hℓγ' (by positivity)
    linarith
  have hQb : b + γ * ℓ / 4 ≤ (B + cg' * L) ^ (1 / 10 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num)
      (Real.rpow_nonneg (by positivity) _) ?_
    rw [profile_root_pow _ (by positivity)]
    have h1 : (b + γ * ℓ / 4) ^ 10 ≤ (γ * ℓ / 2) ^ 10 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 10
    have h2 : (γ * ℓ / 2) ^ 10 = γ ^ 10 * ℓ ^ 10 / 1024 := by ring
    rw [h2, hγ10, hℓ10] at h1
    have : 0 ≤ cg' * L := by positivity
    linarith
  have hge := profile_dist_ge x L hxL
  have hρL : B + cg' * L ≤ profR B E α x := by
    rw [profile_profR_eq, profile_rad]
    have hg0 := profile_carrierG_nonneg E α (x.1 + x.2)
    have hu0 := sq_nonneg ((x.1 - x.2 : ℤ) : ℝ)
    have hg := hgL (x.1 + x.2)
    have hcgL : cg' * L ≤ cg * L := mul_le_mul_of_nonneg_right hcg'c hL0
    have hLL : cg' * L ≤ (L : ℝ) * L := by
      rcases Nat.eq_zero_or_pos L with h | h
      · subst h; simp
      · have : (1 : ℝ) ≤ L := by exact_mod_cast h
        exact mul_le_mul_of_nonneg_right (by linarith) hL0
    rcases hge with h | h | h | h
    · have : (L : ℝ) ≤ |((x.1 + x.2 : ℤ) : ℝ)| := le_abs.mpr (Or.inl (by exact_mod_cast h))
      have := mul_le_mul_of_nonneg_left this hcg.le
      linarith
    · have h' : ((x.1 + x.2 : ℤ) : ℝ) ≤ -(L : ℝ) := by exact_mod_cast h
      have : (L : ℝ) ≤ |((x.1 + x.2 : ℤ) : ℝ)| := le_abs.mpr (Or.inr (by linarith))
      have := mul_le_mul_of_nonneg_left this hcg.le
      linarith
    · have h' : (L : ℝ) ≤ ((x.1 - x.2 : ℤ) : ℝ) := by exact_mod_cast h
      have : (L : ℝ) * L ≤ ((x.1 - x.2 : ℤ) : ℝ) ^ 2 := by nlinarith
      linarith
    · have h' : ((x.1 - x.2 : ℤ) : ℝ) ≤ -(L : ℝ) := by exact_mod_cast h
      have : (L : ℝ) * L ≤ ((x.1 - x.2 : ℤ) : ℝ) ^ 2 := by nlinarith
      linarith
  have hq : (B + cg' * L) ^ (1 / 10 : ℝ) ≤ profR B E α x ^ (1 / 10 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hρL (by norm_num)
  set q := profR B E α x ^ (1 / 10 : ℝ)
  have habs : |profile B E α x| ≤ 2 * Real.exp (b - q) := by
    rw [profile, abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith : 0 < carrier E α 0),
      div_le_iff₀ (by positivity)]
    have hst := profile_carrier_abs_le E α (x.1 + x.2)
    have e : Real.exp (-q) = Real.exp (b - q) * Real.exp (-b) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |carrier E α (x.1 + x.2)| * Real.exp (-q) ≤ 1 * Real.exp (-q) :=
          mul_le_mul_of_nonneg_right hst (Real.exp_pos _).le
      _ ≤ (2 * carrier E α 0) * Real.exp (-q) := by gcongr; linarith
      _ = 2 * Real.exp (b - q) * (carrier E α 0 * Real.exp (-b)) := by rw [e]; ring
  have hγℓ : 256 ≤ γ * ℓ := by
    have : γ ^ 4 ≤ γ := pow_le_of_le_one hγ0.le hγ1 (by norm_num)
    nlinarith
  have h2 : 2 ≤ Real.exp (γ * ℓ / 8) := by linarith [Real.add_one_le_exp (γ * ℓ / 8)]
  have e1 : Real.exp (γ * ℓ / 8) * Real.exp (-(γ * ℓ / 8)) = 1 := by
    rw [← Real.exp_add]; simp
  have e2 : Real.exp (-(γ * ℓ / 4)) = Real.exp (-(γ / 8 * ℓ)) * Real.exp (-(γ * ℓ / 8)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |profile B E α x| ≤ 2 * Real.exp (b - q) := habs
    _ ≤ 2 * Real.exp (-(γ * ℓ / 4)) := by gcongr; linarith
    _ = 2 * Real.exp (-(γ * ℓ / 8)) * Real.exp (-(γ / 8 * ℓ)) := by rw [e2]; ring
    _ ≤ Real.exp (γ * ℓ / 8) * Real.exp (-(γ * ℓ / 8)) * Real.exp (-(γ / 8 * ℓ)) := by
        gcongr
    _ = Real.exp (-(γ / 8 * ℓ)) := by rw [e1, one_mul]

/-- The size at the corner: `|φ_{(L,L)}| ≥ e^{-(12 + |log c₁|) L^{1/10}}` when
`|s_{2L}| ≥ c₁/L` and `g(2L) ≤ 2L`. -/
private theorem profile_corner (L : ℕ) (B E α c₁ : ℝ) (hL1 : (1 : ℝ) ≤ L) (hB1 : 1 ≤ B)
    (hBL : B ≤ (L : ℝ) ^ (3 / 4 : ℝ)) (hc₁ : 0 < c₁)
    (hcs : c₁ / L ≤ |carrier E α ((L : ℤ) + L)|)
    (hg2 : carrierG E α ((L : ℤ) + L) ≤ |(((L : ℤ) + L : ℤ) : ℝ)|)
    (hs0 : 1 / 2 ≤ carrier E α 0) (hs01 : carrier E α 0 ≤ 1) :
    Real.exp (-((12 + |Real.log c₁|) * (L : ℝ) ^ (1 / 10 : ℝ))) ≤
      |profile B E α ((L : ℤ), (L : ℤ))| := by
  have hB0 : 0 < B := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hℓ0 : 0 ≤ (L : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_nonneg hL0 _
  have hℓ1 : 1 ≤ (L : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hℓ10 : ((L : ℝ) ^ (1 / 10 : ℝ)) ^ 10 = L := profile_root_pow _ hL0
  set ℓ := (L : ℝ) ^ (1 / 10 : ℝ)
  have hBL' : B ≤ L := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this; linarith
  have hρ0 : 0 ≤ profR B E α ((L : ℤ), (L : ℤ)) := by
    rw [profile_profR_eq]; linarith [(profile_rad_ge B E α hB1 ((L : ℤ) + L) ((L : ℤ) - L)).1]
  have hρ : profR B E α ((L : ℤ), (L : ℤ)) ≤ 3 * L := by
    change B + carrierG E α ((L : ℤ) + L) + (((L : ℤ) - L : ℤ) : ℝ) ^ 2 ≤ 3 * L
    have e : |(((L : ℤ) + L : ℤ) : ℝ)| = 2 * L := by
      push_cast; rw [abs_of_nonneg (by positivity)]; ring
    rw [e] at hg2
    rw [sub_self]
    push_cast
    linarith
  have hq2 : profR B E α ((L : ℤ), (L : ℤ)) ^ (1 / 10 : ℝ) ≤ 2 * ℓ := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [profile_root_pow _ hρ0, mul_pow, hℓ10]
    linarith
  set q := profR B E α ((L : ℤ), (L : ℤ)) ^ (1 / 10 : ℝ)
  have hden : 0 < carrier E α 0 * Real.exp (-(B ^ (1 / 10 : ℝ))) := by
    have := Real.exp_pos (-(B ^ (1 / 10 : ℝ))); positivity
  have hden1 : carrier E α 0 * Real.exp (-(B ^ (1 / 10 : ℝ))) ≤ 1 := by
    have : Real.exp (-(B ^ (1 / 10 : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.rpow_nonneg hB0.le (1 / 10 : ℝ)])
    have := Real.exp_pos (-(B ^ (1 / 10 : ℝ)))
    nlinarith
  have hlow : |carrier E α ((L : ℤ) + L)| * Real.exp (-q) ≤
      |profile B E α ((L : ℤ), (L : ℤ))| := by
    rw [profile, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden]
    exact le_div_self (by positivity) hden hden1
  have hlog : Real.exp (-(|Real.log c₁| * ℓ)) ≤ c₁ := by
    calc Real.exp (-(|Real.log c₁| * ℓ)) ≤ Real.exp (Real.log c₁) := by
          rw [Real.exp_le_exp]
          have := neg_abs_le (Real.log c₁)
          have : |Real.log c₁| ≤ |Real.log c₁| * ℓ := le_mul_of_one_le_right (abs_nonneg _) hℓ1
          linarith
      _ = c₁ := Real.exp_log hc₁
  have hLexp : (L : ℝ) ≤ Real.exp (10 * ℓ) := by
    have h1 : ℓ ≤ Real.exp ℓ := by linarith [Real.add_one_le_exp ℓ]
    have h2 := pow_le_pow_left₀ hℓ0 h1 10
    rw [hℓ10, ← Real.exp_natCast_mul] at h2
    exact_mod_cast h2
  have h10 : Real.exp (-(10 * ℓ)) ≤ 1 / L := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hLexp
  have e6 : Real.exp (-((12 + |Real.log c₁|) * ℓ)) =
      Real.exp (-(10 * ℓ)) * Real.exp (-(2 * ℓ)) * Real.exp (-(|Real.log c₁| * ℓ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hq' : Real.exp (-(2 * ℓ)) ≤ Real.exp (-q) := by rw [Real.exp_le_exp]; linarith
  calc Real.exp (-((12 + |Real.log c₁|) * ℓ))
      = Real.exp (-(10 * ℓ)) * Real.exp (-(2 * ℓ)) * Real.exp (-(|Real.log c₁| * ℓ)) := e6
    _ ≤ 1 / L * Real.exp (-q) * c₁ := by gcongr
    _ = c₁ / L * Real.exp (-q) := by ring
    _ ≤ |carrier E α ((L : ℤ) + L)| * Real.exp (-q) :=
        mul_le_mul_of_nonneg_right hcs (Real.exp_pos _).le
    _ ≤ |profile B E α ((L : ℤ), (L : ℤ))| := hlow

/-! ### The profile bounds -/

/-- (37.13), (37.14), the ratio bound and the boundary sizes of
§37.4.2, for `1 ≤ B ≤ L^{3/4}`. -/
theorem profile_bounds (κ c₁ c₀ : ℝ) (hκ : 0 < κ) (hc₁ : 0 < c₁) (hc₀ : 0 < c₀) :
    ∃ C c : ℝ, ∃ L₀ : ℕ, 0 < c ∧ ∀ L : ℕ, L₀ ≤ L → ∀ B E α : ℝ, 1 ≤ B →
      B ≤ (L : ℝ) ^ (3 / 4 : ℝ) → |E| ≤ 4 - κ / 2 → GoodPhase c₁ c₀ L E α →
      (∀ x ∈ coreSet L, |corePot B E α x| ≤ C * profR B E α x ^ (-(4 / 5) : ℝ)) ∧
      ∑ x ∈ coreSet L, corePot B E α x ^ 2 ≤ C * B ^ (-(1 / 10) : ℝ) ∧
      (∀ x : Plane, planeDist x 0 ≤ L + 1 → profile B E α x ≠ 0) ∧
      (∀ x y : Plane, planeDist x 0 ≤ L + 1 → planeDist y 0 ≤ L + 1 → planeAdj x y →
        |profile B E α y| ≤ C * L * |profile B E α x|) ∧
      (∀ x : Plane, L ≤ planeDist x 0 → planeDist x 0 ≤ L + 1 →
        |profile B E α x| ≤ Real.exp (-(c * (L : ℝ) ^ (1 / 10 : ℝ)))) ∧
      Real.exp (-(C * (L : ℝ) ^ (1 / 10 : ℝ))) ≤ |profile B E α ((L : ℤ), (L : ℤ))| := by
  obtain ⟨cg, hcg, hgb⟩ := carrierG_bounds κ c₀ hκ hc₀
  obtain ⟨Cv, hCv0, hCv⟩ := profile_corePot_le
  have hcg'0 : 0 < min cg 1 := lt_min hcg one_pos
  have hγ0 : 0 < (min cg 1) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hcg'0 _
  set C₂ := Cv ^ 2 * (1848 * (min cg 1) ^ (-(21 / 20) : ℝ)) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hC₄0 : 0 ≤ Real.exp 208 / c₁ := by positivity
  have hC₆0 : 0 ≤ 12 + |Real.log c₁| := by positivity
  refine ⟨Cv + C₂ + Real.exp 208 / c₁ + (12 + |Real.log c₁|), (min cg 1) ^ (1 / 10 : ℝ) / 8,
    ⌈(256 / ((min cg 1) ^ (1 / 10 : ℝ)) ^ 4) ^ 10⌉₊ + 2, by positivity, ?_⟩
  intro L hL B E α hB1 hBL hE hgood
  obtain ⟨hα, hsj, hm1, hp1⟩ := hgood
  have hgL := hgb E α hE hα hm1 hp1
  have hE4 : |E| ≤ 4 := by linarith
  have hL2 : 2 ≤ L := by omega
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hB0 : 0 < B := by linarith
  have hs0 : 1 / 2 ≤ carrier E α 0 := profile_carrier_zero E α hα
  have hs0ne : carrier E α 0 ≠ 0 := by intro h; rw [h] at hs0; norm_num at hs0
  have hs01 : carrier E α 0 ≤ 1 := le_trans (le_abs_self _) (profile_carrier_abs_le E α 0)
  have hcarr : ∀ j : ℤ, -(2 * (L : ℤ) + 2) ≤ j → j ≤ 2 * L + 2 → c₁ / L ≤ |carrier E α j| :=
    fun j h1 h2 => hsj j (abs_le.mpr ⟨h1, h2⟩)
  have hsne : ∀ j : ℤ, -(2 * (L : ℤ) + 2) ≤ j → j ≤ 2 * L + 2 → carrier E α j ≠ 0 := by
    intro j h1 h2 h
    have := hcarr j h1 h2
    rw [h, abs_zero] at this
    have : 0 < c₁ / L := by positivity
    linarith
  have hconj1 : ∀ x ∈ coreSet L, |corePot B E α x| ≤ Cv * profR B E α x ^ (-(4 / 5) : ℝ) := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := profile_mem_core L x hx
    exact hCv B E α hB1 hE4 hs0ne x (hsne (x.1 + x.2) (by omega) (by omega))
  set C := Cv + C₂ + Real.exp 208 / c₁ + (12 + |Real.log c₁|)
  refine ⟨fun x hx => ?_, ?_, fun x hx => ?_, fun x y hx _ hxy => ?_, fun x hxL _ => ?_, ?_⟩
  · have h0 : 0 ≤ profR B E α x := by
      rw [profile_profR_eq]; linarith [(profile_rad_ge B E α hB1 (x.1 + x.2) (x.1 - x.2)).1]
    exact le_trans (hconj1 x hx)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h0 _))
  · have h := profile_sumsq L B E α Cv cg (min cg 1) hB1 hcg'0 (min_le_right _ _)
      (min_le_left _ _) (fun j => (hgL j).1) hconj1
    have e : Cv ^ 2 * (1848 * (min cg 1) ^ (-(21 / 20) : ℝ) * B ^ (-(1 / 10) : ℝ)) =
        C₂ * B ^ (-(1 / 10) : ℝ) := by rw [hC₂]; ring
    rw [e] at h
    exact le_trans h (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hB0.le _))
  · obtain ⟨h1, h2, h3, h4⟩ := profile_dist_le x (L + 1) hx
    exact profile_ne_zero B E α hs0ne x
      (hsne (x.1 + x.2) (by push_cast at *; omega) (by push_cast at *; omega))
  · obtain ⟨h1, h2, h3, h4⟩ := profile_dist_le x (L + 1) hx
    have hcs := hcarr (x.1 + x.2) (by push_cast at *; omega) (by push_cast at *; omega)
    refine le_trans (profile_ratio_le L B E α c₁ hB1 hc₁ (by linarith) hs0ne x y hcs hxy) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (abs_nonneg _)
  · have hceil : (256 / ((min cg 1) ^ (1 / 10 : ℝ)) ^ 4) ^ 10 ≤ (L : ℝ) := by
      have h1 := Nat.le_ceil ((256 / ((min cg 1) ^ (1 / 10 : ℝ)) ^ 4) ^ 10)
      have h2 : ((⌈(256 / ((min cg 1) ^ (1 / 10 : ℝ)) ^ 4) ^ 10⌉₊ : ℕ) : ℝ) ≤ L := by
        exact_mod_cast (by omega : ⌈(256 / ((min cg 1) ^ (1 / 10 : ℝ)) ^ 4) ^ 10⌉₊ ≤ L)
      linarith
    exact profile_boundary L B E α cg (min cg 1) hB1 hBL hcg hcg'0 (min_le_right _ _)
      (min_le_left _ _) (fun j => (hgL j).1) hceil hs0 x hxL
  · have hcs := hcarr ((L : ℤ) + L) (by omega) (by omega)
    refine le_trans ?_ (profile_corner L B E α c₁ (by linarith) hB1 hBL hc₁ hcs
      (hgL _).2 hs0 hs01)
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _)

end Anderson2D.Transmission.Resonant
