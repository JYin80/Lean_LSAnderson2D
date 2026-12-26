module

public import AndersonEdge.Warm.CleanCells
public import AndersonEdge.Warm.FreeFourth

/-!
# The heat bounds at the scale `h_s` (§17.4)

The reference length `ℓ_s = h_s^{−1/2}` (`edgeHeat_scale`), the Nash type inequality for the lazy
walk `𝖯 = (I + 𝒫)/2` (`edgeHeat_nash`) and the bound of its iterates from `L¹` to `L²`
(`edgeHeat_heat`), the internal steps of (17.8) [eq:W8]. The import of the free data of §17.2 is
used only by the point where all hypotheses hold at once.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### Parseval and the number of low frequencies -/

private theorem heat_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem heat_phase_norm (k x : Site l) : ‖phase l k x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

private theorem heat_l2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
  have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  positivity

/-- Parseval: `∑_k |f̂_k|² = l² ∑_x f_x²`. -/
private theorem heat_parseval (f : Site l → ℝ) :
    ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have h := sum_norm_sq_fourier (L := l) (fun x => (f x : ℂ)) 0
  have e : ∀ b : Site l, ‖((l : ℂ) ^ 2)⁻¹ * ∑ x, phase l x (0 - b) * (f x : ℂ)‖ ^ 2 =
      (((l : ℝ) ^ 2)⁻¹) ^ 2 * ‖∑ x, (f x : ℂ) * phase l (-b) x‖ ^ 2 := by
    intro b
    have e1 : ∑ x, phase l x (0 - b) * (f x : ℂ) = ∑ x, (f x : ℂ) * phase l (-b) x :=
      Finset.sum_congr rfl fun x _ => by rw [zero_sub, heat_phase_comm, mul_comm]
    have e2 : ‖((l : ℂ) ^ 2)⁻¹‖ = ((l : ℝ) ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow, Complex.norm_natCast]
    rw [e1, norm_mul, mul_pow, e2]
  simp only [e, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [← Finset.mul_sum] at h
  have hneg : ∑ b : Site l, ‖∑ x, (f x : ℂ) * phase l (-b) x‖ ^ 2 =
      ∑ k, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 :=
    Equiv.sum_comp (Equiv.neg (Site l)) (fun k => ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2)
  rw [hneg] at h
  field_simp at h
  linear_combination h

private theorem heat_hat_le (f : Site l → ℝ) (k : Site l) :
    ‖∑ x, (f x : ℂ) * phase l k x‖ ≤ ∑ x, |f x| := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [norm_mul, heat_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem heat_cyclic (j : ZMod l) : cyclicDist j 0 = j.valMinAbs.natAbs := by
  rw [cyclicDist, sub_zero, zero_sub, ZMod.valMinAbs_natAbs_eq_min, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private theorem heat_count_cd (n : ℕ) :
    (Finset.univ.filter fun j : ZMod l => cyclicDist j 0 ≤ n).card ≤ 2 * n + 1 := by
  have h : (Finset.univ.filter fun j : ZMod l => cyclicDist j 0 ≤ n).card ≤
      (Finset.Icc (-(n : ℤ)) n).card := by
    refine Finset.card_le_card_of_injOn ZMod.valMinAbs (fun j hj => ?_)
      (ZMod.injective_valMinAbs.injOn)
    have h := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
    rw [heat_cyclic] at h
    rw [Finset.mem_coe, Finset.mem_Icc]
    omega
  rw [Int.card_Icc] at h
  omega

/-- `#{k : |ξ_k| < w} ≤ 1 + l²w²`. -/
private theorem heat_count (w : ℝ) (hw : 0 < w) :
    ∑ k : Site l, (if freqNorm l k < w then (1 : ℝ) else 0) ≤ 1 + (l : ℝ) ^ 2 * w ^ 2 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have hπ := Real.pi_gt_three
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = w * l / (2 * Real.pi) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊R⌋₊ := ⟨_, rfl⟩
  have hsub : (Finset.univ.filter fun k : Site l => freqNorm l k < w) ⊆
      (Finset.univ.filter fun j : ZMod l => cyclicDist j 0 ≤ n) ×ˢ
        (Finset.univ.filter fun j : ZMod l => cyclicDist j 0 ≤ n) := by
    intro k hk
    have h1 : Real.sqrt ((cyclicDist k.1 0 : ℝ) ^ 2 + (cyclicDist k.2 0 : ℝ) ^ 2) ≤ R := by
      have h := (Finset.mem_filter.1 hk).2
      unfold freqNorm at h
      rw [div_mul_eq_mul_div, div_lt_iff₀ hl] at h
      rw [hR, le_div_iff₀ (by positivity)]
      linarith
    have ha : (cyclicDist k.1 0 : ℝ) ≤ R :=
      (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (cyclicDist k.2 0 : ℝ)])).trans h1
    have hb : (cyclicDist k.2 0 : ℝ) ≤ R :=
      (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (cyclicDist k.1 0 : ℝ)])).trans h1
    rw [hn]
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_floor ha⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_floor hb⟩⟩
  have hcard : (Finset.univ.filter fun k : Site l => freqNorm l k < w).card ≤ (2 * n + 1) ^ 2 := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul (heat_count_cd n) (heat_count_cd n)
  have hreal : ((2 * n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + (l : ℝ) ^ 2 * w ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]
      have : 0 ≤ (l : ℝ) ^ 2 * w ^ 2 := by positivity
      norm_num
      linarith
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
      have hnR : (n : ℝ) ≤ R := by rw [hn]; exact Nat.floor_le hR0
      have h3 : ((2 * n + 1 : ℕ) : ℝ) ≤ 3 * R := by push_cast; linarith
      have h4 : 3 * R ≤ w * l := by
        rw [hR, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_pos hw hl]
      have := pow_le_pow_left₀ (by positivity) (h3.trans h4) 2
      linear_combination this
  rw [Finset.sum_boole]
  exact le_trans (by exact_mod_cast hcard) hreal

/-! ### The lazy walk in the masses -/

/-- `c_x 𝒫_xb = T⁰_xb` for positive masses. -/
private theorem heat_massP (d : RespData l) (hm : ∀ x, 0 < d.mass x) (x b : Site l) :
    d.mass x * d.P x b = d.T0 x b := by
  by_cases h : d.m = 0
  · simp [RespData.P, RespData.D, RespData.T0, h]
  · have := (hm x).ne'
    have := (hm b).ne'
    simp only [RespData.P, RespData.D, RespData.T0]
    field_simp

private theorem heat_lazy_apply (P : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) (x : Site l) :
    (lazyP P *ᵥ f) x = (f x + ∑ b, P x b * f b) / 2 := by
  rw [lazyP, smul_mulVec, add_mulVec, one_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mulVec, dotProduct]
  ring

private theorem heat_one_sub_lazy (P : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) (x : Site l) :
    ((1 - lazyP P) *ᵥ f) x = (f x - ∑ b, P x b * f b) / 2 := by
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, heat_lazy_apply]
  ring

/-- `⟨f, (I − 𝖯)f⟩_c = f*𝓛f/2`. -/
private theorem heat_lazy_form (d : RespData l) (hm : ∀ x, 0 < d.mass x) (f : Site l → ℝ) :
    ∑ x, d.mass x * f x * ((1 - lazyP (of d.P)) *ᵥ f) x = f ⬝ᵥ (d.Lap *ᵥ f) / 2 := by
  have hL : f ⬝ᵥ (d.Lap *ᵥ f) =
      ∑ x, (d.mass x * f x ^ 2 - d.mass x * f x * ∑ b, d.P x b * f b) := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : (of d.T0 *ᵥ f) x = d.mass x * ∑ b, d.P x b * f b := by
      simp only [mulVec, dotProduct, of_apply]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [← heat_massP d hm x b, mul_assoc]
    rw [RespData.Lap, sub_mulVec, Pi.sub_apply, mulVec_diagonal, h1]
    ring
  rw [hL, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [heat_one_sub_lazy]
  simp only [of_apply]
  ring

/-- For a reversible Markov `𝒫`: `‖𝖯g‖_{L¹(c)} ≤ ‖g‖_{L¹(c)}` and
`‖𝖯g‖²_{L²(c)} ≤ ‖g‖²_{L²(c)} − ⟨g, (I − 𝖯)g⟩_c`. -/
private theorem heat_contr (d : RespData l) (hm : ∀ x, 0 < d.mass x)
    (hrev : ∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) (hP0 : ∀ a b, 0 ≤ d.P a b)
    (hrow : ∀ a, ∑ b, d.P a b = 1) (g : Site l → ℝ) :
    ∑ x, d.mass x * |(lazyP (of d.P) *ᵥ g) x| ≤ ∑ x, d.mass x * |g x| ∧
      ∑ x, d.mass x * (lazyP (of d.P) *ᵥ g) x ^ 2 ≤
        (∑ x, d.mass x * g x ^ 2) - ∑ x, d.mass x * g x * ((1 - lazyP (of d.P)) *ᵥ g) x := by
  obtain ⟨Pg, hPg⟩ : ∃ Pg : Site l → ℝ, Pg = fun x => ∑ b, d.P x b * g b := ⟨_, rfl⟩
  have hinv : ∀ h : Site l → ℝ, ∑ x, d.mass x * ∑ b, d.P x b * h b = ∑ b, d.mass b * h b := by
    intro h
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc ∑ x, d.mass x * (d.P x b * h b) = ∑ x, d.mass b * d.P b x * h b :=
          Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, hrev x b]
      _ = d.mass b * h b := by rw [← Finset.sum_mul, ← Finset.mul_sum, hrow b, mul_one]
  have hlz : ∀ x, (lazyP (of d.P) *ᵥ g) x = (g x + Pg x) / 2 := fun x => by
    rw [heat_lazy_apply, hPg]; simp only [of_apply]
  have hlz' : ∀ x, ((1 - lazyP (of d.P)) *ᵥ g) x = (g x - Pg x) / 2 := fun x => by
    rw [heat_one_sub_lazy, hPg]; simp only [of_apply]
  have habs : ∀ x, |Pg x| ≤ ∑ b, d.P x b * |g b| := fun x => by
    rw [hPg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
    rw [abs_mul, abs_of_nonneg (hP0 x b)]
  have hsq : ∀ x, Pg x ^ 2 ≤ ∑ b, d.P x b * g b ^ 2 := fun x => by
    have h0 : 0 ≤ ∑ b, d.P x b * (g b - Pg x) ^ 2 :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hP0 x b) (sq_nonneg _)
    have e : ∑ b, d.P x b * (g b - Pg x) ^ 2 =
        (∑ b, d.P x b * g b ^ 2) - 2 * Pg x * (∑ b, d.P x b * g b) +
          Pg x ^ 2 * ∑ b, d.P x b := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    have e' : ∑ b, d.P x b * g b = Pg x := by rw [hPg]
    rw [e, e', hrow x] at h0
    linear_combination h0
  constructor
  · have h1 : ∑ x, d.mass x * |Pg x| ≤ ∑ x, d.mass x * |g x| := by
      rw [← hinv (fun b => |g b|)]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (habs x) (hm x).le
    have h2 : ∀ x, d.mass x * |(lazyP (of d.P) *ᵥ g) x| ≤
        (d.mass x * |g x| + d.mass x * |Pg x|) / 2 := fun x => by
      rw [hlz, abs_div, abs_two, ← mul_add, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_add_le _ _) (hm x).le) (by norm_num)
    have h3 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h2 x
    rw [← Finset.sum_div, Finset.sum_add_distrib] at h3
    linarith
  · have h1 : ∑ x, d.mass x * Pg x ^ 2 ≤ ∑ x, d.mass x * g x ^ 2 := by
      rw [← hinv (fun b => g b ^ 2)]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hsq x) (hm x).le
    have e : (∑ x, d.mass x * g x ^ 2) - (∑ x, d.mass x * g x * ((1 - lazyP (of d.P)) *ᵥ g) x) -
        ∑ x, d.mass x * (lazyP (of d.P) *ᵥ g) x ^ 2 =
        ((∑ x, d.mass x * g x ^ 2) - ∑ x, d.mass x * Pg x ^ 2) / 4 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by rw [hlz, hlz']; ring
    linarith

/-! ### The Nash inequality and its iteration -/

/-- For masses within a factor two of `c = ℓ⁻²` and `f*𝓛f ≥ b c l⁻²∑_k min(1, |ξ_k|²/c)|f̂_k|²`,
`‖f‖² ≤ (8 + 4/b)((θ² + (ℓ/l)²)‖f‖₁² + θ⁻²⟨f, (I − 𝖯)f⟩)` for `0 < θ ≤ 1`. -/
private theorem heat_nash_core (c ℓ b θ : ℝ) (d : RespData l) (hℓ : 0 < ℓ) (hcℓ : c * ℓ ^ 2 = 1)
    (hb : 0 < b) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hmass : ∀ x, c / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c)
    (hL : ∀ f : Site l → ℝ, b * c * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / c) *
      ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) ≤ f ⬝ᵥ (d.Lap *ᵥ f))
    (f : Site l → ℝ) :
    ∑ x, d.mass x * f x ^ 2 ≤ (8 + 4 / b) * ((θ ^ 2 + (ℓ / l) ^ 2) *
      (∑ x, d.mass x * |f x|) ^ 2 +
        θ⁻¹ ^ 2 * ∑ x, d.mass x * f x * ((1 - lazyP (of d.P)) *ᵥ f) x) := by
  have hc : 0 < c := by
    by_contra h; push Not at h; nlinarith [sq_nonneg ℓ]
  have hm : ∀ x, 0 < d.mass x := fun x => lt_of_lt_of_le (by linarith) (hmass x).1
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have hl2 := heat_l2 (l := l)
  rw [heat_lazy_form d hm f]
  obtain ⟨S1, hS1⟩ : ∃ S1 : ℝ, S1 = ∑ x, |f x| := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Site l → ℝ, F = fun k => ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Site l → ℝ, G = fun k => min 1 (freqNorm l k ^ 2 / c) * F k := ⟨_, rfl⟩
  have hF0 : ∀ k, 0 ≤ F k := fun k => by rw [hF]; exact sq_nonneg _
  have hmin0 : ∀ k, 0 ≤ min 1 (freqNorm l k ^ 2 / c) := fun k =>
    le_min zero_le_one (by positivity)
  have hG0 : ∀ k, 0 ≤ G k := fun k => by rw [hG]; exact mul_nonneg (hmin0 k) (hF0 k)
  have hlow : b * c * (((l : ℝ) ^ 2)⁻¹ * ∑ k, G k) ≤ f ⬝ᵥ (d.Lap *ᵥ f) := by
    rw [hG, hF]; exact hL f
  -- the split of the frequencies at `θ/ℓ`
  have hpt : ∀ k, F k ≤ (if freqNorm l k < θ / ℓ then (1 : ℝ) else 0) * S1 ^ 2 +
      θ⁻¹ ^ 2 * G k := by
    intro k
    split_ifs with hk
    · have h1 : F k ≤ S1 ^ 2 := by
        rw [hF, hS1]
        exact pow_le_pow_left₀ (norm_nonneg _) (heat_hat_le f k) 2
      have h2 : 0 ≤ θ⁻¹ ^ 2 * G k := mul_nonneg (sq_nonneg _) (hG0 k)
      linarith
    · push Not at hk
      have h1 : θ ^ 2 ≤ min 1 (freqNorm l k ^ 2 / c) := by
        refine le_min (pow_le_one₀ hθ0.le hθ1) ?_
        have e : freqNorm l k ^ 2 / c = (ℓ * freqNorm l k) ^ 2 := by
          rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hcℓ]; ring
        rw [e]
        have : θ ≤ ℓ * freqNorm l k := by rw [div_le_iff₀ hℓ] at hk; linarith
        exact pow_le_pow_left₀ hθ0.le this 2
      have e : F k = θ⁻¹ ^ 2 * (θ ^ 2 * F k) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hθ0.ne', one_pow, one_mul]
      rw [zero_mul, zero_add]
      calc F k = θ⁻¹ ^ 2 * (θ ^ 2 * F k) := e
        _ ≤ θ⁻¹ ^ 2 * G k := by
          rw [hG]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (hF0 k)) (sq_nonneg _)
  have hsum : (l : ℝ) ^ 2 * ∑ x, f x ^ 2 ≤
      (1 + (l : ℝ) ^ 2 * (θ / ℓ) ^ 2) * S1 ^ 2 + θ⁻¹ ^ 2 * ∑ k, G k := by
    have h0 : (l : ℝ) ^ 2 * ∑ x, f x ^ 2 = ∑ k, F k := by rw [hF, heat_parseval]
    rw [h0]
    refine (Finset.sum_le_sum fun k _ => hpt k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (heat_count _ (div_pos hθ0 hℓ)) (sq_nonneg _)) _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((l : ℝ) ^ 2)⁻¹ * ∑ k, G k := ⟨_, rfl⟩
  rw [← hT] at hlow
  have h2 : ∑ x, f x ^ 2 ≤ (((l : ℝ) ^ 2)⁻¹ + (θ / ℓ) ^ 2) * S1 ^ 2 + θ⁻¹ ^ 2 * T := by
    refine le_of_mul_le_mul_left (hsum.trans (le_of_eq ?_)) hl2
    rw [hT]; field_simp
  -- the masses
  have h1 : ∑ x, d.mass x * f x ^ 2 ≤ 2 * c * ∑ x, f x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hmass x).2 (sq_nonneg _)
  have h3 : c * S1 ≤ 2 * ∑ x, d.mass x * |f x| := by
    rw [hS1, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      have := mul_le_mul_of_nonneg_right (hmass x).1 (abs_nonneg (f x))
      linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ x, d.mass x * |f x| := ⟨_, rfl⟩
  rw [← hN] at h3 ⊢
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = f ⬝ᵥ (d.Lap *ᵥ f) := ⟨_, rfl⟩
  rw [← hD] at hlow ⊢
  have hS10 : 0 ≤ S1 := by rw [hS1]; exact Finset.sum_nonneg fun x _ => abs_nonneg _
  have hT0 : 0 ≤ T := by
    rw [hT]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hG0 k)
  have hD0 : 0 ≤ D := le_trans (mul_nonneg (mul_nonneg hb.le hc.le) hT0) hlow
  have h4 : c * T ≤ D / b := by
    rw [le_div_iff₀ hb]; linear_combination hlow
  have hℓ2 : ℓ ^ 2 = c⁻¹ := (inv_eq_of_mul_eq_one_right hcℓ).symm
  have e1 : 2 * c * ((((l : ℝ) ^ 2)⁻¹ + (θ / ℓ) ^ 2) * S1 ^ 2 + θ⁻¹ ^ 2 * T) =
      2 * (c * S1) ^ 2 * ((ℓ / l) ^ 2 + θ ^ 2) + 2 * θ⁻¹ ^ 2 * (c * T) := by
    rw [div_pow, div_pow, hℓ2]
    field_simp
  have h5 : (c * S1) ^ 2 ≤ 4 * N ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg hc.le hS10) h3 2
    linear_combination this
  have h6 : 2 * (c * S1) ^ 2 * ((ℓ / l) ^ 2 + θ ^ 2) ≤
      8 * ((θ ^ 2 + (ℓ / l) ^ 2) * N ^ 2) := by
    have := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ (ℓ / l) ^ 2 + θ ^ 2)
    linear_combination 2 * this
  have h7 : 2 * θ⁻¹ ^ 2 * (c * T) ≤ 4 / b * (θ⁻¹ ^ 2 * (D / 2)) := by
    have e : 4 / b * (θ⁻¹ ^ 2 * (D / 2)) = 2 * θ⁻¹ ^ 2 * (D / b) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have h8 : 0 ≤ (θ ^ 2 + (ℓ / l) ^ 2) * N ^ 2 := by positivity
  have h9 : 0 ≤ θ⁻¹ ^ 2 * (D / 2) := by positivity
  have h10 : 0 ≤ 4 / b := by positivity
  calc ∑ x, d.mass x * f x ^ 2 ≤ 2 * c * ∑ x, f x ^ 2 := h1
    _ ≤ 2 * c * ((((l : ℝ) ^ 2)⁻¹ + (θ / ℓ) ^ 2) * S1 ^ 2 + θ⁻¹ ^ 2 * T) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * (c * S1) ^ 2 * ((ℓ / l) ^ 2 + θ ^ 2) + 2 * θ⁻¹ ^ 2 * (c * T) := e1
    _ ≤ 8 * ((θ ^ 2 + (ℓ / l) ^ 2) * N ^ 2) + 4 / b * (θ⁻¹ ^ 2 * (D / 2)) := add_le_add h6 h7
    _ ≤ (8 + 4 / b) * ((θ ^ 2 + (ℓ / l) ^ 2) * N ^ 2 + θ⁻¹ ^ 2 * (D / 2)) := by
        have := mul_nonneg h10 h8
        linear_combination this + 8 * h9

/-- The two phases of the scalar recursion `a_i ≤ C₁((θ² + ε) + θ⁻²(a_i − a_{i+1}))`, `0 < θ ≤ 1`:
if `a₀ ≤ Λ` and `Λ(1 − 1/(2C₁))^{j₁} ≤ 4C₁` then `a_{j₁+i} ≤ max(4C₁ε, 8C₁²/(i + 2C₁))`. -/
private theorem heat_seq (C₁ ε Λ : ℝ) (hC : 1 ≤ C₁) (hε : 0 ≤ ε) (a : ℕ → ℝ)
    (hmono : ∀ i, a (i + 1) ≤ a i)
    (hstep : ∀ i (θ : ℝ), 0 < θ → θ ≤ 1 →
      a i ≤ C₁ * ((θ ^ 2 + ε) + θ⁻¹ ^ 2 * (a i - a (i + 1))))
    (hstart : a 0 ≤ Λ) (j₁ : ℕ) (hj₁ : Λ * (1 - 1 / (2 * C₁)) ^ j₁ ≤ 4 * C₁) (i : ℕ) :
    a (j₁ + i) ≤ max (4 * C₁ * ε) (8 * C₁ ^ 2 / (i + 2 * C₁)) := by
  have hC0 : 0 < C₁ := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 - 1 / (2 * C₁) := ⟨_, rfl⟩
  rw [← hρ] at hj₁
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, sub_nonneg, div_le_one (by linarith)]; linarith
  -- the geometric phase
  have big : ∀ i, 4 * C₁ ≤ a i → 4 * C₁ * ε < a i → a (i + 1) ≤ ρ * a i := by
    intro i h1 h2
    have h := hstep i 1 one_pos le_rfl
    simp only [one_pow, inv_one, one_mul] at h
    have h3 : a i / (2 * C₁) ≤ a i - a (i + 1) := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have e : ρ * a i = a i - a i / (2 * C₁) := by rw [hρ]; ring
    linarith
  have ph1 : ∀ i, a i ≤ max (max (4 * C₁ * ε) (4 * C₁)) (Λ * ρ ^ i) := by
    intro i
    induction i with
    | zero => rw [pow_zero, mul_one]; exact le_max_of_le_right hstart
    | succ n ih =>
      by_cases hT : a n ≤ max (4 * C₁ * ε) (4 * C₁)
      · exact (hmono n).trans (hT.trans (le_max_left _ _))
      · push Not at hT
        have h1 : 4 * C₁ ≤ a n := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hT)
        have h2 : 4 * C₁ * ε < a n := lt_of_le_of_lt (le_max_left _ _) hT
        have h3 : a n ≤ Λ * ρ ^ n := by
          rcases le_max_iff.mp ih with h | h
          · linarith
          · exact h
        refine le_max_of_le_right ?_
        calc a (n + 1) ≤ ρ * a n := big n h1 h2
          _ ≤ ρ * (Λ * ρ ^ n) := mul_le_mul_of_nonneg_left h3 hρ0
          _ = Λ * ρ ^ (n + 1) := by ring
  have hj : a j₁ ≤ max (4 * C₁ * ε) (4 * C₁) := by
    rcases le_max_iff.mp (ph1 j₁) with h | h
    · exact h
    · exact (h.trans hj₁).trans (le_max_right _ _)
  -- the algebraic phase
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 * C₁ ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have alg : ∀ i : ℕ, 4 * C₁ * ε < a (j₁ + i) → a (j₁ + i) ≤ K / (i + 2 * C₁) := by
    intro i
    induction i with
    | zero =>
      intro h
      have e : K / (((0 : ℕ) : ℝ) + 2 * C₁) = 4 * C₁ := by
        rw [hK, Nat.cast_zero, zero_add]; field_simp; ring
      rw [Nat.add_zero] at h ⊢
      rcases le_max_iff.mp hj with h' | h'
      · linarith
      · rw [e]; exact h'
    | succ n ih =>
      intro h
      rw [show j₁ + (n + 1) = (j₁ + n) + 1 by omega] at h ⊢
      have hx : 4 * C₁ * ε < a (j₁ + n) := lt_of_lt_of_le h (hmono _)
      have hxb := ih hx
      obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = a (j₁ + n) := ⟨_, rfl⟩
      obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (n : ℝ) + 2 * C₁ := ⟨_, rfl⟩
      rw [← hp, ← hxdef] at hxb
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hp2 : 2 ≤ p := by linarith
      have hp0 : 0 < p := by linarith
      have hxpos : 0 < x := by
        rw [hxdef]; exact lt_of_le_of_lt (by positivity) hx
      have hx4 : x ≤ 4 * C₁ := by
        refine hxb.trans ?_
        rw [div_le_iff₀ hp0, hK]
        have := mul_le_mul_of_nonneg_left (show 2 * C₁ ≤ p by linarith)
          (show 0 ≤ 4 * C₁ by linarith)
        linear_combination this
      -- one step with `θ² = x/(4C₁)`
      have hsmall : a (j₁ + n + 1) ≤ x - x ^ 2 / K := by
        obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.sqrt (x / (4 * C₁)) := ⟨_, rfl⟩
        have hθ2 : θ ^ 2 = x / (4 * C₁) := by rw [hθ]; exact Real.sq_sqrt (by positivity)
        have hθ0 : 0 < θ := by rw [hθ]; exact Real.sqrt_pos.mpr (by positivity)
        have hθ1 : θ ≤ 1 := by
          rw [hθ, Real.sqrt_le_one, div_le_one (by positivity)]; exact hx4
        have h1 := hstep (j₁ + n) θ hθ0 hθ1
        rw [inv_pow, hθ2, ← hxdef] at h1
        have e : C₁ * ((x / (4 * C₁) + ε) + (x / (4 * C₁))⁻¹ * (x - a (j₁ + n + 1))) =
            x / 4 + C₁ * ε + 4 * C₁ ^ 2 * (x - a (j₁ + n + 1)) / x := by
          field_simp
        rw [e] at h1
        have h2 : C₁ * ε ≤ x / 4 := by rw [hxdef]; linarith
        have h3 : x / 2 ≤ 4 * C₁ ^ 2 * (x - a (j₁ + n + 1)) / x := by linarith
        rw [le_div_iff₀ hxpos] at h3
        have h4 : x ^ 2 / K ≤ x - a (j₁ + n + 1) := by
          rw [div_le_iff₀ hK0, hK]; linear_combination 2 * h3
        linarith
      have hb : K / p ≤ K / 2 := div_le_div_of_nonneg_left hK0.le (by norm_num) hp2
      have hg : x - x ^ 2 / K ≤ K / p - (K / p) ^ 2 / K := by
        have e : K / p - (K / p) ^ 2 / K - (x - x ^ 2 / K) =
            (K / p - x) * (1 - (K / p + x) / K) := by
          field_simp; ring
        have h1 : 0 ≤ K / p - x := by linarith
        have h2 : 0 ≤ 1 - (K / p + x) / K := by
          rw [sub_nonneg, div_le_one hK0]
          linarith
        have := mul_nonneg h1 h2
        linarith
      have hgb : K / p - (K / p) ^ 2 / K ≤ K / (p + 1) := by
        have e : K / p - (K / p) ^ 2 / K = K * (p - 1) / p ^ 2 := by
          field_simp
        rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
        linear_combination hK0.le
      have hcast : (((n + 1 : ℕ) : ℝ) + 2 * C₁) = p + 1 := by rw [hp]; push_cast; ring
      rw [hcast]
      exact (hsmall.trans hg).trans hgb
  by_cases h : a (j₁ + i) ≤ 4 * C₁ * ε
  · exact le_max_of_le_left h
  · exact le_max_of_le_right (hK ▸ alg i (not_le.1 h))

/-- The iterates of the lazy walk under the hypotheses of `heat_nash_core`:
`‖𝖯^j f‖²_{L²(c)} ≤ (C(j^{−1/2} + Cℓ/l))²‖f‖²_{L¹(c)}`, `C = 4(8 + 4/b)`, once `j ≥ 2j₁` with
`2ℓ²(1 − 1/(2C₁))^{j₁} ≤ 4C₁`, `C₁ = 8 + 4/b`. -/
private theorem heat_iter (c ℓ b : ℝ) (d : RespData l) (hℓ : 0 < ℓ) (hcℓ : c * ℓ ^ 2 = 1)
    (hb : 0 < b) (hmass : ∀ x, c / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c)
    (hrev : ∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) (hP0 : ∀ a b, 0 ≤ d.P a b)
    (hrow : ∀ a, ∑ b, d.P a b = 1)
    (hL : ∀ f : Site l → ℝ, b * c * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / c) *
      ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) ≤ f ⬝ᵥ (d.Lap *ᵥ f))
    (j₁ : ℕ) (hj₁ : 2 * ℓ ^ 2 * (1 - 1 / (2 * (8 + 4 / b))) ^ j₁ ≤ 4 * (8 + 4 / b))
    (j : ℕ) (hj : 2 * j₁ ≤ j) (hj1 : 1 ≤ j) (f : Site l → ℝ) :
    ∑ x, d.mass x * ((lazyP (of d.P) ^ j) *ᵥ f) x ^ 2 ≤
      (4 * (8 + 4 / b) * ((j : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (8 + 4 / b) * ℓ / l)) ^ 2 *
        (∑ x, d.mass x * |f x|) ^ 2 := by
  have hc : 0 < c := by
    by_contra h; push Not at h; nlinarith [sq_nonneg ℓ]
  have hm : ∀ x, 0 < d.mass x := fun x => lt_of_lt_of_le (by linarith) (hmass x).1
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 8 + 4 / b := ⟨_, rfl⟩
  rw [← hC₁] at hj₁ ⊢
  have hC1 : 1 ≤ C₁ := by
    have : 0 ≤ 4 / b := by positivity
    linarith
  obtain ⟨g, hg0, hg⟩ : ∃ g : ℕ → Site l → ℝ, g 0 = f ∧
      ∀ i, g (i + 1) = lazyP (of d.P) *ᵥ g i := by
    refine ⟨fun i => (lazyP (of d.P) ^ i) *ᵥ f, ?_, fun i => ?_⟩
    · simp only [pow_zero, one_mulVec]
    · simp only [pow_succ', ← mulVec_mulVec]
  have hgj : (lazyP (of d.P) ^ j) *ᵥ f = g j := by
    have : ∀ i, (lazyP (of d.P) ^ i) *ᵥ f = g i := by
      intro i
      induction i with
      | zero => rw [hg0, pow_zero, one_mulVec]
      | succ n ih => rw [hg, pow_succ', ← mulVec_mulVec, ih]
    exact this j
  rw [hgj]
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ x, d.mass x * |f x| := ⟨_, rfl⟩
  rw [← hN]
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, A = fun i => ∑ x, d.mass x * g i x ^ 2 := ⟨_, rfl⟩
  have hAj : ∑ x, d.mass x * g j x ^ 2 = A j := by rw [hA]
  rw [hAj]
  have hN0 : 0 ≤ N := by
    rw [hN]; exact Finset.sum_nonneg fun x _ => mul_nonneg (hm x).le (abs_nonneg _)
  rcases hN0.lt_or_eq with hNpos | hNz
  swap
  · have hf : f = 0 := by
      funext x
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (hm x).le
        (abs_nonneg (f x)))).mp (hN.symm.trans hNz.symm) x (Finset.mem_univ x)
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h (hm x).ne'
      · exact abs_eq_zero.mp h
    have hgj0 : g j = 0 := by rw [← hgj, hf, mulVec_zero]
    have hA0 : A j = 0 := by rw [hA]; simp [hgj0]
    rw [hA0]
    positivity
  have hD0 : ∀ h : Site l → ℝ, 0 ≤ ∑ x, d.mass x * h x * ((1 - lazyP (of d.P)) *ᵥ h) x := by
    intro h
    rw [heat_lazy_form d hm h]
    have h1 : 0 ≤ h ⬝ᵥ (d.Lap *ᵥ h) :=
      le_trans (mul_nonneg (mul_nonneg hb.le hc.le) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ => mul_nonneg (le_min zero_le_one (by positivity))
          (sq_nonneg _)))) (hL h)
    positivity
  have hNi : ∀ i, ∑ x, d.mass x * |g i x| ≤ N := by
    intro i
    induction i with
    | zero => rw [hg0, hN]
    | succ n ih => rw [hg]; exact (heat_contr d hm hrev hP0 hrow (g n)).1.trans ih
  have hAi : ∀ i, A (i + 1) ≤
      A i - ∑ x, d.mass x * g i x * ((1 - lazyP (of d.P)) *ᵥ g i) x := by
    intro i
    rw [hA]
    simp only [hg]
    exact (heat_contr d hm hrev hP0 hrow (g i)).2
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (ℓ / l) ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun i => A i / N ^ 2 := ⟨_, rfl⟩
  have hN2 : 0 < N ^ 2 := by positivity
  have hmono : ∀ i, a (i + 1) ≤ a i := fun i => by
    rw [ha]
    exact div_le_div_of_nonneg_right (by linarith [hAi i, hD0 (g i)]) hN2.le
  have hstep : ∀ i (θ : ℝ), 0 < θ → θ ≤ 1 →
      a i ≤ C₁ * ((θ ^ 2 + ε) + θ⁻¹ ^ 2 * (a i - a (i + 1))) := by
    intro i θ hθ0 hθ1
    have h1 := heat_nash_core c ℓ b θ d hℓ hcℓ hb hθ0 hθ1 hmass hL (g i)
    have hNg0 : 0 ≤ ∑ x, d.mass x * |g i x| :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hm x).le (abs_nonneg _)
    have h2 : (∑ x, d.mass x * |g i x|) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hNg0 (hNi i) 2
    have h3 : ∑ x, d.mass x * g i x * ((1 - lazyP (of d.P)) *ᵥ g i) x ≤ A i - A (i + 1) := by
      linarith [hAi i]
    have key : A i ≤ C₁ * ((θ ^ 2 + ε) * N ^ 2 + θ⁻¹ ^ 2 * (A i - A (i + 1))) := by
      have hAg : A i = ∑ x, d.mass x * g i x ^ 2 := by rw [hA]
      rw [hC₁, hε]
      refine hAg.le.trans (h1.trans ?_)
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left h2 (by positivity))
        (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))) (by positivity)
    have e : C₁ * ((θ ^ 2 + ε) + θ⁻¹ ^ 2 * (a i - a (i + 1))) =
        C₁ * ((θ ^ 2 + ε) * N ^ 2 + θ⁻¹ ^ 2 * (A i - A (i + 1))) / N ^ 2 := by
      rw [ha]; field_simp
    rw [e, ha]
    exact div_le_div_of_nonneg_right key hN2.le
  have hstart : a 0 ≤ 2 * ℓ ^ 2 := by
    have hℓ2 : ℓ ^ 2 = c⁻¹ := (inv_eq_of_mul_eq_one_right hcℓ).symm
    have hpt : ∀ x, |f x| ≤ 2 * ℓ ^ 2 * N := by
      intro x
      have h1 : d.mass x * |f x| ≤ N := by
        rw [hN]
        exact Finset.single_le_sum (f := fun y => d.mass y * |f y|)
          (fun y _ => mul_nonneg (hm y).le (abs_nonneg _)) (Finset.mem_univ x)
      have h2 : c / 2 * |f x| ≤ N :=
        (mul_le_mul_of_nonneg_right (hmass x).1 (abs_nonneg _)).trans h1
      have e : |f x| = 2 * ℓ ^ 2 * (c / 2 * |f x|) := by
        rw [hℓ2]; field_simp
      calc |f x| = 2 * ℓ ^ 2 * (c / 2 * |f x|) := e
        _ ≤ 2 * ℓ ^ 2 * N := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hA0 : A 0 ≤ 2 * ℓ ^ 2 * N ^ 2 := by
      have e0 : A 0 = ∑ x, d.mass x * |f x| * |f x| := by
        rw [hA]
        simp only [hg0]
        exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc, ← sq, sq_abs]
      have e1 : ∑ x, d.mass x * |f x| * (2 * ℓ ^ 2 * N) = 2 * ℓ ^ 2 * N ^ 2 := by
        rw [← Finset.sum_mul, ← hN]; ring
      rw [e0, ← e1]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x)
        (mul_nonneg (hm x).le (abs_nonneg _))
    rw [ha]
    exact (div_le_iff₀ hN2).2 hA0
  have hseq := heat_seq C₁ ε (2 * ℓ ^ 2) hC1 (hε ▸ sq_nonneg _) a hmono hstep hstart j₁ hj₁
    (j - j₁)
  rw [show j₁ + (j - j₁) = j by omega] at hseq
  -- the final bound
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (j : ℝ) ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ℓ / l := ⟨_, rfl⟩
  have e1 : 4 * C₁ * ((j : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * C₁ * ℓ / l) =
      4 * C₁ * (t + 4 * C₁ * e) := by rw [ht, he]; ring
  rw [e1]
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.rpow_nonneg hj0.le _
  have ht2 : t ^ 2 = (j : ℝ)⁻¹ := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hj0.le]
    norm_num [Real.rpow_neg_one]
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hmax : max (4 * C₁ * ε) (8 * C₁ ^ 2 / (((j - j₁ : ℕ) : ℝ) + 2 * C₁)) ≤
      (4 * C₁ * (t + 4 * C₁ * e)) ^ 2 := by
    have h4 : 4 ≤ 4 * C₁ := by linarith
    have hCe : 0 ≤ 4 * C₁ * (4 * C₁ * e) := by positivity
    have hCt : 0 ≤ 4 * C₁ * t := by positivity
    have hsum : 4 * C₁ * (t + 4 * C₁ * e) = 4 * C₁ * t + 4 * C₁ * (4 * C₁ * e) := by ring
    refine max_le ?_ ?_
    · have h5 : 4 * C₁ * ε ≤ (4 * C₁ * (4 * C₁ * e)) ^ 2 := by
        have h6 : 4 * C₁ ≤ (4 * C₁) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        have e2 : (4 * C₁ * (4 * C₁ * e)) ^ 2 = (4 * C₁) ^ 4 * e ^ 2 := by ring
        rw [e2, hε, ← he]
        exact mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
      refine h5.trans (pow_le_pow_left₀ hCe ?_ 2)
      linarith
    · have hjj : ((j - j₁ : ℕ) : ℝ) = (j : ℝ) - j₁ := by
        rw [Nat.cast_sub (by omega)]
      have hj2 : (2 : ℝ) * j₁ ≤ j := by exact_mod_cast hj
      have hden : (j : ℝ) / 2 ≤ ((j - j₁ : ℕ) : ℝ) + 2 * C₁ := by rw [hjj]; linarith
      have h5 : 8 * C₁ ^ 2 / (((j - j₁ : ℕ) : ℝ) + 2 * C₁) ≤ (4 * C₁ * t) ^ 2 := by
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
          (le_of_eq ?_)
        rw [mul_pow, ht2]; field_simp; ring
      refine h5.trans (pow_le_pow_left₀ hCt ?_ 2)
      linarith
  have haj : a j * N ^ 2 = A j := by rw [ha]; field_simp
  rw [← haj]
  exact mul_le_mul_of_nonneg_right (hseq.trans hmax) hN2.le

/-! ### The data at the scale `h_s` -/

private theorem heat_len {h : ℝ} (hh : 0 < h) :
    0 < h ^ (-(1 / 2 : ℝ)) ∧ h * (h ^ (-(1 / 2 : ℝ))) ^ 2 = 1 := by
  refine ⟨Real.rpow_pos_of_pos hh _, ?_⟩
  have e : (h ^ (-(1 / 2 : ℝ))) ^ 2 = h⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
    norm_num [Real.rpow_neg_one]
  rw [e, mul_inv_cancel₀ hh.ne']

/-- For `u ≥ 1` and `𝓛̄_s/2 ≼ 𝓛`: `ℓ_s > 0`, `h_s ℓ_s² = 1` and the lower form of `𝓛`. -/
private theorem heat_data (c C : ℝ) (hc : 0 < c) (hC : 0 < C) : ∃ b : ℝ, 0 < b ∧
    ∀ (Ab B₀ u γ 𝔟 : ℝ), 1 ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m → ∀ (s : ℝ) (d : RespData L),
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ℓ := (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ))
    LoewnerLe ((1 / 2 : ℝ) • refL d0.Lap c₀ s) d.Lap → 0 ≤ s →
    0 < ℓ ∧ c₀ * Real.exp (-s) * ℓ ^ 2 = 1 ∧ ∀ f : Site L → ℝ,
      b * (c₀ * Real.exp (-s)) * (((L : ℝ) ^ 2)⁻¹ *
        ∑ k, min 1 (freqNorm L k ^ 2 / (c₀ * Real.exp (-s))) *
          ‖∑ x, (f x : ℂ) * phase L k x‖ ^ 2) ≤ f ⬝ᵥ (d.Lap *ᵥ f) := by
  obtain ⟨b, hb, hlow⟩ := edgeHeat_low c C hc hC
  refine ⟨b, hb, fun Ab B₀ u γ 𝔟 hu L _ E m hE s d => ?_⟩
  intro d0 c₀ ℓ hLoew hs
  have hu0 : 0 < u := by linarith
  have hc₀ : c₀ = symScale u γ m := (edgeRef_scale hc hu0 hE).1
  have hγ : 0 < γ := hE.base.1
  have hY : 0 < m.im := hc.trans_le hE.free.im_ge
  have hpos : 0 < c₀ * Real.exp (-s) := by
    rw [hc₀]; unfold symScale; positivity
  obtain ⟨hℓ, hcℓ⟩ := heat_len hpos
  refine ⟨hℓ, hcℓ, fun f => ?_⟩
  have h := hlow Ab B₀ u γ 𝔟 L E m hu hE s hs d.Lap hLoew f
  rwa [← hc₀] at h

/-- The Nash type inequality for `u ≥ 1`. -/
private theorem heat_nash_main (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ Ch : ℝ, 0 < Ch ∧ ∀ (Ab B₀ u γ 𝔟 : ℝ), 1 ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (s : ℝ) (d : RespData L),
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ℓ := (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ))
    (∀ x, c₀ * Real.exp (-s) / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c₀ * Real.exp (-s)) →
    LoewnerLe ((1 / 2 : ℝ) • refL d0.Lap c₀ s) d.Lap → 0 ≤ s →
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ f : Site L → ℝ,
      ∑ x, d.mass x * f x ^ 2 ≤ Ch * ((θ ^ 2 + (ℓ / L) ^ 2) * (∑ x, d.mass x * |f x|) ^ 2 +
        θ⁻¹ ^ 2 * ∑ x, d.mass x * f x * ((1 - lazyP (of d.P)) *ᵥ f) x) := by
  obtain ⟨b, hb, hdata⟩ := heat_data c C hc hC
  refine ⟨8 + 4 / b, by positivity, ?_⟩
  intro Ab B₀ u γ 𝔟 hu L _ E m hE s d d0 c₀ ℓ hmass hLoew hs θ hθ0 hθ1 f
  obtain ⟨hℓ, hcℓ, hL⟩ := hdata Ab B₀ u γ 𝔟 hu L E m hE s d hLoew hs
  have hmass' : ∀ x, c₀ * Real.exp (-s) / 2 ≤ d.mass x ∧
      d.mass x ≤ 2 * (c₀ * Real.exp (-s)) := fun x =>
    ⟨(hmass x).1, by rw [← mul_assoc]; exact (hmass x).2⟩
  exact heat_nash_core _ _ b θ d hℓ hcℓ hb hθ0 hθ1 hmass' hL f

/-- The bound of the lazy iterates for `u ≥ e`. -/
private theorem heat_heat_main (c C A : ℝ) (hc : 0 < c) (hC : 0 < C) (hA : 0 < A) :
    ∃ Ch C'' : ℝ, 0 < Ch ∧ 0 ≤ C'' ∧ ∀ (Ab B₀ u γ 𝔟 : ℝ), Real.exp 1 ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (s : ℝ) (d : RespData L),
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ℓ := (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ))
    (∀ x, c₀ * Real.exp (-s) / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c₀ * Real.exp (-s)) →
    (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) → (∀ a b, 0 ≤ d.P a b) →
    (∀ a, ∑ b, d.P a b = 1) → LoewnerLe ((1 / 2 : ℝ) • refL d0.Lap c₀ s) d.Lap → 0 ≤ s →
    ℓ ≤ u ^ A → ∀ j : ℕ, C'' * Real.log u ≤ j → ∀ f : Site L → ℝ,
      ∑ x, d.mass x * ((lazyP (of d.P) ^ j) *ᵥ f) x ^ 2 ≤
        (Ch * ((j : ℝ) ^ (-(1 / 2 : ℝ)) + Ch * ℓ / L)) ^ 2 * (∑ x, d.mass x * |f x|) ^ 2 := by
  obtain ⟨b, hb, hdata⟩ := heat_data c C hc hC
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 8 + 4 / b := ⟨_, rfl⟩
  have hC1 : 1 ≤ C₁ := by
    have : 0 ≤ 4 / b := by positivity
    linarith
  have hC0 : 0 < C₁ := by linarith
  refine ⟨4 * (8 + 4 / b), 8 * A * C₁ + 2, by positivity, by positivity, ?_⟩
  intro Ab B₀ u γ 𝔟 hu L _ E m hE s d d0 c₀ ℓ hmass hrev hP0 hrow hLoew hs hℓA j hj f
  have hu1 : 1 ≤ u := le_trans (Real.one_le_exp zero_le_one) hu
  have hu0 : 0 < u := by linarith
  have hΛ : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hu
  obtain ⟨hℓ, hcℓ, hL⟩ := hdata Ab B₀ u γ 𝔟 hu1 L E m hE s d hLoew hs
  have hmass' : ∀ x, c₀ * Real.exp (-s) / 2 ≤ d.mass x ∧
      d.mass x ≤ 2 * (c₀ * Real.exp (-s)) := fun x =>
    ⟨(hmass x).1, by rw [← mul_assoc]; exact (hmass x).2⟩
  -- the number of steps of the geometric phase
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = Real.log u := ⟨_, rfl⟩
  rw [← hΛdef] at hΛ hj
  have hx0 : 0 ≤ 4 * A * C₁ * Λ := by
    have : 0 ≤ Λ := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℕ, j₁ = ⌈4 * A * C₁ * Λ⌉₊ := ⟨_, rfl⟩
  have hj₁lt : (j₁ : ℝ) < 4 * A * C₁ * Λ + 1 := by rw [hj₁]; exact Nat.ceil_lt_add_one hx0
  have hj₁ge : 4 * A * C₁ * Λ ≤ j₁ := by rw [hj₁]; exact Nat.le_ceil _
  have hAC : 0 ≤ 8 * A * C₁ := by positivity
  have h2j : 2 * j₁ ≤ j := by
    have : (2 * j₁ : ℝ) < j + 0 := by
      have h1 : 8 * A * C₁ * Λ + 2 ≤ (8 * A * C₁ + 2) * Λ := by
        linear_combination 2 * hΛ
      linarith
    rw [add_zero] at this
    exact_mod_cast this.le
  have h1j : 1 ≤ j := by
    have : (1 : ℝ) ≤ j := by
      have h1 : 1 ≤ (8 * A * C₁ + 2) * Λ := by
        have := mul_le_mul (show (1 : ℝ) ≤ 8 * A * C₁ + 2 by linarith) hΛ zero_le_one
          (by linarith)
        linarith
      linarith
    exact_mod_cast this
  have hρ : 1 - 1 / (2 * C₁) ≤ Real.exp (-(1 / (2 * C₁))) := by
    have := Real.add_one_le_exp (-(1 / (2 * C₁))); linarith
  have hρ0 : 0 ≤ 1 - 1 / (2 * C₁) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hpow : (1 - 1 / (2 * C₁)) ^ j₁ ≤ Real.exp (-(2 * A * Λ)) := by
    refine (pow_le_pow_left₀ hρ0 hρ _).trans ?_
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have h1 : 2 * A * Λ ≤ j₁ / (2 * C₁) := by
      rw [le_div_iff₀ (by linarith)]; linear_combination hj₁ge
    have e : (j₁ : ℝ) * (-(1 / (2 * C₁))) = -(j₁ / (2 * C₁)) := by ring
    rw [e]; linarith
  have hℓ2 : ℓ ^ 2 ≤ Real.exp (2 * A * Λ) := by
    have h1 : ℓ ^ 2 ≤ (u ^ A) ^ 2 := pow_le_pow_left₀ hℓ.le hℓA 2
    have h2 : (u ^ A) ^ 2 = Real.exp (2 * A * Λ) := by
      rw [Real.rpow_def_of_pos hu0, ← Real.exp_natCast_mul, hΛdef]; push_cast; ring_nf
    rw [← h2]; exact h1
  have hstart : 2 * ℓ ^ 2 * (1 - 1 / (2 * (8 + 4 / b))) ^ j₁ ≤ 4 * (8 + 4 / b) := by
    rw [← hC₁]
    have e : Real.exp (2 * A * Λ) * Real.exp (-(2 * A * Λ)) = 1 := by
      rw [← Real.exp_add]; simp
    calc 2 * ℓ ^ 2 * (1 - 1 / (2 * C₁)) ^ j₁ ≤
          2 * Real.exp (2 * A * Λ) * Real.exp (-(2 * A * Λ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hℓ2 (by norm_num)) hpow (pow_nonneg hρ0 _)
            (by positivity)
      _ = 2 := by rw [mul_assoc, e, mul_one]
      _ ≤ 4 * C₁ := by linarith
  exact heat_iter _ _ b d hℓ hcℓ hb hmass' hrev hP0 hrow hL j₁ hstart j h2j h1j f

/-! ### The heat bounds (§17.4) -/

/-- The reference length of §17.4 for `0 ≤ s ≤ log u`: `ℓ_s = (h₀e^{−s})^{−1/2} ≤ L u^{−30}`. -/
theorem edgeHeat_scale (c C Ab B₀ : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m → ∀ s : ℝ, 0 ≤ s → s ≤ Real.log u →
      (symScale u γ m * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) ≤ (L : ℝ) * u ^ (-(30 : ℝ)) := by
  refine ⟨max 1 (c⁻¹ ^ 3), fun u γ 𝔟 hu L _ E m h s _ hsu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hcu : c⁻¹ ^ 3 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨hγ, -, -, -, -, -, hl63, -, -⟩ := h.base
  have hY0 : 0 < m.im := hc.trans_le h.free.im_ge
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hes : u⁻¹ ≤ Real.exp (-s) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) ((Real.le_log_iff_exp_le hu0).1 hsu)
  have hx : 0 < symScale u γ m * Real.exp (-s) := by unfold symScale; positivity
  have h1 : u ^ 60 ≤ symScale u γ m * Real.exp (-s) * (L : ℝ) ^ 2 := by
    have hc3 : 1 ≤ c ^ 3 * u := by
      have := mul_le_mul_of_nonneg_left hcu (pow_pos hc 3).le
      rwa [← mul_pow, mul_inv_cancel₀ hc.ne', one_pow] at this
    have hY3 : c ^ 3 ≤ m.im ^ 3 := pow_le_pow_left₀ hc.le h.free.im_ge 3
    calc u ^ 60 = u ^ 60 * 1 := (mul_one _).symm
      _ ≤ u ^ 60 * (c ^ 3 * u) := mul_le_mul_of_nonneg_left hc3 (by positivity)
      _ = c ^ 3 / u * u⁻¹ * u ^ 63 := by field_simp
      _ ≤ m.im ^ 3 / u * Real.exp (-s) * (γ * (L : ℝ) ^ 2) := by gcongr
      _ = symScale u γ m * Real.exp (-s) * (L : ℝ) ^ 2 := by unfold symScale; ring
  obtain ⟨-, hℓ2⟩ := heat_len hx
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have e : ((L : ℝ) * u ^ (-(30 : ℝ))) ^ 2 = (L : ℝ) ^ 2 / u ^ 60 := by
    rw [Real.rpow_neg hu0.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [e, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans (le_of_eq ?_)
  linear_combination (L : ℝ) ^ 2 * hℓ2

/-- The Nash type inequality of §17.4: with `𝖯 = (I + 𝒫)/2` and `0 < θ ≤ 1`,
`‖f‖² ≤ C_h((θ² + (ℓ_s/L)²)‖f‖₁² + θ^{−2}⟨f, (I − 𝖯)f⟩)` in the masses. -/
theorem edgeHeat_nash (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ Ch u₁ : ℝ, 0 < Ch ∧ ∀ (Ab B₀ u γ 𝔟 : ℝ), u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (s : ℝ) (d : RespData L),
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ℓ := (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ))
    (∀ x, c₀ * Real.exp (-s) / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c₀ * Real.exp (-s)) →
    (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) → (∀ a b, 0 ≤ d.P a b) →
    (∀ a, ∑ b, d.P a b = 1) → LoewnerLe ((1 / 2 : ℝ) • refL d0.Lap c₀ s) d.Lap → 0 ≤ s → ℓ ≤ L →
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ f : Site L → ℝ,
      ∑ x, d.mass x * f x ^ 2 ≤ Ch * ((θ ^ 2 + (ℓ / L) ^ 2) * (∑ x, d.mass x * |f x|) ^ 2 +
        θ⁻¹ ^ 2 * ∑ x, d.mass x * f x * ((1 - lazyP (of d.P)) *ᵥ f) x) := by
  obtain ⟨Ch, hCh, h⟩ := heat_nash_main c C hc hC
  refine ⟨Ch, 1, hCh, fun Ab B₀ u γ 𝔟 hu L _ E m hE s d => ?_⟩
  intro d0 c₀ ℓ hmass _ _ _ hLoew hs _
  exact h Ab B₀ u γ 𝔟 hu L E m hE s d hmass hLoew hs

/-- The lazy iterates of §17.4: `‖𝖯^j‖_{L¹(c)→L²(c)} ≤ C_h(j^{−1/2} + C_hℓ_s/L)` for
`j ≥ C'' log u`. -/
theorem edgeHeat_heat (c C A : ℝ) (hc : 0 < c) (hC : 0 < C) (hA : 0 < A) :
    ∃ Ch C'' u₁ : ℝ, 0 < Ch ∧ 0 ≤ C'' ∧ ∀ (Ab B₀ u γ 𝔟 : ℝ), u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (s : ℝ) (d : RespData L),
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ℓ := (c₀ * Real.exp (-s)) ^ (-(1 / 2 : ℝ))
    (∀ x, c₀ * Real.exp (-s) / 2 ≤ d.mass x ∧ d.mass x ≤ 2 * c₀ * Real.exp (-s)) →
    (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) → (∀ a b, 0 ≤ d.P a b) →
    (∀ a, ∑ b, d.P a b = 1) → LoewnerLe ((1 / 2 : ℝ) • refL d0.Lap c₀ s) d.Lap → 0 ≤ s → ℓ ≤ L →
    ℓ ≤ u ^ A → ∀ j : ℕ, C'' * Real.log u ≤ j → ∀ f : Site L → ℝ,
      ∑ x, d.mass x * ((lazyP (of d.P) ^ j) *ᵥ f) x ^ 2 ≤
        (Ch * ((j : ℝ) ^ (-(1 / 2 : ℝ)) + Ch * ℓ / L)) ^ 2 * (∑ x, d.mass x * |f x|) ^ 2 := by
  obtain ⟨Ch, C'', hCh, hC'', h⟩ := heat_heat_main c C A hc hC hA
  refine ⟨Ch, C'', Real.exp 1, hCh, hC'', fun Ab B₀ u γ 𝔟 hu L _ E m hE s d => ?_⟩
  intro d0 c₀ ℓ hmass hrev hP0 hrow hLoew hs _ hℓA
  exact h Ab B₀ u γ 𝔟 hu L E m hE s d hmass hrev hP0 hrow hLoew hs hℓA

end AndersonEdge
