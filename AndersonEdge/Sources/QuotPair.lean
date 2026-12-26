module

public import AndersonEdge.Sources.Quot
public import AndersonEdge.Sources.RateA

/-!
# The pairings in the current metric and the ceilings

§16.3 [sub:sources-3]: the variables `A_j/√(B_s(g)B_s(f))` on pairs of coefficients, and one choice
of all ceilings, the low ones from the low data only.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### The generator of a quotient by two square roots -/

/-- The noise and the generator of `Y = X/(√B₁√B₂)` where `X`, `B₁`, `B₂` are `C²` and
`B₁, B₂ > 0`, in terms of the relative noises of `B₁` and `B₂`. -/
private theorem quotPair_ratio {γ : ℝ} (hγ : 0 < γ) (X B1 B2 : (Site l → ℝ) × ℝ → ℝ)
    (p : (Site l → ℝ) × ℝ) (hX : ContDiffAt ℝ 2 X p) (h1 : ContDiffAt ℝ 2 B1 p)
    (h2 : ContDiffAt ℝ 2 B2 p) (hp1 : 0 < B1 p) (hp2 : 0 < B2 p) {b Y : ℝ}
    (hb : b = Real.sqrt (B1 p) * Real.sqrt (B2 p)) (hY : Y = X p / b) {x u v : Site l → ℂ}
    (hx : ∀ i, x i = noiseCoef γ (fun p' => ((X p' : ℝ) : ℂ)) p i / (b : ℂ))
    (hu : ∀ i, u i = noiseCoef γ (fun p' => ((B1 p' : ℝ) : ℂ)) p i / (B1 p : ℂ))
    (hv : ∀ i, v i = noiseCoef γ (fun p' => ((B2 p' : ℝ) : ℂ)) p i / (B2 p : ℂ)) :
    (∀ i, noiseCoef γ (fun p' =>
        ((X p' / (Real.sqrt (B1 p') * Real.sqrt (B2 p')) : ℝ) : ℂ)) p i =
      x i - ((Y / 2 : ℝ) : ℂ) * u i - ((Y / 2 : ℝ) : ℂ) * v i) ∧
    gen γ (fun p' => ((X p' / (Real.sqrt (B1 p') * Real.sqrt (B2 p')) : ℝ) : ℂ)) p =
      gen γ (fun p' => ((X p' : ℝ) : ℂ)) p / (b : ℂ) -
        ((Y / 2 : ℝ) : ℂ) * (gen γ (fun p' => ((B1 p' : ℝ) : ℂ)) p / (B1 p : ℂ)) -
        ((Y / 2 : ℝ) : ℂ) * (gen γ (fun p' => ((B2 p' : ℝ) : ℂ)) p / (B2 p : ℂ)) +
        ((3 / 8 * Y : ℝ) : ℂ) * (∑ i, u i * u i) + ((3 / 8 * Y : ℝ) : ℂ) * (∑ i, v i * v i) +
        ((Y / 4 : ℝ) : ℂ) * (∑ i, u i * v i) - (1 / 2 : ℂ) * (∑ i, x i * u i) -
        (1 / 2 : ℂ) * ∑ i, x i * v i := by
  have hfun : (fun p' => ((X p' / (Real.sqrt (B1 p') * Real.sqrt (B2 p')) : ℝ) : ℂ)) =
      fun p' => ((X p' / B1 p' ^ (1 / 2 : ℝ) / B2 p' ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    funext p'
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, div_div]
  have hr1 : 0 < Real.sqrt (B1 p) := Real.sqrt_pos.2 hp1
  have hr2 : 0 < Real.sqrt (B2 p) := Real.sqrt_pos.2 hp2
  have hW : ContDiffAt ℝ 2 (fun p' => X p' / B1 p' ^ (1 / 2 : ℝ)) p :=
    hX.div (h1.rpow_const_of_ne hp1.ne') (Real.rpow_pos_of_pos hp1 _).ne'
  obtain ⟨n1, g1⟩ := srcDiv_ratio hγ X B1 (1 / 2) p hX h1 hp1
  obtain ⟨n2, g2⟩ := srcDiv_ratio hγ _ B2 (1 / 2) p hW h2 hp2
  have pw : ∀ {t : ℝ}, 0 < t → t ^ (1 / 2 : ℝ) = Real.sqrt t ∧
      t ^ (1 / 2 + 1 : ℝ) = Real.sqrt t * t ∧ t ^ (1 / 2 + 2 : ℝ) = Real.sqrt t * t ^ 2 := by
    intro t ht
    refine ⟨(Real.sqrt_eq_rpow t).symm, ?_, ?_⟩
    · rw [Real.rpow_add_one ht.ne', Real.sqrt_eq_rpow]
    · rw [Real.rpow_add ht, Real.rpow_two, Real.sqrt_eq_rpow]
  obtain ⟨e1, e2, e3⟩ := pw hp1
  obtain ⟨e4, e5, e6⟩ := pw hp2
  rw [e1, e2] at n1
  rw [e1, e2, e3] at g1
  rw [e4, e5, e1] at n2
  rw [e4, e5, e6, e1] at g2
  have c1 : ((Real.sqrt (B1 p) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr1.ne'
  have c2 : ((Real.sqrt (B2 p) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr2.ne'
  have d1 : ((B1 p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp1.ne'
  have d2 : ((B2 p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp2.ne'
  have ex : ∀ i, noiseCoef γ (fun p' => ((X p' : ℝ) : ℂ)) p i =
      ((Real.sqrt (B1 p) : ℝ) : ℂ) * ((Real.sqrt (B2 p) : ℝ) : ℂ) * x i := fun i => by
    rw [hx, hb]
    push_cast
    field_simp
  have eu : ∀ i, noiseCoef γ (fun p' => ((B1 p' : ℝ) : ℂ)) p i = (B1 p : ℂ) * u i := fun i => by
    rw [hu]
    field_simp
  have ev : ∀ i, noiseCoef γ (fun p' => ((B2 p' : ℝ) : ℂ)) p i = (B2 p : ℂ) * v i := fun i => by
    rw [hv]
    field_simp
  rw [hfun]
  subst hb hY
  refine ⟨fun i => ?_, ?_⟩
  · rw [n2, n1, ex, eu, ev]
    push_cast
    field_simp
  · rw [g2, g1]
    simp only [n1, ex, eu, ev]
    have s1 : ∑ i, ((B1 p : ℂ) * u i) ^ 2 = (B1 p : ℂ) ^ 2 * ∑ i, u i * u i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have s2 : ∑ i, ((B2 p : ℂ) * v i) ^ 2 = (B2 p : ℂ) ^ 2 * ∑ i, v i * v i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have s3 : ∑ i, ((Real.sqrt (B1 p) : ℝ) : ℂ) * ((Real.sqrt (B2 p) : ℝ) : ℂ) * x i *
        ((B1 p : ℂ) * u i) = ((Real.sqrt (B1 p) : ℝ) : ℂ) * ((Real.sqrt (B2 p) : ℝ) : ℂ) *
          (B1 p : ℂ) * ∑ i, x i * u i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have s4 : ∑ i, (((Real.sqrt (B1 p) : ℝ) : ℂ) * ((Real.sqrt (B2 p) : ℝ) : ℂ) * x i /
          ((Real.sqrt (B1 p) : ℝ) : ℂ) -
        ((1 / 2 * X p / (Real.sqrt (B1 p) * B1 p) : ℝ) : ℂ) * ((B1 p : ℂ) * u i)) *
          ((B2 p : ℂ) * v i) =
        ((Real.sqrt (B2 p) : ℝ) : ℂ) * (B2 p : ℂ) * (∑ i, x i * v i) -
          ((1 / 2 * X p / Real.sqrt (B1 p) : ℝ) : ℂ) * (B2 p : ℂ) * ∑ i, u i * v i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      field_simp
    rw [s1, s2, s3, s4]
    push_cast
    field_simp
    ring

/-- `|Re ∑ z_iw_i| ≤ T` when `∑|z_i|²` and `∑|w_i|²` are at most `T`. -/
private theorem quotPair_cross {ι : Type*} [Fintype ι] (z w : ι → ℂ) {S T : ℝ}
    (hz : ∑ i, ‖z i‖ ^ 2 ≤ S) (hw : ∑ i, ‖w i‖ ^ 2 ≤ T) :
    |(∑ i, z i * w i).re| ≤ (S + T) / 2 := by
  have h : ‖∑ i, z i * w i‖ ≤ ∑ i, (‖z i‖ ^ 2 + ‖w i‖ ^ 2) / 2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    nlinarith [sq_nonneg (‖z i‖ - ‖w i‖)]
  refine ((Complex.abs_re_le_norm _).trans h).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith

/-- The drift and the bracket of `Y = X/(√B₁√B₂)` at a point where `|Y| ≤ H`,
`|drift X + JX| ≤ C√γ√B₁√B₂`, the drift of `B_i` is `−q_iB_i/100` up to `C_R√γB_i`, and the brackets
of `X`, `B_i` are at most `CγB₁B₂`, `C_RγB_i²`, §16.3 [sub:sources-3]. -/
private theorem quotPair_drift {γ J C CR H q1 q2 : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hC : 0 ≤ C)
    (hCR : 0 ≤ CR) (X B1 B2 : (Site l → ℝ) × ℝ → ℝ)
    (p : (Site l → ℝ) × ℝ) (hX : ContDiffAt ℝ 2 X p) (h1 : ContDiffAt ℝ 2 B1 p)
    (h2 : ContDiffAt ℝ 2 B2 p) (hp1 : 0 < B1 p) (hp2 : 0 < B2 p)
    (hY : |X p / (Real.sqrt (B1 p) * Real.sqrt (B2 p))| ≤ H)
    (gX : |(gen γ (fun p' => ((X p' : ℝ) : ℂ)) p).re + J * X p| ≤
      C * Real.sqrt γ * (Real.sqrt (B1 p) * Real.sqrt (B2 p)))
    (nX : ∑ i, ‖noiseCoef γ (fun p' => ((X p' : ℝ) : ℂ)) p i‖ ^ 2 ≤ C * γ * (B1 p * B2 p))
    (g1 : |(gen γ (fun p' => ((B1 p' : ℝ) : ℂ)) p).re + q1 * B1 p / 100| ≤
      CR * Real.sqrt γ * B1 p)
    (n1 : ∑ i, ‖noiseCoef γ (fun p' => ((B1 p' : ℝ) : ℂ)) p i‖ ^ 2 ≤ CR * γ * B1 p ^ 2)
    (g2 : |(gen γ (fun p' => ((B2 p' : ℝ) : ℂ)) p).re + q2 * B2 p / 100| ≤
      CR * Real.sqrt γ * B2 p)
    (n2 : ∑ i, ‖noiseCoef γ (fun p' => ((B2 p' : ℝ) : ℂ)) p i‖ ^ 2 ≤ CR * γ * B2 p ^ 2) :
    |(gen γ (fun p' => ((X p' / (Real.sqrt (B1 p') * Real.sqrt (B2 p')) : ℝ) : ℂ)) p).re +
        (J - q1 / 200 - q2 / 200) * (X p / (Real.sqrt (B1 p) * Real.sqrt (B2 p)))| ≤
      (2 * C + 2 * H * CR + CR) * Real.sqrt γ ∧
    ∑ i, ‖noiseCoef γ (fun p' =>
        ((X p' / (Real.sqrt (B1 p') * Real.sqrt (B2 p')) : ℝ) : ℂ)) p i‖ ^ 2 ≤
      (3 * C + 3 / 2 * H ^ 2 * CR) * γ := by
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt (B1 p) * Real.sqrt (B2 p) := ⟨_, rfl⟩
  have hb0 : 0 < b := hb ▸ mul_pos (Real.sqrt_pos.2 hp1) (Real.sqrt_pos.2 hp2)
  have hb2 : b ^ 2 = B1 p * B2 p := by
    rw [hb, mul_pow, Real.sq_sqrt hp1.le, Real.sq_sqrt hp2.le]
  obtain ⟨Y, hYe⟩ : ∃ Y, Y = X p / b := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Site l → ℂ, ∀ i,
      x i = noiseCoef γ (fun p' => ((X p' : ℝ) : ℂ)) p i / (b : ℂ) := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Site l → ℂ, ∀ i,
      u i = noiseCoef γ (fun p' => ((B1 p' : ℝ) : ℂ)) p i / (B1 p : ℂ) := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℂ, ∀ i,
      v i = noiseCoef γ (fun p' => ((B2 p' : ℝ) : ℂ)) p i / (B2 p : ℂ) := ⟨_, fun _ => rfl⟩
  obtain ⟨en, eg⟩ := quotPair_ratio hγ X B1 B2 p hX h1 h2 hp1 hp2 hb hYe hx hu hv
  rw [← hb, ← hYe] at hY ⊢
  rw [← hb] at gX
  have hsum : ∀ {z n : Site l → ℂ} {t T : ℝ}, 0 < t → (∀ i, z i = n i / (t : ℂ)) →
      ∑ i, ‖n i‖ ^ 2 ≤ T * t ^ 2 → ∑ i, ‖z i‖ ^ 2 ≤ T := by
    intro z n t T ht hz hn
    have e : ∀ i, ‖z i‖ ^ 2 = ‖n i‖ ^ 2 / t ^ 2 := fun i => by
      rw [hz, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_div, div_le_iff₀ (by positivity)]
    exact hn
  have sx : ∑ i, ‖x i‖ ^ 2 ≤ C * γ := hsum hb0 hx (by rw [hb2]; exact nX)
  have su : ∑ i, ‖u i‖ ^ 2 ≤ CR * γ := hsum hp1 hu n1
  have sv : ∑ i, ‖v i‖ ^ 2 ≤ CR * γ := hsum hp2 hv n2
  have hH : 0 ≤ H := (abs_nonneg _).trans hY
  have hγr : γ ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le (by nlinarith)
  constructor
  · have r1 : |(gen γ (fun p' => ((X p' : ℝ) : ℂ)) p).re / b + J * Y| ≤ C * Real.sqrt γ := by
      rw [show (gen γ (fun p' => ((X p' : ℝ) : ℂ)) p).re / b + J * Y =
        ((gen γ (fun p' => ((X p' : ℝ) : ℂ)) p).re + J * X p) / b by rw [hYe]; ring,
        abs_div, abs_of_pos hb0, div_le_iff₀ hb0]
      exact gX
    have rB : ∀ {g B q : ℝ}, 0 < B → |g + q * B / 100| ≤ CR * Real.sqrt γ * B →
        |Y / 2 * (g / B) + Y * (q / 200)| ≤ H * CR * Real.sqrt γ / 2 := by
      intro g B q hB hg
      rw [show Y / 2 * (g / B) + Y * (q / 200) = Y * ((g + q * B / 100) / B) / 2 by
        field_simp; ring, abs_div, abs_mul, abs_div, abs_of_pos hB, abs_two]
      have h3 : |g + q * B / 100| / B ≤ CR * Real.sqrt γ := (div_le_iff₀ hB).2 hg
      have := mul_le_mul hY h3 (by positivity) hH
      linarith
    have r2 := rB hp1 g1
    have r3 := rB hp2 g2
    have rm : ∀ {t T : ℝ}, |t| ≤ T → |Y * t| ≤ H * T := fun ht => by
      rw [abs_mul]
      exact mul_le_mul hY ht (abs_nonneg _) hH
    have t1 := rm (quotPair_cross u u su su)
    have t2 := rm (quotPair_cross v v sv sv)
    have t3 := rm (quotPair_cross u v su sv)
    have t4 := quotPair_cross x u sx su
    have t5 := quotPair_cross x v sx sv
    have w1 : C * γ ≤ C * Real.sqrt γ := mul_le_mul_of_nonneg_left hγr hC
    have w2 : CR * γ ≤ CR * Real.sqrt γ := mul_le_mul_of_nonneg_left hγr hCR
    have w3 : H * (CR * γ) ≤ H * (CR * Real.sqrt γ) := mul_le_mul_of_nonneg_left w2 hH
    have hre : (gen γ (fun p' =>
        ((X p' / (Real.sqrt (B1 p') * Real.sqrt (B2 p')) : ℝ) : ℂ)) p).re =
        (gen γ (fun p' => ((X p' : ℝ) : ℂ)) p).re / b -
          Y / 2 * ((gen γ (fun p' => ((B1 p' : ℝ) : ℂ)) p).re / B1 p) -
          Y / 2 * ((gen γ (fun p' => ((B2 p' : ℝ) : ℂ)) p).re / B2 p) +
          3 / 8 * Y * (∑ i, u i * u i).re + 3 / 8 * Y * (∑ i, v i * v i).re +
          Y / 4 * (∑ i, u i * v i).re - 1 / 2 * (∑ i, x i * u i).re -
          1 / 2 * (∑ i, x i * v i).re := by
      rw [eg, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
      simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.div_ofReal_re]
    rw [hre]
    rw [abs_le] at r1 r2 r3 t1 t2 t3 t4 t5 ⊢
    constructor <;> linarith [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, t1.1, t1.2, t2.1, t2.2, t3.1,
      t3.2, t4.1, t4.2, t5.1, t5.2]
  · have hY2 : Y ^ 2 ≤ H ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hY).1]) (abs_le.1 hY).2
    have hi : ∀ i, ‖x i - ((Y / 2 : ℝ) : ℂ) * u i - ((Y / 2 : ℝ) : ℂ) * v i‖ ^ 2 ≤
        3 * ‖x i‖ ^ 2 + 3 / 4 * H ^ 2 * ‖u i‖ ^ 2 + 3 / 4 * H ^ 2 * ‖v i‖ ^ 2 := by
      intro i
      have h3 : ‖x i - ((Y / 2 : ℝ) : ℂ) * u i - ((Y / 2 : ℝ) : ℂ) * v i‖ ≤
          ‖x i‖ + |Y / 2| * ‖u i‖ + |Y / 2| * ‖v i‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_) <;>
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, le_refl]
      refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
      have h4 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c => by
        nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
      refine (h4 _ _ _).trans ?_
      rw [mul_pow, mul_pow, sq_abs, div_pow]
      have h5 := mul_le_mul_of_nonneg_right hY2 (sq_nonneg ‖u i‖)
      have h6 := mul_le_mul_of_nonneg_right hY2 (sq_nonneg ‖v i‖)
      linarith
    simp only [en]
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have h7 : 0 ≤ 3 / 4 * H ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left su h7
    have := mul_le_mul_of_nonneg_left sv h7
    linarith

/-! ### The metric and the pairing along the states -/

/-- `𝔪 = 1/γ` at every state. -/
private theorem quotPair_m (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) : (stateData' H0 E γ p).m = 1 / γ := by
  simp only [stateData']

/-- The outputs of order zero and the form of `ξ` are those of the generator at `√γ ξ`, (15.4)
[eq:dictionary]. -/
private theorem quotPair_units (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (φ : Site l → ℝ) (ξ : Site l → ℂ) (p : (Site l → ℝ) × ℝ) :
    (∀ rev, sqSum (zj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) φ) 0 rev
        (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ)) = outN (stateData' H0 E γ p) φ 0 rev ξ) ∧
      srcR (stateData' H0 E γ p) (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) =
        (star ξ ⬝ᵥ ((stateData' H0 E γ p).G *ᵥ ξ)).im := by
  have hm : 0 < (stateData' H0 E γ p).m := by
    rw [quotPair_m]
    exact one_div_pos.2 hγ
  have h := fun rev => srcOut_dictionary (stateData' H0 E γ p) hm φ 0 rev ξ ξ
  simp only [quotPair_m] at h
  refine ⟨fun rev => ?_, (h false).2.2⟩
  rw [(h rev).1]
  simp only [sqSum, outN, l2sq]

/-- Ward's identity `N₀ = Im⟨ξ, Gξ⟩ ≥ 0` at a state of the root domain, both orientations. -/
private theorem quotPair_ward {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (φ : Site l → ℝ)
    (rev : Bool) (ξ : Site l → ℂ) :
    outN (stateData' H0 E γ p) φ 0 rev ξ =
        srcR (stateData' H0 E γ p) (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) ∧
      0 ≤ (star ξ ⬝ᵥ ((stateData' H0 E γ p).G *ᵥ ξ)).im := by
  obtain ⟨Z', s'⟩ := p
  have hw := srcR_ward hH hγ hp (lipW (stateData' H0 E γ (Z', s')) φ) φ rev
    (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) 0 le_rfl
  rw [(quotPair_units H0 E hγ φ ξ (Z', s')).1] at hw
  exact ⟨hw.1, (quotPair_units H0 E hγ φ ξ (Z', s')).2 ▸ hw.2.1⟩

/-- `∑|v|² > 0` for `v ≠ 0`. -/
private theorem quotPair_sum_pos {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    0 < ∑ i, ‖v i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

/-- For `Df ≠ 0` the form `B_s` of the coefficients is at all states the form of the site vector
`√γ Df` with a regularizer of the same rate: the ratio `|f|²/‖√γ Df‖₂²` does not depend on the
state. -/
private theorem quotPair_form (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ) {K₀ : ℝ} (r : ℝ) (hK : 0 < K₀) {f : Fin n → ℂ}
    (hf : f ≠ 0) (hD : D *ᵥ f ≠ 0) : ∃ Cκ : ℝ, ∀ p : (Site l → ℝ) × ℝ,
      srcB (stateData' H0 E γ p) (kappaReg Cκ 0 p.2)
        (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f)) =
          mapForm (stateData' H0 E γ p) (srcKap K₀ r p.2) D f := by
  have hc : (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (one_div_pos.2 hγ)).ne')
  have hS := quotPair_sum_pos (smul_ne_zero hc hD)
  have hq := quotPair_sum_pos hf
  obtain ⟨S, hSe⟩ : ∃ S, S = ∑ a, ‖(((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f)) a‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hqe⟩ : ∃ q, q = ∑ i, ‖f i‖ ^ 2 := ⟨_, rfl⟩
  rw [← hSe] at hS
  rw [← hqe] at hq
  refine ⟨Real.log (K₀ * Real.exp (r / 100) * q / S), fun p => ?_⟩
  unfold srcB mapForm kappaReg srcKap
  rw [(quotPair_units H0 E hγ 0 (D *ᵥ f) p).2, ← hSe, ← hqe, add_zero, mul_one,
    Real.exp_log (by positivity), show -(p.2 - r) / 100 = r / 100 + -(p.2 - 0) / 100 by ring,
    Real.exp_add]
  field_simp

/-- The generator and the bracket rate of a functional depend only on its values at the states near
`(Z, s)`. -/
private theorem quotPair_congr {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    {Φ Ψ : RespData l → ℝ}
    (h : ∀ᶠ p in nhds (Z, s), Φ (stateData' H0 E γ p) = Ψ (stateData' H0 E γ p)) :
    genAt H0 E γ Φ Z s = genAt H0 E γ Ψ Z s ∧
      bracketAt H0 E γ Φ Z s = bracketAt H0 E γ Ψ Z s := by
  have hZ : fOf H0 E γ Φ s =ᶠ[nhds Z] fOf H0 E γ Ψ s :=
    ((continuous_id.prodMk continuous_const).tendsto' Z (Z, s) rfl).eventually h
  have hs : (fun t => fOf H0 E γ Φ t Z) =ᶠ[nhds s] fun t => fOf H0 E γ Ψ t Z :=
    ((continuous_const.prodMk continuous_id).tendsto' s (Z, s) rfl).eventually h
  constructor
  · simp only [genAt, laplacianAt, hs.deriv_eq, (hZ.iteratedFDeriv ℝ 2).eq_of_nhds]
  · simp only [bracketAt, hZ.fderiv_eq]

/-- The form `B_s(f)` along the states for `Df ≠ 0`: it is `C²`, its drift is that of `N₀` less
`κ_s|f|²/100`, and its bracket is that of `N₀`. -/
private theorem quotPair_metric {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (φ : Site l → ℝ) (rev : Bool)
    {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ) {K₀ : ℝ} (r : ℝ) (hK : 0 < K₀) {f : Fin n → ℂ}
    (hf : f ≠ 0) (hD : D *ᵥ f ≠ 0) :
    ContDiffAt ℝ 2 (fun p => mapForm (stateData' H0 E γ p) (srcKap K₀ r p.2) D f) (Z, s) ∧
    (gen γ (fun p => ((mapForm (stateData' H0 E γ p) (srcKap K₀ r p.2) D f : ℝ) : ℂ)) (Z, s)).re =
      genAt H0 E γ (fun d => outN d φ 0 rev (D *ᵥ f)) Z s -
        srcKap K₀ r s * (∑ i, ‖f i‖ ^ 2) / 100 ∧
    ∑ i, ‖noiseCoef γ (fun p =>
        ((mapForm (stateData' H0 E γ p) (srcKap K₀ r p.2) D f : ℝ) : ℂ)) (Z, s) i‖ ^ 2 =
      bracketAt H0 E γ (fun d => outN d φ 0 rev (D *ᵥ f)) Z s := by
  obtain ⟨Cκ, hCκ⟩ := quotPair_form H0 E hγ D r hK hf hD
  obtain ⟨v, hv⟩ : ∃ v, v = ((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • (D *ᵥ f) := ⟨_, rfl⟩
  have hRc : ContDiffAt ℝ 2 (fun p => srcR (stateData' H0 E γ p) v) (Z, s) :=
    Complex.imCLM.contDiff.contDiffAt.comp (Z, s) (ContDiffAt.sum fun x _ =>
      contDiffAt_const.mul (sgen_gEnt_smooth hH hγ hp 0 0 false v x))
  have hkc : ContDiffAt ℝ 2 (fun p : (Site l → ℝ) × ℝ =>
      kappaReg Cκ 0 p.2 * ∑ a, ‖v a‖ ^ 2) (Z, s) := by
    unfold kappaReg
    fun_prop
  have hev : ∀ᶠ p in nhds (Z, s), srcR (stateData' H0 E γ p) v =
      outN (stateData' H0 E γ p) φ 0 rev (D *ᵥ f) :=
    Filter.mem_of_superset (((rootField_smooth' (l := l) E γ hγ).1 H0 hH).1.mem_nhds hp)
      fun p hp' => hv ▸ (quotPair_ward hH hγ hp' φ rev (D *ᵥ f)).1.symm
  obtain ⟨eg, eb⟩ := quotPair_congr (Φ := fun d => srcR d v)
    (Ψ := fun d => outN d φ 0 rev (D *ᵥ f)) hev
  have reg := srcDiv_reg H0 E γ Cκ 0 v (Z, s) hRc
  have hκ : kappaReg Cκ 0 s * (∑ a, ‖v a‖ ^ 2) = srcKap K₀ r s * ∑ i, ‖f i‖ ^ 2 := by
    have h1 := hCκ (Z, s)
    rw [← hv] at h1
    unfold srcB mapForm at h1
    rw [hv, (quotPair_units H0 E hγ 0 (D *ᵥ f) (Z, s)).2, ← hv] at h1
    exact add_left_cancel h1
  rw [← hv] at hCκ
  simp only [← hCκ]
  refine ⟨hRc.add hkc, ?_, ?_⟩
  · rw [reg.2, Complex.sub_re, Complex.ofReal_re, hκ, ← eg,
      (genAt_eq_gen H0 E γ (fun d => srcR d v) Z s hH hγ hp hRc).1]
  · simp only [reg.1]
    rw [← eb, bracketAt_eq_noise H0 E γ (fun d => srcR d v) Z s hH hγ hp]

/-- `∂^jG′ = 𝔪∂^jG` for `G′ = 𝔪G`, either orientation. -/
private theorem quotPair_gj (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) :
    gj d (lipW d φ) j rev = (d.m : ℂ) • srcDer d φ j rev := by
  have h : (if rev then (gPr d)ᴴ else gPr d) = (d.m : ℂ) • (if rev then d.Gᴴ else d.G) := by
    cases rev
    · simp [gPr]
    · simp [gPr, conjTranspose_smul]
  unfold gj srcDer derIter
  rw [h]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    unfold commW der diagR
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Both parts of `A_j` are `C²` along the states at a state of the domain. -/
private theorem quotPair_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (φ : Site l → ℝ) (j : ℕ)
    (rev im : Bool) (η ξ : Site l → ℂ) :
    ContDiffAt ℝ 2 (fun p' => partC im (srcPair (stateData' H0 E γ p') φ j rev η ξ)) p := by
  have h0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ.ne'
  have hs : ContDiffAt ℝ 2 (fun p' => ∑ x, star (η x) * ((γ : ℂ) * gEnt H0 E γ φ j rev ξ x p')) p :=
    ContDiffAt.sum fun x _ => contDiffAt_const.mul
      (contDiffAt_const.mul (sgen_gEnt_smooth hH hγ hp φ j rev ξ x))
  have e : ∀ p', srcPair (stateData' H0 E γ p') φ j rev η ξ =
      ∑ x, star (η x) * ((γ : ℂ) * gEnt H0 E γ φ j rev ξ x p') := fun p' => by
    unfold srcPair dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold gEnt
    rw [quotPair_gj, quotPair_m, smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
    push_cast
    field_simp
  simp only [e]
  cases im
  · simp only [partC, Bool.false_eq_true, ↓reduceIte]
    exact Complex.reCLM.contDiff.contDiffAt.comp p hs
  · simp only [partC, ↓reduceIte]
    exact Complex.imCLM.contDiff.contDiffAt.comp p hs

/-! ### The variables of the pairing -/

/-- The variables with the indices `2` to `5` are, up to the sign, the two parts of
`A_j/(√B(g)√B(f))`. -/
private theorem quotPair_var (φ : Site l → ℝ) {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ) (j : ℕ)
    (rev : Bool) (g f : Fin n → ℂ) {k : Fin 6} (hk : 2 ≤ k) : ∃ im : Bool,
    (∀ (d : RespData l) (κ : ℝ), mapVar d κ φ D j rev g f k =
      partC im (srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)) /
        (Real.sqrt (mapForm d κ D g) * Real.sqrt (mapForm d κ D f))) ∨
    ∀ (d : RespData l) (κ : ℝ), mapVar d κ φ D j rev g f k =
      -(partC im (srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)) /
        (Real.sqrt (mapForm d κ D g) * Real.sqrt (mapForm d κ D f))) := by
  have h : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨false, Or.inl fun d κ => by simp [mapVar, partC]⟩
  · exact ⟨false, Or.inr fun d κ => by simp [mapVar, partC, neg_div]⟩
  · exact ⟨true, Or.inl fun d κ => by simp [mapVar, partC]⟩
  · exact ⟨true, Or.inr fun d κ => by simp [mapVar, partC, neg_div]⟩

/-- The generator and the squared noise of `−F`. -/
private theorem quotPair_neg {γ : ℝ} (hγ : 0 < γ) {F : (Site l → ℝ) × ℝ → ℝ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (gen γ (fun p' => ((-F p' : ℝ) : ℂ)) p).re = -(gen γ (fun p' => ((F p' : ℝ) : ℂ)) p).re ∧
      ∑ i, ‖noiseCoef γ (fun p' => ((-F p' : ℝ) : ℂ)) p i‖ ^ 2 =
        ∑ i, ‖noiseCoef γ (fun p' => ((F p' : ℝ) : ℂ)) p i‖ ^ 2 := by
  have hFc : ContDiffAt ℝ 2 (fun p' => ((F p' : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hF
  have h := gen_prod_rule hγ (contDiffAt_const (c := (-1 : ℂ))) hFc
  have h0 : ∀ i, noiseCoef γ (fun _ : (Site l → ℝ) × ℝ => (-1 : ℂ)) p i = 0 := fun i => by
    simp [noiseCoef]
  have h1 : gen γ (fun _ : (Site l → ℝ) × ℝ => (-1 : ℂ)) p = 0 := by
    simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]
  have e : (fun p' => ((-F p' : ℝ) : ℂ)) = fun p' => (-1 : ℂ) * ((F p' : ℝ) : ℂ) := by
    funext p'
    push_cast
    ring
  rw [e]
  constructor
  · rw [h.2, h1]
    simp [h0]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.1, h0]
    simp

/-- The variable of a pairing with `Dg = 0` or `Df = 0` vanishes at all states and satisfies the
damped inequality. -/
private theorem quotPair_zero {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    {K₀ r : ℝ} {φ : Site l → ℝ} {n : ℕ} {D : Matrix (Site l) (Fin n) ℂ} {j : ℕ} {rev : Bool}
    {g f : Fin n → ℂ} {k : Fin 6} {H amax CH : ℝ}
    (h : ∀ (d : RespData l) (κ : ℝ), mapVar d κ φ D j rev g f k = 0) (hH : 0 ≤ H)
    (ha : 1 / 2 ≤ amax) (hC : 0 ≤ CH * γ) : QuotRate H0 E γ s Z K₀ r φ D j rev g f k H amax CH := by
  refine ⟨1 / 2, by norm_num, ha, ?_, ?_⟩
  · simp only [h]
    simp only [gen, Complex.ofReal_zero, deriv_const, iteratedFDeriv_const_of_ne two_ne_zero,
      Pi.zero_apply, _root_.zero_apply, Finset.sum_const_zero, mul_zero,
      add_zero, Complex.zero_re, zero_add]
    positivity
  · simp only [h]
    simpa [noiseCoef] using hC

/-- The number `γ₀ = min(1, (c/(K+1))²)` gives `K√γ ≤ c`. -/
private theorem quotPair_gam {γ K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c)
    (h : γ ≤ min 1 ((c / (K + 1)) ^ 2)) : K * Real.sqrt γ ≤ c := by
  have h1 : Real.sqrt γ ≤ c / (K + 1) :=
    (Real.sqrt_le_sqrt (h.trans (min_le_right _ _))).trans_eq (Real.sqrt_sq (by positivity))
  rw [le_div_iff₀ (by positivity)] at h1
  nlinarith [Real.sqrt_nonneg γ]

/-- Both parts of `A_j/√(B_s(g)B_s(f))` for `j ≥ 1`, §16.3 [sub:sources-3]: the rate is `j/2` less
the shares of the regularizer in `g` and in `f`, and every positive ceiling `H` is admissible. -/
theorem quotA_rate (KV KJ : ℝ) (j ν : ℕ) (hj : 1 ≤ j) (gp : GuardPar) (sc : Schedule)
    (δ Amin : ℝ) (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) (hk : j + 3 ≤ sc.k)
    (HN HF : ℕ → ℝ) (H : ℝ) (hH : 0 < H) :
    ∃ γ0 CH : ℝ, 0 < γ0 ∧ 0 < CH ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → γ ≤ γ0 → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (n : ℕ) (D : Matrix (Site l) (Fin n) ℂ) (K₀ r : ℝ), 0 < K₀ →
    ∀ (rev : Bool) (g f : Fin n → ℂ), g ≠ 0 → f ≠ 0 →
      (∀ a ≤ j, ∀ rev' : Bool, ∀ v ∈ ({g, f} : Set (Fin n → ℂ)),
        outN d φ a rev' (D *ᵥ v) ≤ HN a * mapForm d (srcKap K₀ r s) D v ∧
        outF d φ a rev' (D *ᵥ v) ≤ HF a * mapForm d (srcKap K₀ r s) D v ^ 2) →
      (∀ im : Bool, |partC im (srcPair d φ j rev (D *ᵥ g) (D *ᵥ f))| ≤
        H * Real.sqrt (mapForm d (srcKap K₀ r s) D g) *
          Real.sqrt (mapForm d (srcKap K₀ r s) D f)) →
      ∀ k : Fin 6, 2 ≤ k → QuotRate H0 E γ s Z K₀ r φ D j rev g f k H (j / 2) CH := by
  obtain ⟨C, hC, hA⟩ := srcA_rate_ceil KV KJ j ν gp sc δ Amin hsc hq hk fun a => |HN a| + |HF a|
  obtain ⟨C0, hC0, hR⟩ := srcN0_rate KV KJ ν gp sc δ Amin hsc hq
  -- the constant of the metric
  obtain ⟨CR, hCRe⟩ : ∃ CR, CR = C0 * (1 + |HF 0|) := ⟨_, rfl⟩
  have hCR : 0 ≤ CR := hCRe ▸ by positivity
  obtain ⟨K, hKe⟩ : ∃ K, K = 2 * C + 2 * H * CR + CR := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hKe ▸ by positivity
  refine ⟨min 1 ((49 / 800 * H / (K + 1)) ^ 2), 3 * C + 3 / 2 * H ^ 2 * CR,
    lt_min one_pos (by positivity), by positivity, ?_⟩
  intro l _ H0 E γ s Z G hN hγγ d hd φ hφ n D K₀ r hK rev g f hg hf hceil hpair k hk2
  subst hd
  have hγ := hN.width.1
  have hκ : 0 < srcKap K₀ r s := mul_pos hK (Real.exp_pos _)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hCHγ : 0 ≤ (3 * C + 3 / 2 * H ^ 2 * CR) * γ := by positivity
  have hward := fun v : Fin n → ℂ => quotPair_ward hN.sym hγ hN.dom φ rev (D *ᵥ v)
  have hBpos : ∀ v : Fin n → ℂ, v ≠ 0 →
      0 < mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D v := fun v hv =>
    add_pos_of_nonneg_of_pos (hward v).2 (mul_pos hκ (quotPair_sum_pos hv))
  have hBg := hBpos g hg
  have hBf := hBpos f hf
  obtain ⟨im, hvar⟩ := quotPair_var φ D j rev g f hk2
  by_cases h0 : D *ᵥ g = 0 ∨ D *ᵥ f = 0
  · have hz : ∀ d : RespData l, srcPair d φ j rev (D *ᵥ g) (D *ᵥ f) = 0 := fun d => by
      unfold srcPair
      rcases h0 with h0 | h0 <;> simp [h0]
    have hp0 : partC im 0 = 0 := by cases im <;> simp [partC]
    refine quotPair_zero (fun d κ => ?_) hH.le (by linarith) hCHγ
    rcases hvar with h | h <;> rw [h, hz, hp0] <;> simp
  obtain ⟨hDg, hDf⟩ := not_or.1 h0
  -- the drift and the bracket of the metric
  have hmet : ∀ v ∈ ({g, f} : Set (Fin n → ℂ)), v ≠ 0 → D *ᵥ v ≠ 0 →
      ContDiffAt ℝ 2 (fun p => mapForm (stateData' H0 E γ p) (srcKap K₀ r p.2) D v) (Z, s) ∧
      |(gen γ (fun p => ((mapForm (stateData' H0 E γ p) (srcKap K₀ r p.2) D v : ℝ) : ℂ))
          (Z, s)).re + (srcKap K₀ r s * (∑ i, ‖v i‖ ^ 2) /
            mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D v) *
              mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D v / 100| ≤
        CR * Real.sqrt γ * mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D v ∧
      ∑ i, ‖noiseCoef γ (fun p =>
          ((mapForm (stateData' H0 E γ p) (srcKap K₀ r p.2) D v : ℝ) : ℂ)) (Z, s) i‖ ^ 2 ≤
        CR * γ * mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D v ^ 2 := by
    intro v hv hv0 hDv
    obtain ⟨m1, m2, m3⟩ := quotPair_metric hN.sym hγ hN.dom φ rev D r hK hv0 hDv
    obtain ⟨r1, r2⟩ := hR l H0 E γ s Z G hN _ rfl φ hφ rev (D *ᵥ v)
    have hB := hBpos v hv0
    obtain ⟨B, hBe⟩ : ∃ B, B = mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D v := ⟨_, rfl⟩
    have hle : outN (stateData' H0 E γ (Z, s)) φ 0 rev (D *ᵥ v) ≤ B := by
      rw [(hward v).1, (quotPair_units H0 E hγ φ (D *ᵥ v) (Z, s)).2, hBe]
      exact le_add_of_nonneg_right (mul_pos hκ (quotPair_sum_pos hv0)).le
    have hF : ∀ rev', Real.sqrt (outF (stateData' H0 E γ (Z, s)) φ 0 rev' (D *ᵥ v)) ≤
        Real.sqrt |HF 0| * B := fun rev' => by
      have h3 := (hceil 0 (Nat.zero_le _) rev' v hv).2
      rw [← hBe] at h3
      refine (Real.sqrt_le_sqrt (h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (sq_nonneg _)))).trans_eq ?_
      rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq (hBe ▸ hB.le)]
    rw [← hBe] at hB ⊢
    have hC1 : C0 ≤ CR := by
      rw [hCRe]
      nlinarith [abs_nonneg (HF 0)]
    refine ⟨m1, ?_, ?_⟩
    · rw [m2, div_mul_cancel₀ _ hB.ne', sub_add_cancel]
      have hN0 : 0 ≤ outN (stateData' H0 E γ (Z, s)) φ 0 rev (D *ᵥ v) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact r1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg _)) hle hN0
        (mul_nonneg hCR (Real.sqrt_nonneg _)))
    · rw [m3]
      refine r2.trans ?_
      have h4 := mul_le_mul (hF rev) (hF (!rev)) (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) hB.le)
      have h5 : Real.sqrt |HF 0| * B * (Real.sqrt |HF 0| * B) = |HF 0| * B ^ 2 := by
        rw [show Real.sqrt |HF 0| * B * (Real.sqrt |HF 0| * B) =
          Real.sqrt |HF 0| ^ 2 * B ^ 2 by ring, Real.sq_sqrt (abs_nonneg _)]
      rw [h5] at h4
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
      rw [hCRe]
      have : 0 ≤ C0 * γ * B ^ 2 := by positivity
      nlinarith
  obtain ⟨b1, b2, b3⟩ := hmet g (by simp) hg hDg
  obtain ⟨c1, c2, c3⟩ := hmet f (by simp) hf hDf
  -- the drift and the bracket of the pairing
  have hcl : ∀ v ∈ ({g, f} : Set (Fin n → ℂ)), v ≠ 0 → ∀ rev', ∀ a ≤ j,
      outN (stateData' H0 E γ (Z, s)) φ a rev' (D *ᵥ v) ≤ (|HN a| + |HF a|) *
          mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D v ∧
        outF (stateData' H0 E γ (Z, s)) φ a rev' (D *ᵥ v) ≤ (|HN a| + |HF a|) *
          mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D v ^ 2 := fun v hv hv0 rev' a ha =>
    ⟨(hceil a ha rev' v hv).1.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) (hBpos v hv0).le),
     (hceil a ha rev' v hv).2.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (sq_nonneg _))⟩
  obtain ⟨a1, a2⟩ := hA l H0 E γ s Z G hN _ rfl φ hφ rev im (D *ᵥ g) (D *ᵥ f) _ _ hBg.le hBf.le
    (hcl g (by simp) hg (!rev)) (hcl f (by simp) hf rev)
  have hXc := quotPair_smooth hN.sym hγ hN.dom φ j rev im (D *ᵥ g) (D *ᵥ f)
  rw [(genAt_eq_gen H0 E γ _ Z s hN.sym hγ hN.dom hXc).1, Real.sqrt_mul hBg.le] at a1
  rw [bracketAt_eq_noise H0 E γ _ Z s hN.sym hγ hN.dom] at a2
  have hb0 := mul_pos (Real.sqrt_pos.2 hBg) (Real.sqrt_pos.2 hBf)
  have hY := hpair im
  rw [mul_assoc, ← div_le_iff₀ hb0, ← abs_of_pos hb0, ← abs_div] at hY
  have key := quotPair_drift hγ hN.width.2 hC.le hCR
    (fun p => partC im (srcPair (stateData' H0 E γ p) φ j rev (D *ᵥ g) (D *ᵥ f)))
    (fun p => mapForm (stateData' H0 E γ p) (srcKap K₀ r p.2) D g)
    (fun p => mapForm (stateData' H0 E γ p) (srcKap K₀ r p.2) D f) (Z, s) hXc b1 c1 hBg hBf hY
    a1 a2 b2 b3 c2 c3
  -- the rate
  have hshare : ∀ v : Fin n → ℂ, v ≠ 0 → 0 ≤ srcKap K₀ r s * (∑ i, ‖v i‖ ^ 2) /
        mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D v ∧
      srcKap K₀ r s * (∑ i, ‖v i‖ ^ 2) /
        mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D v ≤ 1 := fun v hv =>
    ⟨div_nonneg (mul_pos hκ (quotPair_sum_pos hv)).le (hBpos v hv).le,
      (div_le_one (hBpos v hv)).2 (le_add_of_nonneg_left (hward v).2)⟩
  obtain ⟨q1, hq1⟩ : ∃ q, q = srcKap K₀ r s * (∑ i, ‖g i‖ ^ 2) /
    mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D g := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q, q = srcKap K₀ r s * (∑ i, ‖f i‖ ^ 2) /
    mapForm (stateData' H0 E γ (Z, s)) (srcKap K₀ r s) D f := ⟨_, rfl⟩
  have s1 := hshare g hg
  have s2 := hshare f hf
  rw [← hq1] at s1
  rw [← hq2] at s2
  rw [← hq1, ← hq2, ← hKe] at key
  have hsmall := quotPair_gam hK0 (by positivity) hγγ
  have ha : 49 / 100 ≤ (j : ℝ) / 2 - q1 / 200 - q2 / 200 := by linarith [s1.2, s2.2]
  have haH := mul_le_mul_of_nonneg_right ha hH.le
  have hd1 := abs_le.1 (key.1.trans hsmall)
  refine ⟨(j : ℝ) / 2 - q1 / 200 - q2 / 200, by linarith, by linarith [s1.1, s2.1], ?_⟩
  rcases hvar with h | h
  · simp only [h]
    exact ⟨by linarith [hd1.2], key.2⟩
  · have hYc : ContDiffAt ℝ 2 (fun p =>
        partC im (srcPair (stateData' H0 E γ p) φ j rev (D *ᵥ g) (D *ᵥ f)) /
          (Real.sqrt (mapForm (stateData' H0 E γ p) (srcKap K₀ r p.2) D g) *
            Real.sqrt (mapForm (stateData' H0 E γ p) (srcKap K₀ r p.2) D f))) (Z, s) :=
      hXc.div ((b1.sqrt hBg.ne').mul (c1.sqrt hBf.ne')) hb0.ne'
    obtain ⟨n1, n2⟩ := quotPair_neg hγ hYc
    simp only [h]
    rw [n1, n2]
    exact ⟨by linarith [hd1.1], key.2⟩

/-- The ceilings of the tested variables by index: `H^N_j`, `H^F_j`, and one for the pairings. -/
def varCeil (HN HF : ℕ → ℝ) (j : ℕ) (k : Fin 6) : ℝ := ![HN j, HF j, 1, 1, 1, 1] k

/-- The ceilings `H^N`, `H^F`, `1` through order `m` are admissible for the guard, the high tests
and the low bounds of `SrcNode`: at every state inside the ceilings and for small `1/u`, every
tested variable has the damped drift inequality of §16.3 [sub:sources-3] with one constant `C_H`. -/
def CeilOK (gp : GuardPar) (sc : Schedule) (KV KJ : ℝ) (ν m : ℕ) (HN HF : ℕ → ℝ) : Prop :=
  ∃ γ0 CH : ℝ, 0 < γ0 ∧ 0 < CH ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → γ ≤ γ0 → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (n : ℕ) (D : Matrix (Site l) (Fin n) ℂ) (K₀ r : ℝ), 0 < K₀ →
      MapTests d (srcKap K₀ r s) φ m HN HF (fun _ => 1) D →
      ∀ (rev : Bool) (g f : Fin n → ℂ), g ≠ 0 → f ≠ 0 → ∀ j ≤ m, ∀ k : Fin 6, (k = 1 ∨ 1 ≤ j) →
        QuotRate H0 E γ s Z K₀ r φ D j rev g f k (varCeil HN HF j k) (1 + 2 * m) CH

/-! ### The choice of the ceilings -/

/-- The body of `CeilOK` for one order and one variable, with given `γ₀`, `C_H`. -/
def QuotPair_CeilAt (gp : GuardPar) (sc : Schedule) (KV KJ : ℝ) (ν m : ℕ) (HN HF : ℕ → ℝ) (j : ℕ)
    (k : Fin 6) (γ0 CH : ℝ) : Prop :=
  ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → γ ≤ γ0 → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (n : ℕ) (D : Matrix (Site l) (Fin n) ℂ) (K₀ r : ℝ), 0 < K₀ →
      MapTests d (srcKap K₀ r s) φ m HN HF (fun _ => 1) D →
      ∀ (rev : Bool) (g f : Fin n → ℂ), g ≠ 0 → f ≠ 0 →
        QuotRate H0 E γ s Z K₀ r φ D j rev g f k (varCeil HN HF j k) (1 + 2 * m) CH

/-- The damped inequality with a larger upper rate and a larger constant. -/
private theorem quotPair_mono {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    {K₀ r : ℝ} {φ : Site l → ℝ} {n : ℕ} {D : Matrix (Site l) (Fin n) ℂ} {j : ℕ} {rev : Bool}
    {g f : Fin n → ℂ} {k : Fin 6} {H a a' C C' : ℝ}
    (h : QuotRate H0 E γ s Z K₀ r φ D j rev g f k H a C) (hγ : 0 ≤ γ) (ha : a ≤ a') (hC : C ≤ C') :
    QuotRate H0 E γ s Z K₀ r φ D j rev g f k H a' C' := by
  obtain ⟨b, h1, h2, h3, h4⟩ := h
  exact ⟨b, h1, h2.trans ha, h3, h4.trans (mul_le_mul_of_nonneg_right hC hγ)⟩

/-- Finitely many statements which are monotone in `γ₀` and `C_H` hold with common constants. -/
private theorem quotPair_common {ι : Type*} [Finite ι] (P : ι → ℝ → ℝ → Prop)
    (hP : ∀ i γ0 γ1 C C', P i γ0 C → γ1 ≤ γ0 → C ≤ C' → P i γ1 C')
    (h : ∀ i, ∃ γ0 C : ℝ, 0 < γ0 ∧ 0 < C ∧ P i γ0 C) :
    ∃ γ0 C : ℝ, 0 < γ0 ∧ 0 < C ∧ ∀ i, P i γ0 C := by
  choose x C hx _ hi using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => (x i)⁻¹
  obtain ⟨N, hN⟩ := Finite.exists_le C
  have h1 : 0 < max M 1 := lt_max_of_lt_right one_pos
  refine ⟨(max M 1)⁻¹, max N 1, inv_pos.2 h1, lt_max_of_lt_right one_pos, fun i =>
    hP i _ _ _ _ (hi i) (inv_le_of_inv_le₀ (hx i) ((hM i).trans (le_max_left _ _)))
      ((hN i).trans (le_max_left _ _))⟩

/-- The tests on the coefficient space give the ceilings from order zero: `N₀ ≤ B` by Ward's
identity. -/
private theorem quotPair_tests {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Site l → ℝ} {m : ℕ} {HN HF HA : ℕ → ℝ} (h0 : 1 ≤ HN 0) {n : ℕ}
    {D : Matrix (Site l) (Fin n) ℂ} (h : MapTests (stateData' H0 E γ (Z, s)) κ φ m HN HF HA D)
    (rev : Bool) (f : Fin n → ℂ) {a : ℕ} (ha : a ≤ m) :
    outN (stateData' H0 E γ (Z, s)) φ a rev (D *ᵥ f) ≤
        HN a * mapForm (stateData' H0 E γ (Z, s)) κ D f ∧
      outF (stateData' H0 E γ (Z, s)) φ a rev (D *ᵥ f) ≤
        HF a * mapForm (stateData' H0 E γ (Z, s)) κ D f ^ 2 := by
  refine ⟨?_, (h rev f a ha).2.1⟩
  rcases Nat.eq_zero_or_pos a with rfl | h1
  · obtain ⟨w1, w2⟩ := quotPair_ward hH hγ hp φ rev (D *ᵥ f)
    have hS : 0 ≤ κ * ∑ i, ‖f i‖ ^ 2 :=
      mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [w1, (quotPair_units H0 E hγ φ (D *ᵥ f) (Z, s)).2]
    exact (le_add_of_nonneg_right hS).trans (le_mul_of_one_le_left (add_nonneg w2 hS) h0)
  · exact (h rev f a ha).1 h1

/-- The high tests bound the moment of order `2k`: `J_{2k} ≤ 4δ^{−4k}`, so a state with the bounds
of the orders `0`, `ν` has those of the orders `0`, `2k` with a constant fixed by `k`, `δ`. -/
private theorem quotPair_high {gp : GuardPar} {sc : Schedule} {KV KJ δ Amin : ℝ} {ν : ℕ}
    (hsc : sc.Valid δ Amin) {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    {G : Spatial.CellGrid l} (hN : SrcNode gp sc KV KJ ν H0 E γ s Z G) :
    SrcNode gp sc KV (max KJ (4 / δ ^ (4 * sc.k))) (2 * sc.k) H0 E γ s Z G := by
  have hk : sc.k ∈ sc.orders := by rcases hsc.2.1 with h | h <;> simp [h]
  have h := hN.matrix.1 sc.k hk
  rw [hsc.2.2.2.1 s, mul_comm, ← le_div_iff₀ (pow_pos hsc.2.2.1 _)] at h
  exact ⟨hN.sym, hN.energy, hN.width, hN.time, hN.dom, hN.guard, hN.cells, hN.matrix, hN.mass,
    hN.moments.1.trans (le_max_left _ _), h.trans (le_max_right _ _)⟩

/-- The statement of `quotN_rate` after the constant. -/
def QuotPair_ConstN (KV KJ : ℝ) (j ν : ℕ) (C1 : ℝ) : Prop :=
  ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    0 ≤ gp.q → gp.q < 1 → j + 3 ≤ sc.k → ∀ HN HF : ℕ → ℝ,
    800 / 49 * (C1 * (∑ a ∈ Finset.range j, HN a) + 1) ≤ HN j →
    ∃ γ0 CH : ℝ, 0 < γ0 ∧ 0 < CH ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → γ ≤ γ0 → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (n : ℕ) (D : Matrix (Site l) (Fin n) ℂ) (K₀ r : ℝ), 0 < K₀ →
    ∀ (rev : Bool) (g f : Fin n → ℂ), f ≠ 0 →
      (∀ a ≤ j, outN d φ a rev (D *ᵥ f) ≤ HN a * mapForm d (srcKap K₀ r s) D f ∧
        outF d φ a rev (D *ᵥ f) ≤ HF a * mapForm d (srcKap K₀ r s) D f ^ 2) →
      QuotRate H0 E γ s Z K₀ r φ D j rev g f 0 (HN j) (j / 2) CH

/-- The statement of `quotF_rate` after the constant. -/
def QuotPair_ConstF (KV KJ : ℝ) (j ν : ℕ) (C2 : ℝ) : Prop :=
  ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    0 ≤ gp.q → gp.q < 1 → j + 3 ≤ sc.k → ∀ HN HF : ℕ → ℝ,
    50 / 3 * (C2 ^ 2 * (∑ a ∈ Finset.range (j + 1), HN a) ^ 2 / 2 + 1) ≤ HF j →
    ∃ γ0 CH : ℝ, 0 < γ0 ∧ 0 < CH ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → γ ≤ γ0 → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (n : ℕ) (D : Matrix (Site l) (Fin n) ℂ) (K₀ r : ℝ), 0 < K₀ →
    ∀ (rev : Bool) (g f : Fin n → ℂ), f ≠ 0 →
      (∀ a ≤ j, outN d φ a rev (D *ᵥ f) ≤ HN a * mapForm d (srcKap K₀ r s) D f ∧
        outF d φ a rev (D *ᵥ f) ≤ HF a * mapForm d (srcKap K₀ r s) D f ^ 2) →
      QuotRate H0 E γ s Z K₀ r φ D j rev g f 1 (HF j) (1 + 2 * j) CH

/-- The three damped inequalities at one order `j ≤ m`: with the constants of `N_j`, `F_j` at some
moment bound `(K', ν')` that the states satisfy, and with ceilings above the thresholds. -/
private theorem quotPair_ceilAt {gp : GuardPar} {sc : Schedule} {KV KJ K' δ Amin C1 C2 : ℝ}
    {ν ν' m j : ℕ} {HN HF : ℕ → ℝ} (hsc : sc.Valid δ Amin) (hq0 : 0 ≤ gp.q) (hq1 : gp.q < 1)
    (hm : m + 3 ≤ sc.k) (hj : j ≤ m) (h0 : 1 ≤ HN 0)
    (hsub : ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ)
      (G : Spatial.CellGrid l), SrcNode gp sc KV KJ ν H0 E γ s Z G →
        SrcNode gp sc KV K' ν' H0 E γ s Z G)
    (h1 : 1 ≤ j → QuotPair_ConstN KV K' j ν' C1) (h2 : QuotPair_ConstF KV K' j ν' C2)
    (hHN : 1 ≤ j → 800 / 49 * (C1 * (∑ a ∈ Finset.range j, HN a) + 1) ≤ HN j)
    (hHF : 50 / 3 * (C2 ^ 2 * (∑ a ∈ Finset.range (j + 1), HN a) ^ 2 / 2 + 1) ≤ HF j)
    (k : Fin 6) (hk : k = 1 ∨ 1 ≤ j) :
    ∃ γ0 CH : ℝ, 0 < γ0 ∧ 0 < CH ∧ QuotPair_CeilAt gp sc KV KJ ν m HN HF j k γ0 CH := by
  have hjm : (j : ℝ) ≤ m := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjk : j + 3 ≤ sc.k := by omega
  have hc : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
  rcases hc with rfl | rfl | hk2
  · have hj1 : 1 ≤ j := hk.resolve_left (by decide)
    obtain ⟨γ0, CH, p1, p2, h⟩ := h1 hj1 gp sc δ Amin hsc hq0 hq1 hjk HN HF (hHN hj1)
    refine ⟨γ0, CH, p1, p2, ?_⟩
    intro l _ H0 E γ s Z G hN hγ d hd φ hφ n D K₀ r hK hT rev g f _ hf
    have hκ : 0 < srcKap K₀ r s := mul_pos hK (Real.exp_pos _)
    have h3 := h l H0 E γ s Z G (hsub l H0 E γ s Z G hN) hγ d hd φ hφ n D K₀ r hK rev g f hf
      fun a ha => by
        subst hd
        exact quotPair_tests hN.sym hN.width.1 hN.dom hκ h0 hT rev f (ha.trans hj)
    exact quotPair_mono h3 hN.width.1.le (by linarith) le_rfl
  · obtain ⟨γ0, CH, p1, p2, h⟩ := h2 gp sc δ Amin hsc hq0 hq1 hjk HN HF hHF
    refine ⟨γ0, CH, p1, p2, ?_⟩
    intro l _ H0 E γ s Z G hN hγ d hd φ hφ n D K₀ r hK hT rev g f _ hf
    have hκ : 0 < srcKap K₀ r s := mul_pos hK (Real.exp_pos _)
    have h3 := h l H0 E γ s Z G (hsub l H0 E γ s Z G hN) hγ d hd φ hφ n D K₀ r hK rev g f hf
      fun a ha => by
        subst hd
        exact quotPair_tests hN.sym hN.width.1 hN.dom hκ h0 hT rev f (ha.trans hj)
    exact quotPair_mono h3 hN.width.1.le (by linarith) le_rfl
  · have hj1 : 1 ≤ j := hk.resolve_left fun h => by subst h; exact absurd hk2 (by decide)
    obtain ⟨γ0, CH, p1, p2, h⟩ :=
      quotA_rate KV KJ j ν hj1 gp sc δ Amin hsc ⟨hq0, hq1⟩ hjk HN HF 1 one_pos
    refine ⟨γ0, CH, p1, p2, ?_⟩
    intro l _ H0 E γ s Z G hN hγ d hd φ hφ n D K₀ r hK hT rev g f hg hf
    have hκ : 0 < srcKap K₀ r s := mul_pos hK (Real.exp_pos _)
    have h3 := h l H0 E γ s Z G hN hγ d hd φ hφ n D K₀ r hK rev g f hg hf
      (fun a ha rev' v _ => by
        subst hd
        exact quotPair_tests hN.sym hN.width.1 hN.dom hκ h0 hT rev' v (ha.trans hj))
      ((hT rev f j hj).2.2 hj1 g) k hk2
    have hv : varCeil HN HF j k = 1 := by
      have h : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases h with rfl | rfl | rfl | rfl <;> simp [varCeil]
    rw [hv]
    exact quotPair_mono h3 hN.width.1.le (by linarith) le_rfl

/-- The choice of the ceilings, §16.3 [sub:sources-3]: through the order `j₀` they depend on `K_V`,
`K_J` and `ν ≥ 2j₀ + 2` only; the others on the order `k` and the weight `δ` of the high tests also.
They are admissible for every guard and every high test with this `k` and `δ`. -/
theorem srcCeil_exists (KV KJ : ℝ) (j₀ ν : ℕ) (hν : 2 * j₀ + 2 ≤ ν) :
    ∃ HN0 HF0 : ℕ → ℝ, (∀ j, 1 ≤ HN0 j ∧ 1 ≤ HF0 j) ∧ ∀ m k : ℕ, j₀ ≤ m → 2 * m + 200 < k →
    ∀ δ : ℝ, 0 < δ → ∃ HN HF : ℕ → ℝ, (∀ j, 1 ≤ HN j ∧ 1 ≤ HF j) ∧
    (∀ j ≤ j₀, HN j = HN0 j ∧ HF j = HF0 j) ∧
    ∀ (gp : GuardPar) (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k → 0 ≤ gp.q →
    gp.q < 1 → CeilOK gp sc KV KJ ν m HN HF := by
  have e1 : ∀ (K : ℝ) (ν' j : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      (1 ≤ j → 2 * j + 2 ≤ ν' → QuotPair_ConstN KV K j ν' C) :=
    fun K ν' j => by
      by_cases h : 1 ≤ j ∧ 2 * j + 2 ≤ ν'
      · obtain ⟨C, hC, hc⟩ := quotN_rate KV K j ν' h.1 h.2
        exact ⟨C, hC.le, fun _ _ => hc⟩
      · exact ⟨0, le_rfl, fun a b => absurd ⟨a, b⟩ h⟩
  have e2 : ∀ (K : ℝ) (ν' j : ℕ), ∃ C : ℝ, 2 * j + 2 ≤ ν' → QuotPair_ConstF KV K j ν' C :=
    fun K ν' j => by
      by_cases h : 2 * j + 2 ≤ ν'
      · obtain ⟨C, -, hc⟩ := quotF_rate KV K j ν' h
        exact ⟨C, fun _ => hc⟩
      · exact ⟨0, fun b => absurd b h⟩
  choose C1 hC10 hC1 using e1
  choose C2 hC2 using e2
  have hge : ∀ c1 c2 : ℕ → ℝ, (∀ j, 0 ≤ c1 j) → ∀ j, 1 ≤ srcThrN c1 j ∧ 1 ≤ srcThrF c1 c2 j :=
    fun c1 c2 hc j => ⟨(srcThrN_ge c1 hc j).2, by
      unfold srcThrF
      have : 0 ≤ c2 j ^ 2 * srcThrS c1 (j + 1) ^ 2 / 2 := by positivity
      linarith⟩
  refine ⟨srcThrN (C1 KJ ν), srcThrF (C1 KJ ν) (C2 KJ ν), hge _ _ (hC10 KJ ν), ?_⟩
  intro m k hm hk δ hδ
  -- the moment bound and its order: `(K_J, ν)` through `j₀`, `(max(K_J, 4δ^{−4k}), 2k)` above
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℕ → ℝ, ∀ j, Kc j = if j ≤ j₀ then KJ else max KJ (4 / δ ^ (4 * k)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨νc, hνc⟩ : ∃ νc : ℕ → ℕ, ∀ j, νc j = if j ≤ j₀ then ν else 2 * k := ⟨_, fun _ => rfl⟩
  have hlow : ∀ j ≤ j₀, Kc j = KJ ∧ νc j = ν := fun j hj => by
    rw [hKc, hνc, ite_eq_left hj, ite_eq_left hj]
    exact ⟨rfl, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℕ → ℝ, ∀ j, c1 j = C1 (Kc j) (νc j) j := ⟨_, fun _ => rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℕ → ℝ, ∀ j, c2 j = C2 (Kc j) (νc j) j := ⟨_, fun _ => rfl⟩
  have hc10 : ∀ j, 0 ≤ c1 j := fun j => hc1 j ▸ hC10 _ _ _
  have hS : ∀ j ≤ j₀ + 1, srcThrS c1 j = srcThrS (C1 KJ ν) j := fun j hj =>
    srcThrS_congr _ _ j fun d hd => by
      obtain ⟨a, b⟩ := hlow d (by omega)
      rw [hc1, a, b]
  refine ⟨srcThrN c1, srcThrF c1 c2, hge _ _ hc10, fun j hj => ⟨?_, ?_⟩, ?_⟩
  · unfold srcThrN
    rw [hS j (by omega), hS (j + 1) (by omega)]
  · obtain ⟨a, b⟩ := hlow j hj
    unfold srcThrF
    rw [hS (j + 1) (by omega), hc2, a, b]
  intro gp sc Amin hsc hsk hq0 hq1
  have hall : ∀ i : Fin (m + 1) × Fin 6, ∃ γ0 CH : ℝ, 0 < γ0 ∧ 0 < CH ∧
      ((i.2 = 1 ∨ 1 ≤ (i.1 : ℕ)) →
        QuotPair_CeilAt gp sc KV KJ ν m (srcThrN c1) (srcThrF c1 c2) i.1 i.2 γ0 CH) := by
    rintro ⟨⟨j, hj⟩, q⟩
    have hjm : j ≤ m := Nat.lt_succ_iff.1 hj
    by_cases hq : q = 1 ∨ 1 ≤ j
    swap
    · exact ⟨1, 1, one_pos, one_pos, fun h => absurd h hq⟩
    have hνj : 2 * j + 2 ≤ νc j := by
      rw [hνc]
      split_ifs <;> omega
    obtain ⟨γ0, CH, p1, p2, h⟩ := quotPair_ceilAt (KJ := KJ) (ν := ν) (K' := Kc j) (ν' := νc j)
      (C1 := c1 j) (C2 := c2 j) (HN := srcThrN c1) (HF := srcThrF c1 c2) hsc hq0 hq1 (by omega) hjm
      (hge c1 c2 hc10 0).1
      (fun l _ H0 E γ s Z G hN => by
        rw [hKc, hνc]
        split_ifs
        · exact hN
        · rw [← hsk]
          exact quotPair_high hsc hN)
      (fun h1 => hc1 j ▸ hC1 _ _ _ h1 hνj) (hc2 j ▸ hC2 _ _ _ hνj)
      (fun h1 => srcThrN_eq c1 j h1) (srcThrF_eq c1 c2 j) q hq
    exact ⟨γ0, CH, p1, p2, fun _ => h⟩
  obtain ⟨γ0, CH, p1, p2, h⟩ := quotPair_common _ (fun i γ0 γ1 C C' h h1 h2 hi => by
    intro l _ H0 E γ s Z G hN hγ d hd φ hφ n D K₀ r hK hT rev g f hg hf
    exact quotPair_mono (h hi l H0 E γ s Z G hN (hγ.trans h1) d hd φ hφ n D K₀ r hK hT rev g f
      hg hf) hN.width.1.le le_rfl h2) hall
  refine ⟨γ0, CH, p1, p2, ?_⟩
  intro l _ H0 E γ s Z G hN hγ d hd φ hφ n D K₀ r hK hT rev g f hg hf j hj q hq
  exact h (⟨j, Nat.lt_succ_iff.2 hj⟩, q) hq l H0 E γ s Z G hN hγ d hd φ hφ n D K₀ r hK hT rev g f
    hg hf

end AndersonEdge
