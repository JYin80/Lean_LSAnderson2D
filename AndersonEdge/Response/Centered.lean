module

public import AndersonEdge.Response.Contact
public import AndersonEdge.Response.GaussMoment

/-!
# The centered chord error and the bad times

§34.2 [sub:response-2]: the mean over the frame of the centered chord error for a map supported on
one part, its exponential smallness on the last quarter, and the total length of the bad times by
Markov's inequality. No stopping index enters.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The squared norm of the column `a` of `R G` is `y_a`, by the Gram identity and `ν = diag G`. -/
private theorem cent_column {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) (a : Site l) : ∑ x, ‖(Rmat d * d.G) x a‖ ^ 2 = d.y a := by
  set W : Matrix (Site l) (Fin 1) ℝ := Matrix.of fun y _ => if y = a then 1 else 0 with hW
  have hO : ∀ x, outMat d W x 0 = (Rmat d * d.G) x a := fun x => by
    rw [outMat, Matrix.mul_apply, Finset.sum_eq_single a
      (fun y _ hy => by simp [toC, hW, hy]) (by simp)]
    simp [toC, hW]
  have hF : (Wᵀ * d.G.map Complex.im * W) 0 0 = d.y a := by
    have hG : (d.G a a).im = d.y a := by
      have h1 := hd.2.2.2.1.2.1 a
      rw [← hd.2.2.2.2] at h1
      rw [RespData.y, h1]
    simp [hW, Matrix.mul_apply, hG]
  have h := congrFun (congrFun (outMat_gram hd W).1 0) 0
  have h2 : ((∑ x, ‖(Rmat d * d.G) x a‖ ^ 2 : ℝ) : ℂ) = (d.y a : ℂ) := by
    rw [← hF]
    push_cast
    refine Eq.trans ?_ h
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_apply, hO, Complex.star_def, Complex.conj_mul']
  exact_mod_cast h2

/-- `‖R G V‖² ≤ max y · ∑_j‖v_j‖₁²` for a real map `V` with columns `v_j`. -/
private theorem cent_out {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {Y : ℝ} (hY : ∀ x, d.y x ≤ Y) {N : ℕ} (V : Matrix (Site l) (Fin N) ℝ) :
    hsSq (outMat d V) ≤ Y * ∑ j, (∑ y, |V y j|) ^ 2 := by
  unfold hsSq
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hS : 0 ≤ ∑ y, |V y j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ∀ x, ‖outMat d V x j‖ ^ 2 ≤
      (∑ y, |V y j|) * ∑ a, |V a j| * ‖(Rmat d * d.G) x a‖ ^ 2 := fun x => by
    have h2 : ‖outMat d V x j‖ ≤ ∑ a, ‖(Rmat d * d.G) x a‖ * |V a j| := by
      rw [outMat, Matrix.mul_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => le_of_eq ?_)
      rw [norm_mul]
      simp [toC]
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => abs_nonneg _)
      (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun _ _ => le_of_eq (by ring)
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  have h3 : ∑ x, ∑ a, |V a j| * ‖(Rmat d * d.G) x a‖ ^ 2 ≤ Y * ∑ y, |V y j| := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum, cent_column hd a, mul_comm Y]
    exact mul_le_mul_of_nonneg_left (hY a) (abs_nonneg _)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h3 hS).trans (le_of_eq (by ring))

/-- `‖R G diag(w) X‖² ≤ max y · ω² ∑_j‖x_j‖₁²` in the Hilbert–Schmidt norm, when the centered chord
is at most `ω` on the support of the columns; with `w = 1` the trace of `X^t(Im G)X`. -/
theorem cent_mass {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {Y ω₀ : ℝ} (hY : ∀ x, d.y x ≤ Y) {N : ℕ} (W : Matrix (Site l) (Fin N) ℝ)
    (x₁ : Site l) (i : Fin 4)
    (hw : ∀ x j, W x j ≠ 0 → |chord (ellOf d) i x - chord (ellOf d) i x₁| ≤ ω₀) :
    hsSq (centMat d W x₁ i) ≤ Y * ω₀ ^ 2 * ∑ j, (∑ y, |W y j|) ^ 2 ∧
      hsSq (outMat d W) ≤ Y * ∑ j, (∑ y, |W y j|) ^ 2 := by
  have hY0 : 0 ≤ Y := (hd.2.2.2.1.2.2 (0, 0)).le.trans (hY (0, 0))
  refine ⟨?_, cent_out hd hY W⟩
  set w : Site l → ℝ := fun x => chord (ellOf d) i x - chord (ellOf d) i x₁ with hwdef
  have hM : centMat d W x₁ i = outMat d (diagonal w * W) := by
    have hC : toC (diagonal w * W) = diagonal (fun x => ((w x : ℝ) : ℂ)) * toC W := by
      ext x j
      simp [toC, Matrix.diagonal_mul]
    rw [centMat, outMat, hC]
    simp only [Matrix.mul_assoc, hwdef]
  have hcol : ∀ j, ∑ y, |(diagonal w * W) y j| ≤ ω₀ * ∑ y, |W y j| := fun j => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Matrix.diagonal_mul, abs_mul]
    by_cases h : W y j = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hw y j h) (abs_nonneg _)
  rw [hM]
  refine (cent_out hd hY _).trans ?_
  rw [mul_assoc, Finset.mul_sum _ _ (ω₀ ^ 2)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hY0
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hcol j) 2

/-- A `2π`-periodic `1`-Lipschitz function of the angles of two points of `ZMod l` moves by at most
the angle of their difference. -/
private theorem cent_lip_sub {l : ℕ} [NeZero l] {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hL : LipschitzWith 1 f) (a b : ZMod l) :
    |f (2 * Real.pi * (a.val : ℝ) / l) - f (2 * Real.pi * (b.val : ℝ) / l)| ≤
      2 * Real.pi * ((a - b).val : ℝ) / l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have ha : a.val = ((a - b).val + b.val) % l := by rw [← ZMod.val_add, sub_add_cancel]
  have hn : (((a - b).val : ℝ) + b.val) =
      a.val + l * ((((a - b).val + b.val) / l : ℕ) : ℝ) := by
    rw [ha]
    exact_mod_cast (Nat.mod_add_div ((a - b).val + b.val) l).symm
  have hper : f (2 * Real.pi * (((a - b).val : ℝ) + b.val) / l) =
      f (2 * Real.pi * (a.val : ℝ) / l) := by
    have : 2 * Real.pi * (((a - b).val : ℝ) + b.val) / l = 2 * Real.pi * (a.val : ℝ) / l +
        ((((a - b).val + b.val) / l : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hn]
      field_simp
    rw [this]
    exact hf.nat_mul _ _
  have h := hL.dist_le_mul (2 * Real.pi * (((a - b).val : ℝ) + b.val) / l)
    (2 * Real.pi * (b.val : ℝ) / l)
  rw [Real.dist_eq, Real.dist_eq, hper, NNReal.coe_one, one_mul] at h
  refine h.trans (le_of_eq ?_)
  rw [show 2 * Real.pi * (((a - b).val : ℝ) + b.val) / l - 2 * Real.pi * (b.val : ℝ) / l =
    2 * Real.pi * ((a - b).val : ℝ) / l by ring]
  exact abs_of_nonneg (by positivity)

/-- The same bound with the cyclic distance. -/
private theorem cent_lip_cyc {l : ℕ} [NeZero l] {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hL : LipschitzWith 1 f) (a b : ZMod l) :
    |f (2 * Real.pi * (a.val : ℝ) / l) - f (2 * Real.pi * (b.val : ℝ) / l)| ≤
      2 * Real.pi * (cyclicDist a b : ℝ) / l := by
  unfold cyclicDist
  rcases min_choice (a - b).val (b - a).val with h | h <;> rw [h]
  · exact cent_lip_sub hf hL a b
  · rw [abs_sub_comm]
    exact cent_lip_sub hf hL b a

/-- The centered chord on a part of diameter `δ`: `|w_x| ≤ δ/ℓ_s`. -/
theorem chord_diam {l : ℕ} [NeZero l] (ell δ : ℝ) (hl : 0 < ell) (i : Fin 4) (x x₁ : Site l)
    (h : (torusDist x x₁ : ℝ) ≤ δ) : |chord ell i x - chord ell i x₁| ≤ δ / ell := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hκ : 0 < (l : ℝ) / (2 * Real.pi * ell) := by positivity
  have key : ∀ f : ℝ → ℝ, Function.Periodic f (2 * Real.pi) → LipschitzWith 1 f →
      ∀ a b : ZMod l, cyclicDist a b ≤ torusDist x x₁ →
      |(l : ℝ) / (2 * Real.pi * ell) * f (2 * Real.pi * (a.val : ℝ) / l) -
        (l : ℝ) / (2 * Real.pi * ell) * f (2 * Real.pi * (b.val : ℝ) / l)| ≤ δ / ell := by
    intro f hf hL a b hab
    have hc : (cyclicDist a b : ℝ) ≤ δ := le_trans (by exact_mod_cast hab) h
    rw [← mul_sub, abs_mul, abs_of_pos hκ]
    refine (mul_le_mul_of_nonneg_left (cent_lip_cyc hf hL a b) hκ.le).trans ?_
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hc hl.le)
    field_simp
  have h1 : cyclicDist x.1 x₁.1 ≤ torusDist x x₁ := le_max_left _ _
  have h2 : cyclicDist x.2 x₁.2 ≤ torusDist x x₁ := le_max_right _ _
  unfold chord
  fin_cases i
  · exact key _ Real.cos_periodic Real.lipschitzWith_cos _ _ h1
  · exact key _ Real.sin_periodic Real.lipschitzWith_sin _ _ h1
  · exact key _ Real.cos_periodic Real.lipschitzWith_cos _ _ h2
  · exact key _ Real.sin_periodic Real.lipschitzWith_sin _ _ h2

/-- The mean over the frame on `[3v/4, v]` in the clock of the leg: the factors `κ_s^{−1}`, `d₁`,
`max y` from (34.1) [eq:L15], the squared scaled diameter `(u^e e^{12r}/(hℓ_s))²` and
`∑_j‖x_j‖₁² ≤ u^e` multiply to at most `e^{−s/2}/400`; from (34.5) [eq:L18] only. -/
theorem cent_small (Cκ Ce : ℝ) (e : ℕ) (hCκ : 0 ≤ Cκ) (hCe : 0 ≤ Ce) : ∃ ε₂ : ℝ, 0 < ε₂ ∧
    ∀ ε₁ a₀ a r v u b lam s : ℝ, 0 < ε₁ → ε₁ ≤ ε₂ → a₀ ≤ 1 → 0 ≤ b → 1 ≤ u →
      RankRatios ε₁ a₀ a r v u b → 0 < lam → lam ≤ 1 / 100 → 3 / 4 * v ≤ s → s ≤ v →
      Real.exp (-(Cκ * (1 + r) - lam * (s - r))) * (a * u) *
          Real.exp (Ce * (1 + b + √v + v / √u)) *
          (u ^ e * Real.exp (12 * r) * Real.exp (-s / 2)) ^ 2 * u ^ e ≤
        Real.exp (-s / 2) / 400 := by
  have hK : (0 : ℝ) < 3 * (Ce + 3 * e + 31) := by positivity
  refine ⟨1 / (3 * (Ce + 3 * e + 31)), div_pos one_pos hK, ?_⟩
  intro ε₁ a₀ a r v u b lam s hε hε₂ ha₀ hb hu hR hlam hlam' hs _
  have ha : 0 < a := hR.slope.1
  have ha1 : a ≤ 1 := hR.slope.2.trans ha₀
  have hL : 0 ≤ Real.log u := Real.log_nonneg hu
  have hsv : 0 ≤ √v := Real.sqrt_nonneg _
  have hr : 0 ≤ r := le_trans (by positivity) hR.late
  have hv : 0 < v := pos_of_mul_pos_right ((one_div_pos.mpr hε).trans_le hR.rate) (sq_nonneg a)
  have hvu : 0 ≤ v / √u := div_nonneg hv.le (Real.sqrt_nonneg _)
  have hav : ε₁ * (a * v) ≤ ε₁ * v :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hv.le ha1) hε.le
  have hsmall : 1 + b + Real.log u + √v + v / √u ≤ ε₁ * v := hR.small.trans hav
  have hεv : ε₁ * v * (Ce + 3 * e + 31) ≤ v / 3 := by
    have h1 : ε₁ * (3 * (Ce + 3 * e + 31)) ≤ 1 := (le_div_iff₀ hK).mp hε₂
    have h2 := mul_le_mul_of_nonneg_right h1 hv.le
    linarith
  have h1 : Ce * (1 + b + √v + v / √u) ≤ Ce * (ε₁ * v) :=
    mul_le_mul_of_nonneg_left (by linarith) hCe
  have h2 : (3 * e + 1) * Real.log u ≤ (3 * e + 1) * (ε₁ * v) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : 24 * r ≤ 24 * (ε₁ * v) := by
    have := hR.start
    linarith
  have h4 : (6 : ℝ) ≤ 6 * (ε₁ * v) := by linarith
  have h5 : lam * (s - r) ≤ s / 100 := by
    have h6 : lam * (s - r) ≤ lam * s := mul_le_mul_of_nonneg_left (by linarith) hlam.le
    have h7 : lam * s ≤ 1 / 100 * s := mul_le_mul_of_nonneg_right hlam' (by linarith)
    linarith
  have h6 : 0 ≤ Cκ * (1 + r) := mul_nonneg hCκ (by linarith)
  have h400 : (400 : ℝ) ≤ Real.exp 6 := by
    have h : Real.exp 6 = Real.exp 1 ^ 6 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [h]
    exact le_trans (by norm_num)
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6)
  have hu0 : 0 < u := by linarith
  have hue : u ^ e = Real.exp (e * Real.log u) := by
    rw [Real.exp_natCast_mul, Real.exp_log hu0]
  have hau : a * u ≤ Real.exp (Real.log u) := by
    rw [Real.exp_log hu0]
    exact mul_le_of_le_one_left hu0.le ha1
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 400), hue]
  calc Real.exp (-(Cκ * (1 + r) - lam * (s - r))) * (a * u) *
          Real.exp (Ce * (1 + b + √v + v / √u)) *
          (Real.exp (e * Real.log u) * Real.exp (12 * r) * Real.exp (-s / 2)) ^ 2 *
          Real.exp (e * Real.log u) * 400
      ≤ Real.exp (-(Cκ * (1 + r) - lam * (s - r))) * Real.exp (Real.log u) *
          Real.exp (Ce * (1 + b + √v + v / √u)) *
          (Real.exp (e * Real.log u) * Real.exp (12 * r) * Real.exp (-s / 2)) ^ 2 *
          Real.exp (e * Real.log u) * Real.exp 6 := by gcongr
    _ = Real.exp (-(Cκ * (1 + r) - lam * (s - r)) + Real.log u +
          Ce * (1 + b + √v + v / √u) +
          2 * (e * Real.log u + 12 * r + -s / 2) + e * Real.log u + 6) := by
        rw [two_mul]
        simp only [Real.exp_add, sq]
    _ ≤ Real.exp (-s / 2) := Real.exp_le_exp.mpr (by linarith)

/-- The bad times by Markov's inequality on a product with the physical path frozen: if the errors
`f_j ≥ 0` have means at most `ε_j`, the total weight of the indices with `f_j > 1` exceeds `t` with
probability at most `∑_j w_jε_j/t`. -/
theorem bad_time {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type*} (J : Finset ι) (w ε : ι → ℝ) (f : ι → Ω → ℝ) {t : ℝ} (ht : 0 < t)
    (hw : ∀ j ∈ J, 0 ≤ w j) (hf : ∀ j ∈ J, Integrable (f j) μ ∧ (∀ z, 0 ≤ f j z) ∧
      ∫ z, f j z ∂μ ≤ ε j) :
    μ {z | t < ∑ j ∈ J with 1 < f j z, w j} ≤ ENNReal.ofReal ((∑ j ∈ J, w j * ε j) / t) := by
  have hint : ∀ j ∈ J, Integrable (fun z => w j * f j z) μ := fun j hj =>
    (hf j hj).1.const_mul _
  have hg0 : ∀ z, 0 ≤ ∑ j ∈ J, w j * f j z := fun z =>
    Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) ((hf j hj).2.1 z)
  have hsub : {z | t < ∑ j ∈ J with 1 < f j z, w j} ⊆ {z | t ≤ ∑ j ∈ J, w j * f j z} := by
    intro z (hz : t < ∑ j ∈ J with 1 < f j z, w j)
    refine le_of_lt (lt_of_lt_of_le hz ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j hj => ?_
    split
    · next h => exact le_mul_of_one_le_right (hw j hj) h.le
    · exact mul_nonneg (hw j hj) ((hf j hj).2.1 z)
  have hI : ∫ z, ∑ j ∈ J, w j * f j z ∂μ ≤ ∑ j ∈ J, w j * ε j := by
    rw [integral_finsetSum J hint]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hf j hj).2.2 (hw j hj)
  have hM := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hg0)
    (integrable_finsetSum J hint) t
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ ht).mpr ?_)
  rw [mul_comm]
  exact hM.trans hI

end AndersonEdge
