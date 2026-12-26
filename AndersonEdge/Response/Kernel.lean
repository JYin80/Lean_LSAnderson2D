module

public import AndersonEdge.Returns.FormConj
public import AndersonEdge.Restart.Scale
public import AndersonEdge.Lift.Residual
public import AndersonEdge.Sources.Start

/-!
# The kernel at the start of a leg

(34.4) [eq:L17]: the exponential bound of the resolvent of the outstanding matrix, with a native
potential, a second real diagonal potential and signed blocks, and the first norms of a map.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

/-- A form bound at a smaller scale holds at a larger scale, for the potentials of
(34.4) [eq:L17]. -/
private lemma kernel_potForm_mono {l : ℕ} [NeZero l] {κ κ' : ℝ} {Z : Site l → ℝ} (h : κ ≤ κ')
    (hZ : PotForm κ Z) : PotForm κ' Z := fun f =>
  (hZ f).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

/-- A norm bound holds with a larger constant, for the blocks of (34.4) [eq:L17]. -/
private lemma kernel_opNorm_mono {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ}
    (ht : 0 ≤ t) (h : t ≤ t') (hM : OpNormLe M t) : OpNormLe M t' := fun v =>
  (hM v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- `n` layers of norm at most `t` have a sum of norm at most `nt`, for (34.4) [eq:L17]. -/
private lemma kernel_opNorm_neg_sum {l : ℕ} [NeZero l] {nl : ℕ}
    {B : Fin nl → Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t) (hB : ∀ j, OpNormLe (B j) t) :
    OpNormLe (-∑ j, B j) (nl * t) := by
  intro v
  have h1 : ∀ j, ‖WithLp.toLp 2 (B j *ᵥ v)‖ ≤ t * ‖WithLp.toLp 2 v‖ := fun j => by
    refine le_of_sq_le_sq ?_ (mul_nonneg ht (norm_nonneg _))
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact hB j v
  have h2 : ‖WithLp.toLp 2 ((-∑ j, B j) *ᵥ v)‖ ≤ nl * t * ‖WithLp.toLp 2 v‖ := by
    rw [neg_mulVec, WithLp.toLp_neg, norm_neg, sum_mulVec, WithLp.toLp_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h3
  exact h3

/-- Minus a sum of real symmetric blocks is real symmetric, for (34.4) [eq:L17]. -/
private lemma kernel_realSym_neg_sum {l : ℕ} [NeZero l] {nl : ℕ}
    {B : Fin nl → Matrix (Site l) (Site l) ℂ} (hB : ∀ j, RealSym (B j)) :
    RealSym (-∑ j, B j) := by
  have h1 : RealSym (∑ j, B j) := by
    refine Finset.sum_induction B RealSym (fun a b ha hb => ⟨ha.1.add hb.1, fun x z => ?_⟩)
      ⟨isHermitian_zero, fun x z => by simp⟩ fun j _ => hB j
    rw [Matrix.add_apply, Complex.add_im, ha.2, hb.2, add_zero]
  exact ⟨h1.1.neg, fun x z => by rw [Matrix.neg_apply, Complex.neg_im, h1.2, neg_zero]⟩

/-- The bound of (34.4) [eq:L17] increases with its constant. -/
private lemma kernel_bound_mono {A A' T s D : ℝ} (hA : A ≤ A') (hT : 0 ≤ T) (hs : 0 ≤ s)
    (hD : 0 ≤ D) :
    Real.exp (A * T) * Real.exp (-(Real.exp (-(A * T)) * s * D)) ≤
      Real.exp (A' * T) * Real.exp (-(Real.exp (-(A' * T)) * s * D)) := by
  have h1 : A * T ≤ A' * T := mul_le_mul_of_nonneg_right hA hT
  refine mul_le_mul (Real.exp_le_exp.2 h1) (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
    (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg h1)) hs) hD

/-- (34.4) [eq:L17] for the pencil: at the variance `β = h²e^{−r}/u`, `r ≥ 60 log u`, with
`|Re ν| ≤ e^{C₁(1+r)}` and `Im ν ≥ e^{−C₁(1+r)}`, two real potentials that are small against the
form at the scale `u^κh²`, and a real symmetric part of norm `u^κh²` and scaled range `u^κ`. -/
theorem respKernel_pencil (κ C₁ : ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C₁) : ∃ CG : ℝ, 1 ≤ CG ∧
    ∀ (l : ℕ) [NeZero l] (u h E r β : ℝ) (Z₁ Z₂ : Site l → ℝ) (B : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ), 2 ≤ u → RestartScale l u h E → 60 * Real.log u ≤ r →
    β = h ^ 2 * Real.exp (-r) / u → PotForm (u ^ κ * h ^ 2) Z₁ → PotForm (u ^ κ * h ^ 2) Z₂ →
    RealSym B → OpNormLe B (u ^ κ * h ^ 2) →
    (∀ x y, u ^ κ < h * Anderson2D.torusDist x y → B x y = 0) →
    (∀ x, |(ν x).re| ≤ Real.exp (C₁ * (1 + r))) → (∀ x, Real.exp (-(C₁ * (1 + r))) ≤ (ν x).im) →
    ∀ x y, ‖(fieldPencil (respHam (fun a => Z₁ a + Z₂ a) + B) E β ν)⁻¹ x y‖ ≤
      Real.exp (CG * (1 + r)) *
        Real.exp (-(Real.exp (-(CG * (1 + r))) * h * Anderson2D.torusDist x y)) := by
  obtain ⟨c, C, hc, hC0, H⟩ := formConj_kernel_sharp
  obtain ⟨cm, hcm⟩ : ∃ cm : ℝ, cm = max 0 (-Real.log c) := ⟨_, rfl⟩
  have hcm0 : 0 ≤ cm := hcm ▸ le_max_left _ _
  have hcmc : Real.exp (-cm) ≤ c := by
    refine (Real.le_log_iff_exp_le hc).1 ?_
    have := le_max_right 0 (-Real.log c)
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C₁ + κ / 60 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = K + κ / 60 + C₁ + 3 + cm := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = max 0 (Real.log (C * (K + 18))) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ le_max_left _ _
  refine ⟨max 1 (max K₂ (K + C₁ + 3 + P)), le_max_left _ _, ?_⟩
  obtain ⟨CG, hCG⟩ : ∃ CG : ℝ, CG = max 1 (max K₂ (K + C₁ + 3 + P)) := ⟨_, rfl⟩
  have hCG2 : K₂ ≤ CG := hCG ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hCG3 : K + C₁ + 3 + P ≤ CG := hCG ▸ (le_max_right _ _).trans (le_max_right _ _)
  rw [← hCG]
  intro l _ u h E r β Z₁ Z₂ B ν hu hR hr hβ hZ₁ hZ₂ hBs hBn hBr hre him x y
  have hh0 := hR.mesh.1
  have hh1 := hR.mesh.2
  have hu0 : 0 < u := by linarith
  have hlu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hr0 : 0 ≤ r := by linarith
  have hT : (1 : ℝ) ≤ 1 + r := by linarith
  have huk : u ^ κ ≤ Real.exp (κ * r / 60) := by
    rw [Real.rpow_def_of_pos hu0]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hr hκ
    linarith
  have huk1 : 1 ≤ u ^ κ := Real.one_le_rpow (by linarith) hκ
  have hue : u ≤ Real.exp (r / 60) := by
    calc u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  obtain ⟨kf, hkf⟩ : ∃ kf : ℝ, kf = Real.exp (K * (1 + r)) * h ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = h ^ 2 * Real.exp (-((C₁ + 2) * (1 + r))) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = h * Real.exp (-(K₂ * (1 + r))) := ⟨_, rfl⟩
  have hkf0 : 0 < kf := by rw [hkf]; positivity
  have ha0 : 0 < a := by rw [ha]; positivity
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by
    rw [hq]
    refine (mul_le_of_le_one_right hh0.le (Real.exp_le_one_iff.2 ?_)).trans hh1
    exact neg_nonpos.2 (mul_nonneg hK₂0 (by linarith))
  have hh2 : h ^ 2 ≤ kf := by
    rw [hkf]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (mul_nonneg hK0 (by linarith)))
  have hscale : u ^ κ * h ^ 2 ≤ kf := by
    rw [hkf]
    refine mul_le_mul_of_nonneg_right (huk.trans (Real.exp_le_exp.2 ?_)) (sq_nonneg _)
    rw [hK]
    have h1 := mul_nonneg hC (show (0 : ℝ) ≤ 1 + r by linarith)
    linarith
  have hak : a ≤ kf := by
    rw [ha, hkf, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    have h1 := mul_nonneg hK0 (show (0 : ℝ) ≤ 1 + r by linarith)
    have h2 := mul_nonneg (show (0 : ℝ) ≤ C₁ + 2 by linarith) (show (0 : ℝ) ≤ 1 + r by linarith)
    linarith
  have hϱ : 1 ≤ u ^ κ / h := (one_le_div hh0).2 (hh1.trans huk1)
  have key : ∀ e : ℝ, e ≤ -cm + -((C₁ + 2) * (1 + r)) → h ^ 2 * Real.exp e ≤ c * a := by
    intro e he
    have h1 : Real.exp e ≤ c * Real.exp (-((C₁ + 2) * (1 + r))) := by
      refine (Real.exp_le_exp.2 he).trans ?_
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right hcmc (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans (le_of_eq ?_)
    rw [ha]; ring
  have hqs : q * √kf ≤ c * a := by
    have h1 : √kf = Real.exp (K * (1 + r) / 2) * h := by
      rw [hkf, Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_sq hh0.le, ← Real.exp_half]
    have h2 : q * √kf = h ^ 2 * Real.exp (-(K₂ * (1 + r)) + K * (1 + r) / 2) := by
      rw [h1, hq, Real.exp_add]; ring
    rw [h2]
    refine key _ ?_
    have h3 := mul_nonneg (show 0 ≤ K / 2 + κ / 60 by positivity)
      (show (0 : ℝ) ≤ 1 + r by linarith)
    have h4 := mul_nonneg hcm0 hr0
    rw [hK₂]
    linarith
  have hqϱ : q * (u ^ κ / h) * kf ≤ c * a := by
    have h1 : q * (u ^ κ / h) * kf =
        h ^ 2 * (u ^ κ * (Real.exp (-(K₂ * (1 + r))) * Real.exp (K * (1 + r)))) := by
      rw [hq, hkf]; field_simp
    have h2 : u ^ κ * (Real.exp (-(K₂ * (1 + r))) * Real.exp (K * (1 + r))) ≤
        Real.exp (κ * r / 60 + (-(K₂ * (1 + r)) + K * (1 + r))) := by
      rw [Real.exp_add (κ * r / 60), Real.exp_add]
      exact mul_le_mul_of_nonneg_right huk (by positivity)
    rw [h1]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (key _ ?_)
    have h4 := mul_nonneg hcm0 hr0
    rw [hK₂]
    linarith
  have hE1 : 4 - kf ≤ E := by linarith [hR.energy.1]
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβh : β ≤ h ^ 2 := by
    rw [hβ, div_le_iff₀ hu0]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (Real.exp_le_one_iff.2 (neg_nonpos.2 hr0)).trans (by linarith)
  have hζre : ∀ z, |((β : ℂ) * ν z).re| ≤ kf := by
    intro z
    rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos hβ0, hkf, mul_comm (Real.exp _)]
    refine mul_le_mul hβh ((hre z).trans (Real.exp_le_exp.2 ?_)) (abs_nonneg _) (sq_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [hK]; linarith
  have hζim : ∀ z, a ≤ ((β : ℂ) * ν z).im := by
    intro z
    rw [Complex.im_ofReal_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (him z) hβ0.le)
    have h1 : Real.exp (-((C₁ + 2) * (1 + r))) * u ≤
        Real.exp (-r) * Real.exp (-(C₁ * (1 + r))) := by
      refine (mul_le_mul_of_nonneg_left hue (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith
    rw [ha, hβ, div_mul_eq_mul_div, le_div_iff₀ hu0, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hrange : ∀ x z, u ^ κ / h < (Anderson2D.torusDist x z : ℝ) → B x z = 0 := by
    intro x z hxz
    refine hBr x z ?_
    rw [mul_comm]
    exact (div_lt_iff₀ hh0).1 hxz
  have hpencil : fieldPencil (respHam (fun a => Z₁ a + Z₂ a) + B) E β ν =
      fieldPencil (respHam (fun a => Z₁ a + Z₂ a) + B) E 1 (fun z => (β : ℂ) * ν z) := by
    simp only [fieldPencil, Complex.ofReal_one, one_smul, ← Matrix.diagonal_smul, Pi.smul_def,
      smul_eq_mul]
  have hmain := H l kf a q (u ^ κ / h) E ha0 hak hq0 hq1 hϱ hqs hqϱ hE1 hR.energy.2 Z₁ Z₂ B
    (kernel_potForm_mono hscale hZ₁) (kernel_potForm_mono hscale hZ₂) hBs
    (kernel_opNorm_mono (by positivity) hscale hBn) hrange _ hζre hζim x y
  rw [hpencil]
  refine hmain.trans ?_
  have hratio : kf / a = Real.exp (K * (1 + r) + (C₁ + 2) * (1 + r)) := by
    rw [div_eq_iff ha0.ne', hkf, ha, Real.exp_add, Real.exp_neg]
    field_simp
  have hbr : 1 + |Real.log kf| + 1 / ((l : ℝ) ^ 2 * kf) ≤ (K + 18) * Real.exp (1 + r) := by
    have hlh : Real.log h ≤ 0 := Real.log_nonpos hh0.le hh1
    have hlog : Real.log kf = K * (1 + r) + 2 * Real.log h := by
      rw [hkf, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
      norm_num
    have hKT := mul_nonneg hK0 (show (0 : ℝ) ≤ 1 + r by linarith)
    have habs : |Real.log kf| ≤ K * (1 + r) - 2 * Real.log h := by
      rw [hlog, abs_le]
      constructor <;> linarith
    have hll := hR.log_le
    rw [one_div h, Real.log_inv] at hll
    have h4 : (4 : ℝ) ≤ (l : ℝ) ^ 2 * kf := by
      have h5 : (2 : ℝ) ^ 2 ≤ (h * l) ^ 2 := pow_le_pow_left₀ (by norm_num) hR.side 2
      have h6 := mul_le_mul_of_nonneg_left hh2 (sq_nonneg (l : ℝ))
      rw [mul_pow] at h5
      linarith
    have h7 : 1 / ((l : ℝ) ^ 2 * kf) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    have hexp := Real.add_one_le_exp (1 + r)
    have huT : u ≤ Real.exp (1 + r) := hue.trans (Real.exp_le_exp.2 (by linarith))
    have h8 : K * (1 + r) ≤ K * Real.exp (1 + r) := mul_le_mul_of_nonneg_left (by linarith) hK0
    linarith
  have hCK : C * (K + 18) ≤ Real.exp (P * (1 + r)) := by
    have h1 : C * (K + 18) ≤ Real.exp P := by
      refine (Real.log_le_iff_le_exp (mul_pos hC0 (by linarith))).1 ?_
      rw [hP]; exact le_max_right _ _
    exact h1.trans (Real.exp_le_exp.2 (le_mul_of_one_le_right hP0 hT))
  refine mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (Real.exp_pos _).le
  · rw [hratio]
    refine (mul_le_mul_of_nonneg_left hbr (by positivity)).trans ?_
    have h1 : C * Real.exp (K * (1 + r) + (C₁ + 2) * (1 + r)) * ((K + 18) * Real.exp (1 + r)) =
        C * (K + 18) *
          (Real.exp (K * (1 + r) + (C₁ + 2) * (1 + r)) * Real.exp (1 + r)) := by ring
    rw [h1]
    refine (mul_le_mul_of_nonneg_right hCK (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h2 := mul_le_mul_of_nonneg_right hCG3 (show (0 : ℝ) ≤ 1 + r by linarith)
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [hq, mul_comm h]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) hh0.le
    exact mul_le_mul_of_nonneg_right hCG2 (by linarith)

/-- The initial estimate with a larger constant. -/
theorem kernelStart_mono {l : ℕ} [NeZero l] {d : RespData l} {CG CG' r X : ℝ} (hC : CG ≤ CG')
    (hr : 0 ≤ r) (h : KernelStart d CG r X) : KernelStart d CG' r X := by
  have hT : (0 : ℝ) ≤ 1 + r := by linarith
  refine ⟨fun x z => (h.1 x z).trans ?_, fun x => ⟨(h.2 x).1, (h.2 x).2.trans ?_⟩⟩
  · exact kernel_bound_mono hC hT (Real.exp_pos _).le (Nat.cast_nonneg _)
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC hT)

/-- (34.4) [eq:L17] at a state of the outstanding matrix `A − ∑_j B_j + diag(Z₁ + Z₂)`, with signed
blocks in layers: the initial estimate `KernelStart` in the clock `r + X`, `X = −2 log h`, and the
entry scale `C(1 + r)`. -/
theorem respKernel_start (κ C₁ : ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C₁) : ∃ CG : ℝ, 1 ≤ CG ∧
    ∀ (l : ℕ) [NeZero l] (u h E r : ℝ) (Z₁ Z₂ : Site l → ℝ) (nl : ℕ)
    (cg : Fin nl → Spatial.CellGrid l) (B : Fin nl → Matrix (Site l) (Site l) ℂ) (d : RespData l),
    2 ≤ u → RestartScale l u h E → 60 * Real.log u ≤ r → PotForm (u ^ κ * h ^ 2) Z₁ →
    PotForm (u ^ κ * h ^ 2) Z₂ → SignedLayers h (u ^ κ) cg B →
    (fun a => Z₁ a + Z₂ a, r - 2 * Real.log h) ∈
      rootDomain' (Anderson2D.hopping l - ∑ j, B j) E (1 / u) →
    d = stateData' (Anderson2D.hopping l - ∑ j, B j) E (1 / u)
      (fun a => Z₁ a + Z₂ a, r - 2 * Real.log h) →
    (∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (C₁ * (1 + r))) →
      KernelStart d CG r (-(2 * Real.log h)) ∧
        ∀ x z, Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ CG * (1 + r) := by
  obtain ⟨CG₁, hCG1, H⟩ := respKernel_pencil (2 * κ) C₁ (by linarith) hC
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max CG₁ C₁ := ⟨_, rfl⟩
  have hM1 : CG₁ ≤ M := hM ▸ le_max_left _ _
  have hM2 : C₁ ≤ M := hM ▸ le_max_right _ _
  refine ⟨M + 2, by linarith, ?_⟩
  intro l _ u h E r Z₁ Z₂ nl cg B d hu hR hr hZ₁ hZ₂ hS hmem hd hcap
  have hh0 := hR.mesh.1
  have hu0 : 0 < u := by linarith
  have hlu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hr0 : 0 ≤ r := by linarith
  have hT : (0 : ℝ) ≤ 1 + r := by linarith
  have hBs : RealSym (-∑ j, B j) := kernel_realSym_neg_sum hS.real
  have hH0 : RealSym (Anderson2D.hopping l - ∑ j, B j) := by
    have h1 := Anderson2D.Probe.realSym_hopping (l := l)
    rw [sub_eq_add_neg]
    refine ⟨h1.1.add hBs.1, fun x z => ?_⟩
    rw [Matrix.add_apply, Complex.add_im, h1.2, hBs.2, add_zero]
  have hham : respHam' (Anderson2D.hopping l - ∑ j, B j) (fun a => Z₁ a + Z₂ a) =
      respHam (fun a => Z₁ a + Z₂ a) + -∑ j, B j := by
    unfold respHam' respHam
    rw [sub_eq_add_neg, add_right_comm]
  have hβ : remVar (1 / u) (r - 2 * Real.log h) = h ^ 2 * Real.exp (-r) / u := by
    have h1 : Real.exp (-(r - 2 * Real.log h)) = Real.exp (-r) * h ^ 2 := by
      have h2 : -(r - 2 * Real.log h) = -r + ((2 : ℕ) : ℝ) * Real.log h := by push_cast; ring
      rw [h2, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hh0]
    unfold remVar
    rw [h1]; ring
  have hroot : IsPositiveRoot
      (respHam' (Anderson2D.hopping l - ∑ j, B j) fun a => Z₁ a + Z₂ a) E
      (remVar (1 / u) (r - 2 * Real.log h)) d.ν := by
    obtain ⟨ν, q, hν⟩ := hmem
    have h1 := (rootField_eq' (p := (fun a => Z₁ a + Z₂ a, r - 2 * Real.log h)) hH0 hν
      (one_div_pos.2 hu0)).2
    have h2 : d.ν = ν := by rw [hd]; exact h1
    rw [h2]
    exact hν.1
  have hG : d.G = (fieldPencil (respHam (fun a => Z₁ a + Z₂ a) + -∑ j, B j) E
      (h ^ 2 * Real.exp (-r) / u) d.ν)⁻¹ := by
    rw [hd]
    simp only [stateData', stateG', hham, hβ]
  have hy : ∀ x, 0 < d.y x := fun x => hroot.2.2 x
  have hinv : ∀ x, 0 ≤ 1 / d.y x := fun x => (one_div_pos.2 (hy x)).le
  have hν : ∀ x, ‖d.ν x‖ ≤ Real.exp (C₁ * (1 + r)) := fun x => by
    linarith [hcap x, hinv x]
  have hre : ∀ x, |(d.ν x).re| ≤ Real.exp (C₁ * (1 + r)) := fun x =>
    (Complex.abs_re_le_norm _).trans (hν x)
  have hyinv : ∀ x, 1 / d.y x ≤ Real.exp (C₁ * (1 + r)) := fun x => by
    linarith [hcap x, norm_nonneg (d.ν x)]
  have him : ∀ x, Real.exp (-(C₁ * (1 + r))) ≤ (d.ν x).im := fun x => by
    have h1 := (div_le_iff₀ (hy x)).1 (hyinv x)
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact h1
  have huk1 : 1 ≤ u ^ κ := hS.one_le
  have hu2 : u ^ (2 * κ) = u ^ κ * u ^ κ := by rw [two_mul, Real.rpow_add hu0]
  have hk2 : u ^ κ ≤ u ^ (2 * κ) := by
    rw [hu2]
    exact le_mul_of_one_le_left (by linarith) huk1
  have hsc : u ^ κ * h ^ 2 ≤ u ^ (2 * κ) * h ^ 2 := mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
  have hnorm : OpNormLe (-∑ j, B j) (u ^ (2 * κ) * h ^ 2) := by
    have h0 : 0 ≤ u ^ κ * h ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    refine kernel_opNorm_mono (mul_nonneg (Nat.cast_nonneg _) h0) ?_
      (kernel_opNorm_neg_sum h0 hS.norm)
    rw [hu2, mul_assoc]
    exact mul_le_mul_of_nonneg_right hS.layers h0
  have hrange : ∀ x y, u ^ (2 * κ) < h * Anderson2D.torusDist x y → (-∑ j, B j) x y = 0 := by
    intro x y hxy
    rw [Matrix.neg_apply, Matrix.sum_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => hS.block j x y fun hc => ?_
    exact absurd ((hS.range j x y hc).trans hk2) (not_le.2 hxy)
  have hker := H l u h E r _ Z₁ Z₂ _ d.ν hu hR hr rfl (kernel_potForm_mono hsc hZ₁)
    (kernel_potForm_mono hsc hZ₂) hBs hnorm hrange hre him
  rw [← hG] at hker
  have hexpX : Real.exp (-(-(2 * Real.log h)) / 2) = h := by
    have h1 : -(-(2 * Real.log h)) / 2 = Real.log h := by ring
    rw [h1, Real.exp_log hh0]
  have hCT : Real.exp (C₁ * (1 + r)) ≤ Real.exp (M * (1 + r)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hM2 hT)
  have hK : KernelStart d M r (-(2 * Real.log h)) := by
    refine ⟨fun x z => ?_, fun x => ⟨hy x, ?_⟩⟩
    · rw [hexpX]
      exact (hker x z).trans (kernel_bound_mono hM1 hT hh0.le (Nat.cast_nonneg _))
    · exact (Complex.im_le_norm _).trans ((hν x).trans hCT)
  refine ⟨kernelStart_mono (by linarith) hr0 hK, fun x z => ?_⟩
  have hGle : ‖d.G x z‖ ≤ Real.exp (M * (1 + r)) := by
    refine (hK.1 x z).trans (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)))
    positivity
  have h1 : (1 : ℝ) ≤ Real.exp (M * (1 + r)) :=
    Real.one_le_exp (mul_nonneg (le_trans hC hM2) hT)
  have h2 : 2 + (‖d.G x z‖ + 1 / d.y x) ≤ 4 * Real.exp (M * (1 + r)) := by
    linarith [(hyinv x).trans hCT]
  have h3 : 0 < 2 + (‖d.G x z‖ + 1 / d.y x) := by
    linarith [norm_nonneg (d.G x z), hinv x]
  refine (Real.log_le_log h3 h2).trans ?_
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, h4]
  linarith [Real.log_two_lt_d9]

/-- `‖Xf‖₁ ≤ (∑_j‖x_j‖₁²)^{1/2}|f|`: the hypothesis on the maps before (34.4) [eq:L17] from the
first norms of the columns. -/
theorem map_first {l : ℕ} [NeZero l] {n : ℕ} (W : Matrix (Site l) (Fin n) ℝ) (f : Fin n → ℂ) :
    ∑ y, ‖(toC W *ᵥ f) y‖ ≤ √(∑ j, (∑ y, |W y j|) ^ 2) * √(∑ i, ‖f i‖ ^ 2) := by
  have h1 : ∀ y, ‖(toC W *ᵥ f) y‖ ≤ ∑ j, |W y j| * ‖f j‖ := fun y => by
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
    rw [norm_mul, toC, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
  calc ∑ y, ‖(toC W *ᵥ f) y‖ ≤ ∑ y, ∑ j, |W y j| * ‖f j‖ := Finset.sum_le_sum fun y _ => h1 y
    _ = ∑ j, (∑ y, |W y j|) * ‖f j‖ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

end AndersonEdge
