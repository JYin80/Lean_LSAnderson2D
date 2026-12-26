module

public import AndersonEdge.Native.Pert
public import AndersonEdge.Sources.Start

/-!
# The entrance cap

§24.1 [sub:native-legs-1]: the decay (24.3) [eq:G61] at a physical time `r ≥ 60 log u` with the
signed blocks subtracted, and its two forms at the start of an interval.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The pencil at variance `β` and field `ν` is the pencil at variance one and spectral term
`βν`. -/
private lemma entrance_pencil {l : ℕ} [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ)
    (ν : Site l → ℂ) : fieldPencil H E β ν = fieldPencil H E 1 (fun x => (β : ℂ) * ν x) := by
  have e : (β : ℂ) • diagonal ν = diagonal fun x => (β : ℂ) * ν x := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      rw [Matrix.smul_apply, diagonal_apply_eq, diagonal_apply_eq, smul_eq_mul]
    · rw [Matrix.smul_apply, diagonal_apply_ne _ hxy, diagonal_apply_ne _ hxy, smul_zero]
  unfold fieldPencil
  rw [e, Complex.ofReal_one, one_smul]

/-- The form bound of (22.3) [eq:G29] is monotone in the scale. -/
private lemma entrance_pot_mono {l : ℕ} [NeZero l] {κ κ' : ℝ} (h : κ ≤ κ') {Z : Site l → ℝ}
    (hZ : PotForm κ Z) : PotForm κ' Z := fun f => (hZ f).trans (by gcongr)

/-- The zero potential satisfies every form bound that some potential satisfies. -/
private lemma entrance_pot_zero {l : ℕ} [NeZero l] {κ : ℝ} {Z : Site l → ℝ} (hZ : PotForm κ Z) :
    PotForm κ (fun _ : Site l => 0) := fun f => by
  simp only [zero_mul, Finset.sum_const_zero, abs_zero]
  exact (abs_nonneg _).trans (hZ f)

/-- The operator bound is monotone in the constant. -/
private lemma entrance_op_mono {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ}
    (ht : 0 ≤ t) (htt : t ≤ t') (h : OpNormLe M t) : OpNormLe M t' := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- A matrix and its negative have the same operator bounds. -/
private lemma entrance_op_neg {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (h : OpNormLe M t) : OpNormLe (-M) t := fun v => by
  simpa only [neg_mulVec, Pi.neg_apply, norm_neg] using h v

/-- A sum of two real symmetric matrices is real symmetric. -/
private lemma entrance_real_add {l : ℕ} {M N : Matrix (Site l) (Site l) ℂ} (hM : RealSym M)
    (hN : RealSym N) : RealSym (M + N) :=
  ⟨hM.1.add hN.1, fun x y => by rw [Matrix.add_apply, Complex.add_im, hM.2, hN.2, add_zero]⟩

/-- The hopping matrix is real symmetric. -/
private lemma entrance_real_hop {l : ℕ} [NeZero l] : RealSym (Anderson2D.hopping l) := by
  refine ⟨Anderson2D.hopping_isHermitian, fun x y => ?_⟩
  simp only [Anderson2D.hopping, Matrix.of_apply, Complex.add_im, apply_ite Complex.im,
    Complex.one_im, Complex.zero_im, ite_self, add_zero]

/-- The matrix `−T_*` of (24.1) [eq:G59] is real symmetric. -/
private lemma entrance_real_blocks {l : ℕ} [NeZero l] {h K : ℝ} {nl : ℕ}
    {cg : Fin nl → CellGrid l} {B : Fin nl → Matrix (Site l) (Site l) ℂ}
    (hB : SignedLayers h K cg B) (S : ∀ j, Finset (Fin (cg j).k₁ × Fin (cg j).k₂)) :
    RealSym (-blockSum cg B S) := by
  have key : RealSym (blockSum cg B S) := by
    unfold blockSum
    exact Finset.sum_induction _ RealSym (fun _ _ => entrance_real_add)
      ⟨Matrix.isHermitian_zero, fun x y => by rw [Matrix.zero_apply, Complex.zero_im]⟩
      fun j _ => (layers_sub hB S).real j
  exact ⟨key.1.neg, fun x y => by rw [Matrix.neg_apply, Complex.neg_im, key.2, neg_zero]⟩

/-- The range of `−T_*`: it vanishes beyond every scaled distance `R ≥ K`. -/
private lemma entrance_range_blocks {l : ℕ} [NeZero l] {h K R : ℝ} {nl : ℕ}
    {cg : Fin nl → CellGrid l} {B : Fin nl → Matrix (Site l) (Site l) ℂ}
    (hB : SignedLayers h K cg B) (S : ∀ j, Finset (Fin (cg j).k₁ × Fin (cg j).k₂))
    (hKR : K ≤ R) (x y : Site l) (hxy : R < h * torusDist x y) :
    (-blockSum cg B S) x y = 0 := by
  rw [Matrix.neg_apply, neg_eq_zero, blockSum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.of_apply]
  split_ifs
  · exact hB.block j x y fun he => ((hB.range j x y he).trans hKR).not_gt hxy
  · rfl

/-- (24.3) [eq:G61]: at the variance `β = h²e^{−r}/u` with `‖ν‖, 1/Im ν ≤ e^{C₁(1+r)}`, a potential
with (22.3) [eq:G29] and a real symmetric part of norm `u^κh²` and range `u^κ/h`, the pencil is
invertible and `|G_r(x, y)| ≤ e^{C(1+r)}exp(−e^{−C(1+r)}h|x − y|)`. -/
theorem entranceCap_kernel (κ C₁ : ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C₁) : ∃ CG : ℝ, 1 ≤ CG ∧
    ∀ (l : ℕ) [NeZero l] (u h E r β : ℝ) (Z : Site l → ℝ) (B : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ), 2 ≤ u → RestartScale l u h E → 60 * Real.log u ≤ r →
    β = h ^ 2 * Real.exp (-r) / u → PotForm (u ^ κ * h ^ 2) Z → RealSym B →
    OpNormLe B (u ^ κ * h ^ 2) → (∀ x y, u ^ κ < h * torusDist x y → B x y = 0) →
    (∀ x, ‖ν x‖ ≤ Real.exp (C₁ * (1 + r))) → (∀ x, Real.exp (-(C₁ * (1 + r))) ≤ (ν x).im) →
      IsUnit (fieldPencil (respHam Z + B) E β ν).det ∧
        ExpKernel h (CG * (1 + r)) (fieldPencil (respHam Z + B) E β ν)⁻¹ := by
  obtain ⟨c, C, hc, hC0, H⟩ := formConj_kernel_sharp
  obtain ⟨K, hK⟩ : ∃ K, K = max C₁ (κ / 60) := ⟨_, rfl⟩
  have hKC : C₁ ≤ K := hK ▸ le_max_left _ _
  have hKk : κ / 60 ≤ K := hK ▸ le_max_right _ _
  have hK0 : 0 ≤ K := hC.trans hKC
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = min c 1 := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := hc₀ ▸ lt_min hc one_pos
  have hc₀1 : c₀ ≤ 1 := hc₀ ▸ min_le_right _ _
  have hc₀c : c₀ ≤ c := hc₀ ▸ min_le_left _ _
  obtain ⟨M, hM⟩ : ∃ M, M = K + κ / 60 + C₁ + 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  obtain ⟨CG, hCG⟩ : ∃ CG, CG = M + 1 + |Real.log (C * (18 + K))| + |Real.log c₀| := ⟨_, rfl⟩
  refine ⟨CG, by
    rw [hCG]
    linarith [abs_nonneg (Real.log (C * (18 + K))), abs_nonneg (Real.log c₀)], ?_⟩
  intro l _ u h E r β Z B ν hu hs hr hβ hZ hBs hB hBr hν hνim
  have hh0 := hs.mesh.1
  have hh1 := hs.mesh.2
  have hh2 : 0 < h ^ 2 := pow_pos hh0 2
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hr0 : 0 ≤ r := le_trans (mul_nonneg (by norm_num) hlu) hr
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + r := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  rw [← ht] at hν hνim ⊢
  -- the size `u` against the physical time
  have huE : u ≤ Real.exp (r / 60) := by
    rw [← Real.log_le_iff_le_exp hu0]; linarith
  have huκ : u ^ κ ≤ Real.exp (κ / 60 * t) := by
    rw [Real.rpow_def_of_pos hu0, Real.exp_le_exp]
    calc Real.log u * κ ≤ t / 60 * κ := mul_le_mul_of_nonneg_right (by linarith) hκ
      _ = κ / 60 * t := by ring
  have huκ1 : 1 ≤ u ^ κ := Real.one_le_rpow hu1 hκ
  -- the four parameters of the conjugation bound
  obtain ⟨kap, hkap⟩ : ∃ kap, kap = h ^ 2 * Real.exp (K * t) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = h ^ 2 * Real.exp (-(C₁ + 2) * t) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = c₀ * h * Real.exp (-M * t) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact mul_pos hh2 (Real.exp_pos _)
  have haκ : a ≤ kap := by
    rw [ha, hkap]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) ht0)) hh2.le
  have hh2k : h ^ 2 ≤ kap := by
    rw [hkap]
    exact le_mul_of_one_le_right hh2.le (Real.one_le_exp (mul_nonneg hK0 ht0))
  have hblock : u ^ κ * h ^ 2 ≤ kap := by
    rw [hkap, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (huκ.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hKk ht0))) hh2.le
  have hq0 : 0 ≤ q := by
    rw [hq]; exact mul_nonneg (mul_nonneg hc₀0.le hh0.le) (Real.exp_pos _).le
  have hq1 : q ≤ 1 := by
    have h1 : Real.exp (-M * t) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.2 (mul_nonneg hM0 ht0)
    rw [hq]
    exact (mul_le_mul (mul_le_mul hc₀1 hh1 hh0.le zero_le_one) h1 (Real.exp_pos _).le
      (mul_nonneg zero_le_one zero_le_one)).trans_eq (by rw [mul_one, mul_one])
  have hϱ : 1 ≤ u ^ κ / h := by rw [le_div_iff₀ hh0, one_mul]; exact hh1.trans huκ1
  have hsqrt : Real.sqrt kap = h * Real.exp (K * t / 2) := by
    rw [hkap, Real.sqrt_mul hh2.le, Real.sqrt_sq hh0.le, Real.exp_half]
  have hca : c₀ * a ≤ c * a := mul_le_mul_of_nonneg_right hc₀c ha0.le
  have hslope : q * Real.sqrt kap ≤ c * a := by
    refine le_trans ?_ hca
    have e : q * Real.sqrt kap = c₀ * (h ^ 2 * Real.exp (-M * t + K * t / 2)) := by
      rw [hq, hsqrt, Real.exp_add]; ring
    rw [e, ha]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hh2.le) hc₀0.le
    have := mul_le_mul_of_nonneg_right
      (show -M + K / 2 ≤ -(C₁ + 2) by rw [hM]; linarith) ht0
    linarith
  have hrange : q * (u ^ κ / h) * kap ≤ c * a := by
    refine le_trans ?_ hca
    have e : q * (u ^ κ / h) * kap = c₀ * (h ^ 2 * (u ^ κ * Real.exp (-M * t + K * t))) := by
      rw [hq, hkap, Real.exp_add]; field_simp
    rw [e, ha]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hh2.le) hc₀0.le
    calc u ^ κ * Real.exp (-M * t + K * t)
        ≤ Real.exp (κ / 60 * t) * Real.exp (-M * t + K * t) :=
          mul_le_mul_of_nonneg_right huκ (Real.exp_pos _).le
      _ = Real.exp (-(C₁ + 2) * t) := by rw [← Real.exp_add, hM]; ring_nf
  have hE : 4 - kap ≤ E := by linarith [hs.energy.1]
  -- the spectral term `βν`
  have hβ0 : 0 < β := by rw [hβ]; exact div_pos (mul_pos hh2 (Real.exp_pos _)) hu0
  have hβh : β ≤ h ^ 2 := by
    rw [hβ, div_le_iff₀ hu0]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_one_iff.2 (by linarith)).trans hu1) hh2.le
  have hβlow : h ^ 2 * Real.exp (-2 * t) ≤ β := by
    rw [hβ, le_div_iff₀ hu0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hh2.le
    calc Real.exp (-2 * t) * u ≤ Real.exp (-2 * t) * Real.exp (r + 2) :=
          mul_le_mul_of_nonneg_left (huE.trans (Real.exp_le_exp.2 (by linarith)))
            (Real.exp_pos _).le
      _ = Real.exp (-r) := by rw [← Real.exp_add, ht]; ring_nf
  have hre : ∀ x, |((β : ℂ) * ν x).re| ≤ kap := fun x => by
    rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos hβ0, hkap]
    exact mul_le_mul hβh (((Complex.abs_re_le_norm _).trans (hν x)).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hKC ht0))) (abs_nonneg _) hh2.le
  have him : ∀ x, a ≤ ((β : ℂ) * ν x).im := fun x => by
    rw [Complex.im_ofReal_mul]
    have e : a = h ^ 2 * Real.exp (-2 * t) * Real.exp (-(C₁ * t)) := by
      rw [ha, mul_assoc, ← Real.exp_add]; ring_nf
    rw [e]
    exact mul_le_mul hβlow (hνim x) (Real.exp_pos _).le hβ0.le
  have R := H l kap a q (u ^ κ / h) E ha0 haκ hq0 hq1 hϱ hslope hrange hE hs.energy.2
    Z (fun _ => 0) B (entrance_pot_mono hblock hZ)
    (entrance_pot_zero (entrance_pot_mono hblock hZ)) hBs
    (entrance_op_mono (mul_nonneg (zero_le_one.trans huκ1) hh2.le) hblock hB)
    (fun x z hxz => hBr x z ((div_lt_iff₀' hh0).1 hxz)) (fun x => (β : ℂ) * ν x) hre him
  simp only [add_zero] at R
  rw [← entrance_pencil] at R
  -- the prefactor and the slope in the parameter `CG (1 + r)`
  have hpre : C * (kap / a) * (1 + |Real.log kap| + 1 / ((l : ℝ) ^ 2 * kap)) ≤
      Real.exp (CG * t) := by
    have e1 : kap / a = Real.exp ((K + C₁ + 2) * t) := by
      rw [div_eq_iff ha0.ne', hkap, ha, mul_left_comm, ← Real.exp_add]; ring_nf
    have hlogk : Real.log kap = 2 * Real.log h + K * t := by
      rw [hkap, Real.log_mul hh2.ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
      norm_num
    have hlh : Real.log h ≤ 0 := Real.log_nonpos hh0.le hh1
    have hinv : -Real.log h ≤ 8 * u - 1 := by
      have := hs.log_le
      rw [one_div, Real.log_inv] at this
      linarith
    have huet : u ≤ Real.exp t := huE.trans (Real.exp_le_exp.2 (by linarith))
    have htet : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have het : 1 ≤ Real.exp t := Real.one_le_exp ht0
    have hKt : K * t ≤ K * Real.exp t := mul_le_mul_of_nonneg_left htet hK0
    have habs : |Real.log kap| ≤ 16 * Real.exp t + K * Real.exp t := by
      rw [hlogk, abs_le]
      have := mul_nonneg hK0 ht0
      constructor <;> linarith
    have hside : 1 / ((l : ℝ) ^ 2 * kap) ≤ 1 / 4 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (h * l) ^ 2 := pow_le_pow_left₀ (by norm_num) hs.side 2
        _ = (l : ℝ) ^ 2 * h ^ 2 := by ring
        _ ≤ (l : ℝ) ^ 2 * kap := mul_le_mul_of_nonneg_left hh2k (sq_nonneg _)
    have hbr : 1 + |Real.log kap| + 1 / ((l : ℝ) ^ 2 * kap) ≤ (18 + K) * Real.exp t := by
      have e : (18 + K) * Real.exp t = 18 * Real.exp t + K * Real.exp t := by ring
      linarith
    have hCK : 0 < C * (18 + K) := mul_pos hC0 (by linarith)
    have hconst : C * (18 + K) ≤ Real.exp (|Real.log (C * (18 + K))| * t) := by
      conv_lhs => rw [← Real.exp_log hCK]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) ht1))
    rw [e1]
    calc C * Real.exp ((K + C₁ + 2) * t) * (1 + |Real.log kap| + 1 / ((l : ℝ) ^ 2 * kap))
        ≤ C * Real.exp ((K + C₁ + 2) * t) * ((18 + K) * Real.exp t) :=
          mul_le_mul_of_nonneg_left hbr (mul_nonneg hC0.le (Real.exp_pos _).le)
      _ = C * (18 + K) * Real.exp ((K + C₁ + 2) * t + t) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (|Real.log (C * (18 + K))| * t) * Real.exp ((K + C₁ + 2) * t + t) :=
          mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le
      _ = Real.exp ((|Real.log (C * (18 + K))| + (K + C₁ + 3)) * t) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (CG * t) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ ht0)
          rw [hCG, hM]
          linarith [abs_nonneg (Real.log c₀)]
  have hslow : Real.exp (-(CG * t)) * h ≤ q := by
    have h1 : -Real.log c₀ ≤ |Real.log c₀| * t :=
      (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) ht1)
    have h2 : |Real.log c₀| * t ≤ (CG - M) * t := by
      refine mul_le_mul_of_nonneg_right ?_ ht0
      rw [hCG]
      linarith [abs_nonneg (Real.log (C * (18 + K)))]
    calc Real.exp (-(CG * t)) * h ≤ Real.exp (Real.log c₀ + -M * t) * h :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hh0.le
      _ = q := by rw [Real.exp_add, Real.exp_log hc₀0, hq]; ring
  -- invertibility and the kernel
  have hherm : (respHam Z + B).IsHermitian :=
    (Anderson2D.hopping_isHermitian.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (Z x)))).add hBs.1
  refine ⟨isUnit_iff_ne_zero.2 (root_det_ne_zero hherm hβ0
    fun x => (Real.exp_pos _).trans_le (hνim x)), fun x y => ?_⟩
  refine (R x y).trans (mul_le_mul hpre (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
    (Real.exp_pos _).le)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hslow (Nat.cast_nonneg _)

/-- The two forms of (24.3) [eq:G61] at the start of an interval: the initial estimate `KernelStart`
of §16.3 [sub:sources-3] with `X = −2 log h`, and the entrance scale
`log(2 + |G_r(x, z)| + 1/y_x) ≤ C(1 + r)`. -/
theorem entranceCap_forms (CG C₁ : ℝ) (hCG : 0 ≤ CG) (hC : 0 ≤ C₁) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (l : ℕ) [NeZero l] (d : RespData l) (h r : ℝ), 0 < h → h ≤ 1 → 0 ≤ r →
    ExpKernel h (CG * (1 + r)) d.G → (∀ x, ‖d.ν x‖ ≤ Real.exp (C₁ * (1 + r))) →
    (∀ x, Real.exp (-(C₁ * (1 + r))) ≤ d.y x) →
      KernelStart d C r (-(2 * Real.log h)) ∧
        ∀ x z, Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ C * (1 + r) := by
  obtain ⟨M, hM⟩ : ∃ M, M = max CG C₁ := ⟨_, rfl⟩
  have hMG : CG ≤ M := hM ▸ le_max_left _ _
  have hM1 : C₁ ≤ M := hM ▸ le_max_right _ _
  refine ⟨M + 2, by linarith, ?_⟩
  intro l _ d h r hh _ hr hG hν hy
  have ht0 : (0 : ℝ) ≤ 1 + r := by linarith
  have hy0 : ∀ x, 0 < d.y x := fun x => (Real.exp_pos _).trans_le (hy x)
  have hmono : ExpKernel h ((M + 2) * (1 + r)) d.G :=
    hG.mono hh.le (mul_le_mul_of_nonneg_right (by linarith) ht0)
  refine ⟨⟨fun x z => ?_, fun x => ⟨hy0 x, ?_⟩⟩, fun x z => ?_⟩
  · have e : Real.exp (-(-(2 * Real.log h)) / 2) = h := by
      rw [neg_neg, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hh]
    rw [e, mul_assoc]
    exact hmono x z
  · calc d.y x ≤ ‖d.ν x‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
      _ ≤ Real.exp (C₁ * (1 + r)) := hν x
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) ht0)
  · have h1 : ‖d.G x z‖ ≤ Real.exp (M * (1 + r)) := by
      refine (hG x z).trans ((mul_le_of_le_one_right (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))).trans
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hMG ht0)))
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hh.le (Nat.cast_nonneg _))
    have h2 : 1 / d.y x ≤ Real.exp (M * (1 + r)) := by
      have h3 := one_div_le_one_div_of_le (Real.exp_pos _) (hy x)
      rw [Real.exp_neg, one_div (Real.exp _)⁻¹, inv_inv] at h3
      exact h3.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hM1 ht0))
    have h3 : 1 ≤ Real.exp (M * (1 + r)) :=
      Real.one_le_exp (mul_nonneg (hCG.trans hMG) ht0)
    have h4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h5 := Real.add_one_le_exp (1 : ℝ)
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith
    have hpos : 0 < 2 + (‖d.G x z‖ + 1 / d.y x) := by
      have := one_div_pos.2 (hy0 x)
      have := norm_nonneg (d.G x z)
      linarith
    have hle : 2 + (‖d.G x z‖ + 1 / d.y x) ≤ 4 * Real.exp (M * (1 + r)) := by linarith
    refine (Real.log_le_log hpos hle).trans ?_
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    linarith

/-- (24.3) [eq:G61] on an interval with signed blocks, for any subfamily: the state at the physical
time `r` of the operator `A − T_* + diag Z` at the size `u`. -/
theorem entranceCap_blocks (κ C₁ : ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C₁) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (l : ℕ) [NeZero l] (u h E r : ℝ) (Z : Site l → ℝ) (nl : ℕ) (cg : Fin nl → CellGrid l)
    (B : Fin nl → Matrix (Site l) (Site l) ℂ) (S : ∀ j, Finset (Fin (cg j).k₁ × Fin (cg j).k₂))
    (d : RespData l), 2 ≤ u → RestartScale l u h E → 60 * Real.log u ≤ r →
    PotForm (u ^ κ * h ^ 2) Z → SignedLayers h (u ^ κ) cg B →
    (Z, r - 2 * Real.log h) ∈ rootDomain' (Anderson2D.hopping l - blockSum cg B S) E (1 / u) →
    d = stateData' (Anderson2D.hopping l - blockSum cg B S) E (1 / u) (Z, r - 2 * Real.log h) →
    (∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (C₁ * (1 + r))) →
      KernelStart d C r (-(2 * Real.log h)) ∧
        ∀ x z, Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ C * (1 + r) := by
  obtain ⟨CG, hCG, HK⟩ := entranceCap_kernel (2 * κ) C₁ (mul_nonneg zero_le_two hκ) hC
  obtain ⟨C, hC1, HF⟩ := entranceCap_forms CG C₁ (zero_le_one.trans hCG) hC
  obtain ⟨_, _, Hm⟩ := blockSum_mass
  refine ⟨C, hC1, ?_⟩
  intro l _ u h E r Z nl cg B S d hu hs hr hZ hB hdom hd hcap
  have hh0 := hs.mesh.1
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hr0 : 0 ≤ r := le_trans (mul_nonneg (by norm_num) (Real.log_nonneg hu1)) hr
  have hpow : u ^ κ ≤ u ^ (2 * κ) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have hsq : (u ^ κ) ^ 2 = u ^ (2 * κ) := by rw [two_mul, Real.rpow_add hu0, sq]
  -- the matrix `−T_*`
  have hT := entrance_real_blocks hB S
  have hop : OpNormLe (-blockSum cg B S) (u ^ (2 * κ) * h ^ 2) := by
    have h1 := (Hm l h (u ^ κ) nl cg B S hh0 hs.mesh.2 (le_trans one_le_two hs.side) hB).1
    rw [hsq] at h1
    exact entrance_op_neg h1
  -- the state
  have hH : RealSym (Anderson2D.hopping l - blockSum cg B S) := by
    rw [sub_eq_add_neg]; exact entrance_real_add entrance_real_hop hT
  obtain ⟨ν, q, hq⟩ := hdom
  have hfield := (rootField_eq' hH hq (one_div_pos.2 hu0)).2
  have hβ : remVar (1 / u) (r - 2 * Real.log h) = h ^ 2 * Real.exp (-r) / u := by
    unfold remVar
    rw [show -(r - 2 * Real.log h) = -r + (Real.log h + Real.log h) by ring, Real.exp_add,
      Real.exp_add, Real.exp_log hh0]
    ring
  have hHZ : respHam' (Anderson2D.hopping l - blockSum cg B S) Z =
      respHam Z + -blockSum cg B S := by
    unfold respHam' respHam
    rw [sub_eq_add_neg, add_right_comm]
  have hdν : d.ν = ν := by
    rw [hd]
    simp only [stateData']
    exact hfield
  have hdG : d.G = (fieldPencil (respHam Z + -blockSum cg B S) E
      (h ^ 2 * Real.exp (-r) / u) ν)⁻¹ := by
    rw [hd]
    simp only [stateData', stateG']
    rw [hfield, hHZ, hβ]
  have hy0 : ∀ x, 0 < d.y x := fun x => by
    unfold RespData.y
    rw [hdν]
    exact hq.1.2.2 x
  have hνn : ∀ x, ‖d.ν x‖ ≤ Real.exp (C₁ * (1 + r)) := fun x => by
    have := hcap x
    have := one_div_pos.2 (hy0 x)
    linarith
  have hyl : ∀ x, Real.exp (-(C₁ * (1 + r))) ≤ d.y x := fun x => by
    have h1 : 1 / d.y x ≤ Real.exp (C₁ * (1 + r)) := by
      linarith [hcap x, norm_nonneg (d.ν x)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (hy0 x), ← one_div]
    exact h1
  have K := HK l u h E r (h ^ 2 * Real.exp (-r) / u) Z (-blockSum cg B S) ν hu hs hr rfl
    (entrance_pot_mono (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)) hZ) hT hop
    (entrance_range_blocks hB S hpow) (fun x => hdν ▸ hνn x) fun x => by
      have := hyl x
      unfold RespData.y at this
      rwa [hdν] at this
  exact HF l d h r hh0 hs.mesh.2 hr0 (hdG ▸ K.2) hνn hyl

end AndersonEdge
