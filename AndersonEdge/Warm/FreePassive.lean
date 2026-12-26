module

public import AndersonEdge.Warm.FreeRoot

/-!
# The free passive diagonals at the edge (§17.2)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### Elementary bounds -/

/-- `A u^k e^{−cu}` is eventually at most `ε` (§17.2, the grid error). -/
private lemma freePassive_eventually_exp (A k : ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, A * u ^ k * Real.exp (-(c * u)) ≤ ε := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k c hc).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const hε] with u hu
  rwa [mul_assoc, ← neg_mul]

/-- `Im F_n(z) ≤ 1/Im z` (§17.2, the passive diagonals). -/
private lemma freePassive_avg_im_le (L : ℕ) [NeZero L] (z : ℂ) (hz : 0 < z.im) :
    (freeGreenAvg L z).im ≤ 1 / z.im := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hdiag : freeGreenAvg L z = ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
      ∑ k : Site L, ((dispersion L k : ℂ) - z)⁻¹ := by
    have hc : ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((L : ℂ) ^ 2)⁻¹ := by simp
    rw [hc]
    rfl
  have h1 : ∀ k : Site L, (((dispersion L k : ℂ) - z)⁻¹).im ≤ 1 / z.im := fun k => by
    rw [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
    rw [div_le_div_iff₀ (by nlinarith [mul_self_nonneg (dispersion L k - z.re), mul_pos hz hz]) hz]
    nlinarith [mul_self_nonneg (dispersion L k - z.re)]
  have hcard : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  rw [hdiag, Complex.im_ofReal_mul, Complex.im_sum]
  calc ((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L, (((dispersion L k : ℂ) - z)⁻¹).im
      ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ _k : Site L, 1 / z.im :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h1 k) (by positivity)
    _ = 1 / z.im := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        field_simp

/-- The grid ratio `n x/|4 − z|^{1/2}` at height `x` is at least `u` once `u^{63} ≤ γn²`,
`x ≥ γ/8` and `|4 − z| ≤ 2γu + x` (§17.2). -/
private lemma freePassive_ratio {u γ x W : ℝ} {l : ℕ} (hu : 2 ≤ u) (hγ : 0 < γ)
    (hl : u ^ 63 ≤ γ * (l : ℝ) ^ 2) (hx : γ / 8 ≤ x) (hW : 0 < W) (hWx : W ≤ 2 * (γ * u) + x) :
    u ≤ (l : ℝ) * (x / Real.sqrt W) := by
  have hu0 : 0 ≤ u := by linarith
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hW' : W ≤ (16 * u + 1) * x := by
    have := mul_le_mul_of_nonneg_right (show γ ≤ 8 * x by linarith) hu0
    linarith
  have h256 : (256 : ℝ) ≤ u ^ 60 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu 60)
  have h1 : 8 * (u ^ 2 * (16 * u + 1)) ≤ γ * (l : ℝ) ^ 2 := by
    refine le_trans ?_ hl
    rw [show u ^ 63 = u ^ 60 * u ^ 3 by rw [← pow_add]]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h256 (pow_nonneg hu0 3))
    have h2 : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    have e : 8 * (u ^ 2 * (16 * u + 1)) = 128 * u ^ 3 + 8 * u ^ 2 := by ring
    linarith
  rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.2 hW)]
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hW.le]
  calc u ^ 2 * W ≤ u ^ 2 * ((16 * u + 1) * x) := mul_le_mul_of_nonneg_left hW' (sq_nonneg u)
    _ = x / 8 * (8 * (u ^ 2 * (16 * u + 1))) := by ring
    _ ≤ x / 8 * (γ * (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (l : ℝ) ^ 2 * (x * (γ / 8)) := by ring
    _ ≤ (l : ℝ) ^ 2 * x ^ 2 := by
      rw [pow_two x]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hx0) (sq_nonneg _)

/-! ### The free diagonals at every width -/

/-- The free diagonals of §17.2 at every width: `Im F_n(Re z₀ + iωη) ≤ CY` for `ω ≥ 1`, `η = γY`. -/
theorem edgeFree_passive (B B₀ : ℝ) (hB : 0 < B) (hB₀ : 40 < B₀) :
    ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧ ∀ᶠ u : ℝ in atTop,
    ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (l : ℕ) [NeZero l], Even l →
    u ^ 63 ≤ edgeVar M T * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ m : ℂ, FreeRoot l (4 - d) (edgeVar M T) m →
    ∀ w : ℝ, 1 ≤ w → (freeGreenAvg l
      ⟨(freeZ (edgeVar M T) (4 - d) m).re, w * (edgeVar M T * m.im)⟩).im ≤ C * m.im := by
  obtain ⟨d₀, C₁, hd₀, hd₀8, hC₁, hroot⟩ := edgeFree_root B B₀ hB hB₀
  obtain ⟨C₃, hC₃, htorus⟩ := edgeTorus_im_le
  obtain ⟨c, Ca, hc, hCa, hgrid⟩ := edgeGreen_sub_torus
  refine ⟨d₀, 8 * (C₃ + 2), hd₀, by positivity, ?_⟩
  filter_upwards [hroot, edgeParams_facts B hB,
    freePassive_eventually_exp (32 * Ca) (4 * B + 1) hc one_pos,
    Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < 1 / (16 * C₁) by positivity),
    eventually_ge_atTop (32 * C₁), eventually_ge_atTop (2 : ℝ)]
    with u hur hfacts hexp hlog hu32 hu2
  intro M T d hP l _ heven hlow hup m hm w hw
  have hu0 : 0 < u := by linarith
  obtain ⟨m', hm', h18, -, hre, hlo, hhi⟩ := hur M T d hP l heven hlow hup
  have hP8 : EdgeParams B (1 / 8) u M T d :=
    ⟨hP.1, hP.2.1, hP.2.2.1.trans hd₀8, hP.2.2.2⟩
  obtain ⟨-, hγ, hγu, -, hinv⟩ := hfacts M T d hP8
  obtain rfl := freeRoot_unique l (4 - d) (edgeVar M T) hγ hm' hm
  have hd8 : d ≤ 1 / 8 := hP8.2.2.1
  obtain ⟨γ, hγdef⟩ : ∃ γ, γ = edgeVar M T := ⟨_, rfl⟩
  rw [← hγdef] at hγ hγu hinv hlow hlo hhi ⊢
  have hα : (freeZ γ (4 - d) m').re = 4 - d + γ * m'.re := by simp [freeZ]
  obtain ⟨α, hαdef⟩ : ∃ α, α = (freeZ γ (4 - d) m').re := ⟨_, rfl⟩
  rw [← hαdef] at hlo hhi hα ⊢
  obtain ⟨x, hxdef⟩ : ∃ x, x = w * (γ * m'.im) := ⟨_, rfl⟩
  rw [← hxdef]
  have hxγ : γ / 8 ≤ x := by
    have h1 : γ * (1 / 8) ≤ γ * m'.im := mul_le_mul_of_nonneg_left h18 hγ.le
    have h2 : γ * m'.im ≤ x :=
      hxdef ▸ le_mul_of_one_le_left (le_trans (by positivity) h1) hw
    linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hxγ
  have hα1 : |α - 4| ≤ 1 / 4 := by
    have hγ1 : γ ≤ γ * u := le_mul_of_one_le_right hγ.le (by linarith)
    have hlogu : C₁ * (2 + Real.log u) ≤ u / 8 := by
      have h1 : Real.log u ≤ 1 / (16 * C₁) * u := by
        have := (Real.le_norm_self _).trans hlog
        rwa [id, Real.norm_of_nonneg hu0.le] at this
      have h2 := mul_le_mul_of_nonneg_left h1 hC₁.le
      have e : C₁ * (1 / (16 * C₁) * u) = u / 16 := by field_simp
      linarith
    have h3 : γ * |m'.re| ≤ 1 / 8 := by
      have h4 := mul_le_mul_of_nonneg_left (hre.trans hlogu) hγ.le
      have e : γ * (u / 8) = γ * u / 8 := by ring
      linarith
    have h5 : -(γ * m'.re) ≤ γ * |m'.re| := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) hγ.le
    have h6 : 0 ≤ γ * u := by positivity
    rw [abs_le]
    constructor <;> linarith
  have hC : C₃ + 2 ≤ 8 * (C₃ + 2) * m'.im := by
    have := mul_le_mul_of_nonneg_left h18 (show (0 : ℝ) ≤ 8 * (C₃ + 2) by positivity)
    linarith
  refine le_trans ?_ hC
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨α, x⟩ := ⟨_, rfl⟩
  rw [← hz]
  have hzre : z.re = α := by rw [hz]
  have hzim : z.im = x := by rw [hz]
  by_cases hx2 : x ≤ 1 / 2
  · have hre4 : ((4 : ℂ) - z).re = 4 - α := by simp [hzre]
    have him4 : ((4 : ℂ) - z).im = -x := by simp [hzim]
    have hα4 : 0 ≤ 4 - α := le_trans (by positivity) hlo
    have hW : ‖(4 : ℂ) - z‖ ≤ 4 - α + x := by
      have h := Complex.norm_le_abs_re_add_abs_im ((4 : ℂ) - z)
      rwa [hre4, him4, abs_neg, abs_of_nonneg hα4, abs_of_pos hx0] at h
    have hW0 : 0 < ‖(4 : ℂ) - z‖ := by
      refine norm_pos_iff.2 fun h => ?_
      rw [h, Complex.zero_im] at him4
      linarith
    have hW1 : ‖(4 : ℂ) - z‖ ≤ 1 := by
      have := (abs_le.1 hα1).1
      linarith
    have hratio := freePassive_ratio hu2 hγ hlow hxγ hW0 (hW.trans (by linarith))
    have h := hgrid l z (hzim ▸ hx0) hW1 (hzim ▸ le_trans (by linarith) hratio)
    rw [hzim] at h
    have hxinv : Ca / x ≤ 32 * Ca * u ^ (4 * B + 1) := by
      have h1 : x⁻¹ ≤ (γ / 8)⁻¹ := inv_anti₀ (by positivity) hxγ
      have h2 : (γ / 8)⁻¹ = 8 * γ⁻¹ := by rw [inv_div, div_eq_mul_inv]
      have h3 : x⁻¹ ≤ 32 * u ^ (4 * B + 1) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hCa.le
      rw [div_eq_mul_inv]
      exact h4.trans_eq (by ring)
    have herr : ‖freeGreenAvg l z - freeTorusAvg z‖ ≤ 1 := by
      refine h.trans (le_trans ?_ hexp)
      refine mul_le_mul hxinv (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      exact neg_le_neg (mul_le_mul_of_nonneg_left hratio hc.le)
    have h1 : (freeTorusAvg z).im ≤ C₃ :=
      htorus z (hzim ▸ hx0) (hzre ▸ hα1.trans (by norm_num))
    have h2 : (freeGreenAvg l z - freeTorusAvg z).im ≤ 1 :=
      (Complex.im_le_norm _).trans herr
    rw [Complex.sub_im] at h2
    linarith
  · have h1 := freePassive_avg_im_le l z (hzim ▸ hx0)
    rw [hzim] at h1
    have h2 : 1 / x ≤ 2 := by
      rw [div_le_iff₀ hx0]
      linarith
    linarith

/-! ### The state at time zero -/

/-- The passive diagonal of the state at time zero is `Im F_n(Re z₀ + iωη)/Y` (§17.2, §18.1). -/
theorem clData_zero_passive {L : ℕ} [NeZero L] {u γ E : ℝ} {m : ℂ} (hu : 0 < u) (hγ : 0 < γ)
    (hm : 0 < m.im) (h : FreeRoot L E γ m) (w : ℝ) (hw : 1 ≤ w) (x : Site L) :
    let d := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    (passiveN d.C w x x).re / (d.m * d.mass x) =
      (freeGreenAvg L ⟨(freeZ γ E m).re, w * (γ * m.im)⟩).im / m.im := by
  intro d
  have hη : 0 < γ * m.im := mul_pos hγ hm
  have hηc : ((γ * m.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hz₀ : (freeZ γ E m).im ≠ 0 := ne_of_gt h.1
  have hz₀im : (freeZ γ E m).im = γ * m.im := by simp [freeZ]
  obtain ⟨zw, hzw⟩ : ∃ zw : ℂ, zw = ⟨(freeZ γ E m).re, w * (γ * m.im)⟩ := ⟨_, rfl⟩
  rw [← hzw]
  have hzwim : zw.im ≠ 0 := by
    rw [hzw]
    exact (mul_pos (lt_of_lt_of_le one_pos hw) hη).ne'
  have hzw_eq : zw = freeZ γ E m + Complex.I * ((w - 1 : ℝ) : ℂ) * ((γ * m.im : ℝ) : ℂ) := by
    rw [hzw]
    apply Complex.ext
    · simp
    · simp [hz₀im]
      ring
  have K : ∀ z : ℂ, z.im ≠ 0 →
      (hopping L - z • (1 : Matrix (Site L) (Site L) ℂ)) * freeKernel L z = 1 :=
    fun z hz => hopping_sub_smul_mul_freeKernel z hz
  have K' : ∀ z : ℂ, z.im ≠ 0 →
      freeKernel L z * (hopping L - z • (1 : Matrix (Site L) (Site L) ℂ)) = 1 :=
    fun z hz => mul_eq_one_comm.1 (K z hz)
  have hpencil : fieldPencil (respHam (0 : Site L → ℝ)) E (remVar γ 0) (fun _ => m) =
      hopping L - freeZ γ E m • (1 : Matrix (Site L) (Site L) ℂ) := by
    have h0 : respHam (0 : Site L → ℝ) = hopping L := by simp [respHam]
    have h1 : remVar γ 0 = γ := by simp [remVar]
    have h2 : diagonal (fun _ : Site L => m) = m • (1 : Matrix (Site L) (Site L) ℂ) :=
      (smul_one_eq_diagonal m).symm
    rw [fieldPencil, h0, h1, h2, smul_smul, freeZ, add_smul, sub_sub]
  have hmne : m.im ≠ 0 := hm.ne'
  have hy : ∀ a : Site L, d.y a = 1 := fun a => by
    change (m / (m.im : ℂ)).im = 1
    rw [Complex.div_ofReal_im, div_self hmne]
  have hβ : d.β = m.im ^ 2 * γ := by
    change m.im ^ 2 * remVar γ 0 = m.im ^ 2 * γ
    simp [remVar]
  have hG : d.G = ((m.im⁻¹ : ℝ) : ℂ) • freeKernel L (freeZ γ E m) := by
    change ((m.im⁻¹ : ℝ) : ℂ) •
      (fieldPencil (respHam (0 : Site L → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ = _
    rw [hpencil, Matrix.inv_eq_right_inv (K _ hz₀)]
  have hC : d.C = ((γ * m.im : ℝ) : ℂ) • freeKernel L (freeZ γ E m) := by
    ext a b
    have e : (d.β : ℂ) * ((m.im⁻¹ : ℝ) : ℂ) = ((γ * m.im : ℝ) : ℂ) := by
      have e' : m.im ^ 2 * γ * m.im⁻¹ = γ * m.im := by field_simp
      rw [hβ, ← Complex.ofReal_mul, e']
    simp only [RespData.C, Matrix.of_apply, hy, Real.sqrt_one, Complex.ofReal_one, mul_one, hG,
      Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, e]
  have hCinv : d.C⁻¹ = ((γ * m.im : ℝ) : ℂ)⁻¹ •
      (hopping L - freeZ γ E m • (1 : Matrix (Site L) (Site L) ℂ)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hC, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hηc, one_smul,
      K' _ hz₀]
  have hpass : passiveC d.C w = ((γ * m.im : ℝ) : ℂ) • freeKernel L zw := by
    have e : d.C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site L) (Site L) ℂ) =
        ((γ * m.im : ℝ) : ℂ)⁻¹ • (hopping L - zw • (1 : Matrix (Site L) (Site L) ℂ)) := by
      have es : ((γ * m.im : ℝ) : ℂ)⁻¹ * zw =
          ((γ * m.im : ℝ) : ℂ)⁻¹ * freeZ γ E m + Complex.I * ((w - 1 : ℝ) : ℂ) := by
        have e1 : ((γ * m.im : ℝ) : ℂ)⁻¹ *
            (Complex.I * ((w - 1 : ℝ) : ℂ) * ((γ * m.im : ℝ) : ℂ)) =
            Complex.I * ((w - 1 : ℝ) : ℂ) := by
          rw [mul_comm (Complex.I * _), inv_mul_cancel_left₀ hηc]
        rw [hzw_eq, mul_add, e1]
      rw [hCinv, smul_sub, smul_sub, smul_smul, smul_smul, es, add_smul, sub_sub]
    refine Matrix.inv_eq_right_inv ?_
    rw [e, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hηc, one_smul, K _ hzwim]
  have hN : (passiveN d.C w x x).re = γ * m.im * (freeGreenAvg L zw).im := by
    have hxx : passiveC d.C w x x = ((γ * m.im : ℝ) : ℂ) * freeGreenAvg L zw := by
      rw [hpass, Matrix.smul_apply, smul_eq_mul, freeKernel_diag]
    have e : passiveN d.C w x x = (((γ * m.im * (freeGreenAvg L zw).im : ℝ)) : ℂ) := by
      rw [passiveN, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, hxx,
        smul_eq_mul, Complex.star_def, Complex.sub_conj, Complex.im_ofReal_mul]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      push_cast
      field_simp
    rw [e, Complex.ofReal_re]
  have hmass : d.m * d.mass x = γ * m.im * m.im := by
    have hm' : d.m = u / m.im := rfl
    have hum : u / m.im ≠ 0 := (div_pos hu hm).ne'
    rw [RespData.mass, RespData.h, hy, hβ, hm', one_pow, mul_one, mul_div_cancel₀ _ hum]
    ring
  rw [hN, hmass, mul_div_mul_left _ _ hη.ne']

/-- All passive diagonals of the state at time zero are at most `C` (§18.1, the start). -/
theorem edgeStart_passive {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ} (hc : 0 < c)
    (hu : 0 < u) (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) :
    PassiveDiagLine (clData (l := L) E u γ m.im (0, 0) (fun _ => m)) C := by
  intro w hw x
  have hm : 0 < m.im := lt_of_lt_of_le hc h.free.im_ge
  have hγ : 0 < γ := h.base.1
  have hroot : FreeRoot L E γ m := h.base.2.2.2.2.2.2.2.2
  rw [clData_zero_passive hu hγ hm hroot w hw x, div_le_iff₀ hm]
  exact h.free.passive w hw

end AndersonEdge
