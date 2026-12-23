module

public import Anderson2D.Stage.FixedShiftSample

/-!
# Fixed shifts at a state

The one-state bounds of §14.3 of Proposition 8 [wa:prop]: the two lines of (14.2) [wa:ordinary] from
the fixed-shift bounds of (14.8) [wa:fixed], and the size of the drift of the shifted resolvents.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

section Facts

variable {l : ℕ} [NeZero l]

/-- The state inputs of the fixed-shift bounds: a positive solution with `|y − 1| ≤ η ≤ 1/50`. -/
def fixed_Near (d : RespData l) (η : ℝ) : Prop :=
  RootState d ∧ 0 ≤ η ∧ η ≤ 1 / 50 ∧ ∀ x, |d.y x - 1| ≤ η

private theorem fs_near_y {d : RespData l} {η : ℝ} (h : fixed_Near d η) (x : Site l) :
    49 / 50 ≤ d.y x ∧ d.y x ≤ 51 / 50 := by
  have h1 := abs_le.1 (h.2.2.2 x)
  have h2 := h.2.2.1
  constructor <;> linarith

/-- The widths `βy + v` are near `β + v`. -/
theorem fixed_width {d : RespData l} {η : ℝ} (h : fixed_Near d η) {v : ℝ} (hv : 0 ≤ v)
    (x : Site l) : |d.β * d.y x + v - (d.β + v)| ≤ η * (d.β + v) := by
  have hβ := h.1.1
  rw [show d.β * d.y x + v - (d.β + v) = d.β * (d.y x - 1) by ring, abs_mul, abs_of_pos hβ]
  have h1 := h.2.2.2 x
  have h2 := h.2.1
  nlinarith [mul_nonneg h2 hv, mul_le_mul_of_nonneg_left h1 hβ.le]

private theorem fs_width_w {d : RespData l} {η : ℝ} (h : fixed_Near d η) {w : ℝ} (hw : 0 < w)
    (x : Site l) : |w * (d.β * d.y x) - w * d.β| ≤ η * (w * d.β) := by
  have hβ := h.1.1
  rw [show w * (d.β * d.y x) - w * d.β = w * d.β * (d.y x - 1) by ring, abs_mul,
    abs_of_pos (mul_pos hw hβ), mul_comm]
  exact mul_le_mul_of_nonneg_right (h.2.2.2 x) (mul_pos hw hβ).le

/-- A lower bound of the widths `βy + v`. -/
theorem fixed_width_ge {d : RespData l} {η : ℝ} (h : fixed_Near d η) (v : ℝ)
    (x : Site l) : d.β / 2 + v ≤ d.β * d.y x + v := by
  have hβ := h.1.1
  have := (fs_near_y h x).1
  nlinarith

/-- The form bound at a larger shift. -/
theorem fixed_form_shift {d : RespData l} {η : ℝ} (h : fixed_Near d η) {v v' T : ℝ}
    (hv : 0 ≤ v) (hvv : v ≤ v') (hT : fixed_Form (fixed_G d v) T) :
    fixed_Form (fixed_G d v') ((d.β + v') / (d.β + v) * (1 + 18 * η) * T) :=
  fixed_form_near (fixed_res h.1 hv) (fixed_res h.1 (hv.trans hvv))
    (by linarith [h.1.1]) (by linarith) h.2.1 h.2.2.1 (fixed_width h hv)
    (fixed_width h (hv.trans hvv)) hT

/-- The passive bound at the width `ω` from the shift `v` with `β + v ≤ ωβ`. -/
theorem fixed_passive_le {d : RespData l} {η : ℝ} (h : fixed_Near d η) {v w T : ℝ}
    (hv : 0 ≤ v) (hw : 1 ≤ w) (hvw : d.β + v ≤ w * d.β) (hT0 : 0 ≤ T)
    (hT : fixed_Form (fixed_G d v) T) :
    MixLe d.mass (passiveN d.C w)
      (Real.sqrt (d.m * d.β) * (w * d.β / (d.β + v) * (1 + 18 * η) * T)) := by
  obtain ⟨G, hG, hN⟩ := fixed_passive h.1 hw
  have hβ := h.1.1
  have hκ : 0 < d.m * d.β := mul_pos h.1.2.1 hβ
  have h1 := fixed_form_near (fixed_res h.1 hv) hG (by linarith) hvw h.2.1 h.2.2.1
    (fixed_width h hv) (fs_width_w h (by linarith)) hT
  have hy := fixed_y_pos h.1
  have h0 : 0 ≤ w * d.β / (d.β + v) * (1 + 18 * η) * T :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by linarith) hβ.le) (by linarith))
      (by linarith [h.2.1])) hT0
  rw [hN, fixed_mixLe_iff hκ (fixed_r_pos hβ hy) (fixed_mass hβ h.1.2.1 hy) _
    (mul_nonneg (Real.sqrt_nonneg _) h0), mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hκ).ne']
  exact fixed_imPart_of_form hG h1

/-- The form bound at the shift `v` from the passive bound at the width `ω` with `ωβ ≤ β + v`. -/
theorem fixed_form_passive {d : RespData l} {η : ℝ} (h : fixed_Near d η) {v w t : ℝ}
    (hv : 0 ≤ v) (hw : 1 ≤ w) (hvw : w * d.β ≤ d.β + v) (ht : 0 ≤ t)
    (hT : MixLe d.mass (passiveN d.C w) t) :
    fixed_Form (fixed_G d v)
      ((d.β + v) / (w * d.β) * (1 + 18 * η) * (t / Real.sqrt (d.m * d.β))) := by
  obtain ⟨G, hG, hN⟩ := fixed_passive h.1 hw
  have hβ := h.1.1
  have hκ : 0 < d.m * d.β := mul_pos h.1.2.1 hβ
  have hy := fixed_y_pos h.1
  rw [hN, fixed_mixLe_iff hκ (fixed_r_pos hβ hy) 
    (fixed_mass hβ h.1.2.1 hy) _ ht] at hT
  exact fixed_form_near hG (fixed_res h.1 hv) (mul_pos (by linarith) hβ) hvw h.2.1
    h.2.2.1 (fs_width_w h (by linarith)) (fixed_width h hv) (fixed_form_of_imPart hT)

/-- The diagonal of the shifted resolvents from the passive diagonals of §14.2. -/
theorem fixed_diag {d : RespData l} {η Cp : ℝ} (h : fixed_Near d η)
    (hp : PassiveDiagLine d Cp) {v : ℝ} (hv : 0 ≤ v) (x : Site l) :
    (fixed_G d v x x).im ≤ 2 * Cp := by
  have hβ := h.1.1
  have hw : 1 ≤ 1 + v / d.β := by have := div_nonneg hv hβ.le; linarith
  obtain ⟨G, hG, hN⟩ := fixed_passive h.1 hw
  have hwβ : (1 + v / d.β) * d.β = d.β + v := by field_simp
  have hy := fixed_y_pos h.1 x
  have hyb := fs_near_y h x
  have h1 := hp _ hw x
  have e1 : (passiveN d.C (1 + v / d.β) x x).re = d.β * d.y x * (G x x).im := by
    rw [hN]
    simp only [mul_diagonal, diagonal_mul, fixed_imPart_diag]
    have : ((fixed_r d x : ℝ) : ℂ) * (((G x x).im : ℝ) : ℂ) * ((fixed_r d x : ℝ) : ℂ) =
        ((fixed_r d x * fixed_r d x * (G x x).im : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re, fixed_r, Real.mul_self_sqrt (mul_pos hβ hy).le]
  have e2 : d.m * d.mass x = d.β * d.y x ^ 2 := by
    rw [RespData.mass, RespData.h]
    have := h.1.2.1.ne'
    field_simp
  rw [e1, e2, div_le_iff₀ (by positivity)] at h1
  have h2 : (G x x).im ≤ Cp * d.y x := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hβ hy)
    linarith
  have h3 := fixed_res_near hG (fixed_res h.1 hv) (B := (1 + v / d.β) * d.β)
    (B' := d.β + v) (by rw [hwβ]; linarith) hwβ.le h.2.1 h.2.2.1 (fs_width_w h (by linarith))
    (fixed_width h hv) (Pi.single x 1)
  have e : ∀ M : Matrix (Site l) (Site l) ℂ,
      star (Pi.single x (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single x 1) = M x x := fun M => by
    rw [← Pi.single_star, star_one]; simp
  rw [e, e, hwβ, div_self (by linarith : (d.β + v) ≠ 0), one_mul] at h3
  have h4 : 0 ≤ (G x x).im := by
    have := fixed_res_im hG (Pi.single x 1)
    rw [e] at this
    rw [this]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hG.2.1 a).le (sq_nonneg _)
  have hC : 0 ≤ Cp := by
    by_contra hneg
    nlinarith
  calc (fixed_G d v x x).im ≤ (1 + 18 * η) * (G x x).im := h3
    _ ≤ (1 + 18 * (1 / 50)) * (Cp * (51 / 50)) := by
        refine mul_le_mul (by linarith [h.2.2.1]) (h2.trans
          (mul_le_mul_of_nonneg_left hyb.2 hC)) h4 (by norm_num)
    _ ≤ 2 * Cp := by nlinarith

/-- The rows of the shifted resolvents. -/
theorem fixed_row {d : RespData l} {η I₀ : ℝ} (h : fixed_Near d η) {v b₀ : ℝ}
    (hv : 0 ≤ v) (hb₀ : 0 < b₀) (hb : b₀ ≤ d.β / 2 + v)
    (hI : ∀ x, (fixed_G d v x x).im ≤ I₀) (x : Site l) :
    ∑ z, ‖fixed_G d v x z‖ ^ 2 ≤ I₀ / b₀ :=
  (fixed_res_row (fixed_res h.1 hv) hb₀
    (fun x => hb.trans (fixed_width_ge h v x)) x).trans
    (div_le_div_of_nonneg_right (hI x) hb₀.le)

/-- The mixed norm of the shifted resolvents from those of their imaginary parts, by the dyadic
steps `G^v − G^{2v} = −iv G^vG^{2v}`. -/
theorem fixed_full {d : RespData l} {η : ℝ} (h : fixed_Near d η) {vlo vhi T : ℝ}
    (hvlo : 0 < vlo) (hvhi : 0 < vhi) (hT0 : 0 ≤ T)
    (hT : ∀ v ∈ dyadGrid vlo vhi, fixed_Form (fixed_G d v) T) :
    ∀ (n : ℕ), ∀ v ∈ dyadGrid vlo vhi, vhi < v * 2 ^ (n + 1) →
      fixed_Mix (fixed_G d v) (n * T + 2 / vhi) := by
  have hbase : ∀ v ∈ dyadGrid vlo vhi, vhi < 2 * v →
      fixed_Mix (fixed_G d v) (2 / vhi) := fun v hv hlt => by
    have hv0 : 0 < v := hvlo.trans_le hv.choose_spec.2.1
    have h1 : fixed_Mix (fixed_G d v) v⁻¹ :=
      fixed_mix_of_op (by positivity) (fixed_res_op (fixed_res h.1 hv0.le) hv0
        fun x => by have := fixed_width_ge h v x; have := h.1.1; linarith)
    refine fixed_mix_mono h1 ?_
    rw [inv_eq_one_div, div_le_div_iff₀ hv0 hvhi]; linarith
  intro n
  induction n with
  | zero => intro v hv hlt; simpa using hbase v hv (by simpa [mul_comm] using hlt)
  | succ n ih =>
    intro v hv hlt
    have hv0 : 0 < v := hvlo.trans_le hv.choose_spec.2.1
    rcases lt_or_ge vhi (2 * v) with hc | hc
    · refine fixed_mix_mono (hbase v hv hc) ?_
      have : 0 ≤ ((n + 1 : ℕ) : ℝ) * T := by positivity
      linarith
    · have hv2 : 2 * v ∈ dyadGrid vlo vhi := by
        obtain ⟨e, he, h1, h2⟩ := hv
        refine ⟨e + 1, ?_, by linarith, hc⟩
        rw [zpow_add₀ (by norm_num), zpow_one, ← he, mul_comm]
      have h1 := ih _ hv2 (by rw [pow_succ] at hlt; linarith)
      have r1 := fixed_res h.1 hv0.le
      have r2 := fixed_res h.1 (by linarith : 0 ≤ 2 * v)
      have hW : ∀ f : Site l → ℂ, ∑ a, ‖((diagonal fun x => Complex.I *
          (((d.β * d.y x + v) - (d.β * d.y x + 2 * v) : ℝ) : ℂ)) *ᵥ f) a‖ ^ 2 ≤
          v ^ 2 * ∑ a, ‖f a‖ ^ 2 := by
        refine fixed_diag_op fun x => ?_
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          show d.β * d.y x + v - (d.β * d.y x + 2 * v) = -v by ring, abs_neg, abs_of_pos hv0]
      have h2 := fixed_mix_sandwich r2 r1 (b₀ := 2 * v) (b₀' := v) (by linarith) hv0
        (fun x => by have := fixed_width_ge h (2 * v) x; have := h.1.1; linarith)
        (fun x => by have := fixed_width_ge h v x; have := h.1.1; linarith) hT0 hT0 hv0.le
        (hT _ hv2) (hT _ hv) hW
      rw [← fixed_res_sub r2 r1] at h2
      have h3 : v * (Real.sqrt (T / (2 * v)) * Real.sqrt (T / v)) ≤ T := by
        have h4 : Real.sqrt (T / (2 * v)) ≤ Real.sqrt (T / v) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hT0 hv0 (by linarith))
        calc _ ≤ v * (Real.sqrt (T / v) * Real.sqrt (T / v)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)) hv0.le
          _ = T := by rw [Real.mul_self_sqrt (by positivity)]; field_simp
      have h5 := fixed_mix_add h1 h2
      rw [add_sub_cancel] at h5
      refine fixed_mix_mono h5 ?_
      push_cast
      linarith

/-- The kernel `|G^v|²` on square-summable weights at a positive shift. -/
theorem fixed_sq_shift {d : RespData l} {η I₀ : ℝ} (h : fixed_Near d η) {v : ℝ}
    (hv : 0 < v) (hI : ∀ x, (fixed_G d v x x).im ≤ I₀) (g : Site l → ℝ) :
    ∑ z, (∑ a, ‖fixed_G d v z a‖ ^ 2 * g a) ^ 2 ≤ (I₀ / v) ^ 2 * ∑ a, g a ^ 2 := by
  have hrow := fixed_row h hv.le hv (by linarith [h.1.1]) hI
  have hsym : ∀ x z, fixed_G d v x z = fixed_G d v z x := fun x z =>
    congrFun (congrFun (fixed_res_symm (fixed_res h.1 hv.le)) z) x
  have h0 : 0 ≤ I₀ / v := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hrow 0)
  calc ∑ z, (∑ a, ‖fixed_G d v z a‖ ^ 2 * g a) ^ 2 ≤
        ∑ z, (I₀ / v) * ∑ a, ‖fixed_G d v z a‖ ^ 2 * g a ^ 2 := by
        refine Finset.sum_le_sum fun z _ => ?_
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖fixed_G d v z a‖)
          fun a => ‖fixed_G d v z a‖ * g a
        have e : ∀ a, ‖fixed_G d v z a‖ * (‖fixed_G d v z a‖ * g a) =
          ‖fixed_G d v z a‖ ^ 2 * g a := fun a => by ring
        simp only [e, mul_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (hrow z) (Finset.sum_nonneg fun a _ =>
          mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ = (I₀ / v) * ∑ a, (∑ z, ‖fixed_G d v a z‖ ^ 2) * g a ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => by rw [hsym]
    _ ≤ (I₀ / v) * ∑ a, (I₀ / v) * g a ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_right (hrow a) (sq_nonneg _)) h0
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The kernel `|G|²` on square-summable weights from the smoothing bound of (14.2)
[wa:ordinary]. -/
theorem fixed_sq_zero {d : RespData l} {η CP e S₁ S₂ : ℝ} (h : fixed_Near d η)
    (hCP : 0 ≤ CP) (he : 0 ≤ e)
    (hsm : ∀ f : Site l → ℝ, fieldNorm 2 d.mass (pKer d *ᵥ f) ≤
      CP * fieldNorm 1 d.mass f + e * fieldNorm 2 d.mass f)
    {g : Site l → ℝ} (hg : ∀ a, 0 ≤ g a) (h1 : ∑ a, g a ≤ S₁) (hS₂ : 0 ≤ S₂)
    (h2 : ∑ a, g a ^ 2 ≤ S₂ ^ 2) :
    ∑ z, (∑ a, ‖fixed_G d 0 z a‖ ^ 2 * g a) ^ 2 ≤
      (2 / d.β * (CP * (Real.sqrt (d.β / d.m) * S₁) + e * S₂)) ^ 2 := by
  have hβ := h.1.1
  have hm := h.1.2.1
  have hy := fixed_y_pos h.1
  have hyb := fs_near_y h
  set τ := d.β / d.m with hτ
  have hτ0 : 0 < τ := div_pos hβ hm
  have hcm : ∀ x, d.mass x = τ * d.y x ^ 2 := fun x => rfl
  have hS₁ : 0 ≤ S₁ := (Finset.sum_nonneg fun a _ => hg a).trans h1
  -- the kernel
  have hker : ∀ z a, ‖fixed_G d 0 z a‖ ^ 2 ≤ 21 / 20 / d.β * pKer d z a := fun z a => by
    have e1 : pKer d z a = d.β * (d.y a / d.y z) * ‖d.G z a‖ ^ 2 := by
      have hC : ‖d.C z a‖ ^ 2 = d.β ^ 2 * d.y z * d.y a * ‖d.G z a‖ ^ 2 := by
        simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          sq_abs, Real.sq_sqrt (hy _).le]
        ring
      simp only [pKer, of_apply, RespData.P, RespData.D]
      rw [hC, RespData.mass, RespData.mass, RespData.h]
      have := (hy a).ne'; have := (hy z).ne'
      field_simp
    rw [fixed_G_zero h.1, e1]
    have h3 : 20 / 21 ≤ d.y a / d.y z := by
      rw [le_div_iff₀ (hy z)]
      have := (hyb a).1; have := (hyb z).2; linarith
    have h4 : 0 ≤ ‖d.G z a‖ ^ 2 := sq_nonneg _
    calc ‖d.G z a‖ ^ 2 = 21 / 20 * (20 / 21) * ‖d.G z a‖ ^ 2 := by ring
      _ ≤ 21 / 20 * (d.y a / d.y z) * ‖d.G z a‖ ^ 2 := by gcongr
      _ = _ := by field_simp
  set Pg := pKer d *ᵥ g with hPg
  have hsum : ∀ z, ∑ a, ‖fixed_G d 0 z a‖ ^ 2 * g a ≤ 21 / 20 / d.β * Pg z := fun z => by
    rw [hPg, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hker z a) (hg a)
  -- the field norms
  have hy2 : ∀ x, 24 / 25 ≤ d.y x ^ 2 ∧ d.y x ^ 2 ≤ 21 / 20 := fun x => by
    have := hyb x
    constructor <;> nlinarith
  have n2 : ∀ f : Site l → ℝ, fieldNorm 2 d.mass f = Real.sqrt (∑ x, d.mass x * f x ^ 2) :=
    fun f => by
      rw [fieldNorm, Real.sqrt_eq_rpow]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by rw [Real.rpow_two, sq_abs]
  have f1 : fieldNorm 1 d.mass g ≤ 21 / 20 * τ * S₁ := by
    have : fieldNorm 1 d.mass g = ∑ x, d.mass x * g x := by
      rw [fieldNorm, div_one, Real.rpow_one]
      exact Finset.sum_congr rfl fun x _ => by rw [Real.rpow_one, abs_of_nonneg (hg x)]
    rw [this]
    calc ∑ x, d.mass x * g x ≤ ∑ x, 21 / 20 * τ * g x := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (hg x)
          rw [hcm]; have := (hy2 x).2; nlinarith
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have f2 : fieldNorm 2 d.mass g ≤ Real.sqrt (21 / 20 * τ) * S₂ := by
    rw [n2]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc ∑ x, d.mass x * g x ^ 2 ≤ ∑ x, 21 / 20 * τ * g x ^ 2 := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [hcm]; have := (hy2 x).2; nlinarith
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hs1 : Real.sqrt (21 / 20 * τ) ≤ 21 / 20 * Real.sqrt τ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hτ0.le]; nlinarith
  have hs2 : 9 / 10 * Real.sqrt τ * Real.sqrt (∑ x, Pg x ^ 2) ≤ fieldNorm 2 d.mass Pg := by
    rw [n2]
    refine Real.le_sqrt_of_sq_le ?_
    have h0 : 0 ≤ ∑ x, Pg x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow, mul_pow, Real.sq_sqrt hτ0.le, Real.sq_sqrt h0, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [hcm]; have := (hy2 x).1; nlinarith
  have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ0.le
  have hsτ : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ0
  have hmain : Real.sqrt (∑ x, Pg x ^ 2) ≤ 7 / 6 * (CP * (Real.sqrt τ * S₁) + e * S₂) := by
    have h3 := hs2.trans (hsm g)
    have h4 : CP * fieldNorm 1 d.mass g + e * fieldNorm 2 d.mass g ≤
        CP * (21 / 20 * τ * S₁) + e * (21 / 20 * Real.sqrt τ * S₂) := by
      refine add_le_add (mul_le_mul_of_nonneg_left f1 hCP) (mul_le_mul_of_nonneg_left
        (f2.trans (mul_le_mul_of_nonneg_right hs1 hS₂)) he)
    have h5 : 9 / 10 * Real.sqrt τ * Real.sqrt (∑ x, Pg x ^ 2) ≤
        Real.sqrt τ * (21 / 20 * (CP * (Real.sqrt τ * S₁) + e * S₂)) := by
      refine (h3.trans h4).trans (le_of_eq ?_)
      nth_rewrite 1 [← hsq]; ring
    have h6 : 9 / 10 * Real.sqrt (∑ x, Pg x ^ 2) ≤
        21 / 20 * (CP * (Real.sqrt τ * S₁) + e * S₂) := by
      refine le_of_mul_le_mul_left ?_ hsτ
      linarith
    linarith
  have hPg0 : ∀ z, 0 ≤ ∑ a, ‖fixed_G d 0 z a‖ ^ 2 * g a := fun z =>
    Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (hg a)
  have hR : 0 ≤ CP * (Real.sqrt τ * S₁) + e * S₂ := by positivity
  calc ∑ z, (∑ a, ‖fixed_G d 0 z a‖ ^ 2 * g a) ^ 2 ≤ ∑ z, (21 / 20 / d.β * Pg z) ^ 2 :=
        Finset.sum_le_sum fun z _ => pow_le_pow_left₀ (hPg0 z) (hsum z) 2
    _ = (21 / 20 / d.β * Real.sqrt (∑ x, Pg x ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ (21 / 20 / d.β * (7 / 6 * (CP * (Real.sqrt τ * S₁) + e * S₂))) ^ 2 := by gcongr
    _ ≤ _ := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hR
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by norm_num) hβ.le

/-- The two mixed bounds of (14.2) [wa:ordinary] from fixed-shift ratios at most `3/4`. -/
theorem fixed_mixedLines {d : RespData l} {η 𝔟 A CP vlo vhi T : ℝ}
    (h : fixed_Near d η) (hη : η ≤ 1 / 1000) (hCP : 4 ≤ CP) (h𝔟 : 1 ≤ 𝔟 ^ aExp)
    (hA : 1 ≤ A) (hT0 : 0 ≤ T) (hTA : Real.sqrt (d.m * d.β) * T ≤ 3 / 4 * A ^ 2)
    (hvlo : vlo ≤ d.β / 2) (hvhi0 : 0 < vhi) (hvhi : Real.sqrt (d.m * d.β) * (4 / vhi) ≤ 1)
    (h0 : fixed_Mix (fixed_G d 0) T)
    (hv : ∀ v ∈ dyadGrid vlo vhi, fixed_Form (fixed_G d v) (𝔟 ^ aExp * T)) :
    MixedLines d 𝔟 A CP := by
  have hβ := h.1.1
  have hκ : 0 < d.m * d.β := mul_pos h.1.2.1 hβ
  have hsκ := Real.sqrt_pos.2 hκ
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have ha0 : 0 < 𝔟 ^ aExp := by linarith
  have hmono : ∀ (M : Matrix (Site l) (Site l) ℂ) {t t' : ℝ}, t ≤ t' → MixLe d.mass M t →
      MixLe d.mass M t' := fun M t t' htt hM x => (hM x).trans (by
    refine mul_le_mul_of_nonneg_right htt (Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg ?_ _) (Real.rpow_nonneg (norm_nonneg _) _)) _)
    exact mul_nonneg (div_pos hβ h.1.2.1).le (sq_nonneg _))
  refine ⟨?_, fun w hw => ?_⟩
  · rw [fixed_C_iff h.1 (sq_nonneg A)]
    refine fixed_mix_mono h0 ?_
    rw [le_div_iff₀ hsκ]; nlinarith
  have hfin : ∀ t, t ≤ 4 * (𝔟 ^ aExp * A ^ 2) → t ≤ CP * 𝔟 ^ aExp * A ^ 2 := fun t ht =>
    ht.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hCP (by positivity))
  have hbA : A ^ 2 ≤ 𝔟 ^ aExp * A ^ 2 := le_mul_of_one_le_left (by positivity) h𝔟
  have h18 : 1 + 18 * η ≤ 51 / 50 := by linarith
  rcases le_or_gt w 2 with hw2 | hw2
  · have h1 := fixed_passive_le h le_rfl hw (by nlinarith) hT0 (fixed_form_of_mix h0)
    refine hmono _ (hfin _ ?_) h1
    rw [add_zero, mul_div_assoc, div_self hβ.ne', mul_one]
    calc Real.sqrt (d.m * d.β) * (w * (1 + 18 * η) * T) =
          w * (1 + 18 * η) * (Real.sqrt (d.m * d.β) * T) := by ring
      _ ≤ 2 * (51 / 50) * (3 / 4 * A ^ 2) := by
          refine mul_le_mul (mul_le_mul hw2 h18 (by linarith [h.2.1]) (by norm_num)) hTA
            (by positivity) (by norm_num)
      _ ≤ _ := by linarith
  · set u := (w - 1) * d.β with hu
    have huβ : d.β < u := by rw [hu]; nlinarith
    have hwu : w * d.β = d.β + u := by rw [hu]; ring
    rcases le_or_gt u vhi with huv | huv
    · obtain ⟨e, he1, he2⟩ := exists_mem_Ico_zpow (hβ.trans huβ) (by norm_num : (1 : ℝ) < 2)
      rw [zpow_add₀ (by norm_num), zpow_one] at he2
      have hmem : (2 : ℝ) ^ e ∈ dyadGrid vlo vhi := ⟨e, rfl, by linarith, he1.trans huv⟩
      have hv0 : (0 : ℝ) < 2 ^ e := by positivity
      have h1 := fixed_passive_le h hv0.le hw (by rw [hwu]; linarith)
        (mul_nonneg ha0.le hT0) (hv _ hmem)
      refine hmono _ (hfin _ ?_) h1
      have h2 : w * d.β / (d.β + 2 ^ e) ≤ 2 := by
        rw [hwu, div_le_iff₀ (by linarith)]; linarith
      calc Real.sqrt (d.m * d.β) * (w * d.β / (d.β + 2 ^ e) * (1 + 18 * η) * (𝔟 ^ aExp * T)) =
            w * d.β / (d.β + 2 ^ e) * (1 + 18 * η) *
              (𝔟 ^ aExp * (Real.sqrt (d.m * d.β) * T)) := by ring
        _ ≤ 2 * (51 / 50) * (𝔟 ^ aExp * (3 / 4 * A ^ 2)) := by
            refine mul_le_mul (mul_le_mul h2 h18 (by linarith [h.2.1]) (by norm_num))
              (mul_le_mul_of_nonneg_left hTA ha0.le) (by positivity) (by norm_num)
        _ ≤ _ := by nlinarith
    · obtain ⟨G, hG, hN⟩ := fixed_passive h.1 hw
      have hy := fixed_y_pos h.1
      have hwid : ∀ x, vhi / 2 ≤ w * (d.β * d.y x) := fun x => by
        have := (fs_near_y h x).1
        have : w * d.β * (49 / 50) ≤ w * d.β * d.y x :=
          mul_le_mul_of_nonneg_left this (mul_nonneg (by linarith) hβ.le)
        nlinarith
      have h1 : fixed_Mix G (vhi / 2)⁻¹ :=
        fixed_mix_of_op (by positivity) (fixed_res_op hG (by linarith) hwid)
      have h2 := fixed_imPart_of_form hG (fixed_form_of_mix h1)
      have h3 : MixLe d.mass (passiveN d.C w) 1 := by
        rw [hN, fixed_mixLe_iff hκ (fixed_r_pos hβ hy) 
          (fixed_mass hβ h.1.2.1 hy) _ zero_le_one]
        refine fixed_mix_mono h2 ?_
        rw [le_div_iff₀ hsκ, inv_div]
        refine le_trans ?_ hvhi
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hvhi0.le)
          hsκ.le
      exact hmono _ (hfin _ (by linarith)) h3

end Facts

section Drift

variable {l : ℕ} [NeZero l]

/-- The operator bound `‖M‖ ≤ w` in the bilinear form. -/
def fixed_Op (M : Matrix (Site l) (Site l) ℂ) (w : ℝ) : Prop :=
  ∀ x z : Site l → ℂ, ‖x ⬝ᵥ (M *ᵥ z)‖ ≤
    w * (Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖z a‖ ^ 2))

/-- Operator bounds add. -/
theorem fixed_op_add {M M' : Matrix (Site l) (Site l) ℂ} {w w' : ℝ} (h : fixed_Op M w)
    (h' : fixed_Op M' w') : fixed_Op (M + M') (w + w') := fun x z => by
  rw [add_mulVec, dotProduct_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h x z) (h' x z))

/-- Operator bounds of differences. -/
theorem fixed_op_sub {M M' : Matrix (Site l) (Site l) ℂ} {w w' : ℝ} (h : fixed_Op M w)
    (h' : fixed_Op M' w') : fixed_Op (M - M') (w + w') := fun x z => by
  rw [sub_mulVec, dotProduct_sub, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h x z) (h' x z))

/-- The bilinear form of the operator bound of a matrix with `‖Mf‖₂ ≤ w‖f‖₂`. -/
theorem fixed_op_of {M : Matrix (Site l) (Site l) ℂ} {w : ℝ} (hw : 0 ≤ w)
    (h : OpNormLe M w) : fixed_Op M w := fun x z => by
  calc ‖x ⬝ᵥ (M *ᵥ z)‖ ≤ ∑ a, ‖x a‖ * ‖(M *ᵥ z) a‖ := (norm_sum_le _ _).trans_eq (by simp)
    _ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖(M *ᵥ z) a‖ ^ 2) := fixed_cs _ _
    _ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * (w * Real.sqrt (∑ a, ‖z a‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        refine (Real.sqrt_le_sqrt (h z)).trans_eq ?_
        rw [Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw]
    _ = _ := by ring

private theorem fs_op_transpose {M : Matrix (Site l) (Site l) ℂ} {w : ℝ}
    (h : fixed_Op M w) : fixed_Op Mᵀ w := fun x z => by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, mul_comm (Real.sqrt _)]
  exact h z x

/-- An entrywise product with bounded rows and bounded columns. -/
private theorem fs_op_schur {M s : Matrix (Site l) (Site l) ℂ} {ρ σ : ℝ} (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σ) (hM : ∀ a, ∑ b, ‖M a b‖ ^ 2 ≤ ρ ^ 2) (hs : ∀ b, ∑ a, ‖s a b‖ ^ 2 ≤ σ ^ 2) :
    fixed_Op (of fun a b => M a b * s a b) (ρ * σ) := fun x z => by
  have hX0 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hZ0 : 0 ≤ ∑ a, ‖z a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h1 := fixed_cs2 (Finset.univ : Finset (Site l × Site l))
    (fun p => ‖x p.1‖ * ‖M p.1 p.2‖) (fun p => ‖s p.1 p.2‖ * ‖z p.2‖)
    (A := ρ * Real.sqrt (∑ a, ‖x a‖ ^ 2)) (B := σ * Real.sqrt (∑ a, ‖z a‖ ^ 2))
    (by positivity) (by positivity) (by
      rw [Fintype.sum_prod_type, mul_pow, Real.sq_sqrt hX0, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      simp only [mul_pow, ← Finset.mul_sum]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hM a) (sq_nonneg _)) (by
      rw [Fintype.sum_prod_type, Finset.sum_comm, mul_pow, Real.sq_sqrt hZ0, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      simp only [mul_pow, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hs b) (sq_nonneg _))
  refine le_trans ?_ (h1.trans_eq (by ring))
  rw [Fintype.sum_prod_type]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, mulVec, dotProduct]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [of_apply, norm_mul, norm_mul]; ring

/-- A sum of diagonal congruences. -/
private theorem fs_op_conj {M : Matrix (Site l) (Site l) ℂ} {t σ : ℝ} (ht : 0 ≤ t)
    (hM : fixed_Op M t) (q : Site l → Site l → ℂ)
    (hq : ∀ a, ∑ j, ‖q j a‖ ^ 2 ≤ σ ^ 2) :
    fixed_Op (∑ j, diagonal (q j) * M * diagonal (q j)) (t * σ ^ 2) := fun x z => by
  have hX0 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hZ0 : 0 ≤ ∑ a, ‖z a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hs : ∀ x : Site l → ℂ, ∑ j, Real.sqrt (∑ a, ‖q j a * x a‖ ^ 2) ^ 2 ≤
      (|σ| * Real.sqrt (∑ a, ‖x a‖ ^ 2)) ^ 2 := fun x => by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _), sq_abs]
    calc ∑ j, Real.sqrt (∑ a, ‖q j a * x a‖ ^ 2) ^ 2 = ∑ a, (∑ j, ‖q j a‖ ^ 2) * ‖x a‖ ^ 2 := by
          rw [Finset.sum_congr rfl fun j _ => Real.sq_sqrt (Finset.sum_nonneg fun a _ =>
            sq_nonneg ‖q j a * x a‖), Finset.sum_comm]
          simp only [norm_mul, mul_pow, Finset.sum_mul]
      _ ≤ _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hq a) (sq_nonneg _)
  have h1 := fixed_cs2 Finset.univ _ _ (by positivity) (by positivity) (hs x) (hs z)
  have e : x ⬝ᵥ ((∑ j, diagonal (q j) * M * diagonal (q j)) *ᵥ z) =
      ∑ j, (fun a => q j a * x a) ⬝ᵥ (M *ᵥ fun a => q j a * z a) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    have e1 : diagonal (q j) *ᵥ z = fun a => q j a * z a := by funext a; rw [mulVec_diagonal]
    rw [e1, dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun a _ => by rw [mulVec_diagonal]; ring
  rw [e]
  calc _ ≤ ∑ j, t * (Real.sqrt (∑ a, ‖q j a * x a‖ ^ 2) * Real.sqrt (∑ a, ‖q j a * z a‖ ^ 2)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hM _ _)
    _ = t * ∑ j, Real.sqrt (∑ a, ‖q j a * x a‖ ^ 2) * Real.sqrt (∑ a, ‖q j a * z a‖ ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ t * ((|σ| * Real.sqrt (∑ a, ‖x a‖ ^ 2)) * (|σ| * Real.sqrt (∑ a, ‖z a‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left h1 ht
    _ = _ := by rw [← sq_abs σ]; ring

/-- The noise coefficient `p_j = √βδ_j − βyu_j` of the scaled pencil `G⁻¹`. -/
def fixed_p (d : RespData l) (j x : Site l) : ℂ :=
  (if x = j then ((Real.sqrt d.β : ℝ) : ℂ) else 0) - ((d.β * d.y x : ℝ) : ℂ) * d.u j x

/-- The drift matrix `Σ_j diag(p_j) G^v diag(p_j) − diag(βν − βyv)` of the shifted resolvent
`G^v`. -/
def fixed_V (d : RespData l) (v : ℝ) : Matrix (Site l) (Site l) ℂ :=
  (∑ j, diagonal (fixed_p d j) * fixed_G d v * diagonal (fixed_p d j)) -
    diagonal fun x => (d.β : ℂ) * d.ν x - ((d.β * d.y x : ℝ) : ℂ) * d.v x

private theorem fs_diag_eq {d : RespData l} (hd : RootState d) (x : Site l) :
    d.G x x = d.ν x := by
  obtain ⟨-, -, H, E, -, hν, hG⟩ := hd
  rw [hG]; exact (hν.2.1 x).symm

/-- At shift zero the drift matrix is `R𝒱R` with `𝒱` of (5.12). -/
theorem fixed_V_zero {d : RespData l} (hd : RootState d) : fixed_V d 0 =
    diagonal (fun x => (fixed_r d x : ℂ)) * d.Vc *
      diagonal fun x => (fixed_r d x : ℂ) := by
  have hβ := hd.1
  have hy := fixed_y_pos hd
  have hr2 : ∀ x, (fixed_r d x : ℂ) * (fixed_r d x : ℂ) = ((d.β * d.y x : ℝ) : ℂ) :=
    fun x => by
      rw [← Complex.ofReal_mul, fixed_r, Real.mul_self_sqrt (mul_pos hβ (hy x)).le]
  have hZ : ∀ j x, ((d.β * d.y x : ℝ) : ℂ) * d.Zdir j x =
      if x = j then ((Real.sqrt d.β : ℝ) : ℂ) else 0 := fun j x => by
    by_cases h : x = j
    · subst h
      simp only [RespData.Zdir, ite_true]
      rw [← Complex.ofReal_mul]
      congr 1
      have e : d.m * d.mass x = d.β * d.y x ^ 2 := by
        rw [RespData.mass, RespData.h]
        have := hd.2.1.ne'
        field_simp
      rw [e, Real.sqrt_mul hβ.le, Real.sqrt_sq (hy x).le]
      have := (hy x).ne'
      have h2 := (Real.sqrt_pos.2 hβ).ne'
      field_simp
      exact (Real.sq_sqrt hβ.le).symm
    · simp [RespData.Zdir, h]
  have hC : ∀ a b, d.C a b = (fixed_r d a : ℂ) * d.G a b * (fixed_r d b : ℂ) :=
    fun a b => by
      conv_lhs => rw [fixed_C_eq hβ]
      rw [mul_diagonal, diagonal_mul]
  ext a b
  rw [mul_diagonal, diagonal_mul]
  simp only [fixed_V, fixed_G_zero hd, Matrix.sub_apply, Matrix.sum_apply, mul_diagonal,
    diagonal_mul, RespData.Vc, Matrix.add_apply, RespData.B, hC]
  have hp : ∀ j x, fixed_p d j x = ((d.β * d.y x : ℝ) : ℂ) * (d.Zdir j x - d.u j x) :=
    fun j x => by rw [fixed_p, ← hZ]; ring
  have hPP : ∑ j, ((d.β * d.y a : ℝ) : ℂ) * d.Zdir j a * d.G a b *
      (((d.β * d.y b : ℝ) : ℂ) * d.Zdir j b) = diagonal (fun x => (d.β : ℂ) * d.ν x) a b := by
    simp only [hZ]
    have hs : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [Finset.sum_eq_single a]
    · by_cases h : b = a
      · subst h
        simp only [ite_true, diagonal_apply_eq, fs_diag_eq hd]
        linear_combination d.ν b * hs
      · simp [h, diagonal_apply_ne _ (Ne.symm h)]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hsplit : ∑ j, fixed_p d j a * d.G a b * fixed_p d j b =
      diagonal (fun x => (d.β : ℂ) * d.ν x) a b + (fixed_r d a : ℂ) * (∑ j,
        (d.u j a * ((fixed_r d a : ℂ) * d.G a b * (fixed_r d b : ℂ)) * d.u j b -
          d.Zdir j a * ((fixed_r d a : ℂ) * d.G a b * (fixed_r d b : ℂ)) * d.u j b -
          d.u j a * ((fixed_r d a : ℂ) * d.G a b * (fixed_r d b : ℂ)) * d.Zdir j b)) *
        (fixed_r d b : ℂ) := by
    rw [← hPP, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp, hp]
    linear_combination (-(d.u j a * d.G a b * d.u j b) + d.Zdir j a * d.G a b * d.u j b +
      d.u j a * d.G a b * d.Zdir j b) * ((fixed_r d b : ℂ) * (fixed_r d b : ℂ) * hr2 a +
        ((d.β * d.y a : ℝ) : ℂ) * hr2 b)
  rw [hsplit]
  by_cases h : a = b
  · subst h
    simp only [diagonal_apply_eq]
    linear_combination -(d.v a) * hr2 a
  · simp only [diagonal_apply_ne _ h, zero_add, sub_zero]

/-- The drift matrix is small: `‖V^v‖ ≤ 2β‖𝒱‖ + 6√I₀βt_u + 5βt_u² + 2I₀√(βv)` when
`Σ_j|u_j(x)|² ≤ t_u²`. -/
theorem fixed_V_op {d : RespData l} {η I₀ tu tV : ℝ} (h : fixed_Near d η) {v : ℝ}
    (hv : 0 ≤ v) (hI1 : 0 ≤ I₀) (hI0 : ∀ x, (fixed_G d 0 x x).im ≤ I₀)
    (hI : ∀ x, (fixed_G d v x x).im ≤ I₀) (htu : 0 ≤ tu) (htV : 0 ≤ tV)
    (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ tu ^ 2) (hV : OpNormLe d.Vc tV) :
    fixed_Op (fixed_V d v) (2 * d.β * tV +
      (6 * Real.sqrt I₀ * d.β * tu + 5 * d.β * tu ^ 2 + 2 * I₀ * Real.sqrt (d.β * v))) := by
  classical
  have hβ := h.1.1
  have hy := fixed_y_pos h.1
  have hyb := fs_near_y h
  have r0 := fixed_res h.1 (le_refl (0 : ℝ))
  have rv := fixed_res h.1 hv
  set ΔG := fixed_G d v - fixed_G d 0 with hΔ
  -- the split
  have hsplit : fixed_V d v = fixed_V d 0 +
      ∑ j, diagonal (fixed_p d j) * ΔG * diagonal (fixed_p d j) := by
    simp only [fixed_V, hΔ, mul_sub, sub_mul, Finset.sum_sub_distrib]; abel
  -- shift zero
  have hzero : fixed_Op (fixed_V d 0) (2 * d.β * tV) := by
    rw [fixed_V_zero h.1]
    intro x z
    have hr : ∀ x : Site l → ℂ, Real.sqrt (∑ a, ‖(fixed_r d a : ℂ) * x a‖ ^ 2) ≤
        Real.sqrt (2 * d.β) * Real.sqrt (∑ a, ‖x a‖ ^ 2) := fun x => by
      rw [← Real.sqrt_mul (by positivity), Finset.mul_sum]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, fixed_r,
        Real.sq_sqrt (mul_pos hβ (hy a)).le]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := (hyb a).2; nlinarith
    have e : x ⬝ᵥ ((diagonal (fun x => (fixed_r d x : ℂ)) * d.Vc *
        diagonal fun x => (fixed_r d x : ℂ)) *ᵥ z) =
        (fun a => (fixed_r d a : ℂ) * x a) ⬝ᵥ 
          (d.Vc *ᵥ fun a => (fixed_r d a : ℂ) * z a) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      have e1 : (diagonal fun x => (fixed_r d x : ℂ)) *ᵥ z =
        fun a => (fixed_r d a : ℂ) * z a := by funext a; rw [mulVec_diagonal]
      rw [e1, dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun a _ => by rw [mulVec_diagonal]; ring
    rw [e]
    refine (fixed_op_of htV hV _ _).trans ?_
    calc _ ≤ tV * ((Real.sqrt (2 * d.β) * Real.sqrt (∑ a, ‖x a‖ ^ 2)) *
          (Real.sqrt (2 * d.β) * Real.sqrt (∑ a, ‖z a‖ ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hr x) (hr z) (Real.sqrt_nonneg _)
            (by positivity)) htV
      _ = (Real.sqrt (2 * d.β) * Real.sqrt (2 * d.β)) * tV *
          (Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖z a‖ ^ 2)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (by positivity)]
  -- the difference of the resolvents
  have hrow0 := fixed_row h le_rfl (b₀ := d.β / 2) (by positivity) (by linarith) hI0
  have hrowv := fixed_row h hv (b₀ := d.β / 2) (by positivity) (by linarith) hI
  have hΔrow : ∀ a, ∑ b, ‖ΔG a b‖ ^ 2 ≤ Real.sqrt (8 * I₀ / d.β) ^ 2 := fun a => by
    rw [Real.sq_sqrt (by positivity)]
    calc ∑ b, ‖ΔG a b‖ ^ 2 ≤
          ∑ b, (2 * ‖fixed_G d v a b‖ ^ 2 + 2 * ‖fixed_G d 0 a b‖ ^ 2) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have h1 := norm_sub_le (fixed_G d v a b) (fixed_G d 0 a b)
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          rw [hΔ, Matrix.sub_apply]
          nlinarith [sq_nonneg (‖fixed_G d v a b‖ - ‖fixed_G d 0 a b‖)]
      _ ≤ 2 * (I₀ / (d.β / 2)) + 2 * (I₀ / (d.β / 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          linarith [hrow0 a, hrowv a]
      _ = _ := by field_simp; ring
  have hΔop : fixed_Op ΔG (4 / d.β) := by
    have hb : ∀ v, 0 ≤ v → fixed_Op (fixed_G d v) (2 / d.β) := fun v hv => by
      have := fixed_op_of (M := fixed_G d v) (w := (d.β / 2)⁻¹) (by positivity)
        (fixed_res_op (fixed_res h.1 hv) (by positivity)
          fun x => by have := fixed_width_ge h v x; linarith)
      rwa [inv_div] at this
    have := fixed_op_sub (hb v hv) (hb 0 le_rfl)
    rwa [show 2 / d.β + 2 / d.β = 4 / d.β by ring] at this
  have hΔdiag : ∀ a, ‖ΔG a a‖ ≤ I₀ * Real.sqrt (2 * v / d.β) := fun a => by
    rcases hv.eq_or_lt with h0 | h0
    · subst h0; simp [hΔ]
    · have e : ΔG a a = ∑ z, fixed_G d 0 a z * (Complex.I * (v : ℂ)) *
          fixed_G d v a z := by
        have hs : ∀ z, fixed_G d v z a = fixed_G d v a z := fun z =>
          congrFun (congrFun (fixed_res_symm rv) a) z
        rw [hΔ, fixed_res_sub r0 rv, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mul_diagonal, hs]
        congr 4
        ring
      have hrowv' := fixed_row h hv h0 (by linarith) hI a
      have h1 := fixed_cs2 Finset.univ (fun z => ‖fixed_G d 0 a z‖)
        (fun z => ‖fixed_G d v a z‖) (Real.sqrt_nonneg (I₀ / (d.β / 2)))
        (Real.sqrt_nonneg (I₀ / v)) (by rw [Real.sq_sqrt (by positivity)]; exact hrow0 a)
        (by rw [Real.sq_sqrt (by positivity)]; exact hrowv')
      rw [e]
      calc _ ≤ ∑ z, v * (‖fixed_G d 0 a z‖ * ‖fixed_G d v a z‖) := by
            refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
              Real.norm_of_nonneg hv]
            ring
        _ ≤ v * (Real.sqrt (I₀ / (d.β / 2)) * Real.sqrt (I₀ / v)) := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h1 hv
        _ = _ := by
            rw [← Real.sqrt_mul (by positivity)]
            have e2 : I₀ / (d.β / 2) * (I₀ / v) = (I₀ / v) ^ 2 * (2 * v / d.β) := by field_simp
            rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
            field_simp
  set q : Site l → Site l → ℂ := fun j x => ((d.β * d.y x : ℝ) : ℂ) * d.u j x with hq
  have hqs : ∀ a, ∑ j, ‖q j a‖ ^ 2 ≤ (51 / 50 * d.β * tu) ^ 2 := fun a => by
    calc ∑ j, ‖q j a‖ ^ 2 = (d.β * d.y a) ^ 2 * ∑ j, ‖d.u j a‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            rw [hq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ (51 / 50 * d.β) ^ 2 * tu ^ 2 := by
          refine mul_le_mul (pow_le_pow_left₀ (mul_pos hβ (hy a)).le ?_ 2) (hu a)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
          have := (hyb a).2; nlinarith
      _ = _ := by ring
  have hsβ : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  -- the four pieces
  have hpieces : ∑ j, diagonal (fixed_p d j) * ΔG * diagonal (fixed_p d j) =
      ((diagonal fun a => (d.β : ℂ) * ΔG a a) +
        ∑ j, diagonal (q j) * ΔG * diagonal (q j)) -
      ((of fun a b => ΔG a b * (((Real.sqrt d.β : ℝ) : ℂ) * q a b)) +
        (of fun a b => ΔGᵀ a b * (((Real.sqrt d.β : ℝ) : ℂ) * q a b))ᵀ) := by
    ext a b
    simp only [Matrix.sum_apply, mul_diagonal, diagonal_mul, Matrix.sub_apply, Matrix.add_apply,
      of_apply, transpose_apply]
    have e : ∀ j, fixed_p d j a * ΔG a b * fixed_p d j b =
        (if a = j then ((Real.sqrt d.β : ℝ) : ℂ) else 0) * ΔG a b *
          (if b = j then ((Real.sqrt d.β : ℝ) : ℂ) else 0) + q j a * ΔG a b * q j b -
        ((if a = j then ((Real.sqrt d.β : ℝ) : ℂ) else 0) * (ΔG a b * q j b) +
          (if b = j then ((Real.sqrt d.β : ℝ) : ℂ) else 0) * (ΔG a b * q j a)) := fun j => by
      simp only [fixed_p, hq]; ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e2 : ((Real.sqrt d.β : ℝ) : ℂ) * ΔG a b *
        (if b = a then ((Real.sqrt d.β : ℝ) : ℂ) else 0) =
        diagonal (fun a => (d.β : ℂ) * ΔG a a) a b := by
      by_cases hab : a = b
      · subst hab; simp only [ite_true, diagonal_apply_eq]; linear_combination ΔG a a * hsβ
      · simp [Ne.symm hab, diagonal_apply_ne _ hab]
    rw [e2]; ring
  have hΔsym : ΔGᵀ = ΔG := by
    rw [hΔ, transpose_sub, fixed_res_symm r0, fixed_res_symm rv]
  have hs1 : ∀ b, ∑ a, ‖(((Real.sqrt d.β : ℝ) : ℂ) * q a b)‖ ^ 2 ≤
      (Real.sqrt d.β * (51 / 50 * d.β * tu)) ^ 2 := fun b => by
    calc _ = d.β * ∑ a, ‖q a b‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by
            rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              Real.sq_sqrt hβ.le]
      _ ≤ d.β * (51 / 50 * d.β * tu) ^ 2 := mul_le_mul_of_nonneg_left (hqs b) hβ.le
      _ = _ := by rw [mul_pow (Real.sqrt d.β), Real.sq_sqrt hβ.le]
  have p1 : fixed_Op (diagonal fun a => (d.β : ℂ) * ΔG a a)
      (2 * I₀ * Real.sqrt (d.β * v)) := by
    refine fixed_op_of (by positivity) (fixed_diag_op fun a => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
    refine (mul_le_mul_of_nonneg_left (hΔdiag a) hβ.le).trans ?_
    have e1 : d.β * (I₀ * Real.sqrt (2 * v / d.β)) = I₀ * Real.sqrt (2 * (d.β * v)) := by
      have : 2 * (d.β * v) = d.β ^ 2 * (2 * v / d.β) := by field_simp
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ.le]; ring
    rw [e1, Real.sqrt_mul zero_le_two]
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    calc _ ≤ I₀ * (2 * Real.sqrt (d.β * v)) := by gcongr
      _ = _ := by ring
  have hpc := fs_op_schur (M := ΔG) (s := of fun a b => ((Real.sqrt d.β : ℝ) : ℂ) * q a b)
    (Real.sqrt_nonneg _) (by positivity) hΔrow hs1
  have hcst : Real.sqrt (8 * I₀ / d.β) * (Real.sqrt d.β * (51 / 50 * d.β * tu)) ≤
      3 * Real.sqrt I₀ * d.β * tu := by
    have e1 : Real.sqrt (8 * I₀ / d.β) * Real.sqrt d.β = Real.sqrt 8 * Real.sqrt I₀ := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hβ.ne', Real.sqrt_mul (by norm_num)]
    have h8 : Real.sqrt 8 ≤ 2.85 := by rw [Real.sqrt_le_iff]; norm_num
    calc _ = Real.sqrt 8 * (51 / 50) * (Real.sqrt I₀ * d.β * tu) := by
          rw [← mul_assoc, e1]; ring
      _ ≤ 3 * (Real.sqrt I₀ * d.β * tu) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hmonoOp : ∀ {M : Matrix (Site l) (Site l) ℂ} {w w' : ℝ}, fixed_Op M w → w ≤ w' →
      fixed_Op M w' := fun hM hw x z =>
    (hM x z).trans (mul_le_mul_of_nonneg_right hw (by positivity))
  have p2 := hmonoOp hpc hcst
  have p3 : fixed_Op ((of fun a b => ΔGᵀ a b * (((Real.sqrt d.β : ℝ) : ℂ) * q a b))ᵀ)
      (3 * Real.sqrt I₀ * d.β * tu) := by
    refine fs_op_transpose ?_
    rw [hΔsym]; exact p2
  have p4 := fs_op_conj (by positivity) hΔop q hqs
  have p4' : fixed_Op (∑ j, diagonal (q j) * ΔG * diagonal (q j)) (5 * d.β * tu ^ 2) := by
    refine hmonoOp p4 ?_
    calc 4 / d.β * (51 / 50 * d.β * tu) ^ 2 = 4 * (51 / 50) ^ 2 * (d.β * tu ^ 2) := by
          field_simp
      _ ≤ 5 * (d.β * tu ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  rw [hsplit, hpieces]
  exact hmonoOp (fixed_op_add hzero (fixed_op_sub (fixed_op_add p1 p4')
    (fixed_op_add p2 p3))) (le_of_eq (by ring))

/-- The noise coefficients `p_j` are white up to a constant: `Σ_j|Σ_z p_j(z)h_z|² ≤ 4βΣ|h|²`
when `‖Q‖ ≤ 1/4`. -/
theorem fixed_p_white {d : RespData l} {η : ℝ} (h : fixed_Near d η)
    (hQ : OpNormLe (analyticQ d.G d.β) (1 / 4)) (f : Site l → ℂ) :
    ∑ j, ‖∑ z, fixed_p d j z * f z‖ ^ 2 ≤ 4 * d.β * ∑ z, ‖f z‖ ^ 2 := by
  classical
  have hβ := h.1.1
  have hy := fixed_y_pos h.1
  have hyc : ∀ x, ((d.y x : ℝ) : ℂ) ≠ 0 := fun x => by exact_mod_cast (hy x).ne'
  set Q := analyticQ d.G d.β with hQdef
  have hGs : ∀ x z, d.G x z = d.G z x := fun x z => by
    rw [← fixed_G_zero h.1]
    exact congrFun (congrFun (fixed_res_symm (fixed_res h.1 le_rfl)) z) x
  have hQs : Qᵀ = Q := by
    ext a b; simp only [hQdef, analyticQ, transpose_apply, of_apply, hGs b a]
  have hQd : ∀ (g : Site l → ℂ) x, ((d.y x : ℝ) : ℂ) * (d.Qd *ᵥ g) x =
      (Q *ᵥ fun z => ((d.y z : ℝ) : ℂ) * g z) x := fun g x => by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [RespData.Qd, hQdef, analyticQ, of_apply]
    push_cast
    have := hyc x
    field_simp
  have hinv : IsUnit (1 - d.Qd).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨g, hg, hg0⟩ := exists_mulVec_eq_zero_iff.2 h0
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hg0
    set f' : Site l → ℂ := fun z => ((d.y z : ℝ) : ℂ) * g z with hf'
    have h1 : Q *ᵥ f' = f' := by
      funext x; rw [← hQd g x, ← hg0]
    have h2 := hQ f'
    rw [h1] at h2
    have h3 : 0 ≤ ∑ a, ‖f' a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have h4 : ∑ a, ‖f' a‖ ^ 2 = 0 := by linarith
    refine hg (funext fun x => ?_)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 h4 x (Finset.mem_univ _)
    have h6 : f' x = 0 := by simpa using h5
    exact (mul_eq_zero.1 h6).resolve_left (hyc x)
  have hue : ∀ j, d.u j = d.Qd *ᵥ (d.u j - d.Zdir j) := fun j => by
    have h1 : (1 - d.Qd) *ᵥ d.u j = -(d.Qd *ᵥ d.Zdir j) := by
      rw [RespData.u, mulVec_neg, mulVec_mulVec, ← mul_assoc, RespData.S,
        mul_nonsing_inv _ hinv, one_mul]
    rw [sub_mulVec, one_mulVec] at h1
    rw [mulVec_sub]
    linear_combination (exp := 1) h1
  have hZ : ∀ j x, ((d.β * d.y x : ℝ) : ℂ) * d.Zdir j x =
      if x = j then ((Real.sqrt d.β : ℝ) : ℂ) else 0 := fun j x => by
    by_cases h' : x = j
    · subst h'
      simp only [RespData.Zdir, ite_true]
      rw [← Complex.ofReal_mul]
      congr 1
      have e : d.m * d.mass x = d.β * d.y x ^ 2 := by
        rw [RespData.mass, RespData.h]
        have := h.1.2.1.ne'
        field_simp
      rw [e, Real.sqrt_mul hβ.le, Real.sqrt_sq (hy x).le]
      have := (hy x).ne'
      have h2 := (Real.sqrt_pos.2 hβ).ne'
      field_simp
      exact (Real.sq_sqrt hβ.le).symm
    · simp [RespData.Zdir, h']
  set P : Matrix (Site l) (Site l) ℂ := of fun x j => fixed_p d j x with hP
  set s : ℂ := ((Real.sqrt d.β : ℝ) : ℂ) with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast (Real.sqrt_pos.2 hβ).ne'
  have hp : ∀ j x, fixed_p d j x = ((d.β * d.y x : ℝ) : ℂ) * (d.Zdir j x - d.u j x) :=
    fun j x => by rw [fixed_p, ← hZ]; ring
  have h1 : (1 - Q) * P = s • 1 := by
    rw [sub_mul, one_mul]
    ext x j
    have e1 : (Q * P) x j = -((d.β : ℂ) * (((d.y x : ℝ) : ℂ) * d.u j x)) := by
      rw [congrFun (hue j) x, hQd]
      simp only [Matrix.mul_apply, mulVec, dotProduct, hP, of_apply, hp, Finset.mul_sum,
        ← Finset.sum_neg_distrib, Pi.sub_apply]
      exact Finset.sum_congr rfl fun z _ => by push_cast; ring
    rw [Matrix.sub_apply, e1, hP, of_apply, fixed_p, Matrix.smul_apply, Matrix.one_apply]
    push_cast
    split_ifs <;> simp <;> ring
  have h2 : (1 - Q) * Pᵀ = s • 1 := by
    have h3 : (1 - Q) * (s⁻¹ • P) = 1 := by
      rw [Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    have h4 := congrArg transpose (mul_eq_one_comm.1 h3)
    rw [transpose_mul, transpose_smul, transpose_sub, transpose_one, hQs, Matrix.mul_smul] at h4
    rw [← one_smul ℂ ((1 - Q) * Pᵀ), ← mul_inv_cancel₀ hs0, ← smul_smul, h4]
  set w := Pᵀ *ᵥ f with hw
  have h3 : w = s • f + Q *ᵥ w := by
    have h4 := congrArg (· *ᵥ f) h2
    simp only [← mulVec_mulVec, smul_mulVec, one_mulVec] at h4
    rw [← hw, sub_mulVec, one_mulVec] at h4
    rw [← h4]; abel
  have h5 := hQ w
  have hF : ∀ a, ‖w a‖ ^ 2 ≤ 2 * (d.β * ‖f a‖ ^ 2) + 2 * ‖(Q *ᵥ w) a‖ ^ 2 := fun a => by
    have h6 : ‖w a‖ ≤ ‖s * f a‖ + ‖(Q *ᵥ w) a‖ := by
      conv_lhs => rw [h3]
      exact norm_add_le _ _
    have h7 : ‖s * f a‖ ^ 2 = d.β * ‖f a‖ ^ 2 := by
      rw [norm_mul, mul_pow, hs, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt hβ.le]
    rw [← h7]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h6 2, sq_nonneg (‖s * f a‖ - ‖(Q *ᵥ w) a‖)]
  have h8 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hF a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h8
  have h9 : ∑ j, ‖∑ z, fixed_p d j z * f z‖ ^ 2 = ∑ a, ‖w a‖ ^ 2 := rfl
  have h10 : 0 ≤ d.β * ∑ z, ‖f z‖ ^ 2 :=
    mul_nonneg hβ.le (Finset.sum_nonneg fun a _ => sq_nonneg _)
  rw [h9]
  linarith

end Drift

end Anderson2D.Stage
