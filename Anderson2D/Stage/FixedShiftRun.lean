module

public import Anderson2D.Stage.FixedShiftStep
public import Anderson2D.Stage.SmoothWindow

/-!
# Increments along a run

The increment of a shifted resolvent over a stage, §14.3 of Proposition 8 [wa:prop]: the mixed norm
of an increment is controlled by the scalar tests, and one step of the run of a stage.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-! ### Detection for an increment -/

section Core

variable {ι : Type*} [Fintype ι]

/-- `|⟨g, Mf⟩| ≤ t p(g) q(f)`. -/
def fixed_Bd (p q : (ι → ℂ) → ℝ) (M : Matrix ι ι ℂ) (t : ℝ) : Prop :=
  ∀ g f : ι → ℂ, ‖g ⬝ᵥ (M *ᵥ f)‖ ≤ t * (p g * q f)

/-- The counting norm `‖f‖₂`. -/
def fixed_L2 (f : ι → ℂ) : ℝ := Real.sqrt (∑ a, ‖f a‖ ^ 2)

private theorem fs_L2_nonneg (f : ι → ℂ) : 0 ≤ fixed_L2 f := Real.sqrt_nonneg _

private theorem fs_L2_sq (f : ι → ℂ) : fixed_L2 f ^ 2 = ∑ a, ‖f a‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem fs_bd_l2 {q : (ι → ℂ) → ℝ} {M : Matrix ι ι ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hq : ∀ f, 0 ≤ q f) (h : fixed_Bd fixed_L2 q M t) (f : ι → ℂ) :
    ∑ a, ‖(M *ᵥ f) a‖ ^ 2 ≤ (t * q f) ^ 2 := by
  set z := M *ᵥ f with hz
  have h1 := h (star z) f
  have h2 : star z ⬝ᵥ z = ((fixed_L2 z ^ 2 : ℝ) : ℂ) := by
    rw [fs_L2_sq]
    push_cast
    exact Finset.sum_congr rfl fun a _ => by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  have h3 : fixed_L2 (star z) = fixed_L2 z := by simp [fixed_L2]
  rw [h2, h3, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
  have h4 := fs_L2_nonneg z
  rw [← fs_L2_sq]
  have h5 : 0 ≤ t * q f := mul_nonneg ht (hq f)
  refine pow_le_pow_left₀ h4 ?_ 2
  rcases h4.eq_or_lt with h6 | h6
  · rw [← h6]; exact h5
  · nlinarith

private theorem fs_L2_le_N (f : ι → ℂ) : fixed_L2 f ≤ fixed_N f :=
  Real.sqrt_le_iff.2 ⟨fixed_N_nonneg f, fixed_l2_le f⟩

private theorem fs_pair_L2 (u v : ι → ℂ) : ‖u ⬝ᵥ v‖ ≤ fixed_L2 u * fixed_L2 v := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact fixed_cs u v

/-- A matrix with entries at most `ε` has `‖E‖ ≤ ε|ι|`. -/
theorem fixed_bd_entry {E : Matrix ι ι ℂ} {ε : ℝ} (hE : ∀ a b, ‖E a b‖ ≤ ε) :
    fixed_Bd fixed_L2 fixed_L2 E (ε * Fintype.card ι) := by
  intro g f
  have h1 : ∀ u : ι → ℂ, ∑ a, ‖u a‖ ≤ Real.sqrt (Fintype.card ι) * fixed_L2 u := fun u => by
    have h := fixed_cs (fun _ : ι => (1 : ℂ)) u
    simpa [fixed_L2] using h
  have h0 : 0 ≤ Real.sqrt (Fintype.card ι) := Real.sqrt_nonneg _
  have hs : Real.sqrt (Fintype.card ι) ^ 2 = Fintype.card ι := Real.sq_sqrt (Nat.cast_nonneg _)
  by_cases hι : Nonempty ι
  · obtain ⟨a₀⟩ := hι
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hE a₀ a₀)
    calc ‖g ⬝ᵥ (E *ᵥ f)‖ ≤ ∑ a, ‖g a‖ * ∑ b, ε * ‖f b‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun b _ => ?_)) (norm_nonneg _)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hE a b) (norm_nonneg _)
      _ = ε * ((∑ a, ‖g a‖) * ∑ b, ‖f b‖) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ ε * ((Real.sqrt (Fintype.card ι) * fixed_L2 g) *
            (Real.sqrt (Fintype.card ι) * fixed_L2 f)) := by
          gcongr
          · exact mul_nonneg h0 (fs_L2_nonneg g)
          · exact h1 g
          · exact h1 f
      _ = ε * (Real.sqrt (Fintype.card ι) ^ 2) * (fixed_L2 g * fixed_L2 f) := by ring
      _ = _ := by rw [hs]
  · rw [not_nonempty_iff] at hι
    simp [dotProduct, fixed_L2]

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- A matrix with small entries has small mixed norm. -/
theorem fixed_mix_entry {E : Matrix ι ι ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hE : ∀ a b, ‖E a b‖ ≤ ε) :
    fixed_Mix E (ε * Fintype.card ι) := fun g f => by
  refine (fixed_bd_entry hE g f).trans ?_
  rw [mul_assoc (ε * (Fintype.card ι : ℝ))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (fs_L2_le_N g) (fs_L2_le_N f) (fs_L2_nonneg f)
    (fixed_N_nonneg g)) (by positivity)

/-- The `p`-to-`q` bound of an increment `M = G' − G − ΣΔ_iG_iV_iG_i + E`. -/
private theorem fs_incr {I : Finset ℕ} {Δ : ℕ → ℝ} (hΔ0 : ∀ i ∈ I, 0 ≤ Δ i) {Θ : ℝ}
    (hΔ : ∑ i ∈ I, Δ i ≤ Θ) {G V : ℕ → Matrix ι ι ℂ} (hG : ∀ i ∈ I, (G i)ᵀ = G i)
    {p q : (ι → ℂ) → ℝ} (hp0 : ∀ f, 0 ≤ p f) (hq0 : ∀ f, 0 ≤ q f) {s₁ s₂ w t e : ℝ}
    (hw : 0 ≤ w) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hp : ∀ i ∈ I, ∀ f, fixed_L2 (G i *ᵥ f) ≤ s₁ * p f)
    (hq : ∀ i ∈ I, ∀ f, fixed_L2 (G i *ᵥ f) ≤ s₂ * q f)
    (hV : ∀ i ∈ I, fixed_Bd fixed_L2 fixed_L2 (V i) w)
    {i₀ i₂ : ℕ} (h0 : fixed_Bd p q (G i₀) t) (h2 : fixed_Bd p q (G i₂) t)
    {M E : Matrix ι ι ℂ} (hE : fixed_Bd p q E e)
    (hM : M = G i₂ - G i₀ - (∑ i ∈ I, (Δ i : ℂ) • (G i * V i * G i)) + E) :
    fixed_Bd p q (∑ i ∈ I, (Δ i : ℂ) • (G i * V i * G i)) (Θ * (w * (s₁ * s₂))) ∧
      fixed_Bd p q M (2 * t + Θ * (w * (s₁ * s₂)) + e) := by
  have hD : fixed_Bd p q (∑ i ∈ I, (Δ i : ℂ) • (G i * V i * G i))
      (Θ * (w * (s₁ * s₂))) := by
    intro g f
    have hpq : 0 ≤ p g * q f := mul_nonneg (hp0 g) (hq0 f)
    rw [Matrix.sum_mulVec, dotProduct_sum]
    calc _ ≤ ∑ i ∈ I, Δ i * (w * (s₁ * s₂) * (p g * q f)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          rw [Matrix.smul_mulVec, dotProduct_smul, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (hΔ0 i hi)]
          refine mul_le_mul_of_nonneg_left ?_ (hΔ0 i hi)
          have e1 : g ⬝ᵥ ((G i * V i * G i) *ᵥ f) = (G i *ᵥ g) ⬝ᵥ (V i *ᵥ (G i *ᵥ f)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
              ← Matrix.mulVec_transpose, hG i hi]
          rw [e1]
          calc _ ≤ w * (fixed_L2 (G i *ᵥ g) * fixed_L2 (G i *ᵥ f)) := hV i hi _ _
            _ ≤ w * ((s₁ * p g) * (s₂ * q f)) := by
                refine mul_le_mul_of_nonneg_left ?_ hw
                exact mul_le_mul (hp i hi g) (hq i hi f) (fs_L2_nonneg _)
                  (mul_nonneg hs₁ (hp0 g))
            _ = _ := by ring
      _ = (∑ i ∈ I, Δ i) * (w * (s₁ * s₂) * (p g * q f)) := by rw [Finset.sum_mul]
      _ ≤ Θ * (w * (s₁ * s₂) * (p g * q f)) :=
          mul_le_mul_of_nonneg_right hΔ (by positivity)
      _ = _ := by ring
  refine ⟨hD, fun g f => ?_⟩
  have e2 : g ⬝ᵥ (M *ᵥ f) = g ⬝ᵥ (G i₂ *ᵥ f) - g ⬝ᵥ (G i₀ *ᵥ f) -
      g ⬝ᵥ ((∑ i ∈ I, (Δ i : ℂ) • (G i * V i * G i)) *ᵥ f) + g ⬝ᵥ (E *ᵥ f) := by
    rw [hM, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_add,
      dotProduct_sub, dotProduct_sub]
  rw [e2]
  have h3 := norm_add_le (g ⬝ᵥ (G i₂ *ᵥ f) - g ⬝ᵥ (G i₀ *ᵥ f) -
      g ⬝ᵥ ((∑ i ∈ I, (Δ i : ℂ) • (G i * V i * G i)) *ᵥ f)) (g ⬝ᵥ (E *ᵥ f))
  have h4 := norm_sub_le (g ⬝ᵥ (G i₂ *ᵥ f) - g ⬝ᵥ (G i₀ *ᵥ f))
      (g ⬝ᵥ ((∑ i ∈ I, (Δ i : ℂ) • (G i * V i * G i)) *ᵥ f))
  have h5 := norm_sub_le (g ⬝ᵥ (G i₂ *ᵥ f)) (g ⬝ᵥ (G i₀ *ᵥ f))
  have h6 := h0 g f
  have h7 := h2 g f
  have h8 := hD g f
  have h9 := hE g f
  linarith

private theorem fs_map_mulVec {φ : ℂ →ₗ[ℝ] ℝ} (M : Matrix ι ι ℂ) (x : ι → ℝ) (a : ι) :
    ((M.map φ) *ᵥ x) a = φ ((M *ᵥ fun b => (x b : ℂ)) a) := by
  simp only [mulVec, dotProduct, map_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm (M a b), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

private theorem fs_N_real {x : ι → ℝ} (hx : ∑ a, |x a| ^ (4 / 3 : ℝ) ≤ 1) :
    fixed_N (fun a => (x a : ℂ)) ≤ 1 := by
  unfold fixed_N
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact Real.rpow_le_one (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hx
    (by norm_num)

/-- A bilinear bound on real unit vectors gives the mixed norm of the complex matrix. -/
private theorem fs_mix_of_real {M : Matrix ι ι ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x y : ι → ℝ, ∑ a, |x a| ^ (4 / 3 : ℝ) ≤ 1 → ∑ a, |y a| ^ (4 / 3 : ℝ) ≤ 1 →
      ‖(fun a => (x a : ℂ)) ⬝ᵥ (M *ᵥ fun a => (y a : ℂ))‖ ≤ t) : fixed_Mix M (4 * t) := by
  -- the homogeneous form
  have hS : ∀ x : ι → ℝ, ∃ r : ℝ, ∃ x' : ι → ℝ, 0 ≤ r ∧ r ≤ fixed_N (fun a => (x a : ℂ)) ∧
      ∑ a, |x' a| ^ (4 / 3 : ℝ) ≤ 1 ∧ ∀ a, x a = r * x' a := by
    intro x
    set S := ∑ a, |x a| ^ (4 / 3 : ℝ) with hSd
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
    have hN : fixed_N (fun a => (x a : ℂ)) = S ^ (3 / 4 : ℝ) := by
      simp only [fixed_N, Complex.norm_real, Real.norm_eq_abs, hSd]
    rcases hS0.eq_or_lt with h0 | h0
    · refine ⟨0, 0, le_rfl, fixed_N_nonneg _, by simp, fun a => ?_⟩
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        fun a _ => Real.rpow_nonneg (abs_nonneg (x a)) (4 / 3 : ℝ)).1 h0.symm a (Finset.mem_univ a)
      have h2 := (Real.rpow_eq_zero (abs_nonneg _) (by norm_num)).1 h1
      simp [abs_eq_zero.1 h2]
    · have hr : 0 < S ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos h0 _
      refine ⟨S ^ (3 / 4 : ℝ), fun a => (S ^ (3 / 4 : ℝ))⁻¹ * x a, hr.le, hN.ge, ?_, fun a => ?_⟩
      · have e : ∀ a, |(S ^ (3 / 4 : ℝ))⁻¹ * x a| ^ (4 / 3 : ℝ) = S⁻¹ * |x a| ^ (4 / 3 : ℝ) := by
          intro a
          rw [abs_mul, abs_of_pos (inv_pos.2 hr), Real.mul_rpow (inv_pos.2 hr).le (abs_nonneg _),
            Real.inv_rpow hr.le, ← Real.rpow_mul h0.le]
          norm_num
        simp only [e]
        rw [← Finset.mul_sum, inv_mul_cancel₀ h0.ne']
      · rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hR : ∀ x y : ι → ℝ, ‖(fun a => (x a : ℂ)) ⬝ᵥ (M *ᵥ fun a => (y a : ℂ))‖ ≤
      t * (fixed_N (fun a => (x a : ℂ)) * fixed_N (fun a => (y a : ℂ))) := by
    intro x y
    obtain ⟨r, x', hr, hrN, hx', hx⟩ := hS x
    obtain ⟨r', y', hr', hrN', hy', hy⟩ := hS y
    have e1 : (fun a => (x a : ℂ)) = (r : ℂ) • fun a => (x' a : ℂ) := by
      funext a; simp [hx a]
    have e2 : (fun a => (y a : ℂ)) = (r' : ℂ) • fun a => (y' a : ℂ) := by
      funext a; simp [hy a]
    have e3 : ‖(fun a => (x a : ℂ)) ⬝ᵥ (M *ᵥ fun a => (y a : ℂ))‖ =
        r * r' * ‖(fun a => (x' a : ℂ)) ⬝ᵥ (M *ᵥ fun a => (y' a : ℂ))‖ := by
      rw [e1, e2, mulVec_smul, dotProduct_smul, smul_dotProduct, norm_smul, norm_smul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr, Real.norm_of_nonneg hr']
      ring
    rw [e3]
    calc _ ≤ r * r' * t := mul_le_mul_of_nonneg_left (h x' y' hx' hy') (mul_nonneg hr hr')
      _ = t * (r * r') := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul hrN hrN' hr' (fixed_N_nonneg _)) ht
  -- real and imaginary parts
  have hNp : ∀ (φ : ℂ → ℝ), (∀ z, |φ z| ≤ ‖z‖) → ∀ f : ι → ℂ,
      fixed_N (fun a => ((φ (f a) : ℝ) : ℂ)) ≤ fixed_N f := by
    intro φ hφ f
    unfold fixed_N
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.rpow_le_rpow (abs_nonneg _) (hφ _) (by norm_num)
  intro g f
  have hd : ∀ f : ι → ℂ, f = (fun a => (((f a).re : ℝ) : ℂ)) +
      Complex.I • fun a => (((f a).im : ℝ) : ℂ) := fun f => by
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm, Complex.re_add_im]
  set g₁ : ι → ℂ := fun a => (((g a).re : ℝ) : ℂ) with hg₁
  set g₂ : ι → ℂ := fun a => (((g a).im : ℝ) : ℂ) with hg₂
  set f₁ : ι → ℂ := fun a => (((f a).re : ℝ) : ℂ) with hf₁
  set f₂ : ι → ℂ := fun a => (((f a).im : ℝ) : ℂ) with hf₂
  have e : g ⬝ᵥ (M *ᵥ f) = g₁ ⬝ᵥ (M *ᵥ f₁) + Complex.I * (g₁ ⬝ᵥ (M *ᵥ f₂)) +
      (Complex.I * (g₂ ⬝ᵥ (M *ᵥ f₁)) + Complex.I * (Complex.I * (g₂ ⬝ᵥ (M *ᵥ f₂)))) := by
    conv_lhs => rw [hd g, hd f]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  have n1 := hNp Complex.re Complex.abs_re_le_norm
  have n2 := hNp Complex.im Complex.abs_im_le_norm
  have hb : ∀ {u v : ι → ℂ}, ‖u ⬝ᵥ (M *ᵥ v)‖ ≤ t * (fixed_N u * fixed_N v) →
      fixed_N u ≤ fixed_N g → fixed_N v ≤ fixed_N f →
      ‖u ⬝ᵥ (M *ᵥ v)‖ ≤ t * (fixed_N g * fixed_N f) := fun h1 h2 h3 =>
    h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (fixed_N_nonneg _)
      (fixed_N_nonneg _)) ht)
  have b1 := hb (hR (fun a => (g a).re) fun a => (f a).re) (n1 g) (n1 f)
  have b2 := hb (hR (fun a => (g a).re) fun a => (f a).im) (n1 g) (n2 f)
  have b3 := hb (hR (fun a => (g a).im) fun a => (f a).re) (n2 g) (n1 f)
  have b4 := hb (hR (fun a => (g a).im) fun a => (f a).im) (n2 g) (n2 f)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have a1 := norm_add_le (g₁ ⬝ᵥ (M *ᵥ f₁)) (Complex.I * (g₁ ⬝ᵥ (M *ᵥ f₂)))
  have a2 := norm_add_le (Complex.I * (g₂ ⬝ᵥ (M *ᵥ f₁)))
    (Complex.I * (Complex.I * (g₂ ⬝ᵥ (M *ᵥ f₂))))
  simp only [norm_mul, Complex.norm_I, one_mul] at a1 a2
  linarith

end Core

section CoreMain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The increment of a resolvent along a window: if the martingale part `M` of the increment is
small on every pair of averages of atoms whose bracket is small, then the increment is at most
`3T` in the mixed norm. -/
theorem fixed_core {Θ β T κ b₀ I₀ w e : ℝ} (hκ : 1 ≤ κ) (hI₀ : 1 ≤ I₀)
    (hΘ : 4096 * (κ * I₀) ≤ Θ) (hβ : 0 < β) (hT : 0 < T) (hs : Θ ^ 1000 * (β * T ^ 2) ≤ 1)
    {R : ℕ} (hR : 2 * fixed_δ Θ β T ^ (-(1 / 3) : ℝ) ≤ 2 ^ R) {I : Finset ℕ} {Δ : ℕ → ℝ}
    (hΔ0 : ∀ i ∈ I, 0 ≤ Δ i) (hΔ : ∑ i ∈ I, Δ i ≤ Θ) {G V : ℕ → Matrix ι ι ℂ}
    {A : ℕ → Matrix ι ι ℝ} {b : ℕ → ι → ℝ} (hres : ∀ i ∈ I, fixed_Res (G i) (A i) (b i))
    (hb₀ : 0 < b₀) (hβb : β ≤ κ * b₀)
    (hb : ∀ i ∈ I, ∀ a, b₀ ≤ b i a) (hform : ∀ i ∈ I, fixed_Form (G i) (64 * T))
    (hmix : ∀ i ∈ I, fixed_Mix (G i) (Θ / 8 * T)) (hd : ∀ i ∈ I, ∀ a, (G i a a).im ≤ I₀)
    (hw : 0 ≤ w) (hV : ∀ i ∈ I, fixed_Bd fixed_L2 fixed_L2 (V i) w)
    (hdr : Θ * (w * 64) ≤ b₀)
    (hg : ∀ i ∈ I, ∀ g : ι → ℝ, (∀ a, 0 ≤ g a) → ∑ a, g a ^ 2 ≤ 4 → ∑ a, g a ≤ Θ ^ 30 / (T * β) →
      ∑ z, (∑ a, ‖G i z a‖ ^ 2 * g a) ^ 2 ≤ (1 / (Θ ^ 200 * β)) ^ 2)
    {i₀ i₂ : ℕ} (hi₀ : i₀ ∈ I) (hi₂ : i₂ ∈ I) {M E : Matrix ι ι ℂ} (hMs : Mᵀ = M)
    (he0 : 0 ≤ e) (hE : fixed_Bd fixed_L2 fixed_L2 E e) (he1 : e ≤ T)
    (he2 : e ^ 2 * b₀ ≤ T) (he3 : e ^ 2 * b₀ ≤ 1)
    (hM : M = G i₂ - G i₀ - (∑ i ∈ I, (Δ i : ℂ) • (G i * V i * G i)) + E)
    (htest : ∀ c c' : Fin (fixed_m Θ β T) → fixed_Lab R ι,
      ∑ i ∈ I, Δ i * (β * ∑ z, ‖∑ a, G i z a * (fixed_avg c a : ℂ)‖ ^ 2 *
        ‖∑ a, G i z a * (fixed_avg c' a : ℂ)‖ ^ 2) ≤ Θ ^ 10 * (β * T ^ 4) →
      ‖(fun a => (fixed_avg c a : ℂ)) ⬝ᵥ (M *ᵥ fun a => (fixed_avg c' a : ℂ))‖ <
        T / 128) :
    fixed_Mix (G i₂ - G i₀) (3 * T) := by
  have hκ0 : 0 < κ := by linarith
  have hκI : κ ≤ κ * I₀ := le_mul_of_one_le_right hκ0.le hI₀
  have hκI1 : 1 ≤ κ * I₀ := hκ.trans hκI
  have hΘ0 : 0 < Θ := by linarith
  have hbi : 1 / b₀ ≤ κ / β := by
    rw [div_le_div_iff₀ hb₀ hβ]; linarith
  have hG : ∀ i ∈ I, (G i)ᵀ = G i := fun i hi => fixed_res_symm (hres i hi)
  -- the three gauges
  let L1 : (ι → ℂ) → ℝ := fun f => ∑ a, ‖f a‖
  have hL1 : ∀ f, 0 ≤ L1 f := fun f => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN0 := fixed_N_nonneg (ι := ι)
  have h20 := fs_L2_nonneg (ι := ι)
  set sN := Real.sqrt (64 * T / b₀) with hsN
  set s1 := Real.sqrt (I₀ / b₀) with hs1
  set s2 := b₀⁻¹ with hs2
  have hsN0 : 0 ≤ sN := Real.sqrt_nonneg _
  have hs10 : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs20 : 0 ≤ s2 := by positivity
  have hsN2 : sN ^ 2 = 64 * T / b₀ := Real.sq_sqrt (by positivity)
  have hs12 : s1 ^ 2 = I₀ / b₀ := Real.sq_sqrt (by positivity)
  have qN : ∀ i ∈ I, ∀ f, fixed_L2 (G i *ᵥ f) ≤ sN * fixed_N f := by
    intro i hi f
    have h := fixed_res_l2 (hres i hi) hb₀ (hb i hi) (hform i hi) f
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hsN0 (hN0 f), h.trans (le_of_eq ?_)⟩
    rw [mul_pow, hsN2]
  have q2 : ∀ i ∈ I, ∀ f, fixed_L2 (G i *ᵥ f) ≤ s2 * fixed_L2 f := by
    intro i hi f
    have h := fixed_res_op (hres i hi) hb₀ (hb i hi) f
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hs20 (h20 f), h.trans (le_of_eq ?_)⟩
    rw [mul_pow, fs_L2_sq]
  have q1 : ∀ i ∈ I, ∀ f, fixed_L2 (G i *ᵥ f) ≤ s1 * L1 f := by
    intro i hi f
    have hc : ∀ a, ∑ z, ‖G i z a‖ ^ 2 ≤ s1 ^ 2 := fun a => by
      have h := fixed_res_row (hres i hi) hb₀ (hb i hi) a
      have e1 : ∀ z, G i z a = G i a z := fun z => congrFun (congrFun (hG i hi) a) z
      simp only [e1]
      refine h.trans ?_
      rw [hs12]
      gcongr
      exact hd i hi a
    have hb1 : fixed_Bd fixed_L2 L1 (G i) s1 := by
      intro g f
      calc ‖g ⬝ᵥ (G i *ᵥ f)‖ = ‖∑ a, f a * ∑ z, g z * G i z a‖ := by
            congr 1
            simp only [dotProduct, mulVec, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ a, ‖f a‖ * (fixed_L2 g * s1) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            refine (fs_pair_L2 g fun z => G i z a).trans
              (mul_le_mul_of_nonneg_left ?_ (h20 g))
            exact Real.sqrt_le_iff.2 ⟨hs10, hc a⟩
        _ = _ := by rw [← Finset.sum_mul]; ring
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hs10 (hL1 f), fs_bd_l2 hs10 hL1 hb1 f⟩
  have hbd : ∀ {q : (ι → ℂ) → ℝ} {s : ℝ}, (∀ i ∈ I, ∀ f, fixed_L2 (G i *ᵥ f) ≤ s * q f) →
      ∀ i ∈ I, fixed_Bd fixed_L2 q (G i) s := fun h i hi g f => by
    refine (fs_pair_L2 _ _).trans ?_
    calc _ ≤ fixed_L2 g * (_ * _) := mul_le_mul_of_nonneg_left (h i hi f) (h20 g)
      _ = _ := by ring
  have hEq : ∀ {p q : (ι → ℂ) → ℝ}, (∀ f, fixed_L2 f ≤ p f) → (∀ f, fixed_L2 f ≤ q f) →
      fixed_Bd p q E e := fun hp hq g f => (hE g f).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (hp g) (hq f) (h20 f) ((h20 g).trans (hp g))) he0)
  have hL12 : ∀ f, fixed_L2 f ≤ L1 f := fun f => by
    refine Real.sqrt_le_iff.2 ⟨hL1 f, ?_⟩
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => norm_nonneg _
  -- the drift factor
  have hdr' : Θ * w / b₀ ≤ 1 / 64 := by
    rw [div_le_iff₀ hb₀]; linarith
  -- the bounds of `M`
  have hNN : ∀ i ∈ I, fixed_Bd fixed_N fixed_N (G i) (Θ / 8 * T) :=
    fun i hi g f => (hmix i hi g f).trans (le_of_eq (by ring))
  obtain ⟨hD, hM1⟩ := fs_incr hΔ0 hΔ hG hN0 hN0 hw hsN0 hsN0 qN qN hV (hNN i₀ hi₀) (hNN i₂ hi₂)
    (hEq fs_L2_le_N fs_L2_le_N) hM
  obtain ⟨-, hM2⟩ := fs_incr hΔ0 hΔ hG h20 hN0 hw hs20 hsN0 q2 qN hV (hbd qN i₀ hi₀)
    (hbd qN i₂ hi₂) (hEq (fun _ => le_rfl) fs_L2_le_N) hM
  obtain ⟨-, hM3⟩ := fs_incr hΔ0 hΔ hG h20 hL1 hw hs20 hs10 q2 q1 hV (hbd q1 i₀ hi₀)
    (hbd q1 i₂ hi₂) (hEq (fun _ => le_rfl) hL12) hM
  have hDT : Θ * (w * (sN * sN)) ≤ T := by
    rw [← sq, hsN2]
    calc Θ * (w * (64 * T / b₀)) = 64 * (Θ * w / b₀) * T := by ring
      _ ≤ 64 * (1 / 64) * T := by gcongr
      _ = T := by ring
  have hDs : ∀ s : ℝ, 0 ≤ s → Θ * (w * (s2 * s)) ≤ s := fun s hs' => by
    calc Θ * (w * (s2 * s)) = Θ * w / b₀ * s := by rw [hs2]; ring
      _ ≤ 1 * s := mul_le_mul_of_nonneg_right (by linarith) hs'
      _ = s := one_mul s
  have heN : e ≤ sN := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hb₀]
    linarith
  have he1' : e ≤ s1 := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hb₀]
    linarith
  -- the real parts
  have key : ∀ φ : ℂ →ₗ[ℝ] ℝ, (∀ z, |φ z| ≤ ‖z‖) → ∀ x y : ι → ℝ,
      ∑ a, |x a| ^ (4 / 3 : ℝ) ≤ 1 → ∑ a, |y a| ^ (4 / 3 : ℝ) ≤ 1 →
      |φ ((fun a => (x a : ℂ)) ⬝ᵥ (M *ᵥ fun a => (y a : ℂ)))| ≤ T / 64 := by
    intro φ hφ x y hx hy
    have hpair : ∀ x y : ι → ℝ, x ⬝ᵥ ((M.map φ) *ᵥ y) =
        φ ((fun a => (x a : ℂ)) ⬝ᵥ (M *ᵥ fun a => (y a : ℂ))) := fun x y => by
      simp only [dotProduct, fs_map_mulVec, map_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← Complex.real_smul, map_smul, smul_eq_mul]
    rw [← hpair]
    by_contra hcon
    have hM1' : fixed_Mix M (Θ / 2 * T) := fun g f => by
      refine (hM1 g f).trans ?_
      have h0 : 0 ≤ fixed_N g * fixed_N f := mul_nonneg (hN0 g) (hN0 f)
      have h1 : 2 * (Θ / 8 * T) + Θ * (w * (sN * sN)) + e ≤ Θ / 2 * T := by
        have : 8 * T ≤ Θ * T := mul_le_mul_of_nonneg_right (by linarith) hT.le
        linarith
      calc _ ≤ Θ / 2 * T * (fixed_N g * fixed_N f) := mul_le_mul_of_nonneg_right h1 h0
        _ = _ := by ring
    have hle : ∀ (x : ι → ℝ) a, |((M.map φ) *ᵥ x) a| ≤
        ‖(M *ᵥ fun b => (x b : ℂ)) a‖ := fun x a => by
      rw [fs_map_mulVec]; exact hφ _
    obtain ⟨c, c', hcc, hbr⟩ := fixed_detect (S := I) (Θ := Θ) (β := β) (T := T)
      (by linarith) hβ hT hs hR (M := M.map φ)
      (by ext a b
          have := congrFun (congrFun hMs a) b
          simp only [transpose_apply, map_apply] at this ⊢
          rw [this])
      (fun x hx => by
        have h1 := fixed_l4_le (by positivity) hM1' fun b => (x b : ℂ)
        have h2 := fs_N_real hx
        calc ∑ a, ((M.map φ) *ᵥ x) a ^ 4 ≤ ∑ a, ‖(M *ᵥ fun b => (x b : ℂ)) a‖ ^ 4 := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [← (show Even 4 by decide).pow_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hle x a) 4
          _ ≤ _ := h1
          _ ≤ (Θ * T) ^ 4 := by
              refine pow_le_pow_left₀ (mul_nonneg (by positivity) (hN0 _)) ?_ 4
              calc _ ≤ Θ / 2 * T * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
                _ ≤ Θ * T := by nlinarith [mul_pos hΘ0 hT])
      (fun x hx => by
        have h1 := fs_bd_l2 (by have := hDs sN hsN0; positivity) hN0 hM2 fun b => (x b : ℂ)
        have h2 := fs_N_real hx
        calc ∑ a, ((M.map φ) *ᵥ x) a ^ 2 ≤ ∑ a, ‖(M *ᵥ fun b => (x b : ℂ)) a‖ ^ 2 := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hle x a) 2
          _ ≤ _ := h1
          _ ≤ (4 * sN) ^ 2 := by
              refine pow_le_pow_left₀ (mul_nonneg (by positivity) (hN0 _)) ?_ 2
              calc _ ≤ (2 * sN + Θ * (w * (s2 * sN)) + e) * 1 :=
                    mul_le_mul_of_nonneg_left h2 (by positivity)
                _ ≤ 4 * sN := by linarith [hDs sN hsN0]
          _ = 1024 * T * (1 / b₀) := by rw [mul_pow, hsN2]; ring
          _ ≤ 1024 * T * (κ / β) := by gcongr
          _ = 1024 * κ * T / β := by ring
          _ ≤ Θ * T / β := by gcongr; linarith)
      (fun a => by
        have h1 := fs_bd_l2 (by have := hDs s1 hs10; positivity) hL1 hM3 (Pi.single a 1)
        have e1 : L1 (Pi.single a (1 : ℂ)) = 1 := by
          simp only [L1, Pi.single_apply]
          rw [Finset.sum_eq_single a (fun b _ hb' => by simp [hb'])
            (fun h => absurd (Finset.mem_univ a) h)]
          simp
        rw [e1, mul_one] at h1
        calc ∑ b, (M.map φ) a b ^ 2 ≤ ∑ b, ‖(M *ᵥ Pi.single a 1) b‖ ^ 2 := by
              refine Finset.sum_le_sum fun b' _ => ?_
              have e2 : (M *ᵥ Pi.single a 1) b' = M a b' := by
                rw [mulVec_single_one]
                exact congrFun (congrFun hMs a) b'
              rw [e2, ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hφ _) 2
          _ ≤ _ := h1
          _ ≤ (4 * s1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith [hDs s1 hs10]) 2
          _ = 16 * I₀ * (1 / b₀) := by rw [mul_pow, hs12]; ring
          _ ≤ 16 * I₀ * (κ / β) := by gcongr
          _ = 16 * (κ * I₀) / β := by ring
          _ ≤ Θ / β := by gcongr; linarith)
      (Δ := fun s => Δ s) (fun s => hΔ0 s s.2)
      (by rw [Finset.sum_coe_sort I Δ]; exact hΔ) (G := fun s => G s)
      (fun s x hx => by
        have h1 := fixed_l4_le (by positivity) (hmix s s.2) fun b => (x b : ℂ)
        refine h1.trans (pow_le_pow_left₀ (mul_nonneg (by positivity) (hN0 _)) ?_ 4)
        calc _ ≤ Θ / 8 * T * 1 := mul_le_mul_of_nonneg_left (fs_N_real hx) (by positivity)
          _ ≤ Θ * T := by nlinarith [mul_pos hΘ0 hT])
      (fun s g => hg s s.2 g) hx hy (not_le.1 hcon).le
    have h1 := htest c c' (by
      rw [← Finset.sum_coe_sort I]
      exact hbr)
    rw [hpair] at hcc
    linarith [hφ ((fun a => (fixed_avg c a : ℂ)) ⬝ᵥ
      (M *ᵥ fun a => (fixed_avg c' a : ℂ)))]
  have hMix : fixed_Mix M (4 * (T / 32)) := by
    refine fs_mix_of_real (by positivity) fun x y hx hy => ?_
    have h1 := key Complex.reLm Complex.abs_re_le_norm x y hx hy
    have h2 := key Complex.imLm Complex.abs_im_le_norm x y hx hy
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    calc _ ≤ T / 64 + T / 64 := add_le_add h1 h2
      _ = T / 32 := by ring
  have e3 : G i₂ - G i₀ = M + (∑ i ∈ I, (Δ i : ℂ) • (G i * V i * G i)) + (-1 : ℂ) • E := by
    rw [hM, neg_one_smul]; abel
  have hD' : fixed_Mix (∑ i ∈ I, (Δ i : ℂ) • (G i * V i * G i)) T := fun g f => by
    refine (hD g f).trans ?_
    calc _ ≤ T * (fixed_N g * fixed_N f) :=
          mul_le_mul_of_nonneg_right hDT (mul_nonneg (hN0 g) (hN0 f))
      _ = _ := by ring
  have hE' : fixed_Mix E T := fun g f => by
    refine (hEq fs_L2_le_N fs_L2_le_N g f).trans ?_
    calc _ ≤ T * (fixed_N g * fixed_N f) :=
          mul_le_mul_of_nonneg_right he1 (mul_nonneg (hN0 g) (hN0 f))
      _ = _ := by ring
  rw [e3]
  refine fixed_mix_mono (fixed_mix_add (fixed_mix_add hMix hD')
    (fixed_mix_smul hE' (-1))) ?_
  rw [norm_neg, norm_one]
  linarith

end CoreMain

/-! ### The shifted resolvents along a run -/

section RunStep

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The observable `G^v` of a state. -/
def fixed_X (v : ℝ) : RespData l → RespData l → Matrix (Site l) (Site l) ℂ :=
  fun _ d => fixed_G d v

/-- The node condition of the tests at a state: `‖𝒬‖ ≤ 1/4` and `|ν − m/Y| ≤ 1/2`. -/
def fixed_Good (m : ℂ) (d : RespData l) : Prop :=
  OpNormLe (analyticQ d.G d.β) (1 / 4) ∧ ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ 1 / 2

private theorem fs_unscale {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ} (h : RootState (baseData H0 E γ Y p ν)) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν := by
  obtain ⟨-, -, H, E', -, hν, hG⟩ := h
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set P := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν with hP
  have hGd : (baseData H0 E γ Y p ν).G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  have hunit : IsUnit P.det := by
    by_contra hn
    have hz : (baseData H0 E γ Y p ν).G = 0 := by
      rw [hGd, Matrix.nonsing_inv_apply_not_isUnit _ hn, smul_zero]
    have hGu : IsUnit (baseData H0 E γ Y p ν).G.det := by
      rw [hG]
      exact Matrix.isUnit_nonsing_inv_det _ hν.1
    rw [hz] at hGu
    simp at hGu
  refine ⟨hunit, fun x => ?_, fun x => ?_⟩
  · have h1 := hν.2.1 x
    rw [← hG, hGd] at h1
    change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • P⁻¹) x x at h1
    rw [Matrix.smul_apply, smul_eq_mul, div_eq_iff hY0] at h1
    rw [h1]
    push_cast
    field_simp
    rfl
  · have h1 := hν.2.2 x
    change 0 < (ν x / (Y : ℂ)).im at h1
    rw [Complex.div_ofReal_im] at h1
    exact (div_pos_iff_of_pos_right hY).mp h1

omit [NeZero l] in
private theorem fs_Q_scale {Y : ℝ} (hY : Y ≠ 0) (G : Matrix (Site l) (Site l) ℂ) (β : ℝ) :
    analyticQ (((Y⁻¹ : ℝ) : ℂ) • G) (Y ^ 2 * β) = analyticQ G β := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  simp only [analyticQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

private theorem fs_realSym {Ω : Type*} (Y : ℝ) (ℰ : ℕ → Ω → Matrix (Site l) (Site l) ℝ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : Ω) (j : ℕ) : RealSym (stageBaseE Y ℰ ω j) := by
  have hS : ((∑ j' ∈ Finset.range j, ℰ j' ω)ᵀ) = ∑ j' ∈ Finset.range j, ℰ j' ω := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j' _ => (hs j' ω).eq
  have hh : RealSym (hopping l) := Probe.realSym_hopping
  refine ⟨?_, fun x z => ?_⟩
  · refine hh.1.add (Matrix.IsHermitian.ext fun x z => ?_)
    have h1 := congrFun (congrFun hS x) z
    simp only [transpose_apply] at h1
    simp [Complex.conj_ofReal, h1]
  · simp [stageBaseE, hh.2]

/-- Every state with positive parameters has polynomial sizes at some scale. -/
private theorem fs_polySize (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) :
    ∃ M : ℝ, 1 < M ∧ PolySize d M 1 := by
  set M := 2 + Fintype.card (Site l) + d.m + d.m⁻¹ + ∑ x, (d.mass x + (d.mass x)⁻¹) with hM
  have h1 : ∀ x, 0 < (d.mass x)⁻¹ := fun x => inv_pos.2 (hc x)
  have h2 : 0 < d.m⁻¹ := inv_pos.2 hm
  have hS0 : 0 ≤ ∑ x, (d.mass x + (d.mass x)⁻¹) :=
    Finset.sum_nonneg fun x _ => by have := hc x; have := h1 x; linarith
  have hS : ∀ x, d.mass x + (d.mass x)⁻¹ ≤ ∑ x, (d.mass x + (d.mass x)⁻¹) := fun x =>
    Finset.single_le_sum (f := fun x => d.mass x + (d.mass x)⁻¹)
      (fun x _ => by have := hc x; have := h1 x; linarith) (Finset.mem_univ x)
  have hN : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  have hM1 : 1 < M := by linarith
  have hM0 : 0 < M := by linarith
  refine ⟨M, hM1, ?_⟩
  unfold PolySize
  rw [Real.rpow_one, Real.rpow_neg_one]
  refine ⟨by linarith, fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [inv_le_comm₀ hM0 (hc x)]; linarith [hS x, hc x]
  · linarith [hS x, h1 x]
  · rw [inv_le_comm₀ hM0 hm]; linarith
  · linarith

/-- The facts of a node of the run of stage `r` in which the root exists and the node condition
holds: the shifted resolvents are twice differentiable in the potential with bounded Hessian, their
derivatives are `−G^v diag(p_j) G^v/√β`, and one short grid step moves them by at most `ρ` and
expands to second order with drift `G^vV^vG^v`. -/
theorem fixed_runStep : ∃ C₁ A₁ CW : ℝ, 1 ≤ C₁ ∧ 18 ≤ A₁ ∧ 0 < CW ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 𝔟 ρ V : ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (r i : ℕ),
    (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k → 0 < 𝔪 → 0 < m.im → 1 < 𝔟 → k r ≤ i →
    i < k (r + 1) → V⁻¹ ≤ m.im → m.im ≤ V → (l : ℝ) ^ 2 ≤ V →
    (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ V → ‖m‖ + m.im + 2 / m.im ≤ V → 0 < ρ →
    ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) →
    let γ := 1 / 𝔪
    let d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i
    let d' := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1)
    let F : ℝ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ := fun v =>
      stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fixed_X v) i
    let w : Site l → ℂ := fun y => ((drawAt ω i y : ℝ) : ℂ)
    (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome → fixed_Good m d →
    (∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ CW * (d.J 0 / d.m)) ∧
    (∀ v, 0 ≤ v → ∀ a b : Site l, ContDiffAt ℝ 2 (fun Z => F v Z a b) (gridX g γ i ω) ∧
      (∀ y y', ‖stageHess (F v) (gridX g γ i ω) a b y y'‖ ≤ C₁ * V ^ A₁) ∧
      ∀ j, ((Real.sqrt (remVar γ (gridTime g i)) : ℝ) : ℂ) *
          fderiv ℝ (fun Z => F v Z a b) (gridX g γ i ω) (Pi.single j 1) =
        -(fixed_G d v * diagonal (fixed_p d j) * fixed_G d v) a b) ∧
    (i < n → ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / C₁ * V ^ (-A₁) * ρ →
      (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1)).isSome ∧ (∀ x, ‖d'.ν x - d.ν x‖ ≤ ρ / m.im) ∧
      ∀ v, 0 ≤ v → ∀ a b : Site l, ‖fixed_G d' v a b - fixed_G d v a b‖ ≤ ρ ∧
        ‖fixed_G d' v a b - fixed_G d v a b -
          ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
            (fixed_G d v * fixed_V d v * fixed_G d v) a b -
          (((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) • ∑ y, w y •
            of fun a b => fderiv ℝ (fun Z => F v Z a b) (gridX g γ i ω) (Pi.single y 1)) a b -
          ((g.stepVarN γ i / 2 : ℝ) : ℂ) * (w ⬝ᵥ (stageHess (F v) (gridX g γ i ω) a b *ᵥ w) -
            (stageHess (F v) (gridX g γ i ω) a b).trace)‖ ≤
        C₁ * V ^ A₁ * (‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ))) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hnode⟩ := fixed_node (4 / 3) (by norm_num)
  obtain ⟨CW, hCW0, hW⟩ := loc_facts (4 / 3) 1 (by norm_num) one_pos
  refine ⟨C₁, A₁, CW, by linarith, hA₁, hCW0, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ V m g ℰ k ω r i hs hk h𝔪 hY h𝔟 hri hir hVY hYV hlV hβV hVm hρ hρle
    γ d d' F w hsome hgood
  have hγ : 0 < γ := one_div_pos.2 h𝔪
  set H0 := stageBaseE m.im ℰ ω (r + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i) with hp
  have hd : d = baseData H0 E γ m.im p ν₀ := rfl
  have hRS : RealSym H0 := fs_realSym m.im ℰ hs ω (r + 1)
  have hRd : RootState d := smoothWindow_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪 hY h𝔟 r i hri
    hir.le hsome
  have hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ := fs_unscale hY hRd
  have hQ' := hgood.1
  set P := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν₀ with hP
  have hQP : OpNormLe (analyticQ P⁻¹ (remVar γ p.2)) (1 / 4) := by
    have h1 : d.G = ((m.im⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
    have h2 : d.β = m.im ^ 2 * remVar γ p.2 := rfl
    rw [h1, h2, fs_Q_scale hY.ne'] at hQ'
    exact hQ'
  obtain ⟨hdet, hop⟩ := stp_invCap hQP
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hinv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3) := by
    refine (invBound_iff_opNormLe ⟨1 / γ, remVar γ p.2, P⁻¹, ν₀⟩ (4 / 3) ?_ ?_).mpr ⟨hdet, hop⟩
    · simp only [RespData.h]
      positivity
    · exact fun x => hroot.2.2 x
  have hdν : ∀ x, d.ν x = ν₀ x / (m.im : ℂ) := fun _ => rfl
  have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hcap : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V := by
    intro x
    change ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V
    have h1 := hgood.2 x
    rw [hdν, show ν₀ x / (m.im : ℂ) - m / (m.im : ℂ) = (ν₀ x - m) / (m.im : ℂ) by ring, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY, div_le_iff₀ hY] at h1
    have h3 : ‖ν₀ x‖ ≤ ‖m‖ + m.im / 2 := by
      have := norm_sub_norm_le (ν₀ x) m
      linarith
    have h4 : m.im / 2 ≤ (ν₀ x).im := by
      have := Complex.abs_im_le_norm (ν₀ x - m)
      rw [Complex.sub_im] at this
      have := (abs_le.1 (this.trans h1)).1
      linarith
    have h5 : 1 / (ν₀ x).im ≤ 2 / m.im := by
      rw [div_le_div_iff₀ (by linarith) hY]
      linarith
    linarith
  obtain ⟨⟨U, hbranch, hpU⟩, hνp, hpW, hWo, hWc, hstep, hexp⟩ := hnode l H0 E γ m.im V ρ p ν₀ hRS hγ
    hY hVY hYV hlV hβV hroot hinv hcap hρ hρle
  -- the noise and the generator
  have hdb : d = baseBranch H0 E γ m.im (fixed_nu H0 E γ ρ ν₀) p := by
    change baseData H0 E γ m.im p ν₀ =
      baseData H0 E γ m.im p (fixed_nu H0 E γ ρ ν₀ p)
    rw [hνp]
  obtain ⟨M, hM1, hMp⟩ := fs_polySize d hRd.2.1 fun x => (field_markov d hRd).2.2.2.2.1 x
  have hInvd : InvBound d (4 / 3) := by
    refine (invBound_iff_opNormLe d (4 / 3) ?_ fun x => fixed_y_pos hRd x).mpr
      (stp_invCap hgood.1)
    have := hRd.1
    have := hRd.2.1
    simp only [RespData.h]
    positivity
  have hst : BranchState' H0 E γ m.im 1 (4 / 3) M (fixed_nu H0 E γ ρ ν₀) U p := by
    refine ⟨hRS, hγ, hY, hM1, hbranch, hpU, ?_, ?_⟩
    · rw [← hdb]; exact hInvd
    · rw [← hdb]; exact hMp
  have hF : ∀ v Z, F v Z =
      baseObsFn H0 E γ m.im ρ (fun d => fixed_G d v) ν₀ (Z, gridTime g i) :=
    fun v Z => stageObsFnE_eq_run E 𝔪 𝔟 ρ m g ℰ k hk ω r i hri hir (fun d => fixed_G d v) Z
  have hFf : ∀ v, F v = fun Z => baseObsFn H0 E γ m.im ρ (fun d => fixed_G d v) ν₀
      (Z, p.2) := fun v => funext (hF v)
  have hW1 : 1 ≤ C₁ := by linarith
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ (by exact_mod_cast hl1)).trans hlV
  have hV0 : 0 < V := by linarith
  refine ⟨by rw [hdb]; exact (hW l H0 E γ m.im M _ U p hst).2.2.2.2.2.2.2.2.1,
    fun v hv a b => ?_, fun hin hball => ?_⟩
  · obtain ⟨hcv, -⟩ := hexp v hv a b
    have hcd : ContDiffAt ℝ 3
        (fun q => baseObsFn H0 E γ m.im ρ (fun d => fixed_G d v) ν₀ q a b) p :=
      hcv.2.1.contDiffAt (hWo.mem_nhds hpW)
    have hsl : ContDiffAt ℝ 3 (fun Z : Site l → ℝ => (Z, p.2)) p.1 :=
      contDiffAt_id.prodMk contDiffAt_const
    have hcF : ContDiffAt ℝ 3 (fun Z => F v Z a b) p.1 := by
      simp only [hFf]
      exact ContDiffAt.comp p.1
        (g := fun q => baseObsFn H0 E γ m.im ρ (fun d => fixed_G d v) ν₀ q a b)
        (f := fun Z : Site l → ℝ => (Z, p.2)) hcd hsl
    refine ⟨hcF.of_le (by norm_num), fun y y' => ?_, fun j => ?_⟩
    · rw [show stageHess (F v) (gridX g γ i ω) a b = comparisonStep_quad
        (baseObsFn H0 E γ m.im ρ (fun d => fixed_G d v) ν₀) p a b by
          rw [hFf]; exact stageHess_eq_quad _ p a b]
      exact (stb_quad_le hWo hcv.2.1 hpW y y').trans (hcv.2.2 _ hpW 2 (by norm_num))
    · have h1 := (fixed_coeff hv hst).1 j a b
      rw [← hdb] at h1
      rw [← h1]
      simp only [noiseCoef, hFf]
      rfl
  · have hp'W : (gridX g γ (i + 1) ω, gridTime g (i + 1)) ∈
        fixed_ball (1 / C₁ * V ^ (-A₁) * ρ) p := by
      simp only [fixed_ball, Set.mem_ofPred_eq, hp]
      rw [abs_of_nonneg (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))]
      exact hball
    set p' : (Site l → ℝ) × ℝ := (gridX g γ (i + 1) ω, gridTime g (i + 1)) with hp'
    obtain ⟨hs1, hs2⟩ := hstep p' hp'W
    have hrun : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i = some ν₀ := by
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsome
      rw [hν₀, hu, Option.getD_some]
    have hrun' : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1) = some (fixed_nu H0 E γ ρ ν₀ p') := by
      rw [stageRunE_succ E 𝔪 𝔟 ρ m g ℰ k ω r i hri, hrun, Option.bind_some]
      exact hs1
    have hd' : d' = baseData H0 E γ m.im p' (fixed_nu H0 E γ ρ ν₀ p') := by
      change baseData H0 E γ m.im p' ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1)).getD 0) = _
      rw [hrun', Option.getD_some]
    refine ⟨by rw [hrun']; rfl, fun x => ?_, fun v hv a b => ?_⟩
    · rw [hd']
      change ‖fixed_nu H0 E γ ρ ν₀ p' x / (m.im : ℂ) - ν₀ x / (m.im : ℂ)‖ ≤ _
      rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
      gcongr
      linarith [hs2 x]
    · obtain ⟨hcv, hex⟩ := hexp v hv a b
      set Fb := baseObsFn H0 E γ m.im ρ (fun d => fixed_G d v) ν₀ with hFb
      have hFp : Fb p = fixed_G d v := by
        rw [hdb]; rfl
      have hFp' : Fb p' = fixed_G d' v := by
        rw [hd']; rfl
      have hle : ∀ q ∈ fixed_ball (1 / C₁ * V ^ (-A₁) * ρ) p,
          ‖fderiv ℝ (fun q => Fb q a b) q‖ ≤ C₁ * V ^ A₁ := fun q hq => by
        have := hcv.2.2 q hq 1 (by norm_num)
        rwa [norm_iteratedFDeriv_one] at this
      constructor
      · have h1 := hWc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (fun q hq => (hcv.2.1.contDiffAt (hWo.mem_nhds hq)).differentiableAt (by norm_num))
          hle hpW hp'W
        rw [hFp, hFp'] at h1
        have h2 : ‖p' - p‖ ≤ 1 / C₁ * V ^ (-A₁) * ρ := by
          have h3 := (be_W p 1).2.2 p'
          have h4 : ‖p'.1 - p.1‖ + |p'.2 - p.2| < 1 / C₁ * V ^ (-A₁) * ρ := hp'W
          linarith
        calc _ ≤ C₁ * V ^ A₁ * ‖p' - p‖ := h1
          _ ≤ C₁ * V ^ A₁ * (1 / C₁ * V ^ (-A₁) * ρ) := by gcongr
          _ = ρ := by
            rw [Real.rpow_neg hV0.le]
            have : V ^ A₁ ≠ 0 := (Real.rpow_pos_of_pos hV0 _).ne'
            field_simp
      · have hex' := hex p' (stb_time_mono g (Nat.le_succ i)) (by exact hball)
        simp only at hex'
        have hgen : genM γ Fb p a b =
            (fixed_G d v * fixed_V d v * fixed_G d v) a b := by
          have h1 := (fixed_coeff hv hst).2 a b
          rw [← hdb] at h1
          rw [← h1]
          rfl
        rw [hgen, hFp, hFp'] at hex'
        have hdZ : ∀ y, (p'.1 y - p.1 y : ℝ) = Real.sqrt (g.stepVarN γ i) * drawAt ω i y :=
          fun y => congrFun (gridX_succ_sub g γ i hin ω) y
        have hlin : (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin Fb p y a b) =
            (((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) • ∑ y, w y •
              of fun a b => fderiv ℝ (fun Z => F v Z a b) (gridX g γ i ω) (Pi.single y 1)) a b := by
          simp only [Matrix.smul_apply, Matrix.sum_apply, of_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hl : comparisonStep_lin Fb p y a b =
              fderiv ℝ (fun Z => F v Z a b) (gridX g γ i ω) (Pi.single y 1) := by
            simp only [hFf]; rfl
          rw [hl, hdZ y]
          push_cast
          ring
        have hv' : g.stepVarN γ i = remVar γ p.2 - remVar γ p'.2 := stb_stepVar_eq g γ i
        have hv0 : 0 ≤ g.stepVarN γ i := (stb_stepVar g hγ.le i).1
        have hHq : stageHess (F v) (gridX g γ i ω) a b = comparisonStep_quad Fb p a b := by
          rw [hFf]; exact stageHess_eq_quad Fb p a b
        have hdZv : (fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) =
            ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) • w := by
          funext y
          rw [hdZ y, Pi.smul_apply, smul_eq_mul]
          push_cast
          rfl
        have hc : ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) *
            ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) = ((g.stepVarN γ i : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
        have hquad : (1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
              (comparisonStep_quad Fb p a b *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
              (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) *
                (comparisonStep_quad Fb p a b).trace =
            ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
              (w ⬝ᵥ (stageHess (F v) (gridX g γ i ω) a b *ᵥ w) -
                (stageHess (F v) (gridX g γ i ω) a b).trace) := by
          rw [hdZv, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hHq, ← hv',
            smul_eq_mul, smul_eq_mul]
          push_cast
          linear_combination (1 / 2 : ℂ) *
            (w ⬝ᵥ (comparisonStep_quad Fb p a b *ᵥ w)) * hc
        rw [hlin, hquad] at hex'
        exact hex'

end RunStep

end Anderson2D.Stage
