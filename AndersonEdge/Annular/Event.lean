module

public import AndersonEdge.Annular.Compare
public import AndersonEdge.Annular.Embed
public import AndersonEdge.Annular.Field
public import AndersonEdge.Annular.Linear
public import AndersonEdge.Annular.Tilt

/-!
# The event of the annular estimate

The two tilted forms of §21.3 [sub:propagate-3] on a set of probability at least one half, and the
event of probability `1 - e^{-cu}` with (21.10) [eq:W32].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge.Annular

/-- For one gauge `Y` and one input `Z`: both forms `𝓑_τ`, `τ = ±1`, are within `ε` of `L_τ - m`
from the space of weight `w = |p₁|` to its dual (§21.3 [sub:propagate-3]). -/
def TiltClose {N : ℕ} [NeZero N] (ε h m₀ m : ℝ) (Y Z : Site N → ℝ) : Prop :=
  ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ f g : Site N → ℂ, ‖(h : ℂ) ^ 2 * ∑ x, star (f x) *
      (conjOp h (tiltZ N h τ) m₀ Y Z g x -
        (annLap h (tiltZ N h τ) g x - ((m : ℝ) : ℂ) * g x))‖ ≤
    ε * (Real.sqrt (wForm (h * N) (tiltW h 1 m) f) * Real.sqrt (wForm (h * N) (tiltW h 1 m) g))

section Tools

variable {N : ℕ} [NeZero N]

/-! ### The free form -/

/-- The two symbols are complex conjugate, so the weights of both slopes agree for every mesh. -/
private lemma event_weight_symm (h m : ℝ) (k : Site N) : tiltW h (-1) m k = tiltW h 1 m k := by
  have e : tiltZ N h (-1) = star (tiltZ N h 1)⁻¹ := by
    unfold tiltZ
    rw [← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj]
    refine congrArg Complex.exp ?_
    simp only [map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have e2 : annSym h (tiltZ N h (-1)) k - (m : ℂ) =
      star (annSym h (tiltZ N h 1) k - (m : ℂ)) := by
    have h1 : star (h : ℂ) = h := Complex.conj_ofReal h
    have h2 : star (m : ℂ) = m := Complex.conj_ofReal m
    have h3 : star (4 : ℂ) = 4 := star_ofNat 4
    rw [e]
    unfold annSym
    simp only [star_sub, star_mul', star_inv₀, star_star, star_pow, inv_inv, h1, h2, h3]
    ring
  rw [tiltW, e2, norm_star, tiltW]

/-- For both slopes the modulus of the symbol of `L_τ - m` is the weight. -/
private lemma event_symbol_norm (h m : ℝ) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (k : Site N) :
    ‖annSym h (tiltZ N h τ) k - (m : ℂ)‖ = tiltW h 1 m k := by
  rcases hτ with rfl | rfl
  · rfl
  · exact event_weight_symm h m k

/-- Every family of coefficients is the Fourier transform of a function. -/
private lemma event_hat_surj (c : Site N → ℂ) : ∃ f : Site N → ℂ, ∀ k, gridHat f k = c k := by
  let T : (Site N → ℂ) →ₗ[ℂ] (Site N → ℂ) :=
    { toFun := gridHat
      map_add' := fun f g => funext fun k => by
        simp only [gridHat, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a f => funext fun k => by
        simp only [gridHat, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring }
  have hinj : Function.Injective T := fun f g hfg => funext fun x => by
    have hfg' : gridHat f = gridHat g := hfg
    rw [← gridHat_inversion f x, ← gridHat_inversion g x, hfg']
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective.mp hinj) c
  exact ⟨f, fun k => congrFun hf k⟩

/-- Parseval for a pairing at mass `h²` per site. -/
private lemma event_pairing (h : ℝ) (f g : Site N → ℂ) :
    (h : ℂ) ^ 2 * ∑ x, star (f x) * g x =
      ((h * N : ℝ) : ℂ) ^ 2 * ∑ k, star (gridHat f k) * gridHat g k := by
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hf : ∀ k, (N : ℂ) ^ 2 * star (gridHat f k) =
      ∑ x, star (f x) * Anderson2D.Fourier.phase N k x := by
    intro k
    rw [gridHat, star_mul', star_inv₀, star_pow, star_natCast, mul_inv_cancel_left₀ hN, star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_mul', star_star, mul_comm]
  have e : ∑ x, star (f x) * g x = (N : ℂ) ^ 2 * ∑ k, star (gridHat f k) * gridHat g k := by
    rw [Finset.mul_sum]
    simp only [← mul_assoc, hf, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← gridHat_inversion g x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  push_cast
  ring

/-- The transform of `(L_τ - m) g`. -/
private lemma event_free_hat (h m : ℝ) (ζ : ℂ) (g : Site N → ℂ) (k : Site N) :
    gridHat (fun x => annLap h ζ g x - (m : ℂ) * g x) k =
      (annSym h ζ k - (m : ℂ)) * gridHat g k := by
  rw [sub_mul, ← annLap_hat]
  simp only [gridHat, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun x _ => by ring)

/-- The weighted norm of a positive weight is not negative. -/
private lemma event_wForm_nonneg (R : ℝ) {w : Site N → ℝ} (hw : ∀ k, 0 < w k)
    (f : Site N → ℂ) : 0 ≤ wForm R w f :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (sq_nonneg _))

/-- The free map is an isometry (§21.3 [sub:propagate-3]): some `f` of the norm of `g` has the
pairing `‖g‖²` with `(L_τ - m) g`. -/
private lemma event_isometry {h m : ℝ} (hm : ∀ k : Site N, 0 < tiltW h 1 m k) {τ : ℝ}
    (hτ : τ = 1 ∨ τ = -1) (g : Site N → ℂ) : ∃ f : Site N → ℂ,
      wForm (h * N) (tiltW h 1 m) f = wForm (h * N) (tiltW h 1 m) g ∧
      (h : ℂ) ^ 2 * ∑ x, star (f x) * (annLap h (tiltZ N h τ) g x - (m : ℂ) * g x) =
        ((wForm (h * N) (tiltW h 1 m) g : ℝ) : ℂ) := by
  set p : Site N → ℂ := fun k => annSym h (tiltZ N h τ) k - (m : ℂ) with hp
  have hpw : ∀ k, ‖p k‖ = tiltW h 1 m k := event_symbol_norm h m hτ
  obtain ⟨f, hf⟩ := event_hat_surj fun k => p k / (tiltW h 1 m k : ℂ) * gridHat g k
  refine ⟨f, ?_, ?_⟩
  · unfold wForm
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [hf, norm_mul, norm_div, hpw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hm k),
      div_self (hm k).ne', one_mul]
  · rw [event_pairing]
    unfold wForm
    push_cast
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    have hw0 : (tiltW h 1 m k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hm k).ne'
    have h1 : star (p k) * p k = (tiltW h 1 m k : ℂ) ^ 2 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hpw]
      exact Complex.ofReal_pow _ _
    have h2 : star (gridHat g k) * gridHat g k = (‖gridHat g k‖ : ℂ) ^ 2 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_pow _ _
    have h3 : star (tiltW h 1 m k : ℂ) = tiltW h 1 m k := Complex.conj_ofReal _
    rw [event_free_hat, hf, star_mul', star_div₀, h3]
    calc star (p k) / (tiltW h 1 m k : ℂ) * star (gridHat g k) * (p k * gridHat g k)
        = (star (p k) * p k) * (star (gridHat g k) * gridHat g k) / (tiltW h 1 m k : ℂ) := by
          ring
      _ = (tiltW h 1 m k : ℂ) * (‖gridHat g k‖ : ℂ) ^ 2 := by
          rw [h1, h2]
          field_simp

end Tools

/-- The inverse bound in (21.10) [eq:W32]: the free map is an isometry, so a form error at most
one half gives the constant two. -/
theorem tilt_inverse {N : ℕ} [NeZero N] {ε h m₀ m : ℝ} (hh : 0 < h) (hε : ε ≤ 1 / 2)
    (hm : ∀ k : Site N, 0 < tiltW h 1 m k) {Y Z : Site N → ℝ} (hY : TiltClose ε h m₀ m Y Z)
    {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (g : Site N → ℂ) :
    Real.sqrt (wForm (h * N) (tiltW h 1 m) g) ≤ 2 * Real.sqrt (wForm (h * N)
      (fun k => (tiltW h 1 m k)⁻¹) (conjOp h (tiltZ N h τ) m₀ Y Z g)) := by
  obtain ⟨f, hf, hI⟩ := event_isometry hm hτ g
  set a := Real.sqrt (wForm (h * N) (tiltW h 1 m) g) with ha
  set b := Real.sqrt (wForm (h * N) (fun k => (tiltW h 1 m k)⁻¹)
    (conjOp h (tiltZ N h τ) m₀ Y Z g)) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have haa : a * a = wForm (h * N) (tiltW h 1 m) g :=
    Real.mul_self_sqrt (event_wForm_nonneg _ hm g)
  have h1 := wForm_duality hh hm f (conjOp h (tiltZ N h τ) m₀ Y Z g)
  have h2 := hY τ hτ f g
  rw [hf, ← ha] at h1 h2
  rw [← hb] at h1
  have e : ((a * a : ℝ) : ℂ) =
      (h : ℂ) ^ 2 * (∑ x, star (f x) * conjOp h (tiltZ N h τ) m₀ Y Z g x) -
      (h : ℂ) ^ 2 * ∑ x, star (f x) * (conjOp h (tiltZ N h τ) m₀ Y Z g x -
        (annLap h (tiltZ N h τ) g x - ((m : ℝ) : ℂ) * g x)) := by
    rw [haa, ← hI, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
  have h3 : a * a ≤ a * b + ε * (a * a) := by
    have h4 := norm_sub_le ((h : ℂ) ^ 2 * ∑ x, star (f x) * conjOp h (tiltZ N h τ) m₀ Y Z g x)
      ((h : ℂ) ^ 2 * ∑ x, star (f x) * (conjOp h (tiltZ N h τ) m₀ Y Z g x -
        (annLap h (tiltZ N h τ) g x - ((m : ℝ) : ℂ) * g x)))
    rw [← e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha0 ha0)] at h4
    exact h4.trans (add_le_add h1 h2)
  have h5 : ε * (a * a) ≤ 1 / 2 * (a * a) := mul_le_mul_of_nonneg_right hε (mul_nonneg ha0 ha0)
  rcases ha0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have h6 : a * a ≤ a * (2 * b) := by linarith
    exact le_of_mul_le_mul_left h6 h0

/-! ### Smallness in the range `R (1 + log u) ≤ κ u` -/

/-- A union bound: outside four sets of measure at most `1/8` each, at least half
of the mass remains. -/
private lemma event_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S B₁ B₂ B₃ B₄ : Set Ω} (h₁ : μ B₁ ≤ ENNReal.ofReal (1 / 8))
    (h₂ : μ B₂ ≤ ENNReal.ofReal (1 / 8)) (h₃ : μ B₃ ≤ ENNReal.ofReal (1 / 8))
    (h₄ : μ B₄ ≤ ENNReal.ofReal (1 / 8))
    (hS : ∀ x, x ∉ B₁ → x ∉ B₂ → x ∉ B₃ → x ∉ B₄ → x ∈ S) : 1 / 2 ≤ μ S := by
  have hcover : (Set.univ : Set Ω) ⊆ S ∪ (B₁ ∪ B₂ ∪ (B₃ ∪ B₄)) := by
    intro x _
    by_contra hx
    simp only [Set.mem_union, not_or] at hx
    exact hx.1 (hS x hx.2.1.1 hx.2.1.2 hx.2.2.1 hx.2.2.2)
  have hB : μ (B₁ ∪ B₂ ∪ (B₃ ∪ B₄)) ≤ 1 / 2 := by
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add h₁ h₂)) ((measure_union_le _ _).trans (add_le_add h₃ h₄))).trans ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    refine le_of_eq ?_
    rw [show (1 / 8 + 1 / 8 + (1 / 8 + 1 / 8) : ℝ) = 1 / 2 by norm_num,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h1 : (1 / 2 : ENNReal) + 1 / 2 ≤ μ S + 1 / 2 := by
    rw [ENNReal.add_halves]
    refine (measure_univ (μ := μ)).ge.trans ?_
    exact (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add le_rfl hB))
  exact (ENNReal.add_le_add_iff_right (by simp)).1 h1

/-- The supremum bound in (21.6) [eq:W30] times `R` is at most `C κ`. -/
private lemma event_sup_small {C R u κ : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hu : 1 ≤ u)
    (hκ : R * (1 + Real.log u) ≤ κ * u) :
    0 ≤ C * Real.sqrt (1 + Real.log u) / u ∧ C * Real.sqrt (1 + Real.log u) / u * R ≤ C * κ ∧
      C * Real.sqrt (1 + Real.log u) / u ≤ C * κ := by
  have hu0 : 0 < u := by linarith
  have hlog := Real.log_nonneg hu
  have hs : Real.sqrt (1 + Real.log u) ≤ 1 + Real.log u :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h0 : 0 ≤ C * Real.sqrt (1 + Real.log u) / u :=
    div_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hu0.le
  have h1 : C * Real.sqrt (1 + Real.log u) / u * R ≤ C * κ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hu0]
    have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ C * R by positivity)
    have h3 := mul_le_mul_of_nonneg_left hκ hC
    linarith
  exact ⟨h0, h1, (le_mul_of_one_le_right h0 hR).trans h1⟩

/-- `x² e^{-cx} ≤ 6/(c³ x)`. -/
private lemma event_exp_small {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    x ^ 2 * Real.exp (-(c * x)) ≤ 6 / (c ^ 3 * x) := by
  have h1 := Real.pow_div_factorial_le_exp (c * x) (by positivity) 3
  have h2 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h2, div_le_iff₀ (by norm_num)] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  calc x ^ 2 * (c ^ 3 * x) = (c * x) ^ 3 := by ring
    _ ≤ _ := by linarith

/-- The scaled energy gap `d/h²` is in `[0, 1]`, and `log (1/h) ≤ 2πu` (after (21.5)
[eq:W29]). -/
private lemma event_mesh {N : ℕ} [NeZero N] {M d h u γ : ℝ} (hM : 1 ≤ M) (hd : 0 ≤ d)
    (hd4 : d ≤ 4) (hu : u = edgeU M (4 - d)) (hh : h = Real.sqrt (u / M))
    (hR : AnnRange N h u γ) :
    0 ≤ d / h ^ 2 ∧ d / h ^ 2 ≤ 1 ∧ Real.log (1 / h) ≤ 2 * Real.pi * u := by
  have hM0 : 0 < M := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hR.one_le_u
  refine ⟨by positivity, ?_, ?_⟩
  · have e : u = M * d + Real.log M / (4 * Real.pi) := by
      rw [hu, edgeU, abs_of_nonneg (by linarith)]
      ring
    have h1 : 0 ≤ Real.log M / (4 * Real.pi) := div_nonneg (Real.log_nonneg hM) (by positivity)
    rw [hh, Real.sq_sqrt (by positivity), div_le_one (by positivity), le_div_iff₀ hM0]
    linarith
  · obtain ⟨_, _, H⟩ := mean_main
    have h1 := (H N M d h u γ hM hd hd4 hu hh hR).2.1
    rwa [div_le_one (by positivity)] at h1

/-- The local bounds are monotone in the constant. -/
private lemma event_loc_mono {N : ℕ} [NeZero N] {K K' h u : ℝ} (hK : K ≤ K') {Y : Site N → ℝ}
    (hY : CorrLoc K h u Y) : CorrLoc K' h u Y := fun a => (hY a).trans hK

/-- The four conditions on `κ` hold together for some `κ ∈ (0, 1]`. -/
private lemma event_kappa {b₁ b₂ b₃ b₄ : ℝ} (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂) (h₃ : 0 ≤ b₃)
    (h₄ : 0 ≤ b₄) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ b₁ * κ ≤ 1 ∧ b₂ * κ ≤ 1 ∧ b₃ * κ ≤ 1 ∧
      b₄ * κ ≤ 1 := by
  have hs : 0 < 1 + b₁ + b₂ + b₃ + b₄ := by positivity
  refine ⟨(1 + b₁ + b₂ + b₃ + b₄)⁻¹, inv_pos.mpr hs, inv_le_one_of_one_le₀ (by linarith), ?_, ?_,
    ?_, ?_⟩ <;>
  · rw [← div_eq_mul_inv, div_le_one hs]
    linarith

/-- The set of probability at least one half of §21.3 [sub:propagate-3], on every square with
`R (1 + log u) ≤ κ u`. The constant `C` of the local bounds does not depend on `ε`. -/
theorem tilt_half : ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ κ u₀ : ℝ, 0 < κ ∧
    ∀ (N : ℕ) [NeZero N] (M d h u γ : ℝ), 1 ≤ M → 0 ≤ d → d ≤ d₀ → u = edgeU M (4 - d) →
    h = Real.sqrt (u / M) → u₀ ≤ u → AnnRange N h u γ → h * N * (1 + Real.log u) ≤ κ * u →
    1 / 2 ≤ noiseLaw N {X | (∀ x, |corr h u γ X x| ≤ C * Real.sqrt (1 + Real.log u) / u) ∧
      CorrLoc C h u (corr h u γ X) ∧
      TiltClose ε h (d / h ^ 2) (d / h ^ 2 + corrMean N h u γ) (corr h u γ X)
        (noiseZ h u γ X)} := by
  obtain ⟨d₁, u₁, hd₁, hu₁, Hm⟩ := mean_range
  obtain ⟨A, hA, HA⟩ := countWeight_tilt
  obtain ⟨CW, hCW, HW⟩ := corrW_form_tail hA
  obtain ⟨CV, hCV, HV⟩ := corrV_form_tail hA
  obtain ⟨C₃, hC₃, H₃⟩ := sum_pow_le hA 3
  obtain ⟨CS, hCS, HS⟩ := corr_sup_tail 1 1
  obtain ⟨K, cK, hK, hcK, HK⟩ := corr_local_tail (2 * Real.pi)
  obtain ⟨CH, hCH, HH⟩ := tilt_sobolev
  obtain ⟨C₄, hC₄, H₄⟩ := embed_four hA
  obtain ⟨CF, hCF, HF⟩ := conj_form_le
  refine ⟨min d₁ 4, max CS K, lt_min hd₁ (by norm_num), lt_max_of_lt_left hCS, fun ε hε => ?_⟩
  set η := ε / 4 with hη
  have hη0 : 0 < η := by positivity
  set B := 2 * CH + Real.sqrt (K * C₄) with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨κ, hκ0, hκ1, hκS, hκW, hκV, hκF⟩ := event_kappa (b₁ := CS) (b₂ := 8 * CW / η ^ 2)
    (b₃ := 1000 * (CV / η ^ 2) ^ 3 * C₃) (b₄ := 2 * (CF * CS * B) / ε) hCS.le (by positivity)
    (by positivity) (by positivity)
  refine ⟨κ, max u₁ (max (8 * CS) (48 * K / cK ^ 3)), hκ0, ?_⟩
  intro N _ M d h u γ hM hd hdd hu hh hu₀ hR hRu
  have hu₁' : u₁ ≤ u := (le_max_left _ _).trans hu₀
  have huS : 8 * CS ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu₀
  have huK : 48 * K / cK ^ 3 ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu₀
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hR.one_le_u
  have hlog := Real.log_nonneg hR.one_le_u
  have hR0 : 0 < h * N := lt_of_lt_of_le one_pos hR.side
  obtain ⟨hm00, hm01, hmesh⟩ := event_mesh hM hd (hdd.trans (min_le_right _ _)) hu hh hR
  obtain ⟨-, hm1, hm3⟩ := Hm N M d h u γ hM hd (hdd.trans (min_le_left _ _)) hu hh hu₁' hR.side
    hR.half_le hR.le_two
  set m := d / h ^ 2 + corrMean N h u γ with hm
  have hw := HA N h m hR.h_pos hR.h_le hR.side hm1 hm3
  have hwpos : ∀ k : Site N, 0 < tiltW h 1 m k := fun k =>
    lt_of_lt_of_le (by positivity) (hw.lower k)
  have hRκ : h * N ≤ κ * u :=
    (le_mul_of_one_le_right hR0.le (by linarith)).trans hRu
  have hRle : h * N ≤ u := hRκ.trans (mul_le_of_le_one_left hu0.le hκ1)
  have hprob : IsProbabilityMeasure (noiseLaw N) := by
    unfold noiseLaw
    infer_instance
  obtain ⟨ht0, htR, ht1⟩ := event_sup_small hCS.le hR.side hR.one_le_u hRu
  -- the probabilities of the four exceptional sets
  have p₁ : noiseLaw N {X | ¬ ∀ x, |corr h u γ X x| ≤ CS * Real.sqrt (1 + Real.log u) / u} ≤
      ENNReal.ofReal (1 / 8) := by
    refine (HS N h u γ hR (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hu0]
    linarith
  have p₂ : noiseLaw N {X | ¬ CorrLoc K h u (corr h u γ X)} ≤ ENNReal.ofReal (1 / 8) := by
    refine (HK N h u γ hR hmesh).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (h * N) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hR0.le hRle 2
    have h2 := event_exp_small hcK hu0
    calc K * (h * N) ^ 2 * Real.exp (-(cK * u)) ≤ K * u ^ 2 * Real.exp (-(cK * u)) := by gcongr
      _ = K * (u ^ 2 * Real.exp (-(cK * u))) := by ring
      _ ≤ K * (6 / (cK ^ 3 * u)) := mul_le_mul_of_nonneg_left h2 hK.le
      _ ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)] at huK
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          linarith
  have p₃ : noiseLaw N {X | ¬ FormLe h (tiltW h 1 m) (corrW h u γ X) η} ≤
      ENNReal.ofReal (1 / 8) := by
    refine (HW N h u γ _ hR hw η hη0).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (h * N) ^ 2 ≤ (κ * u) ^ 2 := pow_le_pow_left₀ hR0.le hRκ 2
    calc CW * (h * N) ^ 2 / (u * η) ^ 2 ≤ CW * (κ * u) ^ 2 / (u * η) ^ 2 := by gcongr
      _ = 8 * CW / η ^ 2 * κ * κ / 8 := by
          field_simp
      _ ≤ 1 * 1 / 8 := by gcongr
      _ = 1 / 8 := by norm_num
  have p₄ : noiseLaw N {X | ¬ FormLe h (tiltW h 1 m) (fun x => u * corr h u γ X x) η} ≤
      ENNReal.ofReal (1 / 8) := by
    refine (HV N h u γ _ hR hw 3 (by norm_num) η hη0).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := (H₃ N (h * N) _ hR.side hw).1 le_rfl
    have h2 : (h * N * (1 + Real.log u)) ^ 3 ≤ (κ * u) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hRu 3
    have h3 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ0.le hκ1
    have h4 : (2 * ((3 : ℕ) : ℝ) - 1) = 5 := by norm_num
    rw [h4]
    calc 5 ^ 3 * (CV * (1 + Real.log u) / (u * η ^ 2)) ^ 3 * ∑ k, (tiltW h 1 m k ^ 3)⁻¹
        ≤ 5 ^ 3 * (CV * (1 + Real.log u) / (u * η ^ 2)) ^ 3 * (C₃ * (h * N) ^ 3) := by gcongr
      _ = 125 * (CV / η ^ 2) ^ 3 * C₃ * ((h * N * (1 + Real.log u)) ^ 3 / u ^ 3) := by
          field_simp
          ring
      _ ≤ 125 * (CV / η ^ 2) ^ 3 * C₃ * ((κ * u) ^ 3 / u ^ 3) := by gcongr
      _ = 1000 * (CV / η ^ 2) ^ 3 * C₃ * κ * κ ^ 2 / 8 := by
          field_simp
          norm_num
      _ ≤ 1 * 1 / 8 := by gcongr
      _ = 1 / 8 := by norm_num
  -- the deterministic part
  refine event_half p₁ p₂ p₃ p₄ fun X h₁ h₂ h₃ h₄ => ?_
  have hsup : ∀ x, |corr h u γ X x| ≤ CS * Real.sqrt (1 + Real.log u) / u := not_not.mp h₁
  have hloc : CorrLoc K h u (corr h u γ X) := not_not.mp h₂
  have hW : FormLe h (tiltW h 1 m) (fun x => corrQ h (corr h u γ X) x - corrMean N h u γ) η :=
    not_not.mp h₃
  have hV : FormLe h (tiltW h 1 m) (fun x => u * corr h u γ X x) η := not_not.mp h₄
  refine ⟨fun x => (hsup x).trans ?_, event_loc_mono (le_max_right _ _) hloc, ?_⟩
  · gcongr
    exact le_max_left _ _
  intro τ hτ f g
  obtain ⟨hζ0, hζ1, hζ2⟩ := (tilt_basic (N := N) (m := m) hR.h_pos hR.h_le hR.side).2 τ hτ
  refine (HF N h u (d / h ^ 2) (corrMean N h u γ) (CS * Real.sqrt (1 + Real.log u) / u) η η K
    (CH * (h * N)) C₄ (tiltZ N h τ) (tiltW h 1 m) (corr h u γ X) (noiseZ h u γ X) hR.h_pos
    hR.h_le hR.side hζ0 hζ1 hζ2 hwpos (corr_eq hR.h_pos hu0 X) hsup (ht1.trans hκS) hloc hW hV
    (HH N h m hR.h_pos hR.h_le hR.side hm1 hm3).2 (H₄ N h _ hR.h_pos hR.side hw) f g).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  set t := CS * Real.sqrt (1 + Real.log u) / u with ht
  rw [abs_of_nonneg hm00]
  have h5 : CF * t * ((1 + d / h ^ 2) * (CH * (h * N)) + Real.sqrt (K * C₄) * (h * N)) ≤
      ε / 2 := by
    calc CF * t * ((1 + d / h ^ 2) * (CH * (h * N)) + Real.sqrt (K * C₄) * (h * N))
        ≤ CF * t * ((1 + 1) * (CH * (h * N)) + Real.sqrt (K * C₄) * (h * N)) := by gcongr
      _ = CF * B * (t * (h * N)) := by rw [hB]; ring
      _ ≤ CF * B * (CS * κ) := by gcongr
      _ = 2 * (CF * CS * B) / ε * κ * (ε / 2) := by field_simp
      _ ≤ 1 * (ε / 2) := by gcongr
      _ = ε / 2 := one_mul _
  linarith

section Shift

variable {N : ℕ} [NeZero N]

/-! ### A further potential -/

omit [NeZero N] in
/-- A further potential `v` enters the conjugated operator as `-e^{2Y} v`. -/
private lemma event_shift (h : ℝ) (ζ : ℂ) (m₀ : ℝ) (Y Z v : Site N → ℝ) (g : Site N → ℂ)
    (x : Site N) : conjOp h ζ m₀ Y (fun x => Z x + v x) g x =
      conjOp h ζ m₀ Y Z g x - ((Real.exp (2 * Y x) * v x : ℝ) : ℂ) * g x := by
  have e : Real.exp (2 * Y x) = Real.exp (Y x) * Real.exp (Y x) := by
    rw [← Real.exp_add, two_mul]
  unfold conjOp
  rw [e]
  push_cast
  ring

/-- The forms with a further potential: the errors add. -/
private lemma event_close_add {ε b h m₀ m : ℝ} {Y Z v : Site N → ℝ}
    (hY : TiltClose ε h m₀ m Y Z)
    (hv : FormLe h (tiltW h 1 m) (fun x => Real.exp (2 * Y x) * v x) b) :
    TiltClose (ε + b) h m₀ m Y (fun x => Z x + v x) := by
  intro τ hτ f g
  have e : (h : ℂ) ^ 2 * ∑ x, star (f x) * (conjOp h (tiltZ N h τ) m₀ Y (fun x => Z x + v x) g x -
        (annLap h (tiltZ N h τ) g x - ((m : ℝ) : ℂ) * g x)) =
      (h : ℂ) ^ 2 * (∑ x, star (f x) * (conjOp h (tiltZ N h τ) m₀ Y Z g x -
        (annLap h (tiltZ N h τ) g x - ((m : ℝ) : ℂ) * g x))) -
      (h : ℂ) ^ 2 * ∑ x, star (f x) * ((Real.exp (2 * Y x) * v x : ℝ) : ℂ) * g x := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [event_shift]
    ring
  rw [e, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hY τ hτ f g) (hv f g))

/-- For `|Y| ≤ 1` the factor `e^{2Y}` costs at most `e² < 7.4` in the second norm. -/
private lemma event_weighted_sum {h : ℝ} {Y v : Site N → ℝ} (hY : ∀ x, |Y x| ≤ 1) :
    h ^ 2 * ∑ x, (Real.exp (2 * Y x) * v x) ^ 2 ≤ 55 * (h ^ 2 * ∑ x, v x ^ 2) := by
  have he : Real.exp 2 ≤ 7.4 := by
    have h1 := Real.exp_one_lt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos 1]
  rw [mul_left_comm 55, Finset.mul_sum Finset.univ _ (55 : ℝ)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg h)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h2 : Real.exp (2 * Y x) ≤ 7.4 :=
    (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hY x)).2])).trans he
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h2 2).trans (by norm_num)

/-! ### Unit squares and nearby inputs -/

/-- The part of the square within scaled distance one of a site has mass at most `25/4`. -/
private lemma event_ball_mass {h : ℝ} (h0 : 0 < h) (hh : h ≤ 1 / 2) (a : Site N) :
    h ^ 2 * ((Finset.univ.filter fun x : Site N => h * torusDist a x ≤ 1).card : ℝ) ≤
      25 / 4 := by
  set r : ℕ := ⌊1 / h⌋₊ with hr
  have hrh : h * r ≤ 1 := by
    have h1 := Nat.floor_le (show 0 ≤ 1 / h by positivity)
    rwa [← hr, le_div_iff₀ h0, mul_comm] at h1
  have key : ∀ s t : ZMod N, cyclicDist s t ≤ r →
      ∃ i ∈ Finset.range (2 * r + 1), s + (r : ZMod N) - (i : ZMod N) = t := by
    intro s t hst
    rcases min_le_iff.mp hst with h1 | h1
    · refine ⟨r + (s - t).val, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    · refine ⟨r - (t - s).val, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.cast_sub h1, ZMod.natCast_zmod_val]
      ring
  have hsub : (Finset.univ.filter fun x : Site N => h * torusDist a x ≤ 1) ⊆
      (Finset.range (2 * r + 1) ×ˢ Finset.range (2 * r + 1)).image fun p : ℕ × ℕ =>
        (a.1 + (r : ZMod N) - (p.1 : ZMod N), a.2 + (r : ZMod N) - (p.2 : ZMod N)) := by
    intro x hx
    have h1 : h * torusDist a x ≤ 1 := (Finset.mem_filter.mp hx).2
    have h2 : torusDist a x ≤ r := Nat.le_floor (by rwa [le_div_iff₀ h0, mul_comm])
    obtain ⟨i, hi, ei⟩ := key a.1 x.1 ((le_max_left _ _).trans h2)
    obtain ⟨j, hj, ej⟩ := key a.2 x.2 ((le_max_right _ _).trans h2)
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, Prod.ext ei ej⟩
  have hcard : ((Finset.univ.filter fun x : Site N => h * torusDist a x ≤ 1).card : ℝ) ≤
      (2 * r + 1) * (2 * r + 1) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_product, Finset.card_range] at h1
    exact_mod_cast h1
  have h3 : h * (2 * r + 1) ≤ 5 / 2 := by linarith
  calc h ^ 2 * ((Finset.univ.filter fun x : Site N => h * torusDist a x ≤ 1).card : ℝ)
      ≤ h ^ 2 * ((2 * r + 1) * (2 * r + 1)) := mul_le_mul_of_nonneg_left hcard (sq_nonneg h)
    _ = (h * (2 * r + 1)) * (h * (2 * r + 1)) := by ring
    _ ≤ 5 / 2 * (5 / 2) := mul_le_mul h3 h3 (by positivity) (by norm_num)
    _ = 25 / 4 := by norm_num

/-- The second norm on a unit square of the potential `q = m₀ + V + Q + 𝓡 + v` in (21.10)
[eq:W32], from the local bounds (21.6) [eq:W30]. -/
private lemma event_local_q {K h u m₀ : ℝ} (h0 : 0 < h) (hh : h ≤ 1 / 2) (hm0 : 0 ≤ m₀)
    (hm1 : m₀ ≤ 1) {Y v : Site N → ℝ} (hY : ∀ x, |Y x| ≤ 1) (hK : CorrLoc K h u Y)
    (hv : h ^ 2 * ∑ x, v x ^ 2 ≤ 5 / 2) (a : Site N) :
    h ^ 2 * ∑ x with h * torusDist a x ≤ 1,
      (m₀ + u * Y x + corrQ h Y x + gridRem Y x / (h * N) ^ 2 + v x) ^ 2 ≤ 45 + 390 * K := by
  have hpt : ∀ x, (m₀ + u * Y x + corrQ h Y x + gridRem Y x / (h * N) ^ 2 + v x) ^ 2 ≤
      5 * 1 + 325 * (((Y (x + (1, 0)) - Y x) / h) ^ 4 + ((Y (x + (0, 1)) - Y x) / h) ^ 4 +
        (u * Y x) ^ 2 + corrQ h Y x ^ 2) + 5 * v x ^ 2 := by
    intro x
    have hr : (gridRem Y x / (h * N) ^ 2) ^ 2 ≤ 64 * corrQ h Y x ^ 2 := by
      have h1 := rem_le_quad le_rfl hY x
      have h2 : |gridRem Y x / (h * N) ^ 2| ≤ 8 * corrQ h Y x := by
        rw [abs_div, abs_of_nonneg (sq_nonneg (h * (N : ℝ))), corrQ, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans (le_of_eq (by ring))
    have h4 : ∀ z : ℝ, 0 ≤ z ^ 4 := fun z => Even.pow_nonneg (by decide) z
    have h5 : ∀ α β c d e : ℝ, (α + β + c + d + e) ^ 2 ≤
        5 * (α ^ 2 + β ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
      intro α β c d e
      nlinarith [sq_nonneg (α - β), sq_nonneg (α - c), sq_nonneg (α - d), sq_nonneg (α - e),
        sq_nonneg (β - c), sq_nonneg (β - d), sq_nonneg (β - e), sq_nonneg (c - d),
        sq_nonneg (c - e), sq_nonneg (d - e)]
    have h6 : m₀ ^ 2 ≤ 1 := pow_le_one₀ hm0 hm1
    refine (h5 _ _ _ _ _).trans ?_
    linarith [h4 ((Y (x + (1, 0)) - Y x) / h), h4 ((Y (x + (0, 1)) - Y x) / h),
      sq_nonneg (u * Y x), sq_nonneg (corrQ h Y x)]
  have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    fun x (_ : x ∈ Finset.univ.filter fun x : Site N => h * torusDist a x ≤ 1) => hpt x)
    (sq_nonneg h)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, mul_add, mul_add, mul_left_comm (h ^ 2) 325,
    mul_left_comm (h ^ 2) 5] at h1
  have h2 := hK a
  have h3 := event_ball_mass h0 hh a
  have h4 : h ^ 2 * ∑ x with h * torusDist a x ≤ 1, v x ^ 2 ≤ 5 / 2 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun x _ _ => sq_nonneg _) (sq_nonneg h)).trans hv
  have h5 : 0 ≤ K := by
    refine le_trans (mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun x _ => ?_)) h2
    have h4 : ∀ z : ℝ, 0 ≤ z ^ 4 := fun z => Even.pow_nonneg (by decide) z
    exact add_nonneg (add_nonneg (add_nonneg (h4 _) (h4 _)) (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- The second norm of a difference of two inputs `Z` in terms of the standard Gaussians
(§21.3 [sub:propagate-3]). -/
private lemma event_noise_sub {h u γ : ℝ} (h0 : 0 < h) (hu : 0 < u) (hγ : 0 ≤ γ)
    (X X₀ : Site N → ℝ) :
    h ^ 2 * ∑ x, (noiseZ h u γ X x - noiseZ h u γ X₀ x) ^ 2 =
      γ / u * ∑ x, (X x - X₀ x) ^ 2 := by
  have e : ∀ x, (noiseZ h u γ X x - noiseZ h u γ X₀ x) ^ 2 =
      γ / (h ^ 2 * u) * (X x - X₀ x) ^ 2 := by
    intro x
    unfold noiseZ
    rw [← sub_div, ← mul_sub, div_pow, mul_pow, mul_pow, Real.sq_sqrt hγ, Real.sq_sqrt hu.le]
    ring
  rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.mul_sum, ← mul_assoc]
  field_simp

/-- The Gaussian exponent at the radius `r = (δ/4) √(u/γ)`. -/
private lemma event_exponent {δ u γ r : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hγ2 : γ ≤ 2)
    (hu : 178 / δ ^ 2 ≤ u) (hr0 : 0 ≤ r) (hr : r ^ 2 = δ ^ 2 / 16 * (u / γ)) :
    δ ^ 2 / 256 * u ≤ max (r - Real.sqrt (2 * Real.log 2)) 0 ^ 2 / 2 := by
  have hu' : 178 ≤ u * δ ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hu
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have h1 : δ ^ 2 * u / 32 ≤ r ^ 2 := by
    rw [hr]
    have : u / 2 ≤ u / γ := div_le_div_of_nonneg_left hu0.le hγ hγ2
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ δ ^ 2 / 16 by positivity)
    linarith
  have h2 : 2 * Real.sqrt (2 * Real.log 2) ≤ r := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hr0 ?_
    have hl := Real.log_two_lt_d9
    have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have h3 : r / 2 ≤ max (r - Real.sqrt (2 * Real.log 2)) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  linarith [show (r / 2) ^ 2 = r ^ 2 / 4 by ring]

end Shift

/-- (21.10) [eq:W32]: outside probability `e^{-cu}` there is one gauge `Y` such that for every
further potential `z` of second norm at most `δ` both forms are close to the free ones, and the
bond expansion holds with a potential `q` bounded in second norm on unit squares. -/
theorem tilt_event : ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ κ δ c u₀ : ℝ, 0 < κ ∧
    0 < δ ∧ 0 < c ∧ ∀ (N : ℕ) [NeZero N] (M d h u γ : ℝ), 1 ≤ M → 0 ≤ d → d ≤ d₀ →
    u = edgeU M (4 - d) → h = Real.sqrt (u / M) → u₀ ≤ u → AnnRange N h u γ →
    h * N * (1 + Real.log u) ≤ κ * u → ∃ G : Set (Site N → ℝ), IsClosed G ∧
      noiseLaw N Gᶜ ≤ ENNReal.ofReal (Real.exp (-(c * u))) ∧ ∀ X ∈ G, ∃ Y : Site N → ℝ,
        (∀ x, |Y x| ≤ C * Real.sqrt (1 + Real.log u) / u) ∧ CorrLoc C h u Y ∧
        ∀ z : Site N → ℝ, h ^ 2 * ∑ x, z x ^ 2 ≤ δ ^ 2 →
          TiltClose ε h (d / h ^ 2) (d / h ^ 2 + corrMean N h u γ) Y
            (fun x => noiseZ h u γ X x + z x) ∧
          ∃ q : Site N → ℝ, (∀ a, h ^ 2 * ∑ x with h * torusDist a x ≤ 1, q x ^ 2 ≤ C) ∧
            ∀ (ζ : ℂ) (g : Site N → ℂ) (x : Site N),
              conjOp h ζ (d / h ^ 2) Y (fun x => noiseZ h u γ X x + z x) g x =
                annDiv h ζ (fun x => Real.exp (Y x + Y (x + (1, 0))))
                  (fun x => Real.exp (Y x + Y (x + (0, 1)))) g x -
                ((Real.exp (2 * Y x) * q x : ℝ) : ℂ) * g x := by
  obtain ⟨d₁, C₀, hd₁, hC₀, H₀⟩ := tilt_half
  obtain ⟨d₂, u₂, hd₂, -, Hm⟩ := mean_range
  obtain ⟨A, hA, HA⟩ := countWeight_tilt
  obtain ⟨CP, hCP, HP⟩ := embed_potential hA
  refine ⟨min d₁ (min d₂ 4), 45 + 390 * C₀, lt_min hd₁ (lt_min hd₂ (by norm_num)),
    by positivity, fun ε hε => ?_⟩
  obtain ⟨κ₀, u₀, hκ₀, Hh⟩ := H₀ (ε / 2) (by positivity)
  set δ := min 1 (ε / (24 * CP)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : CP * (12 * δ) ≤ ε / 2 := by
    have h1 : δ ≤ ε / (24 * CP) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨min κ₀ (1 / C₀), δ, δ ^ 2 / 256, max u₀ (max u₂ (178 / δ ^ 2)),
    lt_min hκ₀ (by positivity), hδ, by positivity, ?_⟩
  intro N _ M d h u γ hM hd hdd hu hh hu₀ hR hRu
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hR.one_le_u
  have hγ : 0 < γ := lt_of_lt_of_le one_half_pos hR.half_le
  have hhalf := Hh N M d h u γ hM hd (hdd.trans (min_le_left _ _)) hu hh
    ((le_max_left _ _).trans hu₀) hR
    (hRu.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu0.le))
  obtain ⟨hm00, hm01, -⟩ := event_mesh hM hd
    (hdd.trans ((min_le_right _ _).trans (min_le_right _ _))) hu hh hR
  obtain ⟨-, hm1, hm3⟩ := Hm N M d h u γ hM hd
    (hdd.trans ((min_le_right _ _).trans (min_le_left _ _))) hu hh
    (((le_max_left _ _).trans (le_max_right _ _)).trans hu₀) hR.side hR.half_le hR.le_two
  set m := d / h ^ 2 + corrMean N h u γ with hm
  have hw := HA N h m hR.h_pos hR.h_le hR.side hm1 hm3
  set S := {X : Site N → ℝ |
    (∀ x, |corr h u γ X x| ≤ C₀ * Real.sqrt (1 + Real.log u) / u) ∧
      CorrLoc C₀ h u (corr h u γ X) ∧
      TiltClose (ε / 2) h (d / h ^ 2) m (corr h u γ X) (noiseZ h u γ X)} with hS
  have hne : S.Nonempty := by
    by_contra h1
    rw [Set.not_nonempty_iff_eq_empty.mp h1, measure_empty] at hhalf
    exact absurd hhalf (by simp)
  set r := δ / 4 * Real.sqrt (u / γ) with hr
  have hr0 : 0 < r := by positivity
  have hrsq : r ^ 2 = δ ^ 2 / 16 * (u / γ) := by
    rw [hr, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  refine ⟨{X | Metric.infDist (WithLp.toLp 2 X) (WithLp.toLp 2 '' S) ≤ r}, ?_, ?_, ?_⟩
  · exact isClosed_le ((Metric.continuous_infDist_pt _).comp (PiLp.continuous_toLp 2 _))
      continuous_const
  · have e : {X : Site N → ℝ | Metric.infDist (WithLp.toLp 2 X) (WithLp.toLp 2 '' S) ≤ r}ᶜ =
        {X | r < Metric.infDist (WithLp.toLp 2 X) (WithLp.toLp 2 '' S)} := by
      ext X
      exact not_le (α := ℝ)
    rw [e]
    refine (gaussDist_tail_le S hhalf hr0.le).trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (neg_le_neg ?_)))
    exact event_exponent hδ hγ hR.le_two
      (((le_max_right _ _).trans (le_max_right _ _)).trans hu₀) hr0.le hrsq
  intro X hX
  -- the nearby input
  obtain ⟨_, ⟨X₀, hX₀, rfl⟩, hdist⟩ := (Metric.infDist_lt_iff (hne.image _)).mp
    (lt_of_le_of_lt (show Metric.infDist (WithLp.toLp 2 X) (WithLp.toLp 2 '' S) ≤ r from hX)
      (show r < 2 * r by linarith))
  obtain ⟨hsup, hloc, hclose⟩ := hX₀
  have hX2 : ∑ x, (X x - X₀ x) ^ 2 ≤ 4 * r ^ 2 := by
    have h1 := pow_le_pow_left₀ dist_nonneg hdist.le 2
    rw [EuclideanSpace.dist_sq_eq] at h1
    simp only [Real.dist_eq, sq_abs] at h1
    linarith [show (2 * r) ^ 2 = 4 * r ^ 2 by ring]
  have hz₀ : h ^ 2 * ∑ x, (noiseZ h u γ X x - noiseZ h u γ X₀ x) ^ 2 ≤ δ ^ 2 / 4 := by
    rw [event_noise_sub hR.h_pos hu0 hγ.le]
    refine (mul_le_mul_of_nonneg_left hX2 (by positivity)).trans (le_of_eq ?_)
    rw [hrsq]
    field_simp
    norm_num
  have hY1 : ∀ x, |corr h u γ X₀ x| ≤ 1 := fun x => by
    refine (hsup x).trans ((event_sup_small hC₀.le hR.side hR.one_le_u hRu).2.2.trans ?_)
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le).trans (le_of_eq ?_)
    field_simp
  refine ⟨corr h u γ X₀, fun x => (hsup x).trans ?_, event_loc_mono (by linarith) hloc, ?_⟩
  · gcongr
    linarith
  intro z hz
  set v : Site N → ℝ := fun x => noiseZ h u γ X x - noiseZ h u γ X₀ x + z x with hv
  have eZ : (fun x => noiseZ h u γ X x + z x) = fun x => noiseZ h u γ X₀ x + v x := by
    funext x
    rw [hv]
    ring
  have hv2 : h ^ 2 * ∑ x, v x ^ 2 ≤ 5 / 2 * δ ^ 2 := by
    have h1 : h ^ 2 * ∑ x, v x ^ 2 ≤
        2 * (h ^ 2 * ∑ x, (noiseZ h u γ X x - noiseZ h u γ X₀ x) ^ 2) +
          2 * (h ^ 2 * ∑ x, z x ^ 2) := by
      rw [mul_left_comm 2, mul_left_comm 2, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_add]
      exact add_sq_le
    linarith
  rw [eZ]
  refine ⟨?_, fun x => d / h ^ 2 + u * corr h u γ X₀ x + corrQ h (corr h u γ X₀) x +
    gridRem (corr h u γ X₀) x / (h * N) ^ 2 + v x, ?_, ?_⟩
  · -- the forms
    have hB := HP N h _ hR.h_pos hR.side hw fun x => Real.exp (2 * corr h u γ X₀ x) * v x
    have hsq : Real.sqrt (h ^ 2 * ∑ x, (Real.exp (2 * corr h u γ X₀ x) * v x) ^ 2) ≤ 12 * δ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, (event_weighted_sum hY1).trans ?_⟩
      linarith [show (12 * δ) ^ 2 = 144 * δ ^ 2 by ring, sq_nonneg δ]
    have hsum := event_close_add hclose hB
    intro τ hτ f g
    refine (hsum τ hτ f g).trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    linarith [mul_le_mul_of_nonneg_left hsq hCP.le]
  · -- the potential on unit squares
    refine event_local_q hR.h_pos hR.h_le hm00 hm01 hY1 hloc (hv2.trans ?_)
    have h1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
    linarith
  · -- the bond expansion
    intro ζ g x
    rw [event_shift, conj_identity hR.h_pos.ne' ζ u (d / h ^ 2) (corr_eq hR.h_pos hu0 X₀) g x]
    unfold corrQ
    push_cast
    ring

end AndersonEdge.Annular
