module

public import AndersonEdge.Support.Shift
public import AndersonEdge.Volume.Couple
public import AndersonEdge.Volume.Match

/-!
# The matched state of the centered matrix

The trial state against the torus with the deterministic diagonal `W_z`: on the good patches and
without small gaps it matches one eigenvector, and after the scalar is removed the centered matrix
has an eigenvalue close to `v` whose state satisfies the two concentration inequalities with margin
`2 α`, §71.4 [ss:support:4].
-/

@[expose] public section

open AndersonEdge.Packet AndersonEdge.Well Matrix

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The property of the centered matrix of §71.4 [ss:support:4]: an eigenvalue within `τ` of `v`
whose state has mass at most `1/2 - α` in the balls of radius `r₁` and at least `1/2 + α` in a ball
of radius `r₂`. -/
def CentredGood (h τ v r₁ r₂ α : ℝ) (V : Site l → ℝ) : Prop :=
  ∃ (u : ℝ) (g : Site l → ℂ), |u - v| ≤ τ ∧ ∑ x, ‖g x‖ ^ 2 = 1 ∧
    scaledK 1 h 0 V *ᵥ g = (u : ℂ) • g ∧ (torusCurve h g).fn r₁ ≤ 1 / 2 - α ∧
      1 / 2 + α ≤ (torusCurve h g).fn r₂

/-! ### Auxiliary bounds -/

/-- The square of the norm on a set of sites is the sum of the squares. -/
private lemma wellMatch_sq {n : Type*} (ψ : n → ℂ) (S : Finset n) :
    vecOn ψ S ^ 2 = ∑ x ∈ S, ‖ψ x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The norm on a set of sites is monotone in the set. -/
private lemma wellMatch_mono {n : Type*} (ψ : n → ℂ) {S T : Finset n} (h : S ⊆ T) :
    vecOn ψ S ≤ vecOn ψ T :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _)

/-- A unit vector with norm at most `τ` outside `S` has norm at least `1 - τ` on `S`. -/
private lemma wellMatch_inside {n : Type*} [Fintype n] [DecidableEq n] {ψ : n → ℂ} {τ : ℝ}
    {S : Finset n} (h1 : ∑ x, ‖ψ x‖ ^ 2 = 1) (h2 : vecOn ψ Sᶜ ≤ τ) : 1 - τ ≤ vecOn ψ S := by
  have h3 := Finset.sum_add_sum_compl S fun x => ‖ψ x‖ ^ 2
  rw [← wellMatch_sq, ← wellMatch_sq, h1] at h3
  have n1 : 0 ≤ vecOn ψ S := Real.sqrt_nonneg _
  have n2 : 0 ≤ vecOn ψ Sᶜ := Real.sqrt_nonneg _
  nlinarith

/-- Two curves differ at a radius by at most their distance. -/
private lemma wellMatch_fn (F G : Curve) (t : ℝ) : |F.fn t - G.fn t| ≤ dist F G := by
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist (f := F.val) (g := G.val) (ENNReal.ofReal t)

/-- The radii of the cutoff in lattice units, with the two layers of the patches. -/
private lemma wellMatch_radii {h s ρ₀ ρ₁ ρ₂ ρ₃ : ℝ} (hh : 0 < h) (h0 : 0 ≤ ρ₀) (hs : 0 ≤ s)
    (h1 : ρ₀ + s + 2 * h ≤ ρ₁) (h2 : ρ₁ + 1 + 2 * h ≤ ρ₂) (h3 : ρ₂ + s + 3 * h ≤ ρ₃) :
    ⌊ρ₀ / h⌋₊ + ⌈s / h⌉₊ < ⌈ρ₁ / h⌉₊ ∧ ⌈ρ₁ / h⌉₊ < ⌊ρ₂ / h⌋₊ ∧ ⌊ρ₂ / h⌋₊ + ⌈s / h⌉₊ < ⌊ρ₃ / h⌋₊ ∧
      1 ≤ h * ((⌊ρ₂ / h⌋₊ : ℝ) - ⌈ρ₁ / h⌉₊) := by
  have q : ∀ {a b : ℝ} (k : ℝ), a + k * h ≤ b → a / h + k ≤ b / h := fun k hab => by
    rw [le_div_iff₀ hh, add_mul, div_mul_cancel₀ _ hh.ne']
    exact hab
  have q1 := q (a := ρ₀ + s) 2 h1
  have q2 := q (a := ρ₁ + 1) 2 h2
  have q3 := q (a := ρ₂ + s) 3 h3
  rw [add_div] at q1 q2 q3
  have p1 : 0 ≤ ρ₁ / h := div_nonneg (by linarith) hh.le
  have p2 : 0 ≤ ρ₂ / h := div_nonneg (by linarith) hh.le
  have a1 := Nat.floor_le (show 0 ≤ ρ₀ / h by positivity)
  have a2 := Nat.le_ceil (ρ₁ / h)
  have a3 := Nat.ceil_lt_add_one p1
  have a4 := Nat.floor_le p2
  have a5 := Nat.lt_floor_add_one (ρ₂ / h)
  have a6 := Nat.lt_floor_add_one (ρ₃ / h)
  have a7 := Nat.ceil_lt_add_one (show 0 ≤ s / h by positivity)
  have a8 : 0 < 1 / h := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ((⌊ρ₀ / h⌋₊ + ⌈s / h⌉₊ : ℕ) : ℝ) < ⌈ρ₁ / h⌉₊ := by push_cast; linarith
    exact_mod_cast this
  · have : ((⌈ρ₁ / h⌉₊ : ℕ) : ℝ) < ⌊ρ₂ / h⌋₊ := by linarith
    exact_mod_cast this
  · have : ((⌊ρ₂ / h⌋₊ + ⌈s / h⌉₊ : ℕ) : ℝ) < ⌊ρ₃ / h⌋₊ := by push_cast; linarith
    exact_mod_cast this
  · calc (1 : ℝ) = h * (1 / h) := by field_simp
      _ ≤ _ := by gcongr; linarith

/-- The patches of half side `ρ` fit into the torus. -/
private lemma wellMatch_side {h ρ : ℝ} {l : ℕ} (hh : 0 < h) (hρ : 0 ≤ ρ)
    (hl : 4 * ρ + 6 * h ≤ l * h) : 4 * ⌈ρ / h⌉₊ + 2 ≤ l := by
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ ρ / h by positivity)
  have h2 : 4 * (ρ / h) + 6 ≤ l := by
    refine le_of_mul_le_mul_right ?_ hh
    have e : (4 * (ρ / h) + 6) * h = 4 * ρ + 6 * h := by field_simp
    rw [e]
    exact hl
  have : ((4 * ⌈ρ / h⌉₊ + 2 : ℕ) : ℝ) ≤ l := by push_cast; linarith
  exact_mod_cast this

/-- The error of the matching for patches of side `1/4` in powers of `P`: `W = P²`, `δ = P^(-H)`
and `τ = P^(-(2H + 4))`. -/
private lemma wellMatch_row {h P H C : ℝ} {r₁ r₂ : ℕ} (hr : 1 ≤ h * ((r₂ : ℝ) - r₁)) (hP : 1 ≤ P)
    (hC : 0 < C) (hCP : 8 * C ≤ P) (hH : 0 ≤ H) :
    C * matchErr h (1 / 4) (P ^ 2) (P ^ (-H)) (P ^ (-(2 * H + 4))) r₁ r₂ ≤ P ^ (-H) := by
  have hP0 : 0 < P := by linarith
  have e0 : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
  have eτ : 0 < P ^ (-(2 * H + 4)) := Real.rpow_pos_of_pos hP0 _
  have eH : 0 < P ^ H := Real.rpow_pos_of_pos hP0 _
  have hinv : P ^ H * P ^ (-H) = 1 := by rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero]
  have h1 : P ^ 2 / (h * (r₂ - r₁) * (1 / 4) * P ^ (-H)) ≤ 4 * (P ^ 2 * P ^ H) := by
    rw [div_le_iff₀ (by positivity)]
    calc P ^ 2 = P ^ 2 * (P ^ H * P ^ (-H)) * 1 := by rw [hinv]; ring
      _ ≤ P ^ 2 * (P ^ H * P ^ (-H)) * (h * (r₂ - r₁)) := by gcongr
      _ = _ := by ring
  have h2 : 1 ≤ P ^ 2 * P ^ H :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP) (Real.one_le_rpow hP hH)
  have h3 : P ^ 2 * (P ^ 2 * P ^ H * P ^ (-(2 * H + 4))) = P ^ (-H) := by
    have e4 : P ^ (-(2 * H + 4)) = P ^ (-H) * P ^ (-H) * (P ^ 4)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hP0.le, ← Real.rpow_add hP0, ← Real.rpow_add hP0]
      refine congrArg (P ^ ·) ?_
      push_cast
      ring
    calc _ = P ^ 4 * (P ^ 4)⁻¹ * (P ^ H * P ^ (-H)) * P ^ (-H) := by rw [e4]; ring
      _ = _ := by rw [hinv, mul_inv_cancel₀ (by positivity), one_mul, one_mul]
  have h4 : 5 * C ≤ P ^ 2 := by nlinarith
  unfold matchErr
  calc C * ((P ^ 2 / (h * (r₂ - r₁) * (1 / 4) * P ^ (-H)) + 1) * P ^ (-(2 * H + 4)))
      ≤ C * ((4 * (P ^ 2 * P ^ H) + P ^ 2 * P ^ H) * P ^ (-(2 * H + 4))) := by gcongr
    _ = 5 * C * (P ^ 2 * P ^ H * P ^ (-(2 * H + 4))) := by ring
    _ ≤ P ^ 2 * (P ^ 2 * P ^ H * P ^ (-(2 * H + 4))) := by gcongr
    _ = _ := h3

/-- The window of the matching is below the gap. -/
private lemma wellMatch_window {P a H : ℝ} (hP : 2 ≤ P) (ha : a + 2 ≤ H) :
    2 * P ^ (-H) ≤ P ^ (-a) := by
  have hP0 : 0 < P := by linarith
  calc 2 * P ^ (-H) ≤ P * P ^ (-H) := by gcongr
    _ = P ^ (1 + -H) := by rw [Real.rpow_add hP0, Real.rpow_one]
    _ ≤ P ^ (-a) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- The matrix with the diagonal `Z` is the matrix of the field `U - h Z`. -/
private lemma wellMatch_field (sg : ℝ) {h : ℝ} (hh : 0 < h) (Z U : Site l → ℝ) :
    gapK sg h Z U = scaledK sg h 0 fun x => U x - h * Z x := by
  have e0 : scaledK sg h 0 (fun x => U x - h * Z x) = gapK sg h 0 fun x => U x - h * Z x := by
    unfold gapK addDiag
    simp
  rw [e0, gapK_eq sg hh Z U, gapK_eq sg hh 0]
  refine congrArg _ (funext fun x => ?_)
  rw [Pi.zero_apply]
  field_simp
  ring

/-- The gap condition depends on the matrix only. -/
private lemma wellMatch_gap {n : Type*} [Fintype n] [DecidableEq n] {K K' : Matrix n n ℂ}
    (h : K = K') (hK : K.IsHermitian) (hK' : K'.IsHermitian) (R ε : ℝ) :
    LowGap hK R ε ↔ LowGap hK' R ε := by
  subst h
  exact Iff.rfl

/-! ### The matching with a diagonal -/

/-- A bounded diagonal lowers the form bound by at most its size. -/
theorem formGE_diag {sg h W B₀ W' : ℝ} {Z U : Site l → ℝ} {Q Q' : Finset (Site l)}
    (hF : FormGE (scaledK sg h 0 U) W Q) (hQ : Q' ⊆ Q) (hZ : ∀ x, -B₀ ≤ Z x)
    (hW : W + B₀ ≤ W') : FormGE (gapK sg h Z U) W' Q' := by
  intro w hw
  have h1 := hF w fun x hx => hw x fun h' => hx (hQ h')
  have key : ∀ x, (star (w x) * ((Z x : ℂ) * w x)).re = Z x * ‖w x‖ ^ 2 := fun x => by
    rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have h2 : (∑ x, star (w x) * (gapK sg h Z U *ᵥ w) x).re =
      (∑ x, star (w x) * (scaledK sg h 0 U *ᵥ w) x).re + ∑ x, Z x * ‖w x‖ ^ 2 := by
    unfold gapK addDiag
    rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal, mul_add, Complex.add_re, key]
  have h3 : -B₀ * ∑ x, ‖w x‖ ^ 2 ≤ ∑ x, Z x * ‖w x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hZ x) (sq_nonneg _)
  have h4 : 0 ≤ ∑ x, ‖w x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h2]
  nlinarith

/-- The matching of a trial vector on a square of scaled half side `d` with the torus with diagonal
`Z`, §71.4 [ss:support:4]: patches of side `1/4` in the transition region, error parameter `P`. -/
theorem well_match : ∃ P₀ : ℝ, 20 ≤ P₀ ∧ ∀ (h P d R a H : ℝ) (l : ℕ) [NeZero l], 0 < h →
    h ≤ 1 / 80 → 0 ≤ d → P₀ ≤ P → 0 ≤ a → a + 2 ≤ H → 4 * d + 7 ≤ l * h → ∀ sg, IsEdgeSign sg →
    ∀ (p : Site l) (Z U : Site l → ℝ) (u : ℝ) (φ : Site l → ℂ), u ≤ P → u + 1 ≤ R →
    vecOn φ Finset.univ ≤ 1 → 1 - P ^ (-(2 * H + 4)) ≤ vecOn φ (tball p ⌈(d + 3 / 2) / h⌉₊) →
    vecOn φ (tball p ⌊(d + 1) / h⌋₊)ᶜ ≤ P ^ (-(2 * H + 4)) →
    (∀ x, torusDist x p < ⌊(d + 4) / h⌋₊ → (gapK sg h Z U *ᵥ φ) x = (u : ℂ) * φ x) →
    (∀ x, FormGE (gapK sg h Z U) (P ^ 2) (tball x ⌈1 / 4 / h⌉₊)) →
    ¬LowGap (gapK_isHermitian sg h Z U) R (P ^ (-a)) → ∃ (w : ℝ) (g : Site l → ℂ),
      |w - u| ≤ P ^ (-H) ∧ ∑ x, ‖g x‖ ^ 2 = 1 ∧ gapK sg h Z U *ᵥ g = (w : ℂ) • g ∧
        vecOn (φ - g) Finset.univ ≤ P ^ (-H) := by
  obtain ⟨C, hC, HM⟩ := torus_match
  refine ⟨max 20 (8 * C), le_max_left _ _, ?_⟩
  intro h P d R a H l _ hh hh80 hd hP₀ ha haH hl sg hsg p Z U u φ huP huR n1 n2 n3 heq hF hgap
  have hP20 : 20 ≤ P := (le_max_left _ _).trans hP₀
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hH0 : 0 ≤ H := by linarith
  obtain ⟨k1, k2, k3, k4⟩ := wellMatch_radii (h := h) (s := 1 / 4) (ρ₀ := d + 1) (ρ₁ := d + 3 / 2)
    (ρ₂ := d + 5 / 2 + 2 * h) (ρ₃ := d + 4) hh (by positivity) (by norm_num) (by linarith)
    (by linarith) (by linarith)
  have hδ : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
  have hδ1 : P ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
  have hrow := wellMatch_row k4 hP1 hC ((le_max_right _ _).trans hP₀) hH0
  have hK := wellMatch_field sg hh Z U
  have hK' : (scaledK sg h 0 fun x => U x - h * Z x).IsHermitian := torusK_isHermitian _ _ _ _ _
  have hgap' : ¬LowGap hK' R (P ^ (-a)) := fun hc =>
    hgap ((wellMatch_gap hK (gapK_isHermitian sg h Z U) hK' R _).2 hc)
  rw [hK] at heq
  simp only [hK] at hF ⊢
  obtain ⟨i, g, g1, g2, g3, g4⟩ := HM sg h (1 / 4) (P ^ 2) u (P ^ (-H)) (P ^ (-(2 * H + 4))) hsg hh
    (by linarith) (by norm_num) (by nlinarith) (by nlinarith) hδ hδ1 _ _ _ _ k1 k2 k3 l
    (wellMatch_side hh (by norm_num) (by linarith)) p _ φ n1 n2 n3 heq (fun x _ _ => hF x) hK'
    (window_unique hgap' (wellMatch_window (by linarith) haH) (by linarith)) (hrow.trans hδ1)
  exact ⟨_, g, g1, g2, g3, g4.trans hrow⟩

/-! ### The rows of the constants -/

/-- The decay of the trial state in powers of `2 R`, for the barrier `(4 (2 q + 1) log R)²`. -/
private lemma wellMatch_tail {R q : ℝ} (hR : 20 ≤ R) (hq : 0 ≤ q) :
    Real.sqrt 2 * Real.exp (-(4 * (2 * q + 1) * Real.log R / 4)) ≤ (2 * R) ^ (-q) := by
  have hR0 : 0 < R := by linarith
  have hL : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hR0]
    linarith [Real.exp_one_lt_d9]
  have e1 : Real.sqrt 2 ≤ Real.exp 1 := by
    have : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith [Real.add_one_le_exp 1]
  have e2 : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) (by linarith)
  rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by norm_num) hR0.ne']
  calc _ ≤ Real.exp 1 * Real.exp (-(4 * (2 * q + 1) * Real.log R / 4)) := by gcongr
    _ = Real.exp (1 + -(4 * (2 * q + 1) * Real.log R / 4)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-- The error of the matching at the parameter `2 R` is at most `1 / (4 R²)`. -/
private lemma wellMatch_small {R G : ℝ} (hR : 1 ≤ R) (hG : 0 ≤ G) :
    (2 * R) ^ (-(G + 2)) ≤ 1 / (4 * R ^ 2) := by
  calc _ ≤ (2 * R) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = ((2 * R) ^ 2)⁻¹ := by rw [Real.rpow_neg (by positivity), Real.rpow_two]
    _ = _ := by rw [mul_pow, one_div]; norm_num

/-- The energy of the matched state after the scalar is removed. -/
private lemma wellMatch_energy {R w u v t : ℝ} (hR : 20 ≤ R) (h1 : |w - u| ≤ 1 / (4 * R ^ 2))
    (h2 : |u - v| ≤ 1 / (10 * R)) (h3 : |t| ≤ 2 * Real.log R / R) :
    |w - t - v| ≤ 3 * Real.log R / R := by
  have hR0 : 0 < R := by linarith
  have hL : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hR0]
    linarith [Real.exp_one_lt_d9]
  have k1 : 1 / (4 * R ^ 2) + 1 / (10 * R) ≤ Real.log R / R := by
    have k2 : 1 / (4 * R ^ 2) ≤ 1 / (10 * R) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have k3 : 1 / (10 * R) + 1 / (10 * R) ≤ 1 / R := by
      have : 1 / (10 * R) + 1 / (10 * R) = 1 / R * (1 / 5) := by
        field_simp
        norm_num
      rw [this]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    have k4 : 1 / R ≤ Real.log R / R := by gcongr
    linarith
  have k5 : 3 * Real.log R / R = Real.log R / R + 2 * Real.log R / R := by ring
  have e : w - t - v = (w - u) + (u - v) - t := by ring
  rw [e, k5]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans ((add_le_add h1 h2).trans k1)) h3)

omit [NeZero l] in
/-- The diagonal `W_z` is at least `-(z₀ + β)`: the barrier is nonnegative. -/
private lemma wellMatch_diag {h b d m z β z₀ : ℝ} (hb : |b| ≤ β) (hz : |z| ≤ z₀) (p x : Site l) :
    -(z₀ + β) ≤ trialDiag h b d m z p x := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  unfold trialDiag
  split_ifs <;> linarith [sq_nonneg m]

/-- The square `Λ` of half side `d + 4` fits into the torus. -/
private lemma wellMatch_fit {h d : ℝ} {l : ℕ} (hh : 0 < h) (hd : 0 < d)
    (hl : 2 * (d + 4) + 3 * h ≤ l * h) : 2 * ⌊(d + 4) / h⌋₊ + 3 ≤ l := by
  have h0 : ((⌊(d + 4) / h⌋₊ : ℕ) : ℝ) * h ≤ d + 4 :=
    (le_div_iff₀ hh).1 (Nat.floor_le (by positivity))
  have : (2 * ((⌊(d + 4) / h⌋₊ : ℕ) : ℝ) + 3) * h ≤ l * h := by linarith
  exact_mod_cast le_of_mul_le_mul_right this hh

/-- The curves of two unit vectors at distance at most `η` differ by at most `2 η` at every
radius. -/
private lemma wellMatch_curve {h η : ℝ} (hh : 0 < h) {f g : Site l → ℂ}
    (hf : ∑ x, ‖f x‖ ^ 2 = 1) (hg : ∑ x, ‖g x‖ ^ 2 = 1) (hfg : vecOn (f - g) Finset.univ ≤ η)
    (r : ℝ) : |(torusCurve h f).fn r - (torusCurve h g).fn r| ≤ 2 * η := by
  refine (wellMatch_fn _ _ r).trans ((torusCurve_dist hh hf hg).trans ?_)
  unfold vecOn at hfg
  simp only [Pi.sub_apply] at hfg
  linarith

/-! ### The matched state -/

/-- The matched state of the centered matrix, §71.4 [ss:support:4]. The square, the margin and `ε`
precede the gap exponent `G`; then come the factor `A₁` of the barrier `(A₁ log R)²`, the size `R`
and the mesh. All conditions on the field are for one fixed `z`. -/
theorem trial_matched {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) : ∃ d α A ε : ℝ, 0 < d ∧ 0 < α ∧
    α < 1 / 8 ∧ 1 ≤ A ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ G β z₀ : ℝ, 0 ≤ G → 0 ≤ β → 0 ≤ z₀ →
      ∃ A₁ R₀ : ℝ, 0 < A₁ ∧ 20 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h →
        h ≤ h₀ → ∀ (l : ℕ) [NeZero l], R ≤ l * h → ∀ (p : Site l) (b z : ℝ) (U : Site l → ℝ),
          |b| ≤ β → |z| ≤ z₀ →
          FormClose h h ε (square (-(⌊(d + 4) / h⌋₊ : ℤ), -(⌊(d + 4) / h⌋₊ : ℤ))
            (2 * ⌊(d + 4) / h⌋₊ + 1)) (fun x => torusPull p U x + h * b) →
          ∀ a φ, IsGround h (boxSet p ⌊(d + 4) / h⌋₊) (trialPot h b d (A₁ * Real.log R) p U) a φ →
          (-1 ≤ a ∧ a ≤ A) ∧ ((∀ x, FormGE (scaledK 1 h 0 U) (R ^ 2) (tball x ⌈1 / h⌉₊)) →
            ¬LowGap (gapK_isHermitian 1 h (trialDiag h b d (A₁ * Real.log R) z p) U) R
              (R ^ (-G)) → ∀ v : ℝ, |a + z - v| ≤ 1 / (10 * R) →
            |centreScalar h (trialDiag h b d (A₁ * Real.log R) z p) U| ≤ 2 * Real.log R / R →
              CentredGood h (3 * Real.log R / R) v r₁ r₂ (2 * α) (centreOn Finset.univ
                fun x => U x - h * trialDiag h b d (A₁ * Real.log R) z p x)) := by
  obtain ⟨d, α, A, ε, M₀, hd, hα, hα8, hA, hε, hε', hM₀, HT⟩ := trial_state h₁ h₂
  obtain ⟨P₀, hP₀, HW⟩ := well_match
  refine ⟨d, α, A, ε, hd, hα, hα8, hA, hε, hε', fun G β z₀ hG hβ hz₀ => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * (G + 2) + 4 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by linarith
  have hr₂ : 0 < r₂ := h₁.trans h₂
  refine ⟨4 * (2 * q + 1), max (max (max P₀ (Real.exp M₀)) (1 / α))
    (A + z₀ + β + 2 * r₂ + 4 * d + 20), by linarith, ?_, fun R hR => ?_⟩
  · exact le_trans (by linarith) (le_max_right _ _)
  have g1 : P₀ ≤ R := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hR
  have g2 : Real.exp M₀ ≤ R :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hR
  have g3 : 1 / α ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have g4 : A + z₀ + β + 2 * r₂ + 4 * d + 20 ≤ R := (le_max_right _ _).trans hR
  have hR20 : 20 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 4 * (2 * q + 1) * Real.log R := ⟨_, rfl⟩
  have hML : M₀ ≤ m := by
    have k1 : M₀ ≤ Real.log R := (Real.le_log_iff_exp_le hR0).2 g2
    rw [hm]
    nlinarith
  obtain ⟨h₀, hh₀, HT⟩ := HT m hML
  rw [← hm]
  refine ⟨min h₀ (1 / 80), by positivity, fun h hh hhh l _ hl p b z U hb hz hU a φ hφ => ?_⟩
  have i1 : h ≤ h₀ := hhh.trans (min_le_left _ _)
  have i2 : h ≤ 1 / 80 := hhh.trans (min_le_right _ _)
  obtain ⟨Y, hY⟩ := gauge_of_form hh p (wellMatch_fit hh hd (by linarith)) hU
  obtain ⟨⟨a1, a2⟩, c1, c2, t⟩ := HT h hh i1 l (by linarith) p b U Y hY a φ hφ
  refine ⟨⟨a1, a2⟩, fun hF hgap v hv ht => ?_⟩
  obtain ⟨u1, u2⟩ := trial_transplant (z := z) hh hφ
  obtain ⟨f, hf⟩ : ∃ f, unitVec h φ = f := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, trialDiag h b d m z p = W := ⟨_, rfl⟩
  rw [hf] at c1 c2 t u1 u2
  rw [hW] at u2 hgap ht ⊢
  -- The tail, and the mass inside.
  have t' : vecOn f (tball p ⌊(d + 1) / h⌋₊)ᶜ ≤ (2 * R) ^ (-(2 * (G + 2) + 4)) := by
    rw [← hq]
    refine t.trans ?_
    rw [hm]
    exact wellMatch_tail hR20 hq0
  have hsub : (tball p ⌈(d + 3 / 2) / h⌉₊)ᶜ ⊆ (tball p ⌊(d + 1) / h⌋₊)ᶜ := by
    refine Finset.compl_subset_compl.2 fun x hx => ?_
    simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have : (d + 1) / h ≤ (d + 3 / 2) / h := by gcongr; norm_num
    exact hx.trans ((Nat.floor_le_floor this).trans (Nat.floor_le_ceil _))
  have ins := wellMatch_inside u1 ((wellMatch_mono f hsub).trans t')
  have unit : vecOn f Finset.univ ≤ 1 := by rw [vecOn, u1, Real.sqrt_one]
  -- The form bound and the gap at the parameter `2 R`.
  have hF' : ∀ x, FormGE (gapK 1 h W U) ((2 * R) ^ 2) (tball x ⌈1 / 4 / h⌉₊) := fun x => by
    refine formGE_diag (B₀ := z₀ + β) (hF x) (fun y hy => ?_)
      (fun y => hW ▸ wellMatch_diag hb hz p y) (by nlinarith)
    simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    refine hy.trans (Nat.ceil_le_ceil ?_)
    gcongr
    norm_num
  have hgap' : ¬LowGap (gapK_isHermitian 1 h W U) R ((2 * R) ^ (-G)) := by
    rintro ⟨i, j, k1, k2, k3, k4⟩
    refine hgap ⟨i, j, k1, k2, k3, k4.trans (add_le_add le_rfl ?_)⟩
    exact Real.rpow_le_rpow_of_nonpos hR0 (by linarith) (by linarith)
  have hz2 := (abs_le.1 hz).2
  obtain ⟨w, g, w1, w2, w3, w4⟩ := HW h (2 * R) d R G (G + 2) l hh i2 hd.le (by linarith) hG le_rfl
    (by linarith) 1 (Or.inl rfl) p W U (a + z) f (by linarith) (by linarith) unit ins t'
    (fun x hx => u2 x hx.le) hF' hgap'
  -- The curves and the scalar.
  have small := wellMatch_small (by linarith : 1 ≤ R) hG
  have hη : 2 * (1 / (4 * R ^ 2)) ≤ α := by
    rw [div_le_iff₀ hα] at g3
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have near := fun r => wellMatch_curve hh u1 w2 (w4.trans small) r
  refine ⟨w - centreScalar h W U, g, wellMatch_energy hR20 (w1.trans small) hv ht, w2,
    (centre_shift 1 hh W U w g).1 w3, ?_, ?_⟩
  · linarith [(abs_le.1 (near r₁)).1]
  · linarith [(abs_le.1 (near r₂)).2]

end AndersonEdge
