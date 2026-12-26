module

public import AndersonEdge.Form.Weight
public import AndersonEdge.Schur.Trace

/-!
# Local inputs from the form comparison

The passage from Proposition 10 [gauge:form] to the local gap and to the local count in
§4.1 [ext:3.1], on squares of side `O(L)`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The potential of `κ(E - H) = κ(4 - A) + U` on the square with corner `a`. -/
def dirPot (lam κ E : ℝ) (a : Plane) (m : ℕ) (ω : Plane → ℝ) (p : Fin m × Fin m) : ℝ :=
  κ * (E - 4 - lam * ω (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)))

/-! ### The sites of a square -/

private lemma count_site_injective (a : Plane) (m : ℕ) : Function.Injective
    fun p : Fin m × Fin m => ((a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) : Plane) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma count_mem_square (a : Plane) (m : ℕ) (x : Plane) :
    x ∈ square a m ↔ ∃ p : Fin m × Fin m, (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) = x := by
  simp only [square, Finset.mem_product, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(⟨(x.1 - a.1).toNat, by omega⟩, ⟨(x.2 - a.2).toNat, by omega⟩), Prod.ext ?_ ?_⟩ <;>
      dsimp only <;> omega
  · rintro ⟨p, rfl⟩
    have := p.1.isLt
    have := p.2.isLt
    dsimp only
    omega

private lemma count_sum_square {M : Type*} [AddCommMonoid M] (a : Plane) (m : ℕ) (F : Plane → M) :
    ∑ p : Fin m × Fin m, F (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) = ∑ x ∈ square a m, F x := by
  have : square a m = Finset.univ.map ⟨_, count_site_injective a m⟩ := by
    ext x
    rw [count_mem_square, Finset.mem_map]
    simp
  rw [this, Finset.sum_map]
  rfl

private lemma count_tsum_square {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (a : Plane)
    (m : ℕ) {F : Plane → M} (hF : ∀ x ∉ square a m, F x = 0) :
    ∑' x, F x = ∑ p : Fin m × Fin m, F (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) :=
  (tsum_eq_sum hF).trans (count_sum_square a m F).symm

/-- The extension by zero of a vector on the square to the plane. -/
private lemma count_extend (a : Plane) (m : ℕ) (u : Fin m × Fin m → ℂ) (v : Plane → ℂ)
    (hv : v = Function.extend
      (fun p : Fin m × Fin m => ((a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) : Plane)) u 0) :
    (∀ x ∉ square a m, v x = 0) ∧
      (∀ p : Fin m × Fin m, v (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) = u p) ∧
      mass v = ∑ p, ‖u p‖ ^ 2 := by
  have h1 : ∀ x ∉ square a m, v x = 0 := fun x hx => by
    rw [hv, Function.extend_apply' _ _ _ (mt (count_mem_square a m x).2 hx), Pi.zero_apply]
  have h2 : ∀ p : Fin m × Fin m, v (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) = u p := fun p => by
    rw [hv]
    exact (count_site_injective a m).extend_apply _ _ p
  refine ⟨h1, h2, ?_⟩
  rw [mass, count_tsum_square a m fun x hx => by simp [h1 x hx]]
  exact Finset.sum_congr rfl fun p _ => by rw [h2]

/-! ### The form on a square -/

/-- One entry of `4 - A` on the square, read on the plane. -/
private lemma count_dirKin_mul (a : Plane) {m : ℕ} (p q : Fin m × Fin m) (x y : Plane)
    (hx : x = (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)))
    (hy : y = (a.1 + (q.1 : ℕ), a.2 + (q.2 : ℕ))) (z : ℂ) :
    dirKin m p q * z = 4 * (if y = x then z else 0) - (if y = x + (1, 0) then z else 0) -
      (if y = x - (1, 0) then z else 0) - (if y = x + (0, 1) then z else 0) -
      (if y = x - (0, 1) then z else 0) := by
  subst hx hy
  simp only [dirKin, Matrix.of_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | ring

private lemma count_pick (a : Plane) (m : ℕ) {v : Plane → ℂ} (hv : ∀ x ∉ square a m, v x = 0)
    (y : Plane) : ∑ q : Fin m × Fin m,
      (if ((a.1 + (q.1 : ℕ), a.2 + (q.2 : ℕ)) : Plane) = y
        then v (a.1 + (q.1 : ℕ), a.2 + (q.2 : ℕ)) else 0) = v y := by
  rw [count_sum_square a m fun x => if x = y then v x else 0, Finset.sum_ite_eq']
  split_ifs with h
  exacts [rfl, (hv y h).symm]

/-- The rows of `κ(E - H)` on the square, for a test that vanishes outside the square. -/
private lemma count_row {lam : ℝ} (hlam : 0 < lam) (κ E : ℝ) (a : Plane) (m : ℕ) (ω : Plane → ℝ)
    {v : Plane → ℂ} (hv : ∀ x ∉ square a m, v x = 0) (p : Fin m × Fin m) :
    (dirOp κ (dirPot lam κ E a m ω)).mulVec (fun q => v (a.1 + (q.1 : ℕ), a.2 + (q.2 : ℕ))) p =
      (κ : ℂ) * ((E : ℂ) * v (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) -
        planeApply (invDisorder lam) ω v (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ))) := by
  set x : Plane := (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) with hx
  have hsq : Real.sqrt (invDisorder lam) = lam⁻¹ := by
    rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hlam.le]
  have hkin : (dirKin m).mulVec (fun q => v (a.1 + (q.1 : ℕ), a.2 + (q.2 : ℕ))) p =
      4 * v x - v (x + (1, 0)) - v (x - (1, 0)) - v (x + (0, 1)) - v (x - (0, 1)) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl fun q _ => count_dirKin_mul a p q x _ hx rfl _]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, count_pick a m hv]
  rw [dirOp, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    Matrix.mulVec_diagonal, hkin]
  simp only [planeApply, dirPot, hsq, div_inv_eq_mul, smul_eq_mul, ← hx]
  push_cast
  ring

/-- The form of `κ(E - H)` on a square against `K_h`, §4.1 [ext:3.1]. -/
theorem dirOp_form_eq {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h) (κ E : ℝ) (a : Plane) (m : ℕ)
    (ω : Plane → ℝ) (v : Plane → ℂ) (hv : ∀ x ∉ square a m, v x = 0) :
    (∑ p : Fin m × Fin m, star (v (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ))) *
        (dirOp κ (dirPot lam κ E a m ω)).mulVec
          (fun q => v (a.1 + (q.1 : ℕ), a.2 + (q.2 : ℕ))) p).re =
      κ * h ^ 2 * localForm lam h ω v + κ * (E - shiftedEdge lam) * mass v := by
  have hQ : localForm lam h ω v = (h ^ 2)⁻¹ * (∑ p : Fin m × Fin m,
      star (v (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ))) *
        ((shiftedEdge lam : ℂ) * v (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) -
          planeApply (invDisorder lam) ω v (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)))).re := by
    rw [localForm, count_tsum_square a m fun x hx => by simp [hv x hx]]
  have hb : mass v = ∑ p : Fin m × Fin m, ‖v (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ))‖ ^ 2 :=
    count_tsum_square a m fun x hx => by simp [hv x hx]
  have hcancel : ∀ S : ℝ, κ * h ^ 2 * ((h ^ 2)⁻¹ * S) = κ * S := fun S => by
    have : h ≠ 0 := hh.ne'
    field_simp
  rw [hQ, hb, hcancel, Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [count_row hlam κ E a m ω hv p, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### The gauge on a Dirichlet set -/

private lemma count_mass_nonneg (v : Plane → ℂ) : 0 ≤ mass v :=
  tsum_nonneg fun _ => by positivity

private lemma count_kinetic_nonneg (h : ℝ) (v : Plane → ℂ) : 0 ≤ kinetic h v :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)

private lemma count_gauge_supp {D : Finset Plane} {v : Plane → ℂ} (hv : ∀ x ∉ D, v x = 0)
    (Y : Plane → ℝ) : ∀ x ∉ D, gaugeMul Y v x = 0 :=
  fun x hx => by simp [gaugeMul, hv x hx]

private lemma count_gauge_cancel (Y : Plane → ℝ) (v : Plane → ℂ) :
    gaugeMul Y (gaugeMul (fun x => -Y x) v) = v := by
  funext x
  rw [gaugeMul, gaugeMul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, Complex.ofReal_one, one_mul]

private lemma count_mass_gauge_le {D : Finset Plane} {v : Plane → ℂ} (hv : ∀ x ∉ D, v x = 0)
    {Y : Plane → ℝ} {W : ℝ} (hY : ∀ x ∈ D, Real.exp (2 * |Y x|) ≤ W) :
    mass (gaugeMul Y v) ≤ W * mass v := by
  have h1 : mass (gaugeMul Y v) = ∑ x ∈ D, ‖gaugeMul Y v x‖ ^ 2 :=
    tsum_eq_sum fun x hx => by simp [count_gauge_supp hv Y x hx]
  have h2 : mass v = ∑ x ∈ D, ‖v x‖ ^ 2 := tsum_eq_sum fun x hx => by simp [hv x hx]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [gaugeMul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_natCast_mul]
  refine mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.2 ?_) (hY x hx)) (sq_nonneg _)
  push_cast
  linarith [le_abs_self (Y x)]

/-- The mass under the pull back by `e^{-Y}`, in both directions. -/
private lemma count_pullback {D : Finset Plane} {v : Plane → ℂ} (hv : ∀ x ∉ D, v x = 0)
    {Y : Plane → ℝ} {W : ℝ} (hY : ∀ x ∈ D, Real.exp (2 * |Y x|) ≤ W) :
    mass (gaugeMul (fun x => -Y x) v) ≤ W * mass v ∧
      mass v ≤ W * mass (gaugeMul (fun x => -Y x) v) := by
  refine ⟨count_mass_gauge_le hv fun x hx => by rw [abs_neg]; exact hY x hx, ?_⟩
  calc mass v = mass (gaugeMul Y (gaugeMul (fun x => -Y x) v)) := by rw [count_gauge_cancel]
    _ ≤ _ := count_mass_gauge_le (count_gauge_supp hv _) hY

/-- The local gap from (3.2) [gauge:close], §4.1 [ext:3.1]: on the event of the comparison with
`ε e^{2ε} ≤ τ₀ / 2` one has `κ(E - H) ≥ τ₀ / 2` on the square. -/
theorem gap_of_formClose {lam h ε τ₀ κ E : ℝ} (hlam : 0 < lam) (hh : 0 < h) (hε : 0 < ε)
    (hε' : ε < 1) (hετ : ε * Real.exp (2 * ε) ≤ τ₀ / 2) (hκ : 1 ≤ κ * h ^ 2)
    (hE : shiftedEdge lam + τ₀ * h ^ 2 ≤ E) {a : Plane} {m : ℕ} {ω : Plane → ℝ}
    (hω : FormClose lam h ε (square a m) ω) (i : Fin m × Fin m) :
    τ₀ / 2 ≤ (dirOp_isHermitian κ (dirPot lam κ E a m ω)).eigenvalues i := by
  set hK := dirOp_isHermitian κ (dirPot lam κ E a m ω)
  obtain ⟨v, hvdef⟩ : ∃ v : Plane → ℂ, v = Function.extend
      (fun p : Fin m × Fin m => ((a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) : Plane))
      (⇑(hK.eigenvectorBasis i)) 0 := ⟨_, rfl⟩
  obtain ⟨hv, hvp, hb⟩ := count_extend a m _ v hvdef
  have hunit : ∑ p, ‖hK.eigenvectorBasis i p‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hK.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [hunit] at hb
  have hform := dirOp_form_eq hlam hh κ E a m ω v hv
  simp only [hvp] at hform
  rw [hK.mulVec_eigenvectorBasis i] at hform
  have hL : (∑ p, star (hK.eigenvectorBasis i p) *
      (hK.eigenvalues i • ⇑(hK.eigenvectorBasis i)) p).re = hK.eigenvalues i := by
    have : ∀ p, (star (hK.eigenvectorBasis i p) *
        (hK.eigenvalues i • ⇑(hK.eigenvectorBasis i)) p).re =
        hK.eigenvalues i * ‖hK.eigenvectorBasis i p‖ ^ 2 := by
      intro p
      rw [Pi.smul_apply, Complex.real_smul, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Complex.re_sum, Finset.sum_congr rfl fun p _ => this p, ← Finset.mul_sum, hunit, mul_one]
  rw [hL, hb, mul_one] at hform
  obtain ⟨Y, hY, hf⟩ := hω
  have hY' : ∀ x ∈ square a m, Real.exp (2 * |Y x|) ≤ Real.exp (2 * ε) := fun x hx =>
    Real.exp_le_exp.2 (by linarith [hY x hx])
  have hmass := (count_pullback hv hY').1
  rw [hb, mul_one] at hmass
  have h1 := hf _ (count_gauge_supp hv fun x => -Y x)
  rw [count_gauge_cancel, abs_le] at h1
  have hQ : -(τ₀ / 2) ≤ localForm lam h ω v := by
    have h2 := mul_nonneg (sub_nonneg.2 hε'.le)
      (count_kinetic_nonneg h (gaugeMul (fun x => -Y x) v))
    have h3 := mul_le_mul_of_nonneg_left hmass hε.le
    linarith [h1.1]
  have hτ : 0 < τ₀ := by linarith [mul_pos hε (Real.exp_pos (2 * ε))]
  have hκ0 : 0 ≤ κ := by
    by_contra hc
    linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (sq_nonneg h)]
  have h4 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ κ * h ^ 2 by linarith)
  have h5 := mul_le_mul_of_nonneg_left (show τ₀ * h ^ 2 ≤ E - shiftedEdge lam by linarith) hκ0
  have h6 := mul_le_mul_of_nonneg_right hκ (show 0 ≤ τ₀ / 2 by linarith)
  linarith

/-- The lower bound of the local spectrum from (3.3) [gauge:moment-form], §4.1 [ext:3.1]. -/
theorem neg_formWeight_sq_le {lam h : ℝ} (hh : 0 < h) (D : Finset Plane) (ω : Plane → ℝ)
    (v : Plane → ℂ) (hv : ∀ x ∉ D, v x = 0) :
    -(formWeight lam h D ω ^ 2 * mass v) ≤ localForm lam h ω v := by
  obtain ⟨hW, Y, hg, -, hf⟩ := (formWeight_spec hh D ω).2 le_rfl
  set W := formWeight lam h D ω
  have h1 := (hf _ (count_gauge_supp hv fun x => -Y x)).1
  rw [count_gauge_cancel] at h1
  have h2 : 0 ≤ W⁻¹ * kinetic h (gaugeMul (fun x => -Y x) v) :=
    mul_nonneg (inv_nonneg.2 (by linarith)) (count_kinetic_nonneg h _)
  have h3 := mul_le_mul_of_nonneg_left (count_pullback hv hg).1 (show 0 ≤ W by linarith)
  linarith

/-! ### The discrete Poincaré inequality on cells -/

/-- The difference of two values of a sequence on `n ≤ r` points against its increments. -/
private lemma count_poincare_line {n r : ℕ} (hn : n ≤ r) (φ : ℕ → ℂ) {i k : ℕ} (hi : i < n)
    (hk : k < n) :
    ‖φ i - φ k‖ ^ 2 ≤ r * ∑ t ∈ Finset.range (n - 1), ‖φ (t + 1) - φ t‖ ^ 2 := by
  wlog hik : i ≤ k generalizing i k
  · rw [norm_sub_rev]
    exact this hk hi (le_of_not_ge hik)
  rw [norm_sub_rev, ← Finset.sum_Ico_sub φ hik]
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le (Finset.Ico i k) fun t => φ (t + 1) - φ t) 2
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico i k) (fun _ => (1 : ℝ))
    fun t => ‖φ (t + 1) - φ t‖
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at h2
  refine h1.trans (h2.trans ?_)
  refine mul_le_mul (by exact_mod_cast (show k - i ≤ r by omega))
    (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢
  omega

/-- The discrete Poincaré inequality on a rectangle with sides at most `r`. -/
private lemma count_poincare_rect {n₁ n₂ r : ℕ} (h₁ : n₁ ≤ r) (h₂ : n₂ ≤ r) (g : ℕ → ℕ → ℂ)
    (hg : ∑ x ∈ Finset.range n₁ ×ˢ Finset.range n₂, g x.1 x.2 = 0) :
    ∑ x ∈ Finset.range n₁ ×ˢ Finset.range n₂, ‖g x.1 x.2‖ ^ 2 ≤
      r ^ 2 * ((∑ j ∈ Finset.range n₂, ∑ t ∈ Finset.range (n₁ - 1), ‖g (t + 1) j - g t j‖ ^ 2) +
        (∑ i ∈ Finset.range n₁, ∑ t ∈ Finset.range (n₂ - 1), ‖g i (t + 1) - g i t‖ ^ 2)) := by
  set S := Finset.range n₁ ×ˢ Finset.range n₂ with hS
  set H : ℕ → ℝ := fun j => ∑ t ∈ Finset.range (n₁ - 1), ‖g (t + 1) j - g t j‖ ^ 2 with hH
  set G : ℕ → ℝ := fun i => ∑ t ∈ Finset.range (n₂ - 1), ‖g i (t + 1) - g i t‖ ^ 2 with hG
  have hmean : ∑ x ∈ S, ∑ y ∈ S, ‖g x.1 x.2 - g y.1 y.2‖ ^ 2 =
      2 * S.card * ∑ x ∈ S, ‖g x.1 x.2‖ ^ 2 := by
    have h0 : ∑ x ∈ S, ∑ y ∈ S, inner ℝ (g x.1 x.2) (g y.1 y.2) = 0 := by
      simp_rw [← inner_sum]
      rw [← sum_inner, hg, inner_zero_left]
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h0]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hpair : ∀ x ∈ S, ∀ y ∈ S, ‖g x.1 x.2 - g y.1 y.2‖ ^ 2 ≤ 2 * r * (H x.2 + G y.1) := by
    intro x hx y hy
    rw [hS, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx hy
    have h3 := count_poincare_line h₁ (fun t => g t x.2) hx.1 hy.1
    have h4 := count_poincare_line h₂ (fun t => g y.1 t) hx.2 hy.2
    have h5 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_norm_sub_add_norm_sub (g x.1 x.2) (g y.1 x.2) (g y.1 y.2)) 2
    refine h5.trans (add_sq_le.trans ?_)
    calc _ ≤ 2 * (r * H x.2 + r * G y.1) := by gcongr
      _ = _ := by ring
  have hsum : ∑ x ∈ S, ∑ y ∈ S, 2 * (r : ℝ) * (H x.2 + G y.1) =
      2 * r * S.card *
        ((n₁ * ∑ j ∈ Finset.range n₂, H j) + (n₂ * ∑ i ∈ Finset.range n₁, G i)) := by
    have e1 : ∑ x ∈ S, H x.2 = n₁ * ∑ j ∈ Finset.range n₂, H j := by
      rw [hS, Finset.sum_product]
      simp
    have e2 : ∑ x ∈ S, G x.1 = n₂ * ∑ i ∈ Finset.range n₁, G i := by
      rw [hS, Finset.sum_product, Finset.mul_sum]
      simp
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [e1, e2]
    ring
  have hE1 : 0 ≤ ∑ j ∈ Finset.range n₂, H j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE2 : 0 ≤ ∑ i ∈ Finset.range n₁, G i :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases S.eq_empty_or_nonempty with h0 | h0
  · rw [h0, Finset.sum_empty]
    positivity
  have hc : (0 : ℝ) < S.card := by exact_mod_cast h0.card_pos
  have hE : (n₁ * ∑ j ∈ Finset.range n₂, H j) + (n₂ * ∑ i ∈ Finset.range n₁, G i) ≤
      r * ((∑ j ∈ Finset.range n₂, H j) + (∑ i ∈ Finset.range n₁, G i)) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) hE1)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) hE2)
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * S.card by positivity)
  calc 2 * (S.card : ℝ) * ∑ x ∈ S, ‖g x.1 x.2‖ ^ 2
      = ∑ x ∈ S, ∑ y ∈ S, ‖g x.1 x.2 - g y.1 y.2‖ ^ 2 := hmean.symm
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, 2 * (r : ℝ) * (H x.2 + G y.1) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpair x hx y hy
    _ = _ := hsum
    _ ≤ 2 * r * S.card *
          (r * ((∑ j ∈ Finset.range n₂, H j) + (∑ i ∈ Finset.range n₁, G i))) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

/-- The coordinates that lie in the cell `c` of side `r`. -/
private lemma count_filter_div {m r : ℕ} (hr : 0 < r) (c : ℕ) :
    (Finset.range m).filter (fun i => i / r = c) = Finset.Ico (c * r) (min m (c * r + r)) := by
  ext i
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hi, rfl⟩
    have h1 := Nat.div_mul_le_self i r
    have h2 := Nat.lt_div_mul_add (a := i) hr
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; omega)⟩

/-- The discrete Poincaré inequality on one cell of side `r` of the square. -/
private lemma count_poincare_cell {m r : ℕ} (hr : 0 < r) (g : ℕ → ℕ → ℂ) (c d : ℕ)
    (hg : ∑ i ∈ (Finset.range m).filter (fun i => i / r = c),
      ∑ j ∈ (Finset.range m).filter (fun j => j / r = d), g i j = 0) :
    ∑ i ∈ (Finset.range m).filter (fun i => i / r = c),
        ∑ j ∈ (Finset.range m).filter (fun j => j / r = d), ‖g i j‖ ^ 2 ≤
      r ^ 2 * ∑ i ∈ (Finset.range m).filter (fun i => i / r = c),
        ∑ j ∈ (Finset.range m).filter (fun j => j / r = d),
          (‖g (i + 1) j - g i j‖ ^ 2 + ‖g i (j + 1) - g i j‖ ^ 2) := by
  rw [count_filter_div hr, count_filter_div hr] at hg ⊢
  simp only [Finset.sum_Ico_eq_sum_range] at hg ⊢
  set n₁ := min m (c * r + r) - c * r with hn₁
  set n₂ := min m (d * r + r) - d * r with hn₂
  have h := count_poincare_rect (r := r) (show n₁ ≤ r by omega) (show n₂ ≤ r by omega)
    (fun i j => g (c * r + i) (d * r + j)) (by rw [Finset.sum_product]; exact hg)
  rw [Finset.sum_product] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) fun _ _ _ => sq_nonneg _

/-- A field on the square whose sums over all cells of side `r` vanish has squared norm at most
`r²` times the sum of its squared increments. -/
private lemma count_poincare_cells {m r : ℕ} (hr : 0 < r) (g : ℕ → ℕ → ℂ)
    (hg : ∀ c < m / r + 1, ∀ d < m / r + 1, ∑ i ∈ (Finset.range m).filter (fun i => i / r = c),
      ∑ j ∈ (Finset.range m).filter (fun j => j / r = d), g i j = 0) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖g i j‖ ^ 2 ≤
      r ^ 2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        (‖g (i + 1) j - g i j‖ ^ 2 + ‖g i (j + 1) - g i j‖ ^ 2) := by
  have hsplit : ∀ F : ℕ → ℕ → ℝ, ∑ c ∈ Finset.range (m / r + 1), ∑ d ∈ Finset.range (m / r + 1),
      ∑ i ∈ (Finset.range m).filter (fun i => i / r = c),
        ∑ j ∈ (Finset.range m).filter (fun j => j / r = d), F i j =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, F i j := by
    intro F
    have h1 : ∀ f : ℕ → ℝ, ∑ c ∈ Finset.range (m / r + 1),
        ∑ i ∈ (Finset.range m).filter (fun i => i / r = c), f i = ∑ i ∈ Finset.range m, f i :=
      fun f => Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_range.2
        (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.1 hi).le))) f
    rw [← h1 fun i => ∑ j ∈ Finset.range m, F i j]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => h1 (F i)
  rw [← hsplit fun i j => ‖g i j‖ ^ 2,
    ← hsplit fun i j => ‖g (i + 1) j - g i j‖ ^ 2 + ‖g i (j + 1) - g i j‖ ^ 2, Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun d hd => count_poincare_cell hr g c d
    (hg c (Finset.mem_range.1 hc) d (Finset.mem_range.1 hd))

/-- The Poincaré inequality on cells for a test on the square, against `d_h` of
(3.1) [gauge:units]. -/
private lemma count_mass_cells {a : Plane} {m r : ℕ} {h : ℝ} (hh : 0 < h) (hr : 0 < r)
    {w : Plane → ℂ} (hw : ∀ x ∉ square a m, w x = 0)
    (hz : ∀ c < m / r + 1, ∀ d < m / r + 1, ∑ i ∈ (Finset.range m).filter (fun i => i / r = c),
      ∑ j ∈ (Finset.range m).filter (fun j => j / r = d), w (a.1 + (i : ℕ), a.2 + (j : ℕ)) = 0) :
    mass w ≤ r ^ 2 * (h ^ 2 * kinetic h w) := by
  have hsq : ∀ F : Plane → ℝ, ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      F (a.1 + (i : ℕ), a.2 + (j : ℕ)) = ∑ x ∈ square a m, F x := by
    intro F
    rw [← count_sum_square a m F, Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range fun i => ∑ j ∈ Finset.range m, F (a.1 + (i : ℕ), a.2 + (j : ℕ))]
    exact Finset.sum_congr rfl fun i _ =>
      (Fin.sum_univ_eq_sum_range (fun j => F (a.1 + (i : ℕ), a.2 + (j : ℕ))) m).symm
  set D : Plane → ℝ := fun x => ‖w (x + (1, 0)) - w x‖ ^ 2 + ‖w (x + (0, 1)) - w x‖ ^ 2 with hD
  have hsum : Summable D := by
    refine summable_of_ne_finset_zero (s := square a m ∪
      ((square a m).image (fun y => y - (1, 0)) ∪ (square a m).image fun y => y - (0, 1)))
      fun x hx => ?_
    simp only [Finset.notMem_union] at hx
    have h1 : x + (1, 0) ∉ square a m := fun hm =>
      hx.2.1 (Finset.mem_image.2 ⟨_, hm, add_sub_cancel_right _ _⟩)
    have h2 : x + (0, 1) ∉ square a m := fun hm =>
      hx.2.2 (Finset.mem_image.2 ⟨_, hm, add_sub_cancel_right _ _⟩)
    simp [hD, hw x hx.1, hw _ h1, hw _ h2]
  have hk : h ^ 2 * kinetic h w = ∑' x, D x := by
    rw [kinetic, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hh.ne'), one_mul]
  have hm : mass w = ∑ x ∈ square a m, ‖w x‖ ^ 2 := tsum_eq_sum fun x hx => by simp [hw x hx]
  have hP : ∑ x ∈ square a m, ‖w x‖ ^ 2 ≤ r ^ 2 * ∑ x ∈ square a m, D x := by
    rw [← hsq, ← hsq]
    refine (count_poincare_cells hr (fun i j => w (a.1 + (i : ℕ), a.2 + (j : ℕ))) hz).trans_eq ?_
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    simp only [hD, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one, add_assoc]
  rw [hm, hk]
  exact hP.trans (mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum _ fun x _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity))

/-! ### The local count -/

/-- The form on the span of the eigenvectors with eigenvalue at most `T`. -/
private lemma count_form_le {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (T : ℝ) (c : {j // hK.eigenvalues j ≤ T} → ℂ)
    (u : EuclideanSpace ℂ n) (hu : u = ∑ j, c j • hK.eigenvectorBasis j.val) :
    (∑ p, star (u p) * K.mulVec u p).re ≤ T * ∑ p, ‖u p‖ ^ 2 := by
  have he : Orthonormal ℂ fun j : {j // hK.eigenvalues j ≤ T} => hK.eigenvectorBasis j.val :=
    hK.eigenvectorBasis.orthonormal.comp _ Subtype.val_injective
  set z : EuclideanSpace ℂ n :=
    ∑ j, ((hK.eigenvalues j.val : ℂ) * c j) • hK.eigenvectorBasis j.val with hz
  have hKu : K.mulVec u = z := by
    rw [hu, hz]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun j _ => funext fun x => ?_
    rw [hK.mulVec_eigenvectorBasis]
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have huz : ∑ p, star (u p) * z p = inner ℂ u z := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hnorm : ‖u‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hu, he.inner_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  rw [hKu, huz, ← EuclideanSpace.norm_sq_eq, hnorm, hu, hz, he.inner_sum, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right j.property (sq_nonneg _)

/-- The local count from (3.3) [gauge:moment-form], §4.1 [ext:3.1]: linear growth with the square
of the least weight, for every coefficient `κ ≥ h⁻²` and every energy above the shifted edge. -/
theorem specCount_dirOp_le {a₀ : ℝ} (ha₀ : 1 ≤ a₀) : ∃ C : ℝ, 0 < C ∧ ∀ lam h κ E : ℝ, 0 < lam →
    0 < h → h ≤ 1 → 1 ≤ κ * h ^ 2 → shiftedEdge lam ≤ E → ∀ (a : Plane) (m : ℕ),
    (m : ℝ) ≤ a₀ * formLen h → ∀ (ω : Plane → ℝ) (T : ℝ), 0 ≤ T →
      (specCount (dirOp_isHermitian κ (dirPot lam κ E a m ω)) T : ℝ) ≤
        C * formWeight lam h (square a m) ω ^ 2 * (1 + T) := by
  refine ⟨49 * a₀ ^ 2, by positivity, ?_⟩
  intro lam h κ E hlam hh h1 hκ hE a m hm ω T hT
  obtain ⟨hW, Y, hg, -, hf⟩ := (formWeight_spec hh (square a m) ω).2 le_rfl
  set W := formWeight lam h (square a m) ω
  set hK := dirOp_isHermitian κ (dirPot lam κ E a m ω)
  set Λ := W ^ 2 * (1 + T) with hΛdef
  rw [mul_assoc (49 * a₀ ^ 2), ← hΛdef]
  have hΛ : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hW) (by linarith)
  have hmh : (m : ℝ) * h ≤ 2 * a₀ := by
    have hL : (formLen h : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (hm.trans (mul_le_mul_of_nonneg_left hL.le (by linarith))) hh.le
    rw [mul_assoc, add_mul, one_div_mul_cancel hh.ne', one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ a₀ by linarith)
    linarith
  by_cases hcase : h ^ 2 * Λ ≤ 1 / 2
  swap
  · have h2 : specCount hK T ≤ m * m := (Finset.card_filter_le _ _).trans_eq (by simp)
    have h3 : (specCount hK T : ℝ) ≤ m * m := by exact_mod_cast h2
    refine h3.trans ?_
    have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmh 2)
      (show 0 ≤ Λ by linarith)
    have h5 := mul_le_mul_of_nonneg_left (lt_of_not_ge hcase).le
      (show (0 : ℝ) ≤ m * m by positivity)
    have h6 := mul_nonneg (sq_nonneg a₀) (show 0 ≤ Λ by linarith)
    linarith
  -- cells of side `r`, of order `1 / (h √Λ)`
  set s := Real.sqrt (2 * Λ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = 2 * Λ := Real.sq_sqrt (by linarith)
  have hhs : h * s ≤ 1 := by
    refine (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).1 ?_
    rw [mul_pow, hs2]
    linarith
  set r := ⌊1 / (h * s)⌋₊ with hrdef
  have hr : 0 < r := Nat.floor_pos.2 ((one_le_div (by positivity)).2 hhs)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hup : (r : ℝ) * (h * s) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity))
  have hlow : 1 ≤ 2 * r * (h * s) := by
    have h2 : 1 < ((r : ℝ) + 1) * (h * s) :=
      (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _)
    have h3 := mul_le_mul_of_nonneg_right (show (r : ℝ) + 1 ≤ 2 * r by linarith)
      (show 0 ≤ h * s by positivity)
    linarith
  have hsmall : (r : ℝ) ^ 2 * h ^ 2 * Λ ≤ 1 / 2 := by
    have h2 := pow_le_pow_left₀ (by positivity) hup 2
    rw [mul_pow, mul_pow, hs2, one_pow] at h2
    linarith
  have hcells : ((m / r : ℕ) : ℝ) + 1 ≤ 7 * a₀ * Real.sqrt Λ := by
    have hq : ((m / r : ℕ) : ℝ) ≤ m / r := Nat.cast_div_le
    have hmr : (m : ℝ) / r ≤ 4 * a₀ * s := by
      rw [div_le_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ m by positivity)
      have h3 := mul_le_mul_of_nonneg_right hmh (show 0 ≤ 2 * (r : ℝ) * s by positivity)
      linarith
    have h2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have h3 : s ≤ 3 / 2 * Real.sqrt Λ := by
      rw [hs, Real.sqrt_mul zero_le_two]
      exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * a₀ by linarith)
    have h5 : 1 ≤ a₀ * Real.sqrt Λ :=
      one_le_mul_of_one_le_of_one_le ha₀ (Real.one_le_sqrt.2 hΛ)
    linarith
  -- the sums over the cells are injective on the spectral subspace
  set J := {j : Fin m × Fin m // hK.eigenvalues j ≤ T}
  set Φ : (J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin m × Fin m) :=
    Fintype.linearCombination ℂ fun j : J => hK.eigenvectorBasis j.val with hΦ
  set ext : (J → ℂ) →ₗ[ℂ] (Plane → ℂ) :=
    Function.ExtendByZero.linearMap ℂ ℂ
        (fun p : Fin m × Fin m => ((a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) : Plane)) ∘ₗ
      (WithLp.linearEquiv 2 ℂ (Fin m × Fin m → ℂ)).toLinearMap ∘ₗ Φ with hext
  set Ψ : (J → ℂ) →ₗ[ℂ] (Fin (m / r + 1) × Fin (m / r + 1) → ℂ) :=
    LinearMap.pi fun k => ∑ i ∈ (Finset.range m).filter (fun i => i / r = (k.1 : ℕ)),
      ∑ j ∈ (Finset.range m).filter (fun j => j / r = (k.2 : ℕ)),
        (Real.exp (-Y (a.1 + (i : ℕ), a.2 + (j : ℕ))) : ℂ) •
          (LinearMap.proj (a.1 + (i : ℕ), a.2 + (j : ℕ)) ∘ₗ ext) with hΨ
  have hinj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun c hc => ?_
    set u : EuclideanSpace ℂ (Fin m × Fin m) := Φ c with hu
    have hu' : u = ∑ j, c j • hK.eigenvectorBasis j.val := Fintype.linearCombination_apply ..
    obtain ⟨v, hvdef⟩ : ∃ v : Plane → ℂ, v = ext c := ⟨_, rfl⟩
    obtain ⟨hv, hvp, hb⟩ := count_extend a m u v hvdef
    have hform := dirOp_form_eq hlam hh κ E a m ω v hv
    simp only [hvp] at hform
    have hle := count_form_le hK T c u hu'
    rw [hform, ← hb] at hle
    have hκ0 : 0 ≤ κ := by
      by_contra hcon
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hcon) (sq_nonneg h)]
    have hmv0 := count_mass_nonneg v
    have hQ : localForm lam h ω v ≤ T * mass v := by
      have h2 := mul_nonneg (mul_nonneg hκ0 (sub_nonneg.2 hE)) hmv0
      rcases le_total (localForm lam h ω v) 0 with h0 | h0
      · exact h0.trans (mul_nonneg hT hmv0)
      · exact (le_mul_of_one_le_left h0 hκ).trans (by linarith)
    obtain ⟨hmw, hmv⟩ := count_pullback hv hg
    set w := gaugeMul (fun x => -Y x) v with hwdef
    have hw : ∀ x ∉ square a m, w x = 0 := count_gauge_supp hv _
    have hbelow := (hf w hw).1
    rw [hwdef, count_gauge_cancel, ← hwdef] at hbelow
    have hkin : kinetic h w ≤ Λ * mass w := by
      have h2 : W⁻¹ * kinetic h w ≤ W * (1 + T) * mass w := by
        have h3 := mul_le_mul_of_nonneg_left hmv hT
        linarith
      calc kinetic h w ≤ W * (W * (1 + T) * mass w) := (inv_mul_le_iff₀ (by linarith)).1 h2
        _ = Λ * mass w := by rw [hΛdef]; ring
    have hz : ∀ k < m / r + 1, ∀ l < m / r + 1,
        ∑ i ∈ (Finset.range m).filter (fun i => i / r = k),
          ∑ j ∈ (Finset.range m).filter (fun j => j / r = l),
            w (a.1 + (i : ℕ), a.2 + (j : ℕ)) = 0 := by
      intro k hk l hl
      have h2 := congrFun hc (⟨k, hk⟩, ⟨l, hl⟩)
      simpa only [hΨ, hwdef, hvdef, gaugeMul, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul,
        Pi.zero_apply] using h2
    have hmw0 : mass w = 0 := by
      have h2 := count_mass_cells hh hr hw hz
      have h3 := mul_le_mul_of_nonneg_left hkin (show 0 ≤ (r : ℝ) ^ 2 * h ^ 2 by positivity)
      have h4 := mul_le_mul_of_nonneg_right hsmall (count_mass_nonneg w)
      have h5 := count_mass_nonneg w
      linarith
    have hv0 : mass v = 0 := le_antisymm (hmv.trans_eq (by rw [hmw0, mul_zero])) hmv0
    have hu0 : u = 0 := by
      rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, EuclideanSpace.norm_sq_eq, ← hb, hv0]
    have he : Orthonormal ℂ fun j : J => hK.eigenvectorBasis j.val :=
      hK.eigenvectorBasis.orthonormal.comp _ Subtype.val_injective
    exact funext (Fintype.linearIndependent_iff.1 he.linearIndependent c (hu'.symm.trans hu0))
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin] at hdim
  have hcount : specCount hK T = Fintype.card J := (Fintype.card_subtype _).symm
  have h2 : (specCount hK T : ℝ) ≤ (((m / r : ℕ) : ℝ) + 1) * (((m / r : ℕ) : ℝ) + 1) := by
    rw [hcount]
    exact_mod_cast hdim
  refine h2.trans ((mul_le_mul hcells hcells (by positivity) (by positivity)).trans_eq ?_)
  have h3 := Real.sq_sqrt (show 0 ≤ Λ by linarith)
  linear_combination 49 * a₀ ^ 2 * h3

end AndersonEdge
