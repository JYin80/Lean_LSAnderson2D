module

public import AndersonEdge.Action.Lattice
public import AndersonEdge.Cuts.Schur

/-!
# An eigenvalue of the Schur complement near zero

The deterministic test in the proofs of (5.5) [pt:res] and of the lower half of
(5.9) [pt:localdos]: a trial vector and a multiplier in the interior of `D` give an eigenvalue of
the Schur complement near zero, whatever the exterior is.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The sesquilinear kinetic form `h⁻² Σ conj(∂u) ∂v`, whose diagonal is (3.1) [gauge:units]. -/
def kinPair (h : ℝ) (u v : Plane → ℂ) : ℂ :=
  (((h ^ 2)⁻¹ : ℝ) : ℂ) * ∑' x, (star (u (x + (1, 0)) - u x) * (v (x + (1, 0)) - v x) +
    star (u (x + (0, 1)) - u x) * (v (x + (0, 1)) - v x))

/-- The sesquilinear form `⟨u, (K_h + τ) v⟩` with `K_h` of (3.1) [gauge:units]. -/
def localPair (lam h τ : ℝ) (ω : Plane → ℝ) (u v : Plane → ℂ) : ℂ :=
  (((h ^ 2)⁻¹ : ℝ) : ℂ) * ∑' x, star (u x) *
    (((shiftedEdge lam + h ^ 2 * τ : ℝ) : ℂ) * v x - planeApply (invDisorder lam) ω v x)

/-! ### Forms on vectors of finite support -/

/-- The sum `Σ conj(v) (B v - H v)` over a vector of finite support is real. -/
private lemma test_form_real {D : Finset Plane} {v : Plane → ℂ} (hv : ∀ x ∉ D, v x = 0)
    (B M : ℝ) (ω : Plane → ℝ) :
    (((∑' x, star (v x) * ((B : ℂ) * v x - planeApply M ω v x)).re : ℝ) : ℂ) =
      ∑' x, star (v x) * ((B : ℂ) * v x - planeApply M ω v x) := by
  have hs : ∀ g : Plane → ℂ, Summable fun x => star (v x) * g x := fun g =>
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hv x hx]
  have hb : ∀ e : Plane, ∑' x, star (v x) * v (x - e) = star (∑' x, star (v x) * v (x + e)) := by
    intro e
    rw [tsum_star, ← (Equiv.addRight e).tsum_eq fun x => star (v x) * v (x - e)]
    exact tsum_congr fun x => by simp [mul_comm]
  have hd : ∑' x, star (v x) * (((B - ω x / Real.sqrt M : ℝ) : ℂ) * v x) =
      ((∑' x, (B - ω x / Real.sqrt M) * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun x => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]
    ring
  have e : ∑' x, star (v x) * ((B : ℂ) * v x - planeApply M ω v x) =
      ((∑' x, (B - ω x / Real.sqrt M) * ‖v x‖ ^ 2 : ℝ) : ℂ) -
        ((∑' x, star (v x) * v (x + (1, 0))) + star (∑' x, star (v x) * v (x + (1, 0)))) -
        ((∑' x, star (v x) * v (x + (0, 1))) + star (∑' x, star (v x) * v (x + (0, 1)))) := by
    rw [← hb, ← hb, ← hd, ← (hs _).tsum_add (hs _), ← (hs _).tsum_add (hs _),
      ← (hs _).tsum_sub ((hs _).add (hs _)),
      ← ((hs _).sub ((hs _).add (hs _))).tsum_sub ((hs _).add (hs _))]
    refine tsum_congr fun x => ?_
    simp only [planeApply]
    push_cast
    ring
  rw [← Complex.conj_eq_iff_re, e]
  simp only [map_sub, map_add, Complex.conj_ofReal, Complex.star_def, Complex.conj_conj]
  ring

/-- On the diagonal the sesquilinear form is the form of (3.1) [gauge:units] plus `τ` times the
mass. -/
theorem localPair_self {lam h : ℝ} (hh : h ≠ 0) (τ : ℝ) (ω : Plane → ℝ) {D : Finset Plane}
    {v : Plane → ℂ} (hv : ∀ x ∉ D, v x = 0) :
    localPair lam h τ ω v v = ((localForm lam h ω v + τ * mass v : ℝ) : ℂ) := by
  have hs : ∀ g : Plane → ℂ, Summable fun x => star (v x) * g x := fun g =>
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hv x hx]
  have hm : ∑' x, star (v x) * (((h ^ 2 * τ : ℝ) : ℂ) * v x) =
      ((h ^ 2 * τ * mass v : ℝ) : ℂ) := by
    rw [mass, ← tsum_mul_left, Complex.ofReal_tsum]
    refine tsum_congr fun x => ?_
    rw [Complex.ofReal_mul _ (‖v x‖ ^ 2), Complex.ofReal_pow, ← Complex.conj_mul',
      Complex.star_def]
    ring
  have e : ∑' x, star (v x) * (((shiftedEdge lam + h ^ 2 * τ : ℝ) : ℂ) * v x -
      planeApply (invDisorder lam) ω v x) =
      (∑' x, star (v x) * ((shiftedEdge lam : ℂ) * v x - planeApply (invDisorder lam) ω v x)) +
        ((h ^ 2 * τ * mass v : ℝ) : ℂ) := by
    rw [← hm, ← (hs _).tsum_add (hs _)]
    refine tsum_congr fun x => ?_
    push_cast
    ring
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh
  rw [localPair, e, ← test_form_real hv, localForm]
  push_cast
  field_simp

/-- A sesquilinear form whose diagonal is real and at most `ε P` for a positive form `P` is at most
`ε P(u)^{1/2} P(v)^{1/2}`. -/
private lemma test_polar {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Submodule ℂ V}
    {q : V → V → ℂ} {P : V → ℝ} {ε : ℝ} (ha : ∀ u v w, q (u + v) w = q u w + q v w)
    (hb : ∀ u v w, q u (v + w) = q u v + q u w) (hs : ∀ (c : ℂ) u v, q (c • u) v = star c * q u v)
    (ht : ∀ (c : ℂ) u v, q u (c • v) = c * q u v)
    (hq : ∀ v ∈ W, (q v v).im = 0 ∧ |(q v v).re| ≤ ε * P v) (hP0 : ∀ v, 0 ≤ P v)
    (hP : ∀ u v, P (u + v) + P (u + (-1 : ℂ) • v) = 2 * P u + 2 * P v)
    (hPs : ∀ (c : ℂ) v, P (c • v) = ‖c‖ ^ 2 * P v) (hPz : ∀ v ∈ W, P v = 0 → v = 0)
    {u v : V} (hu : u ∈ W) (hv : v ∈ W) :
    ‖q u v‖ ≤ ε * (Real.sqrt (P u) * Real.sqrt (P v)) := by
  have him : ∀ u ∈ W, ∀ v ∈ W, (q u v).im + (q v u).im = 0 := by
    intro u hu v hv
    have h := (hq _ (W.add_mem hu hv)).1
    rw [ha, hb, hb] at h
    simp only [Complex.add_im, (hq u hu).1, (hq v hv).1] at h
    linarith
  have hre : ∀ u ∈ W, ∀ v ∈ W, (q u v).re = (q v u).re := by
    intro u hu v hv
    have h := him _ (W.smul_mem Complex.I hu) v hv
    rw [hs, ht] at h
    simp at h
    linarith
  have h1 : ∀ u ∈ W, ∀ v ∈ W, 2 * (q u v).re ≤ ε * (P u + P v) := by
    intro u hu v hv
    have h2 := (abs_le.1 (hq _ (W.add_mem hu hv)).2).2
    have h3 := (abs_le.1 (hq _ (W.add_mem hu (W.smul_mem (-1) hv))).2).1
    have h4 : (q (u + v) (u + v)).re - (q (u + (-1 : ℂ) • v) (u + (-1 : ℂ) • v)).re =
        2 * (q u v).re + 2 * (q v u).re := by
      simp only [ha, hb, hs, ht, Complex.add_re, Complex.mul_re, Complex.star_def, map_neg, map_one,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
      ring
    have h5 := hP u v
    have h6 := hre u hu v hv
    have h7 : ε * P (u + v) + ε * P (u + (-1 : ℂ) • v) = 2 * (ε * (P u + P v)) := by
      rw [← mul_add, h5]
      ring
    linarith
  have h2 : ∀ u ∈ W, ∀ v ∈ W, 2 * ‖q u v‖ ≤ ε * (P u + P v) := by
    intro u hu v hv
    obtain ⟨c, hc, he⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * q u v = ‖q u v‖ := by
      by_cases h0 : q u v = 0
      · exact ⟨1, by simp, by simp [h0]⟩
      · have hn : (‖q u v‖ : ℂ) ≠ 0 := by simpa using h0
        refine ⟨star (q u v) / ‖q u v‖, by simp [h0], ?_⟩
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq, mul_div_assoc,
          div_self hn, mul_one]
    have h := h1 u hu _ (W.smul_mem c hv)
    rwa [ht, he, Complex.ofReal_re, hPs, hc, one_pow, one_mul] at h
  rcases (Real.sqrt_nonneg (P u)).eq_or_lt with hx | hx
  · have : u = 0 := hPz u hu ((Real.sqrt_eq_zero (hP0 u)).1 hx.symm)
    have h0 : q u v = 0 := by rw [this, ← zero_smul ℂ (0 : V), hs, star_zero, zero_mul]
    rw [h0, ← hx]
    simp
  rcases (Real.sqrt_nonneg (P v)).eq_or_lt with hy | hy
  · have : v = 0 := hPz v hv ((Real.sqrt_eq_zero (hP0 v)).1 hy.symm)
    have h0 : q u v = 0 := by rw [this, ← zero_smul ℂ (0 : V), ht, zero_mul]
    rw [h0, ← hy]
    simp
  have h := h2 _ (W.smul_mem (Real.sqrt (P v) : ℂ) hu) _ (W.smul_mem (Real.sqrt (P u) : ℂ) hv)
  rw [hs, ht, hPs, hPs, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hy.le] at h
  have e1 := Real.sq_sqrt (hP0 u)
  have e2 := Real.sq_sqrt (hP0 v)
  generalize Real.sqrt (P u) = a at *
  generalize Real.sqrt (P v) = b at *
  rw [← e1, ← e2] at h
  refine le_of_mul_le_mul_left ?_ (mul_pos hx hy)
  linarith

/-- Polarization of a form error in the norm `(d_h + ‖·‖²)^{1/2}`, before (5.5) [pt:res], without
loss in the constant. The case `c = 1` is (3.2) [gauge:close] and the case `c = 0` is the upper
bound after (3.3) [gauge:moment-form]. -/
theorem localPair_polar {lam h c ε : ℝ} (hh : h ≠ 0) {ω Y : Plane → ℝ} {D : Finset Plane}
    (hY : ∀ v : Plane → ℂ, (∀ x ∉ D, v x = 0) →
      |localForm lam h ω (gaugeMul Y v) - c * kinetic h v| ≤ ε * (kinetic h v + mass v))
    {u v : Plane → ℂ} (hu : ∀ x ∉ D, u x = 0) (hv : ∀ x ∉ D, v x = 0) :
    ‖localPair lam h 0 ω (gaugeMul Y u) (gaugeMul Y v) - c * kinPair h u v‖ ≤
      ε * (Real.sqrt (kinetic h u + mass u) * Real.sqrt (kinetic h v + mass v)) := by
  classical
  set D' : Finset Plane := D ∪ (D.image fun y => y - (1, 0)) ∪ D.image fun y => y - (0, 1)
  have hD' : ∀ w : Plane → ℂ, (∀ x ∉ D, w x = 0) → ∀ x ∉ D',
      w x = 0 ∧ w (x + (1, 0)) = 0 ∧ w (x + (0, 1)) = 0 := by
    intro w hw x hx
    simp only [D', Finset.notMem_union] at hx
    exact ⟨hw x hx.1.1,
      hw _ fun hm => hx.1.2 (Finset.mem_image.2 ⟨_, hm, add_sub_cancel_right _ _⟩),
      hw _ fun hm => hx.2 (Finset.mem_image.2 ⟨_, hm, add_sub_cancel_right _ _⟩)⟩
  let W : Submodule ℂ (Plane → ℂ) :=
    { carrier := {w | ∀ x ∉ D, w x = 0}
      add_mem' := fun ha hb x hx => by simp [ha x hx, hb x hx]
      zero_mem' := fun x _ => rfl
      smul_mem' := fun c w hw x hx => by simp [hw x hx] }
  let q : (Plane → ℂ) → (Plane → ℂ) → ℂ := fun u v => (((h ^ 2)⁻¹ : ℝ) : ℂ) *
    ((∑ x ∈ D, star (gaugeMul Y u x) * (((shiftedEdge lam + h ^ 2 * 0 : ℝ) : ℂ) * gaugeMul Y v x -
      planeApply (invDisorder lam) ω (gaugeMul Y v) x)) -
        c * ∑ x ∈ D', (star (u (x + (1, 0)) - u x) * (v (x + (1, 0)) - v x) +
          star (u (x + (0, 1)) - u x) * (v (x + (0, 1)) - v x)))
  let P : (Plane → ℂ) → ℝ := fun v => (h ^ 2)⁻¹ *
    (∑ x ∈ D', (‖v (x + (1, 0)) - v x‖ ^ 2 + ‖v (x + (0, 1)) - v x‖ ^ 2)) + ∑ x ∈ D, ‖v x‖ ^ 2
  have eq : ∀ u ∈ W, ∀ v, localPair lam h 0 ω (gaugeMul Y u) (gaugeMul Y v) - c * kinPair h u v =
      q u v := by
    intro u hu v
    have h1 := hD' u hu
    simp only [q, localPair, kinPair]
    rw [tsum_eq_sum (s := D) fun x hx => by simp [gaugeMul, hu x hx],
      tsum_eq_sum (s := D') fun x hx => by simp [h1 x hx]]
    ring
  have eP : ∀ v ∈ W, kinetic h v + mass v = P v := by
    intro v hv
    have h1 := hD' v hv
    simp only [P, kinetic, mass]
    rw [tsum_eq_sum (s := D') fun x hx => by simp [h1 x hx],
      tsum_eq_sum (s := D) fun x hx => by simp [hv x hx]]
  have hkin : ∀ v, kinPair h v v = ((kinetic h v : ℝ) : ℂ) := by
    intro v
    rw [kinPair, kinetic, Complex.ofReal_mul, Complex.ofReal_tsum]
    refine congrArg _ (tsum_congr fun x => ?_)
    push_cast
    rw [← Complex.conj_mul', ← Complex.conj_mul', Complex.star_def]
  rw [eq u hu, eP u hu, eP v hv]
  refine test_polar (W := W) (q := q) (P := P) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hv
  · intro u v w
    simp only [q]
    rw [← mul_add, sub_add_sub_comm, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine congrArg _ (congrArg₂ _ (Finset.sum_congr rfl fun x _ => ?_)
      (congrArg _ (Finset.sum_congr rfl fun x _ => ?_)))
    · simp only [gaugeMul, Pi.add_apply, mul_add, star_add]
      ring
    · simp only [Pi.add_apply, star_add, star_sub]
      ring
  · intro u v w
    simp only [q]
    rw [← mul_add, sub_add_sub_comm, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine congrArg _ (congrArg₂ _ (Finset.sum_congr rfl fun x _ => ?_)
      (congrArg _ (Finset.sum_congr rfl fun x _ => ?_)))
    · simp only [gaugeMul, planeApply, Pi.add_apply]
      ring
    · simp only [Pi.add_apply]
      ring
  · intro a u v
    simp only [q]
    rw [mul_left_comm (star a), mul_sub (star a), mul_left_comm (star a), Finset.mul_sum D,
      Finset.mul_sum D' _ (star a)]
    refine congrArg _ (congrArg₂ _ (Finset.sum_congr rfl fun x _ => ?_)
      (congrArg _ (Finset.sum_congr rfl fun x _ => ?_)))
    · simp only [gaugeMul, Pi.smul_apply, smul_eq_mul, star_mul']
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, star_sub, star_mul']
      ring
  · intro a u v
    simp only [q]
    rw [mul_left_comm a, mul_sub a, mul_left_comm a, Finset.mul_sum D, Finset.mul_sum D' _ a]
    refine congrArg _ (congrArg₂ _ (Finset.sum_congr rfl fun x _ => ?_)
      (congrArg _ (Finset.sum_congr rfl fun x _ => ?_)))
    · simp only [gaugeMul, planeApply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul]
      ring
  · intro v hv
    have hg : ∀ x ∉ D, gaugeMul Y v x = 0 := fun x hx => by simp [gaugeMul, hv x hx]
    rw [← eq v hv, localPair_self hh 0 ω hg, hkin, zero_mul, add_zero, ← eP v hv,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact ⟨Complex.ofReal_im _, hY v hv⟩
  · intro v
    positivity
  · intro u v
    have hp : ∀ a b : ℂ, ‖a + b‖ ^ 2 + ‖a + -1 * b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      intro a b
      have := parallelogram_law_with_norm ℝ a b
      rw [neg_one_mul, ← sub_eq_add_neg]
      linarith
    have h1 : ∀ x y : Plane, (u + v) x - (u + v) y = (u x - u y) + (v x - v y) ∧
        (u + (-1 : ℂ) • v) x - (u + (-1 : ℂ) • v) y = (u x - u y) + -1 * (v x - v y) := by
      intro x y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor <;> ring
    simp only [P, h1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_add_add_comm, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun x _ => hp (u x) (v x),
      Finset.sum_congr rfl fun x _ => (add_add_add_comm _ _ _ _).trans
        (congrArg₂ (· + ·) (hp (u (x + (1, 0)) - u x) (v (x + (1, 0)) - v x))
          (hp (u (x + (0, 1)) - u x) (v (x + (0, 1)) - v x)))]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · intro c v
    simp only [P, Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, mul_pow, ← mul_add,
      ← Finset.mul_sum]
    ring
  · intro v hv h0
    have h1 : ∑ x ∈ D, ‖v x‖ ^ 2 = 0 :=
      le_antisymm (h0 ▸ le_add_of_nonneg_left (by positivity)) (by positivity)
    funext x
    by_cases hx : x ∈ D
    · simpa using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h1 x hx
    · exact hv x hx

/-! ### The test for a matrix -/

/-- Either `0` is an eigenvalue, or the equation `S g = b` has a solution with `|μ| ‖g‖ ≤ ‖b‖` for
the eigenvalue `μ` of least modulus. -/
private lemma test_solve {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {S : Matrix n n ℂ}
    (hS : S.IsHermitian) : ∃ i, |hS.eigenvalues i| = 0 ∨ 0 < |hS.eigenvalues i| ∧ ∀ b : n → ℂ,
      ∃ g : n → ℂ, S.mulVec g = b ∧
        |hS.eigenvalues i| * Real.sqrt (∑ x, ‖g x‖ ^ 2) ≤ Real.sqrt (∑ x, ‖b x‖ ^ 2) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => |hS.eigenvalues i|)
    Finset.univ_nonempty
  refine ⟨i, (abs_nonneg (hS.eigenvalues i)).eq_or_lt.imp Eq.symm fun h0 => ⟨h0, fun b => ?_⟩⟩
  have hdet : IsUnit S.det := by
    rw [isUnit_iff_ne_zero, hS.det_eq_prod_eigenvalues]
    refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
    have := h0.trans_le (hi j hj)
    simpa using this
  refine ⟨S⁻¹.mulVec b, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec], ?_⟩
  set g := S⁻¹.mulVec b
  have hb : S.mulVec g = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h1 : ∀ v : n → ℂ, ∑ j, ‖inner ℂ (hS.eigenvectorBasis j) (WithLp.toLp 2 v)‖ ^ 2 =
      ∑ x, ‖v x‖ ^ 2 := fun v => by
    rw [hS.eigenvectorBasis.sum_sq_norm_inner_right, EuclideanSpace.norm_sq_eq]
  have h2 : ∀ j, inner ℂ (hS.eigenvectorBasis j) (WithLp.toLp 2 (S.mulVec g)) =
      (hS.eigenvalues j : ℂ) * inner ℂ (hS.eigenvectorBasis j) (WithLp.toLp 2 g) := by
    intro j
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change S.mulVec g ⬝ᵥ star ⇑(hS.eigenvectorBasis j) =
      (hS.eigenvalues j : ℂ) * (g ⬝ᵥ star ⇑(hS.eigenvectorBasis j))
    have h3 : Matrix.vecMul (star ⇑(hS.eigenvectorBasis j)) S =
        star (S.mulVec ⇑(hS.eigenvectorBasis j)) := by
      rw [Matrix.star_mulVec, hS.eq]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, h3, hS.mulVec_eigenvectorBasis,
      star_smul, star_trivial, smul_dotProduct, Complex.real_smul, dotProduct_comm]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← h1 g, ← h1 b, ← hb,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [h2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le (hi j hj) 2) (sq_nonneg _)

/-- The numbers in the test before (5.5) [pt:res]: `G` is the norm of the solution, `m` and `d` the
mass and the energy of the trial vector. -/
private lemma test_numbers {a T G η₀ η₁ μ d m : ℝ} (ha : 1 ≤ a) (hT : 1 ≤ T) (h₀ : 0 ≤ η₀)
    (h₁ : 0 ≤ η₁) (hG : 0 ≤ G) (hμG : μ * G ≤ a) (hm0 : 0 ≤ m) (hm : m ≤ a ^ 2 * G ^ 2)
    (hd : a⁻¹ * d ≤ a * T * m + (a * G + a * G ^ 2 / 2))
    (hup : a⁻¹ ^ 2 ≤ η₀ * Real.sqrt (d + m) + η₁ * Real.sqrt m) :
    μ ≤ 64 * a ^ 8 * max (η₀ ^ 2) (max (η₀ * Real.sqrt T) η₁) := by
  have ha0 : 0 < a := by linarith
  set M := max (η₀ ^ 2) (max (η₀ * Real.sqrt T) η₁) with hM
  have hM0 : η₀ ^ 2 ≤ M := le_max_left _ _
  have hM1 : η₀ * Real.sqrt T ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM2 : η₁ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hMn : 0 ≤ M := (sq_nonneg _).trans hM0
  by_contra hcon
  rw [not_le] at hcon
  have hsm : Real.sqrt m ≤ a * G :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow]; exact hm⟩
  have hd2 : d ≤ a ^ 2 * T * m + (a ^ 2 * G + a ^ 2 * G ^ 2 / 2) := by
    have h := mul_le_mul_of_nonneg_left hd ha0.le
    rw [mul_inv_cancel_left₀ ha0.ne'] at h
    linarith
  have hsd : Real.sqrt (d + m) ≤ a * Real.sqrt G + 2 * a ^ 2 * (Real.sqrt T * G) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 := Real.sq_sqrt hG
    have e2 := Real.sq_sqrt (zero_le_one.trans hT)
    have h1 : a ^ 2 * T * m ≤ a ^ 2 * T * (a ^ 2 * G ^ 2) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have h2 : a ^ 2 * G ^ 2 ≤ a ^ 4 * T * G ^ 2 := by
      have h3 : a ^ 2 * 1 ≤ a ^ 4 * T :=
        mul_le_mul (pow_le_pow_right₀ ha (by norm_num)) hT zero_le_one (by positivity)
      nlinarith [sq_nonneg G]
    have h4 : (a * Real.sqrt G + 2 * a ^ 2 * (Real.sqrt T * G)) ^ 2 =
        a ^ 2 * G + 4 * (a ^ 4 * T * G ^ 2) +
          4 * a ^ 3 * (Real.sqrt G * (Real.sqrt T * G)) := by
      linear_combination a ^ 2 * e1 + 4 * a ^ 4 * G ^ 2 * e2
    have h5 : 0 ≤ 4 * a ^ 3 * (Real.sqrt G * (Real.sqrt T * G)) := by positivity
    have h6 : 0 ≤ a ^ 2 * G ^ 2 := by positivity
    rw [h4]
    linarith
  set b := a⁻¹ with hb
  have hb0 : 0 < b := inv_pos.2 ha0
  have hb1 : b ≤ 1 := inv_le_one_of_one_le₀ ha
  have hab : a * b = 1 := mul_inv_cancel₀ ha0.ne'
  have hq : 64 * (M * G) ≤ b ^ 7 := by
    have h1 : 64 * a ^ 8 * M * G ≤ a := (mul_le_mul_of_nonneg_right hcon.le hG).trans hμG
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hb0.le 8)
    have h3 : 64 * a ^ 8 * M * G * b ^ 8 = (a * b) ^ 8 * (64 * (M * G)) := by ring
    have h4 : a * b ^ 8 = (a * b) * b ^ 7 := by ring
    rw [h3, h4, hab] at h2
    linarith
  have hpow : ∀ k, 2 ≤ k → b ^ k ≤ b ^ 2 := fun k hk => pow_le_pow_of_le_one hb0.le hb1 hk
  have t1 : η₀ * (a * Real.sqrt G) ≤ b ^ 2 / 8 := by
    have h1 : (η₀ * Real.sqrt G) ^ 2 ≤ (b ^ 3 / 8) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hG]
      have := mul_le_mul_of_nonneg_right hM0 hG
      have h7 : b ^ 7 ≤ b ^ 6 := pow_le_pow_of_le_one hb0.le hb1 (by norm_num)
      nlinarith
    have h2 := (le_abs_self _).trans (abs_le_of_sq_le_sq h1 (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 ha0.le
    have h4 : a * (b ^ 3 / 8) = (a * b) * (b ^ 2 / 8) := by ring
    rw [h4, hab] at h3
    linarith
  have t2 : η₀ * (2 * a ^ 2 * (Real.sqrt T * G)) ≤ b ^ 2 / 32 := by
    have h1 := mul_le_mul_of_nonneg_right hM1 hG
    have h2 : 2 * a ^ 2 * (64 * (η₀ * Real.sqrt T * G)) ≤ 2 * a ^ 2 * b ^ 7 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 2 * a ^ 2 * b ^ 7 = (a * b) ^ 2 * (2 * b ^ 5) := by ring
    rw [h4, hab] at h2
    linarith [hpow 5 (by norm_num)]
  have t3 : η₁ * (a * G) ≤ b ^ 2 / 64 := by
    have h1 := mul_le_mul_of_nonneg_right hM2 hG
    have h2 : a * (64 * (η₁ * G)) ≤ a * b ^ 7 :=
      mul_le_mul_of_nonneg_left (by linarith) ha0.le
    have h4 : a * b ^ 7 = (a * b) * b ^ 6 := by ring
    rw [h4, hab] at h2
    linarith [hpow 6 (by norm_num)]
  have h1 := mul_le_mul_of_nonneg_left hsd h₀
  have h2 := mul_le_mul_of_nonneg_left hsm h₁
  rw [mul_add] at h1
  have : 0 < b ^ 2 := by positivity
  linarith

/-- The test before (5.5) [pt:res] for a self-adjoint matrix `S`, a multiplier `w`, a cutoff `θ`, a
normalized vector `f` and any nonnegative function `d` in the place of the kinetic form. -/
theorem schur_test {C₀ : ℝ} (hC₀ : 1 ≤ C₀) : ∃ C : ℝ, 0 < C ∧ ∀ {n : Type} [Fintype n]
    [DecidableEq n] {S : Matrix n n ℂ} (hS : S.IsHermitian) (d : (n → ℂ) → ℝ) (w θ : n → ℝ)
    (f : n → ℂ) (T η₀ η₁ : ℝ), 1 ≤ T → 0 ≤ η₀ → 0 ≤ η₁ → (∀ v, 0 ≤ d v) →
    (∀ x, C₀⁻¹ ≤ w x ∧ w x ≤ C₀) → (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) → ∑ x, ‖f x‖ ^ 2 = 1 →
    (∀ x, S.mulVec (fun y => (w y : ℂ) * f y) x ≠ 0 → θ x = 1) →
    (∀ x, ∑ y, (θ x - θ y) ^ 2 * ‖S x y‖ ≤ C₀) →
    (∀ v : n → ℂ, (∀ x, θ x = 0 → v x = 0) → C₀⁻¹ * d v - C₀ * T * ∑ x, ‖v x‖ ^ 2 ≤
      (∑ x, star ((w x : ℂ) * v x) * S.mulVec (fun y => (w y : ℂ) * v y) x).re) →
    (∀ v : n → ℂ, (∀ x, θ x = 0 → v x = 0) →
      ‖∑ x, star ((w x : ℂ) * f x) * S.mulVec (fun y => (w y : ℂ) * v y) x‖ ≤
        η₀ * Real.sqrt (d v + ∑ x, ‖v x‖ ^ 2) + η₁ * Real.sqrt (∑ x, ‖v x‖ ^ 2)) →
      ∃ i, |hS.eigenvalues i| ≤ C * max (η₀ ^ 2) (max (η₀ * Real.sqrt T) η₁) := by
  have ha0 : 0 < C₀ := by linarith
  refine ⟨64 * C₀ ^ 8, by positivity, ?_⟩
  intro n _ _ S hS d w θ f T η₀ η₁ hT h₀ h₁ _ hw hθ hf hloc hrow hlow hup
  have hne : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hf
  obtain ⟨i, hi | ⟨hμ, hsol⟩⟩ := test_solve hS
  · refine ⟨i, hi.le.trans (mul_nonneg (by positivity) (le_max_of_le_left (sq_nonneg _)))⟩
  refine ⟨i, ?_⟩
  obtain ⟨g, hg, hgn⟩ := hsol fun y => (w y : ℂ) * f y
  have hw0 : ∀ x, 0 < w x := fun x => (inv_pos.2 ha0).trans_le (hw x).1
  have hwn : ∀ x, ‖(w x : ℂ)‖ = w x := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hw0 x).le]
  set G := Real.sqrt (∑ x, ‖g x‖ ^ 2) with hG
  have hG2 : G ^ 2 = ∑ x, ‖g x‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  -- the trial vector
  set v : n → ℂ := fun x => (((w x)⁻¹ * θ x : ℝ) : ℂ) * g x with hvdef
  have hwv : (fun y => (w y : ℂ) * v y) = fun y => (θ y : ℂ) * g y := by
    funext y
    have : (w y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hw0 y).ne'
    simp only [v]
    push_cast
    field_simp
  have hv0 : ∀ x, θ x = 0 → v x = 0 := fun x hx => by simp [v, hx]
  have hvn : ∀ x, ‖v x‖ ^ 2 ≤ C₀ ^ 2 * ‖g x‖ ^ 2 := by
    intro x
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simp only [v]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.2 (hw0 x).le) (hθ x).1)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : (w x)⁻¹ ≤ C₀ := inv_le_of_inv_le₀ ha0 (hw x).1
    exact (mul_le_of_le_one_right (inv_nonneg.2 (hw0 x).le) (hθ x).2).trans h1
  have hm : ∑ x, ‖v x‖ ^ 2 ≤ C₀ ^ 2 * G ^ 2 := by
    rw [hG2, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hvn x
  -- the norm of the data
  have hwf : Real.sqrt (∑ x, ‖(w x : ℂ) * f x‖ ^ 2) ≤ C₀ := by
    refine Real.sqrt_le_iff.2 ⟨ha0.le, ?_⟩
    calc ∑ x, ‖(w x : ℂ) * f x‖ ^ 2 ≤ ∑ x, C₀ ^ 2 * ‖f x‖ ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [norm_mul, hwn, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw0 x).le (hw x).2 2) (sq_nonneg _)
      _ = C₀ ^ 2 := by rw [← Finset.mul_sum, hf, mul_one]
  have hwf' : C₀⁻¹ ^ 2 ≤ ∑ x, ‖(w x : ℂ) * f x‖ ^ 2 := by
    calc C₀⁻¹ ^ 2 = ∑ x, C₀⁻¹ ^ 2 * ‖f x‖ ^ 2 := by rw [← Finset.mul_sum, hf, mul_one]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [norm_mul, hwn, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 ha0.le) (hw x).1 2)
            (sq_nonneg _)
  -- the localization
  have hquad : (∑ x, star ((w x : ℂ) * v x) * S.mulVec (fun y => (w y : ℂ) * v y) x).re ≤
      C₀ * G + C₀ * G ^ 2 / 2 := by
    have e : (∑ x, star ((w x : ℂ) * v x) * S.mulVec (fun y => (w y : ℂ) * v y) x) =
        ∑ x, star ((θ x : ℂ) * g x) * S.mulVec (fun y => (θ y : ℂ) * g y) x := by
      rw [hwv]
      exact Finset.sum_congr rfl fun x _ => by rw [← congrFun hwv x]
    rw [e, localization_identity hS, hg]
    have h1 : (∑ x, ((θ x ^ 2 : ℝ) : ℂ) * star (g x) * ((w x : ℂ) * f x)).re ≤ G * C₀ := by
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      calc ∑ x, ‖((θ x ^ 2 : ℝ) : ℂ) * star (g x) * ((w x : ℂ) * f x)‖
          ≤ ∑ x, ‖g x‖ * ‖(w x : ℂ) * f x‖ := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
              Real.norm_of_nonneg (sq_nonneg _)]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hθ x).1 (hθ x).2)
        _ ≤ G * Real.sqrt (∑ x, ‖(w x : ℂ) * f x‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ ≤ G * C₀ := mul_le_mul_of_nonneg_left hwf hG0
    have h2 : -(C₀ * G ^ 2) ≤ ∑ x, ∑ y, (θ x - θ y) ^ 2 * (S x y * star (g x) * g y).re := by
      have h3 : ∀ x y, -((θ x - θ y) ^ 2 * ‖S x y‖ * ‖g x‖ ^ 2 +
          (θ y - θ x) ^ 2 * ‖S y x‖ * ‖g y‖ ^ 2) / 2 ≤
            (θ x - θ y) ^ 2 * (S x y * star (g x) * g y).re := by
        intro x y
        have h4 : ‖S y x‖ = ‖S x y‖ := by rw [← hS.apply y x, norm_star]
        have h5 : -(‖S x y‖ * (‖g x‖ * ‖g y‖)) ≤ (S x y * star (g x) * g y).re := by
          have h6 := (abs_le.1 (Complex.abs_re_le_norm (S x y * star (g x) * g y))).1
          rwa [norm_mul, norm_mul, norm_star, mul_assoc] at h6
        have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (θ x - θ y))
        have h8 : 0 ≤ (θ x - θ y) ^ 2 * ‖S x y‖ * (‖g x‖ - ‖g y‖) ^ 2 := by positivity
        rw [h4]
        linarith
      have h9 : ∑ x, ∑ y, (θ x - θ y) ^ 2 * ‖S x y‖ * ‖g x‖ ^ 2 ≤ C₀ * G ^ 2 := by
        rw [hG2, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hrow x) (sq_nonneg _)
      have h10 : ∑ x, ∑ y, (θ y - θ x) ^ 2 * ‖S y x‖ * ‖g y‖ ^ 2 ≤ C₀ * G ^ 2 := by
        rw [Finset.sum_comm]
        exact h9
      refine le_trans ?_ (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h3 x y)
      simp only [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib]
      linarith
    linarith
  -- the pairing with the data
  have hpair : ∑ x, star ((w x : ℂ) * f x) * S.mulVec (fun y => (w y : ℂ) * v y) x =
      ((∑ x, ‖(w x : ℂ) * f x‖ ^ 2 : ℝ) : ℂ) := by
    have hsym : ∀ p q : n → ℂ, ∑ x, star (p x) * S.mulVec q x =
        ∑ x, star (S.mulVec p x) * q x := by
      intro p q
      have h1 : star p ⬝ᵥ S.mulVec q = star (S.mulVec p) ⬝ᵥ q := by
        rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hS.eq]
      exact h1
    rw [hwv, hsym (fun x => (w x : ℂ) * f x)]
    have h2 : ∀ x, star (S.mulVec (fun y => (w y : ℂ) * f y) x) * ((θ x : ℂ) * g x) =
        star (S.mulVec (fun y => (w y : ℂ) * f y) x) * g x := by
      intro x
      by_cases hx : S.mulVec (fun y => (w y : ℂ) * f y) x = 0
      · rw [hx, star_zero, zero_mul, zero_mul]
      · rw [hloc x hx, Complex.ofReal_one, one_mul]
    rw [Finset.sum_congr rfl fun x _ => h2 x, ← hsym (fun x => (w x : ℂ) * f x), hg,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]
  have hu := hup v hv0
  rw [hpair, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hu
  exact test_numbers hC₀ hT h₀ h₁ hG0 (hgn.trans hwf)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm (by linarith [hlow v hv0]) (hwf'.trans hu)

/-! ### The square on a torus -/

section Torus

/-- The square `cbox R` is the ball of radius `R` in the max distance. -/
private lemma test_mem_cbox {R : ℕ} {y : Plane} : y ∈ cbox R ↔ planeDist y 0 ≤ R := by
  simp only [cbox, square, Finset.mem_product, Finset.mem_Ico, planeDist, Prod.fst_zero,
    Prod.snd_zero, sub_zero, max_le_iff]
  push_cast
  omega

/-- Integers at distance less than `l` with the same residue are equal. -/
private lemma test_cast {l : ℕ} {p q : ℤ} (h : (p : ZMod l) = q) (h1 : p - q < l)
    (h2 : q - p < l) : p = q := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub p q l).1 h
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- An offset of modulus at most `R` leads to a residue within distance `R`. -/
private lemma test_near {l : ℕ} (a : ZMod l) {R : ℕ} {k : ℤ} (hk : k.natAbs ≤ R) :
    cyclicDist (a + (k : ZMod l)) a ≤ R := by
  unfold cyclicDist
  rcases le_total 0 k with h | h
  · refine min_le_of_left_le ?_
    rw [show a + (k : ZMod l) - a = ((k.natAbs : ℕ) : ZMod l) by
      rw [add_sub_cancel_left, ← Int.cast_natCast, Int.natAbs_of_nonneg h], ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans hk
  · refine min_le_of_right_le ?_
    rw [show a - (a + (k : ZMod l)) = ((k.natAbs : ℕ) : ZMod l) by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h]; push_cast; ring, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans hk

variable {l : ℕ} [NeZero l]

/-- A residue within distance `R` is reached by an offset of modulus at most `R`. -/
private lemma test_coord {a b : ZMod l} {R : ℕ} (h : cyclicDist b a ≤ R) :
    ∃ k : ℤ, k.natAbs ≤ R ∧ a + (k : ZMod l) = b := by
  rcases min_le_iff.1 h with h | h
  · refine ⟨((b - a).val : ℤ), by rwa [Int.natAbs_natCast], ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  · refine ⟨-((a - b).val : ℤ), by rwa [Int.natAbs_neg, Int.natAbs_natCast], ?_⟩
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring

/-- The square of radius `R` is the ball of radius `R` on a torus of side at least `2R + 2`. -/
private lemma test_equiv (x : Site l) {R : ℕ} (hl : 2 * R + 2 ≤ l) :
    ∃ ι : cbox R ≃ tball x R, ∀ y : cbox R,
      (ι y : Site l) = (x.1 + ((y : Plane).1 : ZMod l), x.2 + ((y : Plane).2 : ZMod l)) := by
  have hm : ∀ y : cbox R, (x.1 + ((y : Plane).1 : ZMod l), x.2 + ((y : Plane).2 : ZMod l)) ∈
      tball x R := by
    intro y
    have h := test_mem_cbox.1 y.property
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le (test_near _ h.1) (test_near _ h.2)⟩
  refine ⟨Equiv.ofBijective (fun y => ⟨_, hm y⟩) ⟨fun y z hyz => ?_, fun a => ?_⟩, fun y => rfl⟩
  · have h1 := test_mem_cbox.1 y.property
    have h2 := test_mem_cbox.1 z.property
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at h1 h2
    simp only [Subtype.mk.injEq, Prod.mk.injEq, add_right_inj] at hyz
    exact Subtype.ext (Prod.ext (test_cast hyz.1 (by omega) (by omega))
      (test_cast hyz.2 (by omega) (by omega)))
  · obtain ⟨a, ha⟩ := a
    have ha' : torusDist a x ≤ R := by simpa [tball] using ha
    obtain ⟨k1, h1, e1⟩ := test_coord ((le_max_left _ _).trans ha')
    obtain ⟨k2, h2, e2⟩ := test_coord ((le_max_right _ _).trans ha')
    refine ⟨⟨(k1, k2), test_mem_cbox.2 ?_⟩, Subtype.ext (Prod.ext e1 e2)⟩
    simpa [planeDist] using ⟨h1, h2⟩

/-- `K` applied to a vector on the torus. -/
private lemma test_torusK_mulVec (sg lam κ E : ℝ) (V : Site l → ℝ) (g : Site l → ℂ) (a : Site l) :
    (torusK sg lam κ E V).mulVec g a = κ * (E * g a - (sg * (g (a + (1, 0)) + g (a - (1, 0)) +
      g (a + (0, 1)) + g (a - (0, 1))) + ((lam * V a : ℝ) : ℂ) * g a)) := by
  have h : (hopping l).mulVec g a =
      g (a + (1, 0)) + g (a - (1, 0)) + g (a + (0, 1)) + g (a - (0, 1)) := by
    simp [Matrix.mulVec, dotProduct, hopping, add_mul, Finset.sum_add_distrib]
  rw [torusK, torusH, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, h, Matrix.mulVec_diagonal]

/-- The entries of `K` off the diagonal. -/
private lemma test_torusK_ne (sg lam κ E : ℝ) (V : Site l → ℝ) {a b : Site l} (h : a ≠ b) :
    torusK sg lam κ E V a b = -(κ * sg * hopping l a b) := by
  simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul]
  ring

/-- Sites of the square that are joined on the torus are neighbours in the plane. -/
private lemma test_joined (x : Site l) {R : ℕ} (hl : 2 * R + 2 ≤ l) {y z : Plane}
    (hy : planeDist y 0 ≤ R) (hz : planeDist z 0 ≤ R)
    (h : hopping l (x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l))
      (x.1 + (z.1 : ZMod l), x.2 + (z.2 : ZMod l)) ≠ 0) :
    planeDist y 0 ≤ planeDist z 0 + 1 ∧ planeDist z 0 ≤ planeDist y 0 + 1 := by
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at hy hz
  have key : ∀ i j : ℤ, i.natAbs ≤ 1 → j.natAbs ≤ 1 →
      ((x.1 + (z.1 : ZMod l), x.2 + (z.2 : ZMod l)) : Site l) =
        (x.1 + ((y.1 + i : ℤ) : ZMod l), x.2 + ((y.2 + j : ℤ) : ZMod l)) →
      z.1 = y.1 + i ∧ z.2 = y.2 + j := by
    intro i j hi hj h
    simp only [Prod.mk.injEq, add_right_inj] at h
    exact ⟨test_cast h.1 (by omega) (by omega), test_cast h.2 (by omega) (by omega)⟩
  have : ∃ i j : ℤ, i.natAbs ≤ 1 ∧ j.natAbs ≤ 1 ∧ z.1 = y.1 + i ∧ z.2 = y.2 + j := by
    by_contra hcon
    refine h ?_
    have hn : ∀ i j : ℤ, i.natAbs ≤ 1 → j.natAbs ≤ 1 →
        ((x.1 + (z.1 : ZMod l), x.2 + (z.2 : ZMod l)) : Site l) ≠
          (x.1 + ((y.1 + i : ℤ) : ZMod l), x.2 + ((y.2 + j : ℤ) : ZMod l)) :=
      fun i j hi hj he => hcon ⟨i, j, hi, hj, key i j hi hj he⟩
    have h1 := hn 1 0 (by norm_num) (by norm_num)
    have h2 := hn (-1) 0 (by norm_num) (by norm_num)
    have h3 := hn 0 1 (by norm_num) (by norm_num)
    have h4 := hn 0 (-1) (by norm_num) (by norm_num)
    push_cast at h1 h2 h3 h4
    simp only [← sub_eq_add_neg, add_zero, ← add_assoc, ← add_sub_assoc] at h1 h2 h3 h4
    simp only [hopping, Matrix.of_apply, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, h1, h2,
      h3, h4, ite_false]
  obtain ⟨i, j, hi, hj, e1, e2⟩ := this
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, e1, e2]
  omega

/-- A site inside the ball is not joined to the complement. -/
private lemma test_inner (sg lam κ E : ℝ) (V : Site l → ℝ) (x : Site l) {R : ℕ} {y : Plane}
    (hy : planeDist y 0 < R) : ∀ b ∉ tball x R,
      torusK sg lam κ E V (x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l)) b = 0 := by
  intro b hb
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_lt_iff] at hy
  have hm : ∀ i j : ℤ, i.natAbs ≤ 1 → j.natAbs ≤ 1 →
      b ≠ (x.1 + ((y.1 + i : ℤ) : ZMod l), x.2 + ((y.2 + j : ℤ) : ZMod l)) := by
    rintro i j hi hj rfl
    exact hb (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      max_le (test_near _ (by omega)) (test_near _ (by omega))⟩)
  have h0 := hm 0 0 (by norm_num) (by norm_num)
  have h1 := hm 1 0 (by norm_num) (by norm_num)
  have h2 := hm (-1) 0 (by norm_num) (by norm_num)
  have h3 := hm 0 1 (by norm_num) (by norm_num)
  have h4 := hm 0 (-1) (by norm_num) (by norm_num)
  push_cast at h0 h1 h2 h3 h4
  simp only [← sub_eq_add_neg, add_zero, ← add_assoc, ← add_sub_assoc] at h0 h1 h2 h3 h4
  rw [test_torusK_ne _ _ _ _ _ h0.symm]
  simp only [hopping, Matrix.of_apply, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, h1, h2,
    h3, h4, ite_false, mul_zero, neg_zero]

/-- The alternating sign changes by `sg` along a bond. -/
private lemma test_stagger {sg : ℝ} (hsg : IsEdgeSign sg) (y : Plane) :
    star (stagger sg y) = stagger sg y ∧ stagger sg y * stagger sg y = 1 ∧
      (sg : ℂ) * stagger sg (y + (1, 0)) = stagger sg y ∧
      (sg : ℂ) * stagger sg (y - (1, 0)) = stagger sg y ∧
      (sg : ℂ) * stagger sg (y + (0, 1)) = stagger sg y ∧
      (sg : ℂ) * stagger sg (y - (0, 1)) = stagger sg y := by
  rcases hsg with rfl | rfl
  · have : (1 : ℝ) ≠ -1 := by norm_num
    simp [stagger, this]
  · have h1 : Odd ((y + (1, 0)).1 + (y + (1, 0)).2) ↔ ¬Odd (y.1 + y.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Int.odd_iff]; omega
    have h2 : Odd ((y - (1, 0)).1 + (y - (1, 0)).2) ↔ ¬Odd (y.1 + y.2) := by
      simp only [Prod.fst_sub, Prod.snd_sub, Int.odd_iff]; omega
    have h3 : Odd ((y + (0, 1)).1 + (y + (0, 1)).2) ↔ ¬Odd (y.1 + y.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Int.odd_iff]; omega
    have h4 : Odd ((y - (0, 1)).1 + (y - (0, 1)).2) ↔ ¬Odd (y.1 + y.2) := by
      simp only [Prod.fst_sub, Prod.snd_sub, Int.odd_iff]; omega
    unfold stagger
    simp only [h1, h2, h3, h4, true_and]
    by_cases h : Odd (y.1 + y.2) <;> simp [h]

/-- The rows of the Schur complement at the sites inside the ball are those of the local operator on
the plane, up to the alternating sign, §4.2 [ext:3.2]. -/
private lemma test_schur_row {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (κ E : ℝ)
    (V : Site l → ℝ) (x : Site l) {R : ℕ} {ι : cbox R ≃ tball x R}
    (hι : ∀ y : cbox R,
      (ι y : Site l) = (x.1 + ((y : Plane).1 : ZMod l), x.2 + ((y : Plane).2 : ZMod l)))
    {q : tball x R → ℂ} {v : Plane → ℂ} (hq : ∀ y : cbox R, q (ι y) = stagger sg y * v y)
    {y : cbox R} (hy : planeDist (y : Plane) 0 < R) :
    (schurOn (torusK sg lam κ E V) (tball x R)).mulVec q (ι y) = stagger sg y *
      (κ * ((E : ℂ) * v y - planeApply (invDisorder lam) (torusPull x V) v y)) := by
  set g : Site l → ℂ := fun a => if h : a ∈ tball x R then q ⟨a, h⟩ else 0 with hg
  have hgι : ∀ z : Plane, planeDist z 0 ≤ R →
      g (x.1 + (z.1 : ZMod l), x.2 + (z.2 : ZMod l)) = stagger sg z * v z := by
    intro z hz
    rw [← hq ⟨z, test_mem_cbox.2 hz⟩, ← hι ⟨z, test_mem_cbox.2 hz⟩]
    simp [hg]
  have hin := test_inner sg lam κ E V x hy
  rw [← hι y] at hin
  have h1 : (schurOn (torusK sg lam κ E V) (tball x R)).mulVec q (ι y) =
      (torusK sg lam κ E V).mulVec g (ι y) := by
    have h2 : ∑ b : Site l, torusK sg lam κ E V (ι y : Site l) b * g b =
        ∑ b ∈ tball x R, torusK sg lam κ E V (ι y : Site l) b * g b :=
      (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by rw [hin b hb, zero_mul]).symm
    change ∑ b, schurOn (torusK sg lam κ E V) (tball x R) (ι y) b * q b =
      ∑ b : Site l, torusK sg lam κ E V (ι y : Site l) b * g b
    rw [h2, ← Finset.sum_coe_sort (tball x R)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [schurOn_row _ hin]
    simp [hg]
  have hs := test_stagger hsg (y : Plane)
  obtain ⟨-, -, s1, s2, s3, s4⟩ := hs
  have hy' := hy
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_lt_iff] at hy'
  have hw : lam * V (ι y) = torusPull x V y / Real.sqrt (invDisorder lam) := by
    rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hlam.le, div_inv_eq_mul, hι, torusPull]
    ring
  have e0 := hgι y hy.le
  have e1 := hgι ((y : Plane) + (1, 0)) (by simp [planeDist]; omega)
  have e2 := hgι ((y : Plane) - (1, 0)) (by simp [planeDist]; omega)
  have e3 := hgι ((y : Plane) + (0, 1)) (by simp [planeDist]; omega)
  have e4 := hgι ((y : Plane) - (0, 1)) (by simp [planeDist]; omega)
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero,
    Int.cast_add, Int.cast_sub, Int.cast_one, ← add_assoc, ← add_sub_assoc] at e1 e2 e3 e4
  rw [h1, test_torusK_mulVec, hw, planeApply, hι]
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero]
  rw [e0, e1, e2, e3, e4]
  linear_combination -(κ : ℂ) * (v ((y : Plane) + (1, 0)) * s1 + v ((y : Plane) - (1, 0)) * s2 +
    v ((y : Plane) + (0, 1)) * s3 + v ((y : Plane) - (0, 1)) * s4)

/-- The form of the Schur complement is the local form on the plane when the first vector vanishes
on the boundary of the ball. -/
private lemma test_pair {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (h τ : ℝ)
    (V : Site l → ℝ) (x : Site l) {R : ℕ} {ι : cbox R ≃ tball x R}
    (hι : ∀ y : cbox R,
      (ι y : Site l) = (x.1 + ((y : Plane).1 : ZMod l), x.2 + ((y : Plane).2 : ZMod l)))
    {p q : tball x R → ℂ} {u v : Plane → ℂ} (hp : ∀ y : cbox R, p (ι y) = stagger sg y * u y)
    (hq : ∀ y : cbox R, q (ι y) = stagger sg y * v y) (hu : ∀ y, u y ≠ 0 → planeDist y 0 < R) :
    ∑ a, star (p a) * (schurOn (torusK sg lam (h ^ 2)⁻¹ (shiftedEdge lam + h ^ 2 * τ) V)
      (tball x R)).mulVec q a = localPair lam h τ (torusPull x V) u v := by
  have hu0 : ∀ y ∉ cbox R, u y = 0 := fun y hy => by
    by_contra h0
    exact hy (test_mem_cbox.2 (hu y h0).le)
  rw [localPair, tsum_eq_sum (s := cbox R) fun y hy => by rw [hu0 y hy, star_zero, zero_mul],
    ← Finset.sum_coe_sort (cbox R), Finset.mul_sum]
  refine (Equiv.sum_comp ι _).symm.trans (Finset.sum_congr rfl fun y _ => ?_)
  by_cases h0 : u y = 0
  · rw [hp, h0, mul_zero, star_zero, zero_mul, zero_mul, mul_zero]
  · obtain ⟨s1, s2, -⟩ := test_stagger hsg (y : Plane)
    rw [test_schur_row hsg hlam _ _ V x hι hq (hu y h0), hp, star_mul', s1]
    linear_combination (((h ^ 2)⁻¹ : ℝ) : ℂ) * star (u y) *
      (((shiftedEdge lam + h ^ 2 * τ : ℝ) : ℂ) * v y -
        planeApply (invDisorder lam) (torusPull x V) v y) * s2

/-- The commutator with a cutoff that is linear on `m` sites and vanishes on the boundary of the
ball: only bonds inside the ball enter, so that the exterior drops out. -/
private lemma test_commutator {sg lam κ E : ℝ} (hsg : IsEdgeSign sg) (V : Site l → ℝ) (x : Site l)
    {R : ℕ} (hl : 2 * R + 2 ≤ l) {ι : cbox R ≃ tball x R}
    (hι : ∀ y : cbox R,
      (ι y : Site l) = (x.1 + ((y : Plane).1 : ZMod l), x.2 + ((y : Plane).2 : ZMod l)))
    {m : ℝ} (hm : 0 < m) (hκ : 0 ≤ κ) (hκm : κ ≤ m ^ 2) {θ : tball x R → ℝ}
    (hθ : ∀ y : cbox R, θ (ι y) = min 1 (((R : ℝ) - planeDist (y : Plane) 0) / m))
    (a : tball x R) :
    ∑ b, (θ a - θ b) ^ 2 * ‖schurOn (torusK sg lam κ E V) (tball x R) a b‖ ≤ 4 := by
  have hsn : ‖(sg : ℂ)‖ = 1 := by
    rw [Complex.norm_real]
    rcases hsg with rfl | rfl <;> simp
  have hN : ∀ a b : Site l, ‖hopping l a b‖ = (if b = a + (1, 0) then 1 else 0) +
      (if b = a - (1, 0) then 1 else 0) + (if b = a + (0, 1) then 1 else 0) +
        (if b = a - (0, 1) then (1 : ℝ) else 0) := by
    intro a b
    rw [show hopping l a b = (((if b = a + (1, 0) then 1 else 0) +
      (if b = a - (1, 0) then 1 else 0) + (if b = a + (0, 1) then 1 else 0) +
        (if b = a - (0, 1) then (1 : ℝ) else 0) : ℝ) : ℂ) by
          simp only [hopping, Matrix.of_apply]
          push_cast
          simp only [apply_ite (Complex.ofReal), Complex.ofReal_one, Complex.ofReal_zero],
      Complex.norm_real, Real.norm_of_nonneg]
    positivity
  have hterm : ∀ b : tball x R, (θ a - θ b) ^ 2 *
      ‖schurOn (torusK sg lam κ E V) (tball x R) a b‖ ≤ ‖hopping l a b‖ := by
    intro b
    by_cases hab : a = b
    · rw [hab, sub_self, zero_pow two_ne_zero, zero_mul]
      exact norm_nonneg _
    obtain ⟨y, rfl⟩ := ι.surjective a
    obtain ⟨z, rfl⟩ := ι.surjective b
    have hy := test_mem_cbox.1 y.property
    have hz := test_mem_cbox.1 z.property
    have hθR : ∀ y : cbox R, ¬planeDist (y : Plane) 0 < R → θ (ι y) = 0 := by
      intro y h
      have : planeDist (y : Plane) 0 = R := le_antisymm (test_mem_cbox.1 y.property) (not_lt.1 h)
      rw [hθ, this, sub_self, zero_div, min_eq_right zero_le_one]
    have hne : (ι y : Site l) ≠ ι z := fun h => hab (Subtype.ext h)
    by_cases hin : planeDist (y : Plane) 0 < R ∨ planeDist (z : Plane) 0 < R
    · have hK : ‖schurOn (torusK sg lam κ E V) (tball x R) (ι y) (ι z)‖ =
          κ * ‖hopping l (ι y) (ι z)‖ := by
        have h1 : schurOn (torusK sg lam κ E V) (tball x R) (ι y) (ι z) =
            torusK sg lam κ E V (ι y) (ι z) := by
          rcases hin with h | h
          · have h2 := test_inner sg lam κ E V x h
            rw [← hι y] at h2
            exact schurOn_row _ h2 _
          · have h2 := test_inner sg lam κ E V x h
            rw [← hι z] at h2
            have hH := torusK_isHermitian sg lam κ E V
            rw [← (schurOn_isHermitian hH _).apply, schurOn_row _ h2, hH.apply]
        rw [h1, test_torusK_ne _ _ _ _ _ hne, norm_neg, norm_mul, norm_mul, hsn, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hκ]
      rw [hK]
      by_cases h0 : hopping l (ι y : Site l) (ι z) = 0
      · rw [h0, norm_zero, mul_zero, mul_zero]
      have hj : hopping l (ι y : Site l) (ι z) ≠ 0 := h0
      rw [hι y, hι z] at hj
      obtain ⟨j1, j2⟩ := test_joined x hl hy hz hj
      have j1' : (planeDist (y : Plane) 0 : ℝ) ≤ planeDist (z : Plane) 0 + 1 := by
        exact_mod_cast j1
      have j2' : (planeDist (z : Plane) 0 : ℝ) ≤ planeDist (y : Plane) 0 + 1 := by
        exact_mod_cast j2
      have h3 : |θ (ι y) - θ (ι z)| ≤ m⁻¹ := by
        rw [hθ, hθ]
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        rw [sub_self, abs_zero, ← sub_div, abs_div, abs_of_pos hm]
        refine max_le (inv_nonneg.2 hm.le) ?_
        rw [← one_div]
        exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hm.le
      have h4 : (θ (ι y) - θ (ι z)) ^ 2 * κ ≤ 1 := by
        have h5 : (θ (ι y) - θ (ι z)) ^ 2 ≤ m⁻¹ ^ 2 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
        calc (θ (ι y) - θ (ι z)) ^ 2 * κ ≤ m⁻¹ ^ 2 * m ^ 2 :=
              mul_le_mul h5 hκm hκ (sq_nonneg _)
          _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hm.ne', one_pow]
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (norm_nonneg _) h4
    · rw [not_or] at hin
      rw [hθR y hin.1, hθR z hin.2, sub_self, zero_pow two_ne_zero, zero_mul]
      exact norm_nonneg _
  refine (Finset.sum_le_sum fun b _ => hterm b).trans ?_
  rw [Finset.sum_coe_sort (tball x R) fun b => ‖hopping l a b‖]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ => norm_nonneg _).trans ?_
  simp only [hN, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

omit [NeZero l] in
/-- The mass of a vector supported in the square, summed over the ball. -/
private lemma test_mass {R : ℕ} {D : Finset (Site l)} (ι : cbox R ≃ D) {p : D → ℂ} {v : Plane → ℂ}
    (hp : ∀ y : cbox R, ‖p (ι y)‖ = ‖v y‖) (hv : ∀ y ∉ cbox R, v y = 0) :
    ∑ a, ‖p a‖ ^ 2 = mass v := by
  rw [mass, tsum_eq_sum (s := cbox R) fun y hy => by rw [hv y hy, norm_zero, zero_pow two_ne_zero],
    ← Finset.sum_coe_sort (cbox R)]
  exact (Equiv.sum_comp ι _).symm.trans (Finset.sum_congr rfl fun y _ => by rw [hp])

end Torus

/-- The test before (5.5) [pt:res] on a torus, for both signs: the multiplier and the vector live on
the square that covers the ball `D` of radius `R` about `x`, the vector keeps the distance `L + 2`
from its boundary, and nothing is assumed about the potential outside. -/
theorem torus_root_near {C₀ : ℝ} (hC₀ : 1 ≤ C₀) : ∃ C : ℝ, 0 < C ∧ ∀ sg lam s : ℝ, IsEdgeSign sg →
    0 < lam → lam ≤ 1 → 1 ≤ s → lam * Real.sqrt s ≤ 1 → ∀ (l : ℕ) [NeZero l] (x : Site l) (R : ℕ),
    2 * R + 2 ≤ l → ∀ (V : Site l → ℝ) (Y : Plane → ℝ) (f : Plane → ℂ) (τ T η₀ η₁ : ℝ), 1 ≤ T →
    0 ≤ η₀ → 0 ≤ η₁ → (∀ y ∈ cbox R, |Y y| ≤ C₀) → IsUnitVec f →
    (∀ y, f y ≠ 0 → planeDist y 0 + scaleLen lam s + 2 ≤ R) →
    (∀ v : Plane → ℂ, (∀ y ∉ cbox R, v y = 0) → C₀⁻¹ * kinetic (lam * Real.sqrt s) v -
        C₀ * T * mass v ≤ localForm lam (lam * Real.sqrt s) (torusPull x V) (gaugeMul Y v) +
          τ * mass (gaugeMul Y v)) →
    (∀ v : Plane → ℂ, (∀ y ∉ cbox R, v y = 0) → ‖localPair lam (lam * Real.sqrt s) τ
        (torusPull x V) (gaugeMul Y f) (gaugeMul Y v)‖ ≤
      η₀ * Real.sqrt (kinetic (lam * Real.sqrt s) v + mass v) + η₁ * Real.sqrt (mass v)) →
      ∃ i, |(schurOn_isHermitian (torusK_isHermitian sg lam ((lam * Real.sqrt s) ^ 2)⁻¹
          (shiftedEdge lam + (lam * Real.sqrt s) ^ 2 * τ) V) (tball x R)).eigenvalues i| ≤
        C * max (η₀ ^ 2) (max (η₀ * Real.sqrt T) η₁) := by
  set a := max 4 (Real.exp C₀) with ha
  have ha4 : 4 ≤ a := le_max_left _ _
  have hae : Real.exp C₀ ≤ a := le_max_right _ _
  have haC : C₀ ≤ a := by linarith [Real.add_one_le_exp C₀]
  have hC0 : 0 < C₀ := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨C, hC, key⟩ := schur_test (C₀ := a) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro sg lam s hsg hlam _ hs _ l _ x R hl V Y f τ T η₀ η₁ hT h₀ h₁ hY hf hfs hlow hup
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 (by linarith))
  have hL : 1 / (lam * Real.sqrt s) ≤ scaleLen lam s := Nat.le_ceil _
  generalize hhdef : lam * Real.sqrt s = h at *
  generalize scaleLen lam s = L at *
  obtain ⟨ι, hι⟩ := test_equiv x hl
  have hst := fun y : Plane => test_stagger hsg y
  have hsn : ∀ y : Plane, ‖stagger sg y‖ = 1 := by
    intro y
    unfold stagger
    split_ifs <;> simp
  have hm0 : (0 : ℝ) < L + 1 := by positivity
  have hκm : (h ^ 2)⁻¹ ≤ ((L : ℝ) + 1) ^ 2 := by
    rw [← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  -- the lift of a vector on the ball to the plane
  let up : (tball x R → ℂ) → Plane → ℂ := fun v y =>
    if hy : y ∈ cbox R then stagger sg y * v (ι ⟨y, hy⟩) else 0
  have hup0 : ∀ v, ∀ y ∉ cbox R, up v y = 0 := fun v y hy => by simp only [up, hy, dite_false]
  have hup1 : ∀ v (y : cbox R), v (ι y) = stagger sg y * up v y := by
    intro v y
    simp only [up, y.property, dite_true]
    rw [← mul_assoc, (hst y).2.1, one_mul]
  let w : tball x R → ℝ := fun b => Real.exp (Y (ι.symm b))
  let θ : tball x R → ℝ := fun b =>
    min 1 (((R : ℝ) - planeDist ((ι.symm b : cbox R) : Plane) 0) / (L + 1))
  let f' : tball x R → ℂ := fun b => stagger sg (ι.symm b) * f (ι.symm b)
  have hθ : ∀ y : cbox R, θ (ι y) = min 1 (((R : ℝ) - planeDist (y : Plane) 0) / (L + 1)) :=
    fun y => by simp only [θ, Equiv.symm_apply_apply]
  have hf' : ∀ y : cbox R, f' (ι y) = stagger sg y * f y :=
    fun y => by simp only [f', Equiv.symm_apply_apply]
  have hf0 : ∀ y ∉ cbox R, f y = 0 := fun y hy => by
    by_contra h0
    have := hfs y h0
    exact hy (test_mem_cbox.2 (by omega))
  have hwv : ∀ (p : tball x R → ℂ) (u : Plane → ℂ), (∀ y : cbox R, p (ι y) = stagger sg y * u y) →
      ∀ y : cbox R, (w (ι y) : ℂ) * p (ι y) = stagger sg y * gaugeMul Y u y := by
    intro p u hp y
    simp only [w, Equiv.symm_apply_apply, gaugeMul, hp]
    ring
  have hθ0 : ∀ v : tball x R → ℂ, (∀ b, θ b = 0 → v b = 0) → ∀ y, gaugeMul Y (up v) y ≠ 0 →
      planeDist y 0 < R := by
    intro v hv y hy
    have hy1 : up v y ≠ 0 := right_ne_zero_of_mul hy
    have hyc : y ∈ cbox R := by
      by_contra hc
      exact hy1 (hup0 v y hc)
    refine lt_of_le_of_ne (test_mem_cbox.1 hyc) fun he => hy1 ?_
    have h1 : θ (ι ⟨y, hyc⟩) = 0 := by
      rw [hθ, he, sub_self, zero_div, min_eq_right zero_le_one]
    simp only [up, hyc, dite_true]
    rw [hv _ h1, mul_zero]
  have hmass : ∀ v, ∑ b, ‖v b‖ ^ 2 = mass (up v) := fun v =>
    test_mass ι (fun y => by rw [hup1 v y, norm_mul, hsn, one_mul]) (hup0 v)
  have hmn : ∀ v : Plane → ℂ, 0 ≤ mass v := fun v => tsum_nonneg fun _ => by positivity
  have hkn : ∀ v : Plane → ℂ, 0 ≤ kinetic h v := fun v =>
    mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  refine key _ (fun v => kinetic h (up v)) w θ f' T η₀ η₁ hT h₀ h₁ (fun v => hkn _) ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · intro b
    have hb := abs_le.1 (hY _ (ι.symm b).property)
    refine ⟨?_, (Real.exp_le_exp.2 hb.2).trans hae⟩
    refine (inv_anti₀ (Real.exp_pos _) hae).trans ?_
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.2 hb.1
  · intro b
    refine ⟨le_min zero_le_one (div_nonneg (sub_nonneg.2 ?_) hm0.le), min_le_left _ _⟩
    exact_mod_cast test_mem_cbox.1 (ι.symm b).property
  · rw [test_mass ι (v := f) (fun y => by rw [hf', norm_mul, hsn, one_mul]) hf0]
    exact hf.2
  · intro b hb
    obtain ⟨y, rfl⟩ := ι.surjective b
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    obtain ⟨z, rfl⟩ := ι.surjective c
    have hz1 : f z ≠ 0 := fun h0 => hc (by simp only [hf', h0, mul_zero])
    have hzR := hfs z hz1
    have hS : schurOn (torusK sg lam (h ^ 2)⁻¹ (shiftedEdge lam + h ^ 2 * τ) V) (tball x R)
        (ι y) (ι z) ≠ 0 := left_ne_zero_of_mul hc
    have hin := test_inner sg lam (h ^ 2)⁻¹ (shiftedEdge lam + h ^ 2 * τ) V x
      (y := z) (R := R) (by omega)
    rw [← hι z] at hin
    have hH := torusK_isHermitian sg lam (h ^ 2)⁻¹ (shiftedEdge lam + h ^ 2 * τ) V
    rw [← (schurOn_isHermitian hH _).apply, schurOn_row _ hin, hH.apply] at hS
    have hd : planeDist (y : Plane) 0 ≤ planeDist (z : Plane) 0 + 1 := by
      by_cases hyz : (ι y : Site l) = ι z
      · rw [ι.injective (Subtype.ext hyz)]
        omega
      · rw [test_torusK_ne _ _ _ _ _ hyz] at hS
        have hj := right_ne_zero_of_mul (neg_ne_zero.1 hS)
        rw [hι y, hι z] at hj
        exact (test_joined x hl (test_mem_cbox.1 y.property) (test_mem_cbox.1 z.property) hj).1
    rw [hθ, min_eq_left]
    rw [one_le_div hm0]
    have : planeDist (y : Plane) 0 + L + 1 ≤ R := by omega
    have : (planeDist (y : Plane) 0 : ℝ) + L + 1 ≤ R := by exact_mod_cast this
    linarith
  · exact fun b => (test_commutator hsg V x hl hι hm0 (by positivity) hκm hθ b).trans ha4
  · intro v hv
    have hs0 : ∀ y ∉ cbox R, gaugeMul Y (up v) y = 0 := fun y hy => by
      rw [gaugeMul, hup0 v y hy, mul_zero]
    rw [test_pair hsg hlam h τ V x hι (hwv v _ (hup1 v)) (hwv v _ (hup1 v)) (hθ0 v hv),
      localPair_self hh.ne' τ _ hs0, Complex.ofReal_re, hmass]
    refine le_trans ?_ (hlow (up v) (hup0 v))
    refine sub_le_sub (mul_le_mul_of_nonneg_right (inv_anti₀ hC0 haC) (hkn _)) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haC (by linarith)) (hmn _)
  · intro v hv
    have hfR : ∀ y, gaugeMul Y f y ≠ 0 → planeDist y 0 < R := fun y hy => by
      have := hfs y (right_ne_zero_of_mul hy)
      omega
    rw [test_pair hsg hlam h τ V x hι (hwv f' f hf') (hwv v _ (hup1 v)) hfR, hmass]
    exact hup (up v) (hup0 v)

end AndersonEdge
