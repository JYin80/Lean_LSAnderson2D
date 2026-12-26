module

public import AndersonEdge.Cuts.Commutator
public import AndersonEdge.Decay.Crossing
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The part of a cut eigenvector perpendicular to the eigenvector

The algebra of the plateau estimate in §69.6 [ss:limit:6] for one self-adjoint matrix: the norm of
the part `z` of `χ f` perpendicular to `f`, the inverse on `f^⊥`, and the identity
`‖z‖² = ⟨g, [K, χ] f⟩`.
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge

variable {n : Type*} [Fintype n]

/-- The square of the norm on all sites is the sum of the squares. -/
private theorem perp_vecOn_sq (w : n → ℂ) : vecOn w Finset.univ ^ 2 = ∑ x, ‖w x‖ ^ 2 := by
  rw [vecOn, Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)]

/-- The part `z = χ f - ⟨f, χ f⟩ f` of `χ f` perpendicular to the unit vector `f`, §69.6
[ss:limit:6]. -/
def perpCut (χ : n → ℝ) (f : n → ℂ) (x : n) : ℂ :=
  ((χ x - ∑ y, χ y * ‖f y‖ ^ 2 : ℝ) : ℂ) * f x

/-- "The component `z` of `χ f` perpendicular to `f` has norm at least `1/3`, by the variance
formula for `χ` under the mass of `f`", §69.6 [ss:limit:6]: the norm is at least `m` when `f` has
mass at least `m` where `χ = 1` and where `χ = 0`, and at most `1/2`. -/
theorem perpCut_spec {χ : n → ℝ} {f : n → ℂ} (hf : ∑ x, ‖f x‖ ^ 2 = 1)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {m : ℝ} (hm : 0 ≤ m) (h1 : m ≤ ∑ x with χ x = 1, ‖f x‖ ^ 2)
    (h0 : m ≤ ∑ x with χ x = 0, ‖f x‖ ^ 2) :
    ∑ x, star (f x) * perpCut χ f x = 0 ∧ m ≤ vecOn (perpCut χ f) Finset.univ ∧
      vecOn (perpCut χ f) Finset.univ ≤ 1 / 2 := by
  set μ := ∑ y, χ y * ‖f y‖ ^ 2 with hμ
  have hz : ∀ x, perpCut χ f x = ((χ x - μ : ℝ) : ℂ) * f x := fun x => by
    simp only [perpCut, ← hμ]
  have hsq : vecOn (perpCut χ f) Finset.univ ^ 2 = ∑ x, (χ x - μ) ^ 2 * ‖f x‖ ^ 2 := by
    rw [perp_vecOn_sq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hvar : ∑ x, (χ x - μ) ^ 2 * ‖f x‖ ^ 2 = (∑ x, χ x ^ 2 * ‖f x‖ ^ 2) - μ ^ 2 := by
    have e : ∀ x, (χ x - μ) ^ 2 * ‖f x‖ ^ 2 =
        χ x ^ 2 * ‖f x‖ ^ 2 - 2 * μ * (χ x * ‖f x‖ ^ 2) + μ ^ 2 * ‖f x‖ ^ 2 := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hf, ← hμ]
    ring
  have hd : Disjoint (Finset.univ.filter fun x => χ x = 1)
      (Finset.univ.filter fun x => χ x = 0) := by
    rw [Finset.disjoint_filter]
    intro x _ a b
    rw [a] at b
    exact one_ne_zero b
  have hsum : ∀ p : n → ℝ, (∀ x, 0 ≤ p x) →
      (∑ x with χ x = 1, p x) + ∑ x with χ x = 0, p x ≤ ∑ x, p x := fun p hp => by
    rw [← Finset.sum_disjUnion hd]
    exact Finset.sum_le_univ_sum_of_nonneg hp
  have hm2 : 2 * m ≤ 1 := by
    have := hsum (fun x => ‖f x‖ ^ 2) fun x => sq_nonneg _
    rw [hf] at this
    linarith
  have hlow : m * (1 - μ) ^ 2 + m * μ ^ 2 ≤ ∑ x, (χ x - μ) ^ 2 * ‖f x‖ ^ 2 := by
    have := hsum (fun x => (χ x - μ) ^ 2 * ‖f x‖ ^ 2) fun x => by positivity
    have a1 : ∑ x with χ x = 1, (χ x - μ) ^ 2 * ‖f x‖ ^ 2 =
        (1 - μ) ^ 2 * ∑ x with χ x = 1, ‖f x‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
    have a0 : ∑ x with χ x = 0, (χ x - μ) ^ 2 * ‖f x‖ ^ 2 =
        μ ^ 2 * ∑ x with χ x = 0, ‖f x‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx => by
        rw [(Finset.mem_filter.1 hx).2, zero_sub, neg_sq]
    rw [a1, a0] at this
    have b1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - μ))
    have b0 := mul_le_mul_of_nonneg_left h0 (sq_nonneg μ)
    linarith
  have hup : ∑ x, χ x ^ 2 * ‖f x‖ ^ 2 ≤ μ := by
    refine Finset.sum_le_sum fun x _ => ?_
    have := hχ x
    gcongr
    nlinarith
  have hv : 0 ≤ vecOn (perpCut χ f) Finset.univ := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ x, star (f x) * perpCut χ f x = (((χ x - μ) * ‖f x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [hz, mul_left_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun x _ => e x, ← Complex.ofReal_sum]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hf, ← hμ]
    simp
  · nlinarith [sq_nonneg (1 - 2 * μ)]
  · nlinarith [sq_nonneg (1 - 2 * μ)]

/-! ### Coordinates in an eigenbasis -/

section
variable [DecidableEq n] {K : Matrix n n ℂ}

/-- The coordinate of a vector in the eigenbasis. -/
def perp_coord (hK : K.IsHermitian) (w : n → ℂ) (i : n) : ℂ :=
  hK.eigenvectorBasis.repr (WithLp.toLp 2 w) i

private theorem perp_coord_eq (hK : K.IsHermitian) (w : n → ℂ) (i : n) :
    perp_coord hK w i = w ⬝ᵥ star (⇑(hK.eigenvectorBasis i)) := by
  rw [perp_coord, OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]

private theorem perp_coord_mulVec (hK : K.IsHermitian) (w : n → ℂ) (i : n) :
    perp_coord hK (K *ᵥ w) i = (hK.eigenvalues i : ℂ) * perp_coord hK w i := by
  have h := hK.mulVec_eigenvectorBasis i
  rw [perp_coord_eq, perp_coord_eq]
  have h2 : star (⇑(hK.eigenvectorBasis i)) ᵥ* K =
      (hK.eigenvalues i : ℂ) • star (⇑(hK.eigenvectorBasis i)) := by
    have := congrArg star h
    rw [star_mulVec, hK.eq] at this
    rw [this]
    funext x
    simp
  rw [dotProduct_comm, dotProduct_mulVec, h2, smul_dotProduct, dotProduct_comm, smul_eq_mul]

private theorem perp_coord_sub (hK : K.IsHermitian) (v w : n → ℂ) (i : n) :
    perp_coord hK (v - w) i = perp_coord hK v i - perp_coord hK w i := by
  simp [perp_coord_eq, sub_dotProduct]

private theorem perp_coord_smul (hK : K.IsHermitian) (c : ℂ) (w : n → ℂ) (i : n) :
    perp_coord hK (c • w) i = c * perp_coord hK w i := by
  simp [perp_coord_eq, smul_dotProduct]

private theorem perp_coord_shift (hK : K.IsHermitian) (a : ℝ) (w : n → ℂ) (i : n) :
    perp_coord hK (K *ᵥ w - (a : ℂ) • w) i =
      ((hK.eigenvalues i - a : ℝ) : ℂ) * perp_coord hK w i := by
  rw [perp_coord_sub, perp_coord_mulVec, perp_coord_smul, ← sub_mul, ← Complex.ofReal_sub]

private theorem perp_coord_norm (hK : K.IsHermitian) (w : n → ℂ) :
    vecOn w Finset.univ ^ 2 = ∑ i, ‖perp_coord hK w i‖ ^ 2 := by
  have h : ‖hK.eigenvectorBasis.repr (WithLp.toLp 2 w)‖ ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  rw [perp_vecOn_sq]
  simp only [perp_coord]
  exact h.symm

private theorem perp_coord_inner (hK : K.IsHermitian) (v w : n → ℂ) :
    ∑ x, star (v x) * w x = ∑ i, star (perp_coord hK v i) * perp_coord hK w i := by
  have h := hK.eigenvectorBasis.repr.inner_map_map (WithLp.toLp 2 v) (WithLp.toLp 2 w)
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at h
  simp only [dotProduct, Pi.star_apply] at h
  have h1 : ∑ x, star (v x) * w x = ∑ x, w x * star (v x) :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [h1, ← h]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

private theorem perp_coord_ext (hK : K.IsHermitian) {v w : n → ℂ}
    (h : ∀ i, perp_coord hK v i = perp_coord hK w i) : v = w := by
  have : hK.eigenvectorBasis.repr (WithLp.toLp 2 v) = hK.eigenvectorBasis.repr (WithLp.toLp 2 w) :=
    PiLp.ext h
  exact congrArg WithLp.ofLp (hK.eigenvectorBasis.repr.injective this)

private theorem perp_coord_exists (hK : K.IsHermitian) (c : n → ℂ) :
    ∃ w : n → ℂ, ∀ i, perp_coord hK w i = c i :=
  ⟨WithLp.ofLp (hK.eigenvectorBasis.repr.symm (WithLp.toLp 2 c)), fun i => by
    simp [perp_coord]⟩

end

/-! ### The inverse and the pairing -/

/-- "`g = (K - a)⁻¹ z` on `f^⊥`, of polynomial norm by the gap", §69.6 [ss:limit:6]. The gap is the
hypothesis that at most one eigenvalue, with multiplicity, is at distance less than `γ` from `a`. -/
theorem perp_inverse [DecidableEq n] {K : Matrix n n ℂ} (hK : K.IsHermitian) {a γ : ℝ} (hγ : 0 < γ)
    {f : n → ℂ} (hf : ∑ x, ‖f x‖ ^ 2 = 1) (hKf : K *ᵥ f = (a : ℂ) • f)
    (hs : ∀ i j, |hK.eigenvalues i - a| < γ → |hK.eigenvalues j - a| < γ → i = j) {z : n → ℂ}
    (hz : ∑ x, star (f x) * z x = 0) :
    ∃ g : n → ℂ, K *ᵥ g - (a : ℂ) • g = z ∧ vecOn g Finset.univ ≤ vecOn z Finset.univ / γ := by
  have heig : ∀ i, perp_coord hK f i ≠ 0 → hK.eigenvalues i = a := fun i hi => by
    have := perp_coord_mulVec hK f i
    rw [hKf, perp_coord_smul] at this
    exact_mod_cast (mul_right_cancel₀ hi this).symm
  have hzero : ∀ i, hK.eigenvalues i = a → |hK.eigenvalues i - a| < γ := fun i hi => by
    rwa [hi, sub_self, abs_zero]
  obtain ⟨i₁, hi₁⟩ : ∃ i, perp_coord hK f i ≠ 0 := by
    by_contra hc
    push Not at hc
    have := perp_coord_norm hK f
    rw [perp_vecOn_sq, hf] at this
    simp [hc] at this
  have near : ∀ i, |hK.eigenvalues i - a| < γ → i = i₁ := fun i hi =>
    hs i i₁ hi (hzero i₁ (heig i₁ hi₁))
  have hz1 : perp_coord hK z i₁ = 0 := by
    rw [perp_coord_inner hK, Finset.sum_eq_single i₁] at hz
    · exact (mul_eq_zero.1 hz).resolve_left (star_ne_zero.2 hi₁)
    · intro j _ hj
      have : perp_coord hK f j = 0 := by_contra fun h => hj (near j (hzero j (heig j h)))
      rw [this, star_zero, zero_mul]
    · simp
  obtain ⟨g, hg⟩ :=
    perp_coord_exists hK fun i => perp_coord hK z i / ((hK.eigenvalues i - a : ℝ) : ℂ)
  refine ⟨g, perp_coord_ext hK fun i => ?_, ?_⟩
  · rw [perp_coord_shift, hg]
    by_cases h : hK.eigenvalues i - a = 0
    · rw [near i (hzero i (sub_eq_zero.1 h)), hz1, zero_div, mul_zero]
    · rw [mul_div_cancel₀]
      exact_mod_cast h
  · have hz0 : 0 ≤ vecOn z Finset.univ := Real.sqrt_nonneg _
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [perp_coord_norm hK g, div_pow, perp_coord_norm hK z, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hg, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs]
    by_cases h : |hK.eigenvalues i - a| < γ
    · rw [near i h, hz1]
      simp
    · have := not_lt.1 h
      gcongr

/-- The identity `‖z‖² = ⟨g, [K, χ] f⟩` of §69.6 [ss:limit:6], for `(K - a) g = z` and
`K f = a f`. -/
theorem perp_pairing {K : Matrix n n ℂ} (hK : K.IsHermitian) {a : ℝ} {χ : n → ℝ} {f g : n → ℂ}
    (hKf : K *ᵥ f = (a : ℂ) • f) (hg : K *ᵥ g - (a : ℂ) • g = perpCut χ f) :
    vecOn (perpCut χ f) Finset.univ ^ 2 = ‖∑ x, star (g x) * (cutComm K χ *ᵥ f) x‖ := by
  classical
  set z := perpCut χ f with hzdef
  set μ := ∑ y, χ y * ‖f y‖ ^ 2 with hμ
  have e1 : cutComm K χ *ᵥ f = K *ᵥ z - (a : ℂ) • z := by
    have hzz : z = (fun x => (χ x : ℂ) * f x) - (μ : ℂ) • f := by
      funext x
      simp only [hzdef, perpCut, ← hμ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    have h1 : cutComm K χ *ᵥ f = K *ᵥ (fun x => (χ x : ℂ) * f x) -
        fun x => (χ x : ℂ) * (K *ᵥ f) x := by
      funext x
      simp only [mulVec, dotProduct, cutComm, of_apply, Pi.sub_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      push_cast
      ring
    rw [h1, hKf, hzz, mulVec_sub, mulVec_smul, hKf]
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : ∑ x, star (g x) * (K *ᵥ z - (a : ℂ) • z) x = ∑ x, star (z x) * z x := by
    rw [perp_coord_inner hK g, perp_coord_inner hK z]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : perp_coord hK z i = ((hK.eigenvalues i - a : ℝ) : ℂ) * perp_coord hK g i := by
      rw [← hg, perp_coord_shift]
    rw [perp_coord_shift, this, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    ring
  have e3 : ∀ x, star (z x) * z x = ((‖z x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [e1, e2, perp_vecOn_sq, Finset.sum_congr rfl fun x _ => e3 x, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _)]

end AndersonEdge
