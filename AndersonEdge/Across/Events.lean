module

public import AndersonEdge.Across.Form

/-!
# The two events on the fine square

(68.2) [disp:lower:1] and (68.3) [disp:lower:2] as conditions on the field of one torus, and the
good event `𝒢` of §68.4 [ss:lower:4]. The conditions are closed, and the second one is covariant
under translations.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- (68.2) [disp:lower:1]: the norm of `(K - iζ)⁻¹` from the torus to every ball of scaled radius at
most `25` is at most `B`, written for the vectors `w = (K - iζ)⁻¹ h`. -/
def SquareBound (lam v ζ B : ℝ) (V : Site l → ℝ) : Prop :=
  ∀ (z : Site l) (r : ℕ), lam * r ≤ 25 → ∀ w : Site l → ℂ, ∑ x ∈ tball z r, ‖w x‖ ^ 2 ≤
    B ^ 2 * ∑ x, ‖(scaledK 1 lam v V *ᵥ w) x - (ζ * Complex.I) * w x‖ ^ 2

/-- (68.3) [disp:lower:2]: a unit vector `f` with `‖K f‖ ≤ ε₁` and mass at most `ε₂²` at scaled
distance at least `n` from `z`. -/
def NearNull (lam v ε₁ ε₂ n : ℝ) (V : Site l → ℝ) (z : Site l) : Prop :=
  ∃ f : Site l → ℂ, ∑ x, ‖f x‖ ^ 2 = 1 ∧ ∑ x, ‖(scaledK 1 lam v V *ᵥ f) x‖ ^ 2 ≤ ε₁ ^ 2 ∧
    ∑ x with n ≤ lam * torusDist x z, ‖f x‖ ^ 2 ≤ ε₂ ^ 2

/-- The local weight event of §68.2 [ss:lower:2] with the bound `W` on the balls of scaled radius
`20`. -/
def WeightGood (lam v W : ℝ) (V : Site l → ℝ) : Prop :=
  ∀ z, FormGE (scaledK 1 lam v V) W (tball z ⌊20 / lam⌋₊)

/-- The good event `𝒢` of §68.4 [ss:lower:4]: (68.2) [disp:lower:1] at `ζ = e^{-T}` with the right
side `e^{.53T}`, and the weights at most `e^{.01T}`. -/
def FineGood (lam v T : ℝ) (V : Site l → ℝ) : Prop :=
  SquareBound lam v (Real.exp (-T)) (Real.exp (0.53 * T)) V ∧
    WeightGood lam v (Real.exp (0.01 * T)) V

/-- `‖(K − iζ)w‖ ≥ ζ‖w‖` for a self-adjoint matrix, used in (68.2) [disp:lower:1]. -/
private theorem events_resolvent_le {K : Matrix (Site l) (Site l) ℂ} (hK : K.IsHermitian) {ζ : ℝ}
    (w : Site l → ℂ) : ζ ^ 2 * ∑ x, ‖w x‖ ^ 2 ≤
      ∑ x, ‖(K *ᵥ w) x - (ζ * Complex.I) * w x‖ ^ 2 := by
  have h3 : (star w ⬝ᵥ K *ᵥ w).im = 0 := by simpa using hK.im_star_dotProduct_mulVec_self w
  have e : ∀ x, ‖(K *ᵥ w) x - (ζ * Complex.I) * w x‖ ^ 2 =
      ‖(K *ᵥ w) x‖ ^ 2 + ζ ^ 2 * ‖w x‖ ^ 2 + 2 * ζ * (star (w x) * (K *ᵥ w) x).im * (-1) := by
    intro x
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have h4 : ∑ x, (star (w x) * (K *ᵥ w) x).im = 0 := by
    rw [← h3, dotProduct, Complex.im_sum]; rfl
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, h4]
  have : 0 ≤ ∑ x, ‖(K *ᵥ w) x‖ ^ 2 := by positivity
  linarith

/-- The norm of the rows in `X` is at most `c` when the sums of squares are bounded by `c²`. -/
private theorem events_opOn_le {n k : Type*} [Fintype k] [DecidableEq k] (G : Matrix n k ℂ)
    (X : Finset n) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : k → ℂ, ∑ x ∈ X, ‖(G *ᵥ v) x‖ ^ 2 ≤ c ^ 2 * ∑ y, ‖v y‖ ^ 2) :
    opOn G X Finset.univ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun w => ?_
  have hv : ∀ y : (Finset.univ : Finset k),
      Function.extend Subtype.val w.ofLp 0 (y : k) = w.ofLp y := fun y =>
    Subtype.val_injective.extend_apply _ _ _
  have h' := h (Function.extend Subtype.val w.ofLp 0)
  have e1 : ∀ x, (G *ᵥ Function.extend Subtype.val w.ofLp 0) x =
      ∑ y : (Finset.univ : Finset k), G x y * w.ofLp y := by
    intro x
    change ∑ y, G x y * Function.extend Subtype.val w.ofLp 0 y = _
    rw [← Finset.sum_coe_sort Finset.univ]
    exact Finset.sum_congr rfl fun y _ => by rw [hv]
  have e2 : ∑ y, ‖Function.extend Subtype.val w.ofLp 0 y‖ ^ 2 =
      ∑ y : (Finset.univ : Finset k), ‖w.ofLp y‖ ^ 2 := by
    rw [← Finset.sum_coe_sort Finset.univ]
    exact Finset.sum_congr rfl fun y _ => by rw [hv]
  simp only [e1, e2] at h'
  rw [← Finset.sum_coe_sort X] at h'
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h'

/-- The norm of the rows in `X` bounds the sums of squares. -/
private theorem events_sum_le_opOn {n k : Type*} [Fintype k] [DecidableEq k] (G : Matrix n k ℂ)
    (X : Finset n) (v : k → ℂ) :
    ∑ x ∈ X, ‖(G *ᵥ v) x‖ ^ 2 ≤ opOn G X Finset.univ ^ 2 * ∑ y, ‖v y‖ ^ 2 := by
  have h := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (G.submatrix (fun x : X => (x : n)) fun y : (Finset.univ : Finset k) => (y : k)))).le_opNorm
      (WithLp.toLp 2 fun y : (Finset.univ : Finset k) => v y)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  have e1 : ∀ x, (G *ᵥ v) x = ∑ y : (Finset.univ : Finset k), G x y * v y := fun x =>
    (Finset.sum_coe_sort Finset.univ fun y => G x y * v y).symm
  have e2 : ∑ y, ‖v y‖ ^ 2 = ∑ y : (Finset.univ : Finset k), ‖v y‖ ^ 2 :=
    (Finset.sum_coe_sort Finset.univ fun y => ‖v y‖ ^ 2).symm
  simp only [e1, e2]
  rw [← Finset.sum_coe_sort X]
  exact h2

/-- (68.2) [disp:lower:1] as printed: for `ζ > 0` the matrix `K - iζ` is invertible, and the
condition is the bound of the operator norm of the restricted inverse. -/
theorem squareBound_iff {lam v ζ B : ℝ} (hζ : 0 < ζ) (hB : 0 ≤ B) (V : Site l → ℝ) :
    IsUnit (scaledK 1 lam v V - (ζ * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ)).det ∧
      (SquareBound lam v ζ B V ↔ ∀ (z : Site l) (r : ℕ), lam * r ≤ 25 →
        opOn (scaledK 1 lam v V - (ζ * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹
          (tball z r) Finset.univ ≤ B) := by
  set A := scaledK 1 lam v V - (ζ * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) with hAdef
  have hA : ∀ (w : Site l → ℂ) (x : Site l),
      (A *ᵥ w) x = (scaledK 1 lam v V *ᵥ w) x - (ζ * Complex.I) * w x := fun w x => by
    rw [hAdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := events_resolvent_le (torusK_isHermitian 1 lam (invDisorder lam)
      (shiftedEdge lam - lam ^ 2 * v) V) (ζ := ζ) w
    have h2 : ∀ x, (scaledK 1 lam v V *ᵥ w) x - (ζ * Complex.I) * w x = 0 := fun x => by
      rw [← hA, hAw, Pi.zero_apply]
    simp only [scaledK] at h2
    simp only [h2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at h1
    have h3 : ∑ x, ‖w x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 (pow_pos hζ 2)
    refine hw (funext fun x => ?_)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg ‖w x‖).1
      (le_antisymm h3 (by positivity)) x (Finset.mem_univ x)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  refine ⟨hu, ⟨fun h z r hr => ?_, fun h z r hr w => ?_⟩⟩
  · refine events_opOn_le _ _ hB fun g => ?_
    have h1 := h z r hr (A⁻¹ *ᵥ g)
    have h2 : A *ᵥ (A⁻¹ *ᵥ g) = g := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    simp only [← hA, h2] at h1
    exact h1
  · have h1 := events_sum_le_opOn A⁻¹ (tball z r) (A *ᵥ w)
    have h2 : A⁻¹ *ᵥ (A *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    rw [h2] at h1
    simp only [← hA]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_left₀ (by unfold opOn; positivity) (h z r hr) 2

/-- The condition (68.2) [disp:lower:1] is monotone in the bound. -/
theorem SquareBound.mono {lam v ζ B B' : ℝ} {V : Site l → ℝ} (h : SquareBound lam v ζ B V)
    (h0 : 0 ≤ B) (hB : B ≤ B') : SquareBound lam v ζ B' V := fun z r hr w =>
  (h z r hr w).trans (by gcongr)

/-- The matrix `K` of (68.2) [disp:lower:1] is continuous in the field. -/
private theorem events_continuous_K (lam v : ℝ) :
    Continuous fun V : Site l → ℝ => scaledK 1 lam v V := by
  have hD : Continuous fun V : Site l → ℝ =>
      diagonal fun x : Site l => ((lam * V x : ℝ) : ℂ) :=
    Continuous.matrix_diagonal (continuous_pi fun x =>
      Complex.continuous_ofReal.comp ((continuous_apply x).const_mul _))
  exact (continuous_const.sub (continuous_const.add hD)).const_smul (invDisorder lam : ℂ)

/-- The entries of `K w` are continuous in the field. -/
private theorem events_continuous_row (lam v : ℝ) (w : Site l → ℂ) (x : Site l) :
    Continuous fun V : Site l → ℝ => (scaledK 1 lam v V *ᵥ w) x :=
  (continuous_apply x).comp ((events_continuous_K lam v).matrix_mulVec continuous_const)

/-- The condition (68.2) [disp:lower:1] is closed in the field. -/
theorem squareBound_isClosed (lam v ζ B : ℝ) :
    IsClosed {V : Site l → ℝ | SquareBound lam v ζ B V} := by
  have hs : {V : Site l → ℝ | SquareBound lam v ζ B V} =
      ⋂ (z : Site l) (r : ℕ) (_ : lam * r ≤ 25) (w : Site l → ℂ), {V : Site l → ℝ |
        ∑ x ∈ tball z r, ‖w x‖ ^ 2 ≤
          B ^ 2 * ∑ x, ‖(scaledK 1 lam v V *ᵥ w) x - (ζ * Complex.I) * w x‖ ^ 2} := by
    ext V
    simp only [SquareBound, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hs]
  refine isClosed_iInter fun z => isClosed_iInter fun r => isClosed_iInter fun _ =>
    isClosed_iInter fun w => isClosed_le continuous_const ?_
  exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
    ((events_continuous_row lam v w x).sub continuous_const).norm.pow 2)

/-- The condition (68.3) [disp:lower:2] is closed in the field, since the unit vectors form a
compact set. -/
theorem nearNull_isClosed (lam v ε₁ ε₂ n : ℝ) (z : Site l) :
    IsClosed {V : Site l → ℝ | NearNull lam v ε₁ ε₂ n V z} := by
  set U : Set (Site l → ℂ) := {f | ∑ x, ‖f x‖ ^ 2 = 1} with hU
  have hUc : IsCompact U := by
    refine (isCompact_univ_pi fun _ : Site l => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (isClosed_eq (continuous_finsetSum _ fun x _ => (continuous_apply x).norm.pow 2)
        continuous_const) fun f hf x _ => ?_
    have h1 : ‖f x‖ ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun y _ => sq_nonneg ‖f y‖) (Finset.mem_univ x)).trans_eq hf
    rw [mem_closedBall_zero_iff]
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc
  have hrow : ∀ x : Site l, Continuous fun p : (Site l → ℝ) × U =>
      (scaledK 1 lam v p.1 *ᵥ (p.2 : Site l → ℂ)) x := fun x =>
    (continuous_apply x).comp (((events_continuous_K lam v).comp continuous_fst).matrix_mulVec
      (continuous_subtypeVal.comp continuous_snd))
  have hf : ∀ x : Site l, Continuous fun p : (Site l → ℝ) × U => ‖(p.2 : Site l → ℂ) x‖ ^ 2 :=
    fun x => ((continuous_apply x).comp (continuous_subtypeVal.comp continuous_snd)).norm.pow 2
  set S : Set ((Site l → ℝ) × U) :=
    {p | ∑ x, ‖(scaledK 1 lam v p.1 *ᵥ (p.2 : Site l → ℂ)) x‖ ^ 2 ≤ ε₁ ^ 2} ∩
      {p | ∑ x with n ≤ lam * torusDist x z, ‖(p.2 : Site l → ℂ) x‖ ^ 2 ≤ ε₂ ^ 2} with hSdef
  have hS : IsClosed S :=
    (isClosed_le (continuous_finsetSum _ fun x _ => (hrow x).norm.pow 2) continuous_const).inter
      (isClosed_le (continuous_finsetSum _ fun x _ => hf x) continuous_const)
  have himg : {V : Site l → ℝ | NearNull lam v ε₁ ε₂ n V z} = Prod.fst '' S := by
    ext V
    constructor
    · rintro ⟨f, h1, h2, h3⟩
      exact ⟨(V, ⟨f, h1⟩), ⟨h2, h3⟩, rfl⟩
    · rintro ⟨⟨V', f⟩, ⟨h2, h3⟩, rfl⟩
      exact ⟨f, f.property, h2, h3⟩
  rw [himg]
  exact isClosedMap_fst_of_compactSpace S hS

/-- A witness of (68.3) [disp:lower:2] at `y + z` gives one at `y` for the field translated
by `z`. -/
private theorem events_translate {lam v ε₁ ε₂ n : ℝ} {V : Site l → ℝ} (z y : Site l)
    (h : NearNull lam v ε₁ ε₂ n V (y + z)) :
    NearNull lam v ε₁ ε₂ n (fun x => V (x + z)) y := by
  obtain ⟨f, hf, hK, ht⟩ := h
  have hdist : ∀ x : Site l, torusDist (x + z) (y + z) = torusDist x y := fun x => by
    simp only [torusDist, cyclicDist, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
  have hstep : ∀ a b s : Site l, (b + z = a + z + s ↔ b = a + s) ∧
      (b + z = a + z - s ↔ b = a - s) := fun a b s => by
    rw [add_right_comm, add_sub_right_comm]
    exact ⟨add_left_inj _, add_left_inj _⟩
  have hentry : ∀ a b : Site l, scaledK 1 lam v (fun x => V (x + z)) a b =
      scaledK 1 lam v V (a + z) (b + z) := fun a b => by
    have h1 : hopping l (a + z) (b + z) = hopping l a b := by
      simp only [hopping, of_apply, (hstep a b _).1, (hstep a b _).2]
    have h2 : (1 : Matrix (Site l) (Site l) ℂ) (a + z) (b + z) =
        (1 : Matrix (Site l) (Site l) ℂ) a b := by
      simp only [Matrix.one_apply, add_left_inj]
    have h3 : (diagonal fun x : Site l => ((lam * V (x + z) : ℝ) : ℂ)) a b =
        (diagonal fun x : Site l => ((lam * V x : ℝ) : ℂ)) (a + z) (b + z) := by
      simp only [diagonal_apply, add_left_inj]
    simp only [scaledK, torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      h1, h2, h3]
  have hrow : ∀ a : Site l, (scaledK 1 lam v (fun x => V (x + z)) *ᵥ fun x => f (x + z)) a =
      (scaledK 1 lam v V *ᵥ f) (a + z) := fun a => by
    simp only [Matrix.mulVec, dotProduct, hentry]
    exact Equiv.sum_comp (Equiv.addRight z) fun b => scaledK 1 lam v V (a + z) b * f b
  refine ⟨fun x => f (x + z), ?_, ?_, ?_⟩
  · exact (Equiv.sum_comp (Equiv.addRight z) fun x => ‖f x‖ ^ 2).trans hf
  · simp only [hrow]
    exact (Equiv.sum_comp (Equiv.addRight z) fun x =>
      ‖(scaledK 1 lam v V *ᵥ f) x‖ ^ 2).trans_le hK
  · rw [Finset.sum_filter] at ht ⊢
    refine le_of_eq_of_le ?_ ht
    rw [← Equiv.sum_comp (Equiv.addRight z) fun x : Site l =>
      if n ≤ lam * torusDist x (y + z) then ‖f x‖ ^ 2 else 0]
    simp only [Equiv.coe_addRight, hdist]

/-- The condition (68.3) [disp:lower:2] at the centre `z` is the one at `0` for the translated
field. -/
theorem nearNull_shift (lam v ε₁ ε₂ n : ℝ) (V : Site l → ℝ) (z : Site l) :
    NearNull lam v ε₁ ε₂ n V z ↔ NearNull lam v ε₁ ε₂ n (fun x => V (x + z)) 0 := by
  constructor
  · intro h
    exact events_translate z 0 (by rwa [zero_add])
  · intro h
    have h1 := events_translate (V := fun x => V (x + z)) (-z) z
      (by rwa [add_neg_cancel])
    simpa only [neg_add_cancel_right] using h1

/-- The condition (68.3) [disp:lower:2] is monotone in the two errors and in the radius. -/
theorem NearNull.mono {lam v ε₁ ε₂ n ε₁' ε₂' n' : ℝ} {V : Site l → ℝ} {z : Site l}
    (h : NearNull lam v ε₁ ε₂ n V z) (h0 : 0 ≤ ε₁) (h0' : 0 ≤ ε₂) (h1 : ε₁ ≤ ε₁')
    (h2 : ε₂ ≤ ε₂') (hn : n ≤ n') : NearNull lam v ε₁' ε₂' n' V z := by
  obtain ⟨f, hf, hK, ht⟩ := h
  refine ⟨f, hf, hK.trans (by gcongr), le_trans ?_ (ht.trans (by gcongr))⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hn.trans hx

/-- The weight event is closed in the field. -/
theorem weightGood_isClosed (lam v W : ℝ) : IsClosed {V : Site l → ℝ | WeightGood lam v W V} := by
  have : {V : Site l → ℝ | WeightGood lam v W V} =
      ⋂ z, {V | FormGE (scaledK 1 lam v V) W (tball z ⌊20 / lam⌋₊)} := by
    ext V; simp [WeightGood]
  rw [this]
  exact isClosed_iInter fun z => formGE_isClosed _ _ _ _ _ _

/-- The good event `𝒢` of §68.4 [ss:lower:4] is closed in the field. -/
theorem fineGood_isClosed (lam v T : ℝ) : IsClosed {V : Site l → ℝ | FineGood lam v T V} :=
  (squareBound_isClosed _ _ _ _).inter (weightGood_isClosed _ _ _)

/-- The average over the centres, §68.1 [ss:lower:1]: if on the set `G` of fields at least the
fraction `p` of the sites satisfies a covariant measurable condition, then the condition holds at
the origin with probability at least `p` times that of `G`. The set `G` need not be measurable. -/
theorem prob_of_fraction {F : (Site l → ℝ) → Site l → Prop} (hF : MeasurableSet {V | F V 0})
    (hs : ∀ V z, F V z ↔ F (fun x => V (x + z)) 0) {G : Set (Site l → ℝ)} {p : ℝ} (hp : 0 ≤ p)
    (hG : ∀ V ∈ G, p * (l : ℝ) ^ 2 ≤ ({z | F V z} : Set (Site l)).ncard) :
    ENNReal.ofReal p * noiseLaw l G ≤ noiseLaw l {V | F V 0} := by
  classical
  have hmp : ∀ z : Site l, MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Site l => ℝ) (Equiv.addRight (-z)))
      (noiseLaw l) (noiseLaw l) := fun z =>
    measurePreserving_piCongrLeft (fun _ : Site l => ProbabilityTheory.gaussianReal 0 1)
      (Equiv.addRight (-z))
  have hshift : ∀ (z : Site l) (V : Site l → ℝ),
      MeasurableEquiv.piCongrLeft (fun _ : Site l => ℝ) (Equiv.addRight (-z)) V =
        fun x => V (x + z) := by
    intro z V
    funext x
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site l => ℝ)
      (Equiv.addRight (-z)) V (x + z)
    simp only [Equiv.coe_addRight, add_neg_cancel_right] at h1
    exact h1
  have hset : ∀ z : Site l, {V | F V z} =
      (MeasurableEquiv.piCongrLeft (fun _ : Site l => ℝ) (Equiv.addRight (-z))) ⁻¹'
        {V | F V 0} := by
    intro z
    ext V
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hshift]
    exact hs V z
  have hFz : ∀ z : Site l, MeasurableSet {V | F V z} := fun z => by
    rw [hset z]
    exact (MeasurableEquiv.measurable _) hF
  have hlaw : ∀ z : Site l, noiseLaw l {V | F V z} = noiseLaw l {V | F V 0} := fun z => by
    rw [hset z]
    exact (hmp z).measure_preimage hF.nullMeasurableSet
  set count : (Site l → ℝ) → ℝ≥0∞ := fun V => ∑ z, Set.indicator {V | F V z} 1 V with hcount
  have hm : Measurable count :=
    Finset.measurable_sum _ fun z _ => measurable_one.indicator (hFz z)
  have hncard : ∀ V, count V = (({z | F V z} : Set (Site l)).ncard : ℝ≥0∞) := by
    intro V
    have h1 : ({z | F V z} : Set (Site l)).ncard = (Finset.univ.filter fun z => F V z).card := by
      rw [← Set.ncard_coe_finset, Finset.coe_filter]
      simp only [Finset.mem_univ, true_and]
    rw [h1, hcount, Finset.natCast_card_filter]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hint : ∫⁻ V, count V ∂noiseLaw l = (l : ℝ≥0∞) ^ 2 * noiseLaw l {V | F V 0} := by
    rw [hcount, lintegral_finsetSum _ fun z _ => measurable_one.indicator (hFz z)]
    simp only [lintegral_indicator_one (hFz _), hlaw]
    have hcard : Fintype.card (Site l) = l ^ 2 := by
      rw [Fintype.card_prod, ZMod.card, sq]
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow]
  have hsub : G ⊆ {V | ENNReal.ofReal (p * (l : ℝ) ^ 2) ≤ count V} := by
    intro V hV
    rw [Set.mem_ofPred_eq, hncard, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hG V hV)
  have hmain : (l : ℝ≥0∞) ^ 2 * (ENNReal.ofReal p * noiseLaw l G) ≤
      (l : ℝ≥0∞) ^ 2 * noiseLaw l {V | F V 0} := by
    have h1 : ENNReal.ofReal (p * (l : ℝ) ^ 2) = (l : ℝ≥0∞) ^ 2 * ENNReal.ofReal p := by
      rw [mul_comm p, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_natCast]
    rw [← mul_assoc, ← h1, ← hint]
    exact (mul_le_mul_right (measure_mono hsub) _).trans (mul_meas_ge_le_lintegral hm _)
  have hl : (l : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne l))
  exact (ENNReal.mul_le_mul_iff_right hl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top l))).1 hmain

end AndersonEdge
