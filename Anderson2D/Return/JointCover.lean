module

public import Anderson2D.Return.JointCompare
public import Anderson2D.TwoGauss.Witness
public import Anderson2D.TwoGauss.Net
public import Anderson2D.TwoGauss.SingularValues

/-!
# The per-component cover

For a fixed comparison point, a set of small Gaussian mass that contains the block increment of
every realization with the common-event bounds, a witness and a prescribed pair. This is the
cover in the proof of Lemma 14 [re:joint].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return
open scoped NNReal

noncomputable section

namespace Anderson2D.Return

open Anderson2D.Host

variable {L : ℕ} [NeZero L]

/-! ### The imaginary form of a resolvent -/

/-- `Im ⟨(H − β[ν]) v, v⟩ = β ∑ Im ν_x |v_x|²` for Hermitian `H`. -/
private lemma jointCover_ward {H : Matrix (Site L) (Site L) ℂ} (hH : H.IsHermitian) (β : ℝ)
    (ν v : Site L → ℂ) :
    (star (fieldPencil H 0 β ν *ᵥ v) ⬝ᵥ v).im = β * ∑ x, (ν x).im * ‖v x‖ ^ 2 := by
  have hgx : ∀ x, (fieldPencil H 0 β ν *ᵥ v) x = (H *ᵥ v) x - (β : ℂ) * (ν x * v x) := by
    intro x
    simp [fieldPencil, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
  have h0 : (∑ x, star (v x) * (H *ᵥ v) x).im = 0 := by
    have := hH.im_star_dotProduct_mulVec_self v
    simpa [dotProduct] using this
  have h1 : ∀ x, star (v x) * (fieldPencil H 0 β ν *ᵥ v) x =
      star (v x) * (H *ᵥ v) x - ((β * ‖v x‖ ^ 2 : ℝ) : ℂ) * ν x := by
    intro x
    have h2 : star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [hgx x]
    push_cast at h2 ⊢
    linear_combination (-(β : ℂ) * ν x) * h2
  have h2 : star (fieldPencil H 0 β ν *ᵥ v) ⬝ᵥ v =
      star (∑ x, star (v x) * (fieldPencil H 0 β ν *ᵥ v) x) := by
    simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [h2, show ∀ w : ℂ, (star w).im = -w.im from fun w => Complex.conj_im w]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Complex.sub_im, h0, zero_sub, neg_neg, Complex.im_sum,
    Finset.mul_sum]
  simp only [Complex.im_ofReal_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- `⟨u, (Im G) u⟩ = ‖√(β Im ν) G u‖²` for the resolvent `G` of the pencil. -/
private lemma jointCover_form {H : Matrix (Site L) (Site L) ℂ} (hH : H.IsHermitian) {β : ℝ}
    (hβ : 0 ≤ β) {ν : Site L → ℂ} (hν : ∀ z, 0 ≤ (ν z).im)
    (hdet : IsUnit (fieldPencil H 0 β ν).det) (u : Site L → ℂ) :
    jointImForm (fieldPencil H 0 β ν)⁻¹ u =
      resolvent_l2 (witness_root β ν ((fieldPencil H 0 β ν)⁻¹ *ᵥ u)) ^ 2 := by
  have h := jointCover_ward hH β ν ((fieldPencil H 0 β ν)⁻¹ *ᵥ u)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at h
  unfold jointImForm
  rw [h, resolvent_l2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [witness_root, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg hβ (hν z))]
  ring

/-- The resolvent of a real symmetric matrix is symmetric. -/
private lemma jointCover_symm {H : Matrix (Site L) (Site L) ℂ} (hH : RealSym H) (β : ℝ)
    (ν : Site L → ℂ) (x y : Site L) :
    (fieldPencil H 0 β ν)⁻¹ x y = (fieldPencil H 0 β ν)⁻¹ y x := by
  have hT : (fieldPencil H 0 β ν)ᵀ = fieldPencil H 0 β ν := by
    have hHT : Hᵀ = H := by
      ext a b
      have h2 : star (H b a) = H b a := Complex.conj_eq_iff_im.2 (hH.2 b a)
      rw [transpose_apply, ← h2]
      exact hH.1.apply a b
    simp [fieldPencil, Matrix.transpose_sub, Matrix.transpose_smul, hHT]
  have h := congrFun (congrFun (Matrix.transpose_nonsing_inv (fieldPencil H 0 β ν)) x) y
  rw [hT] at h
  exact h.symm

/-- The imaginary form of a symmetric matrix has no cross term between the real and the imaginary
part of the vector. -/
private lemma jointCover_form_reim {G : Matrix (Site L) (Site L) ℂ} (hG : ∀ x y, G x y = G y x)
    (a b : Site L → ℝ) :
    jointImForm G (fun z => (a z : ℂ) + Complex.I * (b z : ℂ)) =
      jointImForm G (fun z => (a z : ℂ)) + jointImForm G (fun z => (b z : ℂ)) := by
  obtain ⟨a', ha'⟩ : ∃ a' : Site L → ℂ, a' = fun z => (a z : ℂ) := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : Site L → ℂ, b' = fun z => (b z : ℂ) := ⟨_, rfl⟩
  have h1 : (fun z => (a z : ℂ) + Complex.I * (b z : ℂ)) = a' + Complex.I • b' := by
    funext z
    simp [ha', hb']
  have h2 : star (a' + Complex.I • b') = a' - Complex.I • b' := by
    funext z
    simp [ha', hb', sub_eq_add_neg]
  have h3 : star a' = a' := by
    funext z
    simp [ha']
  have h4 : star b' = b' := by
    funext z
    simp [hb']
  have hcross : a' ⬝ᵥ (G *ᵥ b') = b' ⬝ᵥ (G *ᵥ a') := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hG]
    ring
  have h5 : (a' - Complex.I • b') ⬝ᵥ (G *ᵥ (a' + Complex.I • b')) =
      a' ⬝ᵥ (G *ᵥ a') + b' ⬝ᵥ (G *ᵥ b') := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, sub_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hcross]
    simp only [smul_eq_mul]
    linear_combination (-(b' ⬝ᵥ (G *ᵥ b'))) * Complex.I_mul_I
  rw [← ha', ← hb', h1]
  unfold jointImForm
  rw [h2, h3, h4, h5, Complex.add_im]

/-! ### The small ball of one source -/

/-- The Euclidean norm after numbering the sites. -/
private lemma jointCover_reindex (f : Site L → ℂ) (e : Site L ≃ Fin (Fintype.card (Site L))) :
    ‖(WithLp.toLp 2 fun j => f (e.symm j) :
      EuclideanSpace ℂ (Fin (Fintype.card (Site L))))‖ = resolvent_l2 f := by
  rw [EuclideanSpace.norm_eq, resolvent_l2]
  congr 1
  exact Equiv.sum_comp e.symm (fun x => ‖f x‖ ^ 2)

/-- (18.13) [re:smallball] for one source: if the real subspace `W`, supported on `D ⊆ A`, has
imaginary form at least `κ²` and `|w| ≥ c` on `D`, then the increments `ζ` on `A` with
`‖√(β Im ν) G (v₀ − ι_A[w] ζ)‖ ≤ δ` have Gaussian mass at most `(δ / (κc/√2 · σ_b))^q` for
`q ≤ dim W`. -/
private lemma jointCover_ball {A D : Finset (Site L)} {G : Matrix (Site L) (Site L) ℂ}
    (hG : ∀ x y, G x y = G y x) {β : ℝ} {ν : Site L → ℂ}
    (hform : ∀ u, jointImForm G u = resolvent_l2 (witness_root β ν (G *ᵥ u)) ^ 2)
    (w v₀ : Site L → ℂ) (hDA : D ⊆ A) (W : Submodule ℝ (Site L → ℝ))
    (hWD : ∀ v ∈ W, ∀ z ∉ D, v z = 0) {q : ℕ} (hq : 1 ≤ q) (hWq : q ≤ Module.finrank ℝ W)
    {κ c σb2 δ : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hwD : ∀ z ∈ D, c ≤ ‖w z‖)
    (hW : ∀ v ∈ W, κ ^ 2 * ∑ z, v z ^ 2 ≤ jointImForm G fun z => (v z : ℂ))
    (hσ : 0 < σb2) (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : A => gaussianReal 0 σb2.toNNReal)
        {ζ | resolvent_l2 (witness_root β ν (G *ᵥ fun z =>
          v₀ z - if h : z ∈ A then w z * (ζ ⟨z, h⟩ : ℂ) else 0)) ≤ δ} ≤
      ENNReal.ofReal ((δ / (κ * c / √2 * √σb2)) ^ q) := by
  classical
  obtain ⟨e, -⟩ : ∃ _ : A ≃ Fin A.card, True := ⟨A.equivFin, trivial⟩
  obtain ⟨ex, -⟩ : ∃ _ : Site L ≃ Fin (Fintype.card (Site L)), True :=
    ⟨Fintype.equivFin _, trivial⟩
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin (Fintype.card (Site L))) (Fin A.card) ℂ,
      M = Matrix.of fun j k => ((√(β * (ν (ex.symm j)).im) : ℝ) : ℂ) *
        G (ex.symm j) (e.symm k) * w (e.symm k) := ⟨_, rfl⟩
  -- `M` applied to `c` is `√(β Im ν) G u` for `u = ι_A[w] c`
  have hM : ∀ (y : EuclideanSpace ℂ (Fin A.card)) (u : Site L → ℂ),
      (∀ z : A, u z = w z * y (e z)) → (∀ z ∉ A, u z = 0) →
      toEuclideanLin M y = WithLp.toLp 2 fun j => witness_root β ν (G *ᵥ u) (ex.symm j) := by
    intro y u h1 h2
    ext j
    change ∑ k, M j k * y k = witness_root β ν (G *ᵥ u) (ex.symm j)
    have hGu : (G *ᵥ u) (ex.symm j) =
        ∑ k : Fin A.card, G (ex.symm j) (e.symm k) * u (e.symm k) := by
      rw [Equiv.sum_comp e.symm (fun z : A => G (ex.symm j) z * u z),
        Finset.sum_coe_sort A fun z => G (ex.symm j) z * u z]
      exact (Finset.sum_subset (Finset.subset_univ A) fun z _ hz => by
        rw [h2 z hz, mul_zero]).symm
    rw [witness_root, hGu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h1 (e.symm k), e.apply_symm_apply, hMdef, Matrix.of_apply]
    ring
  -- the complex subspace `{y : w y ∈ W + i W}`
  have hw0 : ∀ z ∈ D, w z ≠ 0 := fun z hz h => by
    have := hwD z hz
    rw [h, norm_zero] at this
    linarith
  obtain ⟨b, -⟩ : ∃ _ : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W, True :=
    ⟨Module.finBasis ℝ W, trivial⟩
  obtain ⟨vr, hvr⟩ : ∃ vr : (Fin (Module.finrank ℝ W) → ℝ) → Site L → ℝ,
      vr = fun a z => ∑ l, a l * (b l : Site L → ℝ) z := ⟨_, rfl⟩
  have hvrW : ∀ a, vr a ∈ W := by
    intro a
    have h : vr a = ((∑ l, a l • b l : W) : Site L → ℝ) := by
      funext z
      simp [hvr, Finset.sum_apply]
    rw [h]
    exact Subtype.coe_prop _
  have hsum : ∀ (y : Fin (Module.finrank ℝ W) → ℂ) z,
      (∑ l, y l * ((b l : Site L → ℝ) z : ℂ)) =
        (vr (fun l => (y l).re) z : ℂ) + Complex.I * (vr (fun l => (y l).im) z : ℂ) := by
    intro y z
    simp only [hvr]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_lhs => rw [← Complex.re_add_im (y l)]
    ring
  have hsupp : ∀ (y : Fin (Module.finrank ℝ W) → ℂ), ∀ z ∉ D,
      ∑ l, y l * ((b l : Site L → ℝ) z : ℂ) = 0 := fun y z hz =>
    Finset.sum_eq_zero fun l _ => by
      rw [hWD _ (b l).property z hz, Complex.ofReal_zero, mul_zero]
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : (Fin (Module.finrank ℝ W) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin A.card),
      ∀ y k, Ψ y k = (∑ l, y l * ((b l : Site L → ℝ) (e.symm k) : ℂ)) / w (e.symm k) := by
    refine ⟨
      { toFun := fun y => WithLp.toLp 2 fun k =>
          (∑ l, y l * ((b l : Site L → ℝ) (e.symm k) : ℂ)) / w (e.symm k)
        map_add' := fun y y' => by
          ext k
          simp [add_mul, Finset.sum_add_distrib, add_div]
        map_smul' := fun t y => by
          ext k
          change (∑ l, t * y l * ((b l : Site L → ℝ) (e.symm k) : ℂ)) / w (e.symm k) =
            t * ((∑ l, y l * ((b l : Site L → ℝ) (e.symm k) : ℂ)) / w (e.symm k))
          rw [← mul_div_assoc, Finset.mul_sum]
          simp only [mul_assoc] }, fun y k => rfl⟩
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have hz : ∀ z, ∑ l, y l * ((b l : Site L → ℝ) z : ℂ) = 0 := by
      intro z
      by_cases hzD : z ∈ D
      · have h := hΨdef y (e ⟨z, hDA hzD⟩)
        rw [hy, e.symm_apply_apply] at h
        exact (div_eq_zero_iff.1 h.symm).resolve_right (hw0 z hzD)
      · exact hsupp y z hzD
    have hli : ∀ a, (∀ z, vr a z = 0) → ∀ l, a l = 0 := by
      intro a ha
      have h0 : ∑ l, a l • b l = 0 := by
        apply Subtype.ext
        funext z
        simpa [hvr, Finset.sum_apply] using ha z
      exact Fintype.linearIndependent_iff.1 b.linearIndependent a h0
    have h1 : ∀ z, vr (fun l => (y l).re) z = 0 ∧ vr (fun l => (y l).im) z = 0 := by
      intro z
      have h := hz z
      rw [hsum] at h
      exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
    funext l
    exact Complex.ext (hli _ (fun z => (h1 z).1) l) (hli _ (fun z => (h1 z).2) l)
  have hlow : ∀ x ∈ LinearMap.range Ψ, κ * c * ‖x‖ ≤ ‖toEuclideanLin M x‖ := by
    rintro x ⟨y, rfl⟩
    obtain ⟨a1, ha1⟩ : ∃ a1, a1 = vr (fun l => (y l).re) := ⟨_, rfl⟩
    obtain ⟨a2, ha2⟩ : ∃ a2, a2 = vr (fun l => (y l).im) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : Site L → ℂ, v = fun z => (a1 z : ℂ) + Complex.I * (a2 z : ℂ) :=
      ⟨_, rfl⟩
    have hvsum : ∀ z, v z = ∑ l, y l * ((b l : Site L → ℝ) z : ℂ) := fun z => by
      rw [hsum, hv, ha1, ha2]
    have hvs : ∀ z ∉ D, v z = 0 := fun z hz => by
      rw [hvsum]
      exact hsupp y z hz
    have hΨ : ∀ k, Ψ y k = v (e.symm k) / w (e.symm k) := fun k => by
      rw [hΨdef, hvsum]
    have h1 : toEuclideanLin M (Ψ y) =
        WithLp.toLp 2 fun j => witness_root β ν (G *ᵥ v) (ex.symm j) := by
      refine hM _ _ (fun z => ?_) fun z hz => hvs z fun h => hz (hDA h)
      rw [hΨ, e.symm_apply_apply]
      by_cases hz : (z : Site L) ∈ D
      · rw [mul_div_cancel₀ _ (hw0 _ hz)]
      · rw [hvs _ hz, zero_div, mul_zero]
    have h2 : ‖toEuclideanLin M (Ψ y)‖ ^ 2 = jointImForm G v := by
      rw [h1, jointCover_reindex, hform]
    have h4 : κ ^ 2 * ∑ z, ‖v z‖ ^ 2 ≤ jointImForm G v := by
      have h3 : ∀ z, ‖v z‖ ^ 2 = a1 z ^ 2 + a2 z ^ 2 := fun z => by
        rw [hv, Complex.sq_norm]
        simp only
        rw [mul_comm Complex.I, Complex.normSq_add_mul_I]
      simp_rw [h3]
      rw [hv, jointCover_form_reim hG, Finset.sum_add_distrib, mul_add]
      exact add_le_add (hW a1 (ha1 ▸ hvrW _)) (hW a2 (ha2 ▸ hvrW _))
    have h5 : c ^ 2 * ‖Ψ y‖ ^ 2 ≤ ∑ z, ‖v z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      simp_rw [hΨ]
      rw [Equiv.sum_comp e.symm (fun z : A => c ^ 2 * ‖v z / w z‖ ^ 2),
        Finset.sum_coe_sort A fun z => c ^ 2 * ‖v z / w z‖ ^ 2]
      refine (Finset.sum_le_sum fun z _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => sq_nonneg _)
      by_cases hz : z ∈ D
      · rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [norm_div, mul_div_assoc', div_le_iff₀ (norm_pos_iff.2 (hw0 z hz)), mul_comm ‖v z‖]
        exact mul_le_mul_of_nonneg_right (hwD z hz) (norm_nonneg _)
      · rw [hvs z hz, zero_div, norm_zero]
        simp
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h2]
    calc (κ * c * ‖Ψ y‖) ^ 2 = κ ^ 2 * (c ^ 2 * ‖Ψ y‖ ^ 2) := by ring
      _ ≤ κ ^ 2 * ∑ z, ‖v z‖ ^ 2 := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      _ ≤ _ := h4
  -- the singular value and the real protected subspace
  have hsv : κ * c ≤ Anderson2D.TwoGauss.sv M (q - 1) := by
    obtain ⟨W₀, hW₀, hle⟩ :=
      Anderson2D.TwoGauss.singularValues_exists_le (toEuclideanLin M) (q - 1)
    have hR : Module.finrank ℂ (LinearMap.range Ψ) = Module.finrank ℝ W := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range Ψ) W₀
    have h2 := Submodule.finrank_le (LinearMap.range Ψ ⊔ W₀)
    have hne : LinearMap.range Ψ ⊓ W₀ ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at h1
      omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Submodule.mem_inf] at hx
    exact le_of_mul_le_mul_right ((hlow x hx.1).trans (hle x hx.2)) (norm_pos_iff.2 hx0)
  obtain ⟨W', hW'd, hW'⟩ :=
    Anderson2D.TwoGauss.real_protected_of_sv M q (κ * c) (mul_pos hκ hc) hq hsv
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hW'd
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : EuclideanSpace ℝ A ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin A.card),
      Φ = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : Fin q → EuclideanSpace ℝ A,
      g = fun j => Φ.symm (f j : EuclideanSpace ℝ (Fin A.card)) := ⟨_, rfl⟩
  have hg : LinearIndependent ℝ g := by
    rw [hgdef]
    refine hf.map' (Φ.symm.toLinearEquiv.toLinearMap ∘ₗ W'.subtype) ?_
    rw [LinearMap.ker_eq_bot]
    exact Φ.symm.injective.comp (Submodule.injective_subtype _)
  have hW₃d : Module.finrank ℝ (Submodule.span ℝ (Set.range g)) = q := by
    rw [finrank_span_eq_card hg, Fintype.card_fin]
  have hW₃sub : Submodule.span ℝ (Set.range g) ≤
      W'.map Φ.symm.toLinearEquiv.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    rw [hgdef]
    exact ⟨f j, (f j).property, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : EuclideanSpace ℝ A →ₗ[ℝ] EuclideanSpace ℂ (Fin (Fintype.card (Site L))),
      U = Anderson2D.TwoGauss.net_realT M ∘ₗ Φ.toLinearEquiv.toLinearMap := ⟨_, rfl⟩
  have hUW : ∀ x ∈ Submodule.span ℝ (Set.range g), κ * c / √2 * ‖x‖ ≤ ‖U x‖ := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hW₃sub hx
    have e1 : U (Φ.symm.toLinearEquiv.toLinearMap z) = Anderson2D.TwoGauss.net_realT M z := by
      simp [hU]
    have e2 : ‖Φ.symm.toLinearEquiv.toLinearMap z‖ = ‖z‖ := Φ.symm.norm_map z
    rw [e1, e2]
    exact hW' z hz
  -- the small ball
  obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace ℂ (Fin (Fintype.card (Site L))),
      a = WithLp.toLp 2 fun j => witness_root β ν (G *ᵥ v₀) (ex.symm j) := ⟨_, rfl⟩
  have hset : ∀ ζ : A → ℝ, ‖-a + U (WithLp.toLp 2 ζ)‖ =
      resolvent_l2 (witness_root β ν (G *ᵥ fun z =>
        v₀ z - if h : z ∈ A then w z * (ζ ⟨z, h⟩ : ℂ) else 0)) := by
    intro ζ
    obtain ⟨t, ht⟩ : ∃ t : Site L → ℂ,
        t = fun z => if h : z ∈ A then w z * (ζ ⟨z, h⟩ : ℂ) else 0 := ⟨_, rfl⟩
    have h1 : U (WithLp.toLp 2 ζ) =
        WithLp.toLp 2 fun j => witness_root β ν (G *ᵥ t) (ex.symm j) := by
      have h2 : U (WithLp.toLp 2 ζ) =
          toEuclideanLin M (WithLp.toLp 2 fun k => (ζ (e.symm k) : ℂ)) := by
        rw [hU, hΦ]
        rfl
      rw [h2]
      refine hM _ _ (fun z => ?_) fun z hz => ?_
      · simp [ht, z.property]
      · simp [ht, hz]
    have h3 : -a + U (WithLp.toLp 2 ζ) =
        -(WithLp.toLp 2 fun j => witness_root β ν (G *ᵥ (v₀ - t)) (ex.symm j)) := by
      rw [h1, ha]
      ext j
      simp only [PiLp.add_apply, PiLp.neg_apply, witness_root, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    rw [h3, norm_neg, jointCover_reindex, ht]
    rfl
  have hσ0 : 0 < √σb2 := Real.sqrt_pos.2 hσ
  have hsmall := smallBall_of_protected (E := EuclideanSpace ℝ A)
    (F := EuclideanSpace ℂ (Fin (Fintype.card (Site L)))) U (-a)
    (Submodule.span ℝ (Set.range g)) (κ * c / √2) (√σb2) δ (by positivity) hσ0 hδ hUW
  rw [hW₃d] at hsmall
  have hgauss : (gaussianReal 0 1).map (√σb2 * ·) = gaussianReal 0 σb2.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mk, Real.coe_toNNReal _ hσ.le]
    exact Real.sq_sqrt hσ.le
  have hpi : (Measure.pi fun _ : A => gaussianReal 0 1).map (fun x i => √σb2 * x i) =
      Measure.pi fun _ : A => gaussianReal 0 σb2.toNNReal := by
    rw [Measure.pi_map_pi (f := fun _ => (√σb2 * ·))
      (fun _ => (measurable_const_mul (√σb2)).aemeasurable), hgauss]
  have hS2 : MeasurableSet {x : EuclideanSpace ℝ A | ‖-a + U x‖ ≤ δ} :=
    (isClosed_le (Continuous.norm (continuous_const.add U.continuous_of_finiteDimensional))
      continuous_const).measurableSet
  have hA : MeasurableSet {ζ : A → ℝ | ‖-a + U (WithLp.toLp 2 ζ)‖ ≤ δ} :=
    hS2.preimage (WithLp.measurable_toLp 2 _)
  have hmeasg : Measurable (fun x : A → ℝ => fun i => √σb2 * x i) := by fun_prop
  simp_rw [← hset]
  rw [← map_pi_eq_stdGaussian, Measure.map_map (measurable_const_smul (√σb2))
    (WithLp.measurable_toLp 2 _), Measure.map_apply ((measurable_const_smul (√σb2)).comp
      (WithLp.measurable_toLp 2 _)) hS2] at hsmall
  rw [← hpi, Measure.map_apply hmeasg hA]
  exact hsmall

/-! ### The net of the source space and the count of sources -/

/-- The `r`-ball of a complex subspace `V` with `dim V ≤ n` has a `δ`-net inside `V` with at most
`(3r/δ)^{2n}` points when `0 < δ ≤ r`. -/
private lemma jointCover_net (V : Submodule ℂ (EuclideanSpace ℂ (Site L))) {n : ℕ}
    (hn : Module.finrank ℂ V ≤ n) {r δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) :
    ∃ N : Finset (EuclideanSpace ℂ (Site L)), (N.card : ℝ) ≤ (3 * r / δ) ^ (2 * n) ∧
      (∀ g ∈ N, g ∈ V) ∧ ∀ f ∈ V, ‖f‖ ≤ r → ∃ g ∈ N, ‖f - g‖ ≤ δ := by
  classical
  let _ : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨N, hN, hnet⟩ := Anderson2D.TwoGauss.exists_ball_net (E := V) r δ hδ hδr
  refine ⟨N.map (Function.Embedding.subtype _), ?_, ?_, fun f hf hfr => ?_⟩
  · rw [Finset.card_map]
    refine hN.trans ?_
    rw [finrank_real_of_complex V]
    exact pow_le_pow_right₀ (by rw [le_div_iff₀ hδ]; linarith) (by omega)
  · intro g hg
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hg
    exact y.property
  · obtain ⟨y, hy, hxy⟩ := hnet ⟨f, hf⟩ hfr
    exact ⟨y, Finset.mem_map_of_mem _ hy, hxy⟩

/-- At most `16 R²` sites lie within distance `R ≥ 1` of a site. -/
private lemma jointCover_card_near (z : Site L) {R : ℝ} (hR : 1 ≤ R) :
    ((Finset.univ.filter fun x => (torusDist x z : ℝ) ≤ R).card : ℝ) ≤ 16 * R ^ 2 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊R⌋₊ := ⟨_, rfl⟩
  obtain ⟨I, hIdef⟩ : ∃ I : ZMod L → Finset (ZMod L),
      I = fun b => (Finset.range (n + 1)).image (fun j : ℕ => b + (j : ZMod L)) ∪
        (Finset.range (n + 1)).image (fun j : ℕ => b - (j : ZMod L)) := ⟨_, rfl⟩
  have hI : ∀ a b : ZMod L, cyclicDist a b ≤ n → a ∈ I b := by
    intro a b h
    simp only [hIdef, Finset.mem_union, Finset.mem_image]
    rcases min_le_iff.1 h with h | h
    · left
      refine ⟨(a - b).val, Finset.mem_range.2 (by omega), ?_⟩
      rw [ZMod.natCast_zmod_val]
      ring
    · right
      refine ⟨(b - a).val, Finset.mem_range.2 (by omega), ?_⟩
      rw [ZMod.natCast_zmod_val]
      ring
  have hsub : (Finset.univ.filter fun x => (torusDist x z : ℝ) ≤ R) ⊆ I z.1 ×ˢ I z.2 := by
    intro x hx
    have h : torusDist x z ≤ n := hn ▸ Nat.le_floor (Finset.mem_filter.1 hx).2
    rw [torusDist] at h
    exact Finset.mem_product.2 ⟨hI _ _ (le_trans (le_max_left _ _) h),
      hI _ _ (le_trans (le_max_right _ _) h)⟩
  have hIc : ∀ b, (I b).card ≤ 2 * n + 2 := by
    intro b
    rw [hIdef]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Finset.range (n + 1))
      (f := fun j : ℕ => b + (j : ZMod L))
    have h2 := Finset.card_image_le (s := Finset.range (n + 1))
      (f := fun j : ℕ => b - (j : ZMod L))
    rw [Finset.card_range] at h1 h2
    omega
  have h2 := ((Finset.card_le_card hsub).trans_eq (Finset.card_product _ _)).trans
    (Nat.mul_le_mul (hIc _) (hIc _))
  have h3 : ((2 * n + 2 : ℕ) : ℝ) ≤ 4 * R := by
    have := hn ▸ Nat.floor_le (show 0 ≤ R by linarith)
    push_cast
    linarith
  calc _ ≤ (((2 * n + 2) * (2 * n + 2) : ℕ) : ℝ) := by exact_mod_cast h2
    _ = ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 2 : ℕ) : ℝ) := by rw [Nat.cast_mul]
    _ ≤ (4 * R) * (4 * R) := mul_le_mul h3 h3 (Nat.cast_nonneg _) (by linarith)
    _ = 16 * R ^ 2 := by ring

/-! ### The cover -/

/-- The per-component cover of the joint lemma: for a fixed comparison point there is a set
of Gaussian mass (block variance `σ_b² ≥ σ²`) at most `N·t^{⌈d₁k⌉}` containing the block
increment of every realization with the common-event bounds, a witness and a prescribed pair. -/
theorem joint_cover' {ι' : Type*} [Fintype ι'] {τ d₁ ε α T K σb2 : ℝ} {k r : ℕ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2) (hd : 0 < d₁) (hd' : d₁ ≤ 1) (hε : 0 < ε)
    (hε' : ε ≤ τ / 200) (hα : 0 < α) (hα' : α ≤ τ / 10 ^ 5)
    (hT : max (30 / τ) (2 / α) ≤ T) (hK : 1 ≤ K) (hKZ : K ≤ Real.exp (α * T) ^ (1 / 10 : ℝ))
    (hσ : jointVar K τ T ≤ σb2)
    {Ha : Matrix (Site L) (Site L) ℂ} (da : RespData L) (xa : Site L → ℝ)
    (hga : JointGood' da Ha (Real.exp (α * T)) T) (hβ : da.β = K⁻¹ * Real.exp (-T))
    (A : ι' → Finset (Site L)) (i : ι') (F : Finset (Site L)) (Δ : Matrix (Site L) (Site L) ℂ)
    (pairs : Finset (Finset (Site L) × Finset (Site L)))
    (hpa : JointProtected Ha da.β da.ν pairs d₁ k ε T)
    (hpairs : ∀ p ∈ pairs, p.2 ⊆ p.1 ∧ p.1 ⊆ A i)
    (hsep : ∀ j j', j ≠ j' → ∀ x ∈ A j, ∀ z ∈ A j', Real.exp (10 * T) / 2 ≤ (torusDist x z : ℝ))
    (hΔ : RealSym Δ) (hΔF : ∀ x z, x ∉ F ∨ z ∉ F → Δ x z = 0) (hΔr : Δ.rank ≤ r)
    (hΔn : OpNormLe Δ (Real.exp (α * T) ^ (1 / 10 : ℝ)))
    (hF : F.Nonempty) (hFA : F ⊆ A i) (hFc : (F.card : ℝ) ≤ Real.exp (α * T) ^ (1 / 10 : ℝ))
    (hAc : ((A i).card : ℝ) ≤ Real.exp (α * T) ^ (1 / 10 : ℝ))
    (hV : Real.log (Fintype.card (Site L)) ≤ Real.exp T) :
    ∃ C : Set (A i → ℝ),
      (Measure.pi fun _ : A i => gaussianReal 0 σb2.toNNReal) C ≤
        ENNReal.ofReal (jointCount (Real.exp (α * T)) T τ r *
          jointRatio K τ ε T ^ ⌈d₁ * k⌉₊) ∧
      ∀ (d : RespData L) (H : Matrix (Site L) (Site L) ℂ) (δX : Site L → ℝ) (isNorm : Bool)
        (x : Site L) (χ : Site L → ℂ),
        JointGood' d H (Real.exp (α * T)) T → d.β = da.β →
        Ha = H + diagonal (fun z => (δX z : ℂ)) → (∀ z, (∀ j, z ∉ A j) → δX z = 0) →
        (∀ z, |δX z| ≤ Real.exp (α * T) * Real.exp (-(τ * T / 2))) →
        JointWitness (gB d Δ) F (A i) (Real.exp (α * T)) τ T isNorm x χ →
        (∃ p ∈ pairs, ∀ z ∈ p.2, Real.exp (-(ε * T)) ≤ ‖jointWitnessVec (gB d Δ) F χ z‖) →
        (fun z : A i => xa z - δX z) ∈ C := by
  classical
  -- the scales `T ≥ 60` and `ρ = Z^{1/20}`
  have hT60 : 60 ≤ T := by
    have h : 60 ≤ 30 / τ := by
      rw [le_div_iff₀ hτ]
      linarith
    exact h.trans ((le_max_left _ _).trans hT)
  have hτT : 30 ≤ τ * T := by
    have := (le_max_left _ _).trans hT
    rw [div_le_iff₀ hτ] at this
    linarith
  have hαT : 2 ≤ α * T := by
    have := (le_max_right _ _).trans hT
    rw [div_le_iff₀ hα] at this
    linarith
  have hαT' : α * T ≤ τ * T / 10 ^ 5 := by
    have := mul_le_mul_of_nonneg_right hα' (show 0 ≤ T by linarith)
    rwa [div_mul_eq_mul_div] at this
  have hεT : ε * T ≤ τ * T / 200 := by
    have := mul_le_mul_of_nonneg_right hε' (show 0 ≤ T by linarith)
    rwa [div_mul_eq_mul_div] at this
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = Real.exp (α * T / 20) := ⟨_, rfl⟩
  have hρpow : ∀ n : ℕ, ρ ^ n = Real.exp (n * (α * T / 20)) := fun n => by
    rw [hρdef, Real.exp_natCast_mul]
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    exact Real.exp_pos _
  have hρ1 : 1 ≤ ρ := by
    rw [hρdef]
    exact Real.one_le_exp (by linarith)
  have hρ20 : 2 ≤ ρ ^ 20 := by
    have h1 : Real.exp 1 ≤ ρ ^ 20 := by
      rw [hρpow, Real.exp_le_exp]
      push_cast
      linarith
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hZ : Real.exp (α * T) = ρ ^ 20 := by
    rw [hρpow]
    congr 1
    push_cast
    ring
  have hκ : Real.exp (α * T) ^ (1 / 10 : ℝ) = ρ ^ 2 := by
    rw [← Real.exp_mul, hρpow]
    congr 1
    push_cast
    ring
  have hVar : 0 < jointVar K τ T := by
    refine mul_pos (inv_pos.2 (by linarith)) (sub_pos.2 (Real.exp_lt_exp.2 ?_))
    have := mul_le_mul_of_nonneg_right hτ' (show 0 ≤ T by linarith)
    linarith
  have hσ0 : 0 < σb2 := lt_of_lt_of_le hVar hσ
  have hcount1 : 1 ≤ jointCount (Real.exp (α * T)) T τ r := by
    have h1 : 1 ≤ Real.exp (α * T) := Real.one_le_exp (by linarith)
    have h2 : 1 ≤ Real.exp (6 * T) := Real.one_le_exp (by linarith)
    have h3 : 1 ≤ 3 * Real.exp (α * T) ^ 4 * Real.exp (τ * T) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ h1)) (Real.one_le_exp (by linarith))
    unfold jointCount
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow h1 (by norm_num))) h2)
      (one_le_pow₀ h3)
  -- the case `k = 0`
  rcases Nat.eq_zero_or_pos k with hk | hk
  · refine ⟨Set.univ, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Set.mem_univ _⟩
    rw [hk, Nat.cast_zero, mul_zero, Nat.ceil_zero, pow_zero, mul_one, measure_univ]
    exact ENNReal.one_le_ofReal.2 hcount1
  obtain ⟨q, hqdef⟩ : ∃ q, q = ⌈d₁ * k⌉₊ := ⟨_, rfl⟩
  have hq : 1 ≤ q := by
    rw [hqdef]
    exact Nat.one_le_ceil_iff.2 (mul_pos hd (Nat.cast_pos.2 hk))
  -- the comparison state
  have hga0 := hga
  obtain ⟨hHas, hroota, hGa, henta, -, -⟩ := hga0
  have hβ0 : 0 < da.β := by
    rw [hβ]
    exact mul_pos (inv_pos.2 (by linarith)) (Real.exp_pos _)
  have hGadef : da.G = (fieldPencil Ha 0 da.β da.ν)⁻¹ := hGa
  have hGsym : ∀ y z, da.G y z = da.G z y := by
    rw [hGadef]
    exact jointCover_symm hHas da.β da.ν
  have hform : ∀ u, jointImForm da.G u =
      resolvent_l2 (witness_root da.β da.ν (da.G *ᵥ u)) ^ 2 := by
    intro u
    rw [hGadef]
    exact jointCover_form hHas.1 hβ0.le (fun z => (hroota.2.2 z).le) hroota.1 u
  -- the source spaces `ran Δ + ℂ e_y` and their nets
  obtain ⟨V, hVdef⟩ : ∃ V : Site L → Submodule ℂ (EuclideanSpace ℂ (Site L)),
      V = fun y => LinearMap.range (toEuclideanLin Δ) ⊔
        Submodule.span ℂ {EuclideanSpace.single y (1 : ℂ)} := ⟨_, rfl⟩
  have hVr : ∀ y, Module.finrank ℂ (V y) ≤ r + 1 := by
    intro y
    rw [hVdef]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ?_ ?_)
    · have h : Δ.rank = Module.finrank ℂ (LinearMap.range (toEuclideanLin Δ)) := by
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
        exact Matrix.rank_eq_finrank_range_toLin Δ _ _
      omega
    · exact (finrank_span_le_card _).trans (by simp)
  have hVs : ∀ y, ∀ f ∈ V y, ∀ z ∉ insert y F, f z = 0 := by
    intro y f hf z hz
    rw [Finset.mem_insert, not_or] at hz
    rw [hVdef] at hf
    obtain ⟨f₁, ⟨u, rfl⟩, f₂, hf₂, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hf₂
    have h1 : toEuclideanLin Δ u z = 0 := by
      change ∑ x, Δ z x * u x = 0
      exact Finset.sum_eq_zero fun x _ => by rw [hΔF z x (Or.inl hz.2), zero_mul]
    simp [h1, hz.1]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Real.exp (-(τ * T)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact Real.exp_pos _
  have hδ1 : δ ≤ 1 := by
    rw [hδ, Real.exp_le_one_iff]
    linarith
  have hnet : ∀ y, ∃ N : Finset (EuclideanSpace ℂ (Site L)),
      (N.card : ℝ) ≤ (3 * ρ ^ 80 / δ) ^ (2 * (r + 1)) ∧ (∀ g ∈ N, g ∈ V y) ∧
        ∀ f ∈ V y, ‖f‖ ≤ ρ ^ 80 → ∃ g ∈ N, ‖f - g‖ ≤ δ := fun y =>
    jointCover_net (V y) (hVr y) hδ0 (hδ1.trans (one_le_pow₀ hρ1))
  choose N hNc hNV hNn using hnet
  obtain ⟨X, hX⟩ : ∃ X : Finset (Site L),
      X = Finset.univ.filter fun y => ∃ z ∈ F, (torusDist y z : ℝ) ≤ Real.exp (3 * T) :=
    ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : Finset (EuclideanSpace ℂ (Site L)),
      N' = (X.biUnion N).filter fun g => ∃ p ∈ pairs, ∀ z ∈ p.2,
        Real.exp (-(ε * T)) / 4 ≤ ‖(da.G *ᵥ WithLp.ofLp g) z‖ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : EuclideanSpace ℂ (Site L) → Set (A i → ℝ),
      S = fun g => {ζ | resolvent_l2 (witness_root da.β da.ν (da.G *ᵥ fun z =>
        (WithLp.ofLp g + jointBlockMul (A i) (da.G *ᵥ WithLp.ofLp g) xa) z -
          if h : z ∈ A i then (da.G *ᵥ WithLp.ofLp g) z * (ζ ⟨z, h⟩ : ℂ) else 0)) ≤
        Real.exp (-(3 * τ * T / 4))} := ⟨_, rfl⟩
  refine ⟨⋃ g ∈ N', S g, ?_, ?_⟩
  -- the mass of the cover
  · have hone : ∀ g ∈ N', (Measure.pi fun _ : A i => gaussianReal 0 σb2.toNNReal) (S g) ≤
        ENNReal.ofReal (jointRatio K τ ε T ^ q) := by
      intro g hg
      rw [hN', Finset.mem_filter] at hg
      obtain ⟨p, hp, hw⟩ := hg.2
      obtain ⟨W, hWD, hWk, hWf⟩ := hpa p hp
      have hWq : q ≤ Module.finrank ℝ W := by
        rw [hqdef]
        exact Nat.ceil_le.2 hWk
      have hWf' : ∀ v ∈ W, Real.exp (-(ε * T / 4)) ^ 2 * ∑ z, v z ^ 2 ≤
          jointImForm da.G fun z => (v z : ℂ) := by
        intro v hv
        have h1 : Real.exp (-(ε * T / 4)) ^ 2 = Real.exp (-(ε * T / 2)) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          push_cast
          ring
        have h2 : jointImForm da.G (fun z => (v z : ℂ)) =
            ∑ x, da.β * (da.ν x).im * ‖∑ z, green Ha da.β da.ν x z * (v z : ℂ)‖ ^ 2 := by
          rw [hform, resolvent_l2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [witness_root, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [mul_pow, sq_abs,
            Real.sq_sqrt (mul_nonneg hβ0.le (hroota.2.2 x).le), hGadef]
          rfl
        rw [h1, h2]
        exact hWf v hv
      have h := jointCover_ball (A := A i) (D := p.2) (G := da.G) hGsym (β := da.β) (ν := da.ν)
        hform (da.G *ᵥ WithLp.ofLp g)
        (WithLp.ofLp g + jointBlockMul (A i) (da.G *ᵥ WithLp.ofLp g) xa)
        ((hpairs p hp).1.trans (hpairs p hp).2) W hWD hq hWq (κ := Real.exp (-(ε * T / 4)))
        (c := Real.exp (-(ε * T)) / 4) (σb2 := σb2) (δ := Real.exp (-(3 * τ * T / 4)))
        (Real.exp_pos _) (by positivity) hw hWf' hσ0 (Real.exp_pos _).le
      rw [hS]
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have hs : Real.exp (-(ε * T / 4)) * (Real.exp (-(ε * T)) / 4) / √2 =
          Real.exp (-(5 * ε * T / 4)) / (4 * √2) := by
        have h1 : Real.exp (-(5 * ε * T / 4)) =
            Real.exp (-(ε * T / 4)) * Real.exp (-(ε * T)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [h1]
        ring
      have hsv : 0 < √(jointVar K τ T) := Real.sqrt_pos.2 hVar
      have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
      have hsσ : 0 < √σb2 := Real.sqrt_pos.2 hσ0
      rw [hs]
      refine pow_le_pow_left₀ (by positivity) ?_ q
      unfold jointRatio
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hσ) (by positivity))
    have hratio : 0 ≤ jointRatio K τ ε T := by
      unfold jointRatio
      positivity
    have hcard : (N'.card : ℝ) ≤ jointCount (Real.exp (α * T)) T τ r := by
      have h1 : (N'.card : ℝ) ≤ X.card * (3 * ρ ^ 80 / δ) ^ (2 * (r + 1)) := by
        have h2 : (N'.card : ℝ) ≤ ∑ y ∈ X, ((N y).card : ℝ) := by
          rw [hN']
          exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_biUnion_le
        refine h2.trans ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun y _ => hNc y
      have hX1 : (X.card : ℝ) ≤ F.card * (16 * Real.exp (3 * T) ^ 2) := by
        have h2 : X ⊆ F.biUnion fun z =>
            Finset.univ.filter fun y => (torusDist y z : ℝ) ≤ Real.exp (3 * T) := by
          intro y hy
          rw [hX, Finset.mem_filter] at hy
          obtain ⟨z, hz, h⟩ := hy.2
          exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
        have h3 : (X.card : ℝ) ≤ ∑ z ∈ F, ((Finset.univ.filter fun y =>
            (torusDist y z : ℝ) ≤ Real.exp (3 * T)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card h2).trans Finset.card_biUnion_le
        refine h3.trans ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun z _ =>
          jointCover_card_near z (Real.one_le_exp (by linarith))
      have h6 : Real.exp (3 * T) ^ 2 = Real.exp (6 * T) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      have hX2 : (X.card : ℝ) ≤ 19 * ρ ^ 2 * Real.exp (6 * T) := by
        rw [h6] at hX1
        refine hX1.trans ?_
        rw [hκ] at hFc
        calc (F.card : ℝ) * (16 * Real.exp (6 * T)) ≤ ρ ^ 2 * (19 * Real.exp (6 * T)) :=
              mul_le_mul hFc (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
                (by positivity) (by positivity)
          _ = 19 * ρ ^ 2 * Real.exp (6 * T) := by ring
      have hB : 3 * ρ ^ 80 / δ = 3 * (ρ ^ 20) ^ 4 * Real.exp (τ * T) := by
        rw [hδ, Real.exp_neg, div_inv_eq_mul, ← pow_mul]
      rw [jointCount, hκ, hZ, ← hB]
      exact h1.trans (mul_le_mul_of_nonneg_right hX2 (by positivity))
    rw [← hqdef]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hcard (pow_nonneg hratio _))
  -- every realization is covered
  · intro d H δX isNorm x χ hg hβd hHa hδX hδXb hw hpair
    have hβT : d.β * Real.exp T ≤ 1 := by
      rw [hβd, hβ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      exact inv_le_one_of_one_le₀ hK
    have hβZ : Real.exp (-T) * (Real.exp (α * T) ^ (1 / 10 : ℝ))⁻¹ ≤ d.β := by
      rw [hβd, hβ, mul_comm (K⁻¹)]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) hKZ) (Real.exp_pos _).le
    have hcmp := joint_compare' hτ hτ' hα hα' hT d da hg hga hβd.symm hβT hβZ A i F Δ hHa hδX
      hδXb hsep hΔ hΔF hΔn hF hFA hFc hAc hV hw
    obtain ⟨-, h2, -, h4⟩ := hcmp
    obtain ⟨hxF, hχ, hχ1, hχs, ha, hainv, -, -, -⟩ := hw
    obtain ⟨a, hadef⟩ : ∃ a, a = jointWitnessMax (gB d Δ) F χ := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = jointWitnessVec (gB d Δ) F χ := ⟨_, rfl⟩
    obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = jointSource Δ u χ a isNorm := ⟨_, rfl⟩
    rw [← hu] at h2 h4 hpair
    rw [← hadef] at h2 h4 ha hainv
    rw [← hξ] at h2 h4
    rw [hZ] at h2 hainv henta
    rw [hκ] at hFc hΔn
    have huF : ∀ z ∈ F, ‖u z‖ ≤ 1 := by
      intro z hz
      have h1 : ‖(gB d Δ *ᵥ χ) z‖ ≤ a := by
        have := Finset.le_sup (f := fun z => ‖(gB d Δ *ᵥ χ) z‖₊) hz
        rw [hadef]
        unfold jointWitnessMax
        exact_mod_cast this
      have h3 : u z = ((a⁻¹ : ℝ) : ℂ) * (gB d Δ *ᵥ χ) z := by
        rw [hu, hadef]
        rfl
      rw [h3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha),
        inv_mul_le_iff₀ ha, mul_one]
      exact h1
    -- the source lies in `ran Δ + ℂ e_x` and has norm at most `Z⁴`
    obtain ⟨t, htdef⟩ : ∃ t : ℂ, t = if isNorm then 0 else ((a⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
    have hξe : WithLp.toLp 2 ξ = toEuclideanLin Δ (WithLp.toLp 2 (-u)) +
        t • EuclideanSpace.single x (1 : ℂ) := by
      ext z
      have h1 : toEuclideanLin Δ (WithLp.toLp 2 (-u)) z = -(Δ *ᵥ u) z := by
        change (Δ *ᵥ (-u)) z = _
        rw [Matrix.mulVec_neg]
        rfl
      rw [PiLp.add_apply, h1, PiLp.smul_apply, PiLp.single_apply, hξ, htdef]
      unfold jointSource
      cases hN : isNorm with
      | false =>
        rw [hχs hN]
        simp [Pi.single_apply]
      | true => simp
    have hξV : WithLp.toLp 2 ξ ∈ V x := by
      rw [hξe, hVdef]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    have hΔu : ‖toEuclideanLin Δ (WithLp.toLp 2 (-u))‖ ≤ ρ ^ 3 := by
      have h1 : Δ *ᵥ u = Δ *ᵥ witness_mask F u := by
        funext z
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hyF : y ∈ F
        · simp [witness_mask, hyF]
        · simp [witness_mask, hyF, hΔF z y (Or.inr hyF)]
      have h3 : ∑ z, ‖witness_mask F u z‖ ^ 2 ≤ ρ ^ 2 := by
        have h4 : ∀ z, ‖witness_mask F u z‖ ^ 2 = if z ∈ F then ‖u z‖ ^ 2 else 0 := by
          intro z
          unfold witness_mask
          split_ifs <;> simp
        simp_rw [h4]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        calc ∑ z ∈ F, ‖u z‖ ^ 2 ≤ ∑ _z ∈ F, (1 : ℝ) :=
              Finset.sum_le_sum fun z hz => pow_le_one₀ (norm_nonneg _) (huF z hz)
          _ = F.card := by simp
          _ ≤ ρ ^ 2 := hFc
      have h5 : ‖toEuclideanLin Δ (WithLp.toLp 2 (-u))‖ ^ 2 ≤ (ρ ^ 3) ^ 2 := by
        have h6 : ‖toEuclideanLin Δ (WithLp.toLp 2 (-u))‖ ^ 2 =
            ∑ z, ‖(Δ *ᵥ witness_mask F u) z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun z _ => ?_
          change ‖(Δ *ᵥ (-u)) z‖ ^ 2 = _
          rw [Matrix.mulVec_neg, Pi.neg_apply, norm_neg, h1]
        rw [h6]
        refine (hΔn _).trans ?_
        exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans_eq (by ring)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h5
    have htn : ‖t • EuclideanSpace.single x (1 : ℂ)‖ ≤ ρ ^ 60 := by
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, htdef]
      split_ifs
      · rw [norm_zero]
        positivity
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha)]
        exact hainv.trans_eq (by rw [← pow_mul])
    have hξn : ‖WithLp.toLp 2 ξ‖ ≤ ρ ^ 80 := by
      rw [hξe]
      refine (norm_add_le _ _).trans ((add_le_add hΔu htn).trans ?_)
      have h1 : ρ ^ 3 ≤ ρ ^ 60 := pow_le_pow_right₀ hρ1 (by norm_num)
      have h3 : ρ ^ 80 = ρ ^ 60 * ρ ^ 20 := by rw [← pow_add]
      have h4 := mul_le_mul_of_nonneg_left hρ20 (pow_nonneg hρ0.le 60)
      linarith
    have hxX : x ∈ X := by
      rw [hX]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hxF⟩
    obtain ⟨g, hgN, hgd⟩ := hNn x _ hξV hξn
    have hg0 : ∀ z ∉ insert x F, WithLp.ofLp g z = 0 := hVs x g (hNV x g hgN)
    have hξ0 : ∀ z ∉ insert x F, ξ z = 0 := fun z hz => hVs x _ hξV z hz
    have hgz : ∀ z, ‖ξ z - WithLp.ofLp g z‖ ≤ δ := fun z => by
      have h := PiLp.norm_apply_le (WithLp.toLp 2 ξ - g) z
      rw [PiLp.sub_apply] at h
      exact h.trans hgd
    have hgN' : g ∈ N' := by
      rw [hN', Finset.mem_filter]
      refine ⟨Finset.mem_biUnion.2 ⟨x, hxX, hgN⟩, ?_⟩
      obtain ⟨p, hp, hpu⟩ := hpair
      refine ⟨p, hp, fun z hz => ?_⟩
      have hzA : z ∈ A i := (hpairs p hp).2 ((hpairs p hp).1 hz)
      have e1 : ‖u z - (da.G *ᵥ ξ) z‖ ≤ (ρ ^ 20) ^ 14 * Real.exp (-(τ * T / 2)) := by
        refine le_trans (Real.le_sqrt_of_sq_le ?_) h2
        exact Finset.single_le_sum (f := fun y => ‖u y - (da.G *ᵥ ξ) y‖ ^ 2)
          (fun _ _ => sq_nonneg _) hzA
      have e2 : ‖(da.G *ᵥ ξ) z - (da.G *ᵥ WithLp.ofLp g) z‖ ≤ (2 * ρ ^ 2) * (ρ ^ 20 * δ) := by
        have h3 : (da.G *ᵥ ξ) z - (da.G *ᵥ WithLp.ofLp g) z =
            ∑ y ∈ insert x F, da.G z y * (ξ y - WithLp.ofLp g y) := by
          have h4 : (da.G *ᵥ ξ) z - (da.G *ᵥ WithLp.ofLp g) z =
              ∑ y, da.G z y * (ξ y - WithLp.ofLp g y) := by
            simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
          rw [h4]
          refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
          rw [hξ0 y hy, hg0 y hy, sub_zero, mul_zero]
        have h5 : ((insert x F).card : ℝ) ≤ 2 * ρ ^ 2 := by
          have h6 : ((insert x F).card : ℝ) ≤ F.card + 1 := by
            exact_mod_cast Finset.card_insert_le x F
          have h7 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ1
          linarith
        rw [h3]
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun _ => ρ ^ 20 * δ) fun y _ => ?_).trans ?_
        · rw [norm_mul]
          exact mul_le_mul (henta z y) (hgz y) (norm_nonneg _) (pow_nonneg hρ0.le _)
        · rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right h5 (mul_nonneg (pow_nonneg hρ0.le _) hδ0.le)
      have e3 : (ρ ^ 20) ^ 14 * Real.exp (-(τ * T / 2)) + (2 * ρ ^ 2) * (ρ ^ 20 * δ) ≤
          3 / 4 * Real.exp (-(ε * T)) := by
        have h3 : δ ≤ Real.exp (-(τ * T / 2)) := by
          rw [hδ, Real.exp_le_exp]
          linarith
        have h4 : (2 * ρ ^ 2) * ρ ^ 20 ≤ (ρ ^ 20) ^ 14 := by
          have h5 : (ρ ^ 20) ^ 14 = ρ ^ 20 * ρ ^ 260 := by rw [← pow_mul, ← pow_add]
          have h6 : ρ ^ 2 * ρ ^ 20 ≤ ρ ^ 260 := by
            rw [← pow_add]
            exact pow_le_pow_right₀ hρ1 (by norm_num)
          rw [h5, mul_assoc]
          exact mul_le_mul hρ20 h6 (by positivity) (pow_nonneg hρ0.le _)
        have h7 : (2 * ρ ^ 2) * (ρ ^ 20 * δ) ≤ (ρ ^ 20) ^ 14 * Real.exp (-(τ * T / 2)) := by
          rw [← mul_assoc]
          exact mul_le_mul h4 h3 hδ0.le (by positivity)
        have h8 : (ρ ^ 20) ^ 14 = Real.exp (14 * (α * T)) := by
          rw [← pow_mul, hρpow]
          congr 1
          push_cast
          ring
        have h9 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
          have := Real.exp_one_gt_d9
          linarith
        have h10 : (8 / 3 : ℝ) * ((ρ ^ 20) ^ 14 * Real.exp (-(τ * T / 2))) ≤
            Real.exp (-(ε * T)) := by
          rw [h8, ← Real.exp_add]
          refine (mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le).trans ?_
          rw [← Real.exp_add, Real.exp_le_exp]
          linarith
        linarith
      have e4 : ‖u z‖ ≤ ‖u z - (da.G *ᵥ ξ) z‖ +
          ‖(da.G *ᵥ ξ) z - (da.G *ᵥ WithLp.ofLp g) z‖ + ‖(da.G *ᵥ WithLp.ofLp g) z‖ := by
        have h3 := norm_add₃_le (a := u z - (da.G *ᵥ ξ) z)
          (b := (da.G *ᵥ ξ) z - (da.G *ᵥ WithLp.ofLp g) z) (c := (da.G *ᵥ WithLp.ofLp g) z)
        rwa [sub_add_sub_cancel, sub_add_cancel] at h3
      linarith [hpu z hz]
    refine Set.mem_iUnion₂.2 ⟨g, hgN', ?_⟩
    have hdist : √(∑ z, ‖ξ z - WithLp.ofLp g z‖ ^ 2) ≤ Real.exp (-(τ * T)) := by
      rw [← hδ]
      refine le_of_eq_of_le ?_ hgd
      rw [EuclideanSpace.norm_eq]
      rfl
    have h5 := h4 (WithLp.ofLp g) hg0 hdist
    rw [hform, Real.sqrt_sq (show 0 ≤ resolvent_l2 _ from Real.sqrt_nonneg _)] at h5
    have h6 : (fun z => (WithLp.ofLp g + jointBlockMul (A i) (da.G *ᵥ WithLp.ofLp g) xa) z -
          if h : z ∈ A i then (da.G *ᵥ WithLp.ofLp g) z *
            (((fun y : A i => xa y - δX y) ⟨z, h⟩ : ℝ) : ℂ) else 0) =
        WithLp.ofLp g + jointBlockMul (A i) (da.G *ᵥ WithLp.ofLp g) δX := by
      funext z
      simp only [Pi.add_apply, jointBlockMul]
      split_ifs
      · push_cast
        ring
      · rw [sub_zero]
    rw [hS]
    change resolvent_l2 _ ≤ _
    rw [h6]
    exact h5

end Anderson2D.Return
