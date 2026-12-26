module

public import AndersonEdge.Lift.Exact

/-!
# Lists, caps and the empirical error on the physical grid

§23.3 [sub:warm-lift-3], source convention and exact physical root: the pushforward `PᵗS₀` of a list
of probability columns, the loss in the Gram form and in the number of large eigenvalues of
(17.3) [eq:W3], the cap of the entries, and the empirical error.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace AndersonEdge

/-- The pushforward `PᵗS₀` of a list of columns, §23.3 [sub:warm-lift-3]. -/
def pushList {l l' : ℕ} [NeZero l] {k : ℕ} (a₀ : ZMod l → ZMod l')
    (S₀ : Matrix (Site l) (Fin k) ℝ) : Matrix (Site l') (Fin k) ℝ :=
  Matrix.of fun b j => ∑ x with fibreSite a₀ x = b, S₀ x j

/-- A sum against a pushed column is the sum of the column against the composed function. -/
private lemma lists_sum_push {l l' : ℕ} [NeZero l] [NeZero l'] {k : ℕ} (a₀ : ZMod l → ZMod l')
    (S₀ : Matrix (Site l) (Fin k) ℝ) (j : Fin k) (g : Site l' → ℝ) :
    ∑ b, pushList a₀ S₀ b j * g b = ∑ x, S₀ x j * g (fibreSite a₀ x) := by
  rw [← Finset.sum_fiberwise Finset.univ (fibreSite a₀) fun x => S₀ x j * g (fibreSite a₀ x)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pushList, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]

/-- The pushforward keeps the number of columns, nonnegativity and total mass one; supports in
disks of scaled radius `r` stay in disks of radius `r + η`, and separations of the centers change
by at most `η`, §23.3 [sub:warm-lift-3]. -/
theorem push_list {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η r : ℝ} {a₀ : ZMod l → ZMod l'}
    (ha : LiftMap h h' η a₀) {k : ℕ} {S₀ : Matrix (Site l) (Fin k) ℝ} (h0 : ∀ x j, 0 ≤ S₀ x j)
    (h1 : ∀ j, ∑ x, S₀ x j = 1) {z : Fin k → Site l}
    (hz : ∀ x j, S₀ x j ≠ 0 → h * torusDist x (z j) ≤ r) :
    (∀ b j, 0 ≤ pushList a₀ S₀ b j) ∧ (∀ j, ∑ b, pushList a₀ S₀ b j = 1) ∧
      (∀ b j, pushList a₀ S₀ b j ≠ 0 → h' * torusDist b (fibreSite a₀ (z j)) ≤ r + η) ∧
      ∀ i j, |h' * (torusDist (fibreSite a₀ (z i)) (fibreSite a₀ (z j)) : ℝ) -
        h * torusDist (z i) (z j)| ≤ η := by
  refine ⟨fun b j => ?_, fun j => ?_, fun b j hb => ?_, fun i j => ha.dist (z i) (z j)⟩
  · exact Finset.sum_nonneg fun x _ => h0 x j
  · have e := lists_sum_push a₀ S₀ j fun _ => 1
    simp only [mul_one] at e
    rw [e, h1 j]
  · obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    rw [← (Finset.mem_filter.1 hx).2]
    have d1 := (abs_le.1 (ha.dist x (z j))).2
    have d2 := hz x j hne
    linarith

/-- The entries of the Gram matrix `AᵗNA` of the columns of `A`. -/
private lemma lists_gram_entry {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (N : Matrix ι ι ℝ)
    (i j : κ) : (Aᵀ * N * A) i j = ∑ x, A x i * ∑ y, A y j * N x y := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun x _ => by
    congr 1
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _

/-- A real quadratic form with entries at most `ε` is at most `kε|v|²`. -/
private lemma lists_form_le {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ i j, |M i j| ≤ ε) (v : Fin k → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ k * ε * ∑ j, v j ^ 2 := by
  have h1 : |v ⬝ᵥ (M *ᵥ v)| ≤ ∑ i, ∑ j, |v i| * ε * |v j| := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM i j) (abs_nonneg _))
      (abs_nonneg _)
  have h2 : ∑ i, ∑ j, |v i| * ε * |v j| = ε * (∑ j, |v j|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : (∑ j, |v j|) ^ 2 ≤ k * ∑ j, v j ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |v j|)
    simpa only [sq_abs, Finset.card_univ, Fintype.card_fin] using this
  calc |v ⬝ᵥ (M *ᵥ v)| ≤ ε * (∑ j, |v j|) ^ 2 := h1.trans_eq h2
    _ ≤ ε * (k * ∑ j, v j ^ 2) := mul_le_mul_of_nonneg_left h3 hε
    _ = k * ε * ∑ j, v j ^ 2 := by ring

/-- The Gram loss of §23.3 [sub:warm-lift-3]: if the imaginary parts of two kernels agree up to `ε`,
the Gram forms on a list of `k` probability columns and on its pushforward differ by at most
`kε|v|²`. -/
theorem gram_lift {l l' : ℕ} [NeZero l] [NeZero l'] {a₀ : ZMod l → ZMod l'} {ε : ℝ}
    {G : Matrix (Site l) (Site l) ℂ} {G' : Matrix (Site l') (Site l') ℂ}
    (hG : ∀ x y, |(G x y).im - (G' (fibreSite a₀ x) (fibreSite a₀ y)).im| ≤ ε) {k : ℕ}
    {S₀ : Matrix (Site l) (Fin k) ℝ} (h0 : ∀ x j, 0 ≤ S₀ x j) (h1 : ∀ j, ∑ x, S₀ x j = 1)
    (v : Fin k → ℝ) :
    |v ⬝ᵥ ((S₀ᵀ * G.map Complex.im * S₀) *ᵥ v) -
        v ⬝ᵥ (((pushList a₀ S₀)ᵀ * G'.map Complex.im * pushList a₀ S₀) *ᵥ v)| ≤
      k * ε * ∑ j, v j ^ 2 := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hG 0 0)
  rw [← dotProduct_sub, ← sub_mulVec]
  refine lists_form_le hε (fun i j => ?_) v
  have e : ((pushList a₀ S₀)ᵀ * G'.map Complex.im * pushList a₀ S₀) i j =
      ∑ x, S₀ x i * ∑ y, S₀ y j * (G' (fibreSite a₀ x) (fibreSite a₀ y)).im := by
    rw [lists_gram_entry, lists_sum_push a₀ S₀ i]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.map_apply]
    rw [lists_sum_push a₀ S₀ j]
  rw [Matrix.sub_apply, e, lists_gram_entry, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have row : ∀ x, |(S₀ x i * ∑ y, S₀ y j * (G.map Complex.im) x y) -
      (S₀ x i * ∑ y, S₀ y j * (G' (fibreSite a₀ x) (fibreSite a₀ y)).im)| ≤ S₀ x i * ε := by
    intro x
    rw [← mul_sub, abs_mul, abs_of_nonneg (h0 x i), ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (h0 x i)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun y => S₀ y j * ε) fun y _ => ?_).trans_eq ?_
    · rw [Matrix.map_apply, ← mul_sub, abs_mul, abs_of_nonneg (h0 y j)]
      exact mul_le_mul_of_nonneg_left (hG x y) (h0 y j)
    · rw [← Finset.sum_mul, h1 j, one_mul]
  refine (Finset.sum_le_sum fun x _ => row x).trans_eq ?_
  rw [← Finset.sum_mul, h1 i, one_mul]

/-- The quadratic form of a Hermitian matrix in the coordinates of its eigenvectors. -/
private lemma lists_eigen_form {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ (Fin k)) :
    x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) =
        ∑ i, hA.eigenvalues i * (hA.eigenvectorBasis.repr x).ofLp i ^ 2 ∧
      x.ofLp ⬝ᵥ x.ofLp = ∑ i, (hA.eigenvectorBasis.repr x).ofLp i ^ 2 := by
  have hc : ∀ i, x.ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp =
      (hA.eigenvectorBasis.repr x).ofLp i := fun i => by
    rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hx : x.ofLp = ∑ i, (hA.eigenvectorBasis.repr x).ofLp i • (hA.eigenvectorBasis i).ofLp := by
    conv_lhs => rw [← hA.eigenvectorBasis.sum_repr x]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
  constructor
  · conv_lhs => arg 2; rw [hx]
    rw [mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_smul, hA.mulVec_eigenvectorBasis, dotProduct_smul, dotProduct_smul, hc,
      smul_eq_mul, smul_eq_mul]
    ring
  · conv_lhs => arg 2; rw [hx]
    rw [dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, hc, smul_eq_mul, sq]

/-- The span of the eigenvectors with index in `p` has dimension the number of such indices, and
its vectors have no coordinate outside `p`. -/
private lemma lists_eigen_span {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian)
    (p : Fin k → Prop) [DecidablePred p] :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin k)),
      Module.finrank ℝ V = Fintype.card {i // p i} ∧
        ∀ x ∈ V, ∀ i, ¬ p i → (hA.eigenvectorBasis.repr x).ofLp i = 0 := by
  refine ⟨Submodule.span ℝ (hA.eigenvectorBasis.toBasis '' {i | p i}), ?_, fun x hx i hi => ?_⟩
  · rw [Set.image_eq_range]
    exact finrank_span_eq_card (hA.eigenvectorBasis.toBasis.linearIndependent.comp
      (fun i : {i // p i} => i.val) Subtype.val_injective)
  · rw [Module.Basis.mem_span_image] at hx
    by_contra hne
    refine hi (hx (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 ?_)))
    rwa [OrthonormalBasis.coe_toBasis_repr_apply]

/-- The number of large eigenvalues in (17.3) [eq:W3] is kept with the threshold lowered by the loss
of the Gram form, by the principle of Weyl. -/
theorem count_lift {k : ℕ} {A A' : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian)
    (hA' : A'.IsHermitian) {ε t : ℝ} (h : ∀ v : Fin k → ℝ,
      |v ⬝ᵥ (A *ᵥ v) - v ⬝ᵥ (A' *ᵥ v)| ≤ ε * ∑ j, v j ^ 2) :
    Fintype.card {i // t ≤ hA'.eigenvalues i} ≤ Fintype.card {i // t - ε ≤ hA.eigenvalues i} := by
  obtain ⟨V, hV, hV0⟩ := lists_eigen_span hA' fun i => t ≤ hA'.eigenvalues i
  obtain ⟨W, hW, hW0⟩ := lists_eigen_span hA fun i => ¬ t - ε ≤ hA.eigenvalues i
  have hbot : V ⊓ W = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    by_contra hx0
    obtain ⟨hxV, hxW⟩ := Submodule.mem_inf.1 hx
    obtain ⟨f', -⟩ := lists_eigen_form hA' x
    obtain ⟨f, n⟩ := lists_eigen_form hA x
    have low : t * (x.ofLp ⬝ᵥ x.ofLp) ≤ x.ofLp ⬝ᵥ (A' *ᵥ x.ofLp) := by
      obtain ⟨-, n'⟩ := lists_eigen_form hA' x
      rw [f', n', Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : t ≤ hA'.eigenvalues i
      · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
      · rw [hV0 x hxV i hi]
        simp
    have high : x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) < (t - ε) * (x.ofLp ⬝ᵥ x.ofLp) := by
      rw [f, n, Finset.mul_sum]
      have hle : ∀ i, hA.eigenvalues i * (hA.eigenvectorBasis.repr x).ofLp i ^ 2 ≤
          (t - ε) * (hA.eigenvectorBasis.repr x).ofLp i ^ 2 := fun i => by
        by_cases hi : t - ε ≤ hA.eigenvalues i
        · rw [hW0 x hxW i (not_not_intro hi)]
          simp
        · exact mul_le_mul_of_nonneg_right (le_of_not_ge hi) (sq_nonneg _)
      obtain ⟨i, hi⟩ : ∃ i, (hA.eigenvectorBasis.repr x).ofLp i ≠ 0 := by
        by_contra hz
        refine hx0 ?_
        rw [← hA.eigenvectorBasis.sum_repr x]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [not_not.1 fun hi => hz ⟨i, hi⟩, zero_smul]
      refine Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ i, ?_⟩
      refine mul_lt_mul_of_pos_right (lt_of_not_ge fun hc => hi ?_) (by positivity)
      exact hW0 x hxW i (not_not_intro hc)
    have hq := (abs_le.1 (h x.ofLp)).1
    have hs : ∑ j, x.ofLp j ^ 2 = x.ofLp ⬝ᵥ x.ofLp :=
      Finset.sum_congr rfl fun j _ => sq _
    rw [hs] at hq
    linarith
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [hbot, finrank_bot, add_zero] at hdim
  have htop := Submodule.finrank_le (V ⊔ W)
  rw [finrank_euclideanSpace_fin, hdim, hV, hW, Fintype.card_subtype_compl,
    Fintype.card_fin] at htop
  have hle := Fintype.card_subtype_le fun i => t - ε ≤ hA.eigenvalues i
  rw [Fintype.card_fin] at hle
  omega

/-- The entrance cap `b_i` from the decay (23.5) [eq:G44]: all entries and all `1/y_x` together are
at most `(C₀ + 2)log u` in the logarithm. -/
theorem cap_lift {l : ℕ} [NeZero l] {u h C₀ : ℝ} (hu : 2 ≤ u) (hh : 0 ≤ h) (hC : 0 ≤ C₀)
    {d : RespData l} (hG : ExpKernel h (C₀ * Real.log u) d.G) (hy : ∀ x, 1 / d.y x ≤ u ^ C₀)
    (hy0 : ∀ x, 0 < d.y x) (x z : Site l) :
    Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ (C₀ + 2) * Real.log u := by
  have hu0 : 0 < u := by linarith
  have h1 : 1 ≤ u ^ C₀ := Real.one_le_rpow (by linarith) hC
  have hGx : ‖d.G x z‖ ≤ u ^ C₀ := by
    have e : Real.exp (C₀ * Real.log u) = u ^ C₀ := by
      rw [Real.rpow_def_of_pos hu0, mul_comm]
    refine (hG x z).trans ?_
    rw [e]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact neg_nonpos.2 (mul_nonneg (Real.exp_pos _).le (mul_nonneg hh (Nat.cast_nonneg _)))
  have hyx : 0 ≤ 1 / d.y x := (one_div_pos.2 (hy0 x)).le
  have hpos : 0 < 2 + (‖d.G x z‖ + 1 / d.y x) := by
    have := norm_nonneg (d.G x z)
    linarith
  have h4 : 2 + (‖d.G x z‖ + 1 / d.y x) ≤ u ^ (C₀ + 2) := by
    have hu2 : (4 : ℝ) ≤ u ^ 2 := by nlinarith
    rw [Real.rpow_add hu0, Real.rpow_two]
    have := mul_le_mul_of_nonneg_left hu2 (zero_le_one.trans h1)
    linarith [hy x]
  refine (Real.log_le_log hpos h4).trans_eq ?_
  rw [Real.log_rpow hu0]

/-- The empirical error from a sup bound, §23.3 [sub:warm-lift-3]: if `sup|ν − m₀| ≤ e` then the
error on every square of side `R` is at most `eR`. -/
theorem emp_lift {l : ℕ} [NeZero l] {d : RespData l} {m₀ : ℂ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ x, ‖d.ν x - m₀‖ ≤ e) (ρ₀ : ℝ) : EmpErr d m₀ ρ₀ e := by
  intro x₀ y₀ R _
  have hcard : (sqrW x₀ y₀ R).card ≤ R * R := by
    have := Finset.card_le_card_of_injOn (s := sqrW x₀ y₀ R)
      (t := Finset.range R ×ˢ Finset.range R) (fun a => ((a.1 - x₀).val, (a.2 - y₀).val))
      (fun a ha => by
        rw [sqrW, Finset.coe_filter] at ha
        simpa only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] using ha.2)
      (fun a _ b _ hab => by
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hab
        exact Prod.ext (sub_left_injective (ZMod.val_injective l e1))
          (sub_left_injective (ZMod.val_injective l e2)))
    simpa only [Finset.card_product, Finset.card_range] using this
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg he (Nat.cast_nonneg _), ?_⟩
  refine (Finset.sum_le_card_nsmul (sqrW x₀ y₀ R) _ (e ^ 2)
    fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2).trans ?_
  rw [nsmul_eq_mul]
  have hc : ((sqrW x₀ y₀ R).card : ℝ) ≤ (R : ℝ) * R := by exact_mod_cast hcard
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg e)).trans_eq (by ring)

end AndersonEdge
