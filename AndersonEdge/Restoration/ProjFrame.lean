module

public import AndersonEdge.Returns.LateCoeff

/-!
# An orthonormal factor of a projection

§42.1 [sub:restoration-1]: the retained space of a projection `P` of rank at most `r` has a frame
`U` with `r` columns that is a measurable function of `P`. The sources of `WU` give those of `WP`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return

noncomputable section

namespace AndersonEdge

/-! ### Normalized Gram–Schmidt on the columns -/

open InnerProductSpace in
/-- The normalized Gram–Schmidt vectors of a measurable family are measurable. -/
private theorem proj_gs_measurable {α ι : Type*} [MeasurableSpace α] [Fintype ι] {k : ℕ}
    {f : α → Fin k → EuclideanSpace ℝ ι} (hf : ∀ n i, Measurable fun a => f a n i) (n : Fin k)
    (i : ι) : Measurable fun a => gramSchmidtNormed ℝ (f a) n i := by
  have h : ∀ n i, Measurable fun a => gramSchmidt ℝ (f a) n i := by
    intro n
    induction n using WellFoundedLT.induction with
    | ind n ih =>
      intro i
      have e : (fun a => gramSchmidt ℝ (f a) n i) = fun a => f a n i -
          ∑ m ∈ Finset.Iio n, (∑ x, f a n x * gramSchmidt ℝ (f a) m x) /
            (∑ x, gramSchmidt ℝ (f a) m x ^ 2) * gramSchmidt ℝ (f a) m i := by
        funext a
        rw [gramSchmidt_def]
        simp [Submodule.starProjection_singleton, PiLp.inner_apply,
          EuclideanSpace.real_norm_sq_eq]
      rw [e]
      refine (hf n i).sub (Finset.measurable_sum _ fun m hm => ?_)
      have hm' := ih m (Finset.mem_Iio.1 hm)
      exact ((Finset.measurable_sum _ fun x _ => (hf n x).mul (hm' x)).div
        (Finset.measurable_sum _ fun x _ => (hm' x).pow_const 2)).mul (hm' i)
  have e : (fun a => gramSchmidtNormed ℝ (f a) n i) =
      fun a => (Real.sqrt (∑ x, gramSchmidt ℝ (f a) n x ^ 2))⁻¹ * gramSchmidt ℝ (f a) n i := by
    funext a
    simp [gramSchmidtNormed, EuclideanSpace.norm_eq]
  rw [e]
  exact (Finset.measurable_sum _ fun x _ => (h n x).pow_const 2).sqrt.inv.mul (h n i)

open InnerProductSpace in
/-- For a real orthogonal projection `P`, the normalized Gram–Schmidt vectors `E` of its columns
satisfy `EEᵗ = P`; each column of `E` is zero or a unit vector, and at most `rank P` are units. -/
private theorem proj_gs_frame {ι : Type*} [Fintype ι] {k : ℕ} {P : Matrix ι ι ℝ}
    (hP : Pᵀ = P) (hPP : P * P = P) (e : Fin k ≃ ι) {f : Fin k → EuclideanSpace ℝ ι}
    (hf : ∀ n i, f n i = P i (e n)) {E : Matrix ι (Fin k) ℝ}
    (hE : ∀ i n, E i n = gramSchmidtNormed ℝ f n i) :
    E * Eᵀ = P ∧ E * diagonal (fun n => if ∑ i, E i n ^ 2 = 1 then (1 : ℝ) else 0) = E ∧
      (Finset.univ.filter fun n => ∑ i, E i n ^ 2 = 1).card ≤ P.rank := by
  have hinner : ∀ n m, inner ℝ (gramSchmidtNormed ℝ f n) (gramSchmidtNormed ℝ f m) =
      (Eᵀ * E) n m := by
    intro n m
    rw [PiLp.inner_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [hE, mul_comm]
  have hsq : ∀ n, ∑ i, E i n ^ 2 = ‖gramSchmidtNormed ℝ f n‖ ^ 2 := by
    intro n
    simp [EuclideanSpace.real_norm_sq_eq, hE]
  have h01 : ∀ n, (∑ i, E i n ^ 2 = 1) ↔ gramSchmidtNormed ℝ f n ≠ 0 := by
    intro n
    rw [hsq]
    refine ⟨fun h h0 => ?_, fun h => by rw [gramSchmidtNormed_unit_length' h, one_pow]⟩
    simp [h0] at h
  have hgram : Eᵀ * E = diagonal fun n => if ∑ i, E i n ^ 2 = 1 then (1 : ℝ) else 0 := by
    ext n m
    rcases eq_or_ne n m with rfl | hnm
    · rw [diagonal_apply_eq, ← hinner, real_inner_self_eq_norm_sq, ← hsq]
      split_ifs with h
      · exact h
      · rw [hsq, not_not.1 (mt (h01 n).2 h)]
        simp
    · rw [diagonal_apply_ne _ hnm, ← hinner]
      by_cases hn : gramSchmidtNormed ℝ f n = 0
      · rw [hn, inner_zero_left]
      by_cases hm : gramSchmidtNormed ℝ f m = 0
      · rw [hm, inner_zero_right]
      exact (gramSchmidtNormed_orthonormal' f).2
        (i := ⟨n, hn⟩) (j := ⟨m, hm⟩) fun h => hnm (Subtype.ext_iff.1 h)
  have hEd : E * diagonal (fun n => if ∑ i, E i n ^ 2 = 1 then (1 : ℝ) else 0) = E := by
    ext i n
    rw [mul_diagonal]
    split_ifs with h
    · rw [mul_one]
    · rw [mul_zero, hE, not_not.1 (mt (h01 n).2 h)]
      rfl
  -- `P` fixes the span of its columns, so `PE = E`
  have hspan : Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ f)) =
      Submodule.span ℝ (Set.range f) := by
    rw [span_gramSchmidtNormed_range, span_gramSchmidt]
  have hfix : ∀ v ∈ Submodule.span ℝ (Set.range f), P *ᵥ v.ofLp = v.ofLp := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨n, rfl⟩ := hv
      have hn : (f n).ofLp = fun i => P i (e n) := funext (hf n)
      funext i
      rw [hn]
      exact congrFun₂ hPP i (e n)
    | zero => simp
    | add u v _ _ hu hv => rw [WithLp.ofLp_add, mulVec_add, hu, hv]
    | smul c v _ hv => rw [WithLp.ofLp_smul, mulVec_smul, hv]
  have hPE : P * E = E := by
    ext i n
    have h := congrFun (hfix (gramSchmidtNormed ℝ f n)
      (hspan ▸ Submodule.subset_span (Set.mem_range_self n))) i
    rw [hE, ← h]
    exact Finset.sum_congr rfl fun x _ => by simp only [hE]
  -- `EEᵗ` fixes the span of the columns of `E`, which holds the columns of `P`
  have hEEE : E * Eᵀ * E = E := by rw [Matrix.mul_assoc, hgram, hEd]
  have hfixE : ∀ v ∈ Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ f)),
      (E * Eᵀ) *ᵥ v.ofLp = v.ofLp := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨n, rfl⟩ := hv
      have hn : (gramSchmidtNormed ℝ f n).ofLp = fun i => E i n := funext fun i => (hE i n).symm
      funext i
      rw [hn]
      exact congrFun₂ hEEE i n
    | zero => simp
    | add u v _ _ hu hv => rw [WithLp.ofLp_add, mulVec_add, hu, hv]
    | smul c v _ hv => rw [WithLp.ofLp_smul, mulVec_smul, hv]
  have hQP : E * Eᵀ * P = P := by
    ext i x
    have h := congrFun (hfixE (f (e.symm x))
      (hspan ▸ Submodule.subset_span (Set.mem_range_self _))) i
    have hx : (f (e.symm x)).ofLp = fun j => P j x := funext fun j => by
      rw [hf, e.apply_symm_apply]
    rw [hx] at h
    exact h
  have hPQ : P * (E * Eᵀ) = P := by
    have h := congrArg transpose hQP
    rwa [transpose_mul, transpose_mul, transpose_transpose, hP] at h
  refine ⟨?_, hEd, ?_⟩
  · calc E * Eᵀ = P * E * Eᵀ := by rw [hPE]
      _ = P := by rw [Matrix.mul_assoc, hPQ]
  · calc (Finset.univ.filter fun n => ∑ i, E i n ^ 2 = 1).card
        = (Eᵀ * E).rank := by
          rw [hgram, rank_diagonal, Fintype.card_subtype]
          congr 1
          ext n
          simp
      _ = (Eᵀ * (P * E)).rank := by rw [hPE]
      _ ≤ (P * E).rank := rank_mul_le_right _ _
      _ ≤ P.rank := rank_mul_le_left _ _

/-! ### Packing the unit columns and the contraction -/

/-- The columns with the property `p`, at most `r` of them, are sent in order to `r` columns. -/
private theorem proj_pack {k r : ℕ} (p : Fin k → Prop) [DecidablePred p]
    (h : (Finset.univ.filter p).card ≤ r) {C : Matrix (Fin k) (Fin r) ℝ}
    (hC : ∀ n j, C n j =
      if p n ∧ (Finset.univ.filter fun m => m < n ∧ p m).card = (j : ℕ) then 1 else 0) :
    C * Cᵀ = diagonal fun n => if p n then (1 : ℝ) else 0 := by
  have hlt : ∀ n, p n → (Finset.univ.filter fun m => m < n ∧ p m).card < r := by
    intro n hn
    refine lt_of_lt_of_le (Finset.card_lt_card ?_) h
    refine (Finset.ssubset_iff_of_subset fun m hm => ?_).2 ⟨n, by simpa, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact hm.2
  have hmono : ∀ n n', n < n' → p n → (Finset.univ.filter fun m => m < n ∧ p m).card <
      (Finset.univ.filter fun m => m < n' ∧ p m).card := by
    intro n n' hnn hn
    refine Finset.card_lt_card ?_
    refine (Finset.ssubset_iff_of_subset fun m hm => ?_).2 ⟨n, by simp [hnn, hn], by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact ⟨hm.1.trans hnn, hm.2⟩
  ext n n'
  simp only [Matrix.mul_apply, transpose_apply, hC]
  rcases eq_or_ne n n' with rfl | hne
  · rw [diagonal_apply_eq]
    split_ifs with hn
    · rw [Finset.sum_eq_single (⟨_, hlt n hn⟩ : Fin r)]
      · simp [hn]
      · intro j _ hj
        rw [ite_eq_right fun hc => hj (Fin.ext hc.2.symm), zero_mul]
      · simp
    · exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right fun hc => hn hc.1, zero_mul]
  · rw [diagonal_apply_ne _ hne]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h1 h2
    · rcases lt_or_gt_of_ne hne with hl | hl
      · have := hmono n n' hl h1.1
        omega
      · have := hmono n' n hl h2.1
        omega
    all_goals simp

/-- A real orthogonal projection does not increase the quadratic form of the identity. -/
private theorem proj_contract {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ} (hP : Pᵀ = P)
    (hPP : P * P = P) (z : ι → ℝ) : z ⬝ᵥ (P *ᵥ z) ≤ ∑ i, z i ^ 2 := by
  have h1 : (P *ᵥ z) ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ (P *ᵥ z) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP, mulVec_mulVec, hPP, dotProduct_comm]
  have h2 : 0 ≤ ∑ i, (z i - (P *ᵥ z) i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 : ∑ i, (z i - (P *ᵥ z) i) ^ 2 =
      (∑ i, z i ^ 2) - 2 * (z ⬝ᵥ (P *ᵥ z)) + (P *ᵥ z) ⬝ᵥ (P *ᵥ z) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-! ### The statements -/

/-- **The factor `P = UUᵗ`** of the real orthogonal projections of rank at most `r`, as one
measurable function of the matrix; unused columns are zero, §42.1 [sub:restoration-1]. -/
theorem proj_factor (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    ∃ U : Matrix ι ι ℝ → Matrix ι (Fin r) ℝ, Measurable U ∧ ∀ P : Matrix ι ι ℝ, Pᵀ = P →
      P * P = P → P.rank ≤ r →
        U P * (U P)ᵀ = P ∧ ∀ z : ι → ℝ, ∑ j, ((U P)ᵀ *ᵥ z) j ^ 2 ≤ ∑ i, z i ^ 2 := by
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card ι) ≃ ι) := ⟨(Fintype.equivFin ι).symm⟩
  obtain ⟨f, hf⟩ : ∃ f : Matrix ι ι ℝ → Fin (Fintype.card ι) → EuclideanSpace ℝ ι,
      ∀ P n i, f P n i = P i (e n) :=
    ⟨fun P n => WithLp.toLp 2 fun i => P i (e n), fun _ _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Matrix ι ι ℝ → Matrix ι (Fin (Fintype.card ι)) ℝ,
      ∀ P i n, E P i n = InnerProductSpace.gramSchmidtNormed ℝ (f P) n i :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Matrix ι ι ℝ → Matrix (Fin (Fintype.card ι)) (Fin r) ℝ, ∀ P n j,
      C P n j = if ∑ i, E P i n ^ 2 = 1 ∧
        (Finset.univ.filter fun m => m < n ∧ ∑ i, E P i m ^ 2 = 1).card = (j : ℕ)
      then 1 else 0 :=
    ⟨_, fun _ _ _ => rfl⟩
  have hfm : ∀ n i, Measurable fun P => f P n i := fun n i => by
    simp only [hf]
    exact (measurable_pi_apply (e n)).comp (measurable_pi_apply i)
  have hEm : ∀ i n, Measurable fun P => E P i n := fun i n => by
    simp only [hE]
    exact proj_gs_measurable hfm n i
  have hp : ∀ n, MeasurableSet {P | ∑ i, E P i n ^ 2 = 1} := fun n =>
    measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => (hEm i n).pow_const 2)
      measurable_const
  have hCm : ∀ n j, Measurable fun P => C P n j := fun n j => by
    simp only [hC]
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [Set.ofPred_and]
    refine (hp n).inter ?_
    simp only [Finset.card_filter]
    refine (Finset.measurable_sum _ fun m _ => Measurable.ite ?_ measurable_const
      measurable_const) (measurableSet_singleton (j : ℕ))
    exact (MeasurableSet.const (m < n)).inter (hp m)
  refine ⟨fun P => E P * C P, ?_, fun P hP hPP hr => ?_⟩
  · refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun n _ => (hEm i n).mul (hCm n j)
  obtain ⟨h1, h2, h3⟩ := proj_gs_frame hP hPP e (hf P) (hE P)
  have hpack := proj_pack _ (h3.trans hr) (hC P)
  have hU : E P * C P * (E P * C P)ᵀ = P := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (C P), hpack, ← Matrix.mul_assoc,
      h2, h1]
  refine ⟨hU, fun z => ?_⟩
  have h4 : ((E P * C P)ᵀ *ᵥ z) ⬝ᵥ ((E P * C P)ᵀ *ᵥ z) = z ⬝ᵥ (P *ᵥ z) := by
    conv_rhs => rw [← hU, ← mulVec_mulVec, dotProduct_mulVec z (E P * C P)]
    rw [mulVec_transpose]
  have h5 := proj_contract hP hPP z
  rw [← h4] at h5
  simpa only [dotProduct, sq] using h5

/-- The first norms of the retained columns `WU`: at most `r∑_j‖We_j‖₁²`. -/
theorem cols_factor {α ι : Type} [Fintype α] [Fintype ι] {r : ℕ} (W : Matrix α ι ℝ)
    {U : Matrix ι (Fin r) ℝ} (hU : ∀ z : ι → ℝ, ∑ j, (Uᵀ *ᵥ z) j ^ 2 ≤ ∑ i, z i ^ 2) :
    ∑ j, (∑ x, |(W * U) x j|) ^ 2 ≤ r * ∑ i, (∑ x, |W x i|) ^ 2 := by
  -- every column of `U` has Euclidean norm at most one
  have hcol : ∀ j, ∑ i, U i j ^ 2 ≤ 1 := by
    intro j
    have h1 : (Uᵀ *ᵥ fun i => U i j) j = ∑ i, U i j ^ 2 := by
      simp [mulVec, dotProduct, sq]
    have h2 : (∑ i, U i j ^ 2) ^ 2 ≤ ∑ i, U i j ^ 2 := by
      refine le_trans ?_ (hU fun i => U i j)
      rw [← h1]
      exact Finset.single_le_sum (f := fun j' => (Uᵀ *ᵥ fun i => U i j) j' ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith
  have hj : ∀ j, (∑ x, |(W * U) x j|) ^ 2 ≤ ∑ i, (∑ x, |W x i|) ^ 2 := by
    intro j
    have h1 : ∑ x, |(W * U) x j| ≤ ∑ i, (∑ x, |W x i|) * |U i j| := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Matrix.mul_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => abs_mul _ _)
    calc (∑ x, |(W * U) x j|) ^ 2
        ≤ (∑ i, (∑ x, |W x i|) * |U i j|) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h1 2
      _ ≤ (∑ i, (∑ x, |W x i|) ^ 2) * ∑ i, |U i j| ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ i, (∑ x, |W x i|) ^ 2) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          simpa only [sq_abs] using hcol j
      _ = _ := mul_one _
  refine (Finset.sum_le_sum fun j _ => hj j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {l : ℕ} [NeZero l] {N r m : ℕ}

/-- The sources (34.2) [eq:restr] on `ran WU` give those on `ran WUUᵗ` in the coefficients of `W`,
with the same constants, because `Uᵗ` is a contraction. -/
theorem source_factor {d : RespData l} {ϖ : ℝ} {S : ℕ → ℝ} (hϖ : 0 ≤ ϖ) (hS : ∀ j, 0 ≤ S j)
    (W : Matrix (Site l) (Fin N) ℝ) {U : Matrix (Fin N) (Fin r) ℝ}
    (hU : ∀ z : Fin N → ℝ, ∑ j, (Uᵀ *ᵥ z) j ^ 2 ≤ ∑ i, z i ^ 2) {x : Site l}
    (h : SourceCoeff d ϖ m S (W * U) x) : SourceCoeff d ϖ m S (W * (U * Uᵀ)) x := by
  -- the coefficients of `W * (U * Uᵗ)` at `z` are those of `W * U` at `Uᵗz`
  obtain ⟨w, hw⟩ : ∃ w : (Fin N → ℂ) → Fin r → ℂ, ∀ z, w z = (toC U)ᵀ *ᵥ z := ⟨_, fun _ => rfl⟩
  have hvec : ∀ z a, srcVec (W * (U * Uᵀ)) x z a = srcVec (W * U) x (w z) a := by
    intro z a
    have e : toC (W * (U * Uᵀ)) = toC (W * U) * (toC U)ᵀ := by
      rw [← Matrix.mul_assoc]
      unfold toC
      rw [← transpose_map]
      exact Matrix.map_mul (f := Complex.ofRealHom)
    unfold srcVec
    rw [e, ← mulVec_mulVec, hw]
  have hnorm : ∀ z, ∑ j, ‖w z j‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 := by
    intro z
    have hsq : ∀ c : ℂ, ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := fun c => by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have hre : ∀ j, (w z j).re = (Uᵀ *ᵥ fun i => (z i).re) j := fun j => by
      simp [hw, toC, mulVec, dotProduct, Complex.re_sum]
    have him : ∀ j, (w z j).im = (Uᵀ *ᵥ fun i => (z i).im) j := fun j => by
      simp [hw, toC, mulVec, dotProduct, Complex.im_sum]
    simp only [hsq, hre, him, Finset.sum_add_distrib]
    exact add_le_add (hU _) (hU _)
  have hform : ∀ z a, Real.sqrt (srcForm d ϖ (W * U) x (w z) a) ≤
      Real.sqrt (srcForm d ϖ (W * (U * Uᵀ)) x z a) := by
    intro z a
    refine Real.sqrt_le_sqrt ?_
    unfold srcForm
    rw [hvec]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (hnorm z) le_rfl) hϖ)
  intro i z a
  obtain ⟨h1, h2⟩ := h i (w z) a
  refine ⟨fun j hj A hA => ?_, fun j hj1 hj z' a' => ?_⟩
  · rw [hvec]
    exact (h1 j hj A hA).trans (mul_le_mul_of_nonneg_left (hform z a) (hS j))
  · rw [hvec, hvec]
    exact (h2 j hj1 hj (w z') a').trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hform z a) (hS j)) (hform z' a')
        (Real.sqrt_nonneg _) (mul_nonneg (hS j) (Real.sqrt_nonneg _)))

/-- A larger regularizer keeps the source bounds. -/
theorem source_mono {d : RespData l} {ϖ ϖ' : ℝ} {S S' : ℕ → ℝ} (hϖ : ϖ ≤ ϖ')
    (hS : ∀ j, 0 ≤ S j ∧ S j ≤ S' j) {W : Matrix (Site l) (Fin N) ℝ} {x : Site l}
    (h : SourceCoeff d ϖ m S W x) : SourceCoeff d ϖ' m S' W x := by
  have hS' : ∀ j, 0 ≤ S' j := fun j => (hS j).1.trans (hS j).2
  have hform : ∀ z a, Real.sqrt (srcForm d ϖ W x z a) ≤ Real.sqrt (srcForm d ϖ' W x z a) := by
    intro z a
    refine Real.sqrt_le_sqrt ?_
    unfold srcForm
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hϖ
      (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)))
  intro i z a
  obtain ⟨h1, h2⟩ := h i z a
  refine ⟨fun j hj A hA => ?_, fun j hj1 hj z' a' => ?_⟩
  · exact (h1 j hj A hA).trans
      (mul_le_mul (hS j).2 (hform z a) (Real.sqrt_nonneg _) (hS' j))
  · exact (h2 j hj1 hj z' a').trans
      (mul_le_mul (mul_le_mul (hS j).2 (hform z a) (Real.sqrt_nonneg _) (hS' j)) (hform z' a')
        (Real.sqrt_nonneg _) (mul_nonneg (hS' j) (Real.sqrt_nonneg _)))

end AndersonEdge
