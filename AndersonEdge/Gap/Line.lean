module

public import AndersonEdge.Gap.Concave
public import AndersonEdge.Gap.Levels
public import Mathlib.Analysis.Calculus.LineDeriv.Measurable

/-!
# The cost of a small gap along one direction

The derivative of a gap and the off-diagonal square of §69.2 [ss:limit:2], items 2 and 3, are
bounded at every point by one Borel function of the diagonal, whose Gaussian integral along the
direction over the set of small gaps is linear in the size of the gap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `S_j` as a function of the real diagonal that is added to `K`. -/
def sumAt {K : Matrix n n ℂ} (hK : K.IsHermitian) (j : ℕ) (W : n → ℝ) : ℝ :=
  lowSum (addDiag_isHermitian hK W) j

/-- The gap number `i` as a function of the diagonal, `Δ = S_{i+2} - 2 S_{i+1} + S_i`,
§69.2 [ss:limit:2], item 3. -/
def gapAt {K : Matrix n n ℂ} (hK : K.IsHermitian) (i : ℕ) (W : n → ℝ) : ℝ :=
  sumAt hK (i + 2) W - 2 * sumAt hK (i + 1) W + sumAt hK i W

open Classical in
/-- The cost at the diagonal `W` in the direction `a`: `|∂_a Δ|² + 2 Δ (-∂_a² S_{i+1})` where the
three sums are differentiable along `a`, and `∞` elsewhere. §69.2 [ss:limit:2], item 3. -/
def gapCost {K : Matrix n n ℂ} (hK : K.IsHermitian) (i : ℕ) (a W : n → ℝ) : ℝ≥0∞ :=
  if LineDifferentiableAt ℝ (sumAt hK i) W a ∧ LineDifferentiableAt ℝ (sumAt hK (i + 1)) W a ∧
      LineDifferentiableAt ℝ (sumAt hK (i + 2)) W a then
    ENNReal.ofReal (lineDeriv ℝ (gapAt hK i) W a ^ 2) +
      2 * ENNReal.ofReal (gapAt hK i W) * bend (fun t => sumAt hK (i + 1) (W + t • a)) 0
  else ⊤

/-- The gap through the sums of the lowest eigenvalues, §69.2 [ss:limit:2], item 3. -/
theorem gapAt_eq {K : Matrix n n ℂ} (hK : K.IsHermitian) (i : ℕ) (W : n → ℝ) :
    gapAt hK i W = levelGap (addDiag_isHermitian hK W) i := by
  unfold gapAt sumAt levelGap lowSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  ring

/-- The sums of the lowest eigenvalues are continuous in the diagonal, and the cost is
measurable. -/
theorem measurable_gapCost {K : Matrix n n ℂ} (hK : K.IsHermitian) {i : ℕ}
    (hi : i + 1 < Fintype.card n) (a : n → ℝ) :
    (∀ j ≤ Fintype.card n, Continuous (sumAt hK j)) ∧ Measurable (gapCost hK i a) := by
  have hc : ∀ j ≤ Fintype.card n, Continuous (sumAt hK j) := by
    intro j hj
    refine (LipschitzWith.of_dist_le_mul (K := (j : NNReal)) fun W W' => ?_).continuous
    have h : |sumAt hK j (W' + (1 : ℝ) • (W - W')) - sumAt hK j (W' + (0 : ℝ) • (W - W'))| ≤
        j * ‖W - W'‖ * |(1 : ℝ) - 0| :=
      (lowSum_line hK hj W' (W - W') (α := ‖W - W'‖) fun x => by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (W - W') x).2 1 0
    rw [one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, abs_one, mul_one] at h
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_natCast]
    exact h
  refine ⟨hc, ?_⟩
  have hd : ∀ j ≤ Fintype.card n, MeasurableSet {W | LineDifferentiableAt ℝ (sumAt hK j) W a} :=
    fun j hj => measurableSet_lineDifferentiableAt (hc j hj)
  have h1 : Continuous (sumAt hK (i + 1)) := hc _ (by omega)
  have hg : Continuous (gapAt hK i) :=
    ((hc (i + 2) (by omega)).sub (continuous_const.mul h1)).add (hc i (by omega))
  unfold gapCost
  refine Measurable.ite ((hd i (by omega)).inter ((hd (i + 1) (by omega)).inter
    (hd (i + 2) (by omega)))) ?_ measurable_const
  refine ((measurable_lineDeriv hg).pow_const 2).ennreal_ofReal.add
    (((hg.measurable.ennreal_ofReal).const_mul 2).mul ?_)
  unfold bend
  exact Measurable.liminf fun m => (Continuous.measurable (by fun_prop)).ennreal_ofReal

/-- The quadratic form after a real diagonal is added, §69.2 [ss:limit:2], item 3. -/
private theorem line_form_addDiag (K : Matrix n n ℂ) (a : n → ℝ) (v : n → ℂ) :
    (∑ x, star (v x) * (addDiag K a).mulVec v x).re =
      (∑ x, star (v x) * K.mulVec v x).re + ∑ x, a x * ‖v x‖ ^ 2 := by
  have h : ∑ x, star (v x) * (addDiag K a).mulVec v x =
      (∑ x, star (v x) * K.mulVec v x) + ((∑ x, a x * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [addDiag, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, mul_add,
      Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]
    ring
  rw [h, Complex.add_re, Complex.ofReal_re]

omit [DecidableEq n] in
/-- The inner product of two vectors as a sum over the coordinates. -/
private theorem line_inner_eq (y z : EuclideanSpace ℂ n) :
    inner ℂ y z = ∑ x, star (y x) * z x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Orthonormal eigenvectors numbered in the increasing order of the eigenvalues,
§69.2 [ss:limit:2]. -/
private theorem line_exists_eigenbasis {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    ∃ v : Fin (Fintype.card n) → n → ℂ,
      (∀ a b, ∑ x, star (v a x) * v b x = if a = b then 1 else 0) ∧
      ∀ k : Fin (Fintype.card n), M.mulVec (v k) = (level hM k : ℂ) • v k := by
  obtain ⟨e, he⟩ : ∃ e : Fin (Fintype.card n) ≃ n, ∀ k, hM.eigenvalues (e k) = level hM k := by
    refine ⟨Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin _)), fun k => ?_⟩
    have h1 : level hM k = hM.eigenvalues₀ k.rev := by
      unfold level
      rw [dite_eq_left k.isLt]
      exact congrArg _ (Fin.ext (by simp [Fin.val_rev]; omega))
    rw [h1]
    unfold Matrix.IsHermitian.eigenvalues
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, Fin.revPerm_apply]
  refine ⟨fun k => ⇑(hM.eigenvectorBasis (e k)), fun a b => ?_, fun k => ?_⟩
  · have h := orthonormal_iff_ite.1 hM.eigenvectorBasis.orthonormal (e a) (e b)
    rw [line_inner_eq] at h
    simpa only [e.injective.eq_iff] using h
  · rw [hM.mulVec_eigenvectorBasis, he]
    funext x
    simp [Complex.real_smul]

omit [DecidableEq n] in
/-- Eigenvectors at two different real eigenvalues are orthogonal. -/
private theorem line_orth {M : Matrix n n ℂ} (hM : M.IsHermitian) {v w : n → ℂ} {μ ν : ℝ}
    (hv : M.mulVec v = (μ : ℂ) • v) (hw : M.mulVec w = (ν : ℂ) • w) (h : μ ≠ ν) :
    ∑ x, star (v x) * w x = 0 := by
  have h1 : dotProduct (star v) (M.mulVec w) = dotProduct (star (M.mulVec v)) w := by
    rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hM.eq]
  have hstar : star ((μ : ℂ) • v) = (μ : ℂ) • star v := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  rw [hv, hw, hstar, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ((ν : ℂ) - μ) * dotProduct (star v) w = 0 := by rw [sub_mul, h1, sub_self]
  have h3 : (ν : ℂ) - μ ≠ 0 := sub_ne_zero.2 fun e => h (Complex.ofReal_injective e).symm
  exact (mul_eq_zero.1 h2).resolve_left h3

omit [DecidableEq n] in
/-- The form at a normalized eigenvector is the eigenvalue. -/
private theorem line_form_eigen {M : Matrix n n ℂ} {v : n → ℂ} {μ : ℝ}
    (hv : M.mulVec v = (μ : ℂ) • v) (h1 : ∑ x, star (v x) * v x = 1) :
    (∑ x, star (v x) * M.mulVec v x).re = μ := by
  have h : ∑ x, star (v x) * M.mulVec v x = (μ : ℂ) := by
    calc ∑ x, star (v x) * M.mulVec v x = (μ : ℂ) * ∑ x, star (v x) * v x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hv, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      _ = μ := by rw [h1, mul_one]
  rw [h, Complex.ofReal_re]

/-- A frame of the lowest `i` levels that is orthogonal to two given eigenvectors at the levels `i`
and `i + 1`, also when the levels coincide, §69.2 [ss:limit:2], item 3. -/
private theorem line_exists_lower_frame {M : Matrix n n ℂ} (hM : M.IsHermitian) {i : ℕ}
    (hi : i + 1 < Fintype.card n) (F G : n → ℂ) (eF : M.mulVec F = (level hM i : ℂ) • F)
    (eG : M.mulVec G = (level hM (i + 1) : ℂ) • G) :
    ∃ u : Fin i → n → ℂ, (∀ a b, ∑ x, star (u a x) * u b x = if a = b then 1 else 0) ∧
      (∀ a, ∑ x, star (u a x) * F x = 0) ∧ (∀ a, ∑ x, star (u a x) * G x = 0) ∧
      ∑ a, (∑ x, star (u a x) * M.mulVec (u a) x).re = lowSum hM i := by
  classical
  obtain ⟨v, hv, hev⟩ := line_exists_eigenbasis hM
  set lam := level hM i with hlam
  have hex : ∃ k, level hM k = lam := ⟨i, hlam.symm⟩
  obtain ⟨p, hp⟩ : ∃ p, p = Nat.find hex := ⟨_, rfl⟩
  have hpi : p ≤ i := hp ▸ Nat.find_min' hex hlam.symm
  have hlevp : level hM p = lam := hp ▸ Nat.find_spec hex
  have hlow : ∀ k < p, level hM k < lam := fun k hk =>
    lt_of_le_of_ne (hlam ▸ level_mono hM (by omega) (by omega)) (Nat.find_min hex (hp ▸ hk))
  -- the last index of the levels equal to `lam` that are used
  obtain ⟨r, hr⟩ : ∃ r, r = if level hM (i + 1) = lam then i + 1 else i := ⟨_, rfl⟩
  have hir : i ≤ r := by rw [hr]; split_ifs <;> omega
  have hri : r ≤ i + 1 := by rw [hr]; split_ifs <;> omega
  have hflat : ∀ k, p ≤ k → k ≤ r → level hM k = lam := by
    intro k hpk hkr
    rcases Nat.lt_or_ge i k with h | h
    · have hk : k = i + 1 := by omega
      by_cases h1 : level hM (i + 1) = lam
      · rw [hk, h1]
      · rw [ite_eq_right h1] at hr
        omega
    · exact le_antisymm (hlam ▸ level_mono hM h (by omega))
        (hlevp ▸ level_mono hM hpk (by omega))
  have hmN : ∀ j : Fin (r + 1 - p), p + (j : ℕ) < Fintype.card n := fun j => by omega
  let w : Fin (r + 1 - p) → EuclideanSpace ℂ n := fun j => WithLp.toLp 2 (v ⟨p + j, hmN j⟩)
  have hw : Orthonormal ℂ w := by
    refine orthonormal_iff_ite.2 fun a b => ?_
    rw [line_inner_eq]
    simp only [w]
    rw [hv]
    simp [Fin.ext_iff]
  set E := Submodule.span ℂ (Set.range w) with hEdef
  have hE : Module.finrank ℂ E = r + 1 - p := by
    rw [hEdef, finrank_span_eq_card hw.linearIndependent, Fintype.card_fin]
  obtain ⟨T, hT⟩ : ∃ T : Finset (EuclideanSpace ℂ n), T = if level hM (i + 1) = lam then
      {WithLp.toLp 2 F, WithLp.toLp 2 G} else {WithLp.toLp 2 F} := ⟨_, rfl⟩
  have hTcard : Module.finrank ℂ (Submodule.span ℂ (T : Set (EuclideanSpace ℂ n))) ≤
      r + 1 - i := by
    refine (finrank_span_finset_le_card T).trans ?_
    rw [hT, hr]
    split_ifs
    · exact Finset.card_le_two.trans (by omega)
    · rw [Finset.card_singleton]
      omega
  set E' := E ⊓ (Submodule.span ℂ (T : Set (EuclideanSpace ℂ n)))ᗮ with hE'
  have hdim : i - p ≤ Module.finrank ℂ E' := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq E
      (Submodule.span ℂ (T : Set (EuclideanSpace ℂ n)))ᗮ
    have h2 := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℂ (T : Set (EuclideanSpace ℂ n)))
    have h3 := Submodule.finrank_le (E ⊔ (Submodule.span ℂ (T : Set (EuclideanSpace ℂ n)))ᗮ)
    rw [← hE'] at h1
    omega
  let b := stdOrthonormalBasis ℂ E'
  let z : Fin (i - p) → EuclideanSpace ℂ n := fun j => (b (Fin.castLE hdim j)).val
  have hz : ∀ j k, inner ℂ (z j) (z k) = if j = k then 1 else 0 := by
    intro j k
    have h := orthonormal_iff_ite.1 b.orthonormal (Fin.castLE hdim j) (Fin.castLE hdim k)
    rw [Submodule.coe_inner] at h
    simpa only [z, (Fin.castLE_injective hdim).eq_iff] using h
  have hzT : ∀ j, ∀ y ∈ T, inner ℂ (z j) y = 0 := fun j y hy =>
    (Submodule.mem_orthogonal' _ _).1 (b (Fin.castLE hdim j)).property.2 y
      (Submodule.subset_span hy)
  have hzeig : ∀ j, M.mulVec (z j).ofLp = (lam : ℂ) • (z j).ofLp := by
    have hle : E ≤ Module.End.eigenspace (Matrix.toEuclideanLin M) (lam : ℂ) := by
      rw [hEdef, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, Matrix.toLpLin_apply]
      simp only [w]
      rw [hev, hflat _ (Nat.le_add_right _ _) (by omega), WithLp.toLp_smul]
    intro j
    have h := Module.End.mem_eigenspace_iff.1 (hle (b (Fin.castLE hdim j)).property.1)
    rw [Matrix.toLpLin_apply] at h
    exact congrArg WithLp.ofLp h
  have hzF : ∀ j, ∑ x, star (z j x) * F x = 0 := by
    intro j
    have h := hzT j (WithLp.toLp 2 F) (by rw [hT]; split_ifs <;> simp)
    rwa [line_inner_eq] at h
  have hzG : ∀ j, ∑ x, star (z j x) * G x = 0 := by
    intro j
    by_cases h : level hM (i + 1) = lam
    · have h' := hzT j (WithLp.toLp 2 G) (by rw [hT, ite_eq_left h]; simp)
      rwa [line_inner_eq] at h'
    · exact line_orth hM (hzeig j) eG (Ne.symm h)
  have hpN : ∀ k : Fin p, (k : ℕ) < Fintype.card n := fun k => by omega
  obtain ⟨q, ql, qr⟩ : ∃ q : Fin p ⊕ Fin (i - p) → n → ℂ,
      (∀ k, q (Sum.inl k) = v ⟨k, hpN k⟩) ∧ ∀ j, q (Sum.inr j) = (z j).ofLp :=
    ⟨Sum.elim (fun k => v ⟨k, hpN k⟩) fun j => (z j).ofLp, fun _ => rfl, fun _ => rfl⟩
  have hlowne : ∀ k : Fin p, level hM k ≠ lam := fun k => (hlow k k.isLt).ne
  have hq : ∀ a c, ∑ x, star (q a x) * q c x = if a = c then 1 else 0 := by
    rintro (k | j) (k' | j')
    · rw [ql, ql, hv]
      simp [Fin.ext_iff]
    · rw [ite_eq_right (by simp), ql, qr]
      exact line_orth hM (hev _) (hzeig j') (hlowne k)
    · rw [ite_eq_right (by simp), qr, ql]
      exact line_orth hM (hzeig j) (hev _) (hlowne k').symm
    · have h := hz j j'
      rw [line_inner_eq] at h
      simp only [qr, Sum.inr.injEq]
      exact h
  have hqF : ∀ a, ∑ x, star (q a x) * F x = 0 := by
    rintro (k | j)
    · rw [ql]
      exact line_orth hM (hev _) eF (hlowne k)
    · rw [qr]
      exact hzF j
  have hqG : ∀ a, ∑ x, star (q a x) * G x = 0 := by
    rintro (k | j)
    · have hmono : lam ≤ level hM (i + 1) := hlam ▸ level_mono hM (Nat.le_succ i) hi
      rw [ql]
      exact line_orth hM (hev _) eG ((hlow k k.isLt).trans_le hmono).ne
    · rw [qr]
      exact hzG j
  have hform : ∀ a, (∑ x, star (q a x) * M.mulVec (q a) x).re =
      Sum.elim (fun k : Fin p => level hM k) (fun _ : Fin (i - p) => lam) a := by
    rintro (k | j)
    · rw [ql]
      exact line_form_eigen (hev _) (by rw [hv]; simp)
    · have h := hz j j
      rw [line_inner_eq, ite_eq_left rfl] at h
      rw [qr]
      exact line_form_eigen (hzeig j) h
  have hsum : ∑ a, (∑ x, star (q a x) * M.mulVec (q a) x).re = lowSum hM i := by
    simp only [hform, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun k => level hM k), lowSum,
      ← Finset.sum_range_add_sum_Ico _ hpi]
    congr 1
    have hIco : ∀ k ∈ Finset.Ico p i, level hM k = lam := fun k hk => by
      rw [Finset.mem_Ico] at hk
      exact hflat k hk.1 (by omega)
    rw [Finset.sum_congr rfl hIco, Finset.sum_const, Nat.card_Ico]
  let e : Fin i ≃ Fin p ⊕ Fin (i - p) :=
    (finCongr (by omega : i = p + (i - p))).trans finSumFinEquiv.symm
  refine ⟨fun a => q (e a), fun a c => ?_, fun a => hqF _, fun a => hqG _, ?_⟩
  · rw [hq]
    simp only [e.injective.eq_iff]
  · rw [← hsum]
    exact Equiv.sum_comp e fun a => (∑ x, star (q a x) * M.mulVec (q a) x).re

omit [DecidableEq n] in
/-- One more orthonormal vector keeps a frame orthonormal. -/
private theorem line_cons_frame {j : ℕ} (u : Fin j → n → ℂ) (w : n → ℂ)
    (hu : ∀ a b, ∑ x, star (u a x) * u b x = if a = b then 1 else 0)
    (hw : ∑ x, star (w x) * w x = 1) (huw : ∀ a, ∑ x, star (u a x) * w x = 0) :
    ∀ a b, ∑ x, star ((Fin.cons w u : Fin (j + 1) → n → ℂ) a x) *
      (Fin.cons w u : Fin (j + 1) → n → ℂ) b x = if a = b then 1 else 0 := by
  have hwu : ∀ a, ∑ x, star (w x) * u a x = 0 := by
    intro a
    have h := congrArg star (huw a)
    rw [star_sum, star_zero] at h
    simpa only [star_mul', star_star, mul_comm] using h
  intro a b
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
  · simpa only [Fin.cons_zero, ite_true] using hw
  · simp only [Fin.cons_zero, Fin.cons_succ, ite_eq_right (Fin.succ_ne_zero b).symm]
    exact hwu b
  · simp only [Fin.cons_zero, Fin.cons_succ, ite_eq_right (Fin.succ_ne_zero a)]
    exact huw a
  · simp only [Fin.cons_succ, Fin.succ_inj]
    exact hu a b

/-- The sum of the lowest eigenvalues along a line lies below the affine function of a fixed frame,
§69.2 [ss:limit:2], item 3. -/
private theorem line_frame_le {K : Matrix n n ℂ} (hK : K.IsHermitian) (W a : n → ℝ) {j : ℕ}
    (u : Fin j → n → ℂ) (hu : ∀ a b, ∑ x, star (u a x) * u b x = if a = b then 1 else 0)
    (t : ℝ) :
    sumAt hK j (W + t • a) ≤
      (∑ c, (∑ x, star (u c x) * (addDiag K W).mulVec (u c) x).re) +
        t * ∑ c, ∑ x, a x * ‖u c x‖ ^ 2 := by
  refine (lowSum_le (addDiag_isHermitian hK (W + t • a)) u hu).trans_eq ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [line_form_addDiag, line_form_addDiag, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A differentiable function below an affine function that touches it has its slope. -/
private theorem line_deriv_eq {h : ℝ → ℝ} (hd : DifferentiableAt ℝ h 0) {d : ℝ}
    (hle : ∀ t, h t ≤ h 0 + t * d) : deriv h 0 = d := by
  have hmax : IsLocalMax (fun t => h t - t * d) 0 :=
    Filter.Eventually.of_forall fun t => by
      have := hle t
      simp only [zero_mul, sub_zero]
      linarith
  have hder : HasDerivAt (fun t => h t - t * d) (deriv h 0 - d) 0 :=
    hd.hasDerivAt.sub (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const d)
  exact sub_eq_zero.1 (hmax.hasDerivAt_eq_zero hder)

/-- The curvature of a function below the trial values of a rotated pair: the second-order term
`-S'' ≥ 2 c² / Δ` of §69.2 [ss:limit:2], item 3. -/
private theorem line_bend_ge {h : ℝ → ℝ} {E Δ b c : ℝ} (hΔ : 0 < Δ)
    (hle : ∀ t θ : ℝ, h t ≤ h 0 + t * E + Real.sin θ ^ 2 * (Δ + t * b) +
      Real.sin (2 * θ) * (t * c)) :
    ENNReal.ofReal (2 * c ^ 2 / Δ) ≤ bend h 0 := by
  set τ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hτ
  have hτ0 : ∀ m, 0 < τ m := fun m => by positivity
  have hτt : Filter.Tendsto τ Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun m => (hτ0 m).ne'⟩
  have hslope : ∀ k : ℝ, Filter.Tendsto (fun m => Real.sin (τ m * k) / τ m) Filter.atTop
      (nhds k) := by
    intro k
    have h1 : HasDerivAt (fun t : ℝ => Real.sin (t * k)) k 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const k).sin
    refine (h1.tendsto_slope_zero.comp hτt).congr fun m => ?_
    simp [div_eq_inv_mul]
  have hlim : Filter.Tendsto (fun m => 2 * c * (Real.sin (τ m * (2 * c / Δ)) / τ m) -
      2 * Δ * (Real.sin (τ m * (c / Δ)) / τ m) ^ 2) Filter.atTop (nhds (2 * c ^ 2 / Δ)) := by
    have h1 := ((hslope (2 * c / Δ)).const_mul (2 * c)).sub
      (((hslope (c / Δ)).pow 2).const_mul (2 * Δ))
    have e : 2 * c * (2 * c / Δ) - 2 * Δ * (c / Δ) ^ 2 = 2 * c ^ 2 / Δ := by
      field_simp
      ring
    rwa [e] at h1
  have hpt : ∀ m : ℕ, 2 * c * (Real.sin (τ m * (2 * c / Δ)) / τ m) -
      2 * Δ * (Real.sin (τ m * (c / Δ)) / τ m) ^ 2 ≤
      ((m : ℝ) + 1) ^ 2 * (2 * h 0 - h (0 + 1 / ((m : ℝ) + 1)) - h (0 - 1 / ((m : ℝ) + 1))) := by
    intro m
    have hp := hle (τ m) (-(τ m * (c / Δ)))
    have hm := hle (-(τ m)) (τ m * (c / Δ))
    have h2 : τ m * (2 * c / Δ) = 2 * (τ m * (c / Δ)) := by ring
    rw [mul_neg, Real.sin_neg, Real.sin_neg, neg_sq] at hp
    have hm1 : ((m : ℝ) + 1) = 1 / τ m := by simp [hτ]
    have ht : (1 : ℝ) / ((m : ℝ) + 1) = τ m := rfl
    rw [zero_add, zero_sub, ht, hm1, h2]
    have key : 2 * τ m * c * Real.sin (2 * (τ m * (c / Δ))) -
        2 * Δ * Real.sin (τ m * (c / Δ)) ^ 2 ≤ 2 * h 0 - h (τ m) - h (-(τ m)) := by
      linarith
    have hτm := hτ0 m
    calc 2 * c * (Real.sin (2 * (τ m * (c / Δ))) / τ m) -
          2 * Δ * (Real.sin (τ m * (c / Δ)) / τ m) ^ 2
        = (1 / τ m) ^ 2 * (2 * τ m * c * Real.sin (2 * (τ m * (c / Δ))) -
            2 * Δ * Real.sin (τ m * (c / Δ)) ^ 2) := by
          field_simp
      _ ≤ (1 / τ m) ^ 2 * (2 * h 0 - h (τ m) - h (-(τ m))) :=
          mul_le_mul_of_nonneg_left key (sq_nonneg _)
  unfold bend
  rw [← (ENNReal.tendsto_ofReal hlim).liminf_eq]
  exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun m =>
    ENNReal.ofReal_le_ofReal (hpt m))

omit [DecidableEq n] in
/-- The inner product of two real vectors, as complex vectors. -/
private theorem line_real_inner (r s : n → ℝ) :
    ∑ x, star (r x : ℂ) * (s x : ℂ) = ((∑ x, r x * s x : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]

/-- The derivatives of §69.2 [ss:limit:2], items 2 and 3, at every diagonal: a real orthonormal pair
of eigenvectors at two consecutive eigenvalues has signal at most the cost. For a positive gap this
is `-S'' ≥ 2 |⟨f, A g⟩|² / Δ`; for the gap zero the signal vanishes where the sums are
differentiable. -/
theorem pairSignal_le_gapCost {K : Matrix n n ℂ} (hK : K.IsHermitian) {i : ℕ}
    (hi : i + 1 < Fintype.card n) (a W f g : n → ℝ) (hf : ∑ x, f x ^ 2 = 1)
    (hg : ∑ x, g x ^ 2 = 1) (hfg : ∑ x, f x * g x = 0)
    (ef : (addDiag K W).mulVec (fun x => (f x : ℂ)) =
      (level (addDiag_isHermitian hK W) i : ℂ) • fun x => (f x : ℂ))
    (eg : (addDiag K W).mulVec (fun x => (g x : ℂ)) =
      (level (addDiag_isHermitian hK W) (i + 1) : ℂ) • fun x => (g x : ℂ)) :
    ENNReal.ofReal (pairSignal a f g) ≤ gapCost hK i a W := by
  unfold gapCost
  split_ifs with hd
  swap
  · exact le_top
  obtain ⟨h0, h1, h2⟩ := hd
  unfold LineDifferentiableAt at h0 h1 h2
  obtain ⟨u, hu, huF, huG, hsum⟩ := line_exists_lower_frame (addDiag_isHermitian hK W) hi
    (fun x => (f x : ℂ)) (fun x => (g x : ℂ)) ef eg
  set lam := level (addDiag_isHermitian hK W) i with hlam
  set mu := level (addDiag_isHermitian hK W) (i + 1) with hmu
  set D := ∑ c, ∑ x, a x * ‖u c x‖ ^ 2 with hD
  set Af := ∑ x, a x * f x ^ 2 with hAf
  set Ag := ∑ x, a x * g x ^ 2 with hAg
  set C := ∑ x, a x * f x * g x with hC
  have hff : ∑ x, f x * f x = 1 := by simpa only [sq] using hf
  have hgg : ∑ x, g x * g x = 1 := by simpa only [sq] using hg
  have hgf : ∑ x, g x * f x = 0 := by simpa only [mul_comm] using hfg
  -- the values of the three sums at the base point
  have s0 : sumAt hK i (W + (0 : ℝ) • a) = lowSum (addDiag_isHermitian hK W) i := by
    rw [zero_smul, add_zero, sumAt]
  have s1 : sumAt hK (i + 1) (W + (0 : ℝ) • a) =
      lowSum (addDiag_isHermitian hK W) i + lam := by
    rw [zero_smul, add_zero, sumAt, lowSum, lowSum, Finset.sum_range_succ, ← hlam]
  have s2 : sumAt hK (i + 2) (W + (0 : ℝ) • a) =
      lowSum (addDiag_isHermitian hK W) i + lam + mu := by
    rw [zero_smul, add_zero, sumAt, lowSum, lowSum, Finset.sum_range_succ, Finset.sum_range_succ,
      ← hlam, ← hmu]
  -- the rotated vector
  have hrot : ∀ θ t : ℝ, sumAt hK (i + 1) (W + t • a) ≤
      sumAt hK (i + 1) (W + (0 : ℝ) • a) + t * (D + Af) +
        Real.sin θ ^ 2 * ((mu - lam) + t * (Ag - Af)) + Real.sin (2 * θ) * (t * C) := by
    intro θ t
    set c := Real.cos θ with hcdef
    set s := Real.sin θ with hsdef
    have hcs : c ^ 2 + s ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq θ
    set F : n → ℂ := fun x => ((c * f x + s * g x : ℝ) : ℂ) with hF
    have hFF : ∑ x, star (F x) * F x = 1 := by
      rw [hF, line_real_inner]
      have e : ∑ x, (c * f x + s * g x) * (c * f x + s * g x) =
          c ^ 2 * (∑ x, f x * f x) + s ^ 2 * (∑ x, g x * g x) +
            2 * c * s * (∑ x, f x * g x) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [e, hff, hgg, hfg, mul_one, mul_one, mul_zero, add_zero, hcs, Complex.ofReal_one]
    have huFθ : ∀ b, ∑ x, star (u b x) * F x = 0 := by
      intro b
      have e : ∑ x, star (u b x) * F x = (c : ℂ) * (∑ x, star (u b x) * (f x : ℂ)) +
          (s : ℂ) * (∑ x, star (u b x) * (g x : ℂ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [hF, Complex.ofReal_add, Complex.ofReal_mul]
        ring
      rw [e, huF, huG, mul_zero, mul_zero, add_zero]
    have hFeq : F = (c : ℂ) • (fun x => (f x : ℂ)) + (s : ℂ) • fun x => (g x : ℂ) := by
      funext x
      simp [hF]
    have hMF : (addDiag K W).mulVec F =
        fun x => ((c * lam * f x + s * mu * g x : ℝ) : ℂ) := by
      rw [hFeq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ef, eg]
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul]
      ring
    have hQ : (∑ x, star (F x) * (addDiag K W).mulVec F x).re = lam + s ^ 2 * (mu - lam) := by
      rw [hMF, hF, line_real_inner, Complex.ofReal_re]
      have e : ∑ x, (c * f x + s * g x) * (c * lam * f x + s * mu * g x) =
          c ^ 2 * lam * (∑ x, f x * f x) + s ^ 2 * mu * (∑ x, g x * g x) +
            c * s * (lam + mu) * (∑ x, f x * g x) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [e, hff, hgg, hfg]
      linear_combination lam * hcs
    have hA : ∑ x, a x * ‖F x‖ ^ 2 = Af + s ^ 2 * (Ag - Af) + 2 * s * c * C := by
      have e : ∑ x, a x * ‖F x‖ ^ 2 = c ^ 2 * Af + s ^ 2 * Ag + 2 * s * c * C := by
        rw [hAf, hAg, hC, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hF, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        ring
      rw [e]
      linear_combination Af * hcs
    have h := line_frame_le hK W a (Fin.cons F u) (line_cons_frame u F hu hFF huFθ) t
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
    rw [hQ, hsum, hA, ← hD] at h
    rw [s1, Real.sin_two_mul, ← hsdef, ← hcdef]
    refine h.trans_eq ?_
    ring
  -- the three derivatives
  have d0 : deriv (fun t : ℝ => sumAt hK i (W + t • a)) 0 = D := by
    refine line_deriv_eq h0 fun t => ?_
    have h := line_frame_le hK W a u hu t
    rw [hsum, ← hD] at h
    rw [s0]
    exact h
  have d1 : deriv (fun t : ℝ => sumAt hK (i + 1) (W + t • a)) 0 = D + Af := by
    refine line_deriv_eq h1 fun t => ?_
    have h := hrot 0 t
    simpa using h
  have d2 : deriv (fun t : ℝ => sumAt hK (i + 2) (W + t • a)) 0 = D + Af + Ag := by
    refine line_deriv_eq h2 fun t => ?_
    have hfF : ∑ x, star (f x : ℂ) * (f x : ℂ) = 1 := by
      rw [line_real_inner, hff, Complex.ofReal_one]
    have hgG : ∑ x, star (g x : ℂ) * (g x : ℂ) = 1 := by
      rw [line_real_inner, hgg, Complex.ofReal_one]
    have hfr1 := line_cons_frame u (fun x => (f x : ℂ)) hu hfF huF
    have hg1 : ∀ b, ∑ x, star ((Fin.cons (fun x => (f x : ℂ)) u : Fin (i + 1) → n → ℂ) b x) *
        (g x : ℂ) = 0 := by
      intro b
      refine Fin.cases ?_ (fun b => ?_) b
      · simp only [Fin.cons_zero]
        rw [line_real_inner, hfg, Complex.ofReal_zero]
      · simp only [Fin.cons_succ]
        exact huG b
    have h := line_frame_le hK W a
      (Fin.cons (fun x => (g x : ℂ)) (Fin.cons (fun x => (f x : ℂ)) u))
      (line_cons_frame _ _ hfr1 hgG hg1) t
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
    have qf := line_form_eigen ef hfF
    have qg := line_form_eigen eg hgG
    have af : ∑ x, a x * ‖(f x : ℂ)‖ ^ 2 = Af := by
      simp only [hAf, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have ag : ∑ x, a x * ‖(g x : ℂ)‖ ^ 2 = Ag := by
      simp only [hAg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [qf, qg, hsum, af, ag, ← hD] at h
    rw [s2]
    refine h.trans_eq ?_
    ring
  have hderiv : lineDeriv ℝ (gapAt hK i) W a = Ag - Af := by
    have h : HasDerivAt (fun t : ℝ => sumAt hK (i + 2) (W + t • a) -
        2 * sumAt hK (i + 1) (W + t • a) + sumAt hK i (W + t • a))
        (D + Af + Ag - 2 * (D + Af) + D) 0 :=
      ((d2 ▸ h2.hasDerivAt).sub ((d1 ▸ h1.hasDerivAt).const_mul 2)).add (d0 ▸ h0.hasDerivAt)
    unfold lineDeriv gapAt
    rw [h.deriv]
    ring
  have hgap : gapAt hK i W = mu - lam := by
    rw [gapAt_eq, levelGap]
  have hsig : pairSignal a f g = (Ag - Af) ^ 2 + 4 * C ^ 2 := by
    unfold pairSignal
    rw [hAg, hAf, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
    rw [hC]
  rw [hderiv, hgap, hsig]
  have hmono : lam ≤ mu := level_mono (addDiag_isHermitian hK W) (Nat.le_succ i) hi
  rcases hmono.lt_or_eq with hpos | heq
  · have hΔ : 0 < mu - lam := sub_pos.2 hpos
    have hbend := line_bend_ge (h := fun t : ℝ => sumAt hK (i + 1) (W + t • a)) (E := D + Af)
      (b := Ag - Af) (c := C) hΔ fun t θ => hrot θ t
    rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    refine add_le_add le_rfl ?_
    have e : ENNReal.ofReal (4 * C ^ 2) =
        2 * ENNReal.ofReal (mu - lam) * ENNReal.ofReal (2 * C ^ 2 / (mu - lam)) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    rw [e]
    exact mul_le_mul_right hbend _
  · have hΔ : mu - lam = 0 := by rw [heq, sub_self]
    have hb : Ag - Af = 0 := by
      have h : deriv (fun t : ℝ => sumAt hK (i + 1) (W + t • a)) 0 = D + Af + (Ag - Af) := by
        refine line_deriv_eq h1 fun t => ?_
        have h := hrot (Real.pi / 2) t
        have e : 2 * (Real.pi / 2) = Real.pi := by ring
        rw [e, Real.sin_pi, Real.sin_pi_div_two, hΔ] at h
        refine h.trans_eq ?_
        ring
      rw [d1] at h
      linarith
    have hc : C = 0 := by
      have h : deriv (fun t : ℝ => sumAt hK (i + 1) (W + t • a)) 0 = D + Af + C := by
        refine line_deriv_eq h1 fun t => ?_
        have h := hrot (Real.pi / 4) t
        have e : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
        rw [e, Real.sin_pi_div_two, hΔ, hb] at h
        refine h.trans_eq ?_
        ring
      rw [d1] at h
      linarith
    have h0' : (Ag - Af) ^ 2 + 4 * C ^ 2 = 0 := by rw [hb, hc]; ring
    rw [h0', ENNReal.ofReal_zero]
    exact zero_le

/-- The standard Gaussian density is at most `0.4`. -/
private theorem line_gauss_le (t : ℝ) : gaussianPDFReal 0 1 t ≤ 0.4 := by
  unfold gaussianPDFReal
  have h1 : Real.exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    have := sq_nonneg (t - 0)
    simp only [NNReal.coe_one]
    linarith
  have h2 : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 0.4 := by
    rw [NNReal.coe_one, mul_one]
    refine inv_le_of_inv_le₀ (by norm_num) ?_
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [Real.pi_gt_d2]
  have h3 : 0 ≤ (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ := by positivity
  nlinarith

/-- A lower integral against the standard Gaussian measure is at most `0.4` times the Lebesgue
integral. -/
private theorem line_gauss_dom (F : ℝ → ℝ≥0∞) :
    ∫⁻ t, F t ∂gaussianReal 0 1 ≤ ENNReal.ofReal 0.4 * ∫⁻ t, F t := by
  have h1 : (gaussianReal 0 1 : Measure ℝ) ≤ ENNReal.ofReal 0.4 • volume := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, ← withDensity_const]
    exact withDensity_mono (Filter.Eventually.of_forall fun t =>
      ENNReal.ofReal_le_ofReal (line_gauss_le t))
  refine (lintegral_mono' h1 le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul]

/-- The Gaussian integral of the cost over the set of small gaps on a line,
§69.2 [ss:limit:2], item 3. It is unconditional in the line parameter. -/
theorem lintegral_gapCost_le {K : Matrix n n ℂ} (hK : K.IsHermitian) {i : ℕ}
    (hi : i + 1 < Fintype.card n) (a W : n → ℝ) {α ε : ℝ} (ha : ∀ x, |a x| ≤ α) (hε : 0 < ε) :
    ∫⁻ t in {t : ℝ | gapAt hK i (W + t • a) ≤ ε}, gapCost hK i a (W + t • a) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (16 * ε * ((i + 2 : ℕ) * α)) := by
  have hne : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have hα : 0 ≤ α := (abs_nonneg _).trans (ha hne.some)
  set L : ℝ := (i + 2 : ℕ) * α with hL
  let S : ℕ → ℝ → ℝ := fun j t => sumAt hK j (W + t • a)
  have hS : ∀ j ≤ i + 2,
      ConcaveOn ℝ Set.univ (S j) ∧ ∀ s t, |S j s - S j t| ≤ L * |s - t| := by
    intro j hj
    obtain ⟨h1, h2⟩ := lowSum_line hK (j := j) (by omega) W a ha
    refine ⟨h1, fun s t => (h2 s t).trans ?_⟩
    have : (j : ℝ) ≤ (i + 2 : ℕ) := by exact_mod_cast hj
    rw [hL]; gcongr
  have hLip : ∀ j ≤ i + 2, LipschitzWith (Real.toNNReal L) (S j) := fun j hj =>
    LipschitzWith.of_dist_le_mul fun s t => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact (hS j hj).2 s t
  have hG : ∀ t, gapAt hK i (W + t • a) = S (i + 2) t - 2 * S (i + 1) t + S i t := fun t => by
    simp only [gapAt, S]
  have hG' : (fun t => gapAt hK i (W + t • a)) =
      fun t => S (i + 2) t - 2 * S (i + 1) t + S i t := funext hG
  have hG0 : ∀ t, 0 ≤ S (i + 2) t - 2 * S (i + 1) t + S i t := fun t => by
    rw [← hG, gapAt_eq]
    exact sub_nonneg.2 (level_mono _ (by omega) hi)
  -- translation of the line
  have hline : ∀ (F : (n → ℝ) → ℝ) (t : ℝ),
      lineDeriv ℝ F (W + t • a) a = deriv (fun r => F (W + r • a)) t ∧
      (DifferentiableAt ℝ (fun r => F (W + r • a)) t →
        LineDifferentiableAt ℝ F (W + t • a) a) := by
    intro F t
    have e : (fun r : ℝ => F (W + t • a + r • a)) =
        fun r => (fun q => F (W + q • a)) (t + r) := by
      funext r; simp only [add_smul, add_assoc]
    constructor
    · unfold lineDeriv
      rw [e, deriv_comp_const_add (f := fun q => F (W + q • a)) t 0, add_zero]
    · intro h
      unfold LineDifferentiableAt
      rw [e]
      have h' : DifferentiableAt ℝ (fun q => F (W + q • a)) (t + 0) := by rwa [add_zero]
      exact h'.comp (0 : ℝ) ((differentiableAt_const t).add differentiableAt_id)
  have hbend : ∀ t,
      bend (fun r => sumAt hK (i + 1) (W + t • a + r • a)) 0 = bend (S (i + 1)) t := by
    intro t
    have e : (fun r : ℝ => sumAt hK (i + 1) (W + t • a + r • a)) =
        fun r => S (i + 1) (t + r) := by
      funext r; simp only [S, add_smul, add_assoc]
    rw [e]; unfold bend
    simp only [add_zero, zero_add, sub_eq_add_neg]
  have hae : ∀ᵐ t ∂gaussianReal 0 1, gapCost hK i a (W + t • a) =
      ENNReal.ofReal (deriv (fun r => S (i + 2) r - 2 * S (i + 1) r + S i r) t ^ 2) +
        2 * ENNReal.ofReal (S (i + 2) t - 2 * S (i + 1) t + S i t) * bend (S (i + 1)) t := by
    have hac : gaussianReal 0 1 ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
    filter_upwards [hac.ae_le (hLip i (by omega : i ≤ i + 2)).ae_differentiableAt_real,
      hac.ae_le (hLip (i + 1) (by omega : i + 1 ≤ i + 2)).ae_differentiableAt_real,
      hac.ae_le (hLip (i + 2) le_rfl).ae_differentiableAt_real] with t h0 h1 h2
    have h0' := (hline (sumAt hK i) t).2 h0
    have h1' := (hline (sumAt hK (i + 1)) t).2 h1
    have h2' := (hline (sumAt hK (i + 2)) t).2 h2
    unfold gapCost
    rw [ite_eq_left ⟨h0', h1', h2'⟩, (hline (gapAt hK i) t).1, hbend, hG', hG]
  have hset : MeasurableSet {t : ℝ | S (i + 2) t - 2 * S (i + 1) t + S i t ≤ ε} := by
    have c := fun j hj => (hLip j hj).continuous
    exact (isClosed_le (((c _ le_rfl).sub (continuous_const.mul (c (i + 1) (by omega)))).add
      (c i (by omega))) continuous_const).measurableSet
  have hbm : Measurable (bend (S (i + 1))) := measurable_bend (hLip (i + 1) (by omega)).continuous
  have hset' : {t : ℝ | gapAt hK i (W + t • a) ≤ ε} =
      {t : ℝ | S (i + 2) t - 2 * S (i + 1) t + S i t ≤ ε} := by
    simp only [hG]
  rw [hset']
  calc ∫⁻ t in {t | S (i + 2) t - 2 * S (i + 1) t + S i t ≤ ε},
          gapCost hK i a (W + t • a) ∂gaussianReal 0 1
      = ∫⁻ t in {t | S (i + 2) t - 2 * S (i + 1) t + S i t ≤ ε},
          (ENNReal.ofReal (deriv (fun r => S (i + 2) r - 2 * S (i + 1) r + S i r) t ^ 2) +
            2 * ENNReal.ofReal (S (i + 2) t - 2 * S (i + 1) t + S i t) * bend (S (i + 1)) t)
            ∂gaussianReal 0 1 := lintegral_congr_ae (ae_restrict_of_ae hae)
    _ ≤ ∫⁻ t in {t | S (i + 2) t - 2 * S (i + 1) t + S i t ≤ ε},
          (ENNReal.ofReal (deriv (fun r => S (i + 2) r - 2 * S (i + 1) r + S i r) t ^ 2) +
            2 * ENNReal.ofReal ε * bend (S (i + 1)) t) ∂gaussianReal 0 1 := by
        refine setLIntegral_mono' hset fun t ht => ?_
        gcongr
        exact ht
    _ = _ + ∫⁻ t in {t | S (i + 2) t - 2 * S (i + 1) t + S i t ≤ ε},
          2 * ENNReal.ofReal ε * bend (S (i + 1)) t ∂gaussianReal 0 1 :=
        lintegral_add_right _ (hbm.const_mul _)
    _ ≤ ENNReal.ofReal (13 * ε * L) + ENNReal.ofReal (3 * ε * L) := by
        refine add_le_add (lintegral_slope_le (hS i (by omega)).1 (hS (i + 1) (by omega)).1
          (hS (i + 2) le_rfl).1 (hS i (by omega)).2 (hS (i + 1) (by omega)).2
          (hS (i + 2) le_rfl).2 hG0 hε) ?_
        refine (setLIntegral_le_lintegral _ _).trans ((line_gauss_dom _).trans ?_)
        rw [lintegral_const_mul _ hbm]
        refine (mul_le_mul_right (mul_le_mul_right
          (lintegral_bend_le (hS (i + 1) (by omega)).1 (hS (i + 1) (by omega)).2) _) _).trans ?_
        have hL0 : 0 ≤ L := by positivity
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_nonneg hε.le hL0]
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end AndersonEdge
