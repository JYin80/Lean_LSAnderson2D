module

public import Anderson2D.Resp.Defs
public import Anderson2D.Resp.DiscardStep

/-!
# The discarded vectors

The spectral split of a patch, (30.9) [low:E:9] and the propagation of a discarded vector, §30.2.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Unif
open Filter
open scoped Topology ENNReal

noncomputable section

namespace Anderson2D.Resp

/-! ### The spectral split of a patch -/

/-- Polynomials that converge at every real point to the indicator of `(t, ∞)`. -/
private theorem discard_poly (t : ℝ) :
    ∃ p : ℕ → Polynomial ℝ, ∀ x : ℝ,
      Tendsto (fun k => (p k).eval x) atTop (𝓝 (if t < x then 1 else 0)) := by
  have hφ : ∀ k : ℕ, Continuous fun x : ℝ => min 1 (max 0 ((k : ℝ) * (x - t))) :=
    fun k => by fun_prop
  have h := fun k : ℕ => exists_polynomial_near_of_continuousOn (-(k : ℝ)) k
    (fun x => min 1 (max 0 ((k : ℝ) * (x - t)))) (hφ k).continuousOn (1 / ((k : ℝ) + 1))
    (by positivity)
  choose p hp using h
  refine ⟨p, fun x => ?_⟩
  have h1 : Tendsto (fun k : ℕ => min 1 (max 0 ((k : ℝ) * (x - t)))) atTop
      (𝓝 (if t < x then 1 else 0)) := by
    split_ifs with hx
    · refine tendsto_const_nhds.congr' ?_
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.2 hx)
      filter_upwards [this.eventually_ge_atTop 1] with k hk
      rw [max_eq_right (zero_le_one.trans hk), min_eq_left hk]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
      have : (k : ℝ) * (x - t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
      simp only [max_eq_left this, min_eq_right (zero_le_one' ℝ)]
  have h2 : Tendsto (fun k : ℕ => (p k).eval x - min 1 (max 0 ((k : ℝ) * (x - t)))) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |x|] with k hk
    rw [Real.norm_eq_abs]
    exact (hp k x ⟨by linarith [neg_abs_le x], (le_abs_self x).trans hk⟩).le
  simpa using h2.add h1

/-- `‖Av‖² = Re v*(A*A)v`. -/
private theorem discard_form {l : ℕ} [NeZero l] (A : Matrix (Site l) (Site l) ℂ)
    (v : Site l → ℂ) : l2sq (A *ᵥ v) = (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, dotProduct, Complex.re_sum, l2sq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The retained space at the restart node (§30.2): a projection measurable in the matrix, onto
the directions of `P_S` on which `M` exceeds `c`; its rank is at most `k` if the `(k+1)`-th
singular value of `MP_S` is at most `c`. -/
theorem resp_split (l : ℕ) [NeZero l] (S : Finset (Site l)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ Pr : Matrix (Site l) (Site l) ℂ → Matrix (Site l) (Site l) ℝ, Measurable Pr ∧
      ∀ M, IsProjOn S (Pr M) ∧ ((∀ x z, ((Mᴴ * M) x z).im = 0) →
        (∀ y, l2sq (M *ᵥ realVec (discVec S (Pr M) y)) ≤ c ^ 2) ∧
        ∀ k : ℕ, (Matrix.toEuclideanLin (M * projOn S)).singularValues k ≤ c →
          (Pr M).rank ≤ k) := by
  classical
  obtain ⟨p, hp⟩ := discard_poly (c ^ 2)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Matrix (Site l) (Site l) ℂ → Matrix (Site l) (Site l) ℝ,
      ∀ M a b, Γ M a b = if a ∈ S ∧ b ∈ S then ((Mᴴ * M) a b).re else 0 :=
    ⟨fun M => Matrix.of fun a b => if a ∈ S ∧ b ∈ S then ((Mᴴ * M) a b).re else 0,
      fun _ _ _ => rfl⟩
  have hH : ∀ M, (Γ M).IsHermitian := fun M => by
    refine Matrix.IsHermitian.ext fun a b => ?_
    rw [star_trivial, hΓ, hΓ]
    have h := (isHermitian_conjTranspose_mul_self M).apply a b
    have h' : ((Mᴴ * M) b a).re = ((Mᴴ * M) a b).re := by
      rw [← h, Complex.star_def, Complex.conj_re]
    rw [h']
    exact ite_congr (propext and_comm) (fun _ => rfl) fun _ => rfl
  set U : Matrix (Site l) (Site l) ℂ → Matrix (Site l) (Site l) ℝ := fun M =>
    ((hH M).eigenvectorUnitary : Matrix (Site l) (Site l) ℝ) with hUdef
  set ev : Matrix (Site l) (Site l) ℂ → Site l → ℝ := fun M => (hH M).eigenvalues with hevdef
  set χ : Matrix (Site l) (Site l) ℂ → Site l → ℝ := fun M i =>
    if c ^ 2 < ev M i then 1 else 0 with hχdef
  set Pr : Matrix (Site l) (Site l) ℂ → Matrix (Site l) (Site l) ℝ := fun M =>
    U M * diagonal (χ M) * (U M)ᵀ with hPrdef
  have hstar : ∀ M, star (U M) = (U M)ᵀ := fun M => by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hUU : ∀ M, (U M)ᵀ * U M = 1 := fun M => by
    rw [← hstar]
    exact Matrix.mem_unitaryGroup_iff'.1 (hH M).eigenvectorUnitary.property
  have hUU' : ∀ M, U M * (U M)ᵀ = 1 := fun M => by
    rw [← hstar]
    exact Matrix.mem_unitaryGroup_iff.1 (hH M).eigenvectorUnitary.property
  have hspec : ∀ M, Γ M = U M * diagonal (ev M) * (U M)ᵀ := fun M => by
    conv_lhs => rw [(hH M).spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← hstar]
    rfl
  have hconj : ∀ M (d e : Site l → ℝ), U M * diagonal d * (U M)ᵀ * (U M * diagonal e * (U M)ᵀ) =
      U M * diagonal (fun i => d i * e i) * (U M)ᵀ := fun M d e => by
    rw [← diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U M)ᵀ (U M), hUU, Matrix.one_mul]
  have haev : ∀ M (q : Polynomial ℝ), Polynomial.aeval (Γ M) q =
      U M * diagonal (fun i => q.eval (ev M i)) * (U M)ᵀ := by
    intro M q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      rw [map_add, h₁, h₂, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
      simp only [Polynomial.eval_add]
    | monomial m a =>
      have hpow : ∀ m : ℕ, Γ M ^ m = U M * diagonal (fun i => ev M i ^ m) * (U M)ᵀ := by
        intro m
        induction m with
        | zero => simp only [pow_zero, diagonal_one, Matrix.mul_one, hUU']
        | succ m ih =>
          rw [pow_succ, ih]
          conv_lhs => arg 2; rw [hspec M]
          rw [hconj]
          simp only [pow_succ]
      rw [Polynomial.aeval_monomial, hpow, ← Algebra.smul_def, ← Matrix.smul_mul,
        ← Matrix.mul_smul, ← diagonal_smul]
      simp only [Polynomial.eval_monomial]
      rfl
  have hentry : ∀ M (d : Site l → ℝ) a b,
      (U M * diagonal d * (U M)ᵀ) a b = ∑ i, U M a i * d i * U M b i := fun M d a b => by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_diagonal, transpose_apply]
  have hΓc : Continuous Γ := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    have h : Continuous fun M : Matrix (Site l) (Site l) ℂ => ((Mᴴ * M) a b).re :=
      Complex.continuous_re.comp
        ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_elem a b)
    have e : (fun M => Γ M a b) = fun M => if a ∈ S ∧ b ∈ S then ((Mᴴ * M) a b).re else 0 :=
      funext fun M => hΓ M a b
    change Continuous fun M => Γ M a b
    rw [e]
    split_ifs
    · exact h
    · exact continuous_const
  have hPrm : Measurable Pr := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    refine measurable_of_tendsto_metrizable (f := fun k M => (Polynomial.aeval (Γ M) (p k)) a b)
      (fun k => (((Polynomial.continuous_aeval (p k)).comp hΓc).matrix_elem a b).measurable) ?_
    refine tendsto_pi_nhds.2 fun M => ?_
    have e : ∀ k, (Polynomial.aeval (Γ M) (p k)) a b =
        ∑ i, U M a i * (p k).eval (ev M i) * U M b i := fun k => by rw [haev, hentry]
    have e' : Pr M a b = ∑ i, U M a i * χ M i * U M b i := hentry M (χ M) a b
    simp only [e, e']
    exact tendsto_finsetSum _ fun i _ => ((hp (ev M i)).const_mul _).mul_const _
  refine ⟨Pr, hPrm, fun M => ?_⟩
  have hsym : (Pr M)ᵀ = Pr M := by
    simp only [hPrdef, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  have hidem : Pr M * Pr M = Pr M := by
    simp only [hPrdef]
    rw [hconj]
    congr 2
    refine congrArg _ (funext fun i => ?_)
    simp only [hχdef]
    split_ifs <;> simp
  have hΓU : Γ M * U M = U M * diagonal (ev M) := by
    rw [hspec M, Matrix.mul_assoc (U M * diagonal (ev M)), hUU, Matrix.mul_one]
  have hvan : ∀ x ∉ S, ∀ i, c ^ 2 < ev M i → U M x i = 0 := by
    intro x hx i hi
    have h := congrFun (congrFun hΓU x) i
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_eq_zero fun y _ => by
      rw [hΓ, ite_eq_right (fun h => hx h.1), zero_mul]] at h
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact h'
    · exact absurd hi (by rw [h']; exact not_lt.2 (sq_nonneg c))
  have hsupp : ∀ x z, x ∉ S ∨ z ∉ S → Pr M x z = 0 := by
    intro x z h
    rw [show Pr M x z = ∑ i, U M x i * χ M i * U M z i from hentry M (χ M) x z]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : c ^ 2 < ev M i
    · rcases h with h | h
      · rw [hvan x h i hi, zero_mul, zero_mul]
      · rw [hvan z h i hi, mul_zero]
    · simp only [hχdef, ite_eq_right hi, mul_zero, zero_mul]
  refine ⟨⟨hsym, hidem, hsupp⟩, fun hreal => ?_⟩
  -- the complex forms of `Γ` and of the eigenbasis
  have hcomp : ∀ A B : Matrix (Site l) (Site l) ℝ,
      (A * B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) :=
    fun A B => Matrix.map_mul
  set Uc : Matrix (Site l) (Site l) ℂ := (U M).map (algebraMap ℝ ℂ) with hUc
  have hUcH : Ucᴴ = (U M)ᵀ.map (algebraMap ℝ ℂ) := by
    ext a b
    simp [hUc]
  have hUcU : Ucᴴ * Uc = 1 := by
    rw [hUcH, hUc, ← hcomp, hUU, Matrix.map_one _ (map_zero _) (map_one _)]
  have hΓcU : (Γ M).map (algebraMap ℝ ℂ) =
      Uc * diagonal (fun i => (ev M i : ℂ)) * Ucᴴ := by
    rw [hUcH, hspec M, hcomp, hcomp, diagonal_map (map_zero _), ← hUc]
    rfl
  have hquad : ∀ v : Site l → ℂ, (∀ x ∉ S, v x = 0) →
      l2sq (M *ᵥ v) = ∑ i, ev M i * ‖(Ucᴴ *ᵥ v) i‖ ^ 2 := by
    intro v hv
    have h1 : star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) =
        star v ⬝ᵥ ((Γ M).map (algebraMap ℝ ℂ) *ᵥ v) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ S
      · congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b ∈ S
        · have : (Γ M).map (algebraMap ℝ ℂ) a b = (Mᴴ * M) a b := by
            rw [map_apply, hΓ, ite_eq_left ⟨ha, hb⟩]
            exact Complex.ext (Complex.ofReal_re _) (by rw [hreal]; exact Complex.ofReal_im _)
          exact congrArg (· * v b) this.symm
        · rw [hv b hb, mul_zero, mul_zero]
      · rw [Pi.star_apply, hv a ha, star_zero, zero_mul, zero_mul]
    have h2 : star v ⬝ᵥ ((Γ M).map (algebraMap ℝ ℂ) *ᵥ v) =
        star (Ucᴴ *ᵥ v) ⬝ᵥ (diagonal (fun i => (ev M i : ℂ)) *ᵥ (Ucᴴ *ᵥ v)) := by
      rw [hΓcU, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
        conjTranspose_conjTranspose]
    rw [discard_form, h1, h2, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hunit : ∀ v : Site l → ℂ, l2sq (Ucᴴ *ᵥ v) = l2sq v := by
    intro v
    have hUUc : Uc * Ucᴴ = 1 := by
      rw [hUcH, hUc, ← hcomp, hUU', Matrix.map_one _ (map_zero _) (map_one _)]
    rw [discard_form, conjTranspose_conjTranspose, hUUc, one_mulVec, dotProduct, Complex.re_sum,
      l2sq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  constructor
  · -- the norm clause
    intro y
    set u : Site l → ℝ := discVec S (Pr M) y with hu
    have huS : ∀ x ∉ S, u x = 0 := fun x hx => by
      rw [hu, discVec, ite_eq_right (fun h : x = y ∧ y ∈ S => hx (h.1 ▸ h.2)),
        hsupp x y (Or.inl hx), sub_zero]
    have hPu : Pr M *ᵥ u = 0 := by
      funext x
      have e : (Pr M *ᵥ u) x =
          (∑ z, Pr M x z * if z = y ∧ y ∈ S then 1 else 0) - (Pr M * Pr M) x y := by
        rw [Matrix.mul_apply, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ => by rw [hu, discVec, mul_sub]
      rw [e, hidem, Pi.zero_apply]
      by_cases hy : y ∈ S
      · simp [hy]
      · simp [hy, hsupp x y (Or.inr hy)]
    have hu1 : ∑ x, u x ^ 2 ≤ 1 := by
      have hPyy : ∑ x, Pr M x y ^ 2 = Pr M y y := by
        conv_rhs => rw [← hidem, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sq]
        congr 1
        exact congrFun (congrFun hsym x) y ▸ rfl
      have h0 : 0 ≤ Pr M y y := hPyy ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
      by_cases hy : y ∈ S
      · have e : ∀ x, u x ^ 2 = (if x = y then 1 - 2 * Pr M x y else 0) + Pr M x y ^ 2 := by
          intro x
          rw [hu, discVec]
          by_cases hx : x = y
          · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left hx]
            ring
          · rw [ite_eq_right (fun h : x = y ∧ y ∈ S => hx h.1), ite_eq_right hx]
            ring
        rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ y, ite_eq_left (Finset.mem_univ y), hPyy]
        linarith
      · have e : ∀ x, u x ^ 2 = 0 := fun x => by
          rw [hu, discVec, ite_eq_right (fun h : x = y ∧ y ∈ S => hy h.2), hsupp x y (Or.inr hy),
            sub_zero, zero_pow two_ne_zero]
        rw [Finset.sum_eq_zero fun x _ => e x]
        exact zero_le_one
    have hrv : ∀ x ∉ S, realVec u x = 0 := fun x hx => by
      simp [realVec, huS x hx]
    set a : Site l → ℂ := Ucᴴ *ᵥ realVec u with ha
    have haz : ∀ i, c ^ 2 < ev M i → a i = 0 := by
      intro i hi
      have h1 : diagonal (χ M) * (U M)ᵀ = (U M)ᵀ * Pr M := by
        simp only [hPrdef, ← Matrix.mul_assoc]
        rw [hUU, Matrix.one_mul]
      have h2 : χ M i * ((U M)ᵀ *ᵥ u) i = 0 := by
        have h3 := congrArg (fun A => (A *ᵥ u) i) h1
        simp only [← mulVec_mulVec, hPu, mulVec_zero, mulVec_diagonal, Pi.zero_apply] at h3
        exact h3
      rw [show χ M i = 1 from ite_eq_left hi, one_mul] at h2
      have h4 : a i = (algebraMap ℝ ℂ) (((U M)ᵀ *ᵥ u) i) := by
        rw [ha, hUcH, RingHom.map_mulVec]
        rfl
      rw [h4, h2, map_zero]
    have hsum : ∑ i, ‖a i‖ ^ 2 ≤ 1 := by
      have h := hunit (realVec u)
      rw [← ha] at h
      unfold l2sq at h
      rw [h]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) hu1
      rw [realVec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hquad _ hrv, ← ha]
    have hle : ∀ i, ev M i * ‖a i‖ ^ 2 ≤ c ^ 2 * ‖a i‖ ^ 2 := by
      intro i
      by_cases hi : c ^ 2 < ev M i
      · rw [haz i hi, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (not_lt.1 hi) (sq_nonneg _)
    calc ∑ i, ev M i * ‖a i‖ ^ 2 ≤ ∑ i, c ^ 2 * ‖a i‖ ^ 2 := Finset.sum_le_sum fun i _ => hle i
      _ = c ^ 2 * ∑ i, ‖a i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ c ^ 2 * 1 := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = c ^ 2 := mul_one _
  · -- the rank clause
    intro k hk
    by_contra hcon
    set Dc : Matrix (Site l) (Site l) ℂ := diagonal fun i => (χ M i : ℂ) with hDc
    have hrank : (Uc * Dc).rank = (Pr M).rank := by
      have hdetc : IsUnit Uc.det := isUnit_det_of_left_inverse hUcU
      have hdet : IsUnit (U M).det := isUnit_det_of_left_inverse (hUU M)
      have hdett : IsUnit ((U M)ᵀ).det := by rwa [det_transpose]
      have h1 : (Pr M).rank = (diagonal (χ M)).rank := by
        simp only [hPrdef]
        rw [rank_mul_eq_left_of_isUnit_det _ _ hdett, rank_mul_eq_right_of_isUnit_det _ _ hdet]
      rw [h1, rank_mul_eq_right_of_isUnit_det _ _ hdetc, hDc, rank_diagonal, rank_diagonal]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
        rw [ne_eq, ne_eq, Complex.ofReal_eq_zero])
    set V : Submodule ℂ (EuclideanSpace ℂ (Site l)) :=
      LinearMap.range (toEuclideanLin (Uc * Dc)) with hV
    have hVdim : Module.finrank ℂ V = (Pr M).rank := by
      rw [← hrank]
      exact (Matrix.rank_eq_finrank_range_toLin _ (PiLp.basisFun 2 ℂ (Site l))
        (PiLp.basisFun 2 ℂ (Site l))).symm
    set T := toEuclideanLin (M * projOn S) with hT
    obtain ⟨W, hWdim, hW⟩ := TwoGauss.singularValues_exists_le T k
    have hne : V ⊓ W ≠ ⊥ := by
      intro h
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
      rw [h, finrank_bot, add_zero] at h1
      have h2 := Submodule.finrank_le (V ⊔ W)
      omega
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hne
    obtain ⟨hvV, hvW⟩ := Submodule.mem_inf.1 hv
    obtain ⟨w, hw⟩ := hvV
    set a : Site l → ℂ := fun i => (χ M i : ℂ) * w.ofLp i with ha
    have hva : v.ofLp = Uc *ᵥ a := by
      rw [← hw]
      change (Uc * Dc) *ᵥ w.ofLp = Uc *ᵥ a
      rw [← mulVec_mulVec]
      refine congrArg _ (funext fun i => ?_)
      rw [hDc, mulVec_diagonal]
    have haz : ∀ i, ¬ c ^ 2 < ev M i → a i = 0 := fun i hi => by
      simp only [ha, hχdef, ite_eq_right hi, Complex.ofReal_zero, zero_mul]
    have haU : Ucᴴ *ᵥ v.ofLp = a := by
      rw [hva, mulVec_mulVec, hUcU, one_mulVec]
    have hvS : ∀ x ∉ S, v.ofLp x = 0 := by
      intro x hx
      rw [hva]
      refine Finset.sum_eq_zero fun i _ => ?_
      change Uc x i * a i = 0
      by_cases hi : c ^ 2 < ev M i
      · rw [hUc, map_apply, hvan x hx i hi, map_zero, zero_mul]
      · rw [haz i hi, mul_zero]
    have hTv : ‖T v‖ ^ 2 = ∑ i, ev M i * ‖a i‖ ^ 2 := by
      have h1 : ‖T v‖ ^ 2 = l2sq (M *ᵥ v.ofLp) := by
        have h2 : (T v).ofLp = M *ᵥ v.ofLp := by
          change (M * projOn S) *ᵥ v.ofLp = M *ᵥ v.ofLp
          rw [← mulVec_mulVec]
          refine congrArg _ (funext fun x => ?_)
          rw [projOn, mulVec_diagonal]
          by_cases hx : x ∈ S
          · rw [ite_eq_left hx, one_mul]
          · rw [ite_eq_right hx, hvS x hx, mul_zero]
        rw [EuclideanSpace.norm_sq_eq, h2]
        rfl
      rw [h1, hquad _ hvS, haU]
    have hvn : ‖v‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
      have h := hunit v.ofLp
      rw [haU] at h
      rw [EuclideanSpace.norm_sq_eq]
      exact h.symm
    obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      apply hv0
      apply WithLp.ofLp_injective
      rw [hva, show a = 0 from funext h, mulVec_zero, WithLp.ofLp_zero]
    have hlt : c ^ 2 * ‖v‖ ^ 2 < ‖T v‖ ^ 2 := by
      rw [hTv, hvn, Finset.mul_sum]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
      · by_cases hi : c ^ 2 < ev M i
        · exact mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)
        · rw [haz i hi, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
      · have hi : c ^ 2 < ev M i₀ := by
          by_contra hi
          exact hi₀ (haz i₀ hi)
        exact mul_lt_mul_of_pos_right hi (by positivity)
    have hle : ‖T v‖ ≤ c * ‖v‖ :=
      (hW v hvW).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
    have := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow] at this
    exact absurd this (not_le.2 hlt)

/-! ### The fourth norm on a patch -/

/-- (30.9) [low:E:9]: `f ≤ 𝔪 max y⁻¹ ‖Gv‖²_∞ r` on a vector supported in `S`. -/
theorem fourth_init {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {S : Finset (Site l)} {c : ℝ} (hc : LogCapLe d c) (v : Site l → ℂ)
    (hv : ∀ x ∉ S, v x = 0) :
    Fq d v ≤ d.m * Real.exp (3 * c) * S.card * l2sq v * Rq d v := by
  obtain ⟨-, hm, hβ, hroot, -⟩ := hd
  have hy : ∀ a, 0 < d.y a := fun a => hroot.2.2 a
  set w := d.G *ᵥ v with hw
  have hnorm : ∀ a, ‖((Rmat d * d.G) *ᵥ v) a‖ ^ 2 = d.β * d.y a * ‖w a‖ ^ 2 := fun a => by
    rw [← mulVec_mulVec, ← hw, Rmat, mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (mul_nonneg hβ.le (hy a).le)]
  have hF : Fq d v = d.m * d.β * ∑ a, ‖w a‖ ^ 4 := by
    unfold Fq fourthC
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show ‖((Rmat d * d.G) *ᵥ v) a‖ ^ 4 = (‖((Rmat d * d.G) *ᵥ v) a‖ ^ 2) ^ 2 by ring, hnorm]
    unfold RespData.mass RespData.h
    have := (hy a).ne'
    have := hm.ne'
    have := hβ.ne'
    field_simp
  have hR : Rq d v = d.β * ∑ a, d.y a * ‖w a‖ ^ 2 := by
    unfold Rq l2sq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hnorm, mul_assoc]
  have hylow : ∀ a, 1 ≤ Real.exp c * d.y a := fun a => by
    have h1 : 1 / d.y a ≤ Real.exp c :=
      le_trans (le_trans (le_add_of_nonneg_left (norm_nonneg _))
        (le_trans (le_max_left _ _) (le_max_right _ _))) (hc a a a)
    rwa [div_le_iff₀ (hy a)] at h1
  have hG : ∀ a x, ‖d.G a x‖ ≤ Real.exp c := fun a x =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hc x a x)
  set N : ℝ := Real.exp c ^ 2 * S.card * l2sq v with hN
  have hN0 : 0 ≤ N := by
    have : 0 ≤ l2sq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hwN : ∀ a, ‖w a‖ ^ 2 ≤ N := fun a => by
    have h1 : ‖w a‖ ≤ Real.exp c * ∑ x ∈ S, ‖v x‖ := by
      have e : w a = ∑ x ∈ S, d.G a x * v x :=
        (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by
          rw [hv x hx, mul_zero]).symm
      rw [e, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hG a x) (norm_nonneg _)
    have h2 : (∑ x ∈ S, ‖v x‖) ^ 2 ≤ S.card * l2sq v := by
      refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
    calc ‖w a‖ ^ 2 ≤ (Real.exp c * ∑ x ∈ S, ‖v x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = Real.exp c ^ 2 * (∑ x ∈ S, ‖v x‖) ^ 2 := mul_pow _ _ _
      _ ≤ Real.exp c ^ 2 * (S.card * l2sq v) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = N := by rw [hN, mul_assoc]
  have h4 : ∑ a, ‖w a‖ ^ 4 ≤ N * (Real.exp c * ∑ a, d.y a * ‖w a‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have e : ‖w a‖ ^ 4 = ‖w a‖ ^ 2 * ‖w a‖ ^ 2 := by ring
    rw [e]
    refine mul_le_mul (hwN a) ?_ (sq_nonneg _) hN0
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) (hylow a)
  have he : Real.exp (3 * c) = Real.exp c ^ 2 * Real.exp c := by
    rw [← pow_succ, ← Real.exp_natCast_mul]
    norm_num
  calc Fq d v ≤ d.m * d.β * (N * (Real.exp c * ∑ a, d.y a * ‖w a‖ ^ 2)) := by
        rw [hF]
        exact mul_le_mul_of_nonneg_left h4 (mul_nonneg hm.le hβ.le)
    _ = d.m * Real.exp (3 * c) * S.card * l2sq v * Rq d v := by
        rw [hR, he, hN]
        ring

/-! ### The propagation of a discarded vector -/

/-- The propagation of `r = ‖RGv‖²` for one discarded vector (§30.2, the claim after (30.9)), from
any initial bounds `r ≤ B₀`, `f ≤ h₀B₀²` at the node `j0`: outside probability `V^{−D}`, `r ≤
B₀e^{θT}` up to `T`, for `C_a𝔪^{−1/2} ≤ θ ≤ 1` and `C_a ≤ θ²T`. -/
def DiscardStmt : Prop :=
  ∀ (gp : GuardPar) (aH D : ℝ), 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac → 0 < D →
    ∃ h₀ Ca cvol : ℝ, 0 < h₀ ∧ 1 ≤ Ca ∧ 0 < cvol ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j0 jT : ℕ) (A : Set (GridSpace (Site l) n Ωs))
      (v : GridSpace (Site l) n Ωs → Site l → ℝ) (B₀ θ : ℝ),
      RunHyps r gp aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ → r.AliveBefore τ →
      MeasurableSet[gridPast (r.k₀ + j0)] A → Measurable[gridPast (r.k₀ + j0)] v → j0 ≤ jT →
      ((l : ℝ) ^ 2) ^ (-(2 : ℝ)) ≤ B₀ → Ca * Real.sqrt r.γ ≤ θ → θ ≤ 1 → Ca ≤ θ ^ 2 * r.t jT →
      (∀ ω ∈ A, j0 < τ ω ∧ l2sq (realVec (v ω)) ≤ 1 ∧ Rq (r.dat ω j0) (realVec (v ω)) ≤ B₀ ∧
        Fq (r.dat ω j0) (realVec (v ω)) ≤ h₀ * B₀ ^ 2) →
      CondFail l (gridMeasure P) A {ω | ∃ j, j0 ≤ j ∧ j ≤ jT ∧ j < τ ω ∧
        B₀ * Real.exp (θ * r.t jT) < Rq (r.dat ω j) (realVec (v ω))} D

set_option maxHeartbeats 1000000 in
-- one proof: the two processes `f/(r + B₀)²` and `log(r + B₀)` share the stopped run
/-- The propagation of a discarded vector, §30.2. -/
theorem discard_prop : DiscardStmt := by
  intro gp aH D hgp hD
  obtain ⟨Cs₁, hCs₁, hgR⟩ := dynamics_genR gp hgp
  obtain ⟨Cs₂, hCs₂, hgF⟩ := dynamics_genF gp hgp
  obtain ⟨c, hc, a₀, a, C₀, hcaps⟩ := dynamics_caps gp.q ⟨hgp.1.le, hgp.2.1⟩ aH
  obtain ⟨C, hCdef⟩ : ∃ C, C = max (max Cs₁ Cs₂) 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hCdef]; exact le_max_right _ _
  have hC0 : 0 < C := by linarith
  have hCs1C : Cs₁ ≤ C := by rw [hCdef]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hCs2C : Cs₂ ≤ C := by rw [hCdef]; exact (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨H, hHdef⟩ : ∃ H, H = 32 * C ^ 2 := ⟨_, rfl⟩
  have hH32 : 32 ≤ H := by
    have : 1 ≤ C ^ 2 := one_le_pow₀ hC1
    rw [hHdef]; linarith
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  obtain ⟨cvol, hcv⟩ : ∃ cvol, cvol = 1 / (5120 * C * H * (D + 6)) := ⟨_, rfl⟩
  have hD6 : 0 < D + 6 := by linarith
  have hcv0 : 0 < cvol := by rw [hcv]; positivity
  refine ⟨1, 8 * C, cvol, one_pos, by linarith, hcv0,
    max a₀ 0 + 4 * max a 0 + 2, fun AF hAF => ?_⟩
  obtain ⟨N0r, hratio⟩ := ratio_noCrossing
  obtain ⟨C1, hC1def⟩ : ∃ C1, C1 = max C₀ 1 := ⟨_, rfl⟩
  have hC11 : 1 ≤ C1 := by rw [hC1def]; exact le_max_right _ _
  refine ⟨max N0r (max (2 / c) (max (4 * C1) (max (110592 * C1 ^ 4) (max (64 * D ^ 2) 16)))), ?_⟩
  intro l _ n Ωs _ P _ r Ng τ j0 jT A v B₀ θ hRH hvol hτ hAl hA hv hj hB0 hθ hθ1 hθT hstart
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμ
  unfold CondFail
  by_cases hAe : A = ∅
  · rw [hAe, Set.empty_inter, measure_empty]
    exact zero_le
  have hRH' := hRH
  obtain ⟨hgpr, hB, hz, hBase, hGS, hE, hgn⟩ := hRH'
  obtain ⟨hγ0, hγ1, hγV, hN0, hVNg, hmesh, hx1, htrunc, hxNg⟩ := hGS
  -- sizes
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := by rw [hVdef]; exact one_le_pow₀ hl1
  have hV0 : 0 < V := by linarith
  rw [← hVdef] at hγV hVNg ⊢
  obtain ⟨p, hpdef⟩ : ∃ p, p = pVol l := ⟨_, rfl⟩
  have hpV' : p = 1 + Real.log V := by rw [hpdef, hVdef]; rfl
  have hp1 : 1 ≤ p := by
    have := Real.log_nonneg hV1
    linarith
  have hpV : p ≤ V := by
    have := Real.log_le_sub_one_of_pos hV0
    linarith
  have hNN : max (2 / c) (max (4 * C1) (max (110592 * C1 ^ 4) (max (64 * D ^ 2) 16))) ≤ Ng :=
    (le_max_right _ _).trans hN0
  have hNr : N0r ≤ Ng := (le_max_left _ _).trans hN0
  have hNc : 2 / c ≤ Ng := (le_max_left _ _).trans hNN
  have hNC : 4 * C1 ≤ Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hNN
  have hNC4 : 110592 * C1 ^ 4 ≤ Ng :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hNN
  have hND : 64 * D ^ 2 ≤ Ng :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hNN
  have hN16 : 16 ≤ Ng :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hNN
  have hNg1 : 1 ≤ Ng := by linarith
  have hNg0 : 0 < Ng := by linarith
  have hpN : p ≤ Ng := hpV.trans hVNg
  have hAF0 : 0 ≤ AF := by
    have := le_max_right a₀ 0
    have := le_max_right a 0
    linarith
  have hγp : r.γ * p ≤ cvol := by
    rw [← hpdef, le_div_iff₀ hγ0] at hvol
    linarith
  have hγc : r.γ ≤ cvol := by
    refine le_trans ?_ hγp
    exact le_mul_of_one_le_right hγ0.le hp1
  have hsγ : 0 ≤ Real.sqrt r.γ := Real.sqrt_nonneg _
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ
  set T := r.t jT with hTdef
  have hT0 : 0 ≤ T := chain_time_nonneg _ _
  have hTp : T ≤ p := by
    rw [hpdef]
    exact (i9_time_le_end r.g _).trans hgn
  have hθθ : θ ^ 2 * T ≤ θ * T := by
    refine mul_le_mul_of_nonneg_right ?_ hT0
    rw [sq]
    exact mul_le_of_le_one_left hθ0 hθ1
  have hθT8 : 8 * C ≤ θ * T := hθT.trans hθθ
  have hθT8' : 8 ≤ θ * T := le_trans (by linarith) hθT8
  have hCγ : C * Real.sqrt r.γ ≤ θ / 8 := by linarith
  have hγcv : r.γ ≤ 1 / (5120 * C * H * (D + 6)) := hcv ▸ hγc
  have hγH : r.γ ≤ 1 / (320 * C * H) := by
    refine hγcv.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have : 320 * C * H * 1 ≤ 5120 * C * H * (D + 6) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hC0.le)
        hH0.le) (by linarith) zero_le_one (by positivity)
    linarith
  have hγs : Real.sqrt r.γ ≤ 1 / (64 * C) := by
    rw [Real.sqrt_le_left (by positivity)]
    refine hγcv.trans ?_
    rw [div_pow, one_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : 1 ≤ C ^ 2 := one_le_pow₀ hC1
    have h2 : C * H * (D + 6) = 32 * C ^ 3 * (D + 6) := by rw [hHdef]; ring
    have h3 : C ^ 2 * 1 ≤ C ^ 2 * C := mul_le_mul_of_nonneg_left hC1 (sq_nonneg _)
    have h4 : C ^ 3 * 6 ≤ C ^ 3 * (D + 6) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h5 : 5120 * C * H * (D + 6) = 5120 * (C * H * (D + 6)) := by ring
    rw [h5, h2]
    nlinarith
  have hpγ : p * (5120 * C * H * (D + 6)) * r.γ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hγp.trans_eq hcv)
      (show 0 ≤ 5120 * C * H * (D + 6) by positivity)
    rw [mul_one_div_cancel (by positivity)] at h
    linarith
  -- the start node
  obtain ⟨ω₀, hω₀⟩ := Set.ne_empty_iff_nonempty.1 hAe
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = r.k₀ + j0 := ⟨_, rfl⟩
  have hk₀n : k₀ ≤ n := by
    have h1 := (hstart ω₀ hω₀).1
    have h2 := hτ.2 ω₀
    omega
  rw [← hk₀] at hA hv
  have hk : ∀ i, k₀ + i = r.k₀ + (j0 + i) := fun i => by rw [hk₀, add_assoc]
  -- the processes
  set θv : GridSpace (Site l) n Ωs →
      {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ) :=
    fun ω => (⟨r.H0 ω, hB.2 ω⟩, realVec (v ω)) with hθv
  clear_value θv
  have hθm : Measurable[gridPast k₀] θv := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
    rw [hθv]
    have h1 : Measurable r.H0 := hB.1.mono (gridPast_mono (by omega)) le_rfl
    have h2 : Measurable fun ω => realVec (v ω) :=
      Measurable.of_eval fun a => Complex.measurable_ofReal.comp ((measurable_pi_apply a).comp hv)
    exact h1.subtype_mk.prodMk h2
  set R : {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ) →
      (Site l → ℝ) × ℝ → ℝ := fun q z => Rq (stateData' q.1.val r.E r.γ z) q.2 with hRdef
  set F : {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ) →
      (Site l → ℝ) × ℝ → ℝ := fun q z => Fq (stateData' q.1.val r.E r.γ z) q.2 with hFdef
  clear_value R F
  have hRv : ∀ ω, R (θv ω) = fun z => Rq (stateData' (r.H0 ω) r.E r.γ z) (realVec (v ω)) :=
    fun ω => by rw [hRdef, hθv]
  have hFv : ∀ ω, F (θv ω) = fun z => Fq (stateData' (r.H0 ω) r.E r.γ z) (realVec (v ω)) :=
    fun ω => by rw [hFdef, hθv]
  obtain ⟨hRm, hFm⟩ := discard_meas (l := l) r.E r.γ hγ0
  have hR0 : ∀ q z, 0 ≤ R q z := fun q z => by
    rw [hRdef]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF0 : ∀ q z, 0 ≤ F q z := fun q z => by
    rw [hFdef]
    exact Finset.sum_nonneg fun a _ => div_nonneg (by positivity)
      (mul_nonneg (div_nonneg (mul_pos hγ0 (Real.exp_pos _)).le (one_div_pos.2 hγ0).le)
        (sq_nonneg _))
  have hB00 : 0 < B₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by rw [← hVdef]; exact hV0) _) hB0
  set ΦY : {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ) →
      (Site l → ℝ) × ℝ → ℝ := fun q z => F q z / (H * (R q z + B₀) ^ 2) with hΦY
  set ΦL : {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ) →
      (Site l → ℝ) × ℝ → ℝ := fun q z => Real.log (R q z + B₀) with hΦL
  clear_value ΦY ΦL
  have eY : ∀ ω, ΦY (θv ω) = fun p => F (θv ω) p / (H * (R (θv ω) p + B₀) ^ 2) :=
    fun ω => by rw [hΦY]
  have eL : ∀ ω, ΦL (θv ω) = fun p => Real.log (R (θv ω) p + B₀) := fun ω => by rw [hΦL]
  have hΦYm : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ)) ×
      ((Site l → ℝ) × ℝ) => ΦY q.1 q.2 := by
    simp only [hΦY, hRdef, hFdef]
    exact hFm.div (measurable_const.mul ((hRm.add_const _).pow_const 2))
  have hΦLm : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ)) ×
      ((Site l → ℝ) × ℝ) => ΦL q.1 q.2 := by
    simp only [hΦL, hRdef]
    exact Real.measurable_log.comp (hRm.add_const _)
  set Z : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ := fun i ω => (r.st ω (j0 + i)).2 with hZdef
  set s : ℕ → ℝ := fun i => r.t (j0 + i) with hsdef
  clear_value Z s
  have hsk : ∀ i, s i = gridTime r.g (k₀ + i) := fun i => by
    simp only [hsdef]
    rw [hk]
    rfl
  have hs00 : ∀ i, 0 ≤ s i := fun i => by
    rw [hsk]
    exact chain_time_nonneg _ _
  have hRdat : ∀ ω m, R (θv ω) (Z m ω, s m) = Rq (r.dat ω (j0 + m)) (realVec (v ω)) :=
    fun ω m => by
      rw [hRv, hZdef, hsdef]
      rfl
  have hFdat : ∀ ω m, F (θv ω) (Z m ω, s m) = Fq (r.dat ω (j0 + m)) (realVec (v ω)) :=
    fun ω m => by
      rw [hFv, hZdef, hsdef]
      rfl
  have hsk' : ∀ i, s (i + 1) = gridTime r.g (k₀ + i + 1) := fun i => by
    rw [hsk]
    rfl
  have hZm : ∀ i, Measurable[gridPast (k₀ + i)] (Z i) := fun i => by
    rw [hZdef, hk]
    exact (run_adapted gp aH D l n Ωs r Ng _ AF (fun _ _ => 0) (j0 + i) hRH measurable_const).1
  set Y : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω => ΦY (θv ω) (Z i ω, s i) with hYdef
  clear_value Y
  have hYm : ∀ i, Measurable[gridPast (k₀ + i)] (Y i) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + i)
    rw [hYdef]
    exact hΦYm.comp ((hθm.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).prodMk
      ((hZm i).prodMk measurable_const))
  set τ' : GridSpace (Site l) n Ωs → ℕ := fun ω => min (τ ω) jT - j0 with hτ'
  clear_value τ'
  have hτ'm : ∀ i, MeasurableSet[gridPast (k₀ + i)] {ω | τ' ω ≤ i} := fun i => by
    have e : {ω | τ' ω ≤ i} = {ω | τ ω ≤ j0 + i} ∪ {_ω | jT ≤ j0 + i} := by
      ext ω
      simp only [hτ', Set.mem_ofPred_eq, Set.mem_union]
      omega
    rw [e, hk]
    exact (hτ.1 (j0 + i)).union (MeasurableSet.const _)
  have hτ'n : ∀ ω, k₀ + τ' ω ≤ n := fun ω => by
    have := hτ.2 ω
    simp only [hτ']
    omega
  set G : ℕ → Set (GridSpace (Site l) n Ωs) := fun i =>
    {ω | i < τ' ω ∧ ∀ i' ≤ i, Y i' ω < 1} with hGdef
  clear_value G
  have hGmem : ∀ i ω, ω ∈ G i ↔ i < τ' ω ∧ ∀ i' ≤ i, Y i' ω < 1 := fun i ω => by
    rw [hGdef]
    exact Iff.rfl
  have hGm : ∀ i, MeasurableSet[gridPast (k₀ + i)] (G i) := fun i => by
    have e : G i = {ω | τ' ω ≤ i}ᶜ ∩ ⋂ i' ∈ Finset.range (i + 1), {ω | Y i' ω < 1} := by
      ext ω
      rw [hGmem]
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_le,
        Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    rw [e]
    refine (hτ'm i).compl.inter (MeasurableSet.biInter (Set.to_countable _) fun i' hi' => ?_)
    have hle : i' ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
    exact (gridPast_mono (by omega : k₀ + i' ≤ k₀ + i)) _
      (measurableSet_lt (hYm i') measurable_const)
  -- the node quantities
  have hnode : ∀ i, 0 ≤ s (i + 1) - s i ∧ s (i + 1) - s i ≤ Ng ^ (-(2 * AF + 36)) ∧
      0 ≤ r.g.stepVarN r.γ (k₀ + i) ∧ r.g.stepVarN r.γ (k₀ + i) ≤ s (i + 1) - s i ∧
      r.g.stepVarN r.γ (k₀ + i) ≤ remVar r.γ (s i) * (s (i + 1) - s i) ∧
      |r.g.stepVarN r.γ (k₀ + i) - remVar r.γ (s i) * (s (i + 1) - s i)| ≤
        r.γ * (s (i + 1) - s i) ^ 2 := by
    intro i
    have hs0 : 0 ≤ s i := hs00 i
    have hβ0 : 0 < remVar r.γ (s i) := mul_pos hγ0 (Real.exp_pos _)
    have hβγ : remVar r.γ (s i) ≤ r.γ :=
      mul_le_of_le_one_right hγ0.le (Real.exp_le_one_iff.2 (neg_nonpos.2 hs0))
    have hM0 : 0 ≤ Ng ^ (-(2 * AF + 36)) := Real.rpow_nonneg hNg0.le _
    by_cases hkn : k₀ + i < n
    swap
    · have hv : r.g.stepVarN r.γ (k₀ + i) = 0 := by simp [GridNodes.stepVarN, hkn]
      have hΔ : s (i + 1) - s i = 0 := by
        have : gridTime r.g (k₀ + i + 1) = gridTime r.g (k₀ + i) := by
          unfold gridTime
          congr 1
          ext
          simp only
          omega
        rw [hsk', hsk, this, sub_self]
      rw [hv, hΔ]
      exact ⟨le_rfl, hM0, le_rfl, le_rfl, by simp, by simp⟩
    obtain ⟨hlt, hstepM⟩ := i9_step r.g hkn
    have hΔ0 : 0 ≤ s (i + 1) - s i := by rw [hsk', hsk]; linarith
    have hΔM : s (i + 1) - s i ≤ Ng ^ (-(2 * AF + 36)) := by
      rw [hsk', hsk]; exact hstepM.trans hmesh
    have hΔ1 : s (i + 1) - s i ≤ 1 :=
      hΔM.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))
    have hv : r.g.stepVarN r.γ (k₀ + i) =
        remVar r.γ (s i) * (1 - Real.exp (-(s (i + 1) - s i))) := by
      have e : r.g.stepVarN r.γ (k₀ + i) = remVar r.γ (s i) - remVar r.γ (s (i + 1)) := by
        have e1 : gridTime r.g (k₀ + i + 1) = r.g.time (⟨k₀ + i, hkn⟩ : Fin n).succ := by
          unfold gridTime
          congr 1
          ext
          simp only [Fin.val_succ]
          omega
        have e0 : gridTime r.g (k₀ + i) = r.g.time (⟨k₀ + i, hkn⟩ : Fin n).castSucc := by
          unfold gridTime
          congr 1
          ext
          simp only [Fin.val_castSucc]
          omega
        rw [hsk', hsk, e0, e1]
        simp [GridNodes.stepVarN, hkn, GridNodes.stepVar]
      rw [e]
      unfold remVar
      rw [show -s (i + 1) = -s i + -(s (i + 1) - s i) by ring, Real.exp_add]
      ring
    have he1 : 0 ≤ 1 - Real.exp (-(s (i + 1) - s i)) := by
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 hΔ0)
      linarith
    have he2 : 1 - Real.exp (-(s (i + 1) - s i)) ≤ s (i + 1) - s i := by
      linarith [Real.add_one_le_exp (-(s (i + 1) - s i))]
    have hv0 : 0 ≤ r.g.stepVarN r.γ (k₀ + i) := by rw [hv]; exact mul_nonneg hβ0.le he1
    have hvβ : r.g.stepVarN r.γ (k₀ + i) ≤ remVar r.γ (s i) * (s (i + 1) - s i) := by
      rw [hv]
      exact mul_le_mul_of_nonneg_left he2 hβ0.le
    refine ⟨hΔ0, hΔM, hv0, hvβ.trans ?_, hvβ, ?_⟩
    · exact mul_le_of_le_one_left hΔ0 (hβγ.trans hγ1)
    · rw [hv]
      have h := Real.abs_exp_sub_one_sub_id_le (x := -(s (i + 1) - s i))
        (by rw [abs_neg, abs_of_nonneg hΔ0]; exact hΔ1)
      have e : remVar r.γ (s i) * (1 - Real.exp (-(s (i + 1) - s i))) -
          remVar r.γ (s i) * (s (i + 1) - s i) =
          -(remVar r.γ (s i) * (Real.exp (-(s (i + 1) - s i)) - 1 - -(s (i + 1) - s i))) := by
        ring
      rw [e, abs_neg, abs_mul, abs_of_pos hβ0]
      rw [neg_sq] at h
      exact mul_le_mul hβγ h (abs_nonneg _) hγ0.le
  -- the caps on `G i`
  obtain ⟨K, hKdef⟩ : ∃ K, K = C1 * V ^ max a 0 := ⟨_, rfl⟩
  have hVa1 : 1 ≤ V ^ max a 0 := Real.one_le_rpow hV1 (le_max_right _ _)
  have hK1 : 1 ≤ K := by
    rw [hKdef]
    exact one_le_mul_of_one_le_of_one_le hC11 hVa1
  obtain ⟨K', hK'def⟩ : ∃ K', K' = 110592 * K ^ 4 := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := by rw [hK'def]; positivity
  have hK'N : K' ≤ Ng ^ AF := by
    have h1 : V ^ max a 0 ≤ Ng ^ max a 0 := Real.rpow_le_rpow hV0.le hVNg (le_max_right _ _)
    have h2 : K ^ 4 ≤ C1 ^ 4 * (Ng ^ max a 0) ^ 4 := by
      rw [hKdef, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 4) (by positivity)
    have h3 : K' ≤ Ng * (Ng ^ max a 0) ^ 4 := by
      rw [hK'def]
      calc 110592 * K ^ 4 ≤ 110592 * (C1 ^ 4 * (Ng ^ max a 0) ^ 4) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 110592 * C1 ^ 4 * (Ng ^ max a 0) ^ 4 := by ring
        _ ≤ Ng * (Ng ^ max a 0) ^ 4 := mul_le_mul_of_nonneg_right hNC4 (by positivity)
    have h4 : Ng * (Ng ^ max a 0) ^ 4 = Ng ^ (1 + max a 0 * 4) := by
      rw [Real.rpow_add hNg0, Real.rpow_one, Real.rpow_mul hNg0.le]
      norm_cast
    refine h3.trans (h4.le.trans (Real.rpow_le_rpow_of_exponent_le hNg1 ?_))
    have := le_max_right a₀ 0
    linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min (c * V ^ (-a₀) / 2) (1 / (4 * K)) := ⟨_, rfl⟩
  have hρN : Ng ^ (-AF) ≤ ρ := by
    have hinv : ∀ e : ℝ, 0 ≤ e → Ng⁻¹ * (Ng ^ e)⁻¹ = Ng ^ (-(1 + e)) := fun e _ => by
      rw [Real.rpow_neg hNg0.le, Real.rpow_add hNg0, Real.rpow_one, mul_inv]
    have hcN : Ng⁻¹ ≤ c / 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hNg0 two_pos]
      rw [div_le_iff₀ hc] at hNc
      linarith
    rw [hρdef]
    refine le_min ?_ ?_
    · have h1 : Ng ^ (-(1 + max a₀ 0)) ≤ c * V ^ (-a₀) / 2 := by
        have h2 : (Ng ^ max a₀ 0)⁻¹ ≤ V ^ (-a₀) := by
          have h3 : V ^ a₀ ≤ Ng ^ max a₀ 0 :=
            (Real.rpow_le_rpow_of_exponent_le hV1 (le_max_left _ _)).trans
              (Real.rpow_le_rpow hV0.le hVNg (le_max_right _ _))
          rw [Real.rpow_neg hV0.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hV0 _) h3
        rw [← hinv _ (le_max_right _ _)]
        calc Ng⁻¹ * (Ng ^ max a₀ 0)⁻¹ ≤ c / 2 * V ^ (-a₀) :=
              mul_le_mul hcN h2 (inv_nonneg.2 (Real.rpow_nonneg hNg0.le _)) (by positivity)
          _ = c * V ^ (-a₀) / 2 := by ring
      refine le_trans (Real.rpow_le_rpow_of_exponent_le hNg1 ?_) h1
      have := le_max_right a 0
      linarith
    · have h1 : Ng ^ (-(1 + max a 0)) ≤ 1 / (4 * K) := by
        rw [← hinv _ (le_max_right _ _), ← mul_inv, one_div]
        refine inv_anti₀ (by positivity) ?_
        rw [hKdef, ← mul_assoc]
        exact mul_le_mul hNC (Real.rpow_le_rpow hV0.le hVNg (le_max_right _ _))
          (Real.rpow_nonneg hV0.le _) hNg0.le
      refine le_trans (Real.rpow_le_rpow_of_exponent_le hNg1 ?_) h1
      have := le_max_right a₀ 0
      have := le_max_right a 0
      linarith
  have hgood : ∀ i, ∀ ω ∈ G i, k₀ + i < n ∧
      (r.st ω (j0 + i)).1 = true ∧ (r.st ω (j0 + i)).2 ∈ r.guard ω (r.k₀ + (j0 + i)) := by
    intro i ω hω
    have h1 : i < τ' ω := ((hGmem i ω).1 hω).1
    have h2 : j0 + i < τ ω := by
      simp only [hτ'] at h1
      omega
    have h3 := hτ.2 ω
    exact ⟨by omega, hAl ω (j0 + i) h2⟩
  have hguard : ∀ i, ∀ ω ∈ G i, (Z i ω) ∈ respGuardSet' (r.H0 ω) r.E r.γ gp.q gp.J gp.Ac gp.KV
      gp.K40 ((l : ℝ) ^ 2) 40 r.g (k₀ + i) := fun i ω hω => by
    rw [← hgpr, hk, hZdef]
    exact (hgood i ω hω).2.2
  have hcap : ∀ i, ∀ ω ∈ G i,
      JointCap (ΦY (θv ω)) (Z i ω) (s i) ρ K' ∧ JointCap (ΦL (θv ω)) (Z i ω) (s i) ρ K' := by
    intro i ω hω
    have hg := hguard i ω hω
    have hgc : CappedPt (r.H0 ω) r.E r.γ gp.q V (Z i ω) (s i) := by
      rw [hsk, hVdef]
      exact ⟨hg.1, hg.2.1.1, hg.2.2⟩
    have hs0 : 0 ≤ s i := hs00 i
    have hsV : s i ≤ 1 + Real.log V := by
      rw [← hpV', hpdef, hsk]
      exact (i9_time_le_end r.g _).trans hgn
    obtain ⟨jR, jF, -, -⟩ := hcaps l (r.H0 ω) r.E r.γ V (s i) (Z i ω) (realVec (v ω))
      (hVdef ▸ hBase ω) hE hγ0 hγ1 hV1 hγV (le_of_eq hVdef.symm) hs0 hsV hgc
    have hCK : C₀ * V ^ a ≤ K := by
      rw [hKdef]
      exact mul_le_mul (hC1def ▸ le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_le hV1 (le_max_left _ _)) (Real.rpow_nonneg hV0.le _)
        (by linarith)
    have hρ0 : 0 < c * V ^ (-a₀) := mul_pos hc (Real.rpow_pos_of_pos hV0 _)
    have jR' : JointCap (R (θv ω)) (Z i ω) (s i) (c * V ^ (-a₀)) (K * R (θv ω) (Z i ω, s i)) := by
      have h0 := hR0 (θv ω) (Z i ω, s i)
      rw [hRv] at h0 ⊢
      exact fun z' s' h1 h2 => ⟨(jR z' s' h1 h2).1, fun m hm => ((jR z' s' h1 h2).2 m hm).trans
        (mul_le_mul_of_nonneg_right hCK h0)⟩
    have jF' : JointCap (F (θv ω)) (Z i ω) (s i) (c * V ^ (-a₀))
        (K * R (θv ω) (Z i ω, s i) ^ 2) := by
      rw [hRv, hFv]
      exact fun z' s' h1 h2 => ⟨(jF z' s' h1 h2).1, fun m hm => ((jF z' s' h1 h2).2 m hm).trans
        (mul_le_mul_of_nonneg_right hCK (sq_nonneg _))⟩
    have hX : F (θv ω) (Z i ω, s i) ≤ H * (R (θv ω) (Z i ω, s i) + B₀) ^ 2 := by
      have h1 : Y i ω < 1 := ((hGmem i ω).1 hω).2 i le_rfl
      have h2 : 0 < R (θv ω) (Z i ω, s i) + B₀ := by linarith [hR0 (θv ω) (Z i ω, s i)]
      simp only [hYdef, hΦY] at h1
      rw [div_lt_one (by positivity)] at h1
      exact h1.le
    rw [hρdef, hK'def, eY, eL]
    exact discard_caps (R (θv ω)) (F (θv ω)) (Z i ω) (s i) _ K B₀ H hρ0 hK1 hB00 hH1 jR' jF'
      (hR0 _ _) (hF0 _) hX
  have hρstep : ∀ i, k₀ + i < n → s (i + 1) - s i ≤ ρ ∧
      Real.sqrt (r.g.stepVarN r.γ (k₀ + i)) * r.x ≤ ρ := by
    intro i _
    obtain ⟨hΔ0, hΔM, hv0, hvΔ, -, -⟩ := hnode i
    constructor
    · refine hΔM.trans (le_trans ?_ hρN)
      exact Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
    · have h1 : Real.sqrt (r.g.stepVarN r.γ (k₀ + i)) ≤ Ng ^ (-(AF + 18)) := by
        rw [Real.sqrt_le_left (Real.rpow_nonneg hNg0.le _), ← Real.rpow_natCast (Ng ^ _) 2,
          ← Real.rpow_mul hNg0.le]
        refine (hvΔ.trans hΔM).trans_eq ?_
        congr 1
        push_cast
        ring
      have h2 : r.x ≤ Ng := by nlinarith
      refine le_trans (mul_le_mul h1 h2 (by linarith) (Real.rpow_nonneg hNg0.le _)) ?_
      refine le_trans ?_ hρN
      rw [← Real.rpow_add_one hNg0.ne']
      exact Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)
  have hstep : ∀ Φ : {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ) →
      (Site l → ℝ) × ℝ → ℝ, ∀ i, ∀ ω ∈ G i, JointCap (Φ (θv ω)) (Z i ω) (s i) ρ K' →
      k₀ + i < n ∧ JointCap (Φ (θv ω)) (Z i ω) (s i) ρ K' ∧ 0 ≤ s (i + 1) - s i ∧
        s (i + 1) - s i ≤ ρ ∧ Real.sqrt (r.g.stepVarN r.γ (k₀ + i)) * r.x ≤ ρ :=
    fun Φ i ω hω hJ => ⟨(hgood i ω hω).1, hJ, (hnode i).1,
      (hρstep i (hgood i ω hω).1).1, (hρstep i (hgood i ω hω).1).2⟩
  have hvar : ∀ j, 0 ≤ r.g.stepVarN r.γ j := fun j => by
    unfold GridNodes.stepVarN
    split_ifs with h
    · unfold GridNodes.stepVar remVar
      have := (r.g.strictMono (Fin.castSucc_lt_succ (i := ⟨j, h⟩))).le
      exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg this)) hγ0.le)
    · exact le_rfl
  have hβ0 : ∀ i, 0 ≤ remVar r.γ (s i) := fun i => (mul_pos hγ0 (Real.exp_pos _)).le
  obtain ⟨aY, ddY, haYm, hddYm, hddY0, hddYb, -, haYg, herrY⟩ :=
    discard_step (ρ := ρ) (K := K') (x := r.x) (γ := r.γ) P r.g k₀ θv hθm ΦY hΦYm Z hZm s G hGm
      hx1 hK'0 hvar (fun i ω hω => hstep ΦY i ω hω (hcap i ω hω).1)
      (fun i _ => (hnode i).2.2.2.2.2) hβ0
  obtain ⟨aL, ddL, haLm, hddLm, hddL0, hddLb, haL0, haLg, herrL⟩ :=
    discard_step (ρ := ρ) (K := K') (x := r.x) (γ := r.γ) P r.g k₀ θv hθm ΦL hΦLm Z hZm s G hGm
      hx1 hK'0 hvar (fun i ω hω => hstep ΦL i ω hω (hcap i ω hω).2)
      (fun i _ => (hnode i).2.2.2.2.2) hβ0
  -- the error of a step
  have hcard : (Fintype.card (Site l) : ℝ) = V := by
    rw [hVdef]
    simp [Site, ZMod.card, sq]
  have hcard1 : 1 ≤ Fintype.card (Site l) := Fintype.card_pos
  have herr : ∀ i, k₀ + i < n →
      K' * (s (i + 1) - s i) ^ 2 +
        Real.sqrt (r.g.stepVarN r.γ (k₀ + i)) * (Fintype.card (Site l) : ℝ) *
          (K' * (s (i + 1) - s i)) * r.x +
        K' * ((Fintype.card (Site l) : ℝ) ^ (3 / 2 : ℝ) *
            r.g.stepVarN r.γ (k₀ + i) ^ (3 / 2 : ℝ) / 2 +
          r.g.stepVarN r.γ (k₀ + i) * gaussTail (Fintype.card (Site l)) r.x) +
        r.g.stepVarN r.γ (k₀ + i) / 2 *
          ((Fintype.card (Site l) : ℝ) * K' * (s (i + 1) - s i)) +
        r.γ * (s (i + 1) - s i) ^ 2 / 2 * ((Fintype.card (Site l) : ℝ) * K') ≤
      6 * (s (i + 1) - s i) * Ng ^ (-5 : ℝ) := by
    intro i hkn
    obtain ⟨hΔ0, hΔM, hv0, hvΔ, -, -⟩ := hnode i
    have hgT := discard_gT (d := Fintype.card (Site l)) (n := n) (Ng := Ng) (x := r.x) (AF := AF)
      (D := D) (by omega) hcard1 (by rw [hcard]; exact hVNg) hx1 hxNg htrunc
    have hgT0 : 0 ≤ gaussTail (Fintype.card (Site l)) r.x := by
      unfold gaussTail
      have : 0 ≤ r.x := by linarith
      positivity
    exact discard_err hNg1 hAF0 hΔ0 hΔM hv0 hvΔ hγ1 (by exact_mod_cast hcard1)
      (by rw [hcard]; exact hVNg) (by linarith) hxNg hgT0 hgT hK'0 hK'N
  have hsum : ∀ m, ∑ i ∈ Finset.range m, (s (i + 1) - s i) = s m - s 0 := fun m =>
    Finset.sum_range_sub s m
  have hsT : ∀ m, j0 + m ≤ jT → s m - s 0 ≤ T := fun m hm => by
    have h1 : s m ≤ T := by
      rw [hsdef, hTdef]
      exact chain_time_mono r.g (by omega)
    have h2 : 0 ≤ s 0 := hs00 0
    linarith
  have hsp : ∀ m, s m - s 0 ≤ p := fun m => by
    have h1 : s m ≤ p := by
      rw [hpdef, hsk]
      exact (i9_time_le_end r.g _).trans hgn
    have h2 : 0 ≤ s 0 := hs00 0
    linarith
  -- the drift and the bracket on `G i`
  have hfacts : ∀ i, ∀ ω ∈ G i,
      deriv (fun t => ΦY (θv ω) (Z i ω, t)) (s i) +
          remVar r.γ (s i) / 2 * laplacianAt (fun Z' => ΦY (θv ω) (Z', s i)) (Z i ω) ≤
        1 / 2 * (1 / 4 - Y i ω) ∧
      deriv (fun t => ΦL (θv ω) (Z i ω, t)) (s i) +
          remVar r.γ (s i) / 2 * laplacianAt (fun Z' => ΦL (θv ω) (Z', s i)) (Z i ω) ≤
        C * Real.sqrt r.γ ∧
      remVar r.γ (s i) * ∑ y, (fderiv ℝ (fun Z' => ΦY (θv ω) (Z', s i)) (Z i ω)
          (Pi.single y 1)) ^ 2 ≤ 10 * C * r.γ * H ∧
      remVar r.γ (s i) * ∑ y, (fderiv ℝ (fun Z' => ΦL (θv ω) (Z', s i)) (Z i ω)
          (Pi.single y 1)) ^ 2 ≤ C * r.γ * H := by
    intro i ω hω
    have hg := hguard i ω hω
    have hJ := (hcap i ω hω)
    have hreal : ∀ y, (realVec (v ω) y).im = 0 := fun y => Complex.ofReal_im _
    have hgRi := hgR l n (r.H0 ω) r.E r.γ r.g (k₀ + i) (Z i ω) (realVec (v ω)) (hB.2 ω) hγ0 hγ1
      hg hreal
    have hgFi := hgF l n (r.H0 ω) r.E r.γ r.g (k₀ + i) (Z i ω) (realVec (v ω)) (hB.2 ω) hγ0 hγ1
      hg hreal
    rw [← hsk] at hgRi hgFi
    -- the smoothness at the node
    have hs0 : 0 ≤ s i := hs00 i
    have hsV : s i ≤ 1 + Real.log V := by
      rw [← hpV', hpdef, hsk]
      exact (i9_time_le_end r.g _).trans hgn
    have hgc : CappedPt (r.H0 ω) r.E r.γ gp.q V (Z i ω) (s i) := by
      rw [hsk, hVdef]
      exact ⟨hg.1, hg.2.1.1, hg.2.2⟩
    obtain ⟨jR, jF, -, -⟩ := hcaps l (r.H0 ω) r.E r.γ V (s i) (Z i ω) (realVec (v ω))
      (hVdef ▸ hBase ω) hE hγ0 hγ1 hV1 hγV (le_of_eq hVdef.symm) hs0 hsV hgc
    have hρ0 : 0 ≤ c * V ^ (-a₀) := (mul_pos hc (Real.rpow_pos_of_pos hV0 _)).le
    have hRat : ContDiffAt ℝ 3 (R (θv ω)) (Z i ω, s i) := by
      rw [hRv]
      exact (jR (Z i ω) (s i) (by rw [sub_self, norm_zero]; exact hρ0)
        (by rw [sub_self, abs_zero]; exact hρ0)).1
    have hFat : ContDiffAt ℝ 3 (F (θv ω)) (Z i ω, s i) := by
      rw [hFv]
      exact (jF (Z i ω) (s i) (by rw [sub_self, norm_zero]; exact hρ0)
        (by rw [sub_self, abs_zero]; exact hρ0)).1
    have hRn := hR0 (θv ω) (Z i ω, s i)
    have hFn := hF0 (θv ω) (Z i ω, s i)
    have hRB : 0 < R (θv ω) (Z i ω, s i) + B₀ := by linarith
    obtain ⟨sYt, sLt, sYg, sLg, sYl, sLl⟩ := discard_slices (R (θv ω)) (F (θv ω)) (Z i ω) (s i)
      B₀ H hRat hFat hH0.ne' hRB
    have hX : F (θv ω) (Z i ω, s i) ≤ H * (R (θv ω) (Z i ω, s i) + B₀) ^ 2 := by
      have h1 : Y i ω < 1 := ((hGmem i ω).1 hω).2 i le_rfl
      simp only [hYdef, hΦY] at h1
      rw [div_lt_one (by positivity)] at h1
      exact h1.le
    set dR : Site l → ℝ := fun y =>
      fderiv ℝ (fun z => R (θv ω) (z, s i)) (Z i ω) (Pi.single y 1) with hdR
    set dF : Site l → ℝ := fun y =>
      fderiv ℝ (fun z => F (θv ω) (z, s i)) (Z i ω) (Pi.single y 1) with hdF
    set β := remVar r.γ (s i) with hβdef
    have hβp : 0 ≤ β := hβ0 i
    set gR := deriv (fun t => R (θv ω) (Z i ω, t)) (s i) +
      β / 2 * laplacianAt (fun z => R (θv ω) (z, s i)) (Z i ω) with hgRdef
    set gF := deriv (fun t => F (θv ω) (Z i ω, t)) (s i) +
      β / 2 * laplacianAt (fun z => F (θv ω) (z, s i)) (Z i ω) with hgFdef
    have hbrR : bracketAt (r.H0 ω) r.E r.γ (fun d' => Rq d' (realVec (v ω))) (Z i ω) (s i) =
        β * ∑ y, dR y ^ 2 := by
      simp only [hdR, hβdef, hRv]
      rfl
    have hbrF : bracketAt (r.H0 ω) r.E r.γ (fun d' => Fq d' (realVec (v ω))) (Z i ω) (s i) =
        β * ∑ y, dF y ^ 2 := by
      simp only [hdF, hβdef, hFv]
      rfl
    have eR : gR = genAt (r.H0 ω) r.E r.γ (fun d' => Rq d' (realVec (v ω))) (Z i ω) (s i) := by
      simp only [hgRdef, hβdef, hRv]
      rfl
    have eF : gF = genAt (r.H0 ω) r.E r.γ (fun d' => Fq d' (realVec (v ω))) (Z i ω) (s i) := by
      simp only [hgFdef, hβdef, hFv]
      rfl
    have hdatR : Rq (stateData' (r.H0 ω) r.E r.γ (Z i ω, s i)) (realVec (v ω)) =
        R (θv ω) (Z i ω, s i) := by rw [hRv]
    have hdatF : Fq (stateData' (r.H0 ω) r.E r.γ (Z i ω, s i)) (realVec (v ω)) =
        F (θv ω) (Z i ω, s i) := by rw [hFv]
    simp only [hdatR, hdatF] at hgRi hgFi
    have hgR1 : |gR| ≤ C * Real.sqrt r.γ * R (θv ω) (Z i ω, s i) := by
      rw [eR]
      exact hgRi.1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCs1C hsγ) hRn)
    have hGr : β * ∑ y, dR y ^ 2 ≤ C * r.γ * F (θv ω) (Z i ω, s i) :=
      (le_of_eq_of_le hbrR.symm hgRi.2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCs1C hγ0.le) hFn)
    have hgF1 : gF ≤ -F (θv ω) (Z i ω, s i) +
        C * Real.sqrt (F (θv ω) (Z i ω, s i)) * R (θv ω) (Z i ω, s i) +
        C * Real.sqrt r.γ * F (θv ω) (Z i ω, s i) ^ (3 / 4 : ℝ) *
          Real.sqrt (R (θv ω) (Z i ω, s i)) := by
      rw [eF]
      refine hgFi.1.trans (add_le_add (add_le_add le_rfl ?_) ?_)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCs2C (Real.sqrt_nonneg _)) hRn
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCs2C hsγ) (Real.rpow_nonneg hFn _)) (Real.sqrt_nonneg _)
    have hGf : β * ∑ y, dF y ^ 2 ≤ C * r.γ * F (θv ω) (Z i ω, s i) ^ 2 :=
      (le_of_eq_of_le hbrF.symm hgFi.2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCs2C hγ0.le) (sq_nonneg _))
    have hGr0 : 0 ≤ β * ∑ y, dR y ^ 2 :=
      mul_nonneg hβp (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hGfr : (β * ∑ y, dF y * dR y) ^ 2 ≤ (β * ∑ y, dF y ^ 2) * (β * ∑ y, dR y ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ dF dR
      have := mul_le_mul_of_nonneg_left h (sq_nonneg β)
      calc (β * ∑ y, dF y * dR y) ^ 2 = β ^ 2 * (∑ y, dF y * dR y) ^ 2 := by ring
        _ ≤ β ^ 2 * ((∑ y, dF y ^ 2) * ∑ y, dR y ^ 2) := this
        _ = _ := by ring
    have hBR : R (θv ω) (Z i ω, s i) + B₀ ≠ 0 := hRB.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hgen : deriv (fun t => ΦY (θv ω) (Z i ω, t)) (s i) +
          β / 2 * laplacianAt (fun Z' => ΦY (θv ω) (Z', s i)) (Z i ω) =
          gF / (H * (R (θv ω) (Z i ω, s i) + B₀) ^ 2) -
            2 * F (θv ω) (Z i ω, s i) * gR / (H * (R (θv ω) (Z i ω, s i) + B₀) ^ 3) -
            2 * (β * ∑ y, dF y * dR y) / (H * (R (θv ω) (Z i ω, s i) + B₀) ^ 3) +
            3 * F (θv ω) (Z i ω, s i) * (β * ∑ y, dR y ^ 2) /
              (H * (R (θv ω) (Z i ω, s i) + B₀) ^ 4) := by
        rw [eY, sYt, sYl, hgRdef, hgFdef]
        have := hH0.ne'
        field_simp
        ring
      rw [hgen]
      simp only [hYdef, hΦY]
      exact discard_drift hRn hFn hB00 hC1 (le_of_eq hHdef.symm) hγ0 hγs hγH hX hgR1 hgF1 hGr
        hGf hGfr hGr0
    · have hgen : deriv (fun t => ΦL (θv ω) (Z i ω, t)) (s i) +
          β / 2 * laplacianAt (fun Z' => ΦL (θv ω) (Z', s i)) (Z i ω) =
          gR / (R (θv ω) (Z i ω, s i) + B₀) -
            (β * ∑ y, dR y ^ 2) / (2 * (R (θv ω) (Z i ω, s i) + B₀) ^ 2) := by
        rw [eL, sLt, sLl, hgRdef]
        field_simp
        ring
      rw [hgen]
      have h1 : gR / (R (θv ω) (Z i ω, s i) + B₀) ≤ C * Real.sqrt r.γ := by
        rw [div_le_iff₀ hRB]
        exact (le_abs_self _).trans (hgR1.trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
      have h2 : 0 ≤ (β * ∑ y, dR y ^ 2) / (2 * (R (θv ω) (Z i ω, s i) + B₀) ^ 2) :=
        div_nonneg hGr0 (by positivity)
      linarith
    · have e : ∀ y, fderiv ℝ (fun Z' => ΦY (θv ω) (Z', s i)) (Z i ω) (Pi.single y 1) =
          dF y / (H * (R (θv ω) (Z i ω, s i) + B₀) ^ 2) -
            2 * F (θv ω) (Z i ω, s i) * dR y / (H * (R (θv ω) (Z i ω, s i) + B₀) ^ 3) := by
        rw [eY]
        exact sYg
      rw [Finset.sum_congr rfl fun y _ => by rw [e y]]
      exact discard_bracket dR dF hRn hFn hB00 hC1 hH1 hγ0 hβp hX hGr hGf
    · have e : ∀ y, fderiv ℝ (fun Z' => ΦL (θv ω) (Z', s i)) (Z i ω) (Pi.single y 1) =
          dR y / (R (θv ω) (Z i ω, s i) + B₀) := by
        rw [eL]
        exact sLg
      rw [Finset.sum_congr rfl fun y _ => by rw [e y, div_pow], ← Finset.sum_div, ← mul_div_assoc,
        div_le_iff₀ (pow_pos hRB 2)]
      have h1 : F (θv ω) (Z i ω, s i) ≤ H * (R (θv ω) (Z i ω, s i) + B₀) ^ 2 := hX
      refine hGr.trans ?_
      rw [mul_assoc (C * r.γ)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
  -- the increment of the states
  have hZstep : ∀ i, ∀ ω ∈ G i, Z (i + 1) ω = Z i ω +
      (if drawAt ω (k₀ + i) ∈ gaussFreezeSet r.x then
        Real.sqrt (r.g.stepVarN r.γ (k₀ + i)) • drawAt ω (k₀ + i) else 0) := by
    intro i ω hω
    obtain ⟨-, h1, h2⟩ := hgood i ω hω
    simp only [hZdef]
    rw [hk]
    change (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j0 + i + 1)).2 = _
    rw [frozenSeq]
    simp only
    split_ifs with hc hb hb
    · rfl
    · exact absurd hc.2.2 hb
    · exact absurd ⟨h1, h2, hb⟩ hc
    · rw [add_zero]
      rfl
  -- the contact of `Y = X/H`
  have hddsum : ∑ i ∈ Finset.range n,
      (2 * K' * r.g.stepVarN r.γ (k₀ + i) * r.x ^ 2) ^ 2 ≤ Ng ^ (-7 : ℝ) := by
    refine discard_ddc (v := fun i => r.g.stepVarN r.γ (k₀ + i)) hN16 hK'0 hK'N
      hxNg (fun i => hvar _) (fun i => (hnode i).2.2.2.1.trans (hnode i).2.1) ?_ hpN
    exact (Finset.sum_le_sum fun i _ => (hnode i).2.2.2.1).trans ((hsum n).le.trans (hsp n))
  have hcontact : μ (A ∩ {ω | ∃ t ≤ τ' ω, 1 ≤ Y t ω}) ≤
      ENNReal.ofReal (V ^ (-D) / 2) * μ A := by
    set dr : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω =>
      deriv (fun t => ΦY (θv ω) (Z i ω, t)) (s i) +
        remVar r.γ (s i) / 2 * laplacianAt (fun Z' => ΦY (θv ω) (Z', s i)) (Z i ω) with hdr
    set ee : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω =>
      Y (i + 1) ω - Y i ω - (s (i + 1) - s i) * dr i ω -
        boxInd r.x (drawAt ω (k₀ + i)) * Real.sqrt (r.g.stepVarN r.γ (k₀ + i)) *
          (∑ y, aY i ω y * drawAt ω (k₀ + i) y) - ddY i ω with hee
    have heeb : ∀ i, ∀ ω ∈ G i, |ee i ω| ≤ 6 * (s (i + 1) - s i) * Ng ^ (-5 : ℝ) := by
      intro i ω hω
      refine le_trans (le_of_eq ?_) ((herrY i ω hω).trans (herr i (hgood i ω hω).1))
      simp only [hee, hYdef, hdr]
      rw [hZstep i ω hω]
    set v_Y := 10 * C * r.γ * H with hvY
    have hvY0 : 0 < v_Y := by positivity
    have h := hratio (Site l) n Ωs P r.g r.γ r.x Ng 1 v_Y p k₀ (fun ω i => Y i ω) τ' dr ddY ee aY
      (fun i => 2 * K' * r.g.stepVarN r.γ (k₀ + i) * r.x ^ 2) A Set.univ hγ0 hx1 hNr
      (by rw [hcard]; exact hVNg) one_pos hvY0
      (by
        have h1 : gridTime r.g n ≤ p := hpdef ▸ hgn
        have h2 : 0 ≤ gridTime r.g k₀ := chain_time_nonneg _ _
        linarith)
      (fun i => by
        rw [← hsk', ← hsk, one_mul]
        refine (hnode i).2.1.trans ?_
        refine (Real.rpow_le_rpow_of_exponent_le hNg1
          (show -(2 * AF + 36) ≤ -1 by linarith)).trans ?_
        rw [Real.rpow_neg_one, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith))
      hYm haYm hddYm hddY0 hddYb hddsum hτ'm hτ'n hA
      (fun ω _ i hi hX => by
        have hω : ω ∈ G i := (hGmem i ω).2 ⟨hi, hX⟩
        have hbr := (hfacts i ω hω).2.2.1
        have hvβ := (hnode i).2.2.2.2.1
        rw [← hsk', ← hsk]
        rw [Finset.sum_congr rfl fun y _ => by rw [haYg i ω hω y]]
        refine le_trans (mul_le_mul_of_nonneg_right hvβ
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right hbr (hnode i).1)
      (fun ω _ i hi hX => by
        have hω : ω ∈ G i := (hGmem i ω).2 ⟨hi, hX⟩
        refine ⟨le_of_eq ?_, (hfacts i ω hω).1⟩
        rw [← hsk', ← hsk]
        simp only [hee]
        ring)
      (fun ω _ => by
        have h1 : ∀ i ∈ Finset.range (τ' ω),
            (if ∀ i' ≤ i, Y i' ω < 1 then |ee i ω| else 0) ≤
              6 * Ng ^ (-5 : ℝ) * (s (i + 1) - s i) := by
          intro i hi
          split_ifs with h
          · refine (heeb i ω ((hGmem i ω).2 ⟨Finset.mem_range.1 hi, h⟩)).trans (le_of_eq ?_)
            ring
          · exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hNg0.le _)) (hnode i).1
        refine (Finset.sum_le_sum h1).trans ?_
        rw [← Finset.mul_sum, hsum]
        refine (mul_le_mul_of_nonneg_left ((hsp _).trans hpN)
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hNg0.le _))).trans ?_
        have e : Ng ^ (-5 : ℝ) * Ng = Ng ^ (-4 : ℝ) := by
          rw [← Real.rpow_add_one hNg0.ne']
          norm_num
        have e' : Ng ^ (-3 : ℝ) = Ng ^ (-4 : ℝ) * Ng := by
          rw [← Real.rpow_add_one hNg0.ne']
          norm_num
        rw [mul_assoc, e, e', mul_comm (6 : ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hNg0.le _))
    have hsub : A ∩ {ω | ∃ t ≤ τ' ω, 1 ≤ Y t ω} ⊆
        A ∩ Set.univ ∩ {ω | Y 0 ω ≤ 1 / 8} ∩ {ω | ∃ t ≤ τ' ω, 1 ≤ Y t ω} := by
      rintro ω ⟨hωA, hω⟩
      refine ⟨⟨⟨hωA, trivial⟩, ?_⟩, hω⟩
      obtain ⟨-, -, hr0, hf0⟩ := hstart ω hωA
      have hr0' : 0 ≤ R (θv ω) (Z 0 ω, s 0) := hR0 _ _
      have hF00 : F (θv ω) (Z 0 ω, s 0) ≤ B₀ ^ 2 := by
        rw [hFdat]
        exact hf0.trans_eq (one_mul _)
      simp only [hYdef, hΦY, Set.mem_ofPred_eq]
      have h1 : B₀ ^ 2 ≤ (R (θv ω) (Z 0 ω, s 0) + B₀) ^ 2 :=
        pow_le_pow_left₀ hB00.le (by linarith) 2
      have hRB : 0 < R (θv ω) (Z 0 ω, s 0) + B₀ := by linarith
      rw [div_le_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right hH32 (sq_nonneg (R (θv ω) (Z 0 ω, s 0) + B₀))
      nlinarith
    refine (measure_mono hsub).trans (h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
    have h1 : (D + 6) * p ≤ 1 / (512 * v_Y) := by
      rw [le_div_iff₀ (by positivity), hvY]
      have : (D + 6) * p * (512 * (10 * C * r.γ * H)) = p * (5120 * C * H * (D + 6)) * r.γ := by
        ring
      rw [this]
      exact hpγ
    have h2 : Real.exp (-1 / (512 * v_Y)) ≤ Real.exp (-((D + 6) * p)) := by
      rw [neg_div]
      exact Real.exp_le_exp.2 (neg_le_neg h1)
    have h3 := discard_contact hV1 hD hpV'
    have h4 := discard_tail hV1 hD hVNg hND hN16
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (1 + 2 * p) by positivity)
    have e : 2 * (1 + 2 * 1 * p) = 2 * (1 + 2 * p) := by ring
    rw [e]
    linarith
  -- the linear noise of `log(r + B₀)`
  set b : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ := fun j ω y =>
    if k₀ ≤ j then aL (j - k₀) ω y else 0 with hbdef
  have hbk : ∀ i ω y, b (k₀ + i) ω y = aL i ω y := fun i ω y => by
    simp only [hbdef, ite_eq_left (Nat.le_add_right k₀ i), Nat.add_sub_cancel_left]
  have hbm : ∀ j y, Measurable[gridPast j] fun ω => b j ω y := fun j y => by
    by_cases h : k₀ ≤ j
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [hbk]
      exact haLm i y
    · simp only [hbdef, ite_eq_right h]
      exact measurable_const
  have hT1 : 0 < T := by
    have h1 : (0 : ℝ) < θ * T := by linarith
    rcases hT0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h1
      exact absurd h1 (lt_irrefl 0)
  set σ2 := C * r.γ * H * T with hσ2
  have hσ20 : 0 < σ2 := by positivity
  set u : ℕ → ℕ := fun i => if i = 0 then k₀ else n with hudef
  have hnoise : μ.real (A ∩ {ω | ∃ m, k₀ + m ≤ n ∧ θ * T / 8 ≤
        |∑ i ∈ Finset.range m, boxInd r.x (drawAt ω (k₀ + i)) *
          Real.sqrt (r.g.stepVarN r.γ (k₀ + i)) * ∑ y, aL i ω y * drawAt ω (k₀ + i) y|}) ≤
      V ^ (-D) / 4 * μ.real A := by
    have humono : Monotone u := by
      intro i i' h
      simp only [hudef]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact hk₀n
      · omega
      · exact le_rfl
    have hbr : ∀ i < (1 : ℕ), ∀ ω, ∑ j ∈ Finset.Ico (u i) (u (i + 1)),
        r.g.stepVarN r.γ j * ∑ y, b j ω y ^ 2 ≤ Real.sqrt σ2 ^ 2 := by
      intro i hi ω
      have hi0 : i = 0 := by omega
      have h0 : u 0 = k₀ := by simp [hudef]
      have h1 : u 1 = n := by simp [hudef]
      rw [hi0, zero_add, h0, h1, Real.sq_sqrt hσ20.le, Finset.sum_Ico_eq_sum_range]
      simp only [hbk]
      have hterm : ∀ m, r.g.stepVarN r.γ (k₀ + m) * ∑ y, aL m ω y ^ 2 ≤
          if m < jT - j0 then C * r.γ * H * (s (m + 1) - s m) else 0 := by
        intro m
        by_cases hω : ω ∈ G m
        · have hmT : m < jT - j0 := by
            have h := ((hGmem m ω).1 hω).1
            simp only [hτ'] at h
            omega
          rw [ite_eq_left hmT]
          have hbrL := (hfacts m ω hω).2.2.2
          rw [Finset.sum_congr rfl fun y _ => by rw [haLg m ω hω y]]
          refine le_trans (mul_le_mul_of_nonneg_right (hnode m).2.2.2.2.1
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right hbrL (hnode m).1
        · rw [Finset.sum_eq_zero fun y _ => by
            rw [haL0 m ω hω y, zero_pow two_ne_zero], mul_zero]
          split_ifs
          · exact mul_nonneg (by positivity) (hnode m).1
          · exact le_rfl
      refine (Finset.sum_le_sum fun m _ => hterm m).trans ?_
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (jT - j0))
        (fun m hm => Finset.mem_range.2 (Finset.mem_filter.1 hm).2)
        (fun m _ _ => mul_nonneg (by positivity) (hnode m).1)).trans ?_
      rw [← Finset.mul_sum, hsum]
      exact mul_le_mul_of_nonneg_left (hsT _ (by omega)) (by positivity)
    have h := grid_condUnitMax (Site l) n Ωs P r.g r.γ r.x (Real.sqrt σ2) (θ * T / 8) 1 u b A hγ0
      (Real.sqrt_pos.2 hσ20) (by positivity) humono hbm hbr
      (by
        have h0 : u 0 = k₀ := by simp [hudef]
        rw [h0]; exact hA)
    have hsub : A ∩ {ω | ∃ m, k₀ + m ≤ n ∧ θ * T / 8 ≤
          |∑ i ∈ Finset.range m, boxInd r.x (drawAt ω (k₀ + i)) *
            Real.sqrt (r.g.stepVarN r.γ (k₀ + i)) * ∑ y, aL i ω y * drawAt ω (k₀ + i) y|} ⊆
        A ∩ {ω | ∃ i < (1 : ℕ), ∃ k, u i ≤ k ∧ k ≤ u (i + 1) ∧ θ * T / 8 ≤
          |∑ j ∈ Finset.Ico (u i) k, boxInd r.x (drawAt ω j) * Real.sqrt (r.g.stepVarN r.γ j) *
            ∑ y, b j ω y * drawAt ω j y|} := by
      rintro ω ⟨hωA, m, hm, hle⟩
      have h0 : u 0 = k₀ := by simp [hudef]
      have h1 : u (0 + 1) = n := by simp [hudef]
      refine ⟨hωA, 0, one_pos, k₀ + m, by omega, by omega, ?_⟩
      rw [h0, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      simp only [hbk]
      exact hle
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans (h.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have h1 : (D + 6) * p ≤ (θ * T / 8) ^ 2 / (2 * Real.sqrt σ2 ^ 2) := by
      rw [Real.sq_sqrt hσ20.le, le_div_iff₀ (by positivity), hσ2]
      have h2 : (D + 6) * p * (128 * C * r.γ * H) ≤ 1 := by
        refine le_trans ?_ hpγ
        have e : p * (5120 * C * H * (D + 6)) * r.γ =
            40 * ((D + 6) * p * (128 * C * r.γ * H)) := by ring
        have h0 : 0 ≤ (D + 6) * p * (128 * C * r.γ * H) := by positivity
        rw [e]
        linarith
      have h3 : 1 ≤ θ ^ 2 * T := le_trans (by linarith) hθT
      have h4 := mul_le_mul_of_nonneg_right (h2.trans h3) (show 0 ≤ T / 64 by positivity)
      have e1 : (D + 6) * p * (128 * C * r.γ * H) * (T / 64) =
          (D + 6) * p * (2 * (C * r.γ * H * T)) := by ring
      have e2 : θ ^ 2 * T * (T / 64) = (θ * T / 8) ^ 2 := by ring
      rw [e1, e2] at h4
      exact h4
    have h5 : Real.exp (-(θ * T / 8) ^ 2 / (2 * Real.sqrt σ2 ^ 2)) ≤
        Real.exp (-((D + 6) * p)) := by
      rw [neg_div]
      exact Real.exp_le_exp.2 (neg_le_neg h1)
    have h6 := discard_contact hV1 hD hpV'
    have h7 : 2 * Real.exp (-((D + 6) * p)) ≤ V ^ (-D) / 4 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) h6
      linarith
    rw [Nat.cast_one, mul_one]
    linarith
  -- the centred remainders of `log(r + B₀)`
  have hrem : μ.real (A ∩ {ω | ∃ j ≤ n, 1 ≤ |∑ i ∈ Finset.range j, ddL i ω|}) ≤
      V ^ (-D) / 4 * μ.real A := by
    set cc : ℕ → ℝ := fun i => 2 * K' * r.g.stepVarN r.γ (k₀ + i) * r.x ^ 2 with hcc
    have hVD : 0 ≤ V ^ (-D) := Real.rpow_nonneg hV0.le _
    by_cases hS : ∑ i ∈ Finset.range n, cc i ^ 2 = 0
    · have h0 : A ∩ {ω | ∃ j ≤ n, 1 ≤ |∑ i ∈ Finset.range j, ddL i ω|} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω => ?_
        rintro ⟨-, j, hjn, hle⟩
        have h1 : ∀ i ∈ Finset.range j, ddL i ω = 0 := fun i hi => by
          have hi' : i ∈ Finset.range n :=
            Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi) hjn)
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hS i hi'
          have h3 := hddLb i ω
          have h4 : cc i = 0 := pow_eq_zero_iff two_ne_zero |>.1 h2
          exact abs_nonpos_iff.1 (h3.trans h4.le)
        rw [Finset.sum_eq_zero h1, abs_zero] at hle
        exact absurd hle (by norm_num)
      rw [h0, measureReal_empty]
      exact mul_nonneg (by positivity) measureReal_nonneg
    have h := grid_condAzuma (Site l) n Ωs P k₀ n (fun j ω => ∑ i ∈ Finset.range j, ddL i ω) cc A
      (fun j => by
        refine Finset.measurable_sum _ fun i hi => ?_
        have hij : i < j := Finset.mem_range.1 hi
        exact (hddLm i).mono (gridPast_mono (by omega)) le_rfl)
      (fun ω => Finset.sum_range_zero _)
      (fun j ω => by
        rw [Finset.sum_range_succ, add_sub_cancel_left]
        exact hddLb j ω)
      (fun j => by
        have e : (fun ω => (∑ i ∈ Finset.range (j + 1), ddL i ω) -
            ∑ i ∈ Finset.range j, ddL i ω) = ddL j := by
          funext ω
          rw [Finset.sum_range_succ, add_sub_cancel_left]
        rw [e]
        exact hddL0 j)
      hA 1 one_pos
    refine h.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    have hS0 : 0 < ∑ i ∈ Finset.range n, cc i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS)
    have h1 : Ng / 2 ≤ 1 ^ 2 / (2 * ∑ i ∈ Finset.range n, cc i ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : Ng * ∑ i ∈ Finset.range n, cc i ^ 2 ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left hddsum hNg0.le).trans ?_
        rw [mul_comm, ← Real.rpow_add_one hNg0.ne']
        exact Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by norm_num)
      linarith
    have h3 : Real.exp (-1 ^ 2 / (2 * ∑ i ∈ Finset.range n, cc i ^ 2)) ≤
        Real.exp (-Ng / 2) := by
      rw [neg_div, neg_div]
      exact Real.exp_le_exp.2 (neg_le_neg h1)
    have h4 := discard_tail hV1 hD hVNg hND hN16
    linarith
  -- the inclusion
  have hsub : A ∩ {ω | ∃ j, j0 ≤ j ∧ j ≤ jT ∧ j < τ ω ∧
        B₀ * Real.exp (θ * T) < Rq (r.dat ω j) (realVec (v ω))} ⊆
      (A ∩ {ω | ∃ t ≤ τ' ω, 1 ≤ Y t ω}) ∪
      (A ∩ {ω | ∃ m, k₀ + m ≤ n ∧ θ * T / 8 ≤
        |∑ i ∈ Finset.range m, boxInd r.x (drawAt ω (k₀ + i)) *
          Real.sqrt (r.g.stepVarN r.γ (k₀ + i)) * ∑ y, aL i ω y * drawAt ω (k₀ + i) y|}) ∪
      (A ∩ {ω | ∃ j ≤ n, 1 ≤ |∑ i ∈ Finset.range j, ddL i ω|}) := by
    rintro ω ⟨hωA, j, hj0, hjT, hjτ, hbad⟩
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj0
    have hmτ : m ≤ τ' ω := by
      simp only [hτ']
      omega
    have hmn : k₀ + m ≤ n := by
      have := hτ.2 ω
      omega
    have hGi : ∀ i < m, ω ∈ G i := fun i hi => by
      refine (hGmem i ω).2 ⟨lt_of_lt_of_le hi hmτ, fun i' hi' => ?_⟩
      by_contra hY
      exact h1 ⟨hωA, i', (hi'.trans_lt hi).le.trans hmτ, not_lt.1 hY⟩
    have hnoi : |∑ i ∈ Finset.range m, boxInd r.x (drawAt ω (k₀ + i)) *
        Real.sqrt (r.g.stepVarN r.γ (k₀ + i)) * ∑ y, aL i ω y * drawAt ω (k₀ + i) y| <
        θ * T / 8 := by
      by_contra h
      exact h2 ⟨hωA, m, hmn, not_lt.1 h⟩
    have hdd : |∑ i ∈ Finset.range m, ddL i ω| < 1 := by
      by_contra h
      exact h3 ⟨hωA, m, by omega, not_lt.1 h⟩
    have hinc : ∀ i ∈ Finset.range m,
        ΦL (θv ω) (Z (i + 1) ω, s (i + 1)) - ΦL (θv ω) (Z i ω, s i) ≤
          (C * Real.sqrt r.γ + 6 * Ng ^ (-5 : ℝ)) * (s (i + 1) - s i) +
          boxInd r.x (drawAt ω (k₀ + i)) * Real.sqrt (r.g.stepVarN r.γ (k₀ + i)) *
            (∑ y, aL i ω y * drawAt ω (k₀ + i) y) + ddL i ω := by
      intro i hi
      have hω := hGi i (Finset.mem_range.1 hi)
      have h4 := (abs_le.1 ((herrL i ω hω).trans (herr i (hgood i ω hω).1))).2
      rw [← hZstep i ω hω] at h4
      have h5 := mul_le_mul_of_nonneg_left (hfacts i ω hω).2.1 (hnode i).1
      nlinarith
    have hsumL := Finset.sum_le_sum hinc
    rw [Finset.sum_range_sub (fun i => ΦL (θv ω) (Z i ω, s i)) m, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum] at hsumL
    have hmT : s m - s 0 ≤ T := hsT m (by omega)
    have hm0 : 0 ≤ s m - s 0 := by
      rw [← hsum]
      exact Finset.sum_nonneg fun i _ => (hnode i).1
    have hN5 : 6 * Ng ^ (-5 : ℝ) * T ≤ 1 := by
      have h4 : Ng ^ (-5 : ℝ) * Ng = Ng ^ (-4 : ℝ) := by
        rw [← Real.rpow_add_one hNg0.ne']
        norm_num
      have h5 : Ng ^ (-4 : ℝ) ≤ Ng⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hNg1 (by norm_num)
      have h6 : Ng⁻¹ ≤ 1 / 16 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hN16
      have h7 := mul_le_mul_of_nonneg_left (hTp.trans hpN)
        (show 0 ≤ 6 * Ng ^ (-5 : ℝ) from mul_nonneg (by norm_num) (Real.rpow_nonneg hNg0.le _))
      rw [mul_assoc 6 _ Ng, h4] at h7
      linarith
    have hdrift : (C * Real.sqrt r.γ + 6 * Ng ^ (-5 : ℝ)) * (s m - s 0) ≤ θ * T / 8 + 1 := by
      have h4 : 0 ≤ C * Real.sqrt r.γ + 6 * Ng ^ (-5 : ℝ) :=
        add_nonneg (by positivity) (mul_nonneg (by norm_num) (Real.rpow_nonneg hNg0.le _))
      refine (mul_le_mul_of_nonneg_left hmT h4).trans ?_
      have h5 := mul_le_mul_of_nonneg_right hCγ hT0
      rw [add_mul]
      linarith
    have hL : ΦL (θv ω) (Z m ω, s m) - ΦL (θv ω) (Z 0 ω, s 0) ≤ θ * T / 2 := by
      have h4 := (abs_lt.1 hnoi).2
      have h5 := (abs_lt.1 hdd).2
      linarith
    obtain ⟨-, -, hr0, -⟩ := hstart ω hωA
    have hr00 : 0 ≤ R (θv ω) (Z 0 ω, s 0) := hR0 _ _
    have hrm : 0 ≤ R (θv ω) (Z m ω, s m) := hR0 _ _
    have hr0B : R (θv ω) (Z 0 ω, s 0) ≤ B₀ := by
      rw [hRdat]
      exact hr0
    have hbad' : B₀ * Real.exp (θ * T) < R (θv ω) (Z m ω, s m) := by
      rw [hRdat]
      exact hbad
    have hlog2 : Real.log 2 ≤ θ * T / 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h6 : Real.log (R (θv ω) (Z m ω, s m) + B₀) ≤ Real.log B₀ + θ * T := by
      have h7 : Real.log (R (θv ω) (Z 0 ω, s 0) + B₀) ≤ Real.log 2 + Real.log B₀ := by
        rw [← Real.log_mul two_ne_zero hB00.ne']
        exact Real.log_le_log (by linarith) (by linarith)
      simp only [hΦL] at hL
      linarith
    have h8 : R (θv ω) (Z m ω, s m) + B₀ ≤ B₀ * Real.exp (θ * T) := by
      have h9 := Real.exp_le_exp.2 h6
      rwa [Real.exp_log (by linarith), Real.exp_add, Real.exp_log hB00] at h9
    linarith
  -- the sum of the three probabilities
  have hconv : ∀ E : Set (GridSpace (Site l) n Ωs), μ.real E ≤ V ^ (-D) / 4 * μ.real A →
      μ E ≤ ENNReal.ofReal (V ^ (-D) / 4) * μ A := fun E h => by
    have hVD : 0 ≤ V ^ (-D) / 4 := div_nonneg (Real.rpow_nonneg hV0.le _) (by norm_num)
    rw [← ofReal_measureReal (measure_ne_top μ E), ← ofReal_measureReal (measure_ne_top μ A),
      ← ENNReal.ofReal_mul hVD]
    exact ENNReal.ofReal_le_ofReal h
  have hVD : 0 ≤ V ^ (-D) := Real.rpow_nonneg hV0.le _
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add hcontact (hconv _ hnoise)))
      (hconv _ hrem)).trans_eq ?_))
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end Anderson2D.Resp
