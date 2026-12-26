module

public import AndersonEdge.Cuts.Partition
public import AndersonEdge.Form.LocalForm
public import AndersonEdge.Gap.Field
public import AndersonEdge.Cuts.Inputs
public import AndersonEdge.Cumul.Project

/-!
# The good event of the gap estimate and the counts

All patches of unit scale have a gauge with form and regularity constant at most `P`: an explicit
closed event, a function of the field that enters the matrix. On it the number of low eigenvalues is
polynomial. §69.2 [ss:limit:2].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- On every patch of radius `2⌈1/h⌉` about a node of the partition of unity the least weight of
Proposition 10 [gauge:form] is at most `P`: "we can impose existence of such a gauge at the chosen
thresholds", §69.2 [ss:limit:2], item 1. -/
def PatchBound (h P : ℝ) (U : Site l → ℝ) : Prop :=
  ∀ c ∈ hatNodes l (formLen h), formWeight h h
    (square (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ)) (4 * formLen h + 1)) (torusPull c U) ≤ P

/-! ### The patches -/

omit [NeZero l] in
/-- Reading a torus potential on the plane is continuous. -/
private theorem patches_pull_continuous (z : Site l) :
    Continuous (torusPull z : (Site l → ℝ) → Plane → ℝ) :=
  continuous_pi fun _ => continuous_apply _

omit [NeZero l] in
/-- The mesh and the side of the torus: `L = ⌈1/h⌉` has `1 ≤ Lh ≤ 2`, and a patch does not wrap,
§69.2 [ss:limit:2]. -/
private theorem patches_len {h R P : ℝ} (H : GapRange h R P l) :
    1 ≤ formLen h ∧ 1 ≤ (formLen h : ℝ) * h ∧ 4 * formLen h + 2 ≤ l := by
  have hh := H.h_pos
  have hL : 1 / h ≤ (formLen h : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ (formLen h : ℝ) * h := (div_le_iff₀ hh).1 hL
  refine ⟨Nat.one_le_ceil_iff.2 (by positivity), h1, ?_⟩
  have h2 : (formLen h : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (formLen h : ℝ) * h < 1 + h := by
    have := mul_lt_mul_of_pos_right h2 hh
    rwa [add_mul, one_mul, one_div_mul_cancel hh.ne'] at this
  have h4 : ((4 * formLen h + 2 : ℕ) : ℝ) * h ≤ l * h := by
    push_cast
    linarith [H.h_le, H.R_ge, H.side_ge]
  exact_mod_cast le_of_mul_le_mul_right h4 hh

/-- There are at most `25 R²` nodes, §69.2 [ss:limit:2]. -/
private theorem patches_card {h R P : ℝ} (H : GapRange h R P l) :
    ((hatNodes l (formLen h)).card : ℝ) ≤ 25 * R ^ 2 := by
  obtain ⟨hL, hLh, -⟩ := patches_len H
  have hL0 : (0 : ℝ) < formLen h := by exact_mod_cast hL
  have h1 : (hatNodes l (formLen h)).card ≤ hatNum l (formLen h) ^ 2 := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_range, sq]
  have h2 : (hatNum l (formLen h) : ℝ) * formLen h ≤ l + formLen h := by
    have : hatNum l (formLen h) * formLen h ≤ l + formLen h :=
      (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    exact_mod_cast this
  have h3 : (hatNum l (formLen h) : ℝ) ≤ l * h + 1 := by
    refine le_of_mul_le_mul_right (h2.trans ?_) hL0
    have := mul_le_mul_of_nonneg_left hLh (Nat.cast_nonneg (α := ℝ) l)
    linarith
  have h4 : (hatNum l (formLen h) : ℝ) ≤ 5 * R := by linarith [H.side_le, H.R_ge]
  calc ((hatNodes l (formLen h)).card : ℝ) ≤ (hatNum l (formLen h) : ℝ) ^ 2 := by exact_mod_cast h1
    _ ≤ (5 * R) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4 2
    _ = 25 * R ^ 2 := by ring

/-- The good event is closed. -/
theorem patchBound_isClosed {h : ℝ} (hh : 0 < h) (P : ℝ) :
    IsClosed {U : Site l → ℝ | PatchBound h P U} := by
  simp only [PatchBound, Set.ofPred_forall]
  exact isClosed_iInter fun c => isClosed_iInter fun _ =>
    (formWeight_isClosed hh _ P).1.preimage (patches_pull_continuous c)

/-! ### Moments of the weight of one patch -/

/-- The full or centred field is a measurable function of the field. -/
private theorem patches_residual_measurable (c : Bool) :
    Measurable (residual c : (Site l → ℝ) → Site l → ℝ) :=
  (residual_add c 0 (e := 0) (by simp) 0).2.measurable

/-- The centred field on a patch is the field minus its mean, §69.2 [ss:limit:2]. -/
private theorem patches_pull_centred (z : Site l) (V : Site l → ℝ) :
    torusPull z (residual true V) = fun x => torusPull z V x -
      (∑ y ∈ Finset.univ, V y) / (Finset.univ : Finset (Site l)).card := by
  funext x
  simp only [torusPull, residual, Bool.cond_true, centreOn]

/-- All moments of the least weight of one patch are bounded, for the full and for the centred
field, §69.2 [ss:limit:2] and (3.3) [gauge:moment-form] at `s = 1`. -/
private theorem patches_moment : ∃ M : ℕ → ℝ, (∀ k, 1 ≤ M k) ∧
    ∀ (h R P : ℝ) (l : ℕ) [NeZero l], GapRange h R P l → ∀ (c : Bool) (z : Site l) (k : ℕ),
      ∫⁻ V, ENNReal.ofReal (formWeight h h (square (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ))
      (4 * formLen h + 1)) (torusPull z (residual c V)) ^ k)
        ∂noiseLaw l ≤ ENNReal.ofReal (M k) := by
  obtain ⟨C₁, h₁⟩ := localForm_weight (a₀ := 5) (by norm_num)
  obtain ⟨C₂, h₂⟩ := formWeight_centred_moment (a₀ := 5) (by norm_num)
  refine ⟨fun k => max 1 (max (C₁ k) (C₂ k)), fun k => le_max_left _ _, ?_⟩
  intro h R P l _ H c z k
  obtain ⟨hL, hLh, hl⟩ := patches_len H
  have hh := H.h_pos
  have hs : h * Real.sqrt 1 = h := by rw [Real.sqrt_one, mul_one]
  have hm : ((4 * formLen h + 1 : ℕ) : ℝ) ≤ 5 * formLen h := by
    exact_mod_cast (by omega : 4 * formLen h + 1 ≤ 5 * formLen h)
  have hWm : Measurable (formWeight h h (square (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ))
      (4 * formLen h + 1))) := (formWeight_isClosed hh _ 0).2
  cases c
  · have h3 := h₁ h 1 hh H.h_le le_rfl (by rw [hs]; exact H.h_le)
      (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ)) (4 * formLen h + 1) (by rwa [hs]) k
    rw [hs] at h3
    have h4 := lintegral_torusPull z (a := (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ)))
      (m := 4 * formLen h + 1) (by omega : 4 * formLen h + 1 ≤ l)
      (F := fun ω => ENNReal.ofReal (formWeight h h
        (square (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ)) (4 * formLen h + 1)) ω ^ k))
      (hWm.pow_const _).ennreal_ofReal fun ω ω' hω => by rw [(form_congr (ε := 1) hω).2]
    simp only [residual, Bool.cond_false]
    rw [h4]
    exact h3.trans (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _)))
  · have hB : formLen (h * Real.sqrt 1) ^ 2 ≤ (Finset.univ : Finset (Site l)).card := by
      rw [hs, Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h3 := h₂ h 1 hh H.h_le le_rfl (by rw [hs]; exact H.h_le) l z
      (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ)) (4 * formLen h + 1) (by omega) (by rwa [hs])
      Finset.univ hB 0 k
    simp only [hs, mul_zero, add_zero, abs_zero, one_pow, mul_one] at h3
    simp only [patches_pull_centred]
    exact h3.trans (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))

/-- **The polynomial bounds of forms of §69.2 [ss:limit:2].** The good event fails with probability
at most `C P^{-D}` for every `D`, for the full and for the centred field; the constant does not
contain the number of sites. -/
theorem patchBound_prob (D : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (h R P : ℝ) (l : ℕ) [NeZero l],
    GapRange h R P l → ∀ c : Bool,
      noiseLaw l {V | ¬PatchBound h P (residual c V)} ≤ ENNReal.ofReal (C * P ^ (-D)) := by
  obtain ⟨M, hM1, hM⟩ := patches_moment
  set n : ℕ := ⌈D⌉₊ + 2 with hn
  have hM0 : 0 < M n := zero_lt_one.trans_le (hM1 n)
  refine ⟨25 * M n, by positivity, fun h R P l _ H c => ?_⟩
  have hh := H.h_pos
  have hR0 : 0 < R := by linarith [H.R_ge]
  have hP0 : 0 < P := hR0.trans_le H.R_le
  have hWm : Measurable (formWeight h h (square (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ))
      (4 * formLen h + 1))) := (formWeight_isClosed hh _ 0).2
  -- Markov's inequality on one patch
  have hone : ∀ z : Site l, noiseLaw l {V | ¬formWeight h h
      (square (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ)) (4 * formLen h + 1))
        (torusPull z (residual c V)) ≤ P} ≤ ENNReal.ofReal (M n / P ^ n) := by
    intro z
    have hmeas : Measurable fun V : Site l → ℝ => ENNReal.ofReal (formWeight h h
        (square (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ)) (4 * formLen h + 1))
          (torusPull z (residual c V)) ^ n) :=
      ((hWm.comp ((patches_pull_continuous z).measurable.comp
        (patches_residual_measurable c))).pow_const n).ennreal_ofReal
    have h1 := (mul_meas_ge_le_lintegral₀ (μ := noiseLaw l) hmeas.aemeasurable
      (ENNReal.ofReal (P ^ n))).trans (hM h R P l H c z n)
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    refine le_trans (mul_le_mul_right (measure_mono fun V hV => ?_) _) h1
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hP0.le (not_le.1 hV).le n)
  have hsub : {V : Site l → ℝ | ¬PatchBound h P (residual c V)} ⊆
      ⋃ z ∈ hatNodes l (formLen h), {V | ¬formWeight h h
        (square (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ)) (4 * formLen h + 1))
          (torusPull z (residual c V)) ≤ P} := by
    intro V hV
    simp only [PatchBound, Set.mem_ofPred_eq, not_forall] at hV
    obtain ⟨z, hz, hV⟩ := hV
    exact Set.mem_biUnion hz hV
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun z _ => hone z).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the exponent: `R² P⁻ⁿ ≤ P^{2 - n} ≤ P^{-D}`
  have hpow : P ^ 2 / P ^ n ≤ P ^ (-D) := by
    have e : P ^ 2 / P ^ n = P ^ (-(⌈D⌉₊ : ℝ)) := by
      rw [hn, pow_add, div_mul_cancel_right₀ (by positivity), Real.rpow_neg hP0.le,
        Real.rpow_natCast]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [H.R_ge, H.R_le])
      (neg_le_neg (Nat.le_ceil D))
  calc ((hatNodes l (formLen h)).card : ℝ) * (M n / P ^ n)
      ≤ 25 * P ^ 2 * (M n / P ^ n) := by
        refine mul_le_mul_of_nonneg_right ((patches_card H).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0.le H.R_le 2) (by norm_num)
    _ = 25 * M n * (P ^ 2 / P ^ n) := by ring
    _ ≤ 25 * M n * P ^ (-D) := mul_le_mul_of_nonneg_left hpow (by positivity)

/-! ### The count -/

/-- A site of the torus has four steps, counted with multiplicity. -/
private theorem patches_hop_row (x : Site l) : ∑ y, ‖hopping l x y‖ ≤ 4 := by
  have h1 : ∀ (P : Prop) [Decidable P], ‖(if P then (1 : ℂ) else 0)‖ = if P then 1 else 0 := by
    intro P _
    split_ifs <;> simp
  have h : ∀ y, ‖hopping l x y‖ ≤ (if y = x + (1, 0) then 1 else 0) +
      (if y = x - (1, 0) then 1 else 0) + (if y = x + (0, 1) then 1 else 0) +
      (if y = x - (0, 1) then (1 : ℝ) else 0) := by
    intro y
    simp only [hopping, Matrix.of_apply]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;> exact (h1 _).le
  refine (Finset.sum_le_sum fun y _ => h y).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-- The entries of `K` off the diagonal. -/
private theorem patches_offdiag {sg κ : ℝ} (hsg : IsEdgeSign sg) (hκ : 0 ≤ κ) (lam E : ℝ)
    (U : Site l → ℝ) {x y : Site l} (h : x ≠ y) :
    ‖torusK sg lam κ E U x y‖ = κ * ‖hopping l x y‖ := by
  have h1 : ‖(sg : ℂ)‖ = 1 := by
    rcases hsg with rfl | rfl <;> simp
  simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul, mul_zero, add_zero, zero_sub]
  rw [norm_mul, norm_neg, norm_mul, h1, one_mul, Complex.norm_real, Real.norm_of_nonneg hκ]

/-- The partition into patches of radius `2L` and its gradient cost, at most `2 · 20` in the units
of `K`, §69.2 [ss:limit:2]. -/
private theorem patches_partition {h R P : ℝ} (H : GapRange h R P l) :
    ∃ w : Site l → Site l → ℝ, (∀ x, ∑ c ∈ hatNodes l (formLen h), w c x ^ 2 = 1) ∧
      (∀ c x, w c x ≠ 0 → x ∈ tball c (2 * formLen h)) ∧
      ∀ sg E : ℝ, IsEdgeSign sg → ∀ (U : Site l → ℝ) (x : Site l),
        ∑ y, (∑ c ∈ hatNodes l (formLen h), (w c x - w c y) ^ 2) *
          ‖torusK sg h (invDisorder h) E U x y‖ ≤ 2 * 20 := by
  obtain ⟨hL, hLh, hl⟩ := patches_len H
  have hh := H.h_pos
  obtain ⟨w, -, hsupp, hsq, hgrad⟩ := torusHats hL (by omega : 2 * formLen h ≤ l)
  have hL0 : (0 : ℝ) < formLen h := by exact_mod_cast hL
  have hκ : 0 ≤ invDisorder h := inv_nonneg.2 (sq_nonneg h)
  have hcost : (Real.pi / formLen h) ^ 2 * invDisorder h ≤ 10 := by
    have e : (Real.pi / formLen h) ^ 2 * invDisorder h =
        Real.pi ^ 2 / ((formLen h : ℝ) * h) ^ 2 := by
      unfold invDisorder
      field_simp
    rw [e]
    refine (div_le_self (sq_nonneg _) (one_le_pow₀ hLh)).trans ?_
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  refine ⟨w, hsq, fun c x hc => ?_, fun sg E hsg U x => ?_⟩
  · have h1 := hsupp c x hc
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  · have key : ∀ y, (∑ c ∈ hatNodes l (formLen h), (w c x - w c y) ^ 2) *
        ‖torusK sg h (invDisorder h) E U x y‖ ≤ 10 * ‖hopping l x y‖ := by
      intro y
      by_cases hxy : x = y
      · subst hxy
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, zero_mul]
        positivity
      rw [patches_offdiag hsg hκ h E U hxy, ← mul_assoc]
      by_cases h0 : hopping l x y = 0
      · rw [h0, norm_zero, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (hgrad x y h0).1 hκ).trans hcost) (norm_nonneg _)
    refine (Finset.sum_le_sum fun y _ => key y).trans ?_
    rw [← Finset.mul_sum]
    linarith [patches_hop_row x]

/-- An eigenvector on a square of the plane, extended by zero: its form is the eigenvalue. -/
private theorem patches_eigen {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h) (κ E : ℝ) (a : Plane)
    (m : ℕ) (ω : Plane → ℝ) (i : Fin m × Fin m) :
    ∃ v : Plane → ℂ, (∀ x ∉ square a m, v x = 0) ∧ mass v = 1 ∧
      (dirOp_isHermitian κ (dirPot lam κ E a m ω)).eigenvalues i =
        κ * h ^ 2 * localForm lam h ω v + κ * (E - shiftedEdge lam) := by
  obtain ⟨hK, -⟩ : ∃ hK : (dirOp κ (dirPot lam κ E a m ω)).IsHermitian, True :=
    ⟨dirOp_isHermitian _ _, trivial⟩
  obtain ⟨e, he'⟩ : ∃ e : Fin m × Fin m → Plane, ∀ p, e p = (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) :=
    ⟨_, fun _ => rfl⟩
  have he : Function.Injective e := by
    intro p q hpq
    simp only [he', Prod.mk.injEq, add_right_inj, Nat.cast_inj] at hpq
    exact Prod.ext (Fin.ext hpq.1) (Fin.ext hpq.2)
  obtain ⟨v, hvdef⟩ : ∃ v : Plane → ℂ, v = Function.extend e (⇑(hK.eigenvectorBasis i)) 0 :=
    ⟨_, rfl⟩
  have hvp : ∀ p, v (e p) = hK.eigenvectorBasis i p := fun p => by
    rw [hvdef]
    exact he.extend_apply _ _ p
  have hr : ∀ x ∉ Set.range e, v x = 0 := fun x hx => by
    rw [hvdef]
    exact Function.extend_apply' _ _ _ hx
  have hv : ∀ x ∉ square a m, v x = 0 := by
    refine fun x hx => hr x ?_
    rintro ⟨p, rfl⟩
    refine hx ?_
    have := p.1.isLt
    have := p.2.isLt
    simp only [he', square, Finset.mem_product, Finset.mem_Ico]
    omega
  have hunit : ∑ p, ‖hK.eigenvectorBasis i p‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hK.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hmass : mass v = 1 := by
    rw [mass, ← hunit, ← he.tsum_eq (f := fun x => ‖v x‖ ^ 2), tsum_fintype]
    · exact Finset.sum_congr rfl fun p _ => by rw [hvp]
    · intro x hx
      by_contra h
      exact hx (by simp only [hr x h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow])
  refine ⟨v, hv, hmass, ?_⟩
  have hform := dirOp_form_eq hlam hh κ E a m ω v hv
  simp only [← he', hvp] at hform
  rw [hK.mulVec_eigenvectorBasis i, hmass, mul_one] at hform
  rw [← hform]
  have hterm : ∀ p, (star (hK.eigenvectorBasis i p) *
      (hK.eigenvalues i • ⇑(hK.eigenvectorBasis i)) p).re =
      hK.eigenvalues i * ‖hK.eigenvectorBasis i p‖ ^ 2 := by
    intro p
    rw [Pi.smul_apply, Complex.real_smul, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [Complex.re_sum, Finset.sum_congr rfl fun p _ => hterm p, ← Finset.mul_sum, hunit, mul_one]

omit [NeZero l] in
/-- The potential of the local operator with corner `c - r` in torus coordinates is the potential
seen from `c` on the square with corner `-r`. -/
private theorem patches_dirPot (lam κ E : ℝ) (m r : ℕ) (c : Site l) (U : Site l → ℝ) :
    dirPot lam κ E (0, 0) m (torusPull (c.1 - (r : ZMod l), c.2 - (r : ZMod l)) U) =
      dirPot lam κ E (-(r : ℤ), -(r : ℤ)) m (torusPull c U) := by
  have key : ∀ (a : ZMod l) (k : ℕ), a - (r : ZMod l) + ((0 + (k : ℤ) : ℤ) : ZMod l) =
      a + ((-(r : ℤ) + (k : ℤ) : ℤ) : ZMod l) := by
    intro a k
    push_cast
    ring
  funext p
  simp only [dirPot, torusPull, key]

/-- The weight of the compression of `K` to a patch is at most a constant times the square of the
least form weight, §69.2 [ss:limit:2]. -/
private theorem patches_weight : ∃ C : ℝ, 0 < C ∧ ∀ (h R P : ℝ) (l : ℕ) [NeZero l],
    GapRange h R P l → ∀ sg, IsEdgeSign sg → ∀ (U : Site l → ℝ) (c : Site l),
      boxWeight sg h (invDisorder h) (shiftedEdge h) (tball c (2 * formLen h)) U ≤
        C * formWeight h h (square (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ))
          (4 * formLen h + 1)) (torusPull c U) ^ 2 := by
  obtain ⟨C, hC, hcount⟩ := specCount_dirOp_le (a₀ := 5) (by norm_num)
  refine ⟨C + 2, by positivity, fun h R P l _ H sg hsg U c => ?_⟩
  obtain ⟨hL, hLh, hl⟩ := patches_len H
  have hh := H.h_pos
  have hκ : invDisorder h * h ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have hside : 2 * (2 * formLen h) + 1 = 4 * formLen h + 1 := by ring
  have hcorner : ((2 * formLen h : ℕ) : ℤ) = 2 * (formLen h : ℤ) := by push_cast; ring
  have hm : ((4 * formLen h + 1 : ℕ) : ℝ) ≤ 5 * formLen h := by
    exact_mod_cast (by omega : 4 * formLen h + 1 ≤ 5 * formLen h)
  rw [(boxWeight_ball hsg h (invDisorder h) (shiftedEdge h) U c (r := 2 * formLen h)
    (by omega)).1, patches_dirPot, hside, hcorner]
  obtain ⟨W, hW⟩ : ∃ W, W = formWeight h h (square (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ))
    (4 * formLen h + 1)) (torusPull c U) := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by
    rw [hW]
    exact ((formWeight_spec hh _ _).2 le_rfl).1
  have h3 := (opWeight_spec (dirOp_isHermitian (invDisorder h) (dirPot h (invDisorder h)
    (shiftedEdge h) (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ)) (4 * formLen h + 1)
      (torusPull c U)))).2.2.2 (C * W ^ 2) (W ^ 2) (by positivity)
    (fun T hT => by
      rw [hW]
      exact hcount h h (invDisorder h) (shiftedEdge h) hh hh H.h_le hκ.ge le_rfl _ _ hm _ T hT)
    fun i => by
      obtain ⟨v, hv, hmass, he⟩ := patches_eigen hh hh (invDisorder h) (shiftedEdge h)
        (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ)) (4 * formLen h + 1) (torusPull c U) i
      have h4 := neg_formWeight_sq_le (lam := h) hh _ (torusPull c U) v hv
      rw [hmass, mul_one, ← hW] at h4
      rwa [he, hκ, one_mul, sub_self, mul_zero, add_zero]
  rw [← hW]
  linarith [one_le_pow₀ (n := 2) hW1]

/-- The multiset of eigenvalues of the compression to the whole index set. -/
private theorem patches_univ_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    Finset.univ.val.map (compress_isHermitian hK Finset.univ).eigenvalues =
      Finset.univ.val.map hK.eigenvalues := by
  have e : (compress K Finset.univ).charpoly = K.charpoly :=
    Matrix.charpoly_reindex (Equiv.subtypeUnivEquiv fun x : n => Finset.mem_univ x).symm K
  have h := (compress_isHermitian hK Finset.univ).roots_charpoly_eq_eigenvalues
  rw [e, hK.roots_charpoly_eq_eigenvalues, ← Multiset.map_map, ← Multiset.map_map] at h
  exact (Multiset.map_injective Complex.ofReal_injective h).symm

/-- The compression to the whole index set has the same count. -/
private theorem patches_univ_count {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : K.IsHermitian) (T : ℝ) :
    specCount (compress_isHermitian hK Finset.univ) T = specCount hK T := by
  have h := congrArg (Multiset.countP (· ≤ T)) (patches_univ_eigenvalues hK)
  rw [Multiset.countP_map, Multiset.countP_map] at h
  exact h

/-- The weight of a matrix is at most twice the weight of its compression to the whole index
set. -/
private theorem patches_univ_weight {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    opWeight hK ≤ 2 * opWeight (compress_isHermitian hK Finset.univ) := by
  obtain ⟨h1, h2, h3, -⟩ := opWeight_spec (compress_isHermitian hK Finset.univ)
  have h4 := (opWeight_spec hK).2.2.2 (opWeight (compress_isHermitian hK Finset.univ))
    (opWeight (compress_isHermitian hK Finset.univ) - 1) (by linarith)
    (fun T hT => by rw [← patches_univ_count hK]; exact h2 T hT) fun i => by
      have hi : hK.eigenvalues i ∈
          Finset.univ.val.map (compress_isHermitian hK Finset.univ).eigenvalues := by
        rw [patches_univ_eigenvalues hK]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 hi
      rw [← hj]
      linarith [h3 j]
  linarith

/-- A real diagonal of modulus at most `R` raises the ceiling of the count by at most `R`,
§71.1 [ss:support:1]. -/
private theorem patches_diag_count {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) {Z : n → ℝ} {R : ℝ} (hZ : ∀ x, |Z x| ≤ R) (T : ℝ) :
    specCount (addDiag_isHermitian hK Z) T ≤ specCount hK (T + R) := by
  have hdot : ∀ (M : Matrix n n ℂ) (u : n → ℂ),
      star u ⬝ᵥ M.mulVec u = ∑ x, star (u x) * M.mulVec u x := fun M u => by
    simp only [dotProduct, Pi.star_apply]
  have hsq : ∀ u : n → ℂ, star u ⬝ᵥ u = ((∑ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, ← starRingEnd_apply, Complex.conj_mul', Complex.ofReal_pow]
  have hdim : specCount (addDiag_isHermitian hK Z) T = Module.finrank ℂ
      (Anderson2D.interlace_span (addDiag_isHermitian hK Z) fun j =>
        (addDiag_isHermitian hK Z).eigenvalues j ≤ T) := by
    rw [Anderson2D.interlace_finrank_span, specCount]
  rw [hdim]
  refine finrank_le_specCount hK _ LinearMap.id (fun f _ h0 => h0) fun f hf => ?_
  simp only [LinearMap.id_apply]
  -- the form of `K + Z` on the low eigenvectors
  have h1 : (∑ x, star (f x) * (addDiag K Z).mulVec f x).re ≤ T * ∑ x, ‖f x‖ ^ 2 := by
    have hq := congrArg Complex.re
      (Anderson2D.interlace_quad (addDiag_isHermitian hK Z) f T)
    rw [hdot, hsq, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_re] at hq
    have hneg : ∑ j, ((addDiag_isHermitian hK Z).eigenvalues j - T) *
        ‖(star ((addDiag_isHermitian hK Z).eigenvectorUnitary : Matrix n n ℂ)).mulVec f j‖ ^ 2 ≤
          0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      by_cases hj : (addDiag_isHermitian hK Z).eigenvalues j ≤ T
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hj) (sq_nonneg _)
      · rw [Anderson2D.interlace_coord_eq_zero _ _ hf hj, norm_zero, zero_pow two_ne_zero,
          mul_zero]
    linarith
  have h2 : (∑ x, star (f x) * (addDiag K Z).mulVec f x).re =
      (∑ x, star (f x) * K.mulVec f x).re + ∑ x, Z x * ‖f x‖ ^ 2 := by
    rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [addDiag, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, mul_add, Complex.add_re,
      mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have h3 : -(R * ∑ x, ‖f x‖ ^ 2) ≤ ∑ x, Z x * ‖f x‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_right (abs_le.1 (hZ x)).1 (sq_nonneg ‖f x‖)
    linarith
  rw [h2] at h1
  linarith

/-- The energy of `scaledK` at `u = 0` is the shifted edge. -/
private theorem patches_energy (h : ℝ) : shiftedEdge h - h ^ 2 * 0 = shiftedEdge h := by
  rw [mul_zero, sub_zero]

/-- The number of eigenvalues of `K + Z` below a level on the good event: min-max after a partition
into patches, §69.2 [ss:limit:2]. The diagonal raises the ceiling by at most `R`,
§71.1 [ss:support:1]. -/
theorem specCount_patch : ∃ C : ℝ, 0 < C ∧ ∀ (h R P : ℝ) (l : ℕ) [NeZero l], GapRange h R P l →
    ∀ sg, IsEdgeSign sg → ∀ Z U : Site l → ℝ, (∀ x, |Z x| ≤ R) → PatchBound h P U →
      ∀ T : ℝ, 0 ≤ T →
        (specCount (gapK_isHermitian sg h Z U) T : ℝ) ≤ C * R ^ 2 * P ^ 2 * (1 + T + R) := by
  obtain ⟨C, hC, hpatch⟩ := patches_weight
  refine ⟨1075 * C, by positivity, fun h R P l _ H sg hsg Z U hZ hU T hT => ?_⟩
  have hh := H.h_pos
  have hR0 : 0 < R := by linarith [H.R_ge]
  obtain ⟨w, hsq, hsupp, hcost⟩ := patches_partition H
  have hK : (torusK sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0) U).IsHermitian :=
    torusK_isHermitian _ _ _ _ _
  -- the weight of the whole torus
  have h1 : opWeight (compress_isHermitian hK Finset.univ) ≤ 43 * (25 * R ^ 2 * (C * P ^ 2)) := by
    refine (opWeight_partition hK (D := Finset.univ) Finset.univ_nonempty
      (N := hatNodes l (formLen h)) (w := w) (ε := 20) (by norm_num) (fun x _ => hsq x)
      (fun x _ => hcost sg _ hsg U x) (X := fun c => tball c (2 * formLen h))
      fun c _ x _ hc => hsupp c x hc).trans ?_
    rw [show (3 + 2 * 20 : ℝ) = 43 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h2 : ∀ c ∈ hatNodes l (formLen h),
        opWeight (compress_isHermitian hK (tball c (2 * formLen h))) ≤ C * P ^ 2 := by
      intro c hc
      have h3 := hpatch h R P l H sg hsg U c
      rw [← patches_energy h, boxWeight] at h3
      have hW0 := zero_le_one.trans ((formWeight_spec (lam := h) hh (square
        (-(2 * formLen h : ℤ), -(2 * formLen h : ℤ)) (4 * formLen h + 1)) (torusPull c U)).2
          le_rfl).1
      exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW0 (hU c hc) 2) hC.le)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (patches_card H) (by positivity)
  have h2 : (specCount (gapK_isHermitian sg h Z U) T : ℝ) ≤ specCount hK (T + R) := by
    exact_mod_cast patches_diag_count hK hZ T
  have h3 := (opWeight_spec (compress_isHermitian hK Finset.univ)).2.1 (T + R) (by linarith)
  rw [patches_univ_count hK] at h3
  calc (specCount (gapK_isHermitian sg h Z U) T : ℝ)
      ≤ opWeight (compress_isHermitian hK Finset.univ) * (1 + (T + R)) := h2.trans h3
    _ ≤ 43 * (25 * R ^ 2 * (C * P ^ 2)) * (1 + (T + R)) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
    _ = 1075 * C * R ^ 2 * P ^ 2 * (1 + T + R) := by ring

/-! ### The moments of the counts -/

/-- Every site of the torus of side `l` is in the ball of radius `l`. -/
private theorem patches_tball (x : Site l) : Finset.univ ⊆ tball x l := by
  intro z _
  have h : ∀ a b : ZMod l, cyclicDist a b ≤ l := fun a b =>
    (min_le_left _ _).trans (ZMod.val_lt _).le
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le (h _ _) (h _ _)⟩

/-- **The moments of the counts of §69.2 [ss:limit:2].** One plus the negative part of the lowest
eigenvalue plus the least common bound of `#{v_j ≤ w} / (1 + w)`, `w ≥ 0`, has all moments bounded
by powers of `R`, uniformly in the mesh, for the full and for the centred field. -/
theorem opWeight_moment : ∃ C : ℕ → ℝ, ∀ (h R : ℝ) (l : ℕ) [NeZero l], GapRange h R R l →
    ∀ sg, IsEdgeSign sg → ∀ (c : Bool) (k : ℕ),
      ∫⁻ V, ENNReal.ofReal (opWeight (torusK_isHermitian sg h (invDisorder h)
        (shiftedEdge h - h ^ 2 * 0) (residual c V)) ^ k) ∂noiseLaw l ≤
          ENNReal.ofReal (C k * R ^ (2 * k)) := by
  obtain ⟨C₁, h₁⟩ := dirWeight_moment
  obtain ⟨C₂, h₂⟩ := dirWeight_centred_moment
  refine ⟨fun k => 32 ^ k * max 0 (max (C₁ k) (C₂ k)), fun h R l _ H sg hsg c k => ?_⟩
  obtain ⟨hL, hLh, hl⟩ := patches_len H
  have hh := H.h_pos
  have hR0 : 0 < R := by linarith [H.R_ge]
  have hs : h * Real.sqrt 1 = h := by rw [Real.sqrt_one, mul_one]
  have hlen : scaleLen h 1 = formLen h := by rw [scaleLen, hs]
  have hL0 : (0 : ℝ) < formLen h := by exact_mod_cast hL
  have hS : IsScale h 1 (invDisorder h) := by
    refine ⟨hh, H.h_le, le_rfl, by rw [hs]; exact H.h_le, ?_, ?_⟩
    · rw [hs, invDisorder, inv_mul_cancel₀ (by positivity)]
    · rw [hs, invDisorder, ← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2
  have hE : shiftedEdge h ≤ shiftedEdge h - h ^ 2 * 0 + (1 - 1) * (h * Real.sqrt 1) ^ 2 := by
    rw [mul_zero, sub_zero, sub_self, zero_mul, add_zero]
  -- the bound for the compression to the whole torus
  have hbox : ∫⁻ V, ENNReal.ofReal (boxWeight sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
      Finset.univ (residual c V) ^ k) ∂noiseLaw l ≤
        ENNReal.ofReal (max 0 (max (C₁ k) (C₂ k)) * (((l : ℝ) / formLen h) ^ 2) ^ k) := by
    have hle : ∀ {A : ℝ}, A ≤ max (C₁ k) (C₂ k) →
        ENNReal.ofReal (A * (((l : ℝ) / formLen h) ^ 2) ^ k) ≤
          ENNReal.ofReal (max 0 (max (C₁ k) (C₂ k)) * (((l : ℝ) / formLen h) ^ 2) ^ k) :=
      fun hA => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hA.trans (le_max_right _ _)) (by positivity))
    cases c
    · have h3 := h₁ sg h 1 (invDisorder h) (shiftedEdge h - h ^ 2 * 0) 1 hsg hS le_rfl hE l
        (by rw [hlen]; omega) 0 l (by rw [hlen]; omega) Finset.univ (patches_tball 0) k
      rw [hlen, mul_one] at h3
      simp only [residual, Bool.cond_false]
      exact h3.trans (hle (le_max_left _ _))
    · have h3 := h₂ sg h 1 (invDisorder h) (shiftedEdge h - h ^ 2 * 0) 1 hsg hS le_rfl hE l
        (by rw [hlen]; omega) 0 l (by rw [hlen]; omega) Finset.univ (patches_tball 0) Finset.univ
        (by
          rw [hlen, Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
          exact Nat.mul_le_mul (by omega) (by omega)) k
      rw [hlen, mul_one] at h3
      simp only [residual, Bool.cond_true]
      exact h3.trans (hle (le_max_right _ _))
  have hratio : (l : ℝ) / formLen h ≤ 4 * R := by
    refine le_trans ?_ H.side_le
    rw [div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hLh (Nat.cast_nonneg (α := ℝ) l)
    linarith
  have hpow : (2 : ℝ) ^ k * (((l : ℝ) / formLen h) ^ 2) ^ k ≤ 32 ^ k * R ^ (2 * k) := by
    calc (2 : ℝ) ^ k * (((l : ℝ) / formLen h) ^ 2) ^ k ≤ 2 ^ k * ((4 * R) ^ 2) ^ k := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) hratio 2) k) (by positivity)
      _ = 32 ^ k * R ^ (2 * k) := by
          rw [← mul_pow, pow_mul, ← mul_pow]
          congr 1
          ring
  calc ∫⁻ V, ENNReal.ofReal (opWeight (torusK_isHermitian sg h (invDisorder h)
        (shiftedEdge h - h ^ 2 * 0) (residual c V)) ^ k) ∂noiseLaw l
      ≤ ∫⁻ V, ENNReal.ofReal (2 ^ k) * ENNReal.ofReal (boxWeight sg h (invDisorder h)
          (shiftedEdge h - h ^ 2 * 0) Finset.univ (residual c V) ^ k) ∂noiseLaw l := by
        refine lintegral_mono fun V => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
          (zero_le_one.trans (opWeight_spec _).1) (patches_univ_weight _) k)
    _ = ENNReal.ofReal (2 ^ k) * ∫⁻ V, ENNReal.ofReal (boxWeight sg h (invDisorder h)
          (shiftedEdge h - h ^ 2 * 0) Finset.univ (residual c V) ^ k) ∂noiseLaw l :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 ^ k) *
          ENNReal.ofReal (max 0 (max (C₁ k) (C₂ k)) * (((l : ℝ) / formLen h) ^ 2) ^ k) :=
        mul_le_mul_right hbox _
    _ ≤ ENNReal.ofReal (32 ^ k * max 0 (max (C₁ k) (C₂ k)) * R ^ (2 * k)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_left hpow (le_max_left 0 (max (C₁ k) (C₂ k)))
        linarith

end AndersonEdge
