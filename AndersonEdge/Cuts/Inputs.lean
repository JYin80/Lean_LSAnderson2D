module

public import AndersonEdge.Cuts.Partition
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The two local inputs on large sets

(D1) and (D2) of §4.1 [ext:3.1] for every subset of a ball of radius `ρ ≥ L` of a torus, the whole
torus included, by patching from squares of side `O(L)`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-! ### Patches of a ball of the torus -/

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private theorem inputs_cyclic {l : ℕ} [NeZero l] (a b : ZMod l) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The triangle inequality for the cyclic distance. -/
private theorem inputs_cyclic_triangle {l : ℕ} [NeZero l] (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [inputs_cyclic, inputs_cyclic, inputs_cyclic]
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

/-- The triangle inequality for the max distance, with the middle point first. -/
private theorem inputs_triangle {l : ℕ} [NeZero l] (x c z : Site l) :
    torusDist c z ≤ torusDist x c + torusDist x z := by
  have h : ∀ a b : ZMod l, cyclicDist a b = cyclicDist b a := fun _ _ => min_comm _ _
  have h1 := inputs_cyclic_triangle c.1 x.1 z.1
  have h2 := inputs_cyclic_triangle c.2 x.2 z.2
  rw [h c.1 x.1] at h1
  rw [h c.2 x.2] at h2
  exact max_le (h1.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (h2.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- A site of the torus has four steps, counted with multiplicity. -/
private theorem inputs_hop_row {l : ℕ} [NeZero l] (x : Site l) :
    ∑ y, ‖hopping l x y‖ ≤ 4 := by
  have h : ∀ y, ‖hopping l x y‖ ≤ (if y = x + (1, 0) then 1 else 0) +
      (if y = x - (1, 0) then 1 else 0) + (if y = x + (0, 1) then 1 else 0) +
      (if y = x - (0, 1) then (1 : ℝ) else 0) := by
    intro y
    have h1 : ∀ P : Prop, ∀ _ : Decidable P, ‖(if P then (1 : ℂ) else 0)‖ = if P then 1 else 0 := by
      intro P _
      split_ifs <;> simp
    simp only [hopping, Matrix.of_apply]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;> exact (h1 _ _).le
  refine (Finset.sum_le_sum fun y _ => h y).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-- The entries of `K` off the diagonal. -/
private theorem inputs_offdiag {l : ℕ} [NeZero l] {sg κ : ℝ} (hsg : IsEdgeSign sg) (hκ : 0 ≤ κ)
    (lam E : ℝ) (V : Site l → ℝ) {x y : Site l} (h : x ≠ y) :
    ‖torusK sg lam κ E V x y‖ = κ * ‖hopping l x y‖ := by
  have h1 : ‖(sg : ℂ)‖ = 1 := by
    rcases hsg with rfl | rfl <;> simp
  simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul, mul_zero, add_zero, zero_sub]
  rw [norm_mul, norm_neg, norm_mul, h1, one_mul, Complex.norm_real, Real.norm_of_nonneg hκ]

/-- The patches of radius `a - 1` that meet a ball of radius `ρ`, their number, the quadratic
partition of unity and its gradient cost, §4.1 [ext:3.1]. -/
private theorem inputs_patches {l a : ℕ} [NeZero l] (ha : 1 ≤ a) (hl : 2 * a ≤ l) (x₀ : Site l)
    (ρ : ℕ) : ∃ (N : Finset (Site l)) (w : Site l → Site l → ℝ),
      (N.card : ℝ) ≤ 4 * (4 * (ρ / a) + 7) * (2 * (ρ / a) + 5) ∧
      (∀ x ∈ tball x₀ ρ, ∑ c ∈ N, w c x ^ 2 = 1) ∧
      (∀ c x, w c x ≠ 0 → x ∈ tball c (a - 1)) ∧
      ∀ sg lam κ E : ℝ, IsEdgeSign sg → 0 ≤ κ →
        ∀ (V : Site l → ℝ) (D : Finset (Site l)) (x : Site l),
        ∑ y ∈ D, (∑ c ∈ N, (w c x - w c y) ^ 2) * ‖torusK sg lam κ E V x y‖ ≤
          2 * (2 * Real.pi ^ 2 * κ / a ^ 2) := by
  classical
  obtain ⟨w, -, hsupp, hsq, hgrad⟩ := torusHats ha hl
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  set N := (hatNodes l a).filter fun c => 0 ≤ torusDist c x₀ ∧ torusDist c x₀ ≤ ρ + a with hN
  refine ⟨N, w, ?_, fun x hx => ?_, fun c x h => ?_, fun sg lam κ E hsg hκ V D x => ?_⟩
  · refine (hatNodes_annulus ha hl x₀ (Nat.zero_le (ρ + a))).trans (le_of_eq ?_)
    push_cast
    field_simp
    ring
  · rw [← hsq x]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hcN => ?_
    by_contra h
    have h1 := hsupp c x fun h0 => h (by rw [h0, zero_pow two_ne_zero])
    have h2 := (Finset.mem_filter.1 hx).2
    have h3 := inputs_triangle x c x₀
    exact hcN (Finset.mem_filter.2 ⟨hc, Nat.zero_le _, by omega⟩)
  · have h1 := hsupp c x h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  · have key : ∀ y, (∑ c ∈ N, (w c x - w c y) ^ 2) * ‖torusK sg lam κ E V x y‖ ≤
        (Real.pi / a) ^ 2 * κ * ‖hopping l x y‖ := by
      intro y
      by_cases hxy : x = y
      · subst hxy
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, zero_mul]
        positivity
      rw [inputs_offdiag hsg hκ lam E V hxy, mul_assoc]
      by_cases h0 : hopping l x y = 0
      · rw [h0, norm_zero, mul_zero, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right (le_trans ?_ (hgrad x y h0).1) (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => sq_nonneg _
    refine (Finset.sum_le_sum fun y _ => key y).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      fun _ _ _ => by positivity).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (inputs_hop_row x) (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring

/-- At most `308 (ρ / L)²` patches of size `a ≥ L` meet a ball of radius `ρ ≥ L`. -/
private theorem inputs_card {n ρ a L : ℝ} (hL : 0 < L) (hLa : L ≤ a) (hρ : L ≤ ρ)
    (h : n ≤ 4 * (4 * (ρ / a) + 7) * (2 * (ρ / a) + 5)) : n ≤ 308 * (ρ / L) ^ 2 := by
  have hb : 1 ≤ ρ / L := (one_le_div hL).2 hρ
  have h1 : ρ / a ≤ ρ / L := div_le_div_of_nonneg_left (by linarith) hL hLa
  have h0 : 0 ≤ ρ / a := div_nonneg (by linarith) (by linarith)
  refine h.trans ?_
  set b := ρ / L
  set q := ρ / a
  calc 4 * (4 * q + 7) * (2 * q + 5) ≤ 4 * (4 * b + 7 * b) * (2 * b + 5 * b) := by
        gcongr <;> linarith
    _ = 308 * b ^ 2 := by ring

/-- Relations between `h = λ√s`, `L` and `κ`, §4 [ext:3]. -/
private theorem inputs_scale {lam s κ : ℝ} (hS : IsScale lam s κ) :
    0 < lam * Real.sqrt s ∧ 1 ≤ scaleLen lam s ∧ 0 ≤ κ ∧ κ * (lam * Real.sqrt s) ^ 2 ≤ 4 := by
  have hs0 : 0 < s := by linarith [hS.one_le]
  have hh : 0 < lam * Real.sqrt s := mul_pos hS.lam_pos (Real.sqrt_pos.2 hs0)
  have h1 := hS.h_le
  have hκ := hS.le_kappa
  have hκL := hS.kappa_le
  set h := lam * Real.sqrt s
  have hκ0 : 0 ≤ κ := by
    by_contra hc
    linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (sq_nonneg h)]
  refine ⟨hh, Nat.one_le_ceil_iff.2 (by positivity), hκ0, ?_⟩
  have hL : (formLen h : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (formLen h : ℝ) * h ≤ 2 := by
    have h3 := mul_le_mul_of_nonneg_right hL.le hh.le
    rw [add_mul, one_div, inv_mul_cancel₀ hh.ne'] at h3
    linarith
  have h4 : 0 ≤ (formLen h : ℝ) * h := by positivity
  calc κ * h ^ 2 ≤ (formLen h : ℝ) ^ 2 * h ^ 2 := by gcongr
    _ = ((formLen h : ℝ) * h) ^ 2 := by ring
    _ ≤ 2 ^ 2 := pow_le_pow_left₀ h4 h2 2
    _ = 4 := by norm_num

/-- Reading a torus potential on the plane is measurable. -/
private theorem inputs_pull_measurable {l : ℕ} (z : Site l) :
    Measurable (torusPull z : (Site l → ℝ) → Plane → ℝ) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-! ### The gap -/

/-- The law on the torus of the event of (3.2) [gauge:close] on an embedded square. -/
private theorem inputs_close_law {l : ℕ} [NeZero l] (z : Site l) {m : ℕ} (hm : m ≤ l)
    (lam h ε : ℝ) :
    noiseLaw l {V | ¬FormClose lam h ε (square (0, 0) m) (torusPull z V)} =
      planeLaw {ω | ¬FormClose lam h ε (square (0, 0) m) ω} := by
  have hA : MeasurableSet {ω : Plane → ℝ | ¬FormClose lam h ε (square (0, 0) m) ω} :=
    (formClose_isClosed (square (0, 0) m)).measurableSet.compl
  have h1 := lintegral_torusPull z (a := (0, 0)) hm
    (F := Set.indicator {ω : Plane → ℝ | ¬FormClose lam h ε (square (0, 0) m) ω} 1)
    (measurable_one.indicator hA) fun ω ω' hω => by
      have := (form_congr (lam := lam) (h := h) (ε := ε) hω).1
      by_cases h0 : FormClose lam h ε (square (0, 0) m) ω
      · rw [Set.indicator_of_notMem (not_not.2 h0), Set.indicator_of_notMem
          (not_not.2 (this.1 h0))]
      · rw [Set.indicator_of_mem h0, Set.indicator_of_mem (mt this.2 h0)]
        rfl
  rw [lintegral_indicator_one hA] at h1
  rw [← h1]
  refine (lintegral_indicator_one (inputs_pull_measurable z hA)).symm.trans ?_
  rfl

/-- (D1) of §4.1 [ext:3.1] with `g = τ₀ / 4`. With `D` the whole torus it is the gap used in
§4.6 [ext:3.6] on short tori. -/
theorem dirGap_prob {τ₀ : ℝ} (hτ : 0 < τ₀) : ∃ (b₀ : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ sg lam s κ E : ℝ, IsEdgeSign sg → IsScale lam s κ →
      shiftedEdge lam + τ₀ * (lam * Real.sqrt s) ^ 2 ≤ E → ∀ (l : ℕ) [NeZero l],
      b₀ * scaleLen lam s ≤ l → ∀ (x : Site l) (ρ : ℕ), scaleLen lam s ≤ ρ → ∀ D ⊆ tball x ρ,
        noiseLaw l {V | ¬HasGap sg lam κ E (τ₀ / 4) D V} ≤
          ENNReal.ofReal (C * ((ρ : ℝ) / scaleLen lam s) ^ 2 * Real.exp (-c * s)) := by
  set ε := min (1 / 2) (τ₀ / (2 * Real.exp 1)) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hετ : ε * Real.exp (2 * ε) ≤ τ₀ / 2 := by
    calc ε * Real.exp (2 * ε) ≤ τ₀ / (2 * Real.exp 1) * Real.exp 1 :=
          mul_le_mul (min_le_right _ _) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
            (by positivity)
      _ = τ₀ / 2 := by field_simp
  set b₁ := ⌈8 * Real.pi ^ 2 / τ₀⌉₊ + 1 with hb₁
  have hb1 : (1 : ℝ) ≤ b₁ := Nat.one_le_cast.2 (Nat.le_add_left 1 _)
  have hb : 8 * Real.pi ^ 2 ≤ τ₀ * (b₁ : ℝ) ^ 2 := by
    have h1 : 8 * Real.pi ^ 2 / τ₀ ≤ b₁ := (Nat.le_ceil _).trans (by rw [hb₁]; push_cast; linarith)
    rw [div_le_iff₀ hτ] at h1
    nlinarith [mul_le_mul_of_nonneg_left hb1 (mul_pos hτ (zero_lt_one.trans_le hb1)).le]
  obtain ⟨c, C₁, hc, hC₁, hclose⟩ := localForm_close (a₀ := 2 * b₁) (by linarith) hε0
    (by linarith : ε < 1)
  refine ⟨2 * b₁, c, 308 * C₁, hc, by positivity, ?_⟩
  intro sg lam s κ E hsg hS hE l _ hl x ρ hρ D hD
  obtain ⟨hh, hL1, hκ0, -⟩ := inputs_scale hS
  have hκL := hS.kappa_le
  set L := scaleLen lam s with hLdef
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hbN : 1 ≤ b₁ := by omega
  have ha : 1 ≤ b₁ * L := Nat.mul_pos hbN hL1
  have hal : 2 * (b₁ * L) ≤ l := by rwa [← mul_assoc]
  have hLa : (L : ℝ) ≤ (b₁ * L : ℕ) := by
    push_cast
    exact le_mul_of_one_le_left hL0.le hb1
  obtain ⟨N, w, hcard, hsq, hsupp, hcost⟩ := inputs_patches ha hal x ρ
  have hcard' := inputs_card hL0 hLa (by exact_mod_cast hρ) hcard
  set r := b₁ * L - 1 with hr
  have hcostle : 2 * Real.pi ^ 2 * κ / ((b₁ * L : ℕ) : ℝ) ^ 2 ≤ τ₀ / 4 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hκL (show 0 ≤ 2 * Real.pi ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hb (sq_nonneg (L : ℝ))
    rw [mul_pow]
    change 2 * Real.pi ^ 2 * κ ≤ 2 * Real.pi ^ 2 * (L : ℝ) ^ 2 at h1
    linarith
  let z : Site l → Site l := fun d => (d.1 - (r : ZMod l), d.2 - (r : ZMod l))
  have hsub : {V | ¬HasGap sg lam κ E (τ₀ / 4) D V} ⊆ ⋃ d ∈ N,
      {V | ¬FormClose lam (lam * Real.sqrt s) ε (square (0, 0) (2 * r + 1))
        (torusPull (z d) V)} := by
    intro V hV
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hcon
    refine hV fun i => ?_
    have h1 := gap_partition (torusK_isHermitian sg lam κ E V) (D := D) (N := N) (w := w)
      (fun y hy => hsq y (hD hy)) (fun y _ => hcost sg lam κ E hsg hκ0 V D y)
      (X := fun d => tball d r) (fun d _ y _ h => hsupp d y h) (g := τ₀ / 2)
      (fun d hd => ((boxWeight_ball hsg lam κ E V d (r := r) (by omega)).2 (τ₀ / 2)).2
        (gap_of_formClose hS.lam_pos hh hε0 (by linarith) hετ hS.le_kappa hE (hcon d hd))) i
    linarith
  have hm : ((2 * r + 1 : ℕ) : ℝ) ≤ 2 * b₁ * formLen (lam * Real.sqrt s) := by
    have h1 : 2 * r + 1 ≤ 2 * (b₁ * L) := by omega
    calc ((2 * r + 1 : ℕ) : ℝ) ≤ ((2 * (b₁ * L) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = 2 * b₁ * L := by push_cast; ring
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun d _ => ((inputs_close_law (z d) (by omega) _ _ _).trans_le
    (hclose lam s hS.lam_pos hS.lam_le hS.one_le hS.h_le (0, 0) (2 * r + 1) hm))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (N.card : ℝ) * (C₁ * Real.exp (-c * s)) ≤
        308 * ((ρ : ℝ) / L) ^ 2 * (C₁ * Real.exp (-c * s)) := by gcongr
    _ = _ := by ring

/-! ### The weight -/

/-- An eigenvector on a plane square, extended by zero: its form is the eigenvalue. -/
private theorem inputs_eigen {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h) (κ E : ℝ) (m : ℕ)
    (ω : Plane → ℝ) (i : Fin m × Fin m) :
    ∃ v : Plane → ℂ, (∀ x ∉ square (0, 0) m, v x = 0) ∧ mass v = 1 ∧
      (dirOp_isHermitian κ (dirPot lam κ E (0, 0) m ω)).eigenvalues i =
        κ * h ^ 2 * localForm lam h ω v + κ * (E - shiftedEdge lam) := by
  set hK := dirOp_isHermitian κ (dirPot lam κ E (0, 0) m ω)
  let e : Fin m × Fin m → Plane := fun p => ((0, 0) : Plane) + (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ))
  have he' : ∀ p : Fin m × Fin m,
      (((0, 0) : Plane).1 + ((p.1 : ℕ) : ℤ), ((0, 0) : Plane).2 + ((p.2 : ℕ) : ℤ)) = e p :=
    fun _ => rfl
  have he : Function.Injective e := by
    intro p q hpq
    simp only [e, Prod.mk_add_mk, zero_add, Prod.mk.injEq, Nat.cast_inj] at hpq
    exact Prod.ext (Fin.ext hpq.1) (Fin.ext hpq.2)
  set v : Plane → ℂ := Function.extend e (⇑(hK.eigenvectorBasis i)) 0 with hvdef
  have hvp : ∀ p, v (e p) = hK.eigenvectorBasis i p := fun p => he.extend_apply _ _ p
  have hr : ∀ x ∉ Set.range e, v x = 0 := fun x hx => Function.extend_apply' _ _ _ hx
  have hv : ∀ x ∉ square (0, 0) m, v x = 0 := by
    refine fun x hx => hr x ?_
    rintro ⟨p, rfl⟩
    refine hx ?_
    have := p.1.isLt
    have := p.2.isLt
    simp only [e, square, Prod.mk_add_mk, zero_add, Finset.mem_product, Finset.mem_Ico]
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
  have hform := dirOp_form_eq hlam hh κ E (0, 0) m ω v hv
  simp only [he', hvp] at hform
  rw [hK.mulVec_eigenvectorBasis i, hmass, mul_one] at hform
  rw [← hform]
  have : ∀ p, (star (hK.eigenvectorBasis i p) *
      (hK.eigenvalues i • ⇑(hK.eigenvectorBasis i)) p).re =
      hK.eigenvalues i * ‖hK.eigenvectorBasis i p‖ ^ 2 := by
    intro p
    rw [Pi.smul_apply, Complex.real_smul, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [Complex.re_sum, Finset.sum_congr rfl fun p _ => this p, ← Finset.mul_sum, hunit, mul_one]

/-- `W ≤ C W_*²` on a plane square of side at most `2L`, §4.1 [ext:3.1]. -/
private theorem inputs_square : ∃ C : ℝ, 0 < C ∧ ∀ lam h κ E : ℝ, 0 < lam → 0 < h → h ≤ 1 →
    1 ≤ κ * h ^ 2 → κ * h ^ 2 ≤ 4 → 0 ≤ κ → shiftedEdge lam ≤ E → ∀ m : ℕ,
    (m : ℝ) ≤ 2 * formLen h → ∀ ω : Plane → ℝ,
      opWeight (dirOp_isHermitian κ (dirPot lam κ E (0, 0) m ω)) ≤
        C * formWeight lam h (square (0, 0) m) ω ^ 2 := by
  obtain ⟨C, hC, hcount⟩ := specCount_dirOp_le (a₀ := 2) (by norm_num)
  refine ⟨5 + C, by positivity, fun lam h κ E hlam hh h1 hκ hκ4 hκ0 hE m hm ω => ?_⟩
  have hw := ((formWeight_spec (lam := lam) hh (square (0, 0) m) ω).2 le_rfl).1
  set w := formWeight lam h (square (0, 0) m) ω with hwdef
  have h3 := (opWeight_spec (dirOp_isHermitian κ (dirPot lam κ E (0, 0) m ω))).2.2.2
    (C * w ^ 2) (4 * w ^ 2) (by positivity)
    (hcount lam h κ E hlam hh h1 hκ hE (0, 0) m hm ω) fun i => by
      obtain ⟨v, hv, hmass, he⟩ := inputs_eigen hlam hh κ E m ω i
      have h4 := neg_formWeight_sq_le (lam := lam) hh _ ω v hv
      rw [hmass, mul_one, ← hwdef] at h4
      rw [he]
      have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ κ * h ^ 2)
      have h6 := mul_le_mul_of_nonneg_right hκ4 (sq_nonneg w)
      have h7 := mul_nonneg hκ0 (sub_nonneg.2 hE)
      linarith
  have h8 : 1 ≤ w ^ 2 := one_le_pow₀ hw
  linarith

/-- The weight of every subset of a ball on each sample: a sum of squared form weights over the
patches, linear in `T`, §4.1 [ext:3.1]. -/
private theorem inputs_weight_le : ∃ C : ℝ, 0 < C ∧ ∀ sg lam s κ E T : ℝ, IsEdgeSign sg →
    IsScale lam s κ → 1 ≤ T → shiftedEdge lam ≤ E + (T - 1) * (lam * Real.sqrt s) ^ 2 →
    ∀ (l : ℕ) [NeZero l], 2 * scaleLen lam s ≤ l → ∀ (x : Site l) (ρ : ℕ), scaleLen lam s ≤ ρ →
    ∃ N : Finset (Site l), (N.card : ℝ) ≤ 308 * ((ρ : ℝ) / scaleLen lam s) ^ 2 ∧
      ∀ D ⊆ tball x ρ, ∀ V : Site l → ℝ, boxWeight sg lam κ E D V ≤ C * T * ∑ z ∈ N,
        formWeight lam (lam * Real.sqrt s) (square (0, 0) (2 * (scaleLen lam s - 1) + 1))
          (torusPull z V) ^ 2 := by
  classical
  obtain ⟨C, hC, hsquare⟩ := inputs_square
  refine ⟨4 * (3 + 4 * Real.pi ^ 2) * C, by positivity, ?_⟩
  intro sg lam s κ E T hsg hS hT hE l _ hl x ρ hρ
  obtain ⟨hh, hL1, hκ0, hκ4⟩ := inputs_scale hS
  have hκL := hS.kappa_le
  set L := scaleLen lam s with hLdef
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  obtain ⟨N, w, hcard, hsq, hsupp, hcost⟩ := inputs_patches hL1 hl x ρ
  have hcard' := inputs_card hL0 le_rfl (by exact_mod_cast hρ) hcard
  set r := L - 1 with hr
  let z : Site l → Site l := fun d => (d.1 - (r : ZMod l), d.2 - (r : ZMod l))
  have hz : Function.Injective z := fun d d' h => by
    simp only [z, Prod.mk.injEq, sub_left_inj] at h
    exact Prod.ext h.1 h.2
  refine ⟨N.image z, by rwa [Finset.card_image_of_injective _ hz], fun D hD V => ?_⟩
  rw [Finset.sum_image fun _ _ _ _ h => hz h]
  set h := lam * Real.sqrt s with hhdef
  set E' := E + (T - 1) * h ^ 2 with hE'
  set ε := 2 * Real.pi ^ 2 * κ / (L : ℝ) ^ 2 with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε : ε ≤ 2 * Real.pi ^ 2 := by
    rw [hεdef, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hκL (by positivity)
  set S := ∑ d ∈ N, formWeight lam h (square (0, 0) (2 * r + 1)) (torusPull (z d) V) ^ 2 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmem : x ∈ tball x ρ := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp [torusDist, cyclicDist]
  have hm : ((2 * r + 1 : ℕ) : ℝ) ≤ 2 * formLen h := by
    have h1 : 2 * r + 1 ≤ 2 * L := by omega
    calc ((2 * r + 1 : ℕ) : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by exact_mod_cast h1
      _ = 2 * L := by push_cast; ring
  -- the ball at the energy `E'`
  have hball : boxWeight sg lam κ E' (tball x ρ) V ≤ (3 + 4 * Real.pi ^ 2) * (C * S) := by
    have h1 := opWeight_partition (torusK_isHermitian sg lam κ E' V) (D := tball x ρ) ⟨x, hmem⟩
      (N := N) (w := w) hε0 hsq (fun y _ => hcost sg lam κ E' hsg hκ0 V _ y)
      (X := fun d => tball d r) fun d _ y _ h => hsupp d y h
    have h2 : ∑ d ∈ N, opWeight (compress_isHermitian (torusK_isHermitian sg lam κ E' V)
        (tball d r)) ≤ C * S := by
      rw [hSdef, Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      exact (boxWeight_ball hsg lam κ E' V d (r := r) (by omega)).1.trans_le
        (hsquare lam h κ E' hS.lam_pos hh hS.h_le hS.le_kappa hκ4 hκ0 hE (2 * r + 1) hm _)
    refine h1.trans (mul_le_mul (by linarith) h2 (Finset.sum_nonneg fun d _ =>
      zero_le_one.trans (opWeight_spec _).1) (by positivity))
  -- the shift from `E'` to `E`
  have hshift : boxWeight sg lam κ E D V ≤ 4 * T * boxWeight sg lam κ E' D V := by
    have h1 := opWeight_shift_le
      (compress_isHermitian (torusK_isHermitian sg lam κ E' V) D)
      (compress_isHermitian (torusK_isHermitian sg lam κ E V) D) (t := -(κ * h ^ 2 * (T - 1))) (by
        ext a b
        simp only [compress, torusK, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.add_apply, Matrix.one_apply, Subtype.ext_iff, smul_eq_mul, hE']
        push_cast
        ring)
    have h2 : 0 ≤ κ * h ^ 2 * (T - 1) := mul_nonneg (by positivity) (by linarith)
    rw [abs_neg, abs_of_nonneg h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (opWeight_spec _).1))
    have := mul_le_mul_of_nonneg_right hκ4 (by linarith : 0 ≤ T - 1)
    linarith
  calc boxWeight sg lam κ E D V ≤ 4 * T * boxWeight sg lam κ E' D V := hshift
    _ ≤ 4 * T * ((3 + 4 * Real.pi ^ 2) * (C * S)) := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hball) (by linarith)
      exact opWeight_compress_le (torusK_isHermitian sg lam κ E' V) hD
    _ = _ := by ring

/-- Moments of a function bounded by a sum of squares, without independence. -/
private theorem inputs_moment {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {N : Finset ι} {W : X → ℝ} {f : ι → X → ℝ} {A n M : ℝ} {k : ℕ}
    (hW0 : ∀ V, 0 ≤ W V) (hA : 0 ≤ A) (hn : (N.card : ℝ) ≤ n) (hM : 1 ≤ M)
    (hfm : ∀ d, Measurable (f d)) (hW : ∀ V, W V ≤ A * ∑ d ∈ N, f d V ^ 2)
    (hf : ∀ d, ∫⁻ V, ENNReal.ofReal (f d V ^ (2 * k)) ∂μ ≤ ENNReal.ofReal M) :
    ∫⁻ V, ENNReal.ofReal (W V ^ k) ∂μ ≤ ENNReal.ofReal (M * (A * n) ^ k) := by
  rcases k with _ | k
  · simpa using ENNReal.ofReal_le_ofReal hM
  have hn0 : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  have h0 : ∀ d V, 0 ≤ f d V ^ (2 * (k + 1)) := fun d V => (even_two_mul _).pow_nonneg _
  have h1 : ∀ V, W V ^ (k + 1) ≤ A ^ (k + 1) * n ^ k * ∑ d ∈ N, f d V ^ (2 * (k + 1)) := by
    intro V
    have h2 := pow_sum_le_card_mul_sum_pow (s := N) (f := fun d => f d V ^ 2)
      (fun _ _ => sq_nonneg _) k
    simp only [← pow_mul] at h2
    refine (pow_le_pow_left₀ (hW0 V) (hW V) (k + 1)).trans ?_
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hn k) (Finset.sum_nonneg fun d _ => h0 d V)))
      (by positivity)
  have hc : 0 ≤ A ^ (k + 1) * n ^ k := by positivity
  calc ∫⁻ V, ENNReal.ofReal (W V ^ (k + 1)) ∂μ
      ≤ ∫⁻ V, ENNReal.ofReal (A ^ (k + 1) * n ^ k) *
          ∑ d ∈ N, ENNReal.ofReal (f d V ^ (2 * (k + 1))) ∂μ := by
        refine lintegral_mono fun V => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun d _ => h0 d V, ← ENNReal.ofReal_mul hc]
        exact ENNReal.ofReal_le_ofReal (h1 V)
    _ = ENNReal.ofReal (A ^ (k + 1) * n ^ k) *
          ∑ d ∈ N, ∫⁻ V, ENNReal.ofReal (f d V ^ (2 * (k + 1))) ∂μ := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun d _ =>
          ((hfm d).pow_const _).ennreal_ofReal), lintegral_finsetSum _ fun d _ =>
          ((hfm d).pow_const _).ennreal_ofReal]
    _ ≤ ENNReal.ofReal (A ^ (k + 1) * n ^ k) * ENNReal.ofReal (n * M) := by
        gcongr
        refine (Finset.sum_le_sum fun d _ => hf d).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hn (by linarith))
    _ = ENNReal.ofReal (M * (A * n) ^ (k + 1)) := by
        rw [← ENNReal.ofReal_mul hc]
        congr 1
        ring

/-- The law on the torus is a probability. -/
private theorem inputs_prob (l : ℕ) [NeZero l] : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- (D2) of §4.1 [ext:3.1]: all moments, with size exponent two and linear in the distance `T` of
the energy below the shifted edge. The value `T = 1` is the exterior range of §4 [ext:3], and
`s = 1`, general `T` is the range of §10.2 [ss:two-cuts:2]. -/
theorem dirWeight_moment : ∃ C : ℕ → ℝ, ∀ sg lam s κ E T : ℝ, IsEdgeSign sg → IsScale lam s κ →
    1 ≤ T → shiftedEdge lam ≤ E + (T - 1) * (lam * Real.sqrt s) ^ 2 → ∀ (l : ℕ) [NeZero l],
    2 * scaleLen lam s ≤ l → ∀ (x : Site l) (ρ : ℕ), scaleLen lam s ≤ ρ → ∀ D ⊆ tball x ρ,
    ∀ k : ℕ, ∫⁻ V, ENNReal.ofReal (boxWeight sg lam κ E D V ^ k) ∂noiseLaw l ≤
      ENNReal.ofReal (C k * (((ρ : ℝ) / scaleLen lam s) ^ 2 * T) ^ k) := by
  obtain ⟨A, hA, hweight⟩ := inputs_weight_le
  obtain ⟨M, hM⟩ := localForm_weight (a₀ := 2) (by norm_num)
  refine ⟨fun k => max 1 (M (2 * k)) * (A * 308) ^ k, ?_⟩
  intro sg lam s κ E T hsg hS hT hE l _ hl x ρ hρ D hD k
  obtain ⟨N, hcard, hW⟩ := hweight sg lam s κ E T hsg hS hT hE l hl x ρ hρ
  obtain ⟨hh, hL1, -, -⟩ := inputs_scale hS
  have := inputs_prob l
  set m := 2 * (scaleLen lam s - 1) + 1 with hmdef
  have hm : (m : ℝ) ≤ 2 * formLen (lam * Real.sqrt s) := by
    exact_mod_cast (by omega : m ≤ 2 * scaleLen lam s)
  have hWm : Measurable (formWeight lam (lam * Real.sqrt s) (square (0, 0) m)) :=
    (formWeight_isClosed hh _ 0).2
  refine (inputs_moment (N := N) (A := A * T) (M := max 1 (M (2 * k)))
    (f := fun z V => formWeight lam (lam * Real.sqrt s) (square (0, 0) m) (torusPull z V))
    (fun V => zero_le_one.trans (opWeight_spec _).1) (by positivity) hcard (le_max_left _ _)
    (fun z => hWm.comp (inputs_pull_measurable z)) (hW D hD) fun z => ?_).trans (le_of_eq ?_)
  · refine le_trans (le_of_eq ?_) ((hM lam s hS.lam_pos hS.lam_le hS.one_le hS.h_le (0, 0) m hm
      (2 * k)).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    exact lintegral_torusPull z (by omega : m ≤ l)
      (F := fun ω => ENNReal.ofReal
        (formWeight lam (lam * Real.sqrt s) (square (0, 0) m) ω ^ (2 * k)))
      (hWm.pow_const _).ennreal_ofReal fun ω ω' hω => by rw [(form_congr (ε := 1) hω).2]
  · congr 1
    rw [mul_assoc _ ((A * 308) ^ k), ← mul_pow]
    ring

/-- (D2) of §4.1 [ext:3.1] with the mean over a set `B` of at least `L²` sites removed,
§4.2 [ext:3.2]. The case `B = D` is the weight `barWeight`. -/
theorem dirWeight_centred_moment : ∃ C : ℕ → ℝ, ∀ sg lam s κ E T : ℝ, IsEdgeSign sg →
    IsScale lam s κ → 1 ≤ T → shiftedEdge lam ≤ E + (T - 1) * (lam * Real.sqrt s) ^ 2 →
    ∀ (l : ℕ) [NeZero l], 2 * scaleLen lam s ≤ l → ∀ (x : Site l) (ρ : ℕ), scaleLen lam s ≤ ρ →
    ∀ D ⊆ tball x ρ, ∀ B : Finset (Site l), scaleLen lam s ^ 2 ≤ B.card → ∀ k : ℕ,
      ∫⁻ V, ENNReal.ofReal (boxWeight sg lam κ E D (centreOn B V) ^ k) ∂noiseLaw l ≤
        ENNReal.ofReal (C k * (((ρ : ℝ) / scaleLen lam s) ^ 2 * T) ^ k) := by
  obtain ⟨A, hA, hweight⟩ := inputs_weight_le
  obtain ⟨M, hM⟩ := formWeight_centred_moment (a₀ := 2) (by norm_num)
  refine ⟨fun k => max 1 (M (2 * k)) * (A * 308) ^ k, ?_⟩
  intro sg lam s κ E T hsg hS hT hE l _ hl x ρ hρ D hD B hB k
  obtain ⟨N, hcard, hW⟩ := hweight sg lam s κ E T hsg hS hT hE l hl x ρ hρ
  obtain ⟨hh, hL1, -, -⟩ := inputs_scale hS
  have := inputs_prob l
  set m := 2 * (scaleLen lam s - 1) + 1 with hmdef
  have hm : (m : ℝ) ≤ 2 * formLen (lam * Real.sqrt s) := by
    exact_mod_cast (by omega : m ≤ 2 * scaleLen lam s)
  have hWm : Measurable (formWeight lam (lam * Real.sqrt s) (square (0, 0) m)) :=
    (formWeight_isClosed hh _ 0).2
  have hBm : Measurable (centreOn B) := by
    refine Measurable.of_eval fun y => ?_
    unfold centreOn
    fun_prop
  refine (inputs_moment (N := N) (A := A * T) (M := max 1 (M (2 * k)))
    (f := fun z V => formWeight lam (lam * Real.sqrt s) (square (0, 0) m)
      (torusPull z (centreOn B V)))
    (fun V => zero_le_one.trans (opWeight_spec _).1) (by positivity) hcard (le_max_left _ _)
    (fun z => hWm.comp ((inputs_pull_measurable z).comp hBm)) (fun V => hW D hD (centreOn B V))
    fun z => ?_).trans (le_of_eq ?_)
  · have h1 := hM lam s hS.lam_pos hS.lam_le hS.one_le hS.h_le l z (0, 0) m (by omega) hm B hB 0
      (2 * k)
    simp only [mul_zero, add_zero, abs_zero, one_pow, mul_one] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · congr 1
    rw [mul_assoc _ ((A * 308) ^ k), ← mul_pow]
    ring

end AndersonEdge
