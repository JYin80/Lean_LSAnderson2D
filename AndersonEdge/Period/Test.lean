module

public import AndersonEdge.Cuts.Apriori
public import AndersonEdge.Period.Inner

/-!
# The periodic test and the two factors of the recursion

The hypothesis (10.1) [disp:two-cuts:1] at one real parameter `u`, and the two factors of
(10.8) [disp:two-cuts:8] that belong to the inner square.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The matrix `K = h⁻²(B_h - H) - u` of §10.1 [ss:two-cuts:1] at `h = λ`, for both signs of the
hopping. -/
abbrev scaledK {l : ℕ} [NeZero l] (sg lam u : ℝ) (V : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  torusK sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u) V

/-- The radius in sites of the unit square `I_x = {z : d(z, x) ≤ 1/2}`, §10.1 [ss:two-cuts:1]. -/
def unitRad (lam : ℝ) : ℕ := ⌊1 / (2 * lam)⌋₊

/-- The periodic test (10.1) [disp:two-cuts:1] on the torus of side `m`, with `N = m λ`, at the
upper edge. The norm is the operator norm, which suffices by the remark after the display. -/
def PeriodTest (lam u p B : ℝ) (m : ℕ) [NeZero m] : Prop :=
  ∀ a b : Site m, |lam * torusDist a b - m * lam / 4| ≤ 45 →
    ∫⁻ V, ENNReal.ofReal (opOn (scaledK 1 lam u V)⁻¹ (tball a (unitRad lam))
      (tball b (unitRad lam)) ^ p) ∂noiseLaw m ≤ ENNReal.ofReal ((m * lam) ^ (-B))

/-! ### Distances and balls -/

section Geometry

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the representative of the difference. -/
private theorem test_cyclic (a b : ZMod l) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Two residues whose difference is represented by `k` have cyclic distance at most `|k|`. -/
private theorem test_cyclic_le {a b : ZMod l} {k : ℤ} (h : a - b = (k : ZMod l)) :
    cyclicDist a b ≤ k.natAbs := by
  rw [test_cyclic, h]
  exact ZMod.natAbs_min_of_le_div_two l _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem test_symm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the torus distance. -/
private theorem test_tri (x y z : Site l) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [test_cyclic]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- Membership in a ball. -/
private theorem test_mem {x z : Site l} {r : ℕ} : z ∈ tball x r ↔ torusDist z x ≤ r := by
  simp [tball]

/-- A ball grows with its radius. -/
private theorem test_ball_mono (x : Site l) {r r' : ℕ} (h : r ≤ r') :
    tball x r ⊆ tball x r' :=
  fun _ hz => test_mem.2 ((test_mem.1 hz).trans h)

end Geometry

/-! ### Covers -/

/-- The length `L = ⌈1/λ⌉`: `1 ≤ λL ≤ 5/4`. -/
private theorem test_len {lam : ℝ} (hlam : 0 < lam) (hlam' : lam ≤ 1 / 4) :
    1 ≤ lam * scaleLen lam 1 ∧ lam * scaleLen lam 1 ≤ 5 / 4 ∧ 1 ≤ scaleLen lam 1 := by
  have e : scaleLen lam 1 = ⌈1 / lam⌉₊ := by simp [scaleLen, formLen]
  have h1 : 1 / lam ≤ scaleLen lam 1 := e ▸ Nat.le_ceil _
  have h2 : (scaleLen lam 1 : ℝ) < 1 / lam + 1 := e ▸ Nat.ceil_lt_add_one (by positivity)
  have h3 : lam * (1 / lam) = 1 := mul_one_div_cancel hlam.ne'
  refine ⟨?_, ?_, ?_⟩
  · exact h3.symm.le.trans (mul_le_mul_of_nonneg_left h1 hlam.le)
  · nlinarith [mul_le_mul_of_nonneg_left h2.le hlam.le]
  · rw [e]
    exact Nat.one_le_ceil_iff.2 (by positivity)

/-- `r ≥ 2` and `L ≤ 2r + 2` for the radius `r` of a unit square. -/
private theorem test_rad {lam : ℝ} (hlam : 0 < lam) (hlam' : lam ≤ 1 / 4) :
    2 ≤ unitRad lam ∧ scaleLen lam 1 ≤ 2 * unitRad lam + 2 := by
  constructor
  · refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith
  · have e : scaleLen lam 1 = ⌈1 / lam⌉₊ := by simp [scaleLen, formLen]
    rw [e]
    refine Nat.ceil_le.2 ?_
    have h := Nat.lt_floor_add_one (1 / (2 * lam))
    have h2 : 1 / lam = 2 * (1 / (2 * lam)) := by
      field_simp
    change 1 / (2 * lam) < (unitRad lam : ℝ) + 1 at h
    rw [h2]
    push_cast
    linarith

/-- In one coordinate `25` intervals of radius `r` with centres in the interval of radius `ρ`
cover it. -/
private theorem test_offset {r ρ : ℕ} (hr : 2 ≤ r) (hρ : ρ ≤ 20 * r + 20) :
    ∃ c : ℕ → ℤ, (∀ k, (c k).natAbs ≤ ρ) ∧
      ∀ o : ℤ, o.natAbs ≤ ρ → ∃ k ∈ Finset.range 25, (o - c k).natAbs ≤ r := by
  refine ⟨fun k => min (-(ρ : ℤ) + r + k * (2 * r + 1)) ρ, fun k => ?_, fun o ho => ?_⟩
  · have : 0 ≤ (k : ℤ) * (2 * r + 1) := by positivity
    change (min (-(ρ : ℤ) + r + k * (2 * r + 1)) ρ).natAbs ≤ ρ
    omega
  · have hd : 0 < 2 * (r : ℤ) + 1 := by omega
    have h1 : (o + ρ) % (2 * r + 1) + (2 * r + 1) * ((o + ρ) / (2 * r + 1)) = o + ρ :=
      Int.emod_add_mul_ediv _ _
    have h2 := Int.emod_nonneg (o + ρ) hd.ne'
    have h3 := Int.emod_lt_of_pos (o + ρ) hd
    have h4 : 0 ≤ (o + ρ) / (2 * r + 1) := Int.ediv_nonneg (by omega) hd.le
    have h5 : (o + ρ) / (2 * r + 1) < 25 := Int.ediv_lt_of_lt_mul hd (by omega)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h4
    rw [hk] at h1 h5
    refine ⟨k, Finset.mem_range.2 (by omega), ?_⟩
    rw [mul_comm (2 * (r : ℤ) + 1)] at h1
    change (o - min (-(ρ : ℤ) + r + k * (2 * r + 1)) ρ).natAbs ≤ r
    omega

/-- A patch of radius at most `10L` is covered by at most `25²` unit squares with centres in the
patch, before the end of §10.3 [ss:two-cuts:3]. -/
theorem unit_cover {lam : ℝ} (hlam : 0 < lam) (hlam' : lam ≤ 1 / 4) {l : ℕ} [NeZero l]
    (x : Site l) {ρ : ℕ} (hρ : ρ ≤ 10 * scaleLen lam 1) :
    ∃ S ⊆ tball x ρ, S.card ≤ 625 ∧ tball x ρ ⊆ S.biUnion fun a => tball a (unitRad lam) := by
  obtain ⟨hr, hL⟩ := test_rad hlam hlam'
  obtain ⟨c, hc, hcov⟩ := test_offset (ρ := ρ) hr (by omega)
  choose! k hk using hcov
  obtain ⟨S, hS⟩ : ∃ S : Finset (Site l), S = (Finset.range 25 ×ˢ Finset.range 25).image fun j =>
    ((x.1 + (c j.1 : ZMod l), x.2 + (c j.2 : ZMod l)) : Site l) := ⟨_, rfl⟩
  refine ⟨S, ?_, ?_, ?_⟩
  · intro z hz
    rw [hS] at hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
    exact test_mem.2 (max_le ((test_cyclic_le (add_sub_cancel_left _ _)).trans (hc _))
      ((test_cyclic_le (add_sub_cancel_left _ _)).trans (hc _)))
  · rw [hS]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
  · intro z hz
    have hz' := test_mem.1 hz
    have h1 := hk (z.1 - x.1).valMinAbs
      (by rw [← test_cyclic]; exact (le_max_left _ _).trans hz')
    have h2 := hk (z.2 - x.2).valMinAbs
      (by rw [← test_cyclic]; exact (le_max_right _ _).trans hz')
    refine Finset.mem_biUnion.2 ⟨(x.1 + (c (k (z.1 - x.1).valMinAbs) : ZMod l),
      x.2 + (c (k (z.2 - x.2).valMinAbs) : ZMod l)), hS ▸ Finset.mem_image.2
        ⟨(k (z.1 - x.1).valMinAbs, k (z.2 - x.2).valMinAbs), Finset.mem_product.2 ⟨h1.1, h2.1⟩,
          rfl⟩, test_mem.2 (max_le ?_ ?_)⟩
    · refine (test_cyclic_le ?_).trans h1.2
      rw [Int.cast_sub, ZMod.coe_valMinAbs]
      ring
    · refine (test_cyclic_le ?_).trans h2.2
      rw [Int.cast_sub, ZMod.coe_valMinAbs]
      ring

/-! ### Norms of blocks -/

/-- The operator norm is nonnegative. -/
private theorem test_op_nonneg {n k : Type*} [DecidableEq k] (G : Matrix n k ℂ)
    (X : Finset n) (Y : Finset k) : 0 ≤ opOn G X Y := norm_nonneg _

/-- The Hilbert–Schmidt norm is nonnegative. -/
private theorem test_hs_nonneg {n k : Type*} (G : Matrix n k ℂ) (X : Finset n)
    (Y : Finset k) : 0 ≤ hsOn G X Y := Real.sqrt_nonneg _

/-- The Hilbert–Schmidt norm of a block is monotone in the two sets. -/
private theorem test_hs_mono {n k : Type*} (G : Matrix n k ℂ) {X X' : Finset n}
    {Y Y' : Finset k} (hX : X ⊆ X') (hY : Y ⊆ Y') : hsOn G X Y ≤ hsOn G X' Y' := by
  refine Real.sqrt_le_sqrt ?_
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hY
    fun _ _ _ => sq_nonneg _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hX
    fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The operator norm of a block is at most its Hilbert–Schmidt norm. -/
private theorem test_op_le_hs {n k : Type*} [DecidableEq k] (G : Matrix n k ℂ) (X : Finset n)
    (Y : Finset k) : opOn G X Y ≤ hsOn G X Y := by
  refine ContinuousLinearMap.opNorm_le_bound _ (test_hs_nonneg G X Y) fun v => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, hsOn,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [← Finset.sum_coe_sort X, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : ‖∑ y : Y, G x y * v.ofLp y‖ ≤ ∑ y : Y, ‖G x y‖ * ‖v.ofLp y‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => (norm_mul_le _ _))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y : Y => ‖G x y‖)
    fun y : Y => ‖v.ofLp y‖
  rw [Finset.sum_coe_sort Y fun y => ‖G x y‖ ^ 2] at h3
  exact h2.trans h3

/-- A sum of nonnegative terms over a union is at most the sum of the sums. -/
private theorem test_sum_biUnion {n ι : Type*} [DecidableEq n] (S : Finset ι) (A : ι → Finset n)
    {f : n → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ S.biUnion A, f x ≤ ∑ a ∈ S, ∑ x ∈ A a, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := A a) (s₂ := S.biUnion A) (f := f)
    have h2 : 0 ≤ ∑ x ∈ A a ∩ S.biUnion A, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

/-- The norm of a block is at most the sum over a cover of its rows. -/
private theorem test_op_rows {n k ι : Type*} [DecidableEq n] [DecidableEq k] (G : Matrix n k ℂ)
    {X : Finset n} (Y : Finset k) {S : Finset ι} {A : ι → Finset n} (hX : X ⊆ S.biUnion A) :
    opOn G X Y ≤ ∑ a ∈ S, opOn G (A a) Y := by
  have h0 : 0 ≤ ∑ a ∈ S, opOn G (A a) Y := Finset.sum_nonneg fun _ _ => test_op_nonneg _ _ _
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun v => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg h0 (norm_nonneg _)) two_ne_zero).1 ?_
  let f : n → ℝ := fun x => ‖∑ y : Y, G x y * v.ofLp y‖ ^ 2
  have hf : ∀ Z : Finset n, ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (G.submatrix (fun x : Z => (x : n)) fun y : Y => (y : k))) v‖ ^ 2 = ∑ x ∈ Z, f x := by
    intro Z
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_coe_sort Z]
    rfl
  rw [hf X]
  calc ∑ x ∈ X, f x ≤ ∑ x ∈ S.biUnion A, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg hX fun _ _ _ => sq_nonneg _
    _ ≤ ∑ a ∈ S, ∑ x ∈ A a, f x := test_sum_biUnion S A fun _ => sq_nonneg _
    _ ≤ ∑ a ∈ S, (opOn G (A a) Y * ‖v‖) ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← hf]
        exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ v) 2
    _ ≤ (∑ a ∈ S, opOn G (A a) Y * ‖v‖) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ =>
        mul_nonneg (test_op_nonneg _ _ _) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

open scoped Matrix.Norms.L2Operator in
/-- The norm of a block of the adjoint. -/
private theorem test_op_adjoint {n k : Type*} [DecidableEq n] [DecidableEq k] (G : Matrix n k ℂ)
    (X : Finset n) (Y : Finset k) : opOn G.conjTranspose Y X = opOn G X Y :=
  Matrix.l2_opNorm_conjTranspose (G.submatrix (fun x : X => (x : n)) fun y : Y => (y : k))

/-- The operator norm of a block is at most the sum over covers of the two sets, and at most the
Hilbert–Schmidt norm, §10.3 [ss:two-cuts:3]. -/
theorem opOn_cover {n ι : Type*} [DecidableEq n] (G : Matrix n n ℂ) {X Y : Finset n}
    {S S' : Finset ι} {A : ι → Finset n} (hX : X ⊆ S.biUnion A) (hY : Y ⊆ S'.biUnion A) :
    opOn G X Y ≤ ∑ a ∈ S, ∑ b ∈ S', opOn G (A a) (A b) ∧ opOn G X Y ≤ hsOn G X Y := by
  refine ⟨(test_op_rows G Y hX).trans (Finset.sum_le_sum fun a _ => ?_), test_op_le_hs G X Y⟩
  have h := test_op_rows G.conjTranspose (A a) hY
  simpa only [test_op_adjoint] using h

/-! ### Measurability and averages -/

/-- The entries of `K` are measurable in the potential. -/
private theorem test_entry {l : ℕ} [NeZero l] (sg lam κ E : ℝ) (x y : Site l) :
    Measurable fun V : Site l → ℝ => torusK sg lam κ E V x y := by
  by_cases h : x = y
  · subst h
    simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_eq]
    fun_prop
  · simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- The Hilbert–Schmidt norm of a block of a measurable matrix is measurable. -/
private theorem test_hs_measurable {Ω n k : Type*} [MeasurableSpace Ω] {A : Ω → Matrix n k ℂ}
    (hA : ∀ x y, Measurable fun ω => A ω x y) (X : Finset n) (Y : Finset k) :
    Measurable fun ω => hsOn (A ω) X Y :=
  (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    (hA x y).norm.pow_const 2).sqrt

/-- The operator norm of a block of a measurable matrix is measurable. -/
private theorem test_op_measurable {Ω n k : Type*} [MeasurableSpace Ω] [DecidableEq k]
    {A : Ω → Matrix n k ℂ} (hA : ∀ x y, Measurable fun ω => A ω x y) (X : Finset n)
    (Y : Finset k) : Measurable fun ω => opOn (A ω) X Y := by
  let e : (X → Y → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      (Matrix.toEuclideanLin (𝕜 := ℂ) (m := X) (n := Y)).toLinearMap
  have he : Continuous e := e.continuous_of_finiteDimensional
  have hm : Measurable fun ω => fun (x : X) (y : Y) => A ω x y :=
    Measurable.of_eval fun x => Measurable.of_eval fun y => hA x y
  exact he.norm.measurable.comp hm

/-- The noise law is a probability measure. -/
private theorem test_prob (l : ℕ) [NeZero l] : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- Jensen's inequality for a power at most one. -/
private theorem test_jensen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} (hf : Measurable f) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : ∫⁻ ω, f ω ^ θ ∂μ ≤ (∫⁻ ω, f ω ∂μ) ^ θ := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := f) (g := fun _ => 1)
    hf.aemeasurable aemeasurable_const h0 (sub_nonneg.2 h1) (add_sub_cancel θ 1)
  simpa only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] using h

/-- The Cauchy–Schwarz inequality for the square roots of two functions. -/
private theorem test_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω, f ω ^ (1 / 2 : ℝ) * g ω ^ (1 / 2 : ℝ) ∂μ ≤
      (∫⁻ ω, f ω ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ ω, g ω ∂μ) ^ (1 / 2 : ℝ) :=
  ENNReal.lintegral_mul_norm_pow_le hf.aemeasurable hg.aemeasurable (by norm_num) (by norm_num)
    (by norm_num)

/-- (10.1) [disp:two-cuts:1] as printed, with the Hilbert–Schmidt norm, for all separations in
`[N/5, N/3]` and for a moment of any order `q ≥ p`, implies the test. -/
theorem periodTest_of_hs {lam u p q B : ℝ} (hlam : 0 < lam) (hp : 0 < p) (hpq : p ≤ q) {m : ℕ}
    [NeZero m] (hN : 2048 ≤ m * lam)
    (h : ∀ a b : Site m, m * lam / 5 ≤ lam * torusDist a b → lam * torusDist a b ≤ m * lam / 3 →
      ∫⁻ V, ENNReal.ofReal (hsOn (scaledK 1 lam u V)⁻¹ (tball a (unitRad lam))
        (tball b (unitRad lam)) ^ q) ∂noiseLaw m ≤ ENNReal.ofReal ((m * lam) ^ (-(B * q / p)))) :
    PeriodTest lam u p B m := by
  intro a b hab
  have := test_prob m
  have hq : 0 < q := hp.trans_le hpq
  have hab' := abs_le.1 hab
  have hN0 : 0 ≤ (m : ℝ) * lam := mul_nonneg (Nat.cast_nonneg _) hlam.le
  have hθ0 : 0 ≤ p / q := by positivity
  have hθ1 : p / q ≤ 1 := (div_le_one hq).2 hpq
  have h1 := h a b (by linarith) (by linarith)
  have hm : Measurable fun V : Site m → ℝ => ENNReal.ofReal (hsOn (scaledK 1 lam u V)⁻¹
      (tball a (unitRad lam)) (tball b (unitRad lam)) ^ q) :=
    ((test_hs_measurable (matrix_inv_measurable (test_entry _ _ _ _)) _ _).pow_const
      q).ennreal_ofReal
  calc _ ≤ ∫⁻ V, ENNReal.ofReal (hsOn (scaledK 1 lam u V)⁻¹ (tball a (unitRad lam))
        (tball b (unitRad lam)) ^ q) ^ (p / q) ∂noiseLaw m := by
        refine lintegral_mono fun V => ?_
        dsimp only
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (test_hs_nonneg _ _ _) _) hθ0,
          ← Real.rpow_mul (test_hs_nonneg _ _ _), mul_div_cancel₀ _ hq.ne']
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (test_op_nonneg _ _ _)
          (test_op_le_hs _ _ _) hp.le)
    _ ≤ _ := test_jensen hm hθ0 hθ1
    _ ≤ ENNReal.ofReal ((m * lam) ^ (-(B * q / p))) ^ (p / q) := ENNReal.rpow_le_rpow h1 hθ0
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hN0 _) hθ0, ← Real.rpow_mul hN0]
        congr 2
        field_simp

/-! ### The inner square -/

/-- Moments of the block of the inner operator that enters (10.8) [disp:two-cuts:8] are moments
on the torus of side `m`, §10.3 [ss:two-cuts:3]. -/
private theorem test_transfer {lam : ℝ} (hlam : 0 < lam) (hlam' : lam ≤ 1 / 4) {l m : ℕ}
    [NeZero l] [NeZero m] (hm : m ≤ l) (hN : 2048 ≤ m * lam) {x i : Site l}
    (hi : |lam * torusDist i x - m * lam / 4| ≤ 3) :
    ∃ z : Site m, torusDist z 0 = torusDist i x ∧ ∀ sg u q : ℝ,
      ∫⁻ V, ENNReal.ofReal (opOn (extendOn (innerK sg lam (invDisorder lam)
          (shiftedEdge lam - lam ^ 2 * u) m x V)⁻¹) (tball i (5 * scaleLen lam 1))
          (tball x (10 * scaleLen lam 1)) ^ q) ∂noiseLaw l =
        ∫⁻ V, ENNReal.ofReal (opOn (scaledK 1 lam u V)⁻¹ (tball z (5 * scaleLen lam 1))
          (tball 0 (10 * scaleLen lam 1)) ^ q) ∂noiseLaw m := by
  obtain ⟨-, hL, -⟩ := test_len hlam hlam'
  have hi' := abs_le.1 hi
  have near : 2 * (torusDist i x + 5 * scaleLen lam 1) < m := by
    have h : lam * ((2 * (torusDist i x + 5 * scaleLen lam 1) : ℕ) : ℝ) < lam * m := by
      push_cast
      linarith
    exact_mod_cast lt_of_mul_lt_mul_left h hlam.le
  have near0 : 2 * (10 * scaleLen lam 1) < m := by
    have h : lam * ((2 * (10 * scaleLen lam 1) : ℕ) : ℝ) < lam * m := by
      push_cast
      linarith
    exact_mod_cast lt_of_mul_lt_mul_left h hlam.le
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 ((mem_liftSquare hm x i).1 (by omega))
  change |lam * torusDist (liftSite x z) x - m * lam / 4| ≤ 3 at hi
  change 2 * (torusDist (liftSite x z) x + 5 * scaleLen lam 1) < m at near
  rw [(torusDist_liftSite hm x z z).1] at near
  refine ⟨z, (torusDist_liftSite hm x z z).1.symm, fun sg u q => ?_⟩
  have e0 : liftSite x (0 : Site m) = x := by simp [liftSite]
  have h00 : torusDist (0 : Site m) 0 = 0 := by simp [torusDist, cyclicDist]
  have e1 := tball_liftSite hm x z near
  have e2 := tball_liftSite hm x 0 (r := 10 * scaleLen lam 1) (by omega)
  rw [e0] at e2
  rw [← (noiseLaw_liftSite hm x).lintegral_comp
    ((test_op_measurable (matrix_inv_measurable (test_entry _ _ _ _)) _ _).pow_const
      q).ennreal_ofReal]
  refine lintegral_congr fun V => ?_
  rw [← e1, ← e2, innerK_opOn hm]

/-- `E F_i^p ≤ C N^{-B}`, end of §10.3 [ss:two-cuts:3], for a centre at scaled distance `N/4 ± 3`
from `x`. -/
theorem inner_moment_le {sg lam u p B : ℝ} (hlam : 0 < lam) (hlam' : lam ≤ 1 / 4)
    (hp : 0 < p) (hp' : p ≤ 1) {l m : ℕ} [NeZero l] [NeZero m] (hm : m ≤ l)
    (hN : 2048 ≤ m * lam) (ht : PeriodTest lam u p B m) {x i : Site l}
    (hi : |lam * torusDist i x - m * lam / 4| ≤ 3) :
    ∫⁻ V, ENNReal.ofReal (opOn (extendOn (innerK sg lam (invDisorder lam)
        (shiftedEdge lam - lam ^ 2 * u) m x V)⁻¹) (tball i (5 * scaleLen lam 1))
        (tball x (10 * scaleLen lam 1)) ^ p) ∂noiseLaw l ≤
      ENNReal.ofReal (625 ^ 2 * (m * lam) ^ (-B)) := by
  obtain ⟨z, hz, htr⟩ := test_transfer hlam hlam' hm hN hi
  rw [htr]
  obtain ⟨-, hL, -⟩ := test_len hlam hlam'
  obtain ⟨S, hS, hSc, hScov⟩ := unit_cover hlam hlam' z (ρ := 5 * scaleLen lam 1) (by omega)
  obtain ⟨S', hS', hSc', hScov'⟩ := unit_cover hlam hlam' (0 : Site m) le_rfl
  have hmeas : ∀ a b : Site m, Measurable fun V : Site m → ℝ =>
      ENNReal.ofReal (opOn (scaledK 1 lam u V)⁻¹ (tball a (unitRad lam))
        (tball b (unitRad lam)) ^ p) := fun a b =>
    ((test_op_measurable (matrix_inv_measurable (test_entry _ _ _ _)) _ _).pow_const
      p).ennreal_ofReal
  have hN0 : 0 ≤ (m : ℝ) * lam := by linarith
  calc _ ≤ ∫⁻ V, ∑ a ∈ S, ∑ b ∈ S', ENNReal.ofReal (opOn (scaledK 1 lam u V)⁻¹
        (tball a (unitRad lam)) (tball b (unitRad lam)) ^ p) ∂noiseLaw m := by
        refine lintegral_mono fun V => ?_
        dsimp only
        have h0 : ∀ a b : Site m, 0 ≤ opOn (scaledK 1 lam u V)⁻¹ (tball a (unitRad lam))
          (tball b (unitRad lam)) := fun a b => test_op_nonneg _ _ _
        simp only [← ENNReal.ofReal_sum_of_nonneg fun b _ => Real.rpow_nonneg (h0 _ b) p]
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => Real.rpow_nonneg (h0 a b) p]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (Real.rpow_le_rpow (test_op_nonneg _ _ _)
          (opOn_cover (scaledK 1 lam u V)⁻¹ hScov hScov').1 hp.le).trans ?_
        refine (Real.rpow_sum_le_sum_rpow S (fun a _ => Finset.sum_nonneg fun b _ => h0 a b)
          hp hp').trans (Finset.sum_le_sum fun a _ => ?_)
        exact Real.rpow_sum_le_sum_rpow S' (fun b _ => h0 a b) hp hp'
    _ = ∑ a ∈ S, ∑ b ∈ S', ∫⁻ V, ENNReal.ofReal (opOn (scaledK 1 lam u V)⁻¹
        (tball a (unitRad lam)) (tball b (unitRad lam)) ^ p) ∂noiseLaw m := by
        rw [lintegral_finsetSum _ fun a _ => Finset.measurable_sum _ fun b _ => hmeas a b]
        exact Finset.sum_congr rfl fun a _ => lintegral_finsetSum _ fun b _ => hmeas a b
    _ ≤ ∑ a ∈ S, ∑ b ∈ S', ENNReal.ofReal ((m * lam) ^ (-B)) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ht a b ?_
        have ha' := test_mem.1 (hS ha)
        have hb' := test_mem.1 (hS' hb)
        have h1 : torusDist a b ≤ torusDist i x + 15 * scaleLen lam 1 := by
          have := test_tri a z b
          have := test_tri z 0 b
          rw [test_symm b 0] at hb'
          omega
        have h2 : torusDist i x ≤ torusDist a b + 15 * scaleLen lam 1 := by
          have := test_tri z a 0
          have := test_tri a b 0
          rw [test_symm a z] at ha'
          omega
        have h1' : lam * (torusDist a b : ℝ) ≤ lam * (torusDist i x + 15 * scaleLen lam 1) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hlam.le
        have h2' : lam * (torusDist i x : ℝ) ≤ lam * (torusDist a b + 15 * scaleLen lam 1) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h2) hlam.le
        have hi' := abs_le.1 hi
        exact abs_le.2 ⟨by linarith, by linarith⟩
    _ = ((S.card * S'.card : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((m * lam) ^ (-B)) := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
          mul_assoc]
    _ ≤ ((625 ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((m * lam) ^ (-B)) := by
        gcongr
        rw [sq]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          Nat.cast_pow, Nat.cast_ofNat]

/-! ### The two factors -/

variable {l : ℕ} [NeZero l]

/-- A ball of radius `r` on a torus of side at least `2 r + 1` has `(2 r + 1)²` sites or more. -/
private theorem test_card_ge (x : Site l) {r : ℕ} (hr : 2 * r + 1 ≤ l) :
    (2 * r + 1) ^ 2 ≤ (tball x r).card := by
  have cast : ∀ a b : ℕ, a < 2 * r + 1 → b < 2 * r + 1 → (a : ZMod l) = (b : ZMod l) → a = b := by
    intro a b ha hb hab
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have near : ∀ (a : ZMod l) (k : ℕ), k < 2 * r + 1 →
      cyclicDist (a - (r : ZMod l) + (k : ZMod l)) a ≤ r := fun a k hk =>
    (test_cyclic_le (k := (k : ℤ) - r) (by push_cast; ring)).trans (by omega)
  have hle : (Finset.range (2 * r + 1) ×ˢ Finset.range (2 * r + 1)).card ≤ (tball x r).card := by
    refine Finset.card_le_card_of_injOn (fun p => ((x.1 - (r : ZMod l) + (p.1 : ZMod l),
      x.2 - (r : ZMod l) + (p.2 : ZMod l)) : Site l)) (fun p hp => ?_) fun p hp q hq h => ?_
    · have h := Finset.mem_product.1 hp
      exact test_mem.2 (max_le (near _ _ (Finset.mem_range.1 h.1))
        (near _ _ (Finset.mem_range.1 h.2)))
    · have hp' := Finset.mem_product.1 hp
      have hq' := Finset.mem_product.1 hq
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext
        (cast _ _ (Finset.mem_range.1 hp'.1) (Finset.mem_range.1 hq'.1) h.1)
        (cast _ _ (Finset.mem_range.1 hp'.2) (Finset.mem_range.1 hq'.2) h.2)
  rwa [Finset.card_product, Finset.card_range, ← sq] at hle

/-- The parameters of §10.2 [ss:two-cuts:2]: `s = 1` and `κ = λ⁻²`. -/
private theorem test_scale {lam : ℝ} (hlam : 0 < lam) (hlam' : lam ≤ 1 / 4) :
    IsScale lam 1 (invDisorder lam) := by
  refine ⟨hlam, by linarith, le_rfl, ?_, ?_, ?_⟩
  · rw [Real.sqrt_one]
    linarith
  · rw [Real.sqrt_one, mul_one, invDisorder, inv_mul_cancel₀ (by positivity)]
  · have h : 1 / lam ≤ formLen (lam * Real.sqrt 1) := by
      rw [Real.sqrt_one, mul_one]
      exact Nat.le_ceil _
    rw [invDisorder, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) h 2

/-- The energy `B_λ - λ² u` lies at most `(T - 1) h²` below the edge. -/
private theorem test_energy {lam u T : ℝ} (hT : 1 + |u| ≤ T) :
    1 ≤ T ∧
      shiftedEdge lam ≤ shiftedEdge lam - lam ^ 2 * u + (T - 1) * (lam * Real.sqrt 1) ^ 2 := by
  have h1 := abs_nonneg u
  have h2 := le_abs_self u
  refine ⟨by linarith, ?_⟩
  rw [Real.sqrt_one, mul_one]
  nlinarith [mul_nonneg (sq_nonneg lam) (by linarith : 0 ≤ T - 1 - u)]

/-- The shift by the mean over the ball of radius `10L` has bounded moments of order at most one,
uniformly in `λ`, §4.2 [ext:3.2]. -/
private theorem test_shift : ∃ M : ℝ, 1 ≤ M ∧ ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 4 →
    ∀ (l : ℕ) [NeZero l], 20 * scaleLen lam 1 + 1 ≤ l → ∀ (i : Site l) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      ∫⁻ V, ENNReal.ofReal ((1 + |meanShift lam (invDisorder lam)
        (tball i (10 * scaleLen lam 1)) V|) ^ θ) ∂noiseLaw l ≤ ENNReal.ofReal M := by
  have hi : Integrable (fun g : ℝ => 1 + |g|) (ProbabilityTheory.gaussianReal 0 1) :=
    (integrable_const _).add
      ((ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)).abs
  set I := ∫⁻ g, ENNReal.ofReal (1 + |g|) ∂ProbabilityTheory.gaussianReal 0 1 with hI
  refine ⟨I.toReal + 1, by linarith [I.toReal_nonneg], ?_⟩
  intro lam hlam hlam' l _ hl i θ h0 h1
  have := test_prob l
  obtain ⟨hL, -, -⟩ := test_len hlam hlam'
  set B := tball i (10 * scaleLen lam 1) with hB
  have hcard : (scaleLen lam 1) ^ 2 ≤ B.card :=
    (Nat.pow_le_pow_left (by omega) 2).trans (test_card_ge i (by omega))
  have hLs : (scaleLen lam 1 : ℝ) ≤ Real.sqrt B.card :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hcard)
  have hs1 : 1 ≤ lam * Real.sqrt B.card := hL.trans (mul_le_mul_of_nonneg_left hLs hlam.le)
  have hs0 : 0 < Real.sqrt B.card := pos_of_mul_pos_right (by linarith) hlam.le
  have hc0 : (0 : ℝ) < B.card := Real.sqrt_pos.1 hs0
  have hmean : ∀ V : Site l → ℝ, Measurable fun g : ℝ => withMean B g V := by
    intro V
    refine Measurable.of_eval fun x => ?_
    unfold withMean
    split_ifs <;> fun_prop
  have hshift : ∀ (g : ℝ) (V : Site l → ℝ),
      |meanShift lam (invDisorder lam) B (withMean B g V)| ≤ |g| := by
    intro g V
    have e : ∑ y ∈ B, withMean B g V y = B.card * (g / Real.sqrt B.card) := by
      rw [Finset.sum_congr rfl fun y hy => show withMean B g V y =
        V y - (∑ y ∈ B, V y) / B.card + g / Real.sqrt B.card by simp [withMean, hy, centreOn]]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      field_simp
      ring
    have e2 : meanShift lam (invDisorder lam) B (withMean B g V) =
        -(g / (lam * Real.sqrt B.card)) := by
      rw [meanShift, e, invDisorder]
      field_simp
    rw [e2, abs_neg, abs_div, abs_of_pos (by linarith : 0 < lam * Real.sqrt B.card)]
    exact div_le_self (abs_nonneg _) hs1
  have hmeas : Measurable fun V : Site l → ℝ =>
      ENNReal.ofReal (1 + |meanShift lam (invDisorder lam) B V|) := by
    unfold meanShift
    fun_prop
  have hone : ∫⁻ V, ENNReal.ofReal (1 + |meanShift lam (invDisorder lam) B V|) ∂noiseLaw l ≤
      I := by
    rw [noise_split_mean B hmeas]
    refine (lintegral_mono fun V => lintegral_mono fun g => ENNReal.ofReal_le_ofReal
      (add_le_add_right (hshift g V) 1)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hIt : I ≠ ⊤ := hi.lintegral_lt_top.ne
  calc _ = ∫⁻ V, ENNReal.ofReal (1 + |meanShift lam (invDisorder lam) B V|) ^ θ ∂noiseLaw l :=
        lintegral_congr fun V => (ENNReal.ofReal_rpow_of_nonneg (by positivity) h0).symm
    _ ≤ _ := test_jensen hmeas h0 h1
    _ ≤ ENNReal.ofReal (I.toReal + 1) ^ θ := by
        refine ENNReal.rpow_le_rpow (hone.trans ?_) h0
        rw [← ENNReal.ofReal_toReal hIt, ENNReal.toReal_ofReal I.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ _ := by
        have h2 : 1 ≤ I.toReal + 1 := by linarith [I.toReal_nonneg]
        rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) h0]
        exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_exponent_le h2 h1).trans
          (Real.rpow_one _).le)

/-- The factor of the inner square in (10.8) [disp:two-cuts:8] after the two Cauchy–Schwarz
inequalities at the end of §10.3 [ss:two-cuts:3]: `N^{-B/4} T^{3p/4}`. -/
theorem inner_factor_le {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam u T B : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ 1 / 4 → 1 + |u| ≤ T →
    ∀ (l m : ℕ) [NeZero l] [NeZero m], m ≤ l → 2048 ≤ m * lam → PeriodTest lam u p B m →
    ∀ x i : Site l, |lam * torusDist i x - m * lam / 4| ≤ 3 →
      (∫⁻ V, ENNReal.ofReal
          ((1 + |meanShift lam (invDisorder lam) (tball i (10 * scaleLen lam 1)) V|) ^ (2 * p) *
            opOn (extendOn (innerK sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u) m x
              V)⁻¹) (tball i (5 * scaleLen lam 1)) (tball x (10 * scaleLen lam 1)) ^ (2 * p))
          ∂noiseLaw l) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (C * (m * lam) ^ (-(B / 4)) * T ^ (3 * p / 4)) := by
  obtain ⟨M, hM, hshift⟩ := test_shift
  obtain ⟨A, hA, hap⟩ := block_apriori (q := 6 * p) (by linarith) (by linarith)
  have hM0 : 0 < M := by linarith
  refine ⟨25 * (M ^ (1 / 8 : ℝ) * A ^ (1 / 8 : ℝ)), by positivity, ?_⟩
  intro sg lam u T B _ hlam hlam' hT l m _ _ hm hN ht x i hi
  obtain ⟨hT1, hE⟩ := test_energy (lam := lam) hT
  obtain ⟨-, hL, hL1⟩ := test_len hlam hlam'
  have hN0 : 0 < (m : ℝ) * lam := by linarith
  have hT0 : 0 < T := by linarith
  have hside : 500 * scaleLen lam 1 ≤ m := by
    have h : lam * ((500 * scaleLen lam 1 : ℕ) : ℝ) ≤ lam * m := by
      push_cast
      linarith
    exact_mod_cast le_of_mul_le_mul_left h hlam
  set t := fun V : Site l → ℝ =>
    1 + |meanShift lam (invDisorder lam) (tball i (10 * scaleLen lam 1)) V| with ht'
  set F := fun V : Site l → ℝ => opOn (extendOn (innerK sg lam (invDisorder lam)
    (shiftedEdge lam - lam ^ 2 * u) m x V)⁻¹) (tball i (5 * scaleLen lam 1))
    (tball x (10 * scaleLen lam 1)) with hF
  have t0 : ∀ V, 0 < t V := fun V => by positivity
  have F0 : ∀ V, 0 ≤ F V := fun V => test_op_nonneg _ _ _
  have tm : Measurable t := by
    simp only [ht']
    unfold meanShift
    fun_prop
  have Fm : Measurable F := by
    refine test_op_measurable (fun a b => ?_) _ _
    simp only [extendOn, Matrix.of_apply]
    split_ifs with h
    · exact matrix_inv_measurable (innerK_measurable _ _ _ _ _) _ _
    · exact measurable_const
  have I1 : ∫⁻ V, ENNReal.ofReal (F V ^ p) ∂noiseLaw l ≤
      ENNReal.ofReal (625 ^ 2 * (m * lam) ^ (-B)) :=
    inner_moment_le hlam hlam' hp (by linarith) hm hN ht hi
  have I2 : ∫⁻ V, ENNReal.ofReal (t V ^ (8 * p)) ∂noiseLaw l ≤ ENNReal.ofReal M :=
    hshift lam hlam hlam' l (by omega) i _ (by linarith) (by linarith)
  have I3 : ∫⁻ V, ENNReal.ofReal (F V ^ (6 * p)) ∂noiseLaw l ≤
      ENNReal.ofReal (A * T ^ (6 * p)) := by
    obtain ⟨z, -, htr⟩ := test_transfer hlam hlam' hm hN hi
    have h := hap 1 lam 1 (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u) T (Or.inl rfl)
      (test_scale hlam hlam') hT1 hE m hside z 0
    rw [Real.sqrt_one, mul_one] at h
    refine (htr sg u (6 * p)).le.trans (le_trans (lintegral_mono fun V => ?_) h)
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (test_op_nonneg _ _ _)
      ((test_op_le_hs _ _ _).trans (test_hs_mono _ (test_ball_mono _ (by omega)) subset_rfl))
      (by linarith))
  have J1 : ∫⁻ V, ENNReal.ofReal (t V ^ (4 * p) * F V ^ (3 * p)) ∂noiseLaw l ≤
      ENNReal.ofReal M ^ (1 / 2 : ℝ) * ENNReal.ofReal (A * T ^ (6 * p)) ^ (1 / 2 : ℝ) := by
    calc _ = ∫⁻ V, ENNReal.ofReal (t V ^ (8 * p)) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (F V ^ (6 * p)) ^ (1 / 2 : ℝ) ∂noiseLaw l := by
          refine lintegral_congr fun V => ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (t0 V).le _) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (F0 V) _) (by norm_num),
            ← Real.rpow_mul (t0 V).le, ← Real.rpow_mul (F0 V), ← ENNReal.ofReal_mul
              (Real.rpow_nonneg (t0 V).le _)]
          congr 3 <;> ring
      _ ≤ _ := test_cauchy (tm.pow_const _).ennreal_ofReal (Fm.pow_const _).ennreal_ofReal
      _ ≤ _ := by gcongr
  have J2 : ∫⁻ V, ENNReal.ofReal (t V ^ (2 * p) * F V ^ (2 * p)) ∂noiseLaw l ≤
      ENNReal.ofReal (625 ^ 2 * (m * lam) ^ (-B)) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal M ^ (1 / 2 : ℝ) * ENNReal.ofReal (A * T ^ (6 * p)) ^ (1 / 2 : ℝ)) ^
          (1 / 2 : ℝ) := by
    calc _ = ∫⁻ V, ENNReal.ofReal (F V ^ p) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (t V ^ (4 * p) * F V ^ (3 * p)) ^ (1 / 2 : ℝ) ∂noiseLaw l := by
          refine lintegral_congr fun V => ?_
          have h1 := Real.rpow_nonneg (t0 V).le (4 * p)
          have h2 := Real.rpow_nonneg (F0 V) (3 * p)
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (F0 V) _) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg h1 h2) (by norm_num),
            Real.mul_rpow h1 h2, ← Real.rpow_mul (t0 V).le, ← Real.rpow_mul (F0 V),
            ← Real.rpow_mul (F0 V), ← ENNReal.ofReal_mul (Real.rpow_nonneg (F0 V) _),
            mul_left_comm, ← Real.rpow_add_of_nonneg (F0 V) (by positivity) (by positivity)]
          congr 3 <;> ring
      _ ≤ _ := test_cauchy (Fm.pow_const _).ennreal_ofReal
          ((tm.pow_const _).mul (Fm.pow_const _)).ennreal_ofReal
      _ ≤ _ := by gcongr
  refine (ENNReal.rpow_le_rpow J2 (by norm_num)).trans (le_of_eq ?_)
  have hB0 : 0 ≤ ((m : ℝ) * lam) ^ (-B) := Real.rpow_nonneg hN0.le _
  have hq : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq, ENNReal.ofReal_rpow_of_nonneg hM0.le hq,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq]
  congr 1
  generalize (m : ℝ) * lam = N at hN0 hB0
  have e25 : (((625 : ℝ) ^ 2) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = 25 := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num),
      show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e1 : (((625 : ℝ) ^ 2 * N ^ (-B)) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = 25 * N ^ (-(B / 4)) := by
    rw [Real.mul_rpow (by positivity) hB0, Real.mul_rpow (by positivity) (by positivity), e25,
      ← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le]
    ring_nf
  have e8 : ∀ a : ℝ, 0 ≤ a → ((a ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = a ^ (1 / 8 : ℝ) := by
    intro a ha
    rw [← Real.rpow_mul ha, ← Real.rpow_mul ha]
    norm_num
  rw [Real.mul_rpow (by positivity) (by positivity), e1,
    ← Real.mul_rpow hM0.le (by positivity), e8 _ (by positivity),
    Real.mul_rpow hM0.le (by positivity), Real.mul_rpow hA.le (by positivity),
    ← Real.rpow_mul hT0.le, show 6 * p * (1 / 8) = 3 * p / 4 by ring]
  ring

/-- `‖U_x U_i^{2p}‖ ≤ C T^{1+2p}` in `L²`, before (10.8) [disp:two-cuts:8]. -/
theorem weight_factor_le {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam u T : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ 1 / 4 → 1 + |u| ≤ T →
    ∀ (l : ℕ) [NeZero l], 20 * scaleLen lam 1 + 2 ≤ l → ∀ x i : Site l,
      (∫⁻ V, ENNReal.ofReal
          (barWeight sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u)
              (tball x (10 * scaleLen lam 1)) V ^ 2 *
            barWeight sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u)
              (tball i (10 * scaleLen lam 1)) V ^ (4 * p)) ∂noiseLaw l) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (C * T ^ (1 + 2 * p)) := by
  obtain ⟨A, hA⟩ := dirWeight_centred_moment
  set A₁ := max 1 (A 1) with hA₁
  set A₄ := max 1 (A 4) with hA₄
  have h1 : 0 < A₁ := lt_max_of_lt_left one_pos
  have h4 : 0 < A₄ := lt_max_of_lt_left one_pos
  refine ⟨A₄ ^ (1 / 4 : ℝ) * 100 * (A₁ * 100) ^ (2 * p), by positivity, ?_⟩
  intro sg lam u T hsg hlam hlam' hT l _ hl x i
  have := test_prob l
  obtain ⟨hT1, hE⟩ := test_energy (lam := lam) hT
  obtain ⟨-, -, hL1⟩ := test_len hlam hlam'
  have hT0 : 0 < T := by linarith
  have hL0 : (0 : ℝ) < scaleLen lam 1 := by exact_mod_cast hL1
  set W := fun (z : Site l) (V : Site l → ℝ) => barWeight sg lam (invDisorder lam)
    (shiftedEdge lam - lam ^ 2 * u) (tball z (10 * scaleLen lam 1)) V with hW
  have W0 : ∀ z V, 0 < W z V := fun z V => one_pos.trans_le (opWeight_spec _).1
  have Wm : ∀ z, Measurable (W z) := by
    intro z
    refine (opWeight_continuous (fun V : Site l → ℝ => compress_isHermitian
      (torusK_isHermitian sg lam (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u)
        (centreOn (tball z (10 * scaleLen lam 1)) V)) _) ?_).measurable
    refine continuous_matrix fun a b => ?_
    simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.add_apply]
    by_cases h : (a : Site l) = b
    · rw [h]
      simp only [Matrix.diagonal_apply_eq, centreOn]
      fun_prop
    · simp only [Matrix.diagonal_apply_ne _ h]
      fun_prop
  have mom : ∀ (z : Site l) (k : ℕ), ∫⁻ V, ENNReal.ofReal (W z V ^ k) ∂noiseLaw l ≤
      ENNReal.ofReal (max 1 (A k) * (100 * T) ^ k) := by
    intro z k
    have h := hA sg lam 1 (invDisorder lam) (shiftedEdge lam - lam ^ 2 * u) T hsg
      (test_scale hlam hlam') hT1 hE l (by omega) z (10 * scaleLen lam 1) (by omega) _ subset_rfl
      (tball z (10 * scaleLen lam 1))
      ((Nat.pow_le_pow_left (by omega) 2).trans (test_card_ge z (by omega))) k
    have e : (((10 * scaleLen lam 1 : ℕ) : ℝ) / scaleLen lam 1) ^ 2 = 100 := by
      push_cast
      field_simp
      norm_num
    rw [e] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_right _ _
  have I4 : ∫⁻ V, ENNReal.ofReal (W x V ^ 4) ∂noiseLaw l ≤
      ENNReal.ofReal (A₄ * (100 * T) ^ 4) := mom x 4
  have I8 : ∫⁻ V, ENNReal.ofReal (W i V ^ (8 * p)) ∂noiseLaw l ≤
      ENNReal.ofReal ((A₁ * (100 * T)) ^ (8 * p)) := by
    have h := mom i 1
    simp only [pow_one] at h
    calc _ = ∫⁻ V, ENNReal.ofReal (W i V) ^ (8 * p) ∂noiseLaw l := lintegral_congr fun V =>
          (ENNReal.ofReal_rpow_of_nonneg (W0 i V).le (by linarith)).symm
      _ ≤ _ := test_jensen (Wm i).ennreal_ofReal (by linarith) (by linarith)
      _ ≤ _ := ENNReal.rpow_le_rpow h (by linarith)
      _ = _ := ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)
  have J : ∫⁻ V, ENNReal.ofReal (W x V ^ 2 * W i V ^ (4 * p)) ∂noiseLaw l ≤
      ENNReal.ofReal (A₄ * (100 * T) ^ 4) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal ((A₁ * (100 * T)) ^ (8 * p)) ^ (1 / 2 : ℝ) := by
    calc _ = ∫⁻ V, ENNReal.ofReal (W x V ^ 4) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (W i V ^ (8 * p)) ^ (1 / 2 : ℝ) ∂noiseLaw l := by
          refine lintegral_congr fun V => ?_
          have h0 := (W0 x V).le
          have e1 : (W x V ^ 4) ^ (1 / 2 : ℝ) = W x V ^ 2 := by
            rw [← Real.sqrt_eq_rpow, show W x V ^ 4 = (W x V ^ 2) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (W0 i V).le _) (by norm_num), e1,
            ← Real.rpow_mul (W0 i V).le, ← ENNReal.ofReal_mul (by positivity),
            show 8 * p * (1 / 2) = 4 * p by ring]
      _ ≤ _ := test_cauchy ((Wm x).pow_const _).ennreal_ofReal
          ((Wm i).pow_const _).ennreal_ofReal
      _ ≤ _ := by gcongr
  refine (ENNReal.rpow_le_rpow J (by norm_num)).trans (le_of_eq ?_)
  have hq : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq]
  congr 1
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    show (1 / 2 * (1 / 2) : ℝ) = 1 / 4 by norm_num, show 8 * p * (1 / 4) = 2 * p by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (100 * T) 4,
    ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one,
    ← mul_assoc A₁, Real.mul_rpow (by positivity) hT0.le, Real.rpow_add hT0, Real.rpow_one]
  ring

end AndersonEdge
