module

public import AndersonEdge.Cuts.Sign
public import AndersonEdge.Decay.Short
public import Anderson2D.Transmission.ProbeRemoval
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The site bound

(4.3) [fmm:site] on every torus, §4.6 [ext:3.6], for the operator `H` itself and both edges.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### The operator `K` against `H` -/

/-- The inverse of a nonzero multiple of a matrix, also when the matrix is singular. -/
private theorem site_inv_smul {n : Type*} [Fintype n] [DecidableEq n] {c : ℂ} (hc : c ≠ 0)
    (A : Matrix n n ℂ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ h]
  · have h' : ¬IsUnit (c • A).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff]
      exact fun h'' => h h''.2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      smul_zero]

/-- The entries of `K` are measurable in the potential. -/
private theorem site_entry {l : ℕ} [NeZero l] (sg lam κ E : ℝ) (x y : Site l) :
    Measurable fun V : Site l → ℝ => torusK sg lam κ E V x y := by
  by_cases h : x = y
  · subst h
    simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_eq]
    fun_prop
  · simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- The entries of `H - E` are measurable in the potential. -/
private theorem site_pencil_entry {l : ℕ} [NeZero l] (M E : ℝ) (x y : Site l) :
    Measurable fun V : Site l → ℝ => pencil M E V x y := by
  by_cases h : x = y
  · subst h
    simp only [pencil, hamiltonian, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_eq]
    fun_prop
  · simp only [pencil, hamiltonian, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- An entry of the resolvent of `H` at the energy `sg E` is `κ` times the one of `K` at the
potential `sg V`, §4 [ext:3]. -/
private theorem site_norm {sg lam κ E : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (hκ : 0 < κ)
    {l : ℕ} [NeZero l] (V : Site l → ℝ) (x y : Site l) :
    ‖(pencil (invDisorder lam) (sg * E) V)⁻¹ y x‖ =
      κ * ‖(torusK sg lam κ E fun z => sg * V z)⁻¹ y x‖ := by
  have h1 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have h2 : |sg| = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hV : (fun z => sg * (sg * V z)) = V := funext fun z => by rw [← mul_assoc, h1, one_mul]
  have h := torusK_eq_pencil (l := l) hsg hlam κ (sg * E) fun z => sg * V z
  rw [← mul_assoc, h1, one_mul, hV] at h
  have hc : ((-(κ * sg) : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (mul_ne_zero hκ.ne' fun h0 => ?_))
    rw [h0, abs_zero] at h2
    exact zero_ne_one h2
  have hn : ‖((-(κ * sg) : ℝ) : ℂ)‖ = κ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, h2, mul_one, abs_of_pos hκ]
  rw [h, site_inv_smul hc, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hn,
    mul_inv_cancel_left₀ hκ.ne']

/-! ### Translates -/

/-- A common translation of the potential translates the entries of the inverse of `K`,
§4.6 [ext:3.6]. -/
private theorem site_shift {l : ℕ} [NeZero l] (sg lam κ E : ℝ) (V : Site l → ℝ)
    (u x y : Site l) :
    (torusK sg lam κ E fun z => V (z + u))⁻¹ y x =
      (torusK sg lam κ E V)⁻¹ (y + u) (x + u) := by
  have h : torusK sg lam κ E (fun z => V (z + u)) =
      (torusK sg lam κ E V).submatrix (Equiv.addRight u) (Equiv.addRight u) := by
    ext a b
    have h1 : ∀ e : Site l, (b + u = a + u + e) = (b = a + e) := fun e => by
      rw [add_right_comm a u e, add_left_inj]
    have h2 : ∀ e : Site l, (b + u = a + u - e) = (b = a - e) := fun e => by
      rw [add_sub_right_comm a u e, add_left_inj]
    have h3 : hopping l (a + u) (b + u) = hopping l a b := by
      simp only [hopping, Matrix.of_apply, h1, h2]
    simp only [torusK, torusH, Matrix.submatrix_apply, Equiv.coe_addRight, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, add_left_inj, h3]
  rw [h, Matrix.inv_submatrix_equiv]
  rfl

/-- The noise law is invariant under translations, §4.6 [ext:3.6]. -/
private theorem site_translate {l : ℕ} [NeZero l] (u : Site l) :
    MeasurePreserving (fun (V : Site l → ℝ) z => V (z + u)) (noiseLaw l) (noiseLaw l) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Site l => ℝ)
    (fun _ => ProbabilityTheory.gaussianReal 0 1) (Equiv.addRight u).symm
  have e : (fun (V : Site l → ℝ) z => V (z + u)) =
      MeasurableEquiv.piCongrLeft (fun _ : Site l => ℝ) (Equiv.addRight u).symm := by
    funext V z
    have h1 := Equiv.piCongrLeft_apply_apply (fun _ : Site l => ℝ) (Equiv.addRight u).symm V
      (z + u)
    have h2 : (Equiv.addRight u).symm (z + u) = z := (Equiv.addRight u).symm_apply_apply z
    rw [h2] at h1
    exact h1.symm
  rw [e]
  exact h

/-- The mean of powers below one, by concavity, §4.6 [ext:3.6]. -/
private theorem site_mean {ι : Type*} (U : Finset ι) (hU : U.Nonempty) {b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∑ i ∈ U, b i ^ θ ≤ (U.card : ℝ) ^ (1 - θ) * (∑ i ∈ U, b i) ^ θ := by
  have hn : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have h := (Real.concaveOn_rpow h0 h1).le_map_sum (t := U) (w := fun _ => (U.card : ℝ)⁻¹)
    (p := b) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']) (fun i _ => hb i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ => hb i),
    Real.inv_rpow hn.le] at h
  have h2 := mul_le_mul_of_nonneg_left h hn.le
  rw [mul_inv_cancel_left₀ hn.ne'] at h2
  refine h2.trans_eq ?_
  rw [Real.rpow_sub hn, Real.rpow_one]
  ring

/-- The average over the translates of a square of side `L`, sample by sample: the entries of a
self-adjoint inverse at the common translates are entries of the block, §4.6 [ext:3.6]. -/
private theorem site_box {l : ℕ} [NeZero l] {G : Matrix (Site l) (Site l) ℂ}
    (hG : G.IsHermitian) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 2) {L : ℕ} (x y : Site l)
    (U : Finset (Site l)) (hU : U.Nonempty)
    (hx : ∀ u ∈ U, x + u ∈ tball x (10 * L)) (hy : ∀ u ∈ U, y + u ∈ tball y (10 * L)) :
    ∑ u ∈ U, ‖G (y + u) (x + u)‖ ^ p ≤
      (U.card : ℝ) ^ (1 - p / 2) * hsOn G (tball x (10 * L)) (tball y (10 * L)) ^ p := by
  have hsym : ∀ u, ‖G (y + u) (x + u)‖ = ‖G (x + u) (y + u)‖ := fun u => by
    rw [← hG.apply (y + u) (x + u), norm_star]
  have hpow : ∀ a : ℝ, 0 ≤ a → a ^ p = (a ^ 2) ^ (p / 2) := fun a ha => by
    rw [← Real.rpow_natCast_mul ha]
    congr 1
    push_cast
    ring
  have hsum : ∑ u ∈ U, ‖G (x + u) (y + u)‖ ^ 2 ≤
      ∑ a ∈ tball x (10 * L), ∑ b ∈ tball y (10 * L), ‖G a b‖ ^ 2 := by
    have hinj : Set.InjOn (fun u : Site l => (x + u, y + u)) U := fun a _ b _ h =>
      add_left_cancel (Prod.ext_iff.1 h).1
    rw [← Finset.sum_product', ← Finset.sum_image
      (f := fun q : Site l × Site l => ‖G q.1 q.2‖ ^ 2) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_product.2 ⟨hx u hu, hy u hu⟩
  have h1 := site_mean U hU (b := fun u => ‖G (x + u) (y + u)‖ ^ 2) (fun _ => sq_nonneg _)
    (θ := p / 2) (by positivity) (by linarith)
  have h2 : ∑ u ∈ U, ‖G (y + u) (x + u)‖ ^ p =
      ∑ u ∈ U, (‖G (x + u) (y + u)‖ ^ 2) ^ (p / 2) :=
    Finset.sum_congr rfl fun u _ => by rw [hsym u, hpow _ (norm_nonneg _)]
  have h3 : (∑ u ∈ U, ‖G (x + u) (y + u)‖ ^ 2) ^ (p / 2) ≤
      hsOn G (tball x (10 * L)) (tball y (10 * L)) ^ p := by
    rw [hpow (hsOn G (tball x (10 * L)) (tball y (10 * L))) (Real.sqrt_nonneg _), hsOn,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum (by positivity)
  rw [h2]
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-! ### Elementary bounds -/

/-- The torus distance is at most half the side. -/
private theorem site_diam {l : ℕ} [NeZero l] (x y : Site l) : 2 * torusDist x y ≤ l := by
  have h : ∀ a b : ZMod l, 2 * cyclicDist a b ≤ l := by
    intro a b
    have h1 := ZMod.val_lt (a - b)
    rw [cyclicDist, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h0
    · simp
    · omega
  have h1 := h x.1 y.1
  have h2 := h x.2 y.2
  simp only [torusDist]
  omega

/-- The prefactor `L^{1/16}` of the translates in the units of the disorder, §4.6 [ext:3.6]. -/
private theorem site_prefactor {lam s L : ℝ} (hlam : 0 < lam) (hs : 1 ≤ s) (hL : 0 ≤ L)
    (hLh : L * (lam * Real.sqrt s) ≤ 2) :
    L ^ (1 / 16 : ℝ) ≤
      2 ^ (1 / 16 : ℝ) * lam ^ (-(1 / 16) : ℝ) * s ^ (-(1 / 32) : ℝ) := by
  have hs0 : 0 < s := by linarith
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 hs0)
  have h1 : L ≤ 2 / (lam * Real.sqrt s) := (le_div_iff₀ hh).2 hLh
  refine (Real.rpow_le_rpow hL h1 (by norm_num)).trans_eq ?_
  rw [Real.div_rpow zero_le_two hh.le, Real.mul_rpow hlam.le (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hs0.le, Real.rpow_neg hlam.le, Real.rpow_neg hs0.le,
    show (1 / 2 : ℝ) * (1 / 16) = 1 / 32 by norm_num]
  ring

/-- A fixed power of `1 + r` is absorbed by a small negative power of `s`, §4.6 [ext:3.6]. -/
private theorem site_log {A C s : ℝ} (hA : 0 < A) (hC : 0 < C) (hs : 1 ≤ s) :
    (1 + (cutRad A s : ℝ)) ^ C * s ^ (-(1 / 32) : ℝ) ≤
      (2 + 64 * C * A) ^ C * 3 ^ (1 / 64 : ℝ) := by
  set ε : ℝ := 1 / (64 * C) with hε
  have hε0 : 0 < ε := by positivity
  have hs0 : 0 < s := by linarith
  have hlog : 0 ≤ Real.log (2 + s) := Real.log_nonneg (by linarith)
  have h1 : Real.log (2 + s) ≤ (3 * s) ^ ε / ε :=
    (Real.log_le_rpow_div (by linarith) hε0).trans
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by linarith) (by linarith) hε0.le) hε0.le)
  have h2 : (cutRad A s : ℝ) ≤ A * Real.log (2 + s) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hA.le hlog)).le
  have h3 : 1 ≤ (3 * s) ^ ε := Real.one_le_rpow (by linarith) hε0.le
  have h4 : 1 + (cutRad A s : ℝ) ≤ (2 + 64 * C * A) * (3 * s) ^ ε := by
    have h5 := mul_le_mul_of_nonneg_left h1 hA.le
    have h6 : A * ((3 * s) ^ ε / ε) = 64 * C * A * (3 * s) ^ ε := by
      rw [hε]
      field_simp
    nlinarith
  have h7 := Real.rpow_le_rpow (by positivity) h4 hC.le
  have h8 : ((3 * s) ^ ε) ^ C = 3 ^ (1 / 64 : ℝ) * s ^ (1 / 64 : ℝ) := by
    rw [← Real.rpow_mul (by positivity), show ε * C = 1 / 64 by rw [hε]; field_simp,
      Real.mul_rpow (by norm_num) hs0.le]
  rw [Real.mul_rpow (by positivity) (by positivity), h8] at h7
  have h9 : s ^ (1 / 64 : ℝ) * s ^ (-(1 / 32) : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hs0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num)
  calc _ ≤ (2 + 64 * C * A) ^ C * (3 ^ (1 / 64 : ℝ) * s ^ (1 / 64 : ℝ)) *
        s ^ (-(1 / 32) : ℝ) := by gcongr
    _ = (2 + 64 * C * A) ^ C * 3 ^ (1 / 64 : ℝ) *
        (s ^ (1 / 64 : ℝ) * s ^ (-(1 / 32) : ℝ)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h9

/-- Hölder between the exponents `1/16` and `3/4`, §4.6 [ext:3.6]. -/
private theorem site_interpolate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : Ω → ℝ}
    (hG : Measurable G) (hG0 : ∀ ω, 0 ≤ G ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∫⁻ ω, ENNReal.ofReal (G ω ^ (1 / 16 : ℝ)) ∂μ ≤ ENNReal.ofReal a)
    (h2 : ∫⁻ ω, ENNReal.ofReal (G ω ^ (3 / 4 : ℝ)) ∂μ ≤ ENNReal.ofReal b) :
    ∫⁻ ω, ENNReal.ofReal (G ω ^ (1 / 2 : ℝ)) ∂μ ≤
      ENNReal.ofReal (a ^ (4 / 11 : ℝ) * b ^ (7 / 11 : ℝ)) := by
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (G ω ^ (1 / 44 : ℝ)) with hf
  set g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (G ω ^ (21 / 44 : ℝ)) with hg
  have hfm : Measurable f := (hG.pow_const _).ennreal_ofReal
  have hgm : Measurable g := (hG.pow_const _).ennreal_ofReal
  have hpq : (11 / 4 : ℝ).HolderConjugate (11 / 7) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsplit : ∀ ω, ENNReal.ofReal (G ω ^ (1 / 2 : ℝ)) = (f * g) ω := fun ω => by
    rw [Pi.mul_apply, hf, hg, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hG0 ω) _),
      ← Real.rpow_add_of_nonneg (hG0 ω) (by norm_num) (by norm_num)]
    norm_num
  have hpow : ∀ (ω : Ω) (u v : ℝ), 0 ≤ v →
      ENNReal.ofReal (G ω ^ u) ^ v = ENNReal.ofReal (G ω ^ (u * v)) := fun ω u v hv => by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hG0 ω) _) hv, ← Real.rpow_mul (hG0 ω)]
  have hfp : ∫⁻ ω, f ω ^ (11 / 4 : ℝ) ∂μ ≤ ENNReal.ofReal a := by
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h1
    rw [hf, hpow ω _ _ (by norm_num)]
    norm_num
  have hgq : ∫⁻ ω, g ω ^ (11 / 7 : ℝ) ∂μ ≤ ENNReal.ofReal b := by
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h2
    rw [hg, hpow ω _ _ (by norm_num)]
    norm_num
  rw [lintegral_congr hsplit]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hfm.aemeasurable hgm.aemeasurable).trans ?_
  rw [show (1 / (11 / 4) : ℝ) = 4 / 11 by norm_num, show (1 / (11 / 7) : ℝ) = 7 / 11 by norm_num,
    ENNReal.ofReal_mul (Real.rpow_nonneg ha _),
    ← ENNReal.ofReal_rpow_of_nonneg ha (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg hb (by norm_num)]
  exact mul_le_mul' (ENNReal.rpow_le_rpow hfp (by norm_num))
    (ENNReal.rpow_le_rpow hgq (by norm_num))

/-! ### The site bound -/

/-- Two-site averaging, §4.6 [ext:3.6]: moments below one of an entry of the resolvent, on every
torus and at every real energy, with the almost sure invertibility. -/
theorem site_apriori {q : ℝ} (hq : 0 < q) (hq' : q < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ lam E : ℝ, 0 < lam → ∀ (l : ℕ) [NeZero l] (x y : Site l),
      (∀ᵐ V ∂noiseLaw l, IsUnit (pencil (invDisorder lam) E V).det) ∧
        ∫⁻ V, ENNReal.ofReal (‖(pencil (invDisorder lam) E V)⁻¹ y x‖ ^ q) ∂noiseLaw l ≤
          ENNReal.ofReal (C * lam ^ (-q)) := by
  obtain ⟨C, hC, h⟩ := Anderson2D.Transmission.greenMoment_le_uniform hq hq'
  refine ⟨C, hC, fun lam E hlam l _ x y => ?_⟩
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hlam 2)
  have hpow : invDisorder lam ^ (q / 2) = lam ^ (-q) := by
    rw [invDisorder, Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast_mul hlam.le,
      Real.rpow_neg hlam.le]
    congr 2
    push_cast
    ring
  refine ⟨Anderson2D.ae_isUnit_det_pencil hM E, ?_⟩
  rw [← hpow]
  exact h (invDisorder lam) hM E l x y

/-- The average over the common translates in a ball of radius `L`, §4.6 [ext:3.6]: the entry
costs the factor `(κ / L)^p`, which is `L^p` at `κ = L²`. -/
theorem site_of_block {p : ℝ} (hp : 0 < p) (hp' : p ≤ 2) {sg lam s κ E : ℝ} (hsg : IsEdgeSign sg)
    (hs : IsScale lam s κ) {l : ℕ} [NeZero l] (hl : 2 * scaleLen lam s + 1 ≤ l) (x y : Site l) :
    ∫⁻ V, ENNReal.ofReal (‖(pencil (invDisorder lam) (sg * E) V)⁻¹ y x‖ ^ p) ∂noiseLaw l ≤
      ENNReal.ofReal ((κ / scaleLen lam s) ^ p) *
        ∫⁻ V, ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * scaleLen lam s))
          (tball y (10 * scaleLen lam s)) ^ p) ∂noiseLaw l := by
  have hlam := hs.lam_pos
  have hs0 : 0 < s := by linarith [hs.one_le]
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 hs0)
  have hκ : 0 < κ := by
    by_contra hc
    linarith [hs.le_kappa, mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc)
      (sq_nonneg (lam * Real.sqrt s))]
  have hL : 1 ≤ scaleLen lam s := Nat.one_le_ceil_iff.2 (by positivity)
  generalize scaleLen lam s = L at hl hL ⊢
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hmeas : ∀ a b : Site l, Measurable fun V : Site l → ℝ =>
      ENNReal.ofReal (‖(torusK sg lam κ E V)⁻¹ b a‖ ^ p) := fun a b =>
    ((matrix_inv_measurable (site_entry sg lam κ E) b a).norm.pow_const p).ennreal_ofReal
  have h1 : ∫⁻ V, ENNReal.ofReal (‖(pencil (invDisorder lam) (sg * E) V)⁻¹ y x‖ ^ p)
        ∂noiseLaw l =
      ENNReal.ofReal (κ ^ p) *
        ∫⁻ V, ENNReal.ofReal (‖(torusK sg lam κ E V)⁻¹ y x‖ ^ p) ∂noiseLaw l := by
    rw [← (noiseLaw_sign (l := l) hsg).lintegral_comp (hmeas x y),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun V => ?_
    rw [site_norm hsg hlam hκ V x y, Real.mul_rpow hκ.le (norm_nonneg _),
      ENNReal.ofReal_mul (by positivity)]
  set U : Finset (Site l) := (Finset.range L ×ˢ Finset.range L).image
    fun q => ((q.1 : ZMod l), (q.2 : ZMod l)) with hU
  have hcard : U.card = L * L := by
    have hLl : L ≤ l := by omega
    rw [hU, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
    intro a ha b hb h
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at ha hb
    have h1' := congrArg ZMod.val (Prod.ext_iff.1 h).1
    have h2' := congrArg ZMod.val (Prod.ext_iff.1 h).2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1' h2'
    exact Prod.ext h1' h2'
  have hne : U.Nonempty := Finset.card_pos.1 (by rw [hcard]; exact Nat.mul_pos hL hL)
  have hball : ∀ z : Site l, ∀ u ∈ U, z + u ∈ tball z (10 * L) := by
    intro z u hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
    have h : ∀ (c : ZMod l) (n : ℕ), cyclicDist (c + (n : ZMod l)) c ≤ n := fun c n => by
      refine (min_le_left _ _).trans ?_
      rw [add_sub_cancel_left, ZMod.val_natCast]
      exact Nat.mod_le _ _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact max_le ((h _ _).trans (by omega)) ((h _ _).trans (by omega))
  have htr : ∀ u : Site l,
      ∫⁻ V, ENNReal.ofReal (‖(torusK sg lam κ E V)⁻¹ (y + u) (x + u)‖ ^ p) ∂noiseLaw l =
        ∫⁻ V, ENNReal.ofReal (‖(torusK sg lam κ E V)⁻¹ y x‖ ^ p) ∂noiseLaw l := fun u => by
    rw [← (site_translate u).lintegral_comp (hmeas x y)]
    exact lintegral_congr fun V => by rw [site_shift]
  have h2 : ∫⁻ V, ENNReal.ofReal (‖(torusK sg lam κ E V)⁻¹ y x‖ ^ p) ∂noiseLaw l ≤
      ENNReal.ofReal ((L : ℝ) ^ (-p)) *
        ∫⁻ V, ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L))
          (tball y (10 * L)) ^ p) ∂noiseLaw l := by
    set I := ∫⁻ V, ENNReal.ofReal (‖(torusK sg lam κ E V)⁻¹ y x‖ ^ p) ∂noiseLaw l with hI
    set J := ∫⁻ V, ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L))
      (tball y (10 * L)) ^ p) ∂noiseLaw l with hJ
    have hn : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hne.card_pos
    have h3 : ENNReal.ofReal (U.card : ℝ) * I ≤
        ENNReal.ofReal ((U.card : ℝ) ^ (1 - p / 2)) * J := by
      have h4 : ENNReal.ofReal (U.card : ℝ) * I = ∑ u ∈ U,
          ∫⁻ V, ENNReal.ofReal (‖(torusK sg lam κ E V)⁻¹ (y + u) (x + u)‖ ^ p)
            ∂noiseLaw l := by
        rw [Finset.sum_congr rfl fun u _ => htr u, Finset.sum_const, nsmul_eq_mul,
          ENNReal.ofReal_natCast]
      rw [h4, ← lintegral_finsetSum _ fun u _ => hmeas (x + u) (y + u), hJ,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun V => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (site_box (torusK_isHermitian sg lam κ E V).inv hp hp' x y U
        hne (hball x) (hball y))
    have h5 : (U.card : ℝ) ^ (1 - p / 2) = (U.card : ℝ) * (L : ℝ) ^ (-p) := by
      have h6 : (U.card : ℝ) ^ (-(p / 2)) = (L : ℝ) ^ (-p) := by
        rw [hcard]
        push_cast
        rw [← pow_two, ← Real.rpow_natCast_mul hL0.le]
        congr 1
        push_cast
        ring
      rw [sub_eq_add_neg, Real.rpow_add hn, Real.rpow_one, h6]
    rw [h5, ENNReal.ofReal_mul hn.le, mul_assoc] at h3
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hn).ne' ENNReal.ofReal_ne_top).1 h3
  rw [h1]
  refine (mul_le_mul' le_rfl h2).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hL0.le,
    Real.div_rpow hκ.le hL0.le, div_eq_mul_inv]

/-- The site bound at the exponent `1/16`, on every torus, §4.6 [ext:3.6]. -/
theorem site_sixteenth {τ₀ : ℝ} (hτ : 0 < τ₀) : ∃ s₀ c C : ℝ, 1 ≤ s₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ lam s : ℝ, 0 < lam → s₀ ≤ s → lam * Real.sqrt s ≤ 1 → ∀ E : ℝ,
      τ₀ * (lam ^ 2 * s) ≤ |E| - shiftedEdge lam → ∀ (l : ℕ) [NeZero l] (x y : Site l),
        ∫⁻ V, ENNReal.ofReal (‖(pencil (invDisorder lam) E V)⁻¹ y x‖ ^ (1 / 16 : ℝ))
            ∂noiseLaw l ≤
          ENNReal.ofReal (C * lam ^ (-(1 / 16) : ℝ) *
            Real.exp (-c * (lam * Real.sqrt s) * torusDist x y)) := by
  obtain ⟨A₁, hA₁, H₁⟩ := block_decay hτ
  obtain ⟨A₂, -, H₂⟩ := block_short_long hτ
  obtain ⟨A₃, -, H₃⟩ := block_short_short hτ
  set A : ℝ := max A₁ (max A₂ A₃) with hAdef
  have hA : 0 < A := hA₁.trans_le (le_max_left _ _)
  obtain ⟨s₁, c₁, C₁, hs₁, hc₁, hC₁, H₁⟩ := H₁ A (le_max_left _ _)
  obtain ⟨s₂, c₂, C₂, -, hc₂, hC₂, H₂⟩ :=
    H₂ A ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨Cg, s₃, c₃, C₃, hCg, -, hc₃, hC₃, H₃⟩ :=
    H₃ A ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Ca, hCa, hap⟩ := site_apriori (q := 1 / 16) (by norm_num) (by norm_num)
  set c : ℝ := min c₁ (min c₂ c₃) / 2 with hcdef
  have hc : 0 < c := by
    have := lt_min hc₁ (lt_min hc₂ hc₃)
    positivity
  have hcc₁ : 2 * c ≤ c₁ := by
    have := min_le_left c₁ (min c₂ c₃)
    linarith
  have hcc₂ : 2 * c ≤ c₂ := by
    have := (min_le_right c₁ (min c₂ c₃)).trans (min_le_left _ _)
    linarith
  have hcc₃ : 2 * c ≤ c₃ := by
    have := (min_le_right c₁ (min c₂ c₃)).trans (min_le_right _ _)
    linarith
  set M₂ : ℝ := (2 + 64 * C₂ * A) ^ C₂ * 3 ^ (1 / 64 : ℝ) with hM₂
  set M₃ : ℝ := (2 + 64 * C₃ * A) ^ C₃ * 3 ^ (1 / 64 : ℝ) with hM₃
  have hM₂0 : 0 ≤ M₂ := by positivity
  have hM₃0 : 0 ≤ M₃ := by positivity
  set K : ℝ := C₁ + C₂ * M₂ + C₃ * M₃ with hK
  have hK0 : 0 < K := by positivity
  refine ⟨max s₁ (max s₂ s₃), c, Ca * Real.exp (c * Cg) + 2 ^ (1 / 16 : ℝ) * K,
    hs₁.trans (le_max_left _ _), hc, by positivity, ?_⟩
  intro lam s hlam hs hh E hE l _ x y
  have hs1 : 1 ≤ s := hs₁.trans ((le_max_left _ _).trans hs)
  have hsq : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hs1
  have hh0 : 0 < lam * Real.sqrt s := mul_pos hlam (lt_of_lt_of_le one_pos hsq)
  have hlam1 : lam ≤ 1 := (le_mul_of_one_le_right hlam.le hsq).trans hh
  have hL1 : 1 ≤ scaleLen lam s := Nat.one_le_ceil_iff.2 (by positivity)
  have hLh1 : 1 ≤ (scaleLen lam s : ℝ) * (lam * Real.sqrt s) :=
    (div_le_iff₀ hh0).1 (Nat.le_ceil _)
  have hLh2 : (scaleLen lam s : ℝ) * (lam * Real.sqrt s) ≤ 2 := by
    have h1 : (scaleLen lam s : ℝ) < 1 / (lam * Real.sqrt s) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 := mul_lt_mul_of_pos_right h1 hh0
    rw [add_mul, one_div_mul_cancel hh0.ne', one_mul] at h2
    linarith
  have hS : IsScale lam s ((scaleLen lam s : ℝ) ^ 2) :=
    ⟨hlam, hlam1, hs1, hh, by rw [← mul_pow]; exact one_le_pow₀ hLh1, le_rfl⟩
  set sg : ℝ := if 0 ≤ E then 1 else -1 with hsgdef
  have hsg : IsEdgeSign sg := by
    rw [hsgdef]
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  have hsgE : sg * |E| = E := by
    rw [hsgdef]
    split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [abs_of_neg (not_le.1 h0), neg_one_mul, neg_neg]
  have hEK : shiftedEdge lam + τ₀ * (lam * Real.sqrt s) ^ 2 ≤ |E| := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hdiam : 2 * (torusDist x y : ℝ) ≤ l := by exact_mod_cast site_diam x y
  have hd0 : (0 : ℝ) ≤ torusDist x y := Nat.cast_nonneg _
  have hz := Real.exp_pos (-c * (lam * Real.sqrt s) * torusDist x y)
  have hlp : 0 < lam ^ (-(1 / 16) : ℝ) := Real.rpow_pos_of_pos hlam _
  rcases lt_or_ge l (Cg * scaleLen lam s) with hsmall | hbig
  · -- small tori: two-site averaging and the diameter
    refine (hap lam E hlam l x y).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (l : ℝ) ≤ Cg * scaleLen lam s := by exact_mod_cast hsmall.le
    have h2 : (lam * Real.sqrt s) * torusDist x y ≤ Cg := by
      have h3 := mul_le_mul_of_nonneg_left (hdiam.trans h1) hh0.le
      have h4 := mul_le_mul_of_nonneg_left hLh2 (Nat.cast_nonneg (α := ℝ) Cg)
      linarith
    have h5 : 1 ≤ Real.exp (c * Cg) * Real.exp (-c * (lam * Real.sqrt s) * torusDist x y) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left h2 hc.le
      linarith
    calc Ca * lam ^ (-(1 / 16) : ℝ) ≤ Ca * lam ^ (-(1 / 16) : ℝ) *
          (Real.exp (c * Cg) * Real.exp (-c * (lam * Real.sqrt s) * torusDist x y)) :=
          le_mul_of_one_le_right (by positivity) h5
      _ = Ca * Real.exp (c * Cg) * lam ^ (-(1 / 16) : ℝ) *
          Real.exp (-c * (lam * Real.sqrt s) * torusDist x y) := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · have h500 : 500 * scaleLen lam s ≤ l := (Nat.mul_le_mul_right _ hCg).trans hbig
    have htr := site_of_block (p := 1 / 16) (by norm_num) (by norm_num) (E := |E|) hsg hS
      (l := l) (by omega) x y
    rw [hsgE] at htr
    have hL0 : (0 : ℝ) < scaleLen lam s := by exact_mod_cast (by omega : 0 < scaleLen lam s)
    have hκL : (scaleLen lam s : ℝ) ^ 2 / scaleLen lam s = scaleLen lam s := by
      rw [pow_two, mul_div_assoc, div_self hL0.ne', mul_one]
    rw [hκL] at htr
    -- the block bound with rate `c'` and a factor `W` gives the claim
    have key : ∀ K' W c' M : ℝ, 0 ≤ K' → 0 ≤ W → 2 * c ≤ c' → W * s ^ (-(1 / 32) : ℝ) ≤ M →
        K' * M ≤ K →
        ∫⁻ V, ENNReal.ofReal (hsOn (torusK sg lam ((scaleLen lam s : ℝ) ^ 2) |E| V)⁻¹
            (tball x (10 * scaleLen lam s)) (tball y (10 * scaleLen lam s)) ^ (1 / 16 : ℝ))
              ∂noiseLaw l ≤
          ENNReal.ofReal (K' * W * Real.exp (-c' * torusDist x y / scaleLen lam s)) →
        ∫⁻ V, ENNReal.ofReal (‖(pencil (invDisorder lam) E V)⁻¹ y x‖ ^ (1 / 16 : ℝ))
            ∂noiseLaw l ≤
          ENNReal.ofReal ((Ca * Real.exp (c * Cg) + 2 ^ (1 / 16 : ℝ) * K) *
            lam ^ (-(1 / 16) : ℝ) * Real.exp (-c * (lam * Real.sqrt s) * torusDist x y)) := by
      intro K' W c' M hK' hW hcc hWM hKM hblock
      refine (htr.trans (mul_le_mul' le_rfl hblock)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrate : Real.exp (-c' * torusDist x y / scaleLen lam s) ≤
          Real.exp (-c * (lam * Real.sqrt s) * torusDist x y) := by
        refine Real.exp_le_exp.2 ?_
        rw [div_le_iff₀ hL0]
        have h1 := mul_le_mul_of_nonneg_left hLh2 (mul_nonneg hc.le hd0)
        have h2 := mul_le_mul_of_nonneg_right hcc hd0
        linarith
      have hpre := site_prefactor hlam hs1 hL0.le hLh2
      have hM0 : 0 ≤ M := le_trans (by positivity) hWM
      calc (scaleLen lam s : ℝ) ^ (1 / 16 : ℝ) *
            (K' * W * Real.exp (-c' * torusDist x y / scaleLen lam s))
          ≤ (2 ^ (1 / 16 : ℝ) * lam ^ (-(1 / 16) : ℝ) * s ^ (-(1 / 32) : ℝ)) *
            (K' * W * Real.exp (-c * (lam * Real.sqrt s) * torusDist x y)) := by gcongr
        _ = 2 ^ (1 / 16 : ℝ) * (K' * (W * s ^ (-(1 / 32) : ℝ))) * lam ^ (-(1 / 16) : ℝ) *
            Real.exp (-c * (lam * Real.sqrt s) * torusDist x y) := by ring
        _ ≤ 2 ^ (1 / 16 : ℝ) * K * lam ^ (-(1 / 16) : ℝ) *
            Real.exp (-c * (lam * Real.sqrt s) * torusDist x y) := by
            gcongr
            exact (mul_le_mul_of_nonneg_left hWM hK').trans hKM
        _ ≤ _ := by
            gcongr
            exact le_add_of_nonneg_left (by positivity)
    have hsA : s ^ (-(1 / 32) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hs1 (by norm_num)
    have hC₂M : 0 ≤ C₂ * M₂ := mul_nonneg hC₂.le hM₂0
    have hC₃M : 0 ≤ C₃ * M₃ := mul_nonneg hC₃.le hM₃0
    have hs2 : s₂ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
    have hs3 : s₃ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
    rcases le_or_gt (40 * cutRad A s * scaleLen lam s) (torusDist x y) with hfar | hnear
    · have h := (H₁ sg lam s _ |E| hsg hS ((le_max_left _ _).trans hs) hEK l h500 x y
        (1 / 16) (by norm_num) le_rfl).2 hfar
      rw [show (16 : ℝ) * (1 / 16) = 1 by norm_num, Real.rpow_one] at h
      refine key C₁ 1 c₁ 1 hC₁.le zero_le_one hcc₁ (by rwa [one_mul]) (by linarith) ?_
      rwa [mul_one]
    · rcases le_or_gt (20 * cutRad A s * scaleLen lam s) l with hlong | hshort
      · have h := H₂ sg lam s _ |E| hsg hS hs2 hEK l hlong x y hnear.le
        exact key C₂ _ c₂ M₂ hC₂.le (by positivity) hcc₂ (site_log hA hC₂ hs1) (by linarith) h
      · have h := H₃ sg lam s _ |E| hsg hS hs3 hEK l hbig hshort x y
        exact key C₃ _ c₃ M₃ hC₃.le (by positivity) hcc₃ (site_log hA hC₃ hs1) (by linarith) h

/-- (4.3) [fmm:site], in the form of Theorem 8 [main:decay]. -/
theorem site_half {τ₀ : ℝ} (hτ : 0 < τ₀) : ∃ s₀ c C : ℝ, 1 ≤ s₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ lam s : ℝ, 0 < lam → s₀ ≤ s → lam * Real.sqrt s ≤ 1 → ∀ E : ℝ,
      τ₀ * (lam ^ 2 * s) ≤ |E| - shiftedEdge lam → ∀ (l : ℕ) [NeZero l] (x y : Site l),
        (∀ᵐ ω ∂noiseLaw l, IsUnit (pencil (invDisorder lam) E ω).det) ∧
        Integrable (greenHalf (invDisorder lam) E x y) (noiseLaw l) ∧
        ∫ ω, greenHalf (invDisorder lam) E x y ω ∂noiseLaw l ≤
          C * (Real.sqrt lam)⁻¹ * Real.exp (-c * (lam * Real.sqrt s) * torusDist x y) := by
  obtain ⟨s₀, c, C₁, hs₀, hc, hC₁, h16⟩ := site_sixteenth hτ
  obtain ⟨C₂, hC₂, h34⟩ := site_apriori (q := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨s₀, 4 / 11 * c, C₁ ^ (4 / 11 : ℝ) * C₂ ^ (7 / 11 : ℝ), hs₀, by positivity,
    by positivity, ?_⟩
  intro lam s hlam hs hh E hE l _ x y
  have h2 := h34 lam E hlam l x y
  refine ⟨h2.1, ?_⟩
  set z : ℝ := Real.exp (-c * (lam * Real.sqrt s) * torusDist x y) with hz
  have hz0 : 0 < z := Real.exp_pos _
  have hm : Measurable fun V : Site l → ℝ => ‖(pencil (invDisorder lam) E V)⁻¹ y x‖ :=
    (matrix_inv_measurable (site_pencil_entry (invDisorder lam) E) y x).norm
  have hH : greenHalf (invDisorder lam) E x y =
      fun V => ‖(pencil (invDisorder lam) E V)⁻¹ y x‖ ^ (1 / 2 : ℝ) :=
    funext fun V => Real.sqrt_eq_rpow _
  have hint := site_interpolate (μ := noiseLaw l) hm (fun _ => norm_nonneg _)
    (by positivity) (by positivity) (h16 lam s hlam hs hh E hE l x y) h2.2
  have halg : (C₁ * lam ^ (-(1 / 16) : ℝ) * z) ^ (4 / 11 : ℝ) *
        (C₂ * lam ^ (-(3 / 4) : ℝ)) ^ (7 / 11 : ℝ) =
      C₁ ^ (4 / 11 : ℝ) * C₂ ^ (7 / 11 : ℝ) * (Real.sqrt lam)⁻¹ *
        Real.exp (-(4 / 11 * c) * (lam * Real.sqrt s) * torusDist x y) := by
    have h1 : z ^ (4 / 11 : ℝ) =
        Real.exp (-(4 / 11 * c) * (lam * Real.sqrt s) * torusDist x y) := by
      rw [hz, ← Real.exp_mul]
      congr 1
      ring
    have h3 : (lam ^ (-(1 / 16) : ℝ)) ^ (4 / 11 : ℝ) * (lam ^ (-(3 / 4) : ℝ)) ^ (7 / 11 : ℝ) =
        (Real.sqrt lam)⁻¹ := by
      rw [← Real.rpow_mul hlam.le, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam,
        Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le]
      norm_num
    rw [Real.mul_rpow (by positivity) hz0.le, Real.mul_rpow hC₁.le (by positivity),
      Real.mul_rpow hC₂.le (by positivity), h1, ← h3]
    ring
  rw [halg] at hint
  have h0 : ∀ V : Site l → ℝ, 0 ≤ ‖(pencil (invDisorder lam) E V)⁻¹ y x‖ ^ (1 / 2 : ℝ) :=
    fun V => Real.rpow_nonneg (norm_nonneg _) _
  have hsm := (hm.pow_const (1 / 2 : ℝ)).aestronglyMeasurable (μ := noiseLaw l)
  rw [hH]
  refine ⟨⟨hsm, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).2
    (hint.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hsm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hint

end AndersonEdge
