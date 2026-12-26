module

public import AndersonEdge.Window.Schur

/-!
# The lower bound of the density at far energies

The lower half of (7.1) [high:den] on tori of side at least five, from a square of nine sites. The
residual field on the square is near the residual part of a potential of height `v / λ` at the
centre. There is no upper bound on the energies.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The event of §7 [ext:6]: on the nine sites around the origin the field without its mean is
within Euclidean distance one of `(v / λ) δ₀` without its mean. -/
def NineEvent {l : ℕ} [NeZero l] (lam v : ℝ) (V : Site l → ℝ) : Prop :=
  ∑ x ∈ tball 0 1, (withProf (tball 0 1) (fun _ => 1) 0 V x -
    v / lam * ((if x = 0 then 1 else 0) - 1 / 9)) ^ 2 ≤ 1

/-! ### The square of nine sites -/

/-- The residues whose representative is at most one, §7 [ext:6]. -/
private theorem lower_val_le {l : ℕ} [NeZero l] (a : ZMod l) : a.val ≤ 1 ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
    · exact Or.inl ((ZMod.val_eq_zero a).1 h)
    · right
      rw [← ZMod.natCast_zmod_val a, h, Nat.cast_one]
  · rintro (rfl | rfl)
    · simp
    · rw [← Nat.cast_one, ZMod.val_natCast]
      exact Nat.mod_le _ _

/-- The square of nine sites is the product of the residues `0`, `1`, `-1`, §7 [ext:6]. -/
private theorem lower_mem {l : ℕ} [NeZero l] (z : Site l) :
    z ∈ tball (0 : Site l) 1 ↔
      (z.1 = 0 ∨ z.1 = 1 ∨ z.1 = -1) ∧ (z.2 = 0 ∨ z.2 = 1 ∨ z.2 = -1) := by
  have h : ∀ a : ZMod l, cyclicDist a 0 ≤ 1 ↔ a = 0 ∨ a = 1 ∨ a = -1 := by
    intro a
    rw [cyclicDist, sub_zero, zero_sub, min_le_iff, lower_val_le, lower_val_le, neg_eq_zero,
      neg_eq_iff_eq_neg]
    tauto
  rw [tball, Finset.mem_filter, torusDist, max_le_iff]
  simp only [Finset.mem_univ, true_and, Prod.fst_zero, Prod.snd_zero, h]

/-- On a torus of side at least three `1` is neither `0` nor `-1`. -/
private theorem lower_one {l : ℕ} [NeZero l] (hl : 3 ≤ l) :
    (1 : ZMod l) ≠ 0 ∧ (1 : ZMod l) ≠ -1 := by
  have h : ∀ n : ℕ, 0 < n → n < l → (n : ZMod l) ≠ 0 := fun n hn hnl h =>
    absurd (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n l).1 h)) (by omega)
  refine ⟨by simpa using h 1 one_pos (by omega), fun h1 => h 2 two_pos (by omega) ?_⟩
  rw [Nat.cast_ofNat, ← one_add_one_eq_two]
  nth_rewrite 2 [h1]
  exact add_neg_cancel _

/-- The square has nine sites, §7 [ext:6]. -/
private theorem lower_nine_card {l : ℕ} [NeZero l] (hl : 3 ≤ l) :
    (tball (0 : Site l) 1).card = 9 := by
  obtain ⟨h1, h2⟩ := lower_one hl
  have h : tball (0 : Site l) 1 = ({0, 1, -1} : Finset (ZMod l)) ×ˢ {0, 1, -1} := by
    ext z
    simp only [lower_mem, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  have h3 : ({0, 1, -1} : Finset (ZMod l)).card = 3 := by
    refine Finset.card_eq_three.2 ⟨0, 1, -1, h1.symm, ?_, h2, rfl⟩
    exact fun h => h1 (neg_eq_zero.1 h.symm)
  rw [h, Finset.card_product, h3]

/-- The hopping into the origin from a site has modulus at most one: the four neighbours are
distinct on a torus of side at least three. -/
private theorem lower_hop_le {l : ℕ} [NeZero l] (hl : 3 ≤ l) (y : Site l) :
    ‖hopping l y 0‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := lower_one hl
  have key : ∀ d d' : Site l, d ≠ d' → 0 = y + d → 0 = y + d' → False := fun d d' hd h h' =>
    hd (add_left_cancel (h.symm.trans h'))
  have h4 : (-1 : ZMod l) ≠ 0 := fun h => h1 (neg_eq_zero.1 h)
  have k12 : 0 = y + (1, 0) → 0 = y + -(1, 0) → False := key _ _ (by simp [Prod.ext_iff, h2])
  have k13 : 0 = y + (1, 0) → 0 = y + (0, 1) → False := key _ _ (by simp [Prod.ext_iff, h1])
  have k14 : 0 = y + (1, 0) → 0 = y + -(0, 1) → False := key _ _ (by simp [Prod.ext_iff, h1])
  have k23 : 0 = y + -(1, 0) → 0 = y + (0, 1) → False := key _ _ (by simp [Prod.ext_iff, h4])
  have k24 : 0 = y + -(1, 0) → 0 = y + -(0, 1) → False := key _ _ (by simp [Prod.ext_iff, h4])
  have k34 : 0 = y + (0, 1) → 0 = y + -(0, 1) → False := key _ _ (by simp [Prod.ext_iff, h2])
  simp only [hopping, Matrix.of_apply, sub_eq_add_neg]
  by_cases a : (0 : Site l) = y + (1, 0)
  · rw [ite_eq_left a, ite_eq_right (k12 a), ite_eq_right (k13 a), ite_eq_right (k14 a)]
    norm_num
  by_cases b : (0 : Site l) = y + -(1, 0)
  · rw [ite_eq_right a, ite_eq_left b, ite_eq_right (k23 b), ite_eq_right (k24 b)]
    norm_num
  by_cases c : (0 : Site l) = y + (0, 1)
  · rw [ite_eq_right a, ite_eq_right b, ite_eq_left c, ite_eq_right (k34 c)]
    norm_num
  rw [ite_eq_right a, ite_eq_right b, ite_eq_right c]
  split_ifs <;> norm_num

/-- The hopping vanishes on the diagonal on a torus of side at least three. -/
private theorem lower_hop_zero {l : ℕ} [NeZero l] (hl : 3 ≤ l) : hopping l 0 0 = 0 := by
  obtain ⟨h1, -⟩ := lower_one hl
  simp [hopping, Prod.ext_iff, h1, h1.symm]

/-- A site outside the square is not a neighbour of the origin, so the exterior correction of the
Schur complement does not touch the centre, §7 [ext:6]. -/
private theorem lower_hop_out {l : ℕ} [NeZero l] {y : Site l} (hy : y ∉ tball (0 : Site l) 1) :
    y ≠ 0 ∧ hopping l y 0 = 0 := by
  have h : ∀ d : Site l, -d ∈ tball (0 : Site l) 1 → 0 ≠ y + d := by
    intro d hd h
    rw [eq_neg_of_add_eq_zero_left h.symm] at hy
    exact hy hd
  have h' : ∀ d : Site l, d ∈ tball (0 : Site l) 1 → 0 ≠ y - d := by
    intro d hd h0
    rw [sub_eq_add_neg] at h0
    exact h (-d) (by rwa [neg_neg]) h0
  refine ⟨fun h0 => hy ?_, ?_⟩
  · subst h0
    simp [lower_mem]
  · simp only [hopping, Matrix.of_apply]
    rw [ite_eq_right (h (1, 0) (by simp [lower_mem])),
      ite_eq_right (h' (1, 0) (by simp [lower_mem])),
      ite_eq_right (h (0, 1) (by simp [lower_mem])),
      ite_eq_right (h' (0, 1) (by simp [lower_mem]))]
    simp

/-- The residual field of the constant profile on nine sites: the mean is replaced by `g / 3`,
§7 [ext:6]. -/
private theorem lower_resid {l : ℕ} [NeZero l] {D : Finset (Site l)} (hD : D.card = 9) (g : ℝ)
    (V : Site l → ℝ) {x : Site l} (hx : x ∈ D) :
    withProf D (fun _ => 1) g V x = V x + g / 3 - (∑ y ∈ D, V y) / 9 := by
  rw [withProf_one, withMean, ite_eq_left hx, centreOn, hD,
    show Real.sqrt ((9 : ℕ) : ℝ) = 3 by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]; norm_num]
  push_cast
  ring

/-- The event of §7 [ext:6] does not depend on the component of the field along the constants. -/
private theorem lower_shift {l : ℕ} [NeZero l] (hl : 3 ≤ l) (lam v z : ℝ) (V : Site l → ℝ) :
    NineEvent lam v (withProf (tball 0 1) (fun _ => 1) z V) ↔ NineEvent lam v V := by
  have hD := lower_nine_card hl
  have h : ∀ x ∈ tball (0 : Site l) 1,
      withProf (tball 0 1) (fun _ => 1) 0 (withProf (tball 0 1) (fun _ => 1) z V) x =
        withProf (tball 0 1) (fun _ => 1) 0 V x := by
    intro x hx
    have hs : ∑ y ∈ tball (0 : Site l) 1, withProf (tball 0 1) (fun _ => 1) z V y = 3 * z := by
      rw [Finset.sum_congr rfl fun y hy => lower_resid hD z V hy, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hD]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [lower_resid hD 0 _ hx, lower_resid hD 0 V hx, hs, lower_resid hD z V hx]
    ring
  unfold NineEvent
  rw [Finset.sum_congr rfl fun x hx => by rw [h x hx]]

/-- The event of §7 [ext:6] is a Borel set of the energy and the field. -/
private theorem lower_meas {l : ℕ} [NeZero l] (sg lam : ℝ) :
    MeasurableSet {p : ℝ × (Site l → ℝ) | NineEvent lam (sg * p.1) p.2} := by
  unfold NineEvent
  refine measurableSet_le (Finset.measurable_sum _ fun x hx => ?_) measurable_const
  simp only [withProf, ite_eq_left hx]
  fun_prop

/-! ### The crossing -/

/-- A self-adjoint matrix has an eigenvalue within `c` of `t` if the column `o` of `S - t` has
length at most `c`, §7 [ext:6]. -/
private theorem lower_eig_near {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
    (hS : S.IsHermitian) (o : n) {t c : ℝ} (hc : 0 ≤ c)
    (h : ∑ y, ‖S y o - if y = o then (t : ℂ) else 0‖ ^ 2 ≤ c ^ 2) :
    ∃ i, |hS.eigenvalues i - t| ≤ c := by
  by_contra! hne
  set b := hS.eigenvectorBasis with hb
  set w : EuclideanSpace ℂ n := WithLp.toLp 2 fun y => S y o - if y = o then (t : ℂ) else 0
    with hw
  have hu : ∑ i, ‖b i o‖ ^ 2 = 1 := by
    have h1 := b.sum_sq_norm_inner_right (EuclideanSpace.single o (1 : ℂ))
    simpa [EuclideanSpace.inner_single_right] using h1
  have hc1 : ∀ i, ∑ y, S y o * (starRingEnd ℂ) (b i y) =
      (hS.eigenvalues i : ℂ) * (starRingEnd ℂ) (b i o) := by
    intro i
    have h1 := congrArg (starRingEnd ℂ) (congrFun (hS.mulVec_eigenvectorBasis i) o)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, Complex.real_smul,
      Complex.conj_ofReal] at h1
    rw [hb, ← h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hS.apply y o, starRingEnd_apply (S o y)]
  have hi : ∀ i, ‖inner ℂ (b i) w‖ = |hS.eigenvalues i - t| * ‖b i o‖ := by
    intro i
    have h1 : inner ℂ (b i) w =
        ((hS.eigenvalues i - t : ℝ) : ℂ) * (starRingEnd ℂ) (b i o) := by
      rw [PiLp.inner_apply]
      simp only [hw, RCLike.inner_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hc1]
      push_cast
      ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
  have h2 := b.sum_sq_norm_inner_right w
  rw [EuclideanSpace.norm_sq_eq w] at h2
  simp only [hi, mul_pow] at h2
  obtain ⟨j, hj⟩ : ∃ j, b j o ≠ 0 := by
    by_contra! h0
    simp [h0] at hu
  have h3 : ∀ i, c ^ 2 < |hS.eigenvalues i - t| ^ 2 := fun i =>
    pow_lt_pow_left₀ (hne i) hc two_ne_zero
  have h4 : ∑ i, c ^ 2 * ‖b i o‖ ^ 2 < ∑ i, |hS.eigenvalues i - t| ^ 2 * ‖b i o‖ ^ 2 :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (h3 i).le (sq_nonneg _))
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_right (h3 j) (pow_pos (norm_pos_iff.2 hj) 2)⟩
  rw [← Finset.mul_sum, hu, mul_one, h2] at h4
  exact absurd h (not_le.2 h4)

/-- The crossing of §7 [ext:6]: on the event the Schur complement of `v - H` on the nine sites, at
the field without its mean, has an eigenvalue whose distance to `v / 9` is at most `2 + λ`, for
every exterior. -/
theorem nine_root {sg lam E : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) {l : ℕ} [NeZero l]
    (hl : 5 ≤ l) {V : Site l → ℝ} (hV : NineEvent lam (sg * E) V) :
    ∃ i, |windowRoot sg lam 1 E (tball 0 1) (fun _ => 1) V i - sg * E / 9| ≤ 2 + lam := by
  have h3 : 3 ≤ l := le_trans (by norm_num) hl
  have ho : (0 : Site l) ∈ tball (0 : Site l) 1 := by simp [lower_mem]
  set W := withProf (tball (0 : Site l) 1) (fun _ => 1) 0 V with hW
  set K := torusK sg lam 1 (sg * E) W with hK
  set o : tball (0 : Site l) 1 := ⟨0, ho⟩ with hodef
  refine lower_eig_near _ o (by positivity) ?_
  -- The column of the Schur complement at the centre is the column of `K`.
  have hKout : ∀ y ∉ tball (0 : Site l) 1, K y 0 = 0 := by
    intro y hy
    obtain ⟨h1, h2⟩ := lower_hop_out hy
    simp [hK, torusK, torusH, h1, h2]
  have hcol : ∀ y : tball (0 : Site l) 1,
      schurW K (tball 0 1) (fun _ => 1) y o = K y 0 := by
    intro y
    have h1 : schurOn K (tball 0 1) y o = K y 0 := by
      simp only [schurOn, Matrix.sub_apply, Matrix.mul_apply, compress, Matrix.submatrix_apply]
      rw [sub_eq_self]
      exact Finset.sum_eq_zero fun x _ => by
        rw [hodef, hKout x (Finset.mem_compl.1 x.property), mul_zero]
    rw [schurW, Matrix.of_apply, h1, Real.sqrt_one, mul_one, inv_one, Complex.ofReal_one, one_mul]
  -- The entry at the centre is at most `λ`, and each neighbour contributes at most one.
  have hcentre : |W 0 - sg * E / lam * (1 - 1 / 9)| ≤ 1 := by
    have h1 := (Finset.single_le_sum (f := fun x => (W x -
      sg * E / lam * ((if x = 0 then 1 else 0) - 1 / 9)) ^ 2) (fun _ _ => sq_nonneg _) ho).trans hV
    rw [ite_eq_left rfl] at h1
    exact (sq_le_one_iff_abs_le_one _).1 h1
  have hdiag : K 0 0 - ((sg * E / 9 : ℝ) : ℂ) =
      ((-(lam * (W 0 - sg * E / lam * (1 - 1 / 9))) : ℝ) : ℂ) := by
    have h1 : K 0 0 = ((sg * E - lam * W 0 : ℝ) : ℂ) := by
      simp [hK, torusK, torusH, lower_hop_zero h3]
    have h2 : sg * E - lam * W 0 - sg * E / 9 =
        -(lam * (W 0 - sg * E / lam * (1 - 1 / 9))) := by
      field_simp
      ring
    rw [h1, ← Complex.ofReal_sub, h2]
  have hoff : ∀ y : Site l, y ≠ 0 → ‖K y 0‖ = ‖hopping l y 0‖ := by
    intro y hy
    have h1 : K y 0 = -((sg : ℂ) * hopping l y 0) := by
      simp [hK, torusK, torusH, hy]
    have h2 : |sg| = 1 := by rcases hsg with rfl | rfl <;> simp
    rw [h1, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, h2, one_mul]
  have hterm : ∀ y : tball (0 : Site l) 1,
      ‖schurW K (tball 0 1) (fun _ => 1) y o -
        if y = o then ((sg * E / 9 : ℝ) : ℂ) else 0‖ ^ 2 ≤
      (if (y : Site l) = 0 then lam ^ 2 else 0) + ‖hopping l 0 y‖ := by
    intro y
    have hiff : y = o ↔ (y : Site l) = 0 := Subtype.ext_iff
    rw [hcol]
    by_cases hy : (y : Site l) = 0
    · rw [ite_eq_left (hiff.2 hy), ite_eq_left hy, hy, hdiag, Complex.norm_real,
        Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hlam, mul_pow]
      refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
      refine mul_le_of_le_one_right (sq_nonneg _) ?_
      exact pow_le_one₀ (abs_nonneg _) hcentre
    · rw [ite_eq_right (mt hiff.1 hy), ite_eq_right hy, sub_zero, zero_add, hoff _ hy]
      have hh : (hopping l).IsHermitian := Anderson2D.hopping_isHermitian
      have h1 : ‖hopping l (y : Site l) 0‖ = ‖hopping l 0 y‖ := by
        rw [← hh.apply (y : Site l) 0, norm_star]
      rw [← h1, sq]
      exact mul_le_of_le_one_right (norm_nonneg _) (lower_hop_le h3 _)
  refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
  rw [Finset.sum_add_distrib,
    Finset.sum_coe_sort (tball (0 : Site l) 1) fun y => if y = 0 then lam ^ 2 else 0,
    Finset.sum_coe_sort (tball (0 : Site l) 1) fun y => ‖hopping l 0 y‖,
    Finset.sum_ite_eq', ite_eq_left ho]
  have h1 : ∑ y ∈ tball (0 : Site l) 1, ‖hopping l 0 y‖ ≤ 4 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _).trans
      (Anderson2D.simple_hopping_row_le _)
  nlinarith

/-! ### The probability of the event -/

/-- The Gaussian mass of an interval of length `2 / 3` about `a`, from the least value of the
density on it. -/
private theorem lower_interval (a : ℝ) :
    ENNReal.ofReal (2 / 3 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((|a| + 1 / 3) ^ 2 / 2))) ≤
      ProbabilityTheory.gaussianReal 0 1 (Set.Icc (a - 1 / 3) (a + 1 / 3)) := by
  set m := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((|a| + 1 / 3) ^ 2 / 2)) with hm
  have hm0 : 0 ≤ m := by positivity
  have h : ∀ x ∈ Set.Icc (a - 1 / 3) (a + 1 / 3),
      ENNReal.ofReal m ≤ ProbabilityTheory.gaussianPDF 0 1 x := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hm, ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 : |x| ≤ |a| + 1 / 3 :=
      abs_le.2 ⟨by linarith [hx.1, neg_abs_le a], by linarith [hx.2, le_abs_self a]⟩
    have h2 : x ^ 2 ≤ (|a| + 1 / 3) ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  rw [ProbabilityTheory.gaussianReal_apply 0 one_ne_zero]
  refine le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_Icc h)
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hm0, hm]
  congr 1
  ring

/-- The probability of the event of §7 [ext:6], from the Gaussian density in eight dimensions; the
square of the norm of the centre is `8 v² / (9 λ²)`. -/
theorem nine_prob : ∃ c : ℝ, 0 < c ∧ ∀ (lam v : ℝ) (l : ℕ) [NeZero l], 0 < lam → 0 ≤ v → 3 ≤ l →
    ENNReal.ofReal (c * Real.exp (-((Real.sqrt (8 / 9) * (v / lam) + 1) ^ 2 / 2))) ≤
      noiseLaw l {V | NineEvent lam v V} := by
  refine ⟨(2 / 3 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 9, by positivity,
    fun lam v l _ hlam hv hl => ?_⟩
  have hD := lower_nine_card hl
  have ho : (0 : Site l) ∈ tball (0 : Site l) 1 := by simp [lower_mem]
  set t := v / lam with ht
  have ht0 : 0 ≤ t := div_nonneg hv hlam.le
  set β : Site l → ℝ := fun x => t * ((if x = 0 then 1 else 0) - 1 / 9) with hβ
  set s : Site l → Set ℝ := fun x =>
    if x ∈ tball (0 : Site l) 1 then Set.Icc (β x - 1 / 3) (β x + 1 / 3) else Set.univ with hs
  -- The box of side `2 / 3` about the centre lies in the event.
  have hsub : Set.univ.pi s ⊆ {V | NineEvent lam v V} := by
    intro V hV
    have hbox : ∀ x ∈ tball (0 : Site l) 1, (V x - β x) ^ 2 ≤ 1 / 9 := by
      intro x hx
      have h1 := hV x (Set.mem_univ x)
      rw [hs] at h1
      simp only [ite_eq_left hx] at h1
      have h2 : |V x - β x| ≤ 1 / 3 := abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans_eq (by norm_num)
    have hβs : ∑ x ∈ tball (0 : Site l) 1, β x = 0 := by
      simp only [hβ, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        ite_eq_left ho, Finset.sum_const, hD]
      norm_num
    set m := (∑ y ∈ tball (0 : Site l) 1, V y) / 9 with hm
    have hVs : ∑ x ∈ tball (0 : Site l) 1, (V x - β x) = 9 * m := by
      rw [Finset.sum_sub_distrib, hβs, hm]
      ring
    have h1 : ∀ x ∈ tball (0 : Site l) 1,
        (withProf (tball 0 1) (fun _ => 1) 0 V x -
          v / lam * ((if x = 0 then 1 else 0) - 1 / 9)) ^ 2 =
        (V x - β x) ^ 2 - 2 * m * (V x - β x) + m ^ 2 := by
      intro x hx
      rw [lower_resid hD 0 V hx, ← hm, ← ht]
      simp only [hβ]
      ring
    change NineEvent lam v V
    unfold NineEvent
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hVs, Finset.sum_const, hD, nsmul_eq_mul]
    have h2 := Finset.sum_le_sum hbox
    rw [Finset.sum_const, hD, nsmul_eq_mul] at h2
    push_cast at h2 ⊢
    nlinarith [sq_nonneg m]
  -- The box is a product set.
  have hprod : noiseLaw l (Set.univ.pi s) = ∏ x ∈ tball (0 : Site l) 1,
      ProbabilityTheory.gaussianReal 0 1 (Set.Icc (β x - 1 / 3) (β x + 1 / 3)) := by
    rw [noiseLaw, Measure.pi_pi]
    simp only [hs, apply_ite (ProbabilityTheory.gaussianReal 0 1), measure_univ,
      Finset.prod_ite_mem, Finset.univ_inter]
  refine le_trans ?_ (measure_mono hsub)
  rw [hprod]
  refine le_trans ?_ (Finset.prod_le_prod fun x _ => lower_interval (β x))
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), Finset.prod_mul_distrib,
    Finset.prod_const, hD, ← Real.exp_sum]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (by positivity))
  rw [Finset.sum_neg_distrib, neg_le_neg_iff, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  -- The centre takes `8 / 9` of the height and each of the other eight sites `1 / 9`.
  have h0 : |β 0| = 8 / 9 * t := by
    rw [hβ]
    simp only [ite_true]
    rw [abs_of_nonneg (by nlinarith)]
    ring
  have h1 : ∀ x ∈ (tball (0 : Site l) 1).erase 0, (|β x| + 1 / 3) ^ 2 = (t / 9 + 1 / 3) ^ 2 := by
    intro x hx
    have h2 : |β x| = t / 9 := by
      rw [hβ]
      simp only [ite_eq_right (Finset.ne_of_mem_erase hx)]
      rw [abs_of_nonpos (by nlinarith)]
      ring
    rw [h2]
  rw [← Finset.add_sum_erase _ _ ho, Finset.sum_congr rfl h1, Finset.sum_const,
    Finset.card_erase_of_mem ho, hD, h0, nsmul_eq_mul]
  have hw : Real.sqrt (8 / 9) ^ 2 = 8 / 9 := Real.sq_sqrt (by norm_num)
  have hw1 : 16 / 27 ≤ Real.sqrt (8 / 9) := Real.le_sqrt_of_sq_le (by norm_num)
  norm_num only [Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_right hw1 ht0]

/-! ### The lower half of the density bound -/

/-- A mark at most the mass on `D` has mean at most the number of sites of `D` times the intensity
per site, §7 [ext:6]. -/
private theorem lower_mass {l : ℕ} [NeZero l] (hl : 0 < l) {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) {sg : ℝ} (hsg : IsEdgeSign sg) (D : Finset (Site l))
    {G : ℝ → (Site l → ℝ) → ℝ≥0∞} (hG : ∀ E V, G E V ≤ 1) :
    ∫⁻ V, torusSum M J (fun e ψ => G e V * ENNReal.ofReal (profMass (fun _ => 1) D ψ))
        (fun x => sg * V x) ∂noiseLaw l ≤
      D.card * (Space.torus l hl).total M J fun _ => 1 := by
  set F : Site l → (Site l → ℝ) → ℝ≥0∞ := fun x =>
    torusSum M J fun _ ψ => ‖ψ x‖ₑ ^ 2 * 1 with hF
  have htot : ∀ x, ∫⁻ ω, F x ω ∂noiseLaw l = (Space.torus l hl).total M J fun _ => 1 := by
    intro x
    simp only [Space.total, Space.intensity]
    exact lintegral_torusSum_site hM hJ (g := fun _ _ => 1) measurable_const
      (fun _ _ _ _ => Eq.refl (1 : ℝ≥0∞)) (fun _ _ _ => Eq.refl (1 : ℝ≥0∞)) x
  have hFm : ∀ x, AEMeasurable (F x) (noiseLaw l) := by
    intro x
    refine aemeasurable_torusSum hM hJ ?_ fun e ψ c hc => ?_
    · exact (((measurable_pi_apply x).comp measurable_snd).eNorm.pow_const 2).mul_const 1
    · have h1 : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
      rw [Pi.smul_apply, smul_eq_mul, eNorm_mul, h1, one_mul]
  have hs := noiseLaw_sign (l := l) hsg
  have hFs : ∀ x, AEMeasurable (fun V => F x fun y => sg * V y) (noiseLaw l) := fun x =>
    (hFm x).comp_quasiMeasurePreserving hs.quasiMeasurePreserving
  have hinv : ∀ x, ∫⁻ V, F x (fun y => sg * V y) ∂noiseLaw l = ∫⁻ ω, F x ω ∂noiseLaw l := by
    intro x
    have h1 := lintegral_map' (μ := noiseLaw l) (f := F x) (g := fun V y => sg * V y)
      (by rw [hs.map_eq]; exact hFm x) hs.measurable.aemeasurable
    rw [hs.map_eq] at h1
    exact h1.symm
  have hle : ∀ V : Site l → ℝ,
      torusSum M J (fun e ψ => G e V * ENNReal.ofReal (profMass (fun _ => 1) D ψ))
        (fun x => sg * V x) ≤ ∑ x ∈ D, F x fun y => sg * V y := by
    intro V
    simp only [hF, torusSum]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_le_tsum fun e => iSup₂_le fun ψ h => ?_
    have h1 : ENNReal.ofReal (profMass (fun _ => 1) D ψ) = ∑ x ∈ D, ‖ψ x‖ₑ ^ 2 * 1 := by
      rw [profMass, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [one_mul, mul_one, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine (mul_le_of_le_one_left (zero_le) (hG e V)).trans (h1.trans_le ?_)
    exact Finset.sum_le_sum fun x _ =>
      le_iSup₂ (f := fun (φ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M (fun y => sg * V y) e φ) =>
        ‖φ x‖ₑ ^ 2 * 1) ψ h
  refine (lintegral_mono hle).trans (le_of_eq ?_)
  rw [lintegral_finsetSum' _ fun x _ => hFs x,
    Finset.sum_congr rfl fun x _ => (hinv x).trans (htot x), Finset.sum_const, nsmul_eq_mul]

/-- The lower half of (7.1) [high:den] on tori, for Borel sets of energies without an upper
bound. -/
theorem high_lower : ∃ C : ℝ, 0 < C ∧ ∀ sg lam : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ 1 →
    ∀ J : Set ℝ, MeasurableSet J → (∀ E ∈ J, 25 ≤ sg * E) → ∀ (l : ℕ) (hl : 0 < l), 5 ≤ l →
      ∫⁻ E in J, ENNReal.ofReal
          ((C * lam)⁻¹ * Real.exp (-((E ^ 2 / 2 + C * (sg * E + 1)) / lam ^ 2))) ≤
        (Space.torus l hl).total (invDisorder lam) J fun _ => 1 := by
  obtain ⟨c, hc, hprob⟩ := nine_prob
  set k := c * (Real.sqrt (2 * Real.pi))⁻¹ / 3 with hk
  have hk0 : 0 < k := by positivity
  refine ⟨41 + k⁻¹, by positivity, fun sg lam hsg hlam hlam1 J hJ hE l hl hl5 => ?_⟩
  have : NeZero l := ⟨hl.ne'⟩
  have h3 : 3 ≤ l := le_trans (by norm_num) hl5
  have hD := lower_nine_card h3
  have hDne : (tball (0 : Site l) 1).Nonempty := Finset.card_pos.1 (by omega)
  have hM : 0 < invDisorder lam := by
    unfold invDisorder
    positivity
  -- The weight is the indicator of the event at the energy of integration.
  set S : Set (ℝ × (Site l → ℝ)) := {p | NineEvent lam (sg * p.1) p.2} with hS
  set G : ℝ → (Site l → ℝ) → ℝ≥0∞ := fun E V => S.indicator 1 (E, V) with hG
  set r : ℝ → ℝ := fun E => sg * E / (3 * lam) + 3 * (2 + lam) / lam with hr
  have hSm : MeasurableSet S := lower_meas sg lam
  have hN : profNorm (tball (0 : Site l) 1) (fun _ => 1) = 3 := by
    rw [profNorm, Real.sqrt_eq_iff_mul_self_eq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by norm_num)]
    simp only [one_pow, Finset.sum_const, hD]
    norm_num
  have h1 := window_root_ge (l := l) (κ := 1) hsg hlam one_pos hDne (a := fun _ => 1)
    (fun _ _ => one_pos) hJ (G := G) (measurable_one.indicator hSm)
    (fun E z V => by
      classical
      have h : ((E, withProf (tball 0 1) (fun _ => 1) z V) ∈ S) = ((E, V) ∈ S) :=
        propext (lower_shift h3 lam (sg * E) z V)
      simp only [hG, Set.indicator_apply, h, Pi.one_apply])
    (r := r) (by fun_prop) fun E hEJ => ae_of_all _ fun V hGV => by
      have hV : NineEvent lam (sg * E) V := by
        by_contra h
        exact hGV (Set.indicator_of_notMem (show (E, V) ∉ S from h) _)
      obtain ⟨i, hi⟩ := nine_root hsg hlam hl5 hV
      refine ⟨i, ?_⟩
      have h25 := hE E hEJ
      have h2 : 1 * lam / profNorm (tball (0 : Site l) 1) (fun _ => 1) * r E =
          sg * E / 9 + (2 + lam) := by
        rw [hN, hr]
        field_simp
        ring
      rw [h2]
      have h4 := abs_le.1 hi
      exact abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have h2 := h1.trans (lower_mass hl hM hJ hsg (tball 0 1) (G := G) fun E V =>
    Set.indicator_le_self' (fun _ _ => zero_le) (E, V))
  rw [hN, hD] at h2
  -- Compare the integrands, then divide by the nine sites.
  have h9 : ((9 : ℕ) : ℝ≥0∞) ≠ 0 := by norm_num
  refine (ENNReal.mul_le_mul_iff_right h9 (ENNReal.natCast_ne_top 9)).1 (le_trans ?_ h2)
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top 9),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hJ fun E hEJ => ?_
  have h25 := hE E hEJ
  set v := sg * E with hv
  have hv0 : 0 ≤ v := by linarith
  have hE2 : E ^ 2 = v ^ 2 := by
    rcases hsg with h | h <;> rw [hv, h] <;> ring
  have hP : ∫⁻ V, G E V ∂noiseLaw l = noiseLaw l {V | NineEvent lam v V} :=
    lintegral_indicator_one (hSm.preimage measurable_prodMk_left)
  rw [hP]
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right
    (hprob lam v l hlam hv0 h3) _) _)
  rw [ProbabilityTheory.gaussianPDF, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, Nat.cast_ofNat]
  set A := -((E ^ 2 / 2 + (41 + k⁻¹) * (v + 1)) / lam ^ 2) with hA
  set B := -(r E) ^ 2 / 2 + -((Real.sqrt (8 / 9) * (v / lam) + 1) ^ 2 / 2) with hB
  -- The exponent of the pin is below that of the density times the probability.
  have hAB : A ≤ B := by
    have hr' : r E = (v / 3 + 6 + 3 * lam) / lam := by
      simp only [hr, ← hv]
      field_simp
      ring
    have hw' : Real.sqrt (8 / 9) * (v / lam) + 1 = (Real.sqrt (8 / 9) * v + lam) / lam := by
      field_simp
    have hB' : B = -(((v / 3 + 6 + 3 * lam) ^ 2 + (Real.sqrt (8 / 9) * v + lam) ^ 2) / 2 /
        lam ^ 2) := by
      rw [hB, hr', hw']
      field_simp
      ring
    rw [hA, hB', neg_le_neg_iff, hE2]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hw : Real.sqrt (8 / 9) ^ 2 = 8 / 9 := Real.sq_sqrt (by norm_num)
    have hw0 : 0 ≤ Real.sqrt (8 / 9) := Real.sqrt_nonneg _
    have hw1 : Real.sqrt (8 / 9) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
    have h4 : (v / 3 + 6 + 3 * lam) ^ 2 ≤ (v / 3 + 9) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h5 : (Real.sqrt (8 / 9) * v + lam) ^ 2 ≤ (Real.sqrt (8 / 9) * v + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h6 : Real.sqrt (8 / 9) * v ≤ v := mul_le_of_le_one_left hv0 hw1
    have h7 : 0 ≤ k⁻¹ * (v + 1) := by positivity
    nlinarith
  have hCk : (41 + k⁻¹)⁻¹ ≤ k :=
    inv_le_of_inv_le₀ hk0 (by linarith)
  calc 9 * (((41 + k⁻¹) * lam)⁻¹ * Real.exp A)
      = 9 / lam * ((41 + k⁻¹)⁻¹ * Real.exp A) := by
        rw [mul_inv]
        ring
    _ ≤ 9 / lam * (k * Real.exp B) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hCk (Real.exp_le_exp.2 hAB) (Real.exp_pos _).le hk0.le
    _ = 3 / lam * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r E) ^ 2 / 2) *
          (c * Real.exp (-((Real.sqrt (8 / 9) * (v / lam) + 1) ^ 2 / 2)))) := by
        rw [hB, Real.exp_add, hk]
        ring

end AndersonEdge
