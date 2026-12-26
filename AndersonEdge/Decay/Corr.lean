module

public import AndersonEdge.Cuts.BlockDecay
public import AndersonEdge.Decay.Local

/-!
# Block spectral measures on a torus

(4.2) [fmm:corr] on tori, from (4.13) [fmm:local] at short distance and from the fractional moments
of the resolvent at long distance. The intermediate bound gives also (10.3) [disp:two-cuts:3].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The best moment of order `p` of a block between a ball of radius `10L` near `x` and the ball of
radius `10L` about `y`, end of §4.5 [ext:3.5] on tori. -/
def corrMoment {l : ℕ} [NeZero l] (sg lam κ E : ℝ) (L : ℕ) (p : ℝ) (x y : Site l) : ℝ≥0∞ :=
  ⨆ z ∈ tball x (5 * L), ∫⁻ V, ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball z (10 * L))
    (tball y (10 * L)) ^ p) ∂noiseLaw l

/-! ### The torus distance and the cover of a ball -/

section Distance

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the representative of least absolute value. -/
private theorem decayCorr_cyclic_eq (a b : ZMod l) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The triangle inequality for the cyclic distance. -/
private theorem decayCorr_cyclic_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [decayCorr_cyclic_eq, decayCorr_cyclic_eq, decayCorr_cyclic_eq]
  have h := ZMod.natAbs_min_of_le_div_two l (a - c).valMinAbs
    ((a - b).valMinAbs + (b - c).valMinAbs)
    (by push_cast [ZMod.coe_valMinAbs]; ring) (ZMod.natAbs_valMinAbs_le _)
  exact h.trans (Int.natAbs_add_le _ _)

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem decayCorr_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the torus distance. -/
private theorem decayCorr_dist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z :=
  max_le ((decayCorr_cyclic_triangle _ y.1 _).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((decayCorr_cyclic_triangle _ y.2 _).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

omit [NeZero l] in
/-- Coordinates that differ by the residue of `n` are at cyclic distance at most `n`. -/
private theorem decayCorr_cyclic_le {a b : ZMod l} {n : ℕ}
    (h : a - b = (n : ZMod l) ∨ b - a = (n : ZMod l)) : cyclicDist a b ≤ n := by
  rcases h with h | h
  · exact min_le_of_left_le (by rw [h, ZMod.val_natCast]; exact Nat.mod_le _ _)
  · exact min_le_of_right_le (by rw [h, ZMod.val_natCast]; exact Nat.mod_le _ _)

/-- A coordinate within `14L` of `a` is within `10L` of `a + 4L` or of `a - 4L`. -/
private theorem decayCorr_coord {L : ℕ} (a b : ZMod l) (h : cyclicDist b a ≤ 14 * L) :
    ∃ c ∈ ({a + ((4 * L : ℕ) : ZMod l), a - ((4 * L : ℕ) : ZMod l)} : Finset (ZMod l)),
      cyclicDist b c ≤ 10 * L := by
  rcases min_le_iff.1 h with h | h
  · refine ⟨a + ((4 * L : ℕ) : ZMod l), Finset.mem_insert_self _ _, ?_⟩
    rcases le_total (4 * L) (b - a).val with hk | hk
    · refine (decayCorr_cyclic_le (n := (b - a).val - 4 * L) (Or.inl ?_)).trans (by omega)
      rw [Nat.cast_sub hk, ZMod.natCast_zmod_val]
      ring
    · refine (decayCorr_cyclic_le (n := 4 * L - (b - a).val) (Or.inr ?_)).trans (by omega)
      rw [Nat.cast_sub hk, ZMod.natCast_zmod_val]
      ring
  · refine ⟨a - ((4 * L : ℕ) : ZMod l),
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
    rcases le_total (4 * L) (a - b).val with hk | hk
    · refine (decayCorr_cyclic_le (n := (a - b).val - 4 * L) (Or.inr ?_)).trans (by omega)
      rw [Nat.cast_sub hk, ZMod.natCast_zmod_val]
      ring
    · refine (decayCorr_cyclic_le (n := 4 * L - (a - b).val) (Or.inl ?_)).trans (by omega)
      rw [Nat.cast_sub hk, ZMod.natCast_zmod_val]
      ring

omit [NeZero l] in
/-- The two shifted coordinates are within `5L` of `a`. -/
private theorem decayCorr_centre {L : ℕ} (a c : ZMod l)
    (hc : c ∈ ({a + ((4 * L : ℕ) : ZMod l), a - ((4 * L : ℕ) : ZMod l)} : Finset (ZMod l))) :
    cyclicDist c a ≤ 5 * L := by
  rcases Finset.mem_insert.1 hc with rfl | hc
  · exact (decayCorr_cyclic_le (n := 4 * L) (Or.inl (by ring))).trans (by omega)
  · rw [Finset.mem_singleton.1 hc]
    exact (decayCorr_cyclic_le (n := 4 * L) (Or.inr (by ring))).trans (by omega)

/-- The ball of radius `14L` about `x` is covered by four balls of radius `10L` with centres within
`5L` of `x`, end of §4.5 [ext:3.5]. -/
private theorem decayCorr_cover (x : Site l) (L : ℕ) :
    ∃ s : Finset (Site l), s.card ≤ 4 ∧ s ⊆ tball x (5 * L) ∧
      tball x (14 * L) ⊆ s.biUnion fun c => tball c (10 * L) := by
  refine ⟨({x.1 + ((4 * L : ℕ) : ZMod l), x.1 - ((4 * L : ℕ) : ZMod l)} : Finset (ZMod l)) ×ˢ
    ({x.2 + ((4 * L : ℕ) : ZMod l), x.2 - ((4 * L : ℕ) : ZMod l)} : Finset (ZMod l)), ?_,
    fun c hc => ?_, fun z hz => ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
  · have h := Finset.mem_product.1 hc
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      max_le (decayCorr_centre _ _ h.1) (decayCorr_centre _ _ h.2)⟩
  · have h := (Finset.mem_filter.1 hz).2
    obtain ⟨c₁, hc₁, h₁⟩ := decayCorr_coord x.1 z.1 ((le_max_left _ _).trans h)
    obtain ⟨c₂, hc₂, h₂⟩ := decayCorr_coord x.2 z.2 ((le_max_right _ _).trans h)
    exact Finset.mem_biUnion.2 ⟨(c₁, c₂), Finset.mem_product.2 ⟨hc₁, hc₂⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le h₁ h₂⟩⟩

/-- Balls about two sites whose distance exceeds the sum of the radii are disjoint. -/
private theorem decayCorr_disjoint {x y : Site l} {r r' : ℕ} (h : r + r' < torusDist x y) :
    Disjoint (tball y r) (tball x r') := by
  refine Finset.disjoint_left.2 fun z hz hz' => ?_
  have h1 := (Finset.mem_filter.1 hz).2
  have h2 := (Finset.mem_filter.1 hz').2
  have h3 := decayCorr_dist_triangle x z y
  rw [decayCorr_dist_comm x z] at h3
  omega

/-- A ball of radius at least `L` on a torus of side at least `L` has at least `L²` sites. -/
private theorem decayCorr_card (x : Site l) {L r : ℕ} (hL : L ≤ l) (hr : L ≤ r) :
    L ^ 2 ≤ (tball x r).card := by
  have near : ∀ (a : ZMod l) (k : ℕ), k < L → cyclicDist (a + (k : ZMod l)) a ≤ r :=
    fun a k hk => (decayCorr_cyclic_le (n := k) (Or.inl (by ring))).trans (by omega)
  have cast : ∀ a b : ℕ, a < L → b < L → (a : ZMod l) = (b : ZMod l) → a = b := by
    intro a b ha hb hab
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have h : (Finset.range L ×ˢ Finset.range L).card ≤ (tball x r).card := by
    refine Finset.card_le_card_of_injOn (fun q => ((x.1 + (q.1 : ZMod l),
      x.2 + (q.2 : ZMod l)) : Site l)) (fun q hq => ?_) fun q hq q' hq' h => ?_
    · have h := Finset.mem_product.1 hq
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le (near _ _ (Finset.mem_range.1 h.1))
        (near _ _ (Finset.mem_range.1 h.2))⟩
    · have h1 := Finset.mem_product.1 hq
      have h2 := Finset.mem_product.1 hq'
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext
        (cast _ _ (Finset.mem_range.1 h1.1) (Finset.mem_range.1 h2.1) h.1)
        (cast _ _ (Finset.mem_range.1 h1.2) (Finset.mem_range.1 h2.2) h.2)
  rwa [Finset.card_product, Finset.card_range, ← sq] at h

/-- The norm on a ball of a torus is the norm on the finite set of its sites. -/
private theorem decayCorr_block_eq (ψ : Site l → ℂ) (x : Site l) (R : ℕ) :
    torusBlock ψ x R = vecOn ψ (tball x R) := by
  rw [torusBlock, vecOn, tball, Finset.sum_filter]

/-- The sum over the states is subadditive in the weight. -/
private theorem decayCorr_sum_le {M : ℝ} {J : Set ℝ} {g g₁ g₂ : ℝ → (Site l → ℂ) → ℝ≥0∞}
    (h : ∀ e ψ, g e ψ ≤ g₁ e ψ + g₂ e ψ) (ω : Site l → ℝ) :
    torusSum M J g ω ≤ torusSum M J g₁ ω + torusSum M J g₂ ω := by
  unfold torusSum
  rw [← tsum_add]
  refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => (h e ψ).trans ?_
  exact add_le_add (le_iSup₂ (f := fun ψ (_ : e ∈ J ∧ TorusState M ω e ψ) => g₁ e ψ) ψ hψ)
    (le_iSup₂ (f := fun ψ (_ : e ∈ J ∧ TorusState M ω e ψ) => g₂ e ψ) ψ hψ)

end Distance

/-! ### Hilbert–Schmidt norms of blocks -/

/-- A block of a self-adjoint matrix has the norm of the block with the two sets exchanged. -/
private theorem decayCorr_hs_swap {n : Type*} {G : Matrix n n ℂ} (hG : G.IsHermitian)
    (X Y : Finset n) : hsOn G X Y = hsOn G Y X := by
  unfold hsOn
  rw [Finset.sum_comm]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_)
  rw [← hG.apply x y, norm_star]

/-- A sum over a union of finite sets is at most the sum of the sums. -/
private theorem decayCorr_sum_biUnion {ι n : Type*} [DecidableEq n] (s : Finset ι)
    (B : ι → Finset n) (g : n → ℝ≥0∞) :
    ∑ x ∈ s.biUnion B, g x ≤ ∑ i ∈ s, ∑ x ∈ B i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (le_self_add.trans_eq Finset.sum_union_inter).trans (add_le_add le_rfl ih)

/-- The powers of order `p ≤ 2` of the norms of the blocks are subadditive under a cover of the
rows, end of §4.5 [ext:3.5]. -/
private theorem decayCorr_hs_cover {n ι : Type*} [DecidableEq n] (G : Matrix n n ℂ)
    {D Y : Finset n} {s : Finset ι} {B : ι → Finset n} (hD : D ⊆ s.biUnion B) {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 2) :
    ENNReal.ofReal (hsOn G D Y ^ p) ≤ ∑ i ∈ s, ENNReal.ofReal (hsOn G (B i) Y ^ p) := by
  set f : n → ℝ := fun x => ∑ y ∈ Y, ‖G x y‖ ^ 2 with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : ∀ X : Finset n, ENNReal.ofReal (hsOn G X Y ^ p) =
      (∑ x ∈ X, ENNReal.ofReal (f x)) ^ (p / 2) := by
    intro X
    have h0 : 0 ≤ ∑ x ∈ X, f x := Finset.sum_nonneg fun x _ => hf0 x
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hf0 x,
      ENNReal.ofReal_rpow_of_nonneg h0 (by positivity), hsOn, Real.sqrt_eq_rpow,
      ← Real.rpow_mul h0]
    congr 2
    ring
  rw [e D]
  refine (ENNReal.rpow_le_rpow ((Finset.sum_le_sum_of_subset hD).trans
    (decayCorr_sum_biUnion s B _)) (by positivity)).trans ?_
  exact (ENNReal.rpow_sum_le_sum_rpow s _ (by positivity) (by linarith)).trans_eq
    (Finset.sum_congr rfl fun i _ => (e (B i)).symm)

/-! ### Hölder's inequality -/

/-- The Cauchy–Schwarz inequality for lower integrals. -/
private theorem decayCorr_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ a, f a * g a ∂μ ≤
      (∫⁻ a, f a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, g a ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using this

/-- Hölder's inequality with the exponents two, four and four, end of §4.5 [ext:3.5]. -/
private theorem decayCorr_holder {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w z : α → ℝ≥0∞} (hw : AEMeasurable w μ) (hz : AEMeasurable z μ) :
    ∫⁻ a, w a * z a ∂μ ≤ (∫⁻ a, z a ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, w a ^ 4 ∂μ) ^ (1 / 4 : ℝ) *
      (∫⁻ a, z a ^ 2 ∂μ) ^ (1 / 4 : ℝ) := by
  have hr : ∀ a, (z a ^ (1 / 2 : ℝ)) ^ 2 = z a := fun a => by
    rw [← ENNReal.rpow_mul_natCast]
    norm_num
  have h1 : ∫⁻ a, w a * z a ∂μ ≤
      (∫⁻ a, z a ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, w a ^ 2 * z a ∂μ) ^ (1 / 2 : ℝ) := by
    have h := decayCorr_cs (μ := μ) (f := fun a => z a ^ (1 / 2 : ℝ))
      (g := fun a => w a * z a ^ (1 / 2 : ℝ)) (hz.pow_const _) (hw.mul (hz.pow_const _))
    simp only [mul_pow, hr] at h
    refine le_trans (le_of_eq (lintegral_congr fun a => ?_)) h
    rw [mul_left_comm, ← sq, hr]
  have h2 : ∫⁻ a, w a ^ 2 * z a ∂μ ≤
      (∫⁻ a, w a ^ 4 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, z a ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    have h := decayCorr_cs (μ := μ) (f := fun a => w a ^ 2) (g := z) (hw.pow_const _) hz
    simpa only [← pow_mul] using h
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ((ENNReal.rpow_le_rpow h2 (by norm_num)).trans_eq ?_) _
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-! ### The weight and the blocks -/

section Weight

variable {l : ℕ} [NeZero l]

/-- The noise law is a probability measure. -/
private theorem decayCorr_prob (l : ℕ) [NeZero l] : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- The signs of the parameters of §4 [ext:3]. -/
private theorem decayCorr_scale {lam s κ : ℝ} (hS : IsScale lam s κ) :
    0 < κ ∧ 1 ≤ scaleLen lam s := by
  have hs0 : 0 < s := by linarith [hS.one_le]
  have hh : 0 < lam * Real.sqrt s := mul_pos hS.lam_pos (Real.sqrt_pos.2 hs0)
  refine ⟨?_, Nat.one_le_ceil_iff.2 (by positivity)⟩
  by_contra hc
  linarith [hS.le_kappa, mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc)
    (sq_nonneg (lam * Real.sqrt s))]

/-- The entries of `K` are measurable in the potential. -/
private theorem decayCorr_entry (sg lam κ E : ℝ) (x y : Site l) :
    Measurable fun V : Site l → ℝ => torusK sg lam κ E V x y := by
  by_cases h : x = y
  · subst h
    simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_eq]
    fun_prop
  · simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- The norm of a block of the resolvent is measurable in the potential. -/
private theorem decayCorr_hs_measurable (sg lam κ E : ℝ) (X Y : Finset (Site l)) :
    Measurable fun V : Site l → ℝ => hsOn (torusK sg lam κ E V)⁻¹ X Y :=
  (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    (matrix_inv_measurable (fun x y => decayCorr_entry sg lam κ E x y) x y).norm.pow_const
      2).sqrt

/-- The weight with the mean removed is measurable in the potential. -/
private theorem decayCorr_weight_measurable (sg lam κ E : ℝ) (D : Finset (Site l)) :
    Measurable fun V : Site l → ℝ => barWeight sg lam κ E D V := by
  refine (opWeight_continuous (fun V : Site l → ℝ => compress_isHermitian
    (torusK_isHermitian sg lam κ E (centreOn D V)) D) ?_).measurable
  refine continuous_matrix fun x y => ?_
  simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.add_apply]
  by_cases h : (x : Site l) = y
  · rw [h]
    simp only [Matrix.diagonal_apply_eq, centreOn]
    fun_prop
  · simp only [Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- The weight is at least one. -/
private theorem decayCorr_one_le (sg lam κ E : ℝ) (D : Finset (Site l)) (V : Site l → ℝ) :
    1 ≤ barWeight sg lam κ E D V := (opWeight_spec _).1

/-- The shift caused by the mean is measurable in the potential. -/
private theorem decayCorr_shift_measurable (lam κ : ℝ) (D : Finset (Site l)) :
    Measurable fun V : Site l → ℝ => 1 + |meanShift lam κ D V| := by
  unfold meanShift
  fun_prop

/-- The shift `t` caused by the mean over a set of at least `L²` sites has a bounded first
moment, §4.2 [ext:3.2]. -/
private theorem decayCorr_shift_moment : ∃ K : ℝ, 1 ≤ K ∧ ∀ lam s κ : ℝ, IsScale lam s κ →
    ∀ (l : ℕ) [NeZero l] (D : Finset (Site l)), scaleLen lam s ^ 2 ≤ D.card →
      ∫⁻ V, ENNReal.ofReal (1 + |meanShift lam κ D V|) ∂noiseLaw l ≤ ENNReal.ofReal K := by
  set m : ℝ≥0∞ := ∫⁻ g, ‖g‖ₑ ∂ProbabilityTheory.gaussianReal 0 1 with hm
  have hm' : m ≠ ∞ :=
    ((ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable
      (by norm_num)).hasFiniteIntegral.ne
  refine ⟨1 + 2 * m.toReal, by linarith [ENNReal.toReal_nonneg (a := m)], ?_⟩
  intro lam s κ hS l _ D hD
  have := decayCorr_prob l
  obtain ⟨hκ0, hL1⟩ := decayCorr_scale hS
  have hl := hS.lam_pos
  have hr1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hS.one_le
  have hh : 0 < lam * Real.sqrt s := mul_pos hl (by linarith)
  have hL : (scaleLen lam s : ℝ) < 1 / (lam * Real.sqrt s) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hLh : lam * scaleLen lam s ≤ 2 := by
    have h1 : lam ≤ lam * Real.sqrt s := le_mul_of_one_le_right hl.le hr1
    have h2 := mul_le_mul_of_nonneg_left hL.le hh.le
    rw [mul_add, mul_one_div_cancel hh.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (scaleLen lam s))
    linarith [hS.h_le]
  have hDc : (0 : ℝ) < D.card := by
    exact_mod_cast (pow_pos (by omega : 0 < scaleLen lam s) 2).trans_le hD
  have hNL : (scaleLen lam s : ℝ) ≤ Real.sqrt D.card :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hD)
  have hσ : κ * lam / Real.sqrt D.card ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hDc)]
    calc κ * lam ≤ (scaleLen lam s : ℝ) ^ 2 * lam := by
          exact mul_le_mul_of_nonneg_right hS.kappa_le hl.le
      _ = scaleLen lam s * (lam * scaleLen lam s) := by ring
      _ ≤ Real.sqrt D.card * 2 := by gcongr
      _ = _ := mul_comm _ _
  have hshift : ∀ (g : ℝ) (V : Site l → ℝ),
      |meanShift lam κ D (withMean D g V)| = κ * lam / Real.sqrt D.card * |g| := by
    intro g V
    have h1 : ∑ y ∈ D, withMean D g V y = D.card * (g / Real.sqrt D.card) := by
      rw [Finset.sum_congr rfl fun y hy => show withMean D g V y =
        V y - (∑ y ∈ D, V y) / D.card + g / Real.sqrt D.card by simp [withMean, hy, centreOn]]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel₀ _ hDc.ne', sub_self, zero_add]
    rw [meanShift, h1, mul_div_cancel_left₀ _ hDc.ne', abs_neg,
      show κ * lam * (g / Real.sqrt D.card) = κ * lam / Real.sqrt D.card * g by ring,
      abs_mul, abs_of_nonneg (by positivity)]
  have hpt : ∀ (g : ℝ) (V : Site l → ℝ),
      ENNReal.ofReal (1 + |meanShift lam κ D (withMean D g V)|) ≤ 1 + 2 * ‖g‖ₑ := by
    intro g V
    rw [hshift, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs]
    refine add_le_add le_rfl (mul_le_mul_left ?_ _)
    exact (ENNReal.ofReal_le_ofReal hσ).trans_eq (ENNReal.ofReal_ofNat 2)
  have hF : Measurable fun V : Site l → ℝ => ENNReal.ofReal (1 + |meanShift lam κ D V|) :=
    (decayCorr_shift_measurable lam κ D).ennreal_ofReal
  rw [noise_split_mean D hF]
  calc _ ≤ ∫⁻ _ : Site l → ℝ, ∫⁻ g, (1 + 2 * ‖g‖ₑ) ∂ProbabilityTheory.gaussianReal 0 1
          ∂noiseLaw l := lintegral_mono fun V => lintegral_mono fun g => hpt g V
    _ = 1 + 2 * m := by
        rw [lintegral_const, measure_univ, mul_one, lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ (by simp)]
    _ = _ := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hm', ENNReal.ofReal_ofNat]

/-- The factor `W̄^{1-p/2} (1+|t|)^p` of (4.14) [fmm:root] has a fourth moment of order
`T^{4-2p}`, end of §4.5 [ext:3.5]. -/
private theorem decayCorr_weight_moment : ∃ A : ℝ, 1 ≤ A ∧ ∀ sg lam s κ E T p : ℝ,
    IsEdgeSign sg → IsScale lam s κ → 1 ≤ T →
    shiftedEdge lam ≤ E + (T - 1) * (lam * Real.sqrt s) ^ 2 → 0 < p → p ≤ 1 / 16 →
    ∀ (l : ℕ) [NeZero l], 500 * scaleLen lam s ≤ l → ∀ x : Site l,
      ∫⁻ V, ENNReal.ofReal (barWeight sg lam κ E (tball x (14 * scaleLen lam s)) V ^ (1 - p / 2) *
          (1 + |meanShift lam κ (tball x (14 * scaleLen lam s)) V|) ^ p) ^ 4 ∂noiseLaw l ≤
        ENNReal.ofReal (A * T ^ (4 - 2 * p)) := by
  obtain ⟨Cw, hCw⟩ := dirWeight_centred_moment
  obtain ⟨K, hK, hshift⟩ := decayCorr_shift_moment
  set M : ℝ := max 1 (Cw 8) * 196 ^ 8 with hM
  have hM1 : 1 ≤ M :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (by norm_num))
  refine ⟨M * K, one_le_mul_of_one_le_of_one_le hM1 hK, ?_⟩
  intro sg lam s κ E T p hsg hS hT hE hp hp' l _ hl x
  have := decayCorr_prob l
  obtain ⟨-, hL1⟩ := decayCorr_scale hS
  have hT0 : 0 < T := by linarith
  set L := scaleLen lam s with hLdef
  set D := tball x (14 * L) with hD
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hN : L ^ 2 ≤ D.card := decayCorr_card x (by omega) (by omega)
  have hmom := hCw sg lam s κ E T hsg hS hT hE l (by omega) x (14 * L) (by omega) D subset_rfl D
    hN 8
  rw [← hLdef, show ((14 * L : ℕ) : ℝ) / L = 14 by push_cast; field_simp] at hmom
  have h8 : ∫⁻ V, ENNReal.ofReal (barWeight sg lam κ E D V ^ 8) ∂noiseLaw l ≤
      ENNReal.ofReal (M * T ^ 8) := by
    refine hmom.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, hM, show ((14 : ℝ) ^ 2) = 196 by norm_num, ← mul_assoc]
    gcongr
    exact le_max_right _ _
  have hW1 : ∀ V, 1 ≤ barWeight sg lam κ E D V := fun V => decayCorr_one_le _ _ _ _ _ _
  have hWm : Measurable fun V => barWeight sg lam κ E D V := decayCorr_weight_measurable _ _ _ _ _
  have hBm : Measurable fun V : Site l → ℝ => 1 + |meanShift lam κ D V| :=
    decayCorr_shift_measurable _ _ _
  set f : (Site l → ℝ) → ℝ≥0∞ :=
    fun V => ENNReal.ofReal (barWeight sg lam κ E D V ^ (4 - 2 * p)) with hf
  set g : (Site l → ℝ) → ℝ≥0∞ :=
    fun V => ENNReal.ofReal ((1 + |meanShift lam κ D V|) ^ (4 * p)) with hg
  have hfm : Measurable f := (hWm.pow_const _).ennreal_ofReal
  have hgm : Measurable g := (hBm.pow_const _).ennreal_ofReal
  have e : ∀ V, ENNReal.ofReal (barWeight sg lam κ E D V ^ (1 - p / 2) *
      (1 + |meanShift lam κ D V|) ^ p) ^ 4 = f V * g V := by
    intro V
    have h0 : 0 ≤ barWeight sg lam κ E D V := zero_le_one.trans (hW1 V)
    have h1 : 0 ≤ 1 + |meanShift lam κ D V| := by positivity
    rw [hf, hg]
    simp only []
    rw [← ENNReal.ofReal_pow (mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg h1 _)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h0 _), mul_pow, ← Real.rpow_mul_natCast h0,
      ← Real.rpow_mul_natCast h1]
    congr 3 <;> push_cast <;> ring
  have hf2 : ∫⁻ V, f V ^ 2 ∂noiseLaw l ≤ ENNReal.ofReal (M * T ^ (8 - 4 * p)) := by
    have e2 : ∀ V, f V ^ 2 =
        ENNReal.ofReal (barWeight sg lam κ E D V ^ 8) ^ (1 - p / 2) * 1 ^ (p / 2) := by
      intro V
      have h0 : 0 ≤ barWeight sg lam κ E D V := zero_le_one.trans (hW1 V)
      rw [ENNReal.one_rpow, mul_one, hf]
      simp only []
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg h0 _), ← Real.rpow_mul_natCast h0,
        ENNReal.ofReal_rpow_of_nonneg (pow_nonneg h0 _) (by linarith), ← Real.rpow_natCast_mul h0]
      congr 2
      push_cast
      ring
    simp only [e2]
    refine (ENNReal.lintegral_mul_norm_pow_le (hWm.pow_const 8).ennreal_ofReal.aemeasurable
      aemeasurable_const (by linarith) (by positivity) (by ring)).trans ?_
    rw [lintegral_const, measure_univ, mul_one, ENNReal.one_rpow, mul_one]
    refine (ENNReal.rpow_le_rpow h8 (by linarith)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hT0.le]
    refine mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)).trans_eq
      (Real.rpow_one M)) (le_of_eq ?_) (by positivity) (by positivity)
    congr 1
    push_cast
    ring
  have hg2 : ∫⁻ V, g V ^ 2 ∂noiseLaw l ≤ ENNReal.ofReal K := by
    refine (lintegral_mono fun V => ?_).trans (hshift lam s κ hS l D hN)
    have h1 : (1 : ℝ) ≤ 1 + |meanShift lam κ D V| := le_add_of_nonneg_right (abs_nonneg _)
    have h0 : 0 ≤ 1 + |meanShift lam κ D V| := zero_le_one.trans h1
    rw [hg]
    simp only []
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg h0 _), ← Real.rpow_mul_natCast h0]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)).trans_eq (Real.rpow_one _)
  have hr : ∀ {a t e : ℝ}, 1 ≤ a → 0 ≤ t →
      ENNReal.ofReal (a * t ^ e) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (a * t ^ (e / 2)) := by
    intro a t e ha ht
    have ha0 : 0 ≤ a := zero_le_one.trans ha
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ha0 (Real.rpow_nonneg ht _)) (by norm_num),
      Real.mul_rpow ha0 (Real.rpow_nonneg ht _), ← Real.rpow_mul ht, mul_one_div]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht _))
    exact (Real.rpow_le_rpow_of_exponent_le ha (by norm_num)).trans_eq (Real.rpow_one a)
  simp only [e]
  refine (decayCorr_cs hfm.aemeasurable hgm.aemeasurable).trans ?_
  have h3 : (∫⁻ V, f V ^ 2 ∂noiseLaw l) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (M * T ^ (4 - 2 * p)) := by
    refine (ENNReal.rpow_le_rpow hf2 (by norm_num)).trans ((hr hM1 hT0.le).trans_eq ?_)
    rw [show (8 - 4 * p) / 2 = 4 - 2 * p by ring]
  have h4 : (∫⁻ V, g V ^ 2 ∂noiseLaw l) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal K := by
    refine (ENNReal.rpow_le_rpow hg2 (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal
      ((Real.rpow_le_rpow_of_exponent_le hK (by norm_num)).trans_eq (Real.rpow_one K))
  refine (mul_le_mul' h3 h4).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- One orientation of the end of §4.5 [ext:3.5]: the average of the right side of (4.14)
[fmm:root] for the block with rows about `y` and columns about `x` is at most `s^{1/8} T` times the
square root of the best moment. -/
private theorem decayCorr_root_bound {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ sg lam s κ E T : ℝ, IsEdgeSign sg → IsScale lam s κ → 1 ≤ T →
      shiftedEdge lam ≤ E + (T - 1) * (lam * Real.sqrt s) ^ 2 → ∀ (l : ℕ) [NeZero l],
      500 * scaleLen lam s ≤ l → ∀ x y : Site l,
        ∫⁻ V, ENNReal.ofReal
          (barWeight sg lam κ E (tball x (14 * scaleLen lam s)) V ^ (1 - p / 2) *
            (1 + |meanShift lam κ (tball x (14 * scaleLen lam s)) V|) ^ p *
            hsOn (torusK sg lam κ E V)⁻¹ (tball y (10 * scaleLen lam s))
              (tball x (14 * scaleLen lam s)) ^ p) ∂noiseLaw l ≤
          ENNReal.ofReal (C * s ^ (1 / 8 : ℝ) * T) *
            corrMoment sg lam κ E (scaleLen lam s) p x y ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA, hmom⟩ := decayCorr_weight_moment
  obtain ⟨B, hB, hap⟩ := block_apriori (q := 2 * p) (by linarith) (by linarith)
  refine ⟨4 * (A * max B 1), by positivity, ?_⟩
  intro sg lam s κ E T hsg hS hT hE l _ hl x y
  have hs1 := hS.one_le
  have hs0 : 0 ≤ s := by linarith
  have hT0 : 0 < T := by linarith
  have hB1 : (1 : ℝ) ≤ max B 1 := le_max_right _ _
  set L := scaleLen lam s with hLdef
  set D := tball x (14 * L) with hD
  set Y := tball y (10 * L) with hY
  set W : (Site l → ℝ) → ℝ := fun V =>
    barWeight sg lam κ E D V ^ (1 - p / 2) * (1 + |meanShift lam κ D V|) ^ p with hW
  have hW0 : ∀ V, 0 ≤ W V := fun V => mul_nonneg
    (Real.rpow_nonneg (zero_le_one.trans (decayCorr_one_le _ _ _ _ _ _)) _)
    (Real.rpow_nonneg (by positivity) _)
  have hWm : Measurable W := ((decayCorr_weight_measurable _ _ _ _ _).pow_const _).mul
    ((decayCorr_shift_measurable _ _ _).pow_const _)
  have hR : ∀ V : Site l → ℝ, (torusK sg lam κ E V)⁻¹.IsHermitian := fun V =>
    (torusK_isHermitian sg lam κ E V).inv
  obtain ⟨c, hc4, hcB, hcov⟩ := decayCorr_cover x L
  set Z : Site l → (Site l → ℝ) → ℝ := fun z V =>
    hsOn (torusK sg lam κ E V)⁻¹ (tball z (10 * L)) Y with hZ
  have hZ0 : ∀ z V, 0 ≤ Z z V := fun z V => Real.sqrt_nonneg _
  have hZm : ∀ z, Measurable fun V => ENNReal.ofReal (Z z V ^ p) := fun z =>
    ((decayCorr_hs_measurable _ _ _ _ _ _).pow_const _).ennreal_ofReal
  have hpt : ∀ V, ENNReal.ofReal (W V * hsOn (torusK sg lam κ E V)⁻¹ Y D ^ p) ≤
      ∑ z ∈ c, ENNReal.ofReal (W V) * ENNReal.ofReal (Z z V ^ p) := by
    intro V
    rw [ENNReal.ofReal_mul (hW0 V), decayCorr_hs_swap (hR V), ← Finset.mul_sum]
    exact mul_le_mul_right (decayCorr_hs_cover _ hcov hp (by linarith)) _
  have hterm : ∀ z ∈ c,
      ∫⁻ V, ENNReal.ofReal (W V) * ENNReal.ofReal (Z z V ^ p) ∂noiseLaw l ≤
        ENNReal.ofReal (A * max B 1 * s ^ (1 / 8 : ℝ) * T) *
          corrMoment sg lam κ E L p x y ^ (1 / 2 : ℝ) := by
    intro z hz
    refine (decayCorr_holder hWm.ennreal_ofReal.aemeasurable (hZm z).aemeasurable).trans ?_
    have h1 : ∫⁻ V, ENNReal.ofReal (Z z V ^ p) ∂noiseLaw l ≤ corrMoment sg lam κ E L p x y :=
      le_iSup₂ (f := fun z (_ : z ∈ tball x (5 * L)) => ∫⁻ V, ENNReal.ofReal
        (hsOn (torusK sg lam κ E V)⁻¹ (tball z (10 * L)) (tball y (10 * L)) ^ p) ∂noiseLaw l)
        z (hcB hz)
    have h2 : ∫⁻ V, ENNReal.ofReal (W V) ^ 4 ∂noiseLaw l ≤
        ENNReal.ofReal (A * T ^ (4 - 2 * p)) :=
      hmom sg lam s κ E T p hsg hS hT hE hp hp' l hl x
    have h3 : ∫⁻ V, ENNReal.ofReal (Z z V ^ p) ^ 2 ∂noiseLaw l ≤
        ENNReal.ofReal (max B 1 * Real.sqrt s * T ^ (2 * p)) := by
      have e : ∀ V, ENNReal.ofReal (Z z V ^ p) ^ 2 = ENNReal.ofReal (Z z V ^ (2 * p)) := by
        intro V
        rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (hZ0 z V) _),
          ← Real.rpow_mul_natCast (hZ0 z V)]
        congr 2
        push_cast
        ring
      simp only [e]
      refine (hap sg lam s κ E T hsg hS hT hE l hl z y).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      exact le_max_left _ _
    have h4 : (∫⁻ V, ENNReal.ofReal (W V) ^ 4 ∂noiseLaw l) ^ (1 / 4 : ℝ) ≤
        ENNReal.ofReal (A * T ^ (1 - p / 2)) := by
      refine (ENNReal.rpow_le_rpow h2 (by norm_num)).trans ?_
      have hA0 : 0 ≤ A := by linarith
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.mul_rpow hA0 (by positivity), ← Real.rpow_mul hT0.le,
        show (4 - 2 * p) * (1 / 4) = 1 - p / 2 by ring]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)).trans_eq (Real.rpow_one A)
    have h5 : (∫⁻ V, ENNReal.ofReal (Z z V ^ p) ^ 2 ∂noiseLaw l) ^ (1 / 4 : ℝ) ≤
        ENNReal.ofReal (max B 1 * s ^ (1 / 8 : ℝ) * T ^ (p / 2)) := by
      refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans ?_
      have hB0 : 0 ≤ max B 1 := by linarith
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hB0 (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hs0, ← Real.rpow_mul hT0.le,
        show (1 / 2 : ℝ) * (1 / 4) = 1 / 8 by ring, show 2 * p * (1 / 4) = p / 2 by ring]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity))
      exact (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)).trans_eq (Real.rpow_one _)
    refine (mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num)) h4) h5).trans_eq ?_
    have hA0 : 0 ≤ A := by linarith
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    congr 2
    have hTp : T ^ (1 - p / 2) * T ^ (p / 2) = T := by
      rw [← Real.rpow_add hT0, show 1 - p / 2 + p / 2 = 1 by ring, Real.rpow_one]
    calc A * T ^ (1 - p / 2) * (max B 1 * s ^ (1 / 8 : ℝ) * T ^ (p / 2))
        = A * max B 1 * s ^ (1 / 8 : ℝ) * (T ^ (1 - p / 2) * T ^ (p / 2)) := by ring
      _ = _ := by rw [hTp]
  calc _ ≤ ∫⁻ V, ∑ z ∈ c, ENNReal.ofReal (W V) * ENNReal.ofReal (Z z V ^ p) ∂noiseLaw l :=
        lintegral_mono hpt
    _ = ∑ z ∈ c, ∫⁻ V, ENNReal.ofReal (W V) * ENNReal.ofReal (Z z V ^ p) ∂noiseLaw l :=
        lintegral_finsetSum _ fun z _ => hWm.ennreal_ofReal.mul (hZm z)
    _ ≤ ∑ _z ∈ c, ENNReal.ofReal (A * max B 1 * s ^ (1 / 8 : ℝ) * T) *
          corrMoment sg lam κ E L p x y ^ (1 / 2 : ℝ) := Finset.sum_le_sum hterm
    _ ≤ 4 * (ENNReal.ofReal (A * max B 1 * s ^ (1 / 8 : ℝ) * T) *
          corrMoment sg lam κ E L p x y ^ (1 / 2 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast hc4) _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring_nf

end Weight

/-! ### The block estimate -/

/-- (4.2) [fmm:corr] without decay, for every displacement: Cauchy–Schwarz and
(4.13) [fmm:local] at both ends. -/
theorem corr_near : ∃ C : ℝ, 0 < C ∧ ∀ sg lam s T : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ 1 →
    1 ≤ s → lam * Real.sqrt s ≤ 1 → 1 ≤ T → ∀ J : Set ℝ, MeasurableSet J →
    (∀ E ∈ J, shiftedEdge lam ≤ sg * E + (T - 1) * (lam * Real.sqrt s) ^ 2) →
    ∀ (l : ℕ) [NeZero l], 500 * scaleLen lam s ≤ l → ∀ x y : Site l,
      ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => ENNReal.ofReal
          (torusBlock ψ x (10 * scaleLen lam s) * torusBlock ψ y (10 * scaleLen lam s))) V
          ∂noiseLaw l ≤
        ENNReal.ofReal (C * Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ * T) * volume J := by
  obtain ⟨C, hC, h⟩ := local_mass_le
  refine ⟨2000 * C, by positivity, ?_⟩
  intro sg lam s T hsg hl hl1 hs hh hT J hJ hE l _ hlen x y
  have hh0 : 0 < lam * Real.sqrt s := mul_pos hl (Real.sqrt_pos.2 (by linarith))
  have hL : 1 ≤ scaleLen lam s := Nat.one_le_ceil_iff.2 (by positivity)
  set L := scaleLen lam s with hLdef
  have h' := fun z : Site l => h sg lam s T hsg hl hl1 hs hh hT J hJ hE l z (10 * L) (by omega)
    (by omega)
  have h3 : (((10 * L : ℕ) : ℝ) / L) ^ 3 = 1000 := by
    have : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    push_cast
    field_simp
    ring
  simp only [← hLdef, h3] at h'
  have hM : 0 < invDisorder lam := inv_pos.2 (by positivity)
  set g : Site l → (Site l → ℝ) → ℝ≥0∞ := fun z => torusSum (invDisorder lam) J
    (fun _ ψ => ENNReal.ofReal (vecOn ψ (tball z (10 * L)) ^ 2)) with hg
  have hgm : AEMeasurable (g x) (noiseLaw l) :=
    torusSum_block_aemeasurable hM hJ (tball x (10 * L)) (tball x (10 * L))
      (g := fun q => ENNReal.ofReal (q.1 ^ 2)) (by fun_prop)
  calc _ ≤ ∫⁻ V, (g x V + g y V) ∂noiseLaw l := by
        refine lintegral_mono fun V => decayCorr_sum_le (fun e ψ => ?_) V
        rw [decayCorr_block_eq, decayCorr_block_eq, ← ENNReal.ofReal_add (sq_nonneg _)
          (sq_nonneg _)]
        have ha : 0 ≤ vecOn ψ (tball x (10 * L)) := Real.sqrt_nonneg _
        have hb : 0 ≤ vecOn ψ (tball y (10 * L)) := Real.sqrt_nonneg _
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_nonneg (vecOn ψ (tball x (10 * L)) - vecOn ψ (tball y (10 * L))),
          mul_nonneg ha hb]
    _ = ∫⁻ V, g x V ∂noiseLaw l + ∫⁻ V, g y V ∂noiseLaw l := lintegral_add_left' hgm _
    _ ≤ ENNReal.ofReal (C * Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ * 1000 * T) * volume J +
          ENNReal.ofReal (C * Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ * 1000 * T) * volume J :=
        add_le_add (h' x) (h' y)
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring

/-- The spectral sum beyond distance `32L` through the square root of the fractional moments of the
resolvent, §4.5 [ext:3.5] and §10.4 [ss:two-cuts:4]. -/
theorem corr_of_block {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 16) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam s κ T : ℝ, IsEdgeSign sg → IsScale lam s κ → 1 ≤ T → ∀ J : Set ℝ, MeasurableSet J →
    (∀ E ∈ J, shiftedEdge lam ≤ sg * E + (T - 1) * (lam * Real.sqrt s) ^ 2) →
    ∀ (l : ℕ) [NeZero l], 500 * scaleLen lam s ≤ l → ∀ x y : Site l,
      32 * scaleLen lam s < torusDist x y →
        ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => ENNReal.ofReal
            (torusBlock ψ x (10 * scaleLen lam s) * torusBlock ψ y (10 * scaleLen lam s))) V
            ∂noiseLaw l ≤
          ENNReal.ofReal (C * s * κ * T) * ∫⁻ E in J,
            (corrMoment sg lam κ (sg * E) (scaleLen lam s) p x y ^ (1 / 2 : ℝ) +
              corrMoment sg lam κ (sg * E) (scaleLen lam s) p y x ^ (1 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hroot⟩ := root_density_le (p := p) hp (by linarith)
  obtain ⟨C₂, hC₂, hbound⟩ := decayCorr_root_bound hp hp'
  refine ⟨C₁ * C₂, by positivity, ?_⟩
  intro sg lam s κ T hsg hS hT J hJ hE l _ hl x y hxy
  obtain ⟨hκ0, hL⟩ := decayCorr_scale hS
  have hs1 := hS.one_le
  have hs0 : 0 < s := by linarith
  have hT0 : 0 < T := by linarith
  have hlam := hS.lam_pos
  set L := scaleLen lam s with hLdef
  have h1 := hroot sg lam s κ hsg hS J hJ l (by omega) x (tball y (10 * L))
    (decayCorr_disjoint (by omega))
  have h2 := hroot sg lam s κ hsg hS J hJ l (by omega) y (tball x (10 * L))
    (decayCorr_disjoint (by rw [decayCorr_dist_comm]; omega))
  simp only [← hLdef] at h1 h2
  have hM : 0 < invDisorder lam := inv_pos.2 (by positivity)
  set g₁ : (Site l → ℝ) → ℝ≥0∞ := torusSum (invDisorder lam) J (fun _ ψ =>
    if vecOn ψ (tball y (10 * L)) ≤ vecOn ψ (tball x (10 * L)) then
      ENNReal.ofReal (vecOn ψ (tball x (10 * L)) * vecOn ψ (tball y (10 * L))) else 0) with hg₁
  set g₂ : (Site l → ℝ) → ℝ≥0∞ := torusSum (invDisorder lam) J (fun _ ψ =>
    if vecOn ψ (tball x (10 * L)) ≤ vecOn ψ (tball y (10 * L)) then
      ENNReal.ofReal (vecOn ψ (tball y (10 * L)) * vecOn ψ (tball x (10 * L))) else 0) with hg₂
  have hgm : AEMeasurable g₁ (noiseLaw l) :=
    torusSum_block_aemeasurable hM hJ (tball x (10 * L)) (tball y (10 * L))
      (g := fun q => if q.2 ≤ q.1 then ENNReal.ofReal (q.1 * q.2) else 0)
      (Measurable.ite (measurableSet_le measurable_snd measurable_fst) (by fun_prop)
        measurable_const)
  set F : Site l → Site l → ℝ → ℝ≥0∞ := fun u v E =>
    corrMoment sg lam κ (sg * E) L p u v ^ (1 / 2 : ℝ) with hF
  calc _ ≤ ∫⁻ V, (g₁ V + g₂ V) ∂noiseLaw l := by
        refine lintegral_mono fun V => decayCorr_sum_le (fun e ψ => ?_) V
        rw [decayCorr_block_eq, decayCorr_block_eq]
        rcases le_total (vecOn ψ (tball y (10 * L))) (vecOn ψ (tball x (10 * L))) with h | h
        · refine le_trans (le_of_eq ?_) le_self_add
          exact (ite_eq_left h).symm
        · refine le_trans (le_of_eq ?_) le_add_self
          rw [mul_comm]
          exact (ite_eq_left h).symm
    _ = ∫⁻ V, g₁ V ∂noiseLaw l + ∫⁻ V, g₂ V ∂noiseLaw l := lintegral_add_left' hgm _
    _ ≤ ENNReal.ofReal (C₁ * Real.sqrt s * κ) *
            (∫⁻ E in J, ENNReal.ofReal (C₂ * s ^ (1 / 8 : ℝ) * T) * F x y E) +
          ENNReal.ofReal (C₁ * Real.sqrt s * κ) *
            (∫⁻ E in J, ENNReal.ofReal (C₂ * s ^ (1 / 8 : ℝ) * T) * F y x E) := by
        refine add_le_add (h1.trans (mul_le_mul_right (setLIntegral_mono' hJ fun E hE' => ?_) _))
          (h2.trans (mul_le_mul_right (setLIntegral_mono' hJ fun E hE' => ?_) _))
        · exact hbound sg lam s κ (sg * E) T hsg hS hT (hE E hE') l hl x y
        · exact hbound sg lam s κ (sg * E) T hsg hS hT (hE E hE') l hl y x
    _ = ENNReal.ofReal (C₁ * Real.sqrt s * κ) * ENNReal.ofReal (C₂ * s ^ (1 / 8 : ℝ) * T) *
          ((∫⁻ E in J, F x y E) + ∫⁻ E in J, F y x E) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_add, ← mul_add]
        exact (mul_assoc _ _ _).symm
    _ ≤ ENNReal.ofReal (C₁ * C₂ * s * κ * T) * ∫⁻ E in J, (F x y E + F y x E) := by
        refine mul_le_mul' ?_ (le_lintegral_add _ _)
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : Real.sqrt s * s ^ (1 / 8 : ℝ) ≤ s := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs0]
          exact (Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)).trans_eq (Real.rpow_one s)
        calc C₁ * Real.sqrt s * κ * (C₂ * s ^ (1 / 8 : ℝ) * T)
            = C₁ * C₂ * (Real.sqrt s * s ^ (1 / 8 : ℝ)) * κ * T := by ring
          _ ≤ C₁ * C₂ * s * κ * T := by gcongr

/-- (4.2) [fmm:corr] on tori, in the form of Theorem 8 [main:decay]. -/
theorem corr_torus {τ₀ : ℝ} (hτ : 0 < τ₀) : ∃ s₀ c C : ℝ, 1 ≤ s₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ lam s : ℝ, 0 < lam → s₀ ≤ s → lam * Real.sqrt s ≤ 1 → ∀ sg, IsEdgeSign sg →
      ∀ J : Set ℝ, MeasurableSet J →
      (∀ E ∈ J, τ₀ * (lam ^ 2 * s) ≤ sg * E - shiftedEdge lam) → ∀ (l : ℕ) [NeZero l],
      500 * scaleLen lam s ≤ l → ∀ x y : Site l,
        ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => ENNReal.ofReal
            (torusBlock ψ x (10 * scaleLen lam s) * torusBlock ψ y (10 * scaleLen lam s))) V
            ∂noiseLaw l ≤
          ENNReal.ofReal (C * (1 + s) ^ C * (scaleLen lam s : ℝ) ^ 2 *
            Real.exp (-c * torusDist x y / scaleLen lam s)) * volume J := by
  obtain ⟨A₁, -, hbd⟩ := block_decay hτ
  obtain ⟨s₀, cd, Cd, hs₀, hcd, hCd, hdec⟩ := hbd A₁ le_rfl
  obtain ⟨Cn, hCn, hnear⟩ := corr_near
  obtain ⟨Cb, hCb, hfar⟩ := corr_of_block (p := 1 / 16) (by norm_num) le_rfl
  set C : ℝ := max (Cn * Real.exp (16 * cd))
    (max (2 * Cb * Real.sqrt Cd * Real.exp (5 * cd / 2)) (1 + Cd / 2)) with hC
  have hC1 : Cn * Real.exp (16 * cd) ≤ C := le_max_left _ _
  have hC2 : 2 * Cb * Real.sqrt Cd * Real.exp (5 * cd / 2) ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : 1 + Cd / 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC0 : 0 < C := by linarith
  refine ⟨s₀, cd / 2, C, hs₀, by positivity, hC0, ?_⟩
  intro lam s hl hs hh sg hsg J hJ hE l _ hlen x y
  have hs1 : 1 ≤ s := hs₀.trans hs
  have hs0 : 0 < s := by linarith
  have h1s : 1 ≤ 1 + s := by linarith
  have hr1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hs1
  have hh0 : 0 < lam * Real.sqrt s := mul_pos hl (by linarith)
  have hl1 : lam ≤ 1 := (le_mul_of_one_le_right hl.le hr1).trans hh
  set κ := ((lam * Real.sqrt s) ^ 2)⁻¹ with hκ
  have hS : IsScale lam s κ := by
    refine ⟨hl, hl1, hs1, hh, (inv_mul_cancel₀ (by positivity)).ge, ?_⟩
    rw [hκ, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2
  obtain ⟨hκ0, hL⟩ := decayCorr_scale hS
  have hκL : κ ≤ (scaleLen lam s : ℝ) ^ 2 := hS.kappa_le
  have hsq : (lam * Real.sqrt s) ^ 2 = lam ^ 2 * s := by
    rw [mul_pow, Real.sq_sqrt hs0.le]
  have hEn : ∀ E ∈ J, shiftedEdge lam + τ₀ * (lam * Real.sqrt s) ^ 2 ≤ sg * E := by
    intro E hE'
    rw [hsq]
    linarith [hE E hE']
  have hE1 : ∀ E ∈ J, shiftedEdge lam ≤ sg * E + (1 - 1) * (lam * Real.sqrt s) ^ 2 := by
    intro E hE'
    have h0 : 0 ≤ τ₀ * (lam * Real.sqrt s) ^ 2 := by positivity
    linarith [hEn E hE']
  set L := scaleLen lam s with hLdef
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hpow : ∀ e : ℝ, e ≤ C → (1 + s) ^ e ≤ (1 + s) ^ C := fun e he =>
    Real.rpow_le_rpow_of_exponent_le h1s he
  have hspow : s ≤ 1 + s := by linarith
  rcases le_or_gt (torusDist x y) (32 * L) with hd | hd
  · refine (hnear sg lam s 1 hsg hl hl1 hs1 hh le_rfl J hJ hE1 l hlen x y).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hd' : (torusDist x y : ℝ) ≤ 32 * L := by exact_mod_cast hd
    have h1 : Real.sqrt s ≤ (1 + s) ^ C := by
      have h2 : Real.sqrt s ≤ s := Real.sqrt_le_left hs0.le |>.2 (le_self_pow₀ hs1 two_ne_zero)
      refine h2.trans (hspow.trans ?_)
      simpa only [Real.rpow_one] using hpow 1 (by linarith)
    have h2 : Real.exp (-(16 * cd)) ≤ Real.exp (-(cd / 2) * torusDist x y / L) := by
      refine Real.exp_le_exp.2 ?_
      rw [le_div_iff₀ hL0]
      nlinarith [mul_le_mul_of_nonneg_left hd' hcd.le]
    have h3 : Cn ≤ C * Real.exp (-(16 * cd)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact hC1
    calc Cn * Real.sqrt s * κ * 1 = Cn * (Real.sqrt s * κ) := by ring
      _ ≤ (C * Real.exp (-(16 * cd))) * ((1 + s) ^ C * (L : ℝ) ^ 2) := by
          exact mul_le_mul h3 (mul_le_mul h1 hκL hκ0.le (by positivity)) (by positivity)
            (by positivity)
      _ = C * (1 + s) ^ C * (L : ℝ) ^ 2 * Real.exp (-(16 * cd)) := by ring
      _ ≤ _ := by gcongr
  · set M : ℝ := Cd * (1 + s) ^ Cd * Real.exp (5 * cd) * Real.exp (-cd * torusDist x y / L)
      with hM
    have hmom : ∀ E ∈ J, ∀ u v : Site l, torusDist u v = torusDist x y →
        corrMoment sg lam κ (sg * E) L (1 / 16) u v ≤ ENNReal.ofReal M := by
      intro E hE' u v huv
      refine iSup₂_le fun z hz => ?_
      have h := (hdec sg lam s κ (sg * E) hsg hS hs (hEn E hE') l hlen z v (1 / 16) (by norm_num)
        le_rfl).1
      rw [← hLdef, show (16 : ℝ) * (1 / 16) = 1 by norm_num, Real.rpow_one] at h
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have hz' : torusDist z u ≤ 5 * L := (Finset.mem_filter.1 hz).2
      have htri := decayCorr_dist_triangle u z v
      rw [decayCorr_dist_comm u z, huv] at htri
      have hd' : (torusDist x y : ℝ) ≤ 5 * L + torusDist z v := by
        exact_mod_cast htri.trans (Nat.add_le_add_right hz' _)
      rw [hM, mul_assoc (Cd * (1 + s) ^ Cd), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      rw [show 5 * cd + -cd * (torusDist x y : ℝ) / L =
        (5 * cd * L + -cd * torusDist x y) / L by field_simp]
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left hd' hcd.le]
    set N : ℝ := Real.sqrt Cd * (1 + s) ^ (Cd / 2) * Real.exp (5 * cd / 2) *
      Real.exp (-(cd / 2) * torusDist x y / L) with hN
    have hMN : M = N ^ 2 := by
      rw [hM, hN, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCd.le,
        ← Real.rpow_mul_natCast (by positivity), ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 3
      · congr 1
        push_cast
        ring
      · push_cast
        ring
      · push_cast
        ring
    have hN0 : 0 ≤ N := by positivity
    have hroot : ENNReal.ofReal M ^ (1 / 2 : ℝ) = ENNReal.ofReal N := by
      rw [hMN, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hN0]
    refine (hfar sg lam s κ 1 hsg hS le_rfl J hJ hE1 l hlen x y hd).trans ?_
    have hint : ∫⁻ E in J, (corrMoment sg lam κ (sg * E) L (1 / 16) x y ^ (1 / 2 : ℝ) +
          corrMoment sg lam κ (sg * E) L (1 / 16) y x ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (N + N) * volume J := by
      refine (setLIntegral_mono' hJ fun E hE' => ?_).trans_eq (setLIntegral_const _ _)
      rw [ENNReal.ofReal_add hN0 hN0, ← hroot]
      exact add_le_add
        (ENNReal.rpow_le_rpow (hmom E hE' x y rfl) (by norm_num))
        (ENNReal.rpow_le_rpow (hmom E hE' y x (decayCorr_dist_comm y x)) (by norm_num))
    refine (mul_le_mul_right hint _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h1 : s * (1 + s) ^ (Cd / 2) ≤ (1 + s) ^ C := by
      refine (mul_le_mul_of_nonneg_right hspow (by positivity)).trans ?_
      have h := hpow (1 + Cd / 2) hC3
      rwa [Real.rpow_add (by linarith), Real.rpow_one] at h
    calc Cb * s * κ * 1 * (N + N) =
          (2 * Cb * Real.sqrt Cd * Real.exp (5 * cd / 2)) * (s * (1 + s) ^ (Cd / 2)) * κ *
            Real.exp (-(cd / 2) * torusDist x y / L) := by rw [hN]; ring
      _ ≤ C * (1 + s) ^ C * (L : ℝ) ^ 2 * Real.exp (-(cd / 2) * torusDist x y / L) := by
          gcongr

end AndersonEdge
